import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2751075 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 11275624488) (lf 548869) (lf 548869)) (lf 96218610196615) (lf 14832738501) (lf 141303419314385)) (node (node (lf 756688309946753156) (lf 15033172035) (lf 756688309946753156) (lf 756688309946753156)) (lf 11879702671) (lf 118761350283414) (lf 17249050849)) (node (lf 117110136348821) (lf 855785096552530070) (lf 123709823844560) (lf 3342663)) (node (lf 990895282651873420) (lf 12819292319) (lf 136905372803301) (lf 98965710602256))) (node (node (node (lf 9463472261) (lf 15436374118) (lf 9463472261) (lf 9463472261)) (lf 10920940888539839889416) (lf 14027448463) (lf 991335)) (node (node (lf 113810124955783) (lf 123159530176596) (lf 113810124955783) (lf 113810124955783)) (lf 7583703081) (lf 16846135515) (lf 3350935)) (node (lf 100615582834823) (lf 1116994424628641944) (lf 1062977070778040516) (lf 3490133)) (node (lf 6509813777) (lf 125908377247941) (lf 68727060930661) (lf 92369177608216))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034107016) (lf 132506252353741) (lf 2056411)) (node (node (lf 10403111059) (lf 15301697636) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 105181121531399715726917660) (lf 3309861)) (node (lf 101715094462601) (lf 68723570860085) (lf 131407143297191) (lf 3309933)) (node (lf 1859747) (lf 1035941177349128326) (lf 139104127393965) (lf 10940022812))) (node (node (node (lf 22541666164741) (lf 131953475846196) (lf 22541666164741) (lf 22541666164741)) (lf 7315234853) (lf 186923151433748) (lf 1153060609606910172)) (node (node (lf 83417800140907063963435012) (lf 136355548954736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163571348) (lf 139103053652125) (lf 3424565)) (node (lf 120407194820755) (lf 851282596235411612) (lf 7584161893) (lf 3539321)) (node (lf 99517413499013) (lf 1695939) (lf 16040714415) (lf 10940039198)))) (node (node (node (node (lf 1204357) (lf 12215148598) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 14832738445) (lf 9445818464107210014896)) (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 16711885013) (lf 141304224751857)) (node (lf 7822230218758660702340) (lf 101717107974313) (lf 1153045214430691536) (lf 3490121)) (node (lf 105014032031895) (lf 499761) (lf 1117024664621465828) (lf 116557896908816))) (node (node (node (lf 11074117765) (lf 16107044899) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 1071971074416623758) (lf 25233924200)) (node (node (lf 792713258540826760) (lf 15772319828) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849705) (lf 1126020867820241050) (lf 3514795)) (node (lf 10671546515) (lf 12685107379) (lf 1062977070777794724) (lf 3318163)) (node (lf 237585) (lf 1026937276964839618) (lf 110016382146554406048989228) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 131952670539816) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 1080987069898670284) (lf 68726792364093)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 139103053766869) (lf 3408169)) (node (lf 828746454143238280) (lf 8389107757) (lf 1071984270166769830) (lf 3342703)) (node (lf 29139809902597) (lf 1477224662940811272) (lf 1957999) (lf 10469531676))) (node (node (node (lf 2751668233) (lf 13087719478) (lf 2751668233) (lf 2751668233)) (lf 12684992677) (lf 121510330785989) (lf 1153060608667254972)) (node (lf 117108257235091) (lf 1499191) (lf 9298167940976811278492) (lf 3359031)) (node (lf 981886983952621714) (lf 1135011022027194524) (lf 7047258153) (lf 3416479)) (node (lf 6641602578041397330052) (lf 1925339) (lf 62129856946257) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 1597603) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 5436465223) (lf 9445818463007429755056)) (node (node (lf 112711552835717) (lf 1597547) (lf 112711552835717) (lf 112711552835717)) (lf 8781505959783715618958) (lf 16711884953) (lf 1157563659344281824)) (node (lf 30238247673863) (lf 136901614297257) (lf 59930162274341) (lf 3244363)) (node (lf 104464276209814) (lf 581699) (lf 1117024664621449384) (lf 15771762704))) (node (node (node (lf 13221798021) (lf 16912449571) (lf 13221798021) (lf 13221798021)) (lf 128104447385737) (lf 6510223437) (lf 140754200363224)) (node (node (lf 936845489248256136) (lf 125359358771296) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030833297) (lf 51133398294557) (lf 3178773)) (node (lf 12282224791) (lf 12819325083) (lf 131407277777123) (lf 3391845)) (node (lf 794649) (lf 1630279) (lf 132507057823949) (lf 126454038577176))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (lf 1925295) (lf 14698586323) (lf 1711436585126035516)) (node (node (lf 46732801122323) (lf 136354877866086) (lf 46732801122323) (lf 46732801122323)) (lf 169328347742228) (lf 139103322218709) (lf 3522857)) (node (lf 972878684850667656) (lf 68723570810909) (lf 66527500755045) (lf 3482023)) (node (lf 88253503491431971867082756) (lf 1477237857751433224) (lf 16175194343) (lf 125354795368476))) (node (node (node (lf 92919001325703) (lf 126456051843126) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 990909030104334484) (lf 16846282943)) (node (lf 86321931657349) (lf 101717107957911) (lf 1576312652513886238) (lf 3408193)) (node (lf 103914386186389) (lf 4228309039) (lf 8121032745) (lf 3539325)) (node (lf 1368103) (lf 7315529805) (lf 13577312605488510992432) (lf 125354929586206)))) (node (node (node (node (lf 873787397950718084) (lf 15033720928) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 7449862223) (lf 1859795)) (node (node (lf 96217938927759) (lf 16643981379) (lf 96217938927759) (lf 96217938927759)) (lf 3288703017) (lf 136904298930329) (lf 3227907)) (node (lf 10268893331) (lf 136901614280857) (lf 13134568226422339960868) (lf 3359055)) (node (lf 253981) (lf 1859779) (lf 1958123) (lf 85772107743256))) (node (node (node (lf 2617319431) (lf 11274838056) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123428) (lf 7583965201) (lf 1153058409375531192)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (lf 1080961229026328720) (lf 53332555767837) (lf 3490073)) (node (lf 1677910037) (lf 9224227824150620029082) (lf 131407277777063) (lf 3539301)) (node (lf 319523) (lf 15503843527) (lf 132507057627309) (lf 136349643374616))) (node (node (node (lf 7305658333200028598407) (lf 125356405981236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 14698569875) (lf 139105067049149)) (node (node (lf 46732801155093) (lf 16643981419) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447589) (lf 139103322218653) (lf 3309867)) (node (lf 120407194837147) (lf 103915996946589) (lf 62129454243881) (lf 3424633)) (node (lf 125905692598437) (lf 1695949) (lf 16175194287) (lf 131951865233436))) (node (node (node (lf 92919001391241) (lf 136351656640566) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 14564253847) (lf 17181819070)) (node (lf 117108257235077) (lf 105015642841255) (lf 141302345474265) (lf 3547567)) (node (lf 121508719730843) (lf 12819325111) (lf 128108608659625) (lf 86871082516496)) (node (lf 56628540153895) (lf 14027432133) (lf 141303419363565) (lf 131951999451166))))) (node (node (node (node (node (lf 548883) (lf 12080021539) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 15906480325) (lf 141303419314353)) (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 14497136790) (lf 17249018097)) (node (lf 117110136283269) (lf 828762948696850582) (lf 140752589652184) (lf 3408201)) (node (lf 990895282651824268) (lf 12819226783) (lf 132506789388457) (lf 100065222246416))) (node (node (node (lf 10000343173) (lf 1925155) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929608) (lf 16040714439) (lf 991287)) (node (node (lf 927837190414786694) (lf 125358553464916) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695639569) (lf 14832853147) (lf 3416479)) (node (lf 10268893319) (lf 1116994424494424216) (lf 1062977070778040484) (lf 3539285)) (node (lf 794655) (lf 117111747289221) (lf 62129722662989) (lf 98966247473176))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 123709085556881) (lf 2056379)) (node (node (lf 12013723795) (lf 15772450916) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 123709890978005) (lf 3227943)) (node (lf 119307280490633) (lf 4094074925) (lf 1071984270166999238) (lf 3162479)) (node (lf 1351717) (lf 5436399685) (lf 8855504637150434525356) (lf 92369446043676))) (node (node (node (lf 2751537157) (lf 136351522422836) (lf 2751537157) (lf 2751537157)) (lf 11879686309) (lf 186922681532436) (lf 1153060609606910140)) (node (node (lf 83418980732527781374738436) (lf 138554572243056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 828761849185206420) (lf 9298167940976811344076) (lf 3473717)) (node (lf 981871590655615122) (lf 1135011022429913260) (lf 62129454227497) (lf 3187075)) (node (lf 125906229502117) (lf 1794255) (lf 8855513644349823500462) (lf 92369580261406)))) (node (node (node (node (lf 1335429) (lf 548899) (lf 1335429) (lf 1335429)) (lf 100617059360903) (lf 15906480269) (lf 8892402629997261095088)) (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 12819226767) (lf 14564368537) (lf 141304224751841)) (node (lf 1237015) (lf 101717107974297) (lf 15504023779) (lf 3539273)) (node (lf 105014032031887) (lf 175926021685296) (lf 1080992019110461608) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 16107462768) (lf 13221601413) (lf 13221601413)) (lf 101716705222823) (lf 1712209) (lf 141303956185305)) (node (node (lf 936828446616682632) (lf 131955623329876) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030849681) (lf 1810525) (lf 3547567)) (node (lf 12282159251) (lf 12685107355) (lf 1892455) (lf 3408225)) (node (lf 6509797393) (lf 954875284410613892) (lf 110016824881924623630434348) (lf 116558433779736))) (node (node (node (lf 13355786375) (lf 136350717116456) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 1008921229322190992) (lf 208915598770268)) (node (node (lf 1220629) (lf 15435915366) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 121510733455517) (lf 3424553)) (node (lf 972861642219094152) (lf 8389107741) (lf 1071983720075411622) (lf 3408241)) (node (lf 55528894308389) (lf 12101532530699875680264) (lf 62129856897103) (lf 13087506460))) (node (node (node (lf 79790579942186610048679940) (lf 116560447045686) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11611185293) (lf 990910679573217476) (lf 17249034479)) (node (lf 99516339626131) (lf 34638307581975) (lf 9298154428528259072156) (lf 3408183)) (node (lf 1286173) (lf 1564735) (lf 8121098345) (lf 3441021)) (node (lf 8412526040113757855906) (lf 1053962173398220994) (lf 62129856716849) (lf 13087522846)))) (node (node (node (node (lf 1597575) (lf 14227767331) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 6376005711) (lf 2056419)) (node (node (lf 112711552966797) (lf 1925315) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 136904298930389) (lf 3162371)) (node (lf 10256524826167014998022) (lf 136901614297241) (lf 1603340847951945796) (lf 3260747)) (node (lf 104464276209806) (lf 1614019) (lf 893035) (lf 131951059927056))) (node (node (node (lf 7231862348606289805445) (lf 16912769148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128105521225897) (lf 7583965261) (lf 140754200363192)) (node (node (lf 936845489248239752) (lf 126458870415456) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030800529) (lf 68725718605853) (lf 3211543)) (node (lf 12282159239) (lf 16845889723) (lf 128108608643271) (lf 3424613)) (node (lf 794641) (lf 6912860231) (lf 132507057823917) (lf 10201423896))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 1532067) (lf 14295916691) (lf 1711436585126035516)) (node (node (lf 29139004497941) (lf 138553901154406) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 123709890928797) (lf 3162411)) (node (lf 972878684850651272) (lf 103916399665309) (lf 7047274597) (lf 3539313)) (node (lf 88255274414894044026257412) (lf 647245) (lf 132507192058063) (lf 126454307012636))) (node (node (node (lf 84122371432581) (lf 12214689846) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 990910679573102740) (lf 17181917422)) (node (lf 99516339658901) (lf 105015777091751) (lf 1843297) (lf 3440961)) (node (lf 121506572230805) (lf 4228309023) (lf 108807751488355205487820840) (lf 3383707)) (node (lf 30239724216359) (lf 6241755205) (lf 13577312605488242360368) (lf 126454441230366)))) (node (node (node (node (lf 1089541) (lf 15301640227) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 100949364644900102929432590) (lf 1859763)) (node (node (lf 113810124972175) (lf 16644595832) (lf 113810124972175) (lf 113810124972175)) (lf 62125695672361) (lf 1117015867454554264) (lf 3252619)) (node (lf 87421443301511) (lf 136901614182553) (lf 130307766132933) (lf 3391829)) (node (lf 253977) (lf 1613893) (lf 1925347) (lf 86871619387416))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 132506252353743) (lf 2072827)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 68725987057693) (lf 3522841)) (node (lf 1261021641035644936) (lf 1548349) (lf 128108608413863) (lf 3342697)) (node (lf 1351843) (lf 13893165191) (lf 139104127590605) (lf 138548666662936))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 1744981) (lf 141304224653533)) (node (node (lf 29139004465157) (lf 16644923512) (lf 29139004465157) (lf 29139004465157)) (lf 103916265447573) (lf 139103053717709) (lf 3326251)) (node (lf 102814874558611) (lf 139100905971885) (lf 8121032807) (lf 3449251)) (node (lf 99517145063557) (lf 1679555) (lf 16040911055) (lf 136349911810076))) (node (node (node (lf 756683911430455428) (lf 138550679928886) (lf 756683911430455428) (lf 756683911430455428)) (lf 91277957943850287122137102) (lf 14161600663) (lf 16779165886)) (node (lf 117110136316053) (lf 100617327796375) (lf 141302345474257) (lf 3162439)) (node (lf 846763051944411276) (lf 12819325087) (lf 136905372803303) (lf 9663963152)) (node (lf 56627600613383) (lf 14832771277) (lf 132507192074417) (lf 136350046027806))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080930868) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707719) (lf 13758931085) (lf 141303419117745)) (node (node (lf 95117487743109) (lf 15301640259) (lf 95117487743109) (lf 95117487743109)) (lf 12819226791) (lf 14094483606) (lf 17249018081)) (node (lf 6641530511650192507012) (lf 855785096552431766) (lf 140752589652176) (lf 3424585)) (node (lf 1302559) (lf 860289795624386718) (lf 136904835899561) (lf 9664225296))) (node (node (node (lf 11074084997) (lf 1335403) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 13893165199) (lf 843831)) (node (node (lf 927837191354310790) (lf 126458065109076) (lf 927837191354310790) (lf 927837191354310790)) (lf 7583703057) (lf 14698569883) (lf 3449251)) (node (lf 12282175639) (lf 1414164371881811994) (lf 1044961022799544484) (lf 3277149)) (node (lf 237593) (lf 125907840311429) (lf 68727060930637) (lf 100065759117336))) (node (node (node (lf 9597689991) (lf 11275165736) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 132505178579089) (lf 16846119099)) (node (node (lf 12013756563) (lf 131956697071716) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 139103322218715) (lf 3309863)) (node (lf 119309428007061) (lf 4094074909) (lf 1071984270166999206) (lf 3211631)) (node (lf 29140078370853) (lf 5436383241) (lf 9298240007368015970476) (lf 98966515908636))) (node (node (node (lf 1677860873) (lf 138550545711156) (lf 1677860873) (lf 1677860873)) (lf 12685025453) (lf 1531274456545656852) (lf 1153060609606779068)) (node (node (lf 86321931657363) (lf 138555109113976) (lf 86321931657363) (lf 86321931657363)) (lf 846776247694688404) (lf 8265136760400524181660) (lf 3506485)) (node (lf 981886983952629915) (lf 1135011022429913244) (lf 8121032805) (lf 3219847)) (node (lf 125905692565637) (lf 1925327) (lf 1974385) (lf 98966650126366)))) (node (node (node (node (lf 1597573) (lf 1597475) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 8707854109071898083468) (lf 9445818464107209818288)) (node (node (lf 95118293049477) (lf 876611) (lf 95118293049477) (lf 95118293049477)) (lf 16040583343) (lf 16711950553) (lf 141304224686305)) (node (lf 30238247673875) (lf 136901614297269) (lf 8634112179769926238370) (lf 3162443)) (node (lf 855771350710796430) (lf 1597507) (lf 1117020816129425576) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 16643981347) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 6510223439) (lf 141303956185273)) (node (node (lf 7674638247921714299016) (lf 136353669906516) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 53332555817045) (lf 3178761)) (node (lf 100615985488007) (lf 16845873339) (lf 7449927719) (lf 3490145)) (node (lf 794653) (lf 1026932878448541828) (lf 110016824868412175078228012) (lf 123155503644696))) (node (node (node (lf 10134610055) (lf 138549740404776) (lf 10134610055) (lf 10134610055)) (lf 1433763) (lf 1080978823360118928) (lf 208915598770236)) (node (node (lf 46730922074131) (lf 15772467302) (lf 46730922074131) (lf 46730922074131)) (lf 169328817643556) (lf 139103053766813) (lf 3457321)) (node (lf 972878684850667668) (lf 33538661785629) (lf 1908841) (lf 3441009)) (node (lf 55528088969221) (lf 1477237857080344584) (lf 62129856897071) (lf 116558702215196))) (node (node (node (lf 84122371432583) (lf 123157516910646) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 990910679573217428) (lf 17249034431)) (node (lf 117108525670547) (lf 1396149973036613654) (lf 9298167940976408625308) (lf 3359035)) (node (lf 51129237069845) (lf 4228341815) (lf 66528037642281) (lf 3473789)) (node (lf 8412490009117514285188) (lf 1679437) (lf 62129722695761) (lf 116558836432926)))) (node (node (node (node (lf 1335443) (lf 14228414548) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 7449747535) (lf 2056403)) (node (node (lf 87420906365063) (lf 16107044931) (lf 87420906365063) (lf 87420906365063)) (lf 3288719401) (lf 123709622493337) (lf 3187075)) (node (lf 87421443301523) (lf 101716973658265) (lf 1603340847951945764) (lf 3293515)) (node (lf 104464276177038) (lf 1630403) (lf 909419) (lf 136349106503696))) (node (node (node (lf 1105927) (lf 98967321215016) (lf 1105927) (lf 1105927)) (lf 128104984289417) (lf 7584096337) (lf 140754200232120)) (node (node (lf 1204243) (lf 15033262176) (lf 1204243) (lf 1204243)) (lf 797232803100295312) (lf 53332555767885) (lf 3408153)) (node (lf 6715326495144419672198) (lf 12550824091) (lf 128108608643239) (lf 3457381)) (node (lf 1335331) (lf 5302181895) (lf 139104396091597) (lf 15771828248))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 1794259) (lf 139105067180253)) (node (node (lf 46731190542357) (lf 16107044971) (lf 46731190542357) (lf 46731190542357)) (lf 103916265447603) (lf 139103322218701) (lf 3195179)) (node (lf 87421711769747) (lf 139100906021045) (lf 57731273498665) (lf 3252619)) (node (lf 99517413531813) (lf 745551) (lf 132507192058031) (lf 10469859356))) (node (node (node (lf 92918464454789) (lf 15772074038) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 14564352199) (lf 140754267521214)) (node (lf 117108525703317) (lf 105015777091735) (lf 1585320401457348688) (lf 3473729)) (node (lf 103914386186381) (lf 4228243487) (lf 132506789404901) (lf 83572547584016)) (node (lf 56628003282983) (lf 7315497029) (lf 13577312604388730732592) (lf 10604077086)))) (node (node (node (node (lf 2483200005) (lf 15302156388) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 14027448519) (lf 1728691)) (node (node (lf 113811198713999) (lf 16912449603) (lf 113811198713999) (lf 113811198713999)) (lf 7583703085) (lf 1794139) (lf 3293443)) (node (lf 100615985504407) (lf 833265998702641304) (lf 128108474179749) (lf 3424597)) (node (lf 6509813785) (lf 6778691653) (lf 2056427) (lf 10200834072))) (node (node (node (lf 1543626759) (lf 116559507521576) (lf 1543626759) (lf 1543626759)) (lf 8560118005452542083208) (lf 123709085573265) (lf 16980599003)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 68725718556749) (lf 3178789)) (node (lf 101715094462613) (lf 4094124085) (lf 131407143526599) (lf 3178861)) (node (lf 1368227) (lf 127007486173319) (lf 139104127590573) (lf 86871887822876))) (node (node (node (lf 1677795335) (lf 12080472116) (lf 1677795335) (lf 1677795335)) (lf 7315267629) (lf 51132995510293) (lf 141304224653501)) (node (node (lf 46732801187861) (lf 16912449643) (lf 46732801187861) (lf 46732801187861)) (lf 101716973625493) (lf 121510330736797) (lf 3457327)) (node (lf 120407060603027) (lf 139100905971869) (lf 7047274537) (lf 3473785)) (node (lf 125906229469349) (lf 1794253) (lf 16040911023) (lf 138548935098396))) (node (node (node (lf 756688309476966532) (lf 14227767363) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879702695) (lf 14497235142) (lf 17249050873)) (node (lf 99516339626117) (lf 105015642742935) (lf 141302345441489) (lf 3211591)) (node (lf 990878240020267148) (lf 105015642808479) (lf 132506789404841) (lf 10939924496)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 141303419363537) (lf 138549069316126))))) (node (node (node (node (node (lf 1106053) (lf 12214255651) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 15906611405) (lf 9445818464107210014928)) (node (node (lf 112709673787525) (lf 15302418532) (lf 112709673787525) (lf 112709673787525)) (lf 11745419407) (lf 15101272277) (lf 17248952545)) (node (lf 7822122132367603810436) (lf 855784546461073558) (lf 140752589619408) (lf 3457353)) (node (lf 87421577519247) (lf 516157) (lf 136905372803241) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 1925283) (lf 13221568645) (lf 13221568645)) (lf 101716168335525) (lf 16040714383) (lf 2039929)) (node (node (lf 114908697059465) (lf 14227955796) (lf 114908697059465) (lf 114908697059465)) (lf 97318524493969) (lf 16846119067) (lf 3482023)) (node (lf 100615985488019) (lf 12819341499) (lf 1062975421309026468) (lf 3211615)) (node (lf 6509797401) (lf 125908377182341) (lf 68727060930605) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 15771959336) (lf 10134560903) (lf 10134560903)) (lf 1417379) (lf 132506252353681) (lf 2072701)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (lf 6863008549520194945170) (lf 123709890977949) (lf 3375401)) (node (lf 119309428007049) (lf 8389107765) (lf 1044962122311188646) (lf 3285391)) (node (lf 55528357437477) (lf 1477237857751449668) (lf 9298226494919463764140) (lf 100066027552796))) (node (node (node (lf 2751602697) (lf 12214362166) (lf 2751602697) (lf 2751602697)) (lf 15906250925) (lf 1531274456545656852) (lf 1139548160517701820)) (node (lf 99516071190675) (lf 846777897163456660) (lf 9298167940976811344028) (lf 3522869)) (node (lf 981886983818403986) (lf 1135011022429847708) (lf 66527500738601) (lf 3391869)) (node (lf 125906229436549) (lf 1794243) (lf 62129856946281) (lf 100066161770526)))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 1695823) (lf 9445818464106941382832)) (node (node (lf 112710479093893) (lf 1925187) (lf 112710479093893) (lf 112710479093893)) (lf 16040452239) (lf 15101272217) (lf 141303956250849)) (node (lf 30238650343447) (lf 101717107875993) (lf 1876069) (lf 3195211)) (node (lf 87421510402190) (lf 565315) (lf 1117024664621465768) (lf 126453501706256))) (node (node (node (lf 13221666949) (lf 16644333688) (lf 13221666949) (lf 13221666949)) (lf 128104447402121) (lf 7583965263) (lf 141303956054201)) (node (node (lf 936845489248256140) (lf 138552693194836) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030833321) (lf 68725718605909) (lf 3211529)) (node (lf 10671546503) (lf 12819325107) (lf 61029808136231) (lf 3514795)) (node (lf 204817) (lf 1026937276495052932) (lf 139104396091621) (lf 125354526933016))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 1745107) (lf 208915598639164)) (node (node (lf 29139004465171) (lf 131956831289446) (lf 29139004465171) (lf 29139004465171)) (lf 169328817643540) (lf 123709890928845) (lf 3506473)) (node (lf 7969822186296669536392) (lf 68723570810925) (lf 62129454243941) (lf 3457393)) (node (lf 55528894275589) (lf 1477237857751449608) (lf 13503516619794991923246) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 125356540198966) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 972894631594852500) (lf 17248936127)) (node (lf 117110136283283) (lf 105015777091763) (lf 1576312652513886286) (lf 3375425)) (node (lf 86322065875085) (lf 4228341791) (lf 7584161833) (lf 3506557)) (node (lf 8412526037914533249156) (lf 6241787981) (lf 13577312605488510992464) (lf 123155906297886)))) (node (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 7449731143) (lf 2056371)) (node (node (lf 113809185431687) (lf 16107724912) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688745) (lf 136903762026649) (lf 3195139)) (node (lf 100615582834835) (lf 136901614280873) (lf 1603338648727093284) (lf 3342667)) (node (lf 2080612377) (lf 1728707) (lf 1941739) (lf 138548129792016))) (node (node (node (lf 1543577607) (lf 100066832859176) (lf 1543577607) (lf 1543577607)) (lf 6789194545579406164104) (lf 6510223377) (lf 136904768684216)) (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 1080961229026328744) (lf 68725987057749) (lf 3473689)) (node (lf 1253401) (lf 16845856923) (lf 131407277777095) (lf 3506533)) (node (lf 303139) (lf 12027736546106338197510) (lf 139104396091565) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (lf 1053944579064430754) (lf 1728659) (lf 139105067180221)) (node (node (lf 46730922074117) (lf 16108052592) (lf 46730922074117) (lf 46730922074117)) (lf 101716973740197) (lf 123709890863261) (lf 3244331)) (node (lf 102815008792731) (lf 139100906021021) (lf 7584161895) (lf 3408249)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 16175194319) (lf 15771861020))) (node (node (node (lf 92919001325701) (lf 131953610063926) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 14564352151) (lf 17181917374)) (node (lf 99516071190661) (lf 101717107859607) (lf 123709890961617) (lf 3522881)) (node (lf 121506572230797) (lf 105015911309471) (lf 136904835916005) (lf 85771570872336)) (node (lf 30239321546759) (lf 7315628109) (lf 132507192107241) (lf 15771877406)))) (node (node (node (node (lf 4630683653) (lf 15435874339) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 16040730831) (lf 137454121795762)) (node (node (lf 96217938911367) (lf 16913031292) (lf 96217938911367) (lf 96217938911367)) (lf 3288670225) (lf 14832853203) (lf 3326211)) (node (lf 10671562903) (lf 1116994424628740264) (lf 130307497435301) (lf 3473749)) (node (lf 253969) (lf 5704818693) (lf 1941613) (lf 10939990040))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 132505178595473) (lf 16980598971)) (node (node (lf 14161191059) (lf 126459138850916) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 68725718556701) (lf 3227941)) (node (lf 119307280507029) (lf 8389107771) (lf 127008828350631) (lf 3244397)) (node (lf 1466531) (lf 15503777927) (lf 130307497500845) (lf 10469269532))) (node (node (node (lf 2751537159) (lf 15772057652) (lf 2751537159) (lf 2751537159)) (lf 4094009381) (lf 186923151433796) (lf 141304224522429)) (node (node (lf 46732801122309) (lf 16913358972) (lf 46732801122309) (lf 46732801122309)) (lf 846777897163571364) (lf 139103053717661) (lf 3391797)) (node (lf 120409073885339) (lf 139100905906333) (lf 66528037642341) (lf 3506553)) (node (lf 125905424130181) (lf 1925325) (lf 131407143362735) (lf 10603487262))) (node (node (node (lf 756688309946753158) (lf 14228676692) (lf 756688309946753158) (lf 756688309946753158)) (lf 12819243183) (lf 14497235094) (lf 17249050865)) (node (lf 117108525670533) (lf 855785096552530086) (lf 1153045214430691536) (lf 3227975)) (node (lf 990895282651873428) (lf 12819292335) (lf 136904835915945) (lf 92368640737296)) (node (lf 100617059377319) (lf 14027432077) (lf 141303419347121) (lf 11274616867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3f40f0835905cd 0x23a615d830091cf 0x23ae07e81db05cd 0x23b6134826b02f5) (w 0x23be352876b0c95 0x1da439848f18e66 0xb3a479c74b0e63 0x1dcc37448f581b2)) (q (w 0x23e63b4876691ef 0x151247dc28f0145 0x185433948fd8c36 0x60c195816891ff) (w 0x3b400c490182fa 0x240e235846d005e 0x2416330861508d9 0x11fa483c63b0cc1))) (q (q (w 0x3ac0bd4909823e 0x23e43a5490b82aa 0x243e2f7864b121b 0xd14488c0d3059d) (w 0xa1417982169227 0x245e33e8906922b 0x1c3a48cc7690de1 0x18ec332491b8eca)) (q (w 0xc5418c884a923b 0x248633e8630923f 0x11fa491c75b0dc1 0x249e42a8925889e) (w 0xc02494c3810609 0x1da438d492b8702 0x24be2d78520925b 0x1cb2498c2070a8d)))) (q (q (q (w 0x246436f472d8e5e 0x24d63ad871c9267 0x247c41a831b10c5 0x24de31d8662923f) (w 0x247249cc20900b1 0x18fc19c493b8d02 0x1f1407d87cc927b 0x44e3598112927f)) (q (w 0x1ace42780fb10d5 0x1c524a0c5af0cd1 0x90c1eb86d90e52 0x251610283029287) (w 0x624a3c2bf05c1 0x754173494981de 0x90c35086da9297 0x2536227846c8db7))) (q (q (w 0x21524a7c35d0cc9 0x24fe49f80f301ea 0xfaa4a8c4df08d9 0x213a4a9c4cb09ba) (w 0x20da4aac835061e 0x25564aa83150616 0x1b7a4abc26304ad 0x226c00c49598ed2)) (q (w 0xc3c439489b905e 0x16d4334495b908a 0x1b924afc4e112bb 0x258e39089618e5e) (w 0x1c7a4b2c46305a2 0x15224b3c7350ea2 0xd741704969840e 0x25b61bc825692d7))))) (q (q (q (q (w 0x25be351871b08c5 0x118a4b8c72f0e41 0x19f4319497392c6 0x25de18b863292eb) (w 0x1d624bcc59f0cd1 0x25ee37987598eb6 0x12a24bec61d0605 0x135427f497f8c7a)) (q (w 0x1b6636c82429303 0x22ea4c1c4d90a11 0x253a4c2c83f0636 0x574254498789b2) (w 0x46400c415d88b2 0x1fac00c49898246 0x48c08c87eb8fc2 0xc0c404498b823e))) (q (q (w 0x25aa4c6c1bd037e 0xcbc33d496b8576 0x248e491876a931f 0x264e3278991859e) (w 0x1daa481c9531205 0x248c32749538eb6 0x40c4a4499585a6 0x265e2d086529293)) (q (w 0x17d24ccc933059d 0x26762d0899b8e96 0x240c1d184a109d1 0x19ea4cfc46f08da) (w 0x26224d0c9090c2a 0x267e227813d133e 0x268e3d1830d0f49 0x268c1898319109d)))) (q (q (q (w 0x1eac189886a9347 0x168429187ae934b 0x6b43cc49a78b3e 0x6f43da89031353) (w 0x24643b349ab889e 0x26b63b486c89233 0xb3410f89af8dbe 0x26c60e582a10ac6)) (q (w 0x54a491c9230599 0x100c2e249b381e2 0x1ac43b186d2936b 0x187a071c0e30486) (w 0x32c4c849b78c8a 0x26aa4dcc46d0c9e 0x26ae02b83950772 0x87c2fa81c3134d))) (q (q (w 0x269e21a82a10ade 0x1eda4ddc1a30f35 0x246c3a249bd8d06 0x113c481491b87ae) (w 0x240e02b81bd072a 0x1a9c365874f134d 0x1a9e37986f50d4a 0x19ca4d3c75b0e09)) (q (w 0x19c3ba49bf8c76 0x1b5c3aa86989383 0x14843d749c3800a 0x149413685c4938b) (w 0xd6c12b49c78a42 0x1b2e3ad86ca9393 0x19324e4c3551391 0x19b418049cb8b3e)))))) (q (q (q (q (q (w 0x1a8c3b3864e939b 0x27461d389c6939f 0x19324e9c3470599 0xb8a4eac6a30ece) (w 0x12244d549d78576 0x27661a3864e9357 0x117c38e86a50ed6 0x167c4e249db873a)) (q (w 0x1c0a4e2c39b073a 0xf1c4eec71b0ed2 0x133425449df88be 0x27142fa49e182b2) (w 0x27162b782a1078e 0x2aa4f1c5bb0a45 0xd7c12b49e58116 0x27a60c189e786ae))) (q (q (w 0x1a7a4f5c1cb0a2d 0xafc064469f8d42 0x99c2ff89b48d43 0x77429182410a4a) (w 0x190430f45ff862e 0x171412482c7136b 0x271c22a83ab0012 0x187a4f6c5ff07d6)) (q (w 0x11d44f7c2c50c86 0x77c31b89f18032 0x100c12b8525044e 0x6f41ca89ed0b7e) (w 0x27c412b49f380ae 0x89c0ec81df0c6e 0x1a0c4f9852313e3 0x1ed402b81bd072a)))) (q (q (q (w 0x1ebc2b089bc93e7 0x1c6c22f49f393e6 0x27de38189f58d46 0xec44f9805b0792) (w 0x27ce3d587bb096e 0xe743d789f10a49 0xe544f989f18736 0x1eac3da8057037a)) (q (w 0x6f41ca89f093e7 0xec44ef87b500ae 0x27cc3d587bb096e 0x277c21a89bc93bf) (w 0x14fc29d82070406 0x624dec9ab0772 0xaec17080fd01d6 0xd2c3d189a30f32))) (q (q (w 0x277e174833b068e 0x19144f8c2c10c3d 0x8c0c149f388aa 0x2a4057801907f6) (w 0x1dd43cd808b1216 0x6cc0d187a30f32 0xe2c19d83470696 0x16c38183ce93f3)) (q (w 0x22c3b380a90d46 0xe1c3ba87990c9e 0xfac4fc81b3035a 0xa84353867b0c82) (w 0x1eec3da83b1072a 0x9f43db856f086a 0x7c40de8287050a 0x14fc2a0853b00ae))))) (q (q (q (q (w 0x1eac3dd84b70772 0x26f43d086831356 0x1d2c4e243878cfa 0x84c4ef89cf0e06) (w 0x1a0c3db8435070e 0x15c0de83b1072a 0x1eec25b853f0a76 0x26f43d089ab0f56)) (q (w 0x3ac4a343878cfa 0x251e47580190d4f 0x158c4dec1cb043d 0x277e1608256938b) (w 0x23a24fcc0fd12d5 0x27ee3d287a31346 0x187a4fec5250f5d 0xe744fe49ff8c7a))) (q (q (w 0xb424fec45f0736 0x1c7422f4a018386 0x280e327876b0d4a 0x28160e585690a2d) (w 0x1dac352871d13f9 0x89c3d183470c9e 0x1eac25b853f062e 0xe1c29d86331356)) (q (w 0x26ae17986788d4b 0x19e24fec2c9063a 0x15c0de8213050a 0xba44fe89a2940f) (w 0x18cc2a086a5140e 0x26fc3dd83870a76 0x23d21c3c541070e 0x1aa437286a5868e)))) (q (q (q (w 0x12dc23089fd8e42 0xd1c1674a0981b2 0x1c8435486e51417 0x283e06c8a0d88c2) (w 0x284643785a110ed 0x182420e85b907d5 0xe1a509c3950c1e 0x99c30343878362)) (q (w 0x12243184a158c1e 0x181c50a85c6942f 0x9f411582128b8f 0x286e32182569433) (w 0x1aa436782a10445 0x15bc21a83cf0e12 0x28762d3864c8d53 0x1b3c50fc72f0e11))) (q (q (w 0x1aee35586ba9443 0x1f12511c39d08bd 0x24d43b54a2581aa 0x28a63258467144f) (w 0x28ae3b7897108c1 0x12dc5064a2d8c9e 0x1a6c34c8004941b 0x1a6e1a389928d33)) (q (w 0x277623389dd0791 0xf324d6c9ad0e35 0x27dc1e64a2f8ad2 0x192a518c0690ad2) (w 0x55c0c84a338b3e 0x28de22a89b6946b 0x2162517c069145d 0xe744374a39873a))))))) (q (q (q (q (q (q (w 0x8344ef83009477 0xaec16f4a3d837a 0x1b4635586d0947f 0xf3a520c20304ad) (w 0xb42521c4350ade 0x1aac3734a4581b2 0x270e4e182428dcf 0xeaa523c1e3147d)) (q (w 0x148c29280270806 0x275a524c1dd0bfe 0xe6c2924a4b861a 0x20d2527c1c3149b) (w 0x115c4f74a51941e 0x77c0ec801904ae 0x1a8c38d846093df 0x294e21a83c68e37))) (q (q (w 0x19ea36bc6d70485 0x23bc38e4a5586d6 0x23be515864a8e3b 0xf5a515c5691189) (w 0xd4c12b47118e22 0x1d443a74a5786b2 0xe742b083c68e9f 0x296e33e88c894b3)) (q (w 0x297633e868311c5 0x253c52fc61705c9 0x25bc3814a6186ba 0x19040ac84a894c7) (w 0x298e06c8a6294cb 0x148a533c39d08c5 0xfac12b8a698b7e 0x84c3208643044e)))) (q (q (q (w 0x19e414282f30ce6 0x15c0de83950c66 0xeac01389ec844f 0x27b629185250806) (w 0x2712535c7310e05 0x1cc436449c58542 0x17d4355875294db 0xb417046ab8dee)) (q (w 0x29c6012807c94df 0x11fa539c26905c1 0x1d443834a758c5e 0x289606c8a248e0f) (w 0x60a062c0c5058d 0xc3451f4a778106 0x1a4032877e94f3 0x29f618688e894f7))) (q (q (w 0x118a53fc5bd0a45 0x3544ee4a818736 0x1a54349800493bb 0x1a5618b89468d27) (w 0x1b324a3c1550321 0x167450d46cd8ea2 0x2a0e0db8a449437 0x2862542c63b0ce9)) (q (w 0x1b7c1674a19837a 0x122431b46a38d46 0x2a2629d8317150f 0xd9a545c3a70a49) (w 0x2a36138832d865a 0x6f41018a570d29 0x2a3e1a3864c8d2b 0x882548c3810cf5))))) (q (q (q (q (w 0x2ba549c1cb0ad2 0x12244814a958112 0x25864b082ce952f 0xac40574a998d72) (w 0x273630b89cc9537 0x2a7622982c30c3d 0x19ea54fc1550191 0x1b941674aa186f6)) (q (w 0x2c404584489547 0x6b43ee4aa58152 0x2aa62488636954f 0xe1c555c3130a76) (w 0x2abe03980aa955b 0x18da558c0670d51 0x68c3fe4ab3892e 0x2a41ff8448956b))) (q (q (w 0x1dcc36343ff8162 0x124449046c78dd2 0x2ade1c3853b0dd3 0x1e5a55cc67d137d) (w 0x1aa4558805b07fe 0x2864109884d050e 0x12441dc86370636 0x15c1d881bd03e2)) (q (w 0xe1c3418a5d09e6 0x1aa65568ab70a76 0x14ec35484910c61 0x3744c946a9870e) (w 0x16c1e74aad86a2 0x2ade2d0864a9563 0x187a55dc31b1565 0x1c8255ec337066a)))) (q (q (q (w 0x20c557472192c2 0x2afe195836292c3 0x190c10983790cf5 0x2a82560c1bd049e) (w 0xa1c0514aa18c86 0x26c61a389b09587 0x1fb24d2c9a50c6d 0x12444d08ac58346)) (q (w 0x84c18d8636958f 0x6f41748ac7050a 0x4dc02b89a50922 0x68c3f349a58922) (w 0x84c14289a1158f 0x6f431b83130636 0xc4c31b4ac98922 0x5ea566c4911597))) (q (q (w 0xbb41b987bd011e 0x1d9c0b487690dd6 0xfac08581191312 0x1854320847f0c9e) (w 0xa141b189a10cf6 0x2b04109824504a2 0x191c0de81f10636 0x2ab406586370922)) (q (w 0xb245668ac91326 0xe5425b83470922 0x267c33d498980ae 0x84c1288285124a) (w 0x6f455983130636 0x150429d8057072a 0x1244354864709e6 0x26924cfc3b9070e)))))) (q (q (q (q (q (w 0x14ec1dc899f1312 0x1aa635483870a82 0x1f924c4c3190c6d 0xa144d0899f8346) (w 0x18dc189831b0426 0x15c2488989037a 0x1aa41c385410a76 0x1aa60d687cc870f)) (q (w 0xd961b2824906d1 0x18cc189831b0425 0x15c0de8679050a 0x2696255850486d3) (w 0x1932564c19b0fdd 0x2b3e06c83471322 0x22f44588ad18b42 0x123445c88571142))) (q (q (w 0x286c11386311426 0x6f4339859d0c82 0x18c2113c9bf142e 0x89c3d68ad3891a) (w 0x281c4bb82030772 0x14fc29d80571432 0x15044d583870a82 0x23d2113c53b0c66)) (q (w 0xc34319497392e6 0x14ec1b482269357 0x100c29142278a82 0xf32503c52506d3) (w 0x1a41ce82231442 0x2b5620e85009433 0x148a56bc4911311 0xb340e1864d0b3e)))) (q (q (q (w 0x1bc43b486df0ece 0x26843f783730716 0xd1c4d888b10922 0xa8445e81f110ae) (w 0x1b4410f47679172 0xa1456b87669343 0x6f4555886d0426 0x150429f853b00ae)) (q (w 0xe1c34182190cfa 0x27323b3c2270d0a 0x150433d861514ea 0x187a4d8c10b044e) (w 0xbcc17c863708ea 0x14fc29d89b10cda 0x2a5c4504475844e 0x26c606980d90f9e))) (q (q (w 0x1d9c3d683811591 0x27361c382270d0a 0x26c61c388b71361 0x2a6454bc0690275) (w 0x19f445e83471362 0x89c34287670f5a 0x11d623a83b9070e 0xc3453e84790c6d)) (q (w 0x14ec4e6847510ae 0x11d61c382270d0a 0xdcc23c81950fdd 0x1b7c3b486f10716) (w 0x26c418e82cf0c6e 0xa8429d82c9068e 0x21b41dc87670f5a 0x11d41098285050e))))) (q (q (q (q (w 0x1a0c45c867d117a 0x8641c382270d0a 0x2b236fc057037a 0x1e2c056ca710816) (w 0x10ac21c85250a42 0x1c241e683cf0736 0xfac45886cf0e5e 0x15bc3208a190446)) (q (w 0x122433d88a100d2 0x86445b83950762 0x150429f853b0f5a 0x9f41dc87670542) (w 0x11d41098285050e 0x8640f886831172 0x89c3428057037a 0x2b42904769870e))) (q (q (w 0x11ba056c9c70a4a 0x22844a489cd889e 0x1e2c05688b1073a 0xf3c1cd842b0872) (w 0x1b3c3978709079a 0x1da4034856f0446 0x14fc29d83950762 0x1d9c3d682a1116e)) (q (w 0x11d4109828704fa 0x7c434188b90cfa 0x215c02b81bd0432 0xe1c11386850dbe) (w 0x11d625f8aac815b 0xe74367c71d08bd 0x1c2625f86df8b42 0x12fc2d0839d1451)))) (q (q (q (w 0x1f3c458871d81aa 0x2a2434a8a491142 0x14fc29d8057072a 0x22f445b86831172) (w 0x1a14056883f0cfa 0x193234ac387044e 0x27bc4f647678b42 0x1a0c45c87671162)) (q (w 0x1a1433e88bd116e 0x25260d287ce8ed3 0x6f43b484891206 0x1a1445b8057072a) (w 0xb3c370875b0ed6 0x1a5442b83471362 0x19f445e853f0a76 0x2b441f82070406))) (q (q (w 0xe1c11386850772 0x1eb44c28aa88a7f 0xe1c29d86270a7e 0x2b605682270d0a) (w 0x89e3ad87330a25 0x1a56326853f8ed6 0x1b86189811d0601 0x28b23b4ca270c9d)) (q (w 0xa1c0524903897e 0x26c60348222930b 0x3543e349ed8ade 0x286625f846093df) (w 0xb7a514c48d0c69 0x99c331861704c6 0x29c604c80b09493 0x151a544c4930c69)))))))) (q (q (q (q (q (q (q (w 0x2aae2bb8a998a16 0x95a556c0890305 0x254c3994ad98bba 0xc9c1b347338c9a) (w 0x254e01680fd147e 0x29be15d8a6f14f1 0x120256dc45508f9 0x240a56ec12b08ae)) (q (w 0x15c1814adf81aa 0x70c1734ae180aa 0x2b9627584fe95c7 0x1512573ca6b0799) (w 0x1d6c3a64ae98a16 0x2bae14282148eb7 0x2bb630e897d0602 0xc0c1808ae115d5))) (q (q (w 0xb8a575c1250902 0x2bbe07b8153004a 0x144a578ca270ca1 0x28e42314af392ce) (w 0x2bde21d850695eb 0x2bac57cc1251319 0x2bee26b850895d7 0x131c2814afd8882)) (q (w 0x9f4090821495ff 0x2c0617f8301037a 0x7c42e483b10a95 0x120429d83029607) (w 0x1cd2583c125160b 0x8c0a647358ea2 0x15dc31b4b0982a2 0x2c3607982e69617)))) (q (q (q (w 0x17d4382c75b0e09 0x1d6e033843907a2 0xbfa148c0990521 0x55c19c4b0f841a) (w 0x2c4e24389249623 0x2c56011802505cd 0x84a571c0cb15c5 0x2c5e14282fd00a6)) (q (w 0x54258cc5af0cc5 0x9fc4ab4b1b891e 0x2c7604f819492af 0x17d258fc0fb08dd) (w 0x163a486c64b121a 0x184c33a4b218a96 0x2c9630d82de9647 0x2c7a593c43907a1))) (q (q (w 0xff42844b29889e 0x1a7e34f80049657 0xf42596c2670a4d 0x159c4624b2f80ce) (w 0x8441814b318ada 0x2cd604c81949667 0xd9a4b6c37f12d9 0x12fc3294b37849e)) (q (w 0x2cee0f382e29673 0xc0a59ec28905fd 0x2cfe15d88e9050a 0x1e4a539ca7305c5) (w 0x1bda5a0c2a1053e 0x10e42fa46f78df2 0x2d0e4b688e88df3 0xada5a2c0290305))))) (q (q (q (q (w 0x13c0544b4784c6 0x14c17f4b498092 0x2be61748af89697 0x28625a6c4d108d9) (w 0x142c2a14b4f81ba 0x2d4e013846e96a3 0x2d5643d834b0f8d 0x19e433b85d91435)) (q (w 0x234c1a587d296af 0xaec08e892a96b3 0x2d76309852696b7 0x286c12b837b0ced) (w 0x2d861ce88c896bf 0x2d8e014826b03d9 0x261247dc42711f5 0x13c5614985809e))) (q (q (w 0x2c5e0de8b169587 0xb1a5b1c1bb16c5 0x16642f142c7837e 0xf061ca83c08bc7) (w 0xea2286c3990a19 0xe4c1d543a98726 0xeb61c983ac8757 0x84a1d7c393075d)) (q (w 0x6f410b4213837a 0x8560de8214842f 0x17122e1c5970b85 0x6ec0f645c58b2e) (w 0x7a60dd81e883db 0x7aa0f7c1bb03dd 0x6f448a41eb8376 0x31619a80c4922b)))) (q (q (q (w 0x2d6a546c6571519 0x122c5944b5b8616 0x255e0dd89569653 0x16aa2d6c5930b59) (w 0x164c2d445ab8b26 0x7f60dc81fc8b53 0x7421dbc391076d 0x16542e741d1836e)) (q (w 0x74e0db81d28b9f 0x2922537c30d14dd 0x92c5094a4986b6 0x1d6e151875a9427) (w 0x12575c2e915d5 0x1a5c002469d8d3a 0x1a5e3698242800b 0x9ea121c6d50485))) (q (q (w 0x1bb4192427b8dba 0x1b4e38683d6864b 0xf5a36ac70f07ad 0x1c541eb46dd8e26) (w 0xf5e38b83d68ddb 0xc9220dc7190835 0x1dcc20d43258ee6 0x9ee3a8827a8837)) (q (w 0x1bea35cc72f0d71 0x1d8c3a146fb8ec6 0x1a5e3b186968e1b 0x12369c7630da5) (w 0x1d9412140058eca 0x1b563b286d48487 0x1b0a35fc7550d7d 0x1d5437f46c38eaa)))))) (q (q (q (q (q (w 0x1b763a386dc8dff 0x1bb234ec7290d39 0x224c00c46ed8e52 0xf861f080188e1f) (w 0x621cbc3970031 0x203400c43938726 0x1c5644880188e27 0x621c6c38d0031)) (q (w 0xe6400c4395872a 0xf6e1ed80188733 0x621f3c3e70031 0x221c00c47179076) (w 0x1ca643f80188e33 0x62397c89f0031 0x21a400c4743912e 0x1d4644580188e8f))) (q (q (w 0x623aac7a90031 0x214c00c47639106 0x1dce3c380188ecb 0xfaa00cc7cb0031) (w 0x20441f54017802e 0x3600683ea8f0f 0x1e1a009c01307d5 0x209c38743eb904e)) (q (w 0x14360e0850c8e1f 0x1c4a062c1bf0189 0x209438a4713836a 0xe36407838c8e2b) (w 0x1c5a1ccc1c10731 0x207438c47179002 0x1ca640a87288e33 0x1d0a397c8330e5d)))) (q (q (q (w 0x20243a347439056 0x1d4641087508e8f 0x1d8a3aac79f0ea9 0x20143b247639032) (w 0x1dce3be87728ecb 0xc1200cc7c10031 0x15bc3ad477d947a 0x17fe2c285fe8eb7)) (q (w 0x194c3c3c59f0a4d 0x1f2e0e585188f53 0x1f72406c1cb0599 0x2032408c345068e) (w 0x5c44d483b92b2 0x214e46d800d0026 0x21a609081171135 0x168443fc9230c99))) (q (q (w 0x110430348838396 0x9c433248878b62 0x100c30a888b8b86 0x1344482846d08e6) (w 0x224e4b683009123 0x225e07480f90e2d 0x1be615285a10df1 0x26fc33b828d0709)) (q (w 0x76c171489f8c76 0x159443749238576 0xd1c1a587c4947b 0x222e445866096cb) (w 0x222a5b3c43b09fd 0x241c31d846b0806 0x159442c4b6989a2 0x2db62b288c896d7))))) (q (q (q (q (w 0x8f417f837912ad 0x17442be88fd047e 0x15f447e4b6f840e 0x23e43b34b718ba2) (w 0x48408b871696e7 0x2dde103854496eb 0x2de62c1850b0ba2 0x2a25bdcb490605)) (q (w 0xb7a5bec27f0516 0x2d8c0c14b7f805a 0x119a5c1c2e71703 0x10d41e84b8581aa) (w 0x2e262448634970f 0x7d60fa81fb1385 0x1a624e1c63b0ced 0xaf45884b8b821a))) (q (q (w 0x164c2ca85f0971b 0x6e40db821e971f 0x18f422a89e09723 0x115c09480c893c3) (w 0x2e4e0758155057e 0x1d0637687410b59 0x2e5631486cd0eb9 0x158c4634b979722)) (q (w 0x12b422f4b998ada 0x2e760b4817a9737 0x2e7e20180310759 0x19925d0c10108d9) (w 0x1c141e84ba3880e 0x2e9e081846c974b 0x144611285110be9 0x2ea6034839d07a1)))) (q (q (q (w 0x2a25d5c4ab08c1 0x2ca5d6c0950112 0x145440d4baf810e 0x4445c54bb1836e) (w 0x22742d085129717 0x23725d9c38f110a 0x2ada5dac5930c9a 0x18844694bb791f2)) (q (w 0x101401583ac9773 0x2eee080818308e2 0x2ef6094812f1135 0x270a5dfc38f08bd) (w 0xe744fa4bc18702 0x2f1631487571787 0xa4200fc01f0a31 0x19fc4df429186fa))) (q (q (w 0x2f262e889be978f 0x19ea5e5c67f1385 0x4ac3974bcd8c76 0x164c3254bcf8266) (w 0x6e40db822097a3 0x2f5619f864e97a7 0x1d725ebc06917a5 0xe0433b4bd98e6a)) (q (w 0x2f762e8860e97b7 0x199200fc1cd003d 0x19e25efc2e50c2e 0xe043fe4be18ba2) (w 0x2f96227847097c7 0x2f9e31d859f0cc1 0x14525f4c069079d 0xc41c94beb8b26))))))) (q (q (q (q (q (q (w 0x2fbe324851897db 0x1c625f8c43707a1 0x2fce00680170026 0x19dc33d85d10d21) (w 0x734030822497eb 0x2fde034822480c3 0x11c25fcca1f0ebd 0x2fb25fdc44f0202)) (q (w 0x25ec3144bed8376 0x2ff6098830692f7 0x13a25ffc5930a25 0x26fa600c46f0802) (w 0x16dc49b4c038bae 0x2472603c35b180b 0xfc43254c098cfe 0x19ec58b84849817))) (q (q (w 0x30362cf8610962f 0x1b62607c5d10a89 0x301a608c2950532 0x184c33d4c138cfe) (w 0x301c4b68676982b 0x121260bc63b0cfe 0x13344294c19889e 0x18fc3334c1b89c2)) (q (w 0x307e04180ae983b 0x26ae2bd86831355 0x11b423784010759 0x308e00480ef1843) (w 0x2d7a612c683142d 0x301c4e189bf051a 0x309e31d861e980f 0xf32614c4570909)))) (q (q (q (w 0x341d64c2b8736 0x11b42378401185b 0x19cc3098544985f 0x30c62bd86830ba2) (w 0x150a619c6251149 0x17441c386730c26 0x30c6341857b1862 0x11b261ac38316ad)) (q (w 0x257a61bc44f0912 0x24aa61cc68906ba 0x19f449b4c3b8262 0x28ae2b78a2a987b) (w 0x270a61fc1031495 0x12ac4fa4c418cfa 0x17d2621c63b0cca 0x10742244c458b42))) (q (q (w 0x16642ce8672988f 0x312e30b82e29893 0x151a626c6fd076d 0x21ea627c4850c32) (w 0xefc2404c51896e 0x315625b89f498a7 0x1d0a62bc7310a25 0x316646b80170026)) (q (w 0x233a62dc0ef0729 0x18944444c5d8c4a 0x150c144821298bf 0x18944664c618a8e) (w 0x14362cd850c98c7 0xb82632c0ef08dd 0x317443b4b7f96fe 0x21bc31288be98cf))))) (q (q (q (q (w 0x31ae14685e298d3 0x30f2636c9c3137e 0x170c61e4c6f9746 0x31ce22b839698e3) (w 0x171a63ac2bb1875 0x136c48345c78bae 0xe0c33a4c778b6a 0xdf45874c798bb2)) (q (w 0x31f604a80a898f7 0x31fe5b1861d05c9 0xeda640c6830c61 0x1945f84c838e02) (w 0x32165df887c97e3 0x321e39b897108bd 0x32261c8838f078d 0x860588021015d))) (q (q (w 0x1512645c26103a1 0x323e2a18c8d815a 0x14dc648c4230781 0x2e400683949927) (w 0x11ac23784cf0986 0x3040b44c9580aa 0x32662488634992f 0x139e27683dd09cd)) (q (w 0x6440c7828b0145 0x326e345863489db 0x326a64ec6850c69 0x13442394c9f8932) (w 0x328e2d786609943 0x1be2652c39d1405 0x11925d2c439174a 0x324c339446592e2)))) (q (q (q (w 0x32a61ce83cc994f 0x14a2655c48f1211 0x126464e4cad8b3e 0x32c606e87c2995f) (w 0x194a659c3470ecd 0xd1c65ac5a10a7e 0x32e6092847e996f 0x32ee420855f1091)) (q (w 0x54a65ec92d169d 0x33060788cbf80e6 0x18d2661c07316e9 0x25f42404cc58d12) (w 0x1a0c31c4cc7824a 0x332e22b847e9993 0x542666c0730e2d 0x53a667c06d0236))) (q (q (w 0x156c4214cd180e6 0x534023815299a7 0xb8c53981ec99ab 0x335e2de866683db) (w 0x33662d981e30a45 0x243266dc56b1091 0x15ec3194cdd8b42 0x394078871699bf)) (q (w 0x150c1c3854499c3 0x3396285852299c7 0x1a0c673c5810c65 0x3c4039814899d3) (w 0x15dc285852099d7 0x2cf61468b3c99db 0x2aaa677c0eb0e2d 0x1a246734cf18422)))))) (q (q (q (q (q (w 0x2e161ce8b8499cf 0x338a679c4350be9 0x1c4267ac5770a16 0x2cf450d46bf8d7e) (w 0x2cf64b686790cee 0x2c9a67bc4871299 0xd645234cf980ca 0x33ee07e8b3a948f)) (q (w 0x145267ec39d08cd 0x3f46774cff8a9e 0x3406285861e99df 0x4d40ac81a50f91) (w 0x129423f87a71a07 0x341e1a388829a0b 0x1a2c347889d112a 0x22046808503110a))) (q (q (w 0x1fa423e81a30782 0xc6c41c847f023e 0x129425383e31a0a 0x341616480c50946) (w 0xcec1a386651139 0x118c39186e711ea 0x18bc3d3887d01b2 0x34261c784910912)) (q (w 0x342423f80c11a09 0x341625184a5094e 0x5843e481970fd1 0x342625184a702ba) (w 0x342e235802f08d9 0x34242528d0308fd 0x341442883190f4e 0x34260d888809a07)))) (q (q (q (w 0x1e9c6818d0d891a 0x340e68288510632 0x22040ac819d0fd1 0x341624887a7091a) (w 0x1e9c68281a70f91 0x341624684911102 0x2204687c6850a05 0x4d40ac87c9034e)) (q (w 0x128c23f80c1026e 0x6643f44d11894a 0x1cc347844c9a27 0x3c40a985030a02) (w 0xf741f18d130f92 0x19f431a4d138946 0x344c0d188809a2b 0x34443d3811f0fd2))) (q (q (w 0x341423f80c1071a 0x26ca681cd03094a 0x6c43d349b380ee 0x2efe25b8bbe9a0b) (w 0xb9c17082bf17d9 0x344e231887c9a23 0x2a8a68bc0bb0719 0x1264281446588ca)) (q (w 0x19e268cc68b1547 0xa3c0ca4d1b8bb2 0x3e468b4d1d8cf2 0x347e07b838c9a2f) (w 0xe3c1c8856b14a5 0x10ac2b58c889a43 0x349622385049a47 0x188c44c4d278d1a))))) (q (q (q (q (w 0x340e4338d031a53 0x203c041809913d1 0x159c28b49e9911e 0x34b62e886729a57) (w 0x2422697c62310cd 0x2402698c44f0916 0x2fe41e6408f811e 0x34d62eb86789a67)) (q (w 0x34de00b800d0719 0x3741674d398876 0xe442b883cc9a77 0x72c6954d3d871e) (w 0x9b40f44d2b871e 0x34e62208d389a7f 0x34f46a0cbf90c51 0x350e0348d3d8ae2))) (q (q (w 0x222228fc51f08e1 0x137c3334d458c42 0x2ec07f838c9a8f 0x352e31d89869a93) (w 0x353625585b50cc1 0x30da6a7c6e7059d 0x354e6a48d5189be 0x58c124824f16bd)) (q (w 0x19f4447880f02ce 0x27aa6a9cd531aab 0x10d444a4d57871e 0x355c44285811912) (w 0x117c38f87070e6a 0x1ce26acc54d071e 0x356441c49a19342 0x124431a86310636)))) (q (q (q (w 0xc645bf4d5b8cfa 0x34146ad885106ba 0xc646824d5b9aaa 0x357e1ae8b7f1abb) (w 0x358631d867d0cc9 0x1c8c37388f50676 0x358e1c780d908c6 0x3596697867d1131)) (q (w 0x6cc0c180830f09 0x35966b2891c9acf 0x2a1263cc63b18f1 0x2df405482830cfa) (w 0x6cc3c2807313d2 0xcac4f3817502d2 0x358c3d380f11aca 0x356c2558d5f10a2))) (q (q (w 0xe34447880f1aaa 0x34bc44c8d5310fa 0x3644b941759a06 0x34643d34973871e) (w 0x13641ae885112e6 0x25ce19d832b02ce 0x25cc49dc4d91275 0x21f40ba88811aaa)) (q (w 0x34bc44c8d031aa6 0x25ce345898682eb 0x19cc4f4c5db18bd 0x223c4a784e1001a) (w 0xcd40b386170cfa 0x340c4338175018a 0x5d61c68d2f1132 0x1ce219ac43d0a0d))))))))) (q (q (q (q (q (q (q (q (w 0x35561688d538dce 0x11fa6adc48908fd 0x343606080c71a1a 0x34343d3849108fd) (w 0x2142686c0c1018e 0xc641704d5f8632 0x359626d8c369ac7 0x22126b4c0790291)) (q (w 0x3742324d6b9446 0x5d26b7c38f1adb 0x5d669788991a1a 0x3002686c40108dd) (w 0x35c62278c370912 0x11b2686cd0d08d9 0x69c4404c019802 0x345c6b84d738f92))) (q (q (w 0xb3268bcd730f4e 0x72c5028d719aa6 0xc6441c8851068e 0x9c44281530636) (w 0x125c227846f074e 0x22640ba889d071e 0x35261c68d491a5e 0x34126b9c7710c9d)) (q (w 0x340c0ba8d171a92 0x345e4408d2f1132 0x356a6a4c3b908f9 0x226468b80c70182) (w 0xee462f4d179a5e 0x12446824d75890a 0x220469788991aef 0xcdc198867a9af3)))) (q (q (q (w 0x341448481691af7 0x108c44080c11a06 0x219c6ba8d7908fa 0x27a64f4867a9aeb) (w 0x35e643381350312 0x47c0b4833113d1 0x185468188671af2 0x32224f4cd7508ae)) (q (w 0x10d42ab871f0e0e 0x22243418895177e 0x35e621183b911fe 0x27a46bc8d770905) (w 0x220469788991aea 0x5d444e8d1710fa 0x12440d387a693d3 0x31c0aa847f0f92))) (q (q (w 0x22040d687c89aeb 0xe4452c88849af3 0x79c1b18d669afb 0x149420385bf005a) (w 0xe9423f86190a42 0x15346444d679aee 0x1c1c21a8d7d1ace 0x359e44e8bbf0e3e)) (q (w 0x359c44a8c3118bd 0x21f44408d7902ae 0x223c6ba838d001a 0x47c6824d679102) (w 0x1fa26b3c8811ace 0x27a44408d670346 0x34bc44c8d0310ce 0x34e24f4c1751a2e))))) (q (q (q (q (w 0x34e62838d17911e 0xcde19b83310ced 0x317a6b3c6850c61 0x35e63188d758aee) (w 0x34e444a8883110a 0x20e442883470d0a 0x32bc24c831b0632 0x22640ba89e9113a)) (q (w 0x340e4338d031a5e 0x18c269cc57b0c61 0x359c4f44d7d8aee 0x219a6bfcd2f1132) (w 0x134c61b4d818c4a 0x364069887d0f92 0x36044444d838196 0x35526c3c5771b0b))) (q (q (w 0x36126aacd570396 0x22146aa88390afe 0x35fc2a68d831b0e 0x340c3d38851091a) (w 0x3556697889913d2 0x22545d9806915cd 0x143c1c783910af6 0xc5c41c8c5f0a9a)) (q (w 0x1a1456986851452 0x22142468d7895cf 0x1e9c3428d5515ce 0x22640ba89e91a06) (w 0x5a20bac8671a5e 0x15423f49e988aa 0x113c2448ae788fa 0x124468288809a07)))) (q (q (q (w 0xe445294d05891a 0xeec2414d55871e 0x1a926bcc12f1aaf 0x4bc2424d7f8dce) (w 0x123434786309b07 0x18646828ae69b0b 0x36262468d669b0f 0x14926c5c5af0a45)) (q (w 0x14c2414d8d8756 0x34141df8d870a8e 0x12ac33e8be69b0f 0x1cc45118bb30a26) (w 0x21f46aa8703125a 0x15dc44a88851a06 0xe3c6c3854d0af6 0x2b9c19b89e897cf))) (q (q (w 0x12342418685025e 0x22241df8be71102 0x5d400788670c4a 0x27a62ee838482eb) (w 0x1cc415084351335 0x2f9e2df81e89337 0x361e1c780d908c5 0x22146aa8a6b1409)) (q (w 0x15fc2bb88951072 0x363e1c7854d0af6 0x18c26c8c2d90a45 0x146e4828ca10a36) (w 0x24163398c6b0ced 0x3502650c0cb059d 0x34a2690cd210ad6 0x25420bac86702ea)))))) (q (q (q (q (q (w 0x113c2458d9381ea 0x365e30a86649b2b 0x19a26ccc61515cd 0x134c2364d9b9656) (w 0x345e0098d169b3b 0x34da6cfc45308d9 0x223c68b4d378026 0x223c69b4d178876)) (q (w 0x368613f860c9a6f 0x17126abc1231aad 0x142c2924da384e6 0x1c8639084629b4b) (w 0x19042544da7871e 0x35be1a88d6e9b53 0x22726d5c3191939 0xc6431a4d6f9ade))) (q (q (w 0x28761a48a1c9b5b 0x22626d7c4d70a01 0x317a6d8cd2f0d0a 0x36c42834db38af6) (w 0x317e2bf8c5e9b63 0x10e42f94db59072 0x9c42e24db7854a 0x21f44ee87c89b73)) (q (w 0xe4425584c3098e 0x343c44c49dd871e 0x10ac03489dd1a5e 0x115457349dd9b62) (w 0x36f6074838c9b77 0x130c2288d0b08da 0x18d46b78d5e9b7f 0x12ac26384fb0f92)))) (q (q (q (w 0x11540ba8da89abf 0x36ec6df887d1abe 0x34bc44c89dd0f4e 0x22226b7c6471b62) (w 0x88c31281f10a96 0x19c1e5870b0da2 0x22543c2856f0546 0x345c21e841f083a)) (q (w 0xe3c1c88d6f1a6e 0x35be6d8842b10ce 0x7c44448aab1765 0x1b4439882230c4a) (w 0x19c1e5870b0e06 0x22543c2856f0546 0x34dc68b843d083a 0x191c215838f0722))) (q (q (w 0x357c4ee87a69b7f 0x186425484c310fa 0x191c0ba8d6f0c26 0x34bc44c8db11b7e) (w 0x2aac6b549dd90ce 0x88c31281f11112 0x1c2c38186d1125a 0x1e1415180670796)) (q (w 0x345c21e841d112a 0x1344262887d1a6e 0x10ac1c783910956 0x357e34586310a9a) (w 0x2aac2a586131115 0x88c31281f11112 0x19c1e5870b0da2 0x107444a87850546))))) (q (q (q (q (w 0x34dc68b843d083e 0x1a2c215838f0722 0x18f422a84a88f0b 0x15346af87851a2f) (w 0x36c40ba88670c62 0x22644ee889d0d16 0x317c31841759a5e 0x20e44338d2f1132)) (q (w 0x15fc31b417582ea 0x226434281748f0b 0x287c64441759a5e 0x317e4d386f293bb) (w 0x5d46afc3fb0a05 0x34bc44c86851b62 0x5d66978899091a 0x34be0ba8d5d1101))) (q (q (w 0x34166978d050c69 0x221450289dd0e6d 0x21446c088890aee 0x10d42a6838f1a0a) (w 0x32624eec1751102 0x27746da4d058636 0xa842f949dd90ce 0x27746bb86309a5f)) (q (w 0x194a4eec1751102 0x35d45d94d5d868e 0x153464487030e62 0x34260ba8d089767) (w 0xdb41b881c501c5 0xb341678bbf035a 0x1bdc373892d0716 0x15bc644870b0e06)))) (q (q (q (w 0x18dc18d88390542 0x1e9c4c48851068e 0x22344058d771a12 0x5d444080030002) (w 0x10d443386471766 0xb9a000c1751102 0x278c1d5865d005e 0x77454385250a46)) (q (w 0x19f444e4003862e 0x36f2000c9dd0002 0x320444a40e381f2 0x36cc43341758002) (w 0x12440ba8001112a 0x111404580b28003 0x18ec1ae8b1882eb 0x468487a69017))) (q (q (w 0x223633f8c788003 0x16324eec67f180d 0x1dc1c64bb38432 0xf0423e4c0780e2) (w 0x3ec245894c98f3 0x219c0008d289913 0x219e22a847e8003 0x255a684c0fb1a25)) (q (w 0x8fc18183050582 0x20e4103830f047a 0x223c2ad85711112 0x4944924d138002) (w 0xb40a54d298002 0x115c1c685251ad7 0x494241847f077e 0x226431088890a16))))))) (q (q (q (q (q (q (w 0xc0a1c6c0011596 0x34f441c4d6f8576 0x35d60008d3d861e 0xe3c1c88d410799) (w 0x301c16183029aef 0x15c44448839040e 0x35d46bb8d818ab6 0x35d602d8001024a)) (q (w 0x35dc6c0cd810001 0x22641c6805b024a 0x16c69e80011596 0x45658899071a) (w 0x149469f8520871b 0x342269fc6191a7b 0x8f2684c38f0196 0x32e40004db1840e))) (q (q (w 0x187457084829b67 0x4946d9cdb315da 0x440785851616 0x14ec4be4db5871a) (w 0x1884444847f0906 0x5426dec001024a 0x36f41c64dbf80b6 0x26dacdb51132)) (q (w 0x32c0a54dbd824a 0xd1c6bb8da700b6 0x348c2834da78a9a 0x1d7c4408a1f0d02) (w 0x15d444a86291a42 0x22742a686211112 0x226418588511b4e 0x21f2691c0010626)))) (q (q (q (w 0x36d41c68d231a52 0x12441c6c001024a 0x203c4b6877c9a47 0x1482694c001111e) (w 0x348444a4da784da 0x369c29485b31b6b 0x2272694c50b1a52 0x15145df82f31796)) (q (w 0x22543ab85d1125a 0x344c6948d210c52 0x142c6de80011aea 0x122c43e86211112) (w 0x22641c6848f1102 0x15d46da4d219a46 0x222424788811a42 0xe3469188990c42))) (q (q (w 0x34860658148871b 0x118a689cd811a25 0x1982690c92d1a42 0x348e31d85af0cfe) (w 0x2efc6aa889d112a 0x35161038d449a53 0x18ca6bac4970c69 0x1a0c3194d818d12)) (q (w 0x18a26dac57b1b4f 0x159c69587310eae 0xc3c42888991072 0x46e0c30b0626) (w 0x371624589cc9b87 0x3714071804b02a1 0x494245844f0902 0xe344428dc30002))))) (q (q (q (q (w 0x199c4f387c881c7 0x12ac25c889d0b3e 0x1cc46428bbf0a26 0xe3c447880f125a) (w 0x25ac3e44dc590fa 0x12e4065889d10a2 0x32142318bbf1a56 0x18a43ab892d0e62)) (q (w 0x159443e8001071e 0x1f246a288388f93 0x34843ab496b8002 0xb0c6038629177f) (w 0x1f244b588390606 0x159443e8001071e 0x370c000812501c6 0xf023e4c38d110a))) (q (q (w 0x187423f496b80ae 0x124400081250602 0x331425b889c980f 0x363c41c858b1ab2) (w 0x32141178150990b 0x124400081250c6e 0x22146e187c91132 0x347c525422f871a)) (q (w 0x49410282291996 0x162a642c4910002 0x37143814cc58d06 0x2c1c44a86151aaa) (w 0x21446428cc50af6 0x18d431b822f0a9a 0x124400082f9050a 0x1f2444c887d180e)))) (q (q (q (w 0x8be1c688851b86 0x8bc17cc97d08fd 0x22146e18001024a 0x1f2444c8491071a) (w 0x32bc44040e381c6 0x8be000831301c6 0x22641c685651109 0xa7c11247c9845e)) (q (w 0x4946df8d76912b 0x1f2411788990002 0x38c2478880980f 0x72c6b84c07980e) (w 0xc3c41c83471a56 0x8bc44c8001180e 0x1982603c38d110a 0x34dc4b684d50b82))) (q (q (w 0x1a041dc84551386 0x123c31d847f0906 0x203c3108889024a 0x38c4408001111e) (w 0x11aa071c22f1132 0x38c44e488989a2 0x81c18140e3980e 0x227607d82e2911f)) (q (w 0x342428b81c305c5 0x18a43ab892d0e62 0x22141178899071e 0x214418582bb071a) (w 0x38e3e4800101c6 0x8be013802f029d 0xe36024804b198d 0x2d0a3e4c48b1249)))))) (q (q (q (q (q (w 0x15346894c0794e6 0x33161a38ca0990b 0x342631d86810ced 0x4689c1250f91) (w 0x34862bd8d809a3f 0x2c2c56585851b65 0x494248822f075e 0x468f80e3101e)) (q (w 0x18a402d8bbe9a57 0x22641c78c851aee 0x49468f887d1a56 0x39c1714bbf8002) (w 0x37045df4c8583ba 0xfe469b4d2b8002 0x11fc56a850108aa 0x12ac071848f0906))) (q (q (w 0xe3c3ab892d08be 0x18a468f887d1b7a 0x418988991102 0x1b0c0fe40e3977e) (w 0x1d7c50f8d288d87 0x24b41c7845f0956 0xc4c44c86290eae 0x21f40718bbf0002)) (q (w 0x38e69588851a3e 0x38a135c26b03d1 0xc3c44c88390ae2 0x38e0008bbf0626) (w 0x275a1c7c381060d 0xb9243ec30903ba 0x350c3d3488586ba 0x10ec2e34bbf81c6)))) (q (q (q (w 0x1ca22e3c68707b2 0x22a4009800d002e 0x2e361bd8b8c9a3f 0xaac12b8a1b14ae) (w 0x3dc3944d298562 0xefc6394d2b81ce 0x24e269bc48308fe 0x5f249cc3bf012a)) (q (w 0x18c26a1c4d70116 0xc40f44d458926 0x148c29082691aab 0x250433086131ab3) (w 0x24c26b8c6890b5e 0x4041714d778a16 0x1de26c7c2bb061a 0x26ea6d9c1b30346))) (q (q (w 0x279c60e4dbd8362 0x37c34f4c1d84ae 0x19f433b4dbf81a2 0x18a26e0c63b0706) (w 0x5c3aa4dc38ad6 0x37163da800d0026 0x1a8622980ef0d41 0x59a68bc4c51a2d)) (q (w 0x15ac4674dc78662 0x25b45424dc98ab6 0x373619382569b97 0x373e332866104e2) (w 0x316646b800d18b1 0x29ca6e8cdc7031d 0xab411d4dd381ee 0x120a6eac07503ae))))) (q (q (q (q (w 0x149a6ebc125091e 0x7941d28dd98b7e 0x20ac3208a1b18b2 0x35de2bc8d769bb7) (w 0x178a130c2610ca5 0xb326eec28f084e 0x23e44ac834f04c2 0x914127836284c3)) (q (w 0x274e0db89d29bbf 0x24246678b0918e5 0xf42639c491023e 0x1e43ff4de19442) (w 0x378e15282a10ef6 0x274a6f2c0cb0299 0x200c3ff821d135e 0x6dc0dc83190636))) (q (q (w 0x8742488de4843b 0x1a0c414805b1bc6 0x2e4210ec67d1062 0x18bc0a449af8ade) (w 0x876065821d0296 0x1f7c34281a3102d 0x4944034de3823e 0x8766f1821c9bcf)) (q (w 0x2e426f1c48d1939 0x81c17f4de98542 0x1c4c07b8b3a9bd7 0x37b615d8121022e) (w 0x299a6f7c1a50f7d 0xc346f14df1925a 0x8a44b682fe9be7 0x37de0d888169beb)))) (q (q (q (w 0xe6c2944df99be6 0x2d6c0d187de9bf7 0x205a6fecdf90f3a 0x1e741868dfd195e) (w 0x29b45d84df99bf2 0x206c15085a11722 0x15342bf85770ffe 0x16844788bb09bfb)) (q (w 0x49424048f19036 0x2bae5838aea9bff 0x301a4a2c1331289 0x2c1e389812b01de) (w 0xaec41181b5128a 0x29cc6fa4c078612 0xaec41181b505c6 0x6643ef4df58612))) (q (q (w 0x207a700c303025a 0x38161088e038c42 0xaec08087bf1c02 0x2d2a700cdf9105a) (w 0x38045398b4312da 0x2c1c15d8823036a 0x2c1e15d8823036a 0x1e745a5cb9517ad)) (q (w 0x2c1c703c30b1c03 0x20b42a68c070ffe 0x27c2583c8131bf2 0x83412b8a1b089e) (w 0x25b42c682ff0a6a 0x208c0da8a731676 0x40c6fa8df90576 0x1ffc7038813160e)))))))) (q (q (q (q (q (q (q (w 0x204c58381031bea 0x14d66fc882d0a9a 0xc241858e010ffd 0x2c1e6fc882d0a9a) (w 0x1c4a5cbc2a1172d 0x321418180f7040a 0x21f615d8ded10fa 0x81c603c1250605)) (q (w 0x15f470145898b12 0x2c1c15d887d0b12 0x145a2c4cdf9105a 0x37b60db887d873a) (w 0x1e7461d819b0fbd 0x162658382bb0b12 0x206c41485751c05 0x1cc45c88ded0542))) (q (q (w 0x18a43b087570da2 0x20b42a685890ffe 0x206a29ac5351bf2 0x18a441645899bda) (w 0x2c1e2e48dca8fbf 0x37d607380f70e25 0xc0c703c2071c05 0x37e441683090576)) (q (w 0x76c011823c9c13 0x8f40ea896c9c17 0xbf47058713008e 0xc2429a8823036a) (w 0x381c17f42fd8172 0x20b415d8e0905fa 0x1c4a17ec3091bf2 0xbf4181812b1246)))) (q (q (q (w 0x381c15d8309128a 0x2ba217ecdf9105a 0x15c43ff4535841a 0x37e441682fd1247) (w 0x20b47028df495d3 0xc2c15d83031bf2 0x1b44110805b0292 0x37e441686290ec2)) (q (w 0x1ffc57481b70372 0x6e6092830b05fa 0x38026fac2a11051 0x1ffc6fc882d0372) (w 0x20b20dccae905fa 0x15b46f442fd993e 0xc64311882c95d3 0x201a6fcc1b9100e))) (q (q (w 0x38160dc8e018c46 0xb8a17ecdf905fa 0x5c3894df98c3a 0x37ba389c00d0026) (w 0xbf43ce863b12e6 0x207a17ece05105a 0x29fa6f7c8070c4a 0x6c43ce4e0983c6)) (q (w 0x382a706c3191c17 0x383417e88171932 0xc8217ec2fd102e 0x17445424e0d8432) (w 0x3816702882c9c1f 0x1bc49c42fd85fa 0x187c29e84849273 0x37a66f487fe8a7b))))) (q (q (q (q (w 0xbf4311867d1059 0x37da17ec1b9100e 0x32244094e118d0a 0x153447884ab096e) (w 0xc6424886371616 0x205c4148e110f3a 0xbf441886850d06 0x6e44038625103e)) (q (w 0x384e18c8c9891e3 0x20a270ac8f11c16 0x1234318857b1bfa 0x207c4788e15102e) (w 0x20c40dc88070c4a 0x1b344f641b985fa 0x23c620183aa85fb 0x37f633d86150909))) (q (q (w 0x18ca70ac61508fd 0xc546b44e178d0a 0x2f863438be09c33 0x274a0dcc1b91c09) (w 0x38160dc880312b2 0x206c5d885a11051 0x386e2a685850b0e 0x38760dc89d31005)) (q (w 0x208c26e84cb0e25 0x145c1cd846e8e27 0x323a70fc1b71036 0x1b9c70e4e218ba2) (w 0xc4431b4e238ec2 0x25e619d89789c4b 0x389e20582730b85 0x1e72714c9671445)))) (q (q (q (w 0x6dc54182d1043a 0x327a715c1b91006 0x13643324c9f8626 0xb3406e833b0f7e) (w 0x6e440181b705a2 0x37d66fa8b909c5b 0x29c2717c4df0cc9 0x365c5a64a71854e)) (q (w 0x1efa6cbc49509a2 0xcec6cb80f5068a 0x2ec26cbc1b91006 0x2c425d8c81b0abe) (w 0x1b344d74b118582 0xbf43714e318dc6 0x38862bd8e2085fb 0x12342488e0b102d))) (q (q (w 0x15342c085889c17 0x1b8c39a8e0b0c62 0xc4c2bd8dee9c67 0x1e742488c990c62) (w 0x6e44018e331506 0xd1c25b8d729bdf 0x38ac41888170dce 0x200c6f786890d1e)) (q (w 0x18944034d738372 0x2f5c3ce83131bdf 0x1efa719c6e30d9a 0x20c41a280cb12a2) (w 0x38cc4e982cd05a2 0x285c2a6857b103e 0x200c0db86831712 0x204c244844f0372)))))) (q (q (q (q (q (w 0x161c6404e339ae6 0x204c2448e330ffe 0x37845eb4d739ae6 0x134c40b843500d2) (w 0x11bc23687bf0736 0x6e440180cb01a6 0x12242278d731052 0x6dc50b82d10a9a)) (q (w 0x20c433e81b91006 0x35cc6fa4bd79c3a 0x15bc5eb86e30d9a 0x285a5ebcd731052) (w 0x354c70d4de19c22 0x37d633e88311c3a 0x37d45c483111bdd 0x1ffc6f0857f103e))) (q (q (w 0x19f46824bd797ae 0x37be5eb879d1bc3 0x37d636686e30599 0x1ffc15083451722) (w 0x6dc6c987bf1bde 0x35cc41481b91006 0x2f5c3ce8489089e 0x38744184def8a9a)) (q (w 0x386c6f44e119bde 0x1b2470886e30e6a 0x15346b988291c0a 0x1efa6f4cdef1062) (w 0xb4c41883451b26 0x6e440181b71c3a 0x1ffc1508e31089e 0x285c559831b043a)))) (q (q (q (w 0x12245eb879d1bd2 0x26ba10ecd731052 0x1b346b988290542 0x283440b49af8dc6) (w 0x36433e86851062 0x18c431b831b0f3a 0x87440981b91006 0x1622506c9af0ffe)) (q (w 0x874409854d0b0a 0x16247058a0c8b13 0x1b8c39a89af0ffe 0x87471588128b13) (w 0x2a0c40149af8b12 0x162410e88130372 0x1d4c6798816941b 0x30f43688e2d0b3e))) (q (q (w 0xb345c8833b0c76 0x6dc68287ff0542 0x8744098d731052 0x15342c481b91006) (w 0x876506879d135e 0x200c10e89d31061 0x18c210ec5890372 0x28343ce8491135e)) (q (w 0x15946f6421d843a 0x379a2c4c21d105a 0x26be10e882d0c46 0x274e10e8dc31059) (w 0x1d843efc21d0fbd 0x283610e882d0ad6 0x365c4098e151c59 0x6e440181b7059a))))) (q (q (q (q (w 0x52c1d88ab09723 0x274c3af8a1f0906 0x32c5c88817086a 0x283437389af05a2) (w 0x15ac0dc8803036e 0x20a4506c21d105a 0x18845e4881e9563 0x2ac45c8c21d105a)) (q (w 0x1cc43ab89d29563 0x16f458385ee9793 0xb3419d89370b3e 0x1d843ae86e70e9e) (w 0x2f242c4881b13a6 0x2e44414856b086a 0x208c0da8623100e 0x200c10e882d036e))) (q (q (w 0x204c24788170372 0xeaa558cab10916 0x38bc4094b078062 0x6dc1668a830676) (w 0x372a5e4c1b91006 0x2ec441485b70ba2 0x20b441181b50b3e 0x177429a4bb1843a)) (q (w 0x19945d889e717af 0x6d426f8bb18cc2 0x207c31188071046 0x2f2437187350c42) (w 0x1e7410e882d0c76 0x6d45d84cf39562 0x12ac310881f1046 0x6e440180d908c2)))) (q (q (q (w 0x1b944b88cf31026 0x18ec5e486e30e6a 0x8744168623100e 0x20b20dacab10f3a) (w 0x19a2411c21d0aca 0x2de440d4bb18b6e 0x274c5c888289793 0x6dc16889590eae)) (q (w 0x200c0da87bf01a6 0x6d6558879d0372 0x2ac64ac87570fbd 0x6e440181b705a2) (w 0x1622679c1b50a9a 0x122c40989d317b2 0x6d42bc881b141a 0x16245cb87fe8b13))) (q (q (w 0x20a42a6821d105a 0x15e440d4589836a 0x2d2c39887ff0a2e 0x2f941cd87df0eae) (w 0x3643df881309be 0x32c2c4879d01a6 0x87441681b719e6 0x6d42a681b91006)) (q (w 0x6d610e882d1c06 0x6d22c4c4d51b35 0x111c28341b59722 0x113c2438b4c8fbf) (w 0x6d60da8830941b 0x208c40d8b791245 0x188c3108807103e 0x1d5c10e882d0c52))))))) (q (q (q (q (q (q (w 0x208e0da8e1d12b2 0x370a491c5711695 0x20a470e89590eae 0x87441681b51046) (w 0x207c5e48828836b 0x18842b58565100e 0x87441686290c46 0x387433f8830903f)) (q (w 0x20b42b58829036a 0x121c6fb4823843a 0x1d843738a831026 0x20b449187ff103e) (w 0x2d2e0dc8803043a 0x1e40a4830f1c01 0x2ba43ff81b30ef6 0x1b4437382d10196))) (q (q (w 0x6dc41489d30ec2 0x6e4401821d105a 0x19fc40b879d135e 0x2d2c3ce848f036a) (w 0x20b47118628836b 0x207a3bdc831043a 0x1ffc40bc9590eae 0x1dec411c5711046)) (q (w 0x6d60da821d105a 0x20b428785651c3d 0x1dee22781b5043a 0x35dc23683b90e25) (w 0x113c0da877b1036 0xc3c703897c8e27 0x1dee10e882d024a 0x1e7440bc8171505)))) (q (q (q (w 0x200c22788130ef6 0x205c401477b8372 0x1c4c3df48178372 0x1cc416880cb01a6) (w 0x207c3b087570dce 0x204c0dc8803036e 0x8744168e03102e 0x1c4c65c879c8e27)) (q (w 0x20b470081b50ef6 0x208c4164713843a 0x1efe558877b843a 0x248c3ce81250295) (w 0x1d843688bd300b6 0x1efc16880cb0c52 0x6dc31188070ef6 0x20b438987ff036a))) (q (q (w 0x6d60dc8803043a 0x368a071c0e30f4d 0x113c6ad41b78816 0x8766c380e28373) (w 0x34aa389c67f1c1d 0x1a1c5b3477b81f6 0x1e9e33f880a8f3b 0x32123dfc12f1271)) (q (w 0xc6455947ff862a 0x1be62b086f89007 0x171a403c63b18dd 0x1a045b445c787ca) (w 0x204e2b48ba89017 0x376a3a0c5930e81 0x15845d248178c26 0xe2c280029037))))) (q (q (q (q (w 0x20240fc67d1885 0x1ffa03fc07f000e 0x114c6114081857e 0x201e33e88068fff) (w 0x302a411c5811ae1 0x12d41eb4829897a 0x185428f44b5895a 0x137c332866917be)) (q (w 0x11c228fc10106ba 0x2f7c3348615173e 0x137c080835d129e 0x20c62b88cd2905b) (w 0x60a491c0691381 0x26be33489399c4e 0x26fa0e7c1cf05a1 0x1a1c69242d18d02))) (q (q (w 0x274e18886329383 0x253e31e84cd129d 0x18d2541c4030cd1 0x10045834ab1861a) (w 0x2c1e2c389d295d3 0x1476018851d0759 0x1f7a5a5c8c317e5 0x13644d747df891e)) (q (w 0x2da60818c5a96cf 0x117a5c8c4550909 0x9e42e74b97895e 0x1a4c35880e0973f) (w 0x96c0e940e1836a 0x1ac607b8cbe8d27 0x2e9608c80e70299 0x2ea62b585651189)))) (q (q (q (w 0x19ea5e4c66b0c3d 0x166456c4bd38bba 0x19242304ad98a96 0x2f6626c86668c93) (w 0x2fce22084d70a09 0x3732605c4871111 0x5f40bf828b04de 0x120a137c191031e)) (q (w 0x120a145c05300ae 0x32611c0470096 0x2f02621c443087a 0x1a243184c5b8d02) (w 0x7d60da81f498df 0x1a7a002c1b50009 0x6d434c469f836a 0x1a760da869c8d33))) (q (q (w 0x1b6a36cc1b50db1 0x6d436b46db836a 0x1a5e0da86968daf 0x250a121c1b50485) (w 0x6d46084943836a 0x2e2e0da8b8a9823 0x1c5a0dac1b51b7d 0x16147124c8581da)) (q (w 0x122424587b899a7 0x34ae24887aa99e7 0x226a583c689160d 0x34aa6adc0e501e2) (w 0xc0a695c62719e6 0x15e42a24d7191fa 0x8da6b9c50b040e 0x98c3054d8780f2)))))) (q (q (q (q (q (w 0x123464d4d9384da 0x366e21a85f29b2f 0x5c00680130ec5 0x13346e24da3916e) (w 0x4ac23f4dbf89c2 0x10045414dcd88ae 0x36406987cc9507 0x9cc13881829bb7)) (q (w 0x29060de8a409bcf 0x59a6f4c30b167d 0x52a063c0c7094a 0x120a0b3c1231846) (w 0xd826f6cd370782 0x28fa1b0c245049e 0xefc2a34def8612 0x2dc0704df78412))) (q (q (w 0xc040ff89de816f 0xc2c59d49df860a 0x25b433d4e0181ee 0x101c1fe85009c07) (w 0x34ee1a28d3a9c0b 0x152a703cc490019 0x15d42a24e0b83e2 0x38460e582249c1f)) (q (w 0x386e2a280570a85 0x1ed270ec59b0b32 0xefc6c14e1f81e6 0x54405c81529b07) (w 0x389e27181829c47 0x4ea715c0d90275 0x31e2716c7610d76 0x250a717cd03089e)))) (q (q (q (w 0x268428a4e318b4e 0x268607c81528a2b 0x37d60e58df50449 0x35562918d550a41) (w 0x38ce2cd85970496 0x230a71ac0f10291 0x4940a84e37873a 0x111c34386069c73)) (q (w 0xadc303c5970b32 0x38ee128824b056a 0x38f61c081a30fed 0x84c2cc859d0cf6) (w 0x166c2cc85451c3a 0x38ee71d88b704a2 0x2ee01780bb0729 0x52c07880e50729))) (q (q (w 0x39060d687d69c7f 0xadc71d86031891 0x88a71dc2510496 0x21d25cac069172a) (w 0x34c43fb4e438c46 0x39160d881a30f6a 0x15fc723c62911b5 0x391445b4e498a9a)) (q (w 0x15141038e429c8b 0x166467188db1c76 0xe047214e4b8b36 0x1d7c7244e4d8cf6) (w 0x2b641d883c7143e 0x230c46b839d086a 0x15342bc857d045a 0x92c72288a91c96))))) (q (q (q (q (w 0x38ec2cd8255104e 0x16645bb422d916e 0x387c3eb4b778b36 0x39165bb8e429c3f) (w 0xd1446f8bd90fad 0x15fc6474e49868e 0x166c2cc862311b6 0x113c6054e4b9c76)) (q (w 0x13442278d0a9817 0x1fdc0cd87b49c9f 0x392c43a8131024a 0x1a8c19d8e489ca3) (w 0x1ed46e180d90eae 0x121c247885f1152 0x394444782f90576 0x81c11685970b3a))) (q (q (w 0x235c2bf88db0466 0x392c43a8b770afa 0x6c445b422d9c76 0x392631088cc9c77) (w 0x167433d4e4b845a 0xaec17f4e518b32 0x395631288749ca7 0xc6c0d18c730fed)) (q (w 0x1a0c15c81b10f6a 0x944413824b1892 0x19ca72bce4b11b6 0x22dc2cc859d0d0a) (w 0x392c46d8e571cb3 0xcf41a186da9caf 0xb8c07983669cb7 0xe744f54e5d85be)))) (q (q (q (w 0x44e002811293d7 0x38f41168e551199 0x38f62cc859d0cea 0x22dc72588db0d06) (w 0x395c15a82b70c0e 0x236a15ac2510496 0x6b470f46078c42 0x392e072870e9c3f)) (q (w 0x388c66789b30e1d 0x39408a8d689367 0x5240b7818e9caf 0x397e04a811b0156) (w 0x5f40bd865f0d21 0x3c46b481870c56 0x397c38789610106 0x1f5c4d984491cae))) (q (q (w 0x68c0d687b50fee 0x13cc1f283df0362 0xae415b82350466 0x38f4301824b04a2) (w 0x12bc3254233856a 0x23343428606846b 0x312411988b7045a 0x8ce08f8482845b)) (q (w 0x250a15ac6db0e91 0x6c470f46038b9a 0xe040cd87f68c0f 0xc4c3da859d0cea) (w 0x166455c462b8b32 0x151470e82129367 0x26ce4d988de9ad3 0x166c12885991ad1)))))))))) (q (q (q (q (w 0x282450b88a89ad3 0xc5c42f831b0f6a 0x2b4c45b49b39366 0x35a463149b39366) (w 0x18cc31588751366 0x21d61ce89f68c57 0x233455483131ca9 0x26ce2cd859919c6)) (q (w 0x18ac4d98685116d 0x18ac3428e3a9367 0x11aa315c9b30f6a 0x36435149b3875a) (w 0x144c53583c693ef 0x1ed44138c7294d7 0x1e440d187f70362 0xe7411348278366))) (q (q (w 0x209e4138e589553 0x2b4e08f8b091a6d 0x18ac413862d1891 0x209e02883c08c57) (w 0x144a631cbf9079d 0x1402639c5171916 0x35a62698c8b890e 0x1cf270ec39d172d)) (q (w 0x1a746084e1f8d2e 0x71c14c82249823 0x38ee03483d0838f 0x38f636b81f70d31) (w 0xe2a72ac2a10be9 0x39343fb4e578542 0x236c2cc859d0336 0x29523dac7b50c56)))) (q (q (q (w 0x16b252ac5990b3a 0xc2447445ad87e2 0x31263408c489c9b 0x149a14ec29d0715) (w 0x6522cdc59b0b2e 0x308c3874e599586 0x397e3da81511612 0x1832730c02702a5)) (q (w 0x235c3c88687088e 0x165c2cc82a1053e 0x373472f4599845a 0x1ed4247830b024a) (w 0x397e31588db1c86 0x1664731c97b0715 0x16661a3862b11b6 0x1874187888f1c91))) (q (q (w 0x18ac46d812508fe 0x397c42f8599108e 0x39441b587b5091e 0x236c7218c4911be) (w 0x236a2ccc8b70c56 0x22de2cc862b0ae2 0x1664315855b11b5 0x22dc722884691bf)) (q (w 0x237c466862b11b6 0x38d22ccc5990a9a 0x2e4c38748b780ee 0x1f5c3c8804900e6) (w 0x6cc30381490fee 0x16643da81a3035a 0x181e15d830b0606 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,77682819084263437972709545),(2,1769950938648330244),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(15,107598382910851807147368453),(16,936845489248256133),(48,89464348029139843910148101),(63,92369178460297),(64,1031423831812808851),(71,544759511306613043529272934533),(86,136904701436071),(91,163423802254450953630540414980),(93,7342691439533838475398),(98,100067639189659),(99,116010960257179),(112,163423802254450952530827460612),(113,548888),(137,19948382936384840604368900),(174,1126020867819806867),(179,118757524668551),(186,8892253978219175354504),(218,15089819494550180372486),(219,138554573168781),(220,16711852182),(227,10920940921525658525704),(231,1387164214124249093),(232,10773132750418941878276),(233,10773348927599370608644),(244,810742502202318980),(245,1026919682631073957),(246,68915560935102388437680260),(247,1026919682362613892),(250,2150190453584585897409895756611588),(254,10847144912193109417990),(265,819750800968704134),(266,1035923583082487942),(267,1035927981531652230),(270,186922681524277),(275,1896074823731028036),(278,1925297),(279,7969880750134456926341),(281,118760544657561),(282,1711436585126027349),(289,1769972931565568044),(304,1878069770264682541),(309,810740302977540228),(311,579422435283098011802044383380),(317,128452426897000134244352014),(325,14496882823),(328,71937838568131166416920721),(334,1441214007326769197),(346,1652879341253935148),(355,837769598330101906),(360,16980492513),(380,972878686864064662),(382,11400596770701426606105),(402,1860020734991491098),(406,1135045107491635356),(410,1153045214162182289),(411,17181401243),(432,103915929854108),(434,138551150149788),(436,8560320698774472663204),(451,1121523314164293729),(454,7969822202789545189511),(455,824256599485046934),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(468,125358554316997),(469,116561924366468),(470,125358017388676),(471,125358554259588),(475,1468229558850871302),(480,126457663250566),(491,15053020595190753755202),(493,923326993851793540),(496,932334193106534532),(499,986377388634980484),(501,119860593524899),(511,72543814246061062355009672),(525,124825649582289029129879566),(562,3394583752918306299924),(570,68725181423645),(602,123314344747336099095494722),(627,1135030266232471708),(630,7600774715381550022790),(646,15436906723),(648,61150491679154695724429164440912732168),(650,32644834507252272699064356),(653,5192923331458787924176897320853652),(654,128106796458149),(655,9445872502353392214173),(666,8781695141208258961583),(670,9224448524173404684438),(671,1715930838636208196),(708,9445872500154570481852),(716,1925216),(717,129207985799332),(724,13429734148748914294828),(725,13429788193594314162220),(726,13429788191944442781740),(737,1080994217999302828),(738,1135039063399170220),(739,9298244508218461790415),(743,1648378493358686254),(753,1080995317645164718),(767,5213203265182545509298726564601992),(769,18777597050402363529304283675741339692),(771,1058446529893965974),(789,2040043),(804,12544348980005004877844),(841,10773348927599706152964),(842,4612172464368527114300),(843,1751958533056086060),(844,1787965337157812228),(845,68725651185684),(846,1823994134176776196),(847,1842008532686258180),(848,959366236768223379),(849,229252201357332),(850,1387177410411536409),(851,846777897163399315),(852,116558702321748),(853,11843318661460032880688),(856,7969822201690033627269),(857,6715303975492518330420),(860,3514649),(861,3547417),(863,10810269458237556883522),(865,14647174191377277050886),(867,2548009),(869,3449129),(870,3481897),(871,563009333223923780),(872,3547433),(873,14352044320389790793794),(874,14499618272979467206722),(875,1783483730447679532),(876,1819512527466643500),(877,1842030525603495980),(878,14794766178158820032578),(879,563012082607030357),(880,9187334333253817720985),(883,3547445),(884,139104932921497),(886,14942340130748496445506),(891,3547457),(892,1657393389933207569),(893,3187015),(895,3252551),(898,3023177),(899,3481929),(900,563012082606972957),(902,3187055),(903,129202415255684),(904,14610298737421724516418),(905,139104396042430),(906,80273342496875),(907,756685010740740136),(908,1026900988382969956),(909,229254349103124),(910,4612194980716322463769),(912,382843355748802580),(916,954843394345042004),(918,3514721),(919,1134987379439861884),(920,3416421),(921,196271215050812),(922,3481957),(928,307042076661112988414421516332),(929,1080944183911415920),(931,819735405523927094),(935,3481969),(936,1035908187637710950),(938,684627416702812184),(940,3449209),(941,508966136084504593),(945,1008886589873487968),(946,810728206269186100),(947,1711436585461653564),(948,187475121897532),(953,657604719426961424),(957,815235655193903188),(958,70730683699002957085638806),(962,1121523315305283753),(963,1031448572636463213),(974,1085491220020134095),(979,1139543212245295261),(980,940903649198873063455611125820),(986,1925272),(991,1040424433326628999),(996,14295441558),(997,107598382910851808959569961),(1007,1153054010858741905),(1013,711649014467035166),(1023,1026939476591943827),(1025,1121523864859746457),(1027,139104932700348),(1029,76473413554725100480798930),(1030,1387164214594281513),(1032,138548934582325),(1033,12101519022650443505689),(1035,75868950649410937341124720),(1037,4612194980715181514760),(1039,15385724105081305604164),(1041,76473745654667421699965096),(1043,126457663250575),(1044,1711436583582441549),(1046,9445872501803636400285),(1048,126455112474729),(1053,1878056573977665577),(1065,1117012568181407864),(1075,14698610838),(1076,9150409303414520447096),(1082,180876441518165),(1086,1603338648727232548),(1087,563009331076177956),(1089,4612194980714644938793),(1090,9334867750697129189524),(1091,77380144857964065217847501),(1092,9335065929974743187652),(1093,77380587633869427754893516),(1094,139104395583647),(1095,8523224525002509721750),(1096,633901773527669425848832401556),(1097,70728949673531531723030678),(1098,10920940888539705516040),(1099,7859069664260307075112),(1101,1116972980930379896),(1102,7859141737249454194841),(1103,1153060605311500446),(1115,6789163013784072274053),(1139,828761848849604741),(1140,855785096552554646),(1141,6936804533563372576901),(1142,779213455781740692),(1143,563009333223923732),(1144,130306356584580),(1145,3023205),(1146,1387155418501259289),(1147,3383607),(1148,3416445),(1149,131401304367238),(1150,1071984270166614182),(1151,17181819091),(1152,66498963570875804693971084),(1153,562996686692261908),(1154,1153058959668330702),(1155,140754468831452),(1156,118761349963929),(1157,6936791010669057171596),(1158,37783101313563760603562032),(1159,37783101322573159686963280),(1160,1387141674135953433),(1161,169328347684889),(1162,1035932930072174726),(1163,139104932954332),(1164,3121473),(1165,13540387581146570522690),(1166,140754468700348),(1167,833250051756556328),(1168,139104932921560),(1169,83572547723273),(1170,14497259670),(1171,972876485625544756),(1172,828762947891486870),(1173,828762948696793238),(1174,3416405),(1175,9335137996365948010692),(1176,8560329705973257527465),(1177,2629941),(1178,3449173),(1179,140754468831420),(1180,72544293960510362747117716),(1181,139103321948317),(1182,9334908288592877338778),(1183,689132662241525788),(1184,9445872508951536042172),(1185,262470492037476332793191841836),(1186,828762948696875143),(1187,855771350912123027),(1188,123155772080153),(1189,6936804533563641110676),(1190,120960776315028),(1191,1153060607526084765),(1192,9335025395928627650708),(1193,623979512796944334466520883333),(1194,833250047327371304),(1195,1053947328648847525),(1196,3416373),(1197,833250050884157480),(1198,9445872508950931939516),(1199,9445872508949925167261),(1200,7674552683927042113669),(1201,2793781),(1202,382843355278901268),(1203,2924885),(1204,8781695141206178586793),(1205,126457663250599),(1206,1053947328447479970),(1207,229253879201812),(1208,3514709),(1209,9335178538108174377117),(1210,139104932921528),(1211,1153058409375244457),(1212,1153060607592603709),(1213,21542936680),(1214,950360688727212182),(1215,1139531666702352538),(1216,9445872500154570506445),(1217,9445872500154570506397),(1218,113260906135695),(1219,9445872513899069612189),(1220,1121523865061073049),(1221,84122774044702),(1222,101166009729078),(1223,137454926913715),(1224,209460992057364),(1225,563000534983155732),(1226,4612100382582011887636),(1227,14020088508101866258492),(1228,176475643224084),(1229,13171484234767120736297),(1230,125732897434903800833507376),(1231,98966650495028),(1232,7969952807728494739589),(1233,1121498015665127448),(1234,140752589553757),(1235,3449161),(1236,85772108308504),(1237,1121528813870047413),(1238,2793769),(1239,633901773527669423098173825172),(1240,10920940892388331929625),(1241,68916889258320926755881092),(1242,124259512500402),(1243,1017933926403367090),(1244,544758907139085310978716827701),(1245,86871619936280),(1246,89464348029142593159110694),(1247,17181941998),(1248,132506252443793),(1249,17181941950),(1250,10920981453922841731110),(1251,623994323983129723818510745796),(1252,9335106447525834768546),(1253,208923115102268),(1254,118761551593620),(1255,229256563753020),(1256,5111761502069798697521240633606277),(1257,1153058409375260841),(1258,229256563884092),(1259,828762948898160788),(1260,208915598639157),(1261,563005484933226549),(1262,9335137997462237888671),(1263,579413369151215735964855189654),(1264,139102919057565),(1265,9335097462319832735908),(1266,7674768858908179153032),(1267,9335106447525364908189),(1268,8818584103762932449438),(1269,13134550210373489172521),(1270,10920981424784978264089),(1271,6715317451105014849557),(1272,1126024165750956215),(1273,124259512311991),(1274,229254349103172),(1275,1878047777884643353),(1276,9334881264245931221125),(1277,75262642718388286111776792),(1278,1535796198114762777),(1279,1139534965237235890),(1280,169335864074260),(1281,563000536661000252),(1282,1603336997244936233),(1283,1044961022799618212),(1284,563003285439946777),(1285,169333179719700),(1286,139103322153108),(1287,563000536660877337),(1288,8855464076159572877366),(1289,633898146676441616215547707565),(1290,9445818464106941382829),(1291,140754200363221),(1292,1531292598487195668),(1293,138000387637410),(1294,208915598811181),(1295,3514697),(1296,2695465),(1297,186923755470933),(1298,810733700538114069),(1299,3121493),(1300,140754200305848),(1301,131956697014313),(1302,563000536660934676),(1303,12101519014403300991001),(1304,30528771529023405016031257),(1305,208923115102300),(1306,855786744209186966),(1307,124259512311986),(1308,1026919676791791668),(1309,1026920776303419446),(1310,1026920778719633462),(1311,846777897297813668),(1312,8634116660276118233255),(1313,12101573072442370629640),(1314,1387155418031357977),(1315,8449437548707872874653),(1316,9445872477612233072813),(1317,1121496924677243028),(1318,1044961022799282245),(1319,1044961022798503973),(1320,54407860551667615931891737),(1321,12101573076292473503812),(1322,1925183),(1323,8633927506343123763357),(1324,12101573074642400837702),(1325,1157562008733712484),(1326,141303955292272),(1327,1130506872711053460),(1328,77380587498728999045275796),(1329,1481731011212910617),(1330,990912328638914717),(1331,186923755413524),(1332,8560320698774472466596),(1333,3984965149813216165956),(1334,2924841),(1335,1121499673590669445),(1336,7674633757517367353480),(1337,828761849185280148),(1338,1157562007526252694),(1339,8117414155483744444549),(1340,1121499673590669476),(1341,92368640614409),(1342,1121500773102297238),(1343,9335097462319832473764),(1344,186930197864468),(1345,1153060606586691772),(1346,140754468847806),(1347,136904768659640),(1348,1153058408905744568),(1349,8560320698775009263749),(1350,138004615635100),(1351,208915598770229),(1352,137454926880927),(1353,10920927384338228887560),(1354,7674638263315883761806),(1355,1261030437330010132),(1356,1044962122512515238),(1357,8892267487367984693388),(1358,1126024165952250003),(1359,63475173286816934754680979),(1360,15973441695),(1361,1153058408905801881),(1362,594278926303732229409510375560),(1363,138548935098465),(1364,1896074823731028053),(1365,1121523316177813670),(1366,8117414164280441471121),(1367,7674534665130284777605),(1368,1153058408301519029),(1369,1121523864859771033),(1370,138549069316193),(1371,1711436585461653596),(1372,16980582638),(1373,1121523864859648153),(1374,124258908332187),(1375,1135011022027194523),(1376,1071959526927032454),(1377,113260906021007),(1378,116558836539476),(1379,100066162122806),(1380,123155906297881),(1381,1121523865061089433),(1382,136904768413849),(1383,563009332753899545),(1384,4612194980716322660377),(1385,8523368640739267567769),(1386,1013430876934627527),(1387,136904768397465),(1388,69823804902881143901438114),(1389,14698610886),(1390,118760544854163),(1391,562996686692261913),(1392,896317493198864519),(1393,846777897162416149),(1394,5192920848324748566822155634442396),(1395,14497235079),(1396,121510263562405),(1397,576945348049707671985134567577),(1398,569516195697485668369336287366),(1399,7969822201691711414405),(1400,1535796199658586172),(1401,1535786853541388356),(1402,12544812889799286751252),(1403,1153054010859258063),(1404,101167352012953),(1405,9445746394416664912029),(1406,9445818456959042035869),(1407,1153045214363582621),(1408,569509848836932697064733999257),(1409,1040455766186188839),(1410,576949881743009249869457408150),(1411,1139547611097129129),(1412,972878684850667653),(1413,1121523316177961144),(1414,6936804533563037032601),(1415,8523251547150365376687),(1416,75564874335441879613825181),(1417,15101239446),(1418,846777897163235461),(1419,9224444009028099834023),(1420,9445872513900143747260),(1421,1013411081497002120),(1422,855780147139362951),(1423,7969952822025031950489),(1424,614090803816425136157474750630),(1425,140753462124734),(1426,1022420481855627428),(1427,12101573076290526912520),(1428,117111143178393),(1429,9445800442560801079501),(1430,8449626707038779580580),(1431,12101532530699741241361),(1432,1080989263015518249),(1433,8523224525002509566087),(1434,855780147139362961),(1435,1135011021691650204),(1436,14020088505352013185053),(1437,8449437547608159715461),(1438,77379886360325711948251298),(1439,828762948898250902),(1440,131951059410985),(1441,70728949673533180990472342),(1442,8117414159882394960005),(1443,1080961229026295973),(1444,792725353370058887),(1445,1026940575633997924),(1446,9335065929974743187604),(1447,1531292598487392285),(1448,1071984270167023814),(1449,7969952822021810364549),(1450,1135007172124975158),(1451,1153054008510087330),(1452,1135033560404377661),(1453,100617461948569),(1454,1130533264211607716),(1455,9445786903721150791839),(1456,1135032458745126981),(1457,125355601207437),(1458,98966516506685),(1459,633901773527669425846952894612),(1460,7859209291242790887558),(1461,1026919679208005684),(1462,1135032458745421929),(1463,72846414748440585120850056),(1464,1085494515803168934),(1465,1878069771674361916),(1466,6752265019837868179496),(1467,1058473471284535465),(1468,1085494519158726825),(1469,455617249381100916695742120071),(1470,860283745827127432),(1471,846777897163571333),(1472,68916889132195395157598356),(1473,564567155771016743521914953876),(1474,12544240884268098887705),(1475,12101573076292473487368),(1476,140754200207544),(1477,14647012062339038109700),(1478,9224218816401206665373),(1479,1657386792460812336),(1480,14698463382),(1481,99516473909395),(1482,4464580466589988864025),(1483,1531292598890307652),(1484,1117018059497611305),(1485,1531277205727518788),(1486,539798683504848137909903179916),(1487,1648378493358686247),(1488,8117540287063797440669),(1489,9445872513899875115196),(1490,972878686729740435),(1491,8117540287063797440645),(1492,131956697145449),(1493,186931808477204),(1494,53199119352651849338519687),(1495,7674768869353539567749),(1496,9445872508950931800237),(1497,1117020816129425449),(1498,208924121587772),(1499,1878069771674361948),(1500,138553901154425),(1501,68916889244808477129744541),(1502,1116980128896811128),(1503,8120721449),(1504,140754468397215),(1505,229254953140309),(1506,544992736295223381),(1507,16980517102),(1508,1157556511042060466),(1509,16980517054),(1510,16980492478),(1511,1135007721545826428),(1512,208915598762076),(1513,137454457176239),(1514,208915598639163),(1515,1044962122512392367),(1516,9335178530961348853917),(1517,140754267070623),(1518,9445818460808339390640),(1519,77380587498732848476881044),(1520,132506655137982),(1521,1135012121739755550),(1522,120960574849172),(1523,71637304344289428509073540),(1524,12101532530699875459097),(1525,1603340298196131876),(1526,108312969494662),(1527,881451090740431394915691765796),(1528,12101532540045589946385),(1529,1153054010859167901),(1530,9298285049411402465470),(1531,10920940892388331913241),(1532,3088713),(1533,990909029164687517),(1534,855784546461073567),(1535,1603340298196131908),(1536,623989487689483388551901184148),(1537,140754468872399),(1538,1153060609002537133),(1539,828762948696850585),(1540,139104395952316),(1541,139103322153156),(1542,9445818460806795624557),(1543,1085495069049110694),(1544,262463237744567271133242507268),(1545,139104395632813),(1546,15973769406),(1547,9335137997462372262050),(1548,14295810198),(1549,9335169515514481582200),(1550,626468995135826796303411855517),(1551,7674638254518985408645),(1552,8412688192243149996164),(1553,14496637063),(1554,136905372795093),(1555,139103389237426),(1556,13288784019),(1557,1477288986652753928),(1558,8634103167071704154309),(1559,579424855201029313284707827860),(1560,136905372786785),(1561,126458064961591),(1562,9445818429468298199199),(1563,136903963353236),(1564,9335174030109158318237),(1565,101167352135839),(1566,139104932954300),(1567,9187437916045448609925),(1568,16980582590),(1569,8634089656273022886021),(1570,111225787599528250737033264),(1571,1080987069898653895),(1573,1130504673687797908),(1574,1765467134257324038),(1575,1044962120431878294),(1576,9297978721614351212598),(1577,1040450275272474759),(1578,1878069770600489028),(1579,1878060425221546052),(1580,1080983771162443888),(1581,139103321907359),(1582,131956831289399),(1583,2695489),(1584,70126220951332925597876358),(1585,1697914239492603912),(1586,7969952822025031950483),(1587,131956831862896),(1588,126459139506276),(1589,1080995317645164735),(1590,1153060608935772366),(1591,1139547611097530584),(1592,76473745650163271243104428),(1593,881501563393400291938766487556),(1594,101167352160415),(1595,1153060609002741965),(1596,1035946675645563014),(1597,8523224525002509770911),(1598,6493970066010503446663),(1599,68916557090809215412502669),(1600,136905372795096),(1601,1837524728295251974),(1602,64381498707634834069553192),(1603,196269000269892),(1604,120960574726297),(1605,123709823819984),(1606,9187550532977523704007),(1607,1121527164670107874),(1608,131407076188294),(1609,131407277514886),(1610,38884482953724090928020864300525830295),(1611,981886983952621719),(1612,140754199969945),(1613,1139547610023657656),(1614,136904298922168),(1615,1139547610023387289),(1616,169334790389813),(1617,9445872513900143747292),(1618,563005484933226556),(1619,1153058959198314630),(1620,12101532542245754421256),(1621,123709152288921),(1622,1044961020786016365),(1623,136904298659993),(1624,6198808617041080418325),(1625,1711436585461653557),(1626,37783101295547712826540092),(1627,37783101295547712826540085),(1628,118761350160537),(1629,8855464068462723014696),(1630,1878069769794920477),(1631,7969822186296535294085),(1632,7969822188495894093957),(1633,55314555042511816999641128),(1634,169334790922293),(1635,7969885253736097693849),(1636,1121528813937426616),(1637,14496743571),(1638,50780529785106249844572200),(1639,7969822189595405721735),(1640,65288783350142316842197125),(1641,1121522215793647785),(1642,972878684850651271),(1643,9335178527112722612397),(1644,8892375604550803300525),(1645,1080956277666684968),(1646,37783101295547712826638384),(1647,1153058409979633848),(1648,6198813158030546354216),(1649,9187550532977523703905),(1650,1062977070912282788),(1651,1139547611097505976),(1652,136905372770488),(1653,6789108968389319204997),(1654,1121526065091354820),(1655,6678478045741919027240),(1656,9187519006128649724039),(1657,119311306784792),(1658,1121527164602982497),(1659,123709823819924),(1660,12101573076290526978065),(1661,8449437547608159789189),(1662,1531279404817883156),(1663,13134590746619634556964),(1664,1126026915805282482),(1665,16711852167),(1666,140754199847065),(1667,563012082606710825),(1668,16980385982),(1669,990910679573217413),(1670,972894631594926228),(1671,136904298954968),(1672,7268863942938726662278),(1673,14295687321),(1674,139104932790456),(1675,139103322202266),(1676,1139547610023690393),(1677,140753663148207),(1678,1153025969956839574),(1679,981901280825409620),(1680,1139547611097522360),(1681,139104396026076),(1682,1153054010859290769),(1683,1139543211977179281),(1684,596757827774519329196113895569),(1685,136903760969752),(1686,140754267545831),(1687,13577312605488242360361),(1688,14295490713),(1689,1697914238821498888),(1690,140753663287486),(1691,1040450272051249284),(1692,1153058409979633880),(1693,169330495365149),(1694,70126147164355531113824388),(1695,70126147096801536703266948),(1696,22079807592),(1697,8301958157414907936913),(1698,1153058409375604949),(1699,9335178530960543547549),(1700,127008090243279),(1701,1153060607928737949),(1702,9445872513900143550557),(1703,238048294379540),(1704,1139547609217867924),(1705,2924853),(1706,71335183677961894102401192),(1707,118761148588167),(1708,71335183677961894706446504),(1709,9150292209824074612856),(1710,1711436585126035509),(1711,1153045214162198733),(1712,139104932823228),(1713,9187325324955051303060),(1714,1139547609218261140),(1715,136904768757976),(1716,123709354016925),(1717,7969736617903749398661),(1718,3394583752918306299933),(1719,828762948898177174),(1720,71939646596753318401589398),(1721,1071983720276615337),(1722,1153058408100200601),(1723,1040457421293019305),(1724,118761148637319),(1725,15973441691),(1726,1153058409308528856),(1727,1950127363832848409),(1728,1139547611097530552),(1729,127007687172231),(1730,136905372795105),(1731,55617081717386495296479377),(1732,16712007905),(1733,9335137996365948010660),(1734,70126147164364328817426564),(1735,9187437916045448609949),(1736,71335183677961894706487477),(1737,8892402627796626940069),(1738,139102516387993),(1739,139104932864184),(1740,16846094471),(1741,13577312605488242499632),(1742,8302007727800892760212),(1743,990910679572709523),(1744,77380144857966262831538351),(1745,1008926177124515936),(1746,1044962122512498852),(1747,136905372795064),(1748,120960977617050),(1749,1121520016770375833),(1750,1153058408301502617),(1751,1013428677374484637),(1752,70126220762173494038659208),(1753,10604380257),(1754,136905372786872),(1755,1657386792662138897),(1756,1135039063399170237),(1757,14698610823),(1758,10604445793),(1759,9335047910074916995096),(1760,139104932454559),(1761,25233924209),(1762,981897982155882520),(1763,981889732597473426),(1764,131956831363177),(1765,77380587579822930671272098),(1766,14497013907),(1767,633901773896631326170330546338),(1768,65893504541391559796605070),(1769,6789217068525815013509),(1770,8560068465856640852101),(1771,123708347179161),(1772,8449626711987856973988),(1773,954848886466486293),(1774,131957436235919),(1775,138551150149807),(1776,139104932405401),(1777,16711950520),(1778,972878684850667541),(1779,1067474069576982676),(1780,824258249356419222),(1781,8523251547150365376681),(1782,7969921270436273897604),(1783,846777347407683748),(1784,229254953082900),(1785,136904298651829),(1786,31435797822528365793714184),(1787,1044962122310951047),(1788,950360688592978068),(1789,1062977070777532485),(1790,130855172817046),(1791,972892981521997977),(1792,8449433044008532385925),(1793,9224444022221232767138),(1794,130307229155533),(1795,1153041365200371845),(1796,9335097462319832539309),(1797,1071983720075411495),(1798,1116994424628510761),(1799,8892402627248280846502),(1800,89464348029142593159110664),(1801,140754199945369),(1802,16846094486),(1803,136904768757944),(1804,6678482547142590365841),(1805,1071984270166999175),(1806,1531292599561445461),(1807,1643872141999194156),(1808,136905372786914),(1809,972878684850643080),(1810,1121523865061089449),(1811,5111721883152100304520093616996492),(1812,196269604307029),(1813,10330559516384411435016),(1814,1697870804890583048),(1815,1121522765549707470),(1816,20771479616327491572077834781940203566),(1817,1058473471150293160),(1819,129207917781061),(1820,972878686863958152),(1821,12101532530699741241369),(1822,17613609726801645310645872814238875652),(1823,534850247008262335703962157190),(1824,15771861089),(1825,15772074105),(1827,206724830945384),(1828,15772467321),(1829,8670676863907626270852),(1830,855784546662424726),(1831,1139534415280119941),(1832,1925310),(1833,855785096552554662),(1834,13577312604388730732585),(1835,1441214007326769193),(1836,7600914334117428117648),(1837,1842030525804879918),(1838,623978001639660807331530440857),(1840,7969880750134456909957),(1841,544992733677715504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751075,get4 s2751075 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751075 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc0408e3707a1 0x1e403887910e1e 0x16643da805b00ee 0x23363158e468103) (w 0x1cc446fc39d1409 0x8145008236940b 0x1ed4038822d061e 0x312625b8bc29403)) (q (w 0x217c72186070f69 0x392a303c62b11b6 0x166271ac7b501e2 0xb0c54f4e378346) (w 0xea40194a9f88ae 0x198c3008e3303d6 0x20c03980b30892 0xf941ef859d0496))) (q (q (w 0x1664279822d0b2e 0x38d454f870f0f6a 0x2a7c38780831c4e 0x13cc1f483df1c6a) (w 0xefc72441eb8b32 0x5bc0a482f300b2 0x254728818f0152 0x116c11681eb00da)) (q (w 0x1ed471b87f70592 0x236c30381b30f22 0x381a0f5c5990c56 0x20c03980b30c02) (w 0xf7c71a8a9f0e1e 0x1fdc11683e907ca 0xeac2cd422d8f6a 0x38cc116800703d2)))) (q (q (q (w 0xa8446b883b1186 0x1e440f5833b0716 0x92c52a8e370366 0x1bdc22d884707be) (w 0x236c31487570ec2 0x181c16485990c56 0x8b61df854a83d7 0x34ec3eb81eb1c85)) (q (w 0x18a43b086e70c0e 0x22a20f5c62b11b6 0x1ed40f5824b8f92 0x287c040814883d7) (w 0xc5446680f30ebe 0x38d2040c1eb0f6a 0x1e421efc0cb1402 0x1ed40a480790366))) (q (q (w 0x1ed418783df0b32 0x18a43b086e703d6 0x39420f5c62b11b6 0x94612a8251070a) (w 0x20442f81eb1c85 0x1664720862b11b6 0x942040c7b50496 0x1ed4040811f024a)) (q (w 0x2042b888468103 0x39220f5c62b11b6 0x236c040854d16ee 0x1a62040c1eb0c56) (w 0x20472141eb81be 0x17ca040c62b11b6 0x852125c4190826 0x9460ca804f050e))))) (q (q (q (q (w 0x1ef212ac38f0702 0x29821efc7c7071e 0x13021f2c68d09b2 0x19e21f4c6dd0e4a) (w 0x104e2e883810d0e 0x21bc3e387a710ed 0x1ff415d838e8983 0x17bc46a459790f6)) (q (w 0x88434982228b33 0x16762c98a8e8b37 0x18060e5834505a5 0x1e643dd86811a95) (w 0x2d0a303c7a30f5a 0xc2c15d8303037a 0xc2c181462b8102 0x1b7619f864c8d27))) (q (q (w 0x1b5a387c2a1171d 0x8442a346c38d86 0x1eec185887a8e4b 0x1e9e15d86928f23) (w 0x1ed620884170bdd 0x16212ec25d0449 0x17445a847c9812a 0x12bc38847d78aea)) (q (w 0xd0416647f7897a 0xdbc1ba86d68683 0x1ff426c87bc908f 0x22a6027821490bf) (w 0x230e45a84d90fa9 0xbfa135c02904d5 0xb4a466c1bf037a 0x383a169c1c5069a)))) (q (q (q (w 0x23541a6c50b0ba2 0x236e2ee82d091af 0x232a500c5750a41 0x7a246bc8c111ae) (w 0x142c5004a558b7a 0x95e04082569403 0x1df24e8c08113a1 0x2042ff477d8102)) (q (w 0x279e04089e68bff 0x271a52bc08114ad 0x2044ab49c78102 0x25b6040896c92af) (w 0x2d7a4e4c0811391 0x2045a14a618102 0x224e0408892953f 0x325a1c08116dd))) (q (q (w 0x204009400d8102 0x5e04080168027 0x27725afc081182d 0x20461749dd8102) (w 0x2dde0408c2c96df 0x2cf25c7c0811929 0x2046e74b3d8102 0x30b60408dca982f)) (q (w 0x3072617c0811a51 0x2046214c1d8102 0x9be040826e9887 0x290264ac0811c05) (w 0x2044ef4a418102 0x277e5e888dc8103 0x2074415834d1041 0x343b24d29837a)))))) (q (q (q (q (q (w 0x1f1c5ad87bc9a97 0x1b661b886d89b97 0x170a6e7c5d10a85 0x3024333840b1bce) (w 0x5c3a3440b8306 0x175414845c3801a 0x1cba148c20d0556 0x18ec2054e03802e)) (q (w 0x4c3a8440b86ba 0x19ca703c00d002e 0x4c6a54e0f8c26 0xb8a713c0171a97) (w 0x1ea2719c1bf0376 0x16cc29447a98736 0x19da71ac58303b2 0x4741c0892b0c2e))) (q (q (w 0x3400b87169c6f 0x346e1c18d1a9c83 0xe0c12b4e439392 0x391e15e889e9c8b) (w 0x3692724c0830065 0x4c7014da58af2 0xd2c3e14e03801a 0x1eb406c88569c97)) (q (w 0x397e1c189c29ca3 0x3472732cddd0329 0x3743d14d1d8706 0x2f4a733ca250f32) (w 0x34745304e698706 0x39b62668da29cd7 0x390e33f8e431811 0x2c7612b83831639)))) (q (q (q (w 0x3692737c5a10a31 0x295c4a54da583ba 0x1dd24a5c37f12da 0x8143494e71833e) (w 0x39ce15380a88d27 0x247273ac0990151 0x1d8a48ec68113ce 0x95a73bc0e501e2)) (q (w 0x95a73cc2a9055e 0x5fc0448e7b82ae 0x37ba73ec9e70306 0xddc12b4def83ba) (w 0x108c339437786fa 0x2064b680809cff 0x241e33f85b7120d 0x3a06100809f00b1))) (q (q (w 0x3400b80130031 0x27be4f787a49d07 0x1992137c15504dd 0x3f43aa4e859392) (w 0x1a4a743c79901d6 0xb0c3b246938576 0x1a0434388e29d13 0x39060098e409d17)) (q (w 0x17ca2e1c0130b85 0xaec44745cd8b9a 0x3a3e05c87649d1b 0x28fa137c11504dd) (w 0x35c34f4e919392 0x54137469f819a 0x3a4e21d850484df 0x3a561bb8a3504ad))))) (q (q (q (q (w 0x2d3c25f835115e1 0x4b4093889a95e3 0x3a5e24c814c969f 0xca74cc5850c6d) (w 0x1e8a74dc529036e 0x6cc3c04e9d8362 0x3a860d688569d3f 0x206a751c34b1205)) (q (w 0x1f6a032c39d00ca 0x2340bd4ea5834a 0x3aa62bf86329d4f 0x1512755c1d914fd) (w 0x131c4294ead8baa 0x10f422188529d5f 0x95c50d8b8c9d63 0x3ace0ad8256971b))) (q (q (w 0x222c33083fd0a09 0x1ee275ac63b0d02 0x1bc5d64eb79d4a 0x16bc2c18522975b) (w 0x2c361ae8b0c9d73 0x397e1738e5f1391 0x149429184030b89 0x3af647885229d77)) (q (w 0x3afe0798a5705cd 0x227a760c1ad10d9 0xb9c1aa8e331cbe 0x31c64038c709cbf) (w 0x1f62643cc870a2d 0xa9c11c4ec3897e 0xbc4784ec58406 0x25da478c5250a46)))) (q (q (q (w 0x75412b4ec78cfa 0x295c17082e7057a 0x2eb61568bac9d93 0x1d92718c5a51c61) (w 0x135c00b4115822a 0x2bcc22f4ecb898e 0x10542f84ecd8b42 0xd641724ecf8bea)) (q (w 0x3b4e2f0867a9da3 0x279a76ac3ab138d 0x30d45304ed7851a 0x3b662ed82d0986b) (w 0x95a757c4d71d5d 0x32bc45c4edb857a 0x131c7658d4a9dbb 0x3b7e2858e209a97))) (q (q (w 0x18fc12b8a411d59 0x13547134ee18c26 0xe742894ee3898a 0x1d9c554876a9dcb) (w 0x3ba621585f49dcf 0x2a3c656c39b1959 0x3bb60cf87949dd7 0x3bbe0ca8ddd0cf5)) (q (w 0x1fea751cea30f8d 0x19bc47e4ef18346 0x3bce103888f060a 0x3bca77acae10729) (w 0x258c69d4ef78afe 0x3bee0d887ba9df3 0x8f477ec27d042d 0xa4c2f94eff8482))))))) (q (q (q (q (q (q (w 0x12bc4a14f018856 0xe747664f03897a 0x387e70f85a89d9b 0xc1a51ac37b1469) (w 0x1104284437d86fa 0x1c861ce87209e0b 0x1d9a783c9591a75 0x16847734f098a7e)) (q (w 0x3c2e0ac817c9dcf 0x1b82754c3111d51 0x36439046e18702 0x1aae355838a8e43) (w 0x1b62786c1ad0fb5 0xe0c54246d986da 0x136448e4f0f8bba 0x3c4619d8182923b))) (q (q (w 0x1fea789c5bd126d 0x65c3fd4f158336 0xfa621983e89e2f 0x18d278cc4990a0d) (w 0x13542e14f1b8622 0x68c3f94f1d898a 0x3c862ed8ab89e3f 0x279c33185bd14c1)) (q (w 0x20aa791c79f0c76 0x259275cc1bb1d72 0x2c9a792c1cb073a 0x10dc5974b2780ce) (w 0x3c9e0338a42886f 0x2982794c2890609 0x270c1c189c91e26 0x297e5b18a5e9e27)))) (q (q (q (w 0x2d8e38985b712d9 0x149204fc09f04ad 0x238252ac52114aa 0x151a795c8c70ac2) (w 0x6d43804f2d80a6 0x159c6c5881c9e5f 0x15340dd81c11002 0x32ee5988cba9b17)) (q (w 0x20d2798c5dd0a89 0x20aa799c8610ada 0x362e2b682191b16 0x290612b8a411e61) (w 0x1822798c37b04ad 0x214a79ac5b704ca 0x5fc0c181590126 0x2c4658882569e6f))) (q (q (w 0x279c1af85d91859 0x39161bd8e449e73 0x10ac2cf83b114d5 0x3cee2ba8ce494d7) (w 0x5ea79ec3130c69 0x17744f34f3f84e6 0x222a7a0c35f185a 0xada445c6611656)) (q (w 0x2cae05980ab0502 0x118a3bec3770ef9 0x1bc41c549ad935a 0xddc5884f439076) (w 0x216a588c6670b7a 0x4dc18e4f458c4a 0x3d260cd87f89e8f 0x3d2e3de819b0f31))))) (q (q (q (q (w 0x1f0a7a6c4990a11 0x17043344f4f834a 0xdf27a8c9e704ae 0xeac52a437d841a) (w 0x23ce4798e5494ab 0x180a510ca21170d 0x399454846038b96 0xb32732c381023a)) (q (w 0x3c453b4f53838a 0x3d562ed88fe94ef 0x88a4ccc9990715 0x68c45d4f5780be) (w 0x3d6e036889a9eb3 0x38027accf590ff5 0x121c7274e018576 0x3a361848e8c9c9f))) (q (q (w 0x1f7a601c6811805 0x15b438747df8d0e 0x3ae60e08eb88e1f 0x38ba070c0e301c1) (w 0x38c05b4e2f8912 0x2e3652b8b8c816f 0x3b2277bc3111ded 0x15bc5934ec99c66)) (q (w 0x3ce633f8f38964f 0x252a723c2bb1c8d 0x164c718494b8612 0x180e2ca86029c63) (w 0x2a227aec35d0d4d 0x147c4164a898d16 0x20b62478ad28a3f 0x2c42137c0e504dd)))) (q (q (q (w 0x6c44d44ad393ce 0x3d7e0d287ac9623 0x22e27b0cb110f9e 0x3d963db8f638362) (w 0x1f0a7b3c1b110d9 0x27244034f69835a 0x16242e14f6b9b8a 0x300c78e8d228b13)) (q (w 0xc6c18887a49e3b 0x3dbe30b83069edb 0x3dc61bb8b351d29 0x1ee249bcba3126d) (w 0xad42e74ba38362 0x3dce0ac8190856b 0x1f027bac83b0d91 0x1e927bbc79f01aa))) (q (q (w 0x18943d84f798362 0x288651082249ef7 0x52a7bec3831da5 0x176c6474f7f80e6) (w 0x27127c0c50b0aee 0x2e045ef4a6d94da 0x1e8406a87c29703 0x3e0e06e87c697bf)) (q (w 0xe127c2c0dd0fa5 0xd861b089c3064e 0x2e061ae84d91701 0x24e40c18a5f17b1) (w 0x2e04346835d09b2 0x2e063448d3894bf 0x3e1e3d880d50fa5 0x1fc27c4c62511a1)))))) (q (q (q (q (q (w 0x1c4a7c5c7e30ace 0x21027c6cc1312da 0x336a7c7c5710aca 0x362c4004cdb8ae2) (w 0x16dc79a86629b17 0x19fc38985d112da 0xfe41d54f358c76 0x3e4e26285029f23)) (q (w 0x39e673c8a131481 0x154640e85511041 0x3e562b2855b117d 0x303a7cbc0170fd5) (w 0x29027ccc1bd0382 0x4527cdc61b0582 0x15a442c41158236 0x2f043f84f9d906a))) (q (q (w 0x3e863458d449f3f 0x3902615c3b11855 0x215a7d1c4c909b6 0x114c4a84fa58362) (w 0xb4239495181da 0xc0a7d3c3a71516 0x95a7d4c1bf037a 0x3ea43be4fab841a)) (q (w 0x61c62180aa8efb 0x26c0ca418782b2 0x131426a8d1e9f5b 0x9fe13f82569f5f) (w 0x3ec628581df1515 0xeb20c3c083030d 0x3b43b24fb387f2 0x3ede21e8d1e9f6b)))) (q (q (q (w 0xc727dcc4351ca9 0x5c1c94fbb8afe 0xe9c1d083eb0026 0x5c1cb84709f7b) (w 0xfac009800d16ee 0x15fc77b89d29f7f 0x3f060cd87ec9def 0x257a7e1c15d002d)) (q (w 0x170412b4fc59e72 0xac01380aa9f8f 0xa84152877e9f93 0x3f3604a80aa9f97) (w 0x22227e7c44d0a01 0xc6c3c24889875a 0x3f4e16183069fa3 0x15427eac0e90e85))) (q (q (w 0x1f1a2a8cd8b1d72 0x9241c24d8b868a 0x38844104eb9848a 0x188c3d24fd78382) (w 0x134468588889fb3 0x83c1de854a9113 0x2e408243bd8bbe 0x208c3098d909fb7)) (q (w 0x16bc6518ce71282 0x134428d48238b02 0xfac1cb451b8926 0x339e065813a9283) (w 0x364669a8d1b1e61 0x2252798c06d0ec9 0x4043cc489580ce 0x636195818c9fbb))))) (q (q (q (q (w 0x60a155c2ab04ad 0x5225ddcbbb18fe 0x1c3c46a4c7f80da 0x14a4285858e8e1f) (w 0xe6c2cf81c30a4e 0x19c59785f5044a 0x3e47ea42a38546 0x3f5638988ca965f)) (q (w 0x6ec0de8d870ee5 0x361e00a800b0022 0x16662c985950b31 0x14827efc56b10ed) (w 0x3f8622483fd07f2 0x29927f1c55b10b5 0x4b41834a6588a2 0x3f9e0cc87ce9fcb))) (q (q (w 0x40c3aa4fe98fde 0x3f961088fe49fd7 0x394e10383091ca5 0x149a6acc65d1ab1) (w 0x33fa7f6c1e7074e 0x39f2479c55511e6 0x14445c342918522 0x1c1c36684350542)) (q (w 0x6cc3bb45118e9e 0x2c0c6cd4cff835a 0x1c0c3a589bd078e 0x178a581c4350d92) (w 0xa242a08fef8846 0x19e430a8f6f090a 0x128c2714ff18cee 0x5ec1fd84f71fe7)))) (q (q (q (w 0x23527fac0b30306 0x6c43d94ff78ad6 0x21744538c891ff3 0x277c54784ab096e) (w 0x3f562c98fd511ba 0x3f541c081a30fe9 0x2de42b888449fab 0x15944604b799fee)) (q (w 0x2fec4534b7996f2 0x2fee5ff839b073a 0x230446b82f3148d 0x217425587d517f6) (w 0x25b45478bd10696 0xb4433c88dd176a 0x164c2f285d10d0e 0x1d3c38788cb104a))) (q (q (w 0x1d5c3ae873111f2 0x66c3d942f38c52 0x494523c7f511af 0x2fee4398bd18262) (w 0x12dc3d98c89114d 0x23744ef81b10956 0x23e43a7870f1f1a 0x22d431487570eba)) (q (w 0x2094746884505e6 0x3f5438749df9196 0x1d5c3ae88f90e9e 0x21cc17988b50c52) (w 0x1c3e340850485e7 0x10ac21a88b51186 0x244c547859911ba 0x1d7437388f90e9e)))))))) (q (q (q (q (q (q (q (w 0x235431487610eae 0xc1c4ad8b710f66 0x21141038593060a 0x247445a48c390e6) (w 0x16643ea88dd086a 0x23e43a78199151e 0x23546e187570eba 0x1666412859316e2)) (q (w 0x1664447895b11ad 0x1fd41bf8845040e 0xbcc43988c30702 0x2de45fd89df10ba) (w 0x18ca179c8cb10e6 0x166647e83050cde 0x16641778a751fe1 0xbbe30d861d1c42))) (q (q (w 0xc0c1c78313148d 0x2364465887305de 0x6e445342ef85e6 0x211446081cb148a) (w 0x124418982f88b33 0x1ce437385990f66 0x15dc46081cb17d6 0x236477b884505de)) (q (w 0x166643988cb05e6 0x23540e58a6d17d5 0x21142bb857b1182 0x6c445a47d583e2) (w 0x1ecc241848d111f 0x2b43ea88c1959a 0x232c4398ef70b32 0x21cc5e882f311b2)))) (q (q (q (w 0x1fd40d188b48b33 0x21741868c751bc6 0xbcc46c88730b32 0xbbc05688c08b33) (w 0x23642cc854d17a2 0xbbe465887305e6 0x3272179c2a10be1 0x1a1430a867705ea)) (q (w 0xbd464886788b33 0x1a1423f847d15ce 0x230631082ee8fab 0x12dc2ab8435121d) (w 0x19f434188dd11aa 0x223a461c5950b26 0x223e46088d91bc6 0x16763ab88f90b39))) (q (q (w 0x1c52460c62111b1 0x305c26a8013001a 0x18ec4128dcd10ce 0x123446047159386) (w 0x1c5246bc8b51197 0x1a044e1842306fe 0x230238ac48305a2 0x2b3c42e490f861a)) (q (w 0x235c38a88dd121e 0x22d42c98b13114e 0x1f54460471590e6 0x1f56295847908f6) (w 0x235e227848708f9 0x1f5423e85991181 0x22d438a88cb10e6 0xbbc3d9888f1ff2))))) (q (q (q (q (w 0x21cc18988c08b33 0x1f562488d148e2b 0x3262447cde31181 0x236468988a71186) (w 0x1c5444788b50c42 0xbbe43982ef0b32 0x215a2ccc5d316a1 0xc643e281ad0d0a)) (q (w 0x223e0f98e3c8e2b 0x88c2f385ed0835 0xdc01e804109e2 0x90c71886990e4e) (w 0x179c13d40418dae 0x44c01b803d0446 0xc9444782ed0082 0x2a3c32784b302da))) (q (q (w 0x1bbc47b86f501c6 0x71437986cb11f2 0xb3c06782cd0392 0xa841c586f112b2) (w 0x1062cf8a8e807b 0x1f443e9850b0a46 0xb345da81c3007a 0x23e44ac8f430c5a)) (q (w 0xa841c586250de2 0x1a1445e403d9022 0xf638a8137007a 0x664089c6850f9d) (w 0x1a0c45c403d807a 0x20fa01ec03d0d0a 0xf618d803d0d0a 0x2eba0b6cd67107d)))) (q (q (q (w 0xadc7f08da300e6 0x14421287630492 0x186422b80c70132 0x219c2418191032a) (w 0x1e2c6b3811f1212 0x22e468388b10352 0x1a0c6b388bd0fde 0x44c1b9836b0e2a)) (q (w 0x18bc316803d02da 0x1a14436403d8636 0x1ef201ec313007a 0x366a089c1ad0346) (w 0x90e2e481c98ade 0x9ee3ee81990ff9 0x16a2192c125060d 0x161c664441b87ea))) (q (q (w 0x16842b185f08967 0x150c02b821289e3 0x158c28c45a98a8a 0x179e3408c6c8a33) (w 0x2a22f6c2f70a89 0x6943e64811814a 0x23064b18a66914f 0x230e0df81c10c3d)) (q (w 0x232e0d7819b0ef1 0x143246ec057060d 0x243e23e861f0a66 0x142c2a581bd1f55) (w 0x11f430c854a92b7 0x277e312875092c7 0x4c1e04a458e8e 0x1c09a4a47883a)))))) (q (q (q (q (q (w 0x107c2fe844894db 0x29922fec67b0cee 0xee42a14a658996 0x4ac1c94a758bb6) (w 0xd444884acf8266 0x2dc631d86669223 0x2de628585770a85 0x2ebe3eb80570699)) (q (w 0x2ed67de84cf08d5 0x3b821a7c34f1ea5 0xcac1b34bd18afa 0x40467b417982f2) (w 0xb0c09580c886cf 0xe5c23e40c988ae 0x13642814beb872a 0x12341a2801917f7))) (q (q (w 0x1c5c683872f0d16 0x2ffe3a187190636 0x3d0a636c36b1a11 0x1cbc6368cc98542) (w 0xc6c38b8bff1a0e 0x35725ffc7190e86 0x10ac47c84ff0956 0x31b61c586ab0de2)) (q (w 0x18543188c9308f9 0x31b41b586770cf2 0x31b624685a10d0a 0xa8a67bc6230e8d) (w 0x15dc29242a38872 0x3b8609b8d2a9c7b 0xc4c65781a31141 0x3e361a3838a9ea7)))) (q (q (q (w 0x1fb4370861d1211 0x1eaa370cee11ea6 0x161c7124ee18362 0xc442bf8db09ea7) (w 0x20d47ce8e3a9b63 0x151a7cec8551472 0x34e27d5c1bd0382 0x6643e24fd58d1e)) (q (w 0x34f62c08d3c9fef 0x140c7fcc4c707d5 0x152a7fdcbf315ee 0x39727fec1c1037a) (w 0x94c0dd81bf048e 0x3bfc03c82b884a7 0x6ec00882470472 0x206215cc24d037a))) (q (q (w 0x441528c6d0366 0x54272ec561068e 0x1bdc1c583731316 0x1e414985f10ea6) (w 0x168472e87731b0e 0x2be43a384910ac2 0xd1c00a80110016 0x397474c881c9cbb)) (q (w 0x2c2c4ef4e5d8922 0x1c5c77fcd07103a 0x2c57c87471cba 0x345441980150022) (w 0x18947eb4e5d8922 0x2be43a38e5d0e86 0x397600a80110016 0x20546a9cd5310f9))))) (q (q (q (q (w 0x35d42aa81cb101a 0x1a0c7eb87170e32 0x2c00a84b319d2 0x5477f44b38022) (w 0x20526bac0110016 0x1f843988d311dca 0x1aac2fa83730e96 0x446368819086a)) (q (w 0x31b62d08557068e 0x361e14982a51b0d 0x31b415c85851039 0x35d44008d870a56) (w 0x20cc1a384b31056 0x94c3b28af90e8e 0x2c00a84911a2a 0x15fc2a242b98022))) (q (q (w 0x35d440082b91042 0x39742e484b31056 0x1d1c4198765068e 0x6f457c8d1504a6) (w 0x4400584910382 0x15dc75d4253802a 0x91c3238d07103a 0xae641581c10376)) (q (w 0xcec1ce883b1605 0x2ffc63888151032 0x230c2bb844f0e32 0xae4419863b1242) (w 0x3f5c415856f0542 0x12440e082471042 0xc643b2831b0e2e 0x54005801104a6)))) (q (q (q (w 0x94c18987470c4a 0x94e008800b002a 0x20ba15cc6250e8d 0x12ce3cf825384a6) (w 0x2be25ffc5af1e75 0x113c4614af9861e 0x1a0424789829187 0x34ec21588190f82)) (q (w 0xa4c3b285f31b36 0x1e411e823b062a 0x1d8437381bd0376 0x1d743a78db70ee6) (w 0x4400580150ad6 0x1a0424785069307 0x34bc0e4842b1032 0x1d3c4c187170542))) (q (q (w 0x4400a800b0eba 0x230c40a8dc30ad6 0x17242e8863b1056 0x7040de88330a8a) (w 0xdac1928cf69307 0x4400581bf002a 0x135c7fc4c6d837a 0x20046d2881c9aeb)) (q (w 0x20141508a230736 0xd2c65e838b13ea 0x542558d750032 0x32f649680110016) (w 0x29642e285291039 0x140421584431f22 0x6ec123848f197a 0x31b41dc83b10c8e))))))) (q (q (q (q (q (q (w 0x1d8437b87570a8e 0x36dc3b9875f143e 0x20546e1875d0e9e 0x7042a285c91056) (w 0x440058015037a 0xf1c656881c98db 0x6ec21a8c490bde 0x31b450f874f1032)) (q (w 0x18a43ab875f0eba 0x3e6441585470762 0x7042a285c9102a 0x3e64415856b037a) (w 0x32b66898cf698db 0x32f600a80110016 0x260e410898318da 0x1ca2461c63b1185))) (q (q (w 0x4400a800b197a 0x6fc1c78cf698db 0x1f8400a8011037a 0x395265ec00b1316) (w 0x20742bc87170f0e 0x10ac7c8882b14b2 0x35d428185010d0e 0x1d3c0d18819091e)) (q (w 0x18a43af875d143e 0x6ec008800b002a 0xee41d8854d0382 0x626c3c45b1ffa) (w 0x2c00a8d870332 0x20846368cbd0022 0x375c67b4c6d9306 0x32f6008800b002a)))) (q (q (q (w 0x20042d085791039 0x206421a8d2f0bde 0x1d3c2e88cbd1056 0x17242a686290eba) (w 0x361e0d187ea997b 0x34bc4008af919ed 0x440058015086a 0xfec1f54af98a9a)) (q (w 0x3e4c72ec5070a06 0x206275dc681091e 0x1d743a78ebb15f2 0x17442ed882b1b86) (w 0x324c2e48cbd1066 0x20844c18c6d0022 0x7040dd85229307 0xece1d983c695f3))) (q (q (w 0x149a4c1c6211305 0x19fc58c4c6d8b76 0x16bc2934b198c76 0x24e265ec1c10376) (w 0x138460486670b76 0x10942138dfc9273 0x3440f54dfd832a 0x1e7c4c184b283d7)) (q (w 0x13b4212818e8967 0xf0424244ed8906 0x19dc33c86150bae 0x3bfe20e83c09d77) (w 0x281e0e081bb140d 0x1a427ebc5230b8a 0x3fe633c8bcd979a 0x288a7ffc1b10965))))) (q (q (q (q (w 0x91c7eb50018956 0x3c927ebc1c10376 0x1694325500381b2 0x3ddc44288048b4b) (w 0x6ec0df80cb01b2 0x1ea44fa4885826e 0x3dde31087508f53 0x2062802c5771acd)) (q (w 0x3972803cfff1b12 0x123434286730c82 0x324c1dc8fff1032 0x3ad272ec011200e) (w 0x3e4c2ed83eb09aa 0x152c24690050d16 0x339a75ac1bd0382 0xcec36b82e51716))) (q (q (w 0x140c255865317aa 0x6fc558874703e6 0x1234412880f0376 0x20142d08fff1032) (w 0x1d2c47c86bb1a0e 0x1b440e380611362 0xa842e484f10ea6 0x1a4008800b002a)) (q (w 0x3ad441986850966 0x15fc38b8e5d0a96 0x401438c90070a9a 0x7040de85e5091a) (w 0x2c00a8fff1032 0xc3415c480f8022 0x2c00a880f0ea2 0x378c40c48258022)))) (q (q (q (w 0x277a412cfff104a 0x1d1c008800b002a 0x20644078de30622 0x2c68388011ffe) (w 0x20943b280150022 0x4400580151066 0x10141fc80b2901f 0xff405948258756)) (q (w 0x209429385c5036e 0x20940d78772904b 0x93415b81c10376 0x12cc09b807d048e) (w 0x20742f28fd70b0a 0x440058015101e 0x203e0cd87ea849b 0x124c40ec4d30a05))) (q (q (w 0x3ffc40c8685049a 0x9340d28018849b 0x4400580150966 0x20960d284b2849b) (w 0x1f0249dc93b0f81 0x1a2c246882517f6 0x9361268fff1032 0xe3a412c4c30a05)) (q (w 0x6f40df89df8262 0x864190819b0fc2 0x226a190c24d026e 0x2c1268ab18c46) (w 0x1d1a5c5c011002a 0xc844008b8b0612 0xc86008800b002a 0x1d1c4c68131101d)))))) (q (q (q (q (q (w 0x5400583211716 0x15ac44d43218022 0x4400a800b049a 0xd9e2698366901f) (w 0x20ca190c3210965 0xcec1a383451276 0x18a43b086e7059e 0x226c40a84b301b2)) (q (w 0x203c1908765049a 0x206400880150016 0x36743e0493b9ffe 0x1b9c16780cb01a6) (w 0x121c40786290ec2 0x12cc2278fff1032 0x20cc1a3824d1136 0xc843b2893b1186))) (q (q (w 0x93600a800b0022 0x11f2190c1311ee1 0x123c11947c1891a 0x12140988cf6901f) (w 0x1fac1268397072a 0x226c24787550336 0x9341ca83970f82 0x9341cb839508fa)) (q (w 0xe5c1ca84849277 0x68c6e2898b049a 0xf9c49d8da30362 0x24ee12683db07c2) (w 0x3b924c6c4af0c9d 0x19f450b4b8b8b42 0x397650487289b3b 0x169275ac2bb184d)))) (q (q (q (w 0x35c34e45a5897a 0x121c2374fd7819a 0x401e244846e9fff 0x11aa715c0691c55) (w 0x12dc27a5009890e 0x4036044817aa017 0x3272807c4d308d5 0xc3464e50118926)) (q (w 0x40560d88754a027 0x2cb2579c39d15e5 0x39e42a14b2d84c6 0x15f430986410c86) (w 0x39e63438d2d0ba2 0xee430f84a7002d 0x2a3429350178a16 0x114c55e4a8d85b2))) (q (q (w 0x25b418350198d42 0x40762b788e0a037 0x407e1848205046d 0x1a4a810c6811f25) (w 0x147423746938242 0x146c448451d9a1a 0xee42cc451b8926 0x14560fc85148b33)) (q (w 0x224605984210151 0x3e4811c02502a5 0x409e1508f8ca04b 0x401a814c44f200d) (w 0x401e2278031005a 0x3182815c4230905 0x132c0064f2d9e5a 0x133c782502d89ba))))) (q (q (q (q (w 0x2e4060817aa05f 0x40ce2518168a063 0x2fda632c45318c9 0x2afc0c150358ae2) (w 0x10bc1f44abf82fa 0x10ec34784fe87d3 0x38f62858e3ca06f 0x532637c58118dd)) (q (w 0x11b281cc313092e 0x2de281dc45301de 0x11ba5bcc50b191a 0x147444e4c8d9cc2) (w 0x53466a83930186 0x33541cb4b1f963e 0x3232229cb1f08a6 0x114e22990251bf2))) (q (q (w 0x2f7258fc0a512c1 0x14dc2414bdd8d0e 0x37e633b867305ea 0x324c730c2f50cf1) (w 0x18546cc847f0f82 0x12343428df9204b 0x1a148124df99bc6 0x1f92812cde3091a)) (q (w 0x40945ed903d8336 0x1a141748de31346 0x4642404bdb9b12 0xf641f184e8a04b) (w 0x10f40d48780a07f 0x140c26784c31c4e 0x1f1438a84970a0e 0x389c24f8908a083)))) (q (q (q (w 0x126428184410876 0x4102821c4990a0e 0x20766578499103a 0x1db43a78ee90a0d) (w 0x1e02774c5a10ca6 0x3c6421e8a390eb6 0x218426b84c71c4e 0x189c657891f2086)) (q (w 0x2432820c81d10aa 0x2d948208f4d0856 0x21642d085631dd2 0x189c48f82a10932) (w 0x3ba6657904310c2 0x3d36221843d1c4d 0x216c820c625109d 0x12646be8f3d2087))) (q (q (w 0x187465550458d0a 0xf7426b808ea08f 0x412624c8d66811f 0x52a1e5c9a70795) (w 0xa3c052504b81e2 0x413e31289a2a09b 0x2192828c68b0c61 0x107c1684d199a32)) (q (w 0x34647718f1920a7 0x337268cc8650d16 0xcd421588611682 0x153424c8f1915ee) (w 0x247c82288591a32 0x12ac824862d0c4e 0x3c40478d4a9683 0x1f945a08ff70012))))))))) (q (q (q (q (q (q (q (q (w 0x3464824862d1dd2 0x2d0665784ab208a 0x2d065a084991a1d 0x2ada66ec6851ea9) (w 0x28e4824854d0a7e 0x14fe82288590b42 0x215255bc6410ce5 0x218455184ab0a7e)) (q (w 0x115c6a4453f90ca 0x355c318858b0eca 0x2a8c29f8ee31a0a 0x20745a090450932) (w 0x207608c87648a7f 0x32bc4d18fd51e89 0x14fe24c81370a7e 0x14fa40ec1231039))) (q (q (w 0x132c38a4aa38d0a 0x10745578e9e9683 0xac713847d084a 0x342c2378d0d1682) (w 0x18c440e8aa310ae 0x2abe2278ab3092e 0xb1a5a0ce0f0a95 0x2dbc250861f131e)) (q (w 0x11f429983b90a6e 0x125c8148469024a 0x2abc2bb881d0012 0x267c42b4469986e) (w 0x18cc248831c8a67 0x161418e498f8c62 0x107c2834aaf97b6 0xc742bf85870bce)))) (q (q (q (w 0x326c1688d8917b6 0x219433e848d0a7e 0x21946f08e9c8a7f 0x267a64dc53f10ae) (w 0x14fc42b8d058702 0x68c08f87e49a33 0x216c29b84831a97 0x213c68a8625063a)) (q (w 0x219455c867d131e 0x3ba62488e9c9bc3 0x14fc42b8d191bc2 0x219433e89c31936) (w 0x326e2488fd08a7f 0x34dc097812917d5 0x2e1c02f83b69a33 0x378621a856f14b2))) (q (q (w 0x3d5608f81310639 0x3f4621d84411c4d 0x4cc7fbc12b0ec9 0xcd426b8e26a08b) (w 0x1f12824c503098e 0x1e048249055834a 0xefc49d505780ca 0x342c56780ed0902)) (q (w 0x4154269900f186e 0xc7482b8855089e 0x1e8c40282190b16 0x14fc42c85e51546) (w 0x3c6c2bf9042959f 0x2e12567cacf106a 0x2d9425f8651144e 0x1943c090490f8a))))) (q (q (q (q (w 0x16845678a1710aa 0x2a8c3d1853f10b2 0x194455786308ca3 0x161c6c246519546) (w 0x21845518bdb063a 0x1c1472a46518ca2 0x366464987c08e0b 0x4c45894a278c2a)) (q (w 0x16842a78512955f 0x2c8e5918ce2959f 0xa6e2b7829b0be9 0x389a5c2c1a90f89) (w 0x2e423f4bb5976a 0x34dc061861e9927 0x113c649846d0942 0x16c450040c38a16))) (q (q (w 0x188442d4c939f7a 0x410e311884e9e37 0x2b9c2368d0b1d1d 0x35245da84c310ce) (w 0x240614bb5889e 0x41262278ae69d1f 0x1f1482bc1a70f45 0x342c23784cb01f2)) (q (w 0x3a3c8248765074e 0x2ed442b844f100a 0xefc40e8480a093 0x415a82cc765020a) (w 0x149c016905901d2 0x11ac26e84070f8a 0x41247138fbd1a1a 0x2ed442b850b089e)))) (q (q (q (w 0x3e925dac44f1a92 0x2ed424587a3090e 0x2b6c6dd83c0976b 0x415e0988484a093) (w 0x13a2826c4272099 0x4540c7816102aa 0x29c039806d0eca 0x3cc2053c53307f6)) (q (w 0x2cb429380a9004a 0x186422f839b1472 0x215412b815502ee 0x2a847be818f090a) (w 0x1e8c3e2811f1a62 0x6c40d687810fca 0x18ec32d81b30346 0x107c2558805137e))) (q (q (w 0x1d5c4968421083a 0x11f208ac8570c52 0x2daa0b0c44f0916 0x5de2a68fe316a2) (w 0x10740bb90530229 0x6b43e24115883e 0x215c1fd8e27099a 0x410a08ac1151dc6)) (q (w 0x4c482141779972 0x107c33944e988fe 0x13a430a84551c4e 0xfec7d284fb09ee) (w 0x67442b44e98f46 0x14ce27487e50f46 0x107c32dc8ff1a91 0x2a8629984f709f6)))))) (q (q (q (q (q (w 0x389c26381970f89 0x13a43f285331542 0x5da0cbc3fb0f46 0x65c1fd8e27093e) (w 0x375c42744e989ee 0x13a420e84f78c46 0x58427144e9832e 0x13a4623844907c6)) (q (w 0x65e08a819707f6 0x2042299c1771d39 0xdfc5c88089077e 0x213c0928a9112da) (w 0x17442fe86050c46 0x14cc24d80a71a5a 0x65c31388050896 0x12841f184e710ae))) (q (q (w 0xfec27484e3093e 0x122c0bb40a7822a 0x132c3e281a70f46 0x58474e4115889e) (w 0x29c2748857083a 0x58408a8e2682c3 0x13a442b83fb014e 0x45647f847c814f)) (q (w 0x28b2053c0a71e35 0x28b429f41619cce 0x131c42a8b651cce 0x2a8c29f84ab0986) (w 0x5de053886310ae 0x3d340cbc1af0f01 0x215c55187a302ee 0x4520bbc0a710c6)))) (q (q (q (w 0x3bfa08ac41f083a 0x36ec56d84491862 0xf8c0bb84f307f6 0x2412225c0a710c6) (w 0x13a66be86310b02 0x29c4318ee902ed 0x47c433444b8896 0x113c23e45338922)) (q (w 0x138c3d184970bfb 0x14fc323817709e6 0x389c20e80a710c6 0x17f2053c3fb0896) (w 0x6c4053444b8912 0x320443040a782ee 0x118427b8e6682ef 0x12fc1a5816b0ed2))) (q (q (w 0x2e147bf878089ef 0x123c40281251bda 0x32c82183bf0772 0x5ac0b087691432) (w 0x3c6c1a584bf09ee 0xbec24241619d42 0x175c5e342fb8c3a 0x16662ba859889ef)) (q (w 0x13fa2fec06d1f99 0xec1db46059fa2 0x37da3b4c3c707a2 0x140a408c50b0af2) (w 0xc0a053c507014e 0x2d4a550c2c30256 0x6843c04b2d81f2 0x207408f80730fca))))) (q (q (q (q (w 0x122c22d892696a3 0x168462b874a924f 0x41025a9c5530df2 0x11a442d8b6b824a) (w 0x188c40e80f910c6 0x249e4938125109e 0x3ed25c2c93f0295 0x2e41ca4c4781fe)) (q (w 0x315e2258d030372 0x2ee23580bb0951 0x63a6f6c10b1625 0x2545d68e811cf6) (w 0x132c7854df7825e 0x3a0632089049cf7 0x31da750c3a717c9 0xa344df4c778cfe))) (q (q (w 0x3b8e31d8677182e 0x249c774cfa50f45 0x11b405c893a9e17 0x121c23f8ae71a16) (w 0x315c61b4f31889e 0x3d3622784891a16 0x12ac4308f311e15 0x121c34386049e63)) (q (w 0x1e8c7988fa50956 0x3b8a302c3dd124e 0x299481e4f318cfe 0x235a7dac9270f46) (w 0x389c785848715aa 0x415425586051f6a 0x1942302c9270f46 0x9fa328cde30d0a)))) (q (q (q (w 0x33cc2364f0b8662 0x24078808e9f6b 0x39c0f189d69fa3 0x3aaa315c30b0c56) (w 0xeaa755c50b0af2 0x1eea7f1c02b080a 0x9fa820c84d0636 0x287213fc32704ca)) (q (w 0x18a2193c75711f2 0x142c2c850538ae2 0x88c0f885490a96 0x38ec1e685eb0762) (w 0x17ae034856f0432 0x34bc11185c91c15 0x29ec09d4e0b8542 0x15c415187b6a0ab))) (q (q (w 0x26da82cc7b90f42 0xa34183445988b2 0x115c50d861e851b 0x93c00a850b0576) (w 0x3bc478424f8492 0x78c291827105ca 0xaec285820d04ae 0x187a4dbc24f002a)) (q (w 0x2fc82dc3070ce2 0x26dc2a282bb0172 0x9c417249b78a16 0x95a82ec1e30a46) (w 0x93c4db905d17ae 0x93e15d850b002a 0x6ec1268bff1055 0x78c478905c936f))))))) (q (q (q (q (q (q (w 0x34a282ec2bb0a16 0x2a2c1c9505f849a 0x24ec3a150618a4a 0x419683081e720c7) (w 0x41940f383951b9d 0x4186285824f20c2 0x1a42b88d3320a5 0x9341a6882a9a67)) (q (w 0x1c92830d061037a 0x174c2e24725877e 0xb94291800d06aa 0xe4c0178bed074a) (w 0x17443a143558a16 0x14940f387439276 0x417412b8a3706aa 0x151c2a18fab041a))) (q (q (w 0x1c94830824f0576 0x195c2e243558a16 0x95c30f820d1d5a 0xb940068a3708aa) (w 0x149429188f1074a 0xaec82e839503ce 0x142c3929061049e 0x3632127c3550772)) (q (w 0x93c00581bb140e 0x6ee285872520c2 0x23ba127c24d1055 0x3ac2cf88e31d86) (w 0x324293863d0196 0xee480b83ab18b2 0xe5422b861f1156 0x6ec2ba824f077e)))) (q (q (q (w 0x25b21aac50b0576 0x115c61346578b7e 0xd5416e80c891df 0x14ec55083dd094e) (w 0xefc1ca84570c3e 0xaec0dd8575049e 0x78c29342dd8a16 0x5c32b837f1436)) (q (w 0x1edc699839b05ba 0x115c18583070c3e 0x142c1ca8aa10256 0x14ec1d8824f0576) (w 0x15e442483b9077e 0x6ec2ba857711c2 0xd565fe8f4885bb 0x16fc30f84550019))) (q (q (w 0xd541bf896d102e 0x142c699839b0a4e 0x14ec1d8824f0576 0x38043db81e70772) (w 0x15d4424857711c2 0x27fa40bc1bb0af2 0xe9463649ff88aa 0x205c16e4a07801a)) (q (w 0x205e0f38a0685bb 0x1dd2503c4430161 0x24ea613c7a10546 0x142c4ff881711de) (w 0xb741dc83bf0576 0x31b66a083ce91df 0x31b26a0c4391246 0x10e46a087a114f6))))) (q (q (q (q (w 0x29ec0d787b894f7 0x31b607e803294f7 0x24ec0958657060d 0x70c29381b718da) (w 0x1d841cd86d1044a 0x248c15086291a66 0x29ec3ca877f0eea 0x153415d850b00fe)) (q (w 0xefc1d885790aee 0x6ec2ba824f0a76 0x25b40f18ed080ff 0xaec09580eb060e) (w 0x248e0dd8575049e 0x22c1ee83771201 0x29ec5fe890094f7 0xb942938359080e))) (q (q (w 0xe540f383a501fa 0x142c03f808b1246 0x14ec2ba824f0576 0x1fe1ee83bf0376) (w 0x1d3c5959055184d 0x1d7435d86d1143e 0x3adc31487610ebe 0xff417280cb0046)) (q (w 0x149c54681b70b7e 0xe5430f81e7074a 0xc1c085812b08f6 0x153415d850b05fe) (w 0x15d412785790aee 0x1fc1df81bb0a76 0x1dd2011c2dd11de 0x93c32b407fa0b2)))) (q (q (q (w 0x23be01181bb0aea 0x248e0f383a50a4d 0xbd469b85050935 0x3e442008aa1049e) (w 0x19b44b681e30a4e 0x248c49d84570c3e 0x15dc15d850b11de 0x6ec29d8575049e)) (q (w 0x8e01182dd077e 0x19b600684551369 0xaec22b89b5002d 0x23bc336839491df) (w 0x93c15d850b0046 0xee41df81bb0aea 0xc2c550893a8047 0xefc16e80231c02))) (q (q (w 0x1ee2011c1bb0a76 0x49c1ca42dd9e2a 0x78c1bb830700aa 0x32093c2bb03ce) (w 0x3a847f684a1080e 0x1374093816486ef 0xe8432b84710a4e 0x40641839017094e)) (q (w 0xddc1ca812b0d42 0xee42278b690c3e 0x142c29d8023077e 0x6ec2ba824f0576) (w 0x8c09584848047 0x101c6dc4127889e 0x79c7f682e50caa 0x4cc24241659d42)))))) (q (q (q (q (q (w 0x596081816486ef 0xddc0b2812720c5 0xaec285844f0c3e 0x49e01181bb0aea) (w 0x5960f1835b05c9 0x95c4ad820d0519 0x6ec2ba824f0576 0x6943bb428d8046)) (q (w 0x232c03f4377835e 0x11c63218ad880ff 0x376232ac1990f31 0xbcc3db465783c6) (w 0x48459942f38f42 0x4c47a487b68cdb 0x9c429346a1824a 0x254c0f3802f16fe))) (q (q (w 0x1a8459988e920c6 0x6ec2ba82bb0a16 0x418c0998b328eef 0x15d415d87771676) (w 0xe3c7a447778376 0x23be0dd85750576 0x1f6434b84bf17a9 0xb942cd8a570d7a)) (q (w 0x70c12d82950036 0x84411089b120c6 0xaec16481f1041a 0x6e03488d5049e) (w 0x6c1aa82f511dd 0x1b442a682bb0a1e 0x414c3ab88f90ec2 0xc2c3db81271156)))) (q (q (q (w 0x6ec2ba85791092 0x96e108838e8037 0x1fe43ec80fd20c6 0x6c350819b034a) (w 0xaec3bb830b0f6e 0x6e0dd857511c6 0x6c1aac12b1851 0x8c1aa401b8046)) (q (w 0xc2c33690628b37 0x6ec2ba82bb1c02 0x2cec09990628d43 0x3f2403f47778576) (w 0x79c2938131209a 0x10ac2cf813320c6 0x152c2e48d2f0be2 0x8c285877705ee))) (q (q (w 0x15dc3b086d10542 0x1d3c3af8a1f0a9a 0x6c2ba8dc30eba 0x166c35081bb0af2) (w 0x1e6425f87a880ff 0x8344f68a570f76 0xe2c1b5830703e2 0xaec28582e50676)) (q (w 0xa840dd8575049e 0x7c480d477791f2 0xaec0e181e3043e 0x6ec2ba824f0a9a) (w 0xd4c1ac828c8f53 0x1fc3d4877691ab 0x1bdc368859b0d42 0xa846e187610eae))))) (q (q (q (q (w 0x2354172407f8036 0xaec53988928eef 0x14e41088ac08f53 0xaec146896d060e) (w 0x6ec2ba824f0af2 0x1f0c5ef8a18851b 0x14e60dd857911aa 0x14e417281e30519)) (q (w 0x166c350884d0576 0x1f8a29cc1bb0af2 0x14e4477c1310336 0x24b42cd86a10f42) (w 0x6c03f8dc30eae 0x307a03fc1bb0af2 0x295c8318283051e 0x1fb42a582e5025a))) (q (q (w 0x1e240f881c30856 0x2fdc70587cd0336 0x1d3c0d282a313da 0x1d7c3ae86d1143e) (w 0x1eac0348dc30ec2 0x153415d850b0d42 0x8c2ba824f0aee 0x15e4093883d0542)) (q (w 0x1dda29cc12b0376 0x6945fb87cd0386 0x1eac6e187610da2 0xa8429c87a90616) (w 0x153415d807f107a 0x6c0938575049e 0xe3a03fc1bb0af2 0x1b443f689ed03e2)))) (q (q (q (w 0x1eac6e187610336 0x19242cb45398542 0x17241b585f10716 0x7c40cd854b060e) (w 0xa8415d82e913da 0x24b43b086d10dee 0x18a43ae874f0eae 0x17c4324838a8eef)) (q (w 0x152c18385c906d6 0x1eec50c8e870422 0xa8406582bb0eee 0x1d5c49687610dee) (w 0x14e4314875d0e9e 0x39c35045398576 0x390454086568c93 0x152c5c8828d0bb6))) (q (q (w 0x28643e18cef0422 0x21346e18757125a 0x15342858539107a 0x15e400d81270046) (w 0x1fc32480cb0376 0x14e647787a0851b 0x1d8435d810b152d 0x286474346578c52)) (q (w 0x24b432b87bb0266 0x195e06586290eae 0x1eac0348e2d1b85 0xa3408585390cae) (w 0x153403f80cb0c92 0x6c09381bb0af2 0x3ac07e906280ff 0x14e631586a0851b)))))))) (q (q (q (q (q (q (q (w 0x6ec2bb8e0110d2 0x418c108901a8c57 0x93c15d81e703c6 0x3ada324c1bb0aea) (w 0x166c32482e511aa 0x15dc03f862b0576 0x177452b46498376 0xb9417b854b1d6e)) (q (w 0x93c15d850b13ae 0x1fc31585750046 0x195e32481bb0aee 0x195c0f38b4f1e29) (w 0x1fc31587b90c92 0x149a324c1bb0aee 0x17c4055859f1fc6 0xa342e48047009a))) (q (q (w 0x10ac0e187db0a96 0x2fdc0d2879503e2 0x1d3c15189b11c16 0x4ec35b86cd0e0e) (w 0x2384150850b0216 0x136065884b00d2 0x1fec3ed825b0519 0x1924026819b034a)) (q (w 0xaec03f862b0f72 0x15e42bb85750a9a 0x13609380230376 0x1fe10682f71d21) (w 0x149c2de893d04ad 0xa3401782f502c6 0x177c4e482e505be 0x79c40b807f0a96)))) (q (q (q (w 0x27fc099813120c6 0x15d412782bb0a16 0x4ac02680230376 0x5920b1c53900ff) (w 0x261c4b68817020e 0x126c6848ed90d02 0x27fc2cd863b0906 0x49c026807f02c6)) (q (w 0x15d42bb824f0046 0x8e28582bb0376 0x1363c5819f0fdd 0x1fe3ed81ad1175) (w 0x1f6c083c1990ff5 0x18a44e78756824f 0x3ef42904163868e 0x96e0cb87a28377))) (q (q (w 0x212a29cc4750fb1 0x1e522cdccdb203a 0x6c4450462b8366 0x195e1df90628c93) (w 0x3ef40dd8be71c79 0xc8a350c5770a16 0x1ade18383050576 0x1dde07480f907c1)) (q (w 0x205e26184cf1c81 0x255a434c3470d29 0x3bc7f548d58582 0x28045748bfe91df) (w 0x15dc5bc45af8b5e 0x254e08d8c7e927b 0x11822a8c24d0aa1 0x6fc4ff83eb1a9a))))) (q (q (q (q (w 0x2214126882b0382 0x15347cc8550837f 0x6fc49687570c52 0x19fc46184f7102a) (w 0x6fe126882b0c76 0x15f41d88d331001 0x3e642e88ffd073a 0x93441588211a52)) (q (w 0x3fec00c41c18c42 0x20640d284870d0e 0x540e088150362 0x93441580110016) (w 0x3f5c53341c18966 0x3b8a02ec05d0d82 0xfae26c824d8d02 0x14bc42d850b1c15))) (q (q (w 0xf3c6978f9d0762 0xa844d880690432 0x17ac297885a8aa3 0x1e1a2f5c5e50b92) (w 0x173a360c8590386 0x74e0e986bd0e1a 0x2e7c09d869f0e91 0xc8442781f705d6)) (q (w 0xe2c3f281a50f8a 0x74c12c825f0336 0x142c36085f104f2 0x1bdc428880510b6) (w 0x26c43ae874f0d76 0xa843b086d117ee 0xe7c1cd8ca910b2 0x10e43c0842f079a)))) (q (q (q (w 0x18a43af8a1f079e 0x74e31080690ad6 0x17c42fa83c30bd5 0xe7e2f4855084bf) (w 0x1546380869f08c5 0xf0c2a88621076d 0x97c1cf85f3085e 0x1d3c4d881d30086)) (q (w 0x1d74368892d143e 0x18a43b087570ebe 0x15ac22d88510542 0x93a0e9c7a30c4e) (w 0x32f4127425f9f32 0xf0e2688fae873f 0x94a2f4c5791f61 0x1a0c69c42539306))) (q (q (w 0x1b060808c468bd7 0x349a386c0fb11dd 0x19fc602474989b2 0x2056249900e8f0f) (w 0x409228dc68b0a35 0x113c7ff482188ae 0x22162708f509057 0x23a477c5651951)) (q (w 0x184c238408f8012 0x256e1278e6a88e3 0x3b9a49cc63b1271 0x38cc3d4455f8abe) (w 0x14562aa85148f53 0xd922aac1011775 0x15a4288436186c2 0x260e06c896e8a23)))))) (q (q (q (q (q (w 0xa8a4c3c56f15e5 0x158c58142a38432 0x2ac14080a4936b 0x156c46942818166) (w 0x29ee2ad88709433 0x2a363dd80d910c9 0x2a5e1a3845d139d 0x9ac55f82690305)) (q (w 0x6dc6f38abe84d7 0x341ca87d695d3 0x16a2579c0170026 0x2c0e305854504fa) (w 0x2cee34386411a59 0x25b25a7c96d16ad 0x9f42a241c18382 0x2d2a5abc6131436))) (q (q (w 0x10ec2208af30aca 0x15342e88b3b142a 0x19da123c2470d0e 0x190411d8241122a) (w 0xeac003800d004e 0x764308843b0882 0x3e5415785b31c6a 0x1a1c2a682471062)) (q (w 0x184621d8428848f 0x418a48ac56b11c5 0x77475e4af3801a 0x2aa25bcc50b1b4a) (w 0x91459b4aa98aca 0xe5c6ff8746966f 0x110c5a54bbb872a 0x60c134803297cf)))) (q (q (q (w 0x2ffe1fd83f9157e 0x301626c835d0305 0x307e004800f00f9 0x343a613c1251125) (w 0x140a623c4d30926 0x3b46cf4c6d8d02 0x7747c88b0298ff 0x280479d850b03ce)) (q (w 0x16046c24a018aea 0x32a62ee8b8c9607 0x381a65ec3170f09 0x1364387843d0886) (w 0xf8c3a485e68e1f 0x10f4280470f8e1e 0xf646cc8c788e93 0x1a045fd4cef8c2a))) (q (q (w 0x1c3c0d7878e97f7 0x1c3e5fd848f0f62 0x3c425fdc9e71a8d 0x188c43d4d0f8956) (w 0x34a66d6853e9a4f 0x9ea460c8c111e9 0x454701853315fe 0x1a142818f1907f6)) (q (w 0x141a13dc7bb091a 0x131c7018533822a 0x1f7269cc685091a 0x140c13d8d39034a) (w 0x141a13dc685091a 0x9ec69cc50307f6 0x384213dc48d0d0a 0x1c144094d418ad2))))) (q (q (q (q (w 0x353606e8f249a8f 0x158c03081c7111d 0x15441db4d8d8542 0x27b436382ec8aa3) (w 0x367e1d3882a8d8f 0x12a60ac84c70951 0x376607b80e70e5d 0x2c8a6f3c4ab1705)) (q (w 0x19da591c6830ba2 0x6c445e4dff8c82 0x3f8c0ec8abe9c03 0x142c5748ced0a46) (w 0x48c08c872e957f 0x1e4631187909c17 0x39c3978b331771 0x20cc61387a91ba6))) (q (q (w 0x3bd2613c2bb024a 0x384615d80f701ce 0x349a6f3c33b1bcd 0x1e4609b8791184e) (w 0x123c613c1191995 0x1f740d587969c5b 0x5440798dd900da 0xc6413d88bd029a)) (q (w 0x6ae3c888e50922 0x1ff435881a10f2d 0x22f40d5811f1c16 0x239413d83190922) (w 0x1dbc11a41a18f22 0x299c37e89710daa 0x10bc01f852f076e 0x17c409d8a2f0866)))) (q (q (q (w 0x1c0c3a585f51362 0x168415086b50d92 0x1a41ce85691be2 0x1cd43b68766807f) (w 0x14be34f8c828357 0x3782053c687014d 0x105c38886ff0c42 0x21541ce8a591736)) (q (w 0x1a42d187a3124e 0x1d3c2888e551a5e 0x1d7c3ae892d143e 0x217421a86290eae) (w 0x14fc431856310a2 0x52c0658af48a23 0x375c1d888ef00b6 0x1d5c3af892d143e))) (q (q (w 0x74c24781250c52 0x14fc43185630a1e 0x202a2d1c51110ae 0x168c42a844f090e) (w 0x1794287851110ae 0x14fc431904310ca 0x11cc1cd8d328a23 0x2b9c46b86c10762)) (q (w 0x1e8c227848709a6 0x6943e28fa5124e 0x168e42a89270f46 0x29dc247881d1a6d) (w 0x12ac25b878110ae 0x2f140e9833b0eb6 0x1684402855f073a 0x14442b181610f8a))))))) (q (q (q (q (q (w 0x2e1a0b0c85b0b46 0x11cc1cd8b8500b6 0x269c49f8469092e 0x10d42fa874d1d3a) (w 0x14442d085630976 0x11a642a84ab0542 0x1e8c0d28c470f89 0x11a442b85a39546)) (q (w 0x21540b0886310b6 0x21542d1886288d3 0x215c21a890c8b47 0x16842b184690b46) (w 0x11a60b082a10a22 0x215c4098aa30f45 0x1d2c3a68c49134e 0x14442d085630bea))) (q (q (w 0x9dc75987648b47 0x1b6c01a80830112 0xd2434c817f0306 0x1fdc1eb833b067e) (w 0x32c00f80cd0956 0x37c44fa8e1d0c9a 0x2014496873111f2 0x16842b1885110ba)) (q (w 0x3c0c22f401f8a22 0x1cdc0d58971067e 0x71c27882790a26 0x158c364874b1362) (w 0xd603482a10b42 0xd46f8801f1449 0x215c3c08aa30f46 0x10d4219842f0872)))) (q (q (q (w 0x214442e8a390b46 0x11a415085110a1e 0x188400fc16110c6 0x14442d08fb882c3) (w 0x218c55188570ac6 0x2acc42a41ab82c2 0x864287839d0b16 0x584431852b0bca)) (q (w 0x6ac3a587310a26 0x158c28885a1003e 0x4dc0b08863209e 0x181442a4161803e) (w 0x14b44f641ab896e 0x5843d182a10da2 0x1a146a241c7803e 0x370c42a886308d3))) (q (q (w 0x14b639c87611dca 0x1d646e18bdb10c5 0x213c0e384f10e9a 0x14b436889ed03f2) (w 0xa8474e858b10ae 0x7c29581610f46 0x17942b185110b42 0x29a00fc2190a1e)) (q (w 0xe8c23940a7890e 0x2aac6158e3c82c3 0x88c5fb81f10386 0x71e03489a70d96) (w 0xaaa288c57f1acd 0x123432842ab8562 0xc6c08f88b68a5b 0x6b43d187e50f8a))))) (q (q (q (q (w 0x14b442b81b10346 0x18163168ca68b47 0x14b442b81ab0a7d 0x25146e687648357) (w 0x3d4c57390628ca3 0xc44328861d0586 0x315c61045a38b46 0x1e147a24651889e)) (q (w 0x3a722d1c5a3109e 0x14b442b85a30636 0xe5c0398e9e8b47 0x215c402847f1996) (w 0x1e8c5a88c230a5a 0x1ad629688570362 0x1b062968d4b10ad 0x18b471f83bb1209))) (q (q (w 0x18540d681510f8a 0x2014360847f0906 0x15dc35a852d10ae 0x168c41a801f10b2) (w 0x14b442b8e9d10c2 0x120c1d88a308d6b 0x1b2e2968fa48d83 0x213c4d18ae115d9)) (q (w 0x11fc241861d0c4a 0x216c36587a316d6 0x168c40286b50af6 0x216400f81768d6b) (w 0x5de35a85a3106a 0x4c69f84050155 0x38fc00383bb00a2 0x10dc02d842b0f02)))) (q (q (q (w 0x20d440283cd078e 0x30c443044058762 0x15742b786cb90b6 0x117c38f8707080a) (w 0x215c2d188350356 0x18c438a88670a5a 0x120c0bb86b50c6e 0x6ae493885508fe)) (q (w 0x149469f80251ad5 0x18640bb81ab0736 0x1e8c35a85a308fe 0x9ac20384e282ef) (w 0x186422a85250a42 0xf8c67183c08357 0x101c4e384e30bf2 0xf8c27144058a42))) (q (w 0x142c1e086db87b2 0x32040db4405880a 0x101413580330a52 0x215c2d181ab08fa) (w 0x48c40e89270a5a 0x1c540bb813d0282 0x1e8c29f86470c62 0xd5c6b50c6e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,77682819084263437972709545),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,76170850062908623948816496),(15,810710062112079913),(16,936845489248256133),(17,127008962437301),(26,566250630036050501543049970356173238771737),(30,77682782190751096599945312),(31,2535581006945598143868351033843732),(32,208923115102261),(38,123155906691168),(46,102769504914180969685262345),(48,89464348029139843910148101),(50,4612194980716322430993),(63,136354475507832),(64,6789226072426266509462),(71,8301958157964865077381),(79,6862963503626974257287),(83,1085491219550076980),(86,136904701436071),(91,15717068780757343856017412),(93,41542837540674451456251830144590848134),(97,571997517233665423436804153476),(98,100067639189659),(99,116010960257179),(100,100615649919123),(112,15717068780756244143063044),(113,548888),(131,136350046027805),(137,10604478561),(138,140751985582287),(147,136350046322808),(174,1126020867819806867),(176,8117540287063461625989),(177,563016480854868021),(178,9335083925129450070164),(179,118757524668551),(182,9187523502579437535272),(186,8892253978219175354504),(187,9187451425192981987352),(188,1135028614817218715),(195,557121078272726585324201902213),(198,7010614031154211373198),(203,98965710602265),(208,138550613057660),(213,75264081852681708831670296),(218,15089819494550180372486),(219,138554573168781),(220,16711852182),(221,71335183677961896652873934),(223,139099160649753),(224,105015642783865),(227,1042420777233988345677494951961),(228,13577312605487772336169),(231,1387164214124249093),(232,10773132750418941878276),(233,54407270237854403588948009),(244,810742502202318980),(245,14647097636781151133702),(246,68915560935102388437680260),(247,1026919682362613892),(250,2150190453584585897409895756611588),(254,10847144912193109417990),(265,819750800968704134),(266,1035923583082487942),(267,1035927981531652230),(270,186922681524277),(275,1896074823731028036),(278,1071983720075149447),(279,7969880750134456926341),(281,118760544657561),(282,1711436585126027349),(289,13577880060690088460329),(291,8892344070004005609577),(293,13577312602189103489072),(294,139103322210466),(295,1966243),(296,8486358050205779353750),(297,1335449),(298,8486326530506013008022),(299,102266259734690),(301,98966248226868),(302,89464532510089730620424200),(303,15571148963),(304,1878069770264682541),(309,76170444013854373186871444),(311,990879339733262483),(317,138555177050236),(319,105016045478050),(320,62871743390167550533894278),(325,14496882823),(326,1080963426908545158),(328,42041723999407240355317562715971682449),(333,13577312604387119833129),(334,1441214007326769197),(337,61151141169391593414703951045070233617),(341,1085469776657268881),(346,33551602663459632861003820),(348,819735405523927143),(355,837769598330101906),(360,16980492513),(361,11363433064927097757716),(366,136350046290040),(375,876598),(377,911196410662007376466395594776),(380,972878686864064662),(381,108863933538471),(382,11400596770701426606105),(400,6752283039184717062289),(402,855784546461073561),(403,207266331369517),(406,1135045107491635356),(410,1153045214162182289),(411,17181401243),(416,1387177408666705956),(422,132506655170726),(423,1387177408263987241),(426,13289054355),(432,9445584246136502468764),(434,138551150149788),(435,123709353795741),(436,8560320698774472663204),(443,10470162457),(446,8523220018653901873302),(451,1121523314164293729),(454,7969822202789545189511),(455,824256599485046934),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(463,139103590449315),(468,125358554316997),(469,116561924366468),(470,125358017388676),(471,125358554259588),(473,12101532543344930578500),(475,1468229558850871302),(478,1040455772629491847),(480,126457663250566),(481,1139534415615606868),(485,15532626928409852280840),(491,15053020595190753755202),(493,923326993851793540),(495,53803323994527478711566364),(496,932334193106534532),(498,76473450434678256271859860),(499,986377388634980484),(500,2515298597341762042045660530229276),(501,139103321735325),(511,72543814246061062355009672),(517,9335079442970500636820),(521,1085494518890291359),(525,13429734148748914237484),(539,12101532540045590077457),(549,16711852230),(553,576945348160388135326806384788),(556,1017933924859789459),(562,3394583752918306299924),(564,136904768757973),(568,9261305965379312730274),(570,68725181423645),(596,9224385467181551575197),(601,1335320),(602,123314344747336099095494722),(608,76471273520681237493497884),(627,1135030266232471708),(628,9445859002550700409038),(630,7969709596855741055110),(632,111225787599531549271654441),(635,16980517071),(646,15436906723),(648,1121523315909525673),(650,32644797613767974040444964),(652,107598567396306944564469796),(653,9335174029560744943764),(654,8597155632980245651604),(655,1153060607123431581),(662,136904298627124),(663,252565460565896254307178815494),(665,140752589619407),(666,8781695141208258961583),(668,8855139785649448198197),(670,9224448524173404684438),(671,136901278269492),(680,6896271830702133840397474879184902),(682,68916889244796382031970461),(687,4612231016111485395004),(708,5192923324204827137579405555449910),(715,76169005104756330701701150),(716,132506655170767),(717,136355549347945),(718,207266331320373),(721,1121515066552033332),(722,1711436585461522509),(724,71939646596776408078729384),(725,13429788193594314162220),(726,13429788191944442781740),(727,9335137995816192155860),(737,981897982156128310),(738,1135039063399170220),(739,9298244508218461790415),(742,111225344837137533896097839),(743,1648378493358686254),(753,1080995317645164718),(755,1139542662556950734),(756,1040457422299537541),(757,136905372786904),(758,71939646596776408280129687),(766,7674561691126296838279),(767,636377351706831180215142916232),(768,11363649242107258052628),(769,279808000370424893023302664236),(770,9224493561268451876998),(771,5608368697541545656344),(776,8892402623948269338766),(789,136349106503777),(804,123159530078233),(808,9187505488183948492932),(810,85772107767832),(811,1080990917517787268),(813,1153052361994469583),(822,8523224525002509590663),(841,824258248953766023),(842,4612172464368527114300),(843,1751958533056086060),(844,1787965337157812228),(845,68725651185684),(846,1823994134176776196),(847,15089819494548301324294),(848,41376907172466382389112919395623305348),(849,229252201357332),(850,1387177410411536409),(851,846777897163399315),(852,116558702321748),(853,34156139369251541321482288),(856,7969822201690033627269),(857,6715303975492518330420),(858,1121524414816878644),(859,74960411403106120388247702),(860,3514649),(861,3547417),(863,10810269458237556883522),(864,534835435416176508139328577561),(865,262474118076966323544475885574),(867,279793189258058012312113192982),(869,9187289258219780448308),(870,3481897),(871,563009333223923780),(872,3547433),(873,14352044320389790793794),(874,14499618272979467206722),(875,1783483730447679532),(876,1819512527802261548),(877,1135030266232471759),(878,208915598770235),(879,563012082607030357),(880,1121512867729973332),(883,3547445),(884,139104932921497),(886,14942340130748496445506),(891,3547457),(892,1657393389933207569),(893,3187015),(898,12138466566639385706537),(899,3481929),(900,563012082606972957),(902,959366236432547864),(903,1139537164662710374),(904,14610298737421724516418),(905,139104396042430),(906,9482747951909220589620),(907,756685010740740136),(908,1026900988382969956),(909,229254349103124),(910,4612194980716322463769),(912,454910295635566617),(914,1044962122311065735),(916,954843394345042004),(918,3514721),(919,1134987379439861884),(920,3416421),(921,196271215050812),(922,3481957),(928,307042076661112988414421516332),(929,1076487314333548676),(931,819735405523927094),(932,1013430876934627473),(935,3481969),(936,1035908187637710950),(938,684627416702812184),(940,3449209),(941,508966136084504593),(945,1008886589873487968),(946,810728206269186100),(947,1711436585461653564),(948,99143944953966092662456388),(953,657604719426961424),(955,7859245309593845407878),(957,815235655193903188),(958,8523224525002106986646),(962,1121523315305283753),(963,139104395690157),(974,1085491220020134095),(979,824258248752439446),(980,828762948898046100),(986,13577312604388730724423),(991,1040424433326628999),(992,136904298873030),(996,59847953106111429574983815),(997,107598382910851808959569961),(1002,139104932528281),(1003,132506655170758),(1007,132506251894929),(1013,711649014467035166),(1019,119688268305299409180672066),(1023,1026939476591943827),(1025,1121523864859746457),(1027,139104932700348),(1030,1387164214594281513),(1031,123708346982553),(1032,127008962322567),(1033,12101519022650443505689),(1034,9187491975735597891741),(1035,8302030245798761267240),(1037,4612194980715181514760),(1038,810732055700734004),(1039,15385724105081305604164),(1040,118760544608403),(1041,77380587629366377950445736),(1042,1153045214363582677),(1043,126457663250575),(1044,1711436583582441549),(1045,123709353918612),(1046,8523409173135913902233),(1048,126455112474729),(1053,1878056573977665577),(1059,1783483730783207455),(1065,1117012568181407864),(1071,8302030215556687446044),(1075,14698610838),(1076,4612172464368527114293),(1082,180876441518165),(1086,1603338648727232548),(1087,563009331076177956),(1089,4612194980714644938793),(1090,77380587431177754084917405),(1091,77380144857964065217847501),(1092,76472970819351584565772492),(1093,633901773896658352168423358680),(1094,139104395583647),(1095,2150098843603716459575852614696964),(1096,932341889620869256),(1097,6789226075725002719382),(1098,1333122667058069521),(1099,7859069664260307075112),(1101,1116972980930379896),(1102,7859141737249454194841),(1103,1153060605311500446),(1107,116558702215193),(1108,1035923583082487951),(1120,3726625141846561726484),(1121,16980287651),(1125,10604380185),(1126,104465954168995),(1130,860288146155643045),(1131,15101239494),(1133,139103724904623),(1134,7342659925882862485639),(1135,1603336998385786921),(1139,828761848849604741),(1140,855785096552554646),(1141,6936804533563372576901),(1142,779213455781740692),(1143,12101609103439419719688),(1144,8560320698774942154901),(1145,34156139364759487774007332),(1146,1387155418501259289),(1147,3383607),(1148,3416445),(1149,131401304367238),(1150,1071984270166614182),(1151,17181819091),(1152,66498963570875804693971084),(1153,562996686692261908),(1154,1153058959668330702),(1155,139104395952301),(1156,118761349963929),(1157,6936791010669057171596),(1159,9224421500926775935154),(1160,1387177408263856153),(1161,169328347684889),(1162,1135039055815188585),(1163,139104932954332),(1164,3121473),(1165,13540387581146570522690),(1166,1139534412461129885),(1167,833250051756556328),(1168,139104932921560),(1169,8707894651364148945029),(1170,14497259670),(1171,117110069207092),(1172,828762947891486870),(1173,828762948696793238),(1174,3416405),(1175,9335137996365948010692),(1176,8560329705973257527465),(1177,2629941),(1178,3449173),(1179,1153060609606656188),(1180,1139523418284335252),(1181,80273342496881),(1182,136905171460325),(1184,65894242622850078675615876),(1185,262470492037476332793191841836),(1187,855771350912123027),(1188,123155772080153),(1189,57732960210173972947640468),(1190,120960776315028),(1191,1153060607526084765),(1192,1139529467276009619),(1193,6789117975588439728263),(1194,833250047327371304),(1195,105015844151461),(1196,3416373),(1197,1153053457546207382),(1198,9445872508950931939516),(1199,9445872508949925167261),(1200,7674552683927042113669),(1201,1071983719404322982),(1202,382843355278901268),(1203,2924885),(1204,8781695141206178586793),(1205,126457663250599),(1206,105015642783906),(1207,229253879201812),(1208,3514709),(1209,9335178538108174377117),(1210,139104932921528),(1211,1153058409375244457),(1212,1153060607592603709),(1213,21542936680),(1214,950360688727212182),(1215,1139531666702352538),(1216,9445872500154570506445),(1217,1878047778421514265),(1218,113260906135695),(1219,12581188424408213659689),(1220,1121523865061073049),(1221,84122774044702),(1222,1711436583985127484),(1223,9445854489602069790888),(1224,209460992057364),(1225,563000534983155732),(1226,4612100382582011887636),(1227,14020088508101866258492),(1228,279256165802967060),(1229,13171484234767120736297),(1230,125732897434903800833507376),(1231,98966650495028),(1232,7969952807728494739589),(1233,1121498015665127448),(1234,140752589553757),(1235,3449161),(1236,85772108308504),(1237,1121528813870047413),(1238,163283181535252),(1239,633901773527669423098173825172),(1240,10920940892388331929625),(1241,68916889258320926755881092),(1242,69124541577017122564941085918351458345),(1243,139103724937379),(1244,544758907139085310978716827701),(1245,86871619936280),(1246,89464348029142593159110694),(1247,17181941998),(1248,132506252443793),(1249,17181941950),(1250,10920981453922841731110),(1251,76171182117838041390874820),(1252,1139514621721690274),(1253,208923115102268),(1254,118761551593620),(1255,229256563753020),(1256,623994323909329235074650570885),(1257,1153058409375260841),(1258,229256563884092),(1259,828762948898160788),(1260,208915598639157),(1261,563005484933226549),(1262,1139543209023914143),(1263,100617260679327),(1264,139102919057565),(1265,9335097462319832735908),(1266,7674768858908179153032),(1267,1139514621251829917),(1268,8818584103762932449438),(1269,13134550210373489172521),(1270,10920981424784978264089),(1271,6715317487940734992405),(1272,1126024165750956215),(1273,124259512311991),(1274,229254349103172),(1275,1878047777884643353),(1276,9334881264245931221125),(1277,75262642718388286111776792),(1278,1535796198114762777),(1279,139103389311154),(1280,596759038729724023150413791413),(1281,563000536661000252),(1282,1878056575655387177),(1283,8301958167859664371848),(1284,563003285439946777),(1285,169333179719700),(1286,139103322153108),(1287,563000536660877337),(1288,8855464076159572877366),(1289,633898146676441616215547707565),(1290,9445818464106941382829),(1291,140754200363221),(1292,1135033558257049705),(1293,138000387637410),(1294,208915598811181),(1295,3514697),(1296,279805884528780543951089467400),(1297,186923755470933),(1299,9261387052716687892696),(1300,140754200305848),(1301,131956697014313),(1302,563000536660934676),(1303,12101519014403300991001),(1305,208923115102300),(1306,102815008792726),(1307,124259512311986),(1309,1026920776303419446),(1310,1026920778719633462),(1311,846777897297813668),(1312,70126220951326327857029282),(1313,12101573072442370629640),(1314,1035927979652333700),(1315,1035947775090065607),(1316,9445872477612233072813),(1317,1121496924677243028),(1318,1044961022799282245),(1319,1044961022798503973),(1320,54407860551667615931891737),(1321,12101573076292473503812),(1322,5132024103121443089840328007811204),(1323,851279847053607069),(1324,12101573074642400837702),(1325,1157562008733712484),(1326,141303955292272),(1327,76472970819332340091953300),(1328,1153017173662515359),(1329,1481731011212910617),(1330,120410818732189),(1331,186923755413524),(1332,8560320698774472466596),(1333,8744698052668835012676),(1334,6715326495144419672197),(1335,1121499673590669445),(1336,7674633757517367353480),(1337,828761849185280148),(1338,127558852821199),(1339,8117414155484079988869),(1340,1121499673590669476),(1341,1035927977974374454),(1342,1121500773102297238),(1343,9335097462319832473764),(1344,186930197864468),(1345,1153060606586691772),(1346,140754468847806),(1347,136904768659640),(1348,1139547610023633080),(1349,8560320698775009263749),(1350,9297969744653746610197),(1351,208915598770229),(1352,137454926880927),(1353,10920927384338228887560),(1354,7674638263315883761806),(1355,15385147554161062486037),(1356,1044962122512515238),(1357,8892267487367984693388),(1358,1126024165952250003),(1359,6789226077374270161046),(1360,101167352037523),(1362,594278926303732229409510375560),(1363,138548935098465),(1364,1896081970825044053),(1365,1121523316177813670),(1366,8117414164280441471121),(1367,123709353812127),(1368,1116972980930379831),(1370,138549069316193),(1371,17181819099),(1372,16980582638),(1373,1121523864859648153),(1374,124258908332187),(1375,2810232856133857735116150668656142205842595988),(1376,1071959526927032454),(1377,113260906021007),(1378,116558836539476),(1379,100066162122806),(1380,123155906297881),(1381,1121523865061089433),(1382,136904768413849),(1383,13134644792563942072388),(1384,4612194980716322660377),(1385,5132068668962635871980456785469597),(1386,1013430876934627527),(1387,136904768397465),(1388,69823804902881143901438114),(1389,14698610886),(1390,118760544854163),(1391,562996686692261913),(1392,896317493198864519),(1393,846777897162416149),(1394,5192920848324748566822155634442396),(1395,14497235079),(1396,76171182140351088638009492),(1397,576945348049707671985134567577),(1399,7969822201691711414405),(1400,563009332753899549),(1401,8855419053362740609158),(1403,1153054010859258063),(1404,129757943210147),(1405,9445746394416664912029),(1406,9445818456959042035869),(1407,1153045214363582621),(1408,569509848836932697064733999257),(1409,136905372770529),(1410,576949881743009249869457408150),(1411,1139547611097129129),(1412,972878684850667653),(1413,1121523316177961144),(1414,9334881263145278742681),(1415,8523251547150365376687),(1416,10470228065),(1417,15101239446),(1418,846777897163235461),(1419,9224444009028099834023),(1420,139104396026044),(1421,1013411081497002120),(1422,6862963503626974314631),(1423,4219251281449836056367211893276805),(1424,614090803816425136157474750630),(1425,9187564043776405520481),(1426,1022420481855627428),(1427,1477242804748230673),(1428,117111143178393),(1429,72543223797123918272233608),(1430,7969952822022145908869),(1431,8855396506223854534768),(1432,1080989263015518249),(1433,8523224525002509566087),(1434,855780147139362961),(1435,138551150108828),(1436,14020088505352013185053),(1437,132506655138011),(1438,9445561728687987327138),(1439,828762948898250902),(1440,1153052361994322086),(1441,8892371076209278525576),(1442,8117414159882394960005),(1443,1080961229026295973),(1444,792725353370058887),(1445,1026940575633997924),(1446,9335065929974743187604),(1447,1153054008040325282),(1449,4612194981816908152849),(1450,1135007172124975158),(1451,75868876875959185482023074),(1452,1135033560404377661),(1453,100617461948569),(1454,1130533264211607716),(1455,1139543209158287522),(1456,1135032458745126981),(1457,9335137999114860945570),(1458,98966516506685),(1459,633901773527669425846952894612),(1460,7859209291242790887558),(1461,810732055700496436),(1462,1135032458745421929),(1463,68916815471344631917691028),(1464,139104060407996),(1465,1878069771674361916),(1466,6752265019837868179496),(1467,1026940575633998021),(1468,70126220964851420994281604),(1469,455617249381100916695742120071),(1470,860283745827127432),(1471,846777897163571333),(1472,1139547611097522392),(1473,564567155771016743521914953876),(1475,12101573076292473487368),(1476,140754200207544),(1477,13134644792564009181269),(1478,6678505075586893078685),(1479,4564077015301645584507787325751447),(1480,14698463382),(1481,99516473909395),(1482,4464580466589988864025),(1483,1531292598890307652),(1484,1117018059497611305),(1485,1531277205727518788),(1486,539798683504848137909903179916),(1487,1648378493358686247),(1488,8117540287063797440669),(1489,136349643374689),(1490,972878686729740435),(1491,8117540287063797440645),(1492,131956697145449),(1493,186931808477204),(1494,6383334645262242160775),(1495,132506655170695),(1496,9445872508950931800237),(1497,1117020816129425449),(1498,1040457422299627572),(1499,1878069771674361948),(1500,138553901154425),(1501,65287971693400873659039798),(1502,1116980128896811128),(1503,8120721449),(1504,140754468397215),(1505,229254953140309),(1506,544992736295223381),(1507,16980517102),(1508,1157556511042060466),(1509,16980517054),(1510,9482743478551666491582),(1511,1135007721545826428),(1512,76473819441644812828483746),(1513,137454457176239),(1514,208915598639163),(1515,1044962122512392367),(1516,9335178530961348853917),(1518,8892375605650248040624),(1519,6198808653876867432469),(1520,132506655137982),(1521,1135012121739755550),(1522,120960574849172),(1523,68917073734766663813963876),(1524,12101532530699875459097),(1525,972866589752868996),(1526,108312969494662),(1527,881451090740431394915691765796),(1528,12101532540045589946385),(1529,1153054010859167901),(1530,9298285049411402465470),(1532,3088713),(1533,76473782525628771802038429),(1534,855784546461073567),(1535,5111684741020732026052410554253445),(1536,623989487689483388551901184148),(1537,139104395993295),(1538,9335065910729531097228),(1539,828762948696850585),(1540,139104395952316),(1541,139103322153156),(1542,9445818460806795624557),(1543,1085495069049110694),(1544,262463237744567271133242507268),(1545,139104395632813),(1546,15973769406),(1547,77380587633858430155210914),(1548,14295810198),(1549,9335169515514481582200),(1550,76473265944715673285705885),(1551,92369178484873),(1552,8412688192243149996164),(1553,14496637063),(1554,136905372795093),(1555,14496768147),(1556,13288784019),(1558,9445872507299181199522),(1559,72844459150362295791755409),(1560,136905372786785),(1561,126458064961591),(1562,1153054007302045855),(1563,136903963353236),(1564,9335174030109158318237),(1565,101167352135839),(1566,139104932954300),(1567,9187437916045448609925),(1568,16980582590),(1569,1013429776952729733),(1570,111225787599528250737033264),(1571,136904298897565),(1572,1878069770869022805),(1573,1130504673687797908),(1574,1765467134257324038),(1575,1044962120431878294),(1576,9297978721614351212598),(1577,1040450275272474759),(1578,1878069770600489028),(1579,1121513416076468356),(1580,1080983771162443888),(1581,139103321907359),(1582,131956831289399),(1583,2695489),(1584,70126220951332925597876358),(1585,1697914239492603912),(1586,972894630655205523),(1587,131956831862896),(1588,126459139506276),(1589,1080995317645164735),(1590,139103322210520),(1591,1139547611097506008),(1592,9335174029560946065580),(1593,881501563393400291938766487556),(1594,101167352160415),(1595,139104395894989),(1596,1035946675645563014),(1597,8523224525002509770911),(1598,6493970066010503446663),(1599,990910679572783251),(1600,136905372795096),(1602,64381498707634834069553192),(1603,3837377681477190844452),(1604,120960574726297),(1605,123709823819984),(1606,65289853518022462789550213),(1607,1121527164670107874),(1608,131407076188294),(1609,72846304058987637320040653),(1610,1126030761008660642),(1611,981886983952621719),(1612,140754199969945),(1613,136904701190297),(1614,136904298922168),(1615,1139547610023387289),(1616,169334790389813),(1617,9445872513900143747292),(1618,563005484933226556),(1620,72241840932982248428527773),(1621,123709152288921),(1622,7859002106416599171193),(1623,136904298659993),(1624,6198808617041080418325),(1625,1711436585461653557),(1626,37783101295547712826540092),(1627,37783101295547712826540085),(1628,118761350160537),(1629,1080989266169765993),(1630,1121523315305259177),(1631,7969822186296535294085),(1632,7969822188495894093957),(1633,55314555042511816999641128),(1634,169334790922293),(1635,7969885253736097693849),(1636,4169419058309610512425),(1637,14496743571),(1638,50780529785106249844572200),(1639,7969822189595405721735),(1640,65288783350142316842197125),(1641,1121522215793647785),(1642,972878684850651271),(1643,9335178527112722612397),(1644,8892375604550803300525),(1645,131952670613609),(1646,1121523315909484751),(1647,1153058409979633848),(1648,6198813158030546354216),(1649,9187550532977523703905),(1650,1062977070912282788),(1651,1261089810957910024),(1652,136905372770488),(1653,6789108968389319204997),(1654,1121526065091354820),(1655,138004146094285),(1656,9187519006128649724039),(1657,119311306784792),(1658,1121527164602982497),(1659,819735405523927161),(1660,12101573076290526978065),(1661,8449437547608159789189),(1662,1531279404817883156),(1663,10470162529),(1664,1126026915805282482),(1665,16711852167),(1666,860288146222096436),(1667,563012082606710825),(1668,16980385982),(1669,990910679573217413),(1670,972894631594926228),(1671,707146514753626173),(1672,7268863942938726662278),(1673,14295687321),(1674,139104932790456),(1675,139103322202266),(1676,1040450272051323012),(1677,140753663025311),(1678,140749233709206),(1679,981901280825409620),(1680,1139547611097522360),(1681,139104396026076),(1682,1153054010859290769),(1683,138550679928953),(1684,9445854480804030152756),(1685,136903760969752),(1686,140754267545831),(1687,13577312605488242360361),(1688,14295490713),(1689,544974042382540825),(1690,140753663287486),(1691,1040450272051249284),(1692,140752589619405),(1693,169330495365149),(1694,616566985794377865346520776836),(1696,10920927384338698674184),(1697,8301958157414907936913),(1698,1153058409375604949),(1699,279807093713003214743483523097),(1700,127008090243279),(1702,454910295165706269),(1703,238048294379540),(1704,1139547609217867924),(1705,1391669466240819236),(1706,71335183677961894102401192),(1707,118761148588167),(1708,636377653311096785366848798888),(1709,9150292209824074612856),(1710,1711436585126035509),(1711,1153045214162198733),(1712,139104932823228),(1713,9187325324955051303060),(1714,1139547609218261140),(1715,136904768757976),(1716,123709354016925),(1718,3394583752918306299933),(1719,828762948898177174),(1720,71939646596753318401589398),(1721,1071983720276615337),(1722,1013431426018992285),(1723,1040457421293019305),(1724,118761148637319),(1725,15973441691),(1726,1153058409308528856),(1727,1950127363832848409),(1728,1139547611097530552),(1729,127007687172231),(1730,136905372795105),(1731,711649014467035233),(1732,16712007905),(1733,819740898182479925),(1734,3300664114626700120078492523743904427856248840),(1735,9187437916045448609949),(1736,9445818447060484243615),(1737,8892402627796626940069),(1738,139102516387993),(1739,139104932864184),(1740,16846094471),(1741,13577312605488242499632),(1742,139104932921557),(1743,1031448024021368965),(1744,77380144857966262831538351),(1745,1008926177124515936),(1746,1040457421158785193),(1747,136905372795064),(1748,120960977617050),(1749,1121520016770375833),(1750,1153058408301502617),(1751,1013428677374484637),(1752,9187518980837935972488),(1753,10604380257),(1754,136905372786872),(1755,1657386792662138897),(1756,1135039063399170237),(1757,14698610823),(1758,10604445793),(1759,9335047910074916995096),(1760,139104932454559),(1761,25233924209),(1762,981897982155882520),(1763,981889732597473426),(1764,131956831363177),(1765,6678424000340991131676),(1766,14497013907),(1767,1085495069049110726),(1768,65893504541391559796605070),(1769,6789217068525815013509),(1770,8560068465856640852101),(1771,123708347179161),(1773,954848886466486293),(1774,131957436235919),(1775,138551150149807),(1776,54504960172517621447189610234234044457),(1777,16711950520),(1778,972878684850667541),(1779,564556275180313724037888712765),(1780,824258249356419222),(1781,8523251547150365376681),(1782,15101239319),(1783,1031427681043259561),(1784,229254953082900),(1785,136904298651829),(1786,31435797822528365793714184),(1787,490275338650350545486725841031),(1788,1121524415823880375),(1789,1062977070777532485),(1790,113812205461654),(1791,17181663422),(1792,138553498501145),(1793,1135026966690889852),(1794,130307229155533),(1795,1035947774888738918),(1796,9335097462319832539309),(1798,1116994424628510761),(1799,17181819107),(1800,60150848751905175040630933),(1801,140754199945369),(1802,16846094486),(1803,136904768757944),(1804,6678482547142590365841),(1805,1071984270166999175),(1806,1531292599561445461),(1807,277331515939669825596911108140),(1808,136905372786914),(1809,972878684850643080),(1810,1121523865061089449),(1811,981897982156111924),(1812,196269604307029),(1813,10330559516385485201430),(1814,15100747923),(1815,136904634441934),(1816,309519165997544756919495245870),(1819,1153022671958827161),(1820,972878686863958152),(1821,12101532530699741241369),(1822,1121523316177797284),(1823,534850247008262335703962157190),(1824,981897982156013608),(1825,9335137989765656494239),(1826,105014904504479),(1827,1153060604975931550),(1828,59243416400319521383055493),(1829,756690507694317608),(1830,855784546662424726),(1831,139103322153093),(1832,8264952076524132671509),(1833,1040435979809628329),(1834,13577312604388730732585),(1835,1441214007326769193),(1836,7600914334117428117648),(1837,1842030525804879918),(1838,524930707393739126153064914969),(1839,77380587336599963356659860),(1840,1153052358907191447),(1841,544992733677715504),(1842,9224453027221464146073),(1843,810733705034899477),(1844,137454457053343),(1846,76472823227379098217324640),(1847,107599010140684363212816420),(1848,83572547641368),(1849,6457121613859492298888),(1850,6494042131301458346120),(1851,8264848494286016135264),(1852,1085494518890176674),(1853,8080633258427125235852),(1854,626464157218677831915835392145),(1855,140754267267271),(1856,1153053461439013070),(1857,981897982155915292),(1858,77380587633858429484122274),(1859,6678405983748827086872),(1860,6752319077325906935860),(1861,141302344679536),(1862,1040432131384615062),(1863,69823915677937673759375507),(1865,1153054010859290831),(1866,55314776489015142687940758),(1867,9187491959788853706900),(1868,1121522215793655977),(1869,5111761501465224958596606862622853),(1870,98966247841844),(1872,1031445275242299525),(1873,6715317473097328017428),(1874,136349911810073),(1875,6936754980772325261445),(1876,1153058409308151977),(1877,1139537714687090857),(1878,8892375605650314879142),(1879,9150598491985956544632),(1880,9150598490336890331256),(1882,1139534964633034933),(1883,136349912072312),(1884,105015575683230),(1885,9445818459706075824262),(1887,55617266207344130883035289),(1888,123157516566557),(1890,70126220762169095992148113),(1891,1139547610493132969),(1892,6789217066326523355284),(1893,1013431426018943123),(1894,4612194982366664163413),(1895,13577312604388730724400),(1897,137452846563503),(1898,623994323909329235074583462020),(1899,9335128966624020021405),(1900,139103724904655),(1901,815249950523097250),(1902,9187559513783263952992),(1903,136905372786917),(1904,116558433886292),(1905,140754468700322),(1906,1603340847951945813),(1908,123157383151668),(1909,114856513184054455839531061),(1910,136349106503711),(1911,9224453027221933908118),(1912,136350046027873),(1913,77682044239922806981468310),(1915,1121523313090568342),(1916,187472437223453),(1917,138548666663009),(1918,1035927981732978822),(1919,126457864577158),(1920,13577744987886713684072),(1922,9445818456959310561485),(1923,229253879078941),(1924,37783101313563761207443516),(1925,860284847150874779),(1926,136349911810145),(1927,1153060608331341983),(1929,9445872502351244574879),(1930,136350046027801),(1931,1116979577059778585),(1932,1153058408905703577),(1933,126455917781044),(1934,9335137994716411772982),(1935,126454441230433),(1936,139104932913359),(1937,633901773121597825559500619800),(1938,454910295165706260),(1939,12101573072442370629649),(1940,8818399452329718177942),(1941,1117024664285020265),(1942,70126220951332925597876375),(1943,12064553466461813907462),(1944,139104395952290),(1945,8855247895680609230900),(1946,9335137996366081876130),(1947,5030582337589516297595148469174392),(1948,9335137972723360481437),(1950,1153058408301519001),(1951,8744603462786566275220),(1952,77380587548272994267971741),(1953,3726521559055132393513),(1955,833265998702641177),(1956,131951999451161),(1957,86871888822300),(1958,136903963353250),(1959,92369446043673),(1962,833264898385633431),(1963,10920940892388331929607),(1964,136354475524216),(1965,74959046177398833338679416),(1966,1139511872942481555),(1967,123155503644701),(1968,15033663640),(1969,131956428636185),(1970,131956428963952),(1971,123157516566553),(1972,92369446510632),(1973,5132066189757494779438413634535448),(1974,1121498023382663192),(1975,1130507972356915350),(1976,55314702657001202174312593),(1977,986392782670373014),(1978,1337624618693206057),(1979,1035908187637710969),(1980,100065759469622),(1981,126454038192152),(1982,137452846440607),(1983,7969682573058819367045),(1984,136904701681871),(1985,6715317451105015078933),(1986,8486204891529061244949),(1987,8486204919017993052181),(1988,136354877866039),(1989,8412471989218493407262),(1990,1441220604396478512),(1991,125355600846953),(1992,116562259910788),(1993,1153060607929049304),(1994,126459139006569),(1995,65894058146376852752597022),(1997,70126220757667695589400738),(1999,9445872501801622470686),(2000,1139547610493493461),(2001,9335047913926496157736),(2002,123157382332441),(2003,70126147164368727669645445),(2004,101167352012950),(2006,932349587141869713),(2009,125358352932996),(2010,8117526774611486638104),(2011,68010121088617062100770900),(2013,75264229494182245739954328),(2014,1031444175731146949),(2015,68916889267328125742186644),(2016,116558836432921),(2017,9224362942036186472595),(2018,77380587593317786634698909),(2019,9335119967121145446562),(2020,936857034120347781),(2021,92368641335345),(2022,7674561686727914750087),(2023,72543851202621598884003984),(2024,8301958157964865118341),(2025,855784545655636115),(2026,1121528813870391512),(2028,100065759666200),(2029,6641530511650326749316),(2030,7859128210505706209304),(2031,1080963974248079414),(2032,72544109497576526230200526),(2033,14228693133),(2034,8523251546600273862791),(2035,123155772080159),(2036,123155906789472),(2039,1080995317645107374),(2040,1153053458754363542),(2041,9298167940976408625307),(2042,41875083675052245073436103541651505288),(2043,6752319061932744146996),(2044,1117024664956960958),(2048,186931808608341),(2049,454910295165706265),(2050,1121523316178034904),(2051,136903493197957),(2052,1013430876733325508),(2053,12987070831177568526416),(2054,6936754980772325261457),(2056,136904298897592),(2057,1121520016770392245),(2058,684627416702812257),(2063,55315034761450421757214855),(2064,139103322202328),(2065,7969822192893940629637),(2067,11806479219254102499369),(2068,136903493451924),(2069,131406136729750),(2070,995412629462950021),(2071,9445818456959042101453),(2072,846763051743076492),(2073,995397782834733202),(2074,10921017453581997211673),(2075,9187564039927376838863),(2076,9187437916043569447060),(2077,990910679572979859),(2078,98966650126361),(2079,1135030266232430748),(2080,9298280511169976664088),(2081,100067638714420),(2082,824257697989820468),(2083,123707071914137),(2084,126458535805134),(2085,7969700589106730434693),(2086,131402243891334),(2088,1139547610493493464),(2089,25233924137),(2090,10330933365181262250004),(2091,115462009970847),(2093,72241656596151948914507926),(2095,10939580516),(2097,131951194325124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751075 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3142538d010781 0x316480817d07c6 0x5ec6808329058d 0xf8c25184a10782) (w 0x31623e80c509c6 0x31422a84e31201 0x1c540d58fe3074a 0x191c31b8631027a)) (q (w 0x249c35a852d0a7e 0x47c08c881d024a 0x3163d181770246 0x216400f8b6b0d95) (w 0x20d43d18177018a 0x6c429688570b46 0x3202062c52d10ae 0x124406241778b02))) (q (q (w 0x34bc0e3874c818b 0xa8421a8cf50b92 0x11e46bb41ab8ade 0x1a0c75443299dee) (w 0x215c0628e9c880b 0x15c45f440c58a5a 0x14b60448a9a8947 0x121229fc3b91bad)) (q (w 0x168e0eb8765077e 0x8dc156819f0f01 0x12141df876500ee 0xb0c2d189290fca) (w 0x204103897d0606 0x66c3d14081900a 0x24a43f280810b47 0x1d412d4081840e)))) (q (q (q (w 0x4943d1425b80ee 0x8dc1568781035e 0x3fda35ac081040e 0x20435a804704b6) (w 0x11e0238ff684b7 0x218455081331275 0x96c0eb80471686 0x95a023c081040e)) (q (w 0x37ac30b82c117a6 0x11e402804712da 0x25b47cd8bfd2079 0x25543d18207100a) (w 0x206023821905d2 0x81c0408dd5032d 0x86417489550f46 0x3dbc33d4081808e))) (q (q (w 0x25542d141978702 0x96e02382e90432 0x65c30e85370909 0x1e8c103903d071e) (w 0x204174821912aa 0x4c481e4081808e 0x8644aa87a30102 0xe3a040c2e9008e)) (q (w 0x96c3f287bf1d12 0x6bc3c08081208a 0xba44aa87a3040e 0xc1a023c0470432) (w 0x286c4f8408188f6 0x29c7d2419784ae 0x7c43089270f46 0x7e41a8bb510b2))))) (q (q (q (q (w 0x215406281d310c5 0x11c41a8861003e 0x12142a0867a814f 0x17245e68ff084b7) (w 0x414c3ae874f1a5e 0x21842b884f3086a 0x11c41a80a7024a 0xc9229bc0c510c6)) (q (w 0x185430e867b0a82 0x215c2478dd708fe 0x29e05381250a6e 0x2ffc2008d930065) (w 0x286c71380910306 0x126c1dc8147028a 0x1214180820d0a76 0x18544028f6f08fe))) (q (q (w 0x2d9419d86410c2e 0x414c3ab88f90c9e 0x12dc0628863106a 0x215433c868710ae) (w 0x174433d8047003e 0x7e053871310ca 0x215c00f81251d39 0x29c2e886790d0e)) (q (w 0x2d940aa899e803f 0x5143b2864f0192 0x126c1808211096e 0x1a1c30b8f6f10ae) (w 0x23e469b86790cf6 0x1c4c43290530eae 0x11c41a88050ba2 0x218c22d801f208a)))) (q (q (q (w 0x90c33d4091818a 0xa8427986910c76 0x74a053c861018a 0x1d3c0538857091e) (w 0x34dc7f886290eba 0x3ccc00f9045100a 0x3144318047106a 0x3ba2023c09110c2)) (q (w 0x11c42a89271626 0x341400fc01f208a 0x219c7e88e26808f 0x494247853f1a6e) (w 0x66c0cc87a30f8a 0x7c1c087e5100a 0x3dfa00fc04710ae 0x7c78d404781e2))) (q (q (w 0xa6a00fc0c510c6 0x17045b840918b4e 0x3262698500814f 0x346418f80772095) (w 0x3a020a2c82d023e 0x7c82141d387c6 0x209a00fc0c510c6 0x189c7da40c5884a)) (q (w 0xa6e1df8ad88487 0x14de285857519b1 0x22ba2d1c4871049 0x1a344c045a78972) (w 0x1b2e18587a88d6b 0x1bf66b48a651885 0x7a37fc1b11161 0x121c44447159412)))))) (q (q (q (q (q (w 0x84c5904765889e 0x1e0662990628edf 0x2d3472780e920c5 0x133c0b04791889e) (w 0x1e8e0918c5282c3 0x1f160f680e720c5 0x1f9607f80ed20c5 0x233a402cd111399)) (q (w 0x4ac831480b8c42 0x6843dd481d8266 0x12dc25d87cc904b 0x20d67b387a4904f) (w 0x3db42bb8d671ecd 0x9c479f484f9616 0x240a428c8ed0a46 0x21565aa87c713de))) (q (q (w 0x6ae80281ab10d9 0x215e1df8f2d18a5 0x170c7de8c650d41 0x352440487470186) (w 0x15dc427844f10ae 0x401c54546a18a16 0x1a862bb850b0d42 0x268c41b81ab10ed)) (q (w 0x6ae4278b0b0592 0x1a3c2fc8ce310d9 0x2f2242cc5770a16 0x91412485a9058e) (w 0x115442c85c50356 0x38f429184030b86 0x31841dc80091afa 0x213c2858577000e)))) (q (q (q (w 0x366c4e7874a8357 0x21b41508347096e 0x1a84435887b200a 0x216443b856f003e) (w 0x6ac0f381e51aaa 0x15dc2e488371afa 0xf2350c84f0a16 0x16a418e8ddf0306)) (q (w 0x171420386a119c6 0xb40148d5510b2 0x142c0d581e703ca 0x213c5858d7d0aee) (w 0x3e3448c8a8e8053 0x21b468c8ac68357 0xa440485771ace 0x27fa014c5771242))) (q (q (w 0x16bc65142c7858e 0x3de2350ceab17a2 0x2166014884f8922 0x21b2411c5af1045) (w 0xa60148859091a 0x3db242cc0550329 0x28243d247158e2a 0x116622c801690b7)) (q (w 0x33b242ec6e10f55 0x3e9c4e883a7080e 0x418c430c5770a16 0x27d2431c50b153a) (w 0x7244c9874b152e 0x1eac25b82a1068e 0x7c2e4886310cb 0x142c671866b0046))))) (q (q (q (q (w 0x1eec76f87b71afa 0x15dc56581b10f42 0x195c678486399a6 0x3b7c431800f000e) (w 0x218e56687ba8caf 0x115c82d83870909 0x1c9440e90630586 0x3b7c2bb850b19c6)) (q (w 0xc0431786769113 0x286c4b6861d08ee 0x15dc2858bd7032e 0x238c50488aa88ef) (w 0x195c12784768c5f 0xe9467685bf1dbe 0x6cc3c946579112 0x18be31787b6916f))) (q (q (w 0x6c443188650f41 0x274467185c90c5e 0x271c5f680271b62 0x3b7c2bb850b0cae) (w 0x7c44480070012 0x195e2bb8acd0046 0x30f2194c32919a5 0x11dc53f85bd04d2)) (q (w 0x26dc2bb850b1242 0x340232bc0290cae 0x1c945f682c308ae 0x3e4a431c5770a16) (w 0x202444c68b091a 0x25b405680818c3a 0x15dc2858bd7032e 0x33b471e826d049e)))) (q (q (q (w 0x2c2c17b8482815b 0x142c2bb854708ee 0x33b471e826d015a 0x11ec5e440ad849e) (w 0x2c2c17882f71556 0x1eb2178c50b1afa 0x23b624684779592 0x23b458582f10bd9)) (q (w 0x15dc566850b0262 0x17b61d2800c85e3 0x151c0f889ad13d9 0x15bc53183cd0762) (w 0x228415080d900d2 0x122441f88b90f5a 0x23b62bb850b091a 0x142c291866b10c5))) (q (q (w 0x368a335cd7d0aee 0x19ac2018d6710ce 0xbc449e88ed2056 0x15dc56680ad0736) (w 0xa432b8023003e 0xbc613d88bc815b 0x340232bc75b0f15 0x2b224fc645093e)) (q (w 0xa601483291dbe 0xbfc30d84791261 0x81c1888ef30cde 0x2b62bf89d31c4a) (w 0x2b44b484791ae1 0x15fc18882071c4a 0xca60d687c6815b 0x19164358abb1ef1))))))) (q (q (q (q (q (q (w 0x1234056884f10d9 0x1e1418b87148cd7 0x2b4436866b10f6 0x1c56335857f1242) (w 0x19123adc4b70dbd 0x2b4436857f0e2a 0x2b43358510815b 0xcec1cd8f08815b)) (q (w 0x1f1c080855508e6 0x21bc2d08563034a 0x6943e34511906e 0x124c28884d30c8b) (w 0x3d1c0d8886d0a23 0x19ae0148877015a 0x1d9460582db1505 0x6c4436868b0a36))) (q (q (w 0x4dc01480ad063a 0x248228dc66b10f6 0x20dc683887b092e 0x3b02335c02910de) (w 0x1f1c2278c530f22 0x21dc683887b1b2a 0x176c32d471590de 0x40a42648b770cb7)) (q (w 0x1c5409e8c371aca 0x341c43d866b0c5a 0x146c3d289a3092e 0x20dc43b802910de) (w 0x2d9c6c5451b815a 0x21c2e1466b8676 0x1e0c19a8c430502 0x20ec3648d4100ce)))) (q (q (q (w 0x68c43688890cd6 0x4f40a087e71276 0xc640918f550232 0x21ec31682a10922) (w 0x2b441b88771a0e 0xa443781371346 0x13542218508810f 0x19a20a0c3350b86)) (q (w 0xcec6c5859f09b2 0x1b24398883b0f96 0x5043c18067044a 0x5060e584911112) (w 0x32c0a5805b1441 0x21c0a0886d1e4a 0x21ac2b1862d1476 0xa840e584910a36))) (q (q (w 0x20dc43b8d0710f6 0x21bc09b89a3015a 0x1ba443d40878052 0x4dc4d188371a0e) (w 0x2b4043802910de 0x6bc3d2408790ee 0x7c52f86448283 0x20dc43787a52006)) (q (w 0xb6c19a85888c8b 0x123400f88890c8a 0x1e9480181410f06 0x2bea2c4c86f106e) (w 0x2bfc2e186458886 0x21ec01f89ef066a 0x123443980010b12 0x6c443681410f06))))) (q (q (q (q (w 0x162643788370f4a 0x3cb2335c4431b5d 0xee46a484830c32 0x1c5633585c28dd3) (w 0x1404517842b0e09 0x1c542638adb0762 0x168401f89ef0dd2 0x1624345862d10f6)) (q (w 0x21b424681410f06 0x21cc0008a3b0362 0x21dc05688370ac6 0x146c435802910de) (w 0xc72043c0870f4a 0x158c6a341418592 0x19340658de68a37 0x1f1c47c8df113ea))) (q (q (w 0x42d081a5006a 0x400c00f839d10e6 0x1626217883710de 0x21b42c48d9710f5) (w 0x3d9a2c4c029086a 0x168428d462d9b2e 0x21bc2c4862d10f6 0x21dc05688370052)) (q (w 0x341c00f4589810e 0x162465787a48c5b 0x1f5443d464d810e 0x1e94326886d0eb6) (w 0xa443788770b12 0x2cb44d04589810e 0x93c09181191776 0x21ac2278087092e)))) (q (q (q (w 0x3a45dd464d8b12 0x40a2374c44f1842 0x314c374822f01f2 0x8be22784970052) (w 0x1624435824f0c9a 0x3234610464d810e 0x21b43268f788dd3 0x341c288801e8c9b)) (q (w 0x21ec056883710ee 0x1624435864d1512 0x1446014886f010e 0x14443d286b308a5) (w 0x18dc43d8d07003e 0x21ac32684931512 0x21dc41b80870b12 0x2b4127802910de))) (q (q (w 0x54a229d013010f 0x328418990391986 0x1b9c3a786f90efe 0x1e843b387710eda) (w 0x114c00f8d07068e 0x1d9a229c0ad010e 0x206a288c3471322 0x16c039877f073a)) (q (w 0x32c74b815316ea 0x341c3d083130a22 0x21c229885d015a 0x494599893a88a7) (w 0x162615d80f701ce 0x21c2299013003d 0x1ebc1898c9c88a7 0x114e043802908a6)))))) (q (q (q (q (q (w 0x126401487090f5d 0x21c229849310ba 0x70c52b8a788c9b 0x2e7c2e7821f04ee) (w 0x17d420a86d50e8a 0x93c364874b05e6 0x1e8415087b301c6 0x32c0e18a4a84ef)) (q (w 0xe743988df11cde 0x12f425782770e0b 0x16843d085630dbe 0x19343cc87a10c5a) (w 0x124c24c885d0f5e 0x2b4014852b08a6 0xfe42844277810e 0x124c3428cdd16ee))) (q (q (w 0x11b4239845109a6 0x124c26985110196 0xfe66838ad1107a 0x14146ff843d17cd) (w 0x1e343f886850702 0x283c25581af0336 0xa41fc8c471146 0xfe613b8087015a)) (q (w 0x21c1fc8df3003d 0x114e6f9808687f3 0x34e1a880d31a9d 0x1f0c06987711965) (w 0x341c3e840d39082 0x34c00f81a50a13 0xfe413b80ad0052 0x18c2069c453003e)))) (q (q (q (w 0x1a2c043848d1bf2 0x3e82069c0d304f6 0x1edc80188ab1bf2 0x9de00f88c5193e) (w 0xa7c1a38f751a81 0x16c83180730f26 0x3a5c66a8153022e 0xc4c24c89650196)) (q (w 0x72c801839d0f6e 0x9dc13d88c5003e 0x3b7213bc8ab1092 0x1f621fcc4f30626) (w 0xfe43db81a5188e 0x4b4599427784ee 0x295c53786a720c6 0xaec186824f18f6))) (q (q (w 0x6943ec8f49025b 0x32bc3db43f984ee 0x34c13b830d07f2 0x34e04380ad0052) (w 0x295c13bc1ad0fb1 0x29bc6e9896d161e 0x93c3db866d0f8a 0xfe615d830d1172)) (q (w 0xb82229c37f161d 0x3d8c1fc451194ae 0x19360d887b687f3 0x1b944b884b71445) (w 0x1b9c3b889d88d4f 0x2b404383f9003e 0x1e02384c02901a6 0x4941174715903a))))) (q (q (q (q (w 0x342c2558708845f 0x1a9c45584890e2a 0x22e430e82c3101a 0x34c1fc801f068e) (w 0x23140568849010e 0x30ec6de46a78052 0x1224543844f15d6 0x37944ca47099172)) (q (w 0x18bc25b8491024a 0x72c35387091156 0xd1c45c8849118a 0x34c1fc801f11c6) (w 0x18be01480ad010e 0x6cc0658cd10f25 0x1204108839712ca 0x72c1278add198e))) (q (q (w 0x400c3db8125073a 0x2a8458490628d4f 0x2b34353853b077e 0x400c3db8491024a) (w 0x21c127822e8d4f 0x25446858714845f 0x6943ec870989be 0x1224227822f0f6e)) (q (w 0x231431786a71156 0xfe400f88491172 0xa4056808701a6 0x1c541618b0487f3) (w 0xd1c41d462f903a 0xfe41898f648d4f 0x1e821fcc0d3010e 0x354442e47458362)))) (q (q (q (w 0x33c06887658f32 0x37c3b240cf8196 0x30f206dc0cb01b6 0xe7442e47658b3e) (w 0x30f23b6c39b2052 0x1ebc68387bb0676 0x1db63b687ae8f03 0x1b244e280390449)) (q (w 0x158c0e587811076 0x72201cc2a10f5e 0x1d2c4e281fd04f2 0x145c39c87310da2) (w 0x1db401c869d0d8a 0x158c0e580e30a56 0x36c06780cb0542 0xa43d78d070f76))) (q (q (w 0x7c05687a107f2 0xe60438313061a 0x36fc067c3b90909 0x186c30c837d1cfa) (w 0x1db44cd851881b7 0x72c06580390b3e 0xfe401487af0ac6 0xc3400f80ad0f42)) (q (w 0x217201cc0870626 0x1c220fec7af1e4a 0x14663138cf3089e 0x1eec01c8b1103fa) (w 0xa43d087af1a0e 0x7c18983f9015a 0xe60d88087061a 0x7f622784890e11)))))))) (q (q (q (q (q (q (q (w 0x213234ec67d1781 0x8bc42e875b0faa 0xa442081b10f42 0xe41fc8087015a) (w 0x20841c38aa08d8b 0x24ec108897c870f 0x1d6c3d747098e2a 0x1e6c0968b108e2b)) (q (w 0x4942c487a8825b 0x1c22096c12d0b13 0x124409283871612 0xe1e04383f90072) (w 0x36c2558bc31369 0xe7479280cb1cfa 0x6cc28c877510ba 0xa8468387bb1622))) (q (q (w 0x4b400f87af049e 0x9141fc86c50052 0x68c3cd81310efa 0x6c41c38039010e) (w 0x36e8038c3e8073 0x1f12096c2c914a1 0x18ba1c3c2bb0cda 0x12242278a8701b6)) (q (w 0x2cfc0928f5e81b7 0x29bc4fc89c90f9e 0xa344a44519849e 0x7b41c38b330f5a) (w 0x7b615d8519103a 0x146c382842f0069 0xe1e2d0839d0ac6 0xbc41c385890f59)))) (q (q (q (w 0x22c406d88a103da 0x36e41f88b51102 0x7b641f88b10c5a 0x22f480187d50f59) (w 0x7c41f88b103da 0x8bc45040db81b6 0x2b404383f901b6 0x8be01c80d30052)) (q (w 0xfe21c3d03302f5 0xa4056808703da 0x25220f6c03901a6 0x1eb40f688bd03fa) (w 0x21c06d88a1045e 0x34c01c802907f2 0x1a743f740db815a 0x7b618987ad0336))) (q (q (w 0x22f20fed0031141 0xc3400f8d0703da 0xe4458883f01b6 0x2b404380d307f2) (w 0x2b343d640398052 0x2282043c57b2006 0xa44588087184a 0xa601c857b10da)) (q (w 0x20fc43684050071 0x26ac00f40298052 0xa601c886d0052 0x21e26b84c70019) (w 0xe4056c57b1b09 0x213c2f540298052 0x3042069c0290072 0x6743fe40db8682))))) (q (q (q (q (w 0x8be0d8802883db 0xe42bd83811645 0x68c3cd80d30052 0x34c66f80290626) (w 0x342a014c22f0072 0x1a0c01440d3a05a 0xa8427840298072 0x8be41489428073)) (q (w 0xb1a1a0cff302f5 0x1b6436342c78012 0xc01385fe87f3 0x142c4bb8b791b4a) (w 0x1b41cb40038aee 0x11aa202c14b008e 0x3082278c44f0912 0x34644dd451981a6))) (q (q (w 0x113c6a4879901a6 0x12cc69581ad0f56 0x11a43d6457b8636 0x15fc18d87ab0af6) (w 0x11a4695878488d3 0x15ee38a87b688d3 0x12343d683171b6a 0x2b5c22d8003197a)) (q (w 0x31322c4c4690afe 0x25d43dd45ff800a 0x15fc56b83170b12 0x18b633e8ee28b13) (w 0x12ac23484b70f76 0x36243d6462f8966 0x18be2bf862f0d8b 0x1eba363c57f1b11)))) (q (q (q (w 0x117c1cd8e3d0dbe 0xb340e18c310f6e 0x1dc43b586e7126a 0x18bc1a386c70f5a) (w 0x193c2348589003e 0x162400f862f068e 0x168467287ae88d3 0xcbc62045898b3e)) (q (w 0xb14680432f93fe 0x123482842c58c7e 0x18b47908dbe8c5f 0x18bc3d684b31622) (w 0x326c2bf84690f76 0x18be091906288d3 0x1dd231fc4930a05 0x1e646e281a9066a))) (q (q (w 0x18fc26184d3099e 0x1b12249c6850926 0x15dc6c4463f8aee 0x2b605687ac8d8b) (w 0x1d2c72a842b0a0d 0x1684342848d13aa 0x11a43d087b70ac6 0x1b661b882b48d8f)) (q (w 0x17c05b898714cd 0x7cc11182ed00c6 0x1ecc014852b056a 0x11a43d085630b42) (w 0x1bac1a58d07082a 0x395420a86d90d92 0x1d2c01c85a10ac6 0x1ebc3638349067e)))))) (q (q (q (q (q (w 0x1ecc24987ab0c7e 0xa843dd852b0052 0x11a43d080ad0f6e 0x1cc477240398f5a) (w 0x1edc2d085630072 0x1eec31f87af015a 0x124c3d584690f42 0x236c7b540398f5a)) (q (w 0x28a418e88891db2 0x12cc23482e90d16 0xe63d680390052 0x2b624c8d5f1e31) (w 0x2d2a05bc5db0cf1 0x2b462c8e411a0e 0x36b400f8c4105e2 0x37fc2f58d7d016e))) (q (q (w 0x7ce1b584990d0a 0x7c68389c305e1 0x35f46d688b91162 0x124419fc83f0bd6) (w 0x11a401c81f306d6 0x124e2488038882b 0x654003804711f5 0x24f401e811f1a32)) (q (w 0xd1c44188b11616 0x19f417887ef107e 0x1f1201ec6831172 0x53231fc763057e) (w 0x6a43e780f3023e 0x1ac4667863e8d8f 0x2c2c363c6c70f16 0x124c01e801f0632)))) (q (q (q (w 0xdcc3f784150d06 0x11a4014836b03e6 0x7a01ec0390966 0x22e44588d070d8e) (w 0x3cc7f341f3907e 0x1e2c358863f19aa 0x7c0f987ef033e 0xbc458588b11a0e)) (q (w 0x20fc2f588b91a2a 0x31c475c89c283e7 0xba40c28cc90676 0x341c178867d0052) (w 0x368a20ac8b91162 0x1f3c2668ab90bb6 0x3d0c19d8345100e 0x1fbc19f8f0f182e))) (q (q (w 0xbc431d867d082a 0x22e415088b11a0e 0xc6400f883f0bd6 0x15bc2f8433f83e6) (w 0xb340e185230b3e 0x1bc437a89590e9e 0x17241788f8d068e 0x142c2bb893d1242)) (q (w 0x7cc18c801f067e 0x20fc2f588b90542 0xf401c84b30922 0x34ec3e841f388d2) (w 0x5c49d433f9146 0x105626a800d0026 0x1a2c6be8b811116 0x1264810863b1db2))))) (q (q (q (q (w 0x316426a888a8927 0x3b6431d90210926 0x12643458b811afa 0x176c20e8b408927) (w 0x31642d188aa8c7f 0x2b4515811510fa 0x231434284991e32 0x72c40686e30e6a)) (q (w 0xbc42f58347118a 0xe40f984990926 0x7cc24c86851afa 0x17ac42440ad8072) (w 0xe40f98499015a 0x18bc69b40ad88d2 0xc647ea8edc8c5f 0x7cc24c80ad003e))) (q (q (w 0x32c441e40ad8072 0x140c38b8817010e 0x32c7168167066a 0x1dc47e586e7059e) (w 0x16841a387670356 0x36b400f8d7d1082 0x140a0d5c4990d0a 0x1bc447c864f0956)) (q (w 0x7c1a381ab204e 0xbc405686851b5a 0x1264234803d0926 0xe4a01cc03903e6) (w 0x13c468580e90f46 0x7a01ec44f186e 0x46469b40ad900a 0x21d421b41ab8c5e)))) (q (q (q (w 0x12ec7ee824283e7 0x112a121c44f0956 0x3cbc6f044378772 0x36fc5c3840f00be) (w 0x3c945e18e670e06 0x15bc17480010592 0x124e255839d0f42 0x18be2ee8edb1791)) (q (w 0x7a1b4c3691c79 0x68c01c468b9ac6 0x1ac466a893a8d8f 0x124418c8ba501e6) (w 0x6ac0038b1e8db3 0x33d47c085dd1fc2 0x341c3f8850b0aee 0x36cc24886d9003e))) (q (q (w 0x1e6c3fc87e30f7a 0x6b425984f308d2 0x12cc68c46f58072 0x38f428447058922) (w 0x52c3e1802f005a 0x6b42348073008e 0x38f2016c4910072 0x1e340a58027004a)) (q (w 0x1dfc67f8d0701e2 0x124408f8705005a 0xb601c81b308d2 0x33d454385c910c9) (w 0xc7468387af0aee 0xba400f802d0f42 0xb601c802908d2 0x23e42bb85890c95))))))) (q (q (q (q (q (q (w 0x33d42e481c90e96 0x12dc23487a10542 0x313a017c0390f56 0x24ec0f883bf025e) (w 0xbc0e181e7043e 0x1d4c368856f0aee 0xa8467a85c90392 0xbe23487a10072)) (q (w 0xbc67988611a31 0xbe32384b30c4e 0x39541218bb70e95 0x158c3ad84350f56) (w 0x2e4c01787af0b42 0xe423487a11622 0x2c2468c402f805a 0xbc248811f0632))) (q (q (w 0x3462016c4b3005a 0x1e4c248811f008e 0x1bd401687b70fb2 0x12cc01c81ad0366) (w 0xe461880390346 0x138426d833e805b 0x1bc42cf89590cc2 0x201c19d8e570d56)) (q (w 0x1812017c2a10c76 0x270a121cadb1b76 0x196c5a5802f06d6 0x34a42a684350486) (w 0x296c3ea89210c76 0xe446488c51082 0x12442f5802d08d2 0x38fc08f8280805f)))) (q (q (q (w 0x16c3cb87dd0106 0x269c5218f271a76 0x1d4c3a683b10dce 0x21842f98c61115e) (w 0x10d42b782a1000e 0x410452e801f0356 0x2b5c49085c91fc2 0x33d47c08b0b1afa)) (q (w 0x17ac017850b0aee 0x11a401482e90922 0xb4259803909e6 0xaf424f8dc4805f) (w 0x27247428257100e 0x25d42ee831d1c12 0x33d47c0863b0cfa 0x1ebc3dd850b0aee))) (q (q (w 0x11a401482e9005e 0xbe01684b30072 0x32c07a8f25115d 0x113c6a48518867f) (w 0x6b43ee833f0a1e 0xbc42681a1003e 0x127e01c8469005a 0x16c0a5811f1569)) (q (w 0x127c457839d1442 0xa840d687dd067e 0x15a40e585eb11c6 0xe442681a1003e) (w 0xcfe017802d08d2 0x53224fc67d1a51 0x83c56c45098632 0x201c4f3835f06ae))))) (q (q (q (q (w 0xefc62980130c32 0x408c4c5420f90ce 0xcfc18c8509161a 0x46427089008b13) (w 0x196c4c5800d0116 0x18ec33e814b0486 0x16c3bc89211a2a 0x7c0e58a210366)) (q (w 0xe436387e30b12 0x162619f802f08d2 0xa84355c1a30fc5 0x162623480390b12) (w 0x7a37ac39d1079 0xe743f646d98db2 0x158401785890d8e 0x1b1c3fc4589805e))) (q (q (w 0x162619f8b810b12 0xe445b80731a31 0x1b1e19f8b810966 0xcec3a987651ca9) (w 0xa846a08df50da2 0xbc2b08039086a 0x37044f3881e8e0b 0x20f437a83d10e06)) (q (w 0xe421a85610e0a 0x1b1c01784690966 0x14240a5801f00b6 0x142619f8589023e) (w 0x1f646a68a5d1a51 0xb423488491156 0x162619f8b81005e 0x2a1224fc02d093d)))) (q (q (q (w 0x3d0c4da836b0a62 0x3a0c403833b1076 0x18ec33e82430cb6 0x1f341ce89211a2a) (w 0xcfc150849f035a 0xbc28485890072 0xe428484691ed2 0x13246a48b76893f)) (q (w 0x113c4e6803d1aca 0xbc28784b3093e 0x1e8c597403d867e 0x3cc13b449f889e) (w 0x127c4558f25003e 0xbc23480391092 0xf4065833f1702 0x3c4107893a84ef))) (q (q (w 0x345409e84b301ca 0x1f32107c67d0cb6 0x34a40d6820f1e4a 0xcfc017802d0cfa) (w 0xe413b803d0196 0x11a41078f68893f 0xf419f849f0072 0x1e8c831420f84ee)) (q (w 0x83c22780f901d2 0xf619f8b81007a 0x207c2cf874b1ca9 0x124401e40e9987a) (w 0xd7421a80e8807b 0x1eac1ce81ad0f32 0x1e8401c802f0ad2 0xb401e87bb08d2)))))) (q (q (q (q (q (w 0x30c401c40e9803e 0x3a601e80e90f6e 0x34843db84930c59 0x1eac07482c9063a) (w 0x12cc01c82e90a56 0xf401687bb0052 0x243a01cc02f08d2 0xb6c16a8c370cb2)) (q (w 0xba43188635063a 0x113c3138cf30052 0xbc287802d0f76 0x19f401c803d08d2) (w 0xbe01e802d0f76 0x201c32d82431b89 0x34546ce863b0cfa 0x1eec01c8cf3005e))) (q (q (w 0xb60168627007a 0xbe04c83830325 0xbc5c68a572019 0x2e3201cc0eb02aa) (w 0xf6017817b0112 0x3a60438ecb0729 0x25020c9c34b15bd 0x392c426420f801a)) (q (w 0xb6e0d8876284ef 0x113c5d3431d805a 0xb218ed03b063a 0xb44a4833f8362) (w 0x112c1df831c88d3 0x26ca249d005063b 0xc741ec8cdd1a16 0x93c328449f8926)))) (q (q (q (w 0x142618e8fd50926 0x1144239816116ed 0x127c2848ba70206 0xc7600f8493063a) (w 0xef4029818f0709 0x371c309863f0842 0x2dc33985070666 0x2de2ed802905d2)) (q (w 0x2cdc109863f0a0d 0x19cc28e861705ca 0x18c401482e919ba 0x418c0818cbd0bb6) (w 0x2dc7ea8d7d0ffe 0x1ffc26884d30986 0x2bca05bc6851afa 0x1ffc05b83338026))) (q (q (w 0x130c7ea86851afa 0x7c18e8469099e 0xef60d8883e816f 0x15dc4e38f811f79) (w 0x147417244518a16 0x11a633988ff0c2e 0x11443ff84370665 0x137c26584dd0bd6)) (q (w 0x2de00f831d016e 0x28bc0fb842f0a5d 0x1c1c09d89b11026 0x1c8c38f86bb0da2) (w 0x1a41ce82e90002 0x42c511831d8542 0x1534014852b0d82 0x1b72228c02d073a))))) (q (q (q (q (w 0x363420582f10b42 0x4ec4d880cb019a 0x1c0c35d86d111f2 0xa417480010e16) (w 0xb403485770a9a 0x39a452b40cd8542 0x3f423e81830c2a 0x66c3f78d190106)) (q (w 0x2c9c517878b0762 0x6943e7839d019a 0x6c422884ab116a 0x33601685770dfe) (w 0x187473486050a21 0x3f4241847f0c2a 0x43c3f78d19000e 0x33401680290216))) (q (q (w 0x228445c81a50f9e 0xef4016824f0362 0x7c65e802d016e 0x222420a8ee2819b) (w 0x135c453410f8d0a 0x6943e8440b9a3e 0x102c36f8b4b09ae 0x1284121440b8956)) (q (w 0x43c13d85030816 0x196c64e8577005a 0x131c199410f8d0a 0x140c121c4d71d96) (w 0x43c0d287d90817 0x1a14016824f0cb6 0xcce00b8332821f 0x43a228c4430a01)))) (q (q (q (w 0xf1a066c0cd016e 0x1d2c381842f0f6a 0x124e7968482821f 0x34dc0f385ed1c79) (w 0x22e224fcf8110ce 0x2cc0d8883f0cae 0x6dc133839b004e 0x148c71e8beb0b3e)) (q (w 0x18bc5e481e3057e 0x124c24f83bf08f6 0x1a147c08c8f1fc2 0xba465e802d049e) (w 0x6de28586310052 0x23e40fb8a1d07f1 0xf5c37680350d3e 0x146c70e8433085e))) (q (q (w 0x168418e803f0542 0x20fc45c839d0ac6 0x14ac45888a1116a 0xfa01ac2e90002) (w 0x22d417480010272 0x228445c8035107e 0x6c417886851162 0x32f401680b7036e)) (q (w 0x7c06686310052 0x2de2f580cd1242 0x3362bb850b06d1 0x78c0cd8ca90fdd) (w 0x17c43e7859f0a46 0xa840e3874d034a 0x142c00f88b90ade 0xb441f88190aee))))))))) (q (q (q (q (q (q (q (q (w 0x142c49e8e210b92 0x2dc246801f0006 0x4e620089168007 0xd741ce881f0e05) (w 0x228401681a50f9e 0x2dc24680031162 0x1842ff41b7803e 0xc74368810d0222)) (q (w 0x158417480010e46 0x207c36440618542 0x1842a881f70446 0x6dc51788130822) (w 0x69415087cf06ba 0x4295883f00d2 0x22841ce801f05d2 0x22e42b0802d0052))) (q (q (w 0xc05b848d1162 0x1842bf8ec680c3 0x13dc6d14061803e 0x6943e78c39129e) (w 0x123400f80610d12 0x383a030c02d016e 0x6de3418e210ba2 0x418c76481db1d89)) (q (w 0x2b245c987bf051a 0x1e2c00f857f062e 0x123401688b900ca 0x1fdc36f41c7816e) (w 0x44406b842f0d32 0xd401f851b021a 0x1c743e781c7107e 0xbc40db88b90b42)))) (q (q (q (w 0x228445a88b100c2 0xa41748001091a 0xe00180b7005a 0x37c4737833b15c5) (w 0x15841ce873116e6 0x1862ed89be806b 0x6c405b84890005 0x4c1074003805a)) (q (w 0x295206bc459016f 0x1384199410d858e 0x3aac5204111899a 0x6de4db85770a16) (w 0x122434486a11045 0x43419941c7936e 0x16ec09c8cec821b 0xa417481b7021a))) (q (q (w 0x142c24480030592 0xcca086c1c70aee 0xb246aa85bb065e 0x9242bb850b0006) (w 0x434285832e8273 0xe4c22b82c4836f 0x16ec0668ced03be 0x4e440881b70666)) (q (w 0x3e040e389b7021a 0x199473687ce819b 0x19f419d8345100e 0x123445888c10c76) (w 0x36433e8061019a 0x192419f8003005a 0x336016848d0912 0xba43188fbb0c69))))) (q (q (q (q (w 0xb2401681370052 0x33633e80cd0006 0x43626484db0665 0x2dda09cc1a50059) (w 0x2e3c26184cf1f7a 0x93c46b8b131e9a 0x6de2278d491faa 0x113c244843701a5)) (q (w 0x31fc26e8016838f 0x2be2107c7430186 0x13c2162c24f0bf2 0x3ef474181bb080e) (w 0xb1410780190186 0x113c2f48a171a92 0x20442bb850b0912 0x6ee1a3887e8187))) (q (q (w 0x1f620dbc48d036d 0x6dc3e68ad10bd6 0x1234001802d0fa2 0x196c2f5840a836f) (w 0xbc40db848d0d0a 0x1c8401641b7819a 0xbc400183471162 0x346456442c5819a)) (q (w 0xb144508489038e 0xb40db88190f9e 0x30c42b820e836f 0xba4244844f038e) (w 0x30e2bb850b0052 0xb2455f81df11e1 0x15dc28580cd0006 0x15bc17589b0838f)))) (q (q (q (w 0x1b3481382a11c56 0x1bc437286b90dc6 0x83e1a388f512b2 0x2f40ec8bc914c1) (w 0x71c83188f1017e 0x83c41f8811157e 0x264c255819b0fde 0x177406188a101b2)) (q (w 0x3e047108c8f1172 0x142c01680290592 0x1f3c40c81b70aee 0x3341788003068e) (w 0x4e419f81b70d8a 0xa622185048007 0x1ec4016c6250f49 0x2fe73f8904817b))) (q (q (w 0x1a1433b8a270cf1 0x107c57240c3891a 0x74c482867307b2 0x4e618b801e819b) (w 0x11fa0dbc54f196d 0x39020e3c4570252 0x123419a8aff0c8a 0xb1608e8cea841f)) (q (w 0x18f426480bb08d9 0xb1e31288368177 0xbae00186251085 0x8218bc00303a5) (w 0x3ef4278431d8506 0x108c4df432f821a 0x16cc2c6433588fa 0x10741dc8a130c1a)))))) (q (q (q (q (q (w 0xda6519860c867f 0x7a1fcd04d0151 0x16647c7440b96fe 0x12c77f44339062) (w 0x3140448a950152 0xe8c73d8fbe886f 0x40b40418be51d42 0x11ee07f8c8488b3)) (q (w 0x210a249c8011e61 0xc425449f8c42 0xd9c00f44a19086 0x132e311884a86cf) (w 0x40400f44d185d6 0x335408c8ccc8203 0x3c1226fc14d02a6 0x13c657b8e4109aa))) (q (q (w 0x3904283c4410d69 0x368433a450989ee 0x1afc63945118bb2 0x7c70987448a37) (w 0x154624887448a63 0xc1e08c2302a1 0x15de3f1811f0906 0x264c06581670781)) (q (w 0x120c2bb891f068e 0x189c0d187e3023e 0x20f425b83d90006 0x6c43d0884d0aa2) (w 0x1346268883687b3 0x113c68680f51ed1 0xf663a283d90912 0x225a079c0f3003d)))) (q (q (q (w 0x154641e844f15ce 0x48c4338d571c81 0x7c07b80e70e2e 0x12442a884b70d36) (w 0x1d1406583d9109a 0x154653e801e87b3 0x1244665840508fd 0x1f0c3bf87a1023e)) (q (w 0x6b40d981b10fc6 0xf642bbc8010346 0xbae175883687b3 0x7a2bfc3e32091) (w 0x1a0c69a42bf857e 0x21c76581088b13 0x3e40b0458d89a6 0x110c7db4161892a))) (q (q (w 0x17e631088a48bd7 0x17fe741834b1c05 0x7a1acc359003d 0x75400f41e183c2) (w 0xc6618c801e83ab 0x7a16fc2df003d 0x239c00f42e385c6 0x18f6474801e8c5f)) (q (w 0x7a170c2e1003d 0x3ec00f430d861a 0xb96172801e81f7 0x7a173c2e7003d) (w 0x23ac00f463f9216 0x41616481048c8b 0x7a084c2c90211 0x3ac00f40fd81fa))))) (q (q (q (q (w 0x39e073801e81d7 0x7a077c0ef003d 0x40c00f40f781ee 0xc5618a801e8207) (w 0x7a0edc1db003d 0xc2c00f43098612 0xaee15d801e8617 0x7a16ac2d5003d)) (q (w 0xaf400f42d785ae 0xd4e1a9801e857b 0x7a0eec1dd003d 0x79c00f41e383c6) (w 0xc8e164832283cf 0x7a218fc2c9063d 0xb240f741e98592 0xd96164836483df))) (q (q (w 0x7a1b1c2c906c5 0xd7400f42d985b2 0xd6e1ad801e86bb 0x7a324ca3f003d) (w 0x295c00f465194f2 0x1966525801e8caf 0x7a32dc989003d 0x2d6c00f4665962a)) (q (w 0x1a66594801e8ceb 0x7a34fca49003d 0x272400f46a194e6 0x1afe54f801e8d6b) (w 0x7a360caef003d 0x2e4c00f46c5964a 0x1bb65af801e8d8f 0x7a37fcc13003d)))) (q (q (q (w 0x1ffc00f470593ba 0x1c2e5c1801e8e13 0x7a38acc75003d 0x33ec00f472192e6) (w 0x1ce6709801e8e47 0x7a3a1c77b003d 0xb246ef4753913a 0x1d9e4eb801e8ecb)) (q (w 0x7a3b6cc89003d 0x30bc00f477b9b1e 0x1e0670c801e8efb 0x7a3c2c803003d) (w 0x1ac400f4793974a 0x147e28f801e8d63 0x7a3d1cb69003d 0x130400f47b59bd2))) (q (q (w 0x1f16726801e8983 0x7a1f2c3e5003d 0x1e9c00f45978b2e 0x1fde1648e508f4f) (w 0x7a3ffce47003d 0xb2473348039c86 0x204e743801e900b 0x7a40dce8d003d)) (q (w 0x37bc00f481f971a 0x208e4a5801e9043 0x7a427cdcb003d 0x397c00f48579d7e) (w 0x218e586801e90c3 0x3552432cf13003d 0x3d7400f48738592 0xd86164836090eb))))))) (q (q (q (q (q (q (w 0x7a43fce53003d 0xb246ac45558aaa 0x222e1648d3c9107 0x7a44bc2c91fb5) (w 0xb244c7489d95ae 0x1a4e349801e9147 0x7a45bd01f003d 0x6c00f48c19d6a)) (q (w 0x9ae164826a8037 0x7a473c2c91519 0x248c00f47a98f52 0x23ae66c801e91d3) (w 0x2ffa0b2c165003d 0x1c3400f48ed8592 0xa36146801e8e1b 0x2ba2011c023003d))) (q (q (w 0x280400f48fb8592 0x2436602801e9217 0x7a487cd6f003d 0x312c00f41a18342) (w 0x248e708801e923f 0x512412c825003d 0x1b2c00f41458592 0x14de29b801e8d97)) (q (w 0x7a493cdad003d 0xf400f40398072 0x11a6234801e807b 0x7a01ac035003d) (w 0x36ac00f49319742 0xb26164858c803f 0x22922c6c4450165 0x15fa49ec8ad0006)))) (q (q (q (w 0x37c351493f891e 0x3c472449418eae 0x25260e98168928b 0x184c30c8b170a91) (w 0xee453a85db12d2 0x4c0068f969297 0x190c15e861e929f 0x2596312887692a3)) (q (w 0x25a632b8aad103d 0x418a43fc82310fd 0xbfc32280c100a6 0x208c15d83090f8a) (w 0x189443c4973849e 0xaf41a982e492eb 0xf4017865692ef 0x260626389c0807b))) (q (q (w 0x261e2598bbb0ea9 0x21c24c4c9591415 0x2abc43d498b8c46 0x263e45788bd0ffa) (w 0x1ade5fe90470d6d 0x51624780030289 0x1b2a4c8c68f0e71 0x1c9c2774993824a)) (q (w 0xe1c0c144ef8daa 0x9760e2825c8dab 0x1c9e3988bef1785 0x18c0e682250d92) (w 0x1c9a031c39d0ad2 0x47c64b41cd873a 0x3b32112cabd090a 0x3df44f347278aae))))) (q (q (q (q (w 0x18ec33086630222 0x265625b87268cc7 0xf8c1ee84490501 0x3c416280831202) (w 0x21f2162c009000e 0x9fc304487d8386 0x2a5c62a499b950a 0x249a4cfc4b70d36)) (q (w 0x3cc17049278d06 0x3cc0a949a186ba 0x149c13980329347 0xa5c2e6403383ca) (w 0xa5e31087d284e7 0x22ca2e6c6210f61 0x3ddc44d49ab8c42 0x26ce3108870935b))) (q (q (w 0x22ca02ac05511b9 0xe043fd48dd8c4a 0x26de0118842936b 0x3e3c2198c931c81) (w 0x188c41b48319062 0x271e58981251377 0x342c23680b917d5 0x20c440b88671b76)) (q (w 0x113c4008cdb0866 0x1a1c27f40b9890e 0x390422084870867 0x113c6a488171676) (w 0x2132418c49f090e 0x11ec05d87c31222 0xccc46b8ae70f46 0x200482a8c8b0886)))) (q (q (q (w 0x32c40b8487089e 0x1d8437386bb1bda 0x271c3d080b90c52 0x113c40b846d1062) (w 0x3247a740b9890e 0x1e840d7877f087a 0x2e605c8487138e 0xb9205dc6871a69)) (q (w 0x205e1ac847b83c2 0x1c5a418c1e305c9 0x62418f8ceb12a6 0x23b2488c1550702) (w 0x1aaa476c08b00e6 0x1d1405c883f1a62 0x2fc205cc0b9107e 0x20fa4e3c62917f2))) (q (q (w 0x13dc7d149c9835a 0xcd419744938926 0x15fc6ce858b065f 0x113c00184930cfa) (w 0xcd605c884b0912 0x2c4c06182f509a1 0x20fc244816d193a 0x2e4425833507b2)) (q (w 0x17f466680b28173 0x22458e8716866b 0x28d415583350106 0xcd6400811f04de) (w 0x1884425862d07b1 0x200412644939002 0x24146778e4089a3 0x12340e984ff022a)))))) (q (q (q (q (q (w 0x188442545fd9606 0x17f629585fd139f 0x20fc2fe8685139d 0xd1c4fb44938926) (w 0x27466bf87608bfb 0x2e441e89d39b86 0x275e01189ba93ab 0x2134001884b13aa)) (q (w 0xc26549d589a2 0x1e844ea88488997 0x2766249884313ab 0x277604180fd0305) (w 0xef63d089d90779 0x283c4eb49d99a46 0x12dc001884b13e3 0x39024fcc0b9107a))) (q (q (w 0x174459d8687110e 0x20fc500c5990aea 0xef44ec884d13f2 0xef624988430f42) (w 0x13d43f1842b0669 0x11d439587c30346 0x188c41b801b133e 0x20fc25b81b30efe)) (q (w 0x17946918a01109a 0x124c42180031096 0x6e1de80b9107a 0x210a19ac4352015) (w 0x3902395c4930996 0x1d24092886708a2 0x1cac41b4451891e 0x1cb419a883f08a2)))) (q (q (q (w 0x20f44248dc30ebe 0xc425801b077a 0x276605c84931086 0x67c3f18e590d6d) (w 0x14fc0928f8d06d6 0x3f2c26588370046 0x1bdc1de89d90efe 0x1cb419a883f0ec2)) (q (w 0x6c4248dc30ebe 0x124c42180031096 0x213200dc0b9107a 0x134600d84cb89a2) (w 0x1ade5b8835f1ee1 0x1f8c35b85bd1ee1 0x6b40d1877f0f86 0x2004268883f0366))) (q (q (w 0x20dc092801b109a 0x25fa00dc3bd0e56 0x212a1dec45502be 0x336a268c0031376) (w 0x267c3ab86290ba2 0xc42584d10046 0x1cae42680b9107a 0x24d42d98dfb08bd)) (q (w 0x2b04135876b04ae 0x32c3148cdb0c9e 0xd1c34d87570f86 0x8c29a899f08ea) (w 0x12dc001884b1002 0x386c05c883d109a 0x26ec285872b0a8a 0x1ad2395c0031096))))) (q (q (q (q (w 0x17bc2cf8b711106 0x370c21a875d0e9e 0x177477188490b36 0x142c40085c90ba2) (w 0x25fe39580031096 0x8c2de888316e1 0x3fe414285a904ae 0x20046918ee31582)) (q (w 0x142c2a28e1b0006 0x16a6279872b12fe 0x16ec12b89f31c81 0x1cae28588010b7a) (w 0x13bc20c842f0bdd 0x1cac42682350b4a 0x23e43a784d10a6a 0x166c6e187570eba))) (q (q (w 0x6c41c88451092 0x2e441e80031096 0x142c2a183b90b52 0x16a441f8a010b3e) (w 0x3644b787568037 0x364c3d088491b86 0x8c6e68873091e 0xc45f68f9109a2)) (q (w 0x6c29085230736 0x2e441e80031096 0x142c70d85a9107e 0xc62478cb88037) (w 0x3c447d826b0a45 0x17444ea848f0356 0x16a441f850b1002 0x11d43e186470036)))) (q (q (q (w 0x20fc26580b9107a 0xc42589d70b52 0x2b6c62185008037 0x20044ea848f0356) (w 0x137a135c01b0aea 0x9ac24783bf19c2 0x9ae00d857513aa 0x106603681230291)) (q (w 0x68c3d08e370fc5 0x20fc32381b10d22 0x137e7348ad28997 0x21340d1863b0fc6) (w 0xc40084cb09df 0x6c2ba826b107e 0x34ec41e426b89a2 0x114419144cb8172))) (q (q (w 0x1b9c26587c304d6 0x6c2a686290ec2 0x134401180031096 0x1f0c40084ee88a3) (w 0x1d8437380230996 0x20fc001884b0c52 0x68c1c087e289df 0x13bc32386911fe2)) (q (w 0xc8c0928451107e 0x132c3e1857504d6 0x1d8437384d10046 0x212c00d854d0c52) (w 0x2a447e8426b8006 0x6ac43380b70c2a 0x123c71680310a7e 0x172409281b3107e)))))))) (q (q (q (q (q (q (w 0x1dfc0d78db70f42 0x8c26587c304d6 0x15d4424880109a2 0x1d743a787610dce) (w 0x212c00d854d0c52 0xa142a5401b8006 0x1146246904884d7 0x291a265c0dd0e35)) (q (w 0x185423e84ff19de 0x6c249884289a3 0x34e42998e408037 0x1234001868503a6) (w 0xc1f184508927 0x124e581849288a3 0x20f43e1834b1459 0x13be00d84ab0172))) (q (q (w 0x32c5ef89931375 0x212c3e1847509de 0x124e05c883d0926 0x694299848f0f41) (w 0x13542628e410d02 0x1f0c249884d0036 0x123c34085328927 0x1a1424f884a89df)) (q (w 0x135c2638e410a66 0x14d6249848f0036 0x152c3b782870851 0xee453a85db0a7e) (w 0x1a1c27d85350a16 0x123c6ab85330d0a 0x124c26b84c71c82 0x27c43d044298036)))) (q (q (q (w 0x212c25584d9109a 0x127c00d80b9107a 0x127e24984291096 0xeec2418133058d) (w 0x39040018843091a 0xb1e00d84d7098e 0xc346e687230e2d 0xb1c24682eb0576)) (q (w 0x10a43d0812d093e 0x213425580b9107a 0x4b600d849309b2 0x117c0e1854d1499) (w 0x1d6449a82cd0c52 0x1dc43b5850b0dce 0xd1c310864f1086 0xf6442580b9107a))) (q (q (w 0x12ac096883f0c8e 0x26dc41b42c78036 0xd02175c6230c42 0xd062738fe30802) (w 0xf6442582c705d5 0xb1e096883f0c8e 0xbac425867d0a61 0xb1c426812d107e)) (q (w 0x5cc2bb891085d7 0x26c08f8195031e 0x1dfc0d187a10fc6 0x138472081b30362) (w 0xbac0d687c3099a 0x2134096883f0036 0x7ac230401b858e 0x32ec2a784a0825b))))) (q (q (q (q (w 0xb1e424801b1082 0x199a175c43507d1 0x2e441e835d2002 0xfa6496801b1082) (w 0x1435781b300d5 0x37c406c800581a2 0x342476b86688803 0x10a626c868105a2)) (q (w 0x10d41e3803b0801 0x37c0e744018ac2 0x10065c38401039f 0x18ec1f48429107e) (w 0x20042cf85a1109a 0x1d8437386f51072 0x18a43af8a1f0eae 0x21042b080b9107a))) (q (q (w 0xec00243e98036 0x1621a8b87078e 0x1d5c39883e90a25 0x158405c86f50c52) (w 0x1d121f4c01b1082 0x1794001858b113a 0x124e1f4884b0036 0x124c41f848d02d9)) (q (w 0x6c2f280030b16 0x83a0b6c3e91096 0x21345a9877f0d0a 0x2e437a848d20a2) (w 0xc2c588431082 0xfa4425801b0bca 0x1e840ce87e2841f 0x248445184910d3a)))) (q (q (q (w 0x83c41f83d90cfa 0x212c001858b02da 0x5b600d85e507d2 0x223461a89e70f0d) (w 0x257c2668e40841f 0x3ce444f43e99812 0x13dc10783e906ae 0x2124400868307b2)) (q (w 0x83c355435782da 0x5b4424867f1002 0x83c62a884c841f 0x212c7c786290eae) (w 0x6c42086f506ae 0x3902107c0b9107a 0x1a3c228848d15ee 0x83c41f816d1092))) (q (q (w 0x123c7c984f086af 0xfdc5e143d98f42 0x6c42080b9107a 0xd5c42586290eae) (w 0x1d5c398851307da 0x1bd41ab884b0c52 0xfb400d88410172 0x3e3c2a984a086af)) (q (w 0xd5c1f4c01b1082 0x2bdc57e8e4086af 0x11440b688490d1e 0x273c107883f091a) (w 0xf4420888ee87ef 0x54c31189548823 0x31cc02e87a1091e 0x7437a87311072)))))) (q (q (q (q (w 0x299c065820f107e 0x1d5c496801b1082 0x2e441e83e90c52 0x210c001884b00b6) (w 0x104428d449387ee 0xf944268b970926 0x20e442281c3003a 0x20fc0b688490dea)) (q (w 0x287c3988357041e 0x210453380cb0ebe 0x18a43ab892d0036 0xfdc42180031096) (w 0x145c05c883d07d2 0x6c42080b90dea 0x212c31487570e62 0xfa41fb88430006))) (q (q (w 0x123c343850286af 0x27d43d084ab07cb 0x1bd441e834713ee 0x212400d88410172) (w 0x1d5c107883f02da 0x210c001884b0c52 0x124e1ab83e907ee 0x2134346898307b1)) (q (w 0x18a43ab83570926 0xfdc42180031096 0x210405c86f5107a 0x20fc0b688490036) (w 0x32d20b6c3e9041e 0x41444268277097e 0x162c0d6883f091a 0x210442482c70dea)))) (q (q (q (w 0x1f0c05c883d0036 0x1e82107c00302da 0x9dc2328991034a 0x1bd40b687c3107a) (w 0x83c00d88410172 0x83c228848d0a12 0x12fc284884c86af 0x1f0c05c883d06ae)) (q (w 0x1144246820f02da 0x2f7c06e873886af 0x2e441e868f06ae 0x2724107816d0f86) (w 0x35a107c16d0f86 0x14344a88a3709aa 0x1ffc2e8889f1dc6 0x300c16886ed0e0a))) (w 0x1af 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,2040039),(2,3657476037470802008803164654474531043807502340),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,15369306152),(15,1121520016770146356),(16,936845489248256133),(17,127008962437172),(20,1153045214430601361),(22,100065759518744),(23,96217939001489),(24,123709152485529),(25,69219341984059481622904965),(26,126037305659656299185086516),(28,5977461238544175603764),(30,48967362466157735038820404),(31,2535581006945598143868351033843732),(32,208923115102261),(35,7969700589106730508421),(38,123155906691168),(42,896320791733747847),(46,102769504914180969685262345),(48,140754468790479),(49,37782658488099557691695109),(50,4612194980716322430993),(63,136354475507832),(64,950368935534321830),(67,1013431426018943109),(71,8301958157964865077381),(72,13577366650331427348521),(79,6862963503626974257287),(83,1139531665762648237),(86,65289853418943270651740212),(91,981900731069595794),(92,14295564328),(93,132506252337342),(94,126456052252696),(95,1153058959668330695),(97,136904835866814),(98,15436669071),(99,116010960257179),(100,1013428677710053533),(102,5192920855881346659210373342331036),(103,127007687565462),(105,7969952822025702842501),(107,77380587593330433836990516),(109,419248647384129168389729448956387878027268),(112,15717068780756244143063044),(113,548888),(115,84122639949876),(116,68010231742054406217244806),(117,86321663205428),(119,117107988783156),(121,86321931657268),(123,84122639835188),(125,117108257234996),(126,86321663090740),(128,117108525670452),(129,117107988668468),(130,5756068780064155664437),(131,136350046027805),(132,7822104116319625445429),(134,1139542661952872654),(135,15348200035464847679556),(136,1139542661952815261),(137,10604478561),(138,140751985582287),(147,136350046322808),(150,119998431797099967476572166),(156,136901614182452),(160,833265997897203765),(162,571996306942543523286095175733),(174,1126020867819806867),(176,1013427027905290373),(177,563016480854868021),(178,9335083923479846879284),(179,118757524668551),(182,11275575336),(186,8892253978219175354504),(187,136905372770520),(188,1135028614817218715),(195,557121078272726585324201902213),(198,7010614031154211373198),(201,68725181227033),(203,8338874177855457427618),(208,138548733771828),(213,8855477605652636049540),(218,15089819494550180372486),(219,37783101291044113199169589),(220,16711852182),(221,68726724927524),(223,139099160649753),(224,105015642783865),(227,14496817299),(228,13577312605487772336169),(230,126035128849273411139510308),(231,1387164216272003077),(232,10773132750418941878276),(233,140753596367067),(234,95119098552372),(237,92919806599220),(238,125905424130100),(240,95118829854772),(241,125905692565556),(243,125905155432500),(244,774711505958502453),(245,14647097636781151133702),(246,1134993975838253081),(247,1026913085091250229),(249,257522057127387094764858187793),(250,2150190453584585897409895756611588),(254,67707667772822829113090073),(263,16711483432),(265,819750800968704134),(266,1035923583082487942),(267,1035927981531652230),(270,186922681524277),(274,8338910221497493840025),(275,1896074823731028036),(278,1071983720075149447),(279,517249969057418876661654349337364661649452),(281,118760544657561),(282,1711436585126027349),(289,1080987620459790493),(291,8892344070004005609577),(293,13577312602189103489072),(294,139103322210466),(295,1966243),(296,8486358050205779353750),(297,1335449),(298,8486326530506013008022),(299,102266259734690),(301,9224412483830171361430),(302,89464532510094128935411720),(303,15571148963),(304,1878069770264682541),(309,8781690634857772212399),(311,990879339733262483),(313,111225344837137533896089641),(315,1134999475543580712),(317,138555177050236),(319,105016045478050),(320,62871743390167550533894278),(325,14496882823),(326,1080950232232017972),(328,42041723999407240355317562715971682449),(331,126454307168284),(333,69823804848830251388911751),(334,1441214007326769197),(337,61151141169391593414703951045070233617),(341,1085469776657268881),(346,33551602663459632861003820),(348,819735405523927143),(349,12282388532),(350,12550823988),(351,12013690932),(354,39881383678047928786774250131914031237),(355,131952670482472),(356,68010231742031315801907253),(360,16980492513),(361,11363433064927097757716),(362,103916265431092),(363,101716839407668),(364,103916265316404),(365,1008886589873487897),(366,136350046290040),(367,846777896962129972),(368,846777896961998900),(369,828760198978109492),(370,846774597487591476),(371,846777896022474804),(373,307043285808307049324398264348),(375,876598),(376,138555176222816),(377,911196410662007376466395594776),(380,972878686864064662),(381,108863933538471),(382,11400596770701426606105),(388,101717107875892),(389,101717107744820),(390,136901614297140),(394,101716168220724),(395,140754200428763),(396,136901614051380),(398,8818480512172658114693),(399,1116994424628641845),(400,6752283039184717062289),(401,1116994423688986677),(402,855784546461073561),(403,207266331369517),(404,100066027905078),(406,1135045107491635356),(407,5192923331459193770559817928843474),(409,131956026753228),(410,12987070839973862948949),(411,17181401243),(415,42540326499458051612720098458012590248),(416,76170591772478738989023380),(422,132506655170726),(423,1387177408263987241),(425,103916399468596),(426,13289054355),(428,103915459944500),(429,139100905906228),(430,139100905775156),(432,9445584246135026057269),(433,1135011022429847605),(434,138551149953077),(435,123709353599028),(436,940911810001746959790855135324),(443,10470162457),(446,8523220018653901873302),(451,547226323740560419559297925260),(454,7969822202789545189511),(455,824256599485046934),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(463,139103590449315),(468,125358554316997),(469,116561924366468),(470,125358017388676),(471,125358554259588),(473,12101532543344930578500),(475,1468229558850871302),(478,1139531666702164125),(480,126457663250566),(481,1139534415615606868),(485,15532626928409852280840),(491,15053020595190753755202),(493,923326993851793540),(495,53803323994527478711566364),(496,932334193106534532),(498,132506252443801),(499,986377388634980484),(500,11275149352),(501,139103321735325),(508,72239811687536504064770182),(511,72543814246061062355009672),(512,4650151875536605203800792080242171935562571816),(514,4381522934052627903213456376086673),(517,846777896961876020),(520,812125239614630480494857846792),(521,1085494518890291359),(522,9335065932723857768561),(524,828746454008995975),(525,13429734148748914237484),(532,1139540463197634717),(537,1085491220020134096),(539,8486398587000874836113),(549,16711852230),(552,16711950555),(553,1040432681274720431),(556,64382900669196034236358789),(562,3394583752918306299924),(564,633897239797537404163015737396),(568,9261305965379312730274),(570,68725181423645),(571,123155906756704),(573,6936777507566152359988),(593,12101609091893540757529),(596,9224385467181551575197),(601,1335320),(602,123314344747336099095494722),(608,76471273209926263048142876),(613,1878051627853062173),(616,77380513756812893495181528),(623,5132068669567430989819232159785117),(628,9445859002550700409038),(630,7969709596855741055110),(631,139103322103961),(635,16980517071),(643,1139543211977146573),(646,15436906723),(648,9445858998153123594415),(650,32644797613767974040444964),(652,68916741670855888661094548),(654,8597155632980245651604),(655,1153060607123234868),(662,8892267487368790024334),(663,252565460565896254307178815494),(665,140752589619407),(667,1085494519158644788),(668,8855139785649448198197),(670,9224448524173404684438),(671,1040455222873743513),(680,1121500773102043188),(682,68916889244796381159465012),(687,4612231016111485395004),(701,72543961576791231385215000),(703,15436832984),(708,136905372590270),(710,8892253978218370007176),(715,76168451630362227028426782),(716,132506655170767),(718,207266331320373),(721,140752589643989),(723,9298113844446847803421),(725,13429788193594314162220),(726,13429788191944442781740),(727,9335137995816192155860),(737,981897982156128310),(738,1135039063399170220),(739,9298244508218461790415),(742,126454038732824),(743,1648378493358686254),(753,1080995317645164718),(755,1139542662556950734),(756,1040457422299537541),(757,8302016734450324480084),(758,1031444175261311109),(764,126458065264724),(766,1878069769794920473),(767,9298140911131769929789),(768,11363649242107258052628),(769,279808000370424893023302664236),(770,9224493561268451876998),(771,5608368697541545656344),(776,8892402623948269338766),(789,136349106503777),(790,139104932823202),(791,828757449729155124),(798,855785096552300596),(799,6936691930377072246836),(802,6936804526965497307188),(804,846777897297674292),(806,131951596798049),(808,1121499673590530100),(810,85772107767832),(811,851275997957562420),(812,1121496923536261172),(813,1121523865060843572),(817,77380587588831228028248221),(818,846777894210412596),(821,1013428677172764817),(822,8523224525002509590663),(826,100615985504308),(837,9187325323304106098740),(841,824251650810110004),(842,4612172464368527114300),(843,1751958533056086060),(844,117111142948916),(845,68725651185684),(847,9445872477611964604468),(848,828760199582089268),(849,229252201357332),(850,1387177410411536409),(851,1878069770868662313),(852,116558702321748),(856,7969822186296333869108),(857,6715303975492518330420),(858,1139514621251829812),(859,5132034003920087633554550612476049),(860,3514649),(861,3547417),(863,6789226072425796649012),(864,7969822200040766087220),(865,262474118076966323544475885574),(866,1022420481855488052),(867,87421711704116),(869,824242854515867700),(870,3481897),(871,563009333223923780),(872,3547433),(873,14352044320389790793794),(874,56826376422338053885018252),(875,1783483730447679532),(876,9187185697971225108532),(877,1135030266232471759),(878,208915598770235),(879,563012082607030357),(880,1121512867729973332),(883,3547445),(884,68916741670855887184666772),(886,1139543209158131764),(890,954855486757838888),(891,3547457),(892,1657393389933207569),(893,3187015),(894,8301994187311639830661),(895,139104395567156),(898,1139543207748821044),(899,3481929),(900,1026939476591665204),(901,564567155771016736374351102004),(902,959348643239198744),(903,1139537164662710374),(904,14610298737421724516418),(905,139104396042430),(906,101167351980084),(908,1026900988382969956),(909,229254349103124),(910,4612194980716322463769),(912,9335178538108174180404),(913,8449437545957482864692),(914,1044962122311065735),(915,4612194981816908349525),(916,954843394345042004),(918,3514721),(919,1134987379439861884),(920,3416421),(921,196271215050812),(922,3481957),(924,140754199715892),(928,307042076661112988414421516332),(929,689132665597231156),(931,819735405523927094),(932,1013430876934627473),(935,3481969),(936,1035908187637710950),(937,7859141735599247138868),(938,684627416702812184),(940,3449209),(941,563012082607071317),(945,1008886589873487968),(946,138551150108725),(947,828762947757178932),(948,99143944953966092662456388),(950,120960574496820),(953,657604719426961424),(955,7859245309593845407878),(957,9187437916044307701812),(958,72844311508854062303027252),(960,6235688630130121515060),(962,1121523864859516980),(968,76473413541209353594544262),(969,972878684850642996),(974,1085491220020134095),(977,7859209280796557885492),(979,824250001542791220),(980,828762946817654836),(986,824254949345116212),(991,1040424433326628999),(992,136904298873030),(994,855784545856962612),(996,59847953106111429574983815),(997,107598382910851808959569961),(1002,139104932528281),(1003,132506655170758),(1007,132506251894929),(1010,1080981019094589574),(1013,711649014467035166),(1019,8264825944947502260245),(1023,1153060604841541684),(1025,9335137989764381401140),(1026,702645110458195989),(1027,139104932700348),(1029,131956831363184),(1030,1387164214594281513),(1031,123708346982553),(1032,127008962322567),(1033,5608481308422950846488),(1034,9187491975735597891741),(1035,6567820099297731452980),(1037,1040432130579152948),(1038,131953677492356),(1039,6420241645857945133108),(1040,1031427681043161140),(1041,57732960156126928792879156),(1042,138546787024920),(1043,954848891298914397),(1044,1711436583582441549),(1045,123709353918612),(1046,8523409173135913902233),(1048,8449455560357066211380),(1050,123157517369398),(1053,1878056573977665577),(1059,1783483730783207455),(1063,5756073231430671646748),(1064,70126147164342885186486420),(1065,1117012568181407864),(1066,76169041953209581426090038),(1067,55617007907890002828402740),(1068,896320790122840199),(1069,55011733165667320592777269),(1070,1121512867729408024),(1071,8302030215556687446044),(1072,77380587336599962215678004),(1073,9334881253798960111668),(1074,9445872502349969481780),(1075,14698610838),(1076,4612172464368527114293),(1082,1139511871331786804),(1086,1603372184033337429),(1087,69822218352273220539940916),(1090,77380587431177754084917405),(1091,77380144857964065217847501),(1092,139104932864219),(1093,616566985794377865345715175477),(1094,139104395583647),(1095,2150098843603716459575852614696964),(1096,932341889620869256),(1097,6789226075725002719382),(1098,1333122667058069521),(1099,5756068781163868618805),(1101,1116972980930379896),(1102,136904768167988),(1107,116558702215193),(1108,1035923583082487951),(1115,55314850262481736611979316),(1120,1139534964633034804),(1121,16980287651),(1125,10604380185),(1126,104465954168995),(1130,860288146155643045),(1131,15101239494),(1133,139103724904623),(1134,126458870366263),(1135,1603336998385786921),(1139,9297843628468399939605),(1140,8707894651364148551732),(1141,8892375604550803234868),(1142,5111684741019883457810621740916789),(1143,12101609103439419719688),(1144,8560320698774942154901),(1145,34156139364759487774007332),(1146,1387155418501259289),(1147,3383607),(1148,3416445),(1150,1071984270166614182),(1151,17181819091),(1152,66498963570875804693971084),(1153,562996686692261908),(1154,1153058959668330702),(1155,139104395952301),(1156,118761349963929),(1157,596759038729724023150413791284),(1158,9335065897534787518516),(1159,828762947891413044),(1161,169328347684889),(1162,1135039055815188585),(1163,139104932954332),(1164,3121473),(1165,13540387581146570522690),(1166,1139534412461129885),(1167,1130504672546816052),(1168,139104932921560),(1169,60150848751894729076154420),(1170,14497259670),(1171,1121528812863168564),(1172,828762947891486870),(1173,828762948696793238),(1174,3416405),(1175,9335137996365948010692),(1176,8117540287063797243956),(1177,2629941),(1178,3449173),(1179,1153060609606656188),(1180,1139523418284335252),(1181,80273342496881),(1182,116556286443604),(1183,126458938482841),(1184,1697903792789823493),(1185,262470492037476332793191841836),(1186,59243416400322270162124933),(1187,855771350912123027),(1188,77380107928421827247038610),(1189,127558852665527),(1190,120960776315028),(1191,981897982155931678),(1193,6789117975588439728263),(1194,833250047327371304),(1195,105015844151461),(1196,3416373),(1197,1153053457546207382),(1198,9445872508950931939516),(1199,9445872508949925167261),(1200,7674552683927042113669),(1201,1071983719404322982),(1202,131953610063975),(1203,2924885),(1204,544746211536181795868957089844),(1205,126457663250599),(1206,105015642783906),(1208,3514709),(1209,594268045122773945159578189876),(1210,136351656640615),(1211,842263300809064500),(1212,1153060607592603709),(1213,21542936680),(1214,950360688727212182),(1216,1085491219952541841),(1217,1878047778421514265),(1218,113260906135695),(1219,7969651039064260263960),(1220,229256563433492),(1221,126456051998822),(1222,1711436583985127484),(1223,9297717512285603676190),(1225,100615582810164),(1226,4612194981816908390485),(1227,14020088508101866258492),(1228,279256165802967060),(1229,633901773564607956040912707746),(1230,125732897434903800833507376),(1231,1878069770600489013),(1232,9334881261495541506100),(1233,7969822188495894020148),(1234,140752589553757),(1235,3449161),(1236,85772108308504),(1237,126458870571104),(1238,1117019161224069252),(1239,633901773527669423098173825172),(1240,10920940892388331929625),(1241,126456051998774),(1242,1116997723230240798),(1244,544758907139085310978716827701),(1246,89464348029142593159110694),(1247,17181941998),(1248,132506252443793),(1249,17181941950),(1250,10920981453922841731110),(1251,4464580493529835577361),(1253,208923115102268),(1254,118761551593620),(1256,1697925784700100633),(1257,4612231016110411391001),(1261,563005484933226549),(1262,8117414155483543019572),(1263,100617260679327),(1264,139102919057565),(1265,9335097462319832735908),(1266,7674768858908179153032),(1267,1139514621251829917),(1268,8818584103762932449438),(1269,13134550210373489172521),(1270,10920981424784978264089),(1271,6715317487940734992405),(1274,229254349103172),(1277,75262642718388286111776792),(1278,1535796198114762777),(1279,139103389311154),(1281,563000536661000252),(1282,1878056575655387177),(1283,8301958167859664371848),(1284,563003285439946777),(1285,169333179719700),(1286,139103322153108),(1287,563000536660877337),(1288,8855464076159572877366),(1290,9445818464106941382829),(1291,140754200363221),(1292,1135033558257049705),(1293,138000387637410),(1295,3514697),(1296,279805884528780543951089467400),(1300,140754200305848),(1303,12101519014403300991001),(1306,102815008792726),(1309,1026920776303419446),(1310,1026920778719633462),(1314,1035927979652333700),(1315,1035947775090065607),(1319,1044961022798503973),(1321,12101573076292473503812),(1324,12101573074642400837702),(1326,141303955292272),(1328,1153017173662515359),(1330,120410818732189),(1331,186923755413524),(1332,8560320698774472466596),(1333,8744698052668835012676),(1334,6715326495144419672197),(1336,7674633757517367353480),(1338,127558852821199),(1339,8117414155484079988869),(1341,1035927977974374454),(1344,186930197864468),(1347,136904768659640),(1349,8560320698775009263749),(1352,137454926880927),(1353,10920927384338228887560),(1354,7674638263315883761806),(1355,15385147554161062486037),(1356,1044962122512515238),(1360,101167352037523),(1362,594278926303732229409510375560),(1363,138548935098465),(1364,1896081970825044053),(1367,123709353812127),(1368,1116972980930379831),(1371,17181819099),(1372,16980582638),(1377,113260906021007),(1378,116558836539476),(1379,100066162122806),(1380,123155906297881),(1381,1121523865061089433),(1382,136904768413849),(1383,13134644792563942072388),(1384,4612194980716322660377),(1385,5132068668962635871980456785469597),(1386,1013430876934627527),(1391,562996686692261913),(1392,896317493198864519),(1395,14497235079),(1400,563009332753899549),(1403,1153054010859258063),(1407,1153045214363582621),(1408,569509848836932697064733999257),(1409,136905372770529),(1411,1139547611097129129),(1412,972878684850667653),(1416,10470228065),(1417,15101239446),(1420,139104396026044),(1421,1013411081497002120),(1429,72543223797123918272233608),(1430,7969952822022145908869),(1432,1080989263015518249),(1434,855780147139362961),(1436,14020088505352013185053),(1437,132506655138011),(1438,9445561728687987327138),(1442,8117414159882394960005),(1443,1080961229026295973),(1444,792725353370058887),(1447,1153054008040325282),(1449,4612194981816908152849),(1450,1135007172124975158),(1451,75868876875959185482023074),(1452,1135033560404377661),(1454,1130533264211607716),(1456,1135032458745126981),(1457,9335137999114860945570),(1462,1135032458745421929),(1463,68916815471344631917691028),(1464,139104060407996),(1465,1878069771674361916),(1469,455617249381100916695742120071),(1470,860283745827127432),(1476,140754200207544),(1477,13134644792564009181269),(1480,14698463382),(1482,4464580466589988864025),(1484,1117018059497611305),(1485,1531277205727518788),(1486,539798683504848137909903179916),(1489,136349643374689),(1492,131956697145449),(1493,186931808477204),(1494,6383334645262242160775),(1495,132506655170695),(1496,9445872508950931800237),(1497,1117020816129425449),(1500,138553901154425),(1501,65287971693400873659039798),(1502,1116980128896811128),(1503,8120721449),(1504,140754468397215),(1505,229254953140309),(1506,544992736295223381),(1507,16980517102),(1509,16980517054),(1511,1135007721545826428),(1514,208915598639163),(1515,1044962122512392367),(1516,9335178530961348853917),(1518,8892375605650248040624),(1520,132506655137982),(1521,1135012121739755550),(1522,120960574849172),(1525,972866589752868996),(1526,108312969494662),(1529,1153054010859167901),(1530,9298285049411402465470),(1533,76473782525628771802038429),(1534,855784546461073567),(1536,623989487689483388551901184148),(1537,139104395993295),(1539,828762948696850585),(1541,139103322153156),(1542,9445818460806795624557),(1543,1085495069049110694),(1544,262463237744567271133242507268),(1546,15973769406),(1548,14295810198),(1549,9335169515514481582200),(1550,76473265944715673285705885),(1551,92369178484873),(1552,8412688192243149996164),(1553,14496637063),(1554,136905372795093),(1555,14496768147),(1556,13288784019),(1558,9445872507299181199522),(1561,126458064961591),(1562,1153054007302045855),(1563,136903963353236),(1565,101167352135839),(1566,139104932954300),(1569,1013429776952729733),(1570,111225787599528250737033264),(1572,1878069770869022805),(1575,1044962120431878294),(1576,9297978721614351212598),(1578,1878069770600489028),(1579,1121513416076468356),(1581,139103321907359),(1582,131956831289399),(1583,2695489),(1585,1697914239492603912),(1587,131956831862896),(1588,126459139506276),(1589,1080995317645164735),(1590,139103322210520),(1591,1139547611097506008),(1595,139104395894989),(1596,1035946675645563014),(1598,6493970066010503446663),(1600,136905372795096),(1603,3837377681477190844452),(1608,131407076188294),(1610,1126030761008660642),(1612,140754199969945),(1618,563005484933226556),(1621,123709152288921),(1622,7859002106416599171193),(1623,136904298659993),(1627,37783101295547712826540085),(1628,118761350160537),(1631,7969822186296535294085),(1632,7969822188495894093957),(1634,169334790922293),(1642,972878684850651271),(1643,9335178527112722612397),(1651,1261089810957910024),(1652,136905372770488),(1653,6789108968389319204997),(1657,119311306784792),(1659,819735405523927161),(1660,12101573076290526978065),(1662,1531279404817883156),(1663,10470162529),(1665,16711852167),(1667,563012082606710825),(1668,16980385982),(1669,990910679573217413),(1670,972894631594926228),(1671,707146514753626173),(1673,14295687321),(1674,139104932790456),(1675,139103322202266),(1676,1040450272051323012),(1677,140753663025311),(1678,140749233709206),(1681,139104396026076),(1682,1153054010859290769),(1683,138550679928953),(1685,136903760969752),(1686,140754267545831),(1687,13577312605488242360361),(1688,14295490713),(1689,544974042382540825),(1690,140753663287486),(1691,1040450272051249284),(1692,140752589619405),(1693,169330495365149),(1696,10920927384338698674184),(1697,8301958157414907936913),(1698,1153058409375604949),(1700,127008090243279),(1705,1391669466240819236),(1707,118761148588167),(1709,9150292209824074612856),(1710,1711436585126035509),(1712,139104932823228),(1715,136904768757976),(1718,3394583752918306299933),(1720,71939646596753318401589398),(1721,1071983720276615337),(1722,1013431426018992285),(1723,1040457421293019305),(1724,118761148637319),(1725,15973441691),(1728,1139547611097530552),(1729,127007687172231),(1730,136905372795105),(1731,711649014467035233),(1732,16712007905),(1736,9445818447060484243615),(1738,139102516387993),(1740,16846094471),(1741,13577312605488242499632),(1742,139104932921557),(1743,1031448024021368965),(1745,1008926177124515936),(1747,136905372795064),(1748,120960977617050),(1751,1013428677374484637),(1753,10604380257),(1755,1657386792662138897),(1756,1135039063399170237),(1757,14698610823),(1758,10604445793),(1759,9335047910074916995096),(1760,139104932454559),(1761,25233924209),(1762,981897982155882520),(1764,131956831363177),(1766,14497013907),(1767,1085495069049110726),(1768,65893504541391559796605070),(1771,123708347179161),(1773,954848886466486293),(1774,131957436235919),(1777,16711950520),(1784,229254953082900),(1786,31435797822528365793714184),(1787,490275338650350545486725841031),(1790,113812205461654),(1791,17181663422),(1792,138553498501145),(1793,1135026966690889852),(1794,130307229155533),(1795,1035947774888738918),(1798,1116994424628510761),(1802,16846094486),(1803,136904768757944),(1805,1071984270166999175),(1807,277331515939669825596911108140),(1809,972878684850643080),(1812,196269604307029),(1814,15100747923),(1815,136904634441934),(1816,309519165997544756919495245870),(1819,1153022671958827161),(1820,972878686863958152),(1821,12101532530699741241369),(1826,105014904504479),(1831,139103322153093),(1834,13577312604388730732585),(1835,1441214007326769193),(1836,7600914334117428117648),(1837,1842030525804879918),(1838,524930707393739126153064914969),(1840,1153052358907191447),(1841,544992733677715504),(1842,9224453027221464146073),(1844,137454457053343),(1848,83572547641368),(1849,6457121613859492298888),(1850,6494042131301458346120),(1851,8264848494286016135264),(1852,1085494518890176674),(1854,626464157218677831915835392145),(1861,141302344679536),(1863,69823915677937673759375507),(1865,1153054010859290831),(1866,55314776489015142687940758),(1868,1121522215793655977),(1869,5111761501465224958596606862622853),(1873,6715317473097328017428),(1874,136349911810073),(1875,6936754980772325261445),(1878,8892375605650314879142),(1879,9150598491985956544632),(1880,9150598490336890331256),(1883,136349912072312),(1884,105015575683230),(1885,9445818459706075824262),(1895,13577312604388730724400),(1897,137452846563503),(1898,623994323909329235074583462020),(1900,139103724904655),(1904,116558433886292),(1905,140754468700322),(1906,1603340847951945813),(1909,114856513184054455839531061),(1910,136349106503711),(1911,9224453027221933908118),(1912,136350046027873),(1916,187472437223453),(1917,138548666663009),(1918,1035927981732978822),(1919,126457864577158),(1920,13577744987886713684072),(1923,229253879078941),(1925,860284847150874779),(1926,136349911810145),(1930,136350046027801),(1931,1116979577059778585),(1934,9335137994716411772982),(1935,126454441230433),(1937,633901773121597825559500619800),(1938,454910295165706260),(1940,8818399452329718177942),(1941,1117024664285020265),(1944,139104395952290),(1946,9335137996366081876130),(1947,5030582337589516297595148469174392),(1948,9335137972723360481437),(1950,1153058408301519001),(1952,77380587548272994267971741),(1957,86871888822300),(1958,136903963353250),(1963,10920940892388331929607),(1964,136354475524216),(1965,74959046177398833338679416),(1968,15033663640),(1972,92369446510632),(1975,1130507972356915350),(1976,55314702657001202174312593),(1977,986392782670373014),(1979,1035908187637710969),(1981,126454038192152),(1982,137452846440607),(1983,7969682573058819367045),(1985,6715317451105015078933),(1986,8486204891529061244949),(1987,8486204919017993052181),(1988,136354877866039),(1989,8412471989218493407262),(1990,1441220604396478512),(1993,1153060607929049304),(1994,126459139006569),(1999,9445872501801622470686),(2004,101167352012950),(2006,932349587141869713),(2009,125358352932996),(2010,8117526774611486638104),(2016,116558836432921),(2017,9224362942036186472595),(2018,77380587593317786634698909),(2019,9335119967121145446562),(2020,936857034120347781),(2022,7674561686727914750087),(2023,72543851202621598884003984),(2024,8301958157964865118341),(2025,855784545655636115),(2028,100065759666200),(2031,1080963974248079414),(2033,14228693133),(2034,8523251546600273862791),(2036,123155906789472),(2039,1080995317645107374),(2040,1153053458754363542),(2042,41875083675052245073436103541651505288),(2044,1117024664956960958),(2049,454910295165706265),(2051,136903493197957),(2052,1013430876733325508),(2056,136904298897592),(2058,684627416702812257),(2064,139103322202328),(2067,11806479219254102499369),(2068,136903493451924),(2069,131406136729750),(2071,9445818456959042101453),(2072,846763051743076492),(2073,995397782834733202),(2074,10921017453581997211673),(2075,9187564039927376838863),(2079,1135030266232430748),(2086,131402243891334),(2089,25233924137),(2091,115462009970847),(2095,10939580516),(2097,131951194325124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751075 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c42684bf13e9 0x5b43e188011e0e 0x1d5c00d88410dea 0x212c05c883d0c52) (w 0x299a1abc3e9041e 0x5b47b440d581aa 0xd5c1f4c83f07b3 0x265a1abc3e90d0e)) (q (w 0x6c420884d04ee 0x12fc1ab884902da 0x1f0c05c883d109a 0x13bc20a427782da) (w 0x200434090211dc6 0x123c47c82771092 0x1d5c49680d50f42 0xb1c107884b0c52))) (q (q (w 0x21040b687c306ae 0x20fc05c883d0036 0x131420a401b87b2 0x5b62b88f568173) (w 0x29b2107c4d512b9 0xc70342778012 0x20143d542c790a6 0x189449e43579bb6)) (q (w 0xfa6137889a87b3 0x6c03a806f1135 0xfde14982a10152 0x113220ac0ff08b1) (w 0xbfa1eec3e307ba 0x2dca1f1c2bb1046 0x4cc1464459868e 0x144a249c8231036)))) (q (q (q (w 0xad413c8223078a 0xbcc1508e551d9e 0x1b7422c84930036 0x1b4439888f90e9e) (w 0x1ecc3b087570eba 0x17943cf896d04b2 0x16840cc87990a56 0x18a41c0879b0f5e)) (q (w 0x11d454a87988447 0xec402d83cf0856 0x764408823b209a 0x81c2bc8d731aee) (w 0x3e3481382930036 0x67c37b8a1f0eea 0x1e6c31487610ebe 0x207458942598046))) (q (q (w 0x6c6de85e90f5a 0x17941c0836b204e 0x9643d5897b0046 0xdac1c0879f12da) (w 0x208400d42238446 0x88e11185cc84b3 0x88a179c99f0ead 0x12ac1b442238ad6)) (q (w 0x204c8268183078b 0x1a1c54a80b3008a 0x124e3cc8089088e 0x1dac3d5859f1551) (w 0x1a1c24983670c1a 0x1e640d187ad088e 0x17444b683810f36 0xaac2e680230f5e))))) (q (q (q (q (w 0x1e7c11187b706f2 0xdfc0cc87990cae 0x39c41c0879b0f3e 0x6ea249c3810f36) (w 0x15d42cf87af0396 0xaac2238bdd0c1a 0x39e400d819f0eea 0x124c0d187ad0d0e)) (q (w 0x88c3db85cd0ba2 0x1e7c1c083790f36 0xbd447f847e8377 0x88e342848d1bc6) (w 0x88c17a902b18d5 0x88e001848d1bc6 0x1ee2249c5531dc9 0x3144435449f8c46))) (q (q (w 0x139e0da873a8943 0x13be41385a70fb9 0x118a278c62310d5 0x1b9c4b887711dd6) (w 0xd1c06c82cf0dca 0x10e02183cc88c7 0x264739450380be 0x906120801a8a13)) (q (w 0x6a289c61b05c1 0x187417041dd83ba 0x39c15f82e28a2f 0x146e5be8256857f) (w 0x46608c81231135 0x7ce2b4839d03e5 0x120219cc2bd0671 0x48c0a7804b0a2e)))) (q (q (q (w 0x12cc69b8f888a2f 0x21e40918007026e 0x2342298c5170616 0x10fc429453592ea) (w 0xf404a80b102b2 0x1f6c3ca877d02ea 0x12cc0a381ad0366 0x1fec24788bb026e)) (q (w 0x153c4a9862a8a9f 0x123c45d81a30ff6 0xfec271454f8a62 0x2244b481591f9a) (w 0x3bc44ad8d1d007a 0x6cc3ed879500da 0x12cc3238691035a 0x158645d8123026e))) (q (q (w 0x18745a48b4705c9 0x391424280590112 0x214c0ca83bb1efa 0x27843c0806d012a) (w 0x1f6c3fd87951272 0x12cc0d681a30366 0x68431d8123026e 0x122c45d854f0ac2)) (q (w 0xb82298c531091e 0x3a6400d42e18c2e 0x1586311886c8a9f 0x6a2bbc85d1159) (w 0x1244613407180e2 0x1696312886c8b37 0x6a2d3c5b30c19 0x2a44564423d847a)))))) (q (q (q (q (q (w 0x16a63d685d10c26 0x16ce092830b0d7d 0x155e2ab856b11a1 0x233417f81ff0cad) (w 0x1fca2f4c3090576 0x2a234ec7b10cea 0xa1c3f5808300e6 0x2c0417f8121022e)) (q (w 0x1ea432b896d0bd2 0x18843fd868b0d42 0xc2c427877901e6 0x12cc15d82e90cea) (w 0x25410a468b8d3a 0xe041908195048a 0x12cc15d83070d3b 0x1c5418481310702))) (q (q (w 0x1a2c6de87751622 0x1a2e0d681a30366 0x4c43e28251060d 0x1ee2128c2bb0702) (w 0xba44fd86a18c42 0xc3418146ab8f62 0xdfc0dd82150f72 0x2dea355c2bb0d56)) (q (w 0x1ee4328830d04c6 0x25b40dd83590112 0x129c33d42638576 0x90c2f180130302) (w 0x2ac158843d0886 0x13c02480891692 0x111c4f28012894f 0x10f400945e38176)))) (q (q (q (w 0x178c15b8a070162 0x286c12b833902be 0x13c1058657094e 0x98c105c3070092) (w 0x1e6425982bb0d56 0x67c3ba813304c7 0x9443cd81990c0e 0x1b52253c68b0f5a)) (q (w 0x9241ac80892062 0x37143208c948bc7 0x2ac141843d0886 0x111c15b46ab8152) (w 0x12cc05480ab0d56 0x20c09587548d57 0x196435046ab8d56 0x1ec4355807d004a))) (q (q (w 0x371232cc5e30f5a 0x32543208a1b013a 0x1a82355c08f0d43 0x1aac3aa80c11a86) (w 0x204c2f18659209a 0x1eb42598263094e 0x6643cc868b0c0e 0x9443cd819f0eea)) (q (w 0x1d54060833884c7 0x178c32282e104ae 0xf8c31e85e903fe 0xc243cc88131046) (w 0xab40ea88b68183 0x81403782ff12da 0x1dd413183090182 0x9443cd8199033e))))) (q (q (q (q (w 0x2c6a060c4b30576 0xc2c3e78263824a 0x66413187ee85c3 0x9140ea885705c2) (w 0x12cc2d980790616 0x98e06086750d16 0x3dc03b81250291 0x67c3f542e18616)) (q (w 0x39c36543398ee6 0x19d41708339022e 0x98e06082630d26 0x1e9c10a80571bad) (w 0x6643f781250f6a 0x98c06086750d16 0xce609280c085c3 0x5240798dd70f9d))) (q (q (w 0x1e9c10a804900ae 0x98c17083390f6a 0x30634580c10616 0x6543e280991151) (w 0xddc3de83df0702 0x6940cd82bb05d2 0x18843fd42638182 0x1fcc10a837f0aa2)) (q (w 0xa32170c2bb04aa 0x2e7219cc1831382 0x2bc158828d183e 0xdde04483590156) (w 0x120c24284f911fd 0x10f41bb8427084a 0xce426384d7129e 0x25b41bc83590112)))) (q (q (q (w 0x232c09b82e1060e 0xaec13182550fc2 0x1fc2170c0c10336 0x1fe42c787270a52) (w 0x99c15883ab0ca2 0x10f404b80af12ae 0x135c26980130fda 0x1fcc255885f098e)) (q (w 0xdde0448359000e 0x13f402580510155 0x74c2528ae71722 0xddc0c081691382) (w 0x25b41bc83590112 0x3c15d82550fc2 0x232c3f082e10416 0x6940cd82bb04aa))) (q (q (w 0x1faa007c2630182 0x208c102862f01d6 0x24ac7d483030d7e 0x98c00783090f8a) (w 0x3e060819b0576 0xe041c787c50d39 0x1f3c40c878b0fde 0x6c40d782bb001e)) (q (w 0x3e06081a50336 0xc72025c1310fdd 0x15fc33d84fd209a 0x195c1a989490c82) (w 0x27744e0817d1202 0x1fc2028c08301fa 0x305401287270a4e 0x2742f08fc90156))))))) (q (q (q (q (q (q (w 0x1f844b680bb0ff2 0x413415b8020804b 0x286c0bd867b12e6 0x2ec2e280250cae) (w 0x12ac26380871886 0x24344b687fd00a2 0x3f404185e3011e 0x4ac09987ed0fd6)) (q (w 0x232c3f087f306ce 0x66c007804b04a2 0x1ef2010c0c10362 0x69400780210262) (w 0x1e6a007c0c10336 0x3d2c010c1a50332 0x199427d8b2a804b 0x2cf432b86870e16))) (q (q (w 0x21fc01182bb08a6 0x190c33d404b8106 0x5ec04390330bb6 0xcca028c08313ba) (w 0x190423886870772 0x195c2ee867b0cf2 0x12e02582f700a2 0x1dd404781bb0bc6)) (q (w 0x1ee43aa86071026 0xc0cd819f0966 0x4cc09584f3001e 0x4c409280250042) (w 0x178c4b6804a8043 0x1fac46580fd011e 0x94010879b0fc2 0x4c4092812b0266)))) (q (q (q (w 0x36f423b4021801e 0x494047c1310097 0x1eaa010c021013b 0xc3dc8b130abe) (w 0x20941a580c18f6e 0x8401181a50f5e 0x947b08c5b0826 0xa845ca40eb801e)) (q (w 0x1f6c3ec8b3103a7 0x3d8420980eb0f32 0xaec012838f03e2 0x206c00d80230006) (w 0x418a075c00f0042 0x195c146815508f6 0x6f420981911d2a 0xe047f2837d071e))) (q (q (w 0xde41c3420b8576 0x418c028808313ba 0x2f143f64051851a 0x1fec128c4ab09a6) (w 0x56c3f542558006 0x60c044825713ba 0xa3432b825502fe 0x1fc43f08211041a)) (q (w 0x8c00187fb1f16 0x1fc4128818282b7 0x8c00187fb1f16 0x247401f87fc82ff) (w 0x5fc06581010fda 0xdfc4b686570112 0xaec3fc815b060e 0x1f84465881b0036))))) (q (q (q (q (w 0x82c3f887f50fd2 0x3c011819b0042 0x121419f894e82b7 0x2d3c47f8bf30562) (w 0x2cec2e887e10006 0x66c465815b0d0e 0x3c010820b1036 0x5fe269855482b7)) (q (w 0x2d4031816d01c1 0x30402882a11be2 0x7c43d7820b0f6e 0x414c3b086d10eae) (w 0x83432b817f0f56 0x6ec18382110966 0x181c00d80230576 0xc3dc84f302d6))) (q (q (w 0x6ec3ba8be11036 0x1ee43cd8607033e 0xc279820b02b6 0x3ac0b5800f0042) (w 0x18fc23d875480a3 0x204c0d987750112 0x12c40f816b0f5a 0x3f423d40638cae)) (q (w 0x1e2c044863f0ec6 0x195c03181af0362 0xdf41c781bd103e 0x14402583811fca) (w 0x3c01082bb01d6 0xc2c07987a880a3 0x84365805080c7 0x640cc87ea816b)))) (q (q (q (w 0x18c05a80f701ce 0x14433a830b0cda 0x8615d800f0042 0x132028cd870ec5) (w 0x6c43c5404d9b66 0x6cc3d640638eea 0x66c3dc40b5835e 0x3865b0898e8183)) (q (w 0x83a075c6210fe5 0x18ec49b415b8d1a 0x95c1338b7082d7 0x5c40ab8b7d0152) (w 0x10640c7819502de 0x33ac3a3806d012a 0x47c404826f063e 0xa141dd87c882ff))) (q (q (w 0x22c03681950b86 0x39f40c187470132 0x5fc1ae80f313ba 0x2784404826f0c5a) (w 0x5bc28d417f823e 0x63c0ca8bad02ae 0x1b408d880902fe 0x22c523411b812a)) (q (w 0x1efc6fb850914e2 0x39f403689e102fe 0x39f208dc8090236 0x1e407880830a12) (w 0x46c137817f0e8e 0x13342e1411b9012 0x160c497416f89c2 0x83e310889a82ff)))))) (q (q (q (q (q (w 0xd348318b031359 0x6f61c981bd20c6 0x3ecc24384cf0865 0x418c0de83af075a) (w 0x6f61c984b305b6 0x1c82108c1bf0965 0x69400c84d909a2 0x20bc001848d1112)) (q (w 0x6c43b1868d0422 0xe7c38c90632006 0x230c39484b3037a 0x1cba00cc72f0036) (w 0x29120dfc4b3037e 0x6fc4178003160e 0x6600c872f20c6 0x1a2464c813d0901))) (q (q (w 0x122c5dd89cd1562 0xe5c1ca81bd20c6 0x1d8c80a872f0032 0x4f639781bd1816) (w 0x4dc24d801917d5 0x6fe31384f3027a 0x144108c11f0909 0x37142798397072a)) (q (w 0xf841ed83e7037e 0x34b47bb40518032 0x1d8c831868d0c76 0x260a028c72f00a2) (w 0x18945dd41bf873a 0x214c163849104a3 0xf841ed83e700a2 0x2c1c15c42558032)))) (q (q (q (w 0x418c16390030036 0x1cbc1f3805110a6 0x1ca400c83e107b6 0x4f612a8755027a) (w 0x1c620bfc17f1115 0x144429817f027a 0xf9c0de839920c6 0x641f083db0e5e)) (q (w 0x6c43e0876280a3 0x418c34487390eaa 0x643978397072a 0x5c05b413d80a2) (w 0x6600a8018816f 0x18a0bfc685062d 0xc7174063816a 0x9563438e92816b))) (q (q (w 0x7a074cd7501d1 0x1cc4a2401f8932 0xade001890484c7 0x2d3a170c30b1245) (w 0x12543c842f78d0e 0x6ae12781aa8617 0x387a15ac5950569 0x156413943178b26)) (q (w 0xc760018bf484e7 0x2f1219fc68110c9 0xe4429743538aca 0xe600a803886ef) (w 0x266a1bec0031ff1 0x93c33143918cfe 0xe7e2b284108727 0x288206bc68101ad))))) (q (q (q (q (w 0xd446b643ad8ade 0xc6e18d801a86a3 0x161c00d43af8c72 0xab6156801a87bf) (w 0x6a157c2af0035 0x75400d41d783ae 0xf8e2c2801a83ab 0x6a208c5830035)) (q (w 0x15f400d44198af2 0xc46188801a884b 0x6a159c2b30035 0xa9c00d42a98552) (w 0x8ae115801a854f 0x6a03cc0790035 0x1d400d407780ee 0x1be037801a80eb))) (q (q (w 0x6a0edc1db0035 0xc2400d430f861e 0x7fe0ff801a8613 0x6a100c2010035) (w 0x82400d42038406 0x81e103801a8413 0x6a0ecc1d90035 0x8c400d41df83be)) (q (w 0x8a6114801a8463 0x6a102c2050035 0x4e400d4315862a 0x8e611c801a8273) (w 0x6a11bc2370035 0x8ec00d423f847e 0x84e10c82128037 0x7a210ac2190429)))) (q (q (q (w 0x8640f741e98432 0x8ee10c859083df 0x162a213c2190b1d 0x86403d44538432) (w 0x1f610c807c80f7 0x502191c2190645 0x86418f41418432 0xa8e2f282a28433)) (q (w 0x1d1a09ec13d1561 0xe5c1cc813d1182 0x14639780510032 0x121c08282c908d5) (w 0x15d44d6413d9056 0x418a164d0630b02 0xc7e7bb83950fae 0x18a2235c1dd0a49))) (q (q (w 0x1f5c3a842f385e6 0x1a0c61a906288e3 0x226c290852504da 0x6f41cc87eb063e) (w 0x3dda23bc2c920c6 0x1d5444e889b0fae 0xb241ca90630362 0x11f4247813488f7)) (q (w 0x11ec3b182f7090a 0x11dc0c28397072a 0xb241cc906311d6 0x149413681e888ef) (w 0xb2423b81e98a42 0x418a23bc399037a 0x3972238c39508e2 0x144310889b0912)))))))) (q (q (q (q (q (q (q (w 0x3204107447b8eaa 0xe543eb875108f6 0x6f4164846b20c6 0xc6c31b447b8732) (w 0x11dc23d44818922 0xf841f38b031b46 0x11de831889b07b6 0x11dc44e81e90901)) (q (w 0xb240de83991136 0xd1c02842c9863e 0x18846e7875088ef 0x10941ca839920c6) (w 0x2eea23dd0631eee 0x94c23d44958c46 0xa16142821288f7 0x321a24cc05f1821))) (q (q (w 0x77438c839d0aca 0x17fc07982e70386 0xf6c18a83e10676 0x191c09b84b307ce) (w 0xf6e656872900a2 0x32921f0c41108d5 0x144656872907b6 0x6f41cc83e10e32)) (q (w 0x123c24a43dba0c6 0x1ca41ed84b70ec6 0x4dc2598051195a 0x123c311898687b7) (w 0x31243ab43e7826e 0x159c1f387630c52 0xf6c0288cad0e52 0xf6c18f871887b7)))) (q (q (q (w 0xb2218fc1370966 0xf6e38c81370966 0x159c1f382f30ec5 0x32b4394805107b6) (w 0x226a18fc47b063e 0x1d44128831f0922 0xc7c44d80030966 0x400c3aa4251826e)) (q (w 0x16040f4431f84a2 0x418c18f8719041e 0xb220f4c399037a 0xc7c38c850f20be) (w 0x159438c41e983d2 0x81c2128c0e841f 0x188c31087470ea2 0xb260f4839920c6))) (q (q (w 0x174412f83950a85 0x14212fc39920c6 0x14612887551412 0x123431c83110571) (w 0xf7c02887630d1e 0xc3a8906303d2 0xb6a028c2c91136 0x6f48148105102a)) (q (w 0x1ca422782510eaa 0x109412f410580a2 0x94480a41e9a0c6 0xb2608289ac84bf) (w 0x6f41648d490279 0x1d8c2438251089e 0x4f6028872904be 0xc3416d868f1451))))) (q (q (q (q (w 0x226c128875520c6 0xc3a882b9027a 0x23bc38c425f9136 0x2c4c1d885750e52) (w 0xe64831854b0a8a 0xf8410742b984be 0x6f4831862920a6 0x6f612f813d0732)) (q (w 0x97c09e802119ed 0x2db41a68a18841f 0x1dc550820e8593 0xb2448a42db861e) (w 0xc361878c068593 0x115405b809700b1 0x2f3c1aa84850e5e 0xe046fe8e58812f))) (q (q (w 0x2ca05bc131071e 0x21604282ad00ea 0x28a18fc205041d 0xefc1ca8195010a) (w 0x415c211832309fa 0x19ec0cb803108fe 0xb0c734831d0cee 0x165c7b7861b0c3a)) (q (w 0xba44198929060e 0x28e1c081850006 0xc8c0d8802301c1 0xec430b83011a66) (w 0x2394174905704b6 0x81c1c081850006 0x74a070c7bb0146 0xc7433b8e8b0ada)))) (q (q (q (w 0xe043dd80e10c2a 0x2394051820703e2 0x15046eb40e18006 0x182a0e9c31d0cf6) (w 0x2dc15885b9088a 0x14ec1dc837d1c06 0x286c01890570a82 0x74c30a86170c82)) (q (w 0xe04051820d01c2 0xacc2c640a39066 0x185c07e881681c3 0xe0c2ee837c841b) (w 0x6241ac8ea6871f 0x207a0c4c0fd1c8a 0x3f4317891f1efa 0xfcc1f78e3a872b))) (q (q (w 0xe6644c88d91286 0xf6e15782a904ad 0x105c6cd8389059d 0x1ac35686fb076e) (w 0xee21a83d10076 0x20ea035c2a10759 0x1b0a1d6cbc31a1e 0x724301805f04f2)) (q (w 0x72c150806b138a 0xd0c19e874b0d92 0x20bc1488ef080d7 0x2a4c24c89bc8523) (w 0xa4447043b78ad2 0xe7425584ad00d6 0x1e5406e87db0196 0x23942b481cb112a)))))) (q (q (q (q (q (w 0x23444478879068e 0xd0c36483b703ea 0x37c46c80d1067a 0x306c14843d19e4a) (w 0x1ac38888e1081e 0x3743ed80cb073a 0x15a40e588950f2a 0x223c43c834711ca)) (q (w 0x1b241db81f511a2 0x2364068833d0686 0x1f2a035cf2501be 0x1c7c21a87350b56) (w 0x1ac1ea845f0ed2 0x1c0c2b4839d07a2 0x1b241db81f5068e 0x2364068833d0686))) (q (q (w 0x1c040f5873f01be 0x1da2035cf25036a 0x1c0403583d30862 0x1c0c2b4839d036a) (w 0xd0c36483b703ea 0x37c46c80d1067a 0xcf41db85031e4a 0x3442b4839d11b2)) (q (w 0x1c0c3648f2501be 0x17c021822080d7 0x237a021c7030d92 0x72c16686e30e6a) (w 0x281409b80e300d6 0x4dc67988ad00d7 0x8920fac48f1176 0x6443098615018a)))) (q (q (q (w 0x47c7b98eef032a 0x89625b8d5c8443 0x3b8a148c67f1f89 0x3412f43b79756) (w 0x2bdc22880170026 0x123434786271a72 0xf4e246903687a3 0x133c1d0844f2011)) (q (w 0xf5604a82148743 0x1160598045015d 0x388c0a88121041d 0x486038820e815f) (w 0x39410740af815e 0x75e0eb823687c3 0x8de26184cf1b89 0xa721f3c4c30665))) (q (q (w 0x1e40a8429d8686 0x5341c683e087df 0x2c241c6c12502a2 0x278c0ec8c1c87c3) (w 0x81c18643f38b76 0x10c600188dc881f 0x18d431884530635 0xa2c10a446b8006)) (q (w 0xc0c18083e306fe 0xc0928313159a 0x11ee1f184808517 0x47c15b902b0ce5) (w 0x125607f8c568903 0x22e43418e610c69 0x154c6108277196e 0x126600188b30a1e))))) (q (q (q (q (w 0x5dc1d3881d0b49 0x108c45984991162 0xc225844f016a 0xe6c40c8f4d0956) (w 0x4c42d24499939a 0x22cc40c84950932 0x1e2a24cc1b90006 0xb9440f8179005e)) (q (w 0x22e430b820d16a6 0x62480385890cf6 0x20642878c2104ee 0xe6c32381b91166) (w 0x11f42118101139a 0x126449884dd1b46 0x5e6001857f089e 0xe9c12f81290095))) (q (q (w 0x6e417481791162 0x11f41dd8101139a 0x126449884dd1b46 0x113c45d80030afe) (w 0x4ac5f6877a8253 0x5e4094886c82f3 0x27346d1847d0776 0x1264498810109ba)) (q (w 0x6e422780030afe 0x113c19741299176 0xf8c24988b082f3 0xf7c34183ae8313) (w 0xebe1598240865f 0x106428581df1515 0x126618885a48777 0xf6a252c3a71399)))) (q (q (q (w 0xc3c186823f0582 0xe9e1d38698894f 0x12b607b81db05cd 0x8f216dc20705b5) (w 0x8fa259c2411dfa 0x133e182830311aa 0xb0418281ff04ad 0x354a160c89312da)) (q (w 0xd1c45882cd0aa6 0x13760e181d503b2 0x5540ab809f04bd 0x1d9a04fc191032a) (w 0x1e40a4415783ba 0x81c212823e84bf 0x13ee1038544847f 0x10942e882071ae1))) (q (q (w 0x14261a688b08a07 0x1dc11882bf041d 0xf7c6c0423180e2 0x14860378c7c8a37) (w 0x369a267c4cf0479 0x9fc11c452787be 0x1d41d7452f85fe 0x1ad41fd8510875f)) (q (w 0x18ec2da816b0cc2 0x18ec69689aa82d7 0x13347714511917a 0x2c00880188a77) (w 0x306424d84828033 0x6c441245438782 0x95c0ea82408aa3 0x3ab22aac2010092))))))) (q (q (q (q (q (q (w 0x83a2afc4250406 0x360068013002e 0x264a00bc4d5098a 0x29ac30742e185c2) (w 0x175415485490c12 0x3b8a262c4250406 0x18603084d5802e 0xfe22a4c6470032)) (q (w 0x26ba1fcc00700ea 0x2d3a084c15d0212 0x132c3ee415d9762 0x15965738c788997) (w 0x2bdc3ee8bf31c05 0x22bc47380dd091e 0x221a2b3c8af1e4a 0x28545ab45798aea))) (q (q (w 0x29a22bec5d117ba 0xccc2ee825703b2 0x19dc6ff86790c86 0x2d722c1c50b049e) (w 0x7962df81e5074a 0x235c33c84230ac9 0xf9a1d2c44f090e 0xf9e3d1846d1a1a)) (q (w 0x175c30785a71765 0x23fc24245858876 0x8e62aa82388b0f 0x155622085b90c19) (w 0x5400580110279 0x1636817800c8b17 0x16321eac09907a9 0x16362438af70b46)))) (q (q (q (w 0x163e2de81d90a45 0x164603880770279 0x9b6133826d0481 0x39943108f1f1165) (w 0x26cc31386910c76 0x16560ea86488b27 0x39e08b80e70f51 0xaec18a86c1015d)) (q (w 0x1e9c07b831e815f 0xc7e18a80e70f52 0x3bba2cbc1db05c5 0x6743f945a38702) (w 0x26ac2d3c6210f62 0x1a4431d808f0b46 0x1542a1408f8c4e 0x2a44241861d0846))) (q (q (w 0x20d22a1c38108fe 0x243a047c593011e 0x4ce18482050266 0xd6e184835b0b29) (w 0xc3c71b81a301d5 0x164e4d5808f1366 0x3fc22cac125063d 0x169c2d5c3810262)) (q (w 0x164c41a808f1356 0x164e0f68824811f 0x19ca002c45d0009 0x324423e445d96ba) (w 0x19dc33c86151b32 0x23e311808e8b4f 0x1e0c3f3816f0235 0x13344a7416f8f8e))))) (q (q (q (q (w 0xb040898291120e 0x5bc18781251782 0x6b40d9825309ee 0x30ea2d9c67f0346) (w 0x5d4675809705f6 0x1e5c3fe843700f2 0x49416082af0fba 0x1d5c4cf8253061e)) (q (w 0x26ca04bc6291366 0x68c2d980970d16 0x4dc04781b3035a 0x39c09f80ae812f) (w 0x2be1878157063e 0x32c3c7812504bd 0x286425b869b0c42 0xc3c05781b30b66))) (q (q (w 0x23c04b8f9514f6 0x37f47b9800c812f 0x25e3118096815f 0x12c04e8e150a85) (w 0x188c4d9862701cf 0x25e04b86270936 0x1e9209fc3090e29 0x97e0d882538042)) (q (w 0x83a18fc39b18a9 0x8e4120854380ee 0x3cc42b89770552 0x77418a82bf0822) (w 0x25e04b85f88473 0x144213ac36504e9 0x26aa154c8bd0cfe 0x14cc2f34097812e)))) (q (q (q (w 0x144624783658d02 0x21ec2dcc30f1c71 0x170e7168591091e 0x164424785b91365) (w 0x178604b86231c5a 0x1e940d283eb0f8d 0x107c28241a590f6 0x1a042f382d109b2)) (q (w 0x1c3c62d802489b3 0x93c0d2862111a6 0x1f4a282c5e1012e 0x17a646985e78e1e) (w 0x1ec2282c6230a09 0x1d5c28286210bfa 0x14166e485e10c52 0xeda288c5110341))) (q (q (w 0x234c38786811f0e 0x18a43ab892d0c42 0x25c6e4824f0a22 0x150c0a943b78a0a) (w 0xc5424780f302ce 0x150e31189b28a23 0x26ca2cac5050b2a 0x22fa2f0c28d0266)) (q (w 0x26cc18481570c42 0x18a43ab8b730bc2 0xa5c311880b1b92 0x22fa0abc5cd15be) (w 0x21c41848259006a 0x372431487570c42 0x21f417342978676 0xc2412c828d118a)))))) (q (q (q (q (q (w 0xa5c43b87d90266 0x372431487570e62 0x55c311834b0676 0x17e41db85050b2a) (w 0x966283800c82af 0x694601848f127e 0x195214bc58b10f6 0x316c2db879b0852)) (q (w 0xede2c582f70f76 0x316c3e981990fe5 0x141631088d30e1e 0x3b8c283cc03002d) (w 0x14ec2da800c8b2b 0x141431182968bc3 0x19a214bc09702ae 0x1a1c27b85b7002e))) (q (q (w 0x95c1988d168a0b 0x56c28285d9001a 0x56e68482d109ee 0x32198c4d70019) (w 0x24fc282caf71a72 0xf022dbc687091e 0x375c57b861d15c2 0x17f6247830f0062)) (q (w 0x17342ffc9d10c51 0xa5c0ab86870bfa 0x262a14bc543012e 0xa5c123855b05ee) (w 0x25e2c58157012e 0x6443d8f1d01ad 0x35e04d800c8033 0x36a42ec83370709)))) (q (q (q (w 0x1a1c22a84c7156e 0x25c01089b282af 0x91e2eb8368812f 0xa5e32084550951) (w 0x10ec2eb83c504a9 0x1a1c5f98297001a 0x25e3118096866f 0x540058011041d)) (q (w 0x4604b85f88017 0x21ea00ac6870b29 0x1a442d587a51412 0x34266815c812f) (w 0x19fc27b82911e72 0x3dcc7d6800c82bb 0x102c0ff86b48523 0x224c0e0881d05fe))) (q (q (w 0x7fe15d830906b6 0x375a1adc7ff13fd 0x2ce43e342e185c2 0x2c17043c596aa) (w 0x3b3c11785f485c3 0x188c43b422f846a 0x12a642a80188817 0x13363fe819d0f75)) (q (w 0x1002165c2cb08c1 0x1d5c3af86e7143e 0x21bc51d8dc30ec2 0x1006000887710da) (w 0x10022adc6190421 0x162e2a684190c46 0x34ec43d81b302dd 0x68c53a86e7133e))))) (q (q (q (q (w 0x370c28587610eae 0x21b43d28fdf0802 0xefc826440190ee 0x16564c285450a8e) (w 0x442c586230801 0x29d41dc855a8803 0x4dc31188348ab7 0x133a200c4010b17)) (q (w 0x81c092830f05b6 0xb6e20c850b0e4a 0x18ec0888ad30f35 0x34ec3cc87bb0346) (w 0x1d843ab86e7133e 0x29d416d87b71b86 0x133e285841917ae 0x52452c80cb0075))) (q (q (w 0x1fc40e7839d086a 0x1d7c50f81a30366 0x1d84373875d0e9e 0xec0d187f88077) (w 0xc3c4948aa10b22 0xee5d48629024a 0x1e6c1d881310905 0x1ebc21a81a314b2)) (q (w 0x287c01d849b0f6e 0x133c5d486290ebe 0x81c295800b0c4e 0xb143c5403b8022) (w 0x296408881e90872 0x22e41d883b9077e 0x1214103830f1542 0x287c0cc88bd0f9e)))) (q (q (q (w 0x1d7c2c887ef08b2 0x2a8449488b10eae 0xc3c16d8dc312fa 0xec3d688b9024a) (w 0xee2008011040e 0x163c0e08081032d 0x106454c8bd70a16 0x274c45e4081840e)) (q (w 0x2c04081b11172 0x299c45841cf8022 0x18a43ab892d0362 0xec06c81cf1752) (w 0x17b4292403b8802 0x3f2429441cf90ce 0x17c43c1842b0b3e 0x17241498db70be6))) (q (q (w 0x106428585450036 0x1a042a442c583be 0x8ac7f180a88803 0x54c74d800d07ba) (w 0x90c0788fd10a02 0xb142e184750f8e 0x1644314875d0e9e 0x73c08f85951c5a)) (q (w 0x29d424781ab03be 0x4420084190a16 0x73e01d8fd90c46 0x73c115c6231fbd) (w 0x116443741cf8816 0x188c31487570b86 0x221400642c58802 0xb147ec437b86f6))))))))) (q (q (q (q (q (q (q (q (w 0x440e7840b1752 0x27440d241cf8076 0x8ac3148623026e 0x8ae0df88c4834b) (w 0xec00581a5039d 0x11c427e8084834b 0x1874161819708fe 0x2f5c103852b060e)) (q (w 0x65e28584190e4a 0x1d42808f010035 0x65c40e847903be 0x3a43a78db70eea) (w 0x15ac3cc85830eba 0x1edc23a81bb1b86 0x2a6404082db0f76 0x15142e487251296))) (q (q (w 0x3a628582070832 0x65e3fe81310145 0x370c4e881cf8336 0x6f40e08fd2858b) (w 0x118c0ef81d9103a 0x1c9416288e313a2 0x3a410384190a16 0x694008800b0102)) (q (w 0x10042e140818076 0xd4c17585ee81d3 0x10a4006859f093a 0xde42e48799110a) (w 0xb4476c88db1e0e 0x1ebc3dd86811a12 0x1d3c17482ef01d2 0x1d5c496821d0eba)))) (q (q (q (w 0x16440a840e98c52 0x38b42478125061e 0x3a41a38b730f5e 0xbe2074c6290eae) (w 0x6f62478125061e 0x81c0de80e90f6d 0xfe408440e99752 0x221404482ad001a)) (q (w 0x6fc3e8878d1e82 0x236c05c837912da 0x34241688c5b1db2 0x6f400586810c76) (w 0x282c0e740b9840e 0x1b9c48987570172 0x2c07480d9035e 0x2045d486290ec2))) (q (q (w 0x8ac01d81a50022 0x3a45d486290eae 0x4401d81a50102 0x28242b0403b8016) (w 0x16bc69140819a4e 0xb34527845e8173 0x1dc43b586e7126a 0xd1c43684a10c9e)) (q (w 0x142c2128d270c46 0xec05c834d040e 0x16cc43d40e98022 0x23f4186410990da) (w 0x188c08441a5840e 0x4421285d1034a 0x4245e387ba8213 0x280a084c0110ba2))))) (q (q (q (q (w 0x191c4368a3b0942 0x6ec60a8544837f 0x188c0df8207034a 0x17440748109068e) (w 0x3a6008803b084a 0xd3405c82070101 0x2f1c43d40818022 0x277c79a81ec8213)) (q (w 0x81c2a288fd0b52 0x4dc21285d10212 0x16a427d41098c46 0xd1c5048623037e) (w 0x3a409b80810212 0xec21285d10016 0x216c43640818022 0x16441ed823e81d3))) (q (q (w 0x35c417f811706f2 0x109410388fd061e 0x110400641098ba2 0x34b4309857d14ea) (w 0x20408bcb3b0d0e 0x2c008803b084a 0x8a414d81e88077 0x12b428982bd03aa)) (q (w 0x3cc4d0887510c6 0x44194831506ba 0xec00581ff10da 0x69632e82e68103) (w 0x7a412b85dd1c35 0x12b428982bd03aa 0x3cc4d0887510c6 0x204194831506ba)))) (q (q (q (w 0x2c0d081ff10da 0x2092040c03b0022 0x20441a81ff1c02 0x1b3a040c03b0016) (w 0x21b45088a3b0942 0xaec20741bf8c8e 0x100c6dc82e6839f 0x774291852511e2)) (q (w 0x6fc0eac50b0832 0x6fe3238315039e 0x440df80211069 0x1b3a040c0810076) (w 0x148c292859f0736 0x320dfc50b03ba 0x13dc33f816b156e 0x76c1d7879683db))) (q (q (w 0xb245b08bcf138e 0xc2410380230a06 0x109441288bd10f6 0x95c15e82e283ff) (w 0x14dc0ee855f11e2 0x8a6212800b0a16 0x28ec3148c550ead 0x21b425081bf147a)) (q (w 0x76c2978648837f 0x81c550813303d2 0x6fc115c2bb0612 0x174421281ed03fe) (w 0xec008800b0102 0x6fe15e82de8103 0x2ca0ffc91b0b9d 0x39a211fc089055a)))))) (q (q (q (q (q (w 0x20214dc55f0c26 0x1a0426a40818c46 0x106453a8d27058b 0x20401d850b0046) (w 0x182164c00b0022 0x178c4b640618d02 0x4fc18182ff051a 0xaec18482070266)) (q (w 0x1bc09787c8827f 0x207a16dc3bf0412 0xb8e317891f1cd2 0x1f743cb813f1a4d) (w 0x24b450f80d519f2 0x23246e187570ebe 0x2ea44718b61104a 0xec04080610592))) (q (q (w 0x96a06ac00b0022 0x215414b838504ee 0x190422a801b12aa 0x914124826704da) (w 0x17141d580270bda 0x148c2928a750806 0x142c011841903ba 0x4401d808100c2)) (q (w 0x144209fc0d50016 0xe7c36942499c5a 0x740e886bd00ba 0x7344968df1143e) (w 0x1a543ab875f0692 0x12f412487a50c52 0x1dac11a83c50c96 0x28ec508886f044e)))) (q (q (q (w 0x765d482ef0002 0x1f443ec80350ead 0x6ec31781930c52 0x73c17f81e912da) (w 0xc241038aa10266 0x2ea4030801d0576 0x44040803b027e 0x7631180d50016)) (q (w 0x7401dc425022d 0x7604080110016 0xab40528aa50f99 0x1e241dc83bf0332) (w 0x6cc24287ed06fe 0x24a418282c10b22 0xc340928aa10c3a 0x74450800b061e))) (q (q (w 0x22847708011040e 0x17600e84f1003a 0x3b82040c5ab1589 0x174450800b0212) (w 0x74278801d0022 0x4410381bd00bb 0x42662d8fc081ab 0xb0c0f485eb0109)) (q (w 0x2ff416d8321052e 0x1f340cd87ed0702 0x1b9c0d789130f12 0x1740058dc30ec2) (w 0x1eac00882071156 0x74278801d01aa 0x44005805d0076 0x1eac31788a680bb))))) (q (q (q (q (w 0x25b418481cf103a 0xc2410382ff0606 0x174008800b0576 0x21600e84f1003a) (w 0x214212822b09e1 0x74005801100ba 0xdfc7948c948023 0x3fbc17d401d848a)) (q (w 0x17618283010cf6 0xb3a042c1fb02d9 0x4fe42380d583d6 0x4b20c9c1a31355) (w 0x172c72d86d7096a 0x72421a808504e6 0x1fca096c33d0542 0xa7409688711522))) (q (q (w 0x18ec33d836b1cae 0x1b4437b8bbf05de 0x17243ab892d0ec2 0x1d743a782a10392) (w 0x1fe2096c5710c52 0x18ec09688771cca 0x21b473287ee825b 0x4431d8193025a)) (q (w 0x126c0738834825b 0x172073c627025a 0x614025405d803a 0x64e4cf87fc825b) (w 0x64c2d5899f10f5 0x1a442b686290eae 0x1fe20c9c1a30c4e 0x68c0c988770b56)))) (q (q (q (w 0x39c00886270d22 0x172073c6231356 0xf5456141938c2e 0x168c6fe81951ede) (w 0x8520dec3810262 0x15433d83070512 0x234c1a285e680ab 0x1541b590271cae)) (q (w 0xc409286150c3a 0x47c3f941cd9bae 0x409c0658373029a 0x1f4c38788d31416) (w 0x21c424782191a76 0x7364678627039a 0x1ec43528d3b0bd1 0x1d8437b86e7039a))) (q (q (w 0x1884467856d0c52 0x852073c0e70022 0x5cc4a941cd850e 0x8440c78457072e) (w 0x46c67583b90136 0x47c0d9878302de 0x34ec0d187c70fce 0x39c00586270432)) (q (w 0x15b431487610dce 0x58a08dc86d0022 0xad20b1c87b0ada 0x724125821f04f2) (w 0x21b42508162839f 0x2dc208dc0110236 0xdf42e485f10b3e 0x5a41df8b9082c7))))))) (q (q (q (q (q (q (w 0x60c0c08e7701ca 0x58c1bc896d0112 0x39dc73e40e5824a 0x12c43a041838222) (w 0x37430082d30e36 0x65404a81830f9e 0xfc421787ef0f16 0x34bc2f881c91b6e)) (q (w 0xdf42e485db0bba 0x24b410e8e5706d6 0xb2c0e740dd8542 0x167c5b884ab09ea) (w 0x39c29584351caa 0x1d5c49687610da2 0x1d743a7875f0e5a 0x44150856d0c52))) (q (q (w 0x60e19e83430676 0xe046fe811102c5 0x60e0c187ef0f9e 0x1cf469785ad0be1) (w 0x7141be86970b92 0xb341b5837506de 0x7161508e57101a 0xdf40b185db0221)) (q (w 0x32c1aa838682c7 0x12ac08884610772 0x25b402680e50112 0x71419d816306f2) (w 0x2c0c281a30f9e 0x1d3c3ab892d0dee 0x34ec15082ef0eba 0x15b431487610dce)))) (q (q (q (w 0x396073811b0022 0x58a06ec12501b9 0xcec0c141c58702 0xa8469d80e501ba) (w 0x1b9c37b87570016 0x18a43ae874f0ec2 0x46c09280110ada 0x28c3fe40dd81ce)) (q (w 0x37445e81250346 0x3fc206ec11b01ce 0x191c813869106d6 0x1d8437b862701cb) (w 0x60e092856d0c52 0x10bc02f83b5079d 0x46c0c180dc83a3 0x1e6a06ec6230022))) (q (q (w 0x20d42e48a910362 0x46e00882a10392 0x46a0c1cfc70ccd 0x18a43ae874f0c76) (w 0x46e00880dd0ada 0x189c08d80970ff9 0x96a08dc1a301ba 0x30ec0e4c9290c3a)) (q (w 0x25c3cd41e98702 0x46c0d186471412 0x7a204bc0dd0c4e 0xc8c09687ef0262) (w 0x4407386270c76 0x46e06e809710da 0x16aa06ec0dd0259 0x3743f7812d8d22))))) (q (q (q (q (w 0x189c04b886d0236 0x68c45c40978c46 0x32c79240dd812e 0x137c04988c5075a) (w 0x1f6408880af1d2a 0x1d843ab86e71a76 0x39a42ed85710c52 0x3743fc83811522)) (q (w 0x39c008800b024a 0x102c04b88e30c76 0x150417d411b812e 0x2a441918c3b1252) (w 0x189c0ce87f90262 0x46c20587b70c76 0x22e4073801111c6 0x4b4205411b812e))) (q (q (w 0x191c31380dd0ff2 0x1f7204bc0970236 0x219c0068fd10332 0x614247853f024a) (w 0x33043c140dd9a4e 0xc9208dc2190f8e 0x185430e819d83a6 0x67c1b5811b0062)) (q (w 0x11d43b086f7204e 0x123c2b686270c52 0x376311801101ba 0x20b408f80a30431) (w 0x20b43f3411b8ffa 0x11d43de41d38432 0x340ce83811fa2 0xc443386150c3a)))) (q (q (q (w 0x7a6247853f024a 0x46c0f4862303a5 0x100424781ab01ba 0x25c073800b0c4e) (w 0x25e42f840dd8022 0x1bdc3a782a11cae 0xdac31487610eba 0xb4468480170b92)) (q (w 0x25c07386811db2 0x1eea00bc0110ada 0x46e06e80170336 0x8bc06a81d11c61) (w 0x26341ba836f108e 0x287c3a78f8d043a 0x1bdc373892d11f2 0x1d5c3af875d064e))) (q (q (w 0xa842b686290ec2 0x15b4314859d068e 0x21ea06ac11b0022 0x3540738017032e) (w 0x46e47a87a4802f 0x30ec09886170391 0x65c47a879a832f 0x1b9c813836b0236)) (q (w 0xc8c31487610dee 0x442b68627068e 0x35406e80e7002e 0x3f4429c40178c46) (w 0x7a44338185001a 0x6ac471853f024a 0x15c400840d5891e 0x18406a840a81bb)))))) (q (q (q (q (q (w 0x39c04b800b002e 0x3542ff87b681ab 0x5c03088e301ba 0x5e073800b012e) (w 0x25e00b80210a85 0x84411d861d02c9 0x391407983b90ab6 0x6b41be884f02de)) (q (w 0x68c3f38d9b0b92 0x2c313886d0366 0xa84010875d0e9e 0x5c008856d0c52) (w 0x5c0d080970c46 0x1724548854281ab 0x1d743a782a11b36 0x4431d856d0c52))) (q (q (w 0x39e4d580d50096 0x3540738efb1179 0x18bc24d8d1881cf 0x3d84706838f103e) (w 0x2c31380210096 0x39c06a80170022 0x138c203845c81ab 0x25a443785c90386)) (q (w 0x10d40488d9b039e 0xe3c0ac875b066a 0x1f9c079831f007a 0x6cc5ea87c70f06) (w 0xa8401081ad0346 0x14ac25b86470016 0x1cb43a7862311f2 0x1d5c3af875d0da2)))) (q (q (q (w 0x189c34886290ec2 0x191c008856d002e 0x5c12f809701aa 0x2d1417240918c46) (w 0x5c01040d581fa 0xc744f4867281cf 0x158207ec617057a 0xa02048c09101ce)) (q (w 0x1842a1407d80fa 0x1f1a073c2e10342 0x176c6bd411b8332 0xce40bd80872066) (w 0x320b2c083000e 0x5be30a86411a92 0x195c2ee8b7d0cf5 0x38b4039808302ca))) (q (q (w 0x123c7e8816f01ee 0x5940cf878282cb 0x61400b82e10016 0x24424780970356) (w 0x5c04882e10236 0x370c21c8c62812f 0x10140a5878300b6 0x1cc3c1411b81e6)) (q (w 0x59c0a581a920c6 0x2d5442789030196 0x32ac08f83b10236 0x191c04b87e7101e) (w 0x442b6800b01ce 0x24424782e11c5a 0x20c204bc623002e 0x66c12940e786b2))))) (q (q (q (q (w 0x176c1dc85868237 0x5c04b811a82cb 0x1ff40de887a8237 0x72636288f082f7) (w 0x46c2a181bd01d5 0x195c19c40eb8022 0x6540458099012a 0x8b415c41cf815e)) (q (w 0x73c722866f0c5e 0xb8c10741cf8d8e 0x1b1c085812f19ce 0x90c1dc8482825f) (w 0x320e7c1cf09f2 0x73c0b282430052 0x142c1518783025e 0x40d443781f10386))) (q (q (w 0x383415080351362 0x1b4435d87570c4e 0x1d3c3af8a1f0ec2 0x21ec2b686290eba) (w 0x2c00b80eb00c2 0x24408d87e7052e 0x25c3d2801100d2 0x4be098820a8053)) (q (w 0x4bc3fe8b8b0fe1 0x1d5c39880290046 0x46c008856d0c52 0x5c04880eb00c2) (w 0x3a8c43d40298016 0x3ac005806113de 0x8404880970052 0x152014c623002e)))) (q (q (q (w 0x18623f84830c2a 0xa400b802110ed 0x47c7bf40178c46 0x17c441481fe8053) (w 0x2461508e551d9e 0x10bc1e784171a5d 0xd7c0b1409780d2 0x1f343f683211dde)) (q (w 0x1e240d681a306d6 0x228400581b31cae 0x1d8437b863b0542 0x15b4314875d0e9e) (w 0x3ae00880171156 0x1fb208dc0170bf1 0x1f3408d81a3038a 0x494075833b068a))) (q (q (w 0x1d3c45782a11142 0x22ac2b686290eba 0x21ac7708011002e 0x21ac01080171142) (w 0x1a4404040eb802e 0x21ac31380eb0c8e 0xb12040c0171142 0x182075c2d12056)) (q (w 0x22bc813836b033a 0xc430a861d01d6 0x2c24782e1024a 0x65c0de40619156) (w 0x409c1b5819b0fda 0x42445786270646 0x21ac04080610f56 0x8400b80111156)))))))) (q (q (q (q (q (q (w 0x15b431487610dee 0x5c00888ab10d6 0x56401e40178c46 0x20602781cc80c3) (w 0x68c45e87131165 0x4261b580170c42 0x277c2ec804f0429 0x46e30a861d0cf6)) (q (w 0x46e08d80c50421 0x1eec09281950146 0x28e5e5887b0ffa 0xdac00b82a90362) (w 0x1422084c1090022 0x17c0b68d4103e2 0xd3c09f80851166 0x1b9c496821d0346))) (q (q (w 0x18a43b087570da2 0x4241a38011002e 0x216008857105de 0xbca097c61d016d) (w 0x4fe08480110ae2 0x2f5c50d81e500a1 0x14618e8baf0aea 0x3dbc45881f11379)) (q (w 0x5544d5831d00a2 0x1d843688191015e 0xdac00b800b0c52 0x4423a87cf0c8e) (w 0x2143f781310212 0x442b8813f10da 0x21bc2cf890a80a3 0x150c2e88c490c96)))) (q (q (q (w 0x18a43ab88f9002e 0x4240288021096e 0x21b2042c0110ae2 0x14602880850042) (w 0x194a042c3f5062d 0x12dc47c8c550836 0x14631180508213 0x342433c85d11771)) (q (w 0xdac09fc0170d0e 0x2694327415980a2 0x1ec20b1c75711f2 0x18840b2c8710062) (w 0x18845f98b5882db 0x1104323862902c6 0x19e432085d1001a 0x14405d86870cee))) (q (q (w 0x3740ac836b002e 0x6c40d180a280a3 0x4400b82a90147 0x254039820e82b3) (w 0xe40ca829102ea 0x1e0c3f3811f0efa 0x21b40d981a304be 0xd1c1a580210f8e)) (q (w 0x1d8437b838b02b2 0x14400b800b0c52 0x39143f340398c46 0x3e7c43741598382) (w 0x19fc58c89eb02c7 0xcec3ab8731002e 0x18a43b086f70716 0x21ea0e0c0510022))))) (q (q (q (q (w 0x70437f41c597c6 0x2c0d18159038a 0xe400b82a9002e 0x62c1fd852c8383) (w 0xf4122896909c6 0x5643f380f300c2 0x6cc0d1825f0f06 0xd2c01087c710da)) (q (w 0x1d8437b838b068e 0x191c00b800b0c52 0xe601c80510382 0xf61a68baf0509) (w 0x154201cc6230071 0x1f7c1db415983da 0x7140cf819b0f2e 0xe2c19d815b10f6))) (q (q (w 0x300c7c9825882b7 0x25ec0ad418b8d0e 0x14400b800b027e 0x8400c413f8072) (w 0x4fe01c8017027e 0x320adc3471cc5 0x1a1c05d86770c82 0x55e14b81568177)) (q (w 0xda4706895705bd 0x12ac24786170c86 0x175c12a8af70ce6 0x2ec0ab800d0876) (w 0x8419d8b5517e6 0x1d5c37b88f90716 0x5c34386270ec2 0x56c31486470022)))) (q (q (q (w 0x188c0288039027e 0x21ba01cc0110ae2 0x2f040894051807a 0xaa45dc867f02ba) (w 0x2ee00b85430016 0x89462a8bd50109 0x652042c8f9096e 0x26aa08dc1250236)) (q (w 0xa5428785e5010a 0x21631487570532 0xe043de815d0389 0x21405d413f8346) (w 0x2160088039002e 0x2ee00b8bcb1771 0x179443d81ad0981 0x1bfc2c941578a1e))) (q (q (w 0x2ec0ab838112da 0x21400b800b0552 0x1cf41c481088177 0x23e425b8bd50d2e) (w 0x424007886c8213 0x18a43ab80850176 0x179400882950532 0x143c1778039002e)) (q (w 0x2ee46f886e810b 0x55e464815d0fa1 0x4fc00880a3002d 0x5c0058d3b0176) (w 0x1d5c39887610dce 0x3209fc0110c52 0x13dc382816b06b6 0x4fc0d888250cfe)))))) (q (q (q (w 0x143400b800b0552 0x3124084413f810a 0x1d5c14c829505de 0x1a9c45841098c52) (w 0x4fc084886d001e 0x179400886290eae 0x15c40428039002e 0x176435a40858022)) (q (w 0x21209fcb1903da 0x71405140858c46 0x21400b80b90346 0x27ac3c640a38022) (w 0x342da860d088a 0x4433f84f7156e 0x5c2e880390526 0x23241c4880c82b7))) (q (w 0x21414f873102b6 0x1d5c3b086e70146 0x56401c80110c52 0x5c04285d10016) (w 0x28e31180170552 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,2040039),(2,3657476037470802028615343217773977616185991172),(5,163),(6,14631420108),(7,15436537908),(8,14228070440),(9,119860593524871),(10,139104395993250),(11,16107864185),(12,8892344053508042309684),(13,8560081975006121230376),(14,9224200799803271299222),(15,136904298405940),(16,1499188),(17,127008962437172),(18,10604478616),(20,7969709596305851031685),(22,100065759518744),(23,96217939001489),(24,123709152485529),(25,69219341984059481622904965),(26,126037305659656299185086516),(28,116556353413168),(29,1085494518890119208),(30,8892371100948827127849),(31,2535581006945598143868351033843732),(32,208923115102261),(33,15348159481073740578823),(34,936845489248239751),(35,7969700589106730508421),(37,15033680024),(38,15033680016),(40,72846303887831052686114857),(42,619039540219977904509970202665),(46,619042563678225074202990624918),(48,66194666085139491557875764),(49,15033630864),(50,4612194980716322430993),(53,614064505325822370500573569065),(55,79723788034088),(56,84121834545192),(58,79723788017704),(59,84121834528808),(60,84122371432488),(61,648593671881523241),(62,4219251276613911362929467587592233),(63,136354475507832),(64,126455045546025),(66,1035951073825595477),(67,1013431426018943109),(71,1080990369439490088),(72,34714767393885434938667962936109716552633245089833),(75,111233276977622175338274841),(78,15033884823),(79,470469204716149172060556394616),(81,8265096176320723615829),(83,1139531665762648237),(86,65289853418943270651740212),(87,918838788259815574),(90,16711852238),(91,100617260621968),(92,1139543212379906260),(93,107602810480701473154310185),(94,126456052252696),(95,1153058959668330695),(96,136349643374623),(97,136904835866814),(98,15436669071),(99,116010960257179),(100,1013428677710053533),(102,5192920855881346659210373342331036),(103,127007687565462),(105,7969952822025702842501),(106,8117414167029220417588),(107,981896879624298639),(109,419248647384129168389729448956387878027268),(110,14228070505),(112,8892253961175604199464),(113,548888),(114,53174150463257265985482312163757826089),(115,8449410521610939695156),(116,67706561197877932602081333),(117,1139534415279702166),(119,117107988783156),(121,86321931657268),(123,84122639835188),(125,117108257234996),(126,633901470964155090824273838132),(128,117108525670452),(129,117107988668468),(130,1121476580557750325),(131,136350046027805),(132,2535600815799726173892777200721961),(134,1139542661952872654),(135,15348200035464847679556),(136,1139542661952815261),(137,10604478561),(138,140751985582287),(139,1085495069049102498),(140,1116976830361927800),(141,72846266989839859355689001),(144,689131016531509288),(147,136350046322808),(148,554662427453129677243281244256),(150,9298276037813631115423),(151,116010758955152),(153,100614374064168),(156,136901613223976),(158,80273342496821),(159,1139543212245139508),(160,833265996822650921),(162,571996306942543523286095175733),(171,72846193171326819904552988),(174,1139543209158131869),(176,1013427027905290373),(177,9445872501796052058142),(178,8486515699278118567960),(179,118757524668551),(182,8486515699279393636376),(183,138004213203148),(186,8892253978219175354504),(187,136905372770520),(188,633901773859764864570290274517),(189,76171182108773106231615518),(191,136905305628891),(193,626473225859619067144766341282),(195,557121078272726585324201902213),(196,7221154383467752410644683575435304),(197,139104395993304),(198,7010614031154211373198),(201,594280739102201884087518773398),(203,1040435979876753567),(206,76171551048194472591900825),(208,138548733771828),(210,77682819030195499271618612),(213,1080990918658695300),(218,15089819494550180372486),(219,37783101291044113199169589),(220,16711852182),(221,7047480478460130828312),(222,1080990366688337961),(223,846779546632224820),(226,1135012117779759134),(227,14496817299),(228,574473397053855650222317936692),(234,623994323872435739228702670888),(235,55617081735400891926749224),(236,125905692565544),(237,90718635196456),(238,125905154768936),(239,125905155432488),(240,95118829854772),(241,125905692565556),(242,1130529414310109317),(243,125905155432500),(247,1026911433608568873),(249,3726679202636423831569),(250,74961407392151719240966185),(254,67707667772822829113090073),(256,96218475716648),(257,127005338427432),(258,100616522227752),(259,127005875298344),(260,127004801294376),(262,1130498624762978356),(263,9798992004),(264,115462009774233),(265,819750800901324841),(266,1035923583015108649),(267,1035927981531652230),(268,1116994424627699753),(272,8855473087759156224153),(273,1121528263711645879),(276,72846304058984336837738536),(280,8597011484801921089576),(281,118760544657561),(283,8302030245798761136152),(284,72846229970236628315570216),(286,8560118003803140194344),(287,7674624743720103247912),(288,8560118009300698333224),(289,1080987620459790493),(291,940911810001611851252278206556),(294,139103322210466),(295,1966243),(296,84122438516868),(298,132506252443855),(299,102266259734690),(301,9224412483830171361430),(302,89464532510094128935411720),(304,1878069770264682541),(305,7231862353554964619397),(309,8781690634857772212399),(310,8744801627218558124072),(311,990879339733262483),(314,623993112917222048522187145269),(315,819742003801809029),(317,138555177050236),(319,105016045478050),(322,860287595594170409),(325,9187509991781562728601),(326,1080950232232017972),(328,7527127353424409182353),(331,123709756268701),(333,1085494515534651432),(339,97318524297256),(341,1085469776657268881),(342,97318390079528),(343,132503030833192),(345,132503030603816),(347,1153058960272392398),(349,12282388532),(351,828752501658509364),(352,6789226072425796649000),(354,139103322095778),(355,981897982155620454),(360,16980492513),(362,103916265431092),(363,101716839407668),(364,103916265316404),(365,1040418934828884008),(366,136350046290040),(367,846777896962129972),(370,846774597487591476),(371,846777896022474804),(375,876598),(376,138555176222816),(379,1085491217536745634),(380,972878686864064662),(382,11400596770701426606105),(388,101717106917416),(389,9335133488916955603078),(391,101717107744808),(392,136901614297128),(394,101715093651496),(396,136901614051380),(397,136901614051368),(398,1135044560554819774),(399,1878109354898235477),(400,6752283039184717062289),(401,1116994422614433833),(406,1135045107491635356),(407,1121528812863168552),(408,1013431426824650909),(409,131956026753228),(411,114856845207439983454167165),(415,9335083949317632024628),(416,76170591772478738989023380),(422,132506655170726),(424,4612100396326914007069),(426,13289054355),(427,954848893110493205),(428,103915459944500),(430,139100905775156),(432,9445584246135026057269),(433,1135011022429847605),(434,1139542662556950744),(435,123709353599028),(443,30830744697985379854360582),(445,5192923322088764118788450855149725),(446,1080994767956607166),(454,7969822202789813756036),(455,1080990919195746463),(456,76473450493255292561105058),(457,9445872508402249490589),(458,512562792903111433488352452660),(459,950348591616016516),(460,3657659792607537303824182347581469875851567129),(464,125909182619853),(466,1153047963545280702),(467,1031441422924947508),(468,125358554316997),(473,12101532543344930578500),(477,1040457422299242536),(478,1139531666702164125),(480,126457663250566),(481,1139534415615606868),(485,15532626928409852280840),(488,16712081633),(489,1121528813467697359),(491,15053020595190753755202),(492,116556286296119),(493,1085469776657268776),(495,136905372803112),(496,7969822202789813756054),(497,136904835899432),(498,132506252443801),(499,39881403950562777832698719593454157876),(500,614084756272399185657342230648),(501,139103321735325),(503,7969822186296669511720),(505,42041541452770862087124372520032247848),(507,614062390628159919811566903345),(511,72543814246061062355009672),(512,16980435169),(514,4381522934052627903213456376086673),(520,132506789388328),(521,1085494518890291359),(522,7859240804345218998405),(524,128108608659496),(530,132506789404712),(531,1117024664621465641),(536,136904230830135),(537,1085491220020134096),(539,8486398587000874836113),(549,16711852230),(552,16711950555),(553,1080992019110461481),(562,3394583752918306299924),(564,633897239797537404163015737396),(565,9445854494003203604633),(570,68725181423645),(571,657599221734023221),(573,136904566841384),(576,77380476948901385064407193),(585,1603340847884836949),(586,1121513416076533909),(588,9187487456735626264616),(591,136349642842136),(592,9298113876332685008950),(593,12101609091893540757529),(594,1031443076219043973),(595,596757223385346958580060848168),(596,5111763975227949170938040514166836),(598,6936804518167793008680),(601,574473698252265853157117050920),(610,633898146417930431326113529896),(613,126039814556467958842564661),(614,1134993977717522529),(616,77380513756812893495181528),(620,1139542662556950685),(622,554649429729537246775479017512),(627,13318932063474063417350),(628,9445859002550700409038),(630,7969709596855741055110),(631,1135023664799686749),(635,16980517071),(642,1153054010859274456),(643,139104395993309),(650,32644797613767974040444964),(651,65288931063708144234455092),(652,68916741670855888661094548),(653,1139547611097137192),(654,8597155632980245651604),(655,1153060607123234868),(656,6493970066010503438376),(659,136905372401704),(664,74960337481010839532011572),(665,140752589619407),(666,136354878374008),(669,1153060607525929117),(670,9224448524173404684438),(671,1040455222873743513),(673,15436529785),(679,1121522215793655848),(682,77380144857960215316136109),(683,136354877808745),(688,123157517115488),(690,126458334429390),(691,42540407629092537210510523463616602153),(699,954863734370238488),(700,77380144857963515462033613),(701,72543961576791231385215000),(702,633901169101671124379312455842),(703,15436832984),(706,5192910949640580324625887889039401),(708,136905372590270),(709,123157517115417),(710,140753663434965),(711,9335097462319832473640),(712,689131016530862120),(715,6789203541231573303336),(716,132506655170767),(717,16711360659),(722,123157516968032),(723,140752925163710),(724,72846304049983734586474592),(725,140753595981983),(731,132506588029081),(732,972878135094738984),(738,1135039063399170220),(739,9298244508218461790415),(742,126454038732824),(752,77380587593335380364247197),(758,1031444175261311109),(764,126458065264724),(770,9224493561268451876998),(776,8892402623948269338766),(789,136349106503777),(790,139104932823202),(791,828757449729155124),(806,131951596798049),(811,851275997957562420),(813,1121523865060843572),(821,1013428677172764817),(844,117111142948916),(845,68725651185684),(847,9445872477611964604468),(849,229252201357332),(850,1387177410411536409),(851,1878069770868662313),(852,116558702321748),(856,7969822186296333869108),(857,6715303975492518330420),(858,1139514621251829812),(859,5132034003920087633554550612476049),(860,3514649),(861,3547417),(866,1022420481855488052),(867,87421711704116),(870,3481897),(872,3547433),(876,9187185697971225108532),(877,1135030266232471759),(879,563012082607030357),(880,1121512867729973332),(883,3547445),(884,68916741670855887184666772),(886,1139543209158131764),(891,3547457),(892,1657393389933207569),(894,8301994187311639830661),(895,139104395567156),(898,1139543207748821044),(899,3481929),(900,1026939476591665204),(902,959348643239198744),(905,139104396042430),(910,4612194980716322463769),(913,8449437545957482864692),(914,1044962122311065735),(915,4612194981816908349525),(920,3416421),(921,196271215050812),(922,3481957),(924,140754199715892),(929,689132665597231156),(932,1013430876934627473),(935,3481969),(937,7859141735599247138868),(938,684627416702812184),(940,3449209),(941,563012082607071317),(946,138551150108725),(950,120960574496820),(955,7859245309593845407878),(957,9187437916044307701812),(958,72844311508854062303027252),(962,1121523864859516980),(969,972878684850642996),(974,1085491220020134095),(977,7859209280796557885492),(1002,139104932528281),(1003,132506655170758),(1007,132506251894929),(1010,1080981019094589574),(1019,8264825944947502260245),(1025,9335137989764381401140),(1027,139104932700348),(1031,123708346982553),(1038,131953677492356),(1039,6420241645857945133108),(1042,138546787024920),(1045,123709353918612),(1046,8523409173135913902233),(1050,123157517369398),(1064,70126147164342885186486420),(1065,1117012568181407864),(1067,55617007907890002828402740),(1068,896320790122840199),(1072,77380587336599962215678004),(1075,14698610838),(1076,4612172464368527114293),(1090,77380587431177754084917405),(1094,139104395583647),(1095,2150098843603716459575852614696964),(1096,932341889620869256),(1099,5756068781163868618805),(1101,1116972980930379896),(1102,136904768167988),(1131,15101239494),(1133,139103724904623),(1134,126458870366263),(1135,1603336998385786921),(1140,8707894651364148551732),(1142,5111684741019883457810621740916789),(1144,8560320698774942154901),(1145,34156139364759487774007332),(1147,3383607),(1148,3416445),(1150,1071984270166614182),(1151,17181819091),(1152,66498963570875804693971084),(1154,1153058959668330702),(1156,118761349963929),(1157,596759038729724023150413791284),(1159,828762947891413044),(1161,169328347684889),(1163,139104932954332),(1164,3121473),(1168,139104932921560),(1170,14497259670),(1171,1121528812863168564),(1172,828762947891486870),(1177,2629941),(1180,1139523418284335252),(1181,80273342496881),(1182,116556286443604),(1183,126458938482841),(1184,1697903792789823493),(1187,855771350912123027),(1190,120960776315028),(1193,6789117975588439728263),(1196,3416373),(1197,1153053457546207382),(1199,9445872508949925167261),(1200,7674552683927042113669),(1201,1071983719404322982),(1202,131953610063975),(1203,2924885),(1205,126457663250599),(1206,105015642783906),(1208,3514709),(1210,136351656640615),(1216,1085491219952541841),(1220,229256563433492),(1226,4612194981816908390485),(1228,279256165802967060),(1230,125732897434903800833507376),(1233,7969822188495894020148),(1235,3449161),(1236,85772108308504),(1240,10920940892388331929625),(1242,1116997723230240798),(1244,544758907139085310978716827701),(1247,17181941998),(1248,132506252443793),(1249,17181941950),(1253,208923115102268),(1261,563005484933226549),(1263,100617260679327),(1264,139102919057565),(1267,1139514621251829917),(1270,10920981424784978264089),(1278,1535796198114762777),(1282,1878056575655387177),(1285,169333179719700),(1286,139103322153108),(1287,563000536660877337),(1288,8855464076159572877366),(1291,140754200363221),(1295,3514697),(1300,140754200305848),(1303,12101519014403300991001),(1306,102815008792726),(1309,1026920776303419446),(1321,12101573076292473503812),(1326,141303955292272),(1328,1153017173662515359),(1330,120410818732189),(1338,127558852821199),(1339,8117414155484079988869),(1344,186930197864468),(1347,136904768659640),(1352,137454926880927),(1354,7674638263315883761806),(1355,15385147554161062486037),(1360,101167352037523),(1363,138548935098465),(1367,123709353812127),(1372,16980582638),(1379,100066162122806),(1380,123155906297881),(1381,1121523865061089433),(1383,13134644792563942072388),(1384,4612194980716322660377),(1386,1013430876934627527),(1395,14497235079),(1400,563009332753899549),(1407,1153045214363582621),(1409,136905372770529),(1412,972878684850667653),(1417,15101239446),(1430,7969952822022145908869),(1434,855780147139362961),(1437,132506655138011),(1447,1153054008040325282),(1457,9335137999114860945570),(1463,68916815471344631917691028),(1465,1878069771674361916),(1476,140754200207544),(1480,14698463382),(1484,1117018059497611305),(1485,1531277205727518788),(1489,136349643374689),(1492,131956697145449),(1497,1117020816129425449),(1502,1116980128896811128),(1505,229254953140309),(1507,16980517102),(1514,208915598639163),(1516,9335178530961348853917),(1522,120960574849172),(1529,1153054010859167901),(1533,76473782525628771802038429),(1536,623989487689483388551901184148),(1537,139104395993295),(1542,9445818460806795624557),(1546,15973769406),(1552,8412688192243149996164),(1553,14496637063),(1554,136905372795093),(1556,13288784019),(1558,9445872507299181199522),(1561,126458064961591),(1562,1153054007302045855),(1563,136903963353236),(1565,101167352135839),(1566,139104932954300),(1570,111225787599528250737033264),(1572,1878069770869022805),(1575,1044962120431878294),(1579,1121513416076468356),(1582,131956831289399),(1583,2695489),(1587,131956831862896),(1588,126459139506276),(1589,1080995317645164735),(1590,139103322210520),(1591,1139547611097506008),(1595,139104395894989),(1610,1126030761008660642),(1618,563005484933226556),(1623,136904298659993),(1628,118761350160537),(1631,7969822186296535294085),(1634,169334790922293),(1642,972878684850651271),(1643,9335178527112722612397),(1652,136905372770488),(1653,6789108968389319204997),(1657,119311306784792),(1662,1531279404817883156),(1663,10470162529),(1665,16711852167),(1667,563012082606710825),(1668,16980385982),(1669,990910679573217413),(1670,972894631594926228),(1673,14295687321),(1674,139104932790456),(1676,1040450272051323012),(1677,140753663025311),(1678,140749233709206),(1681,139104396026076),(1682,1153054010859290769),(1683,138550679928953),(1685,136903760969752),(1686,140754267545831),(1687,13577312605488242360361),(1688,14295490713),(1689,544974042382540825),(1690,140753663287486),(1691,1040450272051249284),(1698,1153058409375604949),(1700,127008090243279),(1707,118761148588167),(1709,9150292209824074612856),(1710,1711436585126035509),(1712,139104932823228),(1715,136904768757976),(1724,118761148637319),(1729,127007687172231),(1730,136905372795105),(1732,16712007905),(1736,9445818447060484243615),(1738,139102516387993),(1740,16846094471),(1742,139104932921557),(1743,1031448024021368965),(1748,120960977617050),(1751,1013428677374484637),(1757,14698610823),(1758,10604445793),(1759,9335047910074916995096),(1760,139104932454559),(1761,25233924209),(1764,131956831363177),(1766,14497013907),(1768,65893504541391559796605070),(1771,123708347179161),(1774,131957436235919),(1777,16711950520),(1786,31435797822528365793714184),(1792,138553498501145),(1794,130307229155533),(1798,1116994424628510761),(1803,136904768757944),(1812,196269604307029),(1814,15100747923),(1826,105014904504479),(1831,139103322153093),(1844,137454457053343),(1850,6494042131301458346120),(1854,626464157218677831915835392145),(1863,69823915677937673759375507),(1874,136349911810073),(1879,9150598491985956544632),(1880,9150598490336890331256),(1883,136349912072312),(1884,105015575683230),(1885,9445818459706075824262),(1897,137452846563503),(1898,623994323909329235074583462020),(1900,139103724904655),(1910,136349106503711),(1912,136350046027873),(1916,187472437223453),(1917,138548666663009),(1919,126457864577158),(1925,860284847150874779),(1926,136349911810145),(1930,136350046027801),(1931,1116979577059778585),(1934,9335137994716411772982),(1935,126454441230433),(1937,633901773121597825559500619800),(1938,454910295165706260),(1941,1117024664285020265),(1944,139104395952290),(1947,5030582337589516297595148469174392),(1950,1153058408301519001),(1958,136903963353250),(1964,136354475524216),(1965,74959046177398833338679416),(1968,15033663640),(1975,1130507972356915350),(1976,55314702657001202174312593),(1981,126454038192152),(1985,6715317451105015078933),(1986,8486204891529061244949),(1988,136354877866039),(1990,1441220604396478512),(2010,8117526774611486638104),(2017,9224362942036186472595),(2023,72543851202621598884003984),(2024,8301958157964865118341),(2028,100065759666200),(2036,123155906789472),(2042,41875083675052245073436103541651505288),(2049,454910295165706265),(2056,136904298897592),(2067,11806479219254102499369),(2068,136903493451924),(2079,1135030266232430748),(2089,25233924137),(2091,115462009970847),(2097,131951194325124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751075 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c2f281090021 0x42631180a30072 0xf3410d805f01b5 0x25044c480d1152e) (w 0x1f5c01183b1068e 0x1b9c3ab88b51102 0x8e3af8a1f0ec2 0x8c45886a70041)) (q (w 0x28c31487570072 0x42404280170022 0x34320831c8047 0x166401e890b0b62) (w 0x8c2b0405f8ba2 0x8e00885710212 0x21643d8f1d10dd 0x28e69189c10f2d))) (q (q (w 0x141c26584c70661 0x189c2c280a30956 0x4414f86870526 0x8c00b82f70072) (w 0x6640b140a38016 0x2c05188c902ae 0x5c01180850d0e 0x21400786290eae)) (q (w 0x2322042c023002e 0x174408b82d10aea 0x8c00b800b010a 0x143c05d8018810b) (w 0x1d5a00cc7570e62 0x2ecc60640a3940a 0x1e5c223850f0926 0x6405186ed11a6)))) (q (q (q (w 0x2c31387570e62 0xa7c00b86870526 0x8c04280390022 0x159c01040198c52) (w 0x174459d82d110f6 0x5c01186870032 0x188c06e80850022 0x114043807c8033)) (q (w 0x111c69283370112 0x18843c787d30fbe 0x1a1c14986270b0a 0x23e401c829f002e) (w 0x4401186290eae 0x150c17b801908ea 0x11601180170016 0x135c25582470019))) (q (q (w 0x111c2548d251302 0x191c34387830fbe 0x23e4022800f00fb 0xa4c00b86290eae) (w 0x4401c829f0032 0x66c3d7400f8046 0x14420980310fe2 0x1a1c2e888ff0cf2)) (q (w 0x1a9c010807c808b 0x18a43ab88f9008a 0xa4c008829f0032 0x8c08b85750072) (w 0x15c400780170016 0x17e4007c6230022 0x2cc039813c8033 0x1114155809502aa))))) (q (q (q (q (w 0x6547b881910126 0x8e08e8291146a 0x8a01cc11d0521 0x6c43f687ab0702) (w 0x2c0d987890346 0x3c45080170d52 0x188c007886b0042 0x155413f8668808b)) (q (w 0x2d8c61683c3001a 0x17443438c030e26 0x10430640519676 0x111c2e88b4f0562) (w 0x23e4343819f0f12 0x104c3f686290eae 0x21ac00c8051115e 0x3c0058017008a))) (q (q (w 0x188c007886b0042 0x32007c0110ae2 0x17443438b3b0af2 0x197c28b80ac8023) (w 0x66245876d01f6 0x107c72282ad1529 0x241433b86730136 0x1d48314041849e)) (q (w 0x344c2e6404580de 0x3140ca4051801e 0x1324006406fa0ae 0x31dc27b8f3100fb) (w 0x25ac0298484810b 0x9446cf886e810f 0x1e945b98e2d0eee 0x121c2278ae710ee)))) (q (q (q (w 0x3c1a386230016 0x235c21182d11a4e 0xba40b64093801e 0x113c31487570126) (w 0x113c2b28dc9001e 0x165a049c00f090e 0x25640e82bb0612 0x2b9c049870d0a86)) (q (w 0x113c0478b13090e 0x3240124093801e 0x2abc24381370137 0x235c20e80930a86) (w 0x3c243844f0aca 0x21641e0408f811e 0x64c1804093818a 0x43468540a38016))) (q (q (w 0x113c24581ab1a92 0x2ce48987c6815b 0x2b1a05dc1b11fb1 0x34c42b080c98c46) (w 0x2ee2b080bb001e 0x21ec508886910dd 0x130c239839b0c46 0x58407c83bb0666)) (q (w 0x3524573830b0356 0x2ec047844f090e 0x2c16240db801e 0x346437e80b281bb) (w 0x6bc0cd87830fce 0x1b9c005800f090e 0x21dc3d28dc30ec2 0x188c06d80bb011e)))))) (q (q (q (q (q (w 0xccc747813c8167 0x2cc5d483a10776 0x2ec2438ae71a92 0x2c007808f089e) (w 0xe6c0768be48167 0xec41df8a53041e 0x36e227881d090a 0x287c06d84151b79)) (q (w 0x1d7c0d98775021a 0x23c3db86290f76 0x36e00780b31a26 0xc1c1df82c3041d) (w 0x3b6103881d090a 0x344c3d680db1ec1 0x1e6a06dc00f0166 0x191c34881a30b56))) (q (q (w 0x2072084c7ad0c4e 0xbd4156804503ae 0x32541aa84850eea 0x176c1dc81b306fa) (w 0x4243dd80db0c76 0x23c103844f0f5a 0x2c00780b31a26 0x3f0a08ec1b101b7)) (q (w 0xefc5fd820f0b82 0x3b4242837f12da 0x43431d844f103a 0x299402541578016) (w 0x3fc5f283a30666 0x47448987cf02ae 0x1b9c06d808f021a 0x2cc68986290ec2)))) (q (q (q (w 0x3fe06d8e01001e 0x1a442d5811d1591 0x36c05986270c8e 0xee482b804a81b7) (w 0x23c22780db01fe 0x36e059800f1a26 0x3c07fc2371a15 0x113c06987dc821b)) (q (w 0x374589881d090e 0x2dcc3f8411d801e 0x1f620abc3470336 0x244c08e815701a6) (w 0x18a43b087570dce 0x2c4c40e810d0776 0x36c2438d49155e 0x113c04780b31a26))) (q (q (w 0xb0c29e40d3801e 0x1c942a2820f0ce2 0xeec285881d01da 0x81c069854d1752) (w 0x3c047844f0166 0x3f40ed87528167 0x34c424583150356 0x189c7ec80ad0d22)) (q (w 0x2b600780b3011e 0x2b2069c1370095 0xab405440ad8b16 0x83c081809481b7) (w 0xc240998aa1121e 0x35241f34095840e 0x113c2438ae711ae 0x2cc04a80ad0016))))) (q (q (q (q (w 0x382047c00f011e 0x344c02540958116 0x1ba056c0bb001e 0x4c41c0800f089e) (w 0x22f2037c0bb015a 0x6c42d440ad899a 0x30544ef80ad0376 0x1094103854511fa)) (q (w 0x23c042806f0ba2 0x2c05d800f1a26 0xee005803a80df 0x1bc056c6870b19) (w 0x322037c00f011e 0x12a047c00f1a62 0x10d469785c91522 0x1d743a787bb0c76))) (q (q (w 0x1bc0078d130c52 0x28e09880a28167 0x15c405d81b10165 0x344c32640b380de) (w 0x2ce05d80b3001e 0x7c404e89290095 0xc8c36882a11362 0x22e43d686290ec2)) (q (w 0x1bc31385710166 0x2ce00780bb1a26 0x344c05981b10211 0x392064c00f0176) (w 0x2cc05d8627013a 0x15b431487610dee 0x276064806f1172 0x23e0d8808f1fb1)))) (q (q (q (w 0x2140078d131df5 0x2c007808f013a 0x344c0d885cc813b 0x12a059c00f011e) (w 0xc8c04e81bb032e 0x23c689806f0c4e 0x65a047c0b3001e 0x6c4047409d8702)) (q (w 0x740cb8214811f 0x30ec494861700ae 0x12c1c0813120ae 0x188c4368d130646) (w 0x23c037844f0c4e 0x2ea00ec00b001e 0xc2a00ec01d0042 0x2b9c43d87a5010a))) (q (q (w 0x188c0058487089e 0x21da02bc00f003a 0x35240068b3b1a0e 0x3e4252854310de) (w 0x1e94716813d02c2 0x74243844f15ce 0x188c0378057001e 0x4ec065882a80af)) (q (w 0xe6c82987610d76 0x1bc02b8d3300d2 0x235c1d88b130216 0x150a02bc00f003a) (w 0x130c686800d1a92 0x235c57387a308da 0x7402b844f090e 0x3fa02bc00b001e))))))) (q (q (q (q (q (q (w 0x344c17481651a92 0x2b9c589812b041e 0x142042c487089e 0x15c00e80850a56) (w 0x10ac04d4051801e 0x414c3af8a1f0946 0xec4243806f00a2 0x15c5578d1311ae)) (q (w 0x21b200ec01d001e 0x2a842c84051958e 0x15e2128207094e 0x1be0ba80d70161) (w 0x5d4037843f0019 0x14a2042c2b300df 0x16f4190408f83be 0x18b43dc409b8016))) (q (q (w 0x172058c00b024a 0x2c31d8305040e 0x41410282f880bb 0x4942c8814f01e2) (w 0x1ee2059c4910b36 0x3bc205dc311061e 0xd7c6b0805d0702 0x2c05d80b10582)) (q (w 0x60a02ec4ab0362 0x18b443c40b193ce 0x17600584ab00ba 0x21ec0e280a30ff9) (w 0x6c405987ba8193 0x174472887b0622 0x2ce174805d896e 0x18b206bc11f02a1)))) (q (q (q (w 0x39625580e18016 0x148404c8d5b1cf9 0x3b6005829307ee 0x148411082ad1e15) (w 0x29dc0c0847705b6 0x3f6005826f0676 0x3fe13780ed1332 0x20c0448e45013d)) (q (w 0x269c00241098016 0x3fc1c580df0de6 0x9bc08480ed01fa 0x6cc3fd8795023e) (w 0x407287b90956 0x60d181b10166 0x39a451a80b1015d 0xdcc3fd811f0442))) (q (q (w 0x1ee431d800106d6 0x12ac02e81b101ca 0xc62e40018016 0x443b88e1000b) (w 0x1e406b40018166 0x178448b40b18636 0x2ce005868909ee 0x257c4f384c51f11)) (q (w 0x14ec4638853073a 0x21e4691867f09ee 0x2c25580010166 0x15e00580568167) (w 0x2c000815d0165 0xe442ea88d08003 0x16d44af855313ce 0x13dc29d88c710a6))))) (q (q (q (q (w 0x2c2a68d230cfe 0xcca059c4ab0002 0xfcc12b8a75077a 0x35e005850b0b1e) (w 0x1e543dc807907fd 0x6c41dc8283051e 0x80c2a385450366 0x3cac2ab850b01ae)) (q (w 0x42a684f30956 0x12ac07080b311c2 0x22b46ca8ba28003 0x2c43f640018002) (w 0x68c3c487ab1a56 0x2058c1b30362 0x2c7a6400181ca 0x3940008f0c8167))) (q (q (w 0x35e44b89248003 0x1f6c3dc80f51f69 0x3b60d888ad089e 0x447284b70976) (w 0x106429140fd8956 0x43625580b281ff 0x15dc08ec6250941 0xc441c080a28257)) (q (w 0x12dc05840a38006 0x18ca058c0fd021a 0x189402e413387c6 0x22bc00188d309de) (w 0x407e810d0162 0x474188852680bb 0x297450b800311a6 0x17405883df0bca)))) (q (q (q (w 0x3dba000c00101fa 0x19dc75d8615010e 0xc1c081310b12 0x4ac49e405d8d06) (w 0x12ec07681b10166 0x21e2558647096e 0x3c32058cd23118d 0x21c45688e51b2a)) (q (w 0x83a076c1b10f72 0x55407ec95319d6 0x22c35b817d0432 0x436005811f0b76) (w 0x6541dc85df04d5 0x39f404c810d10a6 0x2c28589e1023e 0x1e5403588c71de2))) (q (q (w 0x239425580cb0366 0x1f6c0d887b9010e 0x26600080ed0972 0x28d44f38cd704ad) (w 0x436005863b071e 0x231c0d187fb023e 0x13cc25580991e4a 0x1ee404388e50002)) (q (w 0x3b425c87db0362 0x1ac058409991a2 0x21c00084ab11ca 0x26407681b10f72) (w 0x2c61c182208133 0x1e540d187fb1cfa 0x239425580cb0366 0x1f6c0d887b9010e)))))) (q (q (q (q (q (w 0x3b404c852b0972 0x279c66b411d8016 0x18ec11080b11c8a 0x68c46387fb0016) (w 0x2394255811d1e4a 0x1f6c0d887b9010e 0x429580ed0972 0x5744ba40018132)) (q (w 0x12e43ed808711ca 0x2c04c800101da 0x124418983e08003 0x21c07288d28133) (w 0x3bea058c0010006 0x3844578c3701ea 0x12ac0708aa70956 0x262076c001010e))) (q (q (w 0x3842774099824a 0x6c404c87ba823b 0x12ac070862510f6 0xa2c30e8cb88257) (w 0x4ac08e41318922 0x21c25580ed08b6 0x35a000c0b10002 0x113c2448c371a16)) (q (w 0x2c6312886a810f 0x114400684410865 0x228406bc48d07a6 0x4a417840ed8166) (w 0x134415b411d8912 0x1a140bf84ff022a 0x2cc450848d0257 0x425580ed0006)))) (q (q (q (w 0x50402e804a81db 0x400c4588ce9027b 0x42c61441578f5a 0x16c03a813b020a) (w 0x22cc21b84dd0036 0x1b9435c87ad0006 0x148410b87f71416 0xabc1ef80030112)) (q (w 0x1d40d7878a80eb 0x1eb461a8d1b00ba 0x55c025800b0d06 0xbf203ac2f11172) (w 0x22cc4368a0b03f2 0x22615087ad0006 0x12c2f280030379 0x22617887f70112))) (q (q (w 0x28d412b8e451669 0x10c4436413b8016 0x22402585e50146 0x407680e500ea) (w 0x1d404c85a480eb 0x1d600080031166 0x22621e84430019 0x35c24680030255)) (q (w 0x1d6255807501af 0x21e04380d71141 0x1f3c25f80e105e1 0x21c072c0d70956) (w 0x21e03a80010956 0x35c4508d311fd1 0x12ac03a808701ca 0x1f9423640758002))))) (q (q (q (q (w 0x11040b78d2c810f 0x1e7421986870aca 0x113c2558ae7010e 0x1d445d88ad090e) (w 0xd5402240878002 0xc84156823f086e 0x2fcc00640e58016 0x25d2076c2550d0e)) (q (w 0xfaa095c8d1037a 0x97404841578016 0x1a42b780970732 0x12bc295889911b2) (w 0x1b8c3a787070d9a 0xdc41b686e70ee2 0x1a944ac86f1204e 0x21e4470815711ca))) (q (q (w 0xa5c076812b013a 0xc8c3dc80870956 0x1a603a80011176 0x1a0476c88db06f5) (w 0x2c14b84d91a12 0x3ac407289748123 0x3b43dc81af0f2a 0x103204bc8d1052e)) (q (w 0x345de85ed1396 0x16fc5408528813b 0x1dc404e813b03b2 0x1a9437286e712e2) (w 0x3ac453a800d0116 0x6bc3ca84190a16 0x231c1a380d9012e 0x24447288e115a2)))) (q (q (q (w 0x1a43dc829701da 0x1d445d80870956 0x1a603a82dd0002 0x3e32043c12f1971) (w 0x2f644728a0b1266 0x63c1b580cb02e2 0x31404981671b32 0xa9404381451dfe)) (q (w 0x1e542208e0511c2 0x2b544338eb1001a 0x123c407811f0a02 0x1e404a40878016) (w 0x22ec1f280688117 0x24603a84ab0002 0x24e09b80bb0719 0x6ac6ad8219197d))) (q (q (w 0x11542bf8dbb0062 0x3bb424785011d62 0x1a404880870ff6 0x12ac00080751176) (w 0x49458480928063 0x36a049c1370176 0x20c3b28363014a 0x36ec0af81ab14ee)) (q (w 0x3ac422a8da90afe 0x123c63685010e92 0x3bb404ace2d0b22 0x21c3fd80910062) (w 0x1d445d84ab00d2 0x1d475b80318002 0x246005824c80d3 0x22b404bcd31020d)))))))) (q (q (q (q (q (q (q (w 0x1a404888e5097e 0x1d445d80310fb6 0x24f2000c4ab0002 0x3bfc05540318162) (w 0xa9c73a4069818a 0x24603b811880eb 0x1ee404ec1b11175 0x18740408306814b)) (q (w 0x214a040c0c520ae 0x2c12b40ab90ce 0x36e00589e68163 0x25b2072c00b0cad) (w 0x2c35a40ed8016 0x4be0058a608257 0x1c1209dc00b072d 0x2c69b41598016))) (q (q (w 0x576005877c82b7 0x200a0afc00b1059 0x2c40f41618016 0x596005885682c7) (w 0x22120b5c00b067d 0x2c73e416d8016 0x5d60058c5682e3 0x9fa0bec00b1c89)) (q (w 0x2c68c41818016 0x64e00584048307 0x30d20cbc00b05ed 0x2c0a241af8016) (w 0x6ee00586b6828b 0x27a0e0c00b1b21 0x2c11c409f8016 0x560058014838b)))) (q (q (q (w 0xf6a0e6c00b0929 0x2c2be41cf8016 0x45e005811683a3 0x3aa0e9c00b0729) (w 0x2c03040eb8016 0x4fe005813e80c3 0x292005c00b0045 0x22b2011ceb702ae)) (q (w 0x44dc41d7941e 0x134c243844f068e 0x8c47281d7014a 0x8e3dc80011d6e) (w 0x1e52040c0810329 0xc3c09283ef0352 0x3e2443c8023091e 0x23a052c7db00fe))) (q (q (w 0xe742cf88c70832 0x22b41a88af10736 0x10040d588e5012e 0x294011848f0002) (w 0x41a047c7db00fe 0x21e410c8f8902be 0x1f6c03f808f0046 0x219c6e88080812f)) (q (w 0x3142478dcd024a 0x23c3ed81071bae 0x206011809700fe 0x18740ce81991369) (w 0x204200847f0c2a 0x123c3ed8097024a 0xeca040c02300fe 0x11d4472408f885a))))) (q (q (q (q (w 0x123c0c58080812f 0x15a083c02300fe 0xec0524057861e 0x1fa052c08100fe) (w 0x57e01181251626 0x57c4568107012d 0x25e3ed8f8910f2 0x19c14f8df5118d)) (q (w 0x45c3ca854d0aea 0x1fc05280970fbe 0x2043ed8023068a 0x1214062818e8103) (w 0x25e08f845702aa 0x204110838112e9 0x3bc4052c02311a2 0x115c0c940c59176))) (q (q (w 0x1a6c065810788fe 0x22340b68852822f 0x57e27b867f13c2 0x4245c8852100d1) (w 0x18ac51a81cf010a 0x20408f80970b22 0x226a0b6cef10046 0x46a0c9c95319d6)) (q (w 0x1e540c982190702 0x239434d81b30196 0x47c51a809702be 0x5b401180810002) (w 0x32c34d40979de2 0x57c2c888e50296 0x408f8a35038e 0x3bc208dc0810046)))) (q (q (q (w 0x25c062415f9a62 0x24c4ba40979176 0x2040118097091e 0x32c35140c591a2) (w 0x409c0b486f110a2 0x1541b5837901da 0x120c30a861d0c32 0x21e4092834708fe)) (q (w 0x341c46380a50c4a 0x24fc71684d911ca 0x123c46888e1084e 0x3140118081012e) (w 0x15601180970b6e 0x313c20c875b118d 0x4a04bc209077e 0x36c0588111014e))) (q (q (w 0x2e441c78a350142 0x16477880a1877e 0x50c6ad83bf0412 0x108408840599176) (w 0x5c411f82ad0152 0x1e451a80b10212 0x8c1c781b30f2a 0x3bc445d80550102)) (q (w 0x8c02a808100b2 0xfec1f440599176 0x8fc448844911da 0x1e46ad82ad0212) (w 0xe3c09781b30f2a 0x239404b86910102 0x8c24588ad00b2 0x3bc402a88bb11c2)))))) (q (q (q (q (q (w 0x1dc0a540599176 0x164778818301e2 0x22ec02a80810046 0x25e08f8ef080b3) (w 0x16645d802300b2 0xf242b9803709cd 0x1bac38182ed078e 0xe6c1d4831f0a1e)) (q (w 0xd3429483b103e2 0x2e4413882690856 0x2147fa823f118e 0xa441b589db00f2) (w 0x6cc3ca808b0212 0x2c4472869b0196 0x28d414d8bc7039e 0x20444c80010ba2))) (q (q (w 0x22ec21285e50a56 0x15402c805710f2 0x3bc4011848b115a 0x46c77840379176) (w 0x25c02c88bb006e 0x63a01bc8bb0046 0x124050814902e6 0x176c1dc854b0426)) (q (w 0x864086838f0222 0x7d4463850b05d2 0x8c08f808100aa 0x13841c080388093) (w 0x12443c809b0376 0x231c0d987950102 0x8c08f88bb03ea 0xf3c62f90268073)))) (q (q (q (w 0x8440c883b106d6 0x64c02d845702aa 0x10d417482190292 0x8c08f80810ade) (w 0x12409688788093 0xe4472869b0196 0x22ec47081b30f2a 0xe645d8ef10002)) (q (w 0x2da024cb0902b5 0x24240c1861d008e 0x47c0248219023e 0xe402a80810046) (w 0xe601b88bb1de2 0xe402a80b9118d 0x12601180811b2a 0x22ec01b806b0045))) (q (q (w 0x3654456804900af 0x251a024c0810046 0xba410c8193007a 0x8c08f808100aa) (w 0x21e41c0800a807b 0x231c0658795007a 0x22b402b869b0366 0x402488e51a62)) (q (w 0xdc45d80810046 0x3aba005cf590072 0x3d44a640378772 0x20424788ad09a6) (w 0x15201cc0230016 0x3f3a01ec00b0802 0x6ac7578fd1012a 0x231c285841914ea))))) (q (q (q (q (w 0x1542478093028a 0x1b7c00580230102 0x2384000803d11ca 0xdc40740498072) (w 0x1540408023010e 0x193c48c9026806f 0xbb45ea888e80af 0x42c47b88f904c2)) (q (w 0x409c0a686ef0de2 0x16617483730432 0x21e4092853f0155 0x1fec0d58fd100b2) (w 0x32c06f80d1006e 0x12401e88e50d36 0x236444c80010072 0x204005848f00aa))) (q (q (w 0x258a01bc8e10046 0x176c1dc867b050a 0x15201cc48f0a7e 0xf600580370076) (w 0x18444b182870425 0x14fc2e983b91aae 0xdc01e83e51d5e 0x204011800b091e)) (q (w 0x283c45e400b80aa 0xde0be809e8047 0x3d846de804100c5 0xf6001863b0cfa) (w 0x3a2020c0bb0059 0x36f405180498c4a 0x1ec4695803d0f76 0x2c24680030362)))) (q (q (q (w 0x22cc24c813280ab 0x119202cc67d0006 0x167c61e833b073a 0x119c38f87350926) (w 0x22cc02c88b1073a 0x122445087f70006 0x259c5674059891a 0x8a02dc39d08ce)) (q (w 0x1543d688a100b2 0x2c24684890002 0x36f46e08f2280ab 0x19f479287af1ec2) (w 0x107c1338a9480b3 0xe4c0be8c6b1bba 0xd5c6de89c3137e 0x34ac0d9877500b2))) (q (q (w 0x1234244867d0362 0x6f402440598006 0x1ec469587bb1b7a 0xc24680590362) (w 0xe4c2de812e8093 0x19f47b0804b1b82 0x400c45880230097 0x15402487ad1142)) (q (w 0x2c0008489091a 0x1261f186308047 0x156279803d0015 0x340c0e684a50ea9) (w 0x13cc7b08dbd038e 0x18e0018f7a80b3 0x1ec401180410a9d 0x1060d8800b0006))))))) (q (q (q (q (q (q (w 0x11bc035c6e71989 0x6dc6ae839b0ee2 0x15ec2d087ab089e 0x1543dd80410f5e) (w 0x40d887b10f6e 0x106011800b0006 0x15fc02ac67d02f1 0x6f46de40798006)) (q (w 0x1040d880630f4a 0x21b2020c00b0006 0x1fdc67e408191ba 0xd9404040859142) (w 0x2c0018d150622 0x14ca043c0410046 0x3d82045c5650d0a 0x2c17880938252))) (q (q (w 0x113c001808b012b 0x2c0118041010e 0xb6188802c8117 0x228204bca0f1149) (w 0xf8c6b3809b941e 0x22c43fb805a8143 0x21aa02dc8b31142 0x25c312886f15a2)) (q (w 0x16c34285a70446 0x6da02dc0030142 0x1a1402487af073a 0x16c3d887ad0f56) (w 0x27f423340498006 0x28406c88c5073a 0x22c02487b71156 0x2c000808705e2)))) (q (q (q (w 0x114a024c0410046 0x12e00189210096 0x1040118049012a 0x12c178809b0016) (w 0x8c00580010f5a 0x502020c0490082 0x1a142d38a290446 0x8c02480410006)) (q (w 0x12440a840238016 0x1260018f1e8083 0x3e449d404b8c4a 0x1041cd812308de) (w 0x124443d886f036e 0x113c2c8831b08f6 0x113c2488cb88083 0x124025804080b7))) (q (q (w 0xc6c2488d150b36 0x16c633805b1a62 0x1d6c45f40418006 0x21ba024c8d3114a) (w 0x1b84435404b8b72 0x1d6c0d180c8810f 0x124312804b010e 0x166c2c8847b0006)) (q (w 0x12618d84911a2a 0x12400285b910ed 0x12442cd85910082 0x1dc403590288083) (w 0x1c9c6ae839b1142 0x22c417885a1036e 0x345402088b31172 0x11ec24880030002))))) (q (q (q (q (w 0x32bc011800b0636 0x106011800b0636 0x19f42728361100d 0x37744b0804c8093) (w 0x4546ab8ab920c6 0x38402a80490222 0x18ec33e848108d6 0xc248857f0b36)) (q (w 0x47c083404985d2 0x1f4c3f980cb0f1e 0x6b40d1869b0366 0x12431288b311a6) (w 0x142024c0030922 0x18ec33e83130902 0x1f1a025c4910faa 0x6f40bd8783022e))) (q (q (w 0x1f72028c185023e 0x1fc202ac87b0132 0x341c0d187e70262 0x6cc0d6805100aa) (w 0xc24880490096 0x341c09888b080a3 0x12c02888bd10da 0xd1c02b40498092)) (q (w 0x169c1b5836504f6 0x124400180490d0a 0x4c42298aca8093 0x233c4b284910006) (w 0x8c00180010092 0x22c2011c0410016 0x9dc0dc404183fa 0x126244844f1842)))) (q (q (q (w 0x2e2469a82f50371 0xf7c0a085650d06 0x113c2448c251712 0x33a2025c6830006) (w 0xc58188b30932 0x1466748b03027a 0x146c00a83110101 0x27f404240158006)) (q (w 0xbc46c288a11162 0x14402583df002a 0x135c2048274802b 0x17ec003801303de) (w 0x23fc30285f70bae 0xbd423f84830c2a 0x18d40c58141032e 0x114406b8d850b4e))) (q (q (w 0x14400a8041091a 0xc000804b0362 0x4e00580230d06 0xc3d8802d19d1) (w 0x1e6477c8cfc802b 0x13dc0708dbf06ae 0x276c3dd402d8f56 0x1eac00a87af005a)) (q (w 0x1746de40158096 0xb600a8ce90282 0xb43d78e2911bd 0x5602587ab002a) (w 0x4c00a83d10f59 0x4e011800b0002 0x16c78f8625158d 0x3c7a00ac0031a62)))))) (q (q (q (q (q (w 0x32c7c28107023e 0x22fc0f98f250f1e 0x5dc00a8003114a 0x1894016c491065e) (w 0x240427b86da8083 0x4141f68083001a 0x2e6c08f812307ae 0x25c40da8107011e)) (q (w 0x2f0c39b80430e06 0x72c0658f830f06 0x7cc51d855d11be 0x4dc071886f1e4a) (w 0x13cc001857f0b36 0xb4248832f02ee 0x54020808705de 0xb62488f3c802b))) (q (q (w 0x10600185b71165 0x10431285b710d9 0xc341802d002a 0x400580230026) (w 0x2e28580fe8003 0x4e03680730275 0x1eaa00ac0731eb5 0x740004023810e)) (q (w 0xb626d807c8003 0x4421d81d11a59 0x1b410740118d0e 0x1ce418c80188083) (w 0x46423f40198002 0xe9c00e80190087 0x40d0848b089e 0x23941788efb0033)))) (q (q (q (w 0x40c252404b803a 0x3bc573889a80a3 0x22ec5068e4f090e 0x15e637807880ab) (w 0x7400c87b919e6 0x7402a81b10096 0x66000804b089e 0x12c00c848900ad)) (q (w 0x12e36285228033 0x33cc22783a70085 0x10e24f86230002 0x272028c00100a1) (w 0x4311804306ce 0x10a02ac6230fb6 0x3c5a02bc055034e 0x1540218b13177a))) (q (q (w 0x15c45d848700a2 0x8443c40438c46 0x10e000801d0086 0x1562cd8d03041d) (w 0x14402a80590f59 0x71c01240558086 0xd9c681820f0b36 0x116c695805100aa)) (q (w 0x5da02ac0010086 0x24a02bc0430912 0x122409b86270362 0x3ae4196846880b3) (w 0x1a141d28631017e 0x108c00183670912 0x71c00080b50896 0x1646818175041e))))) (q (q (q (q (w 0x191c244805100ae 0x8402a80430032 0x3f643dc40198002 0x14600083150087) (w 0x1c412082b319fd 0x40e2841103ba 0x83c03b84b280ab 0xafc114805500af)) (q (w 0x420881dd0032 0x2c202ac0510086 0x1a7c100812b037e 0x40388241047a) (w 0x8f4101812a80b7 0x83c02b8077095a 0x16e00082bf00b6 0x6400b81d51f11))) (q (q (w 0x69402d405d8002 0x142c20c800b11e2 0x5c43c805d0a6a 0x15402881dd0032) (w 0x3e22005c0430002 0x3c09f887900be 0x400584f30032 0xcc1a08f368017)) (q (w 0x84410781470846 0x187429886731212 0xd640b286170c36 0x256c68e81e301ce) (w 0x3cc00c811f0d8e 0x6b43ed8ef10002 0xce3dc84f30d22 0x844067801500d1)))) (q (q (q (w 0x6cc046861d0f2a 0x2bc0f3817d05ca 0x14c449c820f001a 0x3cc1ae89e10d8e) (w 0x1fec7868001023e 0x743dc80330346 0x9b4025400b8016 0x40ee824104ca)) (q (w 0x2e0d8800a8067 0x5f40b18ed30019 0x10e000863b13c2 0x400585811139) (w 0x12e0058003017a 0x3cc66a86b1041d 0x12c63340518002 0xb9a025c00b0006))) (q (q (w 0x6c402540558392 0x1600288768097 0x156000801900a9 0x13cc08986d90099) (w 0xf8c02a405b8002 0x15600081dd0272 0x594058818d0225 0x60413e804f00a6)) (q (w 0x1c41208033047a 0xf8c02a82bf00ae 0x2c18c800303ba 0x308c03d40338002) (w 0x24240a88b090026 0x12442cd805b023e 0x2c01980010632 0x366415b40138096))))))))) (q (q (q (q (q (q (q (w 0x4c7bd40339af2 0x1e92005c00b0006 0x2e0d8800b0026 0xd62009c00f1159) (w 0x40f0404b8002 0x14e00082de809f 0xb9202ac0010c5d 0x417340578002)) (q (w 0x176000810080b7 0xb5202fc00101ed 0x416b406b8002 0x1c600081e280db) (w 0xb62039c00103cd 0x41ae40778002 0x1ee00086b280f3 0x196a03ec00101c9))) (q (q (w 0x434c40838002 0x21e00086c6810b 0x562045c0010dfd 0x4384408d8002) (w 0x24e0008722811f 0x1dea04ac0010e71 0x40ae40978002 0x26e00087848133)) (q (w 0x147a04ec0010f25 0x40b040a18002 0x29600081628147 0x5aa053c00110c1) (w 0x41b340a98002 0x2be000889c8157 0x2092058c00111d1 0x43a140b78002)))) (q (q (q (w 0x7e000801e8173 0x3ea05dc00101e5 0x414640bf8002 0xd60008034818b) (w 0x772064c0010271 0x418a40cb8002 0x366000853081a3 0x249a010c0010041)) (q (w 0x411840db8002 0x38600084ac81bf 0x74a071c0011345 0x410640e58002) (w 0x3a600081d481cf 0x18206ac00101a9 0x11c02040018002 0x22ea020c0bb0296))) (q (q (w 0x644598003001e 0x42023c6250016 0x189458188d10aea 0x6aa008c01d008e) (w 0x3a2030c48f14ee 0x2382074c01901a2 0x444678003001e 0x360a008c0190c4a)) (q (w 0x16c02980c50c3a 0x3c581887880a7 0x64008887710da 0xbc447240118016) (w 0x31600e88ba80b7 0x2ec07180910299 0x462048c0d1091e 0x1a0407580a700be))))) (q (q (q (q (w 0x3a47c440a7891e 0x17943dc80d1014e 0x2c06280cb0022 0x1d405240a7803a) (w 0x1140448109047e 0x2940c3802e80eb 0x22403a823f177a 0xbe14b8087008a)) (q (w 0x3ae409a825b0035 0xa5c22a864104ce 0x17140048007004e 0x29d42018ed50666) (w 0x142c20c85230a4a 0x32c00885e51f12 0x55c00c80a7026e 0x3a94005801d018a))) (q (q (w 0x10c4004c01d014e 0xf8c0648e170016 0x17c01440098012 0x9e2958f888037) (w 0x1134028806b00c1 0x90c22a85010c3e 0x38b40b78039058e 0x11624781ab000e)) (q (w 0x11405883fd1b5d 0x11624781ab0a16 0x13b402b832b018d 0x242408f80290c3a) (w 0x1143ed81990ff6 0x6ac003805f00e6 0x123c00e802711a2 0x2c06280110bca)))) (q (q (q (w 0x3c3dc40078012 0xda003c019000e 0x3c52013c07100e6 0x3e22014c007003a) (w 0x185c0494037803a 0x12c1c18e69013e 0x9c029404580fa 0x39a40524027808a)) (q (w 0x2ef404980550c2e 0x2401b8e0d004e 0x179400e8007026e 0x1c75280290022) (w 0x7c0314007803a 0x83a004c007008e 0x5f406684eb03ca 0x9e0548033038e))) (q (q (w 0x1a1424685330485 0x92014c0d70bca 0x11c0048029026e 0xa40138011000e) (w 0x1a1424680030032 0x35c00885e502fe 0x1c0238d890186 0x5c00f8878800f)) (q (w 0x442f280190f4a 0x66c005800710da 0x79407384ea8013 0x14cc27440178032) (w 0xcc0be820f002e 0x1a1406b81c70b4e 0x2a443c848d08a2 0x14ac00487e7003a)))))) (q (q (q (q (q (w 0x1c43680110bca 0x7443c40098016 0x1c00488710006 0x113c37440078042) (w 0x344003848b017e 0x47c04380fc8013 0x68c0d987fb0f2a 0xd2c652400b8176)) (q (w 0x2cc81f80b48023 0x660d88f7a802f 0x7e0a88b090241 0x123c068811f013a) (w 0x9e08c815a804b 0x1ee2014c00718d1 0x150a019c0c901a2 0xb405140378a56))) (q (q (w 0xb633f808b0382 0xde010803712e9 0x3c343dc80330015 0x94093400b803a) (w 0x1ee400580c50122 0x6c4062400b803a 0xdc468803b004b 0x92019c00b003a)) (q (w 0x2a01dc00b0156 0xbc16e40458362 0x55c47280650f2a 0xec49e8045018a) (w 0x2c09b8037118e 0x1c00e803311c2 0x7400581371d6e 0x24619807a8017)))) (q (q (q (w 0x3240018d2b029e 0x2e40a940098016 0x3240048d2b0246 0x166c00f40098016) (w 0x7e00580c90922 0x622002c0050015 0x1d6c2d088b30e66 0x38419d80050052)) (q (w 0x166c09180b7041e 0x149c00180af0faa 0x7c00580c9195e 0x37c05740058012) (w 0x1600580c9000a 0x3243138cf31a29 0x3945b740098016 0x12428e8c211802))) (q (q (w 0x34ac2278a870afe 0x2400387ab0006 0x2c06480050f56 0x2402e89a88013) (w 0x404400287ab0f5a 0x1400580c90f56 0x378c01e87ac8013 0x2c0648527016e)) (q (w 0x26546f187ac803f 0x1ebc3db8009003e 0xc29380050f62 0x6c4003800b0192) (w 0xc6f188dc800b 0x2600580050192 0x140048de310d9 0x16010800b0192))))) (q (q (q (q (w 0x282004c09900dd 0x125c06d400b8cfe 0x11f46a48068803f 0x1464596802b0246) (w 0x21404780411842 0x13402e8cf3089e 0x1243dc4029800e 0xa6003805d0052)) (q (w 0x7e014801f00fd 0xa63d280630f71 0x34c4014401f803e 0x7e010801d003e) (w 0x2c0d8811d1175 0x2e00f801d026e 0x22ea014c0d3003d 0xa401681b1002e))) (q (q (w 0x2e00f801d0016 0x8a00bc00f07b1 0x4c45080170362 0x114a005c00b002f) (w 0x33cc47080830006 0x1400387b7003a 0x2c45c88ab0362 0x2b400780308017)) (q (w 0x351200fc0210016 0x1c001868508a6 0x744704023800a 0x2c00f88ab0046) (w 0x156400188be8017 0x1c0028b990ac6 0x1c00e88c6803f 0x365469881128047)))) (q (q (q (w 0x31405b801d0f72 0xc2298d9c8053 0x2c2f280b70052 0x22f2014c005000e) (w 0xc22981b11b3a 0x2c2f28029004a 0x1ee2014c007000a 0x1d343ac8dc302be)) (q (w 0xa8400f8023188a 0xa400280c5086a 0x25c4d4401f8016 0x168421a88f30386) (w 0x1ebc3d687b1017a 0x7c00184530136 0x1400580290bca 0x164012801f800e))) (q (q (w 0x5e00b8029003e 0x1ee40558d31024d 0x7e00b8013003a 0x7c00e80ab1d49) (w 0x5a009c013002e 0x4c00184531b12 0x1c002800b0bca 0x22009c45b0017)) (q (w 0x2ec0078001002a 0x1fec043862b0026 0x4c00787b90346 0x23400888e48003) (w 0x1f6c25c81a30ff6 0x2c00788c70002 0x1e52000c013000e 0x10c02781b304c6))))))) (q (q (q (q (w 0x36449c820f0752 0x1ee405d80b700f2 0x4c003800f010e 0x15a4624899c8013) (w 0x46002800b086a 0x1fec00880091e19 0x447082a10346 0x4c002800f118e)) (q (w 0x3c45d8025000e 0x176c1b240018026 0x3c47282d101ba 0x1412004c0130002) (w 0x2eca008c48f15fe 0x171c5de88ff019e 0x2fcc00680550bae 0x66c3fd8297035e))) (q (q (w 0x55c00887b91c1a 0x1400780010d0e 0x3ada006c013000e 0x1f6c0d487950fbe) (w 0x4c000800f001a 0x5bc01c400d8042 0x145406a88d10486 0x98c0e1806d00ee)) (q (w 0x1040b383a90232 0x123c05d80510cd6 0x55c02d85a11c5a 0x3c46388e109e6) (w 0x460098007000a 0xa840cf87950182 0x4c002800f11c2 0x10e41e5874c802b)))) (q (q (q (w 0x1e541d880670df2 0xe7424780110466 0x238415088c70ad2 0x3c279815700b6) (w 0x2c0038013000a 0x7dc0fc83768023 0x1b2438189ed145e 0x383401f8035021e)) (q (w 0x543fd80110f72 0xe7444c88d910f2 0x16c2d082a10ad2 0x238400084f302ae) (w 0x2c00788c7001a 0x840098007000a 0x242478eb68023 0x44007800d0002))) (q (q (w 0x6c3fd40098026 0x123c7c48199004e 0x1c740d487b90f2a 0x446388790012) (w 0x443ed800d11c2 0x1c009800b001e 0x6c404040018042 0x1a0c04a8003017a)) (q (w 0x2ba004c0010042 0x24000800308a6 0x62004c007000a 0x400188dd0006) (w 0x260108009106a 0xc229800107a2 0x1400080091b12 0xe)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h64 h100 h107 h111 h122 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751075 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3982,(R u1 Z7 1),(R u1 Z7 1)⟩,Z968,(R u101 Z1936 101),Z2902⟩,⟨⟨(R Z193 u100 100),Z4085,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1158 85),(R (R u107 Z2220 107) u123 123),(R u127 Z3293 127)⟩,⟨Z504,(R Z1390 u123 123),(R (R Z2483 u80 80) u111 111),Z3651⟩,⟨(R Z721 u80 80),(R u127 Z1598 127),Z2684,Z3901⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1013 u28 28),(R u101 Z1988 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z344,Z4115,Z344,Z344⟩,(R u32 Z1200 32),(R u101 Z2310 101),Z3328⟩,⟨Z546,(R Z1445 u96 96),(R Z2588 u122 122),Z3713⟩,⟨(R u16 Z786 16),Z1755,Z2764,Z3922⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1041,Z2051,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1274 121),Z2353,Z3495⟩,⟨Z599,Z1507,Z2639,Z3816⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1814 u100 100),Z2799,Z3942⟩⟩,⟨⟨⟨Z155,Z4046,Z155,Z155⟩,(R u21 Z1083 21),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨Z480,Z4162,Z480,Z480⟩,(R Z1337 u122 122),Z2375,Z3566⟩,⟨Z657,(R Z1547 u96 96),(R u36 Z2659 36),Z3864⟩,⟨Z926,(R u101 Z1894 101),(R u127 Z2852 127),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,(R u101 Z1940 101),Z2907⟩,⟨⟨Z287,Z4089,Z287,Z287⟩,(R u85 Z1168 85),(R u107 Z2252 107),Z3301⟩,⟨Z509,Z1422,(R Z2487 u80 80),Z3658⟩,⟨Z762,(R u32 (R u16 Z1620 16) 32),(R Z2694 u100 100),Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4009,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,(R Z2009 u111 111),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z400 u80 80),Z4119,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1215,(R Z2325 u111 111),Z3337⟩,⟨(R u107 Z551 107),(R u85 Z1478 85),(R Z2593 u122 122),Z3756⟩,⟨(R u32 (R u16 Z791 16) 32),(R Z1759 u100 100),Z2776,Z3927⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R Z2058 u100 100),Z3178⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,Z1288,Z2361,Z3509⟩,⟨(R Z612 u80 80),(R u32 Z1515 32),(R Z2645 u123 123),Z3825⟩,⟨Z897,(R (R u36 Z1840 36) u44 44),Z2806,Z3947⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4052,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1107 85),Z2148,(R Z3210 u122 122)⟩,⟨Z489,Z1341,Z2379,Z3572⟩,⟨(R Z670 u69 69),(R Z1552 u96 96),(R u36 Z2663 36),Z3875⟩,⟨Z930,(R u101 Z1901 101),Z2862,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,(R u37 Z1959 37),Z2911⟩,⟨⟨Z292,Z4093,Z292,Z292⟩,Z1180,(R u107 Z2259 107),(R Z3316 u96 96)⟩,⟨Z520,Z1429,Z2560,Z3665⟩,⟨(R (R Z773 u80 80) u111 111),(R u37 (R u1 Z1672 1) 37),(R Z2699 u100 100),Z3913⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4013,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1031,(R u36 Z2022 36),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z404 u80 80),Z4133,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1224,Z2336,Z3412⟩,⟨(R u107 Z557 107),(R u85 Z1487 85),Z2621,Z3776⟩,⟨(R u32 (R u16 Z796 16) 32),Z1765,Z2791,Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1068 85),(R u121 Z2096 121),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z469,Z4151,Z469,Z469⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2367,Z3515⟩,⟨(R Z616 u80 80),Z1519,Z2649,Z3830⟩,⟨Z904,(R (R u36 Z1844 36) u44 44),(R u127 Z2837 127),Z3953⟩⟩,⟨⟨⟨Z175,Z4058,Z175,Z175⟩,(R u85 Z1111 85),(R Z2168 u122 122),(R u127 Z3252 127)⟩,⟨Z496,Z1370,(R (R Z2405 u43 43) u63 63),Z3615⟩,⟨Z703,(R u32 Z1558 32),(R u36 Z2667 36),Z3879⟩,⟨Z936,(R u37 Z1908 37),(R Z2881 u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨⟨Z334,Z4097,Z334,Z334⟩,(R u32 Z1193 32),Z2268,Z3321⟩,⟨(R u107 Z542 107),Z1436,(R Z2567 u58 58),Z3680⟩,⟨(R u32 (R u16 Z780 16) 32),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3918⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1037,(R u36 Z2030 36),(R Z3103 u123 123)⟩,⟨⟨(R u65 Z434 65),Z4137,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1232 u96 96),Z2342,Z3437⟩,⟨(R u16 Z566 16),Z1496,Z2627,Z3783⟩,⟨(R u21 (R u1 Z842 1) 21),(R u107 Z1808 107),Z2795,Z3937⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,Z1076,(R u121 Z2109 121),Z3194⟩,⟨⟨Z475,Z4156,Z475,Z475⟩,Z1325,Z2371,Z3524⟩,⟨Z648,Z1543,Z2654,Z3860⟩,⟨Z922,(R u101 Z1889 101),(R u127 Z2841 127),Z3957⟩⟩,⟨⟨⟨Z184,Z4062,Z184,Z184⟩,(R u21 Z1142 21),(R u107 Z2205 107),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨Z500,Z1378,Z2473,Z3620⟩,⟨Z707,(R u127 Z1592 127),Z2677,Z3897⟩,⟨Z945,(R u101 Z1932 101),Z2887,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3983,(R u1 Z16 1),(R u1 Z16 1)⟩,Z969,(R u101 Z1937 101),Z2903⟩,⟨⟨Z284,Z4086,Z284,Z284⟩,(R u85 Z1159 85),(R (R (R u107 Z2221 107) u111 111) u123 123),(R u127 Z3295 127)⟩,⟨Z505,(R Z1391 u123 123),(R (R Z2484 u80 80) u111 111),Z3653⟩,⟨(R Z723 u80 80),(R u127 Z1599 127),Z2686,Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1014 u28 28),(R u101 Z1996 101),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R Z349 u69 69),Z4116,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1201,(R u101 Z2311 101),Z3331⟩,⟨(R u107 Z547 107),(R Z1446 u96 96),(R Z2589 u122 122),Z3715⟩,⟨(R u32 (R u16 Z787 16) 32),Z1756,Z2765,Z3923⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2052,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1277 121),Z2356,Z3501⟩,⟨Z606,(R u32 Z1511 32),(R Z2641 u123 123),Z3818⟩,⟨Z883,(R u36 Z1819 36),Z2802,Z3943⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4047,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1103 85),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3206 u122 122)⟩,⟨⟨Z481,Z4163,Z481,Z481⟩,(R Z1338 u122 122),Z2376,Z3568⟩,⟨(R Z666 u69 69),(R Z1548 u96 96),Z2660,Z3866⟩,⟨Z927,(R u101 Z1895 101),Z2855,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3989,(R u65 Z22 65),(R u65 Z22 65)⟩,Z979,(R u101 Z1941 101),Z2908⟩,⟨⟨Z288,Z4090,Z288,Z288⟩,(R u85 Z1169 85),(R u107 Z2253 107),Z3302⟩,⟨Z512,Z1423,(R u121 Z2516 121),Z3660⟩,⟨Z764,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2696 u100 100),Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,Z2011,Z3095⟩,⟨⟨(R Z401 u80 80),Z4120,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1218,Z2329,Z3339⟩,⟨(R u107 Z554 107),(R u85 Z1481 85),Z2594,Z3759⟩,⟨(R u16 Z792 16),(R Z1760 u100 100),Z2777,Z3929⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4031,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R Z2059 u100 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,Z1305,Z2362,Z3510⟩,⟨(R Z613 u80 80),(R u32 Z1516 32),(R Z2646 u123 123),Z3827⟩,⟨Z898,(R u36 Z1841 36),Z2812,Z3948⟩⟩,⟨⟨⟨Z162,Z4054,Z162,Z162⟩,(R u85 Z1108 85),(R Z2164 u122 122),(R u127 Z3239 127)⟩,⟨Z491,Z1358,Z2380,Z3574⟩,⟨Z671,Z1553,(R u36 Z2664 36),Z3876⟩,⟨Z931,(R u101 (R Z1904 u69 69) 101),Z2869,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3995,(R u65 Z27 65),(R u65 Z27 65)⟩,Z983,(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨⟨Z293,Z4094,Z293,Z293⟩,Z1182,Z2261,Z3317⟩,⟨(R Z534 u43 43),Z1430,(R (R Z2562 u49 49) u58 58),Z3666⟩,⟨(R (R Z774 u80 80) u111 111),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3914⟩⟩,⟨⟨⟨Z87,Z4014,Z87,Z87⟩,Z1033,(R u36 Z2023 36),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z405 u80 80),Z4134,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1227,Z2339,Z3424⟩,⟨(R u107 Z558 107),(R u85 Z1488 85),Z2623,Z3778⟩,⟨(R u32 (R u16 Z797 16) 32),(R u36 Z1771 36),Z2792,Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1069 85),(R u121 Z2100 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z471,Z4152,Z471,Z471⟩,(R (R Z1314 u28 28) u58 58),Z2368,Z3517⟩,⟨(R Z617 u80 80),Z1532,(R u36 Z2650 36),Z3832⟩,⟨Z908,(R u37 Z1873 37),Z2838,Z3954⟩⟩,⟨⟨⟨Z178,Z4059,Z178,Z178⟩,(R u85 Z1112 85),(R Z2169 u122 122),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨Z497,Z1372,Z2435,Z3616⟩,⟨Z704,(R u32 Z1559 32),Z2669,Z3881⟩,⟨Z941,(R u37 Z1910 37),(R Z2884 u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,Z1001,Z1983,(R u121 Z2943 121)⟩,⟨⟨Z335,Z4098,Z335,Z335⟩,Z1195,(R Z2275 u100 100),Z3322⟩,⟨Z543,Z1440,Z2579,Z3708⟩,⟨(R u32 (R u16 Z783 16) 32),Z1712,(R u101 (R u85 Z2745 85) 101),Z3919⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4021,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,Z2045,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1265 121),Z2345,Z3439⟩,⟨(R (R Z589 u28 28) u44 44),Z1500,Z2630,Z3800⟩,⟨(R u85 (R u65 Z862 65) 85),(R u107 Z1809 107),Z2796,Z3938⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R u21 Z1077 21),Z2117,Z3198⟩,⟨⟨Z476,Z4157,Z476,Z476⟩,Z1326,Z2372,Z3525⟩,⟨Z650,Z1544,(R u36 Z2655 36),Z3861⟩,⟨Z923,(R u101 Z1890 101),(R u127 Z2849 127),Z3958⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4063,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1154,(R u107 Z2211 107),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨Z501,Z1381,Z2475,Z3642⟩,⟨(R Z718 u80 80),(R u127 Z1595 127),Z2678,Z3898⟩,⟨Z946,(R u101 Z1933 101),Z2892,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u101 Z1938 101),Z2905⟩,⟨⟨Z285,Z4087,Z285,Z285⟩,(R u85 Z1166 85),(R (R (R u107 Z2222 107) u111 111) u123 123),(R u127 Z3296 127)⟩,⟨Z506,(R Z1392 u123 123),(R (R Z2485 u80 80) u111 111),Z3654⟩,⟨Z724,(R Z1600 u96 96),Z2688,Z3904⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1015 u28 28),(R u101 Z1997 101),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z352 u69 69),Z4117,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1202 32),(R u101 Z2320 101),Z3333⟩,⟨(R u107 Z548 107),(R (R Z1470 u25 25) u61 61),(R Z2591 u122 122),Z3746⟩,⟨(R u32 (R u16 Z789 16) 32),Z1757,Z2767,Z3924⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),Z2053,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z449 65),Z4144,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1280 121),Z2358,Z3505⟩,⟨Z607,(R u32 Z1512 32),(R Z2642 u123 123),Z3820⟩,⟨Z894,(R u36 Z1831 36),Z2803,Z3944⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4048,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1104 85),(R (R Z2142 u41 41) u58 58),(R Z3207 u122 122)⟩,⟨⟨Z486,Z4165,Z486,Z486⟩,(R Z1339 u122 122),Z2377,Z3569⟩,⟨(R Z668 u69 69),(R Z1549 u96 96),(R u36 Z2661 36),Z3868⟩,⟨Z928,(R u101 Z1896 101),Z2859,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,Z1957,Z2909⟩,⟨⟨Z290,Z4091,Z290,Z290⟩,(R u85 Z1170 85),(R u107 Z2255 107),Z3304⟩,⟨Z515,Z1424,Z2537,Z3661⟩,⟨(R Z771 u80 80),Z1659,(R Z2697 u100 100),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4011,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1022,(R u36 Z2016 36),Z3096⟩,⟨⟨Z402,Z4121,Z402,Z402⟩,Z1220,Z2330,Z3351⟩,⟨Z555,(R u85 Z1482 85),(R u59 Z2612 59),Z3762⟩,⟨(R u32 (R u16 Z793 16) 32),(R Z1761 u100 100),Z2778,Z3931⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4032,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1065 85),(R Z2060 u100 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z463,Z4149,Z463,Z463⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2365,Z3512⟩,⟨(R Z614 u80 80),Z1517,Z2647,Z3828⟩,⟨Z899,(R (R u36 Z1842 36) u44 44),Z2813,Z3950⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,(R u85 Z1109 85),(R Z2166 u122 122),(R u127 Z3241 127)⟩,⟨Z492,(R (R Z1362 u25 25) u28 28),Z2381,Z3589⟩,⟨Z678,(R u32 Z1554 32),Z2665,Z3877⟩,⟨Z932,Z1905,Z2871,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨⟨Z331,Z4095,Z331,Z331⟩,(R u32 Z1187 32),Z2262,Z3318⟩,⟨Z539,Z1434,(R (R Z2563 u49 49) u58 58),Z3668⟩,⟨(R (R Z775 u80 80) u111 111),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3915⟩⟩,⟨⟨⟨Z88,Z4017,Z88,Z88⟩,Z1034,(R u36 Z2028 36),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,(R Z1229 u96 96),Z2340,Z3433⟩,⟨Z559,(R u85 Z1490 85),Z2624,Z3780⟩,⟨Z830,(R u36 Z1772 36),Z2793,Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),(R u121 (R u107 Z2102 107) 121),Z3192⟩,⟨⟨Z472,Z4154,Z472,Z472⟩,Z1315,Z2369,Z3519⟩,⟨Z645,Z1533,Z2651,Z3854⟩,⟨Z920,(R u37 Z1879 37),Z2839,Z3955⟩⟩,⟨⟨⟨Z179,Z4060,Z179,Z179⟩,Z1128,(R u107 Z2198 107),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z498,Z1373,(R (R Z2456 u44 44) u64 64),Z3617⟩,⟨Z705,(R u32 Z1561 32),Z2674,Z3895⟩,⟨Z943,(R u37 Z1911 37),(R Z2885 u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1010 u28 28),(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,(R u32 Z1197 32),Z2276,Z3325⟩,⟨Z544,(R Z1441 u96 96),Z2583,Z3710⟩,⟨(R u16 Z784 16),(R u36 Z1726 36),(R u101 (R u85 Z2746 85) 101),Z3920⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,Z2046,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z440 65),Z4139,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1268 121),Z2346,Z3488⟩,⟨Z594,(R u32 Z1501 32),Z2632,Z3810⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,Z2797,Z3940⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4044,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1080 21),Z2135,Z3199⟩,⟨⟨Z478,Z4158,Z478,Z478⟩,Z1328,Z2373,Z3540⟩,⟨Z651,Z1545,(R u36 Z2657 36),Z3862⟩,⟨Z924,(R u101 Z1891 101),(R u127 Z2850 127),Z3959⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4081,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1156 85),(R (R (R u107 Z2217 107) u111 111) u123 123),(R u127 Z3291 127)⟩,⟨Z502,Z1384,Z2478,Z3644⟩,⟨(R Z719 u80 80),Z1596,Z2680,Z3899⟩,⟨Z962,(R u101 Z1934 101),Z2893,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3985,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,(R u101 Z1939 101),Z2906⟩,⟨⟨Z286,Z4088,Z286,Z286⟩,(R u85 Z1167 85),(R u107 Z2250 107),(R u127 Z3298 127)⟩,⟨Z507,(R Z1393 u123 123),(R (R Z2486 u80 80) u111 111),Z3656⟩,⟨Z761,(R u32 (R u16 Z1609 16) 32),Z2691,Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,(R u101 Z2000 101),Z3052⟩,⟨⟨Z386,Z4118,Z386,Z386⟩,Z1214,(R u101 Z2322 101),Z3335⟩,⟨Z550,(R u85 Z1475 85),(R Z2592 u122 122),Z3752⟩,⟨(R u16 Z790 16),Z1758,Z2768,Z3926⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1061 85),Z2057,Z3158⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1282,Z2359,Z3508⟩,⟨Z611,(R u32 Z1513 32),(R Z2644 u123 123),Z3823⟩,⟨Z896,(R (R u36 Z1839 36) u44 44),Z2804,Z3945⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4051,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨Z488,(R Z1340 u122 122),Z2378,Z3570⟩,⟨(R Z669 u69 69),(R Z1550 u96 96),Z2662,Z3874⟩,⟨Z929,(R u101 Z1898 101),Z2860,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,Z1958,Z2910⟩,⟨⟨Z291,Z4092,Z291,Z291⟩,(R u85 Z1171 85),(R u107 Z2256 107),Z3307⟩,⟨Z518,Z1428,Z2541,Z3663⟩,⟨(R (R Z772 u80 80) u111 111),(R u37 (R u1 Z1666 1) 37),(R Z2698 u100 100),Z3911⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4012,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,(R u36 Z2017 36),Z3097⟩,⟨⟨(R Z403 u80 80),Z4122,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1221,Z2335,Z3352⟩,⟨(R u107 Z556 107),(R u85 Z1484 85),Z2613,Z3763⟩,⟨(R u32 (R u16 Z794 16) 32),(R Z1762 u100 100),Z2790,Z3932⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R u121 (R u107 Z2093 107) 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z465,Z4150,Z465,Z465⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2366,Z3514⟩,⟨Z615,Z1518,Z2648,Z3829⟩,⟨Z903,(R (R u36 Z1843 36) u44 44),(R Z2832 u63 63),Z3952⟩⟩,⟨⟨⟨Z173,Z4057,Z173,Z173⟩,(R u85 Z1110 85),(R Z2167 u122 122),(R u127 Z3246 127)⟩,⟨Z495,Z1368,(R (R Z2403 u43 43) u63 63),Z3614⟩,⟨Z702,(R u32 Z1556 32),(R u36 Z2666 36),Z3878⟩,⟨Z933,(R u37 Z1907 37),(R Z2880 u64 64),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨⟨Z333,Z4096,Z333,Z333⟩,Z1189,Z2265,Z3319⟩,⟨Z541,Z1435,(R (R Z2565 u49 49) u58 58),Z3670⟩,⟨(R u16 Z778 16),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3916⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4018,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1036,(R u36 Z2029 36),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1230 u96 96),Z2341,Z3436⟩,⟨Z565,(R u85 Z1493 85),Z2626,Z3782⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1791 u43 43),Z2794,Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 (R u107 Z2106 107) 121),Z3193⟩,⟨⟨Z474,Z4155,Z474,Z474⟩,Z1316,Z2370,Z3521⟩,⟨Z647,Z1536,(R u36 Z2653 36),Z3859⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),(R u127 Z2840 127),Z3956⟩⟩,⟨⟨⟨Z181,Z4061,Z181,Z181⟩,Z1129,(R u107 Z2200 107),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨Z499,Z1375,Z2472,Z3619⟩,⟨Z706,Z1591,Z2675,Z3896⟩,⟨Z944,(R u37 Z1913 37),Z2886,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4003,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1011 u28 28),(R u101 Z1987 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z343,Z4100,Z343,Z343⟩,(R u32 Z1199 32),(R u101 Z2307 101),Z3327⟩,⟨(R u107 Z545 107),(R Z1442 u96 96),Z2586,Z3712⟩,⟨(R u32 (R u16 Z785 16) 32),(R u36 Z1727 36),Z2753,Z3921⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1040,Z2047,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z441 65),Z4141,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),Z2348,Z3491⟩,⟨Z595,(R u32 Z1504 32),Z2636,Z3813⟩,⟨(R u85 (R u65 Z873 65) 85),(R u107 Z1811 107),Z2798,Z3941⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4045,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1081 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3200⟩,⟨⟨Z479,Z4159,Z479,Z479⟩,(R Z1336 u122 122),Z2374,Z3564⟩,⟨Z654,Z1546,Z2658,Z3863⟩,⟨Z925,(R u101 Z1892 101),Z2851,Z3961⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4082,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1157 85),(R (R (R u107 Z2219 107) u111 111) u123 123),(R u127 Z3292 127)⟩,⟨Z503,(R Z1389 u123 123),(R Z2482 u111 111),Z3645⟩,⟨(R Z720 u80 80),(R u127 Z1597 127),Z2682,Z3900⟩,⟨Z967,(R u101 Z1935 101),Z2900,Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2724649 : Store4 := (node (node (node (node (node (lf 155653) (lf 1548349) (lf 1941739) (lf 13423370312)) (node (lf 14161240211) (lf 8412634141899923931268) (lf 17114783975) (lf 14161240211)) (node (lf 125906229469349) (lf 123709085556881) (lf 3326251) (lf 125906229469349)) (node (lf 106114751783081) (lf 139103322218701) (lf 14362632278) (lf 106114751783081))) (node (node (lf 4630814725) (lf 139101174472861) (lf 69826572574799) (lf 138551887888456)) (node (lf 810733704834072708) (lf 8486430125394151096454) (lf 9372081034554964132026) (lf 810733704834072708)) (node (lf 127005875314855) (lf 522468140014780484) (lf 3342703) (lf 127005875314855)) (node (lf 12282388627) (lf 123710025162959) (lf 100066832859176) (lf 12282388627))) (node (node (lf 13355786375) (lf 140200551866551) (lf 1007667) (lf 139652339056726)) (node (lf 5838921751) (lf 1794253) (lf 572022031244836926) (lf 5838921751)) (node (lf 828759099802157192) (lf 9076798002144061571270) (lf 1179760) (lf 828759099802157192)) (node (lf 846777897163456660) (lf 4280131069392286416932) (lf 109963242962996) (lf 846777897163456660))) (node (node (lf 86321394720901) (lf 1859779) (lf 958549) (lf 1925232)) (node (lf 303139) (lf 8707854109071898083468) (lf 3187075) (lf 303139)) (node (lf 12685025453) (lf 16846151899) (lf 17046929534) (lf 12685025453)) (node (lf 106115288719541) (lf 9076870067985174806694) (lf 125356540198966) (lf 106115288719541)))) (node (node (node (lf 1335429) (lf 1423205656064114732) (lf 1941613) (lf 15302418532)) (node (lf 5704425491) (lf 56630687883271) (lf 16577781943) (lf 5704425491)) (node (lf 125906229436549) (lf 5839167571) (lf 3178821) (lf 125906229436549)) (node (lf 106114751766673) (lf 121510330736797) (lf 15302156388) (lf 106114751766673))) (node (node (lf 13221601413) (lf 139100905906333) (lf 13503521126143398363182) (lf 125358553464916)) (node (lf 954862087519248516) (lf 119310502125765) (lf 563017031415988284) (lf 954862087519248516)) (node (lf 6715398561535624495238) (lf 990910679573217476) (lf 1335440) (lf 6715398561535624495238)) (node (lf 270245118056103956) (lf 140202699579599) (lf 116559507521576) (lf 270245118056103956))) (node (node (lf 13356032135) (lf 141300197744829) (lf 2056439) (lf 1835120)) (node (lf 100065692762246) (lf 1053962173398220994) (lf 9445881521099733975230) (lf 100065692762246)) (node (lf 1532077) (lf 9076798002144061472918) (lf 11275567144) (lf 1532077)) (node (lf 531454995955236886) (lf 125909249589412) (lf 125356405981236) (lf 531454995955236886))) (node (node (lf 918828891648401540) (lf 11953940561512800755716) (lf 8389566517) (lf 139654889193596)) (node (lf 1351843) (lf 14027448519) (lf 3326211) (lf 1351843)) (node (lf 15906349229) (lf 1810525) (lf 12080930868) (lf 15906349229)) (node (lf 105565532897460) (lf 7584145449) (lf 139650191573046) (lf 105565532897460)))) (node (node (node (lf 1597575) (lf 103916399665309) (lf 139104127590605) (lf 17047249022)) (node (lf 5704687637) (lf 113812943986823) (lf 8389615707) (lf 5704687637)) (node (lf 1368103) (lf 14698586323) (lf 3162443) (lf 1368103)) (node (lf 3691421747) (lf 1826911) (lf 1925283) (lf 3691421747))) (node (node (lf 7231862348606289805445) (lf 4228309039) (lf 1144045712696983758) (lf 138552693194836)) (node (lf 450583) (lf 7969930299079227113608) (lf 1153060609606779068) (lf 450583)) (node (lf 2751766537) (lf 990910679573102740) (lf 1573008) (lf 2751766537)) (node (lf 522450545680875540) (lf 1013431976714764496) (lf 126455112319016) (lf 522450545680875540))) (node (node (lf 4899020805) (lf 9445602264933595545776) (lf 2056419) (lf 15772450916)) (node (lf 120407060603027) (lf 14027432133) (lf 141304359002337) (lf 120407060603027)) (node (lf 1532067) (lf 123709622509769) (lf 1597596) (lf 1532067)) (node (lf 105015642742935) (lf 7449927751) (lf 138550545711156) (lf 105015642742935))) (node (node (lf 1204243) (lf 125908377215173) (lf 974951) (lf 1204243)) (node (lf 1351717) (lf 16040714439) (lf 3309861) (lf 1351717)) (node (lf 7449600047) (lf 139103322218715) (lf 1573027) (lf 7449600047)) (node (lf 4094124083) (lf 7584129097) (lf 14362869846) (lf 4094124083)))) (node (node (node (lf 1089541) (lf 106115557138589) (lf 1067481769849749676) (lf 125357748158536)) (node (lf 99516339626117) (lf 127008023109831) (lf 16980599003) (lf 99516339626117)) (node (lf 88859811084653856798556166) (lf 14698569875) (lf 3342667) (lf 88859811084653856798556166)) (node (lf 12282405043) (lf 8523604055) (lf 16912769148) (lf 12282405043))) (node (node (lf 4764917767) (lf 140200686117051) (lf 1007735) (lf 126458199326806)) (node (lf 5838921751) (lf 972891882211803272) (lf 572024230805094494) (lf 5838921751)) (node (lf 828759099802173604) (lf 531476438915366934) (lf 14362476630) (lf 828759099802173604)) (node (lf 846777897163571364) (lf 1153045214430691536) (lf 139649252048936) (lf 846777897163571364))) (node (node (lf 110510650499205) (lf 1153027620096901296) (lf 1859763) (lf 15772467302)) (node (lf 990895282651873428) (lf 15906480325) (lf 141304291885280) (lf 990895282651873428)) (node (lf 4094009381) (lf 6376087635) (lf 1835164) (lf 4094009381)) (node (lf 9076653869361651925142) (lf 1108016365720846502) (lf 109963377180726) (lf 9076653869361651925142))) (node (node (lf 10403111059) (lf 117111747289221) (lf 8523800663) (lf 10403111059)) (node (lf 99517413531813) (lf 114912858284177) (lf 3195179) (lf 99517413531813)) (node (lf 16040468655) (lf 139103053766813) (lf 13423108168) (lf 16040468655)) (node (lf 16845889723) (lf 925769) (lf 1925312) (lf 16845889723))))) (node (node (node (node (lf 1161947396767268868) (lf 68723570860085) (lf 1958123) (lf 14228676692)) (node (lf 7748434236364146507923) (lf 1630279) (lf 17114783959) (lf 7748434236364146507923)) (node (lf 125905424130181) (lf 123709085524113) (lf 3178813) (lf 125905424130181)) (node (lf 106114751783057) (lf 123709890863261) (lf 1835043) (lf 106114751783057))) (node (node (lf 10000343173) (lf 103915996946589) (lf 69826572574767) (lf 139651399532616)) (node (lf 954848892909928580) (lf 1646665) (lf 2072701) (lf 954848892909928580)) (node (lf 127004935774343) (lf 522468140014780436) (lf 3252619) (lf 127004935774343)) (node (lf 12550824083) (lf 140202833862871) (lf 12886278184) (lf 12550824083))) (node (node (lf 10134610055) (lf 140200551833775) (lf 811059) (lf 15302656100)) (node (lf 47832446984199) (lf 1695939) (lf 140204578824383) (lf 47832446984199)) (node (lf 1342104577880981538) (lf 8191327264458147414166) (lf 17046831230) (lf 1342104577880981538)) (node (lf 1499191) (lf 130307497435301) (lf 116560312827956) (lf 1499191))) (node (node (lf 95118293082253) (lf 1613893) (lf 958517) (lf 17047576702)) (node (lf 319523) (lf 6375989319) (lf 3227907) (lf 319523)) (node (lf 15906250925) (lf 14967070875) (lf 11274616867) (lf 15906250925)) (node (lf 101717107974313) (lf 843877) (lf 126456051843126) (lf 101717107974313)))) (node (node (node (lf 1597573) (lf 106115557187765) (lf 68727060930661) (lf 15436636262)) (node (lf 46732801122323) (lf 12027736546106405347334) (lf 16577650871) (lf 46732801122323)) (node (lf 6641602578041397330052) (lf 6107619411) (lf 3227973) (lf 6641602578041397330052)) (node (lf 106114751733905) (lf 139103053717661) (lf 15435874339) (lf 106114751733905))) (node (node (lf 11074183301) (lf 7084401006900703232156) (lf 140203773452495) (lf 126458065109076)) (node (lf 1237015) (lf 110514274869385) (lf 139105067180221) (lf 1237015)) (node (lf 1384489) (lf 990910679573217428) (lf 11275468840) (lf 1384489)) (node (lf 522450545680990244) (lf 1144036915530088654) (lf 117659019165736) (lf 522450545680990244))) (node (node (lf 1122313) (lf 141300197744817) (lf 2023651) (lf 16913268860)) (node (lf 117657878806662) (lf 1679437) (lf 9445881521099197104318) (lf 117657878806662)) (node (lf 1433763) (lf 9076798001593970114710) (lf 12080873524) (lf 1433763)) (node (lf 531458844581478422) (lf 1062975421309026468) (lf 126455917625396) (lf 531458844581478422))) (node (node (lf 113261375774854) (lf 117111747322053) (lf 7852433461) (lf 113261375774854)) (node (lf 1368227) (lf 14966989007) (lf 3350935) (lf 1368227)) (node (lf 15906218125) (lf 68725718605909) (lf 12214255651) (lf 15906218125)) (node (lf 101717040857256) (lf 843849) (lf 1597632) (lf 101717040857256)))) (node (node (node (lf 1335443) (lf 139100906021045) (lf 139104127590573) (lf 116561655005256)) (node (lf 99516339626131) (lf 127008023060679) (lf 8389615675) (lf 99516339626131)) (node (lf 30239724216359) (lf 14295916691) (lf 3195211) (lf 30239724216359)) (node (lf 3557187603) (lf 69825364451415) (lf 917539) (lf 3557187603))) (node (node (lf 1105927) (lf 8523341879) (lf 1076488969238724782) (lf 139652204838996)) (node (lf 712727) (lf 936859236700815496) (lf 1139548160517701820) (lf 712727)) (node (lf 97318121824421) (lf 1761367) (lf 1597584) (lf 97318121824421)) (node (lf 103916265447589) (lf 1153045214564942040) (lf 15771959336) (lf 103916265447589))) (node (node (lf 4899282953) (lf 1153027620231151800) (lf 2056403) (lf 15301738596)) (node (lf 120409073868947) (lf 14832771277) (lf 141304359002305) (lf 120409073868947)) (node (lf 1925307) (lf 123709622493385) (lf 13423050824) (lf 1925307)) (node (lf 135801968320663) (lf 131407143526599) (lf 139650057355316) (lf 135801968320663))) (node (node (lf 10134659219) (lf 117111478853765) (lf 974935) (lf 10134659219)) (node (lf 29140078370853) (lf 16040845519) (lf 3162407) (lf 29140078370853)) (node (lf 11879702695) (lf 123709890977949) (lf 1597475) (lf 11879702695)) (node (lf 12819341499) (lf 7584129065) (lf 1835200) (lf 12819341499)))) (node (node (node (lf 2483101701) (lf 139101174472885) (lf 1135037413930401964) (lf 126457259802696)) (node (lf 117108525670533) (lf 127007486173319) (lf 16980598971) (lf 117108525670533)) (node (lf 100617059377319) (lf 8043744303020015894674) (lf 3318163) (lf 100617059377319)) (node (lf 12550840499) (lf 8523604047) (lf 17046683683) (lf 12550840499))) (node (node (lf 4765048839) (lf 106115691372719) (lf 974931) (lf 15772336214)) (node (lf 5838659603) (lf 181425459019852) (lf 572024230805094462) (lf 5838659603)) (node (lf 792726454291169416) (lf 531472590289027094) (lf 1835152) (lf 792726454291169416)) (node (lf 846777897163571348) (lf 15504023779) (lf 100067638165556) (lf 846777897163571348))) (node (node (lf 110512261111941) (lf 1614019) (lf 1728691) (lf 15435956326)) (node (lf 990895282651824268) (lf 13758931085) (lf 141304291885248) (lf 990895282651824268)) (node (lf 7315234853) (lf 14967087323) (lf 15302099044) (lf 7315234853)) (node (lf 9076626847213796245654) (lf 1071983720075411622) (lf 116560447045686) (lf 9076626847213796245654))) (node (node (lf 12013723795) (lf 125907840311429) (lf 8523800631) (lf 12013723795)) (node (lf 95119098552453) (lf 123709085573265) (lf 3244331) (lf 95119098552453)) (node (lf 12819226791) (lf 123709890928845) (lf 14227767331) (lf 12819226791)) (node (lf 12550824091) (lf 925737) (lf 1572976) (lf 12550824091))))) (node (node (node (node (lf 1106053) (lf 68723570810925) (lf 1925347) (lf 14362894422)) (node (lf 1220629) (lf 56630687899719) (lf 17114783927) (lf 1220629)) (node (lf 125906229502117) (lf 941365585509941392) (lf 3277117) (lf 125906229502117)) (node (lf 106114751766697) (lf 139103322218653) (lf 1835171) (lf 106114751766697))) (node (node (lf 11074084997) (lf 139100905971885) (lf 69826438291535) (lf 117661971955796)) (node (lf 954862087519248530) (lf 40136939708425) (lf 563017031416119388) (lf 954862087519248530)) (node (lf 127005875364007) (lf 522464291522641940) (lf 3187075) (lf 127005875364007)) (node (lf 6863008549520194945170) (lf 140202833862863) (lf 13087604776) (lf 6863008549520194945170))) (node (node (lf 11208417415) (lf 864796144299327662) (lf 679987) (lf 15436873830)) (node (lf 118209782145171) (lf 1794255) (lf 9445881521099734106334) (lf 118209782145171)) (node (lf 1433773) (lf 9076798002144061571222) (lf 1277987) (lf 1433773)) (node (lf 279253416822489110) (lf 129757741859012) (lf 117659824472116) (lf 279253416822489110))) (node (node (lf 112710479126669) (lf 55531042054213) (lf 8389566565) (lf 16912449648)) (node (lf 417827) (lf 7449731143) (lf 3252619) (lf 417827)) (node (lf 12684992677) (lf 14698569883) (lf 11275624488) (lf 12684992677)) (node (lf 106115288719529) (lf 925799) (lf 12214730806) (lf 106115288719529)))) (node (node (node (lf 1204359) (lf 106115557187741) (lf 68727060930637) (lf 1597552)) (node (lf 3556941829) (lf 118211393167559) (lf 2056315) (lf 3556941829)) (node (lf 8412490009117514285188) (lf 5839151123) (lf 3342661) (lf 8412490009117514285188)) (node (lf 797232803100295312) (lf 139103053652125) (lf 15436374118) (lf 797232803100295312))) (node (node (lf 13221666949) (lf 1564735) (lf 140203773452463) (lf 15772319828)) (node (lf 3691175955) (lf 119310502109321) (lf 1153060609606910172) (lf 3691175955)) (node (lf 22542605918217) (lf 972894631594852500) (lf 12080775220) (lf 22542605918217)) (node (lf 522450545680990228) (lf 141302345441489) (lf 15033761832) (lf 522450545680990228))) (node (node (lf 2751537159) (lf 141300197695665) (lf 2023635) (lf 17047486590)) (node (lf 1476558856) (lf 6241755205) (lf 9445881518900173848766) (lf 1476558856)) (node (lf 1532079) (lf 123709622509781) (lf 12215091254) (lf 1532079)) (node (lf 105015777091751) (lf 129757741613220) (lf 15772057652) (lf 105015777091751))) (node (node (lf 936828446616682632) (lf 125907840344261) (lf 2023543) (lf 936828446616682632)) (node (lf 1466531) (lf 16040730831) (lf 3326217) (lf 1466531)) (node (lf 4228243495) (lf 68725718556749) (lf 12215148598) (lf 4228243495)) (node (lf 105565532881064) (lf 843817) (lf 13423345736) (lf 105565532881064)))) (node (node (node (lf 1597587) (lf 139100906021021) (lf 130307497500845) (lf 117661166649416)) (node (lf 117108525670547) (lf 118210990497927) (lf 8523833403) (lf 117108525670547)) (node (lf 30239321546759) (lf 14698602707) (lf 3244363) (lf 30239321546759)) (node (lf 3959873587) (lf 6376087639) (lf 1335408) (lf 3959873587))) (node (node (lf 2617319431) (lf 8523341871) (lf 1144045712696787118) (lf 15034138710)) (node (lf 3691175943) (lf 972888033719779464) (lf 1153060608667254972) (lf 3691175943)) (node (lf 101716168319113) (lf 531476438915366982) (lf 13422952520) (lf 101716168319113)) (node (lf 101716973625493) (lf 1153045214564942032) (lf 11275206696) (lf 101716973625493))) (node (node (lf 9740205152082650513412) (lf 1153027620231151792) (lf 2056371) (lf 138553766936676)) (node (lf 102265051635858) (lf 15906513101) (lf 141304358772929) (lf 102265051635858)) (node (lf 1053944579064430754) (lf 119311374647496) (lf 14228357204) (lf 1053944579064430754)) (node (lf 7010591510958326464662) (lf 131407143297191) (lf 12886392886) (lf 7010591510958326464662))) (node (node (lf 10403094675) (lf 125907571875973) (lf 974903) (lf 10403094675)) (node (lf 55528894308389) (lf 8781650092566125265038) (lf 3211559) (lf 55528894308389)) (node (lf 12819243183) (lf 139103053766869) (lf 1597603) (lf 12819243183)) (node (lf 12685107355) (lf 827465) (lf 15302393956) (lf 12685107355)))) (node (node (node (lf 4630585349) (lf 106115557073053) (lf 1957999) (lf 15772221512)) (node (lf 117110136348821) (lf 127008023044231) (lf 17114816731) (lf 117110136348821)) (node (lf 127005338443943) (lf 1744981) (lf 3244399) (lf 127005338443943)) (node (lf 12148170899) (lf 123710025195735) (lf 17046986878) (lf 12148170899))) (node (node (lf 10134560903) (lf 140200686117047) (lf 974899) (lf 14362214486)) (node (lf 47832446984211) (lf 1695949) (lf 572024230804963390) (lf 47832446984211)) (node (lf 828755251310133384) (lf 531476438915268630) (lf 15302000740) (lf 828755251310133384)) (node (lf 828761849185206420) (lf 1876069) (lf 12886376500) (lf 828761849185206420))) (node (node (lf 110512261177481) (lf 1630403) (lf 1126035161941164210) (lf 138553901154406)) (node (lf 778303) (lf 15906611405) (lf 141304291655872) (lf 778303)) (node (lf 7315365933) (lf 16846135515) (lf 15436316774) (lf 7315365933)) (node (lf 9076653869361651826838) (lf 1108012517094375590) (lf 117659958689846) (lf 9076653869361651826838))) (node (node (lf 14161207443) (lf 125908377182341) (lf 7986798647) (lf 14161207443)) (node (lf 125905692598437) (lf 123709085556937) (lf 3260715) (lf 125905692598437)) (node (lf 16040452263) (lf 139103322218709) (lf 14228414548) (lf 16040452263)) (node (lf 16845856923) (lf 7583899689) (lf 16913006716) (lf 16845856923))))) (node (node (node (node (lf 1204357) (lf 1423171021246464044) (lf 2056427) (lf 1835203)) (node (lf 3556941843) (lf 47833655336967) (lf 16577781975) (lf 3556941843)) (node (lf 125905692565637) (lf 1728595) (lf 3350935) (lf 125905692565637)) (node (lf 97318390276241) (lf 139103053717709) (lf 15301640227) (lf 97318390276241))) (node (node (lf 13221568645) (lf 139100905971869) (lf 69826438291503) (lf 15034122324)) (node (lf 954862087049461892) (lf 114912455614661) (lf 563017031416119356) (lf 954862087049461892)) (node (lf 127005875298439) (lf 117112149942421) (lf 3219847) (lf 127005875298439)) (node (lf 1482805) (lf 140202699612375) (lf 109962437656616) (lf 1482805))) (node (node (lf 13355901063) (lf 1144019321196298414) (lf 4501537042519412064306) (lf 1925344)) (node (lf 118209782145159) (lf 1794243) (lf 9445881521099734106302) (lf 118209782145159)) (node (lf 1417379) (lf 9076770979996205891734) (lf 1335452) (lf 1417379)) (node (lf 531458844581576726) (lf 129757741858980) (lf 15033860148) (lf 531458844581576726))) (node (node (lf 112710479093893) (lf 55531042021381) (lf 8389566549) (lf 17046683760)) (node (lf 811043) (lf 7449862223) (lf 3293443) (lf 811043)) (node (lf 15906218149) (lf 9224371956933029675162) (lf 12080021539) (lf 15906218149)) (node (lf 106115288703145) (lf 7584145481) (lf 138550679928886) (lf 106115288703145)))) (node (node (node (lf 1335431) (lf 139101174472891) (lf 68727060930605) (lf 16913031292)) (node (lf 5704425477) (lf 127007486189767) (lf 8523849851) (lf 5704425477)) (node (lf 8412526040113556504708) (lf 14430150867) (lf 3342663) (lf 8412526040113556504708)) (node (lf 1466419) (lf 9298154428528259072156) (lf 1925155) (lf 1466419))) (node (node (lf 13221798021) (lf 8523341883) (lf 131407143362735) (lf 14227996756)) (node (lf 5838659603) (lf 972891882211819716) (lf 1153060609606910140) (lf 5838659603)) (node (lf 2751782949) (lf 990909030104334484) (lf 12214992950) (lf 2751782949)) (node (lf 522446697188851732) (lf 9445746397716005191888) (lf 125355600674856) (lf 522446697188851732))) (node (node (lf 2751537157) (lf 869299194305118384) (lf 2023603) (lf 126459138850916)) (node (lf 102814874558611) (lf 7315497029) (lf 9408965512754617893054) (lf 102814874558611)) (node (lf 1925295) (lf 119311441764553) (lf 1573020) (lf 1925295)) (node (lf 101717107859607) (lf 1892455) (lf 12080513076) (lf 101717107859607))) (node (node (lf 936845489248239752) (lf 112713432342661) (lf 1040503) (lf 936845489248239752)) (node (lf 1859747) (lf 14966972615) (lf 3178789) (lf 1859747)) (node (lf 7449468967) (lf 123709890978005) (lf 1572899) (lf 7449468967)) (node (lf 4228358203) (lf 925797) (lf 14228652116) (lf 4228358203)))) (node (node (node (lf 873787397950718084) (lf 106115557138605) (lf 139104127393965) (lf 15034024008)) (node (lf 117110136283283) (lf 127007083520135) (lf 17114833147) (lf 117110136283283)) (node (lf 56628540153895) (lf 14430134419) (lf 3293515) (lf 56628540153895)) (node (lf 3691405331) (lf 8523604059) (lf 16912449571) (lf 3691405331))) (node (node (lf 4764803079) (lf 106115691405495) (lf 958515) (lf 125358687682646)) (node (lf 5838659591) (lf 972891882211819656) (lf 2089087) (lf 5838659591)) (node (lf 6789194545579406164104) (lf 423386199232135190) (lf 14228258900) (lf 6789194545579406164104)) (node (lf 103915996881045) (lf 1153045214564909264) (lf 138549740404776) (lf 103915996881045))) (node (node (lf 110512261111943) (lf 1153027620231119024) (lf 1859795) (lf 139653278580836)) (node (lf 990878240020267148) (lf 14832738501) (lf 141304224555201) (lf 990878240020267148)) (node (lf 1417261) (lf 6376104027) (lf 14362574934) (lf 1417261)) (node (lf 9076653869361651925158) (lf 1108016365720846534) (lf 13087719478) (lf 9076653869361651925158))) (node (node (lf 14161191059) (lf 125908377247941) (lf 8523800679) (lf 14161191059)) (node (lf 88255274378863047984037892) (lf 123709085573321) (lf 3309863) (lf 88255274378863047984037892)) (node (lf 11879702671) (lf 121510733455517) (lf 13422362659) (lf 11879702671)) (node (lf 16845873339) (lf 827433) (lf 15436611686) (lf 16845873339)))) (node (node (node (lf 2483200005) (lf 139101174472877) (lf 69826572574823) (lf 13422690376)) (node (lf 117110136283269) (lf 7896134315035445444742) (lf 17114816699) (lf 117110136283269)) (node (lf 100616656707719) (lf 51132995510293) (lf 3285391) (lf 100616656707719)) (node (lf 12550856883) (lf 140202833862875) (lf 98967321215016) (lf 12550856883))) (node (node (lf 11208302727) (lf 140200686117039) (lf 1007699) (lf 138552827412566)) (node (lf 5838659591) (lf 1679555) (lf 572024230268092478) (lf 5838659591)) (node (lf 828759099802173576) (lf 119311441649815) (lf 15436218470) (lf 828759099802173576)) (node (lf 846776247694688404) (lf 6778560549) (lf 13087703092) (lf 846776247694688404))) (node (node (lf 900799099506311300) (lf 1728707) (lf 1024117) (lf 139653412798566)) (node (lf 1335331) (lf 15906480269) (lf 3162371) (lf 1335331)) (node (lf 11879686309) (lf 14832853147) (lf 1278064) (lf 11879686309)) (node (lf 9076653868811560468630) (lf 1108016365720617126) (lf 15033876534) (lf 9076653868811560468630))) (node (node (lf 12013756563) (lf 7822338331541218279556) (lf 7986667575) (lf 12013756563)) (node (lf 99517145063557) (lf 114912724066449) (lf 3309867) (lf 99517145063557)) (node (lf 16040583343) (lf 123709890928797) (lf 14362001443) (lf 16040583343)) (node (lf 9224227824150620029082) (lf 598057) (lf 17047224446) (lf 9224227824150620029082))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1792335c2850669 0x772336c5e307ca 0x7620eac1d5089e 0x3fc0e041dd8332) (w 0x123c25e466f8132 0x19ce23d82330ce3 0x55233ac3090671 0x12f211cc239047e)) (q (w 0xee211fc43b087e 0x10ec19b467789aa 0xb6c0344337867a 0x11ac04881ac867b) (w 0xea41a0443b8322 0x11641ec46798906 0x3e420c467b889e 0xc9c16c81bf0202))) (q (q (w 0x11040e3467d88b6 0xce2340c4bd0cff 0xcaa341c43d088a 0x71a342c4ad08a6) (w 0x1a2606086878322 0xc8a345c4970959 0x4d40dd468d8612 0x30419d4135837e)) (q (w 0x1a46184868f88fe 0xd0e1a1844d0691 0xcb21a4c3a1051a 0x12c2349c09f04e6) (w 0x12c234ac49709a6 0x86c34a4697892e 0x121c09083dc8d33 0x17dc2ea869b8526)))) (q (q (q (w 0x1a762f885a30bda 0xd1a34fc29307b9 0x123c25c46a18526 0x1a960c881ae8d47) (w 0xcd4353c43f0971 0x1aae13583288d53 0x552356c497095d 0x3a407c81010ca2)) (q (w 0xe8c14a83428d5f 0x1ace26886968d63 0x55235ac46f0975 0x118c35246b7830a) (w 0x1aee13583308d73 0x6a60d884370351 0xaec27f851b0a2d 0x6740dd41b18286))) (q (q (w 0xa5400b4437812e 0x1af610d84b08a2f 0x14060a184eb0a01 0x76235fc30f0655) (w 0xc2419246c1890a 0x3e411c82508d87 0x89c25846c58436 0x1b1e24d8154844f)) (q (w 0x552364c38b0655 0x25419846cb82be 0x5a366c26b0712 0x46c0ea46cf8342) (w 0x90612081548da3 0x4f228bc25d0a2d 0x1b0a369c0e901d6 0x116c0ed46d588c2))))) (q (q (q (q (w 0x12641b346d7889a 0x13fe27f81428db3 0x4fa1afc35f0765 0x1b3c0ed46db8246) (w 0x1b3e0908489052e 0x34618c80d106cd 0x76a36ec23f0671 0x3b42b686df8916)) (q (w 0x9c41e446e181d6 0x1b9624b84c48dc7 0xf141e481670835 0x58c0b381408dcf) (w 0x8940aa46e98836 0x148c28a46eb8426 0x148e20883c48a2b 0x1bb60d1849b08b9))) (q (q (w 0x8a610a822902a9 0x20a274c4eb09d1 0x67c22e44eb833a 0x1bc613183c48ddf) (w 0x1172379c19f02a9 0x11fc34446f58932 0x1bde24f81548d13 0x138e27284e30005)) (q (w 0x13960bd817304a1 0x1be60bd817304a9 0x762167c2cf0949 0x1bee07581250de6) (w 0x55237ec1990371 0x24435246ff823a 0x13ee27d81428d4b 0x552380c20b02a9)))) (q (q (q (w 0x1bb2108c2230422 0x2440d746ed862e 0x2442a5470388d6 0x69603f81a48e0b) (w 0xc92383c413078d 0x2c40e5470984c6 0x137c001470b88f6 0x8cc38544df89c2)) (q (w 0x1bde20386f689c3 0x1c0e07080e50e05 0x712385c497098d 0x8b40e2c1cb087a) (w 0x10f60c881c88397 0x1c3619d84450391 0x1292387c27d0791 0xcc2232c4650816))) (q (q (w 0x68422e471184fa 0x4842d147138626 0x21419147158baa 0x7f40fd845c8e2f) (w 0x103c10284a683fb 0x1c0610b87008e33 0x1c6e1e482d9078d 0x1c76009800f0195)) (q (w 0x94c12c81890471 0x11540af81b88e3f 0x12e2390c163095e 0x140654723883e) (w 0x5840c64725800e 0x1c9e12b825302f2 0xd02394c3a10681 0xd1a395c315073a)))))) (q (q (q (q (q (w 0x122c062872d862e 0x8f41d184c88e5f 0x14c29a47318916 0x83410e81548e67) (w 0x66c08681b88e6b 0xbc421a47378292 0x109421381b08e73 0x109e1dd83d8884b)) (q (w 0x1cd239dc3990ce5 0x1cf612b82590476 0xe0439fc2fd0771 0xe741b983b28e83) (w 0x107414183e08e87 0x18fc1cc86688e8b 0x1d2605581da8e8f 0x75a0b9c17304ad))) (q (q (w 0xe14051474b824a 0x3426b84b106fa 0x8dc0aa474d800a 0x1d4623786708e9f) (w 0x8f40eb47538732 0x13543984755890a 0x1b2e0ba86ca8e63 0x1b2a3abc04107b9)) (q (w 0x9640dd81c10336 0x1d6e23986748eb3 0x1d6a3aec41f0d45 0x11640dc475f8732) (w 0x1d8e24083dc8ec3 0xee23b2c4590379 0x13a4001476785aa 0x1da61d1834289d3)))) (q (q (q (w 0x1dae1dd848707b9 0x1db6100822d04a5 0x5ce11d817303ad 0x1dbe1fd83f70ca5) (w 0x6f2120c2430481 0x5f40eb47718212 0x7740bd81da8ee7 0x12243a5417b8332)) (q (w 0x1dd624481dc8e97 0x1d423bbc297056d 0xcaa3a8c391045a 0x83c0aa477986fa) (w 0x1154263477b843e 0x1dfe14182b08efb 0x12340e3822d0991 0x145428547818882))) (q (q (w 0x187a285c2690576 0x12ba28ac3ff07f6 0x6ec3ac84550802 0x13323acc21b04a6) (w 0xcf2265c4cb0892 0x101c250433d8052 0x10c62018430880f 0xa82219c4030865)) (q (w 0x97414f42a184ba 0xc6e12f831a853f 0xa0213fc25b04fd 0xd441a4428184b6) (w 0x4a607581288693 0x106221ac4030869 0x100420d44198802 0x436074810c8837))))) (q (q (q (q (w 0x43a085c0e90215 0x7ec0d2410f81d2 0x7ee07486ca834b 0x462250c4030e71) (w 0x38407b411981c6 0x13361a886b081ef 0x1a92358c0570db5 0x89439046a588d6)) (q (w 0x1b2e24486fa844b 0x1cda36dc4010dd1 0x100433e415182a2 0x1b3e12e86ce8cfb) (w 0x1b12374c4390f01 0x139c00146c581d2 0x139e27c81428007 0xaea0a1c4fd0285))) (q (q (w 0x144c15d44f98a22 0xaee28c82ba89fb 0x13e2279c52509e5 0x149c27344f98a4a) (w 0x13f629384fc89cf 0xa0a1c51f0285 0x141c27640038a36 0xb0e161801689db)) (q (w 0x5a12fc25f002d 0x15cc00b425b84b6 0x97612e80168a0f 0x5a130c261002d) (w 0xb1c00b42bf857e 0x14462d28016858f 0x5a289c609002d 0x180c00b45198c02)))) (q (q (q (w 0x147e2f580168a37 0x5a292c60f002d 0x183400b45278c22 0x169630280168ae7) (w 0x5a2ebc5d7002d 0x181c00b45eb8c16 0x16fe2df80168c03 0x5a299c533002d)) (q (w 0x5416440178aa2 0x15462ba82c8802b 0xb22005c00b0591 0x16442a840118022) (w 0x69607681a48593 0x982283c0df0a0d 0x1594288426181de 0x144e2c485128a23))) (q (q (w 0x146a28cc5790a31 0x15c428f451b8afa 0x14962cc85248a3f 0x15ca293c59d0a4d) (w 0x16042d245518b2a 0x15d62b685d68ae7 0x18022c8c58d0bd5 0x15a42df45a58b0a)) (q (w 0x14a629485328b7f 0x75200bc547002d 0x79c36245338d96 0xc4c139825e8baf) (w 0x17ae1be832b0662 0x484300c48907b9 0x18160b484b08c07 0xb6422986078832))))))) (q (q (q (q (q (q (w 0x1a1419583310c13 0x57c087460b86fa 0x57e09186b1027a 0x6b2306c2330d11) (w 0x6740de460f8322 0x90436046118202 0xc3414384e28d83 0x172a362c339066e)) (q (w 0x1722365c5cf083e 0x199a37dc5cf07de 0x1792390c65707de 0x186239bc5e107de) (w 0x199239cc3ef07f2 0x196a3c0c65507de 0x97a3c1c3e307de 0x12b23c2c6d7023e))) (q (q (w 0xfd42e446078c0e 0x4841ec47878b82 0x60c0c4874e8f13 0x95a3a7c25904a6) (w 0x1dec0c1878b8476 0xac0dc478d8e9e 0x5540a8819b0f1f 0x964129822502ea)) (q (w 0x58c36341518eb2 0x1322363c4b50962 0x86c0a84759892e 0x1e4605881c682a3) (w 0x71a3c9c0b10d01 0x1e560568197832e 0x1bf23cbc4830eb1 0x11140e3479983c2)))) (q (q (q (w 0x1e7624d84b08f37 0x19e23cfc2dd0961 0xe1c3554679851a 0x4400a851e870f) (w 0x4429347a18016 0x1d623d1c6630016 0x7840ec47a589a6 0x1ea611784bc8f4f)) (q (w 0x81e27c8503040d 0x13e624382930681 0x140e0cc81e10375 0x86c37e47ab8436) (w 0x115425847ad83c2 0x199c26985fa8f5f 0xa4c1eb47b18cca 0x1ed6187832e8f67))) (q (q (w 0x96a3d3c1990f4d 0x4940ef47b7805e 0x4b609681c88f73 0x1e823dbc0e90f6d) (w 0x147421445f98bf2 0x1eee05881c88f43 0x10a23dec01504b9 0xfdc31b47bf8a42)) (q (w 0x2c00885728f83 0xd1a3e1c63b002a 0x1f162458295018e 0x10e62608439097d) (w 0x12fe10c809d0a05 0x13061a7830f09f1 0x1e8a3e3c293056d 0x6e2331c663002a))))) (q (q (q (q (w 0x1ef23d1c0ed01d2 0x15423dec28d052a 0x1f2633080150022 0xada3e5c09704b9) (w 0x5f409447cd85f2 0xaba094c3dd07ae 0xcb23e7c2b7004e 0x1e3c0dd47d1812e)) (q (w 0x1f4e0bf84328f1f 0xac23eac7970dca 0x1f5e02c826f05fe 0xd0a3ecc35d080d) (w 0x97a3edc295018e 0xbb421a47dd862e 0x38c07281c88fbf 0x75a3f1c0b10fc3))) (q (q (w 0xe9c1a047e58236 0x436138810c8fcf 0x1d723f4c2f7076d 0x1214385475d88ee) (w 0x1fb61be83308fd7 0x16d23abc03f0ead 0x1c2a3f7c5af07de 0x3043ad470b89a6)) (q (w 0x436139810c8fe3 0x9a23b2c7650791 0x16d2284c4df0a12 0xc1c19c47f387f2) (w 0x1fde23c86708feb 0xcc23b9c17f0ee5 0x1df43aa410d821a 0x1a523bec125085a)))) (q (q (q (w 0x14423fcc2210716 0x7640eb8073008a 0x11de23b87228ff7 0xca2391c30f0651) (w 0x4323fec35304e2 0xd3435f410d86a6 0x7ee11b81fa8d7f 0x1bf23ffc0b30ebd)) (q (w 0xdf425a41fb83f6 0x1dc604c87709003 0xec235ac48f0d69 0xc8a401c3a105ee) (w 0x11721abc35706b2 0xb419543598776 0x9cc19848058652 0xa3c1eb48078136))) (q (q (w 0x1eca404c4810856 0x121c1a3480b890e 0x203e0b3810a901b 0x1a82408c2210969) (w 0x88425846a1890e 0x4040f381c09027 0xf0e1e1832e902b 0x12ca40bc2710659)) (q (w 0x87c25744b38716 0x8b40e34819892e 0x104c40c481b8162 0x20761dd86e29033) (w 0x1e4240fc2fb076d 0x11ec11988218322 0xd0402383449047 0x209e13f83c8904b)))))) (q (q (q (q (q (w 0x131626287d30991 0xe1a3e9c2710789 0x19fa1c3c30f069e 0x4440e2467f88ea) (w 0xeec09187629053 0x1d9c25a482b852e 0xd7e1b1835e8ecf 0x1ad2416c2fd0761)) (q (w 0x20c6119882f883e 0x362419c2191029 0x9c419848358432 0x20e6189832a906f) (w 0x205a41dc16b0835 0xeec1e4483d8626 0x1b661ce86d8907f 0xc441cf849d06cd))) (q (q (w 0x210e412825c9083 0xca4422c4530959 0x106a423c2d105aa 0x194037484982d2) (w 0x212e091813c80cb 0xd12391c2710e45 0x203c1e2484d862a 0x4f2407c4570792)) (q (w 0x122c0ef484f8242 0x214e1be832890a3 0x21561be84d10d15 0x6f242bc12103b5) (w 0x78c08088598332 0x217602d813c90b7 0x4400580150a35 0xa743ee485f8c5a)))) (q (q (q (w 0x1f762438343068a 0x6e2430c1790869 0x1ada431c1010336 0x12240eb46b78302) (w 0x219e184833a90cb 0xa7a434c48107ad 0x21ae1ec83db090e 0x180a377c4890ddd)) (q (w 0xc5436c486d8776 0xbf400846d986e2 0xfe432d486f85ee 0x9043f5487187d6) (w 0x5a40f981548fd7 0x1f22439c4b1095a 0x1f9a3e4c6610016 0xce23f3c483062a))) (q (q (w 0xc2423988758166 0x1aae1bd86aa90ef 0x1f920b9c45502e5 0x7cc0dc47e58476) (w 0x151243cc1e30332 0x5843c7487b8126 0x8c0a0887902aa 0x47c43d850701fe)) (q (w 0x37c0ed817b03ba 0x5ee0f181990b1e 0x77607f80230279 0x4fc0db81fb0add) (w 0x774283803d027a 0x1cc0f1858f03a2 0x162c1f28592836f 0x5ec0db81d70242))))) (q (q (q (q (w 0x161a0bdc1e30332 0x74608081b787c6 0x774283803d027a 0x162c0f1807303a6) (w 0x162a0e9c17b0912 0x5ee0bd848903a2 0x6e4380823b0da1 0x6642c780df02f6)) (q (w 0x5ee2b781d303c6 0x7fc08f80790195 0x1c040dd40cb83ae 0x78c0cc858f01be) (w 0x162a0e8c56f02f6 0x8ec08d8865036e 0x5ec42d856f03a2 0x109a0bdc19903c6))) (q (q (w 0xa4c3b541b7824a 0x158c1fd859283a3 0x1184346417b82f6 0x776353833883a7) (w 0x7220fdc00b0a0d 0x106425744278182 0x11d43f144af8702 0x1c1a0bdc17b0ad6)) (q (w 0x2e43f04507820a 0xc3c1a788168d1b 0x11741e9834a8d4f 0x1dae1dd87b287a7) (w 0x19ea3d9c0f90271 0xb6413f47e182f2 0x21e624084c88fc7 0x21aa43dc3ef0b0d)))) (q (q (q (w 0x218a174c3db05d2 0xa7a431c1e70416 0x162a435c3d905e2 0xf141dd887d87ca) (w 0x1024205858704e2 0x159c2348369094a 0x9c4197487f82f6 0x164c43f887b1103)) (q (w 0x39c22383070aee 0x11a42bd81af010a 0x5ec2b380e101ca 0x111e1fc859281cf) (w 0x39a43fc86b0c05 0xe2437340e7888e 0x161c13888810776 0x164c1f283ef0b16))) (q (q (w 0xa5c1ee45878b1e 0x13542c148838246 0x121419c83910992 0x1a342b580b3047a) (w 0x123c2cd843f091a 0x75a073c0e70ade 0x1c0c0734885833e 0x159a073c17b0ace)) (q (w 0x1062443c17b0e06 0x6ba444c2df02d6 0x159c445c0e101ca 0x114c197488d82f6) (w 0xbae17583b8911f 0x112422883d70b15 0x12c4141841d083e 0x1514110833703ba)))))))) (q (q (q (q (q (q (q (w 0x15ec1be84d70b26 0xe640738597110e 0x12240db48918166 0x160c448856e836f) (w 0xa5c14781fa8b07 0x220443683110626 0xfe41f285770b16 0x15ac43d84110b1e)) (q (w 0x164c1fd868d0ac6 0x8042a284b30716 0x125c0d781ab010a 0x38407285830b36) (w 0x39c2cb88870af6 0x39e0bd856708c6 0x39a0fdc19f0d6d 0xeec34d40e788e6))) (q (q (w 0x160e23a81c88967 0x5ec2b384631115 0x1a36381857a8b2f 0x1a6e0bd85670716) (w 0x21ea381c3810ecd 0xffc2bb834f102e 0x221c2bd830f0b26 0x75a3b3c0e70afe)) (q (w 0x794090825103f6 0x21411e87670ac6 0x6ac0d7856f0402 0x11c42b5859b0b16) (w 0x394236847508de 0x118c070858f01be 0x15da06fc17b0ace 0x21b414981fb87f2)))) (q (q (q (w 0x158c43e80e70afe 0x21ec44680850ece 0x5ec2b384630b26 0x11b43dd856a88db) (w 0x37e07280e301be 0x111c2bb834f0d19 0x5ec2b380e70afe 0x13641bf832a81c7)) (q (w 0x15ec18784b701c6 0x1514073857f110e 0x111e06f8597010a 0x1514223869b0655) (w 0x15ec1878597010a 0x38c073857f110e 0x111e04286b881c7 0x166c06f84d30add))) (q (q (w 0xc3c2c340df81c6 0x39c2bf88870af6 0x3842a281af010a 0x5ec2b380e508c6) (w 0x37e2c981fb01be 0x2062070c2df1075 0xd3c39140e389a6 0x39e169884681cb)) (q (w 0x17aa0bdc3511005 0x134c2eb41fb86a6 0x57e002815e85a7 0x1df2236c4830fa9) (w 0x135c3c644d98912 0x158e23988668a8b 0xf4a0eec47903b9 0x1c05443d3890e))))) (q (q (q (q (w 0x112c1ef40a5814a 0x15c0af40a987b6 0xf6e231860e82bf 0x1cb2121c24309b1) (w 0x1b843c243df80e6 0xd1e397848b068e 0x36a225c0f90f59 0x6b226cc4b51112)) (q (w 0x37c284456788c6 0x15ae26886e48a13 0x153a2b7c1170391 0xde41134577870a) (w 0xb6425a42278932 0x15ee18183b886f3 0x11722bfc0b90199 0xce22c3c497090a))) (q (q (w 0x27c3e5458b815e 0xcbc154832a8b1f 0xc541a545938b1e 0xb3c19045978906) (w 0xfd430f42cf86da 0x17721b6c7390ca6 0x1b722cdc47308ea 0x175e06083990466)) (q (w 0xeca1e0c40b0781 0xd3442942eb85d6 0x79409087548817 0xf402083428bd7) (w 0x121c149872a8c1f 0x2cc1cc81dc8d1b 0x2cc1ca83388d37 0x1b7633f84ba872b)))) (q (q (q (w 0x1092145c50f0515 0x37c26f442581be 0x13a606f84e889bf 0xa271c0df09c5) (w 0x37c27f400381be 0x140606f850089ff 0x139a27dc0df09f5 0x37c0a144e781be)) (q (w 0x143e06f86c48287 0x46206fc0df0361 0x14720d8c00309ee 0x1e2227bc42909c6) (w 0xc278451d8776 0x442d244f181ee 0x169632380150016 0xc5c24580c50689))) (q (q (w 0xde616b8378868b 0x191e09f80250271 0x36a362c0910aa9 0x1bfa391c16b02d2) (w 0x7c27846ff81d6 0x95200fc1ab035a 0xf32278c16902c6 0x5341154107820e)) (q (w 0x78c37e422b828a 0x1cb614e83dc8dfb 0x1bca3b3c4870246 0x1b060ea86c10236) (w 0xac2379c48910ad 0x1df613983310046 0x1e1623c839910e9 0x14720e9c09103a5)))))) (q (q (q (q (q (w 0x10043e947898912 0x10414f478d880a 0x16cc1fd86608f97 0x1f4e14180a88b67) (w 0x1fc23c7c44f0f1d 0x2c40e247d58722 0x2440664803822e 0x103e20780de9033)) (q (w 0x175a41dc2330389 0x13a414545d788e6 0x211e08887ba8517 0xf1a385c4810e15) (w 0x54c0a786510d5e 0x1a3a0a7c4050802 0x102a0a9c0b90f36 0xc3c402440b861e))) (q (q (w 0xda419046af86fa 0x219e0cc81d690af 0x1246248836b0949 0x6a243ac48f094d) (w 0x2e433a41a981e2 0x21f634181ae90f7 0x220605780b709d1 0x80e2498203094d)) (q (w 0x100c1f2880b0cb1 0xd43864403880a 0xd52249c0b9006e 0x19661da83b30606) (w 0x15615d84ed00a9 0x139e08c84e709e9 0x18b404886f10da9 0x1734201878d0c76)))) (q (q (q (w 0xfe4328814f0c3a 0x16cc202840107de 0xe14408414f8cc2 0x26c388440189ae) (w 0xaae15583cc8137 0x332201c2630d85 0x17e2026c04d016e 0x152202c3730706)) (q (w 0xb3413282670926 0xc8c192857f06ae 0xc2434782e308c2 0x15623980b90cea) (w 0x99626b838509b1 0x99e00e82a50a11 0xb8c00e82a50a15 0xd5c152c33b019a))) (q (q (w 0xc8c19282cd0cea 0x121432f44ed8612 0x14122d9c1db0912 0x9920a1c2090286) (w 0x2c03442098442 0x12641aa82f70606 0x36c1d9816b0822 0x100411084b1076a)) (q (w 0x1a60a784d7070a 0x112436386f903bd 0x53c26b84b104aa 0x99617e87c882d7) (w 0x141610d84d704b1 0x194c32d83bb0ec5 0x187609383dc8b9b 0x5aa24ac4950f51))))) (q (q (q (q (w 0x12140ef416b8f5e 0x153411085d48c5b 0x15de2bb85f28c77 0xc8c19282cd0a11) (w 0x121411e87a48a13 0x3b407581d68ca3 0x121411e84c88cc3 0x1bc622883c48d87)) (q (w 0x42a05ec0bd032d 0x53c11c41978826 0x5560a781548473 0x14ca169c14f05a5) (w 0x53c1144533829e 0x8460a782108453 0x1c02373c14f0dcd 0x53c39a4701829e))) (q (q (w 0x1c460a7873c8e1b 0x1dea120c14f0481 0x53c3754735829e 0x2e0a7800a8dd7) (w 0x1d3a0a8c14f02a1 0x53c38f473d829e 0x1b1e0a786c68e3f 0x52008c14f0021)) (q (w 0x53c3de4015829e 0x15160a785448e9f 0x1faa3b1c14f10e5 0x53c35b477b829e) (w 0x1e360a7886e8d6f 0x1b0237fc14f0dfd 0x2c2df414f829e 0x2c00a85748d83)))) (q (q (q (w 0x1ea626a86488f4b 0x95c12c82170471 0x1c0411c82528f5f 0x1ebe3d78181030a) (w 0x21432188330ab1 0x1b0600886c08f7b 0x61411c47eb802a 0x1c12405c25304b2)) (q (w 0x20ce04285c70412 0x6ec169819b0d6d 0xb4e10d87a30382 0x21be00580150a21) (w 0x21ce11c86b704ad 0x1b1c431849b095d 0x14140c082250d6e 0x8dc35b42258436))) (q (q (w 0x1e2a257c25904a6 0x12bc10787350d6e 0x1e2e04885ba8a0b 0x53c0aa819f0195) (w 0x2442e340cb890a 0x2226143833a910f 0x6f607680e90379 0x1722445c0910b9d)) (q (w 0x30c444488d8122 0x79c26a87ae8187 0x2226080883e8f5f 0x76a448c0ab0ac5) (w 0x21ca38ec0eb0e3a 0x1354405820d043a 0x13441148696841b 0x202e0f2820c843b))))))) (q (q (q (q (q (q (w 0x118402a80b909d9 0x1984405405588e6 0x198611e848503ca 0x168a405c86d0bed) (w 0x21ce2db85a10ca2 0x1bf200fc08b003d 0x614065408b8202 0x32e11e82510302)) (q (w 0x5a0a7c241029d 0x5e00580150022 0x1d920b2c1650969 0x21b432146fd8202) (w 0x4443747658c8a 0x1e9600887a490df 0x180a449c23702a9 0x46244ac6f308b2))) (q (q (w 0x484432489782da 0x89626b82249133 0x166607487ad0b31 0x21438280691065) (w 0x1d7a419c5c7063a 0x7fc0aa40c18182 0x4de02581368ebf 0x40443186b70281)) (q (w 0x224e11d88929137 0x13a2112c7a30449 0x6fa44ec089011e 0x128428e42118422) (w 0x6aa28ec48910da 0x43c09c415b82b6 0x1b3c44a489f8c8e 0x3de0ac80f68d9f)))) (q (q (q (w 0xb4a034c0690411 0x1c32104c3690e2e 0xb4e25787110302 0xf62257c86b07b9) (w 0x98c15947178942 0xc6070803090d7 0x19ec0ea817f0941 0x38609088950de6)) (q (w 0x1c1a379c7cb027d 0x104c0aa47cb81fa 0x212e3ab884a912b 0xf621d5c3ab075d) (w 0xec14548a1883a 0x14421181b09147 0xb43f144238976 0x12ea3f1c3c9078e))) (q (q (w 0x3e40aa48a58882 0x229e0dd81c10336 0x96a207c40d081d 0x6f60de86fd0c22) (w 0x1bf61b983830029 0xc92190c4670641 0x15c200ec0cd003a 0x12042b548a98b32)) (q (w 0x1d843f148ab8856 0x1bf43604815902a 0x2a2360c38306e6 0x9d41e648ad883a) (w 0x9d401883cd8206 0xb8c45140318206 0xc2419d86750392 0x1adc12588848ceb))))) (q (q (q (q (w 0xb4e0f282d28497 0x22b2451c4a10c05 0x5fc0ea48ad8506 0x22be09087890a3a) (w 0x6bc28480210649 0xe1410e402188d6 0x9b437884ac843b 0x5640a145098822)) (q (w 0x79424b80ca8287 0x19ae23c866a8197 0xf720bac1750d8d 0x38c11c428f851e) (w 0x1a52378c4c901c7 0xbcc3ac48b18442 0x1e92459c497098e 0x1db434447a586b6))) (q (q (w 0x2442358191035a 0xf140cb83c888d7 0x9d408483c8832f 0x1fbe3b787ee8edb) (w 0x157a45ac5150b4d 0xf2245bc54907f6 0x21920d4c2630352 0x1adc09f48b9833e)) (q (w 0xfec33346d38da6 0xfec2ca48bb8b72 0x65a45fc565117b 0x4400a800b04b6) (w 0x38c3ac88b306b6 0x1a5435682dd117e 0x1fbc1dd88bb0902 0x1c2e216870a86b7)))) (q (q (q (w 0x22ec45f80e30e6a 0x190a1adc35b0fde 0x230e32488c187de 0x196a462c42d07b1) (w 0xfec2cf48c787f6 0x1bfc09c48c98b9e 0x218c08087cb0d6e 0x231c2d848cb8776)) (q (w 0x9d4081883e918f 0x233e0bc81b6919b 0x2192468c71707b9 0x664090844b1126) (w 0x8e4385444b83ce 0x1d62385c735043e 0x199c329848101c6 0x21dc1c887ff118e))) (q (q (w 0xfb41fd83f70256 0xd6c4634759917a 0x2c008851886b7 0x224c3fd48bd802a) (w 0x1eac0cc876d0a0e 0x16841dd848903c2 0x169e2d385af118e 0x79c33688cb0e6d)) (q (w 0x14160f285048ff7 0x3de35280f70875 0x132445982dd0f49 0x120407186950d5a) (w 0x17a43368737092e 0x1c84465865e85bb 0x24441947a583ce 0x1ae41df86d49067)))))) (q (q (q (q (q (w 0x22ce0f387a2877f 0x21cc32881eb08d5 0x1d6425185b90b3e 0x11ae3ff88770722) (w 0x152328c09100a9 0xe443ac83331066 0x32c39b483390ee 0xef41f788330cce)) (q (w 0x21ce23587ff0666 0x1a940788403107d 0x11842e987210cbe 0x74c1b486948807) (w 0x172c071887883a7 0x100c24b81d30df6 0x60428e44038722 0x794390865f04a2))) (q (q (w 0x199a352c2dd0196 0x195a469c5e50196 0x32c11d865f0a3a 0x234c1f282dd0d4a) (w 0x1ffc19988731066 0x74c2b440cb88d6 0x32e3ff80cb0b3a 0x1a620e9c3bd0fdd)) (q (w 0xc2433382098412 0xfbc0e981e708c2 0x38c43c88c685bb 0x16d42d7849707ca) (w 0xf943d240e38b72 0x79c104846b8cce 0x118418482dd01c6 0x22cc2b240e38722)))) (q (q (q (w 0x21dc3ff80cb01c6 0x46c44f40cb8eb2 0xefc39b40e383ca 0x74c35b80e30b9e) (w 0x74e38283bd07de 0x6a636a83bb0351 0x16bc2da83e50b62 0x38c2f042098b3e)) (q (w 0x16ec0d4866c81c7 0xe643f880e30a0a 0x1cd40e982090d6e 0x1c14107821f0402) (w 0x1d642a3821b0442 0xf942e740e38442 0x174c38581a98b96 0x74e100821b0876))) (q (q (w 0x8261ad83e50b69 0x14142f4870b0cd9 0x86c3ac81d30412 0x1d520e9c0cb01c6) (w 0x15a421d856d03ca 0x3b4075859d0aca 0x80410d80e303a6 0x1922065c7590196)) (q (w 0x74e2d680e387f6 0x152104c3ef0c91 0x6840eb420f910e 0x48411d829704ba) (w 0x233428e886d0912 0xb761f281e50b96 0x222c446878b0b82 0x1d942ef435b8122))))) (q (q (q (q (w 0x8422084b907a2 0xcd405b80af0506 0x8623983090eb6 0xf9405580e10c89) (w 0x177c32482a503ca 0xc8c16680210726 0x118423983090daa 0x16ec16e85ce815f)) (q (w 0xd6c05785c10df6 0x2be071820f03a6 0xe642b480910041 0x74c104820f015e) (w 0x32c26984d701c6 0x32c26b82088043 0x16b43de8054815f 0x16d41f285a6816f))) (q (q (w 0xf9432742098aca 0x22c22582a58ca6 0x8240f387a30ff6 0x8407180af016e) (w 0x13b2057c0cb09ae 0x17a40f280e10156 0x197c2e9809100aa 0xf941fd83ef08d6)) (q (w 0x128c3d888bb0b3a 0x32c269846108e6 0x8410d80ae816f 0xffc3284021816e) (w 0x2de28285e4815f 0xfe41ff85b50b2a 0x841fc85cf015e 0x233c21786f2815f)))) (q (q (q (w 0x79428e87890242 0x16d41dd85e50c06 0xfe4438836d041e 0xccc05784d707fe) (w 0x2be25b80210546 0x194c0f381011029 0xa8c18e85b50197 0xfd41fc83ff0436)) (q (w 0x21ea057c021015e 0x2442ca84730806 0xfe43d883eb0b9e 0x234c01084a3015e) (w 0x1ec42da85950666 0xfe41ff84a3015e 0x10ec05b42098042 0x16542e782090402))) (q (q (w 0x128c05787b10b6a 0x2be01083f907fe 0x16d4057821b0195 0xa8c1ff83f907ea) (w 0x17ea010c31d0042 0xfbc2fd40af87f2 0x55437f88c4816f 0x9b429140cb8902)) (q (w 0x117418c85f90413 0x10bc1ec41a38346 0x126c2fc81550dfe 0x83e2b884490932) (w 0x77a05bc021016d 0x5fc28f81a11122 0x14742448283052e 0x175438a886d0f12))))))))) (q (q (q (q (q (q (q (q (w 0x17dc46684b70182 0x17b41fd85a307ca 0x147a060c5fb07f2 0x20ac40480cb0346) (w 0x3042ff84970902 0x17dc1dd88cd0f96 0xfe41f285a30bda 0x2dc2fa85fb07f6)) (q (w 0x1dea010c0210ae2 0x126c44a40b7885a 0x10441c684ac8183 0xb7616a86068347) (w 0x8a425880c10969 0x8a616e84ac8183 0x59620981650e0d 0x6da060c3850181))) (q (q (w 0x3cc0d542dd885a 0x2041b2831a81e7 0x67c37781ff0103 0x7fe1a8868c8357) (w 0x1daa18cc3a70b2d 0xd34357435b890e 0xe3623786a286cb 0xe5205ec47f0179)) (q (w 0x11a438c430b8616 0xe56076871c8727 0x8921dfc1e71135 0x11fc061422583ce) (w 0xc602d80308187 0xd1a1e8c7a3114d 0x119c16743478386 0x54e23f8152859f)))) (q (q (q (w 0x12a2125c24d0495 0x11fc249424d88be 0x11061c286968807 0x1b72107c451041d) (w 0xdc133444b88de 0x89610d822484cf 0x1102235c1e71195 0x11fc33a444189a2)) (q (w 0xbf417b800a8927 0x148e3cf86ac89db 0x165e1f283ed0b69 0x169e28a87f31169) (w 0x16be15382d104fd 0x16862d083fb0bc9 0x5522d8c2830ac5 0xa922e5c6eb0f3a))) (q (q (w 0x114425842a58f06 0x156c1f7855e8ca3 0x11640cf80ca8caf 0x19d6090824110ca) (w 0x1f22346c17f0a39 0xf9430d4697873e 0xac3f646a58c3e 0x9c43718353032e)) (q (w 0xc4c36441978776 0xe2c40846ad812a 0x1a5638586948d5f 0x1b1a36ec02b0661) (w 0x8ec363c2550306 0x125c302868a8de7 0x1a2e01085ee8c0b 0x21f22bdc3530af5))))) (q (q (q (q (w 0x17d41d880f50722 0xdf41a981970606 0x1c1e2f985ed0a62 0x1a0c19d82e30515) (w 0x1a2a0c9c4450326 0x33402984630e0e 0xcee2d185bd0166 0x1a2e1b8838110bd)) (q (w 0x13c0c98131035d 0x13405980cd00a6 0x11cc2e185a908c6 0xf2a098c021079e) (w 0x190a1e5c41104ee 0x6bc07880f5103a 0x14c02781930c2e 0x2cc02683cf019a))) (q (q (w 0x11cc2d685c708c6 0x15e436347078262 0x1c6626b837d0af6 0x14f639981970a79) (w 0x15e430c84131125 0x200429e857b0e32 0x6bc0d680f50402 0x334029804f0326)) (q (w 0x11cc1e784630166 0x13602684d706fa 0x14c2e0857b0a59 0xdf402680b3019a) (w 0x8b4363404d89ae 0x152419c8221047e 0x16e405983990a56 0x11cc02685650d2a)))) (q (q (q (w 0x4c438384d706fa 0x5d412c404d8676 0x135c31d80f584a6 0x176c0f585df06fa) (w 0x8419d804d0ada 0x4c6430813a809b 0x5d6090848910fd 0x64e1dd81030e1d)) (q (w 0xcee1be83850aa9 0x180c07882f10261 0x63c22c867b035e 0x228c1ec41318242) (w 0x5d402d825c8a57 0x68409886030eae 0x4c624480ed08b2 0x14f6130825d0c05))) (q (q (w 0x1224077814b0a55 0x1a343c4414b8242 0x87430280b68a57 0xcda05bc37d09a2) (w 0x1a6c1cc841d0fa6 0x2cc2a780b70bfe 0x48401085ef0ae2 0x33210ec5f3009a)) (q (w 0x135c2824137826e 0x4c43a480cc8a93 0x134c125813f0096 0x48424484630a0a) (w 0x152419985c703ca 0x122410e81e5072a 0x1754026c04d0666 0x8761fc85e48263)))))) (q (q (q (q (q (w 0xdf426b857b0a5d 0x87610e85d8872b 0x177c01085db072a 0x14f2026c04d0262) (w 0xa5c0c987fd0626 0x67c0ef413190da 0x116443243958482 0xa0c20e822d07c2)) (q (w 0xce419b81dd047e 0x15b61cc853d8912 0x71405e84230afd 0x19fc23f8153050e) (w 0x1f4c0a940bd8172 0x20a405c844b083a 0x12c09e41538172 0x3c40e4857f0222))) (q (q (w 0x2e423f81910d72 0x1340e181e90b7a 0xa1e2eb804c83d3 0x100c0ac81ef09cd) (w 0x7242bf83db02da 0x11fc0c886b90d12 0x1fe42a544038172 0x100c2e182870ba6)) (q (w 0xf3c010812b03d2 0x4b420141e9809a 0x2e423f81910d72 0x134c385871e825b) (w 0x14b42de85d70ba6 0x7ac2bf812d0ad2 0x1340e183cf03d2 0x4b61be8694809b)))) (q (q (q (w 0x14720f4c011053d 0x7a2115c54d0456 0x9dc1ee83d905e2 0x126c24c832f0dfe) (w 0x7a61dd844908a6 0x1a12143c353106d 0xe2c36483310c12 0xa0c38a83e08847)) (q (w 0x114434d8337083a 0x1146059812b0892 0x181c16c87f5065d 0xdf423c8451095a) (w 0x114604283bd0166 0x8ac09881e90961 0xeec0b2854d0a8e 0x1074354413186fa))) (q (q (w 0x11e443687890506 0x114c3fe81e88457 0xc441e141e986fa 0x5e43ab80110276) (w 0x1e2428e817505e2 0x17541dd848910da 0x68c10a86ff050e 0x4c40f484b1095a)) (q (w 0x11442fa83bb02ca 0x13425b80850666 0x4c61cc85f306fa 0x17b40b2c3f10be9) (w 0x21430583530bf6 0x4400a825a842b 0x9de13e82770592 0x15c429e81250181))))) (q (q (q (q (w 0x85423c80b30baa 0x1340f68399116e 0x842f781310be6 0x143c17287a08263) (w 0x7b623c833703ba 0x1b2414b84570c05 0x59210ac35303f6 0x5962fd85ed0456)) (q (w 0xe640b2814b0429 0x175425b80850a9e 0x13409884b709ba 0x17ec1fe85ec8297) (w 0x65c3f741658b46 0x4c425b84dd02ca 0x4c601085ef0296 0x4840f280b30ad9))) (q (q (w 0x104c0f4414b88f2 0x59620084b109b2 0x15342ef863b0716 0x169c0f4c3330296) (w 0xd4c0cb860a842b 0x2140f4821503a6 0xf5a0cbc131009a 0xb7c42f82ef05e6)) (q (w 0x194406c80db06c6 0x88419d840100d2 0x122431380698aaa 0x8419981970bb6) (w 0x65e098804d010a 0x1c8c19e88930d8d 0x74a0f4c22101b6 0x65c26b85df0296)))) (q (q (q (w 0x7a444741318262 0x88426b84010962 0x5c411f414b8716 0x11e40f681dd0672) (w 0x88426b8164832f 0x135c07a41658716 0x175c09840f58442 0x151c09685588263)) (q (w 0x52c2f4412d8ac2 0x4b43fc864d0b3a 0x192405b85e48297 0xfe42ca86670abe) (w 0x7ac07a40b78262 0xe2c326859d02ca 0x2bc07ac12d0ff2 0x21419980b70386))) (q (q (w 0x17ba05bc04d0262 0x189c24084d100d2 0xccc05b80698c66 0x13409880850042) (w 0xd4c143860a816f 0x15642a984d106fa 0xa1c211412d8ac2 0x1c820b2c38b06a6)) (q (w 0x17b20eec623050e 0xe2c0ee84d102ca 0x4c405b812d0be6 0x3d205bc04d010a) (w 0xccc05b814b0386 0x1a40268131010a 0x4c404280210666 0x2fc287404d809a))))))) (q (q (q (q (q (q (w 0x1d1419a406989c6 0x16ea05bc23f0872 0xbb400840bf8bae 0x14043df40f585a2) (w 0x4c61408852825b 0x52e1ba83110651 0x596226845b03ad 0x3e60f380f90371)) (q (w 0x3bc164831108b9 0x28419741dd81da 0x54005801104be 0x7a620882770592) (w 0xca20f5c38b1025 0x79c0dc41ed88a6 0x85607480ed0436 0x4c61be88050261))) (q (q (w 0x6e2115c8710d49 0x79c35e810108aa 0xbdc1d7423f8436 0x10cc265428186a6) (w 0x3e420c8800850f 0xdf430384550436 0x8a611483b885bf 0x114c09880e70771)) (q (w 0x214a073c37d0452 0xdf413b81e9108a 0x44164825e8263 0x1ab404d84530346) (w 0xdf413b813110a6 0x4c61d288aa8137 0x68e23b843f0cd5 0x1a20f4c1ed0961)))) (q (q (q (w 0x10a2034c50f0176 0x72a05dc4b902e2 0x202c2ea41cb8222 0x15c02d855083db) (w 0xd8e08087ac8453 0x17621c5c3f90c45 0x19f422e43c387f2 0x120406582130336)) (q (w 0xe2c3334423892e 0x154c1fc855e8717 0x17ec1f285f68853 0x3a407786e28867) (w 0x1b4c11b88b88873 0x11461f785f4887f 0x40402644778bf6 0x104157447f903a))) (q (q (w 0x165c46344ad8572 0x1376186858a89b3 0x1b8a11fc4d7047d 0x1922273c7fd08ae) (w 0x404273450f87ca 0x1a5a2a3c5bd0bda 0x1e3415c456d874a 0x40c11485510af7)) (q (w 0x1ff4273814b0626 0xf94115835304e2 0x1364152850f06fa 0x164402b857a8b17) (w 0x139c0a583130206 0x8ac1a982710ffa 0x162c322837d054a 0x15ee02684e789b2))))) (q (q (q (q (w 0x162e22b844d1105 0x219a10ac2150ae1 0x15c609081e30912 0x7ec075828f03b9) (w 0x114c22b858b04d6 0xd4c3bc87ed089a 0x77404e865683bb 0x230c2bd836d0fde)) (q (w 0x11ac02641dd89ce 0x16140ee84e70be6 0x5e409d41d383a6 0x1bfc0aa87570cf6) (w 0x113c0ce819b0a3e 0x216c2eb85d482f3 0x8cc05e41fb847e 0xc9c22e84890baa))) (q (q (w 0x17fc0bc81fb010a 0x8542fd820f0846 0x1f2c0c9812b079e 0xf2c1be823f1112) (w 0x15ec1dd8101078e 0x139c0ee81d30b4e 0x15ec0d3823f0a8e 0x7740e9837d0b4e)) (q (w 0x1e3414b82ae817b 0x1ff40a5809704be 0x74c1be8353021a 0x11fc209857b0212) (w 0x207413880e9078a 0x139c0ee83bb017a 0xe8c1a88340817b 0x122c3988453021b)))) (q (q (q (w 0xc3c1a683408297 0x74e268846c82f3 0x77616082c50609 0x7ee24c82c10c0d) (w 0xeca107c3ef0c6d 0x794368421586e2 0x3b4077845c847f 0x224c3dc815481db)) (q (w 0xc1610f84b4851f 0x340e682e90541 0x10d406a865104aa 0x5140a4821f0312) (w 0x1fc14782a08313 0x1fe162800d01a6 0x1fc06a81f502d5 0xb1419f81891126))) (q (q (w 0x151424c87310916 0x8541a883b503ba 0xe741b884d70db2 0x3540fa84b080ff) (w 0x126403f834b018a 0xdc418a848b0db2 0x126440984d7073a 0x1264076837109ae)) (q (w 0x171203fc3150916 0x1552069c5c30042 0x146a06ac021017a 0x18f2076c0bd0042) (w 0x160428285ab07f6 0x35403f816b89ae 0x135c24c83711026 0x14140f0815080ff)))))) (q (q (q (q (q (w 0x16a41fb862881ab 0x414449825282a3 0x6263d681e10436 0x18ac28283ed0b51) (w 0x135c0c4804d017a 0x18a41f1862a8313 0x135c0c480d5009a 0x2f42be4189817a)) (q (w 0x1d342b941898312 0x754224848b00e6 0x9440c684e503ae 0x86c26b81051126) (w 0x1eac3d6802b0332 0x128c2cc81e10a8a 0x135c251859901aa 0x1f042d5402b8312))) (q (q (w 0x776146834081ab 0xd341b280a10ef1 0xbac16440a1861e 0x2841be822106f2) (w 0x16042be834d0816 0x96a050c4d70026 0xe1c3e2874f0e5e 0xd34205836501ce)) (q (w 0x35403f84d7061e 0x62401580a102a2 0x1d0442f40d580fe 0x1fc26b833b02f6) (w 0xffc30940e786a2 0x62431285a901ce 0x5e41a2884281cf 0xd341b2809b0742)))) (q (q (q (w 0x3020a8c48b061e 0x155c29c82210de6 0x1fc0a8837d09ae 0x28406a80e709ae) (w 0xae0c4807f0056 0x1fc1b180a10a91 0x1522060c02b0312 0x62401580d58b02)) (q (w 0x86c1bc82de81cf 0x284282415189ae 0x304073840b02a2 0xac0c4807f09ae) (w 0x3061f2862a8143 0x28426b857d0a09 0x3a409b402b8056 0x62c29440a181d6))) (q (q (w 0x1b8404880ab0142 0x2400788a90ad2 0x70c25185490026 0x18e2050c1e50056) (w 0x8406a40e787ca 0x5aa050c0a10056 0x772015c02b0042 0x97a06ac3a106a2)) (q (w 0x3543ed83450f9e 0x122c1a882f7051a 0x2842d341378742 0xd441d087e882a3) (w 0xe04284865282d7 0x135c1fd83f70f92 0xe0428487ee82f3 0x22fc09b817910de))))) (q (q (q (q (w 0x544050807f09ae 0x8442f402b8056 0x120c2b5407f8f86 0x64423e856e8143) (w 0x5460c88582826f 0x8520bcc3a1103d 0x120c0864189873a 0xac4118574821b)) (q (w 0xd4406486a083bb 0x200c112886e843f 0x15d426b81890466 0xd440ee85bf0056) (w 0xb0c015821f0b22 0x183c15b41dd8a4e 0x87e3c680110742 0xd440c4874f03ba))) (q (q (w 0x3241a441dd89ae 0x97a147c00f0592 0xa3c3a781dd043e 0x135c1a881890056) (w 0x7761a884d70e82 0x32210fc0150016 0xa64434428f800a 0x22b419a42c98856)) (q (w 0xdec19442df8d46 0x3ca174c8bd04ee 0x27435f40f3840a 0x177401085da8653) (w 0xcfe3868252866b 0x189a1b1c0270db5 0xf721b2c021017a 0xa4c1bcc0eb01de)))) (q (q (q (w 0x34a1c3c581090e 0x12ba069c5c5017a 0xf2e07780eb001e 0x20b2050c3a30141) (w 0xdec39f43f78706 0x3bc074871a8817 0x51c1e3841b0847 0xe1a077c0ef01d2)) (q (w 0x15e41f2858d01da 0x3c004801307f2 0xfbc0778588801f 0xdfc194400f801e) (w 0x51e243859081df 0x140a194c34d0659 0x2442df80170432 0xca604283290a36))) (q (q (w 0xf741eb817d0869 0x11361f78512865b 0x9841f2832d0b21 0x51c00782c304ba) (w 0x16920a3c4b707ca 0xafc16382c30746 0x113e0a38527001e 0x14c00b86610a21)) (q (w 0x2ac0648329019a 0x96c2d2810d0a32 0xafc16382c30bf2 0x97c12e844f0696) (w 0x51c2938483001e 0x98407686e6802f 0x5c3e1825b089a 0x3c15f82c3058e)))))))) (q (q (q (q (q (q (q (w 0x3b61ce882480a7 0xf420a3c4d10429 0x1b7210ac1bb0fc2 0x60c386402f805e) (w 0x98604381b08307 0xafe1c483770015 0xb1e24382990e51 0xbc1bd836f0015)) (q (w 0xca61168686805f 0x22621e8c3bb0c01 0x79409086d3033e 0x113e18987d0889b) (w 0xec235c0dd066d 0x213223ec1b108db 0xbf436d447f873a 0x12be13a83cd0572))) (q (q (w 0x139618980970655 0x2a273c21b1091 0x1bfa281c74f051a 0x1f2c34f85bf0dda) (w 0xeec4668767090e 0x141637d88c90352 0x142618082fb0fd5 0x1a8a263c727098d)) (q (w 0x61408745138732 0x151608b84e08a53 0xf1c1e482d906c5 0x1c3412a43638206) (w 0x119623285c88a8f 0x60e38881830e79 0x17042a4c3f90b9d 0x1faa2b7c3030ad7)))) (q (q (q (w 0x1ad22bac2f703fe 0x11bc3c9457b8466 0x1414069457d8466 0x10741ad86ca81a7) (w 0x134c24186f08a0b 0xeec0be83dc8b07 0x10c421a84870526 0x74e1d181d282fb)) (q (w 0x19e137806705c1 0x4f205dc0bb0979 0x2032137c13f0a52 0x3140ed42e1853a) (w 0xcba218c48b0342 0x14a61388313012a 0x21d22c4c0b10b75 0x1274262458b88be))) (q (q (w 0x1d8c0bf86e4898b 0x10d22c6c4970992 0xeec3e5459982fe 0xa416d827e8b3b) (w 0xb6e18b80c88053 0x120c1d183410ed2 0x180e08888a08b73 0x181624482970c39)) (q (w 0x16de33283fb0b6d 0x734120859907b1 0x66424481ab0376 0x6ec0e784ea8c0f) (w 0x5fc0ef41cf8332 0x5fe2448125036e 0x77c17881f30c0d 0x6641dd84890c02))))) (q (q (q (q (w 0xc4c22981490026 0x13ae03e8077062e 0x6640f981cd0375 0xf1c16c841a839b) (w 0x84c0d981f38792 0x5241dd81ab0eea 0x1f418b831308a6 0x73427583d88357)) (q (w 0xeec24480770356 0x1bdc38b86008357 0xeec0cc81ab08ba 0x5240a680130912) (w 0x1dd40da81f28367 0x7e40d981cf00e6 0x11740fe849b03ee 0xeec24481490356))) (q (q (w 0x202420341ab8332 0xebc2ac41b3858a 0x136c19682a9054e 0x541ae8361093a) (w 0x1dc3f1845d0366 0x6fc3cc8093012e 0xf241e382d902d2 0x4940aa81050a0e)) (q (w 0x4c0cc83bb0912 0x130c2cc41b38356 0x1cc03b81df08ba 0xf6430082f10332) (w 0x1de24483bb0366 0x4141e38169037d 0x82424c801482d3 0xaa41d785f2836b)))) (q (q (q (w 0xd842c986e70b5e 0x136c20387d90582 0x1f414f845d036a 0x1dcc0bf81e1018a) (w 0x1dc0b4815505ba 0x6cc30083d905e2 0x1c00680130356 0x1de0cc83bb0912)) (q (w 0x11c14d817f0869 0x1224093860107b2 0x15ca0d5c3bb0332 0x1dc0d5851b0042) (w 0x5fc37581be8357 0x4243b687250fc6 0x6ae0cc83bb0356 0x6ac007c00f0b29))) (q (q (w 0x106c10981548357 0x1f8c13d8169037e 0x4243b683c9078e 0x6dc075812704ba) (w 0xeec24483d907ae 0x1d7a075c0770332 0x10b412080810dd6 0x141c0d58587092e)) (q (w 0x20607581990776 0x4243db860504fd 0xb0420d86e7078e 0x122437b845d0636) (w 0x20403b81990776 0x1f8c302825a8357 0x4140b483c9005a 0x6ce03b81990776)))))) (q (q (q (q (q (w 0xeec09384a10c01 0x11e428941b581d6 0x6d42b985270a4a 0x204075841d00ee) (w 0x106a0d5c1b30356 0x4241e483c704f6 0x6cc04083bb0356 0x9743b6829e8103)) (q (w 0x10bc0bf8601008e 0x6641dd8081024a 0x20600780eb00ee 0x1442075c4390795) (w 0x6ae084851907fe 0x6d61e4870f04b5 0xf5c093825d0212 0x3ac03b83bb07b2))) (q (q (w 0x15420dbc4890102 0x6d408481cd80a6 0x5a419383c8839f 0x130c120845d020a) (w 0x11c0bf81df0942 0xeec0e781270c02 0x20407580770332 0x73a040c1b70912)) (q (w 0x1dc1dd8605070e 0x6aa075c0810666 0xeec03b81b50202 0x1872075c00f01d6) (w 0x106a0bfc489053a 0x9ec0df83c70426 0xeec12d802d0f6e 0x42400b8550805b)))) (q (q (q (w 0x6cc0aa802d0792 0x12241ee8379024a 0x5fc07580770332 0x106a00bc3bb0102) (w 0x2c18a845d0956 0xf1c3f1827b037e 0x6cc12e81090792 0x3ac03b81990912)) (q (w 0xa6414983bb02fe 0x209a016c081002e 0xb400480e90846 0x5fc07580170526) (w 0x1bd2004c3bb0102 0x2640e64017862a 0x130c0ef402d8126 0xe540aa407788ba))) (q (q (w 0x122441f82dd01fa 0x73414b85a68103 0x3a613b80808133 0x67c1e380fd0195) (w 0x1224040807705b2 0x3a418d87890776 0x3c14e80470132 0x1de0e68011024e)) (q (w 0x206250814d080d 0x14a04cc4170609 0x70408481bb033a 0x3ae007823881d3) (w 0x4260e388970391 0xa1a0a6c1e50fc9 0x8f42f584d50746 0x1a8a0a6c48b029a))))) (q (q (q (q (w 0x1a2a0b8c7f702e2 0xe7c0a341ab86fa 0x6ce11d823e828f 0x1aaa07cc21701f1) (w 0x11a410141b586a6 0x3b618a80ec836f 0x3ca0ddc4670921 0xbf42ba40f388d2)) (q (w 0x7ce02d84ae83bf 0x1aa0fbc4790a79 0x1ae037806d02ee 0x8dc44986b70f65) (w 0x1b600781210ae2 0x8343ef886b0da9 0x3c18e80850146 0x82c10a81cd00ae))) (q (q (w 0x1ac436980a90302 0xefc15282970246 0x79c00781cd00ae 0x714116824e80df) (w 0x1c040e081330172 0x1cdc0078111023a 0x4ce0f382a500da 0x1c820bbc00f0f5d)) (q (w 0x1b439b81770e76 0x840de8781054a 0x5de037800d03ce 0x6cc08e857f0cd9) (w 0x1adc0aa804b0272 0x40443183bf01f2 0x21403980930cae 0x3c037819d02ee)))) (q (q (q (w 0xb4099406f83ce 0x16c09e83bf0cae 0x79c037800501fe 0x191c0e6406f801e) (w 0x38416980730496 0x100c39b81210912 0xa9437d83cf02be 0x3c10680850256)) (q (w 0x22042d882b281c3 0x9a436d850d05fa 0x8400c805b079a 0x661de82630546) (w 0xb3406682670ac5 0x1b5423083090646 0x1c407fc0b301f3 0xc8c1668019014e))) (q (q (w 0x21436a84610612 0xc7405280e1077a 0x407f401980de 0xb34151850b00e3) (w 0x118404286d50646 0x21403840a58612 0x1d6a038c737077a 0x1434440856305c6)) (q (w 0xdac052807104d2 0x15439b83bd0bce 0x8436a8323059a 0x640f2830908c2) (w 0x66151812b010a 0x1c601080550bcd 0x1d6c00082e30a15 0x2cc052c56301f2))))))) (q (q (q (q (q (q (w 0x15439b83bd014f 0xdac19282cd0546 0xc24191812b00e2 0x3740e2407188c2) (w 0xb8c070c28b0076 0x22405c87f10d1e 0x222c1f28309011e 0x1bc15180710f16)) (q (w 0x97403d886480e3 0x22bc090852b0c0a 0x3fe00783bb10da 0xc407f80910351) (w 0x222c33083ef111a 0x142a07fc1e50e0a 0x1d6c00082e306ae 0xb34059856301f2))) (q (q (w 0x118418483250646 0x1c407f82a3077a 0x6010806f0032 0x2194169824901b1) (w 0x195c0e6807900f6 0xa940af86cf0242 0xda40f2800f0002 0x6403880ff0646)) (q (w 0x1184184802100de 0x113407d88928003 0x16c01882a5109e 0x8403881e50002) (w 0x100a000c019001e 0x6440e486b9025e 0x6605c84730122 0xb8c047808901c1)))) (q (q (q (w 0x2e42b187f100aa 0x1fc2018c5970b42 0x20d2037c5a101ba 0x10b437e8155019e) (w 0x17341ec829704ba 0x1c600784811012 0x44403881531175 0x22dc05c806f038a)) (q (w 0x5a43b6803107f6 0x232426c83bb031e 0x1fbc1de85a10032 0x21400082a30b2e) (w 0x2e404780890926 0xa8c00085970b42 0xb341b580a48063 0x118401883250646))) (q (q (w 0xef42d080b90612 0x1fbc15180210b6e 0xdac05340318002 0x1be36a8323059a) (w 0xc400488c90122 0x1fbc26c85b7077a 0xc2423080210002 0xfec2d140018546)) (q (w 0x124a018c0010bf6 0x17f2038c169031e 0xc2403740798042 0xa8c04883bd08c2) (w 0x423b800100f2 0x1e6000847680df 0x23c04480710835 0x1541e3826d010a))))) (q (q (q (q (w 0x16f40f681011112 0x4ac15183cf0776 0xa0c03c806f0062 0x10cc01080010ac6) (w 0x2212000c0b30002 0x91c27840318482 0x34002807680ab 0xaf41dd886d02ea)) (q (w 0xfe4332400d8582 0x642b5406f8c42 0x3410e83cf1112 0xccc2d3836d0456) (w 0x13541da40198002 0x7a038c0010bda 0x55c111856b0322 0x36c10081f50196))) (q (q (w 0x14542d3800f01ae 0x8ac1b683bb077a 0x1b540618085043a 0x410e830908c2) (w 0xb5c168842900e2 0xc7400c82630052 0x169c1b6822b001a 0x8743ea83330002)) (q (w 0xdb42d38333001a 0xf62006c0010456 0x6624084cb0396 0x5d4002827f0dcd) (w 0xa0c348401f8776 0x8ac006801f043a 0xc7401085a706da 0x732014c0010666)))) (q (q (q (w 0xb410840718016 0x63c0c8856b0202 0x474213836d0b4e 0xa41ee81110246) (w 0x34214801f043a 0xdb411583bb0902 0x11cc199800f0b4e 0x360008021063a)) (q (w 0xccc0ba873b0439 0x8ac1b683bb0b4e 0xb7a00fc02100de 0xe2c00f81230732) (w 0x11cc2d3822b00de 0x3400fc3090042 0x224c0eb400d8002 0x342f8402983c2))) (q (q (w 0x7bc0e3406f8bde 0x25441c407783e2 0x13c04780cc80f3 0x8405e862a809f) (w 0xb941c6407b8c72 0x1034103408985c6 0x12a4252807702ba 0x2961bf8806811f)) (q (w 0x29e188836f0ff9 0x632061c00d0c95 0x94c0b084c702e6 0x1b7a065c23d04ae) (w 0x8cc34040d78332 0x3e614882b681c3 0x15aa07fc121087d 0xa8439540d381a6)))))) (q (q (q (q (q (w 0x2cc19b411d8fd6 0x4ce13c8330825f 0xc0417d80ed0239 0x3ec42e40ed8a12) (w 0x6d4017880e823b 0x207413886e7057a 0x167c1f985c90776 0x1c4c2df402f86a6)) (q (w 0x21b405386050102 0x12241dd87890326 0x15242e0802f0df6 0x171c00685c30b9e) (w 0x12cc37d402f809a 0x2324017856b0b8a 0x3f442585be805f 0x68437d859d06c6))) (q (q (w 0x15a42d9814f08b2 0xbc25b8489079e 0x9c08340818242 0x61c0b182ab00be) (w 0x19d407e8139109e 0x17e090886d008e 0x15a401780810f0e 0x6843aa85bc820f)) (q (w 0x57c33a811d0b7e 0x15a4040805f020e 0x16f2017c121005e 0xbe464802f03ca) (w 0x17e0aa86f70ddd 0x2061a583d5099d 0x32a083c353102d 0x32e26a820d0306)))) (q (q (q (w 0x52c22a828d0299 0xbc0d4411d8e62 0x14b205fc0bf005f 0x16f433b85c70ade) (w 0xdfc2a5414b8b8e 0x171400685c30296 0xd4c2b5414b8b8e 0x171400685c30296)) (q (w 0x15aa0a5c5d30b8e 0x5362e3814b03be 0x120c2e3830301d9 0x53429685d30296) (w 0x142417d84c481db 0x53407683ad0a5a 0x52c24185c70746 0xb1426240ed8ba6))) (q (q (w 0xeec2158018829b 0x64360854a8033 0x1ba41da836908ca 0x171c1d1802f0b76) (w 0x173c2e9814b0906 0x16f200cc1a901da 0x171c2e9801909aa 0x34e06985d08033)) (q (w 0xbc2c440198032 0x141437d40198032 0x62076c0190ad6 0x2fe07685c5017e) (w 0x2fc069857b0031 0x1f0a00cc02f0b76 0xee417582d5028e 0xbe1be885506a6))))) (q (q (q (q (w 0x14e205fc13101cd 0x1f0c1cf83710cb2 0x2fe017863d017e 0x14e2069c5810d29) (w 0x804076c2550316 0x18e409b85670b56 0x64404880b101a6 0x26434c82390032)) (q (w 0xbc31280bf0702 0x18d401585dd0b02 0x2663808018805f 0x177205fc88f03d5) (w 0x4de01580d39046 0x1f0a0a5c21b0031 0x7320a7c39f074a 0xdec099415385c2))) (q (q (w 0x18fc06186308267 0x15b43f487c88187 0x5761c1837302af 0xecc1dc839d04c9) (w 0x814212415f82d6 0x3c6078844682d3 0x1f220b9c8230ccd 0xd440c4816b0e06)) (q (w 0x2f4010862e82eb 0xe9c068851682ef 0x5740af40d1893a 0x19243d4855f06a2) (w 0xecc17e856c82bb 0xd4c2af837f0772 0x19243d480010c5e 0x187c0b9815d0c7a)))) (q (q (q (w 0x1dc0b681428003 0x199a03bc1c9038e 0x50e0bb86650e76 0x19243d4840b02ad) (w 0x5761bd86ba82af 0x6fc34780250efd 0x199c247824d0402 0x1f240ab836905ee)) (q (w 0x116c18383110662 0x27c34982730266 0x3431781770cca 0x10dc0f387ee813f) (w 0x199c247824d0402 0x20f41b4836f02ae 0x27c0e6809709ca 0x5dc00686650c5e))) (q (q (w 0x27e30f80010032 0xb1c099c3e30cb5 0x6d41b786530f92 0xc5c04b84e5107a) (w 0xc84119879a812f 0x199c26b80ab0cca 0x1f24086816b0692 0xc5c23a800f0a06)) (q (w 0x5ce1b9855e82bf 0x16d20afc36902be 0x20ec10c8117026a 0x196c26b80ab071e) (w 0x5ac1a486670562 0x1f2408682f7058e 0x57c13181730a06 0x18bc18b819d001e)))))))))) (w 0x97812e 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,869256305565950005),(1,222652312633348),(4,127008962437301),(5,119860593524869),(6,15100207189),(7,163),(8,119860593524871),(10,119860593524883),(11,9335160511064878801074),(12,1474612),(14,4280027476150395764741),(15,139651399213141),(16,16979255381),(20,609124836751527081486377599138),(21,139103321989303),(22,99516339626118),(23,77380661434342226011889750),(24,631423775873361286408464285858),(38,139103724535895),(39,46731995824133),(41,80273342496881),(42,633902075648286217634152038573),(47,631419243840500862888850063522),(50,7674768869354344947848),(51,71334740861516989435453573),(52,14647246270964299276292),(53,7674773355910401163398),(54,8523265057949247512745),(55,123709421158592),(56,981897982155833478),(59,37481054114404717065183254),(60,990910679572783251),(61,139103657705574),(63,9335034403677772824780),(64,42374213577181429352227435052864430230),(68,69827377619015),(69,1031427681043259561),(71,170161456581016521174309415412793480740886),(75,2509134680340570322422275278499082272156549175),(76,869298643609600052),(77,5192923325414011220623765154676916),(79,557138306793727070060484821047),(80,1148557009174143191),(82,8302007727800288780421),(83,1031448024424554697),(84,130857387475110),(87,1572937),(91,4990044759106894469259077324824638),(93,906210496653208166023113195598),(94,16980287575),(95,633901772789732092961577214100),(96,126458065199188),(97,138552828133500),(101,631423777275354368957530521757),(104,5172559208745083154613084496306308),(105,963870384338944053),(106,9076811512392852299977),(107,7932928714644005372054),(111,3320765255823988736044),(112,572022030170775574),(113,1835049),(114,1031445275377049801),(115,126458199416918),(116,69217939977471082215030897),(117,140200686117036),(118,77379148531099009174282326),(119,1013428127954018461),(120,90719708962869),(121,562979093835259945),(122,1076480171736342663),(123,88255274563518880117227524),(124,7969930302377962832007),(127,8523265057949247414408),(131,8449622212787215868052),(132,727944410174865749708068012038),(133,810742502202318980),(134,9408852905719624179910),(135,1026919682631049348),(140,10847144907794660253702),(142,77077323003650212942504105),(148,74357461319984127709347974),(150,33854018585804027250196524),(151,6308945990),(152,1148557008704381135),(153,15435956325),(155,76472860089334896251289653),(161,139645493633079),(163,1148557008301678808),(165,139101174472756),(166,9445881518899636977883),(167,9408852910117939150934),(168,30240126844950),(169,69823436044574056038678660),(170,102266259734690),(171,77077064753743378242871408),(173,4280135550448905371693),(174,8302007727800557576340),(178,950363987329343654),(180,2576175538225075417860921459425333),(181,1153045214095073481),(184,4686036009553142407215),(186,77380587521265691363082352),(188,9445746394417134690449),(189,1013430876867518665),(190,9372022475663905243337),(191,1040455773166428295),(196,9445872500154771898583),(203,314470623664994976676645617668),(209,4685981958111276752969),(210,100067639189659),(213,1139534415615606868),(216,30829305680793252013326340),(217,869295345141883030),(218,1013427028241260745),(219,68726724976693),(221,68726725238869),(226,34088551759894),(230,9798992004),(231,69219342060625074274320518),(232,1040457422434017446),(233,9408979014756534509774),(234,855785096552431766),(238,628950012817067022547109953668),(244,77380587498748243787415740),(249,623990999105012317271488798853),(251,571983915489803958286568579094),(253,1153060608130384091),(255,1040455223679312073),(263,125358687789142),(270,13423263798),(271,5152358504997523792227912499404993),(274,1139534413736353961),(275,1153060607526084765),(276,905316443633033328),(277,1884360),(289,77380661335251488196714671),(303,950348591616016516),(304,252555787978608090124245843972),(311,564558995374142371189595635844),(315,1031444175731146949),(319,954875284611965060),(320,77379554490089514330611913),(327,100065692762245),(335,963883583378350214),(338,1884388),(349,224306412503116),(351,995412629462950021),(353,932334193106534532),(355,8523409190731657134287),(356,1148544913740849359),(359,563017029335531597),(365,968389930576437382),(366,1148544913941913775),(372,4645228938148338070026940875079752),(373,1153045214430691535),(389,7919591511),(396,1148538315932745878),(404,860252403705225238),(410,1139528367697477686),(411,51682885550102),(413,139103322218580),(414,108313439240333),(415,77378373754333815016538269),(417,999917878962077846),(418,999917878961954963),(419,534855084039827981211637301380),(420,1013428127551529110),(428,9224480049372071608498),(429,1071983720276877513),(431,1153045214363582619),(434,16980377687),(438,1867976),(457,563017031214342189),(469,5192925800084979504328948749828302),(480,37783212016544552132837412),(481,109963377516598),(488,1040457421293019302),(489,619042261483807790925434208406),(493,32989040254996),(495,9076770979995400183955),(507,8302034751047589240989),(512,1139540463197888669),(513,3763527634444456624148),(514,1013431426019229853),(517,9445746394417000456393),(519,37783101318059662709833774),(524,130307430383788),(525,138554371571884),(532,1638556),(536,968375087236694163),(537,1884352),(541,46733271162933),(542,531454996156563478),(544,1148557008301424797),(549,572017629976780822),(551,972894630655205523),(552,15302393969),(565,47833453944854),(566,391847804814934023),(571,1867968),(574,2069021200181584978961069907263492),(575,9076811514592278274198),(586,69826907979835),(598,972891882211803271),(607,959372835784401053),(608,1040453574143418569),(613,1153061708313116862),(614,9408852905719019782279),(620,1884328),(622,64877494984723),(623,213856219611140),(624,8523276326),(625,218254266122244),(626,990910679572979859),(627,1067465274826399925),(628,224851335888900),(630,1013429776953188485),(633,3186983),(635,277332120254906584634660798468),(636,8523395679932775022793),(637,217707194990636),(638,216060075294796),(639,222105241501740),(640,224854020571180),(641,8043748802220925706402),(647,1835111),(648,756685010740740136),(650,1638441),(651,7933005284632488460420),(654,9371986446864738533545),(655,105562915258500),(657,9445881522749269713084),(660,8449599694788474675347),(665,8523251547150365327510),(674,69825901027369),(675,77378373754329416970027165),(691,32988906012692),(697,963850593599782998),(699,16980353216),(702,8523595831),(705,631425893818038048723517841570),(709,69827377856572),(710,77380661434359819607441570),(711,7859209291242790887558),(712,1035908187637710950),(717,14362787959),(722,123159933731020),(723,1638568),(732,77077323008161509486805126),(741,77380587498728999716487330),(747,8523538487),(764,119860593524928),(769,1108012517093662759),(770,1040455772226904199),(774,69824827285557),(775,999917878961578119),(776,8449437547607555735699),(790,9408695262138332397718),(808,1153060608063275196),(816,9408852893623184072861),(817,1144034165945630846),(822,15436529718),(823,6936804533563372576901),(824,572025880072405054),(825,69827377741879),(827,9408852908468805959873),(828,9408812373322977894601),(833,51682885394454),(835,531458844581601302),(836,47832917008437),(844,1148557007965921461),(845,8523726935),(846,68311392817365298662785064),(848,8523368657784919367830),(849,572025880072536158),(851,1031442526463664276),(855,9445872506201683009693),(857,1148557008301686972),(858,69827377872958),(860,30240126828564),(862,9445872513898734166197),(865,9445881521098123124919),(866,116558701961237),(867,633901772789642017670159417489),(870,7969952819276588228755),(875,950360688727212182),(876,1139534415481462938),(882,9445881522749001547998),(883,1135033015347019972),(892,1153027620096827559),(897,9445872500154570481852),(900,887272903971323924),(901,9408979015304142626978),(902,869298643609600157),(903,1031448573777313925),(912,17047519358),(913,1067474069576982676),(918,9076838540038265684103),(919,972895730301067411),(920,9408965501208202059959),(923,15302311990),(924,15302459505),(928,9445872500154570481865),(929,9445746396066469306525),(931,1144052858179518559),(933,8523251547150365376687),(936,122608365330557),(937,69827377684542),(938,9408708773487305965734),(939,1108012517093875847),(942,572025879736934494),(944,1022420481855627428),(948,9408852906269715513494),(950,1031448572972146821),(951,1867817),(952,8449437547608159789189),(955,8523368653936024158343),(958,66498890031625530464845957),(962,8523538514),(966,1013429776953188487),(967,1112492474403037317),(968,64875347238962),(970,64875347238931),(971,9445881522747390746814),(979,9076667383459068944534),(980,141304358510704),(983,9408852893623049855138),(986,990910129817288852),(989,64874877435942),(993,981902380337037398),(994,7969961829224622252167),(995,8523368657784785150088),(996,119860593524848),(998,7969925795479599325320),(999,972891882211819653),(1003,7969916788280344584325),(1005,8191327264457543311495),(1006,69823657410009289765077124),(1009,8449626715836416032917),(1011,1148538315999994054),(1015,1867944),(1020,1148557007496159389),(1022,8449622216635707965641),(1026,990910679573217413),(1027,8117540287063193264261),(1028,1148544913740783817),(1035,8449581680390569533588),(1036,46732801130504),(1037,105011279749170),(1038,1040457422299799716),(1040,64875347238965),(1041,8523276341),(1047,572025879736934462),(1048,572025879736934455),(1056,9408852908469007327386),(1059,91817140215858),(1064,7932955736241568268438),(1067,995359295028215876),(1068,828762948898160788),(1072,139654017433777),(1074,8523251547150365376678),(1079,981897982156013608),(1091,123157382602773),(1093,98963563388949),(1097,869299743725289634),(1100,8523251547150365376681),(1102,224855832305670),(1104,1108012517094113391),(1106,572022031244574771),(1112,1148557007965921437),(1120,15302656113),(1121,1868000),(1128,9372054001961546399910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724649,get4 s2724649 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724649 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xe741d883030a81 0x25e04b817b0f92 0x12f41c883f70abd 0x13543338233091e) (w 0x157a09ac66508ea 0xbf409a83b90706 0x86c26b8174826b 0x25c016855e82bf)) (q (w 0x1f2204bc15f026a 0x1e3a0b9c74302d6 0xfb410c85b503ce 0x7fc23f865b0abe) (w 0x32409a83490016 0x18f40af8097039a 0x400c81c3013e 0x7427440978c3e))) (q (q (w 0xe5c16782bb113a 0x71c33984450736 0x199c119848f0f2a 0x18bc09a817309aa) (w 0x199422f847501de 0x642af80b102be 0xdbc420401d8066 0x27e3d4815706be)) (q (w 0x18f4006862f0286 0x187c0008097003a 0x18f4006862e8003 0x187c000835106a6) (w 0x1b415240018c92 0x1b60d081cc803b 0x1fba04bc0e50549 0x157a00ec1e1003a)))) (q (q (q (w 0x18bc1a980a5814a 0xf8c32940c9801a 0x3cc3fe812d01df 0x1a0c0b883070112) (w 0x1a6c24a8339066e 0x27c33380b30732 0x199400c855f06fe 0xd4c23985e50056)) (q (w 0x157a04fc00d0c5e 0x3ce006862f097e 0xfe024803f0561 0x1262f280f3013d) (w 0x196c1bd80e501dd 0x1cbc350847f0a06 0x122c1a8800f018a 0xd44052409f861e))) (q (q (w 0xc3c3e2809f039a 0x6ec0b4409f86a2 0x1024351858b036e 0xfdc1c180670722) (w 0x11c417e82cb0abe 0x6643b8855e80cf 0x19c33340a583c2 0xbf41a883830cee)) (q (w 0x196c05280190abe 0x19e317802b0cca 0xbf403382930f9d 0x1642a0406786a2) (w 0x1f2428182f70562 0x3be13a8351001e 0x1504181806100d5 0x6440c804b0abe))))) (q (q (q (q (w 0xb1423f80ab014a 0x122c1a8806701de 0x194a002c0050c5e 0x27c00280678266) (w 0x5ec1838856800b 0xac43e4826301aa 0x150418180590fae 0x117c00281ff0526)) (q (w 0x122c1a8802b0cca 0x732002c09f0c5e 0x1362052c0c7018a 0xd4409583170d42) (w 0xfc445870881df 0x12f411688510f4e 0x199c1c8846f091e 0x13343ed845b060e))) (q (q (w 0xbf407781cd0f8a 0x2941a4847f0f92 0x122c04f862f000a 0x117c024863d06a2) (w 0x162f2802b0cca 0x6841a2875103b1 0x199c1a38295039a 0x4741a8848b014a)) (q (w 0xfe0f2802b0cca 0x8b411e87530ccd 0x2542af40498cca 0x157a041c3130106) (w 0x20c03a832b06fe 0x47c0e681a10626 0x18bc1a981e503aa 0xfc31e8049001a)))) (q (q (q (w 0x205c15240758056 0x68403e80731132 0x34317835303ca 0xac01f863d0092) (w 0x9ba03ac5b500ea 0x18bc25f837f0ffa 0x12408f8165001a 0x794015803f0c7a)) (q (w 0x1d40e682290abe 0x7cc033403f8b6a 0x12601581e506a2 0x18f2033c1e501fd) (w 0x16c03380490192 0x179400285b5007e 0x630f80010c92 0x1614683a105e9))) (q (q (w 0xfe320800d0c65 0x1262ab800d0aa9 0x314397847f0a05 0x572033c48b06a2) (w 0x12fc00c407586a6 0x8e01182c280fb 0x2a041c3650c69 0xc041dc400b84f6)) (q (w 0x27e0528152812b 0x27c02981270dad 0x1884026861480a7 0x2a407a82b6813f) (w 0x1d5c3bb40a9856a 0x3be27687ce8193 0x3ce17e82f70bf1 0xf601e80450151)))))) (q (q (q (q (q (w 0x4600a801100e1 0x101404a874302f2 0x126403f404582f2 0x10ac1d486e480e3) (w 0x2a63f38010812b 0x3d631b83c10c79 0x4207fc2fd0021 0x56c253411d873e)) (q (w 0x1e2096c469040a 0x1e3407c407986fe 0x120c0a640f98022 0x4d610c80188267) (w 0x41608282170371 0x20820a1c37503f5 0x10ec00c414d845a 0x3320a9c2010432))) (q (q (w 0x169a028c051011a 0x29c437415786a6 0x169c3f782fd05ee 0x1444272810a82b7) (w 0x1b9c012841506f6 0x20741dd82b9078a 0x1fbc26c815b04e2 0x7fc077402586a6)) (q (w 0x9601285a68217 0x6204ec09d0031 0x6ac34c415d833a 0x175c3198131009a) (w 0x5a60dc801882bf 0x620b9c2170031 0x19bc00c41758382 0x24e049801882ef)))) (q (q (q (w 0x620bcc1e70031 0x66400c418383c6 0x6360cd8018830f 0x43a080c1010031) (w 0x69c0d2410f834e 0x6663b080188327 0x620cdc6110031 0x1af400c419d8d32)) (q (w 0x6a63b88018834b 0x620d5c8590031 0x163c00c41b7844e 0x6ee0d388868373) (w 0x62045c08b0031 0x89400c41bd8f5e 0x7063b68018837f 0x62026c1a70099))) (q (q (w 0x69c04d41c98b96 0x72e27380188137 0x620ebc44f0031 0xb400c41cf839e) (w 0x3a60748018805b 0x62004c0090031 0x35c00c40298052 0x7600e801881af)) (q (w 0x6204fc1a7013d 0x1c42584019820a 0xe14024407185d6 0xac4118334820b) (w 0x69c017803e834f 0xf8431c402f89ae 0xed417782f307d2 0x1fc0e482f70df2))))) (q (q (q (q (w 0x16ac2c084110826 0x52c32884b5037e 0x135c0d284990892 0xe4445084b880ff) (w 0x72417e86f9076a 0x52c32884b50832 0x135c0d2848d0892 0x69c0a28054834f)) (q (w 0x18f403f83e90c72 0x16ac25a849b007e 0x6fc0a581a5033a 0x166c26b8581005e) (w 0x1c2017c1050056 0x135c0a583550e06 0x53c09b803e80ab 0xbc02a84d70766))) (q (q (w 0x1560178355020a 0x135c02a83550e05 0x884024402f805e 0xfbc000402f805e) (w 0x206c076405587ea 0x804069803f09aa 0x166c2ee81910876 0xc7c07a40718c4a)) (q (w 0x15cc01680cd0336 0x56408c8033006a 0x23c06f84f5094e 0x20bc1cb84fd081e) (w 0x1240a981770c7a 0x110c2228195059e 0x71c0e2816f05ce 0x166c2ee84bb0ce2)))) (q (q (q (w 0x5e4095862508c2 0x1c40de803f091e 0x8cc01780c30b02 0x1c40de803f0bba) (w 0xce2ee80b10b02 0x18f401983fb0b55 0x1c605885dc8067 0x2ac09f804b1031)) (q (w 0xcc0c081b30236 0x374417407f8c4a 0x18dc28e86390eba 0x198403f803f00aa) (w 0xcc1fd85ab03ca 0xbe01780c30092 0xfbc31b800901cd 0xbe31e8033005e))) (q (q (w 0xfe1bb83890021 0xe8c2dc860f01f1 0x74c17882bd0312 0x15605084d106a2) (w 0x1f1a03fc2f701fd 0x7fc099408f86a2 0x34e1d183b700fe 0x6e40e78457102d)) (q (w 0x75c15782b90082 0xd0422b88088083 0x19e206ec293090e 0x25a06fc30f069e) (w 0x122c1a883df0526 0x4e009806700ea 0x73418783511009 0x4c1a8830f0f8a))))))) (q (q (q (q (q (q (w 0x1d60ff80968027 0x1ad42fb81dd0cb9 0x10c0028233083a 0x178c19580730b22) (w 0xb1c146865f0efa 0xd4406f834905ee 0x42002c013061e 0xc3c0da800500ea)) (q (w 0x3941e782a4800b 0x1a9c1524005800a 0x541a482c700e6 0xdec1b7830f06a2) (w 0x183c0114013800a 0xc3c13888170562 0x8e00085fa802b 0xb1c00780150549))) (q (q (w 0x4403f85030742 0xdbc1878351001e 0x16009800506f6 0x18aa009c5d70c49) (w 0x5ea00ac62502be 0x11403584db0aee 0x153c298806100b2 0x12dc2f981ff01e6)) (q (w 0x10e06380c50a3e 0xd6a022c0af0bd9 0x11dc2f6805982fa 0xe8c1d085fb07f2) (w 0xd44021834280c3 0x18405785ed0526 0x2943eb85308087 0x7fc06e87690bf2)))) (q (q (q (w 0x1842f6829306a2 0x17ec1fc80430bfe 0x18605980708087 0x12b2035c0050b4d) (w 0x169c3f7815b04e2 0x1ac2d580bd004a 0xeba012c5ad02ae 0x342d6406b80fe)) (q (w 0x9b403340718b56 0x32415785110252 0x7fc1a8807f01de 0xa4c24383bb0aca) (w 0x1c426c85a70b5a 0x963f780250b52 0xe8c268814700d5 0x10ac008406786a2))) (q (q (w 0x19c05080550702 0x1ae403b856680ab 0x198a033c1910162 0xd440c4816b0e82) (w 0x70c1a8818900aa 0x2f4319405589ae 0x1ae02a86410042 0x1c618e8021005d)) (q (w 0x70c01987f90aad 0x80436283da8067 0x1ce359819d1162 0x1cc02a80710675) (w 0x1540358033017a 0xebc1c8857d0067 0x135c17e83510702 0xd440c4821e80ab))))) (q (q (q (q (w 0x1c147406b89ae 0x1540b5806a800f 0x15601984b709ae 0xba035c4d702d5) (w 0x1ce02a80330bae 0xa041c8806101c1 0x11ec0e180bd0f86 0x69424c80550066)) (q (w 0xdf40a581e904d6 0x1d6039835309ae 0x1de1be84d705d5 0x26a04bc07306a6) (w 0xeaa050c353014e 0xdf426b814300fe 0x135c04b80a106a6 0x1cc02a8033096e))) (q (q (w 0x2f42ab403380ea 0x166c251806680ab 0x1ce03b834d0386 0x3c03083290d8d) (w 0x88439180db067a 0x21402a80bf0d5e 0x1dc1a6859b00e6 0x15626b837d0386)) (q (w 0x1b1431982210881 0x11d425180671046 0x244033405580aa 0x15623a84a300aa) (w 0x125c1d1858306d9 0x18542bc88230c46 0xdb2010c0330042 0xc3c1a6818905d2)))) (q (q (q (w 0x18626b80bd0c2a 0xcc03080210c25 0x64c00b402180aa 0x100421440178db2) (w 0x121c00b80110822 0x70c1b6822b0776 0x5200bc0550066 0x841f5801700e2)) (q (w 0x5e05e863c802b 0xd340c4809b06d9 0x135c1fc8015002e 0x6fc01080550066) (w 0x9200ac0330b4e 0x2d426f40178116 0xd40844021815a 0x13cc010843d1032))) (q (q (w 0x8623a80f709de 0x177c2ed800d0bb9 0xd6149810c8067 0x1772010c1910041) (w 0x9202ac0150056 0x4d40ba40618282 0x1c6080802480cf 0x1e2039c13d0049)) (q (w 0x125c291407586a6 0x177405e833480ef 0x22e1a9840a80f3 0x34a04ac4810129) (w 0x11e40b8409786a2 0xa60c380288137 0x14a040c4810101 0x6140124053814a)))))) (q (q (q (q (q (w 0x2b607d80248143 0x9205ac1810049 0x79401240bd8316 0x3160bc8024817f) (w 0x9202ec05d0049 0x60c012405780ae 0x37608d802481a7 0x92070c1230049)) (q (w 0x3f401240e58242 0x3b6081802481cf 0x9202dc05b0049 0x4e401240f3823e) (w 0x3de09f802481eb 0xaba012c13b0049 0xf2207cc35100fe 0x3941ee40fb80e2))) (q (q (w 0x3c607883c881fb 0x1c3207ec48901f9 0x1440d840ff81ba 0x6ba01dc03b050a) (w 0x6e04680cd0036 0x1cc43280ad1125 0x2fc3aa4051817e 0x11c29940ad81ca)) (q (w 0x3f444980bf053e 0x19e04e8066808f 0x49c0aa80cf0399 0xff40cb409d824a) (w 0xe640fb40cf8732 0x68c32e41018166 0x199431087470c7e 0x9f4031809c8207)))) (q (q (q (w 0xf8429a80db01b2 0x3341dd8085065e 0x154c01b86190912 0xda430985d90c36) (w 0x1a427183ef0402 0xa0c00d858b094a 0x13743418307081e 0x2cc3c2830b025e)) (q (w 0x183400f800f08c6 0x1a8c210841d0eba 0x123c1c9809b09f6 0x11bc1cc8495096e) (w 0xccc026807a80c7 0x2fc0728100809b 0x18842f38103019e 0x107c00d804d0bfa))) (q (q (w 0x18c059869b0d06 0x12dc23183990c1a 0x116405b40638666 0x2ac0ea81db045a) (w 0x1a624480e503ee 0x73204dc0ed01e9 0x5f417680c90f9e 0xa4c243835b0776)) (q (w 0xdc01c80cc813b 0xe615f8806806f 0xe43f3837701a1 0x3b438740b781be) (w 0x22943c840c98776 0x67c02840cd8466 0x28405a810f02aa 0x14607280f700e6))))) (q (q (q (q (w 0x552039c0710355 0x3941ec40cf816a 0xc6242803081a3 0x191206cc0e507a1) (w 0x6dc2ac40db8a1e 0x8b42ef84750d0e 0xc643cb86c30156 0x3d60418497074e)) (q (w 0xa4c07a80770b49 0x16143858083012a 0x26406e802880ef 0xdc4008402982e6) (w 0xac2f140958702 0x5401585d881bb 0x5401585da81eb 0x31400c41018bde))) (q (q (w 0x26405082508033 0x132c24f842d02aa 0x95a04cc0c50992 0x90c0cf81550142) (w 0x8f400780bf015a 0xecc1b7807e8207 0x472082c353076e 0x22e0458105074a)) (q (w 0x4160b1816700c1 0x34c07980c701ad 0x25604a858c818f 0x35e05080eb04a5) (w 0x3aa065c0bf0195 0x35c12c40f38142 0x35e06284d5026a 0x95424f80a1019d)))) (q (q (q (w 0x10ec100814d0992 0x41420d40cf88ea 0x3ec1e3826d055a 0xf9432240fb80e2) (w 0x3404b802e8213 0x10cc11580db09aa 0x43e05e824e821b 0x17408780ff01ed)) (q (w 0xba07bc0bf017a 0x434060402f801a 0x8ac15184330002 0x95c05a833e81ff) (w 0x466058801a821b 0x185c08dc3f90c91 0xc5c01e825e823b 0xa4c01a876901de))) (q (q (w 0x1bc01ac35103fe 0x3fc00780450be6 0x6b4100810e807b 0x2b40c781bb0a76) (w 0x3fc2ef823d017e 0x82022c03d08c2 0x192430b83f10232 0x3fc1e780450322)) (q (w 0x116407e402188c2 0x211c0e8410f815a 0x43c2ef819108ea 0xa8c00088c10526) (w 0x8601e80ff0042 0x1140dd84030c69 0x8607f83cf0042 0x11605684550e61)))))))) (q (q (q (q (q (q (q (w 0x11426a80970439 0x3fc01e8021005e 0x120426a83a3019e 0xf4010802f001e) (w 0x16c0e6402181fe 0x72c0ba409780ae 0xf1c1e487e305b2 0x33e06283bb00e2)) (q (w 0x3ec40482d90151 0xeec03883c70792 0xfe430b40a98526 0x192c269807681f7) (w 0x1de08e80ff0be6 0x1dc25180a91185 0x842f980c5023a 0x57404b407781fe))) (q (q (w 0xb6420d8019020a 0xeec03883c70792 0x20c46180cf018a 0x1dc2f9802101fe) (w 0x134409880948033 0x20203bc3a30902 0xc540128245000e 0x5140a48163093a)) (q (w 0x106c13f80270016 0xf1c1e482c905b2 0xe8c1dd800900e2 0x8400c8077006a) (w 0xdb2003c00f01fe 0x3fc00c8007006a 0x1e00c806f001e 0x3ac050817304b1)))) (q (q (q (w 0x135401783a30132 0x8400c8007018a 0x1e07f8481001e 0x114021400b8c4e) (w 0x12200cc0ff0016 0x135411e80bf021a 0x1c00780190bde 0x10b42a340198016)) (q (w 0x14dc11680bd0996 0x1c07f800f1042 0x17bc00584d508ea 0x176c2aa800b0746) (w 0x11f2010c0070032 0x234043815102da 0x9634484030172 0x642ed80210c4a))) (q (q (w 0x6600380ff079e 0x2c2f780d70aa9 0xfec003c019000e 0x3401785f08017) (w 0x18f400686488033 0x9e02185d48043 0x2016c02d01d1 0x1c005803d07fe)) (q (w 0x1e09a802c8003 0x2e2f3823d0bf9 0x8ac000800501b5 0x16c0768060805b) (w 0x9dc07887b4806b 0xd9c0c98358807b 0xc3c241803d093a 0x10a201ec3bb0002))))) (q (q (q (q (w 0xb2410e803d007e 0xb4260836d0776 0xa74036403d8002 0x120c052834b0c5a) (w 0x6841e9404381ca 0x5fc1ec81cd0986 0x3241dd80a50086 0x120c01e80e506da)) (q (w 0x401684c1061e 0x734070872c807b 0x9dc24e835902ba 0x1c41dd82c90792) (w 0x130401e836d0192 0x41878483005a 0x145c3668502805b 0x37c1a78039016e))) (q (q (w 0x38c0164039801e 0x1428a802c807b 0x46a016c001007a 0xac201ec02d0746) (w 0xe602e82ff0072 0x10e01683a301c5 0xd3c2ac80390a75 0x44000804304d6)) (q (w 0xf430b83a9074e 0x182016c02d0746 0x1f34008403981ce 0x26a01ec00f0a06) (w 0xf6414c81cd10c2 0x39407e817f0862 0x32a021c48b0776 0x3c0aa4045801e)))) (q (q (q (w 0x16e00787dc8093 0x17a037c00f1125 0x3c020405f801e 0x11e00780468083) (w 0x3da03bc00f0219 0x3c0284081801e 0xa6007802880a3 0x42a007c00f0061)) (q (w 0x10bc02340318526 0x39446883d9028a 0x1b2023c3bb0912 0x8ec05a874b006a) (w 0x3941dd860511a2 0x25c02840358912 0x2b40d08051817e 0x20e1dd80d080db))) (q (q (w 0x22a02fc0e700bd 0xbe4008408b89aa 0x20e24480828023 0x10e02380bf0085) (w 0x8ac1b6821d0bf6 0x1972023c2a307f2 0x9c2fb407b80f6 0x15602a85f0804f)) (q (w 0x18fa046c1010c61 0xac2f4405580aa 0x13540814095802a 0x1162428044812f) (w 0x199c411802d008d 0x11e1ff83f9005a 0x2fc333839900d1 0x100c04cc5e5012e)))))) (q (q (q (q (q (w 0x11aa04dc4730cb6 0x1a240a8816d0076 0x26404d80870172 0x46c2fd84730cb6) (w 0xffc1fc80470c7a 0xb431c403b87d6 0xb431f40478cbe 0xb42f840878cd2)) (q (w 0xb432640998bfe 0x1e42f3409b8c6a 0x190c015865480f3 0x15602a86348057) (w 0x142046c08d0c4d 0x1fc04740a18862 0x14a40e640a583fe 0xb433340a98192))) (q (q (w 0x5406e40ad8c7a 0x5632e85f70c8a 0x188430b80f50bd9 0x11dc0158736816f) (w 0x1a7403585de8057 0xeec1ad817d01b2 0xb41f788230056 0xae01180b70526)) (q (w 0xc1c40c80ab0d41 0x98c04783250096 0x23407c807f0122 0x192c1a8800503fe) (w 0x2dc14984630056 0x26200ac03b002a 0x54043864d012a 0x18140544015805a)))) (q (q (q (w 0x5402a402b8776 0x2fc3a38068802b 0x11cc2fe85d700f2 0x12e199807b096e) (w 0x2072012c0250029 0x5941dd82dd00be 0x2c07280bf00da 0x30c2fe802500f2)) (q (w 0x1ec04f804b0cd2 0x54026803b0666 0xac404803e8017 0xb7402440158776) (w 0x39405f806d001e 0x4617f8010801f 0x9601d83fb0045 0xf94011400b8016))) (q (q (w 0x2e005803b0057 0x188c32680050c65 0xb43114005805a 0xb42ab403f8c2a) (w 0x744050402d8ac2 0x2072025c0bf01ca 0x3e007806d01ce 0x2f402e801100c9)) (q (w 0x13600086328023 0x15623186830035 0x177431b80bf0069 0x177c007800080bf) (w 0x191430b85f30c9a 0x17640228552801f 0x177a032c5ed0c46 0x185c2f986350096))))) (q (q (q (q (w 0x10c39c404b8c8a 0x12dc30d85ed0bb2 0x17e02f86388087 0x7fc02e80110079) (w 0xd442f1854d0a5e 0x20401c806e8023 0x193c29f80bd00ba 0x14a01cc0bf0aba)) (q (w 0x7fc14980ef0e5e 0xd4400880bf0072 0x9c2f8401180be 0x12c02183ef0022) (w 0x8c01d84b71046 0x4601d802b0076 0x14026808b0c81 0x1604d803b007e))) (q (q (w 0x1fc2a1805d011d 0xc74000802f03fe 0xec01f809b000a 0xac02340058132) (w 0x1601d8011000a 0x19142ef80830c85 0xcc08385e08023 0x2fc0348038804f)) (q (w 0x17dc04185f48057 0x18c00880270056 0xdc05d808507de 0x22429080030512) (w 0x1074096850109fe 0x8bc11a812f00aa 0x1a6c2228307061a 0x1e143a983990bae)))) (q (q (q (w 0x11cc0598333091e 0x4604585e88007 0xd42b0807500a1 0x9e05f804d012e) (w 0x9c32f80450ab9 0x11da008c04d0022 0x17fc2ea854f002a 0x3402680110bee)) (q (w 0xc1f2800f00ca 0x3e059846c8007 0x3c1f282610805 0x1a243dd801b0462) (w 0x2cc23180030322 0xec002802308e6 0x352001c0250016 0x121c02c809d062e))) (q (q (w 0x107c066400586a2 0x122007c46f0017 0x2c3224011816a 0x560cc83c68017) (w 0x29c1a9807f0081 0x19a00dc00304e2 0x36a012c003018a 0x3ec0018071103a)) (q (w 0x942af40278c92 0xae00180710bf6 0xfe42f680250aa5 0x1c4013802b0036) (w 0xffc011401b8006 0x5200dc01b07f6 0x1c40308161020a 0x63403080110006))))))) (q (q (q (q (q (w 0x4d4003816900ae 0x1e00180c500e2 0x5d2008c00302d1 0xc0ae40158006) (w 0x9e0018186804b 0x662015c0030295 0xc0d4402f8006 0xde00181c0806b)) (q (w 0x72004c0030011 0xc03e401d8006 0xee00180928073 0x1c201ec0030269) (w 0xc06240418006 0x11600180d28087 0x1ca00bc003002d 0xc06340478006))) (q (q (w 0xa600180288093 0x13da001c003019d 0x1e5408a81130736 0x13842be804f0896) (w 0x12e2a280b10466 0x6c15180030455 0x11ec2fd80230096 0xccc056801b0c5e)) (q (w 0x12c006863c8097 0x179400d86490c5e 0x1c01b80a28097 0xc00540378036) (w 0x540088025006e 0x17cc0158043005e 0x6c23d804b0082 0x45c0e886448017)))) (q (q (q (w 0x2c00ac4e10222 0xff430b40258c96 0x2c02580250057 0x1c2ac400b8c96) (w 0xbe02580258be6 0x17cc00188310c89 0xbc025800b0036 0x12c01580150017)) (q (w 0x9400f400b8016 0x2c31a8627096e 0x12c1fd804b0036 0x3e007804a8017) (w 0x15740c7803d0021 0x8cc021847b0f22 0x3e020800f0bee 0x11ec066860309c1))) (q (q (w 0x3e00783bb090e 0x3c008c3fb0095 0x6400d8012801f 0x2e007800b0036) (w 0xfc2ff80070059 0x2c025801b0002 0x4006864c800f 0x6c005804d000e)) (q (w 0xc1f3865e800f 0x6c02580010bfe 0xe00580070546 0xf403b80f304b1) (w 0x44001400789aa 0x4002866c8007 0x600d80030bbe 0x400183c30095))))) (q (q (q (q (w 0x600d80030066 0x9c01a803b0399 0xe0008045008e 0x153a002c01b0c5d) (w 0x122c02480290006 0x84001c001002e 0x240604005800a 0x2e00d80050002)) (q (w 0x1400080090211 0x2c001801b0032 0x2432d83ed0007 0xfec00140018002) (w 0xe46180018002 0x15f2002c0010ca5 0x183c16d40098722 0x12005c4f900b6))) (q (q (w 0xfbc002c02307ea 0x461f28004801f 0x29401880090015 0x42f0800306a2) (w 0x44002864f0e72 0x17d2004c00f0002 0xfbc0008009003a 0x4002820f000a)) (q (w 0x242eb85e08013 0x1600283ef0002 0x17d431480390ab5 0x140048003001a) (w 0x4390800f0002 0xc00386488007 0x8c057855f0086 0x140008450800b)))) (q (w 0xc00388c08013 0x156a001c0010086 0x2400183ef0002 0x876f000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h44 h52 h53 h60 h64 h76 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u14 := (R u16 (R u15 (R u12 Z778 12) 15) 16)
  have u8 := (R u16 (R u15 (R u12 Z782 12) 15) 16)
  have u32 := (R u16 (R u15 (R u12 Z783 12) 15) 16)
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2724649 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1500,(R u101 (R u85 Z2736 85) 101),Z4080⟩,⟨(R u65 Z450 65),Z1761,(R u121 Z3036 121),(R u65 Z450 65)⟩,⟨Z924,Z2052,Z3525,Z924⟩,⟨Z1213,Z2369,Z3998,Z1213⟩⟩,⟨⟨(R u1 Z45 1),Z1542,Z2814,Z4112⟩,⟨(R Z506 u76 76),Z1814,Z3155,(R Z506 u76 76)⟩,⟨Z971,(R (R Z2138 u44 44) u170 170),Z3825,Z971⟩,⟨(R u121 Z1277 121),Z2413,Z4018,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z118 65),Z1592,(R u57 Z2925 57),Z4132⟩,⟨(R u15 Z531 15),(R u101 Z1891 101),(R (R Z3236 u64 64) u191 191),(R u15 Z531 15)⟩,⟨(R Z1041 u116 116),Z2217,(R (R Z3914 u8 8) u120 120),(R Z1041 u116 116)⟩,⟨(R Z1340 u122 122),(R Z2566 u178 178),Z4038,(R Z1340 u122 122)⟩⟩,⟨⟨Z284,(R u101 (R u65 Z1704 65) 101),(R u60 (R u57 Z2949 57) 60),(R Z4155 u120 120)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1957,Z3318,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1104 85),(R u101 Z2316 101),(R Z3960 u14 14),(R u85 Z1104 85)⟩,⟨Z1421,Z2646,Z4057,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1524 u14 14) u32 32),Z2753,Z4088⟩,⟨(R u12 Z463 12),Z1785,(R u121 Z3040 121),(R u12 Z463 12)⟩,⟨Z929,(R u57 Z2067 57),Z3632,Z929⟩,⟨Z1222,Z2373,Z4002,Z1222⟩⟩,⟨⟨(R u65 Z68 65),Z1546,(R Z2829 u53 53),Z4116⟩,⟨(R Z511 u76 76),Z1846,(R (R Z3181 u64 64) u190 190),(R Z511 u76 76)⟩,⟨Z983,(R Z2164 u122 122),(R Z3899 u8 8),Z983⟩,⟨(R (R Z1309 u28 28) u154 154),Z2425,Z4023,(R (R Z1309 u28 28) u154 154)⟩⟩,⟨⟨(R u65 Z130 65),Z1636,(R u121 Z2935 121),(R (R Z4137 u48 48) u120 120)⟩,⟨(R (R Z559 u76 76) u79 79),(R u101 (R Z1904 u69 69) 101),Z3260,(R (R Z559 u76 76) u79 79)⟩,⟨(R u85 Z1062 85),Z2221,(R Z3943 u14 14),(R u85 Z1062 85)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z2591 u116 116) u122 122),Z4042,(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1735 u33 33),(R u57 Z2953 57),Z4167⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1985 101),Z3327,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1111 85),Z2329,Z3984,(R u85 Z1111 85)⟩,⟨(R (R Z1443 u76 76) u124 124),(R u52 Z2654 52),Z4064,(R (R Z1443 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1532,Z2796,Z4102⟩,⟨(R u12 Z475 12),Z1798,(R u57 Z3111 57),(R u12 Z475 12)⟩,⟨Z936,(R u121 Z2096 121),Z3661,Z936⟩,⟨(R u57 Z1239 57),Z2382,Z4008,(R u57 Z1239 57)⟩⟩,⟨⟨Z87,(R u15 Z1570 15),(R Z2853 u120 120),Z4122⟩,⟨(R u15 (R u12 Z518 12) 15),Z1866,(R Z3207 u122 122),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u52 Z1005 52),(R Z2169 u122 122),(R (R Z3903 u8 8) u32 32),(R u52 Z1005 52)⟩,⟨(R (R Z1314 u28 28) u154 154),(R Z2483 u80 80),Z4027,(R (R Z1314 u28 28) u154 154)⟩⟩,⟨⟨(R u12 Z156 12),Z1654,(R u121 Z2939 121),Z4143⟩,⟨Z651,(R u101 Z1932 101),Z3293,Z651⟩,⟨(R u85 Z1069 85),Z2254,(R Z3948 u14 14),(R u85 Z1069 85)⟩,⟨Z1384,(R u52 Z2600 52),Z4048,Z1384⟩⟩,⟨⟨Z406,Z1752,(R u60 (R u57 Z3001 57) 60),Z406⟩,⟨Z883,(R u101 Z1996 101),Z3495,Z883⟩,⟨(R u21 Z1144 21),Z2358,(R Z3988 u32 32),(R u21 Z1144 21)⟩,⟨(R u21 Z1452 21),(R u52 Z2659 52),(R Z4069 u32 32),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨Z35,Z1538,(R Z2802 u120 120),Z4106⟩,⟨Z502,Z1808,(R u121 Z3137 121),Z502⟩,⟨Z959,(R u121 Z2109 121),Z3670,Z959⟩,⟨(R u121 Z1265 121),(R u15 Z2401 15),Z4014,(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z103 1),Z1583,(R u57 Z2919 57),Z4126⟩,⟨(R u12 Z522 12),(R Z1870 u116 116),(R (R Z3232 u64 64) u191 191),(R u12 Z522 12)⟩,⟨(R Z1037 u116 116),(R (R Z2193 u44 44) u171 171),(R Z3908 u8 8),(R Z1037 u116 116)⟩,⟨(R Z1336 u122 122),(R Z2487 u80 80),Z4033,(R Z1336 u122 122)⟩⟩,⟨⟨Z180,(R Z1658 u80 80),(R u121 Z2943 121),Z4149⟩,⟨(R Z720 u80 80),(R u101 Z1937 101),(R (R Z3311 u120 120) u124 124),(R Z720 u80 80)⟩,⟨(R u21 Z1081 21),(R u37 Z2287 37),(R (R Z3952 u14 14) u48 48),(R u21 Z1081 21)⟩,⟨Z1390,(R Z2642 u116 116),Z4053,Z1390⟩⟩,⟨⟨(R u65 Z443 65),Z1756,(R u57 Z3011 57),(R u65 Z443 65)⟩,⟨Z920,Z2044,Z3519,Z920⟩,⟨(R u85 Z1159 85),Z2365,Z3994,(R u85 Z1159 85)⟩,⟨(R u85 Z1488 85),(R u60 (R u52 Z2664 52) 60),(R Z4074 u32 32),(R u85 Z1488 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1507,(R u101 (R u85 Z2742 85) 101),Z4082⟩,⟨Z455,Z1765,(R u121 Z3037 121),Z455⟩,⟨Z925,Z2055,Z3598,Z925⟩,⟨Z1216,Z2370,(R Z3999 u48 48),Z1216⟩⟩,⟨⟨(R u65 Z63 65),Z1543,Z2815,Z4113⟩,⟨(R Z507 u76 76),Z1818,Z3158,(R Z507 u76 76)⟩,⟨Z972,(R (R Z2140 u44 44) u170 170),Z3854,Z972⟩,⟨(R u121 Z1280 121),Z2414,(R Z4019 u32 32),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z125 65),Z1597,(R u57 Z2927 57),(R Z4133 u48 48)⟩,⟨Z532,(R u101 Z1894 101),Z3252,Z532⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2218,(R Z3917 u8 8),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩,⟨Z1341,Z2586,Z4039,Z1341⟩⟩,⟨⟨Z287,Z1712,(R u60 (R u57 Z2950 57) 60),Z4161⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),Z3321,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1106 85),(R u101 Z2317 101),Z3981,(R u85 Z1106 85)⟩,⟨Z1422,(R u60 (R u52 Z2649 52) 60),Z4058,Z1422⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1527,Z2764,Z4090⟩,⟨Z469,(R Z1788 u33 33),(R u121 Z3041 121),Z469⟩,⟨Z930,(R u57 Z2076 57),Z3635,Z930⟩,⟨Z1225,Z2374,Z4003,Z1225⟩⟩,⟨⟨(R u65 Z69 65),Z1547,Z2849,Z4117⟩,⟨Z512,Z1848,Z3193,Z512⟩,⟨Z989,(R Z2166 u122 122),(R Z3900 u8 8),Z989⟩,⟨(R (R Z1310 u28 28) u154 154),(R Z2434 u79 79),Z4024,(R (R Z1310 u28 28) u154 154)⟩⟩,⟨⟨Z141,Z1641,(R u121 Z2936 121),(R Z4139 u48 48)⟩,⟨(R (R Z560 u76 76) u79 79),Z1905,Z3261,(R (R Z560 u76 76) u79 79)⟩,⟨(R u85 Z1065 85),Z2222,(R Z3944 u14 14),(R u85 Z1065 85)⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z2592 u122 122),Z4043,(R (R Z1366 u28 28) u155 155)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1749,(R u57 Z2956 57),(R (R Z352 u69 69) u79 79)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1986 101),Z3328,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1112 85),Z2335,Z3985,(R u85 Z1112 85)⟩,⟨(R (R Z1444 u76 76) u124 124),(R u60 (R u52 Z2655 52) 60),(R Z4066 u32 32),(R (R Z1444 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1533,Z2797,Z4103⟩,⟨Z491,Z1799,(R u57 Z3112 57),Z491⟩,⟨Z941,(R u121 Z2100 121),Z3663,Z941⟩,⟨(R u57 Z1245 57),Z2394,(R Z4009 u120 120),(R u57 Z1245 57)⟩⟩,⟨⟨Z88,(R u15 Z1572 15),(R Z2855 u120 120),Z4123⟩,⟨(R u15 (R u12 Z519 12) 15),(R Z1867 u116 116),(R Z3209 u122 122),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1016,Z2170,(R Z3905 u8 8),Z1016⟩,⟨Z1325,(R Z2484 u80 80),Z4029,Z1325⟩⟩,⟨⟨(R u12 Z161 12),(R Z1655 u80 80),(R u121 Z2940 121),(R Z4144 u120 120)⟩,⟨Z663,(R u101 Z1933 101),Z3294,Z663⟩,⟨(R u85 Z1073 85),Z2260,(R Z3949 u14 14),(R u85 Z1073 85)⟩,⟨Z1387,Z2632,Z4049,Z1387⟩⟩,⟨⟨(R u65 Z434 65),Z1753,(R u60 (R u57 Z3002 57) 60),(R u65 Z434 65)⟩,⟨Z894,(R u101 Z1998 101),Z3498,Z894⟩,⟨(R u85 Z1156 85),Z2359,Z3990,(R u85 Z1156 85)⟩,⟨(R u85 Z1475 85),(R u52 Z2660 52),(R (R Z4070 u32 32) u48 48),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1539,(R Z2803 u120 120),Z4107⟩,⟨Z503,Z1810,(R u121 Z3138 121),Z503⟩,⟨Z967,Z2112,Z3756,Z967⟩,⟨(R u121 Z1268 121),(R u15 Z2402 15),Z4015,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z104 1),Z1584,(R u57 Z2921 57),Z4128⟩,⟨(R u15 Z525 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3233 u64 64) u191 191),(R u15 Z525 15)⟩,⟨(R Z1038 u116 116),(R (R Z2194 u44 44) u171 171),(R (R Z3909 u8 8) u48 48),(R Z1038 u116 116)⟩,⟨(R Z1337 u122 122),(R u121 Z2516 121),Z4034,(R Z1337 u122 122)⟩⟩,⟨⟨Z183,(R u101 (R u65 Z1692 65) 101),(R u121 Z2944 121),(R Z4150 u120 120)⟩,⟨(R Z723 u80 80),(R u101 Z1938 101),(R (R Z3312 u120 120) u124 124),(R Z723 u80 80)⟩,⟨(R u21 Z1083 21),(R u101 Z2304 101),(R Z3953 u14 14),(R u21 Z1083 21)⟩,⟨Z1391,(R Z2643 u116 116),Z4054,Z1391⟩⟩,⟨⟨(R u65 Z446 65),Z1757,(R u57 Z3012 57),(R u65 Z446 65)⟩,⟨Z921,Z2046,Z3521,Z921⟩,⟨(R u85 Z1166 85),Z2366,Z3995,(R u85 Z1166 85)⟩,⟨(R u85 Z1490 85),(R u60 (R u52 Z2665 52) 60),(R (R Z4075 u32 32) u120 120),(R u85 Z1490 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1518,(R u101 (R u85 Z2745 85) 101),Z4084⟩,⟨Z459,Z1773,(R u121 Z3038 121),Z459⟩,⟨Z927,(R Z2060 u120 120),Z3602,Z927⟩,⟨Z1219,Z2371,(R Z4000 u48 48),Z1219⟩⟩,⟨⟨(R u65 Z64 65),Z1544,Z2823,Z4114⟩,⟨(R Z508 u76 76),Z1822,(R (R Z3179 u64 64) u190 190),(R Z508 u76 76)⟩,⟨Z980,(R (R Z2141 u44 44) u170 170),Z3866,Z980⟩,⟨Z1282,Z2416,Z4021,Z1282⟩⟩,⟨⟨(R u65 Z128 65),(R Z1600 u79 79),(R u57 Z2928 57),(R Z4134 u48 48)⟩,⟨Z554,(R u101 Z1895 101),Z3258,Z554⟩,⟨(R u85 Z1060 85),Z2219,(R Z3941 u14 14),(R u85 Z1060 85)⟩,⟨(R (R Z1362 u28 28) u155 155),(R (R Z2588 u116 116) u122 122),Z4040,(R (R Z1362 u28 28) u155 155)⟩⟩,⟨⟨Z288,Z1726,(R u57 Z2951 57),(R Z4163 u120 120)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1970 37),Z3322,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1107 85),(R u101 Z2320 101),Z3982,(R u85 Z1107 85)⟩,⟨Z1425,(R u60 (R u52 Z2652 52) 60),(R Z4061 u120 120),Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1529,Z2767,(R Z4096 u120 120)⟩,⟨(R u12 Z473 12),Z1796,Z3105,(R u12 Z473 12)⟩,⟨Z932,(R u57 Z2080 57),Z3641,Z932⟩,⟨(R Z1231 u120 120),Z2375,Z4004,(R Z1231 u120 120)⟩⟩,⟨⟨(R u65 Z70 65),Z1553,Z2850,Z4119⟩,⟨(R u12 Z515 12),Z1859,(R Z3205 u122 122),(R u12 Z515 12)⟩,⟨Z992,(R Z2167 u122 122),(R Z3901 u8 8),Z992⟩,⟨(R (R Z1311 u28 28) u154 154),Z2478,(R Z4025 u48 48),(R (R Z1311 u28 28) u154 154)⟩⟩,⟨⟨(R u12 Z149 12),Z1650,(R u121 Z2937 121),(R Z4140 u48 48)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 Z1910 37),Z3262,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1066 85),Z2250,(R Z3945 u14 14),(R u85 Z1066 85)⟩,⟨Z1372,(R (R Z2593 u116 116) u122 122),Z4045,Z1372⟩⟩,⟨⟨(R Z401 u80 80),Z1750,Z2999,(R Z401 u80 80)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1987 101),Z3359,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1140 21),Z2346,Z3986,(R u21 Z1140 21)⟩,⟨(R (R Z1446 u76 76) u124 124),(R u60 (R u52 Z2656 52) 60),(R Z4067 u32 32),(R (R Z1446 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1536,Z2798,Z4104⟩,⟨Z492,Z1800,(R u57 Z3118 57),Z492⟩,⟨Z944,(R u121 Z2102 121),Z3665,Z944⟩,⟨(R u57 Z1248 57),(R u15 Z2395 15),(R Z4010 u120 120),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z91 1),(R u15 Z1573 15),(R Z2856 u120 120),(R Z4124 u48 48)⟩,⟨(R u12 Z520 12),(R Z1868 u116 116),(R Z3210 u122 122),(R u12 Z520 12)⟩,⟨Z1029,(R (R Z2191 u44 44) u171 171),(R Z3906 u8 8),Z1029⟩,⟨Z1328,(R Z2485 u80 80),(R Z4030 u120 120),Z1328⟩⟩,⟨⟨(R Z164 u8 8),(R Z1656 u80 80),(R u121 Z2941 121),Z4146⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1934 101),Z3300,(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2273 u76 76) u124 124),(R Z3950 u14 14),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1388,Z2639,(R Z4050 u32 32),Z1388⟩⟩,⟨⟨(R u65 Z437 65),Z1754,(R u60 (R u57 Z3003 57) 60),(R u65 Z437 65)⟩,⟨Z898,Z2009,Z3500,Z898⟩,⟨(R u85 Z1157 85),Z2361,Z3992,(R u85 Z1157 85)⟩,⟨(R u85 Z1481 85),(R u60 (R u52 Z2661 52) 60),(R Z4071 u32 32),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1540,Z2806,Z4109⟩,⟨Z504,Z1811,(R u121 Z3143 121),Z504⟩,⟨Z969,Z2117,Z3821,Z969⟩,⟨(R u121 Z1271 121),Z2409,Z4016,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z116 65),Z1586,(R u57 Z2922 57),(R Z4129 u120 120)⟩,⟨Z528,(R u101 Z1889 101),(R (R Z3234 u64 64) u191 191),Z528⟩,⟨(R Z1039 u116 116),(R (R Z2195 u44 44) u171 171),(R Z3910 u8 8),(R Z1039 u116 116)⟩,⟨(R Z1338 u122 122),Z2541,(R Z4035 u32 32),(R Z1338 u122 122)⟩⟩,⟨⟨Z186,(R u101 (R u65 Z1698 65) 101),(R (R u121 Z2945 121) u122 122),Z4152⟩,⟨(R u16 (R u15 Z734 15) 16),(R u101 Z1939 101),(R (R Z3315 u120 120) u124 124),(R u16 (R u15 Z734 15) 16)⟩,⟨(R u21 Z1085 21),(R u101 Z2310 101),(R Z3954 u14 14),(R u21 Z1085 21)⟩,⟨Z1392,(R Z2644 u116 116),Z4055,Z1392⟩⟩,⟨⟨(R u65 Z447 65),Z1758,(R u57 Z3014 57),(R u65 Z447 65)⟩,⟨Z922,Z2048,Z3522,Z922⟩,⟨(R u85 Z1168 85),Z2367,Z3996,(R u85 Z1168 85)⟩,⟨(R u85 Z1493 85),(R u52 Z2666 52),(R Z4077 u32 32),(R u85 Z1493 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1521 u14 14) u32 32),(R u101 (R u85 Z2746 85) 101),(R Z4086 u48 48)⟩,⟨(R u12 Z462 12),Z1774,(R u121 Z3039 121),(R u12 Z462 12)⟩,⟨Z928,Z2064,Z3613,Z928⟩,⟨Z1220,Z2372,Z4001,Z1220⟩⟩,⟨⟨(R u65 Z65 65),Z1545,Z2824,(R Z4115 u48 48)⟩,⟨(R Z509 u76 76),Z1845,(R (R Z3180 u64 64) u190 190),(R Z509 u76 76)⟩,⟨Z982,Z2152,Z3868,Z982⟩,⟨Z1288,Z2420,Z4022,Z1288⟩⟩,⟨⟨(R u65 Z129 65),(R Z1605 u79 79),(R (R u57 Z2929 57) u185 185),(R Z4136 u48 48)⟩,⟨Z558,(R u101 Z1898 101),Z3259,Z558⟩,⟨(R u85 Z1061 85),Z2220,(R Z3942 u14 14),(R u85 Z1061 85)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z2589 u116 116) u122 122),(R Z4041 u48 48),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨Z291,Z1732,(R u57 Z2952 57),(R Z4164 u120 120)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1972 37),Z3325,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1109 85),Z2325,Z3983,(R u85 Z1109 85)⟩,⟨Z1431,(R u52 Z2653 52),Z4063,Z1431⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1530,Z2768,Z4100⟩,⟨(R u12 Z474 12),Z1797,(R u57 Z3106 57),(R u12 Z474 12)⟩,⟨Z934,(R u121 Z2093 121),Z3651,Z934⟩,⟨Z1235,Z2380,Z4006,Z1235⟩⟩,⟨⟨(R u65 Z71 65),(R u15 Z1569 15),Z2851,(R Z4120 u120 120)⟩,⟨(R u12 Z516 12),(R Z1865 u116 116),(R Z3206 u122 122),(R u12 Z516 12)⟩,⟨(R u52 Z993 52),(R Z2168 u122 122),(R Z3902 u8 8),(R u52 Z993 52)⟩,⟨(R (R Z1312 u28 28) u154 154),Z2482,Z4026,(R (R Z1312 u28 28) u154 154)⟩⟩,⟨⟨(R u12 Z155 12),(R Z1653 u80 80),(R u121 Z2938 121),Z4141⟩,⟨Z650,(R u37 Z1911 37),Z3263,Z650⟩,⟨(R u85 Z1068 85),Z2251,(R (R Z3946 u14 14) u32 32),(R u85 Z1068 85)⟩,⟨Z1375,Z2594,(R Z4046 u120 120),Z1375⟩⟩,⟨⟨(R Z405 u80 80),Z1751,(R u60 (R u57 Z3000 57) 60),(R Z405 u80 80)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1995 101),Z3488,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1142 21),Z2356,(R Z3987 u32 32),(R u21 Z1142 21)⟩,⟨(R u21 Z1449 21),(R u60 (R u52 Z2658 52) 60),(R Z4068 u32 32),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1537,Z2799,(R Z4105 u48 48)⟩,⟨Z495,Z1801,(R u121 Z3132 121),Z495⟩,⟨Z945,(R u121 Z2106 121),Z3668,Z945⟩,⟨(R u57 Z1251 57),(R u15 Z2398 15),Z4013,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z92 1),Z1580,(R u57 Z2918 57),Z4125⟩,⟨(R u12 Z521 12),(R Z1869 u116 116),Z3211,(R u12 Z521 12)⟩,⟨Z1036,(R (R Z2192 u44 44) u171 171),(R Z3907 u8 8),Z1036⟩,⟨Z1331,(R Z2486 u80 80),Z4032,Z1331⟩⟩,⟨⟨Z177,(R Z1657 u80 80),(R u121 Z2942 121),Z4147⟩,⟨(R Z719 u80 80),(R u101 Z1936 101),Z3306,(R Z719 u80 80)⟩,⟨Z1076,(R u37 Z2278 37),(R Z3951 u14 14),Z1076⟩,⟨Z1389,(R Z2641 u116 116),Z4052,Z1389⟩⟩,⟨⟨(R u65 Z441 65),Z1755,(R u57 Z3010 57),(R u65 Z441 65)⟩,⟨Z906,Z2042,Z3505,Z906⟩,⟨(R u85 Z1158 85),Z2362,Z3993,(R u85 Z1158 85)⟩,⟨(R u85 Z1482 85),(R u60 (R u52 Z2662 52) 60),(R Z4072 u32 32),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1541,Z2811,(R Z4110 u120 120)⟩,⟨Z505,Z1813,(R u121 Z3144 121),Z505⟩,⟨Z970,Z2135,Z3823,Z970⟩,⟨(R u121 Z1274 121),Z2411,Z4017,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z117 65),Z1588,(R u57 Z2924 57),Z4131⟩,⟨(R u15 Z530 15),(R u101 Z1890 101),(R (R Z3235 u64 64) u191 191),(R u15 Z530 15)⟩,⟨(R Z1040 u116 116),Z2205,(R Z3911 u8 8),(R Z1040 u116 116)⟩,⟨(R Z1339 u122 122),(R u52 Z2557 52),Z4037,(R Z1339 u122 122)⟩⟩,⟨⟨(R Z189 u76 76),(R u101 (R u65 Z1703 65) 101),(R u60 (R u57 Z2947 57) 60),Z4153⟩,⟨Z830,(R u101 Z1941 101),Z3317,Z830⟩,⟨(R u85 Z1103 85),(R u101 Z2311 101),(R (R Z3957 u14 14) u120 120),(R u85 Z1103 85)⟩,⟨Z1393,(R Z2645 u116 116),(R Z4056 u48 48),Z1393⟩⟩,⟨⟨(R u65 Z449 65),Z1760,(R u57 Z3015 57),(R u65 Z449 65)⟩,⟨Z923,Z2050,Z3524,Z923⟩,⟨(R u85 Z1170 85),Z2368,Z3997,(R u85 Z1170 85)⟩,⟨Z1496,(R u60 (R u52 Z2667 52) 60),(R Z4078 u32 32),Z1496⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

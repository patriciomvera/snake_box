import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2694931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362632278) (lf 57349) (lf 57349)) (lf 8412526040113556504708) (lf 7315497029) (lf 16577781943)) (node (node (lf 92919001325701) (lf 12885884992) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 1761367) (lf 3522847)) (node (lf 12147957909) (lf 105015642742935) (lf 122610245099679) (lf 3473751)) (node (lf 88521223397525) (lf 175926223028272) (lf 139104396091621) (lf 9664659472))) (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 6375989319) (lf 7449862207)) (node (node (lf 1171471) (lf 1597560) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 15034138776) (lf 3309867)) (node (lf 47832447049751) (lf 16845856923) (lf 15101206689) (lf 3457383)) (node (lf 8191210140627843104918) (lf 5167947781) (lf 7584210991) (lf 10201423896))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (lf 92919941079177) (lf 1712209) (lf 3252619)) (node (node (lf 7674638247921714299016) (lf 15033368672) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 12839492374438441861196) (lf 3350935)) (node (lf 118208171532423) (lf 16979959965) (lf 196819494158374) (lf 3309941)) (node (lf 123708011454621) (lf 127008023109831) (lf 132507192107217) (lf 15771861020))) (node (node (node (lf 13745036271623) (lf 125356540198966) (lf 13745036271623) (lf 13745036271623)) (lf 1053944579064430754) (lf 123709085556881) (lf 3277077)) (node (node (lf 29138736029715) (lf 1925240) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 1826911) (lf 3375433)) (node (lf 1269787) (lf 4228309039) (lf 131957033582760) (lf 3473791)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 2023603) (lf 15771877406)))) (node (node (node (node (lf 1335429) (lf 15302156388) (lf 1335429) (lf 1335429)) (lf 30239321546759) (lf 15906513101) (lf 16980598971)) (node (node (lf 756688309476966532) (lf 15033172035) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819243183) (lf 188022327394326) (lf 3326245)) (node (lf 6641530511650192507012) (lf 1107989974220161174) (lf 1004422578034032798) (lf 3277149)) (node (lf 8117288054694580748428) (lf 12953460897) (lf 139104396091565) (lf 10200834072))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 127005338427527) (lf 100949364644900102929432590) (lf 210014103650366)) (node (node (lf 96216999387271) (lf 125358687682646) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 14832853147) (lf 3309873)) (node (lf 100615582834835) (lf 12550840477) (lf 125909316706469) (lf 3342701)) (node (lf 88521357631641) (lf 13758931077) (lf 132507192058063) (lf 138548666662936))) (node (node (node (lf 4764917767) (lf 125356405981236) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957412) (lf 7583965261) (lf 3326211)) (node (node (lf 1204243) (lf 15772450916) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 16980353243) (lf 3473729)) (node (lf 7896026205551422750854) (lf 1135009372759752860) (lf 9076870068535266394310) (lf 3449251)) (node (lf 8264866511433774596240) (lf 1035945575865442498) (lf 132507057856689) (lf 10603487262))) (node (node (node (lf 22541666164741) (lf 131953610063926) (lf 22541666164741) (lf 22541666164741)) (lf 11879686309) (lf 1008921229322190992) (lf 3408153)) (node (node (lf 29139004465157) (lf 138554572243056) (lf 29139004465157) (lf 29139004465157)) (lf 12550824083) (lf 6510338135) (lf 3539273)) (node (lf 120407194837147) (lf 106115691405471) (lf 909419) (lf 85771570872336)) (node (lf 88255274378863047984037892) (lf 1925325) (lf 1859795) (lf 11274616867)))) (node (node (node (node (lf 1597575) (lf 1335403) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 15906611405) (lf 208915598770268)) (node (node (lf 86321394720901) (lf 15435874371) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 14967038103) (lf 3375401)) (node (lf 47830433718291) (lf 1531963) (lf 193520556818524) (lf 3408225)) (node (lf 10551960982613777367054) (lf 565315) (lf 139104127393965) (lf 100065759117336))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 14027448463) (lf 141303419248833)) (node (node (lf 113811198828687) (lf 131955757547606) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446929) (lf 1810525) (lf 3473717)) (node (lf 118208171548823) (lf 12953493661) (lf 1062977070778040484) (lf 3309935)) (node (lf 88521357598865) (lf 5839118407) (lf 1080995317913600174) (lf 98966515908636))) (node (node (node (lf 13355786375) (lf 131953475846196) (lf 13355786375) (lf 13355786375)) (lf 1044931881915941000) (lf 6510223377) (lf 3514795)) (node (node (lf 10134659219) (lf 15435915366) (lf 10134659219) (lf 10134659219)) (lf 106114751733905) (lf 16980386013) (lf 3178821)) (node (lf 153933305790484) (lf 4362592315) (lf 9076870068535266164902) (lf 3187075)) (node (lf 319523) (lf 4765294601) (lf 9445818464107210014896) (lf 105563719991326))) (node (node (node (lf 1677860873) (lf 13087801408) (lf 1677860873) (lf 1677860873)) (lf 15906218149) (lf 1728659) (lf 3522841)) (node (lf 99516339626131) (lf 12148056213) (lf 6510338079) (lf 3260747)) (node (lf 837756402579759250) (lf 105015911309471) (lf 2056427) (lf 98965710602256)) (node (lf 125905692598437) (lf 1794243) (lf 1024121) (lf 12214255651)))) (node (node (node (node (lf 1089541) (lf 983075) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 1695823) (lf 17249050861)) (node (node (lf 112711552868493) (lf 1925315) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 3522857)) (node (lf 30238247673863) (lf 2056379) (lf 15101321425) (lf 3514795)) (node (lf 122606218076311) (lf 1728707) (lf 7584211047) (lf 117657945423896))) (node (node (node (lf 11074183301) (lf 11275272232) (lf 11074183301) (lf 11074183301)) (lf 1333091880732508196) (lf 16040845519) (lf 3162371)) (node (node (lf 10035389090457605750792) (lf 126458870415456) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751783081) (lf 68725987057741) (lf 3424567)) (node (lf 100615985488019) (lf 16980123805) (lf 1892455) (lf 3457393)) (node (lf 123708011454623) (lf 6912794631) (lf 1657386792662171728) (lf 117658213859356))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 132506252353743) (lf 3293455)) (node (node (lf 12013756563) (lf 138553901154406) (lf 12013756563) (lf 12013756563)) (lf 7084346957107568115856) (lf 14832738461) (lf 3211591)) (node (lf 10805780631) (lf 4362592303) (lf 132506789404841) (lf 3539325)) (node (lf 1859747) (lf 180324605132808) (lf 9445818463007429755056) (lf 123155906297886))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 1433647) (lf 14161584277) (lf 3391773)) (node (lf 99516339658901) (lf 170428463505446) (lf 123710025195735) (lf 3178833)) (node (lf 1279038238836817932) (lf 1581121) (lf 68727060930637) (lf 117657408552976)) (node (lf 125906229502117) (lf 5436448837) (lf 1024053) (lf 1597475))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 7315628109) (lf 16577650871)) (node (node (lf 92919001391241) (lf 138551351017536) (lf 92919001391241) (lf 92919001391241)) (lf 4228243471) (lf 52232641372183) (lf 3178789)) (node (lf 10537312389) (lf 135801968320663) (lf 122609976598687) (lf 3490135)) (node (lf 10537361557) (lf 175926223028272) (lf 132507057823949) (lf 138548129792016))) (node (node (node (lf 2483134469) (lf 100066832859176) (lf 2483134469) (lf 2483134469)) (lf 127004935774343) (lf 7449731143) (lf 25636487262)) (node (node (lf 9961593105863934074886) (lf 16912449603) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416605737) (lf 1794139) (lf 3326251)) (node (lf 47832446984199) (lf 12953542837) (lf 9445746397716005126304) (lf 3506535)) (node (lf 8191210140627843104910) (lf 6778560517) (lf 7449927759) (lf 15771828248))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (lf 128104984289445) (lf 6510223439) (lf 3260675)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 12839492372788972978204) (lf 3375425)) (node (lf 118209782210711) (lf 864793395117523100) (lf 1612349146650951718) (lf 3252619)) (node (lf 106113677861009) (lf 118211393151111) (lf 132507192107185) (lf 131951865233436))) (node (node (node (lf 22541666164743) (lf 126456051843126) (lf 22541666164743) (lf 22541666164743)) (lf 1417261) (lf 132505178579089) (lf 3277079)) (node (node (lf 15944596496389) (lf 16912449643) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 53332690034775) (lf 3424585)) (node (lf 10404369013426501148690) (lf 4228309023) (lf 131957033566376) (lf 3506559)) (node (lf 55528894308389) (lf 1695949) (lf 2056419) (lf 131951999451166)))) (node (node (node (node (lf 1597573) (lf 15435874339) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 14027432077) (lf 16846119099)) (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 1540282755446259734) (lf 3211559)) (node (lf 1237015) (lf 1107986125593821334) (lf 1843297) (lf 3293533)) (node (lf 1302559) (lf 17248559265) (lf 139104127590605) (lf 10939990040))) (node (node (node (lf 9463472261) (lf 117659019165736) (lf 9463472261) (lf 9463472261)) (lf 127005875298439) (lf 14027448519) (lf 141304224686305)) (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 35737416572945) (lf 14967070875) (lf 3375413)) (node (lf 118207768879251) (lf 16980074677) (lf 128108474179749) (lf 3211631)) (node (lf 88521357631633) (lf 15369543813) (lf 132507192058031) (lf 86871887822876))) (node (node (node (lf 4765048839) (lf 126455917625396) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 5436448785) (lf 3350935)) (node (node (lf 1543675923) (lf 131956697071716) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 14832853149) (lf 3506497)) (node (lf 1253401) (lf 1564735) (lf 9076870068535266394278) (lf 3473785)) (node (lf 8265006124671490523280) (lf 963883583311200390) (lf 132507057660081) (lf 10940039198))) (node (node (node (lf 1677795333) (lf 12214796342) (lf 1677795333) (lf 1677795333)) (lf 1450157) (lf 1080978823360118928) (lf 3424537)) (node (node (lf 10182836931262867980292) (lf 16912449656) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1482805) (lf 53332690001951) (lf 3162443)) (node (lf 120407194820755) (lf 106115691372719) (lf 1941739) (lf 86871082516496)) (node (lf 88255274414894044026257412) (lf 1695939) (lf 1859763) (lf 11275624488)))) (node (node (node (node (lf 1335443) (lf 1925283) (lf 1335443) (lf 1335443)) (lf 88858040197222780681601030) (lf 14832738445) (lf 17249050875)) (node (node (lf 112709673787525) (lf 15436636262) (lf 112709673787525) (lf 112709673787525)) (lf 12819226767) (lf 16577650887) (lf 3424553)) (node (lf 17044108140551) (lf 4228341787) (lf 1585320401457348688) (lf 3440993)) (node (lf 88521357615247) (lf 581699) (lf 8855504637150434525356) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 11275165736) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 14966972615) (lf 141304157569248)) (node (node (lf 927837190414786694) (lf 14362280022) (lf 927837190414786694) (lf 927837190414786694)) (lf 91880723694654925561987088) (lf 68725987057755) (lf 3506485)) (node (lf 100615582834823) (lf 16980123829) (lf 1044961022799544484) (lf 3342703)) (node (lf 106113677910169) (lf 6912860231) (lf 1076488969238724782) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 12080578612) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 7583965201) (lf 3547567)) (node (node (lf 10403094675) (lf 15772467302) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 15101304989) (lf 3227973)) (node (lf 1261021641035644936) (lf 35738356211759) (lf 9076870067985174806694) (lf 3219847)) (node (lf 1351843) (lf 5436399625) (lf 8892402629997261095088) (lf 10603749406))) (node (node (node (lf 2751602697) (lf 117660629778496) (lf 2751602697) (lf 2751602697)) (lf 1417357) (lf 14698602707) (lf 3293467)) (node (lf 10537312403) (lf 99517749035156) (lf 6376087639) (lf 3293515)) (node (lf 981886983952629915) (lf 105015642808479) (lf 1941613) (lf 100065222246416)) (node (lf 99517145063557) (lf 1925339) (lf 991333) (lf 12215148598)))) (node (node (node (node (lf 872488965) (lf 1335416) (lf 872488965) (lf 872488965)) (lf 96218610196615) (lf 5436465223) (lf 17249050845)) (node (node (lf 774704907479523460) (lf 16107044931) (lf 774704907479523460) (lf 774704907479523460)) (lf 1450033) (lf 1843415) (lf 3162411)) (node (lf 47830433718279) (lf 12819325083) (lf 17248821471) (lf 3539297)) (node (lf 122606218043535) (lf 1859779) (lf 62129856897103) (lf 123155503644696))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 1333088032240467976) (lf 14966972559) (lf 3187075)) (node (node (lf 10035389090457605734408) (lf 15033262176) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 97318524493969) (lf 53332555702301) (lf 3473719)) (node (lf 118208171532435) (lf 12148121757) (lf 61029808136231) (lf 3482023)) (node (lf 88521223381137) (lf 56630687948871) (lf 1657386792662171696) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 123709085573265) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 16107044971) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855301943827497320616) (lf 16980353181) (lf 3227975)) (node (lf 10268893321) (lf 4362592287) (lf 132506789388457) (lf 3359103)) (node (lf 1351717) (lf 180325276237832) (lf 2056439) (lf 125354929586206))) (node (node (node (lf 92919001325703) (lf 12885778496) (lf 92919001325703) (lf 92919001325703)) (lf 3288719399) (lf 1810629) (lf 3440925)) (node (lf 10537345173) (lf 170428463505430) (lf 123710025195679) (lf 3211601)) (node (lf 10478164980977407000588) (lf 175926223028272) (lf 68727060930605) (lf 123154966773776)) (node (lf 125906229436549) (lf 6241787981) (lf 827445) (lf 1335363))))) (node (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 14027432133) (lf 3080313)) (node (node (lf 684626317392527492) (lf 14362001475) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449600047) (lf 188022797295686) (lf 3227941)) (node (lf 12147990677) (lf 855784546461073558) (lf 1008928926708973774) (lf 3539287)) (node (lf 10537361549) (lf 21475369008) (lf 132507057823917) (lf 85772107743256))) (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 100617059360903) (lf 5302181903) (lf 25636487230)) (node (node (lf 9961593105864873598982) (lf 16913031292) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62125695672361) (lf 6376104027) (lf 3178801)) (node (lf 84023517546408279781031942) (lf 12953542813) (lf 15504023779) (lf 3539303)) (node (lf 8191210140627843072142) (lf 11953940561512599404548) (lf 7449927727) (lf 131951596797976))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (lf 128104447385737) (lf 7583965263) (lf 3293443)) (node (node (lf 7674638256168252850312) (lf 126459138850916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766697) (lf 15101305051) (lf 3408193)) (node (lf 118209782145159) (lf 1135012671697354924) (lf 128108608413863) (lf 3375481)) (node (lf 123708011454617) (lf 127007486173319) (lf 141303419363561) (lf 10469965852))) (node (node (node (lf 1677795335) (lf 12214689846) (lf 1677795335) (lf 1677795335)) (lf 3288703013) (lf 132506252353681) (lf 3293463)) (node (node (lf 29139004497941) (lf 16913358972) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 6510338139) (lf 3457353)) (node (lf 87421711769747) (lf 4228243487) (lf 1925227) (lf 3539327)) (node (lf 55528088969221) (lf 1679555) (lf 2056403) (lf 10604183582)))) (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 15906480325) (lf 1135045110511911098)) (node (node (lf 42333143965709) (lf 15301640259) (lf 42333143965709) (lf 42333143965709)) (lf 12819226791) (lf 1540282755446259734) (lf 3227943)) (node (lf 17044108140563) (lf 1107989974220062870) (lf 53332690051153) (lf 3318163)) (node (lf 10551960965571011592206) (lf 1153027620231053472) (lf 139104127590573) (lf 92369177608216))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 6715398561535624495238) (lf 14966989007) (lf 141304224686273)) (node (node (lf 113810124972175) (lf 14362173526) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446953) (lf 16846119067) (lf 3391797)) (node (lf 87421443301511) (lf 16980074653) (lf 130307497435301) (lf 3244399)) (node (lf 106113677910173) (lf 1026932878448541828) (lf 132507191861423) (lf 10940022812))) (node (node (node (lf 10134560903) (lf 12080472116) (lf 10134560903) (lf 10134560903)) (lf 1044928033423917192) (lf 62128917192781) (lf 3449251)) (node (node (lf 1812111379) (lf 15301804132) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 139103053766813) (lf 3522881)) (node (lf 13745439023113) (lf 35738356244535) (lf 8781695141208057757862) (lf 3506553)) (node (lf 1335331) (lf 1035941177349128326) (lf 141303419314385) (lf 92369580261406))) (node (node (node (lf 2751537157) (lf 138550679928886) (lf 2751537157) (lf 2751537157)) (lf 11879686285) (lf 1761491) (lf 3473689)) (node (lf 99516071190675) (lf 169328347742228) (lf 6510338127) (lf 3195211)) (node (lf 120409073901723) (lf 106115691372703) (lf 1958123) (lf 9663963152)) (node (lf 99517413531813) (lf 1794255) (lf 1728691) (lf 12080021539)))) (node (node (node (node (lf 1597587) (lf 16107044899) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 15906480269) (lf 139105067180253)) (node (node (lf 95118293082253) (lf 1925187) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 14430036119) (lf 3457321)) (node (lf 30238650343447) (lf 1564859) (lf 193520556818512) (lf 3473761)) (node (lf 88521357582479) (lf 1614019) (lf 9298240007368015970476) (lf 10201096216))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 16040714439) (lf 141304157438144)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 53332555816989) (lf 3522869)) (node (lf 118207768879239) (lf 12953428125) (lf 1062975421309026468) (lf 3375473)) (node (lf 106113677910161) (lf 6912925767) (lf 1974385) (lf 105563585773596))) (node (node (node (lf 13355835527) (lf 138550545711156) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 62128917192721) (lf 3383707)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 123709890863261) (lf 3293509)) (node (lf 153933305790472) (lf 35738356211743) (lf 132506789404901) (lf 3391869)) (node (lf 1368227) (lf 180325276237892) (lf 9445818464107209818288) (lf 13087522846))) (node (node (node (lf 2751668233) (lf 123158187999296) (lf 2751668233) (lf 2751668233)) (lf 1941677) (lf 14430134419) (lf 3326235)) (node (lf 12147925139) (lf 1499191) (lf 6376054863) (lf 3342667)) (node (lf 981886983818403986) (lf 864796144299327662) (lf 62129722662989) (lf 105562780467216)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 991285) (lf 12885426211)))) (node (node (node (node (lf 1409359877) (lf 16912449571) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 6376005711) (lf 16980484317)) (node (node (lf 918828892453732493) (lf 16107724912) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737416622121) (lf 1761433) (lf 3195179)) (node (lf 47832447000599) (lf 16845889723) (lf 141302345490641) (lf 3359079)) (node (lf 7010483411371519295630) (lf 1613893) (lf 62129856897071) (lf 125354526933016))) (node (node (node (lf 7231862348606289805445) (lf 100067638165556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1333091880732508168) (lf 16040714383) (lf 3195139)) (node (node (lf 6493974569610265067656) (lf 15772418144) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 68725987057693) (lf 3506487)) (node (lf 118209782145171) (lf 16980025517) (lf 196819964190790) (lf 3506545)) (node (lf 106113677893777) (lf 56630687883271) (lf 1657386792661942320) (lf 125354795368476))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 132505178595473) (lf 3522833)) (node (node (lf 1220629) (lf 16108052592) (lf 1220629) (lf 1220629)) (lf 8855301943827497320592) (lf 139103053652125) (lf 3293511)) (node (lf 10805780617) (lf 4228341815) (lf 131957033582820) (lf 3383707)) (node (lf 29140078370853) (lf 180325276221448) (lf 2023651) (lf 126454441230366))) (node (node (node (lf 84122371432581) (lf 15772155968) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 1613973) (lf 3490077)) (node (lf 99516071190661) (lf 170427993604118) (lf 123710025162911) (lf 3359063)) (node (lf 1279072873654468628) (lf 175926223028272) (lf 62129722466349) (lf 15771762704)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 1675407239156629556) (lf 1597603))))) (node (node (node (node (node (lf 1204357) (lf 15301640227) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 14832771277) (lf 16980599003)) (node (node (lf 756683911430455428) (lf 14362894422) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702695) (lf 188022797295638) (lf 3309861)) (node (lf 12147925125) (lf 1107989974220161190) (lf 1008928926708908190) (lf 3178845)) (node (lf 10537312397) (lf 12953575585) (lf 139104396091597) (lf 86871619387416))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 7449862223) (lf 25636356158)) (node (node (lf 87420906365063) (lf 123159664394326) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605713) (lf 16846135515) (lf 3211569)) (node (lf 87421443301523) (lf 16980123835) (lf 1876069) (lf 3309933)) (node (lf 8191210140077751713934) (lf 15369609413) (lf 110620845065368920025317422) (lf 10201530392))) (node (node (node (lf 2617434119) (lf 123157382692916) (lf 2617434119) (lf 2617434119)) (lf 792726454291169416) (lf 6510223437) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 15301697636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 139103322218715) (lf 3440961)) (node (lf 7895918115861830975622) (lf 1135012671697289372) (lf 131407143297191) (lf 3424633)) (node (lf 123708011454609) (lf 127008023044231) (lf 132507057856721) (lf 138548935098396))) (node (node (node (lf 2751537159) (lf 15772074038) (lf 2751537159) (lf 2751537159)) (lf 7315267629) (lf 1080987069898670284) (lf 3375385)) (node (node (lf 29138736029701) (lf 16107110512) (lf 29138736029701) (lf 29138736029701)) (lf 12282388627) (lf 53332690001999) (lf 3490121)) (node (lf 102815008792731) (lf 106115691405495) (lf 893035) (lf 83572547584016)) (node (lf 55528894341157) (lf 1794253) (lf 2056371) (lf 138549069316126)))) (node (node (node (node (lf 1335431) (lf 1925155) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 13758931085) (lf 2072701)) (node (node (lf 9887797121270329483268) (lf 15302418532) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419407) (lf 14967038151) (lf 3309863)) (node (lf 30238247673875) (lf 9076653868811560468630) (lf 1585320401457348688) (lf 3375457)) (node (lf 10551960982613777399830) (lf 1597507) (lf 130307497500845) (lf 98966247473176))) (node (node (node (lf 11074084997) (lf 125355600674856) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 16040730831) (lf 141304224555201)) (node (node (lf 96217938911367) (lf 15772336214) (lf 96217938911367) (lf 96217938911367)) (lf 62125695639569) (lf 9224371956933029675162) (lf 3424565)) (node (lf 100615985504407) (lf 12953493677) (lf 1062977070778040516) (lf 3285391)) (node (lf 123705863954589) (lf 1630279) (lf 131407143362735) (lf 92369446043676))) (node (node (node (lf 11208302727) (lf 15772057652) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957384) (lf 7584096337) (lf 3482023)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 15101305037) (lf 3547567)) (node (lf 1261021641035644936) (lf 35738356244511) (lf 9076843046387410583718) (lf 3539321)) (node (lf 303139) (lf 5436399685) (lf 9445818464107210014928) (lf 98966650126366))) (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (lf 1417381) (lf 1794259) (lf 3490073)) (node (lf 10268876947) (lf 12148170917) (lf 53332689936415) (lf 3244363)) (node (lf 120409073868947) (lf 106115691307167) (lf 1925347) (lf 92368640737296)) (node (lf 95119098552453) (lf 1925327) (lf 1126035161941164210) (lf 12080930868)))) (node (node (node (node (lf 873787397950718084) (lf 16107462768) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 8707854109071898083468) (lf 16980599021)) (node (node (lf 112710479126669) (lf 1597547) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 16577650839) (lf 3506473)) (node (lf 47830836387863) (lf 1532059) (lf 193520556802128) (lf 3490145)) (node (lf 122606352326807) (lf 1630403) (lf 1957999) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 13893165199) (lf 141303352131776)) (node (node (lf 10035389090457605750796) (lf 125359358771296) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 91882494649641645491191824) (lf 68725718605853) (lf 3359031)) (node (lf 118209782161559) (lf 16980123821) (lf 1062977070777794724) (lf 3441009)) (node (lf 123705863954577) (lf 5839052807) (lf 62129856716849) (lf 13087506460))) (node (node (node (lf 11208417415) (lf 105565330604086) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 101553901350691461298487312) (lf 3293453)) (node (node (lf 14161207443) (lf 15436021862) (lf 14161207443) (lf 14161207443)) (lf 132504104607889) (lf 16980353229) (lf 3342661)) (node (lf 153933305774088) (lf 4362592311) (lf 128108608659625) (lf 3416479)) (node (lf 1466531) (lf 1477224662940811272) (lf 9445818464106941382832) (lf 117658348077086))) (node (node (node (lf 84122371432583) (lf 125357211287616) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 1728709) (lf 3375389)) (node (lf 86321931657349) (lf 34638307581975) (lf 6376054815) (lf 3359055)) (node (lf 1286173) (lf 864796144299262110) (lf 62129722662957) (lf 9664225296)) (node (lf 125905424130181) (lf 1679437) (lf 1024101) (lf 12886237248)))) (node (node (node (node (lf 2483101701) (lf 16912769148) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 7449747535) (lf 1153060609606910172)) (node (node (lf 918828892453707908) (lf 983107) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695688745) (lf 1843353) (lf 3244331)) (node (lf 47832446984211) (lf 12550824091) (lf 17248821457) (lf 3424615)) (node (lf 8191075032088930599054) (lf 6778626117) (lf 7584211023) (lf 126454038577176))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 1333091880732491784) (lf 8781650092566125265038) (lf 3227907)) (node (node (lf 7674566190327676371080) (lf 131956428636256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 68725718491165) (lf 3522871)) (node (lf 100615985488007) (lf 16980025501) (lf 196819964190758) (lf 3539313)) (node (lf 123705863938193) (lf 98531217821735768159698950) (lf 1657386792527724592) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 132506252353741) (lf 3227925)) (node (node (lf 15944596496403) (lf 983147) (lf 15944596496403) (lf 15944596496403)) (lf 12282405043) (lf 9298167940976811278492) (lf 3342663)) (node (lf 720660063086346376) (lf 4228341791) (lf 128108541542568) (lf 3441023)) (node (lf 55528357437477) (lf 745551) (lf 2023635) (lf 10604077086))) (node (node (node (lf 92918464454789) (lf 131954281152576) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 120960373522580) (lf 3522845)) (node (lf 10268876933) (lf 1396149973036613654) (lf 123710025097375) (lf 3424599)) (node (lf 1279072873654419468) (lf 21475369022) (lf 110016824868412175078228012) (lf 131951059927056)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 16577781975) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc32476c3b50909 0x1c4a182c3050bc2 0x1444186c66b0e92 0x23c616f830891df) (w 0x122a479c3630c4d 0x55433386550dfa 0x1bf247bc4eb11eb 0x23ee37088f98eba)) (q (w 0x1c0432787210a81 0x82c47ec48b0c9f 0x1d7435b48ff876a 0x23ca481c6671203) (w 0x1d5c3aa48f389e2 0x18c03480028eab 0xd8410282f8920b 0x1a7c0f48253120f))) (q (q (w 0x18fc31d86410d06 0x2ca484c0030c72 0x17ac2a5490b852e 0x4740a8490d8bc2) (w 0x24462cc8624921f 0x121c489c8f90ccd 0x189a48bc155122b 0x193637f864d0ebe)) (q (w 0x246627f84fb07e9 0x1d6a48dc12105f5 0x4b400b491d8eba 0x1934243491f824e) (w 0x5d2490c12109ee 0x18a2491c2e705ca 0x2122492c6550eb6 0x249e42888550b02)))) (q (q (q (w 0x982494c5db0c3d 0x19e21b4c36906de 0x1d743a246798eae 0x2494361492b8eb6) (w 0x6e4440437b86f6 0x1bb2492c8c10fca 0x1d74387492d8ea6 0x1454498c75b125f)) (q (w 0x19543ad86269267 0x1aba49bc6c3126b 0x1c3c28a46af8e92 0x1c8439d87009273) (w 0x24f62c0852e9277 0x1214497c92f0df9 0x250638c8716927f 0x251628a89438d96))) (q (q (w 0x180c18449478702 0x252e32887629293 0xe124a6c9330c4d 0x23241304945928a) (w 0x253e0e981ed03ea 0xe0a4a8c3570c4d 0x254e3ad86550d86 0xbe44aac9010d85)) (q (w 0x6a40ce49578706 0x256e274851292b3 0xe0a162c2c504c1 0x1adc17c495d86ae) (w 0x25863ae873492bf 0x40442949638e3a 0x191e323866492cb 0x1bca332c6510cf9))))) (q (q (q (q (w 0x94c1f086a10e1a 0x259e10f830a8cfb 0x1a8a212c4250909 0x1212351c2530c96) (w 0x87c1824969875e 0x1664314496b86da 0x25be134826092db 0x25424b8c7570d59)) (q (w 0x5a38bc7171296 0xc12450c81b1142 0x254c31349738432 0x74c0ea824c92eb) (w 0x1d1e3a4874692ef 0x1d7438e49798d8e 0x25ee2c085ce8e3b 0x25f62ef85ed0615))) (q (q (w 0x94a4bfc607095d 0x25843ad46a18d42 0x162416485d88eb7 0x26064a9891092c3) (w 0x260e32a86fd090d 0x261e28a89858e1e 0x1f563e587d5002d 0x4ae09881350256)) (q (w 0x2004443891f0fad 0x180c185412b8256 0x247e2748986826b 0xdfa4aac95506fd) (w 0xa6c1c2498786ae 0x257e32a895e9313 0xbe24abc35712ad 0x1b0c1bf498b86ae)))) (q (q (q (w 0xd5c4aa82f8931b 0x1a4c3a486c692ab 0x26462558504931f 0x264e0d2819d0866) (w 0x12124cac60b0bdd 0x195437e899789d2 0xf84496872a9333 0x1c0c242492d8b4e)) (q (w 0x13a417c86bd0ca2 0x1d2437f465186ae 0x12144cdc75f0dff 0x267e1ad8382933b) (w 0x1bf632a86fd0909 0x1c4c4d0c7490dc5 0x14544d2c3db1347 0x1d7c3a486b8934f))) (q (q (w 0x26a631382f90d73 0x18fa4d5c0730ecd 0x26b6001869f0e86 0x9824d7c44f1271) (w 0x1d2434949b1867a 0x26c619589b08d27 0xbca4d9c0290475 0x1fc12849b585be)) (q (w 0x5a426684ae936f 0x26ee31085149373 0x26f6196834104c1 0x25324dfc9310c4d) (w 0x27061ad894d89e2 0x6940cf831b06e9 0x192632586488637 0x982325c2e301b5)))))) (q (q (q (q (q (w 0x23c4179837104de 0xb942f749c385be 0x250428749c58c16 0x271e47984f10ec6) (w 0x1af44e4c7190e05 0x27361a586269397 0xb9413049cf8612 0x274e227851493a3)) (q (w 0x14444eac94306fd 0x24fe49f851093af 0xbf24ecc44f0a2d 0x45c47b49cb9396) (w 0x276e38c86e691ef 0x194c33849dd8d2e 0xda24efc1570ce3 0x27860d6838d066a))) (q (q (w 0x14524f1c10b02a9 0x18fc00149e588aa 0x23bc0ab49e78c82 0x27a60b381a091df) (w 0x27ae27484f10fad 0x1cca4cac4731329 0x274418449ed8d46 0x1a624e8c1d5044e)) (q (w 0x194c35f46998ca6 0x27be10e82608d7f 0x1d44f8c44f07b5 0x194e32986b493e7) (w 0x145a35ac9ad04a5 0x113c1ea49ad9346 0x1a7e34f825293eb 0xf824fbc07507b1)))) (q (q (q (w 0xc8c13046ef8dde 0xcec194826093f3 0x1ce639d873893f7 0x5a425749fd8e2a) (w 0x1ab43ab866893ff 0x1b9639d86e48d5b 0x28060ab87578cda 0x1dba501c6c70705)) (q (w 0x27c2502c07500e2 0x145a4f8c0751402 0x28260ab8a07861a 0x552505c58d0a61) (w 0xa481c2ff1206 0x122231cc63b0c72 0x1cec34a463b9396 0x188a4e5c66d0d2b))) (q (q (w 0x122a381c7031296 0x4640aa494b8216 0x18fc4828003141b 0x5a41fa463f8c82) (w 0x19ae3a4866a8c83 0x283e0a889058d8e 0x27b2508c4e9127d 0x189c14285a706a2)) (q (w 0x1ac0ab49ed8c46 0x28562fd87da9427 0x14ca2dbc5b70a29 0x24140aa4a178756) (w 0x55250dc3851433 0x287e3338a1d80ea 0x55a510c4e90a21 0x78c11d4a2381ce))))) (q (q (q (q (w 0x195435b82fc944b 0x289e04a80c28cab 0x24be245892f0a29 0x30a3abc75702a9) (w 0xdb40d24a29859e 0xd6c27886269457 0x28be08581a4945b 0x20aa512c0751449)) (q (w 0xb9c2f74a3189d2 0x12cc5084a3388e2 0x28d60b280da9423 0x11c41738a3781e6) (w 0x277e4ef871a9473 0x1f0a510c70f1441 0x250c28b4a3b855a 0x2f42058466947b))) (q (q (w 0x1d743484a3f818a 0x20c06246b78d6e 0x24861b189209483 0xc7e190831f0bdd) (w 0x2ca190c3170689 0xaac1c24345851e 0x27e619789f89487 0x1902520c2d51481)) (q (w 0x24640d281a1086e 0x283c1c24641872e 0x13dc1ad86269233 0x8f44e58156941f) (w 0x1d411e4a4580ea 0x4c0078146948f 0xed427b848a828f 0xe3415f89f89493)))) (q (q (q (w 0x2936489814e9497 0x312527c45307b5 0x16643114a518156 0x29563a4875e94a7) (w 0x27e252bc13d1141 0x98252cc33311ca 0xc2a19ac325066a 0x16c252dc05900b6)) (q (w 0x258c29e4a5d886a 0x14942a549638b76 0x1d263a4873694bf 0x14f2530c7350b79) (w 0x16642dd4a638b32 0x1c7e52a871e94cb 0x154a390c73b0e41 0x42c185473b875e))) (q (q (w 0x1d243714a558406 0x1d26143838c8dc7 0x299e19789f906d2 0xafc534c0ab0531) (w 0xcbc4fc8a6706d2 0x29ae113830694cf 0x1502536c8f90e89 0x29b42434a6f875e)) (q (w 0x266e4cd848694e3 0x25ba539c5990a7d 0x1442a7496f8512 0x1c6437383da94eb) (w 0xc601885328dcf 0xbca53bc45307b9 0x19240014a798bd6 0x15542ff854e8c93))))))) (q (q (q (q (q (q (w 0x1cc1ee4a7b8a4a 0x29fe16089f894fb 0x1d261b58749060d 0x2a061c6836b13f1) (w 0x692541c3b50a85 0xc541bb4a858156 0x2a1e12c834686ef 0xc1a544c1fb05e5)) (q (w 0xa341854a8b8522 0xdea546c2df11e2 0x1b8c1ed437b8b32 0x2a3e22985990b7a) (w 0x23c2548c60114d5 0x2a341bb4a938c02 0x9bc179437791e2 0x1d8c4e4848c952b))) (q (q (w 0x13dc1ad837a952f 0x80c1a5830486f7 0xab4155877e9533 0x1b3636786cc9537) (w 0xdcc182828f0349 0x2a7e1438304953b 0x283a550c3b50a81 0x2a8e27b899b9336)) (q (w 0xdde54689c306ed 0xe32552c2ab0f01 0x982553c1b906d2 0x1f3a554c337064e) (w 0x9641a44aab89ee 0x14942a4434984aa 0xdac54f838c955b 0x2abe1b68304953f)))) (q (q (q (w 0xe0a340c6cf0d01 0xd6c4a94ab192f2 0x4844364953941e 0x29fc5404ab38fce) (w 0x2a062f1853494ff 0xb8c0a44ab58c3e 0x13dc313414985be 0x10f621e890a956f)) (q (w 0x18321a2c0530689 0x15b42d9460d8ae2 0xf261cb83c88b67 0xf2a1e6c3970799) (w 0xe541d643cb872e 0x8b60ea822c875b 0x8ba118c1d50461 0x15b42d8422f83aa))) (q (q (w 0x164e2b585928b63 0x7fa2cac56b0b29 0x74c0fe41ff83a6 0x8060e9820083fb) (w 0x2972485c1d312dd 0x159c2bf496f8ada 0x84e0e882128aff 0x85210bc1d1042d)) (q (w 0xe441d2421583a2 0xefe1c983be874b 0x7a22d3c5690b4d 0x73c0f541e9839e) (w 0x25ae09f896a83d7 0x2742524c1171491 0x6bc32049d18c02 0x109627a84248c83))))) (q (q (q (q (w 0x270a52ec1b514cd 0x73c48449c3951a 0x191632280029213 0xa31ec63d0005) (w 0x1a6c12940038c86 0x94e34e82528c87 0xf8234dc6eb07c1 0x1bc41f0469d8dda)) (q (w 0x1bb637983e08dd7 0x10a21f0c6f507c1 0x1d042fe44298dee 0x10a63ae84288bfb) (w 0x19fa337c7190cdd 0x1b3c32e467f8d9e 0x190e3a886428cbb 0x18f234dc7510d35))) (q (q (w 0x1d4c129463d8ea6 0x1a763a9869c84a7 0x1a1232fc7430cbd 0x1d0c34646858e86) (w 0x1b3e3a186d28d1b 0xa369c7430db5 0x1cbc37540038e5e 0x195e38686568db7)) (q (w 0x19ca32cc70d0cb1 0x1c3436a46738e1a 0x1b7638686dc8dab 0x1912375c70d0e15) (w 0x1c3437646458e1a 0x196e360865a8ddb 0x19d2344c6c10d11 0x226400b46758d82)))) (q (q (q (w 0xfae1f580168d83 0x5a1ccc399002d 0x1fe400b4395872a 0x1bce44b80168de3) (w 0x5a1c7c38f002d 0xe6c00b4397872e 0xf961f280168737 0x5a1f8c3f1002d)) (q (w 0x223c00b46f59052 0x1c2e43880168def 0x5a386c8a5002d 0x221c00b4719913a) (w 0x1d0642d80168e5f 0x5a3a1c893002d 0x222c00b47518f2e 0x1d7642180168ea7))) (q (q (w 0xfd200bc7b7002d 0x1ff41fa4015802a 0x2e00583f48f2f 0x1e5a008c01107e9) (w 0x204c36043f59026 0x1bc60e686f08d83 0xe3a379c8110de5 0x7641cd438f8ff6)) (q (w 0x1bd63f586f48737 0x1c2a37bc8090ded 0x207c386470b8fee 0x1c6640b87188e1b) (w 0x1d02397c8010e5d 0x20343a147418fe6 0x1d463c587508e87 0x1d723a9c8050ea5)))))) (q (q (q (q (q (w 0x1eb400b475d8fde 0x1e5e4e88304802f 0xbcc54a802f03fd 0x4400a88a08f6f) (w 0x22823fcc8e10016 0x246a3fec1330252 0x18042a7481386aa 0xbea421c2211053)) (q (w 0x21c63b2885b8d7e 0x176430482c90685 0x221e2ad85810c3e 0x14c41708585068d) (w 0x156c0fa8a7905e6 0x164e13a85929117 0x212a447c2e305e5 0x16644254893876a))) (q (q (w 0x7cc179489790a2 0xe6244ec2df1133 0x187a452c97d043e 0x17cc46745938b26) (w 0x21224e8c5f112fb 0x2ae62f98a678bea 0xafc55dc36b0719 0x12c42884abd9552)) (q (w 0x2b061ce847e957f 0x178c2a985970c49 0xa2414980bc9587 0x2b1e22783dc958b) (w 0x1ad24d6c9ad07b9 0x18da35ac207041a 0xafc1304ac986f2 0x43c4f342cb8596)))) (q (q (q (w 0x1664105853e9597 0x2b3e2728626959b 0x16f2568c0e302ad 0xab41c249bb9376) (w 0x159c2b485ba95a7 0x7440e7823895ab 0x140423989b895af 0x4ec06d49b98c0e)) (q (w 0x594171847588ea 0xb2c3c040f181e2 0x26ea56cc81b11c2 0x198a4ddc71b0e7e) (w 0x11c56dc1250006 0x1bb4393857e95bb 0x2b7e08c86488e4f 0x2b8603480630c91))) (q (q (w 0xbea571c9310a21 0x8243248ae5821e 0x2b8411f823d03ca 0xdb41844ae195ca) (w 0x2b9e30182df0286 0x1442574c6950e95 0xc3304aeb89ca 0x198625a8aea8007)) (q (w 0x2b72575c40f013d 0x55411e80df01c6 0x2b7634c867102ae 0x21da576c5f310c1) (w 0x37c0a84aef8be6 0x82c2a04af1821e 0x2bd62f9888c95e7 0x22a2570cae107c1))))) (q (q (q (q (w 0x14043fc4af78be6 0x37c3224af98a06 0x4400a870a95f7 0x2440634afd8016) (w 0x82610482fc95ff 0x2c0605380950179 0x2c0e43b8ae710c1 0x5521afc35f0c4d)) (q (w 0x2b2a582c0630226 0xd8c17d4acb8232 0x2b7a584c115160f 0x55c578815501c6) (w 0x2bc62fb88cc95bf 0x5044504b0b91d6 0x51452b4b0d8276 0x9f413f862494af))) (q (q (w 0x9f413f8628961f 0x2c4e06e81569623 0x18c0aa80470475 0x1be258ac6990ce2) (w 0xdcc53446f98d36 0x55411b82fc94d3 0x55a11bc6710d7e 0xd343504b17804e)) (q (w 0x51409e870c9633 0xe00180ea9637 0x14f258ec0490a81 0x55a213c421084e) (w 0x1a458b4b1f80ea 0xccc19887c6962f 0x2c760238b1c9643 0x8ea591c6710e9d)))) (q (q (q (w 0x110c3774b2580ea 0x215c3168868964f 0x37c2614b2990da 0x1bbc36d89e70e12) (w 0x226c316886e9657 0x15a43114b2d9146 0x2cc61a88626965f 0x554591cb230c09)) (q (w 0x2cd6236847e9667 0x279c34f834f06fd 0xf6a1a7cadb160a 0x107c3114b0580ea) (w 0x2ce62768b378a2a 0xa59dc35106fd 0xec1ca4b3d8196 0x2d0622883dc967f))) (q (q (w 0x180c0c585070931 0xf9c1058861024a 0xefc1d6823b07c6 0x198c3698019004a) (w 0x42c02480cb167a 0x5540ab86db0dde 0xf741ec8443075e 0x276c59a839d00ea)) (q (w 0x11b408286710d32 0x18143de874f0e9a 0x142c25c84b3097a 0x223440388c705d6) (w 0xc3a331c4b10be6 0x38c1a74b43844e 0x231c03a81570196 0x1a6a1a7c88d100e)))))))) (q (q (q (q (q (q (q (w 0x7ac1ed86830886 0x40318049162a 0x12d425d8a1d069e 0x19c44ed833f0f7a) (w 0x18143a7874d0d9a 0x231c175829d0546 0xccc43b434f911a 0xdfa1a7c34f168b)) (q (w 0x55c07186451632 0x46419f87bd00ea 0x1b343388a1d021e 0xa7415186050e9e) (w 0x2d144468807118e 0x18c506434f869e 0x198c1a788ce941b 0x2c5c1d2434f8be6))) (q (q (w 0xebc03a844707b2 0x2872331c46d0932 0x2c543244b198216 0x55c58b80cb03d6) (w 0x1d41ec868902aa 0x126433183af0dae 0x201c17586031632 0x1a262368671111a)) (q (w 0x82c58ac0250475 0x17fc03488c502ae 0x42c08786630c8a 0x8dc506888d100e) (w 0x231c35186a10dae 0x198e3388699100e 0x2184331834d06fd 0x1b34151829d0d12)))) (q (q (q (w 0x18143a689db0e9e 0x2504288851709c2 0x1442331c6050e9a 0x1d344a0868989e2) (w 0x2c0e58187db0c0a 0x23141e385ff0931 0x8ec078820b0dee 0x55c56f80250f7a)) (q (w 0x201c324801900d2 0x43c0858a0d111a 0xf8258bc1150fb6 0x231c58b84e5088e) (w 0x1074270846d111a 0x25042888517046e 0x1d3c3a686710d32 0x8de3318b030c0a))) (q (q (w 0x2c00a80110ded 0x17cc1a782368cc7 0xd3e1ce8b34846f 0x2c0e0f28069047d) (w 0x5540ab80471679 0x181256bcad7047a 0x23c258bc6950e96 0x41c3864b458c06)) (q (w 0x2d265918150968f 0x55c5a5c9cb047d 0x2d3e4ed874c969b 0xccc52cc81f14b1) (w 0x2d4e06e834e96a3 0x2d56236810508fd 0x181259fc1d3167d 0x2d5e1c2897992f2))))) (q (q (q (q (w 0x2bf25acc143061d 0x11740614afd90fa 0xf0421f4b5b815a 0x140c056845d0b52) (w 0x8dc5ab887696bb 0x1ccc2d342378be6 0x2d8619988ce96bf 0x8de2f982370be2)) (q (w 0xf825b1c30d02a9 0x32c59e86490cc2 0xa7415186a096cb 0x16ac113854a96cf) (w 0x2c008872e96d3 0x2bda5b5c8af002a 0x268c1ee4237846e 0x1b3459d49a38a2a))) (q (q (w 0xe0c4c7823c96db 0x1a6456e8ad696df 0x26b438d83a30ce2 0x254256bc0750a2e) (w 0x8dc5784add95c6 0x2dce366837e96e3 0xf6c33e8b6d0dd1 0x12643e283af0976)) (q (w 0x237c40c846d067e 0x220414e82a3113e 0x1b341c24b7580ea 0xebc236849896ef) (w 0x2dd45bb86e907b6 0x220427080750a1a 0x145a5bac4e509da 0x8342a049a5934a)))) (q (q (q (w 0xf0446b80e30c92 0x2cd426b84c90ff2 0xf6406e80cb073a 0x19ac4d0815502ae) (w 0xdfc36186c70e3a 0x19f41a8833f0f8a 0xebc4d2844707c2 0x237c40c846d0932)) (q (w 0xa8c14e8075113e 0x8f40238b6496f3 0x19ac349815502ae 0xf641d183850d8e) (w 0xebc22386e90e36 0x2de424c8ad716ee 0x1f940a18b7508da 0x138427684e509e2))) (q (q (w 0x227c46f881905d6 0x23345b888eb1102 0x22cc435860300ea 0x24dc1bf4ad7846e) (w 0x2d9633e8351126f 0x1f125bac2030475 0x2dee25a8b79867e 0x2df61fd844316ca)) (q (w 0x2cd25bfc6c706fd 0x1c6c1ce86711626 0x2df44d1c5151346 0x23ac44f88df1032) (w 0x1d414e82a30962 0x11c5954b139102 0x5540ab8b03047a 0xe14363866b0d26)))))) (q (q (q (q (q (w 0x237c40c8b7b00ea 0x110c46688eb113e 0x2ddc38d851507f6 0x19f2581c8811626) (w 0x150446b4b139662 0x80c02489b1044e 0xd2c1ad830f15b6 0x227c47088191036)) (q (w 0x21ac16f88b30c06 0x5540ab80cb0216 0x38c1bf80750ce2 0x19c40ab871d0d9a) (w 0x1c6c3878b7900ea 0x22cc56b8b030a22 0x8dc5b888eb1102 0x2c0e3358b7e95af))) (q (q (w 0x12ec1f08adf95be 0x227c46f881916f2 0xd5c47580751102 0x2df627284ed1102) (w 0x19c43778ae50c7d 0x1c6c1d1839f0d7e 0x18fe03a8517135a 0x1d440c8adf16f1)) (q (w 0x111c44f88df07c2 0x13b42728b7d0c7e 0x23ac44f88df1032 0x18fe4408357119a) (w 0x2dec151829d16c9 0x23ac44f88df1032 0x24043498ae095bf 0x1d9436186c7159e)))) (q (q (q (w 0x110c56f8b770706 0x206425889a307f6 0x1d4466889f11be 0x2b7e31f888106ae) (w 0x2b72570c91d12a1 0x22cc56b863f15be 0x18fe11b8b711102 0x1fe2482c90502ad)) (q (w 0xbea266c4dd099a 0x2b763618ad79202 0x1b941ee4adf8706 0xe8c1ec4b658cda) (w 0x2dee26b87f896f3 0x8ea5bec39f07c1 0xccc4754b7f8416 0x8de31f823716e2))) (q (q (w 0x23aa31fc6070ff1 0x165c3114b718bee 0x64432d80a29703 0x199c1b18ad68147) (w 0x196e35c88f28323 0x117426f81ab017d 0x189a35cc3ed015a 0x16ac2a84ad795c6)) (q (w 0x2e0e0858a1895c7 0xf625c2c9050705 0x4459f4b87873a 0x2e2e00583ac9713) (w 0x24045c6c35705f5 0x13b427286ec971f 0x13b427286ee9723 0x2e5635f82f89727))))) (q (q (q (q (w 0x1a425cbc91d0c49 0x250c288495f92be 0x272e4e581549733 0x27e2233c42b08cd) (w 0x6d452e8a4b052a 0x2e6e25e851094bb 0xb3616682c104c1 0x126236cc6d9077d)) (q (w 0x14525cec10b075e 0x5a5cfc157061a 0xe5a5d0c105020e 0x3d45d04ba381ea) (w 0x1524148822c9743 0x19ac5014ba58a9e 0x2b7e1ab8ade9407 0x30a5d3c4a70c19))) (q (q (w 0x29aa5d4c2c30156 0x29c05e4a6b86e6 0x2d060388b409757 0x110c1ea84210a29) (w 0x2ebe0328154975b 0xeb25d8c68d0429 0x109c28a4bb3881a 0x2ed602f824a884f)) (q (w 0x1914565821105f9 0x14f25dbc6a10d3e 0x109c20fc41f0836 0xe4c1c883d4884f) (w 0x31401580c29773 0x13be27785149777 0x1d325dec219060d 0x114428a4bbf9282)))) (q (q (q (w 0x314015809e9783 0x42c182402b8186 0x2f16315861e9787 0x2aea5e3c5810c3d) (w 0x2f261938aa9059a 0xf2a55bcab70f99 0xed45474bcb8856 0x29d60278a74951f)) (q (w 0x269a5e6c5830bb1 0x13c43e64bcf876a 0x2f4e4c2851097a3 0x2f225eacbbf0a29) (w 0x2ac0ce4bc98c5a 0x16f44fe851697af 0xec29581fe97b3 0x2f7653c853297b7))) (q (q (w 0xbcc5efca9503fd 0xa3c300822e97c3 0x2f96237847e97c7 0x14c25f3c5f51041) (w 0x14525f4c58503f2 0x14942984beb89d6 0x2a2e14a8a8a97db 0x2fbe09c813f0de9)) (q (w 0xc125f8c3b50915 0xb2c4f04bf38406 0x4742434325864a 0xec4212842893c3) (w 0x14f2212c8f90b3e 0x16e2214c48b1276 0xdb45e8475b8eb6 0x6940d681749277))))))) (q (q (q (q (q (q (w 0x1c45474bd1834e 0x2fde47c848897eb 0x2af25fcc6e107b5 0x6640c44abd838e) (w 0x4742444197832e 0xf5c03887768333 0xe441c9844108ca 0x2ff629285ee97f7)) (q (w 0x19325ffc0e502a1 0x2a5a326c4e906ae 0x1c1254bca0f09ee 0xa5c0d2485b90b6) (w 0x26664cc87449803 0x2102601c5f11145 0xe4c4fa4c058bea 0x18143a689db0722))) (q (q (w 0x30262c08af4980f 0x18123a3c7470c09 0x148a536c19914da 0x692605c62b08ca) (w 0x2c1c74c0d8162 0xe4c1ec4c0f802a 0x2d3c3024c118722 0x1d4608cc11169f)) (q (w 0x3056296847e9827 0x11fa60bcc13104d 0x13fc6064c198756 0x306e1e08ba4981b) (w 0x30763a288f90331 0x1224489c91302a1 0xd561aa8ad6983f 0x57a246c9130919)))) (q (q (q (w 0x174a489c1b10106 0x2b741bf4c218b56 0x308e155838295bb 0x1262612c4390b61) (w 0x16042984c278282 0x30ae03881549853 0x175a328c20b0ca1 0x165c3bb889b05aa)) (q (w 0x14f42208451089e 0xe461c8839307aa 0x692616c4e912a1 0x1262617c34b0142) (w 0x1d143024c318786 0x30d63a3875e9867 0x176261bc31702e1 0x446074c3985a6))) (q (q (w 0x9dc2ca4c0f912a 0x30f629285329877 0x2e3261fc4f912fd 0x9d42ca4c41823a) (w 0x31164d086c69887 0x1892623c2ad0b79 0x24cc3144c4986ae 0x313627488ec9897)) (q (w 0x313e2318097018d 0x301260bc55b182d 0x21bc44f88a30666 0xdfa628c89f0be2) (w 0x31561ab8c5392f2 0x1d3c62bc6cd130d 0x227c3028c5110b2 0x3146270851490b3))))) (q (q (q (q (w 0x157a62cc5ad0ba1 0x26643024c5b8466 0x317627585109333 0x2a225a7cb4f07b1) (w 0x318607f8c5f85be 0x1384631c4410a45 0x319e301830e98cb 0x127444489991109)) (q (w 0x266644f8393093e 0xbca634c2210615 0x3b41794c6b8202 0xe4c5314c6d83ea) (w 0x18ac60b897a98df 0x31bc444889b17f6 0x121429e859709d2 0x1d3447c871d13b6))) (q (q (w 0x228c44686050e8a 0x1e541c985f10be6 0x1e525fdc8851332 0x26c2637c9991826) (w 0x1fec2f888a314d6 0x17d442082df112a 0x21645fd88910c02 0x27243b18a0e97f7)) (q (w 0x1f4c08b8a9698e3 0x1e541c9888517f6 0x182c51947d39332 0xe9c59f8261181e) (w 0x1fec298852f03e2 0x303a442c859112a 0x16142c18261138a 0xf041e385ab110a)))) (q (q (q (w 0x1fec2928a7b0a96 0x15642368603112a 0x209c57a88590442 0x22164cc87951826) (w 0xe442e98c090c69 0x11042f9888d182e 0x14f45dc82d50b2e 0x1c438e89db0eee)) (q (w 0x181460887450e9a 0x226c41388851122 0x126c4448c071826 0x26643ca83790726) (w 0x7d44da43918fa6 0xe44199886e8eef 0xb121c8cc03180a 0xaf42e842c58572))) (q (q (w 0x93a3e9c9bd0b56 0xc1a437c21d057a 0x12941f048858c02 0xd8433e48898806) (w 0xec0fe49c586ba 0x2bd6297826f152f 0x84a5dcc33f0f69 0x84e29e85410502)) (q (w 0x1d425fdc5251085 0x1e8c0058011002a 0x11c407a864a9807 0x131c2398c3e980b) (w 0x302608e82fa980f 0xb41234c0f9202 0x3f454a4c118072 0x7bc163824a9827)))))) (q (q (q (q (q (w 0x155c5fd41ef80fe 0x48c10481e897f7 0x1a8434f86450d0a 0x826274848683d3) (w 0x48435e89c9090d 0x247450746859236 0x23f260bc6c31237 0x3f454448fd876a)) (q (w 0xb7c09981290de2 0x31ce27888fc987f 0x23da63acb0302a1 0x269263bc075076a) (w 0xdac5de4c79889e 0x1bc1558b84977b 0x31ee0e88aa0970b 0x29ce40a8a731015))) (q (q (w 0x2c960e781d11649 0x1fa42ab855b14e5 0x1d3c34c81d1164a 0x2262539c7450e3a) (w 0x5144b34899820e 0x31f62f8881892cf 0x7d463fc5f3100d 0x31f4199881c9903)) (q (w 0x20642ad8c7e9907 0x91c03c876c990b 0x2d5c10d829b0562 0x1ddc07a89b10de2) (w 0x22642f9880703ea 0x206416f880f039a 0x320c3fa8c7d103a 0xdda403cc85102a)))) (q (q (q (w 0x1f2423f812f0bbe 0xdfc288835b0962 0x1ffc366894109d2 0x181424e874f0e9a) (w 0x31ac3fa8a9517b6 0x203c0e683330202 0x31f440e881905be 0x31fa3e4c789100e)) (q (w 0x1f24302880794e6 0x127c3c447c99032 0x200c40c8605100e 0x1ddc63f47c98f92) (w 0x201e44c86f09007 0xb7c185821f01ea 0x7cc016824c902b 0x134178824c94e7))) (q (q (w 0x1f241808a730de2 0x15c403430181a2 0x20540688301060e 0x3204126430185be) (w 0xc0c53986f1009a 0x206418087c901a2 0x26c42f8881c8603 0x73640c880f039a)) (q (w 0x86418282890491 0x73618087c9039a 0x732180c1171545 0x206440188191902) (w 0xc0e61f8c7e839b 0x2c92378c22714bd 0xdfc3fa47c9962e 0x1cc3b648038386))))) (q (q (q (q (w 0xd2c080815f1006 0x8ec02f86cd11e2 0x2064302874f0d32 0x7343f481cf03a2) (w 0x1ffc63d880a839f 0x1c740e786030c02 0xc0c40c86050e8a 0x13a431141cf9032)) (q (w 0x73c3e487888607 0x7360e687e91032 0x73e35d87210a7d 0x30ca3b6c5ed05e5) (w 0x7444c587899202 0x1fd20e6c1cd0fe2 0x73640c81cd0666 0x8ea0e8c1f91415))) (q (q (w 0x114428b47c995d2 0x1fc610e8ae28fd3 0x7360e68c7d1039 0x1fd62a584350795) (w 0x17d440c47ff9086 0x201e2f2847e9007 0x2942405c1c30719 0x2056041880f8576)) (q (w 0x130a40cc35b06fd 0x1804378481d87f6 0x297e22085148de3 0x29ce2a4821d1849) (w 0x1762551c05f0475 0x1742571c58708be 0x17c1ee4ae98536 0x1c7e38f8a52964b)))) (q (q (q (w 0x7360e688030fd9 0x30ea3cac9990f29 0x180453547ed882a 0x259e30189669007) (w 0x2222437c55910dd 0x15643f848898ace 0x1c9e2b387268fe3 0x2b0a4ccc62f1579)) (q (w 0xf8c35c4a6b8bb6 0x109627a84248d73 0x15423e9c5590fa5 0x31b22a6c54d0bba) (w 0x1114212455185c6 0x7340718afa884b 0x2b0e00a8b88957b 0x8ea4d5c0751355))) (q (q (w 0xf6a57dc20d00c6 0x4442444b898882 0x24540a84c25876a 0x14fe13f853e9877) (w 0xbc3db807b0731 0x14f261fc1d30bda 0x4740a94c6d876a 0x29c6538860498f7)) (q (w 0x23243314c7d89ee 0x31fe08884868cc7 0x2e8a640c3b50911 0x6a40ba4ba3820e) (w 0xbf2641c1a5034e 0x9940f54c85823e 0x4045ef8c6a990f 0x32264e888ea97bf))))))))) (q (q (q (q (q (q (q (q (w 0x32242fb89d11199 0x17c44704c8b8666 0x91a647c8e5191b 0x15b44fc82c50522) (w 0xf42ad87ec9923 0x322c1d58a170a6a 0x2040f98a790666 0x137c23f4c938202)) (q (w 0xf941f88395192b 0x32661d6847e992f 0x2d4264dc33313a1 0xae41628c9d991a) (w 0x17b464b8057048e 0x15440fa82f303ae 0x324c080815b1916 0x56e19883230666))) (q (q (w 0x86c645cc9d13f1 0x1ec0af8389048e 0xbcc0eb85ed192e 0x324c080855103ea) (w 0x32760ad83310666 0xfbc2b584690ba9 0x86c2ae89f907d2 0xe2c12382510446)) (q (w 0x57c64881c30712 0x17b41718c9700f6 0x324c08082f303ae 0x324619883230666) (w 0x271a647c333191d 0x21ac3c084bd08a2 0x326c3f288eb0f8a 0x22944e3c3310666)))) (q (q (q (w 0x16b41e4805c914b 0xc144e343c9852e 0xccc4528c970436 0x324c64789f90662) (w 0x70c64e8c9103a6 0x56c0af83870366 0x12a464c48a58202 0x11c4602817307ce)) (q (w 0x57c0d988a5138f 0xcc41918c930202 0x325a452cc9d02b6 0x30fe0e98101187e) (w 0x18ca64ac3ad1929 0x14146004c978666 0x101c64b8c9b8ba6 0x101e1f1838d0822))) (q (q (w 0x10342028c9b0c65 0x32541f1840708fe 0x271c0b58369071a 0x1ec61f8471180a) (w 0xb14452815d048a 0x32440e98c8f13f2 0xc8c198815b193a 0x324c080832f0666)) (q (w 0x17cc450415b893a 0x17cc47042458dee 0x121a452c8c9080f 0x27e609089c789ee) (w 0x230461fc5f3116d 0x324e2f888c29923 0x56e0ad88c10666 0x135622f84d50a45))))) (q (q (q (q (w 0x16e42de82670e4d 0x24ce4998a52992b 0x271a64bc4f30c45 0x13d433e49c7822e) (w 0x2a64dc1cd09e6 0x11fa64ec46108b6 0x45c0aa4c9f8bd2 0x14541fd85109943)) (q (w 0x27b60e689ec9947 0x18e235ac1cd0d69 0x73431e4639839a 0x19260e686488c7b) (w 0x19124f3c1cd13cd 0x7343504645839a 0x1a8e0e686a28d43 0x190a34fc1cd0d3d))) (q (q (w 0x7341294643839a 0x2b6e0e68ada84a7 0x19f2589c1cd1625 0x7345b3467d839a) (w 0x2cae0e68b2a96cf 0x2cf2001c1cd0005 0x7345654b3d839a 0x2ede0e68bb69597)) (q (w 0x7a24e2c1cd1389 0x110c33e41cd839a 0x1e9c24e88b283d3 0x1b6e36d8708994b) (w 0x3340c74709903a 0xa9c33e418f8196 0x8842ab854a903b 0x11443c14ca78a4a)))) (q (q (q (w 0x32ae5b987649953 0x16f2516c35b145a 0x443a94cad889e 0x32be45e80150016) (w 0x2d9a658c64907c1 0x32ce1bf8385069a 0x32d6127802f0491 0x27ba65bc5e70c3d)) (q (w 0x32e62a689ef83aa 0x32ee27a83b10909 0xd0a65ec1171875 0x153a65fc25504b2) (w 0x33062ff8223078e 0x27213fc27f0b4d 0x1804634409d84ee 0x31a6083847e84ef))) (q (q (w 0x154a661c2030e75 0x17d44704cc58442 0x33262f888e4998f 0xf2a665c601194d) (w 0x14242914ccd80a2 0x152c02d85488a13 0x33462b7856d199f 0x15b41158a5b0aa5)) (q (w 0xf1c6134cd38ade 0x33562fa884e984f 0x335e09481330d81 0x257e105895f148d) (w 0x17d44728333109d 0x336e4708cd98be2 0x187a66ec57b0cf9 0x337e2b8856b09a2)))))) (q (q (q (q (q (w 0x219c105836305fd 0x42c09881370fc2 0x338e105823c99c3 0x17ba672c3b507a9) (w 0x15bc2b8846d0c06 0xebc2a64ce785be 0xc3c1d7894a99d3 0x187a4a5c6010aa6)) (q (w 0x14ba675c56b0ae2 0x95c54bc531152e 0x682676c56f0ad6 0x3dc0af4cef82c2) (w 0x33c608f848681ef 0x33ce07680fd0d81 0x3402b80531905 0x3e4076817499eb))) (q (q (w 0x173c3158cc881db 0x15ac2b680f988ca 0x95c16c82db11c2 0x1e8a664ccdb04b6) (w 0x1a6411e8075093a 0xf2a67bc6050e9e 0xa6c67b8cf987de 0x334410188e1106a)) (q (w 0x33462b6856f0a96 0x1f840908c710915 0x16402a84a11906 0x141467c84e9001a) (w 0x17fc4338375115e 0x97c1d78cd10c02 0x21f412d83f307de 0x31c666488bd19b6)))) (q (q (q (w 0x5d2641c12115bd 0x1f840d281a70356 0x3402b80531906 0xdd411688af0a0a) (w 0x153430085ff10ce 0xfbc12f856d0a92 0x332414d856f07e6 0x21f412d825705b2)) (q (w 0x1934245405799b6 0x31c402b4c8389d2 0x2ac6558860480af 0x23225efc2df17bd) (w 0x15544524c718be6 0x95c16d80571993 0x229202bccdb04b6 0x14c2452c0570aae))) (q (q (w 0x97c12d88c9129e 0x1d3a4a7c56f0ad6 0x253c4274b95972a 0x15c668c5f50be6) (w 0x331202bc8a511c2 0x22962b7856d0c02 0x1df416a891111b9 0x33de48e805711a6)) (q (w 0xc1a67cc3b517ed 0x4fc3604cfb85be 0x33f647c88ec8d83 0x2e4a668ccd111c1) (w 0x17ec4644cff93ce 0x262a676c84f19da 0x1d3c35f898b8416 0x15b407c88bc9a03))))) (q (q (q (q (w 0x95c16d82d90ad6 0x336c4708cd104b6 0xb66085820881f3 0x834065802515b5) (w 0x8f411f815502ae 0x33b2681c07519c6 0x3384301830b05be 0x267c2408d030f46)) (q (w 0xa6c33886990d9a 0x18143a786bf112a 0x21f44708cd1106a 0x338602b88d319b6) (w 0x1afc670898b10cd 0x234c41a86050e9e 0x21f44708cd100ae 0x78411f498b99b6))) (q (q (w 0x262c62688ae99a3 0x3e4302874511f2 0x3e602b88d311c2 0x262e1a5810b061d) (w 0x2ac2670c11711e9 0x21f447083570536 0x1d411f4ced99b6 0x17d4673884e9a0b)) (q (w 0x33b66768d0790ce 0xd2c5584d0991c2 0x21f4470829b060a 0x24405f4d0b99b6) (w 0x181467c87449a1b 0x15c4698d0b0216 0x342668488af11c2 0x1d125e1c34b1785)))) (q (q (q (w 0x2d416d860519ee 0x336c12b825b05ba 0x3424433835711c2 0x31c212bccdb10fa) (w 0x95c47080f90ab6 0x95e680860481f3 0x342443380f9106a 0x21f4470805711a6)) (q (w 0x80c55040f999b6 0x18143a2871d01f2 0x22ba02bc05711a6 0xf3202bc05719da) (w 0x167433e40f980b6 0x15e02b88e085b7 0x1d8c16ec94113a5 0x167627485990606))) (q (q (w 0x4741ab88710c51 0x14ec4d4487189d2 0xd5c43884e91906 0x76c1764871823a) (w 0x274e1da8a629353 0x23b2373c6e70e45 0x13a4181875f0dfe 0x320e278893298e3)) (q (w 0x19f25cccb990709 0xe122bac5770aea 0x26745294cdb920a 0x277c4ec499d876a) (w 0xab41ab895e93bf 0x260436689ba92bf 0xf324ddc44f070a 0x1ac5654ced80aa))))))) (q (q (q (q (q (q (w 0x3426565869e99ef 0x21f2685c03903f9 0x343e4708cd999b2 0x188a688c34b159d) (w 0x2cf2689c4ed0b46 0x13cc2424d15804e 0xa8c11f4d17876a 0x1be422b41df83be)) (q (w 0xb9c09c8a368df3 0xef42a04a3788e2 0xffc28b4d19841a 0x340a68dc44707ba) (w 0x15942788b9116ce 0x191c0924d03912a 0xf645b383570772 0xe7440c838506fe))) (q (q (w 0x340c28884b108fe 0x3134457846d1676 0x23e434c86cd0aca 0x55c06580dd0e8a) (w 0x346c3a7867102aa 0x18143a689db1282 0x343c470883500ea 0x239431588bd0f46)) (q (w 0x234a092c8dd191a 0x49646e81251992 0x1454024802719fd 0x174c2208b0507ba) (w 0x55c0658d1b024a 0x19c44ed894102aa 0x1d4302874f0e9a 0x15942b6862b117a)))) (q (q (q (w 0x237402b88950ad6 0x323447288e10f46 0x2ddc3a74125906a 0x33265ab88e08c8f) (w 0x20d4232877d0556 0x15b409285d51a1e 0x33fe46e80570ad6 0x250428b84b119d5)) (q (w 0x33fc45e86050e9a 0x15b409285d50882 0x238446e80570ad6 0x335202bcc8d11ca) (w 0x2384464855b129e 0x15e02b88dd080e 0x15c41a82ad1991 0x101e03a83dc824b))) (q (q (w 0x1922092c1251a1d 0x22922b5c1110236 0x294c24288d3075e 0x23e409288a580ae) (w 0x23843028745123a 0x341a464c35710ce 0x1a7a4a7c8e106ae 0x1b044784c8d8b42)) (q (w 0x15c62b785711466 0x219c48e88f91149 0x4943028745181e 0x336446488e10f46) (w 0x24d43a246c191c2 0x253c47088a58c0a 0x238436088af19b2 0x232602c83ca8d83))))) (q (q (q (q (w 0x24d62de82670b71 0x1d324a7c91d14a5 0x278216ec60505ba 0x100c2dc49e191f2) (w 0xe141548c9b07f6 0x1594310835906a2 0x1d3c3668057112a 0x2384302874b0e72)) (q (w 0x1d3c366837f0d82 0x18bc43e88e10c0a 0x294e45e88e519be 0x226426887771931) (w 0x33c0b14c9985be 0x326406e817d02a2 0x22643e085710bbe 0x331c42782df067e))) (q (q (w 0xe1415486a10ce6 0xfa41a5835906a2 0x1b3409280570aca 0x18143a7867f0ce2) (w 0x1f8427988e10f46 0x18bc43e86c109ee 0x21f4529837f19be 0x22f44728cdf0c5e)) (q (w 0x2384302874f0d9a 0x18bc620887c80af 0x1afc02b886719be 0x1e8c47086050e9e) (w 0x22ba02bc8bd11ca 0x15e45e80570936 0x15e02b84e90d81 0x219c4c38b5110f9)))) (q (q (q (w 0x96c02b88af19ce 0x2384302874f0d9a 0x23842f888e119aa 0xd641a886a080af) (w 0xfa61b6838c824b 0x8ba2b8c49f00ad 0x33d41a28cf31226 0x23c418281a50c02)) (q (w 0xfcc1f7825f04b6 0x279a360c057025e 0x8e411e8123003e 0x9fc14082ff190a) (w 0x1bbc34e872b0b4e 0x1a6435f88950aca 0x57c03d80b2803f 0x15c1f7825b1226))) (q (q (w 0xfcc18d81a101da 0x96c12f837500ae 0x3b61a88c9a8167 0x335a11cc5711179) (w 0x96e16f80571132 0x1b0212fcae10e89 0x25d43be834b0362 0x219c11c805713ca)) (q (w 0xab44cf87e104be 0x1d344a0874f0d9a 0x21f212fc8e10c0a 0x141412f831b991e) (w 0x12041f983ef0a16 0x57a12fc23909d2 0x155467985718f6e 0x234c300854919a6)))))) (q (q (q (q (q (w 0x4bc4cb88ed075e 0x8e4274856f0ada 0x15b616f805711f2 0xa8c14e8ca303d1) (w 0xd6c4cf8beb159e 0x13a459888950aca 0x11443be41e98472 0x1f842b681b10a2a)) (q (w 0x1b34274805703d2 0x25043a2891d0e9e 0x238411c86050e9a 0x7a641a825f11ba) (w 0x265c2118ca3003d 0x34041ab8629159e 0x1d3c27481e910ce 0x25043a2891d11f2))) (q (q (w 0x238411c86050e9a 0x7e18d883504be 0x7a63028cfd0e89 0x96c16f827711a6) (w 0x238411c84e9003e 0x25d440e877c84b7 0x265c0d884231946 0x18a456780b30502)) (q (w 0xd5c08587e1172a 0x96c4338b8f13f2 0x22542b283791662 0xfbc285850500ae) (w 0x23e4274848107e6 0x1d344a08745123a 0x7c47082390c0a 0x2cc0ad887c8167)))) (q (q (q (w 0x8e42858057003e 0x3da00fc8e119aa 0x48c4f340b38102 0x8e6227850e81ef) (w 0x7c457849d00ad 0x15e47c8208803f 0x2cc212dc6450249 0x2ee212fc3e109e6)) (q (w 0x9ec10b431b8666 0x8fa10bc23b047e 0x2abc3f3427b80de 0x16e446d43ef90da) (w 0x8ec643823c87e7 0x189429d82fe8847 0x15b629d86228acb 0x2b520f3c1e705d9))) (q (q (w 0x8ac2a7456f855a 0x1df62ed89ce8d83 0xd9c1b581d504c1 0x1e8e00f83090616) (w 0x8fa3e0c01d1629 0xbb2012c01d004a 0xd7431347e183ba 0x20d62c68534903b)) (q (w 0x1e3a427c0a700b9 0xa7c34f48678666 0xa0c052487d854a 0x16044d48ab4814b) (w 0x18ac31688748507 0x75c0ea8306912b 0xedc03383d8915f 0x23e047817880cf))))) (q (q (q (q (w 0x1c3245ec05317c5 0x178c29748d38266 0x14942aa852e91bb 0x212c493885111c3) (w 0x7c13048e59092 0xda600f836884c3 0x270a3cbc01f0f2d 0x7c4de4913803e)) (q (w 0x26f600f89fa9353 0x190219ac01f0669 0x7c53f4641803e 0x242e00f890a9387) (w 0x2aa24e7c01f154d 0x7c4d849e5803e 0xdde00f83769363 0x2a4fdc01f1495))) (q (q (w 0x7c165400b803e 0x4600f80108597 0x2e2a00ac01f0029 0x7c52e4a4b803e) (w 0xb3600f82cc94a7 0xc9252ec01f1791 0x7c4cc4325803e 0xb1600f82c49333)) (q (w 0x32723e9c01f0fa5 0x7c5614a7f803e 0x2aa600f8cb8954f 0x1c3200fc01f13dd) (w 0x18c44e149ef824e 0x2b0e5f9823a9387 0x69256ac00b0eb9 0xdb41828309117a)))) (q (q (q (w 0xc1245ec2df025e 0xd4c3504b15827e 0x2c00a874086a7 0x2ee62cc8c469717) (w 0x2f725e4c3af0911 0x2b525eec1f50ab6 0x14c256ac0150022 0xbca5f1c1f10b0a)) (q (w 0xb125f9c1d703a6 0x5437a4c41864e 0xb141c64c858016 0x100620085b8991f) (w 0xc9c4f282c51575 0x326658e82129577 0x30f264ec0910079 0x4e437b4c3d8aae))) (q (q (w 0x6a40d887689973 0x1eac0dd876a8ed3 0x7d461e41bb8ed2 0x7540a3830a8ed3) (w 0x1dae05580bc828f 0x331e15e82c904c1 0x33260d781c10fa1 0xdc61b9837104c1)) (q (w 0x20821f4cc4107d1 0xf72620c7af067e 0x234c4364cd38882 0x32160088c8491a7) (w 0x9825c5c0111715 0x17ac421436786ce 0x219c3d44cd584ee 0xccc46148678f26)))))))) (q (q (q (q (q (q (q (w 0x3366199881e99af 0xfa258ac21f1629 0x273a1f4c62f0372 0x337e19b8327058a) (w 0x91a1b3c36b06cd 0x802673c21b00f6 0x33ae123824f0ab6 0x1d4a679c6011519)) (q (w 0x25ca67ac139027e 0x25bc6534cff86e6 0x2b52653c60117f6 0x1532680c4fb09fe) (w 0x11642914d038b82 0x27a41304d078c56 0x16842dd49e986e2 0xc3c1b989a89a1f))) (q (q (w 0xdcc6004d1d8bd6 0x3006421854b12de 0x237266ac55919a9 0x23765e3855b0b02) (w 0x347e65a82010491 0x1fba1fdc3fb07a9 0x244a690c1d3136a 0x4e44504913825e)) (q (w 0x1fd42a74d23827e 0x34964b7854a8feb 0x19124fec9fd0b79 0x1e8c1bb4d278236) (w 0x322a694c2df152a 0x93a5dec2df177a 0x1c846364d2b999a 0x7c45054d2d8e02)))) (q (q (q (w 0x49c09688a09a5f 0x34c62d5854a824f 0x34ce22d84610ff1 0x1fe2327c64f0331) (w 0x13fc6834d3589fe 0x34e62d685d49a6f 0x228269dc4e917a5 0x19342434d3d80f6)) (q (w 0x2282326c11d09d2 0x1e45804d3f809e 0x10941d88bf89603 0x350e3158bc69a83) (w 0x35162c0855b0a61 0x93412882871361 0x3526366873e9a8f 0x25de0fa89771a8d))) (q (q (w 0x3372580c2c71601 0x141004cdd8af2 0x35266a483829a8f 0x352e3d88339107d) (w 0xac4501ca0302a9 0x2d940aa4d4d80e2 0x353e37283da96cb 0xe6a66cccd90fed)) (q (w 0x25dc6a2808100f6 0x35460fa85510ab6 0x34aa42dc85b1901 0xb944868435198e) (w 0x9de110827719aa 0x27ba640c2a11a1d 0x165c2a649ef825a 0x32c61db8cb099ab))))) (q (q (q (q (w 0x23b2687c5dd0a65 0x296c1cb4d2b9a5a 0x23ee47d84869a5b 0x1c32059c1a90165) (w 0x2fe26a9c139027e 0x145a5fcc3b517ee 0x11643fc4d5588aa 0x1c41588cda9aaf)) (q (w 0x356e1b9830e9ab3 0xdfa6aec2930719 0x4a41854905920a 0x35860b481889abf) (w 0x157266ac3af19a9 0xaec130455d8442 0x16d431b42c7858e 0x18bc27488c09ac7))) (q (q (w 0x13dc3f24d659102 0x35a622083d49acf 0xd4a6b5c3cb0aa5 0xda4647434d869a) (w 0xd4e0d98337064e 0x323e6a185e31a89 0x1f946b6c4f71979 0xb9469882609adf)) (q (w 0x18041b8830f0bd6 0x116422f8aa69ae3 0x323c44388dd0c0e 0x11441ed4aa79a86) (w 0x1fc63f889a8991f 0x5426b9c2b1151d 0x351440b4d75822e 0x1541e54d7783a6)))) (q (q (q (w 0x29de0398a769af3 0x32b26bdc45114f9 0x29342434d7d8e72 0x8fc346887c949b) (w 0x2d2c0a94d7f842e 0x360605782609697 0x34bc162801f0491 0x360e292832303ea)) (q (w 0x1bc26c2c59d1181 0x34942a74d878516 0x67427d89229a4b 0x73c17e4923834a) (w 0x22be1b688ae839f 0xbb268fc2191a3d 0xfa43e746ad8d5a 0x7c2d7854a9b13))) (q (q (w 0x181c3048afd04c2 0x29426c5c7f70bb6 0x4fc1e54a518586 0x89c69b854d1ae2) (w 0x17426c6c9a9035e 0xa1c2eb4d8f850e 0x9841b8830f0522 0x173e2d685ce9b23)) (q (w 0x14c26c7c2911b1d 0x3352134ca9704d2 0x2da41304cd58406 0x36326c9c5e30c12) (w 0x36364d483410b56 0x2fb26cac3710349 0xdc43cb4bed8aaa 0x36660378b4c9b2f)))))) (q (q (q (q (q (w 0x13762c584dd0c3d 0x2e7a6cdc06302a9 0x10242c94d9d80ea 0x113c6ce4d9f8c3e) (w 0x356e1138d5a9b43 0xf2a66dc07519b5 0x16c42a585490456 0x36961378a0a9b47)) (q (w 0x14d26d3ca7f1775 0x18842de4da984de 0x10942cf8a609b57 0x27745634a61888a) (w 0x3282012c01d004a 0xb6a4eec117122a 0x2d0c4d442db8b36 0x356a6d6c60106e2))) (q (q (w 0x1dc4504d5b8c02 0x2bc14b8d6a9b5f 0xdc57540af8162 0x27620a809c806f) (w 0x2b8a575c2df1131 0x7646bb4ae38c56 0x2da63008b689aef 0x51a472c60f11c9)) (q (w 0x159c66e414783ae 0x15d62b3857499bb 0xb6a6c1c5571b05 0xa3c05742db8ad2) (w 0xdde5f98376815f 0x14fa1e4c5ab0791 0x179c3be453f841e 0x35062228d408efb)))) (q (q (q (w 0x362a13bc55904ed 0x2cbc4f64d8b8bc6 0x34762ee8d1c93db 0x22f2580c1ab1601) (w 0x18bc66f48bd8366 0xf2614883c899bf 0x31ea68ec1d91a39 0x2e5c3614c7b80ea)) (q (w 0x1bfc4cb4b978706 0x7d46a2475f8ebe 0x36ce03881569b63 0x300611086011801) (w 0x36d62ed85e7061d 0x232269ac4fb1a69 0x332c5fd8277086a 0x232658f883884ef))) (q (q (w 0x27a258fc1250705 0xe124f4c371150a 0x2324156866f0d96 0x16640e74db79072) (w 0x195433341cf8416 0x255610589548cab 0x148a6dcc06f1405 0x4bc2b8445b88b6)) (q (w 0x34d4291457185be 0x1ce435d4dbb835e 0xaa415086a28d77 0x36fe2d783ca9b7b) (w 0x265c5ca8cd50c51 0x1d1448e88f909d2 0x34c26e0c35719ab 0x17ac1844dc38bb6))))) (q (q (q (q (w 0x2bd45f64dc58bba 0x5b42574af58a4a 0xc3c1a586289b8f 0x153c2a685eb0b2e) (w 0x265c24383af0216 0x13a430088f9123a 0x35dc2c087d29b93 0x2aa26e5c62b0b6a)) (q (w 0x9642d5886f199a 0x2aa61b8830e90df 0x262e1bf898b02a1 0x214c6e6c5fb1199) (w 0x37460888c3a9b9f 0x2bd251ac4711469 0x200a57ac5550b02 0x40c23f89a90bda))) (q (q (w 0x206c6cb8d230756 0x2bd46db88e69ba7 0x135c6424db79b9e 0x36dc3d34dd58992) (w 0x27f64fe85149b6f 0x175a6ebc30d02a1 0x12042504dd98b56 0x1e5a6eec50b1bb7)) (q (w 0x2bd46e6479786ce 0x2ad26f0c8531bbf 0x16fc1ce81db0ae6 0xabc2298a77169a) (w 0x26644604a7780ea 0x29dc3c0881b1102 0x373433687390dca 0x230426888810c5e)))) (q (q (q (w 0x214c6f088e71192 0x1e9c4358ddd1072 0x2c8c0ab48c99b6e 0x20f26f0c0751b6f) (w 0x17d441f4de38bea 0x379e05589e49bcb 0x37844644de9834a 0xc2a6f5c8c917ce)) (q (w 0x21426f6c1d703aa 0x89c1304def8bea 0x37ce2fa878e9be3 0x365e3008ded1b2d) (w 0x37b627f80ad0349 0x2b40d2842d0189 0x162c1d385349beb 0x37e62fa88469bef))) (q (q (w 0x356c2f580af1245 0x1f3c1b6833913ca 0x1804240810b022e 0x37ac6f949238fde) (w 0x9c410048c99192 0x1212100c249196a 0xebc2cb82718e06 0x13a44668bfb1996)) (q (w 0x2dee2648b7a996b 0x32d646485fb1969 0x2302144c28904c1 0x199a65ac853196a) (w 0x32d4435405780ae 0x2b8c22c863e996b 0x9d416489610c3e 0x18fe40d82211ae2))))))) (q (q (q (q (q (q (w 0x14946fb8d351801 0xbb42fd81db119a 0x37ae08b87e50216 0xdfc03582a904b5) (w 0x19bc3628157070a 0x164a12dc6b312e2 0x148c2f1852508c2 0x37aa6fdc1b71802)) (q (w 0x44444f88df04b6 0x35643c081b70236 0x18fc08b87e511ce 0x42c429888109a2) (w 0x373212dc1170fca 0x214c12d863f8aae 0x36345538dcc84b7 0x214c268881b0902))) (q (q (w 0x37ec2708c3a9b1b 0x239c2688d590f02 0x88430087fe9bd7 0x30ec64080ec8fff) (w 0x25c439c81e718ea 0x237c0a886690cda 0x23342b983f7113e 0x178c292861f0b26)) (q (w 0x239c6f5813f0ffe 0x220442984811b1a 0x16e2076c25b09a2 0x326c39c85750892) (w 0xaa427984f50c42 0x30ec336835906a2 0x237c0a88c751232 0x18fc07641e7913e)))) (q (q (q (w 0x3b64298d6d0fca 0x1ffa12dcc171031 0x246611080051a3a 0x14742f5880f1b45) (w 0xdc44f4830f1bda 0x24644508b0100f2 0x206c11086011472 0x373248cc1b70c56)) (q (w 0x120448c8cbf194e 0x18ac4738d590f02 0x233248cc88110a6 0x4fc3ff852503ce) (w 0x220424089190216 0x19b20f3c62b11ce 0x1c422989199a9e 0x18fc0f34a399b66))) (q (q (w 0x21ac0768d6f10a6 0x2792076c8c9196a 0xb4c13b83371a3e 0x13dc0388a4c83cf) (w 0x26643f28781022e 0x21ac40d8ddb19be 0x2ed2076c8c901da 0x18fe1c281570536)) (q (w 0x1d12526c2a90249 0x17d442386051b92 0x7dc50b4b018442 0x1d744248bb58a4a) (w 0x30ee09f81390be6 0x2c064648b0101d9 0x25846d984650ee1 0x18ac3f782211ae2))))) (q (q (q (q (w 0x31d6085815092c3 0x60c23f496192c2 0xa5c320819d081a 0x17b44868cb71086) (w 0x26a41b88d5b0bd6 0x134411081af0682 0xb9413782608307 0x60c65f898b0c7e)) (q (w 0x19063f782210c02 0x203c320851d1801 0x1d3c3b886cd036e 0x329c66686051b66) (w 0x10d429289611876 0x2ae45918ccb17f6 0x2fea28ec5f50902 0x199c42488f91792))) (q (q (w 0x1f3c08b8d750be6 0x3b46f285f50a3a 0xe1228ecb011192 0x2ae2320c37f149a) (w 0x3b4464851d0aae 0x51e45781468a3b 0x337c2fa8d6d0f9d 0x165c3818996915f)) (q (w 0x2ae45fd8ccb075e 0x22bc2fa884709d2 0x1204300851d028e 0x19020a3c0ed1192) (w 0x51c6f1451d8c8a 0x4fc6ad40ed81da 0x165c39d8484828f 0x3b46f947038c52)))) (q (q (q (w 0x542076c0ed0f4e 0x1cee08e874f0ce2 0x1d72457c60501da 0x4745c748c981e6) (w 0x293648780ec92c3 0x199c4808b8d1101 0x22bc076811d149a 0xbb41328384949b)) (q (w 0x2c8e27489e09603 0x23e44fc8cdf0fc9 0x2f2640d890f0cce 0x243c61dcb230ccd) (w 0x22bc5268bc91182 0x19bc63d4bc981da 0x29da640c8390d7a 0x19b46e686e50e72))) (q (q (w 0xb3403788e702a6 0x24941c6832715b2 0x3204604834b06c6 0x142c41c8379023a) (w 0x1be40d84d10c5e 0x1bc4608c3b18f5 0x3b45e488af1072 0xebc0cc406f949a)) (q (w 0x22bc037885281db 0x18dc2ac8dc080df 0xbf4025848a915f 0x17d43d3404b8246) (w 0x1be0378a4d8f1e 0x10ac2358a7f0759 0x26a43d943ad880a 0x29de0ea8221043a)))))) (q (q (q (q (q (w 0x17041258ccd0a99 0x15642918d070b96 0x3c6638ae28b83 0x11fc2d483cb1496) (w 0x1824303854b0a9e 0x13442ed85e30bca 0x10bc2a945cb8ab2 0x10141d6801f1496)) (q (w 0x1ed21d6c5230682 0x351c1e5442f9992 0x148c6818d070b82 0xeb423f45c18ab2) (w 0xcb42f185e50c0e 0xeb626885231b3e 0x329a53fc0110795 0x60a5e4c7b3197e))) (q (q (w 0x206c2ab8bb51a46 0x30020c1c86b0fca 0x14945fd87ff00b2 0x17d40c14c018aae) (w 0x152c21a8a7e8307 0x11fc00f83a70a9e 0x176c2f286090c0e 0x2f2a53fc5570a4a)) (q (w 0x16ac6b885d7027e 0x1fc44d48341057a 0x1fc611086010ab2 0x252a5e5c5f51181) (w 0x2e062f185e71702 0x16c464f82e51295 0x32fc1f1840d0686 0x2e0430f859304ea)))) (q (q (q (w 0x24744e68b809297 0x17d446649cd91f2 0x25a64b48bfa9703 0x17ec5c081831791) (w 0x29fa0c1c06f01ca 0x11bc60a4c0989a2 0xa2c53a80110496 0x332c65387ff086a)) (q (w 0x155c292860117f6 0x2fec180885697f7 0x1374196801f0306 0x36945e48c090c3e) (w 0x17ec5c085250aae 0x1bc07280dd0902 0x17d43e2418389a2 0xfd43f88b8a865b))) (q (q (w 0x6bc69b85c109f6 0x172c30f85870682 0x13762408a1509a2 0x13742fa83011101) (w 0x60c53b832d1b96 0x2f2c03780e501ba 0x1376072832c8307 0x6fc1c28a9b0f99)) (q (w 0x367c291842f035e 0x1f6c40189a8837f 0x179c2fd88611012 0x18143a786cd037e) (w 0x179c40141bf89a2 0x6bc29189a91b3e 0x6fc435881b0fca 0x9546e941bf89a2))))) (q (q (q (q (w 0x21ac40d87e51352 0x39426e81bf0bea 0x10be27b84e109a2 0x11fa26ec1b71815) (w 0x13ee2f286071496 0x24322e5c2ab047d 0x148c3f8ccb70b8e 0x6bc11385ab1006)) (q (w 0x21ac40d87e51352 0x13dc217832d0bea 0x134403780e509c2 0x18141568646885f) (w 0x1f143da87c30c8f 0x260a50ac0e50f5e 0xd044118d970216 0x21844048dac94ef))) (q (q (w 0x11fc20785fb032e 0xd042f285e709f6 0x35fa207c4ff09a2 0x46c0a68b3103c6) (w 0x121c42b886910c2 0x164c20a81971b2e 0x14e453b840f0c3e 0xd0448e8b2f11f2)) (q (w 0x3412207c0dd09a2 0x1f6c3e882ad03c6 0x6fc20787cd0fc6 0x1a643a28a1501ca) (w 0x23e44e386050e9e 0x6fe6e686050e8a 0xfd400880150729 0x374a207c3ab074e)))) (q (q (q (w 0x27743f244fb89a2 0x1d412a84fb138f 0x21ac40d88391352 0x6fe50a81bf0bea) (w 0x292c00a839908fd 0x13ee1fa80110016 0x34dc2f5813f1ad5 0x18040d788031b2e)) (q (w 0x28562d5822704aa 0x20e44d48075138e 0x12042fa886b1036 0x10bc0df832d09a2) (w 0x14720dfc06f01ca 0xcb607080e700c6 0x12040c181bf0941 0x6fe1108dc88307))) (q (q (w 0x60a100c2bd0401 0xd046cb41839bba 0x552217c9830216 0x199c19686411a4e) (w 0xcb607080e70d86 0x6fa4e3c0751941 0x327c42141bf8ab2 0xf741ed839d075e)) (q (w 0xf641ce8c9e9087 0x192401f83b70ffe 0x1204421844907c2 0x39c08d851c9087) (w 0xe7c6584a4b81c2 0x69253bc3dd07b6 0x5540858d1d015e 0xe4e1c98484815f)))))))))) (q (q (q (q (q (w 0x68c69181691b4d 0x206c05582bb13d2 0x12161b98255035e 0x1b343388a4b02a9) (w 0x114c0388a770dd2 0x23344d484850f02 0x13d43f281af1802 0x120427084f309ee)) (q (w 0x227c46f80e101ce 0x3943e2881b11ce 0x373428d8c00890b 0x3943e28481035e) (w 0x1941db88f49497 0x191460b86409537 0x292c3f281171536 0x227c44088e7090a))) (q (q (w 0x39c2fa886b11be 0x60c31b806f01c2 0x4fc6df854e890b 0x200c54e85eb121a) (w 0xe52525c601044e 0xb9c09f847f0756 0x26a44018a9d0bda 0x158c52589a89703)) (q (w 0x146c525c1af1702 0x13dc4c1832c9703 0x12045c087e5022e 0x227c46f84d101ba) (w 0x20e407287c51036 0x17d4435888111ce 0x1bc0c18637090a 0xcb43158bca865b)))) (q (q (q (w 0x142c25041838306 0x60e6ee8182865b 0x12162fa83390f89 0x60e0c1806f01ca) (w 0x19025c5c6d10749 0x2fee0328bc9957a 0x30264288841109a 0x15ac4248b7d07b1)) (q (w 0x210c0aa85570906 0x213406e84f31812 0x214407180df1082 0x16441b8484393b6) (w 0x25a42c9861f1296 0x24742128843139a 0x1d34366867111f2 0x884302874f0e8a))) (q (q (w 0xc043e787ef01ba 0x21443d884d1107e 0x291c0858a988b23 0x19c434c81550706) (w 0xab43a780750d9a 0x21442c888210c0a 0x20fc429883d00de 0x2a9c55c45918306)) (q (w 0xfe41ec459389a2 0x5542b5848307c2 0x13cc27a807514ee 0x2f12241c841109a) (w 0x42c6cb877d0b12 0x24744ed8483090e 0x1d34424867111f2 0x181457a874f0e8a))))) (q (q (q (q (w 0x38c2c885931042 0x20f403787b101be 0x214c41f83010f9e 0xeb2241c18309a2) (w 0xeb60d786011802 0x11fc0cb85ed1ab5 0x26a430f840d082a 0xeb42708d01139a)) (q (w 0x120411086050e8a 0x10ba0cbc4d10fde 0x1814525874509c2 0x1bc06e8481032e) (w 0xc043e7883d0fde 0x60c2688853107e 0x28544d441978906 0x12042688483032e))) (q (q (w 0xc043e7883d0fde 0x21420cbc183107e 0x377442343ad85ba 0x2f220cbc183032e) (w 0x109442184870236 0x1d34366867111f2 0x2134302874f0e8a 0x109626888511082)) (q (w 0x2082217c11b1b35 0x109642884250c8e 0x1c43b8851f101d 0xdcc05781af00be) (w 0x8840d786011352 0x1d3c338851b0fde 0xc043e784810c0a 0x1ec45c084250f62)))) (q (q (w 0x120431b84d1084a 0x20f43f7806f01ba 0x214c41f83010f9e 0x2a6a057c1970306) (w 0x18ac6ed44258236 0x211a057c197015e 0x1fbc27484f71b12 0x1f3c08b8a70832f)) (q (w 0x120e0cb87ef07d2 0x65c24182dd108d 0x6e44918154832f 0x120e03a84f70f9e) (w 0x45c49181b90f9d 0x120e4108483090e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,1040433780048076967),(18,34155733378734739530358789),(21,515044718053547161499015979150),(24,8560320698771720708229),(27,108313439338637),(37,12618969113984703586311),(43,154487893975062),(51,1477228511097069575),(55,9335092931777203462164),(71,5760867886269345381003490242985988),(78,130302598054029),(81,67962582286406772106685809587392741382),(82,9961593115210722435078),(87,626467482428845619739913273369),(89,6235715655576512020613),(118,1540340479806595097),(120,968373436358566035),(123,119989097627488584571437060),(124,126457663250599),(146,1819512527936544812),(147,716156463525953656),(149,689133764974657566),(154,968374537145335958),(163,8523220018653901873287),(164,7896021713497137275014),(173,1008912431551160473),(193,626467481985997625444975157273),(199,10551960982613777358867),(200,154485074944022),(203,42040750324891931528851053623791484953),(204,1540278906014588953),(221,725163654659670032),(223,124830483246286120871010391),(230,3456759802112935745219127549122165059881156612),(231,508963386433019926),(232,9335097462319832539309),(239,10920927390935567114248),(243,42041724001886446123730020850124267682),(244,66527366463575),(245,10773348927599370608644),(247,8560068465856640852101),(254,810742502202318980),(255,1026915284316102788),(256,596758736350681629164043575462),(260,188022998622230),(265,108209708004933900502892550),(266,10847144907794660253702),(267,732949363068065805943653335046),(278,819750800968704134),(279,1035923583082487942),(280,1035927981531652230),(283,8412530502476195242009),(284,1585329197751713884),(290,125354124558468),(297,1769972931565568044),(299,544992184123187241),(301,5839003679),(303,8276168936519639868079556853768251),(304,102266259734690),(308,71335183677961894102442152),(312,60479448473670),(315,72846304058985436283216034),(317,10920688686960572833809),(319,13503521126143398363185),(321,6247616059698279057990599152410644),(324,860289795288826018),(354,869296994543542434),(355,837766848812695697),(357,869296994543485073),(358,1085473625552068770),(364,188026622582871),(365,279808000370424893023302664236),(366,66528037576798),(384,47833118138393),(385,210014103674967),(386,104465886920854),(390,2892057),(397,139100368142364),(399,1108009767241474203),(400,1135012671294636187),(402,9445602249538486378641),(406,14362542177),(410,106114550349981),(418,113260906021007),(420,138550546129052),(422,14905446628856175190060),(423,120960708673605),(425,77380587377125211902304409),(426,3579091739246523244575),(431,210013029621791),(435,869299743725289634),(436,869299742987010207),(440,860288145685758111),(443,9076662876011016405140),(445,4169428079253096103967),(455,80273342496835),(456,991299),(457,188022797295683),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(466,1459221259950268420),(470,8855247869840475275316),(479,12027736550504854511622),(484,72846599139315178533879943),(485,117661570228358),(486,126457663250566),(496,15053020595190753755202),(498,923326993851793540),(500,76472859994753809337565343),(501,932334193106534532),(503,76169447826614099730939934),(504,986377388634980484),(505,13577884562641187070032),(506,119860593524899),(509,1477231810236170308),(512,13577312605486631723077),(515,1477224662806372377),(519,125908712800453),(527,196819494248527),(529,732948758531360015135107252228),(530,51682885181447),(531,1612482187558133839),(532,4058747618660606066710),(535,1261055727171215367),(542,131401304367238),(557,77379554490089513927573649),(563,1080987069898653895),(570,7932901679850289528979),(577,3813808587241209168729449922170624332056133657),(578,139101173358620),(582,3468379737509561810964),(614,1139532215585316984),(618,77380144799411770892746909),(622,76473450434700800018342033),(631,1585320400517718047),(637,8412706209390170570900),(644,5192853998051469872759626200776862),(654,792315781208054506146792259588),(671,1612345295138857007),(678,1071984270166769830),(680,1031423831812808851),(686,8855486619450369974439),(690,115463853218432584549589014),(693,15089828501747556081668),(694,1720431688813174823),(695,1657386792460492841),(696,564555972948858822030601166996),(698,279807395833728110513388732462),(703,13429788191944442740780),(714,1135039063399170220),(718,62129319977047),(723,13503521126143398363182),(728,131957436039342),(729,131407076245678),(731,12987016795678822875185),(736,1569464772939274851860905469524565156287690835412972257440),(741,10920765248154238066696),(743,77380144848956864553672879),(766,1819522427232485428),(774,138555311210682),(796,1751936540138848260),(797,391851654179504150),(798,1769950938648330244),(799,6491064389714467633450172341755924),(800,1819630178902294593),(801,1751958533056086060),(802,1823994134176776196),(803,66528037314601),(804,1842008532686258180),(805,7748447747163028619411),(806,436896996973273113),(807,3800421130838347137049),(808,31133418915278655752429609),(809,3547445),(810,154485075001366),(811,3318029),(812,3318031),(813,170980568129567),(814,3547409),(815,3252501),(816,193520556793885),(817,1026940575633997924),(818,3514653),(821,3449113),(823,3514649),(824,3547417),(825,3318043),(826,3350811),(828,3416349),(830,262470492037476332793191841836),(831,3547421),(832,3547423),(834,423386197889835039),(836,193520556802079),(838,3252519),(841,3449129),(842,3481897),(844,3547433),(845,14352044320389790793794),(846,14499618272979467206722),(847,1783483730447679532),(848,1819512527466643500),(849,1842030525603495980),(854,154484940767252),(855,3449141),(858,2150190453584585897409895756611588),(859,2548009),(860,5111763974927156791759565879345288),(861,3023159),(863,3547447),(864,74357498236005667501957255),(870,3547457),(871,3252549),(873,3252551),(874,3318085),(876,14462706768234515324934),(877,12876304794493026664514),(878,3318087),(881,3023177),(882,3481929),(883,197367706468360),(885,3318109),(886,14942340130748496445506),(887,14610298737421724516418),(888,8781695141208258961583),(889,80273342496875),(890,756685010740740136),(891,1026900988382969956),(892,2271892347914856037619194541916176),(894,227055460081734),(895,3449175),(897,7748727293939270622022410609287230),(900,2515281262251981717995589676318748),(901,864771401797632064),(902,1134987379439861884),(907,194070111068215),(908,1080944183911415920),(910,3383655),(911,197369921331294),(912,3481959),(915,307042076661112988414421516332),(919,963850593599782998),(924,3481969),(925,1697904891965677588),(928,819735405523927094),(929,1035908187637710950),(931,3448953),(932,77380329122715877623849120),(936,684627416702812184),(937,1008886589873487968),(938,3416445),(939,180871340670984),(941,1724940787072729168),(942,810728206269186100),(943,210562986991686),(948,1040457421158785193),(949,53199193144132843315757192),(950,116010624778388),(955,1031424932129874068),(964,2547833),(970,548888),(971,8523265057398753345686),(977,9076667379610442629270),(987,8412530547011919970441),(992,1333088032240345093),(996,1697879602057478152),(1001,633901773564598946088650817693),(1002,711649014467035166),(1008,1387137825308483604),(1012,193520556802065),(1014,138554573168781),(1016,5192923329041268353362563037552806),(1018,74357498236005668575559814),(1020,119860593524856),(1022,824242854582845560),(1023,70126220951341721758015622),(1025,1040432131183337631),(1027,138003474841748),(1029,9445602264932789985425),(1031,62870599741582824055120008),(1033,1396163717603188767),(1034,62870599741582824055185553),(1036,21475368991),(1038,210013029621815),(1044,8560329705973257527462),(1050,9335083949869669654692),(1063,59847953106111429574983815),(1068,1491011),(1069,463918594536169494),(1075,684615317376630808),(1079,596757225156450586629024088233),(1080,3800466176181140906009),(1086,14610330271413866733609),(1090,1040435979809603750),(1091,42540427911503349861769561325069213852),(1092,15053034108739421585474),(1093,623994626029937016361509421204),(1095,99516809379987),(1097,1035926876180766772),(1098,1157564208629153856),(1099,1080990366486618164),(1100,99517749076101),(1102,824258248953725061),(1104,80273342496888),(1106,8120942654),(1111,62645082452628304069945854370117066807),(1118,67102504256082619969822873),(1124,6641535013599545688116),(1129,76167972019532010070442038),(1134,77380587593330983257538729),(1136,1085497268072390852),(1138,76471790025011701868167220),(1142,188023401332823),(1143,3579091739243838603272),(1144,1107989974220185750),(1145,210013230915615),(1146,3468379737509561810952),(1147,3579060201952221798408),(1148,3383639),(1149,180875971715094),(1150,463922444504449046),(1151,3800452665381587591190),(1152,3383607),(1153,2287643984011888607240),(1154,292768062317428744),(1155,170427993677865),(1156,421967749281312230811706925688909971111940),(1157,105015844151461),(1158,1071984270166614182),(1159,1261055728110739476),(1160,210014305050686),(1161,74355690229871275607793812),(1162,154487692648470),(1163,423386195406536712),(1164,154486752985096),(1165,227054990139423),(1166,3383679),(1167,53332153073686),(1168,5838921759),(1170,725145517147291678),(1171,8744567407048492089396),(1172,1153060609405583580),(1173,3137913),(1174,2271904730338006202848682145497134),(1175,3579091736498750930966),(1176,3137889),(1177,508963389252026448),(1178,1657386792661942317),(1179,6308765758),(1180,226505905651792),(1181,58337718276893112024162344),(1182,9335137996365948010692),(1183,436900847076171846),(1184,3514721),(1185,2892097),(1186,436900846270685232),(1187,3579091732649453535280),(1188,968378385771675798),(1190,53331683164191),(1191,227056735281246),(1192,210013029670967),(1193,47833118277663),(1194,56629211357225),(1195,35737819283494),(1196,57429843203460139597349006),(1197,1585320401323090000),(1198,175926222970928),(1199,4169428067157797052441),(1200,1860034479222349849),(1201,4169459615997910106160),(1202,84122639728692),(1203,968374537145360519),(1204,103371681004237779574177879),(1205,869295344739147911),(1206,1720437186975481918),(1207,131957435981998),(1208,3416373),(1209,855784546259771542),(1210,51681409089584),(1211,9335097462316812542088),(1212,2629753),(1213,77380587593335931865440464),(1214,138553766936697),(1215,9335052421375286984858),(1216,508963387104280624),(1217,227055460081686),(1218,194070111248406),(1219,21475369015),(1220,21476286529),(1221,6491064393946224564979733360746516),(1222,27649384510),(1223,2629929),(1224,1008928926440472731),(1225,554661822473859659052858130574),(1226,9076816018191838306482),(1227,188022998622278),(1228,9335065917328345809041),(1229,423386198090965014),(1230,62129319952471),(1231,175926222913567),(1232,3449161),(1233,66498852615657145986392072),(1234,436899746759098376),(1235,436900846270726152),(1236,139099899183261),(1237,83572547723273),(1238,436899746759081992),(1239,226506979418206),(1240,139100369043618),(1241,10920783262552881692677),(1242,100617461989524),(1243,8560081976655388745861),(1244,1139531116677685405),(1245,508963389251788848),(1246,99517480583325),(1247,23690199102),(1248,53331683188767),(1249,72846082535909922618753184),(1250,262470492037476332793527459884),(1251,1261055727171264537),(1252,3514711),(1253,163279154626568),(1255,77379554359460933129224351),(1256,16913301625),(1257,196820165517399),(1258,23689961534),(1259,436900847075991614),(1260,193521630584924),(1261,3514697),(1262,423386195809214472),(1263,4169401060401426366472),(1264,1860038328989442073),(1265,153941761531912),(1266,139101174349986),(1267,1787965337157812228),(1268,4503148070054836992469201363058833),(1269,117658348167263),(1270,115456548303288441397321772),(1271,9297875169613139968124),(1272,4169401048307872243732),(1273,12101573072442370629657),(1274,1477242806694625348),(1275,1477219165248233497),(1276,188022327271455),(1277,77378373754332164943773841),(1278,4169459609949992255536),(1279,75566055071195379098968221),(1280,180871340654600),(1281,2398355979149095649288),(1282,92368640614409),(1283,154487894016080),(1284,3579082725447514095624),(1285,9335097462319832473764),(1286,1261038134985170951),(1287,210012559908895),(1288,563003285842878534),(1289,153933305774085),(1291,1044961022799282309),(1292,176473294159880),(1293,292760365736050696),(1294,153934379556886),(1295,226502146990102),(1296,226505905635415),(1297,1261037034399662085),(1298,10920927384338228887577),(1299,62870636653085369849487502),(1300,72845455256526777146785932),(1301,67102504256071074493677710),(1302,6510092319),(1303,8191210140627843006487),(1304,963862685744357416),(1305,1126035161940942995),(1306,6567757048903082606739),(1307,100615985537171),(1308,508945242477723665),(1309,8855139752659871146012),(1310,176478126571600),(1311,594278926303732231058777817224),(1312,72845455238512379174199438),(1313,175926222856209),(1314,216195324652494868),(1315,1333091880732508185),(1316,1540287703248265241),(1318,12080840728),(1319,1477242804882251784),(1320,72845455265533977341075592),(1321,9445602259984048185489),(1322,1107986125592780823),(1323,968374535333118072),(1324,1135013221117575292),(1325,1107994922022486151),(1326,9335137974922383736992),(1327,193528073035870),(1328,62128246087728),(1329,196820165517382),(1330,1657386792527913008),(1331,125356406153316),(1332,71937838568131166416920721),(1333,14094443002827449352254),(1334,544983388365709337),(1335,196825936879654),(1337,4990067043843388858169645962961063),(1338,9076843046387410083975),(1340,124806717800596),(1341,8892371100950437871782),(1342,1477224662806372369),(1343,5132071145447509560596825059434644),(1344,1130533264211607716),(1345,1612349146651090982),(1346,67102393539577835217404049),(1347,1135012670959091868),(1348,1031423832416747653),(1349,1108016912255041711),(1350,1107986125795221654),(1351,4169428079251954999304),(1352,1040435979809603759),(1353,1040435979809628310),(1354,99517749108884),(1355,71335183677961894102401192),(1358,8191178623676855869590),(1359,9445602261084432236694),(1360,196819494297638),(1361,1333140808999944228),(1362,648584321401495593),(1364,609121814252470065181958070422),(1365,810734800721338420),(1366,9076870068535266418886),(1367,869295344537821334),(1368,66524816064560),(1369,9297978755151536250903),(1370,77380587570812985120686244),(1371,14094069163918753251368),(1372,15302295673),(1373,77380587377132908953485472),(1374,14942159953224739758086),(1375,193528878342238),(1376,120960373129285),(1377,89467521238471766490513416),(1378,7047444454062500708488),(1379,1477242806694608904),(1380,141303352131649),(1381,14647012062339038109700),(1382,1612350795918270505),(1383,210013231210558),(1384,1261023840260128773),(1385,175929444278313),(1386,981897982156111924),(1387,53332622934078),(1388,869296994543140880),(1389,212945636025492529259076435972),(1390,35738289102870),(1391,35737819283478),(1392,227055459901495),(1393,9335137996365679403184),(1394,1396149973036507155),(1395,968380035039142047),(1396,9445818464107210014769),(1397,100617462030469),(1398,125356540370998),(1399,125357211459648),(1400,15301845112),(1401,1612345296145539113),(1402,9335137995816191819944),(1403,125358687854678),(1404,1004420928095117432),(1405,10920936384940078211079),(1406,981897982156210240),(1407,62870636594536924620849285),(1408,11807303351597028188180),(1409,18858123326),(1410,1477224662940590105),(1411,170427993546774),(1412,170427993546777),(1413,16913301624),(1414,968361341193584760),(1415,25635987503),(1416,210013029539887),(1417,63472786966907651102848931733105393708),(1418,855784545857036423),(1419,2433145),(1420,153941761663001),(1421,9298127387684947132540),(1422,196819493773319),(1423,14906410421716555005996),(1424,106115019800604),(1425,1860039978256883737),(1426,180329101525060),(1427,119687567288490562035482690),(1428,9482446177196128600118),(1429,168797668150216573936684183442075429158916),(1430,1157493281471881280),(1431,25636462686),(1432,210013029670971),(1433,66522131382280),(1434,120960709066900),(1435,1720568578212347983),(1436,210030344020047),(1437,21475369019),(1438,19949194611138482535448580),(1439,108312969494662),(1440,1477234008655077393),(1441,74357461157846294518423702),(1442,968378385771700374),(1443,9297974246605583335548),(1444,66522131382292),(1445,14508622630532926236950536),(1446,1771072098453726330888),(1447,66525151657992),(1448,106115020210300),(1449,120960708026389),(1450,990910128676315293),(1451,8120705072),(1452,74356870862035935812698271),(1453,72845418376549429549342860),(1454,8892371093253319286929),(1455,15053047628335000698926),(1456,1026926830060273764),(1457,194065480204296),(1458,360325355262885896),(1459,14905446628855839596585),(1460,8892375605650314944687),(1461,981902380337037398),(1462,29058670651),(1463,2398355979150169522184),(1464,16912416869),(1465,29058670654),(1466,1333157301674344456),(1467,29058670640),(1468,1477236207812411397),(1469,139103053660280),(1471,10920936392636995239944),(1473,176481749901320),(1474,2398355975300804935697),(1475,180333127974920),(1476,180333933281288),(1477,1747451636101980164),(1478,170428664832022),(1479,227053513662486),(1480,14942340134597927993410),(1481,14610298741271156064322),(1482,207262103035942),(1483,60477502111792),(1484,436900847075991600),(1485,1585335794821480477),(1486,9076798001593969074199),(1487,3579091732646768836616),(1488,99515802632220),(1489,896315842521899142),(1490,609136625549358428175966994566),(1491,138555311235258),(1492,72845455265533977341075596),(1493,53198639737299335484866695),(1494,1585447395251576900),(1495,153933305790471),(1496,14647174186978827886598),(1497,130307430326404),(1498,1044962122512277637),(1499,421967749342159459622661945971799740268548),(1500,13577312601638340927529),(1501,7674638256168252850309),(1502,9076667379610643931298),(1503,3088737),(1504,193520556818449),(1505,100616454529047),(1506,9335178533710866424028),(1507,9445872513900143747292),(1509,15033172021),(1510,77380144830940816776732848),(1511,3800466180030908203016),(1512,4503234732205480656826965045690510),(1513,436900847076171798),(1514,207264452165712),(1515,57430433512784046031290513),(1516,4169459609949858037808),(1517,1049447026616762533),(1518,8892362075606959333524),(1519,8412539555860442194052),(1520,8412530547011919970436),(1521,8892375604550803234985),(1522,120960977502356),(1523,98967321780264),(1524,8892375604550803300525),(1525,1585320400987488287),(1526,1085497268072390820),(1527,6752265023136403062824),(1528,1540287703718486038),(1529,12148039828),(1530,4169428079251955064849),(1531,227054990180374),(1532,463918595743858696),(1533,6490650879656382514360570779705353),(1534,9224480049372071608498),(1535,1261037034668236822),(1537,981897982155882520),(1538,99516138307731),(1539,1139534415481462938),(1542,68009715161149554038136982),(1543,1860034479021023257),(1544,792726454291046533),(1545,815249400700018821),(1548,1031445275040972933),(1549,4990047236500344320192460119933062),(1550,1697904892972556313),(1551,391851652166107156),(1552,72846488539946319787458735),(1553,1441187619047546897),(1554,1540287703248216083),(1555,74357461301979076927676551),(1556,9335137996365948010660),(1557,153933305790481),(1558,1720428389808480311),(1559,8191075032088661450767),(1560,74357129229057803783684231),(1561,3375225),(1562,3137657),(1563,86871888846994),(1564,77380144848956864553558185),(1566,1040457421158686884),(1567,125359358943328),(1568,1139503068191457308),(1569,138554573168844),(1570,2695489),(1571,13577312605486631624745),(1572,210014103412791),(1573,495449291633590334),(1574,188023401357399),(1575,72845344589573134576918664),(1576,193529012559952),(1577,8120705086),(1578,8120705079),(1579,29058670647),(1580,77380144848956864486310063),(1581,128108541542441),(1582,1585320401323089951),(1583,1031424932129702021),(1584,1031424932129742981),(1585,9445746397716004733009),(1586,9445746396612466040913),(1587,7932955736241568268438),(1588,990907379897245829),(1589,99517749035161),(1590,196819964190807),(1591,8120721449),(1592,60480052535383),(1593,3800466176179328770070),(1594,153941761531924),(1595,3800466176179530096665),(1596,508960090381402120),(1597,10330568524684251570196),(1598,66526292205590),(1599,1540282755445891091),(1601,508963389251911711),(1602,981897982156013608),(1603,10773348927599706152964),(1604,16913301628),(1605,106115020210338),(1606,14610330274165867102252),(1607,1477234008789229576),(1608,15302656096),(1609,138553498476640),(1610,61147003104704680988997221355635703874),(1611,210014103625815),(1612,108209708004933900502892567),(1613,262472003526792244406432153644),(1614,59243416400319521383055493),(1615,124809335308436),(1616,1261055726500126728),(1617,193520556818509),(1618,8053768216),(1620,1134986279256858705),(1621,25703227454),(1622,1657386792662081584),(1623,1008926177124515936),(1625,14906410421716555063337),(1627,1153060608667254963),(1628,68915523942520203527618660),(1629,22951944271),(1630,423386195809214484),(1631,105565197295772),(1632,8560329705974398263431),(1633,9076870067985173766183),(1634,74357719596934552016576681),(1635,1085469776657326242),(1639,9076870068535266394247),(1640,10920711208807335788549),(1641,180333933264904),(1642,113949818828313847023517751),(1643,1008912431550791776),(1644,99516742074432),(1645,292760366809817108),(1646,309519165997544756919495245870),(1647,9335065917327406284959),(1648,3468379737509964488712),(1649,10920936392637465042952),(1650,1477237308465479748),(1651,6494042136800291659911),(1652,1071984270166507591),(1653,596741507091464576815783280772),(1654,126457663250575),(1655,8191210140627843072027),(1656,1540282755446136851),(1657,1040432131384664214),(1658,8264965591174996852832),(1659,14647012062339038109705),(1660,227056064061462),(1661,1107989974220185766),(1662,227056064118871),(1663,824254950418931862),(1666,1333091880732491801),(1668,2150098843603716468584700197396484),(1669,810742502202318997),(1670,62870046285209169761992837),(1671,1112516666678870180),(1672,210019539492955),(1673,210013633912911),(1674,20856405592772658254225414),(1675,188023401308247),(1676,1612345297286275079),(1677,1585447395251560456),(1680,100616253898804),(1681,824246153117728888),(1682,74357793388417197140197542),(1684,9076622342513583374484),(1685,60480052510807),(1686,74356280534697629862477956),(1687,9335097462319832473769),(1688,74357830281905344559308966),(1689,1013429776952729720),(1690,1013432525396369528),(1691,76473450434699699634307231),(1692,77380144848943670346776751),(1693,53332488675350),(1694,6235688627930359955576),(1695,752181411314696312),(1696,62128246087688),(1697,9335178533710396661980),(1698,9335137994716478775460),(1700,202864257908784),(1701,1139509666066628636),(1702,4169256928720676110353),(1704,9335137994713458876569),(1705,9297983259302731743356),(1706,1585329197751697425),(1707,8892344073304957091960),(1708,508942493698654225),(1709,8523220018653901873302),(1710,9445602257236141539471),(1711,9076622340864584392851),(1712,66499000473372251483439244),(1713,141302278127729),(1714,9482765930569507987520),(1715,86869472436311),(1716,180333933281348),(1720,4888635188480499354405059534512278),(1721,4169428079253095849992),(1722,1261055726500126740),(1723,1139536611148849264),(1724,117661570228367),(1725,1477234008655208465),(1726,1914091971422199856),(1728,6862963503626974257287),(1729,76473081517817778801025186),(1730,1008872294812803159),(1731,8560329707621518287023),(1733,5132071145749814730407088525484096),(1735,9445818463007429484711),(1736,2854830263308669372652535903918587480829583510),(1737,5132071149981424160061995609325730),(1738,549700692145365843807275499662),(1739,1040432130780553366),(1740,1771072098453726330897),(1742,3579091732647842619412),(1744,4169401061502011777044),(1748,1062975421309026477),(1749,13577312597240294400048),(1751,5645361291824506896504),(1752,9335137994716478873769),(1753,153933305774097),(1754,1130507972356915350),(1755,66522131365896),(1756,19647332181198187853430801),(1757,633893310308972276954982228088),(1758,15089945617330784911409),(1761,75868987556423631027691686),(1762,124807321936022),(1763,75566055071195379099197599),(1765,76473450461726246408888477),(1766,15301804085),(1767,15302295672),(1768,423386195406520339),(1770,1139532215585407016),(1771,194065480204308),(1772,77380144830941916288123055),(1773,15033630807),(1774,10201342039),(1775,76473450461699304548401205),(1776,66523205148692),(1777,100067638714422),(1778,105565196853312),(1779,9334921785096228970639),(1780,5131999333438996614925688331485329),(1782,68009715161141307633746065),(1783,131953475919984),(1784,8523233532201361793186),(1785,98966248038424),(1786,512564606734553706001419346056),(1787,1139536614974398628),(1788,123157382897760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694931,get4 s2694931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211c28fc4e905b9 0x1d1433888f90906 0x20f40cb86050e9e 0x60c42880af10a6) (w 0x12042ac81e6832f 0x19c424141e78fde 0x18143a288f90e9e 0x110c59541e783ce)) (q (w 0x145433084870236 0x183c07185111946 0x120e2748841109a 0x120c2c4c3390f61) (w 0x23e44a081e7108e 0x65c30287450e9a 0x60c429883d015e 0x11bc4ff40af80de))) (q (q (w 0x6620c1c4db0c0e 0x25c3fc85af19d2 0x26a415d80ab0186 0x6bc40d8dcd0aae) (w 0x1f9427081831a66 0x1d9435e89c9141e 0x1e043e28b8d0d7e 0xd5c473811d1a9a)) (q (w 0x1f144d4821d1182 0x1af44e484871036 0x2724104811d171a 0x17d44408b8d0d7a) (w 0xab456f4197823a 0x220447388390333 0x39408e81970bea 0x1f4c10e8200832f)))) (q (q (q (w 0x15643158dcb1352 0x80608e820883cf 0x377a241cd571b75 0x272410088c103ce) (w 0x1f144408b8d0d7a 0x3940cb85f51036 0x2e3c3a24197823a 0x80608e81e78c0a)) (q (w 0x1bc0cb8853107e 0x7740e64197815e 0x12140cb41cd83c6 0x1d12242c06f01ca) (w 0x29fc4244591981e 0x16e42b985750c3e 0x13cc31085230882 0xd74268848109c2))) (q (q (w 0xcdc4f282790b22 0x1f3c4f081b909ea 0x1d2c47c873913f2 0x37431786050e8a) (w 0x21443f782f510b2 0x181459187448b23 0x16462c888470b27 0x7c5e28d430b81)) (q (w 0x2b5419b83270c0e 0x13843e781b91a6e 0x120447c89e113f2 0xb4c57184d10c5a) (w 0x1d1459188470ab2 0x20822c8c5910c0a 0x1d3c33885c1943a 0x121442985910c0a))))) (q (q (q (q (w 0x1bc057811d032e 0x2be59189ae80df 0xdfc0cbc35116cd 0x21640e64485870a) (w 0x2b041ec41cd85ea 0x18145df89d88b23 0x132426b8ad48efb 0x210e27984868fa7)) (q (w 0x16fc2de857d1919 0x15f6377887d0892 0x328c28a8661164d 0x248e0378a4c90fb) (w 0x2512012c0270049 0x2f2a4a2c44f055a 0x1dba4a5c923093e 0x1f624e6c2ad0562))) (q (q (w 0x248a4f0c12f141e 0x252e4a58847093e 0x314a50ac0a7017d 0x20469e4a4b86b6) (w 0x1a161b18684949b 0x211a538c5f51141 0x1a8c5af4a779796 0xe3414689e494ff)) (q (w 0x2a660728cbc851b 0x199a54dccfd0dc1 0x692553c15719fa 0x2ac6fa819d1322) (w 0x204e48088129323 0x287a560c0710f01 0x42423f4a1f981e 0x5400580110732)))) (q (q (q (w 0x2b7e2c5840f07ea 0xc24101810b11f9 0x24640ab48fd860e 0x1ab635681569233) (w 0x1d5c1ed4b2781ca 0x2374303840e8eaf 0x37414148dd978e 0x10e42ea4b5f88fe)) (q (w 0x14d4685847e96fb 0x27941668d389703 0x11743bd4b8d864e 0x2efe14d82ab0baa) (w 0x287a5e4c5f3105d 0x271a50fc357023a 0x245627b8117122a 0x206c1b88d230609))) (q (q (w 0x122c52a8aa09797 0x29561da88f90e3a 0x300626484d7195d 0x34bc6638c5904c1) (w 0x156c2c085e30c12 0x302e47c8a489813 0x30561b88b150e15 0x2372396c68d0e59)) (q (w 0xed432748dd9812 0x17cc4654c098416 0x305e1998dee9197 0x3282068c0d10211) (w 0xbea61dcc0f0cce 0x78c5934c59938a 0xfd61fa8398964f 0x3b2640c3571875)))))) (q (q (q (q (q (w 0x80c333854d11f2 0x3b608e890302aa 0x1d5a646c4f719c1 0x2792632c8f518ca) (w 0x70c52e4ca78582 0x954161802a9963 0x23b41408bb0996b 0x48c3148b9510fa)) (q (w 0x28c43d78b8f06ae 0x247447c84811066 0x2ec63a689410e8a 0x110c25a86ed1965) (w 0x32f628a85111946 0x111c663c4bb0a2d 0xa7614e83829993 0x15c608081b10ae1))) (q (q (w 0x1dec0ed80730b95 0xb7c416857118d6 0x21243078b608ae3 0x1bb45b38b568b97) (w 0x328c28a86610886 0x1d3448e89411662 0x21dc5b0c6050e8a 0xcfc27487bd0b96)) (q (w 0x231c446882f1092 0x172e2fa85f3116e 0x2f9a14ec3590539 0x1d1c38948b78666) (w 0x17544498d688e8f 0x1fbc5c082cd073a 0x1604199833715ea 0x2f1c30485e50bc6)))) (q (q (q (w 0xb0c22887748c13 0x26c428a84410baa 0x17d430487f7107e 0x13a42c086230b2e) (w 0x25044ed8745123a 0xaa304c6050e9a 0x2b52015c0c304e6 0x224e19987ef171a)) (q (w 0x1d344a08abf0c11 0x18262e584e90c0a 0x2ad655a82f108fd 0xa6c4a08a5f0ba9) (w 0x165c3028b570e9a 0x18143a2891d0c46 0x172c304858109d2 0x18241998a768c13))) (q (q (w 0x29de161826094bf 0x1d3c3668bbf0709 0x103c55fc5ad0c0a 0x17d442389b1156a) (w 0x16045e385e50c0e 0x21d441688050b96 0x26c257ac60914be 0x2bd46008df9157e)) (q (w 0x20b440285cb0b02 0x172e3048a5f10ea 0x2144304c33f0f85 0x232e16e88ca94bf) (w 0xeb218dc31b1a95 0xeb619984e90bea 0xeb2405c2bf1015 0x147c43f43ad8b96))))) (q (q (q (q (w 0x20da1d6c5cb075a 0x221228fc4e905ba 0x13a45b04abf8456 0x214419f87c315eb) (w 0x20dc46d889b0bea 0x147a44dc3ad0b96 0x226c1d685cb0c8e 0x226e080847e875b)) (q (w 0x2d861d683331bf1 0x22fc5b0864710e9 0xeb61d6882d0b96 0xbea535c34b14d5) (w 0x4044894b618696 0xdfc154834c9227 0x6c0bc434d870a 0x19fc33880e302ae))) (q (q (w 0x2efe2268cc68037 0x57a36dc6db0985 0x12c3244c0180ee 0x33c41c9874f0d7e) (w 0x2b42025c74511f2 0x1a4511439380d2 0x21dc1998ab880d3 0x247459c4a238be6)) (q (w 0x1d344a0874515a3 0x15be2b788da998f 0x32d2665c6011225 0xb0c6104ccd8156) (w 0x288c57a8bc899d3 0x22362f9888d118e 0x22343de833f14cd 0x106c3af488d8be6)))) (q (q (q (w 0x1d7e27485151672 0x147a463c2a30709 0x142c1d688250c5a 0x188c2cb85d28a3f) (w 0x16042aa852504d2 0xeb43168de484d3 0x13a467e4a678a16 0x8ec17b84869673)) (q (w 0x1a6466a804b00da 0x18143a288f90e9e 0x2da44d8404b89d2 0x2fb40ed804b1652) (w 0x2ce443c85550a4a 0x147c33083e114ce 0x2cb444685810e8a 0x331c316887b0fee))) (q (q (w 0x142c1d6860f0b6a 0x12e302874d1282 0x15542e982c31351 0x1144476877510f2) (w 0x1ed43848c970b2e 0x1d1448e88f90096 0x1fdc596888d0b02 0x1444663862d10f6)) (q (w 0x16d427485150882 0x250428583ad0c1e 0x169a025c6050e9a 0x21fa28fc623050a) (w 0x12c27482dd182e 0x12c2748ca28097 0x12e302874d1282 0x14d429b85250ac1))))))) (q (q (q (q (q (q (w 0x8fc1ce857303b6 0xabc0398a7d0b7e 0x29f631c86d094cf 0x2ca6412862d106d) (w 0x18a2596c5f51095 0x23b41ad895304fe 0x1bb4398891d11f2 0xb7425a8443165e)) (q (w 0x24742758c5d17d6 0x33240a587950e8a 0x9fe302874d1282 0x23b44188ccb04d1) (w 0x1fac5d887cd1046 0x1e543a2891d11f2 0x18dc5978af50296 0x142c1d685150882))) (q (q (w 0x24740258379111a 0x5dc0a587950e8a 0x13a4302874d1282 0x310213fc04b04fe) (w 0x9a6418826905d6 0x9a44f682a316ad 0x23e4446844311da 0xeb41bc863704fe)) (q (w 0x12c3a2891d0a16 0x1d344a085150882 0xeb46b184e90c0a 0x377402583790a16) (w 0x9a616189908097 0x9fe25a84bb1655 0x2ae21a9c3530f9d 0x1cc6025850b02b6)))) (q (q (q (w 0x6fe43081bf1189 0x1dd440ac8151351 0x25443fb87d10f6a 0x1cb42d3488d8376) (w 0xa044768cbb042a 0x2e3c5ca86290246 0x12c1198aef06ae 0x18143a2891d11f2)) (q (w 0x6fa091c5b50e62 0x18143a28cfd0be6 0x2142091c1230096 0x203c2fa88171362) (w 0x6fe04187e30362 0x232a2d3c6ed0699 0x18b461c41238246 0x156c2c08d511bca))) (q (q (w 0x1d344a085150882 0x21fc0ad8dee8e5b 0x12c16e850b0e5a 0x16ca396c6050246) (w 0x20c520880f015a 0xb5445785d30362 0x221c2fa87cf0ee2 0x142c2ad85811aa2)) (q (w 0x1cc61bc81770c0a 0x1cb439881bf0efd 0x110422884b10d0a 0x12c28a851105ba) (w 0x48c302874d1282 0x18b42fa8352837f 0x48c2da8d771aa2 0x2474025888d0096))))) (q (q (q (q (w 0x11043a28685037e 0x1d344a0851508a2 0x20543f143538c0a 0x6ec1a987c30efe) (w 0x1a1422084511aee 0x2504025851505ba 0x6fc09186050e9a 0x20f413b884a837f)) (q (w 0x23e424088ed0bea 0x35dc6a886050e8a 0x6fc091804b0b6a 0x23b44b488d484ef) (w 0x1d1447c82dd10d2 0x48c02582770c0a 0x47c07b404b837e 0x15a463688d081ef))) (q (q (w 0x159c2b483f28247 0xf5401083a4837f 0x2efc2d3402187b6 0x12e274804a84ef) (w 0x1e721a9c11d17fd 0x13a40f443f38be6 0x12e0258ddc83d3 0x14ba342c5f31189)) (q (w 0x1d12202c409080a 0xaf46ec472d9026 0x2c5465c47319362 0x1e7610c89b08eff) (w 0x172c3e1c49f07e5 0x21e22e5c04b112a 0xccc41288571812 0x2bb22e5c5cb1572)))) (q (q (q (w 0x172e2e5880f98aa 0x127c40ac04b187d 0x217c12b8894910f 0x12c45c83ad105a) (w 0x22be6f9849f111b 0x1f7245bc8b71049 0x34dc20748c59812 0xcdc0dc8b811197)) (q (w 0x22bc45b88c51bca 0x18143a288f913f2 0x2f142f286070bc6 0x22342e584d10b02) (w 0x30243c948af9bc6 0x127c412885710f2 0x22be44688af0666 0x378a462c39d13ed))) (q (q (w 0x27da4b4c8af18aa 0x218c3c88991876a 0x1d344ed8c551046 0x127c55a839d0c0a) (w 0x2f142f288af12d2 0x160444684d10c56 0xaac66845cb8b96 0x1bec3678457074a)) (q (w 0xf6c1fc869d0dde 0x115e27a84f307b2 0x174a37dc04b1bf1 0xa441ce8bdb1ad2) (w 0x26c4182847f050e 0x16042ef83710c36 0x27842b88913152a 0xb7c402810118d6)))))) (q (q (q (q (q (w 0x1d1448e874f0d32 0x2254302874d13b6 0x1f64250804b075a 0x18141da87451236) (w 0x12c1d688950902 0x2af40cb45718df6 0x1b340ab8c53070a 0x65e302874f0ce2)) (q (w 0x172c02585711171 0x11642fa88928ae3 0xcdc5c083a7081e 0x17942f185810c56) (w 0x22362688d430c0e 0xed403a8b8716bd 0x350c2f2888d107e 0x276c6f98be71572))) (q (q (w 0x18143a7874d0ca6 0x15c431584d1093e 0x22561998aee9127 0xed446248af9126) (w 0x17943c98ab5118b 0x16046a188b70666 0x18143a689db115e 0x18ac2688893093e)) (q (w 0x223455c48938ae2 0xccc2b8889310f2 0x23b2446c89310f2 0x6dc3b7445788ae) (w 0x103c1ec8d3700e2 0x1f341da8b5f073a 0x18ac418878d1042 0x13446a186070bca)))) (q (q (q (w 0x22be0db89aa9127 0x1efa45bcda91701 0x19c69b8197035e 0x224446887dd00ea) (w 0x22dc1ce840f118a 0x181c50788931be6 0x16046a185e30bca 0x194c48e89db1572)) (q (w 0x18143a787450e9a 0x22342b884d1093e 0x22de3e185709127 0x107c35a864904bd) (w 0x2a8409181df0746 0x29f2091c3f91a32 0xe4c0aa83a50236 0x2c141fc81230f7a))) (q (q (w 0xed403a8c251322 0x1d3c34c867118de 0x1d1448e871d11f2 0x48e302874d13b6) (w 0x22345e488b70d0a 0x175212fc893067e 0xdc46da85ad050e 0x1fac3e68bef1362)) (q (w 0x22bc1ec46b5867a 0x1e7c3c383b51a6e 0x1d40338196915f 0x231444888d10f7e) (w 0x103c22c86b5115e 0x2ad4507839d0756 0x16046a185e50c0e 0x1d3448e89db04be))))) (q (q (q (q (w 0xcfc24f86050e8a 0x13442e5888d1126 0x1f6a033c5710c56 0xccc37d425f8be6) (w 0x2b242b8c04b10ea 0x274a2e5c067075a 0x18143a286b58e3a 0x305a446c8370df7)) (q (w 0x1bec43f48938df6 0x19c5968893115f 0x18bc45788789127 0x224e1998892915f) (w 0x13843e881b70a45 0x114c3ba899d1492 0x127c3c98b050882 0x1d143a688f913b6))) (q (q (w 0x21e443f83b50c0a 0x13440338893104a 0x172c03388af0b96 0x48c4e987a49127) (w 0x127c30287450e3a 0x19c55c833f111a 0x20da091c8930b96 0x2142446c71d13a6)) (q (w 0x1e9222bc3b508ae 0x15ac36b48af893e 0xe4c0aa83a5116f 0x25a653188369237) (w 0xfe422b891b0c11 0x22bc03a8991160a 0x19c41da85270096 0x276c47c874f0d32)))) (q (q (q (w 0x2234637856f0e9a 0x18143a2874b0e72 0x1d14366888d15a6 0x19c09186050e9e) (w 0x1e7a091c8930b96 0x191c46a4457893e 0x19c44981231062 0x48e21b80c480cf)) (q (w 0x205209fc13f061d 0xccc3f745cb8f86 0x1f0e08387508c13 0x4741ab85651839) (w 0x1d1448e874f0d7e 0x33d44b989b08acb 0x26c2446c80515d6 0x2014446889386e6))) (q (q (w 0x22be0358b78911b 0xd360a88abd0699 0x1e74449877f0609 0x21842fa884915d6) (w 0x15942f988090fb6 0x288c2e586050602 0x23746a1477f80ce 0x1e762da8d7709a2)) (q (w 0x1c745fb82f70a85 0x1e76315879c8fb7 0x211c6a886fb117d 0x19c3bf85f50f36) (w 0x212624f88098096 0x1e7442486fb0f49 0x1bee3bf80671012 0x20263ec888d10bd)))))))) (q (q (q (q (q (q (q (w 0x17d442383010aca 0x212602585710c0a 0x20f44ce83e91555 0xfa6304833310a2) (w 0x3d419e8c150fa1 0x26743bb8aeb09ee 0x1fdc43f883f10ae 0x1e741da8a6d07d2)) (q (w 0x1dfc37d85f51092 0x2af450943e980ce 0x1a2e345868f0c7a 0x1ddc07a8b150e31) (w 0x1f8c428834b15d6 0x159435a8c5310d2 0x18143a285f50602 0x19c3bf88490f3a))) (q (q (w 0x1a141f4c6fb07d2 0xfa422b88b88acb 0x2fec0aa44578096 0x33fc4d8468582a2) (w 0x2034085811d10c6 0xfa41998b2c8d6b 0x1ddc1a688628df7 0x5440aa80dd00ca)) (q (w 0x1efa1a6c8d11122 0x212c35a834d067e 0x19c418087dd0bea 0x21e4302874f0d9a) (w 0x15943ce88d50df6 0xfa445c806708ae 0x17ac5d240678096 0xabc13d434d8bc2)))) (q (q (q (w 0x152c02d83ca84f7 0x252c03343e98a92 0x30844d844578096 0x287441245658c32) (w 0x18143a786710666 0x115c44383f3023a 0x1bee44a84568d6b 0xfca3bfc3330fed)) (q (w 0x18143a28357181e 0x5523eec6fb110e 0x1d40cbc1970236 0x208c43287b30fc7) (w 0x18143a786710f22 0x66c0ca8522901b 0xd6c18782990f0e 0x171c2e48c530696))) (q (q (w 0x26242eb41958c56 0x2ecc00283cb08b2 0x2da42a68bc5193e 0x18ac26884811b26) (w 0x66e11385ab0c02 0x29a40858c2b0edd 0x171e11387cd1ab6 0x314c1a58b19061d)) (q (w 0x171c302874f0ce2 0x1d3c3388bc50b92 0x89c2d586010c0a 0x27dc5e445c78602) (w 0x154c23f83af073a 0x66c2e385e30bca 0x26c42d582270b96 0x1d344ed874f0d9a))))) (q (q (q (q (w 0x19c300833d0c0a 0x1bec3ee880d05be 0x20542688887067e 0x1f8c3d6419b88ae) (w 0x66c40887eb0f16 0x18143a786710df6 0x66e22b833f110e 0xb7c3008a5b0a99)) (q (w 0x171e4d885ab0456 0x2afc52d8a6b1789 0x18143a2891d032a 0x16ac11582df0c02) (w 0x1d443c585c71362 0x1f345f78d5a832b 0x172640187aa8b8f 0xb7c30080dd1315))) (q (q (w 0x1faa3f1c9b1044e 0x20340ca87e31bc2 0x3d408386fb0fba 0x19c19f819b01ba) (w 0x19c4366845709a2 0x205444386050e9e 0x42c6ad89b0832b 0x32843e88a1d0337)) (q (w 0x1fdc3a7867100ce 0x215c30282df00ea 0x183c1998867104a 0x1ad4443845705d6) (w 0x2af450986448d6b 0x46c08886410fc7 0xcfc3d786858d0a 0x65a406c833106e)))) (q (q (q (w 0x65e302874f0ce2 0x1d40cb85f30f79 0x18143a587390ade 0x65c3d947bd867e) (w 0x172c3de880c9093 0x1d3c33886cd08ae 0x1ad41c881950c0a 0xe462f986f6832b)) (q (w 0x26c209fc22b027d 0x21ba35ac25d04b2 0x1cc64d8873108b2 0xcf42ac849f0f16) (w 0x156439847bd8c56 0x1fca398c62b067a 0x1fce00781d90ffe 0x18143a289610e62))) (q (q (w 0x19c24085590f7a 0x1bec0ca8457102a 0x1ef63008cfa8e63 0x219443486850f65) (w 0xd2c629468590b2 0xcfc00f86850f7a 0x19c4366833d0656 0x19c3ee86050e9e)) (q (w 0x1bec398819508ae 0x1cec30241958b96 0x1a163f186a08b97 0x2ac2208b250179) (w 0x1dec0d889b10aca 0x20b4402829b0556 0x1f641ce803706fa 0x27e41ab81d10a5e)))))) (q (q (q (q (q (w 0x65429285550b02 0x1b3422b83ad00ce 0x276c3a288f90e9e 0x5dc02586050e9a) (w 0x15c41bc83ad0c6e 0x2a34099839883a3 0x184c4d885ef1466 0x217c630860105be)) (q (w 0x1eea2b2c8050a4a 0x15940e8804b067e 0x19c0ca83ad08ae 0x74624084a10096) (w 0x19c43a8d831295 0xeb60258805032a 0x15444bb807b0ea5 0xc044b088088acb))) (q (q (w 0x15943cd86050e8a 0x155c5da83ad08ae 0x19c0ca804b03a2 0x74608e8b328097) (w 0xccc412879300ea 0xeb60258457093e 0x32843e889e31ab5 0xb7c302874f0ce2)) (q (w 0x26c4412885700ea 0x19c24f88670666 0x115c17583ad0c1e 0xeac29a43ad8096) (w 0x183c66c83ac8acb 0x363c6e143ad88ae 0x14946a185550b02 0x18de62a83ac8ae3)))) (q (q (q (w 0x46c03283b718c9 0x262c4e68abd036e 0x89c1c286410f9a 0x20dc180860105be) (w 0x209c3c687af1046 0x1d3c33886cd1066 0x2b4c3d243b78c0a 0x127c1db874f0d9a)) (q (w 0x13442b8860508ae 0xeb403381950096 0x115c19f88488df7 0xb7c0cb85c88e63) (w 0x1bec03a89c70e62 0x1ce41db8c6f0ade 0x18143a7874b0ce2 0x65424f84d10ae2))) (q (q (w 0x26c419f863700ce 0xede02583ad08ae 0x171a2b2c1fb0ac9 0x1e34411830105be) (w 0x1d440a387868ae3 0x180416f8a3312a6 0x14943d28791055a 0x19c22b8571032a)) (q (w 0x5c0a387aa8b8f 0x180416f8a33032e 0x171c03a89c70e62 0x15942b88c6f0ade) (w 0x1d3c3a586710e72 0x18ac30c86130c0a 0x149419f89b1076e 0x12c1d68457093e))))) (q (q (q (q (w 0x51e31b8067032a 0x85c3438c870709 0x46c08e868b0fc6 0x37841c9815501be) (w 0x1d3c36686710d32 0xcfc30280750f5a 0x51c3fd87eb0f16 0x127c17585270a72)) (q (w 0x65402583ad08ae 0x17c669414780ce 0x6dc055824f0186 0xdc61587750576) (w 0xcac19f89b1003e 0xa2c1254197873a 0x7c1308a75121a 0xb8c170870b042f))) (q (q (w 0x65c3e8428b8bc2 0x19c447c89db13f2 0x18143a787450e9a 0x34bc3bb8857023a) (w 0xccc3b485250aae 0x172c42b41978efe 0x37423c85ef0c02 0x362c3c9828b032e)) (q (w 0x1da46978bb50efe 0x14940fa8df70666 0x51c22b849f0aae 0x65e03381950096) (w 0x190455e811b175d 0x1d3c36686710c7e 0x1ecc43288690c0a 0xcfc00f8c550f22)))) (q (q (q (w 0x14942ab8d2f0656 0xe52145c85903ea 0x178417182e1042e 0x127c3bb828a842f) (w 0x115c025879d032e 0xeb60338195028e 0x185c14586010bdd 0x7d43b482170a62)) (q (w 0x11e429285571a5e 0x1da45da879d075a 0x51c22b849f0aae 0x65c03381950096) (w 0x1e2c10087f2842f 0x155c2408197042e 0x6540258147093e 0x18b4440404b80ce))) (q (q (w 0x51e0258dce80cf 0x235c4738d651339 0x190c352419580ce 0x23d210bc2b5032f) (w 0x18e08d8063077a 0x15ac1f084b5127d 0x2632145caa701c6 0xad647e8a550696)) (q (w 0x18745cc85ad15d1 0x177c63484b116f6 0x98416f804b056a 0x304c1958c6b167e) (w 0x2f7c16f8007000a 0x2204274865110d6 0x206c2af87a70666 0x51c41c83b51182))))))) (q (q (q (q (q (q (w 0xa2c47a40078096 0x13a44d38443088e 0x237c41c87c500ea 0xed402588c1113e) (w 0x1e0038147067e 0x2304025859d11cd 0xad2003c0070096 0xec30d847f0bbe)) (q (w 0xb7c0808bdf18d6 0xcfc14587c4856b 0x23d44d38443088e 0x21ac15a87a700ea) (w 0x237c41c84e90ca2 0xed40a388c1113e 0x235c0258007032a 0xd4433e40078096))) (q (q (w 0xa2e24f87a6832b 0x228215ac04b000e 0x31a45e580f5044a 0x11046c885df08fe) (w 0x2a6c4c88b05073a 0xcf435a88f50216 0x1f9416f881b1362 0x12c1da8075191a)) (q (w 0xe0c3108c6c875b 0x1ba437086cd0e3a 0xf842b58a1a876f 0xedc4c8839f0746) (w 0x13cc26e87810556 0x1f941d684e109ea 0x21ac1998881191a 0x134415a80751812)))) (q (q (q (w 0x157c46f889f000e 0xed441c88cd028e 0x318a15ac04b11ae 0x1f943c08b05036e) (w 0x32345fa84e1076e 0xccc44082ad133a 0x127c47387a700ea 0x20e446b83b5056a)) (q (w 0x51c00384d10096 0x1bb40928624856b 0x325c22484450aee 0x1cd43b08c470b76) (w 0x16644e9871d0e42 0x235c44088e7055a 0x227c46f88cd1072 0x1c15a862f0c56))) (q (q (w 0xf4c0ef40078096 0x247434989971626 0x1b0c363844311f2 0x32f433085151946) (w 0x13a44d882790e2e 0x1f1440d88df113e 0x266a15ac04b067e 0x244c69487e50216)) (q (w 0x5521d1c81b0202 0x27743f2819b00ae 0xb7c1d187a700ea 0x13a415a886b0c02) (w 0x233440d83331102 0x1c0a3804b1072 0x1f9202bc04b1182 0xd5c1ad886b1996))))) (q (q (q (q (w 0x2b143c041479036 0x1c5c28a419b88a2 0xd5c08e8a02856b 0xeb61ab88228747) (w 0x42c08e8d9710d5 0x19ac4e381550fca 0xcf415683850d8e 0x1e9c03a83331102)) (q (w 0x239c41c80071246 0xede02b849f0096 0x13841c284dd1549 0x55433789170d96) (w 0x1d416f8d5b0216 0xef450f886a877b 0x134440d89b11072 0x248c02587a71102))) (q (q (w 0x20e448a87e5093e 0x12c003849f0f4e 0x248c19983b700ae 0x15e02b8007093e) (w 0x6fa1d1c3a310d5 0x2a220dfc8db089e 0x17d442643b7820e 0xf4e24d88ac877b)) (q (w 0xc2222bc5a91559 0x13c41a587df0286 0x180c2b48b2f0c4a 0x237c3028745123a) (w 0xef445d82df115a 0x258a1dec86507a6 0xef446f43d3855a 0x11e61678260877b)))) (q (q (q (w 0xcbc4e783230599 0x5c612e81708adf 0xf6a12ec04b10e5 0x19c44ed8155173a) (w 0xdd22b8c74f0e9a 0x7642f74375852a 0x4c0b845bb83ae 0x16e02d830e82e3)) (q (w 0xcdc1b38b4304c1 0x5bc06c8499079a 0x35661b800d01aa 0xfb40dc81c102e2) (w 0x13e42398603180e 0x180c1f680d481b3 0x35627c8c0708e6 0xd1421e87f118cd))) (q (q (w 0x1541e68de708d6 0xdb40a181a50932 0x11cc30183e707da 0x5bc19c80d482df) (w 0x13e4263862f0a46 0x11cc30186070b76 0x17d445940d581b2 0x35419980d9908a)) (q (w 0x1e9c54c885281ab 0xccc3e287e509ee 0x12c06a81c50372 0xa6c547416f81aa) (w 0x29741c6878111ce 0x235c03a83671332 0x2fe20b8c62f1036 0x5bc0b841b9945e)))))) (q (q (q (q (q (w 0xccc0a58923066e 0x2aec41c417181aa 0x5c40e0c62f1036 0x354025828b02de) (w 0x248c00340d58672 0x1e3178abb0666 0x1f9422084310371 0x1d427084f70a46)) (q (w 0xa2c46b88e7133a 0x187c19b8adf06ce 0x134419c81c1178e 0x1c19989230096) (w 0x2792003c62f01aa 0x18bc2f385db0e92 0x12c40d4007800e 0x235c199894a81ab))) (q (q (w 0x1e0403888f5076a 0x13dc3d38117038e 0x12c2858379124a 0x362003c0d5000e) (w 0x1e00383330936 0x35645485f31165 0x37c206cc4350ba9 0x5be292855303aa)) (q (w 0xf32003c49f000d 0x18920b8c42b0022 0x17d43ae41b99256 0x13b42cf86288383) (w 0x51409e83948517 0x55400e8150868b 0x11ae1ab8adc887b 0xda2263c1c70189)))) (q (q (q (w 0x18b41c684f9866e 0xdb44a4452385ae 0x7ec53c8a168b77 0x10c02285408b8f) (w 0x1bda021cb1d02aa 0x17c438645c98bf6 0x184e2298a668b97 0x15fe35187290afd)) (q (w 0x269a043c08702bd 0x33e4333463788a2 0x190e07281510c7f 0x19460ea81d90a9d) (w 0x31aa352c04b1089 0x2fb235ac1d303ae 0x3c3fa46f78b02 0xfea37dc1d903aa))) (q (q (w 0x17c440f43fb87fe 0x181238bc8010096 0x74c29841b98372 0xecc1ea472983b2) (w 0x31ac3f74731883e 0x206c0e981d70bea 0x160429a41d78f16 0x1b9a0ecc1d903a6)) (q (w 0x10ac1e646e788a6 0x24445e18bf68e77 0x35246564749923a 0x1da65c881248ec3) (w 0xaa420188110ff6 0x113c3108cad0b72 0x1d2c39c877d05ba 0x4c00488a10c0a))))) (q (q (q (q (w 0x314c40d4775801e 0x17c445047758eea 0x65e0cb82b28ef7 0x1dea3bec94f0e85) (w 0x207c00780090026 0x1fdc2fa86088ef7 0x182640d877b0eea 0x15d23bac35d0c49)) (q (w 0x18942dc835d06c2 0x1dee15883848aeb 0x1c5c304849b1009 0x3c00980091142) (w 0x1c5e0a189e88c13 0x166410185530e85 0x1d0431282ff0b2e 0xe6c24c810b0286))) (q (q (w 0x1dfe3048399072e 0x1eae48885ff0e85 0xb723d6c49d1805 0xe641cb849909c2) (w 0x181445047dd8c12 0x18a42db8cae8fbf 0x12622dbc4e109fa 0x4543ea85b70f56)) (q (w 0x25041c182fb0216 0x1d3436686bf123a 0xd5c3ef874f0e8a 0xf941f5839707e2) (w 0x33122dbc6090732 0x25b431487430b2e 0x30d430483970736 0x18a64ba82ad0dea)))) (q (q (q (w 0x13c43d5c49b195d 0x138424c81430faa 0xf941f5839707e2 0x1d0430186090732) (w 0x1f7465747df8b6e 0x1f540a1849909fa 0xfc43ef862906b6 0xe641f283eb072e)) (q (w 0x1d0430188a10c12 0xfac1f287ad0b6e 0xaca27ec60907e2 0x1a9c44482331aaa) (w 0x14bc12986a30ac2 0x16e4331857304ce 0x16d42278cad0aea 0xfc41c786f30736))) (q (q (w 0x18241f283eb072a 0x25043a2891d0b32 0x18143a587390e9a 0x13b427288a10e86) (w 0x180c3a0835d06c2 0xfac3d584fd0bfe 0x15d630483e507e2 0x1d142ba85ff0ef9)) (q (w 0x22222bac8a10c0a 0x16de5e08d5509da 0x1d420389b31595 0x16dc15981cf0416) (w 0x1a7c12986a30d4e 0x113c65685b904ce 0x25044ed874f0d32 0x18143a587390e9a))))))))) (q (q (q (q (q (q (q (q (w 0xe3c37987ab0b32 0xf941f883eb09fa 0xd7424e87510c12 0xfac3d541cf86c2) (w 0x94e30483e507e2 0x228424e8b330ea1 0xa9401489088567 0x4640878a470476)) (q (w 0x1bcc1ae82b305ee 0x1a6435f8527071e 0x276c03a8ac70e9e 0x12743a886050e9a) (w 0x23c40e042b39142 0x5543a088a10216 0x1d42ba834b0566 0x1d44302874f0ce2))) (q (q (w 0x1bd412988a1093a 0xa442d842538aae 0x912159c54f0a92 0xe6c1cb82b304a6) (w 0x18241f585750b6a 0x1d044f188f084a7 0x18143a78671039e 0x12743a8834b00ea)) (q (w 0x94c3a186f50aea 0xf941f883eb0ff2 0x73c3a045b78c12 0x2bf42db88a1177a) (w 0xf941f883eb09fa 0x94c3a185750c12 0xfc41f587f90382 0x22820e0c60907ca)))) (q (q (q (w 0x1e243bf41cf8b96 0x16643ea87430bfe 0x189c31284e109e2 0x228424d8caf0382) (w 0x18241f883eb07ca 0x22843028745123a 0x12f45d0847e8383 0x12c2e542538962)) (q (w 0x15d613a8da889fb 0xfac0e084fd16d5 0x228430483f107ca 0x17bc25680148b6f) (w 0x55a2e5c5250782 0xc7a314c1551a2a 0x1f92331cc0508e2 0x1d464646a78602))) (q (q (w 0x1dfe10f82468efb 0x8fa3c4c4e70dd9 0x12e428b47ab9396 0xf0422b47ad888e) (w 0x31c21880bc88af 0x160c2974431837a 0x1f7e15687608fbb 0x1fc62288a3d1485)) (q (w 0x18ee10583b50c75 0x1fce2738443125d 0x194108865502a9 0x98418e8c668cab) (w 0x2da41738a330442 0x2dfa3fac5ff027a 0x179c06d47fb80ea 0x194023815481b7))))) (q (q (q (q (w 0x1364265800a808f 0xf3c62885708bcf 0xf3e3a6894107a2 0x18423ffc4c517c9) (w 0xc840c448058af6 0xc861fc83a48313 0x1a82404c501081d 0xfb426f480d9722)) (q (w 0xc3450e44df87c6 0x2b84361430d8a2a 0x20565ad85b29023 0x21162288a071b65) (w 0x422424c10b16c9 0x113c6234861800a 0x18a2432c851112e 0x1d42038a47008e))) (q (q (w 0xab422788410f1e 0x1cfc34c86711042 0x16d443287371342 0x2fd2432c83f1042) (w 0x17c442a48678562 0x221e16889b690df 0x222611d82f70c4d 0x16fa446c16915a9)) (q (w 0x1a944374891854a 0x115e2ff84568d4b 0x224e207858311c1 0x12ba44acdd70a2d) (w 0x103c280816b01b6 0x36e236847d08f6 0x2b1a23dc8e510dd 0x1d344ed89f3079e)))) (q (q (q (w 0x20841e7c0750c0a 0x12743c785ff08da 0x11f6428849b108e 0x17fc2478a730a9d) (w 0xb72247c5570a4a 0x225e42884af89e2 0xba41fb899515a9 0x152c368801f0042)) (q (w 0x1ac03285970c72 0x276c39c83db0b72 0x149c420874d0e96 0xebc0648851089e) (w 0x14bc2b98c3d03e2 0x17fc24c83c101b6 0x225c3e7813b08da 0x1e3c24d8847091e))) (q (q (w 0x33045da875d093a 0x181423e85570a4a 0x36e09d80da803f 0x11ec06d88f30f9d) (w 0x14e4293849b108e 0x1d1448e84570b6a 0x1d743fa883d0c0a 0x15545f18cc1176a)) (q (w 0xba63f78525003e 0x149c54b85f1124d 0x7c2aa85b50a4a 0x2c4433e447d85d2) (w 0x2eb468d823f06be 0x1a6448e89db1282 0x1d3c3a2874d09e2 0x36c30288470f9e)))))) (q (q (q (q (q (w 0x76c25180750936 0x14bc5f6839d081e 0x210423e82630b0a 0x155422b8525109a) (w 0x36e1748821003e 0x16d429c852708f5 0x994587869e88f7 0x8ec41e87750da6)) (q (w 0x8ac2cb83bf047a 0x29ec2a4841b0406 0xf1c03a83d9080e 0xe741d5875d007e) (w 0x1a6448e89db08f6 0x18143a787450e9a 0x17fc29c8481109a 0x208406d85550a4a))) (q (q (w 0x1f0200fc01f05d2 0x180c24c40db8ada 0x1944f342e98286 0x15c423dc06b0837) (w 0x123e3a3851688fb 0x144a2b6c6cf0041 0x140c56a451388aa 0x4ec3ae47f58a02)) (q (w 0x6d4055802a912f 0x13c428a48d1857e 0x115e2aa845691ab 0xefa28fc51f0c4d) (w 0xefe1ea83dd008a 0x2bfa38bc1ab0e2d 0xd8c41e48db80fe 0x23964f3887c91bb)))) (q (q (q (w 0x192407185f10e11 0xf840ab81550196 0x208410f8cea9213 0x98c484805f00ea) (w 0xd941b1867d107a 0x21444268841114a 0x1d3c338803f000a 0x18143a2891d06be)) (q (w 0x1ec419c885486bf 0x13c41af84b50966 0x110c525883f05ae 0x328c288844f10a2) (w 0x23542788bc10ee2 0xb9c09e830a86bf 0x2cfc59a49158c06 0x1d7403f8c11048e))) (q (q (w 0x215248bc4b1122a 0x246e3f784bd13ca 0x249e278836315ad 0x225a464c1031191) (w 0xe9c55c48978282 0x24be26589fe9257 0x34430494995aa 0x218656586ee801b)) (q (w 0x6924a5c6031079 0x20fc19a80ab06de 0x20f442987ef18aa 0x31d40d5846d05d2) (w 0x1d3c338849d0f1e 0x123a4a9c8530c0a 0x254c3e749618962 0x2d043b8894111aa))))) (q (q (q (q (w 0x1d344ed83d5075e 0x214c24d88470c0a 0x21824b1c49d0f1e 0x19845a48cc9175a) (w 0xba441e89630f62 0xf741ea806b075e 0x276c236884d1082 0x1d344a088d50f9e)) (q (w 0x214c24e878f0c0a 0x1572430c49b108e 0x6d455788870a46 0x213432088508abb) (w 0x8841254887907e 0x31c39d89638ab2 0x119a443c88705aa 0x64c16380c112c6))) (q (q (w 0xf0456a897f02da 0x157444382131096 0x3408480330072 0x20f429382e9166a) (w 0x2b2c42a83a50192 0x1a3436789e70ee2 0x1ac1e884b1097a 0x2e4c5c8805f00e2)) (q (w 0x1454410810b0082 0x2d246648157091e 0x213442081771bc2 0x19c4366846d0fde) (w 0x1f3c3a2871d0e9e 0x18143a6894111aa 0x211c429849d0f1e 0x64e430839d0936)))) (q (q (q (w 0x254a1e8c4cb1ac1 0x2b5405680bf0856 0x1dc40d5805f07a2 0x250446a87cf00e2) (w 0x12743c786050e9a 0x1ec424d884710a6 0xf0c4a944678326 0x2b40cf81650eba)) (q (w 0x1dc404888970356 0x157624e878f00e2 0x157456a84cb1669 0x250446a87cf08ce) (w 0x211c42986050e9a 0x1ec4430839d0936 0x22340cf44678326 0x254c0a080a70786))) (q (q (w 0x1dc40d584671192 0x250446a87cf00e2 0x12743c786050e9a 0x1ec424d884710a6) (w 0x1d3c33881570326 0x214c24e878f0c0a 0xda404a8b5a8327 0x10fc0b38375059a)) (q (w 0x125c249819f034a 0xb3605681ab0c06 0x54c048805f017d 0x54e0d5810b112e) (w 0x2445dd8ba908f1 0x5940b383c30eba 0xb340a9819f0932 0x1e3c23687ef015a))))))) (q (q (q (q (q (q (w 0x18143a78671093a 0x67a1bac1ab10a6 0xf420a9c1ab02a6 0x2ac4648261012a) (w 0x24bc3058153014e 0x6ac1ba8ad502d2 0x12743c7846d0fde 0x214c302874f0ce2)) (q (w 0x1dc422788510882 0x126c423819308a2 0x15640f78d7082a7 0x1d741e681ef8442) (w 0xdd63f780a7015a 0xdd4060808b02f1 0x324067883d05d2 0x1ac16a89e71596))) (q (q (w 0x2084085804100be 0x37845a481570dde 0x21040a987b10cc2 0x12743c7846d109a) (w 0x25043a7867f0ce2 0x110442986050e9a 0x113c4288443088e 0x211c0c984510ee2)) (q (w 0x6f409141538936 0x245c3d8822101f2 0x279c301887d0932 0x17c03582d1107a) (w 0x42c08a8041021a 0x2d240ab883f1042 0xd7c52586891bc2 0x1dc40a987cf09e2)))) (q (q (q (w 0x25040c9844108a2 0x18143a7874d0ce2 0x1e3c236884d1082 0x214c24d8847093a) (w 0xfb421b8bd08247 0x88417282e7079a 0x2abc1b6896b0b76 0x1ec40de88da82a7)) (q (w 0x245c3ae82191236 0x20f20c9c2d5027a 0x208441f8193160e 0x11044288a4b0ee2) (w 0x1a2416e8bc1143a 0x1afc278835f11aa 0x1d344a0874f0ce2 0x1bba0c9c10b0c0a))) (q (q (w 0x37c33081550836 0x111c22188db0f62 0x6442688410882 0x145423e8b9286eb) (w 0x1d344a080df1992 0xf442188ad48837 0xdd420d87b10122 0x213442082d1036a)) (q (w 0x1d3c33880dd08da 0x42c302874d1282 0x1f3c44b807f092e 0x126c42381230326) (w 0x170424e878f10a6 0x79c41f8c2b0ee2 0x64c3e782e9107a 0x1e3c236810b092a))))) (q (q (q (q (w 0x18143a78671093a 0x79e429849b108e 0x6940d080ad1119 0xdb4629883e86eb) (w 0xdd41a58ae5107a 0x210400187b10d7e 0x1dc421e815500ca 0x1d3c33881e71856)) (q (w 0x12743c788530c0a 0x284686441b8246 0x23540c6875d0882 0x106c3e784f106be) (w 0x17c3a689410d02 0xc06680c90f62 0x10f40aa80651082 0x1d3c3388c2b0ee2))) (q (q (w 0x214c24d88470c0a 0x286091849d0f1e 0x20fc278835b031d 0x2840d581bd0f9e) (w 0x1a0442087b10006 0x1dc40aa8065087a 0x18143a786711856 0x214c24d88470246)) (q (w 0x21f2050c49d0f1e 0x33244f380cd9726 0x55403280a101be 0x1e3c4268841087a) (w 0x25043a78671093a 0x211c09186050e9a 0x11d2050c8530936 0x1f4c59a418d82d6)))) (q (q (q (w 0x212c1e085f110aa 0xf64174839d0a82 0x2b2c0238049107a 0x13c45c987cf13ce) (w 0x374236884d1082 0x1d1438e874f0ce2 0x2840a68d1b0196 0x276c4a0849d0f1e)) (q (w 0x211c09186050e9a 0x2cd20c7c8530936 0x12c44f38049170e 0x2134420851110fa) (w 0x38c0c7849b108e 0x2840a680cb01ba 0x276c4a0849d0f1e 0x214c09186050e9a))) (q (q (w 0xf6c0248628831f 0x1bba20dc4511682 0xdd4221834b159e 0x1f3c1ed865f0356) (w 0x4089804901d6 0x32c0a6884d1082 0xb344a440018f62 0x180c41e81150f9e)) (q (w 0xebc42884990bb6 0xf741ec8ac70882 0x106c3b880010c52 0x53468d818f0f62) (w 0x276c4a081e70142 0x1d143a68671123a 0x210409186050e9e 0x12743c7846d0fde)))))) (q (q (q (q (q (w 0x6429849b108e 0x214c06e892b1669 0x28600087b109b2 0x1241ec85f30749) (w 0x1b3c4f3806502aa 0x28406f80e3019a 0x1d3433889db1282 0x213442086050e9e)) (q (w 0x126c423849d0f1e 0x28600083f710a6 0x214c24e8db70f1d 0x21045c9847b01d7) (w 0x211c24e878f109a 0x48e00083f70936 0x3320c7c74710a5 0x1d34086894108f6))) (q (q (w 0x21043e786051692 0x41fb8853109a 0x1e3c24d884701d6 0x21f20f3c0a1093a) (w 0x2104091847b031e 0x126c42380eb109a 0x48e050849d0f1e 0x2134420818f0199)) (q (w 0x126c423800107ee 0xebc109884a859b 0x106e5c8864086eb 0x1d740f7885105ba) (w 0x54c41f8375078e 0x1b3438e883d05d2 0x1d3c3a2810b021e 0xb3434686051692)))) (q (q (q (w 0x1940f381230192 0x21046f0882101d6 0x1e3c23687ef109a 0x214c24d8847093a) (w 0x48e050800107ee 0x12743c7801f1571 0x1d1c1af401f90a6 0x211c24e878f0f9e)) (q (w 0x21920a9c8530936 0x59c42882cb058e 0x285405e819f08c6 0x15402881530356) (w 0x1fbc24a801f079a 0xf8c24d8847093a 0x409187b1012e 0x1ec405089528003))) (q (q (w 0x252a00fc0010246 0x64c5a48499022a 0x12743c7846d0f9e 0x284429849b108e) (w 0x2d02000c01f0002 0x1d3425889db069e 0x3ac06e8605091e 0x43b8807108a2)) (q (w 0x126c423849d0f1e 0x246c384400190a6 0xd2c1b58acf0be2 0x162200fc84d1082) (w 0x287408989090cc2 0x27944b9882100ea 0x7c3a786710fde 0x21044268a4b107e))))) (q (q (q (q (w 0x23543448ca30886 0x21bc3028745123a 0x63c3c788a511ba 0x214c00084e10922) (w 0x28624e849b108e 0x1fbc04b8ba90669 0x148c42a40eb836a 0x48e0da87ef097a)) (q (w 0x3ae09180eb0f61 0x20f40758c55107d 0x14ba075c85110a6 0x2ae42ad840f1b8a) (w 0x20842f888550b0e 0x1b34376838516ce 0x214428185010e9e 0x1dc4220844f01d6))) (q (q (w 0x1d1448e8b311782 0x110c629834b0c0a 0x2843e787f507ee 0x42708491031e) (w 0x2134429849b108e 0x26a2091c83f1082 0x6ac04b81539752 0x198425987b110aa)) (q (w 0xa446da41938fde 0x161c4f285d50c3e 0xb5c00f886f0c5a 0x12c407581930246) (w 0x24745e087710fde 0x12440c786050e8a 0x1fd41fb885309c2 0x110400080a10f9e)))) (q (q (q (w 0x211c22788510886 0x126c42385110936 0x7e000818f09c2 0x1452050c2bf0669) (w 0x4270818f003e 0x2cd2000c49b108e 0x110c277401f8756 0x48e14a85b081d7)) (q (w 0x63e18a826b0511 0x3943dc4193848e 0x24c20b419f8f32 0x44c4f340938752) (w 0xa5418741e7821a 0x7be30082270de2 0x35e18a80d71525 0x180406b83190bdd))) (q (q (w 0x14c206bc2df0a4a 0x984135c1f904ea 0x35c0098525044e 0x9ac5458260844f) (w 0x4c06b82270a96 0x35e16f85250c02 0x74c30486f7102d 0x9ae2f888b4844f)) (q (w 0x42113c227103d 0x17bc237840f0fba 0xf2c02c830f063a 0x2fa413082df0a8e) (w 0x180437d852516d2 0x7ec0e742898b52 0x285c1ca41cf8456 0x16040e742918a66)))))))) (q (q (q (q (q (w 0xa242a7822b0522 0x180437d852501ae 0x8ac1488b3f0a5e 0x35c29282890a9e) (w 0xa420e7c6010df6 0x1524115839703f6 0x1bec06b85250a96 0x16dc38c42898c02)) (q (w 0xb3614881fb058f 0x20a402c81ef12dd 0xb7c29282cd0456 0xa2430086fb01ae) (w 0x18120e7c289039e 0x1d445081ef8f92 0x127453d87510406 0x7d40fd86f5072e))) (q (q (w 0x35c14882cd03b6 0x2d3a144c525039e 0x92437a429180ea 0x12743c5881b0522) (w 0x152c2e183af073a 0x205c39486510a66 0x240e981d50c12 0x14940e780d70512)) (q (w 0xf1c36040d78c02 0x73c06b81d38c02 0x182440b40d78a4a 0xa262f888e8839f) (w 0xf9c18e858b0c19 0xc762f88882859b 0xd7e06b85450f79 0xdd603a8a1915a5)))) (q (q (q (w 0xb7c6308d5f1a59 0x1e6414888b28863 0x4e41cb443d9056 0x7e41b8830f00b2) (w 0xa2209cc2df03f6 0x35c2aa88e70096 0x119e1b58c8a8513 0x22c223ac2df110a)) (q (w 0xa2606b85550512 0x1e9c41c877d0fc9 0xdf41568ab688f3 0x1d3c3a286cd123a) (w 0xd2c1b984790c0a 0xebc2ab82df060e 0x73c2a286010862 0x11e614480d70aaa))) (q (q (w 0x1d41be8c4507b1 0xdf655887a71072 0xdf41568c531071 0x7e413a8535073a) (w 0xd7c1a5831504c2 0xebc2ab852508f2 0x73c2a286010862 0xc5614480d70aaa)) (q (w 0xd7e02585f11075 0xa419086d50c81 0x1a644ed8d05160a 0x18143a7874d0d9a) (w 0x22b4459843d055a 0x149c18a882b0f32 0x180421883af0aae 0x35c2aa81cf0a8a))))) (q (q (q (q (w 0x97418e42898512 0x11d414483159102 0x35c2aa81cf0a8a 0x129c208800a8513) (w 0x5ca18ec01f0aca 0x11fc29a84d90272 0x172c25683a7059a 0x4f4602866318ce)) (q (w 0x2e8c2f7831d072e 0xa241e383c108da 0xb7c29286010a8a 0x4e606b8555039e) (w 0xe9c23f84d70c19 0x5ca144c4ad08da 0x140c0b7860d0682 0x12b414480150872))) (q (q (w 0x4f460286630932 0xb7c23685ef0272 0x1c62144c6010a4a 0x104462141c18382) (w 0x7c2b28615059b 0x319c21c8122863b 0x51411584990aa6 0x41c18e41238c02)) (q (w 0x70407a8288863b 0x11b42f78123063a 0x155416f85250c02 0x5ba091c13901ae) (w 0xc8c645816f9516 0x73c16f8601152a 0x70609c80d70aaa 0x2a5418c816f04c1)))) (q (q (w 0x35c2aa81cf05be 0x180451980f50272 0x180409f416f8a4a 0xa263538880827f) (w 0x20e447382ad172d 0xa5464583150372 0x15540e785570696 0x180411585530b2e)) (q (w 0x35c09181390a4a 0x180411582df060e 0xb1c0838c5e8247 0x5bc06b85550246) (w 0x1af 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429880372),(1,19949194611137382822494212),(3,139103321989303),(5,119860593524869),(6,810733705035423879),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1950074583315062789),(15,1031445275376517253),(16,12102523333613684621382),(18,4169401036213244305413),(21,62871669684264296399380622),(24,8560320698771720708229),(27,108313439338637),(33,1612442605138944007),(35,153934245339143),(37,16979533911),(43,139103523110999),(45,74356280566225577106915463),(49,3800452665380647936007),(51,1157564208629350464),(52,1261037035473543173),(55,9335092931777203462169),(67,415996215878051665405847584900),(71,5760867886269345381003490242985988),(73,8707854109071897665669),(78,130302598054029),(80,869292045734486161),(81,67962582286406772106685809587392741382),(82,9961593115210722435078),(87,4169401061505099030553),(89,6235715655576512020613),(102,119696643127111071736283165),(104,6641530511650326749316),(106,15302574166),(107,127008962437301),(108,77380144848943670346965168),(109,945875654325134669166414045189),(117,193520556695583),(118,589329584920166268654061821960),(120,968373436358566035),(123,14647106643980540108804),(124,126457663250599),(146,1819512527936544812),(147,716156463525953656),(149,689133764974657566),(154,968374537145335958),(159,8523251546600273862791),(163,8523210997707060027455),(164,7896021713497137275014),(169,5132046379692928256255117023649932),(173,1008912431551160473),(184,1035947775090065607),(193,1139532766213562525),(196,5111711971772587458231506138464396),(198,8080642276071874658451),(199,12819243170),(200,154485074944022),(201,7047417435764546617480),(202,2150158270771006118245676999884844),(203,262462633281657466569179332624),(204,508942495712092182),(205,472945991415212087347591782481),(207,7895909108658213396501),(221,725163654659670032),(223,202326246514785),(224,8523427192483635175572),(230,421967749017621098016838501415330152333316),(231,1966243),(232,544983387358830600),(233,8560329705974398378119),(235,1335320),(236,1139543212245418147),(239,10920927390935567114248),(243,14647012049144898576388),(244,66527366488151),(245,10773348927599370608644),(247,544958097450631176),(254,810742502202318980),(255,1026915284316102788),(256,544983388030165017),(260,188022998622230),(265,108209708004933900502892550),(266,10847144907794660253702),(267,277330607474187983474303238160),(275,127008962273404),(278,819750800968704134),(279,1035923583082487942),(280,1035927981531652230),(283,8412530502476195242009),(284,1585329197751713884),(290,125354124558468),(297,63475837468670134038831197),(299,544992184123187241),(301,5839003679),(302,1139528366354800704),(303,125354929758238),(304,102266259734690),(308,40047537162667575893057693577821429896),(309,138552827387990),(312,60479448473670),(315,479170744036687511012086748975743252226077),(317,10920981420936351916049),(319,168797668231353639991157475904853425307652),(321,6247616059698279057990599152410644),(324,864777997927505945),(325,1720437186572705854),(326,77380587377129060528570528),(328,544974042382540825),(334,175926222905385),(345,74357793388417197140459718),(346,436900846270685239),(354,869296994543542434),(355,131951194325124),(357,869296994543485073),(358,138554573168861),(364,188026622582871),(365,279808000370424893023302664236),(366,66528037576798),(372,8191322758108935544991),(384,47833118138393),(385,210014103674967),(386,104465886920854),(390,3579091732647842619414),(397,139092516306972),(399,1108009767241474203),(400,1459221260285812740),(402,9445602249538486378641),(406,14362542177),(410,106114550349981),(418,7932987261437885997188),(420,138550546129052),(422,70126220825223339737153670),(423,120960708673605),(425,10330568524685056909337),(426,3579091739246523244575),(431,92367097618472),(435,869299743725289634),(436,869299742987010207),(440,860288145685758111),(442,508942494772437014),(443,9076662876011016405140),(445,4169428079253096103967),(455,80273342496835),(456,1026900988382969977),(457,1261030437598470149),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(465,55010552402892222672085000),(466,1459221259950268420),(470,819747495520755752),(475,125906229543045),(478,7181353014),(479,99143944944950097314693188),(484,72846599139315178533879943),(485,117661570228358),(486,126457663250566),(487,609131486839388890210349948953),(488,8080394567646874599564),(489,34156213174254879589802025),(496,15053020595190753755202),(498,923326993851793540),(500,74357719601440902302318798),(501,932334193106534532),(503,76169447826614099730939934),(504,986377388634980484),(505,125354527105048),(506,65894242622850078675615876),(509,180326148710470),(512,13577312605486631723077),(514,1044961022799651021),(515,1477224662806372377),(519,125908712800453),(525,792315781208194134231807967297),(527,196819494248527),(529,732948758531360015135107252228),(530,51682885181447),(531,1612482187558133839),(532,4058747618660606066710),(535,1261055727171215367),(555,1085494519158989007),(557,77379554490089513927573649),(563,869299743725363362),(565,4362526742),(573,1787965337627672585),(577,5192893613643958084435200611426424),(578,1819630178432196649),(582,3468379737509561810964),(583,66526963794000),(599,66528037576735),(611,68009752068149049088393352),(614,1139532215585316984),(618,77380144799411770892746909),(622,76473450434700800018342033),(623,1135030266232430748),(636,1139516821415936159),(637,8412706209390170570900),(638,657599221734514775),(644,5192853998051469872759626200776862),(649,12987016787982040137745),(654,792315781208054506146792259588),(655,14094960851357212065870),(671,1612345295138857007),(678,1071984270166769830),(680,1031423831812808851),(690,1062975421308903557),(693,15089828501747556081668),(694,14648192030184112226374),(695,77380144799395826363547807),(696,933481146750405785069199499272),(698,125909249589421),(702,8032745361071041046989189721571369),(703,307042076882518952194490089516),(712,12102055019730140971016),(713,544988887064698905),(714,1135039063399170220),(718,62129319977047),(723,6490650879657268016648745269076023),(729,131407076245678),(739,1044961019779252357),(740,1026900988382969909),(743,77380144848956864553672879),(755,121509860581509),(766,1819522427232485428),(777,7464738912278952045527543039991825),(795,436900845599203336),(796,1751936540138848260),(797,463918594066292758),(798,1769950938648330244),(799,154488296628246),(800,1819630178902294593),(801,3800421121490753363990),(802,1823994134176776196),(803,66528037314601),(804,1842008532686258180),(805,7748447747163028619411),(806,436896996973273113),(807,3800421130838347137049),(809,3547445),(810,463900999866826759),(811,3318029),(812,3318031),(813,170980568129567),(814,3547409),(816,193520556793885),(818,3514653),(821,3449113),(823,3514649),(824,3547417),(825,3318043),(826,3350811),(828,3416349),(830,262470492037476332793191841836),(831,3547421),(832,3547423),(834,46525129951315658936051423037645537286),(836,193520556802079),(837,89168609670513698986409990),(841,3449129),(842,3481897),(844,3547433),(845,14352044320389790793794),(846,14499618272979467206722),(847,1783483730447679532),(848,1819512527466643500),(849,1842030525603495980),(850,117659824758836),(851,711634717661208601),(854,238710573137821704),(855,3449141),(858,12148039833),(859,2548009),(860,5111763974927156791759565879345288),(861,3023159),(863,3547447),(870,3547457),(871,3252549),(873,3252551),(874,3318085),(876,14462706768234515324934),(877,307041169708493860410606764060),(878,3318087),(881,3023177),(882,3481929),(883,1616854393330737160),(885,3318109),(886,14942340130748496445506),(887,14610298737421724516418),(889,80273342496875),(890,756685010740740136),(891,1139543212379906212),(892,2271892347914856037619194541916176),(894,227055460081734),(895,3449175),(897,7748727293939270622022410609287230),(901,864771401797632064),(902,1134987379439861884),(907,549710363957796167558068674705),(910,3383655),(911,197369921331294),(912,3481959),(915,307042076661112988414421516332),(918,1697904892637011999),(919,963850593599782998),(920,1612468993418453060),(924,3481969),(925,126457864577158),(928,819735405523927094),(929,1035908187637710950),(932,124828343131201107447701574),(936,684627416702812184),(937,1008886589873487968),(938,3416445),(939,360326454774513672),(941,1724940787072729168),(943,193520556761167),(944,4169459609948045951024),(948,262472608284849956900842233900),(949,53199193144132843315757192),(950,116010624778388),(954,210014103363639),(955,1031424932129874068),(957,175929444278289),(959,6752301057431852613767),(964,1002763471934474052089535889474),(970,548888),(971,8523265057398753345686),(974,1139543212245655721),(977,9076667379610442629270),(981,1771072098453726347272),(982,193522435891277),(987,8412530547011919970441),(992,1333088032240345093),(993,6678405983749633261592),(1002,711649014467035166),(1005,124825649622825273462874167),(1007,4169459609948045951017),(1008,1387137825308483604),(1009,122414069709916001290829830),(1012,193520556802065),(1014,138554573168781),(1016,436899745752227857),(1017,436896997912920086),(1020,119860593524856),(1021,10920936392636995239961),(1022,824242854582845560),(1023,123709756571796),(1025,1040432131183337631),(1026,1711436585461579821),(1027,138003474841748),(1028,8449613206687204286623),(1029,9445602264932722876561),(1030,262472608284849956900372332588),(1031,125356540371009),(1032,176477925023799),(1033,1860034479222349855),(1034,4888652519338559649412119413268620),(1036,21475368991),(1038,210013029621815),(1050,9335083949869669654692),(1057,188022595969046),(1058,436899743067701265),(1060,680087528761663496),(1063,59847953106111429574983815),(1068,1491011),(1069,463918594536169494),(1075,4169428079253095915537),(1080,3800466176181140906009),(1086,119696643127111072944242717),(1092,945875653992917618961164722184),(1093,623994626029937016361509421204),(1095,99516809379987),(1096,13577312604387119833129),(1097,8892371100950639263949),(1098,3579082725447514112020),(1100,99517749076101),(1101,990907379897245849),(1102,824258248953725061),(1104,80273342496888),(1106,8120942654),(1111,1477236207812550661),(1115,11990775497364351410180),(1118,67102504256082619969822873),(1122,12101951378110745485337),(1123,175926222889001),(1125,5132046386042113369233623514087583),(1128,62871669760833736603304081),(1129,76167972019532010070442038),(1130,193520556703775),(1136,1085497268072390852),(1138,7139670653093635900641845482405892),(1142,188023401332823),(1143,3579091739243838603272),(1144,1107989974220185750),(1145,210013230915615),(1146,3468379737509561810952),(1147,3579060201952221798408),(1148,3383639),(1149,180875971715094),(1150,74355948493304299130699863),(1151,3800452665381587591190),(1152,3383607),(1153,2287643984011888607240),(1154,292768062317428744),(1155,170427993677865),(1157,105015844151461),(1158,1071984270166614182),(1159,1261055728110739476),(1160,210014305050686),(1161,9076622342513583448217),(1162,118209782268051),(1164,360326454774497288),(1166,3383679),(1167,53332153073686),(1168,5838921759),(1169,1139537711398584407),(1170,725145517147291678),(1171,53332488413215),(1172,1153060609405583580),(1174,2271904730338006202848682145497134),(1176,3137889),(1177,508963389252026448),(1178,1657386792661942317),(1179,6308765758),(1180,226505905651792),(1181,58337718276893112024162344),(1182,9335137996365948010692),(1183,436900847076171846),(1184,3514721),(1185,2892097),(1186,508960090515578921),(1187,3579091732649453535280),(1190,53331683164191),(1191,227056735281246),(1192,210013029670967),(1194,56629211357225),(1195,35737819283494),(1196,57429843203460139597349006),(1197,1585320401323090000),(1198,175926222970928),(1199,4169428067157797052441),(1200,121504155836496),(1202,84122639728692),(1203,968374537145360519),(1204,13208949713052497395752),(1208,3416373),(1209,855784546259771542),(1210,51681409089584),(1212,2629753),(1213,77380587593335931865440464),(1214,138553766936697),(1216,508963387104280624),(1217,227055460081686),(1218,194070111248406),(1219,21475369015),(1222,27649384510),(1223,2629929),(1224,12101528030948404568089),(1225,554661822473859659052858130574),(1226,9076816018191838306482),(1227,188022998622278),(1230,62129319952471),(1231,175926222913567),(1232,3449161),(1233,66498852615657145986392072),(1234,436899746759098376),(1235,436900846270726152),(1236,139099899183261),(1238,436899746759081992),(1239,226506979418206),(1240,139100369043618),(1242,100617461989524),(1244,1139531116677685405),(1245,508963389251788848),(1246,99517480583325),(1247,23690199102),(1248,53331683188767),(1249,72846082535909922618753184),(1250,262470492037476332793527459884),(1251,1261055727171264537),(1252,3514711),(1255,77379554359460933129224351),(1256,16913301625),(1257,196820165517399),(1258,23689961534),(1259,436900847075991614),(1260,193521630584924),(1261,3514697),(1263,4169401060401426366472),(1266,139101174349986),(1267,1787965337157812228),(1268,4503148070054836992469201363058833),(1269,117658348167263),(1271,9297875169613139968124),(1272,4169401048307872243732),(1273,12101573072442370629657),(1274,1477242806694625348),(1277,77378373754332164943773841),(1278,4169459609949992255536),(1280,180871340654600),(1282,92368640614409),(1284,3579082725447514095624),(1285,9335097462319832473764),(1286,1261038134985170951),(1287,210012559908895),(1288,563003285842878534),(1291,1044961022799282309),(1292,176473294159880),(1294,153934379556886),(1296,226505905635415),(1298,10920927384338228887577),(1299,62870636653085369849487502),(1300,72845455256526777146785932),(1301,67102504256071074493677710),(1302,6510092319),(1304,963862685744357416),(1306,6567757048903082606739),(1307,100615985537171),(1308,508945242477723665),(1309,8855139752659871146012),(1311,594278926303732231058777817224),(1313,175926222856209),(1314,216195324652494868),(1315,1333091880732508185),(1317,8120705055),(1318,761192459464155256),(1319,1477242804882251784),(1320,72845455265533977341075592),(1321,9445602259984048185489),(1323,968374535333118072),(1324,1135013221117575292),(1326,9335137974922383736992),(1327,1139542654636687388),(1328,62128246087728),(1329,196820165517382),(1330,1657386792527913008),(1331,61151141169389175156961632586230472721),(1332,71937838568131166416920721),(1334,544983388365709337),(1335,196825936879654),(1336,80273342496821),(1339,8892168410377017901201),(1340,124806717800596),(1341,8892371100950437871782),(1342,1463706163987136516),(1343,277332120402588641210264829996),(1344,1130533264211607716),(1345,1612349146651090982),(1346,67102393539577835217404049),(1347,1135012670959091868),(1348,1031423832416747653),(1350,1107986125795221654),(1352,1040435979809603759),(1354,99517749108884),(1358,8191178623676855869590),(1359,9445602261084432236694),(1360,196819494297638),(1361,1333140808999944228),(1364,609121814252470065181958070422),(1369,9297978755151536250903),(1370,633901773380099974109601497269),(1374,14942159953224739758086),(1376,79172890468361),(1377,89467521238471766490513416),(1378,7047444454062500708488),(1379,1477242806694608904),(1381,14647012062339038109700),(1382,1612350795918270505),(1383,210013231210558),(1384,227072774250575),(1385,175929444278313),(1388,869296994543140880),(1389,212945636025492529259076435972),(1390,35738289102870),(1393,9335137996365679403184),(1394,1396149973036507155),(1395,968380035039142047),(1397,100617462030469),(1400,15301845112),(1401,1612345296145539113),(1403,125358687854678),(1404,1004420928095117432),(1405,10920936384940078211079),(1408,11807303351597028188180),(1409,18858123326),(1410,1477224662940590105),(1412,170427993546777),(1413,16913301624),(1414,968361341193584760),(1415,25635987503),(1417,63472786966907651102848931733105393708),(1419,2433145),(1421,9298127387684947132540),(1423,14906410421716555005996),(1424,106115019800604),(1425,1860039978256883737),(1427,3726481016211514793992),(1428,9482765956958927716392),(1429,168797668150216573936684183442075429158916),(1433,66522131382280),(1434,120960709066900),(1435,1720568578212347983),(1436,227056064143447),(1437,21475369019),(1438,19949194611138482535448580),(1439,108312969494662),(1440,1477234008655077393),(1442,968378385771700374),(1443,9297974246605583335548),(1444,66522131382292),(1445,14508622630532926236950536),(1446,1771072098453726330888),(1448,106115020210300),(1449,120960708026389),(1450,990910128676315293),(1451,8120705072),(1452,74356870862035935812698271),(1453,72845418376549429549342860),(1454,8892371093253319286929),(1456,170437120548886),(1457,194065480204296),(1458,360325355262885896),(1459,14905446628855839596585),(1462,29058670651),(1463,2398355979150169522184),(1464,16912416869),(1465,29058670654),(1466,1333157301674344456),(1467,29058670640),(1469,139103053660280),(1470,77380144848951916751347888),(1473,176481749901320),(1474,2398355975300804935697),(1476,180333933281288),(1477,1747451636101980164),(1478,633901773564598933446817489058),(1480,14942340134597927993410),(1481,14610298741271156064322),(1485,1585335794821480477),(1487,3579091732646768836616),(1489,896315842521899142),(1491,138555311235258),(1493,53198639737299335484866695),(1495,153933305790471),(1499,421967749342159459622661945971799740268548),(1500,13577312601638340927529),(1501,7674638256168252850309),(1503,1585329197751574557),(1504,193520556818449),(1505,100616454529047),(1506,9335178533710866424028),(1507,9445872513900143747292),(1510,77380144830940816776732848),(1511,3800466180030908203016),(1513,436900847076171798),(1514,207264452165712),(1515,57430433512784046031290513),(1516,4169459609949858037808),(1518,8892362075606959333524),(1520,8412530547011919970436),(1522,120960977502356),(1524,8892375604550803300525),(1526,1085497268072390820),(1528,1540287703718486038),(1529,12148039828),(1531,227054990180374),(1532,463918595743858696),(1534,9224480049372071608498),(1535,1261037034668236822),(1536,5903647236803349586055),(1538,99516138307731),(1540,463918594066292761),(1541,1860043276791570457),(1542,68009715161149554038136982),(1548,1031445275040972933),(1549,4990047236500344320192460119933062),(1551,391851652166107156),(1553,1441187619047546897),(1554,1540287703248216083),(1555,74357461301979076927676551),(1556,9335137996365948010660),(1557,153933305790481),(1558,1720428389808480311),(1559,8191075032088661450767),(1560,74357129229057803783684231),(1561,3375225),(1565,3210012722241009295368),(1569,138554573168844),(1570,2695489),(1572,210014103412791),(1573,495449291633590334),(1574,188023401357399),(1575,72845344589573134576918664),(1577,8120705086),(1578,8120705079),(1579,29058670647),(1580,6287809447624055307756440889163798),(1581,128108541542441),(1584,1031424932129742981),(1587,7932955736241568268438),(1588,990907379897245829),(1589,99517749035161),(1590,196819964190807),(1591,8120721449),(1592,60480052535383),(1593,3800466176179328770070),(1595,3800466176179530096665),(1596,508960090381402120),(1597,10330568524684251570196),(1598,66526292205590),(1599,1540282755445891091),(1600,3210026233039891406856),(1601,508963389251911711),(1602,981897982156013608),(1604,16913301628),(1605,106115020210338),(1606,391851652568784904),(1607,1477234008789229576),(1608,15302656096),(1609,138553498476640),(1610,61147003104704680988997221355635703874),(1612,108209708004933900502892567),(1613,262472003526792244406432153644),(1614,59243416400319521383055493),(1615,124809335308436),(1616,1261055726500126728),(1617,193520556818509),(1618,8053768216),(1619,1139543209829343394),(1620,1134986279256858705),(1621,25703227454),(1622,1657386792662081584),(1624,76473450290564167573381265),(1625,14906410421716555063337),(1626,596749970605233053198149886094),(1627,1153060608667254963),(1631,105565197295772),(1633,9076870067985173766183),(1636,193520556679197),(1638,596749970605233053198351302801),(1639,9076870068535266394247),(1643,1008912431550791776),(1645,292760366809817108),(1646,309519165997544756919495245870),(1647,9335065917327406284959),(1648,3468379737509964488712),(1649,10920936392637465042952),(1650,1477237308465479748),(1651,6494042136800291659911),(1652,72846488539946319787450513),(1654,126457663250575),(1655,8191210140627843072027),(1657,1040432131384664214),(1659,14647012062339038109705),(1662,227056064118871),(1668,2150098843603716468584700197396484),(1671,1112516666678870180),(1672,210019539492955),(1673,210013633912911),(1675,188023401308247),(1677,1585447395251560456),(1680,100616253898804),(1681,824246153117728888),(1682,74357793388417197140197542),(1684,9076622342513583374484),(1685,60480052510807),(1688,74357830281905344559308966),(1689,1013429776952729720),(1690,1013432525396369528),(1693,53332488675350),(1695,752181411314696312),(1696,62128246087688),(1697,9335178533710396661980),(1698,9335137994716478775460),(1705,9297983259302731743356),(1706,1585329197751697425),(1708,508942493698654225),(1709,8523220018653901873302),(1710,9445602257236141539471),(1715,86869472436311),(1720,4888635188480499354405059534512278),(1721,4169428079253095849992),(1722,1261055726500126740),(1724,117661570228367),(1725,1477234008655208465),(1726,1914091971422199856),(1728,6862963503626974257287),(1730,1008872294812803159),(1731,8560329707621518287023),(1735,9445818463007429484711),(1738,549700692145365843807275499662),(1740,1771072098453726330897),(1742,3579091732647842619412),(1744,4169401061502011777044),(1749,13577312597240294400048),(1751,5645361291824506896504),(1752,9335137994716478873769),(1753,153933305774097),(1755,66522131365896),(1756,19647332181198187853430801),(1757,633893310308972276954982228088),(1758,15089945617330784911409),(1763,75566055071195379099197599),(1766,15301804085),(1768,423386195406520339),(1770,1139532215585407016),(1773,15033630807),(1774,10201342039),(1776,66523205148692),(1780,5131999333438996614925688331485329),(1782,68009715161141307633746065),(1786,512564606734553706001419346056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d2091ca19133d 0x103c297413983f2 0x6e62fc88ea82df 0x1f0a0fcc2e51215) (w 0x3940ab422b81ea 0xf8c1f3850485cb 0xe4c21789e6862b 0x4b60968c008633)) (q (w 0xa1631382850c45 0xc7626284cf0ff1 0x73a0d1c1670345 0xdac4b941cf83b2) (w 0x8ae080822a83b3 0x202a1bec1b71bd9 0x41c2e3442f86d6 0x10e63018b588863))) (q (q (w 0x15fa0eac1d50519 0x15a453f428d8ace 0x11d65f98d28887b 0x2e3223cc1ab13d1) (w 0x18c42b7447d8c5a 0x124e1d887f28923 0x36e224ac2ab1b31 0x46432a44978556)) (q (w 0x12b61198612894f 0x2a1a262c00b058d 0xd9c18344ef84aa 0xa3614685b88a47) (w 0x20ea297c47b0d3d 0xc841ec45458096 0x139c36d432187b6 0xd5c42d454789c6)))) (q (q (q (w 0x291c35b82fe8a93 0x153e53e832085ff 0xaca091c1170245 0xb1412442b38796) (w 0x21522aec1f50646 0x159e2fa89d103ea 0x42c09882091169 0x290c3c181b102be)) (q (w 0x23e43a786cd1076 0x1e0a07ec0fd0e8a 0x20ec07e807d1486 0x2b4207ec74f0d9a) (w 0x4c633386710e36 0x234a104c2ab16dd 0x1b342d3456f8252 0x139c271874f0976))) (q (q (w 0x113c16e8605091e 0x21b43bb89d08aff 0x230c0ad88830afe 0x23ac45188e3093e) (w 0x222c4e8457f91d2 0x15fe3e388eb0afe 0x2a5418b84ef04c1 0x162623882e30c96)) (q (w 0x15fe2bf849f02b5 0x226c1ce88fb1af5 0xb7c559848f0962 0x169e3f384eb0bda) (w 0x8a42a680550531 0x23a41e480558aaa 0xe1c5e788d905ba 0x169c5f08b510712))))) (q (q (q (q (w 0x32a40ae84810e1a 0x20ec0e1878300e6 0x230c0d987e709d6 0x27429a4229893e) (w 0xeac0fd8525007a 0xf60e1815d12fa 0x14b416e85d911d1 0x12a42348be50a56)) (q (w 0xe2c1c483ed07ce 0xbcc5f0831702e6 0x8a423882e30c96 0x13ac5e788d9007a) (w 0x1e0c65487e700e6 0x230c41d81c30366 0x181201ec57f093e 0xb7c3db409d97aa))) (q (q (w 0x13a404e415d8382 0x104c061409d9952 0xe74220889b196a 0x33f437083d907b6) (w 0x236418283b5051e 0x57423384e90c66 0x17c40f886d085e 0x1c345a882bf08e2)) (q (w 0x57c04e807700fa 0x15fc24f88c3007a 0x2ac18a81a482bb 0x24843f388d106d2) (w 0x2d44240881f0882 0xe74258889a82e7 0x276c4a083dd0a1e 0x2a120e0c6050e9a)))) (q (q (q (w 0x138427587e706d2 0x2d440ae81730382 0x1c3423882e3152a 0x17c04e807d00ee) (w 0x127c461803d02be 0x123a01ec8eb103e 0x1714319409d9952 0x1afc17e82030aa6)) (q (w 0x27452986050e9e 0x12c426f83cb069a 0x144618481103e 0x18ec46c85eb0bc2) (w 0x27616f886d1076 0x27423f83ab12f9 0x42c24085ed0292 0xedc4e8409d800a))) (q (q (w 0xf42bf809d0293 0x15bc436409d893e 0x2744f787e71242 0x290a01ec8eb007a) (w 0x1dc3a787830d9a 0x162441d870d0c0a 0x276441881f0afe 0x14542478d1b0a8d)) (q (w 0x276c45188e31952 0x576302874d1282 0x192c0b28a4b0fcd 0x57403b870d08e2) (w 0x2740bb888300be 0x2762c988c280ef 0x230a0aec72d0c09 0x12ec3c44173893e)))))) (q (q (q (q (q (w 0x25042478515094a 0x57a0e0c6050e9a 0x6a44f7822980ee 0x57430287e701fa) (w 0xde424e88b50202 0x8a21a6c8eb02e6 0x23ac0b981010166 0x2ce0d4849d116a)) (q (w 0x57c0e081b11951 0x27bc36680771966 0x18143f3874f01fa 0x1f1c2bf883b02ba) (w 0x22d408088a311c6 0x23ac0b98379093a 0x1f9c16c80b280ef 0x22d40b988f91026))) (q (q (w 0x1dc1a68379093a 0xf203bc8eb1866 0x40403b88830662 0x1f9a03bc49d116a) (w 0x22d440f891304b6 0x220c03b886d093a 0x18040f488d88167 0x21b424e88b50166)) (q (w 0x1de475817300ee 0xf403b40b38662 0x40424e88b50166 0x1de0d8812c807b) (w 0x1dfa059c2df0269 0x3f60ec870d009a 0x23ba09ac4db16a9 0x13a4142415d80ea)))) (q (q (q (w 0x6a61678a7682e7 0x70622183b1134d 0x145a0ecc0951451 0x110c28a4229897a) (w 0x7ae0f58afa84b7 0x642980010d49 0x2242142c1170915 0x13c11842d98af6)) (q (w 0x16f413381968463 0x10dc67641978b72 0x314205809e869b 0xafe12a82bf158a) (w 0x20621c3c62b12f5 0xe2e3a783898d9a 0x21e4cc8b0001 0x3d407e43ed8666))) (q (q (w 0xb143bb8aeb16a2 0x21b207ec81f0646 0x27442b380fd14da 0x23641da803d0f52) (w 0x155c2ae40fd8096 0xb16025881f01fa 0x2742209c21d14b1 0x3f40258413058a)) (q (w 0x1f9c6a983ee81fb 0x27441db8c7d10da 0x21b416f83050216 0x1ea403a883a858b) (w 0x80c0f743ef807a 0x7be41d81db07de 0xbca1f7c0f5168d 0xb7c11283ef03de))))) (q (q (q (q (w 0x21b452c836b058a 0xb162cc89fc83df 0x230a0f7c1ef11d5 0x10be11b84138936) (w 0xf43d48b1b076e 0x2d12234c8b505be 0x7bc45a846908ce 0x7be41d881f10da)) (q (w 0x11a601e8de10f51 0xb32245c36f1915 0x10c42b2801f0aaa 0x82c45a88d9085e) (w 0x1ea417d82f9023a 0x43c5db42cd807a 0x338c17e826506ba 0x236403a820b0ff6))) (q (q (w 0x104413c8c430aaa 0x10c42b28c6916a2 0x1a6416689d10756 0x64302874f0d7e) (w 0x17ac2f682e30e1a 0xf43d488a311c6 0x5260a4801987de 0x2ff2166cb170ff5)) (q (w 0x10be19185ff174e 0x236421781d11169 0x2f842388075059a 0xf43d481490e1a) (w 0x7bc00c82f303b6 0x103a0a4c3ef1076 0x1f9c0b585ff1836 0x47408a8c05116a)))) (q (q (q (w 0xb3446c8b330216 0x11c423f852b0a52 0x1ea417a83b70e1a 0x6417981db007a) (w 0x5241f7883b03de 0xf43d4807513a2 0x346c06640199076 0x18143a689db1282)) (q (w 0x11a40718acb0293 0x230c03a88a311c6 0x746590803d0f52 0x37c07189e70291) (w 0x1d40e88b211692 0x228c471849b1186 0x7bc01e87a91076 0x1ea20e8c019007e))) (q (q (w 0x15f204ec03d013a 0x37c07184f313ce 0xbec63d848706ba 0x1afc33888f90e72) (w 0x35043a787450e96 0x1f9c24888e90c0a 0x47440f88a311c6 0xb3601e87a900ea)) (q (w 0x1d416681911941 0x6401f883b013a 0x7bc0e888b5023a 0x66590803d0f52) (w 0x276292855517d1 0x38c3388acb1439 0x5243028de10e9e 0x2843b5414980ea))))))) (q (q (q (q (q (q (w 0x2f5c19a40a1866a 0x27620c2c1ab030a 0xdbc19a419193aa 0x7be32e86e883a3) (w 0xb1a166c2df18d5 0x2c2219ac10301e6 0x2404584442f8cb6 0x17d400044698cce)) (q (w 0x12a628182e8894b 0x137e0d0843b0339 0x143e0a2813d058d 0x14a6027804d0609) (w 0x1762198c3310001 0x18b42aa8581194e 0x151e57384a48a57 0x157611280a90531))) (q (q (w 0x6645a80fd0031 0x22aa07ec03d0f51 0x12c45345678096 0x15ee02588a88adf) (w 0x1ba22becc7f0631 0x16266bd857f96ee 0x21b5c36b1521 0x12f40c84237846e)) (q (w 0x113c27482b48b27 0x169e31e86d8856b 0x6922d4c91d1891 0xbbc5fe45b1836a) (w 0xfd22dbc60708de 0x2c8c51043f58016 0x2fc136809e8b77 0x44262426d818a)))) (q (q (q (w 0x167c62544c5802a 0x170e5c986ef0b83 0x210ac1190429 0x11ec5c945c5867e) (w 0x41608280008b8f 0x2f4a1fac01107e9 0x2352271c4e3096a 0x172e2788363137e)) (q (w 0x2e2a234c46902a1 0x37464f45db8d36 0x182607a888e8bdf 0x1c2a306c5791389) (w 0x2eea309c13b0282 0x281464746158352 0x14046e346298ede 0x117423e463b88e6))) (q (q (w 0x19462f888388c7b 0x20aa129c2530001 0x4ec37a465586be 0x197e653838c8cb7) (w 0x38c5958acb175d 0x36dc67b8b488cc7 0x151c41146638cc6 0x123c5c984bd0cc6)) (q (w 0x113c4198827177e 0x1d3c33884af0f9a 0x20e4302874d1282 0x151e51884e509da) (w 0x150219fc33f0949 0xdfc1a583050406 0x1c743a786cd104a 0x129641886050e8a))))) (q (q (q (q (w 0x18a425281b51455 0xba41d783c1086e 0x18143a689db0286 0x222252c46d0a06) (w 0x157a331c0c51776 0x18b42ea85d70b02 0x1f342788b9b1076 0x10d42158663036a)) (q (w 0xb5c1a6814b0786 0x10bc18288228787 0x140423181708abf 0x1f340da81a5018a) (w 0xf3402880590abe 0x18a416b83c301f2 0x276c1d787af069a 0x157e302874d1282))) (q (q (w 0x20ac5188b9b0a89 0x175e302874d1282 0x2b94062847b1711 0x24ec3e68823036a) (w 0x14445284f11726 0x157c1e1834b079a 0x209c3d785d71992 0x25043a786bf1066)) (q (w 0x276c31482d7069a 0x20e41d786050e9a 0x2f4028873a8787 0x2f61a68095144e) (w 0x157e1a6873b0cc5 0x1f341b481690339 0x1104231817111aa 0x157c0288059018a)))) (q (q (q (w 0xb5c1e181bd017a 0x52c3f5834d0c52 0x1d344a089db075e 0x20c44b488390c0a) (w 0x18143a2871d075e 0xce43d741719072 0x157e1b7865e8787 0x20dc59485d793ca)) (q (w 0x6d4328883b13b2 0xde43f586890f9a 0x1d344ed86291282 0x194641c83af0c0a) (w 0x2ffa2afc1b50abd 0x128c37786db03ce 0x20bc2c388af190a 0xccc29585d50002))) (q (q (w 0x1f3446a80eb0882 0xb5c4f285ab0abe 0x20cc41388371652 0x1d3c33883790fd6) (w 0x276c1fd86291282 0x20ec41c86050e9a 0xf0c2a3851481d7 0x20ac1e080eb089e)) (q (w 0x5c44a0883b0a8a 0x20e41d786050e9a 0xc943e640eb8ca2 0x1fac2da84af0c66) (w 0x276c1d786290a16 0x183c41c86050e9a 0x194407584bd0f5e 0x5cc59b892c83cf)))))) (q (q (q (q (q (w 0x20ac51881738606 0x1d1448e8833104e 0xb5e302874d1282 0x143434e872b0a3d) (w 0x196c0c243038886 0x1fac05081d10122 0x23543e640a1837a 0xc0c1ed805f0142)) (q (w 0x1ebc0f382d7078e 0xfec07584bd0966 0x5c429c86290ca2 0x1d3448e89db1282) (w 0x209c41c86050e8a 0x2092050c3af1066 0x13ea075c0a11496 0x2cd400f83a907a2))) (q (q (w 0x5c60d585e70122 0x17cc41780d70759 0x20e42fa800118a6 0xdfa0c2c0a1104a) (w 0x1b341d7853d0c42 0x18143a2871d0e9e 0x2840c28831104a 0xc1425280f8837b)) (q (w 0x2d241a583ad0216 0x209c25a8b2b06fe 0x1d3c36681851066 0x151441580eb0f9a) (w 0x145422185111946 0x18143a68941037a 0x19403580a1104a 0xd2c21981a281f3)))) (q (q (q (w 0x6a404b8383190a 0x26e406280bf0536 0x17c07c87af0356 0x1b340c2834d0fd6) (w 0xebc4ed86290e9e 0x20ac41d80eb0f9a 0x110416e88370a8a 0x1d344a081bd0a2a)) (q (w 0x28605088250c0a 0x2841ec8b5302ad 0x20ac0de85110962 0x1d3c33883af0a8a) (w 0x18143a6894113b6 0x103c47040a18be2 0x6040d240bf8b02 0x140c64240eb834e))) (q (q (w 0x606171800081f3 0x16f20c2ccfd1319 0xe0a0d1c5a1161e 0x1ce43a786cd1b56) (w 0x12c47141a98e96 0x7460728b00837b 0x20f3c33b0001 0xbcc00041ed83da)) (q (w 0xb8e478800085af 0x2179c3230001 0x4040004303865e 0x42617581088203) (w 0x207ac0f50001 0x7cc0004107820e 0xb7e16f800083e7 0x2191c2eb0685))))) (q (q (q (q (w 0xb8400042ef85de 0xc96194800085c3 0x2194c32b0001 0x7ec00041f583ea) (w 0x7f617581fc83f7 0x2178c2f10001 0x26f4000432b867a 0xcce4da8000865f)) (q (w 0x219dca950001 0xddc000433d9362 0xdde54680008687 0x21d6ca890001) (w 0x29e400043c393f6 0xd2617583488867 0x2078c0f10001 0x2d1400044b3913a))) (q (q (w 0x14ae590800089f7 0x22a2c8990001 0x1ddc00045478c96 0x15462a880008abf) (w 0x20adc15b0001 0x31a400045e79746 0x192e63080008c53 0x2328c2eb197d)) (q (w 0x335c000447588ea 0x198e45e80008cb7 0x2346ccf30001 0x270c000469d97ba) (w 0x1ade6d880008d4b 0x2037c2eb00dd 0x159400046c1956a 0x51e0a380008acb)))) (q (q (q (w 0x2218c4310001 0x1ad400044918922 0x1b6617589228d6b 0x622068c2eb01a1) (w 0x226c000418985d6 0x119e23380008de3 0x32115c22b0001 0xedc000400d85d6)) (q (w 0x4e609c800085d7 0x206bc0d70001 0xf400040b38166 0x4d609a8000807b) (w 0x21dbc76d0001 0x3f400042cd859a 0x6600c800081fb 0x2245c48b0001))) (q (q (w 0x27400043ef87de 0x16de2db8000813b 0xf6a000c6090001 0xb92304c23d1986) (w 0x1d44ef46fb80e2 0x1c665008ac68e13 0xd7417e89071a11 0x7760f081dd05f2)) (q (w 0x332428a82671019 0x99e2dc85bd0eea 0x83e10782a112ad 0x39c03583a10e31) (w 0x2b943ba8bb70cfa 0x13942768901123a 0x26342cc844f1896 0x166410787610552)))))))) (q (q (q (q (q (q (q (w 0x23441e4420f86ae 0x11fc208853485fb 0xbbe1d385ed05de 0xb040d98b5b010d) (w 0x98404f83470ff2 0x151c18b816502d6 0x21e450881b024e 0x1540fd83a708ee)) (q (w 0x235c2cb8bed11c2 0x184447686230ae6 0x1c3c3aa88f9123a 0xb04274895b0e22) (w 0x56c24583030792 0x17dc466860f1036 0x17e44b28ca50a16 0x30b443540558f4e))) (q (q (w 0x313446b409f81ae 0x17dc46685f9013e 0x145c38788f9123a 0x1f1425e80551102) (w 0x29a44354055994a 0x254419e82bd0fca 0x15c1018597141e 0x1e042938aa118da)) (q (w 0x113c22885fd11ce 0x145466484b50dda 0x2e6c01e893f0ebe 0xed440d889f11be) (w 0x23e438787010e42 0x1ff204fc9c90ec6 0xc14160c8cd0c96 0xcec47583670bee)))) (q (q (q (w 0x21ac10182df07da 0x56c41c8af30a82 0x230440d809f1102 0x27e3808721076a) (w 0x2e605c8c2f0705 0x1b1c47c866b0af9 0x328c58943838d86 0x4c448e871b0cc2)) (q (w 0xa7446386670ce2 0x104606f8dd08263 0x237c1c181310631 0x1e9a098c411113e) (w 0x6bc26a431987e6 0x11de0908c728707 0x122e461849b1169 0x1356003849b04b9))) (q (q (w 0x135626a849b10b9 0x217c0a185f509f5 0x122c26a88a70fb2 0x12042fa801889ab) (w 0xd8426a804b1106 0xd661a5835906ca 0x197a1b2c5e105ad 0x17c465244d58c5a)) (q (w 0x21cc1f688b50296 0x150631685d689f7 0x6522bec2b10ec1 0x6561bf829d118e) (w 0x28d22dec3ab0c51 0x16b428245d78302 0x22c40558299034a 0xab4101834b04c2))))) (q (q (q (q (w 0xdfc18b816b0536 0x11c42a3823f0476 0x4b40af872f00be 0x1a6452187790362) (w 0x127c302874f0d9a 0x76c13781fb0256 0x22cc27d81011002 0x2d5c459412b8fae)) (q (w 0x1dc3bc82ab02d7 0x9aa03bc7d70e5e 0xeac2b286290c3a 0xedc16b818100ee) (w 0x404459812b0866 0x18742ca407789f6 0x1594314869d04ea 0xb5c17783b70756))) (q (q (w 0xcf2095c1f50866 0x5ac45a829b19ce 0x1544095872f0be2 0x200403b882b03ea) (w 0x292c27d81011166 0xfd203bc8b309f6 0x324a095c47108de 0x16402d416b8ade)) (q (w 0x186c2e7833c80b3 0x9ae233830480b7 0xbb2137c58b0371 0x19e44b881790046) (w 0x9d624d86548047 0x3e2022c0450c91 0xcfc41d40f98a02 0xfb441d42998be2)))) (q (q (q (w 0x208a177c5f50be2 0x315405084e105d2 0xc5e25782dd0f9a 0xba423d84e110f9) (w 0x19c44a087cd02aa 0x1d3c3a6838b1046 0x20cc3028c550142 0x16dc37b433f904e)) (q (w 0x2b6c024859087eb 0x38c06f833f029a 0x37543a689db01ba 0x1ebc62a8823094a) (w 0xd7c415846d0532 0x2094302838b0f9a 0x209c13a882d05de 0xcf214cc5f11076))) (q (q (w 0x24c37a884f044a 0x2b6c23185870192 0x1ac502806501f2 0xba40a18b4900be) (w 0x12946ea829902ae 0xe2c41186710f9a 0x181462a80a10e9e 0x20942fa8317106e)) (q (w 0x11b441387eb05de 0x17c441d835f1056 0x1e32050c275105a 0xd7c41580a1093a) (w 0x3e62278c4a8143 0x16e2050c0a11071 0x24740d14275888a 0x68e3a587390e8a)))))) (q (q (q (q (q (w 0x3940cf804b0f89 0xa6627f845a833f 0x1232177cbf11165 0xce43f2819f09ee) (w 0xed4050881b19be 0x1e9c46b811d1812 0x126c2fa88b30db2 0x11aa0cfc3ed093e)) (q (w 0x1e9c18bc881023a 0x67c24f80d50096 0xd7e2c385d4867f 0x298a22dc11d0a91) (w 0x20c02b446f8e3e 0x11a608a846880af 0x129603486450909 0x84a0b8c10302e1))) (q (q (w 0x64c18342138d1e 0x1bbc37c856c8327 0x8941b98c66860f 0x17c43d34225828a) (w 0x8260398208895f 0xf741ea801d0089 0x43c08c8638803b 0x15141758562808b)) (q (w 0xacc1d486290bda 0x177c59a83e3000a 0x41c1d486290bd2 0x43e0248ada800b) (w 0x19c434c8afb0949 0x2b2c06642b38d9a 0x55c0a88cc900d6 0x21721eac66f1282)))) (q (q (q (w 0x19b21eec19f000e 0x29140ab853b1afa 0x13ee156807513e2 0x290a27fc75b0c49) (w 0x1f5c0db877912f2 0x315442e453b9496 0x201a2a2c3dd10e6 0x292c06e87d71196)) (q (w 0x2843cc86071bc2 0x13443ce849f178e 0x18ac45983dd10e6 0x1e7429d80a08a8f) (w 0x151c45983dd10e6 0x22cc03b8af68a77 0x9440504547893a 0xfb42f8803c8a93))) (q (q (w 0x15960fa80a08ac7 0x9422b6c18105ad 0x15440fa855b149a 0xc5409381a483eb) (w 0x151c24082fd0c2a 0xf2405582f30662 0x6cc40d83c30c66 0x10c4043425187da)) (q (w 0x117423185cd0256 0x7d44b2812d04a2 0x1e0456c83c30c66 0xbcc1b481b30a16) (w 0x152043c3ed1036 0x23ac198814b08a2 0x299c466405587da 0x1a644d087390bee))))) (q (q (q (q (w 0x115438d87130e2a 0x56c47380a10a26 0x151c274850b00aa 0x23ac19887c5097a) (w 0x21c578405587da 0xfb418188eb00aa 0x1f1425e892680ab 0x2304043c86b0fca)) (q (w 0x15602a88c0825b 0x127c1f6803d0be2 0xcc42b1812c82b7 0x56c24f83ed007a) (w 0x27ac04f8996825b 0xcc43e2848100aa 0xf241b588d7076a 0x158c09682df0d6a))) (q (q (w 0x1562b188c10a8e 0xf42fb82c1153d 0x71469083c907da 0x359a04fc12d00aa) (w 0x157c28d899d0cc6 0x1a9447388d70a8e 0x348416f83c906d6 0x27c0968055038a)) (q (w 0x17c41f6803d15e2 0x28202ac3ed007a 0x40402a407b80f6 0x27e2c285d480ab) (w 0x1a8a096c24d0141 0xdfc1c283510546 0x3e4473415b853a 0xcf410c8192838b)))) (q (q (q (w 0x7cc16f84b3005a 0x64e1e084c4805b 0xcec0ed83711585 0x3f20fac2df0666) (w 0x29c0ce424d8be2 0x12c24d87d684a3 0x28214ec7e70fca 0x1f52151c7e51bc2)) (q (w 0xd0c1d68145027a 0x1f6411b82a301ba 0x180c1bc82df053a 0x1f9c3f2804b0fae) (w 0xddc19e429d8142 0x259c01687d5027a 0x12c3eb8603053a 0xb7c3f387cb0fca))) (q (q (w 0xa7635b8390805b 0x24f2151c04b10b9 0x13f440d42c18ab6 0xc561ca849b0e5e) (w 0x5c3fb86610329 0x250468d85c507da 0x1d341d986cd13b6 0x1d430282910e9e)) (q (w 0x35140eb87430142 0x17c42fa881f044e 0xc543a982451142 0xb1c1ce8b3f072a) (w 0x75e1c7839b0de6 0x1c340eb81cf0721 0xfb438641cf9036 0xfc41f587f90bea))))))) (q (q (q (q (q (q (w 0x2282113c1cf07ca 0x1c3424e872f0096 0xfac02587f8848b 0x1c340e783e507e2) (w 0x180c62a8740862b 0xdae1cc83970932 0xe6c6f0829d0141 0xb1c12287511142)) (q (w 0x171c0aa429d8e1a 0x1444270836b0216 0x1d3422386711282 0x1bcc302848f0e9e) (w 0x126c3a988a1071e 0x1d4406f82270e16 0x1cbc09a8017048a 0x37423f84b1062a))) (q (q (w 0x73c1cc870d053a 0xacc3a7401783ae 0x3784302874301c2 0x14d405088e103b6) (w 0x1bcc16382c10b02 0x17240eb838f0736 0x5c113870b1142 0x5e38682450ea2)) (q (w 0x18ea037c14b00dd 0xf8c44941cf8c16 0x89e0db829883af 0x702122c2df0a45) (w 0xa4c15f41c189ce 0x8e07480228533 0x16a14ec33105f9 0x7840e6405b8c3a)))) (q (q (q (w 0xace1558588839b 0x28215fc2c90141 0xae405041ed83da 0xb0616880a08573) (w 0x282163c2d30141 0x155c05042c98ab6 0xb4e2ac80a085a3 0x28216ac2d50141)) (q (w 0xaec05042bd857a 0x90e12180a08577 0x282041c0830141 0x1fc05040818102) (w 0x1e603c80a080ff 0x2820f9c1f30141 0x86c05042198432 0x87610e80a08437))) (q (q (w 0x282111c2230141 0x7c405042218442 0x7de0fb80a083e3 0x282120c2410141) (w 0x924050421f843e 0x91e12380a08493 0x282127c24f0141 0x8cc11640a18496)) (q (w 0x8be119822e845b 0x7f20ffc23303fd 0x8cc2b041fd8466 0x22611980888497) (w 0xb8a119c5b50959 0x17c400b42e388ce 0xbf62b28532802f 0xbf200bc0171141))))) (q (q (q (q (w 0x2c3c10b43158592 0xafc0f880a0842f 0xe3e3458c9886d7 0xd521c8c2c90ba5) (w 0x168c29e435589e2 0x22cc1da8284872b 0xea4081847e850b 0xe5e1f184cd08da)) (q (w 0xe6e2c183a70a6d 0x146c14b8295034d 0x174c2ec85b301a6 0x25c16a810901a2) (w 0x35d46d987e50f02 0xf8c17686b30cde 0x34e06e845f0f4e 0xb1c31882c90bb1))) (q (q (w 0x178c30f81b88213 0xa5631781b8834f 0xea63c08ac1149d 0xf8c0b78295034d) (w 0xeb620a84cf07ce 0x274c3c08ac10dcd 0x105426781a687cb 0x2b042298756834f)) (q (w 0x71c28443eb8f02 0x273c3f2811707d6 0x69c29a824303e2 0x1e9c40d83e707c6) (w 0x22cc46b83b5093e 0x239c26783a70936 0xeb420a840b0212 0x9bc20b41a7852a)))) (q (q (q (w 0x90e26783a708c2 0x474101830510d5 0x16645fc85430216 0x1f941b488d7076a) (w 0xed41f242959816 0x160c08443ad91ae 0x1e4263410988be 0xae404d80170152)) (q (w 0xbac1e4833101ea 0x14d42f584330606 0x133c20b81a70aca 0xeb20d3c81b074e) (w 0x1e9c1f381a71a66 0x239c24d88b3093e 0x1c7414a41a78212 0x2b041d484530dc2))) (q (q (w 0x235c1da881b0f02 0x11c407a847e852b 0x31c03f8079002e 0xa540e382c10486) (w 0x10242c587ed0b1e 0x22cc08488e7034e 0x1e9c26783a70936 0x29c1174109893e)) (q (w 0x348c54e81a504d6 0x146c4ce84f70fca 0x206c16f83c305d6 0x127c3d38c0910d6) (w 0x17e40d3c1c711ae 0x206c1b3800711d6 0x127c3d38c0910d6 0x90e24d88b311ae)))))) (q (q (q (q (q (w 0x80c1378d0f0489 0x1a6413d8a4703b6 0x1e041d482af0dd2 0x163c473824b0486) (w 0x21ac1da881b0b06 0x127c3d381091812 0xe9c24d88b311ae 0x1a640ed827a8487)) (q (w 0xea412586e90a6e 0x26a13dc7810b6a 0xa5601a81fd0662 0x327c01981870135) (w 0x105c13982950a6a 0xed413d88e708be 0x235c24f87a70212 0x133c1d3849b1166))) (q (q (w 0xd24117409b8486 0x1a94068800d061e 0x92c2ee85eb193e 0x1c24f85370a6a) (w 0x69c47340d1838e 0xd9c06881fd0d4a 0x24c20b80970132 0x90c04d81c708c2)) (q (w 0x206c0848c0910d6 0x133c1d3849b1166 0x26e46b849f0f4e 0xab40b785ef1699) (w 0xf9c1f188e70496 0xc1a068c075074e 0x23b41ed84b7083a 0x19e447c86e502fe)))) (q (q (q (w 0x55c33486670cda 0x80c5544109876a 0x55411d87e50216 0x1ba43388699138e) (w 0x37c32486d70642 0x23ac01f810901c6 0x2f142ef84710732 0x16d4178880708fe)) (q (w 0x76c0fe82df01a2 0x237c293850b07ee 0x22041da889f1036 0x302443580750136) (w 0x22cc46b849f0f4e 0x34626783a70936 0x16d406e810911d5 0x2a041258c9f178a))) (q (q (w 0x1f1406885370a6a 0x105c04580970132 0x149c28583f70126 0x22cc46b889f11be) (w 0x1d426783a70936 0x118405a849f0f4e 0x834014854e8127 0x1a4c6128a47047e)) (q (w 0x264403a83b50dfe 0x239c53288d6816b 0x2d64d080b481a3 0xab405a873701a1) (w 0x24c2b9858311ce 0x26c440889f0a4e 0x22cc46b849f0f4e 0x1b1c52140938936))))) (q (q (q (q (w 0x1e04068c2ab016a 0x1e9c44f85270126 0x126c45988d7093e 0x1592049c09b1102) (w 0x327c0ed81f701a6 0xb2420b816f0a6e 0xf9c1f1845f0b06 0xe9c24d88b3093e)) (q (w 0x1a12069c093099e 0x46c15482a10626 0x5440bc838506fe 0x199436287c5184a) (w 0x25c404b88f90cde 0xbb43c086ab0d66 0x1e9c44f88df1472 0x1dea084c08b076a))) (q (q (w 0x5e63c083a9188a 0x42407287c5012e 0xed43d381db0aca 0x544487838e8213) (w 0x23e438e866b184a 0x5fe1da86c30d8e 0x42c08e830910d5 0xd2c60f85eb0bba)) (q (w 0x5c01f817f06fe 0x3741da889f01ea 0x1e0404b87c50bf2 0x327c06e80331472) (w 0x127c3d381090a6a 0x220445988d7076a 0x126c06988e70126 0x23ac04d84cf074e)))) (q (q (q (w 0x197405c87e48067 0x1ba408581170d9a 0x2b041d482b10eae 0x148428c8d330f02) (w 0x19e40bd40b98882 0x6840b081570cd2 0x6dc3e2837101c6 0x35cc3c080970132)) (q (w 0x42c088856b08f6 0x1bbc270808b1036 0x237c27a84f307c2 0x13dc3f283f7113e) (w 0x1902045c7a7133a 0x13040458bf70d86 0x21ac376869b0e0e 0x116c4ce84f509e6))) (q (q (w 0xfdc20b80330c1e 0x2e444f88df0a16 0x26c44080d311ce 0x127c3d388d7076a) (w 0x133c1d3849b1166 0x2cec64d403387ce 0xe1415482a1133a 0x227c46f87590d9a)) (q (w 0xc441a3408b9102 0x16e437180208133 0x1a8416d84450daa 0xaa415080990cfa) (w 0x227c46f8527070a 0x166c13a40999102 0x55c07183208173 0x2e437786cf08f6))))))))) (q (q (q (q (q (q (q (q (w 0x26843358739184a 0x1b0c36386c911f2 0x227c46f85270132 0x184425b87c5076a) (w 0x22e47587c50116 0x159408283b708fd 0x127c3d3808b0bf2 0x163c475849b1166)) (q (w 0xfdc01985730b16 0x34c473809311ae 0xce04d84cf074e 0x348c14d837b0fc9) (w 0x87c2948305048e 0x5bc13782fc8117 0x14941f1809385a2 0x2661d3803307ce))) (q (q (w 0x1be3d3806f0371 0xab403780d70745 0x126c459809900ea 0x75c473849f0f4e) (w 0x326a04cc3e70066 0xebc2a985970eea 0x80c2ef8489090e 0x1eac11d847f054a)) (q (w 0x227c46f81db05e2 0x1a54333891d11f2 0x26e08e81550cda 0x30c05480050111) (w 0x26c29a87ed018e 0xbcc1e482cb04f2 0x67c292881b07ee 0x118404c8881038e)))) (q (q (q (w 0x239c39c82330f02 0x1b9434a83e703ae 0x21ac08e81550cda 0x126c459803301ae) (w 0x1e9c03a84cf074e 0x127c0374005893e 0x14019849b1166 0xf9c1d383e30126)) (q (w 0x1ea2002c0330a4a 0x17ac38140338096 0x42c182830b0696 0x23e430082211306) (w 0x7cc1664093923a 0x14940fb8a168133 0x7e4127409b85a2 0x5a054c3050616))) (q (q (w 0x6940b281671b02 0x4a400b40b98342 0x159419940c38266 0x2304240816a81a7) (w 0x4a603c8baa8213 0x362054c0a90259 0x2df424c40d98856 0xf2410c82448267)) (q (w 0x7b42a441618606 0x59610d804f04c2 0x5ae20784d91669 0x4ca0bdc42d0931) (w 0x874698413381b2 0x5400b417f85a6 0x14da005c00b0022 0x922008c2c90aca))))) (q (q (q (q (w 0x16145f6401582ca 0x7c4298418783e2 0x20453841a78b1a 0x91a040c2e700f6) (w 0x2ca0e3c21f00f2 0x229a059c21f028a 0x36f41f041ed8212 0x7e61018a8283e3)) (q (w 0x5a0fec0ad0015 0x260098009001e 0xb4c15e821d049d 0x1e40a0884e801f) (w 0x310a009c3c70446 0xb6c146420d881a 0x90e147822e847f 0x108a122c2e11329))) (q (q (w 0x1f04022814d0d06 0x14e0298242808b 0x32121c1411861 0x132400540eb81d6) (w 0x5c04b81288497 0x282094c1710016 0x4a20b8c5650592 0x3cc59a424f8356)) (q (w 0xf1c4fa8017073a 0x11b42878499075e 0xb5c0f98b1a84df 0x2cc16f83ef0686) (w 0x2f605e82e884eb 0x5a13dc7170356 0x103c59a40ff81fe 0xa561648bcc851b)))) (q (q (q (w 0x6ac62781fd0189 0x240d9854083fb 0x7f422e800a8543 0xef2154c2d5189e) (w 0x1502157c5691892 0x8644f242b18012 0xb6e2278bb88597 0x2b40ec85031b29)) (q (w 0x240d5814308ba 0x1394223819485c3 0xbc60b384de85cf 0xbce2d0829f1959) (w 0xc26276859f01f1 0x8fa188c4ed0b81 0x194c580423f926a 0x6ac15443478d9a))) (q (q (w 0x36cc0ab878100be 0x110c2d18c4a8553 0x1c94213434989da 0x244d4437b8e36) (w 0x16b4202800a871f 0xe662ec85d10bc6 0xe9e1ab8cab159d 0xeb65a08b730dd1)) (q (w 0x16b41c8845d0f02 0x28b43f289b90ff2 0x23342c0838f057a 0x1b6c1fb83ff0bf6) (w 0x183c46b8349074e 0x1e9c44f88df02ee 0x14521dbc357093a 0x1b6c276844313aa)))))) (q (q (q (q (q (w 0x212424c43c386ae 0x1fe45ae83c11582 0xf6e2ff89b915f2 0xf6c1f2ca2d0fc9) (w 0xf0c1fb83ff088e 0x5dc30783b7074e 0x1e9c236889f11be 0xecc1ca43a7893a)) (q (w 0x50c1318d70872b 0x28b41bf87e5024a 0xb4c110800911be 0x1b3438e839511ae) (w 0x1bac28a871b0e1e 0x1b6c26184ed0886 0x93a131c89f11be 0x93e51b82d505c2))) (q (q (w 0x1e0456084511345 0xe5412783e4872b 0x12743d384a309ca 0x40c00f8dcc8767) (w 0x2be43fc8243002e 0x180c23689b9146e 0xecc13183f707ca 0x5dc30783a710d6)) (q (w 0x247468942638962 0x110c27685150e1e 0x1e0413d87e4874f 0x15f427084f10536) (w 0x235c2cc80f90ec2 0x1b3432040f98012 0x130c1bd86eb04f7 0x26841fd43b38db6)))) (q (q (q (w 0x16e41748737075e 0xecc1fb840315f2 0x21ac07c835b0fca 0x5dc46b820f0b32) (w 0x113c236889f11be 0x12640858adc81f3 0x2be44dc84c50782 0xf0c4a683f70fca)) (q (w 0x237c0bb860f06ae 0x239c227846d113e 0xf92107c5ff04c6 0xba21d9c3f715f2) (w 0x1f944dc81938326 0x1b6c1fb83b3145a 0x227c46f81770612 0x1e9c47380f908da))) (q (q (w 0xe52184c60f093a 0x1b6c00b84ed0026 0x183c25883f7072e 0x1e9c44f88df02ee) (w 0x2be40c94397893a 0x1f944dc8a37072e 0x83c435830906b6 0x1e9c236860f01f2)) (q (w 0x64e13188e7093a 0x9bc02e843b0a0d 0x5141e3801300f2 0xe7459a83350206) (w 0x1b7443583bf0442 0x26842ff864112a2 0x1c4c46b86cd123a 0xe54499871b0e1e))))) (q (q (q (q (w 0xf7c25184e50a2a 0x12c4240844f0326 0x12743d388df0a16 0x1b2a009c26311ce) (w 0x16ca02ec98707aa 0xde46e683910ca2 0x5140eb8dcc828b 0xe542c3846305aa)) (q (w 0x138457c85010a06 0x12046528a2d0fca 0xafc0e58d94828b 0xe420c9c00905aa) (w 0x1cec21a8dcd0b02 0x1f9443582e9079a 0x73c191420f945a 0x3734164828d06d6))) (q (q (w 0x34121821f00a2 0x142c1a68193041e 0x21ac17481430c06 0x227c1bc80e500ba) (w 0x28b43f2846d11be 0x61c6e6400d8f8a 0x3416982211ae2 0x17443581450286)) (q (w 0x1204652849d01ca 0x28b43f2889f11be 0x23a006c0090f8a 0x5443f18657019e) (w 0x19c433f83470c82 0x1c6c032806b0d9a 0x3946ac8515173e 0x17ec010408f889e)))) (q (q (q (w 0x1b3c36383af1342 0x13845c9841b05d2 0x174227886b011e 0x237c2408ca501ca) (w 0x28b43f2846d113e 0x12ec3e2800d11ce 0x3600984b10f8a 0x6e2009c811130d)) (q (w 0xb44298400d801a 0x115c0eb87f8811f 0x289400f88cc828b 0x2b6c01f8047002e) (w 0x28740ab80dd01c2 0x1204349866b00d2 0x2022023c075113e 0x11c38940698a06))) (q (q (w 0x21ac2218a370a2a 0x227c46f83c30db6 0x12c400685f90f8a 0x118c0a941878fca) (w 0x239c1ca81ab012e 0x2be404bc009128a 0x13843e28a2d0fca 0x12c400685f911d6)) (q (w 0xe742bf840682a7 0xcd4156844f166a 0x25c005419391ce 0x26e40c9839516ba) (w 0x25e2ff846d184e 0x1b6c1fb83ff07b5 0x25c272850d09da 0x28b43f28c270326))))))) (q (q (q (q (q (q (w 0x12c446b85ff02a6 0x11b444f88df001a 0x25e3e285f911d6 0x64e36686710949) (w 0x73e156844f0589 0x7f421f80510111 0xb0c058845d0b5a 0x26e44d4828d003e)) (q (w 0x2474688401f8012 0x5c33380a701d6 0x40c0798157161a 0x3732028c14b01ba) (w 0x111c0c3401f803e 0x7c06e80511b3a 0x12c41ca81cf11ce 0x1d43e288eb0296))) (q (q (w 0x25c0a98a2d0fca 0x1e02028c00d0bf2 0x55c06e82b3003e 0xffc20386e90ce2) (w 0x13b407c86db11ce 0x1f9402884e50a1a 0x12c403a8153145a 0x23ac44f88df001a)) (q (w 0x14e43e2814b0bf2 0x2b4c473401f812e 0x233433786f70d96 0x1ab4593815703b6) (w 0x652028c0e500ea 0x19bc33886cb06f6 0x227c46f807502ae 0x12d4072805111ae)))) (q (q (q (w 0x23ac006801f0976 0x1204652400d8bf2 0x1c5a006c00d003f 0x6ac2398501017a) (w 0x126c46040518012 0x282006c00d012f 0x5c6c381f70062 0xb4429281d31a4a)) (q (w 0x7a018c2210c06 0x16041cc401f8296 0x13c46d040a1978e 0x2f62cc84fe8163) (w 0x3ae00683391101 0xd1406c817b08f9 0xa0c30383ab081e 0x12c42c08ca7178e))) (q (q (w 0x3ce004860308da 0xebc27082e90fc9 0x239c4f98da10162 0x19b44b886e501e6) (w 0x220403a81570cd2 0x3946e6846d001a 0x1e9c46080eb0f8a 0x2c3406c849881e7)) (q (w 0x181c1d5840f00d2 0x329c5e382831252 0x3e6004846d0b02 0x16fc17c82350d59) (w 0x36842108727138a 0x3e4473844f13e6 0x240437287390fc2 0x19a4333866d12e2))))) (q (q (q (q (w 0x1d423481570fca 0x183c44f88df0a4e 0x12ec25a8dcd01ca 0x3cc43583390f8a) (w 0x3444088c10962 0xebc01040f38f4e 0x19b417486cf0dca 0x55c3f284e11726)) (q (w 0x1d422780b11b42 0x11b444f88df0a4e 0x39403a86ac8043 0x8446681e30163) (w 0x863d387c501ca 0x82c37283a5077d 0x77433686cf0da6 0x1af42768b9303c2))) (q (q (w 0xf546d080b102ae 0x237c2938075089e 0x21ac6e680e5113e 0x3ac3e284bb0042) (w 0x1204079806711ce 0x863d388c1001a 0xc601882211229 0x2f1c16486070141)) (q (w 0x2403389e5058e 0xbe410a82fa8143 0x325434785990c42 0x3252058c4ed1722) (w 0x2c627680b10b42 0x1bbc1b0859f032d 0x19c40a88acb0b86 0x207438d806b00e2)))) (q (q (q (w 0x113c0588515173e 0xf5435e873d0ec6 0x394307889f11be 0x2c646088e70a4e) (w 0x50c079c2cb0609 0x21aa07cc00906da 0x12d425d80f90162 0x28446080eb0f8a)) (q (w 0x2c6258800d1102 0x21ac0188c8311ad 0x113c05887e508d2 0x220425880a111ce) (w 0x1f1407288c1001a 0x1e9c0108dcd01d6 0x26c00b40218372 0x2c623685ff184e))) (q (q (w 0x3ae23d8acb02a9 0x40e3c08ac10c6d 0x21aa0a9c5ff184d 0x1822003c19f000e) (w 0x6e20bdc6950dca 0x344408187800e 0xb92006c01f0042 0x355438d86711582)) (q (w 0x11a43f281b50f02 0x1f1447380e5001a 0x2ac51f40218f4e 0xda41938df504c2) (w 0xb041688525034e 0x17c0858dcd0012 0x1bec0ab81510f02 0x27643f2871b0ce2)))))) (q (q (q (q (q (w 0x239c072800d08d2 0x23043d387c50042 0xc46e640218372 0x65a010c02110d6) (w 0x14fc33887750df6 0x1c6c39e87630e46 0x113c4ec83d517b2 0x227c46f800d0b32)) (q (w 0x235c473837901ca 0x3e464187e48063 0x21ac46b88e7089e 0x23043d387c50062) (w 0x8619c81b90042 0x6e2018c13b0931 0xa5446640218042 0x1e042fd89e511a2))) (q (q (w 0xb1c44a844108a2 0x11a43f2837900ce 0x4ee00487c501ca 0x1e040da8cef02f9) (w 0x1c6c338867f0df6 0x6d46f4419781ca 0x65c28b84510f02 0x2407284690fca)) (q (w 0x2dec0508dcc832f 0x65a050c3790a06 0x13e43e2813b0216 0x11a43f2800d0142) (w 0x6e400487c501ca 0x3ce00480f28143 0x24079833706cd 0x2dec30e863c8277)))) (q (q (q (w 0x91c01c803b166a 0x1fc16389e50432 0x724004813b14ae 0x6e40048a5d01f2) (w 0x1e9c46080a110d6 0x6b415840218042 0x8619c80208143 0x3e626c84cb0015)) (q (w 0x2822010c0210371 0x4ee3c08ac108a2 0x1c6a0cbcb5b0ff1 0x220447389d918ae) (w 0x6b6010800d1182 0x9f418980cf0a5d 0x5f41c2889502ae 0x726072837f03a2))) (q (q (w 0x140c09482bb1351 0x6ac4dc83410e2e 0x4343f281b90012 0x237c32086450192) (w 0x276438d86cd113e 0x3444088c111ce 0x22540ab804100d6 0x19fc0e487c50276)) (q (w 0x1c6c36686710ca6 0x2204473844f13b2 0x3446f889f1182 0x5540248c78821b) (w 0x39c070851d00ca 0x1b34338886b021a 0x220447389d90e36 0x3446f889f1182))))) (q (q (q (q (w 0x1263d38021035a 0x220444f88df00b9 0x4363d387c501ca 0xdfc2888cc90ed1) (w 0x25c4365871b03a2 0x4a6334866f0ce2 0xdfc1c28351042d 0x247435786c503a2)) (q (w 0x5f433b867b0cf2 0x1040358adb019e 0x28b4094815102ae 0x3424080e5108a) (w 0x4342da889f11be 0x1e9c01088810f8a 0x2c0a020c0491182 0x111c28b406b86ae))) (q (q (w 0x2b2c3658b931282 0xd5c56e837f13ae 0x26e415480e7019f 0x1f9403585f911d6) (w 0x227c46f800d06aa 0x93a035c8c11102 0x1f940dc810d9372 0x546006813b145a)) (q (w 0x2684615810f07ad 0x114438d87130ce2 0x4343c08ac10fd2 0x21ac44f84810316) (w 0x1f940dc84db069e 0x37407380e1145a 0x2304440800d02a2 0x124020806b10d6)))) (q (q (q (w 0x1c22010c7a70042 0x1e9c00687c501ca 0x10647380211182 0x1d43848b531359) (w 0x1e9c00684db089e 0x239c0dc80211182 0x6d42a040418082 0x1a2409487e51102)) (q (w 0x19c42fc871b11d6 0x3409d807502ae 0x104010889f11be 0x243d380e51182) (w 0xce40dc40418f8a 0x1ae44080410093 0x43628b844305cd 0x19bc33886cb0e36))) (q (q (w 0x3403a815d02ae 0x1e9c035889f11be 0x2202035c0211182 0x2d8c34441298092) (w 0x227c46f80ce8277 0x1c4c086851082a3 0x21ac51b80470d8e 0x237c00684db02a2)) (q (w 0x2a023c18b113e 0x11c0dc410d82d6 0x1c6c0898192808f 0x11c3f286890276) (w 0x227c46f800d00ea 0x1ac07380e10252 0x8446087a70082 0x17b40298c66801b)))))))) (q (q (q (q (q (q (w 0x982010c34d05d2 0x241b440418012 0x14e004832e808f 0x2792035c0090791) (w 0x2419e40e18012 0x4a600485e681cf 0x11e209dc00906e1 0x2423e41518012)) (q (w 0x5f60048cb082d7 0xd120c9c0090f2d 0x2423341ad8012 0x74e0048ca68393) (w 0x13520c7c009031d 0x2424841d78012 0x78e004826a83bb 0xa7202dc00900b5))) (q (q (w 0x2417141f78012 0x7d600481f483fb 0x5205cc0090171 0x240b040158012) (w 0x26004816482c3 0x3600f849b0019 0x7e48386bb05e5 0x91a0b2c0210349)) (q (w 0xe414c420f8582 0x75c0af824701c2 0xb1c0e1808303aa 0x5ee2cb817a8073) (w 0x8f20b2c14302c9 0x15220eac207161e 0x5420ebc2490462 0x1462808051059e)))) (q (q (q (w 0x1d220c3c1871181 0xed42cc871d03f2 0x1c6c288d683f3 0x81e00688b30db2) (w 0x85627483bb08dd 0x220210bc1670081 0x81e47388eb040e 0x237c4e9827b0e49)) (q (w 0x1bb4103800d1166 0x235c473899d09ea 0x3445988eb0db2 0x3392103c89f11be) (w 0x1c744ed87350802 0x14f4118c4490e46 0x235c1da8599040e 0x22cc47388eb0db2))) (q (q (w 0x13cc4ce4207801a 0x23ac36c88d7040e 0x81e00688b311ce 0x4741b0820505fd) (w 0x17e41034205853e 0x23e292808e840f 0x13a4006848d1165 0x28446087c501ca)) (q (w 0x1e9c00688b3000e 0x85a11ac881040e 0x348c45084df0aba 0x117405681d91776) (w 0xed411a81b8842f 0x8d600688b311ae 0x90e1f184591b75 0x93e006806f1165))))) (q (q (q (q (w 0x3cc0dc4235846a 0x474435836d0216 0x22cc44087a7046a 0x2dec14140f3801a) (w 0x16044c8839d02d6 0x233422089710dca 0x17ec48c86690cda 0x2843e280e502ae)) (q (w 0xed4440820700ce 0x1e9c03a800d1166 0x93c0dc88d701e6 0x138c37682128143) (w 0x237c44f8cc90926 0xd4c0a78065076a 0x1f943d3811701ca 0x19600688b30142))) (q (q (w 0x220403280490f89 0x19c4390870f18ee 0xa14382870111f2 0x1f9427587a711ae) (w 0x1bc00688b30142 0x22040c3800d1166 0x19600684a08093 0x19cc32281630045)) (q (w 0x74409284f306a2 0x19a433789710d96 0x1bec482811b0222 0x237c44f80e50c86) (w 0x62c45986d911ae 0x138426e87811582 0x81c032800d09a2 0x120a011c0490f4e)))) (q (q (q (w 0x8c3e281830706 0x81c032862b09a2 0x22cc4758d6709c2 0x1bf43334023801a) (w 0x16cc1af8d3480df 0x89c16a84dd14a2 0x1e0402f81b708ca 0x39403786fb02ae)) (q (w 0x18ac26887a70f8a 0x235c1da820700ca 0x3445988eb0db2 0x60c3fc40a18046) (w 0x165c69540f39a6a 0x3cc2c3845f0baa 0x2841c78243057a 0x81c032862b09a2))) (q (q (w 0x22cc47586d911ae 0x1c12050c023001a 0x2843f282850712 0x1b6446b87a70092) (w 0x8c00688b311d6 0x39403781568093 0x1e9c00688b30f8a 0x24a465b88fc80df)) (q (w 0x90c1b980f30b0e 0x1f92050c62b09a2 0x1bc1c780a119c2 0x12403a8c0910d6) (w 0x1b6446b83b50046 0x3410388b311d6 0x8e2fc80650f4e 0x113c006891f1165)))))) (q (q (q (q (w 0x87419380408093 0xb44292854d1416 0x49c120815e80cb 0xb4404d80650a9a) (w 0x12447340658366 0x3bc11180168093 0x26c16880650a9a 0x264c21b8d7880cb)) (q (w 0x70c6ae80c480df 0x3843c084410106 0x260c3878bc10a2a 0x220403384e9058e) (w 0x26e00680231166 0x15542e885ab01c1 0x235c6e681d30b02 0x28600688b311fe))) (q (q (w 0x5f43c089851781 0x13a401180a110d6 0x19c04d800d1166 0x17e444088eb0092) (w 0xe3415c80e08093 0x674255816e8137 0x186414b85af034a 0x19404d852501c2)) (q (w 0xb440d3804700de 0x1f946e681b30a4a 0x239c2ce88d70242 0x142c08588eb1166) (w 0x24e2032c00d0046 0x235c032886b0126 0x13a4473844f0b3a 0x235a032c00d1166)))) (q (q (q (w 0x2f04387809319fa 0xe4090878110d6 0x19c15083390fca 0x220447584e900ca) (w 0x22cc01180490216 0x222201cc5f9001a 0x1aac358891d0d2a 0x1b40f080e905da)) (q (w 0x12ec25a86ef01ee 0xec4138406589d2 0xce447540678b3e 0x19c032406d9102) (w 0x227c03687c509d2 0x34459804911be 0xbdc55140658072 0xbb406e862702be))) (q (w 0x194c48e881d039a 0x1c6c38786bf0d32 0x13a400f80650472 0x47c01c810b11be) (w 0x12409087e50366 0x8c440800d1166 0x1f91ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11007057972),(1,19949194611137382822494212),(2,125909182554232),(3,139103321989240),(4,70124560519169264784408616),(5,14631420108),(6,14429388853),(7,1085494515534463016),(8,8892393618947298459688),(9,6308765751),(10,70124560519167615516966952),(11,9798992004),(12,9298122889581065871412),(13,1950074583315062789),(14,123624766480033544593907730),(15,72540124509893316344995893),(16,4665503919204100297630403827720233),(17,10201530421),(18,4169401036213244305413),(21,62871669684264296399380622),(22,55314185976978668372869145),(24,74357129229057803179778195),(25,684615321202122776),(27,108313439338637),(28,540485285893808168),(30,138548733771828),(32,12483674284),(33,1612442605138944007),(34,49183464248426962298819205536252354581),(35,106115691282591),(36,540485285893808150),(37,16979533911),(40,4888630233094745395196537099960465),(41,11678228532),(42,12953264180),(43,9335079406134445023319),(44,9076694405056833142919),(45,76473450466225446849208372),(46,262472607214889254980056981524),(49,3800452665380647936007),(52,1031446924644360351),(53,12953436212),(59,1031441972680376372),(60,79723788034088),(61,84121834545192),(63,79723788017704),(64,6752314559432829083688),(65,84122371432488),(67,6715326497341697884257),(68,684622468900487209),(69,258645008276966270891218153260061366427688),(71,1062976521021718568),(73,15238051037009635106856),(75,14429388896),(76,824242853374230568),(78,1085494519158644788),(79,77380144857962414540718253),(81,67962582286406772106685809587392741382),(82,9961593115210722435078),(84,74357498019799896817729576),(87,4169401061505099030553),(88,69823915691447919261663272),(89,968374534258720808),(90,1042376646607885932362908114969),(92,549702807765541161659186462852),(94,508966138433634366),(95,9335137995816192131278),(97,100615582834820),(102,119696643127111071736283165),(103,262472608174124455911884005380),(104,255045874448309444496335249425),(105,1031424929914322984),(106,15302574166),(107,127008962437172),(108,9445818463005751959728),(109,945875654325134669166414045189),(115,16979968052),(117,119996218070701036592578564),(118,589329584920166268654061821960),(120,968361341596360756),(122,10000425012),(124,14832746653),(126,138546787024920),(127,84122639941766),(128,10268876852),(129,5313202778516258078745),(130,10537312308),(131,10000310324),(132,15033172055),(134,8449590688689067106452),(135,212947147625596995554257289220),(145,3210026229191600709640),(146,1819512527936544812),(148,109411407282228),(149,14161658060),(150,1044926384022028328),(152,8052413747579061154962553893527577),(153,42540285934638239735802494555430191254),(154,1139528916379344948),(156,9335083949869669654580),(157,105015642783903),(159,8523251546600273862791),(162,8892371100950639337592),(163,8523084878771860791348),(164,299613529620247432313098706969),(168,67102135271649454511538321),(169,8523395679382683246727),(173,1842148176569049129),(174,3579091739244912386068),(176,1107991623486570536),(178,569519521387219274613153587241),(184,72846230033291969760231464),(185,520009944958900858198947247677957363826754),(188,5313202787310740447257),(189,8620633217875092848282526047084552),(190,9335137974922383663249),(191,9076883578784056729640),(192,12013690932),(194,463922444504670270),(196,5111711971772292256281481385705525),(198,8080642276071874658451),(199,1564849),(200,508960090381361214),(201,1040437629076996246),(202,792313664997628419433094979625),(203,4888600517998891772894538535895160),(204,508942495712092182),(205,472945991415212087347591782481),(207,139103321989175),(209,207265525792815),(212,13909353990567066345520),(214,968382234062151812),(220,16912416821),(221,725163654659670032),(222,68177841971287),(223,202326246514785),(224,53332153065480),(226,8854977647815519092798),(227,6752301054681798467624),(228,106115691372596),(231,4169428084752600539177),(234,14094645594431802384392),(235,70126183859674299409661992),(236,72845455256526777952116878),(238,1085491218207727668),(239,10920927390935567114248),(241,869295344537747508),(243,11611119668),(244,66527366488151),(245,49187358562692026742142920777399328772),(246,15034138720),(247,2695441),(248,2292174755704676234238833057022001),(249,90718635196456),(250,732915817479932728776117788680),(251,7674764375100700631092),(252,1860087259002101847),(253,125905155432500),(254,1107991623487373364),(255,1026915284114505769),(256,544983388030165017),(258,4169356004065664114713),(260,292768063391318033),(262,138554573168837),(263,7121190900159715803176),(266,508963389251969103),(267,2687563779633877323870916231433446813343031416),(268,100617059360808),(269,96218475716648),(270,127005338427432),(271,100616522227752),(272,127005875298344),(274,7932924208295196221575),(276,1585335794821365789),(277,81922609283096),(278,819750800901324841),(279,1035923583015108649),(280,13245271212161403379789),(281,111233277801849628905512977),(283,8412152194057900466201),(287,4103505915361204204084662943538458980602298414),(290,9076816018191838306356),(291,792724804889280552),(292,1044931881714614312),(293,139103053660364),(294,138546585698328),(296,57429880105955486069825671),(297,63475837256996001871011892),(299,544992184123187241),(301,193520556818511),(302,1139528366354800704),(303,125354929758238),(307,4259943287051780640651900080055516010534780957),(308,40047537162667575893057693577821429896),(310,515044717463179285298995593348),(314,623996136670702701680601235496),(315,479170744036687511012086748975743252226077),(319,168797668231353639991157475904853425307652),(324,864777997927505945),(325,1720437186572705854),(328,544974042382540825),(337,1139528365683712054),(343,210013902258241),(344,1139543209829204127),(346,508960090045816887),(348,106114751782952),(350,132503030849576),(355,132504104607784),(356,132506789388328),(358,100616321048628),(360,128108608659496),(361,132506789404712),(363,97867541938228),(364,13577366650331427348521),(365,13577312601639481778217),(366,66528037576798),(367,12282388532),(368,72845713664078841734471825),(372,8191322758108935544991),(373,125906027847732),(375,12618536782715201241110),(376,62568921770066171340759190),(382,8560320698773867495464),(384,47833118138393),(385,12953428020),(386,104465886920854),(387,446469076742395287898642715249637266571280),(390,3579091732647842619414),(392,508960089576169534),(394,8892362092100639424552),(395,864757104991723545),(396,15302066200),(397,139092516306972),(398,123709890871416),(399,1108009767241474203),(400,12102523333613012975620),(402,12550643764),(404,16980074548),(405,16979959860),(406,14362542177),(408,12953296948),(409,100616321007668),(413,97868145918004),(415,1139536065151549495),(417,9076662876008936013876),(420,56631359037502),(428,558512880690389039),(434,135800693096500),(442,508942494772437014),(443,1107986125392363572),(445,237501424607311),(446,8301967182756440096913),(451,76473450493253093336817872),(453,25300574239),(455,16979968157),(457,1261030437598470149),(461,1085495068914720932),(465,55010552402892222672085000),(467,6913007695),(468,12101712696678088753177),(470,3578974630812603064337),(478,7181353014),(479,99143944944950097314693188),(485,117661570228358),(487,609131486839388890210349948953),(488,8080394567646874599564),(489,34156213174254879589802025),(490,1062184593820041681650153889812),(494,1139534415145738326),(496,15053020595190753755202),(500,74357719601440902302318798),(502,16980123700),(503,1134989028707237940),(505,125354527105048),(506,76473634974204079558582324),(515,1477224662806372377),(519,125908712800453),(520,423386195674996755),(521,138552894521440),(527,196819494248527),(529,732948758531360015135107252228),(530,51682885181447),(532,4058747618660606066710),(535,53330005188633),(536,127558717841460),(537,124805576818740),(540,7932955736241568268447),(542,33854018585804027250196524),(555,1085494519158989007),(557,463918594737496089),(565,4362526742),(570,1107986123714625588),(571,3800466176180469678111),(573,1787965337627672585),(578,1819630178432196649),(581,138546787385430),(586,2398261396959851085841),(587,2398355975300804952081),(595,56628540022791),(596,7933045821429597528223),(599,10201571352),(631,138551351435420),(637,34155954870277359087591444),(655,14094960851357212065870),(660,104465886683271),(661,106111194005532),(669,9335137994716412035158),(674,9335065928873150455894),(676,1044931881580167208),(678,1071984270166769830),(690,125905154768936),(691,1139537163924217958),(693,15089828501747556081668),(694,90169886793780),(696,933481146750405785069199499272),(698,125909249589421),(701,1139536064412590180),(713,4612194978515957301277),(718,62129319977047),(723,252565762797351157964002607108),(724,227056533643319),(728,67102504287595721525436558),(729,131407076245678),(733,436899747228737561),(734,1031445275040849972),(738,16979828788),(741,53331683106847),(747,5866771763054439981108),(749,262473514794756239832709087236),(774,20771479616327491572077829284180713516),(777,7932964730244871258176),(799,154488296628246),(800,1819630178902294593),(802,1823994134176776196),(803,66528037314601),(804,1842008532686258180),(805,1031424930250530868),(806,436896996973273113),(807,3800421130838347137049),(812,3318031),(813,1008912427725357108),(816,193520556793885),(821,3449113),(823,3514649),(824,3547417),(826,3350811),(832,3547423),(836,193520556802079),(838,1040432130981806132),(842,3481897),(844,3547433),(845,14352044320389790793794),(847,1783483730447679532),(848,1819512527466643500),(851,711634717661208601),(860,5111763974927156791759565879345288),(864,633901773380099974109601497140),(870,3547457),(882,3481929),(886,14942340130748496445506),(887,14610298737421724516418),(888,990907379897016372),(891,1139543212379906212),(892,2271892347914856037619194541916176),(910,3383655),(920,1612468993418453060),(924,3481969),(925,126457864577158),(938,3416445),(939,360326454774513672),(943,193520556761167),(954,210014103363639),(970,548888),(977,9076667379610442629270),(982,193522435891277),(1005,124825649622825273462874167),(1007,4169459609948045951017),(1009,122414069709916001290829830),(1016,436899745752227857),(1020,119860593524856),(1021,10920936392636995239961),(1022,824242854582845560),(1023,123709756571796),(1025,1040432131183337631),(1026,1711436585461579821),(1031,125356540371009),(1034,4888652519338559649412119413268620),(1038,210013029621815),(1057,188022595969046),(1068,1491011),(1075,4169428079253095915537),(1080,3800466176181140906009),(1086,119696643127111072944242717),(1104,80273342496888),(1115,11990775497364351410180),(1122,12101951378110745485337),(1123,175926222889001),(1130,193520556703775),(1136,1085497268072390852),(1138,7139670653093635900641845482405892),(1145,210013230915615),(1146,3468379737509561810952),(1147,3579060201952221798408),(1148,3383639),(1150,74355948493304299130699863),(1152,3383607),(1153,2287643984011888607240),(1154,292768062317428744),(1158,1071984270166614182),(1160,210014305050686),(1164,360326454774497288),(1166,3383679),(1168,5838921759),(1170,725145517147291678),(1176,3137889),(1177,508963389252026448),(1179,6308765758),(1184,3514721),(1185,2892097),(1186,508960090515578921),(1187,3579091732649453535280),(1190,53331683164191),(1191,227056735281246),(1192,210013029670967),(1194,56629211357225),(1196,57429843203460139597349006),(1198,175926222970928),(1199,4169428067157797052441),(1200,121504155836496),(1202,84122639728692),(1210,51681409089584),(1216,508963387104280624),(1219,21475369015),(1223,2629929),(1224,12101528030948404568089),(1227,188022998622278),(1230,62129319952471),(1232,3449161),(1234,436899746759098376),(1238,436899746759081992),(1239,226506979418206),(1245,508963389251788848),(1248,53331683188767),(1256,16913301625),(1257,196820165517399),(1259,436900847075991614),(1260,193521630584924),(1261,3514697),(1263,4169401060401426366472),(1267,1787965337157812228),(1274,1477242806694625348),(1284,3579082725447514095624),(1286,1261038134985170951),(1288,563003285842878534),(1291,1044961022799282309),(1294,153934379556886),(1302,6510092319),(1307,100615985537171),(1309,8855139752659871146012),(1313,175926222856209),(1320,72845455265533977341075592),(1323,968374535333118072),(1327,1139542654636687388),(1328,62128246087728),(1335,196825936879654),(1341,8892371100950437871782),(1352,1040435979809603759),(1358,8191178623676855869590),(1374,14942159953224739758086),(1381,14647012062339038109700),(1382,1612350795918270505),(1383,210013231210558),(1385,175929444278313),(1389,212945636025492529259076435972),(1390,35738289102870),(1393,9335137996365679403184),(1394,1396149973036507155),(1400,15301845112),(1404,1004420928095117432),(1409,18858123326),(1410,1477224662940590105),(1413,16913301624),(1414,968361341193584760),(1421,9298127387684947132540),(1423,14906410421716555005996),(1429,168797668150216573936684183442075429158916),(1434,120960709066900),(1436,227056064143447),(1437,21475369019),(1438,19949194611138482535448580),(1444,66522131382292),(1445,14508622630532926236950536),(1456,170437120548886),(1458,360325355262885896),(1459,14905446628855839596585),(1462,29058670651),(1464,16912416869),(1466,1333157301674344456),(1473,176481749901320),(1474,2398355975300804935697),(1480,14942340134597927993410),(1481,14610298741271156064322),(1485,1585335794821480477),(1501,7674638256168252850309),(1503,1585329197751574557),(1504,193520556818449),(1505,100616454529047),(1507,9445872513900143747292),(1511,3800466180030908203016),(1516,4169459609949858037808),(1522,120960977502356),(1534,9224480049372071608498),(1540,463918594066292761),(1542,68009715161149554038136982),(1548,1031445275040972933),(1553,1441187619047546897),(1555,74357461301979076927676551),(1556,9335137996365948010660),(1565,3210012722241009295368),(1572,210014103412791),(1573,495449291633590334),(1575,72845344589573134576918664),(1577,8120705086),(1578,8120705079),(1580,6287809447624055307756440889163798),(1581,128108541542441),(1591,8120721449),(1592,60480052535383),(1596,508960090381402120),(1597,10330568524684251570196),(1600,3210026233039891406856),(1604,16913301628),(1606,391851652568784904),(1608,15302656096),(1613,262472003526792244406432153644),(1614,59243416400319521383055493),(1615,124809335308436),(1618,8053768216),(1625,14906410421716555063337),(1636,193520556679197),(1638,596749970605233053198351302801),(1639,9076870068535266394247),(1645,292760366809817108),(1646,309519165997544756919495245870),(1652,72846488539946319787450513),(1662,227056064118871),(1673,210013633912911),(1675,188023401308247),(1681,824246153117728888),(1688,74357830281905344559308966),(1689,1013429776952729720),(1690,1013432525396369528),(1693,53332488675350),(1695,752181411314696312),(1696,62128246087688),(1697,9335178533710396661980),(1709,8523220018653901873302),(1735,9445818463007429484711),(1751,5645361291824506896504),(1753,153933305774097),(1773,15033630807),(1774,10201342039),(1776,66523205148692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2694931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x19646b83370325 0x239c00688b30b3a 0x23ac00f886b0216 0x7e2fc80491102) (w 0x8c0d982b10371 0x3445981210fca 0x11445e7806480cf 0x23ac0be878100e6)) (q (w 0x8c2fc84e91102 0x21ac00688b30216 0x12401c801f00ce 0x13a4009401f9102) (w 0x7c00688b30027 0x1c3c4a280928073 0x235c22784e90a2a 0x21ac00f88e70b3a))) (q (q (w 0x12600688b30072 0x2a2032c4e90309 0xb4c110830b0102 0x3bc07f40678c02) (w 0x3140af80a700db 0x1e0422081b10106 0xe045e085150536 0x13a467e86c30e1e)) (q (w 0x20c036815e80df 0x1c3c5e087810362 0xd2c182821f19fa 0x4bc03388d700de) (w 0x13a400f8a2d0fca 0x21ac024800d1166 0x2f3a033c0230072 0x22ca036c07308a2)))) (q (q (q (w 0xf82037c00d1672 0x56c66486610ebe 0x290a039c6c30e1e 0x5ca040cbc11286) (w 0x24742748cc90cc2 0xec44cb408380e6 0x56c39984e90a3e 0x1c6c36688f9123a)) (q (w 0x16d4039806f0106 0x19c44f88df0092 0x1be00688b3003e 0x3e2039c07d1b5d) (w 0x313c0cb407d8d72 0x3ec1e88189059e 0xdcc13440838046 0x142c03e80828137))) (q (q (w 0x256203ec01f06f2 0x4ec02080a702ce 0x1f404880951142 0x28dc039809b071e) (w 0x1f943c081bb025e 0x13a40118a2d0102 0x34459803910d6 0x7c03380490a16)) (q (w 0x8a006c06f0f8a 0x3600688c1093e 0x220200fc49f1181 0x2442011c8eb000e) (w 0xe62cc891d0fb6 0x12625c84471349 0x30a2033c0b50d8d 0x2a037cbc70bc6))))) (q (q (q (q (w 0x20542e8407388c6 0x9541678585012a 0xbd442c83d480fb 0x362fa800c8103) (w 0x20e2cf84ed0c45 0x26e5e084e10ae1 0x761df801d0dbd 0x21ea050c56711b1)) (q (w 0xef44718c49033e 0xf7443940a98ad2 0x22dc19040c5916a 0x54c00b40e1829a) (w 0x26e228809a81cb 0x3a60aa810f07b1 0xa4410183af14f5 0x23840ed839d0476))) (q (q (w 0x1a6403a85810dee 0x26a077c6050e9e 0x1c63a6894100e2 0x19c435080430c89) (w 0x18143a2871d0e9e 0x26e151886c8087 0x1bb2079c25d1105 0x33243308b9104b6)) (q (w 0x2fe22b80be81ef 0x229a07dc4d70495 0x4ec21c40c5818a 0x43e0de83bc81ff) (w 0x1892054c0a91175 0x22c208bc5a506b2 0xbc4020411f8a76 0x2b422e81d90276)))) (q (q (q (w 0x4ec1288016824f 0x5a41e880950122 0x327c2ba4091946e 0x3e4282840f02a2) (w 0x10cc61440918122 0x25600685650592 0x1712097c13708e9 0x12c03b4137801a)) (q (w 0x536006849d007a 0x165c168821d1219 0x16741ab8c4b11ae 0x34073844f09d2) (w 0xb5c473886b003e 0x4042b280950666 0x17c0fa401f801a 0x6c467e815f0d22))) (q (q (w 0x1ff4032835b0fca 0x235c03687810c96 0x19600684e901ae 0x7c080801310d6) (w 0x7b200fc8b3001a 0x220400f8095893e 0x15401e849d029a 0x34122401f801a)) (q (w 0xc542078041007b 0x149404e845702fe 0x4320a6c00d0bfe 0x50c06b82e100a2) (w 0x1a1c0f54051801a 0xe4c46380f715b6 0x55406580510f8e 0x1a644a0802d0f06)))))) (q (q (q (q (q (w 0x1c406e86cd0ce2 0x37843a7874d0716 0x236413a860500ea 0x315443680d70c06) (w 0xde447188a30a4e 0x22d4236801f0f52 0x180c13a410d801a 0x6a41568c5510da)) (q (w 0x23a4302844f05ba 0x341bc88b5021a 0x12040f480a0821b 0x1ea4326809b01ae) (w 0x340868481003e 0x1ea4100810d8916 0x87c5e1414f803e 0x3741f7837f1692))) (q (q (w 0x18143a786cd01a6 0x434240814f0136 0x546006801f0f52 0xed40aa802701c1) (w 0x19c403a89911bc2 0x18143a689db0e9e 0x26c06b80a102a2 0x149c0868481029e)) (q (w 0x34451801f0f52 0xfbc2b680168143 0x10c41248549009e 0x342b282c9058e) (w 0x2efc0d1823e81c3 0x1d344a0844f0cc2 0x104c2cc874b0e72 0x228c29385990eea)))) (q (q (q (w 0x18143a2891d0f8e 0x38447488b50662 0x43600680a11106 0xb44047820d05f9) (w 0x53e00685650a4a 0x434436860302c1 0x220c070814f11b2 0x38600688b50142)) (q (w 0x238c45181490a55 0x220c3d48413001a 0x38400f88b50142 0x7f41758b1a81c3) (w 0x384436860305be 0x340508883116a 0x220c240801881c3 0x6600680e10142))) (q (q (w 0x261c050c3ed0f25 0x34302874f0d9a 0x171413b878481c3 0x1e543cd828b159e) (w 0x1e4c1ab87a50f42 0x12c3cc849b001a 0x1d1448e874f0d9a 0x436302874d1282)) (q (w 0x24742cc81a304cd 0x1ce43a689410e8a 0x620a8c44f0e96 0x34a070c01f01c2) (w 0x3843c880b30456 0x64025801f0f32 0x185c5fe40e1801a 0x14cc03480b10302))))) (q (q (q (q (w 0x11ec19040b1811e 0x1a6c37783af0da2 0x332407180df0932 0x1a430987310cc2) (w 0x1c744ed89410102 0x10bc3a2874d0fa2 0x21ec43c88750c0a 0x11b42938c550636)) (q (w 0x53424d82f510b2 0xfb41d5839d0bba 0x160400882c91852 0x720adc00d0aca) (w 0x38c06f84ed0bb6 0x2040a8866105ba 0x113c2e287b5177e 0xbd442c804b10fe))) (q (q (w 0x18143a6894113b6 0x149c0df83ed001a 0x34302874b0e72 0x5461f68874803b) (w 0x56c00e849b001a 0x7662a80e10032 0x56e00681ad06ed 0xaf410d807902e1)) (q (w 0x6c0744079801a 0x1bbc33a847b02c6 0xd44664866107c2 0x1d3c338838b18a6) (w 0x215c3a6894113b6 0x1cc403c80170192 0x1d343b9871d13b6 0x217c30280710e8a)))) (q (q (q (w 0x56c42c88630f66 0xeac09b83ed01ce 0x30a400885dd073a 0x126c2c082c9029a) (w 0x3423685650096 0xbac07a80168023 0x3416f80b301a6 0x1ecc07b86408037)) (q (w 0x1b3443488590b8a 0x343a689410e9e 0x1c424d885e80e3 0xfb442b40718c0a) (w 0x43c008801b00e2 0x340708019003a 0x7c2a284a08023 0xbd400c804b0022))) (q (q (w 0x314c5e18b48803b 0x97407380dd0432 0x7404d83ed01a6 0x3400c80e10022) (w 0x17fc1fa80be8023 0x1a4072401d801a 0x72a05fc46d0756 0x3c414380370182)) (q (w 0x1cec00b8089045e 0xba40b2802100b2 0x180c23683ab00d2 0xb7c07f813b0286) (w 0x29bc2544021801a 0x80c0108b3501f6 0xb7c236832b01fe 0x3430287450e3a))))))) (q (q (q (q (q (q (w 0x1e7c12b80a0806f 0x1e7a02cc00d003a 0x18143a2871d159a 0xc2050c0590f4a) (w 0x23cc3c380bf00d2 0x11b41ce89f5075e 0xc7c0ba40318bfe 0x326227896080d3)) (q (w 0x54c0ce850100d1 0x6d402380a70282 0x3d411588d50f0e 0x4d409c80c9166a) (w 0x2842ff85250062 0x434119844f0ece 0x1a6423680590f4a 0x276c3a2891d0e9e))) (q (q (w 0x1d2c39c874d1282 0xfb2018c00d0c0a 0x3dc2424047801a 0x1e1c01b81050f0a) (w 0x1e5402387930716 0x1d3c366850b0f42 0x1e7c302874d1282 0x34018879101ae)) (q (w 0xc600f80110032 0x7c018849b0f35 0x11410587be8063 0x378450e81490b8a) (w 0x19c4637804b055e 0x1d1448e874f0d32 0x1ed202cc00d0c0a 0x3443d85c50292)))) (q (q (q (w 0x31bc293805907da 0xdc0164059801a 0x64077850b003e 0xc46f080dd06f2) (w 0x314a034c00d0022 0x31bc07b88c7024a 0x1d3c366874d1282 0x17143d940a18c0a)) (q (w 0x8409a40c9801a 0xb4034832b0f7e 0xde41c580a10192 0x164087850b0c0a) (w 0x64008803101de 0xa034c00d003e 0xe006817701b6 0xc3da839311c9))) (q (q (w 0x44c59a839d0522 0x287425880dd0196 0x31bc27886891bc2 0x24743a786990ce2) (w 0x18143a689410e8a 0x378406e80368007 0x215c43c80030fa2 0x1a407780590a16)) (q (w 0x3bc02c8047021e 0x640088031003e 0x25742e28a3a8007 0x31bc0a4831b001a) (w 0x1ce40df874f0d9a 0xde00686050e96 0x28430183cf14bd 0x1ce40df846d00e2))))) (q (q (q (q (w 0x3401b86050e96 0x215c30183ce80b3 0x1641f6846d10fe 0x64001800d006e) (w 0x10a001c0110062 0x1eec1c988c71676 0x37840aa80cb026e 0x19c43668c6f00ea)) (q (w 0x3bc45c86050e9e 0x22e408b81510936 0xc054849b01de 0xc43028745123a) (w 0x3400c804b0022 0xde24d88748063 0x1b3424d8ad3117d 0xde01b86050e9e))) (q (q (w 0xdc24d800d0cb5 0xe01880110006 0xc6285801f0942 0x229c0628647023d) (w 0x12c00880030062 0x4647580038032 0x6624080031949 0x2b3c66480eb0ddd)) (q (w 0x38c48e866b1282 0x1b0c36386cb01be 0x4dc3e2837f00ba 0xd5c0a688d70692) (w 0x216446f888111ce 0xc600d886b0036 0x38c25d81191655 0x139402e819108d6)))) (q (q (q (w 0xde46b8599038a 0xc442da88df0bfe 0x17143e2844f06ae 0x237c01b4043801a) (w 0x1f1422783570622 0x220401885b50b8a 0x6c42c801910d6 0xde00680030022)) (q (w 0xdc29282d10161 0xd5c4a687e50086 0x21ac42c856508da 0xc422788810036) (w 0x3400180110032 0x25c006801107da 0x263c02240318006 0x1f1402e8037930e))) (q (q (w 0x82c1ab89030b8a 0x1d444f88df0a4e 0x7446b80191102 0x3401880030022) (w 0x342e280108087 0x1984664819480b3 0x19c4365871b06f6 0xd2413f40698cde)) (q (w 0x13c41ad811313ae 0x186c06c84a880e3 0x3fc23f828701f6 0x39c03887e50042) (w 0x55c50e80dd0656 0x1643e280690726 0x235c021886b05be 0x11b400f8581003a)))))) (q (q (q (q (q (w 0x1d444f88df0022 0x64440850b0062 0x65200ec00d0006 0x2f6439f84bb0d9a) (w 0x166416d84ed09ca 0x10e22782ad039e 0x25743ef817b0d91 0x35c435805986ae)) (q (w 0x10c46b85ff0a4a 0x227c46f85c50f8a 0x113c44082ad00ea 0x4400e800d11ce) (w 0x25c00c80310006 0x3400883ed0006 0xaf400a88a08023 0xbac073832901ea))) (q (q (w 0x239c16f80d30592 0x1594438859d10d6 0x2bc4734015801a 0x235c06b86f710d6) (w 0x342b284e9002a 0x18ac164806e802b 0x2a7200cc00d0aca 0x6dc17580e71a46)) (q (w 0x13dc43587e505be 0x267422d878109c2 0x6447388d710ce 0x21aa00cc00d09a2) (w 0x47400680d708d6 0x230400c80d710d6 0x22cc00f87a7002a 0x3400188eb0022)))) (q (q (q (w 0x24da00ac0031102 0x19c446387e3024a 0x104443e871b0d9a 0x237c27484250262) (w 0x7c1964019913e 0x19c1c2401d8022 0x17542aa829b11ae 0x103c22c85ad070e)) (q (w 0x39c2f286070d82 0x149c2c0862b1a86 0x22cc00f87a7113e 0x134400a88810022) (w 0xc475801d1182 0x1b1c569401d801a 0x35c46b8031816a 0x34156889f0a4e))) (q (q (w 0x1d400888b30746 0x239c156801f0f4e 0xc4408015003a 0x47406b886a802b) (w 0x13a42ce830d11ae 0x128200ec00d089e 0x7c4758015000e 0x1e62001c0110006)) (q (w 0x12ba008c00d00ee 0x460018011093a 0xc00985f11101 0x127c25740138022) (w 0x1204001801303da 0x15425740118022 0x4600680030022 0x175a009c5f10005))))) (q (q (q (q (w 0x6040c64015801a 0x23c1068532803f 0x1594001860f05a2 0x7ec50b4043801a) (w 0x1fc64e4067801a 0x10403c80170756 0x3c419281ab00fa 0x341648565020a)) (q (w 0xf84071864880df 0x1de006833080e3 0x36cc59e80270759 0x4543f2806f0f02) (w 0x1f141ab82f510b2 0x4c0a688d7094e 0xd5c56e800d0022 0x33a037c3571606))) (q (q (w 0x1bc25e805d01c6 0x216430783790c6a 0xc00888df05ea 0x21202ec0131182) (w 0xa3c5868af90b62 0x21c12c836f0012 0x75c12484310a92 0x1744408077058e)) (q (w 0x23040a582f50006 0xb241cd80130022 0x239c006814d0aca 0x2db40f840098026) (w 0x24442bc84e50eca 0x235c05e89811266 0x176227831111be 0x149416880bf05f9)))) (q (q (q (w 0x164c3e280f100ba 0x21642e583570fca 0x24227800305ea 0x17600680131182) (w 0x24442dc84e50c19 0x21642cc89331a26 0x247439c880505ea 0x1c4438787150eaa)) (q (w 0x1f1446b84bd0452 0x1744408077029e 0x230400485b5089e 0x4c46f80030c1e) (w 0x2600988b30936 0x922000c00d0001 0xb1c21885491a7e 0x342b280010592))) (q (q (w 0x2408e8adc80bb 0x10a037c3570022 0x17c10740438a4a 0x199c37081550752) (w 0xed432782030072 0x239c021811d11ae 0x24037888100ba 0x3400885650026)) (q (w 0x240c01b81568013 0xbd442c820b1606 0xde006835700ea 0x363c450852d0001) (w 0x1042d58d31199e 0x3e4218803d17ca 0x17fc04e8555028a 0xdc46b852508ae)))))))) (q (q (q (q (q (q (q (w 0xc30785270c6a 0xde4009849b020a 0xde00680110012 0xdc01cc0771101) (w 0x16201bc0130f8a 0x17fc156844f00ea 0x444af88d70a4a 0x230401b88e70012)) (q (w 0x1f1401c80130936 0xcc444040378026 0x1eb45c98b9a8073 0x11456586971282) (w 0xbd442c81570726 0xf6006820b00ea 0x99422886a9056d 0x1fec11e851701ee))) (q (q (w 0x247434a871b03aa 0x2164333866d0ce2 0x10e105807505ea 0x1d4021803d02a9) (w 0xc2938955097a 0x4c008803711be 0x1a1c211403d8012 0xee40138abd0d32)) (q (w 0x31e450489ad0e36 0x82c01e844f13b2 0x1d417a88590a4e 0xc25e80110012) (w 0x5a013c00d006e 0x309c24c8129003e 0x5140338501161a 0x17fc292846d0aaa)))) (q (q (q (w 0x20c2d3401f801a 0x38c338891d141a 0x277c38d870f01be 0x7c47389d918f2) (w 0x1d417a8859010e 0x12f400881770012 0x9c46b80370006 0x22cc04b80131166)) (q (w 0xf142a6401f8026 0x7a013c089009e 0xde008814b1bba 0x3b433385970b51) (w 0xf61ab811d02aa 0x11fc029852d19d1 0x155408285df06ca 0x29441164043801a))) (q (q (w 0xfa466780270a96 0x9c2d58052804f 0x6bc3c084650086 0x32041ab87e5092e) (w 0x47403a814b05ea 0x14942aa806709a6 0x235c01b88c10902 0x24008801f1812)) (q (w 0x4c01c800d0026 0x4740cc4027801a 0x7c013803911ce 0x3400980090022) (w 0xde25e85ba804f 0x1f9401b81dd1181 0x155401e88811242 0x302446b80270f8a))))) (q (q (q (q (w 0x440048075003e 0xde00680130006 0x316201cc3631875 0x7da01ec2f510b2) (w 0x1f944408b650882 0x230400283750072 0x1ce41198781003a 0x1a54372803711ce)) (q (w 0x2403a81550cda 0x4c008801f023a 0x18342dc4043801a 0xebc21f85970c4a) (w 0xbd442c875705b2 0x19b439c8667123a 0x2d2a022c07502aa 0x38c014803d054a))) (q (q (w 0x2b402284490bb6 0xe743ff8d330016 0x210c11987810086 0x23e434a86e50e72) (w 0x554333866d1202 0x237c17a88590a4e 0x1469a8d41023a 0x230403a80390fca)) (q (w 0xdc4738003003a 0x2400f80270f8a 0x121a005c0130022 0xd7466e85b90c42) (w 0x81417a885905f6 0x47442180751a82 0x1345b081a4807b 0x34d401e844104da)))) (q (q (q (w 0x8cc3c080a7000a 0x23e434a86e50e72 0x2284333866d1202 0x37407a810718f6) (w 0x7446089250016 0xdd403a80390fca 0x24001803711ce 0x4400f811d004e)) (q (w 0x4ba004c00d0026 0x2e00686030202 0x924096818f0a51 0xae41234011843e) (w 0x15940e4806b0a52 0x34a00ec00d043e 0x40400588b300ca 0x2443580551102))) (q (q (w 0x2c04a800d0026 0x4c3d3800910d6 0x22c0c781c6803f 0xb2444088e702f2) (w 0x22841da8011003a 0x6c00082eb1166 0x35c46b82df0aca 0x7c009800910d6)) (q (w 0x94c3f84001801a 0x14401082250f02 0xc940208a2d0fca 0x7c23680010296) (w 0xc24d88c106f2 0x21ac16f81e701ae 0x3408280090026 0x16ca008c0130f8a)))))) (q (q (q (q (q (w 0x1614167809f0266 0xb7c06b822f01fe 0x1104277800d0c06 0x42c01f83b9134a) (w 0x1f943c080df15b6 0x1fc40ab8393143a 0x5dc25e8069145a 0x237c30786350022)) (q (w 0x235c0008075113e 0xde400f846d01ae 0x21ac459849b1182 0x3400180130012) (w 0x26ea008c01311ce 0x235c0008011055a 0x22cc24d88c101ae 0x34009800910d6))) (q (q (w 0x1e8c1758a568023 0x180c00888810606 0x4c43582df1166 0x85a008c00d0012) (w 0x24409d81270586 0x6ac08281e7002a 0x40c2cb87c50216 0x13a4638801911ea)) (q (w 0x23dc3f2850b0902 0x21ac06b88d7076a 0x403a80110012 0x560068013003e) (w 0x113c012856b0ead 0x5447382ad09f6 0x28440e0804907c2 0x1d444f88df0006)))) (q (q (q (w 0x441da801f0002 0x4c43580d711ae 0x16f200ac00d0012 0x134c60680b90256) (w 0x6e0068005035e 0x6c085863f02a9 0x1409d8d3500a6 0x1d406b88d703ce)) (q (w 0x21ac00f80110002 0x4c00a88c10012 0x5b43fc401b801a 0x34d40db81a106fa) (w 0x12fc1fe8610803b 0x13d427986f90eaa 0x55447a87570cd2 0x4ec00e80408043))) (q (q (w 0x4ac60c8088803b 0x29c05680c7063a 0x74167802b04e6 0x4c4358005199a) (w 0x119400f814b0012 0xe844c84005836e 0x191468b841f060e 0x2d9c47c871d0dca)) (q (w 0x2464333866d06a2 0x3740ab890519b6 0x42c088811b000a 0x1f1406887810042) (w 0x149c64687e50036 0x1d444f88df0006 0x441da801f0002 0x2443580d711ae))))) (q (q (q (q (w 0x16d400980151182 0xab40184005801a 0x227c293800511ce 0x21ac06b88d70002) (w 0x7c00980110012 0x1c40ae4005801a 0x284402480630822 0x1d425e84e9074e)) (q (w 0x32343f24015876a 0x78a00dc00d03ba 0xfe42ed802916ea 0x1f944c88b051a46) (w 0x13cc27b86910dc2 0x239c4ce8d4103f2 0x149c00a88c10036 0x1d444f88df0006))) (q (q (w 0x441da801f0002 0xcc43e280d711ae 0xb7c002888105d6 0x34004801310d6) (w 0x250407b8cb28003 0x3412640038d9a 0x2600682d6800b 0x41a008c00d01e9)) (q (w 0x3416f4013801a 0x6e0068964802b 0x39a00ec00d0675 0x3411b401f801a) (w 0x96006868c8043 0x1bc2013c00d028d 0x341a14029801a 0xc600682cc8057)))) (q (q (q (w 0x77201bc00d01f9 0x3402d4039801a 0xfe0068054807b 0x7ca016c00d0059) (w 0x341954041801a 0x11600680b28087 0x1ca006c00d0131 0xf2024c0c108ba)) (q (w 0x17cc440403d88ba 0x127418c404d90ee 0x13e00080d50002 0x4028c5f115e1) (w 0x15600089d080a7 0x2bc202cc001101d 0x4dc475405b8002 0x38c07580cc80bb))) (q (q (w 0x17e4a080811992 0x2b9402f805d0f89 0x1b1c36589010cd6 0xd5c02d89870d86) (w 0x216402c886b11be 0x3244000804d009e 0x2c1f9404d8002 0x28b412f404f8002)) (q (w 0x4c00b40598002 0x84022802b0022 0x40a18603009e 0x104004404f80b2) (w 0x4401540098026 0x1140048a57002e 0x13c00587a70042 0x402680150c06))))))) (q (q (q (q (q (q (w 0xc1410c801e8027 0x352020c0430276 0xaa009c0010026 0x2400b8011027a) (w 0x463018015008a 0x4e00080131921 0x2c00880210f25 0x134009887510e6)) (q (w 0x184052400b8002 0x2072008c0bb016e 0x152009c5151262 0x2c2a00bc00b008e) (w 0x2c02380170002 0x1602580048017 0x28a00bc001119a 0xa0410883e10d02))) (q (q (w 0xd2422887050852 0x270417783b508ee 0x13a424084b50976 0x1f1446f82f510b2) (w 0x1f94090888106ae 0x1f940908d3b0016 0x86005804b026e 0x15c0d88a51003d)) (q (w 0x14545e084410f02 0x12c0108cfd0e1e 0x1e9c000800b09d2 0x17dc00580370096) (w 0x239a010c00b002e 0x160058021000a 0x21dc44085f701e5 0x2c240800510e2)))) (q (q (q (w 0x3c00f40058002 0x10f420c83ca801f 0x8742d582a70a9a 0x4c625894704f2) (w 0x1ec3c08451003e 0xd5c169800f00ae 0x1204025888111ae 0x4005800509d2)) (q (w 0x2c01b804b0f4e 0x1402588e6800b 0x5c2fb800b006e 0x193407940058016) (w 0x1418b85f10902 0x12c01b40058016 0x235c1ad8184801f 0x7c02080250fca))) (q (q (w 0x1e9c435800d0186 0x13a401b800f1102 0x1602980050016 0x2c240814b0941) (w 0x1d8a002c005001b 0x1f144a887650006 0x12c46f84e9026e 0xa4c47e40038016)) (q (w 0xa45f285df0092 0x3ea007c2c3002a 0x316c3c0800f007a 0x12c00f853900da) (w 0x66c4e0400f8002 0x9454887e502b2 0xbc00788d71006 0x7c0ff803b006a))))) (q (q (q (q (w 0x21ac00a8031003a 0x22043d3801b0006 0x1e5401b804b11ce 0x4005800509d2) (w 0x160008c888007 0x3e440804b1105 0xe029800d0005 0x21aa006c0330f4d)) (q (w 0xfc6ed40138136 0xe0058003002f 0x6e005800f056a 0x4466857b119d) (w 0x19843768640803b 0x85422686c30e1e 0x862748933129e 0x8446b8093135d))) (q (q (w 0x4dc44f88df0f8a 0xc27480050096 0x120400d8013001e 0x9c4ba40138016) (w 0xdc025859d11ae 0x6e15684e9001a 0x12c09b80190f89 0x3c009801b000a)) (q (w 0x5c029800b0006 0x42400540038016 0x126c45440038006 0x72002c0010006) (w 0x23342f880050902 0x2e2f980058002 0x2c459849b0005 0x4e00588e6801f)))) (q (q (q (w 0x1e9c00bc49f0005 0x348c02040198016 0x5400486a70037 0x1c440833f10d6) (w 0x4240800311d6 0x3c00c800b00a6 0x2dc4000833e803b 0x21ac24080050006)) (q (w 0x2dc2010c00f0016 0x140018289000e 0x1e00c800b001e 0x177c46b88c508fd) (w 0x42c4d0830f1ab6 0x125c363820301ba 0x546118209170a 0x4fc62d402586e6))) (q (q (w 0x29445dd8ae30112 0x6dc16180ab199a 0xdcc09b801508ca 0x79424a40278002) (w 0x1a7c09289e7157a 0x263c463402986a2 0x1094014402b83be 0xa6002800f0822)) (q (w 0x23420381ef0021 0x13d464d844b073e 0xac09286590052 0x1e04155802506a2) (w 0x4dc13c87c5004e 0x237c00784d1003e 0x22040c5814b113e 0x8400180070072)))))) (q (q (q (w 0x640058075000a 0x2c0028b71003a 0xc0400740058026 0x54004801b0fca) (w 0x5c00680230042 0x3c005800311d6 0x1b342bb8b1e800f 0x1c9411883d30dda)) (q (w 0x26744e983b509e6 0x233444f88df0b32 0x8c00382ad14c2 0x3c001800b000a) (w 0x48c00740098002 0x2b4c5c18d5a8023 0x8400a8005003e 0x2446b8011005a))) (q (w 0x3400382ad00ea 0xc4758023002e 0x2c010800f000a 0x100a2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h16 h28 h36 h44 h52 h58 h59 h63 h64 h92 h94 h106 h108 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2694931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R u1 Z3 1),(R u1 Z3 1)⟩,Z934,(R u37 Z1911 37),(R u121 Z3040 121)⟩,⟨⟨Z181,(R Z4076 u124 124),Z181,Z181⟩,(R u21 Z1142 21),Z2170,Z3467⟩,⟨(R u106 Z501 106),Z1384,Z2421,Z3721⟩,⟨Z698,(R (R (R Z1630 u16 16) u30 30) u64 64),Z2790,(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R u37 Z1969 37),(R u63 Z3231 63)⟩,⟨⟨Z300,(R Z4098 u124 124),Z300,Z300⟩,Z1191,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3524⟩,⟨Z531,(R u85 Z1493 85),(R u108 Z2479 108),Z3789⟩,⟨Z773,(R u36 Z1725 36),(R u63 Z2815 63),Z3934⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4036,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1018,Z2011,Z3322⟩,⟨⟨Z402,(R Z4138 u124 124),Z402,Z402⟩,Z1217,(R Z2350 u42 42),Z3613⟩,⟨Z556,(R u94 Z1546 94),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3848⟩,⟨Z819,Z1808,Z2888,Z3956⟩⟩,⟨⟨⟨Z146,Z4057,Z146,Z146⟩,(R u85 (R Z1075 u69 69) 85),Z2052,Z3417⟩,⟨⟨Z462,(R Z4157 u124 124),Z462,Z462⟩,(R u121 Z1268 121),Z2382,Z3652⟩,⟨Z618,(R u63 Z1571 63),(R (R Z2698 u100 100) u124 124),Z3884⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R u101 Z1934 101),(R u121 Z3138 121)⟩,⟨⟨(R Z191 u100 100),Z4085,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1157 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3496⟩,⟨Z506,(R Z1390 u92 92),(R Z2434 u127 127),Z3746⟩,⟨Z719,(R u94 Z1646 94),Z2794,Z3920⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4021,(R u1 Z45 1),(R u1 Z45 1)⟩,Z981,Z1983,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z332,Z4125,Z332,Z332⟩,Z1197,(R u101 Z2311 101),Z3550⟩,⟨Z541,(R u94 Z1532 94),Z2577,Z3817⟩,⟨Z804,(R u106 Z1756 106),Z2838,Z3938⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1037 u92 92),(R u36 Z2023 36),Z3327⟩,⟨⟨Z406,Z4143,Z406,Z406⟩,Z1221,(R u106 Z2361 106),Z3617⟩,⟨Z564,(R u94 Z1551 94),Z2641,Z3861⟩,⟨Z825,(R Z1812 u100 100),Z2898,Z3961⟩⟩,⟨⟨⟨Z155,Z4061,Z155,Z155⟩,(R u85 Z1103 85),(R Z2059 u100 100),Z3433⟩,⟨⟨Z476,Z4163,Z476,Z476⟩,(R u121 Z1280 121),(R u63 Z2388 63),Z3660⟩,⟨Z648,Z1582,(R u37 (R u21 Z2716 21) 37),Z3896⟩,⟨Z906,(R u101 Z1892 101),(R u121 Z2942 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,Z956,(R u101 Z1939 101),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨Z284,Z4089,Z284,Z284⟩,(R u85 Z1168 85),(R u108 Z2203 108),Z3508⟩,⟨Z516,Z1447,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3759⟩,⟨(R Z749 u16 16),(R u37 (R u1 Z1666 1) 37),Z2799,Z3924⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,Z988,(R u101 Z1988 101),Z3310⟩,⟨⟨Z346,Z4129,Z346,Z346⟩,Z1202,Z2329,Z3568⟩,⟨Z545,(R u94 Z1538 94),(R Z2589 u122 122),Z3824⟩,⟨Z808,(R u36 Z1770 36),(R Z2856 u127 127),Z3944⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1041 u92 92),(R u36 Z2029 36),Z3337⟩,⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1225,(R u106 Z2367 106),Z3632⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u63 Z1557 63),Z2645,Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1822 36),Z2907,Z3966⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4066,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1109 85),(R u121 (R u106 Z2100 106) 121),Z3439⟩,⟨Z491,(R u94 Z1331 94),(R u63 Z2392 63),Z3666⟩,⟨(R Z665 u69 69),Z1591,(R u101 (R u85 Z2746 85) 101),Z3901⟩,⟨Z922,(R u101 Z1898 101),(R u58 (R u57 Z2947 57) 58),Z3985⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4011 u124 124),Z35,Z35⟩,Z967,Z1958,(R u94 Z3199 94)⟩,⟨⟨Z289,Z4094,Z289,Z289⟩,Z1180,Z2222,Z3515⟩,⟨Z520,(R u94 (R u85 Z1482 85) 94),(R u108 Z2466 108),Z3763⟩,⟨Z763,(R u101 (R u65 Z1703 65) 101),(R u63 Z2811 63),Z3930⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4031 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1998 101),Z3317⟩,⟨⟨(R Z378 u16 16),Z4134,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1213,Z2343,Z3575⟩,⟨Z550,(R u94 Z1542 94),Z2594,Z3829⟩,⟨Z813,(R u36 Z1775 36),(R (R Z2880 u52 52) u64 64),Z3951⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),Z2045,Z3388⟩,⟨⟨(R u65 Z449 65),Z4152,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1229,(R u106 Z2373 106),Z3644⟩,⟨(R u108 Z598 108),(R u63 Z1562 63),Z2680,Z3879⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2911,Z3972⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,Z1129,(R u106 Z2152 106),Z3452⟩,⟨Z497,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2409,Z3689⟩,⟨(R (R Z692 u16 16) u30 30),Z1606,Z2767,Z3908⟩,⟨Z927,(R u37 Z1906 37),(R u58 (R u57 Z2953 57) 58),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,(R u37 Z1913 37),(R u121 Z3041 121)⟩,⟨⟨Z184,Z4077,Z184,Z184⟩,(R u21 Z1143 21),Z2188,Z3488⟩,⟨(R u106 Z503 106),Z1387,Z2426,Z3722⟩,⟨(R u94 Z703 94),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2791,Z3916⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4018,(R u1 Z41 1),(R u1 Z41 1)⟩,Z972,(R u37 Z1970 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4099,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1193,Z2276,Z3525⟩,⟨Z532,(R u94 Z1527 94),Z2485,Z3791⟩,⟨Z774,(R u36 Z1728 36),(R u63 Z2823 63),Z3935⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1028,(R u36 Z2016 36),Z3323⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,Z1218,(R Z2354 u42 42),Z3614⟩,⟨Z557,(R u94 Z1547 94),(R (R Z2619 u52 52) u59 59),Z3854⟩,⟨Z820,Z1809,Z2889,Z3957⟩⟩,⟨⟨⟨Z149,Z4058,Z149,Z149⟩,Z1076,Z2053,Z3427⟩,⟨⟨Z470,Z4158,Z470,Z470⟩,(R u121 Z1271 121),Z2383,Z3654⟩,⟨(R Z644 u5 5),(R u63 Z1572 63),(R (R Z2699 u100 100) u124 124),Z3885⟩,⟨Z898,(R u101 Z1889 101),(R u121 Z2939 121),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R u101 Z1935 101),(R u121 Z3150 121)⟩,⟨⟨Z247,Z4086,Z247,Z247⟩,(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3500⟩,⟨Z512,(R Z1391 u92 92),Z2435,Z3747⟩,⟨Z724,(R u94 Z1648 94),Z2796,Z3921⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,Z982,(R u101 Z1985 101),Z3304⟩,⟨⟨Z334,Z4126,Z334,Z334⟩,Z1199,(R u101 Z2317 101),Z3563⟩,⟨Z542,(R u94 Z1533 94),Z2583,Z3820⟩,⟨Z805,(R u106 Z1758 106),Z2839,Z3940⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u36 Z2024 36),Z3328⟩,⟨⟨(R u1 Z408 1),Z4144,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1222,(R u106 Z2362 106),Z3618⟩,⟨Z565,Z1553,Z2642,Z3862⟩,⟨Z829,(R Z1813 u100 100),Z2901,Z3962⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4062 u124 124),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u94 (R u85 Z1104 85) 94),(R Z2060 u100 100),Z3434⟩,⟨⟨(R Z484 u42 42),(R Z4165 u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1288,Z2389,Z3661⟩,⟨Z657,Z1584,(R u101 (R u85 Z2736 85) 101),Z3897⟩,⟨Z908,(R u101 Z1894 101),(R u121 Z2943 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,Z957,(R u101 Z1940 101),(R u94 Z3188 94)⟩,⟨⟨Z286,Z4090,Z286,Z286⟩,(R u85 Z1169 85),(R u108 Z2204 108),Z3510⟩,⟨Z517,(R u21 Z1461 21),(R (R Z2459 u16 16) u64 64),Z3760⟩,⟨Z752,(R u37 (R u1 Z1672 1) 37),Z2802,Z3925⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4028,(R u65 Z66 65),(R u65 Z66 65)⟩,Z989,(R u101 Z1995 101),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R Z349 u69 69),(R Z4130 u124 124),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1203,Z2332,Z3569⟩,⟨Z546,(R u94 Z1539 94),(R Z2591 u122 122),Z3825⟩,⟨Z809,(R u36 Z1771 36),(R Z2858 u127 127),Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4047 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2030 36),Z3339⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1226,(R u106 Z2368 106),Z3635⟩,⟨(R (R Z589 u28 28) u44 44),Z1558,Z2646,Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1825 36),Z2908,Z3967⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4069,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u94 (R u85 Z1110 85) 94),(R u121 Z2102 121),Z3447⟩,⟨(R u106 Z492 106),(R (R Z1338 u92 92) u122 122),(R u63 Z2394 63),Z3668⟩,⟨(R Z668 u69 69),Z1596,Z2753,Z3902⟩,⟨Z923,(R u101 Z1901 101),(R u58 (R u57 Z2948 57) 58),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4012 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z968,(R u37 Z1959 37),(R u94 Z3200 94)⟩,⟨⟨(R Z294 u69 69),Z4095,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1182,(R u108 (R u106 Z2250 106) 108),Z3517⟩,⟨Z521,(R u85 Z1487 85),(R u108 Z2467 108),Z3764⟩,⟨Z768,(R u101 (R u65 Z1704 65) 101),Z2812,Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1999 101),Z3318⟩,⟨⟨(R Z379 u16 16),Z4135,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1214,Z2344,Z3577⟩,⟨Z551,(R u94 Z1543 94),Z2613,Z3830⟩,⟨Z814,Z1782,(R (R Z2881 u52 52) u64 64),Z3952⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),Z2046,Z3390⟩,⟨⟨Z455,Z4154,Z455,Z455⟩,Z1230,(R u106 Z2374 106),Z3645⟩,⟨(R u108 Z600 108),(R u63 Z1563 63),Z2686,Z3880⟩,⟨Z883,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2935 121),Z3973⟩⟩,⟨⟨⟨Z175,Z4073,Z175,Z175⟩,(R u21 Z1130 21),(R u108 (R u106 Z2154 106) 108),Z3454⟩,⟨(R u106 Z498 106),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2412,Z3690⟩,⟨(R Z693 u16 16),(R (R (R Z1627 u16 16) u28 28) u30 30),Z2768,Z3909⟩,⟨Z929,(R u37 Z1907 37),(R u58 (R u57 Z2955 57) 58),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,Z941,(R u101 Z1932 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z189 u100 100),Z4083,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1144 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3491⟩,⟨(R u106 Z504 106),(R Z1388 u92 92),(R Z2429 u127 127),Z3724⟩,⟨(R u94 Z705 94),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2792,Z3918⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4019,(R u1 Z43 1),(R u1 Z43 1)⟩,Z979,(R u37 Z1971 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z326 u5 5),Z4100,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1195,(R u37 Z2278 37),Z3545⟩,⟨Z538,(R u94 Z1529 94),(R u121 Z2516 121),Z3792⟩,⟨Z775,(R Z1737 u42 42),(R u63 Z2824 63),Z3936⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1031,(R u36 Z2017 36),Z3325⟩,⟨⟨Z404,Z4141,Z404,Z404⟩,Z1219,(R u106 Z2356 106),Z3615⟩,⟨Z558,(R u94 Z1548 94),Z2630,Z3858⟩,⟨Z822,Z1810,Z2890,(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4059,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1077 21),Z2057,Z3428⟩,⟨⟨Z471,Z4159,Z471,Z471⟩,(R u121 Z1274 121),(R u63 Z2385 63),Z3656⟩,⟨Z645,(R u63 Z1573 63),Z2700,Z3886⟩,⟨Z899,(R u101 Z1890 101),(R u121 Z2940 121),(R Z3978 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,(R u101 Z1937 101),(R Z3155 u127 127)⟩,⟨⟨Z262,Z4087,Z262,Z262⟩,(R u85 Z1166 85),(R (R Z2196 u41 41) u59 59),Z3501⟩,⟨Z513,(R Z1392 u92 92),Z2437,Z3756⟩,⟨(R Z746 u16 16),(R Z1657 u92 92),Z2797,Z3922⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,Z983,(R u101 Z1986 101),Z3305⟩,⟨⟨Z335,Z4127,Z335,Z335⟩,Z1200,(R u101 Z2322 101),Z3564⟩,⟨Z543,(R u94 Z1536 94),Z2586,Z3821⟩,⟨Z806,(R Z1761 u100 100),Z2842,Z3942⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1039 u92 92),Z2025,Z3333⟩,⟨⟨(R u1 Z411 1),(R Z4145 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1223,Z2365,Z3619⟩,⟨Z567,Z1554,Z2643,Z3863⟩,⟨Z830,(R Z1814 u100 100),Z2902,Z3963⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4063,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1105 85),(R u121 (R u106 Z2093 106) 121),Z3436⟩,⟨Z488,(R (R (R Z1309 u25 25) u28 28) u30 30),(R u63 Z2390 63),Z3663⟩,⟨Z660,Z1585,(R u101 (R u85 Z2742 85) 101),Z3898⟩,⟨Z920,(R u101 Z1895 101),(R u121 Z2944 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,(R u101 Z1941 101),Z3192⟩,⟨⟨Z287,Z4092,Z287,Z287⟩,(R u85 Z1170 85),(R u108 Z2205 108),Z3512⟩,⟨Z518,(R u94 (R u85 Z1475 85) 94),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3761⟩,⟨Z755,(R u101 (R u65 Z1692 65) 101),Z2803,Z3926⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,Z990,(R u101 Z1996 101),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z353,Z4131,Z353,Z353⟩,Z1205,Z2333,Z3570⟩,⟨Z547,(R u94 Z1540 94),(R Z2592 u122 122),Z3826⟩,⟨Z811,(R u36 Z1773 36),Z2859,Z3946⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),Z2031,Z3341⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1227,Z2370,Z3639⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1559,Z2674,Z3874⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2909,Z3968⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4070,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u94 (R u85 Z1111 85) 94),(R u121 Z2106 121),Z3449⟩,⟨(R u106 Z495 106),Z1341,(R u63 Z2399 63),Z3670⟩,⟨(R Z669 u69 69),(R Z1601 u127 127),Z2765,Z3903⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2950 57) 58),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4013,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u37 Z1960 37),(R u94 Z3204 94)⟩,⟨⟨(R Z297 u69 69),Z4096,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1187,(R u108 (R u106 Z2253 106) 108),Z3519⟩,⟨Z522,(R u85 Z1488 85),Z2469,Z3784⟩,⟨Z771,Z1712,Z2813,Z3932⟩⟩,⟨⟨⟨Z87,Z4034,Z87,Z87⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z2000 101),Z3319⟩,⟨⟨Z400,Z4136,Z400,Z400⟩,Z1215,Z2345,Z3578⟩,⟨Z554,(R u94 Z1544 94),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3831⟩,⟨Z817,Z1785,(R (R Z2884 u52 52) u64 64),Z3953⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,(R u85 Z1069 85),Z2047,Z3399⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,Z1232,Z2375,Z3649⟩,⟨(R u108 Z609 108),(R u63 Z1566 63),(R (R Z2694 u100 100) u124 124),Z3881⟩,⟨Z894,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2936 121),Z3974⟩⟩,⟨⟨⟨Z178,Z4074,Z178,Z178⟩,(R u21 Z1131 21),(R u108 (R u106 Z2158 106) 108),Z3456⟩,⟨Z499,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2415,Z3716⟩,⟨(R (R Z694 u16 16) u30 30),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2769,Z3913⟩,⟨Z930,(R u37 Z1908 37),(R u58 (R Z2972 u42 42) 58),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4001,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u101 Z1933 101),(R u121 Z3137 121)⟩,⟨⟨(R Z190 u100 100),Z4084,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1156 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3495⟩,⟨(R u106 Z505 106),(R Z1389 u92 92),(R Z2432 u127 127),Z3742⟩,⟨(R u94 Z714 94),(R u94 Z1635 94),Z2793,Z3919⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,(R u37 Z1972 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z331,Z4124,Z331,Z331⟩,Z1196,(R u101 Z2310 101),Z3546⟩,⟨Z539,(R u94 Z1530 94),Z2541,Z3816⟩,⟨Z776,(R u106 Z1755 106),Z2829,(R Z3937 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1036 u92 92),(R u36 Z2022 36),Z3326⟩,⟨⟨Z405,Z4142,Z405,Z405⟩,Z1220,Z2358,Z3616⟩,⟨Z560,(R u94 Z1550 94),Z2639,Z3860⟩,⟨Z823,Z1811,Z2897,Z3959⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4060,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1080 21),(R Z2058 u100 100),Z3432⟩,⟨⟨Z473,(R Z4162 u124 124),Z473,Z473⟩,(R u121 Z1277 121),Z2387,Z3658⟩,⟨Z647,Z1580,(R u37 (R u21 Z2710 21) 37),Z3895⟩,⟨Z901,(R u101 Z1891 101),(R u121 Z2941 121),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,Z954,(R u101 Z1938 101),Z3158⟩,⟨⟨(R Z270 u5 5),Z4088,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1167 85),(R u108 Z2201 108),Z3505⟩,⟨Z515,Z1393,(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨(R Z747 u16 16),Z1659,Z2798,Z3923⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,Z985,(R u101 Z1987 101),Z3306⟩,⟨⟨Z343,Z4128,Z343,Z343⟩,Z1201,Z2325,Z3566⟩,⟨Z544,(R u94 Z1537 94),(R Z2588 u122 122),Z3823⟩,⟨Z807,Z1765,Z2851,Z3943⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1040 u92 92),(R u36 Z2028 36),Z3335⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1224,(R u106 Z2366 106),Z3620⟩,⟨(R (R Z587 u16 16) u44 44),Z1556,Z2644,Z3864⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1819 36),Z2906,Z3964⟩⟩,⟨⟨⟨Z158,Z4065,Z158,Z158⟩,(R u94 (R u85 Z1107 85) 94),(R u121 (R u106 Z2096 106) 121),Z3437⟩,⟨(R u106 Z489 106),(R u94 Z1319 94),Z2391,Z3665⟩,⟨Z663,Z1587,(R u101 (R u85 Z2745 85) 101),Z3900⟩,⟨Z921,(R u101 Z1896 101),(R (R u121 Z2945 121) u122 122),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z962,Z1957,(R u94 Z3193 94)⟩,⟨⟨Z288,Z4093,Z288,Z288⟩,(R u85 Z1171 85),(R u108 Z2206 108),Z3514⟩,⟨Z519,(R u94 (R u85 Z1481 85) 94),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3762⟩,⟨Z757,(R u101 (R u65 Z1698 65) 101),Z2806,Z3927⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,(R u101 Z1997 101),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z377 u16 16),Z4133,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1206,Z2339,Z3572⟩,⟨Z548,(R u94 Z1541 94),(R Z2593 u122 122),Z3828⟩,⟨Z812,(R u36 Z1774 36),Z2869,Z3948⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),Z2035,Z3378⟩,⟨⟨(R u65 Z447 65),(R Z4151 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1228,(R u106 Z2372 106),Z3641⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u63 Z1560 63),Z2677,Z3875⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u36 Z1840 36) u44 44),Z2910,Z3971⟩⟩,⟨⟨⟨Z172,Z4071,Z172,Z172⟩,(R u85 Z1112 85),(R u108 (R u106 Z2145 106) 108),Z3451⟩,⟨Z496,Z1358,(R u63 Z2401 63),Z3680⟩,⟨Z671,(R Z1603 u127 127),Z2766,Z3904⟩,⟨Z925,Z1905,(R u58 (R u57 Z2951 57) 58),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4014,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R u37 Z1961 37),(R Z3205 u122 122)⟩,⟨⟨(R Z298 u69 69),(R Z4097 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1189,(R u108 (R u106 Z2262 106) 108),Z3521⟩,⟨Z528,(R u85 Z1490 85),(R u108 Z2478 108),Z3787⟩,⟨Z772,(R u36 Z1724 36),(R u63 Z2814 63),Z3933⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,(R (R Z1015 u28 28) u52 52),Z2009,Z3321⟩,⟨⟨Z401,Z4137,Z401,Z401⟩,Z1216,Z2349,Z3579⟩,⟨Z555,(R u94 Z1545 94),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3832⟩,⟨Z818,Z1791,(R (R Z2885 u52 52) u64 64),Z3954⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,(R u85 Z1073 85),Z2051,Z3415⟩,⟨⟨Z460,(R Z4156 u124 124),Z460,Z460⟩,(R u121 Z1265 121),Z2379,Z3651⟩,⟨(R Z612 u92 92),(R u63 Z1569 63),(R (R Z2697 u100 100) u124 124),Z3883⟩,⟨Z896,(R u37 Z1879 37),(R u121 Z2937 121),Z3975⟩⟩,⟨⟨⟨Z179,Z4075,Z179,Z179⟩,(R u21 Z1133 21),(R (R u106 Z2168 106) u122 122),Z3458⟩,⟨(R u106 Z500 106),(R (R Z1366 u28 28) u59 59),Z2417,Z3719⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2778,Z3914⟩,⟨Z932,(R u37 Z1910 37),(R u121 Z3039 121),Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

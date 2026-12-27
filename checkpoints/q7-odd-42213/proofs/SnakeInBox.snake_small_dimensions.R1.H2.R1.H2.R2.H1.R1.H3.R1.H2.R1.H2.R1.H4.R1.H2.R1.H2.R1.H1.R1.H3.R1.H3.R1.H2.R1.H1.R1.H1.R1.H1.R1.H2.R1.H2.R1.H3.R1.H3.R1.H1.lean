import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686285) (lf 14027432081) (lf 141304359002337)) (node (node (lf 96217938911367) (lf 136353804124246) (lf 96217938911367) (lf 96217938911367)) (lf 1499191) (lf 53332690034775) (lf 3162411)) (node (lf 819742003734659206) (lf 35738356146207) (lf 1612349146650951718) (lf 3178861)) (node (lf 29140078370853) (lf 14564253893) (lf 13577312605488510795824) (lf 92369580261406))) (node (node (node (lf 9463472261) (lf 131953610063926) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 188022797295638) (lf 9482770506746634698944)) (node (node (lf 1812111379) (lf 16108052592) (lf 1812111379) (lf 1812111379)) (lf 12953493673) (lf 123710025195679) (lf 3522871)) (node (lf 981886983818403986) (lf 140200551866551) (lf 1958123) (lf 3473785)) (node (lf 88859811084653856798556166) (lf 1794255) (lf 1859795) (lf 12080021539))) (node (node (node (lf 9597689991) (lf 688195) (lf 9597689991) (lf 9597689991)) (lf 62126769446953) (lf 6241869851) (lf 3514795)) (node (lf 3557007381) (lf 1548349) (lf 9371954918371161129118) (lf 3342663)) (node (lf 10551960982613777399830) (lf 17248559295) (lf 9298240007368015970476) (lf 92368640737296)) (node (lf 57727112224777) (lf 8707854109071898083468) (lf 16980598971) (lf 1925155))) (node (node (node (lf 9731907717) (lf 17046683715) (lf 9731907717) (lf 9731907717)) (lf 8855301943827497320616) (lf 68725987057741) (lf 3244315)) (node (lf 3691241495) (lf 106115557138589) (lf 1892579) (lf 3490135)) (node (lf 123705863954577) (lf 1613957) (lf 132507191861423) (lf 92369446043676)) (node (lf 1417379) (lf 1712209) (lf 1153060608667254972) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 136351522422836) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 15101206673) (lf 141304358969537)) (node (node (lf 26939175854089) (lf 15772418144) (lf 26939175854089) (lf 26939175854089)) (lf 170428463505430) (lf 69825498701911) (lf 3309867)) (node (lf 18790662152) (lf 69823216705567) (lf 130857387704486) (lf 3211631)) (node (lf 12148088997) (lf 14564335813) (lf 132507192107185) (lf 10603749406))) (node (node (node (lf 13221601413) (lf 12885450816) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 122610110881991) (lf 3187075)) (node (node (lf 12013707411) (lf 16913358972) (lf 12013707411) (lf 12013707411)) (lf 105565331554472) (lf 140202833862863) (lf 3326271)) (node (lf 10478164980977407000588) (lf 140200551833759) (lf 68727060930637) (lf 3219847)) (node (lf 127005875314855) (lf 5436448837) (lf 1024121) (lf 12885426211))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 14967070931) (lf 3211535)) (node (lf 5704687637) (lf 35738221977645) (lf 1585320401457348688) (lf 3260747)) (node (lf 105014032031895) (lf 17248559265) (lf 62129856897071) (lf 13087408144)) (node (lf 10920940888539839889416) (lf 7449747535) (lf 2072701) (lf 16643981347))) (node (node (node (lf 86321394720901) (lf 15435874388) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 105181121517887267174711324) (lf 3522845)) (node (lf 5838921751) (lf 103915996946589) (lf 15839543460) (lf 3318163)) (node (lf 123708011454621) (lf 56630687883271) (lf 140203773255855) (lf 10469531676)) (node (lf 1532079) (lf 53331750395921) (lf 210015244501054) (lf 15771959336)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 14698602707) (lf 141304224751841)) (node (node (lf 6493974569610265067656) (lf 139653010145376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819292327) (lf 69825498701855) (lf 3375413)) (node (lf 10404369013426501148690) (lf 106115691405471) (lf 66528037642343) (lf 3441009)) (node (lf 6641602578041397330052) (lf 118760544960648) (lf 1153054011731837104) (lf 123155906297886))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 972895731106496662) (lf 3252619)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 4094124059) (lf 122610245099679) (lf 3440961)) (node (lf 121506572230797) (lf 1581121) (lf 16175177933) (lf 3383707)) (node (lf 127005338427527) (lf 14027432133) (lf 1024053) (lf 1597603))) (node (node (node (lf 1122313) (lf 876611) (lf 1122313) (lf 1122313)) (lf 132503030849681) (lf 9224371956933029675162) (lf 3277077)) (node (lf 85771907383428) (lf 68723839311901) (lf 123710025212121) (lf 3244369)) (node (lf 8191210140627843104918) (lf 581699) (lf 69826438291503) (lf 15771762704)) (node (lf 11879653543) (lf 14966989007) (lf 141304224653533) (lf 17046683683))) (node (node (node (lf 112710479093893) (lf 16643981396) (lf 112710479093893) (lf 112710479093893)) (lf 6863008549520194945170) (lf 139103322218701) (lf 3309861)) (node (lf 84023517546408279781031942) (lf 7084401006900703232156) (lf 1892455) (lf 3473761)) (node (lf 1335331) (lf 15503843527) (lf 9372026984762365821102) (lf 10469859356)) (node (lf 3288703013) (lf 15101206735) (lf 140204578824383) (lf 139649252048936)))) (node (node (node (node (lf 872488965) (lf 123157516910646) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 1531274456545656852) (lf 141304224555201)) (node (node (lf 7674638256168252850312) (lf 136354877866086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282405033) (lf 69825364418591) (lf 3359031)) (node (lf 120407060603027) (lf 106115691307167) (lf 1925227) (lf 3252619)) (node (lf 56627600613383) (lf 1695949) (lf 1153054011597390000) (lf 138549069316126))) (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (lf 62126769446959) (lf 136904298930391) (lf 3326211)) (node (node (lf 1946329107) (lf 139654889193596) (lf 1946329107) (lf 1946329107)) (lf 12819325083) (lf 140202699579551) (lf 3547567)) (node (lf 8117414157133615939724) (lf 175926223011888) (lf 16980484301) (lf 3506559)) (node (lf 1384489) (lf 13758931085) (lf 17249018073) (lf 14362632278))) (node (node (node (lf 2751602697) (lf 16643981379) (lf 2751602697) (lf 2751602697)) (lf 132504104607917) (lf 53332555816989) (lf 3424537)) (node (lf 2080563219) (lf 103916399665309) (lf 9445746397716005191840) (lf 3539285)) (node (lf 88521357631633) (lf 1859779) (lf 132507192058063) (lf 139647641436176)) (node (lf 792726454291169416) (lf 13893165199) (lf 1153060609606910172) (lf 105564391079976))) (node (node (node (lf 87420906365063) (lf 126458199326806) (lf 87420906365063) (lf 87420906365063)) (lf 12148170917) (lf 1008927827197264028) (lf 3424553)) (node (lf 100615985488007) (lf 69823350956091) (lf 1612349146718330950) (lf 3359079)) (node (lf 1368227) (lf 15503777927) (lf 62129856716849) (lf 138548935098396)) (node (lf 7315234853) (lf 123709085573265) (lf 1153061708313116862) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 123709085556881) (lf 141304359002305)) (node (node (lf 113811198828687) (lf 138552827412566) (lf 113811198828687) (lf 113811198828687)) (lf 34638307581975) (lf 69825498701915) (lf 3195179)) (node (lf 1543675913) (lf 69823350956079) (lf 127008828350631) (lf 3260781)) (node (lf 29139809902597) (lf 13356277897) (lf 13577312605488242360368) (lf 98966650126366))) (node (node (node (lf 11074084997) (lf 136351656640566) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 188022327394326) (lf 9482770504547611443392)) (node (node (lf 1812127763) (lf 16643981419) (lf 1812127763) (lf 1812127763)) (lf 16711688373) (lf 123710025162959) (lf 3277117)) (node (lf 981886983952621714) (lf 140200551866527) (lf 1925347) (lf 3506553)) (node (lf 88859811120685952352403462) (lf 1794243) (lf 1859763) (lf 12080930868))) (node (node (node (lf 10134560903) (lf 1597524) (lf 10134560903) (lf 10134560903)) (lf 62125695639569) (lf 6376087579) (lf 3547567)) (node (lf 5704491029) (lf 35738222026805) (lf 9371950412022486253726) (lf 3162443)) (node (lf 10551960982613777367054) (lf 12953559217) (lf 1957999) (lf 98965710602256)) (node (lf 57727649128457) (lf 1695823) (lf 17114816731) (lf 1925283))) (node (node (node (lf 11342520453) (lf 17047249022) (lf 11342520453) (lf 11342520453)) (lf 8855234388183685070992) (lf 53332555702301) (lf 3326235)) (node (lf 5838725143) (lf 139101174472885) (lf 15906660549) (lf 3539287)) (node (lf 123708011454623) (lf 13758931077) (lf 140203773452495) (lf 98966515908636)) (node (lf 1532077) (lf 62128917192783) (lf 2089087) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 16174948497) (lf 141304358904033)) (node (node (lf 44533509398537) (lf 131956428636256) (lf 44533509398537) (lf 44533509398537)) (lf 170427993604118) (lf 53332690001951) (lf 3326251)) (node (lf 18790645768) (lf 69823216672815) (lf 127008761233574) (lf 3285391)) (node (lf 11342749829) (lf 118761216065732) (lf 141303419363537) (lf 13087522846))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 119311441649815) (lf 3195139)) (node (node (lf 14161191059) (lf 17046683755) (lf 14161191059) (lf 14161191059)) (lf 136352328237224) (lf 123710025097375) (lf 3350935)) (node (lf 103914654638235) (lf 140200551768223) (lf 68727060930605) (lf 3391869)) (node (lf 127004935774343) (lf 6241787981) (lf 991317) (lf 12886237248))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 16846151899) (lf 3440913)) (node (lf 83418980840616371454885892) (lf 35738221977629) (lf 193520556818524) (lf 3293515)) (node (lf 105014032031887) (lf 9445602264933595480224) (lf 69826572574799) (lf 9664364560)) (node (lf 10920940892388331929608) (lf 6375989319) (lf 68726792364093) (lf 16644333688))) (node (node (node (lf 95118293082253) (lf 876628) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 139103322218715) (lf 3490079)) (node (lf 47832446984211) (lf 139100905971885) (lf 15168209060) (lf 3375457)) (node (lf 123708011454609) (lf 12027664488512300269574) (lf 9372026984762366017742) (lf 10469670940)) (node (lf 1925295) (lf 62128917192721) (lf 1720444884026638398) (lf 131952670539816)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 14430134419) (lf 141304224751809)) (node (node (lf 7674566190327676371080) (lf 15435915366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282290327) (lf 69825364451415) (lf 3391797)) (node (lf 87421711769747) (lf 140200686117051) (lf 62129454243881) (lf 3457393)) (node (lf 1368103) (lf 118761216065672) (lf 1085498367919390896) (lf 15771877406))) (node (node (node (lf 1543577607) (lf 126456722931776) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 999917878962077846) (lf 3260675)) (node (node (lf 14161240211) (lf 139654083887216) (lf 14161240211) (lf 14161240211)) (lf 12819341499) (lf 140202699612319) (lf 3473729)) (node (lf 121506572181645) (lf 1441187619047702576) (lf 16175177901) (lf 3408255)) (node (lf 127005875298439) (lf 14832771277) (lf 696373) (lf 688163))) (node (node (node (lf 2751537159) (lf 1925187) (lf 2751537159) (lf 2751537159)) (lf 97318390276241) (lf 1810525) (lf 3277079)) (node (lf 98966516703378) (lf 95509714816837451367415836) (lf 123710025212065) (lf 3375445)) (node (lf 8191210140627843104910) (lf 1614019) (lf 110620845065368920025317422) (lf 131951059927056)) (node (lf 11342766217) (lf 16040730831) (lf 141304224653501) (lf 17046986878))) (node (node (node (lf 918828891648401540) (lf 16912449620) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482805) (lf 123709890863261) (lf 3309863)) (node (lf 100615985488019) (lf 1564735) (lf 61029942616103) (lf 3490145)) (node (lf 303139) (lf 13893165191) (lf 9372022478413690945710) (lf 15771861020)) (node (lf 4094042157) (lf 16174948559) (lf 1153061709118554334) (lf 100067638165556)))) (node (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 1761367) (lf 141303956250849)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711606453) (lf 105785658223678075989245982) (lf 3424567)) (node (lf 102815008776339) (lf 140200686117039) (lf 893035) (lf 3375481)) (node (lf 30239724199943) (lf 1679555) (lf 2056419) (lf 139648580960286))) (node (node (node (lf 2617434119) (lf 136352327729216) (lf 2617434119) (lf 2617434119)) (lf 35737416605737) (lf 16711885015) (lf 3350935)) (node (lf 3556941843) (lf 12550824091) (lf 140202699514015) (lf 3211591)) (node (lf 8117414155484147122316) (lf 12953575613) (lf 16980484269) (lf 3539327)) (node (lf 22542605918217) (lf 15906611405) (lf 17181909208) (lf 15033172003))) (node (node (node (lf 9740061023700435124228) (lf 16644595832) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132503030833297) (lf 53332555767885) (lf 3473689)) (node (lf 3691175955) (lf 139100906021045) (lf 9445746397716005126304) (lf 3359063)) (node (lf 106113677910173) (lf 1613893) (lf 132507192058031) (lf 86871887822876)) (node (lf 385069) (lf 16040845519) (lf 1153060609606910140) (lf 11274838056))) (node (node (node (lf 113809185431687) (lf 14362173526) (lf 113809185431687) (lf 113809185431687)) (lf 12685058213) (lf 1135030266232520860) (lf 3457321)) (node (lf 118208171532423) (lf 35738356211759) (lf 1612349146718330918) (lf 3424615)) (node (lf 1466531) (lf 127008023109831) (lf 62129454063665) (lf 139648446742556)) (node (lf 7315365933) (lf 132505178595473) (lf 1148555359906676926) (lf 12080283700))))) (node (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 132505178579089) (lf 141304358969585)) (node (node (lf 927837190414786694) (lf 139652339056726) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396149973036613654) (lf 53332690034719) (lf 3244331)) (node (lf 18790662164) (lf 69823350956063) (lf 131407143297191) (lf 3309933)) (node (lf 10773132750418740527108) (lf 14564335815) (lf 13577312604388730732592) (lf 100066161770526))) (node (node (node (lf 13221568645) (lf 138550679928886) (lf 13221568645) (lf 13221568645)) (lf 11879702671) (lf 1540282755446259734) (lf 9482761497348356702400)) (node (node (lf 10134659219) (lf 16644923512) (lf 10134659219) (lf 10134659219)) (lf 16711590057) (lf 140202833862871) (lf 3326269)) (node (lf 1286173) (lf 105015642808479) (lf 2056427) (lf 3539321)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 1728691) (lf 12214255651))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 62126769446929) (lf 14967087323) (lf 3383707)) (node (lf 3556941829) (lf 35738222026781) (lf 1843297) (lf 3195211)) (node (lf 88521357615255) (lf 12953559201) (lf 69826572574823) (lf 100065222246416)) (node (lf 10920688686960707141640) (lf 5436465223) (lf 17114816699) (lf 16107044899))) (node (node (node (lf 11342585993) (lf 14362001492) (lf 11342585993) (lf 11342585993)) (lf 12282405043) (lf 68725987057693) (lf 3391773)) (node (lf 3691175943) (lf 139101174472877) (lf 15235326117) (lf 3277149)) (node (lf 106113677893777) (lf 1630279) (lf 140203773452463) (lf 100066027552796)) (node (lf 1925293) (lf 53331750412305) (lf 210015244632158) (lf 126455112319016)))) (node (node (node (node (lf 1335431) (lf 139650057355316) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 132506252353681) (lf 141304358772929)) (node (node (lf 10035389090457605750792) (lf 136354475212896) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1396149973036613654) (lf 69825498701903) (lf 3178801)) (node (lf 1269787) (lf 69823216672799) (lf 130857387475110) (lf 3309935)) (node (lf 12148121765) (lf 972891882010476680) (lf 141303419347153) (lf 10603888670))) (node (node (node (lf 13221798021) (lf 12885590080) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 999917878962176198) (lf 3219847)) (node (node (lf 10403111059) (lf 17047576702) (lf 10403111059) (lf 10403111059)) (lf 136352328220840) (lf 140202833862815) (lf 3375425)) (node (lf 121506840682651) (lf 7084410014100092207262) (lf 13429788191944845393964) (lf 3416479)) (node (lf 100617059360903) (lf 7315529805) (lf 991285) (lf 548899))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 14967070875) (lf 3457297)) (node (lf 99516339626131) (lf 35738221912093) (lf 193520556818512) (lf 3342667)) (node (lf 7010483411371519295630) (lf 1597507) (lf 69826572574767) (lf 117657408552976)) (node (lf 10920940892388331913224) (lf 7449862223) (lf 1711436585126035516) (lf 16912449571))) (node (node (node (lf 112710479126669) (lf 1925204) (lf 112710479126669) (lf 112710479126669)) (lf 12282388627) (lf 123709890977949) (lf 3522847)) (node (lf 47832447049751) (lf 139100905971869) (lf 129757540286628) (lf 3408225)) (node (lf 864779649745649808) (lf 12027736546106338197510) (lf 9372026984762366017710) (lf 117658213859356)) (node (lf 1053944579064430754) (lf 12396644407632502292496) (lf 141304358985967) (lf 136350717116456)))) (node (node (node (node (lf 873787397950718084) (lf 12214501430) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 14698569875) (lf 141304224686305)) (node (node (lf 7674638247921714299016) (lf 15772467302) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 855784546461073558) (lf 52232909938719) (lf 3506485)) (node (lf 102815008792731) (lf 106115691372703) (lf 66527500754985) (lf 3482023)) (node (lf 30239724216359) (lf 118761216049288) (lf 9445818464107209818288) (lf 131951999451166))) (node (node (node (lf 2617319431) (lf 12885778496) (lf 2617319431) (lf 2617319431)) (lf 35737416622121) (lf 999917328870719638) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107355) (lf 140202699579599) (lf 3506497)) (node (lf 6936696433977169445004) (lf 175926223028284) (lf 139104396091597) (lf 3441023)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 2039929) (lf 1335380))) (node (node (node (lf 1140924421) (lf 16107044931) (lf 1140924421) (lf 1140924421)) (lf 132503030833321) (lf 53332555817045) (lf 3375385)) (node (lf 98966516703364) (lf 106115557187765) (lf 9445746397716005191888) (lf 3391829)) (node (lf 8191210140627843072142) (lf 1630403) (lf 110621361574202983892762670) (lf 136349106503696)) (node (lf 11879653541) (lf 14966972615) (lf 141304224522429) (lf 98967321215016))) (node (node (node (lf 918828892453707908) (lf 17046683732) (lf 918828892453707908) (lf 918828892453707908)) (lf 33538661720085) (lf 139103322218653) (lf 3375401)) (node (lf 118208171532435) (lf 35738356244535) (lf 57731273252903) (lf 3514795)) (node (lf 319523) (lf 15503909063) (lf 1974385) (lf 131951865233436)) (node (lf 7315267629) (lf 14027448465) (lf 1153061709118554302) (lf 105565196386356)))) (node (node (node (node (lf 4630585349) (lf 12214689846) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 52232641372183) (lf 141303956250817)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 16711688375) (lf 123710025195735) (lf 3473719)) (node (lf 120409073901723) (lf 140200686117023) (lf 909419) (lf 3424633)) (node (lf 56628540203047) (lf 1794253) (lf 2056403) (lf 11274616867))) (node (node (node (lf 4764917767) (lf 138551351017536) (lf 4764917767) (lf 4764917767)) (lf 62126769446957) (lf 16711950553) (lf 3449251)) (node (lf 5704425491) (lf 16845856923) (lf 9371954918371161194702) (lf 3227975)) (node (lf 8117414157133615890572) (lf 106115691421857) (lf 15906480301) (lf 9663963152)) (node (lf 26940786663433) (lf 14832738445) (lf 17114833147) (lf 15033720928))) (node (node (node (lf 9731907719) (lf 16912449603) (lf 9731907719) (lf 9731907719)) (lf 132504104607889) (lf 68725987057749) (lf 3490073)) (node (lf 5838659603) (lf 139100906021021) (lf 9445746397715736690848) (lf 3424599)) (node (lf 123705863954589) (lf 1679557) (lf 140203907735759) (lf 10469269532)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 1153060609606779068) (lf 13087604776))) (node (node (node (lf 96217938927759) (lf 15772336214) (lf 96217938927759) (lf 96217938927759)) (lf 12148056213) (lf 1135030266232406172) (lf 3506473)) (node (lf 118209782210711) (lf 35738356211743) (lf 1612345848116068390) (lf 3457383)) (node (lf 1859747) (lf 127008023044231) (lf 13577312605488510992464) (lf 10603487262)) (node (lf 11879686309) (lf 15101206733) (lf 141304359002361) (lf 117659824472116))))) (node (node (node (node (node (lf 1335429) (lf 131953475846196) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 16175079633) (lf 141304358969569)) (node (node (lf 927837191354310790) (lf 126458870415456) (lf 927837191354310790) (lf 927837191354310790)) (lf 170428463505446) (lf 53332690001999) (lf 3260715)) (node (lf 153933104447496) (lf 69823216705591) (lf 130857387704518) (lf 3342701)) (node (lf 11611218085) (lf 14564253833) (lf 141303419363565) (lf 105563719991326))) (node (node (node (lf 10000375941) (lf 139650191573046) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 1540282755446259734) (lf 3162371)) (node (node (lf 10403094675) (lf 16912449643) (lf 10403094675) (lf 10403094675)) (lf 16711688361) (lf 123710025162911) (lf 3277119)) (node (lf 51131384569877) (lf 140200551833775) (lf 1941613) (lf 3187075)) (node (lf 127005338443943) (lf 1679437) (lf 137454121795762) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (lf 91882494582086001678942224) (lf 14832853203) (lf 3178761)) (node (lf 5704425477) (lf 68723839311931) (lf 53332690051153) (lf 3244363)) (node (lf 105014166282391) (lf 17248559281) (lf 62129856897103) (lf 105562780467216)) (node (lf 10920940892388331929636) (lf 6376005711) (lf 16846119099) (lf 16107462768))) (node (node (node (lf 1155085) (lf 15033172052) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 68725718556701) (lf 3440925)) (node (lf 5838659591) (lf 139101174472861) (lf 15839543492) (lf 3211615)) (node (lf 123705863938193) (lf 56630687948871) (lf 131407143362735) (lf 105563585773596)) (node (lf 1433763) (lf 62128917192781) (lf 210015244632126) (lf 11275165736)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 8855446076609906966672) (lf 141304224751857)) (node (node (lf 10035389090457605734408) (lf 138553498501216) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12282388647) (lf 53332689936415) (lf 3244337)) (node (lf 10404369013426366930962) (lf 96114251522628260181950494) (lf 1071983720075411622) (lf 3375473)) (node (lf 12148056197) (lf 114362498449544) (lf 1153054011731837136) (lf 117658348077086))) (node (node (node (lf 7231862348606289805445) (lf 117660629778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 999917878962176150) (lf 3227907)) (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 4228358203) (lf 140202699612375) (lf 3408193)) (node (lf 103914386186381) (lf 9371810785588751548590) (lf 16980517101) (lf 3359103)) (node (lf 127005875364007) (lf 5436448781) (lf 1024085) (lf 1335363))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 14698569883) (lf 3522833)) (node (lf 99516339626117) (lf 68723839311917) (lf 193520556802128) (lf 3178833)) (node (lf 8191075032088930599054) (lf 565315) (lf 69826438291535) (lf 123154966773776)) (node (lf 11342766245) (lf 14027448519) (lf 141304224768237) (lf 16912769148))) (node (node (node (lf 95118293049477) (lf 16107044948) (lf 95118293049477) (lf 95118293049477)) (lf 12550824083) (lf 139103053766813) (lf 3227941)) (node (lf 47832446984199) (lf 139100905906333) (lf 15839297700) (lf 3440993)) (node (lf 1008911880453062800) (lf 14430101703) (lf 8855513644349823500462) (lf 123155772080156)) (node (lf 1417261) (lf 12396716465226540220432) (lf 141304358887647) (lf 138549740404776)))) (node (node (node (node (lf 1089541) (lf 117659958689846) (lf 1089541) (lf 1089541)) (lf 3288719375) (lf 981902380672499858) (lf 141304224686273)) (node (node (lf 7674638256168252850316) (lf 131956831289446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953510069) (lf 69825364418639) (lf 3522869)) (node (lf 120407194837147) (lf 140200686117047) (lf 66528037642281) (lf 3539313)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 1153054011731607728) (lf 136350046027806))) (node (node (node (lf 4764803079) (lf 15772155968) (lf 4764803079) (lf 4764803079)) (lf 35737416622097) (lf 15101272279) (lf 3318163)) (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (lf 12819325107) (lf 122609976598687) (lf 3522881)) (node (lf 8117414157133615939732) (lf 175926223028272) (lf 139104396091565) (lf 3473791)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 25233924200) (lf 14362001443))) (node (node (node (lf 2751537157) (lf 16107724912) (lf 2751537157) (lf 2751537157)) (lf 106114751766673) (lf 68725987057755) (lf 3408153)) (node (lf 1237015) (lf 139101174472891) (lf 8302034753247350751392) (lf 3424597)) (node (lf 8191210140077751713934) (lf 1728707) (lf 140203907735783) (lf 138548129792016)) (node (lf 11342749833) (lf 16040714439) (lf 139104127525053) (lf 100066832859176))) (node (node (node (lf 9961593105864873598982) (lf 123159664394326) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1387141674136010772) (lf 139103053652125) (lf 3408169)) (node (lf 118209782145171) (lf 35738356244511) (lf 61029808136231) (lf 3539297)) (node (lf 1351843) (lf 14430036103) (lf 62129856913457) (lf 136349911810076)) (node (lf 4094009381) (lf 132506252353743) (lf 1153061709118423230) (lf 12080144436)))) (node (node (node (node (lf 2483200005) (lf 15772074038) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 188022797295686) (lf 141303956119745)) (node (node (lf 1543675923) (lf 16107044971) (lf 1543675923) (lf 1543675923)) (lf 16711606441) (lf 140202833862875) (lf 3506487)) (node (lf 837756402579759250) (lf 105015911309471) (lf 1941739) (lf 3449251)) (node (lf 56628540137479) (lf 1695939) (lf 2056371) (lf 11275624488))) (node (node (node (lf 4765048839) (lf 139650862661696) (lf 4765048839) (lf 4765048839)) (lf 35737416572945) (lf 136354476007638) (lf 3482023)) (node (lf 1946329093) (lf 9224227824150620029082) (lf 8265145767599913156766) (lf 3293511)) (node (lf 1302559) (lf 12953575601) (lf 139104127393965) (lf 10939924496)) (node (lf 57727112241161) (lf 15906480269) (lf 16980599003) (lf 15436374118))) (node (node (node (lf 11342520455) (lf 16913031292) (lf 11342520455) (lf 11342520455)) (lf 7084346957107568115856) (lf 53332555767837) (lf 3522841)) (node (lf 2080563207) (lf 106115557138605) (lf 9445746396616225063072) (lf 3473751)) (node (lf 106113677910161) (lf 13758931077) (lf 140203907735727) (lf 10940022812)) (node (lf 1433773) (lf 8781650092566125265038) (lf 1139548160517701820) (lf 11274977320))) (node (node (node (lf 113810124972175) (lf 131955757547606) (lf 113810124972175) (lf 113810124972175)) (lf 846776247694688404) (lf 1826911) (lf 3522857)) (node (lf 118209782145159) (lf 69823350956087) (lf 13208364209916567142438) (lf 3539303)) (node (lf 1351717) (lf 14027382981) (lf 13577312605488510992432) (lf 10940039198)) (node (lf 12685025453) (lf 16174948557) (lf 141304359002353) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x107a45dc2fd0669 0xe5a45ec367090e 0x133c26583e70902 0x1bbe38f86ee917f) (w 0xc342f448c18cb2 0x81410381349187 0xc4c18d81ec840f 0x55402683de8637)) (q (w 0x88c11381230956 0x1b6c21248c583d2 0x231e08486550c8a 0x10921dcc3b900e5) (w 0x12d421648c98916 0x233639886da9197 0x1b7c31f86fd09f9 0x1b7e39886988c7f))) (q (q (w 0x234614488cf8caa 0x235606488d3820a 0x142246bc4911185 0x3a408248d98b46) (w 0x23762a285e691b7 0xe9403a807b0129 0x237e2ce85f2812b 0x1952470c52f0bb1)) (q (w 0x1cd42f448e3919a 0xa22472c6dd0c7a 0x16f42ec48e781da 0x23ae398872e91d3) (w 0x1264476c8e50841 0xdbc21948ef81da 0x38c46448f18946 0x23a62fe88e89193)))) (q (q (q (w 0x23ce437852f10e5 0x23d630986111061 0x23d4447861f1079 0xc4418c81ec8c3f) (w 0x1bb439686648633 0x16f430185dc8ccb 0x1e5c0b1883a91ef 0x1cb435748f9911a)) (q (w 0x18242fe883c91f7 0x22e4309883e91fb 0x1ca436248fd91fa 0x1c0e385870291ff) (w 0x23da480c5bd0bb9 0x1cc4375490385c6 0x1334483c72f120b 0x242e2fe85ba9213))) (q (q (w 0x20ea486c5110b05 0x23f445a88b70c06 0x244639686d4921f 0x1b6a489c52f09cd) (w 0xdd42854915920a 0x1bce37a86f2922f 0x246e26689198d6a 0x176a48ec4a7085d)) (q (w 0xddc219491f8b7a 0x17a2491c4b91243 0x1294490492585fe 0x24a639886ac924f) (w 0x1ab2495c6011201 0xcdc143892d8dbe 0x4a433284ce925f 0x114c29385de8ccb))))) (q (q (q (q (w 0x24ce398870e9263 0x14bc2f049358df2 0x1a2437486ca926f 0x5249cc1dd072e) (w 0xb8c2ee493b86ee 0x18f436b8418927b 0x199e22f81290cce 0x1a2e0ee863b0d15)) (q (w 0x7b236bc2ed0bb9 0xbcc19b493f8b82 0x133448c83369283 0xe441d883929287) (w 0x251639686928763 0x216e3e5885b0029 0x251e23b85350bc1 0x524a4c3770861))) (q (q (w 0xc840f6494b84da 0x2536494872e8643 0xd5449d494f866e 0x25462d284309277) (w 0x1ac438ec71f0e39 0x255639886f892a7 0x11424abc52f0b1d 0x11c426a49598b7e)) (q (w 0x257623783a492b7 0x1cba4afc68903b9 0x11d436b472f9266 0x25861eb85729267) (w 0x46620a811908a1 0x258e32286f909f1 0x10824b2c94d11b9 0x1bac4b3c6450db6)))) (q (q (q (w 0x1dfc3c5801492d3 0x25ae17f828c8f17 0x24ba4b6c92d0669 0x221443f82ff0482) (w 0xa124b7c5fd0c1e 0xed42734285925a 0x24be17f892e92e3 0xa1a4b9c2ff050d)) (q (w 0x1caa4bac2ff12da 0x1cb433b472b91f6 0x113425e46778d26 0x11360aa814d07aa) (w 0x107a4bbc5c70b4d 0xa1c34f86410dc2 0x1b724bcc2ff0912 0x25ee39a86dd8e3e))) (q (q (w 0xcda4bec2cb0671 0x1b6c20f497f860a 0x16f42f949818c8a 0x1cd438f869a9307) (w 0x261e2f48287130b 0x15024c4c7190c5d 0x262e27384eb0412 0x19e24c6c2eb03d9)) (q (w 0x2646388898f8e3e 0x1b1a4c6c2db1319 0x26261cb80011312 0xa2a482c9050d31) (w 0x107a4c9c6450d32 0x80c27449958912 0x45c2378450932f 0x266e29c84e69333)))))) (q (q (q (q (q (w 0x169a4cec53909d1 0x7b24cfc26f0b82 0x257216ec2dd05de 0xac1e0495d88ee) (w 0xe940f680150a7e 0x4e408b8115014e 0x26864ae82dd027a 0xe9400a85bf0231)) (q (w 0x25744d0806d00d2 0x241c2f449a382b2 0x53c15c832e934b 0x18ec31c42b982aa) (w 0x18e613480b4865f 0x179a31dc26b0b4d 0x1a6c31e87350aa6 0x154e4c38287091a))) (q (q (w 0x169a31ec6f50dc1 0x12f4224869b8b7e 0xe9429f81ec8893 0x17842ee85bf0b82) (w 0x261a25ec95d05ba 0xcd229fc491061a 0x132a4aec4cb1232 0x10a42dd49a7922a)) (q (w 0x16c43fd49a98bf2 0xa440da82a51357 0x13c0bc89a90452 0x1b8421149ad90ca) (w 0x26be146869f0c82 0xa2a4d8c0e90326 0x26ce37086410d3e 0x17e423f89b5884a)))) (q (q (q (w 0x205407489b105e6 0xa6c4d549b18326 0x26b41b289b1136f 0x90419b49ad8a0a) (w 0x26e615b85a69363 0x26ee1c2859710dd 0x74611081d10369 0x7b24d6c5af1359)) (q (w 0x3a44da49bd8b8a 0xd942448815136b 0x12244da49bf90ea 0x64c14e89be9383) (w 0x20b44bc8814937f 0xce24e1c19306ca 0x270a4e2c5970466 0x21d443289bf136e))) (q (q (w 0x26fe4da880e936f 0x26da32fc6430cbd 0x4224d6c9ad06ea 0xfac26649b781ae) (w 0x27260618762938f 0x24e5c3e1099d 0x6d2317c6310c5e 0x8841a546318452)) (q (w 0x4540a849cd8452 0xbfc4d887e0939f 0x16408449d192f2 0x26b62d789ac93a7) (w 0x19e24eac41112ed 0x190c33f46798dde 0x1a8632186a08cff 0x1a5a377c1a703d9))))) (q (q (q (q (w 0x1a140ee46978c86 0x1b1e36383968d0b 0x7b216ac2d503d9 0x1c4a4ebc2e905b2) (w 0x276637887138e2a 0x22c24edc4cf0b0a 0x22ca4eec5fd0c0a 0x27764ee88b90c1e)) (q (w 0x12cc4efc11708a1 0x14f427449e18b86 0x17140e783a503da 0xa442f981b50b86) (w 0x16ec4d484290452 0x73e027817906aa 0x2032214c413133d 0x1cb432b49e38b66))) (q (q (w 0x190c38b46938d26 0x201a321c6b70b0a 0x1a644b9472d8b66 0x3244e449e58c8a) (w 0x2c605882709393 0x1fd24f3c06b041d 0x16cc3f949e98b66 0x27b6160897493d7)) (q (w 0xcda4f7c53b0bbd 0x14ec27449f18d62 0x27d6070828c93e7 0xa344fbc8cf0211) (w 0x27ee488865693f3 0x189e31486270001 0x202a314c11702ad 0x27fe14d89fd8b66)))) (q (q (q (w 0x108a500c30d13e9 0x2094501c0e91366 0x220c14d819306ca 0x1c5433d4a0586ea) (w 0x714503c65b0cf7 0x238c2114a098216 0x27f2505c0e911b6 0x117c2654a05940a)) (q (w 0x26f629289bc941b 0x283e2e184b30bf5 0x2812508c0e50211 0x64c4df4a058b5e) (w 0x20bc2e488fd0912 0xd94502861306ea 0x285614d89e89427 0x284e50286131426))) (q (q (w 0x100450bc1170749 0xb740ac89a10272 0x196638f86589343 0x286e0828a198d62) (w 0x252c2244a1d866e 0x1d0c4d089a300d2 0xfac1b887830ec6 0xc14229845f07c2)) (q (w 0x90419b84cb099a 0x19143ea86ad0dd6 0x1fcc36d81a9035e 0x201c4bc8489132a) (w 0xd543fe880d100a 0x64c0bc84c506ca 0x1dea4a5c503009e 0x26da4d0c76512f2))))))) (q (q (q (q (q (q (w 0x56404c844d00a2 0x13341f083eb0e8a 0x1b6c32286550dd6 0x25e44ca88210f0a) (w 0x26de26283650912 0xd944db8a03104d 0x287e17e828c936f 0x20843eb83051361)) (q (w 0x1ab434f8a1f104e 0x1b6c37086450c82 0x19064db88c901c6 0x6d411582290442) (w 0xd9414d89a1054a 0x252c027819302f2 0x17f43078a130b66 0x2652370c375140a))) (q (q (w 0x209a4d3c489134e 0x30c50589a70536 0x252c1b286e108be 0x17f43078a130b66) (w 0x1f82370c375140a 0xa6c40b82a512de 0x284c2d9894b0dc2 0x28140c985fd0c1e)) (q (w 0x16f42fa46e186ea 0x8a44b9888512df 0x64c0bc82a5036a 0x16cc3fe4973809e) (w 0x141407489731363 0x25ce1ba8a050dc2 0x8a40da82a513d5 0x265441385bd0bea)))) (q (q (q (w 0x5e41b28973102e 0x28143708505009e 0x25ce36d869906ea 0x1b520e8c17903a1) (w 0x16cc4a546d591f6 0xa6c148896f12ae 0x16ec1c2850512e6 0x23ee1ba8a050dc2)) (q (w 0x205a4a5c29b1361 0xd944ca894b12d6 0xbcc146496b8326 0x252c4b7881712e7) (w 0x25ac2118193110a 0xd9434c86db11f6 0xdd450286e10a0a 0xa444b789e291f7))) (q (q (w 0x117c3b2494b8536 0x11fc25e84cb12d7 0x207c4b789830452 0x252e0bc894b104e) (w 0x8ac11481a70c81 0x269c22f89a1097a 0x74440b881f0b2e 0x64c0bc836506aa)) (q (w 0x19062f18505009e 0x21f42ec8453134d 0x1d8a4d0c51f0a4a 0x12244d849b78b66) (w 0x12f44db845f0996 0x19040d7829b1342 0x5e41b283551296 0x16ec1b883850a0a))))) (q (q (q (q (w 0x1bac1ba8a050dc2 0x1ff2320c8fb0c8a 0x21fc2d989d1054a 0x117c3b6494b92f2) (w 0x8a423f84bd0996 0x21f4442896f1306 0xdc41aa8a0302f2 0x7442cb894b0dd6)) (q (w 0x16ec1c2804f0502 0x191435686410a0a 0xdd450286e111f6 0x25ba1c2c3650326) (w 0x20bc44282a70c62 0x64c0bc82811406 0x209c114896e8c63 0x5e4153829d036a))) (q (q (w 0x203c148896e8c83 0x18c63188641107e 0x1e12320ca15101d 0xa744f5476d81c6) (w 0x2702320c6410546 0x23ee15189b10326 0x23ec4178489137d 0xe1431886410502)) (q (w 0xd941ba8a050dc2 0xe16282804f0326 0xe14318c37510c9 0x19044e188748c83) (w 0x141411481af12de 0xe144dd4641870a 0x1daa370c5050b76 0x1f7c25e824112fa)))) (q (q (q (w 0x1ab43fd837110da 0x5e40da829b06aa 0xd942448981009e 0xe143708875070a) (w 0x19040da829112de 0x20b4282804f02f2 0x24a436d46e1870a 0x1dac16589950672)) (q (w 0x1fec4368875097a 0xe141b2835506e2 0x6d4148896f0536 0x141402781790c82) (w 0xe1441686e10466 0x11fc4c18874897b 0x20b440a89b512f2 0x64c1b284bd0352))) (q (q (w 0xe1431883850a0a 0x21d44e08630897b 0x6d4114896f102a 0xd9425e82a7053a) (w 0x1414027819302f2 0x25e431844bd870a 0xd94370c8150c83 0x20b42fe88750326)) (q (w 0x23ee1c284bd0c26 0x1bac32286db1329 0xd941f084cd1253 0x252e2fe88750912) (w 0x17f443a83651251 0x25e61b289949253 0xb2c3c689a30ed5 0x1ab419b8339060a)))))) (q (q (q (q (q (w 0x1d2c4bc86db0c8a 0x252c49484cd07d6 0xdc443284490912 0xa3c3ef824106ea) (w 0x1fec47d81a9035e 0x13c0bc84c506aa 0x17f443a886d0a06 0x184c416860f10de)) (q (w 0x1b82224c385097a 0x64c1b284490536 0x17f443a8613105a 0x1332224c385097a) (w 0x280c44244bd8af2 0x23ee37584ca8dc3 0x42236dc6db0845 0x3a436d49299432))) (q (q (w 0x1ab4322829b102a 0x21d24a5c2d10672 0x9044378605134e 0xd9431884651296) (w 0x11241c28873135a 0x132c1e388be8c63 0x1b6c32286eb099e 0xa943ef48bf81d2)) (q (w 0x772318c3850c62 0x1a2419c82cf058e 0x1b2c32286370d5a 0x219407488bf0db6) (w 0x1ecc1b2824106ea 0x154a31bc86b1082 0x774341862d0e12 0xbfc4ba82cf058e)))) (q (q (q (w 0x18dc437860510ea 0x21ac3d9819309e2 0x11241c28873135a 0x4dc0368a168aa7) (w 0x1e343a58159027a 0x181432088748c5b 0x21cc4d6819306ca 0xe1414d88150892)) (q (w 0xbf4160862c8c6f 0xcdc19c8059016e 0x19543568109020a 0x219407486db0c8a) (w 0x21bc120837506e2 0x8442a984530c6e 0x205415287df036a 0xd54318876b0536))) (q (q (w 0x21b4027817906ca 0xa8c4164553870a 0x21cc4d583850aa6 0x17ea1c2c3850892) (w 0x31408544498652 0x18b60ac87448aa7 0x220a318c06b012d 0x245426646379406)) (q (w 0x96c04b4641884a 0x1a0e48c84ce8c8b 0x19d2344c5b310e5 0x1a6634c86db8e62) (w 0x20b2384c60f0b2d 0xc3447747318b66 0x252e2d98874917f 0x21924bcc5b31029))))) (q (q (q (q (w 0xaec2d3497d8b66 0x23fc37342bd857a 0x21224dc49b072e 0x8fc19c40858456) (w 0xb5616f82d48457 0xb7e2f2872f0afd 0x10f440c89b510ed 0x17e4373c47f0b76)) (q (w 0x64c0da82291352 0x8a6027836502f2 0x209247fc5af1355 0x64c2de88ff0c6e) (w 0xa1419b463786ca 0x268621e85ba850b 0x64c31b86e70be5 0xe1411482a506ca))) (q (q (w 0x233c08246378a0a 0x38406486e7851a 0x1e4440c87ff10ce 0x73a467c4b9094a) (w 0x64c46785f30a4a 0x16ea0e7c9a905e6 0xdec0e748cf8872 0x140c11482a50c6e)) (q (w 0x139a0e7c3850a0a 0x16ec1d283810a7a 0x14942e189bd07aa 0x6bc14885f50bf2) (w 0x140c1aa8179039e 0x10e437041cf8a0a 0x224441383650b76 0x8a61c281cf0326)))) (q (q (q (w 0x8a414d894b1019 0x129c26b41cf839e 0xf561db84e88453 0x16bc45c450389d6) (w 0x22440e7861110ea 0x30c5054637870a 0x268e01183948dc3 0x223a4d4ca1b0671)) (q (w 0x18dc30385fd0b62 0x1ffa4d5c385039e 0x18dc30389ab0536 0x21da4d5c385039e) (w 0x26ac40c83651406 0x73c31b86070326 0xce20e7c375070a 0xc142f4463785a2))) (q (q (w 0x27dc4fa49ab8932 0x26c617f89ad81c2 0x17924dac0c30ec9 0x1c7c39a49b78a8a) (w 0x26fe270850a9377 0x2706208849d0859 0x270e07b84130861 0x274618b84a50bed)) (q (w 0xb5617188a905a9 0x15c24fbc4ad0bed 0x24d427c4a0387ae 0x138428449358afe) (w 0x15fc38f8710940b 0x137a388c4fb0df6 0x176a26fc47107fa 0x26ec37d4a138a4e)))))))) (q (q (q (q (q (q (q (w 0x1bf638a86fc9377 0x1be250ac4a709b9 0x233438d46db8db6 0x285e20385968df3) (w 0x108250dc115057d 0x18344e8497b92f6 0x28862d5887293a3 0x14bc2ed4a238b52)) (q (w 0x289e023850a944b 0x2514c59b0be9 0x1294219432f865e 0x28b603e81549457) (w 0xc82517c0790131 0x25342f54321864e 0x28ce1bc83929463 0x17ea51ac5450afd))) (q (q (w 0x8fc3a94a378a86 0x1ae435b4a398482 0x12644bd89aa8d6f 0x28ee03f83de92f7) (w 0x28f6005800301a1 0x139a37dc71f0df5 0x7b238fc53106ba 0x141a51fc2e505ae)) (q (w 0x90c41c4a4189c2 0x1ae43364a438e8e 0x29164a983368cdb 0x17e42fb855f1379) (w 0x26ac182894e948f 0x29262cd84ec9357 0x26f40f683230bed 0xa601483b89497)))) (q (q (q (w 0x9c2042c0490109 0x14842b9427182f6 0x15ae290856a8773 0x15b22b7c5210add) (w 0xd5c20b456d8a42 0x15ce21b88f0882f 0x6da0dac1790369 0x14842b841b782f2)) (q (w 0x150628f85408ae3 0x25820c8c1770321 0xaec05848f18a42 0xaee2908a028163) (w 0x68a296c51b0a59 0x5d40d041a382ea 0xdae1a8836a8343 0x15521b6c35106d9))) (q (q (w 0x5cc0c245558a3a 0x249e21b8926830b 0x287a491c0fb1245 0x894462496181da) (w 0x2560078094844b 0x231ac6350001 0x18cc000462b8c56 0x18ce34081dc8003)) (q (w 0xe5a0eec68703b9 0x1b141cb46818d86 0x1b0e36483968d0f 0xe5a362c6cb072d) (w 0x1c5432643978d9a 0x197637a865c8c9b 0x19a2335c6f50cd5 0x1ae432746698d72))))) (q (q (q (q (w 0x18ce39386328c9f 0x18aa340c7270d01 0x1ca4343462b8e52 0x19be38c866e8d0f) (w 0x235cc7190d79 0x1c2c0ee40018e16 0x1af638586c283bb 0x18d235fc6e90d7d)) (q (w 0x1ba436246358dd2 0x1aa635586a88d87 0x1a92331c6ab0cc5 0xe7c00a46a58d56) (w 0xd5e1ab8014873f 0x521a9c3530029 0xd5400a434d869a 0xd661ac801486ab))) (q (q (w 0x521cdc39b0029 0x1f7400a43a38746 0x1b1642180148d57 0x52364c82b0029) (w 0x218c00a46cb90be 0x1ba642b80148d9b 0x5237ac8470029 0x213c00a470b9026)) (q (w 0x1c6642580148e2b 0x52393c7f90029 0x4c1d240158e92 0x1ca63d883a48027) (w 0xe92004c0090749 0x1f0c394400f801e 0x2c60bd80b0874b 0xd621a6c7af0699)))) (q (q (q (w 0x1e7c355435982fa 0x1b163da86c48d57 0x1b2a364c7ab0d91 0x1f4c36646cb8f9e) (w 0x1ba63e386e88d9b 0x1c2a37ac7b90de9 0x1efc38a470b8f4e 0x1c663de87188e2b)) (q (w 0x52393c7a30e4d 0x2c11240158e7e 0x2560018094844b 0x24007801310b5) (w 0xbf44734729914a 0x1d2635082888e7f 0x254c19a47af8e76 0x17dc117832c8f63))) (q (q (w 0x2002196c5bd1306 0x16123eec8070a8a 0x1641f581cd1322 0xb0419c47f98486) (w 0x20ae4fd84189027 0x210e22f80c30216 0x17842ee8203127d 0x212e2de85f6908f)) (q (w 0x95e12b824d03d9 0x17a2427c0db0c5d 0xf9c1cb48578906 0x334362485f87c6) (w 0x23162ce843090c7 0x161249fc0bf0215 0x132a498c4cf1262 0x99c50d4991890a)))))) (q (q (q (q (q (w 0xd2c12b85c113f7 0x42414181ca9407 0x293612083388507 0x293e28d851d0afd) (w 0x5ce0ba8173038d 0x16fc25884111331 0x104c07a80b49333 0x2d6066811304d2)) (q (w 0xa0a528c05d10b5 0x194a141c67f0cbe 0x14b2078c0f10002 0x132a329c6c30e0a) (w 0x120c42b8705920e 0x36c1444a5388aa 0x115424184ca94ab 0x209c18e878494af))) (q (q (w 0xc5418b879a94b3 0x11544c8431594b2 0x2f406c81049323 0x296e0bf827e94b3) (w 0x1a8a52ec5c10bb9 0x212a52fc2d303ba 0x298630184b9063a 0x17aa000c0010ca1)) (q (w 0x1772328c30d0922 0x12c43944a638776 0x2e431a4a65896e 0x3c00986c894cf) (w 0x35c2174a698012 0x2400786cc94d7 0x18404d4a6d915a 0x180c4254a6f80d2)))) (q (q (q (w 0x28be02e8a2e94e3 0x17a2539c3e7099d 0x37c08443098612 0x3944274a7580a6) (w 0x29de0708288909f 0x17a2490c0fb1241 0x3ec4a44a7991d6 0x29ee25b84329293)) (q (w 0x28be5378a2f10b5 0x29f607a80fb10b5 0x85610a82190bd5 0xaaa10cc603123d) (w 0x1a3253fc27f04ca 0x1a043674a818c66 0x227c42a83ef87de 0x2a0e2ff89828d9f))) (q (q (w 0x212a542c3291095 0x8b44c64a878bfe 0x32a544c1790a42 0xf427e40018002) (w 0x15c063810a807b 0xf2c1e684f88197 0xf601d803c9517 0x1a3a546c65f0e49)) (q (w 0x12e43cc468f8c5e 0x2e42344a8f9172 0x1af431786e5017a 0x14dc18c4a918d8e) (w 0x9fc2cf85dc9527 0x179254bc2e3152b 0x2a342db4a998a3a 0x2a6e1ba8506951b))))) (q (q (q (q (w 0x123426683c90bc9 0x27e04f8000953b 0x284254fc02d06a5 0x281c0e64a1180a6) (w 0x1f3c16a4aa18216 0x56c09142d585c6 0x2a7e0bb8a9e9547 0x254e19c89530b6d)) (q (w 0x10ca552c0fd0529 0x20dc5344aa788fe 0x35c1b28aa694d3 0x2aa61808336954f) (w 0xbac555c537123d 0x2abe2ff8900955b 0x286a558c01306a9 0x2a4c2cc4ab38b82))) (q (q (w 0x8ec4af4a938696 0x6bc2844ab5846a 0x17fc5564ab78ab6 0x2400786f49573) (w 0x28ba55dc87d0026 0x1a9c1874a2f82b2 0x2af62cd85fa8d4f 0x2afe32c86b10669)) (q (w 0x17aa560ca190215 0x28c419b4ac391d6 0x11dc23787289463 0x2b1e2e085de958b) (w 0xa220a1c66b0285 0x57c1a54ac98dbe 0x57c5494acb84ba 0x97630b825d0816)))) (q (q (q (w 0x10ca549c5430bc9 0x7b2566c0d706ca 0x17042858507045a 0x17842ee85370b36) (w 0xfcc1ff8728959f 0x235e4c288d695a3 0x17a2569c5c10bb5 0x8bc52547058e0a)) (q (w 0x2ab6556884b1306 0xcda56ac55b0a19 0x14dc2ed4ac19582 0x18ba56bc1ed131a) (w 0x296653a8a590196 0x142253ac00f153d 0x120c3614ad98b36 0x120c3634adb891a))) (q (q (w 0x4c5364add891a 0x2b0c3754a6d915a 0x21d425c878c9587 0x26b617e89ac95bf) (w 0x251a48cc9190995 0x247a4a3c60f05da 0x281c0844ae18bfa 0xa0c19b4a078396)) (q (w 0x90426686f70d6e 0x2b9622e84ca95c7 0x7b21f4c3e9099d 0x2ac2573c259049e) (w 0x1ba2558c36f06ee 0x2ba64508013001e 0x1ab2575c85f099d 0x12dc2164aed9592))))))) (q (q (q (q (q (q (w 0x1741c94aef86de 0xe4a579c37715e3 0xbfc5644af587ea 0x141c11681b49593) (w 0x19644f84af78a16 0x174205839293e3 0xe4c1d8840e95f3 0xe4c012838a881f)) (q (w 0x2b243568336804b 0x65c1424afb85fe 0x2bfe47585e695fb 0x260c580c22f0add) (w 0x298c5704b039096 0x2c1617e828494c7 0x1d92583c965066d 0x2c26229845f0dae))) (q (q (w 0x2c2e1bb80ff0865 0x241e26589070bc9 0xc8c2fa4b0d8a8a 0x96c12889bd03da) (w 0x94403e8096961f 0x157c19585f49623 0x2c561828a309627 0x2c3c2cb4b178922)) (q (w 0x2c6630285ba961f 0x1e3a58dc4470b4d 0xf4c2b84b1d81c2 0x38417e8288963f) (w 0x2a2e54584cc9643 0x91a591c03f06d5 0x6741434a819502 0x67c1454b2585f6)))) (q (q (q (w 0xf241e284f8964f 0x8404b4a8b9516 0x123c26640218132 0x2ca6257842c891f) (w 0x13ea50fc0e1143d 0x73c2844b2b8a86 0x2cbe2f18b2d8a0e 0xe7623e839d08f5)) (q (w 0x137223dc6f30e45 0x2cc6255847d87e2 0x9c1de813300e9 0x9e04980990402) (w 0x1762099c3751385 0x169a100c52f0c2a 0x1c4c2c143bd882e 0x2cce29384ee9387))) (q (q (w 0x13ba513c045144d 0x14c42cc4b358a62 0x25a64b484ca966f 0x6da59cc53b0bb5) (w 0x2cee027822d0a0a 0x161259ec60312dd 0xfac4ed4b3f87d6 0x15142f54b41848a)) (q (w 0x2d1618284911687 0x2d1e2c189d9099d 0x98a5a4c47f1241 0x114c4b44b4b844e) (w 0x14cc0c684e8969b 0x141c1c28508969f 0x2d4624584cc870b 0x139a5a9c4e109d1))))) (q (q (q (q (w 0x26ec27d4b5589c2 0x2d66270838496af 0x11e25adc0e90841 0x18242fb4b5d8732) (w 0x270e4e1865a96bf 0x25a24ddc9bb0bcd 0xa1a5b0c4570902 0x3a42114b6382ea)) (q (w 0x2d9e27085a696cb 0x21745b4c5af1081 0x2db61b084ea96d7 0x117c415c82b0209) (w 0x16cc3fb4b6f8186 0x2dce060810496e3 0x10625bac2fd066d 0x23925bbc0c308be))) (q (q (w 0x2102472c48905fe 0x150c5ac4b7196e2 0x2dee1a88b6496f3 0x1b8a506c4891419) (w 0x157c2fc4b7d8e92 0x2e062d5884096ff 0x1be65b286f90b6d 0x141a5c1cb8110b1)) (q (w 0x2e1e2b18b8586e2 0xd325c4c5570be5 0x17821a6c0130012 0xb9c2ee4b8b85ce) (w 0x14bc48f4b8d8c06 0x2e461ba8390971f 0x2e4e2ae84bb0bf1 0x14ec2de82e50bb5)))) (q (q (q (w 0x15144dd84f8972b 0x2e6605b88d2972f 0x2c4a5cdc53b15c1 0xa8c5b84b9d8b7a) (w 0x2e8630985ba973f 0x108c471c8e30209 0x21040648a0a9747 0x17f425d85f6974b)) (q (w 0xbfc17e88610f12 0x238c2134ba785e6 0x247621c891c9753 0x239a5cfcb9f1051) (w 0x109e21386e30d42 0x2dda5d5c5fd1095 0xbfc19a86af1222 0xbb43708768975b))) (q (q (w 0x2ebe1a885b30fee 0x16ea576caed0669 0x3b42134bb18c0e 0xd445cb442785fa) (w 0x2ece30d85ba972f 0x23725dac30d14ed 0x1342174bb785fe 0x10ec2dd4bb9885a)) (q (w 0x2e5e2898b969777 0x504335c66b0d3d 0x1bac5724bbd85fa 0x2ef45904ae593ca) (w 0x6ac2854bbd81c2 0xf44208800e977f 0xe4c1d884310866 0xf46022804b0876)))))) (q (q (q (q (q (w 0x2eca5e0c0fb0869 0x14bc2744bb38872 0x2f162fe8b6a9787 0x13a25e3c15d09b1) (w 0x2c042fb4bc984f6 0xbfc5cb4b018be6 0x2f2e24489b6972f 0xd2a5e6c59d0bb9)) (q (w 0x12dc49045898b12 0xde42708bbe979f 0x5043358288977f 0x2f4625389208cd7) (w 0xe325e9c3fd09ad 0xb8409b4bd586ba 0x3c1a64bd782d2 0x2b4e2978ad2869b))) (q (q (w 0x16521a6c8530699 0x8342a04bd98446 0x2f7627084ea97b7 0x24f25efc49d12b1) (w 0xbfc1444be18c32 0x21625f2c0e917c7 0x15025f3cb810b76 0x18445b54be98416)) (q (w 0x10f45c0885917ce 0x1fda5c0cb8110b2 0x20441a882a5174a 0x2e9c259834c974b) (w 0x1e242de8bab14c6 0xbcc17f82fd10c2 0xbb44148241066e 0x1fdc3b4885d0546)))) (q (q (q (w 0x21042d98b6f0b5e 0x20445c08849069e 0x2dec07486e30d6e 0xd365d287db1022) (w 0x21121a7c2410b05 0x21321a6c34d1776 0x1ce45e585e516f2 0x12241a8841f0c7a)) (q (w 0x21823b4cb811092 0x1da61a68769178a 0xf464df83d115ed 0xdd442982a509c2) (w 0x1da63b48b71108a 0x13841e8c37507a1 0x1f6c1528b708f13 0x20a43b4884d172e))) (q (q (w 0x21742fe88610c26 0xd36408834d16d2 0x17aa3b4c2ff0bcd 0x183c5b548299212) (w 0x10ec1a688550b76 0x2dc630785ba96d7 0x2394430860f171d 0x21744208b7b175e)) (q (w 0x2e04424881116d2 0x2dac422834d10aa 0xbb449b434d973e 0x16f41768a249023) (w 0x16641e98590908b 0x21562ff8b9c9093 0x1eb642887ad1501 0x2e0a27ec4fd1099))))) (q (q (q (q (w 0x122c265434d869a 0x2146208842e909b 0x24da430c5a109cd 0x17fc2ec4a818c2a) (w 0xa525b4c5bd0a5e 0x18544ab4b6b8652 0xafa5bdc40712af 0x4c362411b8236)) (q (w 0x2e06436800f0012 0x1fd24fdc32313f5 0x30c06487670dae 0x2e3e01681909707) (w 0x166c27484e7040a 0x183c29789370bb2 0x2e761768766972f 0x2b1a51dc3f51475))) (q (q (w 0x25a563c1ed05ba 0xf4c0f68203041a 0x2eac4c1832b0646 0x2f7a5cfc07f0976) (w 0x27da5d2c46b0822 0xff40074ba78c02 0xc844b74baf87e2 0x2f2e0748288978b)) (q (w 0xacc0f64bdf8dbe 0x2f9e2ee85d90416 0x2ba6450800915d1 0x15ba594c4111651) (w 0x10825f5c23107ba 0x18f42104bed8912 0x239c0768bef8d3e 0x2fce2d787b297e3)))) (q (q (q (w 0x13ea55fcabf0209 0x8fc56046db8db6 0x16ac3d94ac180b2 0x25ee071897a97eb) (w 0x4125fbc1af1409 0x2fd43e44bf9951a 0x42a5fec29b17f7 0x9040b94bff80b2)) (q (w 0x300637e84fa82e7 0x18445fd4c038d3a 0x145c150879c980b 0x1f2460289a0980f) (w 0x2e6c5254bf597ea 0x26ce4d98420980b 0x2e7c5704c0981d2 0x5642de88451602))) (q (q (w 0x1d743e8877d05da 0x30c23f84890916 0x1eec3e081710842 0x2ff43d280e917ea) (w 0x42402c873d0f66 0x1a7c32e863d020a 0x1e740ba80e90516 0x1cf65fe87a5054a)) (q (w 0x1cf43dbcbbb0f6d 0x2e7e0c689f28e7b 0x1df417685651809 0x1224245875d0fa2) (w 0x2d6421080c308fe 0x197431e81050f66 0x1edc074828b0d3e 0x1f040b881750e7a))))))))) (q (q (q (q (q (q (q (q (w 0x2fd43dd8bfd0f4a 0xb042ef417197f6 0x16144a984530a4e 0x5d612283eb099e) (w 0x1ea43e281730f39 0x1f24309860f054a 0x1b7c33d871b0b6e 0x2a6a0b9c1710d3a)) (q (w 0x15145ab473d89c2 0x24b45b1475d91ba 0xa8c5fd477d866e 0x2ff43d282ff0f52) (w 0x1eee2fe8bfa8f6f 0x5cc5b187b70fa2 0x5ce0b88bfd0f4a 0xa943ce82410ef9))) (q (q (w 0x5c45fd860f0f8a 0x1f445fe87a505fe 0x1f1460387c88efb 0x1e760b886170c26) (w 0x1e743d487bb0ef9 0x179a0b8c17102e6 0x167421a4173930a 0x11fc4db477d8bf6)) (q (w 0x5c45f987cc8f3b 0x1e961da839482e3 0x29ca3d4c557165d 0x17fc51247b788b6) (w 0x1f0623a85dc8f77 0x3a43e2c8e517d9 0x1f3634b86fe8f93 0xcd23e8c55f147d)))) (q (q (q (w 0x12242654985860a 0x2a6e1358a1a94e7 0x5c43d085b30f65 0x16641e983b882e3) (w 0x8cc2c847a18b22 0x2f6a3d9c3390a86 0x10dc5e843bf877e 0x2d8e3018b9496af)) (q (w 0x298a422c5ff1089 0x18442dd4a638b7a 0x8961d08224972b 0x280a329c51b0ca5) (w 0x1406a4a0382b6 0x17f453140d381a6 0x280e1738a0281ab 0x298e3f680650ea9))) (q (q (w 0x2f463f6805f10b5 0x2f6e22a845b072d 0x2fe0b880bf14cd 0x29d2408c4751021) (w 0x14c0e44a678026 0x18044c141998332 0x2fce12d859894eb 0x122c41f8aad0f0d)) (q (w 0x20dc3d5847f0912 0x2fd60cb828a955b 0x2ab4471c8e30841 0x203c074843d1062) (w 0x2fee21d882f0536 0x20cc53485590709 0xa2c36b819708de 0x251c307859f0b46))))) (q (q (q (q (w 0x16fc23786d697fb 0xbb43078936980b 0x28942cd84e8980f 0xbb413e8c0b8a5e) (w 0x2eec4174c0d8c1e 0xe242c74c0f8c1e 0x16ec27385611823 0x28940c6859b03da)) (q (w 0xbb4307852f15a6 0x1b8c3508bfd04fe 0x303c55680e90842 0xbb441b87ab181a) (w 0xa6c40782a50fb2 0x29a460384751062 0x2ab63078c05128e 0x20b40618bfb0b75))) (q (q (w 0x2ab63078aad0ece 0x1a3a5fdc0dd0845 0x1a3e0b882470f5a 0x1eb629b82eb0bc1) (w 0x26225fec0dd0841 0x108420f80dd06ce 0x104421a498982e2 0x3ae075828a980f)) (q (w 0x52606c5650bf5 0x1d4400780090026 0x304e2fe89828ea3 0x194a60ac4750bbd) (w 0x7d62be858303ea 0x10ca329c909136d 0x1792023c043008e 0x125421049098926)))) (q (q (q (w 0x1b041b6449581c6 0x100c1fc80088d83 0x100e3008a8487f3 0x132a60bc53b0bb1) (w 0x189a60cc4cd0756 0x5c4315462782e2 0xcbe0b8832e8c57 0x18d2317c1710c5d)) (q (w 0x5c44af463582e2 0x1a2e0b8868a92bf 0x18ca342c1710d09 0x5c40ee463382e2) (w 0x3c60b880f083bb 0x2ad249cc1711271 0x5c452f4ab582e2 0x29660b88a5894bf))) (q (q (w 0x2548c1711521 0x5c404f400182e2 0x5c60b8884e813f 0x213e439860f10dd) (w 0x306e2a5854f112d 0x68631a86730341 0x191a35ec6bd0dc9 0x238a02dc05b0c4e)) (q (w 0x191e061862781d2 0x4c004800f0e31 0xffc2c746e59112 0xcbc1cb4c1d8a6a) (w 0xce417a8ab4983f 0x5cc1434c21866a 0x6760ce85510616 0x154620980f7085d)))))) (q (q (q (q (q (w 0x176c2f085bf08f1 0x1f463e88b3c9847 0x309606480c10ed5 0x1434377c1790ddd) (w 0x2cc2278120984f 0x30a607188e28243 0x30ae0d5837d0a15 0x30b624384810d8d)) (q (w 0xa2445dc92d1175 0x263c39a4c2f85fa 0x144c0cb85e7038e 0x14942ed4c318a8a) (w 0x16a44544c338a3e 0x14240278506986b 0xdb261bc5230a42 0x21b261cc6c70d72))) (q (q (w 0x65c1434c3b8b56 0x27d60cb89f4987b 0x147c0e3817f09d1 0xa8c5c74c3f8a46) (w 0x147c0f284e709d2 0xb8c2ed4c418a46 0x16a42d688a9100a 0x310e452851f0a4a)) (q (w 0x185c61a4c459882 0x30d662088a5188a 0x41a620cc3b1149 0xd1c6214c458cbe) (w 0x311e29589389887 0xc1c1e5848307ce 0x13fc2f285830afe 0x25544758717187a)))) (q (q (q (w 0x30fc33a867f0dbe 0xa7440f8197033a 0x144c42985190466 0x22842a28c430fd2) (w 0x2a9c2f2419d986a 0x2554475828b09fe 0x65c61f86750dbe 0x144c21c829d103e)) (q (w 0x1a6461f44838a8a 0x207c07481970516 0x120c43e8513053a 0x1fa4119819d1112) (w 0x67661a88a11886 0x67445483431865 0x17d4456419d868e 0x14941a3819d0687))) (q (q (w 0x17d20cec33f0a42 0xb5461943478c12 0x13a216ac1eb1152 0x756291851f03aa) (w 0xa740e8419d833a 0x148c2908509186e 0x264a0cec19d112a 0x1640e541d181d2)) (q (w 0x146619786c08907 0x310a34cc5b31009 0x2e3c273419d833a 0x147c0f286c189d2) (w 0x12c0da48538a46 0x30d623c85de954f 0x109257dc0e915f5 0x1ab2212c48911ca))))) (q (q (q (q (w 0x29e619b88e594f2 0x1e4c45684b90bf5 0x149417982fd05fe 0xddc57c4c438a42) (w 0x2bec43e841306ae 0x214c01682790b4e 0x1f0c29284e709d2 0x20dc11985230a3e)) (q (w 0x6740f2826104be 0xa6c42947c383d6 0x1f0e0ea87c3103e 0x14842dc840b0b1d) (w 0x794130825f0a3e 0x7543e181eb033a 0x35c14a47c39882 0x182c2c74af985e6))) (q (q (w 0x103628f8521081a 0x182e291851f09d1 0x31261b480ef0845 0xbcc23f83e11285) (w 0x18142fa85f30b1e 0x10344448c3b114a 0x97c13087c3115a 0x148429281e503aa)) (q (w 0x20dc119851f03d6 0x152449c419d833a 0x79613a833883ab 0x97e14d829f10a5) (w 0xcec444895d106d 0x16ec23f84d105e6 0xb042908c130bea 0x147c2ec84531866)))) (q (q (q (w 0x30dc0da42758a4a 0xa9c429433b8a12 0x21f216ac2d5081b 0x15142f584891776) (w 0x22842918385112a 0x147c290819d0b22 0x236c467887c89a3 0x11d443687730186)) (q (w 0x23ac32c84d11112 0xb0419a86ad0d62 0x149428f85d91866 0x207c16a883705fe) (w 0x22a413a88ad04be 0x7ac290833a84eb 0xa8c20641eb8a46 0xcee4b68bca85ab))) (q (q (w 0x149417982ff0685 0x16c440243438a42 0x9d613a82a5081b 0xcdc358898f187d) (w 0x65c28984d18482 0x1fa40f588950a93 0xb5441b834304ea 0x1644450825f103e)) (q (w 0x67628f8521033a 0x3a417f87af0bd5 0x8f449c42758912 0x97e12f881e8687) (w 0x228415285490fd1 0x22241c288950c1e 0xbfc29185210c22 0x20dc0ce85fd115a))))))) (q (q (q (q (q (q (w 0x97c436869905aa 0x109427b898684bf 0x3a417f82750912 0x233423f8b5a8a93) (w 0x310c33a85fb10fa 0x65c2688c3f05e6 0x207c3f482410a26 0x20dc292829b054a)) (q (w 0x1484597889505aa 0x67430288a10a46 0x134612f88a9081a 0x21b454f8b4915c9) (w 0x21f429f84130f26 0x1fa42d38549032e 0xa6c1528279103e 0x16e416a88370a4a))) (q (q (w 0x225412f88a9033a 0x13444568521070a 0x182c28f852309ce 0x9e612f88a9081a) (w 0x225428fc2411861 0x207c0f587e905fe 0xb5441b829b054a 0x186c45084d1115a)) (q (w 0x5fc0ce82791112 0x97c454840d0c16 0x7ae48c8338833b 0xcca12fca110c69) (w 0x179213cc8dd129a 0x164a16ac48d0a9e 0x674620440d8816 0x13460b88104833b)))) (q (q (q (w 0x8a2290c2f90bcd 0x102426b4229886e 0x133422b885e8a47 0x39c19745258996) (w 0x217c266460b81ba 0x1dce47589b68d33 0x257a3c9c40909b5 0x2e2a3e1c30305f2)) (q (w 0x13fa3f4c61908ea 0xf2449c48058326 0xfa623083e88793 0x13ea40fc3e317b5) (w 0x16da41bc21b043e 0xfc0e547b18f62 0x160a1b6c36d006e 0x100a1e3c3cd078e))) (q (q (w 0x180442543cd895a 0x214e0fb895e8807 0x2b52436c2e31739 0x1854408487d835e) (w 0x222608a814c9023 0x280c2fc8b4b0695 0xb84301884516c6 0x22560ce815b063a)) (q (w 0xfc4204800900e5 0x4f410685390b7e 0x1fa417385dd09b6 0x6740b4861908ea) (w 0x229629785989143 0x142a454c5bd1719 0x7c0e641b38366 0xb2413b401f8036))))) (q (q (q (q (w 0xc1c2f448ad8302 0x246615785e8919f 0x67418b87ab0641 0x253629784ee9287) (w 0xbde17b83010d09 0x1da2bec4f70af9 0xc5c538421d843a 0x261e2ab850892db)) (q (w 0xc5c2fb4ad589c2 0x2d260cb84fe95cb 0x29d25a5c59b09cd 0x67418d4b5b8aca) (w 0x7b60ce81ec8637 0xc6204ac19d0129 0x67416e4319833a 0x275e0ce89d685bb))) (q (q (w 0xc824c5c19d1315 0x67451f4321833a 0x26360ce898c947f 0x22525c19d1495) (w 0x6745014009833a 0x211e0ce88469407 0x3a12bc19d04ad 0x674009400f833a)) (q (w 0x9760ce825c8027 0x2b5a567c19d159d 0x6745734ad7833a 0x2c3e0ce8b0e95cf) (w 0x2f9a558c19d1561 0x6741e84b8b833a 0x2e360ce8bc487a3 0x2eba3c4c19d0f11)))) (q (q (q (w 0x6745634b9d833a 0xfe60ce83f8958f 0x309a533c19d14cd 0x6743774baf833a) (w 0x6760ce87d08ddf 0x1efa0fcc1f90309 0x5e43e987c715aa 0x7e60fc81c68f7f)) (q (w 0x257a3e8c0090e4d 0x4c3854ad585f6 0x4c3654bc58012 0x4c00787d097cf) (w 0x61c29984e88fa3 0x30c6389857e984f 0x30ce00480130d55 0x2dfa61bcb131495))) (q (q (w 0xcac0f64b7f8656 0x30fe29d891e9877 0x1e0a620c0c90fe5 0x1a40174c438192) (w 0x240078be69897 0xb0c164895e97cf 0x313e1688760989b 0x2632628c0c90ffd)) (q (w 0x3244034c538abe 0x30361958c0c98ab 0x7b262bc18917b9 0x7b212ac24b04aa) (w 0x12fa18fc325063e 0x12fe425896f07b6 0x263262cc46f14d1 0x30742ed8599044e)))))) (q (q (q (q (q (w 0x177260ec53507fe 0xed41c74c5b931a 0x317e2d184e898bb 0x2f12619c00f1865) (w 0x117c3bd4bc5801e 0x182c1e2839698c3 0x31c2668a571832 0x7b2631c3510912)) (q (w 0x31c1974c658b82 0x15342f34c67817a 0x128425587d098d3 0xc7c4e781ec98d7) (w 0x31b62978b4a939f 0x3ce07c80f310b5 0x15ba07cc0c30eed 0x169c2fd84170742))) (q (q (w 0x13bc1df802e98df 0x27664ec8582877f 0x1dba638c0c30ef5 0x39c31a476f8186) (w 0x1084631841e98e7 0x1d6a631c63d0de6 0x2fac0a9475b8186 0x1be037813498eb)) (q (w 0x26da480c5fd1201 0x108463bc63d0e72 0x1f0630887c098f3 0x26dc2f28b791001) (w 0x31f60c389f298f7 0x16ac14f82991011 0x32062ad850898ff 0x27ee0f689bd13f5)))) (q (q (q (w 0x69c606856515b1 0x18fe31f8b6495b3 0x3b4641c48b12d1 0x321e32f88da990b) (w 0x1ca2255c4ab0e51 0x1b5c3bb4c898966 0x2afa645c45308be 0x323616082ed01f2)) (q (w 0x7b2647c2450ea9 0x272c1c54c918a76 0x197c1ad83650dee 0xe5c624832e9397) (w 0x8f42c248bd917a 0x3256113850c9927 0x1b8a64bcc67072d 0x16bc44d4c45988a))) (q (q (w 0x326e2d788249933 0x32761b4819f135d 0x121c1f183670c81 0x32861b28b64993f) (w 0x223a623c529188d 0x11cc0094ca38b5e 0xc745af4ca588da 0x202a653c78316bf)) (q (w 0x1ce463d4ca98b5e 0x1fd2656c63d1957 0x32be3f980e90f8a 0x201a658cc6710bd) (w 0x27c40844c7b98f6 0x1a7c32e88da93e3 0x32d607482891967 0x22dc3cb85bd174d))))) (q (q (q (q (w 0x2e9e17982ff05fa 0x76409e82490051 0x216c5e8815d034a 0x23bc0f683610f2e) (w 0x9a445b89f309d6 0x9fc49585a304ce 0x2dc07c82ed08ea 0xa60c487cb0372)) (q (w 0x108265bc239066d 0x32e60748b7d96fa 0x22d4074802911a5 0x22345d385ab111a) (w 0xa325d3c5ab116a 0x196c36f87130afa 0x319c0828a0b0caa 0x27ec56c8899193a))) (q (q (w 0x1ddc293853b115e 0x131c5ed85df155e 0x3a43e5845308be 0x1e5c243847f0b7a) (w 0xe4a2bec5ab0916 0xd841b283e117a2 0x1bdc2758b65099e 0x1d242d182690dc6)) (q (w 0x62407481b904fe 0x323465c857d1732 0x106c262843f116a 0x3a45d387c5116e) (w 0x15a42fd457d8b56 0x278439484bb0e93 0x324c49c49e18b4a 0x196c1e584c70e26)))) (q (q (q (w 0x2dc0828a0b0c4e 0x14e44fd89e104fe 0x22bc2ef85270a76 0x11543bb8b6905da) (w 0x1f2c229845f08b6 0x2b662de80e90b56 0x13a44fd85d113c1 0x168c425899d13e6)) (q (w 0x2dc07c82ed04fe 0x20aa4f0c5bd0f96 0x27840828a0b1396 0x1e5c56c896908fe) (w 0xbcc17a82fd05f6 0x1f1421f88b70afa 0x16bc45a8ba7098a 0x20ec41180e90312))) (q (q (w 0xd3420d82a1054a 0x27e22bec5ab18fe 0x233465049cb80a2 0x2da623a8bc695b3) (w 0x18445b489c911a5 0x1e0c23f85af1016 0x2ec440688ef11da 0x31fc3f980e9087a)) (q (w 0x16ac2be88090ffe 0x27dc2de8ca891df 0xbf440687830c0e 0x1ffc47782f305fe) (w 0xa9c3fa8c7f0fe6 0x23be2be85ab1012 0x203422e890b1015 0xa9c3fa88ef0f8a)))))))) (q (q (q (q (q (q (q (w 0x202463f87f301d2 0x6824fbc5ab0afa 0xa345b288bd007e 0x31c35686df119a) (w 0x2afc19a8211017a 0x16f42ee82c105ba 0x27dc40587630b72 0x117422f845b08aa)) (q (w 0x20343d1834d08a6 0xa9c3fa88ef0f8a 0x6e42d580e91012 0xfe2be8c7f0fe6) (w 0x564048814b0269 0x201c5a0874300ca 0x149c29b8203041a 0x2dc4e482dd15c2))) (q (q (w 0x292c469832b0f46 0x202c2fe8bab0656 0x25a43c1847f0b5e 0x20343d1803f1906) (w 0xa9c3fa88ef0f8a 0x202463f87f301d2 0xce201fc57d0b56 0x200435b8c9f0686)) (q (w 0x21542b286e3100e 0x11fc16082dd0842 0x16f45d5896f0bba 0x115440587630bfa) (w 0x114c22e845f08b6 0x2eac65440918f46 0x1e0c048896908fe 0xbcc17a82fd05f6)))) (q (q (q (w 0x23bc3e2880d007e 0x1fcc15380e90fea 0x31fc1a6857d1012 0x158c53a403f8b56) (w 0x157c1258a168297 0x14c41ae84ee8343 0x6844c68a248407 0x12ec64441a18b7a)) (q (w 0xd0e22284788497 0x15f623f848b194d 0x22f60f686ef1901 0x23be23584710fa1) (w 0x27de0aa8beb0bf5 0x285e0c5836109dd 0x265e0c3899703b1 0xa2a55fc5b3007d))) (q (q (w 0x122c6144b418326 0x122c17e8bf09733 0x2f1e1f584ce974f 0xa525e8c62f05ed) (w 0x22fc3cb4bf1864a 0xda41b38c1e98ff 0x32361f585829913 0x262649c245066d)) (q (w 0x12244464ca180fe 0x172441d890f0c32 0x32a631a87c2994f 0x1441b283e10725) (w 0x1bb40858995099a 0x1b4c488865f119a 0x106c262843f0db2 0x1b661228b3e8da7))))) (q (q (q (q (w 0x25ba56ac2f515a9 0x2f0a59fc5650656 0x2d0a65cc2010b36 0xc8425f4cbb860a) (w 0x247c2ee853b08de 0x32fe24c8c28997b 0x14e41ae8b4b0bb1 0x33063508be29697)) (q (w 0x2e8e07383691745 0x3222661c0e30209 0x107e20f87b71322 0x331625984bb1789) (w 0xe1262cc47718b1 0xb9c3e04a939526 0xf6c1ee82b88f83 0x11344df42b98ace))) (q (q (w 0x8b41178cc78462 0x2d8c18d4cc98ae2 0x17d41ed884a9997 0x26e42fb4ccd8b7a) (w 0x29a40f68445088e 0x247c06a85dd0a76 0x33224dcc5bd0f56 0x9642cc4cc98572)) (q (w 0x139c2748389171e 0x966309852f09c2 0x1082396c72d157e 0x16cc3f980e9195a) (w 0xa742dd84890e5a 0x2ffa396c6130546 0x271e4e38b8f9182 0x32b607481971365)))) (q (q (q (w 0x122415188010fe6 0x333c15187d4999f 0x2afc39685b3053a 0x311662284208e5b) (w 0x184c4d082a30ffd 0x2032396c72d0b66 0x33462de8ccf8546 0x334e17382e31391)) (q (w 0xc6c2378ccd0fa1 0xa8c40687a31392 0x17742ed83bb0a76 0x334e6698cd10c26) (w 0x33343e8c4450fa1 0x23dc5b1831b1096 0xa8c40687a301aa 0x15f43134cd58c26))) (q (q (w 0x3354171880d19a2 0x33462d9872d19a6 0xb8c66bc29d0fe5 0x16cc3968cd119aa) (w 0x212c23f864699a3 0x1e8c3e0831b0ec6 0xa8c2de86130ffe 0x33443968ccf16c6)) (q (w 0xa8c66b472d8b66 0x1cb62d9872d199f 0x158c2b282dd1371 0x33463d584e116b2) (w 0x20ca66ac9a11061 0x1ce44db85e516f2 0x335e24484210c7a 0x33525a0cb41137d)))))) (q (q (q (q (q (w 0x1fd4556883919ae 0x203a66cc72d0b66 0x33760748cdb8536 0x1cb42d987f519b2) (w 0x1bf45958c1299b3 0x65c5be869d08fe 0x20cc4a1880f0512 0x33341798cd10a76)) (q (w 0x1d9c4368c59123e 0x2afc3ec80c31706 0x20fc2de85b30fea 0x292a37ec72d19b2) (w 0x212c195898d187e 0x21b423f88e290db 0x1eac37e8b990f0e 0x336441f85b30fea))) (q (q (w 0x33743968cd50e5a 0x1bf639685b30fea 0x295c02983e31521 0x4244b484cd0f6e) (w 0x1bac371865f018e 0x250e2448421119a 0x2cae5568cd71071 0x23d439685b30fea)) (q (w 0x33742e486fd11fa 0x1bf639685b30fea 0x20d42d982a31005 0x96463d46fd8dfa) (w 0x18f439c82a70b76 0x122466780e90842 0x310a12cc6130546 0x144c500880704ba)))) (q (q (q (w 0xb9c12c8801032e 0x1d0c35087a31392 0x1084371865f13a6 0x1f5466780e90912) (w 0x26ca12cc2a3054e 0x3a412c8c45037e 0x12242d987d5199e 0x96637e82a70546)) (q (w 0x15f46678cd30c4d 0x16cc151880d0b7a 0x286c0f6425984b2 0x15f61ed89ce84bb) (w 0x15c2396c1af198d 0x15f618f872d0afa 0x16cc3fa80e91655 0x16cc3fa8cdb04b2))) (q (q (w 0x26344f4472d84b2 0x2d642b185651372 0x27a23d5c7ab09c2 0x2ab44f449b9854a) (w 0x26e43ec85131072 0x23f441f87ab1066 0x1bf42e482590e5a 0x1bf621e881884b3)) (q (w 0x16ec2d9843d0ffd 0x1cb612c88f50546 0x16ec396843d1061 0x1ca212cc25911ea) (w 0x23dc1dd872d888a 0x33342b28a3f123e 0x2d8c18d884b167a 0x8c422647ab8f96))))) (q (q (q (q (w 0x23d62d98808889b 0x22da4dcc35d1845 0x63c27547ab8f56 0x7420c49e986c2) (w 0x2cae025850a955b 0x299a5b1c2a10fd9 0x16fc573835d1092 0x2b9a424c4e909ce)) (q (w 0x5f45e14a6795a6 0x166c4244ae782ee 0x21262978a2515a6 0x332c51f85651679) (w 0x2e0e2b28508967b 0x308e40385170fa9 0x31663f28517112d 0x31ee1b0818b17b9))) (q (q (w 0x22ba663c73b136d 0x333e3e585131092 0x23d2668c25911e9 0x250c4464cd385c6) (w 0x3e442c88a302d2 0x335e24488ec99ab 0x189c244849911f1 0x228c2e4894291f3)) (q (w 0x208c0748cd990b2 0x95c0394cdb852e 0x11d42e08539027a 0x336c44689330fd2) (w 0x3e405b87cb0696 0xa5c41180e919aa 0x2c57b4cd58b92 0x1704261812306e2)))) (q (q (q (w 0x24cc23a88a117ae 0xbcc18c8cd7111a 0x2dc07c8c0519aa 0x3a42f181b90836) (w 0x212445782971046 0x48e2708b9f0f96 0xa5c41184890c4d 0x89c1b8850c8987)) (q (w 0x14e44238729139a 0x1f2c60287e908ea 0x27364e68c948fd3 0x54c04980ad14a1) (w 0x2734131807f02aa 0x1ca403a837107e2 0x98e1a5846b08e2 0x136c2df83f10e51))) (q (q (w 0x11fc131893d1696 0x1fa465f87970c4e 0x6e41a584c3111a 0x1f2c42482971046) (w 0x13844f48123173e 0x98c18c8c7e84c7 0x27a45cf812311f2 0xa5c41187cb09c2)) (q (w 0x16cc404889904b2 0x38c3cb412384b2 0x226409187aa84c7 0x16cc4048b6304b2) (w 0x48e12c8cd304b2 0x97614a81af04b9 0x23640f6844d0a15 0x28ba226c26b051e))))))) (q (q (q (q (q (q (w 0x44c036872907ea 0x130e09b813d022e 0x3a43138cd9115d 0x329c66882971046) (w 0x96430c888d0c2e 0x48e2e48123121e 0x1eae3f682a111e9 0x247a091c12304b2)) (q (w 0x228407c47e98a72 0x300c14548a1816e 0x2124457854511b3 0x333c3e580e9032e) (w 0xa5c41148f984b2 0x334412c88f914a3 0xa5c656882291f3 0x122c44a87969697))) (q (q (w 0x1f2c07c88a1111a 0x32cc146489588fe 0x23642a185f905e6 0x333c5a5847f112a) (w 0xa5c411819701d2 0x334447c88b70372 0x1eae12c87ab04b2 0x334452880e918f1)) (q (w 0x22bc65385c9121e 0x96409187ab0c2e 0x1eae20388a48247 0x48e12c8cd30245) (w 0x48a44acae70f8d 0x1a4c13b41238b56 0x7b43778b828d27 0x22961ae899a9143)))) (q (q (q (w 0x96409185ab1075 0x96623785dc8247 0x7b212ec31f04b9 0x2adc2f088f98a6e) (w 0x243e2ee859b0b82 0x2e124cdc32303d9 0x8842c84a518ab2 0x2a6e54d81ec956f)) (q (w 0x102c2668b8f0ea1 0x2e323a8c3e107e6 0x2b9e16e82ef0abe 0x2ada5a5c5610b1d) (w 0x1cb42fb4ab7845a 0x14d45c683210aba 0x1f2c48f85dd0a6e 0x1662396c5ff0b7a))) (q (q (w 0x1b04274838903fa 0x16ec2708b5516c7 0x2e162a1858e9707 0xb725b1cb6309cd) (w 0x14bc2de891f1626 0x6dc0018190971f 0x35c1018b6b040a 0x11fc22288e308f2)) (q (w 0x28945738b13150a 0x241c35b87b2840b 0x203424484cb0dee 0x14bc5cc8783040a) (w 0x48c3ff87a308a6 0x2572102ca250582 0x2034244896915f2 0x272416e8ae7156e))))) (q (q (q (q (w 0x168c51282c1040a 0x26845b187ff0b36 0x16ec2d987a30552 0x183c5cb84531706) (w 0x23d429781230662 0x16fc23785de840b 0x257611085928f67 0x24aa55bc3231875)) (q (w 0xc7c0aa4af988ea 0x4d610681349707 0xb72106c3f50125 0x2a4a5ebcb8d0aca) (w 0x149c16f4a938b36 0xa4428642df8bc2 0x2f5e1778bd69807 0x1c4261dc56f12dd))) (q (q (w 0x168c2264c798326 0x6bc563444d863e 0x113412e82950b9e 0xf961f284cc889b) (w 0x2a6a2e7c5c11921 0x2a6e2ef853b063e 0x176263fc5bd1979 0x1f0a648c53908ee)) (q (w 0x32c6544c958d86 0x197c35b8241066e 0x39c0298c44994f 0x32a66648b58988b) (w 0xa52656c68b0d31 0x2d6440d4c7998f2 0x1e0a65ec5430a8a 0x333e23f848b150a)))) (q (q (q (w 0x132c266860b103d 0x196437981050196 0x177240fc6b10d6a 0x2eac66680d50fa2) (w 0xcdc19c82f30582 0x333c40f47d18b7a 0x200c19882a90fa2 0x81440382410fee)) (q (w 0x48c2d987d5101a 0x33464d087fe999f 0x422667c5b3199e 0x2a443058cd380a6) (w 0x133422a83e310be 0x196437987b70996 0x1f4406386b10d6a 0x9043fb88030b92))) (q (q (w 0xaa266ac8070246 0x11fc2458783150a 0x814091833119aa 0x333c2d9880d0faa) (w 0x15f2667c5b319a2 0x17843b1853b02b2 0x150c483845308be 0x178c3d1841b16b2)) (q (w 0xb7a2bec489098a 0x2004483851308a6 0xce4160857d0fba 0x207c3c1874301ae) (w 0x32bc65f89c711c6 0x9043fb88030662 0xb7e2448123100e 0x7140e685130345)))))) (q (q (q (q (q (w 0xc0c33987c303ee 0x40c19b83390c6a 0x250c35a867d01ce 0x318c57d80bd018e) (w 0x122409182410b92 0x1fdc40182df0347 0x137c63542df900e 0x1bfc27c457d89b2)) (q (w 0x144c06e841d194e 0x2cc4477857c8ce7 0x333c16f8cd08afb 0xb7e2d987d5040a) (w 0x297c0ac81ef0899 0x1724229845f0ec6 0xb043ff88030f46 0x11345bc8906889b))) (q (q (w 0x18443ff84890836 0x2622226c5fd101a 0x2a843878057119a 0x297c0fd81f70afe) (w 0x117c22d845511df 0x1f7440089070a26 0xbcc17c8303089a 0x1d0c06b83370672)) (q (w 0x3114471881f0f06 0x17246578cbf138e 0x9043fb88030662 0x1ffc24488070246) (w 0x68c2fe880d0c22 0x1ffc40387f71006 0xb7c2fe880d0c22 0x81610285b30faa)))) (q (q (q (w 0x2e6a16fc6971159 0x173c2f0444d85de 0x30ea2e7c2dd0bba 0x6bc5f84697999a) (w 0xfe61fc80208e87 0x1cbe54c872f149d 0x2d224a1c2391899 0x11d42e7498992aa)) (q (w 0x2cc62b28bf69533 0xf020eac54703a9 0xd7423b840100da 0x81447a45478a72) (w 0xfac48d83389693 0x151c2ef87550582 0x12ec1258ac50a72 0x107a48dc5bd08fe))) (q (q (w 0x19d433e88cd0de6 0x149c63c441f8916 0x168c54d8c15064a 0x105a33ac4750b36) (w 0xafc059c0b3089e 0x301a135c26b0c76 0x18543d54417895e 0x14661a88518889f)) (q (w 0x2b9a31dc9d713f5 0xd4461c47ab8bfe 0xae62b182b893af 0x32224fdc51b188d) (w 0x3bc64e4ae786a2 0x2de62ff8b8e81df 0x130a0eac51d03a9 0x2eac4f044c382b2))))) (q (q (q (q (w 0x27860718c828a3b 0x81254dc2dd1535 0x18444d04b8f8536 0x1e9c59f898c9737) (w 0x26a407180e90f0a 0x2e2a603c1230582 0x2d0261cc84b16b6 0x282c32a83650dbe)) (q (w 0x209c5a0c0e911b6 0x99c58d8ae89877 0x26340f680d50bba 0x17f42de84f10f7e) (w 0xd5457b47bf8f52 0x3c0098009074a 0x2c6e2708c051922 0x2d9c0bd82b703d9))) (q (q (w 0x11e422284471096 0x17f42de80d50bba 0x301c2708b2f0aca 0x268427085fd173e) (w 0x15943df82411636 0x16f42fe8b2f0ac6 0x48c2708b9f1876 0x1b7c1798288856f)) (q (w 0x236c23f86551096 0x1efe2fe862701d2 0x2e3c15b87d70fe2 0xd941c542b7840a) (w 0x264c32a4b1b86b6 0x3a4603c1051327 0x1fc441381971877 0x331461b4c47913a)))) (q (q (q (w 0x17f42de8ab9183a 0x204c06a4c6b8f4e 0x21b423f8cc5103e 0x1e1463588210482) (w 0x17f41a681231732 0x2062409c81d0f4e 0x204e2fe88131342 0x195442586df12e5)) (q (w 0x3a4313810508fe 0xcb6436832c98d7 0x1e023dfc7bf1025 0x2e64409c47f10da) (w 0x1f8a63cc79f0c4e 0x1efc3eb8c791342 0xadc5c78c470bfa 0x12b443642b7840a))) (q (q (w 0x204e64288128f7f 0x13341e2c3c50a31 0x1b7437980cb132a 0x1cec39a87390cbe) (w 0x271c31646dd8912 0x1d9430788211952 0x150c483845f1612 0x37436e8a9316b2)) (q (w 0x3114471878501ae 0x2e6c40c84891732 0x48c198841b09e2 0x2e14483462d8bc6) (w 0x251c60284530ea2 0xbb4307852f126e 0xbe418188ee8dbb 0x28c419c845b08aa)))))))))) (q (q (q (q (w 0x9042a2881f120e 0x49436e88210a26 0x12241a68c450b92 0x1b76139881d0246) (w 0x14bc2c7840b0e89 0x197c4108bff0c1e 0x241c37b8543197a 0x1b743b2845f141a)) (q (w 0x18b6244862d1036 0x1b762978bc91449 0x18b63168b9b1031 0x26fc57b804b1991) (w 0x1d4627083711476 0x1e44df804b029d 0x45c08c83a306f2 0x1d4437285bf08de))) (q (q (w 0x2e6c3de854702b2 0x163c11381ec8233 0xbfc65a414f8b32 0x18b6091862d0ea3) (w 0x166c1f98b9f029d 0xfce2938710829f 0x81415b8b8f0c59 0xa6c3a887d68c5b)) (q (w 0xadc102862d0246 0x18b614f89ea856f 0xada477c5fd13c5 0x31ac4f1462d8c5a) (w 0x13841b2850b0326 0x27ae477862d1416 0x200463584f5007d 0x282c2d9880d1006)))) (q (q (q (w 0x18b415b89eb11de 0x27ae21e8bb091df 0x170447c4b0993c6 0x23e616e85dd0bc2) (w 0x1ffa5c2cc7d03d9 0x1f142d98c479736 0x23bc316812301d2 0x1ca215bc2b7054a)) (q (w 0x177c54d85390ad2 0x5540ab812d022e 0x16f422483290f96 0x23be15b88f48c5b) (w 0x12aa2cfc59f0529 0x166c2ef44ab8942 0x246c2a38c8e98d7 0x2c6c4d3491b8496))) (w 0x4198832 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(15,10920940892388331790341),(16,7674638256168252850309),(18,118761216065669),(19,66800826099900788803485832),(20,344406965955849403614385762943137053335573),(30,1612345848115683335),(31,6235476935654773530676),(35,999917878961578119),(45,19948751844240868136501252),(55,56825896815999337094086789),(66,113260906021007),(72,12806814047938854129551683003201879250905342110118379189026838),(74,4422080338314117699579800034803847),(79,207993875794555024665588318212),(88,100067639189659),(89,14363025563),(90,968373436358566035),(95,1823994134915096582),(101,153937332477957),(105,12080873621),(106,1148557009912176828),(117,1396163716931960851),(119,463918594536169479),(120,212945636025492529259076435972),(121,9150409306713055330424),(124,1116978477548609557),(140,1557204809343132010776290804166285186831634691998245486688),(141,75564874335441879278280851),(144,116010960257179),(145,139094060081216),(153,1040450275608289427),(154,71635791567149200395419796),(161,15827729787694709129230),(165,9408979015306290381007),(167,5192923332063693605374427999412386),(184,1787965339640979460),(185,170982581846078),(186,61151627840759837748313717404443615249),(194,1315079681447600132),(200,810742502202318980),(204,10920940922624901677063),(206,77078356138407532741238946),(208,633902378470253125872674742434),(209,42039411512524117234502679583518957589),(217,1040455772025577607),(218,819750800968704134),(219,1035923583082487942),(231,1121523314164293758),(232,227054990057510),(234,279808000370424893023302664236),(238,1806001728584532012),(242,11806208970290171781141),(245,3579091739246523285552),(246,102266259734690),(250,61147003104704681136571173945312116802),(252,6004316232610902849048475720794116),(256,1139548160853287132),(257,16174915748),(258,76473745379914302614069333),(259,6383316631413488566420),(262,7637672702180257267848),(266,1720444882952527919),(268,1148557009039663292),(270,9961593115210722435078),(274,557135889458790364289495687303),(276,8302025743298779676831),(277,1441187618913329169),(293,9408956492908697215096),(298,1085469776657326242),(299,869296994543485073),(300,9445872513898667016349),(302,41543060570417834259477853543242899606),(303,122414069709930296015732740),(305,1116979577060253719),(309,75566202618110426616389815),(312,837769598330101906),(314,4685968444013389815863),(316,38387564200831634563891248),(321,130870057179807956064346120),(322,2398355982998929981462),(347,9335173963580785205268),(348,591805161882311353947127013526),(349,1144046262788087982),(350,124258908332187),(362,1720444883556900943),(366,1139514621251829917),(367,15975173130948329152532),(379,14610298723676822274079),(388,1720444882952609823),(394,869299739899117598),(396,869299742987010207),(397,1148524020670759074),(399,860288145685758111),(400,1148522920622260386),(406,5192928284427612482258112475472034),(407,1842008532686258180),(413,391848905870377015),(417,1008928926910218396),(419,9408965514403885097150),(422,1491011),(423,111225344864159681416273961),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(437,1468220762757849094),(438,807226369962101599172454383657),(450,1121527164602957921),(459,15053020595190753755202),(461,923326993851793540),(462,138553499295900),(463,932334193106534532),(465,986377388634980484),(466,119860593524899),(472,118761014739080),(476,1144045712428351662),(478,9224389970231691722898),(479,76171181955672715442585733),(482,3763500621640436334596),(483,13577312602189103489072),(484,2251609936497483573855380341899308),(486,1148557008301383839),(488,9187519004480523124904),(490,124258572869796),(498,1585320401457242129),(500,1585335794821341201),(503,277330608654923736974124138512),(505,71633024271780577488011302),(508,68010120926460533521105029),(513,1148557008301703358),(518,1085498367919128721),(519,72543814291113554859917448),(523,1148538315932745878),(524,6896554118207367758276008398725140),(527,404274229397705819486024895144542190321668),(530,38386973832966430800666646),(531,3468379737512246435871),(532,1139534964968611987),(548,9408965508355497320607),(550,1148557009911914653),(551,139104395993264),(573,3088737),(574,9445746397715736682656),(577,10920940892388331929617),(583,1585320400517718047),(586,188022595969055),(589,2555846082063747991168796903096350),(597,9150598493085333971064),(606,12987016795678822875185),(607,633902378470176560832933511326),(609,5030582332148907324420053254938744),(616,14647975838708622589956),(623,9445872500154570481824),(638,13208904641869636984870),(641,15168282788),(652,3763487110841554223108),(654,42374274364976725419026678082995658773),(655,314470925933212750347061501988),(656,1720444884026400827),(657,8302034753247350358161),(658,1010265462141191375150966882370),(662,1639378441399271468),(671,572010482681298975),(672,1135039063399170220),(675,139101979517073),(676,4685936918815998222391),(680,999917878961954963),(681,153935184723973),(682,13503584176538181550126),(693,1144046262788341966),(694,1144046262788341934),(695,1080995317645164718),(696,1144046262788145326),(697,123709488226454),(702,633901772974213035699247243316),(708,633898146713357608616604434592),(719,1130507972356915350),(743,9445872497402972487837),(773,1842020080779714564),(783,1157562001754161216),(787,51682885427220),(788,67103463518287554891923598),(789,1769950938648330244),(790,347130056125311214606445402836869860933752),(791,1787965337157812228),(792,62870636653085369849487502),(793,1751958533056086060),(794,1823994134176776196),(795,1441220604597764125),(796,7748447747163028619411),(797,77075699505508196780597405),(798,3514711),(799,3837386685926659776550),(800,3579091736498750930966),(801,11843318661460032880688),(802,72845455256526777146785932),(803,423386199433338909),(806,3481873),(807,3547409),(808,14093884489946423025695),(809,4685981958111478136912),(812,3449113),(814,3514649),(815,3547417),(817,3350811),(818,29319845686868234897358860),(819,29319587378408007435190284),(820,3547421),(821,3468267139272943026198),(822,3547423),(823,3252517),(825,95043005547803563613632456850045338560890120087724038),(826,189337813656865230181580730064723891863478528075685936),(827,2531625),(828,2892073),(829,3481897),(831,3547433),(832,14352044320389790793794),(833,176478126571600),(834,1783483730447679532),(835,14499618272979467206722),(836,16912449589),(837,1842030525603495980),(839,18610368442077862137924355328336510980),(841,1265544484197007380),(843,77380661434356521609183406),(844,1010265461698437987236542365762),(845,1139534965237235890),(848,3547447),(850,3350845),(851,120897230824728158263427102),(852,3350847),(853,756685010740740136),(859,3547457),(860,3252551),(862,12876304794493026664514),(863,3318087),(864,1062973768954380456),(865,14942340130748496445506),(866,80273342496852),(867,14610298737421724516418),(868,864771401797632064),(869,1134987379439861884),(870,1143994578694602878),(871,72539681652918763341316112),(873,103070076279218182380249108),(874,2793793),(875,9445872513898734067869),(876,111225344855152483302383633),(877,1337629569448730662),(878,9445872513900143722677),(879,3383607),(880,391859901523484701),(882,1008926177124515936),(883,279253416017051668),(884,1080944183911415920),(887,1040433780048076967),(889,3514721),(890,963850593599782998),(892,544992735355519031),(893,3449191),(894,1121515616441466934),(897,3285357),(898,572010485298987070),(900,9335174030111373131952),(901,819735405523927094),(904,34156213174255431560069158),(905,3481969),(906,1035908187637710950),(908,1008886589873487968),(910,3449209),(911,16175087821),(915,810728206269186100),(916,1117012568181407864),(917,3121473),(918,77078356169959118277632120),(919,4685981960310971154480),(920,12885426229),(926,15973802199),(927,1396163717603188767),(929,8523220018653901873302),(932,9408965499558397722799),(936,572004985794387988),(941,711654508736004117),(942,4685981958661636341798),(948,1720444884026400823),(950,819741999438938135),(951,1008892084881104917),(953,1860056472676524126),(958,77077802650529023699435670),(964,1121523315238158504),(965,711649014467035166),(969,9445746397716004733073),(974,1720497661725778023),(976,77380624486822979638263982),(978,1067471872701530248),(980,1148554810352263394),(981,77078356138405333248000157),(982,9445872508950931742893),(983,210560637919254),(984,544992733879058492),(985,1139540462795194525),(987,1585329197751640141),(989,1148557009979580604),(991,77380661434348271983411359),(992,9335178538108174475421),(993,14905541226988472623148),(994,4685909891719199383574),(996,572010484829003831),(998,2941237),(1000,6491004975547004824793043308019760),(1006,8855473082259450224692),(1012,1153061709319610556),(1020,34156139369260885760835601),(1026,13208620918393929523270),(1032,1139543211976859805),(1033,2854842515466686018182348288606611105498193960),(1039,53337565505627570287029183127895744532),(1044,4685968444013859700798),(1045,414377899525849108),(1051,1612345848116011055),(1057,436895897662758920),(1058,1148557009375109277),(1059,77380587498732848208527522),(1060,9445872508949119860898),(1061,1153061709319749822),(1062,1585320401323089951),(1063,1157562001754292308),(1064,999919528296767638),(1065,14905446626656816316453),(1066,1148557009375060127),(1067,1720444883154198590),(1069,1116972980930379896),(1071,123314603042287727034376258),(1072,15839420612),(1073,6678428501746964791380),(1078,77380661434346622715969695),(1086,1085494517078352047),(1092,57430876234641815261855886),(1098,16979878000),(1104,77077544414110445611589794),(1106,16980394189),(1108,1148557007965921437),(1110,11363487112520941248532),(1117,1400655222267109407),(1118,72846304045459243500118178),(1119,69824827285535),(1120,2892057),(1121,1720444882952577055),(1122,1130522268155822230),(1123,423386198426435592),(1124,1540284404713701407),(1125,9408812373322977894598),(1126,3383639),(1127,1720444882952609847),(1128,154485544902678),(1129,34088551628820),(1130,382840056878374934),(1131,1400689309610598431),(1132,4058752127205888016406),(1133,153937466810388),(1134,1720444884228038718),(1135,1153061708313116883),(1136,1153060609606951132),(1137,51682885156884),(1138,176480139853886),(1139,1396163717401862175),(1140,1148557009912430812),(1141,3383679),(1142,572008835561537558),(1143,9334863215206496641044),(1144,1144045712428294318),(1145,130300450308180),(1146,136351522422869),(1147,1148557007965921468),(1148,77380587593326032367927453),(1149,226505905651804),(1150,1157562001888608320),(1151,1474685),(1152,1148557009912299708),(1153,1148557007965921461),(1154,2892087),(1155,572017632325910620),(1156,1720444884026613847),(1157,140204713124056),(1158,111225640025578959729721392),(1159,633901773564576422044475252898),(1160,3416405),(1161,139104396001476),(1162,2892119),(1163,127008761372838),(1164,1720444882952626235),(1165,42374274429359580288189987186883174465),(1166,9187491976835109216406),(1167,1153061709319864508),(1168,999917878961758343),(1169,1148536666664984711),(1170,1720444882952658999),(1171,1148541614467235975),(1172,21542125576),(1173,1148557008301686972),(1174,2629943),(1175,571992890495336486),(1176,61151627840759840220177423281523654704),(1177,9445872513899069612189),(1178,34156213174255431560249392),(1179,1153060609002799292),(1180,262470492037476332793191841836),(1181,968383332164452484),(1182,9445872513898734166197),(1183,153933574111237),(1184,175934678769712),(1185,122105677222655503727239217),(1186,3416373),(1187,9335174030109158318237),(1188,972895731106177159),(1189,17046683701),(1190,139104395755684),(1191,210560839303216),(1192,972895730301034646),(1193,544992733879042096),(1194,3383655),(1195,1139543212849635536),(1196,9335052421375286984858),(1197,77380587521269540660576461),(1198,8892402629995650212007),(1199,1819512527466643500),(1200,11437373174605322436639),(1201,1860047126223708230),(1202,1445725306958438462),(1203,227055460081686),(1204,436900847076171798),(1205,6715317457704702353462),(1206,1148557008100139191),(1207,1153061709319880894),(1208,124258841370820),(1209,1396220891536605206),(1210,571992890830938150),(1211,1017933926403367090),(1212,12214255669),(1213,69824827367455),(1214,14362001461),(1215,1441221704109391903),(1216,227055460081734),(1217,1153061709319880926),(1218,1441221704109490207),(1219,1148550411634622630),(1220,124825649627337669183201321),(1221,1135039062660972740),(1222,1139514621721690274),(1223,3449129),(1224,1585320401255964703),(1225,154485075001366),(1226,1540300898059345990),(1227,1017908634884292744),(1228,1139531116677685405),(1229,9408699760789754757279),(1230,139103389196452),(1231,1139534964633067667),(1232,17181909217),(1233,972891881876004997),(1234,194072325898302),(1236,292766964349321236),(1237,572004985794330655),(1238,292764214899236872),(1239,3210048754887929675798),(1240,4685765758937125347336),(1241,423386197419933718),(1242,819740899793092629),(1243,1720444884228038750),(1244,77380587570810234798047388),(1245,197370860912702),(1246,1148555905367113890),(1247,15503769766),(1248,1013430327178879174),(1249,10367579136662780379184),(1250,96723511387634439306092604),(1251,4169401061502011736081),(1252,98966516178965),(1253,617027237501517846),(1254,633895122885977396866228543648),(1255,4503148070659668846165739286274198),(1256,9408965501208202059959),(1257,153934379532305),(1258,1017933926738911410),(1259,32040297760945562395926534),(1260,13023910283276955811888),(1261,34156139369260889183748144),(1262,1157562001888608368),(1263,75566055071195379098968221),(1264,53332488675359),(1265,139650057355349),(1266,1860056469454905382),(1267,71333560125763489279221905),(1268,15168086149),(1269,17114800353),(1270,851250152923914278),(1271,1139548159443697837),(1272,292768063860949000),(1273,139103388934308),(1274,11437445230550092947487),(1275,5172633491494854327299237135769750),(1276,279253416017051656),(1277,309519165997544756919495245870),(1278,138550545711189),(1279,1135044007576961109),(1280,1396185707164516383),(1281,5192923314532387405344066262769809),(1282,15973802150),(1283,3837138962656239206408),(1284,1771072099553976156168),(1285,47833453879316),(1286,12987079838376353505309),(1287,1148548761561579679),(1288,153935319212039),(1289,1153060609606516845),(1290,77379554463065167451390111),(1291,15839076485),(1292,2629913),(1293,75564874335441879278280861),(1294,292768063860949012),(1295,1396151622304055327),(1296,16912449657),(1297,2064505),(1298,1153060609606951100),(1299,127008760733831),(1300,1153061708313157822),(1301,9408852906269715513494),(1302,67102393539577835217404049),(1303,614081130122138649675026276472),(1304,4685968442362645954608),(1305,1040450275138142343),(1306,111225861386506744800010288),(1307,1148555358832672879),(1308,1080943079768596521),(1309,8781650092015765151889),(1310,10470203527),(1311,1139516821281816738),(1312,15973802182),(1313,8855301925678172479529),(1314,207262304419888),(1315,77380661380303427791585442),(1316,138004548583588),(1317,77380661294708645384437919),(1318,1441214007528095785),(1319,1657386792460812336),(1320,132506655146191),(1321,572010485097603134),(1322,170428463505427),(1323,1585336894333083733),(1324,14647975849154721423391),(1325,846776247694557221),(1326,1153060607593251003),(1327,307041168527758110209454997532),(1328,1148557007630377119),(1329,1116968032187777040),(1330,9150589481488032718968),(1331,77380587593311189900599458),(1332,981897982156210240),(1333,999917878962176023),(1334,1144034165945630846),(1335,7674638256169058181253),(1336,1148557008100139198),(1337,1585336894333091927),(1338,1148557009174143198),(1339,170428463505439),(1340,572008834085142576),(1341,7969961827575153287318),(1342,9150553421901131186296),(1343,74960485212607560323203220),(1344,1139543211977179324),(1345,1148557009375576286),(1346,9445881522747390484639),(1347,1148557009375445182),(1348,1139542110049312935),(1349,13209454081026391023695),(1350,18858582120),(1351,9298163434072474353694),(1352,20605184100368234123130393486312914948),(1353,115461677160245397711233118),(1354,77380587498732848476881044),(1355,77380587498735597255950484),(1356,9445872500151751557277),(1357,626473225859519980254772060317),(1358,1720568580225638479),(1359,108312969494662),(1360,3837138962656104972296),(1361,65893578449967793822720146),(1362,7932955736241568268447),(1363,819750800968704151),(1364,1441187618108071967),(1365,9445881522748665594029),(1366,12544200348018799616005),(1367,1148557009375428796),(1368,8043748802220791185540),(1369,76471568700152851159310493),(1370,14905446628855839596585),(1371,1148522919883980959),(1372,1148557009375109293),(1373,981902380337037398),(1374,1148548762098712766),(1375,761166618121920597),(1376,292768063391170577),(1377,1589840494832894014),(1378,9335169515514481582200),(1379,76473265944715673285705885),(1380,1860056469454905366),(1381,77380144655278989489987729),(1382,999917878961037335),(1383,633901773564576422045146382498),(1384,1117025213370474616),(1385,1153060609002537147),(1386,14905446628856175190060),(1387,633901773896662832675353378978),(1388,227062506512439),(1389,122408425186410819356295234),(1390,119688342092277903713206338),(1391,1004420922860011550),(1392,1148557009912430780),(1393,2292169806060729590867541304352776),(1394,9445881521098123124919),(1395,262474421489161483201370275844),(1396,1080983771162443888),(1397,1010265461698437987236408148034),(1398,292768064666525718),(1399,972895731106570399),(1400,972891882010058887),(1401,972895730971844743),(1402,972891332254245000),(1403,8523413684433464918150),(1404,1148557008301424797),(1405,572004985794388016),(1406,31132238211059700178690070),(1407,227057674862654),(1408,77380661420845722727334094),(1409,77380661434356521609445582),(1410,2398324453952576544790),(1411,4685981958109330391088),(1412,1121520014354006101),(1413,999917878961954951),(1414,4685981958111478136924),(1415,633902378027517747957639405713),(1416,72845455265533977341075596),(1417,9445881521099398045855),(1418,4685968442362645839903),(1419,4685968444011913281567),(1420,140204444623064),(1422,963857187447693335),(1423,1144046262788169902),(1424,170428664832031),(1425,1468220762757849127),(1426,1396172513696210991),(1427,1396172513024851975),(1428,1148538315999994054),(1429,1040455772025315463),(1430,1121527164602957950),(1431,1148554810150936802),(1432,140203236188335),(1433,13154680941),(1434,132504910069924),(1435,1153054009718317232),(1436,1153060609606516909),(1437,131404995559591),(1438,9408979015304142626978),(1439,9445881522747994398879),(1440,126999431929876),(1441,14093884491596093440062),(1442,115457101755155197662339103),(1443,34156213156237184021954608),(1444,9334863241596990316629),(1445,9445818463005819134127),(1446,995348850271772694),(1447,132506319233197),(1448,1585320400987488287),(1449,15839584420),(1450,15839584452),(1451,123709487833223),(1452,136905171460193),(1453,9408979015306290380975),(1454,1008927827197288604),(1455,9408965514402811355295),(1456,563003285842878486),(1457,77380144848953566622548136),(1458,188022327394359),(1459,137454457340082),(1460,77380587521269540660175005),(1461,9408663734191356371094),(1462,15167946885),(1463,436895897662758934),(1464,139104932995288),(1465,153935184896022),(1466,1441187618577842207),(1467,1531277205324726301),(1468,9408979020799620145309),(1469,139104396099809),(1470,423386197889835030),(1471,9445881516150320652447),(1472,119860593524820),(1473,549700692145365843807275499662),(1474,9335070417079078559906),(1475,140203236540623),(1476,9445881521099398504670),(1477,77380587633858430155210914),(1478,77380661434355418943291554),(1479,76473745393425101496180821),(1480,1040450275608395912),(1481,9445881516149314142367),(1482,139104932864216),(1483,9335174030110164943016),(1484,53332152672276),(1485,16980582625),(1486,123709689569415),(1487,139103388999853),(1488,139104932790465),(1489,56630687465479),(1490,1139534415481462938),(1491,436896996973273119),(1492,423386198426435604),(1493,1148557009912316094),(1494,314466089565865017625304031261),(1495,8781690619463803961513),(1496,140204444491992),(1497,136905372737751),(1498,170432825581599),(1499,14093884491596093202487),(1500,999917878962176135),(1501,17181909207),(1502,423374102791970842),(1503,15503532167),(1504,8191322758108935348359),(1505,139104396001444),(1506,981897982156128310),(1507,1585329197751697425),(1508,129757540229301),(1509,170430141284407),(1510,1153060607593439420),(1511,972895730904850567),(1512,2150098845719631791801134055735300),(1513,8302034753247350726816),(1514,972891882480255112),(1515,633902378470208070085325897885),(1516,77380144857966262831538351),(1517,123314344747336099095494722),(1518,15503753380),(1519,227054990114871),(1520,9335178524913699397813),(1521,1396185707835744278),(1522,1396185709312221239),(1523,1135026966690889852),(1524,1135039063399170237),(1525,131957436235919),(1526,1540300898059345942),(1527,170980367065110),(1528,6752310067929776644246),(1529,9445818463005818855569),(1530,1396172513025007638),(1531,130857387352239),(1532,66527432982548),(1533,188022327394323),(1534,188022797295635),(1535,153934379515921),(1536,1914090321752154150),(1537,1071983718196306103),(1538,1153060607526084765),(1539,30239120080916),(1540,51682885427238),(1541,1153060609002537124),(1542,9408965504507206557855),(1543,9335174030108285124672),(1544,9445818464107209892037),(1545,1148557009912447198),(1546,9335178530961348853917),(1547,1153060609606779053),(1548,193520556818509),(1549,1080990362929848399),(1550,77380587633869975966884002),(1551,262470492037476332790507159556),(1552,122113314174702019414515753),(1553,8855247895680609230900),(1554,10469416981),(1555,132506319167657),(1556,51682885230612),(1557,1040455773166313607),(1558,119687567288493311217205314),(1559,292766964819157014),(1560,15680241429891399876656),(1561,981897982156013608),(1562,626473226450000462390274523292),(1563,633902378359572659780545953951),(1564,5192928284428645675588068839227554),(1565,47832447107092),(1566,1396172513494884393),(1567,1153061709319471277),(1568,819754093932625941),(1569,810734800049782805),(1570,423386196480262151),(1571,1139547607002775604),(1572,1540287703248461831),(1573,59243416400319521383055493),(1574,14905446628856040955950),(1575,6198808639032118452264),(1576,1008905279020638229),(1577,77078356138432821441503394),(1578,1080962874132307989),(1579,127006747828393),(1580,8855473075661977755750),(1581,77380587633858429484122274),(1582,1067465824917815432),(1583,15839158436),(1584,9371648620262064889941),(1585,1062190941012775684812911058965),(1586,1139548706112372898),(1587,1842018981268070406),(1588,1720444884227702831),(1589,1139540463332327612),(1590,139105067212996),(1591,347129557502573336960642646694892462784658),(1592,1144000075715485717),(1593,14942254549157745410052),(1594,594283460661206683532781674650),(1595,1544804498760589406),(1597,15503532165),(1598,139103388934313),(1599,42540468506031606729234011704609980573),(1600,1085494518957334694),(1602,436899747228737567),(1603,238050106335252),(1605,5192923331761720157141988404863061),(1606,111225344864159682556985361),(1608,1153060609606656157),(1609,1441214007528112145),(1610,2576128490155799620174094575067180),(1611,262470492295739762522475110406),(1612,138553900974165),(1613,138550679609398),(1615,4169428084752130891798),(1616,62871780364728738858016904),(1617,138553498271829),(1618,1013431426018943123),(1619,589390163293673258451123356319989912190982),(1621,1059751935901956411796807729204),(1622,58488323989294119294544935839466897452),(1623,58035154767062789088010292),(1624,2292174757820739180962846192345094),(1625,170979897040916),(1626,47832917008404),(1627,1441214007528112175),(1628,1139543211977179300),(1629,115457101755155197461012511),(1630,75262347457872778935148598),(1631,69824827088916),(1632,1950128462002315286),(1633,153937466613780),(1635,1945624865596563550),(1637,1148557006153965730),(1638,1153061709319626942),(1641,153934379532295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b42cf822d12b9 0x166c2e08b9f063e 0x2b4420c84530bbe 0xadc3e582ed0f66) (w 0x1d524aec52f11de 0x1bdc205865f17fe 0x1ddc22f8a0d0832 0x122441186d312ba)) (q (w 0x106615b8cbf0f2e 0x28341668ca70ded 0x22646458b0c8da7 0x7b411087430b3e) (w 0x5340898115145e 0x151c39483f500fe 0x30140ac82650f96 0x1b4c3bb8a5f03de))) (q (q (w 0x1d5417982af0606 0x271c40f83370672 0x106445786230482 0x238c3cb80d701ba) (w 0x106c21f8cbf188a 0xcc442c88a30b92 0x122441188ef04e6 0x48c15b88b7111a)) (q (w 0x1fb414c88ee8833 0x106615b88230832 0x28940f6859b173d 0x163c113898d15a6) (w 0x1f2c203844f0a5e 0x106430a88ef056e 0x152c2a285188833 0x7b42e0826a8da7)))) (q (q (q (w 0x1d0c5cf898d063e 0x15fa3a1c26509c2 0x269e19c895d83f6 0x1cdc35b8ca70e26) (w 0x151428985e50e76 0x35c06e87431132 0x2164451841b11c6 0x106445782410f96)) (q (w 0x22dc0918cbf0f2e 0x208c14c87ed188a 0x273a506c2b711de 0x2e7c4e7c31f145a) (w 0x22642a285130cea 0x12ac17687cb0e86 0x1c3c4d346758a8e 0x13e437f89550d6e))) (q (q (w 0x2e8c120841d0ce6 0x325220ec5130a8a 0x15fc19b83ad03f6 0x197438986b5069e) (w 0x107408289a90cb6 0x125c12085450a26 0x27a4079441d8926 0x107444c84e10e86)) (q (w 0x1fb465f8797141a 0x2164451841b0532 0x22dc47781230f96 0xadc20c88af1046) (w 0x48c3a888b68833 0x236220cc2b70832 0x10760cb85450a26 0x1f2c3968c531719))))) (q (q (q (q (w 0x30da24bcab90bfe 0x1f2c60e8ab90496 0x1e5c339c5ff0b7a 0x108437186a10e7e) (w 0x125c411812301d2 0xadc4778419115e 0x1e5c65989608e5b 0x2e2444c81970ce6)) (q (w 0x16f4091872d08fe 0x22bc24b88230bfe 0x125e15b88ef0832 0x23bc20c8673115d) (w 0x6844464673856e 0x1cb433987970916 0x106445785ff0f96 0xadc24b87ed11de))) (q (q (w 0x246c11684488343 0x114c22f87771536 0xf3444685bd0f96 0x20dc31a8852892f) (w 0x19fc4aa80cb038e 0x132c37b86eb0cbe 0x1d0c44c8513092e 0x207c19b8339055e)) (q (w 0x1f2c42c88a30836 0x9945b581930482 0x208c1e6888d11de 0x48c0d082b70832) (w 0x31bc27185de892f 0x2c0228479071a 0xe641d083d30c5a 0x1d0c2b78beb036e)))) (q (q (q (w 0x11241168a891676 0x374073849708fe 0xca41e68b6b087e 0x15d42de87cb0836) (w 0x99406b81a10fda 0x106415b882311de 0xafa131c2b704c6 0xc8c133811d823a)) (q (w 0x30344c681ed057f 0x2e7c452824b0e52 0x144c44c84e1170e 0x1ca2125c5bd0f96) (w 0x22944c681ed057e 0x13846068b87173e 0x98a15fc5bd0f96 0x76c169426381d2))) (q (q (w 0x217c35486a5061e 0x132c266845f08aa 0x92c2bf4323855e 0x1c0418781db0a5a) (w 0xe5c34085430d52 0x11fc24384810892 0xcdc3db82af0646 0x26a438986b50dee)) (q (w 0x41432d865d0cbe 0x172409f83cd111a 0x23bc13988591146 0x90420c85bd0bc6) (w 0xadc41181a10246 0x4fc5cc8796827f 0x68615b87ed04c6 0xc9c190898d187d)))))) (q (q (q (q (q (w 0x1804614847f0bee 0x4fc3cb81a1111a 0x16f447787cb1046 0x98c15b87ed0832) (w 0x65c15f8898827f 0x92e13188e28343 0x195436f81a10515 0x4fc13187ed020a)) (q (w 0x11fc15b88ef0832 0x234466141a18496 0x684125c79705fa 0xadc0918263027e) (w 0xa640748822827f 0x208a0d0c2b711de 0xadc47782990c4e 0x13d44c94263827e))) (q (q (w 0xafc44c81051416 0x228c55f82991046 0x23bc20c813f0342 0x92c131847f056e) (w 0x4fc14c88230342 0x4fe4778123056e 0x68653687c91789 0x30c3b287c90ef5)) (q (w 0x98e2b081ec8497 0x28942978ad3029d 0x251c60281a1029f 0x183c091824b05da) (w 0x30140a786e4856f 0xadc3b782ed128e 0x65c4ba414f8c1e 0x1f4c3e487a6856f)))) (q (q (q (w 0x53e091814f0f7a 0x20743eb81a31041 0xef215fc34d104e 0x7b400585c104ce) (w 0x6841b8856715ee 0x13845ac8b9f114a 0x16e460287d30836 0xafc07487c50496)) (q (w 0x7e20d0c123029e 0x19c437b89db0cfe 0x18d43db83e708b6 0x7e631f836915ce) (w 0x65c2898c090902 0x31c1a681a1113a 0x9044558273017a 0x3a43e288b30fe2))) (q (q (w 0x686091814f057e 0x6c61bc81b1137d 0x1644df819313f1 0x464372874f06e2) (w 0x1f8c27089e9114a 0x1bf444882ff0662 0xccc0fb81848497 0x19c433d86ad038e)) (q (w 0xa3431a869d0dbe 0x221c0cb851301de 0x16e4602824b01df 0x9041a682730836) (w 0x22fc3c8888b0fc6 0x3a417f88ed08fe 0x2f444881230dfa 0x53c0d0876f018e))))) (q (q (q (q (w 0x53e09f8205171e 0x233422a86eb0d31 0x28420d0c42112d2 0x6843718c670cbe) (w 0x1eda0d0c0e90842 0x14641cb8b65122a 0x92e05e80c718ce 0x284457b8ad90ca9)) (q (w 0x2274270824b0062 0x22ac0d08481090e 0x7e2125c34d0fe2 0x120412581970a26) (w 0x22ac45982410342 0xafc07487c50fe2 0x48c06380bd16e2 0x27c20fcc34d04e6))) (q (q (w 0x27a408c424b80b2 0x92c3a780ef09c2 0x23b4120879108fe 0x3a45b8888b117e) (w 0x206406380bd05fe 0x7e43b787e31122 0x8145c78273069a 0xcc409f841b029e)) (q (w 0xd841c840ef8246 0x8ec48c8a5e8233 0x53e19b8335046a 0x18d40c98ab50389) (w 0x35c08180e7052a 0x13342a783ee83f3 0x197c37585e513a6 0x1b8c466845508b6)))) (q (q (q (w 0x7e4244842112d2 0x1f2c20d87431132 0xbcc33e80bd018e 0x994182879705f2) (w 0x1ce40a782ff1046 0x12240618c630d6a 0x68c06488090b92 0x228c42c813f0246)) (q (w 0x208c3cb818f01e6 0x5fc0a782ff060a 0x1ad439c82ed14fe 0x3240618c631012) (w 0x4fc05b85c901f2 0xcc424487ed1146 0x3bc44688b70246 0x53e061875e81df))) (q (q (w 0x2b5c277855f1821 0xb6c13d85bb029e 0x16f42978a25108a 0x11fc43641a38bfa) (w 0x1bcc42684cb0f0a 0x333417983370d6a 0x1e9c4108bc50482 0x1b5c2298c91180a)) (q (w 0x26d414d85fd0b7a 0x7e65a48123027e 0x11fc245886d0f29 0x1f1c66682f316fa) (w 0x16f46488c0515d2 0x15fa102c0e90bfa 0x1c4c1468109037e 0x1ac435986df0cb2))))))) (q (q (q (q (q (q (w 0xbcc2a183370d5a 0x25a423f8bab1306 0x81407485fd0482 0x1b5c22981230346) (w 0xbb448f85270b7a 0x21b43ad42058bfa 0x53c2fe847f0916 0x1dc40d08774829f)) (q (w 0x7e4102814f0186 0x4fc0d1829b069a 0xcb20a7c0ef1692 0x204c4b441a18bfa) (w 0x3a43b086d708a6 0x4fc14d87d70186 0x3bc2fe8b490b7a 0x7b20a7c14f0f3e))) (q (q (w 0xc84270826b1662 0x17ec118862c83f3 0x16f448d863b01e6 0xc8442288af05da) (w 0x66454842058f96 0x107c64f845508b6 0x2f406380e313c2 0x8143cb42bf8a26)) (q (w 0x106c0fc8899057e 0x228c2de813f0b92 0x22bc17687cb10b2 0x63c1558123108a) (w 0xbb453f817f031a 0xcc409f80b701f2 0x1fb40778b490246 0x1a0c649414f829e)))) (q (q (q (w 0xcac3a441f987d6 0x11142fc42058976 0x30742c884790446 0x157c42288e10a5e) (w 0x17fc2de8a25131a 0x1ac03f820c857f 0x13842b18b2e841b 0x71c1338a5a861f)) (q (w 0x1a7423f867b0342 0x65c289828d1366 0x3334179830f110e 0xbb46028c910dca) (w 0x16f405b876f01d2 0x206419885fd0f7a 0x48c0d1888b0482 0x1f8c09f8b490536))) (q (q (w 0x3be077814f111a 0x1534518414f9736 0x20c07981548343 0x1e5c0ae831f0956) (w 0x14e439482ab12f6 0x2a542f088b7031e 0xcc41768c0515f2 0x2a64091880903be)) (q (w 0x2dc07c80c908ea 0x53c3e580ef027e 0x1cc29c8c148347 0xc7c0d686750b3e) (w 0x57417687cb01e6 0x130c112872880e7 0x3a412587550a8e 0x2e74039882305fe))))) (q (q (q (q (w 0x44c08a885b03da 0x57409b813d022e 0x11d412087cb0836 0x63c4d5879705da) (w 0x3e41768a7f031a 0x180445b813f016e 0x1fb430c883b0482 0x3bc0d18615115e)) (q (w 0x1ab2039cb49029e 0x3ce19b80ef97be 0x3a4401809112d1 0x32465740918192) (w 0x173c2378012829f 0x2efc1878b3f0e4e 0x16f464887a318f6 0x1edc2408ae68347))) (q (q (w 0x2334379842116ca 0x89607486ad0d6a 0x114c1448905099d 0xc8e19a82c10bba) (w 0xbd45d5847f0121 0x8e42bd832305e6 0x68c40082250fa2 0x278c2de8b7918aa)) (q (w 0xa7c620814f01d2 0x48c06383311392 0xfc3d187f7017a 0x4fc064880300e6) (w 0x12246318caa807f 0x17f4307880d18aa 0x4fc0648803007e 0x310201fc13f18a2)))) (q (q (q (w 0x3144091829f174e 0x4fc039803f1886 0x1e0c0ae857c807f 0x272421e8b09117e) (w 0x4fc064829f1882 0xa9401f861100e6 0x24647a803f80e6 0x208c3e48845116d)) (q (w 0x48c09f829901f2 0x24401f888d00e6 0x99c1958b84829f 0x246c13f851d0b46) (w 0x22dc5d387970312 0x3e441182ed0f92 0x1f2c09f80b70532 0x22bc01f80730246))) (q (q (w 0xfc4468091029e 0x48c17f8028829f 0x2be445b82991046 0x24407c814f05da) (w 0xa601f813f00e6 0xfe28885150fd5 0x101c4c6855f0b1d 0x16f42ff82bf144a)) (q (w 0x16ac01440738a5e 0xa5417985ea8053 0x142c28685a30a86 0x2654210836501ae) (w 0x24624488cd11d6 0x48e4c68a5d03d9 0x5e40be89870fa5 0x53e2cd85dc827f)))))) (q (q (q (q (q (w 0x68e40385111001 0x176c29b825d0f19 0x89430782ac844b 0x89443e82dc844b) (w 0x265406b80e306ca 0x89624480290842 0x158c1b88c031999 0x3542ee846f1702)) (q (w 0x6844af425d8b7a 0x37447141a18f86 0xb0c16481a0857f 0x1b4c4c041a19286) (w 0x122419b8a310d5a 0xcb65cd88668647 0x14bc5b1433390e2 0xe362708b710c1e))) (q (q (w 0x17943e182df0e75 0x122415f8a310c6a 0xb7e02b80530482 0xb04165825d0ed5) (w 0x12cc542425d8bfa 0x9744d480e30f1a 0xa418785fd1702 0x32b212ec4e1114a)) (q (w 0x23ac37b88ad1212 0x195c32a865f128a 0x28c408582f90606 0x97443a848905be) (w 0x2104435886f0482 0x150c014838d102a 0xab4014833316b2 0x1fec01487df0662)))) (q (q (q (w 0xa74416425d8052 0x13321dec81505bf 0xc5c666441993b2 0x10fe4608104883f) (w 0xef218ac3151755 0x23da12ec25d0052 0x102c2cb4475967a 0x9740148870892f)) (q (w 0xd2c126884684bb 0x12ae546810a849b 0xa4261c5ad0ff5 0x1c00686c489c7) (w 0x95c04b44f58022 0x5341f081150262 0x2e04244807f0992 0x11dc237874b10ea))) (q (q (w 0x4c6014845309ea 0xcda27ac3511329 0x14663e183351286 0x147623584711701) (w 0x97601484c304b9 0x1536014829f10e1 0x1a9a220c44110bd 0x88c0f641dd83ba)) (q (w 0x9762a6825c8447 0x9742a6c0291029 0x15f611e87c284bb 0x257a12ec4e304b9) (w 0xce2271c2c5059a 0x30e22bec3350afa 0x12b62de8601095a 0x14642be81db1899))))) (q (q (q (q (w 0x9722bec6350a33 0x3a44b3425d9682 0x9dc0f883388b1f 0x12242c741f18592) (w 0x164617e833a8b1f 0x2fb2316c2810551 0x19d632a8673919a 0x15f21d3c3a71271)) (q (w 0x19ee05d80c500a6 0x422340c5ad10e1 0x195433d851918e6 0x146605d80c50d5a) (w 0x15f233dc0290d01 0x15f605d80c501ce 0x19ec340c0290ff5 0x1a760738cd28d07))) (q (q (w 0x23ea353c0e917d9 0xa7c40a46a98912 0x732369c6830052 0xa419641e583ca) (w 0x263c0c081c48dfb 0x18d419186b10f86 0x19cc07381030afa 0x1bf428c80910326)) (q (w 0x205405d80c50482 0x21bc3ef886b1082 0xa419941818052 0x2a4c14782248647) (w 0xcc446688eb0122 0x2712048c4890d06 0x23e4487855b0582 0x133426583e108a6)))) (q (q (q (w 0x122404886ad0dd6 0xef40c0860f0646 0xa440a87b50ed6 0x97406086830b6a) (w 0xcb434140918da6 0x8bc2e741818052 0x184c0a7824d070a 0xc620a7c16505ce)) (q (w 0x8960b2833f0c62 0x4c44e68aa7137d 0xdc403f82250696 0x21345c083e10f1a) (w 0x114c23b846f0992 0x274c3a58165029e 0x1f7c2c786550dd6 0x20b4153861305ce))) (q (q (w 0x178c0c084890f8a 0x24414080e90d06 0x304014876b0f6a 0x9645c0409184ba) (w 0x53e17c8ab48263 0x1a020c0c339066a 0x3a43b640918122 0x1adc33f81e4844b)) (q (w 0x93625d8c1283cb 0x35409842598ac6 0x1ed459f825905ba 0x31fa098c5fd0b7a) (w 0x106c19684c517ae 0x1dac09885fd0f6a 0x24443a825d0182 0x20b212cc0290cf6)))))))) (q (q (q (q (q (q (q (w 0x2be43e082c10b22 0x11d2147c5bd0052 0xbcc41684bf08de 0x1ed420d8bcb0e7e) (w 0xf12191c0290f1a 0x42446484cd006e 0x1a7c32e863d0de6 0xa3c433848b0646)) (q (w 0x1e340718259102a 0x21d43b585fd0262 0x30404884f10052 0x19ec12e80bb018a) (w 0x1082048c681006f 0x9143a041318926 0x1e404942598482 0x73433b827684bb))) (q (q (w 0xc8e6658ccc851f 0x238a196c0c11851 0x274a199c0e90182 0x1b7c39f433f81d2) (w 0xb9418d819c877b 0xc6c29b8ae0833b 0x2845de42e5833a 0x9362ae824c8143)) (q (w 0xc6e2de832b1715 0x2d621e2c6930215 0x126419644938aca 0x12fe25d8b7e8933) (w 0x2f2209dcaa30275 0x238449b8b970b36 0x12a40a544c98a5e 0x14743d681228297)))) (q (q (q (w 0x14663da85590ab6 0x266a29bc5351701 0x308225fcb93097e 0x118c267457d89c6) (w 0x8d611a83368c63 0x17e22bec57d05f6 0xc0c11a467792e6 0x19ee12881ec846b)) (q (w 0x254a340c19711b1 0x1a02341c2410a2e 0x8f456a46818a8a 0x18c2349c339066a) (w 0x1af4234463187ce 0x1af602b893e88d3 0x2a722a9c0570aa5 0x8ec19c46d391d6))) (q (q (w 0xfd461946fd859a 0x116426547018802 0x116442f472d8902 0x242239fc4cd0996) (w 0xbec65b47438a8a 0x1d46361869309c6 0x1a4a01ac0350c5d 0xc6c2fc469389c6)) (q (w 0x11ee23d85b68637 0x1d423adc2f31095 0x3a45b9475f8c62 0x31405d832e8ecb) (w 0x1dbe1fa8ca08edb 0x53a3b8c2ff0f61 0x42c3d88339017e 0x16dc392865f0d6e))))) (q (q (q (q (w 0x1e9e05f84e2829f 0xab23d6c47f0ee5 0x2ec15f42ad84e6 0x41405f86928f7b) (w 0x148e0b385228f83 0x4223e2c2ff17bd 0x1c9432f814f01ce 0x9ec0ec414f8b6e)) (q (w 0x90417f8a448f97 0x1ab419a47d18b6e 0x231a409c2ff0f8a 0x207e073805306d2) (w 0x20de3f882ff0fad 0x8b428283d70add 0x17e42ce859f086a 0x16c445345058bee))) (q (q (w 0x211e2d5886a908b 0x242a429c5b310d5 0x211c451486d8876 0x21f621c8b94908f) (w 0x200a423c29b108d 0x207640e884710a6 0x211e447861b1161 0x1424283804f0369)) (q (w 0x231e3008b0290a7 0x2b415a812b023d 0x2e9442885dd028a 0x220423584d90b7e) (w 0x47e4d088710052 0x1f7c5d7837f18ad 0x144428b854310d2 0x1c4c16d85b70b02)))) (q (q (q (w 0x1ac435987fb0e3a 0x305c16083390b5a 0x149c43783e10bba 0x101c43782450bb2) (w 0x16fc014882d0e96 0x51442842b588d6 0x47c15a8865174a 0x135426c816302c2)) (q (w 0x16ac08f414588d6 0x5b20a2c145023f 0x11ac2ee8409068a 0x1364228812b0b7e) (w 0x11ac2ee84d5028a 0x126443a412b8b7e 0x24f419e87fb1096 0x5b63c6876b02da))) (q (q (w 0x5b419ec6d70985 0x10444d0886510e2 0x13642df85dd0256 0x11ac26a8409028a) (w 0x11ac19e411f823e 0x804437412b8b7e 0x1f1435641458a22 0x8b411387ca82db)) (q (w 0x205440988750636 0x14402c87df0532 0x17743da898d0582 0x5843a585bf08d6) (w 0x21a40a285b68637 0x21d432e8c0d0e46 0xcf607488130212 0x1f7c0a7851711e5)))))) (q (q (q (q (q (w 0x20541e6829910ea 0xb042ec831b067a 0x1ed44c6884110d6 0x16fc23585c90bba) (w 0x5143ad87b0829f 0x25ec43a8b5b10d2 0x136c3c982b4828b 0x26340a2878d029e)) (q (w 0x20b409587b50ed6 0x130c2ee82c117c2 0x10dc43285bf08d6 0x13c14a412b823e) (w 0x1fec01487fc809f 0x53e24f8ae4828b 0x21c215ac0290d89 0xa5c3fd85ad053a))) (q (q (w 0xcf61b7842c8637 0x216a1e6c3450bc1 0x10dc19e44998b56 0xa5c47a433d8946) (w 0xd5a26cc31b053a 0x2c2c2a884db804a 0x10dc1f8836f067a 0x128c23e45818946)) (q (w 0x16ac26c447d886e 0x145c437431b8636 0x2aec0148b8089b3 0x13ac2d0842c8daf) (w 0x208a3adc0230e3b 0x127408f47938b56 0x10c425381008f97 0x1f2c558831b085a)))) (q (q (q (w 0x130a3fec619086e 0xcf400744c38b56 0x186421b87cb0ffa 0x15cc0b181008ffb) (w 0x204e00683a508fa 0x3c25180470725 0x2ac43fe8357173a 0x10dc3e5831b1026)) (q (w 0x10c5ea44a38c32 0x10e1bb843707fa 0x10c29c88c50bb1 0x10dc30c847106ee) (w 0x2a5c2d987268087 0x10c1cd86c502ee 0x11c426f816901a2 0x10e21b86190946))) (q (q (w 0x4020b4c0130012 0x152c2f544a38006 0x2ab408547fd891a 0x244437b865f018e) (w 0x6c08248138dda 0xda431f401b8212 0x6c1974369833e 0x1ac436f865914aa)) (q (w 0x22c26648d18d5a 0x2f7c32a86eb0212 0xd4084408b81d2 0x197c52a828d0036) (w 0xe5c1f486f70d42 0x1a14345808b090e 0xcdc16782c7046e 0x3bc0748b61066a))))) (q (q (q (q (w 0x22e2528402806b 0x17842ef85bd0c45 0x170416b811a81df 0x8de22b83968237) (w 0x10b2109c213050d 0x1b1216bc35506ae 0x153440b43e98b56 0x115e2d5882c8807)) (q (w 0x14b2095c4a10255 0xcd2250c68b0e0e 0xa4433454d91ca 0x5e40be850a91c7) (w 0x23be3dc837511cb 0x1a5a47ac46d0749 0x14bc5a948f78bfa 0x23d623988f491f7))) (q (q (w 0x1ed2482c4a514e9 0x16f43dd49098b56 0x5dc29784ec8f77 0x11cc5e9490f82fa) (w 0xf641ee877c922b 0x5dc28143d982aa 0x140e274854102fa 0xc143858aa50efd)) (q (w 0x1c0bd801105fe 0x5ee1798179001a 0x5f40bb81e10a05 0x78618385e682fb) (w 0x13e2183c545162d 0x216a281c4fb1646 0x3400880071212 0xa45dd86f48efb)))) (q (q (q (w 0x1c15a477f8f6a 0x5f2484c00d0022 0x90455049198aea 0x1c008877e9237) (w 0x5f4309877f801a 0x520bec77d0aea 0x8cc12281d900ca 0x5dc00680070022)) (q (w 0x5de120879f02f2 0x1dfa0bcc90911dd 0x1f4a3bfc77d0bfa 0x5e438a877f11ba) (w 0xcdc35688eb1232 0x1c00886c902ee 0x1ee20bbc17d001a 0x23dc3e9817b056a))) (q (q (w 0x24640bc817705e6 0x442ba817d0d92 0x1df40f3800d000e 0x5ee0b18a1482ef) (w 0x26fc2848bb10575 0x79e2e18b0082fb 0xce215ac0fd16d5 0x1024114477d848a)) (q (w 0x1dfe07e89ce8453 0x1c52477c4390859 0x1b12287c1930a1e 0x1262484c6cb0b5e) (w 0xe4224cc6c510da 0x1264484491980ca 0xfa61f4885a8933 0x1b1249bc99115d5))))))) (q (q (q (q (q (q (w 0x1aaa49ec7270b66 0x150c520493f853e 0x10ec16b49438e2a 0xe8c26284c1128f) (w 0x130624c8177073e 0x90458389431461 0x11fc49f817706aa 0xc1426086e511de)) (q (w 0xe7c1aa83a30f16 0x1b340bb83570736 0x10ec21844c18932 0xd5c1aa84c101fa) (w 0x150c28744c182ee 0xd6451889e51686 0x1ab4475817706aa 0x251a287c2ff066e))) (q (q (w 0x5dc120850f08fe 0x130438584990d9a 0x235415287268f17 0x11fc21a80d70d8a) (w 0xbfc0bb835706aa 0x130438584990d9a 0x246246ac78b0d56 0x143c12280150876)) (q (w 0x1c2c3c586ab11aa 0x5dc1aa83530982 0x561f484990d9a 0x126605e80c70c69) (w 0x142c283822d0ae1 0xd541ac85750983 0x143e2f18177073e 0x29a2385c2970e15)))) (q (q (q (w 0xe6c1cf80150542 0x29a23c5c1770746 0xe6c1cf80150546 0x10d246ac1770746) (w 0x16dc06b871b0f5a 0xd5446a885b0d02 0x1aac289817706ae 0x1c2c28787150f16)) (q (w 0xe8c1cf801514d2 0x140a287c1770736 0x331a340c6c70d72 0x143c49e46ab8d42) (w 0x17a63d785e88a1f 0xc4c1a38af70add 0xa9c14e827103d2 0xd642ba85a70546))) (q (q (w 0x54534835706aa 0x5dc1cd83a3073e 0x262a138c50f0d9a 0xc4e1a983590aea) (w 0x9c42de81770736 0x9c61f4850f0d9a 0xc4a1a3c5af0d95 0xe6c1d182710dae)) (q (w 0x22d2189c177073e 0xe7e014839b8b5e 0xe3a08fc601023d 0x25c44c543a38802) (w 0x3844e943e98716 0x1c5656a83368e17 0x293212ec05d04b9 0xb442e6c5cd0e56))))) (q (q (q (q (w 0x1e2e23084ce8e57 0x1e823d6c6350af9 0x1e860ef81fd0412 0x277242dc61d0b75) (w 0x12c442848d58b62 0x141c1ed842c9233 0xf5c1ed8432927b 0x24fe5958af687b7)) (q (w 0xfb24a1c3cb13ad 0x15fc2c18529185a 0x1ae438686d10aaa 0x6f41e5836d0d7e) (w 0x3ac10d8423032e 0x3a40008bcb17fa 0x21420dec05700a6 0x16341ca436d893a))) (q (q (w 0xfb621d8b708797 0x1aca211c4e11659 0x2b6c4af449d9802 0xdbc0044529846a) (w 0x10a437745559562 0x30ac63e89170e4e 0x308c0d184e118f6 0x12c05784da8347)) (q (w 0x13041ed893d07a6 0x10ec5ac84e1137e 0x15d43d1804b86ea 0x15ec51844299012) (w 0x19c33244db9052 0x2724086845f005e 0x26644ac876301a6 0x14e42e883e10aaa)))) (q (q (q (w 0x18c50b818b072a 0x2ee407a850f06c2 0x5143d1842d085e 0x155438e402f8ff6) (w 0xd5c45283610316 0x24842d084110826 0x11fc2488783005e 0xa7c3f982ff09b6)) (q (w 0x20043ee85130faa 0x20343ff87f50852 0x16ec48586110c26 0x5140d188090876) (w 0x79a017c5750f46 0x8c404340d38742 0x202c4368144810f 0x68e0a384dc821b))) (q (q (w 0x42400d8c9300b5 0xa7c3f980e114aa 0x287a0f3c7f70faa 0x79c14f87f3033e) (w 0x1adc350865f0faa 0x32ec518873b0482 0xc1402588010fba 0x5141f688070f46)) (q (w 0x43440684911016 0x202c21d8ba0833f 0x79c0cf87f483cf 0x18b20cfc80b028a) (w 0x26da0f3c1b90662 0xf8c28186b915ba 0x23ac389834f07ce 0x1fdc35686b312aa)))))) (q (q (q (q (q (w 0x201c01780291006 0x2034405814507da 0x254414a4231821a 0x13ec27c819306ca) (w 0x7ec29489b68853 0x1c3c1a7857f07ce 0x200c3fb842912aa 0xbc58382f905e6)) (q (w 0x43419c880d0876 0x5141f688070482 0x7ec25044299016 0x1c4c1a7857f07ce) (w 0x8c419c84290e6e 0x1f7458382f90606 0xbc40688031002 0x1fcc07e88070482))) (q (q (w 0x1e0c1f6810d03ce 0x12c4058145033e 0x5141f6810d0f46 0xbfc4dd419f9016) (w 0x1edc545868083cf 0x8c457f86ea8463 0x1f740f382ff14a6 0xa440187f71002)) (q (w 0x1fcc1f68807005e 0x1f54086880d053e 0x12c4058145033e 0x5141f6810d0f46) (w 0x2e843fa402f9016 0x202c0a2843b005e 0xbe3fd880b188e 0x12e0cb86ab0515)))) (q (q (q (w 0x2c1a086c4051621 0x2f40784145860a 0x79e233872a833f 0xba202ca290709) (w 0x10a640487fb0b5e 0x24da233c43b1631 0x90c24144dd8d16 0x64c2a18a048907)) (q (w 0x143e1ff8b368a07 0x299a316ca590d8d 0x2d52127c24f147e 0x10fc26745318a62) (w 0x199607e8434887f 0x133a043c3dd010d 0x31d42fd447b88f6 0x1aae46f88ca8d03))) (q (q (w 0x1aaa214c4c30851 0x2c9a1e7c3d3079e 0xc142f5403d807a 0x185c12746ab8922) (w 0xc8e3018322849f 0x142a35cc4910999 0x15c41ba84e1045a 0x1294463456b8ad6)) (q (w 0x8c652b82308da3 0xf02377c3db1475 0x2a0a038c35f00e2 0x1dfa1afc55d096a) (w 0x1ebc3b443c182b2 0x1244382470d85fe 0x1c92393c2ff0e3b 0x260a39bc5b71982))))) (q (q (q (q (w 0x16f42fb8b8b045e 0x1d7617f875c8ec7 0xcda2b8c22f0ae1 0xe0c5ee477f85fe) (w 0x13840e981d70a16 0xacc0ff82228707 0x28ac209810083ff 0x972080c4a5085a)) (q (w 0xc4444442238802 0x2a923c1c15904ae 0x10cc2d28365100a 0x2f423d1c0fd085e) (w 0x6ca06cc0d901be 0x16ac45a40df86f2 0x1f56439829b0f5f 0x14223eec41512ed))) (q (q (w 0x9ac14883210ae2 0x18e614986388fe7 0x6bc5fb822f0529 0x4c38f87f28feb) (w 0x142c14a83d70566 0x78c008826509c2 0x105405784130b3a 0x150452880128567)) (q (w 0x1fce27584e9076e 0x138413582db04f6 0x1054209859d03c6 0xa44159850884d7) (w 0x4a135c4e104d6 0x14241eb82bb0e3e 0x169c4de85c70a16 0x44270826504d6)))) (q (q (q (w 0x1fca148c1e303d2 0x171c148863904fa 0x9ac2d382bd0b82 0x78e13284e103c6) (w 0x9ae41682d10ed5 0x20ec3f681e7115d 0x1f542d488710eee 0x9fc14b829b019a)) (q (w 0x13a4293820b0a66 0x6bc0f6818d173e 0x4413284e10352 0x14cc2b841a983c6) (w 0x7b413e85f109d2 0x2ac3fa82950b4e 0x78c0088265014a 0x6a4284850b07ae))) (q (q (w 0x82c13f40a589c2 0x4a055c18d09d2 0x21c213ec8a50b7e 0xace2d482918b5e) (w 0xacc15eca211169 0xa6c05785a704fa 0x29405581ed0fea 0x6a4285850907ae)) (q (w 0x994270801103c6 0x2be27080de814b 0x2bc36280290de9 0x16bc44141a9814a) (w 0x5e43e741e390ca 0x13844f481a882f3 0xac06f83528353 0x13840c680ab09d6))))))))) (q (q (q (q (q (q (q (q (w 0x2422055c0a504ca 0x27a40d480a5015e 0xc4c37441a989c2 0x6ce1be81b284fb) (w 0x2416d85590a81 0x2a7c1b1827f09d2 0xdf627083530056 0x1b14374852f068d)) (q (w 0x13ac273818f04e2 0x2ac0f689d506fa 0x142c28388e5035e 0x6a40d980a504ca) (w 0x2960d4837509c2 0x1a6a055c1770f8d 0xd8c27641a98822 0x24a452641af831e))) (q (q (w 0xd1e2d4887284e3 0xdf60c682eb04fd 0x904276c94f0bcd 0x15c62d5886e8ab3) (w 0x9f22f8c5ab0fbd 0x1f8231cc0cd019e 0x290a34dc7df0052 0x16c445846e99472)) (q (w 0x21c41cf88808f8f 0x21c401488808fab 0x1fd61cd88708fe7 0x2d523fbc5b310e1) (w 0x289c1bc835d18ba 0xd4c1c847fb89c2 0x8cc22747ff86aa 0x21220b6c16d0efe)))) (q (q (q (w 0x24430a82e30f6a 0x14dc2ec48018052 0x52c2f9851d093e 0x20b40b688750b7a) (w 0xa404885191002 0x1a74317416d8c2a 0x5dc44a45198d7a 0x14de07489ae82ef)) (q (w 0x2aa08ac11502a5 0x243c055413f827e 0xe7e2d5839e9003 0x107a01fc03f18b1) (w 0x127c08f441f8c06 0x127e2ff8aaa823f 0x46a0a7c5c3029d 0x584114411b8622))) (q (q (w 0xf3e25a83ce8453 0xf6230bc6171091 0x146c25043d98976 0x5f6270817c8943) (w 0x84a125c23f0495 0x239456742138616 0x2efc63d87fe8617 0x1ffe064880a8a37)) (q (w 0x9f2298c35d0a61 0x14543ef48038012 0x3a44b4480590d2 0x20262708916900f) (w 0x1082111c06d0445 0x20360748b651286 0x41e02b80c7020d 0x25fa424c02910d1))))) (q (q (q (q (w 0x24743cc486d8d5a 0xa94344880a9113 0x9143bf480b8fde 0x144c0cb875c912b) (w 0x35c07088888ebb 0x231e4f588b89113 0x129c564886d0f31 0xdd42d088ef1112)) (q (w 0xa0440581b907a2 0x554056815287a3 0xde403e822f0d96 0x10f4285817d0a12) (w 0xae2056c4e102c2 0xd942608507127e 0x27a405681930a6e 0xa0440581b909c2))) (q (q (w 0x1d5c23f81610662 0x22fc12588ed0f32 0xf44154888301d2 0x178c17f875d1136) (w 0x15d419882810372 0x281a056c80b0482 0x2b4463415380b2 0x2b442385ba815b)) (q (w 0x2682056c4c5087a 0x2b626280ad0c3e 0x20940bec29b005d 0xf462898a348573) (w 0x2b4412868902f9 0x197c37b86d2815b 0x2b43d7417d8caa 0x1a743db8c968a13)))) (q (q (q (w 0x3a42408487020a 0x1b8c466865f0dd6 0x229c57b836516ca 0x155c45884e110ba) (w 0x1424447839f16b2 0x18a229bc8250fde 0x2dbc142877905e6 0xd6c0c9804901d2)) (q (w 0x262c5f3893f0a16 0x90429b87fb06f2 0x138418787ef107a 0xe7c5ac85571162) (w 0x14de4128509111e 0x45c30fc6470ef1 0x24fc285804902ae 0xc3c3fd837917ce))) (q (q (w 0x12641284e1073e 0x1a7432084551961 0x197c07488070c4e 0x2bdc1b28b650dc6) (w 0x138442e88a70092 0xe7c5ac85571162 0x1fbc29b8509111e 0xbcc0794049904a)) (q (w 0x20f412088250092 0x2d642ab88b10fde 0x126284888f073e 0x124285c0a513f9) (w 0x2d52024c39f16be 0x170c5f3853d06ba 0x14de18787cf137a 0xa6c31d861f1049)))))) (q (q (q (q (q (w 0x14f423f87cf13fa 0x12cc5f3835d16aa 0x2d642b285370092 0xe7c1878509111e) (w 0xa7431388248093 0xe7c41e82a30ffe 0x2e9c28588248a6f 0x1424447848b0a6e)) (q (w 0x1e62024c0490f32 0x1084205848b161e 0x1a7c02c863d0eae 0x223c3e7828d13f2) (w 0x20940cb80e90a12 0x2f9a285c39f0536 0x166c2258b930e3e 0xbf42fc85f50f32))) (q (q (w 0xa8c41e850b05e6 0x112e1cf829b104a 0x80c28781fd0c75 0x12cc3238be70ef2) (w 0x2d3a0fec7cf08fe 0x7f452585f70b36 0xe7c14d88250f9e 0x122c5f78a1e8a17)) (q (w 0x2fcc3ab450f81d2 0x27e427780590712 0x292c1798533031a 0x143c3cc81fd0a16) (w 0x65c225855d0abe 0xa6c41e882501d2 0x142444787cf0546 0x27f40fec39f1632)))) (q (q (q (w 0x226c28988b113ba 0x1fbc1cf85e30092 0x20944ff839e8897 0x14243e4888e8a17) (w 0x14f6151883c8a6f 0x22e41cf89fd0a6e 0xe7a225c50b0896 0x1f2441e450b8546)) (q (w 0x22e4284888f0a6f 0x277430e85368c3f 0x15d41cf8509111e 0x14c19786988a6f) (w 0xa0c06380bd0dd6 0x189c37188cd08aa 0x904210880701e6 0x142c30f428381d2))) (q (q (w 0x12644d89fd0092 0x1c5c22d8a91190d 0xd9c1b4834f168e 0x217414184810c7e) (w 0x9045038057114e 0x112c024819701d2 0xda63f78509111e 0x2f9c1b485c3146d)) (q (w 0xe4c3ab83e107ea 0x281c02880590762 0x22e4142847f05e6 0x20f412087c90506) (w 0xd94074885d114e 0x65c284888f0c7e 0x22c43f7844b0092 0x12e244804a8a17))))) (q (q (q (q (w 0x27f41cf82a30a15 0x12e074804a8a17 0x1a021d1c35d0745 0x7b208bc5c3022e) (w 0x15a4049811500d6 0x45c5f38a3b07ba 0xd6c5b7877902b2 0x2af2049c7cf071e)) (q (w 0xe241b4898b0a86 0x1d5c1d1809307c2 0x1e64179805100b2 0x143c1428a0708fe) (w 0xa8c41e82410506 0x22c4285804b1172 0x13c44fe885d114e 0x223c31f836501d2))) (q (q (w 0xe7c22581970a12 0x14f2049c0490fde 0x14dc0fe88b90f92 0xe7c284888f0126) (w 0x12602487ef13fa 0xae2049c29d1049 0x1012024c39f0092 0x17da08ac6050aae)) (q (w 0x1220fec5c30966 0xa9401740498b66 0xbe1cf80490b66 0xcbc024cc2d0e7d) (w 0x1eb2141c0010c5e 0x36c5fc42b98d6e 0x1adc2be8635017e 0x16dc392865f0d7a)))) (q (q (q (w 0x91c3fe875e865f 0x2fc34684ab00aa 0x84c27186330c6a 0x23ac379877f10ae) (w 0x39406d86b70d42 0x1c6c39182c5059a 0x16dc3b887370e4a 0x1cdc072832f05fe)) (q (w 0xe4a109c281069a 0x16bc017424786e6 0xe5c42f878a858b 0xb3629284870902) (w 0x2bb2197c37915e1 0x23441664369858e 0xa1435a819b0de6 0x66e0748239066e))) (q (q (w 0x13ba12dc25b0cf5 0xec41c581d7076a 0x11fc38241d786ba 0xe2e182871c86e7) (w 0x1ab435a86f30da5 0xec617f8334872f 0x2c605980b10b4d 0x1912059c53317e5)) (q (w 0x18340a7440580d6 0x2ff400d8ae6829f 0x112e24588c901c6 0x1c6a284c1931011) (w 0x30c3ba450b83a2 0x14962d588648a1f 0xf2229bc5af10c9 0xc2460c84cd03e6))))))) (q (q (q (q (q (q (w 0x2614355821510ae 0x1c8c35b88eb0de6 0xc1453c87250e36 0x93e127844e842b) (w 0x1652184cccb14e1 0x15741fb85f903fe 0x11ac2388abb0952 0x1ee4100852f144a)) (q (w 0xa8421441ff8b7a 0x11ac2388aba8403 0x14f617184288793 0x17da2cac4e1169d) (w 0x117c439461f8b86 0x18a630a895a8c4f 0xb12319c0a50851 0x1afc1b546418052))) (q (q (w 0x191e320886e8c8b 0x220c33dc02f10e5 0x1a3615184288d03 0x21ba069c4af01a5) (w 0x1aae34686998b66 0x2b8235fc5b10d01 0xb940ce896f0b12 0x1dac17386be833b)) (q (w 0xb9643284890666 0x195456589d30e95 0x22fc2c782f30f1a 0xb9424480e90bd2) (w 0x18740ce42e590ca 0x205417288750d7e 0x18742d987b50fbe 0x1a34355829d054e)))) (q (q (q (w 0x67421d885a833b 0x16cc346419d8d56 0x16262d9886685cb 0x216a2f4c5b10159) (w 0xa465146e3887a 0x216c21d887710ce 0x676355819d0dc6 0x185a355c8d71769)) (q (w 0x219a371c177068a 0x10ec35f471d8b5e 0x1b8c30e85bb0e6f 0x16bc40a461d833a) (w 0x187630e868c8dc7 0x10a43e3802910dd 0x16ea39fc61d0546 0x21fc1a4c43b0692))) (q (q (w 0x6760ce861d0e7e 0x214230ecb5704f9 0x15c4457473f895e 0x19923d6c19d0f17) (w 0xa5c2614665896e 0x3fc07b827c852f 0x1f1e2d588748f5f 0x1daa3e7c5ab10d1)) (q (w 0x219a3fdc45d08ca 0x155421a47ff8b56 0x11a660c84689017 0x21da423c84910f1) (w 0x25e4214484991c6 0x82c09a4857854a 0x205209ac20709d2 0x1e2420142079936))))) (q (q (q (q (w 0x10a2105c20710ae 0x10ec20148578b66 0x8d4626818090bb 0x21b621d86808303) (w 0x10ec09948898b76 0x37c34083530267 0x13a4016817909c2 0xe14444858709ce)) (q (w 0x29447f435389c2 0x1f763ee80128b0f 0xfa21a9c58706a5 0x154400a837506c2) (w 0x161c45880af0d02 0x188427083850bde 0xcc426283530b76 0xd4e20a8b66815f))) (q (q (w 0x150436043858b86 0x10a439b80ae87d3 0x10ec5c840af814a 0x2db4011897d0a83) (w 0x1384057809106c2 0x25f2444c0a50852 0x29421488c78122 0x2bc444827d0266)) (q (w 0x215a06fc4e101be 0x37c1054133814a 0x37c14f838c81bf 0x2be10580a5015e) (w 0x2a7c136841316cd 0x20b206fc4e10366 0x82c057829d0266 0x6440118540815f)))) (q (q (q (w 0x2945aa8bdd0412 0x4cc1b087ae8267 0x8261b180088367 0xaea136c4390b11) (w 0x37c0ef88c50bda 0x29427084e90d82 0x2c543c840df8b76 0x214448c889108fe)) (q (w 0x20c412086e50e7e 0xaea1b1c7e31116 0x2ec41f484c103be 0x37c1db83630c22) (w 0x150c13685bb07b6 0x138409981b30e7a 0x2bc14e80a50852 0x16bc3ef40df8416))) (q (q (w 0x6ce2d7882c8267 0x161c136c0ad111d 0x37c463820b015e 0x37e10580a50852) (w 0x2d9a1b1c0a50719 0x9b21c6c5c7088e 0x37c1b183b78b62 0x2bc10580a50852)) (q (w 0x1462052c20b053e 0xb3c34540af97fa 0x82e232872a81bf 0xd8e239846d0011) (w 0x111e3d485571451 0x119623784771701 0x13063b580cf10c5 0x15061c9858b163d)))))) (q (q (q (q (q (w 0x26fc57b822d008a 0x161e27080a50502 0x10a22e3c6411109 0x1cae2d986e5854a) (w 0x20241c181a70a81 0xdd421185bb0f12 0x29414085c70876 0x18402e86cc8847)) (q (w 0x108e21188748a83 0x19ea2e3c4810841 0x19ee13980370b62 0xb3434582fb0335) (w 0xda20cdc281069a 0x23ac3b442cd85ea 0x214c15d858686d3 0x16ec27080a50502))) (q (q (w 0x1cfe2d7826c8577 0x1ea643b88670052 0x3c00980150dad 0x4f200ac4710012) (w 0xa043c4413b8276 0x9cc1544851814a 0x215e140833110a7 0x28ca1eac3d517b9)) (q (w 0x17f43b14863944e 0x214615288509113 0x9f42df826906a5 0x22940d885670dae) (w 0x13845ac89e90576 0x21244858b71054a 0x6c62dd861110a2 0x20321a9c7c90365)))) (q (q (q (w 0x17343568461119a 0x66c167852b149a 0x14c0748b61059a 0x6f40df80ea8a57) (w 0x1c4c31b81050002 0x1a8432f867f119a 0x1bdc37586f10d6e 0x15c02980590a56)) (q (w 0x9040748281069a 0xb3c37b819a837b 0x6f408482710cbe 0x21ac437819b859a) (w 0x2c642d7882d0fbe 0x13c407483530846 0x10a415182a5014a 0x10a40d886810a6e))) (q (q (w 0x6fe2c38a40837b 0x179a0f1c1b103c5 0x1b7c475828d0a06 0x9c617f80e90d5a) (w 0xb361b18ca506a9 0x29412082710efd 0x9c6214842303c6 0x1dd21b1c371037d)) (q (w 0x6fc1b282cd0dc2 0x102419784d706c6 0x1e5423f875302c2 0x21bc45f88ed0496) (w 0x3a415282ff04e2 0x2ac21180a503c6 0x6c42dd82a30c42 0xa8c34081b30852))))) (q (q (q (q (w 0xa9409984290362 0x6ce21481b10d02 0x16ec0d9861b0e39 0x10a40de81b10d02) (w 0x6cc303871c8367 0x6c42dd8681037a 0x6c621488510852 0x10920d9c0e91639)) (q (w 0x1c6437a813f01d2 0x6f61b283550d92 0x1aa20dfcc4f0fdd 0x12ec2f941e38b1e) (w 0x6fe0df87d884e3 0x11b4197c00f1005 0xcba1b1c473194a 0x152c414432f8026))) (q (q (w 0x28443db8c1e88db 0x8ec29444738196 0x1ad40f085eb066e 0xd3432a865d11d6) (w 0xf5225dc2ff0502 0xa441743d589c2 0xb1443344d7905a 0x21dc42481b1087a)) (q (w 0x6c421d81b1087a 0xbfc2238422858b 0x260a223c0a505e6 0x125a281c563096a) (w 0xd4079874b0466 0x155c08a860505e6 0xa041a687c90846 0x219443580a5058a)))) (q (q (q (w 0x3ca01ac1b10876 0x2942ab87090466 0xd94160830a822b 0x78c2128aed08a6) (w 0x1d2c20581150846 0x21cc42784470496 0x10ec43280e9006a 0x1b9416280a50fbe)) (q (w 0x6c40ce882d10de 0x45621d887e806b 0x165436e855b18c9 0x183c2708b5902f2) (w 0x10a42e48029022a 0x45601a82c50362 0x6c408a85af10d9 0x21ac0cd4035806a))) (q (q (w 0x13c42d7882d0fbe 0x29407482c5006a 0xd4a08ac4290546 0x29416281150d1a) (w 0x10ec43d41158dca 0x32c63384d082f3 0x66e140834d1422 0x2192185c43b0fc1)) (q (w 0x4542d783538876 0x78449c41158362 0x1ff411e82390af2 0x295c3db84cf0efe) (w 0x1abc140834d05fe 0x6c20f0c7330dda 0x2b0c26544258876 0x1dfc1b486ac888f)))))))) (q (q (q (q (q (q (w 0xc2c5ac82410a86 0x10a421282a3105e 0xd408a886d0052 0xa8e05281b1058a) (w 0xe321b4c5b90361 0x48c0f6832f04ce 0x2e7c452830f0aca 0xa8c2708b590846)) (q (w 0x10a44368369054a 0x15d405582c50362 0x292a151c115006a 0xc3c29d8b810966) (w 0x263406a8ae1167e 0x2ac214878d167e 0xb1401a8575190a 0x2940d882a306a6))) (q (q (w 0x21cc21185fd0846 0xd4c0f181150546 0xb140d880a50546 0xa413a882c8547) (w 0x2bec37584bc84eb 0x122413a882d1592 0x2f6a13ac0e90052 0x28c42468add0336)) (q (w 0x150c17f82410976 0x116c2128b59105e 0x9d40bc83530616 0x6c40528281069a) (w 0x1a3416280350546 0x316a0bcc429054a 0x108c2fe85bd0926 0xa8c229886d02f2)))) (q (q (q (w 0xd42ba80ab022a 0xd621481b1058a 0x177408ac445065d 0x3562de85fd01aa) (w 0xdc0bcc5b306a5 0xcba0d8c03504e6 0x1ae213ac46f08ee 0xa8e248830d134a)) (q (w 0xa9639d86a11769 0x2dc401b856b10c9 0x2d64485803504e6 0xb160d88b9510ce) (w 0xf4c4df81d30725 0xaa45ac82c506f6 0x16ec5ca861310ce 0xdc052828110ca))) (q (q (w 0x6c60d8803504e6 0x6c60d885b30069 0xf4c58f8b29065d 0xe0c0d383930b16) (w 0x1e2439e880903ae 0x16ec052828106ea 0x75e064882a83a7 0x6cc0eb867b10c9)) (q (w 0x4d40e7840f02b2 0x2284229839d132e 0x2c4054826f08a2 0xcbc1ad8385082a) (w 0x178c0e981b11316 0x2cbc2f785ed170e 0xaa41c1851b09c2 0x29414085bb0c12))))) (q (q (q (q (w 0x2a6055803504e6 0x2a41ae87a516a9 0xa0430482a90706 0x16ec01a8273014a) (w 0xed44d181908153 0xfa4360835d07aa 0x188415382bb03be 0x6c401a82730152)) (q (w 0x2d52054c5bb09c2 0xaa41c185bb0796 0x9cc052828110b6 0x162c52040b1806a) (w 0x9bc3ee413586fe 0x6f400888bd039f 0x2c409a88630726 0xaa41c18c7b184e))) (q (q (w 0x2a442d853114a2 0xa0427085bb03a6 0x17a4052803504e6 0xcba052c0350362) (w 0x1cdc05240a987fa 0x2f1a01ac1b1006a 0xf6a052cbff1182 0x1b4448283cf0346)) (q (w 0xeac0ea40b1894a 0x17a209ac57f0b0a 0x26120d1c5bb0c22 0x10ba0d8c30512ca) (w 0x2da20dec41301ea 0x2e7412341d38c22 0x12dc37741d5865e 0x110422341d78aaa)))) (q (q (q (w 0x504158868b1052 0x8f435b866d130a 0x2d1458b873b0472 0x5062a283050922) (w 0x1e0407e870d0fad 0x35c3f387db0282 0x18443f186130fb2 0x1f9430787eb0a8a)) (q (w 0x1fbc2fe87f1006a 0x8e617084288283 0x1f7a11ec5af0fdd 0xc4450d424785ca) (w 0x82154c2e104ce 0x104c1ab856d044e 0x12dc5778a3b00fe 0x1c043cf8c330aaa))) (q (q (w 0xa9615286508043 0x91c15dc5ab0fd9 0x130a170c7df058b 0x17c43f642e59206) (w 0x8562488214861f 0xc462af8bd90be9 0x1f821b4c1330fdd 0xa6c214437b8c82)) (q (w 0x30cc2aa8a7a8537 0x10a21bfc79f1232 0xca40fe426984d2 0xe1615084c28707) (w 0x185a1c6c2e30985 0xe342d583938f6a 0x21243da824e871b 0x106c2db871b0b1e)))))) (q (q (q (q (q (w 0xe142f843ab8052 0xeac437841d076b 0xeae014886901d2 0x135c3b484f70a15) (w 0x1be438d88eb0756 0xa4434841b0b6e 0x2b4c16d84c28757 0x212430a844f04aa)) (q (w 0x135a12ac41b0a92 0x20144378255070a 0x106c43483ab0a22 0x1f7a12ac0290f6a) (w 0xb8c150861709b2 0x95404880290f6a 0x64c2bb82848543 0x150c0b6850d10de))) (q (q (w 0x2d943b4884906ca 0x1a8431e873b0d4e 0x135c17f82890d3e 0xa4074841b0542) (w 0x1f1438d416d84aa 0x170450942a18b6e 0x27342a181ed0afe 0x2e0411983710a0e)) (q (w 0x18640b1812b0696 0x22945cf82f31092 0x1ed42708bdf0b1e 0x1c4c38d88bf0f1a) (w 0x115c17185b70e42 0x106c0b680290542 0x21ba048c2550122 0xa8422b8091071a)))) (q (q (q (w 0x18d2048c02902da 0xba421440198032 0x58e13f84288257 0x10a2067c0cf0851) (w 0xa6421440cd819a 0x956132842882db 0x10a2132c27305e1 0xb64214426784ce)) (q (w 0xa6616d842884ff 0x10a20c4c1890851 0x63c214418d831a 0x6461398190831f) (w 0x10a213dc27b0851 0xbac21442a185da 0xb6e4c6842885b3 0x10a205ac0b50851))) (q (q (w 0x240c21442e39406 0xbae54a842885d3 0x10a2176c9330851 0x18ec21442f19022) (w 0xe163df842886e3 0x10a21c6cb9f0851 0x9cc01b43ab93d2 0x1ce0398428806f)) (q (w 0x10a2091c1230851 0x2d3c21441af835e 0xdf61be842884e7 0x10a21e5c6390851) (w 0x165421443cf8982 0xaa6154842887ab 0xf6e438803510d1 0x1a321f4c4e116d9))))) (q (q (q (q (w 0x1b6c0e443fd92fa 0x28920e4c5130a8a 0x5e42dd440f98da 0x1e34014878e82f3) (w 0xf6c0148878882b 0x40402381d4883b 0xe6405887cb094a 0x180421b86d107ae)) (q (w 0x2a2058c08b120a 0x9fc0b140a987e2 0x2d430e410184ce 0xf5e4968a1e84ff) (w 0x2ba06fc2c701bd 0x1ab435888cd0cb2 0xcd437e87c2815f 0x122436186c7015e))) (q (q (w 0xafa057c46308b2 0x1a1434e862f017e 0x8d435e82f90f86 0xe5c0be83350dfa) (w 0x20e2057c489015e 0x99c08e417d8f5a 0x147401b82e8823b 0x24443a40378296)) (q (w 0x24aa01bc03704cf 0x21a2163c14b0a3a 0xe4a01bc3db006e 0x12bc2f943358a7a) (w 0x14f430b43938b86 0x108e60c86c6872f 0x1cf2017c029005d 0x1a9438344258ad6)))) (q (q (q (w 0x11061fe882e8853 0x176c13a820505b9 0x205a222c5bd0bb2 0xe420d9c2250366) (w 0x13a112c377008e 0x634277404d809a 0x2d2c16d404f8a66 0x2e414143918baa)) (q (w 0x182c28c80488507 0x114631886bd01ba 0x18c422882830209 0x112a141c6bd0d3a) (w 0x6340b1444b892a 0x115e05484d488a3 0x13540d886070fe1 0x1f942918409037e))) (q (q (w 0x6c612387d9006a 0xa6a0dfc60f0991 0x8c2249c7df0b66 0xbc2a287db0fce) (w 0x2e6c3f642318fbe 0x125609987ef0be2 0x1bcc24a82310fc5 0x26dc39a87390df6)) (w 0x2318266 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,76472860120873842840051777),(12,14942159947176620400646),(13,18790662149),(15,10920940892388331790341),(16,23204014895147910912941856616474130429066546823208),(18,118761216065669),(19,66800826099900788803485832),(20,16979255381),(23,8322211925),(26,2040039),(27,76472859994709273613074487),(30,13209264929842041118727),(31,1080990365681393769),(33,9335065929423644672132),(35,999917878961578119),(36,67798660490777699302040510613112242205),(37,38387564200849228427616297),(38,896320791733747847),(39,132504305901620),(45,19948751844240868136501252),(55,56825896815999337094086789),(56,8707854109071897763973),(57,1148557009374953524),(66,113260906021007),(67,131402243891334),(69,1148557008301646014),(72,1139480532833984567),(73,1135044008248049718),(74,4422080338314117699579800034803847),(79,207993875794555024665588318212),(80,3468280650071825096723),(82,4169401060402500108305),(84,131956496613585),(85,1966243),(86,138555177050236),(87,21103644608692004916113431088352010269),(88,77078356133924276428005558),(89,1153054009718055057),(90,968361341596360756),(95,1823994134915096582),(101,153937332477957),(102,86321663205428),(103,86321663090740),(105,9445881515601102069975),(106,77078356174462170498187452),(108,262463238002884740210099412996),(111,15089999660526313381934),(117,1396163716931960851),(119,626472622134718654160500687036),(120,212945636025492529259076435972),(121,391848905870336048),(124,1116978477548609557),(128,842263300809064500),(131,1261054627659563013),(134,72845344585069535083765900),(138,1080986520948162764),(139,5172608729671458909241187981582493),(140,118760544469125),(141,9334921798841399500947),(142,75565944255605904046809140),(143,1148557008301678808),(144,116010960257179),(145,77380587498725151291490356),(149,103915459944500),(152,1540300897656692758),(153,11275313192),(154,500914421643819640010615308132436888911916),(157,4462669912998103529001676059066508),(159,15503483006),(160,77682671357154920827420712),(161,15827729787694709129230),(162,4685981958109330276383),(165,1148557008704381135),(167,1148541614736023735),(169,3837138962656239206417),(177,846774597487591476),(180,76472860107361394691244225),(182,12282306612),(184,1787965339640979460),(185,170982581846078),(186,61151627840759837748313717404443615249),(187,2072739),(188,140754199167029),(189,77379554463065167451660447),(190,16107044928),(192,122113314269300151913193513),(194,1315079681447600132),(196,11342749748),(198,11611185204),(199,11074052148),(200,774711505958502453),(204,10920940922624901677063),(205,15091224735283811901481),(206,16711688304),(207,1744497695669990578228173090111492),(208,1000293939306801620495058313269),(209,136904298922037),(212,1139534965237276850),(215,1062973770631782452),(216,343046002641766649375584118445067043405855),(217,117659959279639),(218,819750800968704134),(219,1035923583082487942),(222,999917878961758355),(223,1139547611097432232),(228,38387564200818438813548552),(231,1017926779175133331),(232,227054990057510),(233,76473745582605979102732445),(234,72543851193614399494488199),(235,4422100148680436111855486193811601),(238,311992928758686608703401328670),(240,8437796866045138933708528617529399),(241,572010485164728375),(242,1072087508490764745174706987016),(243,37783101313553313430839325),(245,3579091739246523285552),(246,102266259734690),(248,11807303351597028188180),(250,61147003104704681136571173945312116802),(252,4169401060404111065105),(254,1153061707037786271),(255,77380661434357071029649494),(256,12953395252),(257,16174915748),(258,1148555357825917087),(259,16912924726),(260,119860593467525),(261,37783101313559910500605981),(262,62568294459169925386870920),(265,314473343895708103675260362781),(266,113945944449108413187104799),(268,1148557009039663292),(270,9961593115210722435078),(273,7563885733583007129735),(274,999917878962061447),(276,1013430876867125393),(277,1441187618913329169),(280,50779570405773086974263336),(282,1441221704109383721),(283,1010196854899879905402200621122),(284,106115556941876),(286,138549740085288),(291,136902151045160),(293,292768063391186961),(294,9408979025202968649887),(295,1139543211976958114),(298,12282388532),(299,869296994543485073),(300,756683909819277361),(301,1085469776657268881),(302,7674566198024459092103),(303,122414069709930296015732740),(305,8892407117650882560162),(306,7084401006900166230069),(307,9372085466676469596215),(308,12013690932),(309,864776898751397949),(310,138555176222816),(312,9445881521099196981407),(313,132506319167540),(314,1139542661952815261),(316,38387564200831634563891248),(317,12684927028),(318,131951194325124),(319,72543851180072261376835636),(321,479164097896708586432611576497596484886557),(322,2398355982998929981462),(327,257509664014224383754369138696),(328,16644022392),(331,12953510009),(332,139100906020916),(333,16711606324),(336,139100905775156),(337,572010484359159839),(338,572017632325591071),(340,9224241334397867106356),(342,136352328122421),(345,2031741),(346,9408807852129016660127),(347,4685936901222000156713),(348,71946615370704290957548941193982820356),(349,136350716829736),(350,16913465468),(351,51682885140499),(354,106114147065896),(355,9408979015306290102356),(358,68010231742054406217244806),(362,1720444883556900943),(363,67103352950414751847989380),(364,139100905906228),(365,1139514621251829812),(366,1139514621251829917),(367,136901479268416),(368,12953387048),(369,5192923314532387319774023940972596),(370,1148557007965921401),(372,1148557007965921332),(373,77380587498732847335899188),(374,9445872513899069415476),(376,1139543211976663092),(379,14610298723676822274079),(387,38387564200849226951163935),(388,1148557008100139170),(389,1121515615501860904),(391,16644374568),(392,77380661420846272885686447),(393,80273342496881),(394,631425893781113019429814714398),(396,869299742987010207),(397,1581239),(399,860288145685758111),(400,1148522920622260386),(401,1148557007093506210),(406,423386197285658653),(407,131956026753228),(409,423386197420056605),(410,1139543209828581428),(413,391848905870377015),(414,123709488251087),(415,1261055728110870545),(417,1008928926910218396),(419,16912425044),(420,136903627645089),(422,1491011),(423,111225344864159681416273961),(425,136903760986196),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(431,1148557009375387855),(433,1080987620459790493),(436,16912810024),(437,1468220762757849094),(438,1013430327178879126),(440,77075441242078467832651828),(441,1004372542402297918),(445,117659019157544),(446,1139508573870653492),(447,65289927277968364173180968),(449,1153061707037728927),(450,77380661434348270708318260),(453,572010485164548127),(454,139103388934196),(456,5132046388157585925557391514157108),(457,1153061708313092311),(459,1139543209829220404),(461,138555109081173),(462,138553499295900),(463,16643711061),(465,112713230590088),(466,119860593524899),(467,507587455961990950708201242668),(469,15167692852),(472,1441221704109490231),(474,12953002024),(475,138555175993397),(476,1144045712428351662),(478,1860034479222349855),(479,76171181955672715442585733),(480,549710363957796167558068674705),(482,270245117116448776),(483,13577312602189103489072),(484,9335065932723589333078),(485,1080950232232017972),(486,9445872506202152771745),(487,671110017394835484),(488,111225861386506744732450857),(490,132506654711860),(491,1445691218205130783),(492,77076954032733892203765910),(493,8053899348),(498,1585320401457242129),(500,15503491205),(502,139104932995287),(503,277330608654923736974124138512),(505,71633024271780577488011302),(508,68010120926460533521105029),(510,136903560536150),(513,139102583701558),(514,72845455256526777952116878),(518,1085498367919128721),(519,1153060609002602684),(522,139102583504926),(523,1148538315932745878),(524,34156213156237184156172336),(526,1139537163924209766),(527,1148557007093506231),(529,980554900497293909560847351874),(530,1144046262251348174),(531,3468379737512246435871),(532,2990397),(543,436899746758705172),(544,136903559659584),(546,633902378470248628319086174365),(547,4685968444013859799102),(548,9408965508355497320607),(549,846835615589746799793427546143),(550,1148557009911914653),(551,139104395993264),(552,846774598091571252),(555,77380107905923624480751832),(562,1139532215585316948),(563,140204444623063),(564,479138177808791629520348145696749822427164),(566,38387564173825980926386238),(569,3925312289969836740056860765980560416540270610),(570,9408979015305954599074),(573,544992736026787920),(574,1153045214095073440),(577,10920981455571303841809),(583,1585320400517718047),(585,136901479956520),(586,15100870696),(588,1824004582758588422),(589,2555846082063747991168796903096350),(590,1445715960505622566),(591,1148557009375166637),(592,4575283464424686731308),(593,819742003734659205),(597,66527432966152),(598,77078356093389130666623135),(607,77380661380295180246335647),(621,314470926191647330608160972862),(622,479136350120297424656264737148861141057567),(623,9445872500154570481824),(625,14905446628856040898589),(630,572017630178164784),(634,1540300898059345987),(638,13208904641869636984870),(641,9445881522747994726607),(642,633902377990552206066352316566),(644,15503908903),(647,1080949679992774677),(654,1139534415615606868),(655,314470925933212750347061501988),(656,1720444884026400827),(657,8302034753247350333585),(658,14362288214),(662,1639378441399271468),(664,16175128781),(670,139101174472756),(671,572010482681298975),(672,1143994579432841342),(675,139101979517073),(676,4685936918815998222391),(678,572008834085142588),(680,999917878961954963),(681,153935184994309),(682,981902929958592674),(684,4685981961957621088297),(693,1144046262788219086),(695,1080995317645164718),(696,16107118704),(697,123709488226454),(702,122113314174702019078856733),(704,1013428127551381666),(708,15033172021),(712,391848905736118303),(719,1130507972356915350),(739,1540284404982276118),(742,37783101313557161721692201),(743,9445872497402972487837),(760,11275280424),(773,1842020080779714564),(779,1139543209829433506),(783,1153061707239350462),(787,1134975282328608797),(788,76473450434700799750308045),(789,1769950938648330244),(790,5679337159514763458467752835358751),(791,1787965337157812228),(792,1585329197751574557),(793,15503646772),(794,1823994134176776196),(795,1441220604597764125),(798,3514711),(799,3837386685926659776550),(800,712789),(801,11843318661460032880688),(802,1824005133320118278),(803,16107044951),(806,3481873),(807,3547409),(808,14093884489946423025695),(809,4685981958111478136912),(812,3449113),(814,3514649),(815,3547417),(817,3350811),(818,7933045821429597528223),(819,29319587378408007435190284),(820,3547421),(821,3468267139272943026198),(823,3252517),(825,1860056471602651158),(826,1265581320789745686),(827,767600205018302563057305698326),(828,2892073),(831,3547433),(832,16913186940),(833,544997681681367081),(835,14499618272979467206722),(836,16912449589),(838,16711688244),(839,18610368442077862137924355328336510980),(841,1000352269977598010409148071965),(843,77380661434356521609183406),(844,16107044917),(845,139102583586856),(846,153937466695687),(848,3547447),(851,1540300898059345975),(853,69825498374175),(859,3547457),(862,153934379589637),(863,16913186869),(866,80273342496852),(867,14610298737421724516418),(869,1134987379439861884),(870,1143994578694602878),(871,72539681652918763341316112),(873,1860180168674123855),(874,2793793),(875,1139530566855147724),(876,111225344855152483302383633),(879,3383607),(881,12214837302),(882,16711491636),(883,279253416017051668),(884,1080969473349263401),(889,3514721),(893,3449191),(894,1441187617906696221),(897,3285357),(898,572010485298987070),(901,1261038134985220113),(904,34156213174255431560069158),(905,3481969),(906,122113314174702019078914092),(910,15033409632),(911,16175087821),(915,4685909894467978453023),(916,1117012568181407864),(917,16711491669),(918,1585320401255981085),(919,4685981960310971154480),(920,12885426229),(926,15973802199),(927,138555175993429),(929,14093884491596093415511),(932,9408965499558397722799),(936,53171412006152339592386521244270780445),(941,67103352950434546412757125),(942,4685981958109330333737),(943,479170744036687511012086748975743252226077),(945,9445881522747390787746),(946,1261055728110968861),(948,1720444884026400823),(950,1842008535035191302),(951,7637744768021773295752),(952,4686017987456105152567),(953,1860056472676524126),(958,1441214007528095761),(959,1441221704109449264),(961,477898356109135971996419629198),(965,16644964464),(969,136351656353846),(974,1720497661725778023),(976,9445877012551230136485),(977,59487456041162079727955041471888687207),(978,1067471872701530248),(979,262463238002875734110222065670),(980,136904231796832),(981,77078356138405333248000157),(983,1080982120351064196),(984,544992733879058492),(985,1139540462795194525),(987,1585329197751640141),(989,140204713058492),(990,51682885410835),(992,435607954930828453739312737378324975894534),(993,14905541226988472623148),(995,17046683769),(996,572010484829003831),(997,9445872500154771898583),(998,2941237),(999,15436030054),(1000,38387859393794250868449321),(1002,16644751480),(1012,1153061709319610556),(1017,139104865665144),(1018,16913465464),(1019,16643981365),(1020,34156139369260885760835601),(1021,85770296369245),(1022,14093884491595690663998),(1023,15033376864),(1024,16980148387),(1027,436900847076171831),(1028,15503909030),(1029,67103426737417438857805974),(1033,194069977014277),(1038,876598),(1039,463922444504473607),(1051,9371765736939972976680),(1057,436895897662758920),(1058,16912310325),(1059,139103657705574),(1061,1153061709319749822),(1062,1585320401323089951),(1063,1157562001754292308),(1065,105565331456053),(1066,1148557009375060127),(1067,92363339259957),(1070,1139547609486508086),(1071,123314603042287727034376258),(1072,15839420612),(1073,1040455773233741959),(1086,139104932864215),(1092,9408979025201693687970),(1098,11806488226453558583313),(1106,16980394189),(1108,1148557007965921437),(1110,11363487112520941248532),(1117,1400655222267109407),(1119,69824827285535),(1121,1720444882952577055),(1126,3383639),(1127,1720444882952609847),(1129,34088551628820),(1130,1157562001888510005),(1132,4058752127205888016406),(1133,153937466810388),(1134,1720444884228038718),(1136,1153060609606951132),(1139,1396163717401862175),(1140,1148557009912430812),(1141,3383679),(1144,1144045712428294318),(1145,130300450308180),(1146,1013431426018992285),(1147,77078356174462170967818414),(1148,77380587593326032367927453),(1149,139104396042404),(1150,1157562001888608320),(1152,1148557009912299708),(1154,1148557009174143191),(1155,572017632325910620),(1156,138548264091780),(1157,140204713124056),(1158,111225640025578959729721392),(1160,3416405),(1161,139104396001476),(1162,8302034751047588905117),(1164,986407080079646870),(1165,34155991619637123955720200),(1167,1153061709319864508),(1168,999917878961758343),(1169,1148536666664984711),(1170,1720444882952658999),(1171,1148541614467235975),(1173,1148557008301686972),(1174,2629943),(1175,571992890495336486),(1176,61151627840759840220177423281523654704),(1178,34156213174255431560249392),(1180,262470492037476332793191841836),(1181,968383332164452484),(1184,175934678769712),(1186,3416373),(1188,972895731106177159),(1189,17046683701),(1190,139104395755684),(1193,544992733879042096),(1194,3383655),(1195,1139543212849635536),(1198,111225344864159680141066285),(1199,1819512527466643500),(1201,1860047126223708230),(1202,1445725306958438462),(1205,6715317457704702353462),(1206,1148557008100139191),(1207,1153061709319880894),(1212,12214255669),(1214,14362001461),(1215,1441221704109391903),(1220,124825649627337669183201321),(1224,1585320401255964703),(1228,1139531116677685405),(1230,139103389196452),(1231,1139534964633067667),(1232,17181909217),(1236,292766964349321236),(1238,292764214899236872),(1240,4685765758937125347336),(1242,819740899793092629),(1244,77380587570810234798047388),(1248,1013430327178879174),(1249,10367579136662780379184),(1251,4169401061502011736081),(1253,617027237501517846),(1256,9408965501208202059959),(1257,153934379532305),(1259,32040297760945562395926534),(1261,34156139369260889183748144),(1262,1157562001888608368),(1263,75566055071195379098968221),(1266,1860056469454905382),(1267,71333560125763489279221905),(1269,17114800353),(1270,851250152923914278),(1271,1139548159443697837),(1273,139103388934308),(1274,11437445230550092947487),(1275,5172633491494854327299237135769750),(1276,279253416017051656),(1277,309519165997544756919495245870),(1280,1396185707164516383),(1283,3837138962656239206408),(1284,1771072099553976156168),(1287,1148548761561579679),(1288,153935319212039),(1292,2629913),(1294,292768063860949012),(1295,1396151622304055327),(1297,2064505),(1298,1153060609606951100),(1301,9408852906269715513494),(1304,4685968442362645954608),(1308,1080943079768596521),(1309,8781650092015765151889),(1310,10470203527),(1315,77380661380303427791585442),(1316,138004548583588),(1318,1441214007528095785),(1319,1657386792460812336),(1321,572010485097603134),(1322,170428463505427),(1324,14647975849154721423391),(1327,307041168527758110209454997532),(1328,1148557007630377119),(1329,1116968032187777040),(1330,9150589481488032718968),(1333,999917878962176023),(1334,1144034165945630846),(1335,7674638256169058181253),(1337,1585336894333091927),(1339,170428463505439),(1341,7969961827575153287318),(1342,9150553421901131186296),(1344,1139543211977179324),(1346,9445881522747390484639),(1347,1148557009375445182),(1349,13209454081026391023695),(1351,9298163434072474353694),(1352,20605184100368234123130393486312914948),(1357,626473225859519980254772060317),(1359,108312969494662),(1362,7932955736241568268447),(1364,1441187618108071967),(1367,1148557009375428796),(1369,76471568700152851159310493),(1370,14905446628855839596585),(1371,1148522919883980959),(1374,1148548762098712766),(1376,292768063391170577),(1378,9335169515514481582200),(1379,76473265944715673285705885),(1382,999917878961037335),(1384,1117025213370474616),(1385,1153060609002537147),(1386,14905446628856175190060),(1389,122408425186410819356295234),(1390,119688342092277903713206338),(1391,1004420922860011550),(1393,2292169806060729590867541304352776),(1399,972895731106570399),(1401,972895730971844743),(1402,972891332254245000),(1406,31132238211059700178690070),(1408,77380661420845722727334094),(1409,77380661434356521609445582),(1410,2398324453952576544790),(1411,4685981958109330391088),(1414,4685981958111478136924),(1417,9445881521099398045855),(1419,4685968444011913281567),(1420,140204444623064),(1424,170428664832031),(1426,1396172513696210991),(1433,13154680941),(1434,132504910069924),(1436,1153060609606516909),(1438,9408979015304142626978),(1443,34156213156237184021954608),(1446,995348850271772694),(1448,1585320400987488287),(1451,123709487833223),(1454,1008927827197288604),(1456,563003285842878486),(1460,77380587521269540660175005),(1463,436895897662758934),(1466,1441187618577842207),(1467,1531277205324726301),(1469,139104396099809),(1473,549700692145365843807275499662),(1475,140203236540623),(1478,77380661434355418943291554),(1482,139104932864216),(1485,16980582625),(1488,139104932790465),(1492,423386198426435604),(1493,1148557009912316094),(1494,314466089565865017625304031261),(1497,136905372737751),(1499,14093884491596093202487),(1500,999917878962176135),(1501,17181909207),(1504,8191322758108935348359),(1505,139104396001444),(1507,1585329197751697425),(1510,1153060607593439420),(1511,972895730904850567),(1517,123314344747336099095494722),(1521,1396185707835744278),(1522,1396185709312221239),(1524,1135039063399170237),(1525,131957436235919),(1528,6752310067929776644246),(1530,1396172513025007638),(1532,66527432982548),(1533,188022327394323),(1535,153934379515921),(1539,30239120080916),(1541,1153060609002537124),(1542,9408965504507206557855),(1543,9335174030108285124672),(1548,193520556818509),(1549,1080990362929848399),(1554,10469416981),(1559,292766964819157014),(1560,15680241429891399876656),(1561,981897982156013608),(1562,626473226450000462390274523292),(1563,633902378359572659780545953951),(1565,47832447107092),(1566,1396172513494884393),(1567,1153061709319471277),(1572,1540287703248461831),(1573,59243416400319521383055493),(1583,15839158436),(1584,9371648620262064889941),(1588,1720444884227702831),(1589,1139540463332327612),(1592,1144000075715485717),(1595,1544804498760589406),(1600,1085494518957334694),(1602,436899747228737567),(1606,111225344864159682556985361),(1608,1153060609606656157),(1612,138553900974165),(1613,138550679609398),(1615,4169428084752130891798),(1617,138553498271829),(1626,47832917008404),(1628,1139543211977179300),(1630,75262347457872778935148598),(1637,1148557006153965730),(1638,1153061709319626942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9413b87cd0a01 0x10c40bf82c10326 0x168427785df052a 0x14e41ae859b0b46) (w 0x32407e837f114a 0x20dc182829b0f02 0x15142f184db05e6 0x1fb421d8b950fc6)) (q (w 0x1fbc17087d90be2 0x1f7c099802f0fc2 0x6fc11e40c98462 0x3243f581338fbe) (w 0xb143ec40c9861e 0x12bc29c8c328463 0x222434d88e9096a 0x1e7c2f887ed06d2))) (q (q (w 0x326064823d8fe2 0x4f2162c035061d 0xaea034c069019e 0x1f7c06487e5006a) (w 0x4f61f38ada8193 0x16742df871f1015 0x50421742e18b36 0x6c412c8b068283)) (q (w 0x16842d781408363 0x16ec064847f0fbe 0x17c43f6841b0616 0x3d40d8878084b3) (w 0xeac14d8313106e 0x5042e485b10c42 0x32423f842f1772 0x1f642f182c50fca)))) (q (q (q (w 0x16ec09987eb048e 0x17c43f6841b0616 0x12443f140f584b2 0x11c1ae878103aa) (w 0x11e23f82251242 0x4661b0875b0231 0x13ac2aa80230f49 0xd5c1b084e70232)) (q (w 0x3d42098411008e 0x1fb4099830b04b2 0x32423f879f0be2 0x1f7c1bd823d0836) (w 0x3d60c781628193 0x3de20980f70869 0x2ddc0a0835b10c1 0x784223891108fe))) (q (q (w 0x16ec3f585d10a8a 0xd418583ed0fca 0x1f5c41b85ab0fda 0x1d842f184530fce) (w 0x1a6c3ef80290b92 0x124c26280c9073a 0x8208cc7df0576 0x1244023878102b2)) (q (w 0x114c0fc84470e82 0x46423b846f0bc6 0x1f7c014830b0192 0x1a6c1f687eb0a8a) (w 0x1fb401a87e506d2 0x3f41bf40218be2 0x8418288370f02 0xa434d84770616))))) (q (q (q (q (w 0x4642f887ed06d2 0x862f180c90fbe 0x17f4014830b0b75 0x1fc42f887ed06d2) (w 0x1f7c11887df0042 0x8424a87e28043 0x11e2e082a88043 0x34c5818b5d1111)) (q (w 0x115a064c0350bfa 0x10dc2528601023e 0x5623580148233 0x14ec0c68a490bb5) (w 0x47e29e88010632 0x2c42388563065d 0x93a08cc119120a 0x137c53641338fa6))) (q (q (w 0x50621b87cb08fa 0xe94007800905ad 0x12941af86290026 0x10dc3e584070266) (w 0xd2445b41338c32 0x4640a088750b56 0xa0421b87cb0266 0xa443a41198c32)) (q (w 0x50608c8133910a 0x14920d8c9eb0fe5 0x1a8433b41d58052 0x16dc46c87250a86) (w 0x804010803f032e 0x147425485ad066a 0xdc27880e90c32 0x5040d8852503aa)))) (q (q (q (w 0x5040d882e50232 0x134c21640378232 0xfe2ed85e10b3a 0x186421b87cb02d1) (w 0x1600284a28233 0x10c0a0c4130679 0xfc42b9817b000a 0x186414085390232)) (q (w 0xd1401f4005886e 0x10dc30c836f08fa 0xf3426f403f800a 0x1401f811908e2) (w 0x1492002c619086e 0x1401b803f8122 0x1fcc30c89a0806f 0xf6a002c005006e))) (q (q (w 0x80401040378b66 0x15a42b186968087 0x60208ccb8d0642 0x2fc20b4c5530c6a) (w 0x148a0bdc0ff035a 0x5b40104181886e 0x6b62d783da82db 0x6c63fd86270ef1)) (q (w 0x20520eac96b1029 0xd1c43841e18b56 0x241048b348403 0x1d2c014874c8413) (w 0x8c617f851e844b 0x11fc2b0808307bd 0x1b5c20a83810712 0xd741c585bb0e0a)))))) (q (q (q (q (q (w 0x103c22985bf03da 0x183c0df8a2515a6 0x5fc0c6823110fe 0x16d401a841d0f72) (w 0x176a041c1b905fe 0x14bc30784e90b36 0x215a11ec9ed0463 0xfdc1c842478372)) (q (w 0x14bc11881bf0792 0x93e0dc82470f72 0xd443c875d10fd 0x255c569826284b3) (w 0x93c1fb83910f42 0x14bc0df83c9048e 0x20bc30787b90bc6 0x6fe01a81b9000a))) (q (q (w 0x183c0df81ff1109 0x843958864837f 0xa6a0dfc1bf03ff 0x6fc40b824792fa) (w 0x31402b83c4837f 0x5e63078178849f 0x1ee411e80731109 0x5e414d8817032e)) (q (w 0x20a11ec03510f2 0x1ee4039888513da 0x205c0cb81bf10ee 0xd443c81790536) (w 0x6240104083847a 0x20e04181fe82f3 0x6261cc83a108f1 0x2ffa041c0830881)))) (q (q (q (w 0x13ba0dfc3eb1386 0x35429c835d04f6 0x33345d581fd065e 0xb6c61f41ff8bfa) (w 0x17f40ff832b156e 0x1e3c0d98b0483ff 0x964442897d03fe 0x9041238817032e)) (q (w 0x1ee401083fd105e 0x20c43f803510f2 0xcbc64882648107 0x7f40ef81e901aa) (w 0xd447b8ccd1756 0x20a06ac5fd0b7a 0x2202041c97d0dca 0x77e04181b38a4a))) (q (q (w 0x8620f4c5ab1119 0x7fe29e82e90776 0x866433848b0f19 0x8211ec6e50041) (w 0x33c0b14247854e 0x3b40a1869e84b3 0x12820a1c48b11ce 0x16ac3a54263875a)) (q (w 0x33409b42658eaa 0x150c4ae40cd8226 0x11fc24285fb1272 0xf9c37987130996) (w 0x11ec391872107c6 0x12d419741378b6e 0x186c4d042a7895e 0x9f45e189088553))))) (q (q (q (q (w 0x200415dca9f06b2 0xd6448942c58d96 0xaee36582bb04fa 0xb12054c4070151) (w 0x9bc08d42c58022 0x9be21c89c08237 0x88a16bc1770c2d 0x23d4166422382b2)) (q (w 0xb96307840e859b 0x45a185c6010709 0x5dc17041178966 0xb86055844482ef) (w 0x82187c5d70721 0xa7c010425384a6 0x9261248020853f 0x82032c0650041))) (q (q (w 0x694010405f80be 0x69e0d38020834b 0x820d5c1ab0041 0x62c0104187830e) (w 0x18e03180208317 0x6d2010c1d90041 0x6e40db41b58372 0x6460dc8190836f)) (q (w 0x9820ecc1b90555 0x6e415642618372 0x6e60dc88528557 0xaea156c17909d5) (w 0x141a15dc6c50b5e 0x9f42ab813f06aa 0x1ba09fc6cd06b2 0x51c55b81490256)))) (q (q (q (w 0xe04217406f819e 0xd745328147886a 0x13bc1b08a7d09de 0x228c01a88928293) (w 0x674607883c8627 0x24b45ba432b82fa 0xcd617e8241187a 0xd1643284a70f19)) (q (w 0x25a1a4c079036d 0xaea020c09b0082 0x15ac1e98863004a 0x25e1ba873d09c2) (w 0xd2c13a82270b9d 0x26e173896f199a 0x82173c68d1061 0x6ac286434b8466))) (q (q (w 0x5cc144435586f2 0x2bf20b9c30d01c2 0x18842dd43598482 0x8ec56a828686b7) (w 0x15c0c1828e8477 0x9043e18278851f 0x1974357816884f3 0x9e44568695128a)) (q (w 0x904289828f0c6a 0xb6c1d9831082d3 0x16f429a87e90bb2 0x1c00682c484f3) (w 0xb162ab8354851f 0xaea188c1a71901 0x26004800f0026 0x2052007c47108d6))))))) (q (q (q (q (q (q (w 0x4e41680050636 0x302a1aac00f0ec5 0x17241478179061e 0xb60168190851f) (w 0xd221b4c17909dd 0x94c107434980fa 0x13a2035c18700d6 0x27da0c3c53b030e)) (q (w 0x1412107c4b90652 0x94e25c832901fa 0xcba1bac5a502c5 0x10404c806d00f6) (w 0x1ee0b688148083 0xaea04cc1fd0011 0x1e0088007001a 0x364478a610f21))) (q (q (w 0x123a008c0131445 0x914646437987c6 0x1ae29d806a86f7 0x221bfc3611895) (w 0x1ac4cc8371040a 0xe062de82a10a8e 0x17dc580820d156d 0xaea106c1590156)) (q (w 0xab41d5814701f6 0x2d4106859b0b3a 0x2c2106c0650972 0x64c1a540b182da) (w 0x16b403980b0855b 0x16f417640b1800e 0x5d41c0874a85db 0x1c8c37987b50b7a)))) (q (q (q (w 0xd2e2db87210e26 0x1b645e385cb0ef9 0x21cc312820d0e96 0x1c4c590878d0696) (w 0x1c8435b86a10de6 0x16d42db87250e46 0x21a443785110b5a 0x16ac416881510ce)) (q (w 0x10d2106c5ad02da 0xddc07d8a3d06ea 0x12ac00c81288697 0x1a4c3e080bf01b6) (w 0x132c2218b25007a 0x18c4545875108b2 0x197c33489550de6 0x1c6c39186b70d42))) (q (q (w 0x210443585b70e4a 0x5b440a886f0a22 0x8343b588690b5a 0x662d5882d10ce) (w 0x6600c80b11445 0x6401ec0731445 0x662d585ad0f6a 0xb042938c5f02c5)) (q (w 0x8411983390afe 0x3ac5fd819309ee 0x42405b800100a2 0x1a8435b88db0036) (w 0x1c8438987250cbe 0x233462480e902f2 0x1ec28885b70e36 0x16b4092886f1082))))) (q (q (q (q (w 0x21a400c8865105a 0xbec14440b18b56 0x1ec0748c490f82 0x1adc350865f119a) (w 0x1dac2db87250e36 0x16b443785110162 0x21a4420886b105a 0x662d5801910ca)) (q (w 0x643da85ad0079 0x1fa400440198b56 0x2ac301832301a6 0x661da8018807b) (w 0x1e3410c8c190895 0xfa203dc86710d6 0x10444cf813f0316 0x22940c3800903da))) (q (q (w 0x20240d381ab09c2 0x12bc13a84788157 0x2cf418484750fd2 0x2c63018503000e) (w 0x178c2708b870155 0x9e41c980088157 0x4fa05fc35f0bfe 0xc445c381ed039e)) (q (w 0xf540bc853107d2 0x34e16285e309c2 0x1294300814b06a9 0x16b4319801881d7) (w 0xf8c24384cc8253 0x4fe39686310ea2 0x64055c0070155 0x15ec2db418b9446)))) (q (q (q (w 0x1bac38d8b7516a2 0xba20d5c3bd0d5a 0x3b40d5882d169a 0x16b40b688150916) (w 0x4740f640ed8b56 0x12cc0fe8c0d0ba6 0x13a41c6832f156e 0x13840bc88a5170e)) (q (w 0x642d685bd000e 0x62c43280ed0f1a 0x288c2d5886f10ce 0x1c075834681db) (w 0x4762d580ed0032 0x12b416085910f19 0x1c0a58015058e 0x2054076886f0032))) (q (q (w 0x16ac08e88650252 0x16ac07680111446 0x1c00c85ad01a6 0x167c1a480848023) (w 0x3f410783d902aa 0x8b40db40198652 0x13602685fb052a 0x2160b5825707f1)) (q (w 0x2292069c5470011 0x10a416940ed89c2 0x14b208ec1fb0a5a 0xeb408e41298e06) (w 0x17ec2a1890d0afe 0x293419b82f3055e 0x18b208ec2410a2e 0x52e3db83791322)))))) (q (q (q (q (q (w 0x5ae13e893b1781 0xbcc1578301026d 0x16dc39286b7066e 0x5ae003816a826f) (w 0xbb2095c12b08a1 0x14ec4f3418b8c02 0xdfa0d5c2a1031a 0x4720e7c18f00c2)) (q (w 0x16f40928547054e 0x4dc0938bf8823b 0x1c9435b833701b2 0x5fc1a540d98b6e) (w 0x84410d81b7038e 0x1e3456f81dd056a 0x1dac35e86fd01b2 0x18cc3a58869023a))) (q (q (w 0xcdc0ba82c1055e 0x1c4c2d682550d06 0x1adc32f867f0de6 0x16dc39287230e42) (w 0x145c420886b0bc6 0x21bc1208867102a 0x16ac43985bd0022 0x1ebc1e780f481b3)) (q (w 0x36208ec25501fe 0x59404d40d98b52 0x26e3018007184a 0x205406c82971059) (w 0x9044a040d98b56 0xaaa093c0130116 0x4de00883310b6a 0x1d2c51582cd0a45)))) (q (q (q (w 0x16421b89270ae6 0x129414a81930396 0xcdc16082f3023a 0x1dac09b8255149a) (w 0x21cc33f82410c6e 0x16dc39286b7024e 0x21bc40a80d90a2e 0x1d2a08ec5ab0022)) (q (w 0x1ebc04389d3010a 0x17e42e280d701fe 0x53c18b82530a0a 0x474416860d13a2) (w 0x1c2db87250cbe 0x16ac40a886f0a2e 0x21606c84a50022 0x1282043c63310d1))) (q (q (w 0xd3c0fd80d987ce 0xbec2fd85430afe 0xcdc56f82f305ea 0x1c8435b871316ea) (w 0x16f44a985b70e4a 0x21428b85e310e6 0x16ac437824110ce 0x26a07fc5a90022)) (q (w 0xf204dca7705e6 0x26c29e803d8162 0x1a8432f870b0e96 0x3842db8bf90e4a) (w 0x21bc28b8a610f1a 0x3fc4168011010a 0x247a04dca230b56 0x21a416d819707e6))))) (q (q (q (q (w 0x3ac1208543045e 0x180400989050116 0x21bc28b800710e6 0x26c00880850b56) (w 0x2dd2042c5a90b5a 0x4a42bf409b8482 0x297c169821f0d46 0x81406940b1855e)) (q (w 0x45c05881ef06e2 0x1c278807b02b2 0xcdc179871b119a 0x1dac0ba874b0d6e) (w 0x219443588410506 0x24c41f387250cbe 0x16f42d689530582 0x1c4c39186f310e6))) (q (q (w 0x145c04285b70e42 0x219c43780110482 0x16b4043807b8b56 0x45417440878b56) (w 0x20b44b6841f03fe 0x16ac43985ad010e 0xf8c1f389d6810f 0x44988bfb00f6)) (q (w 0x414508801b0582 0x21ac1208953027e 0x1c9432f86b71082 0x1c8438987230de6) (w 0x171c43985bd0b5a 0x2334043881501d2 0x21bc28b85b70e36 0x21443288670022)))) (q (q (q (w 0x187c23c401b8b56 0x1e3418e82e30686 0x7fc1748453109a 0x1d2c00d882d0c06) (w 0x21cc0438815067e 0x16b44338865000e 0x1c8c37987250cbe 0x21bc28b80850b6e)) (q (w 0x6e2d480110b56 0xbcc4958ccd0029 0x1adc52683370582 0x180428b85b70e4a) (w 0x6c43980130482 0x16a400885ab10de 0x2fc2af82da8023 0x8ec38a401b8f76))) (q (q (w 0x1c2d6807280f7 0x21d2042ca230022 0x31ac5e1408798c2 0x4bc08680088163) (w 0x1f41e0814d096e 0x3f416e82ef064a 0x2fe003899902b2 0x1fc20284b71705)) (q (w 0x1c0ac80fd07f6 0x16f464882a681a7 0x11b2075c8890bfa 0x1bfc54540ff891a) (w 0x1c075410d8dee 0x155457a832e81d7 0x3846174115800e 0x4762d88688822f)))))))) (q (q (q (q (q (q (q (w 0xaea093c4b10011 0x88c03881390226 0x564394853500da 0x139a036c40b1332) (w 0x23842cd8bc3005a 0x3ac43a402d8a5e 0x151c0eb800880e3 0x1c5a075c0071332)) (q (w 0x1d2c02c837b03ca 0x20543c680fd01d6 0x1c43ae8545060e 0x21bc28982410876) (w 0x44e21d80ea80e3 0x1aa016c60f0059 0x12e400c406b85de 0x1d1c37481be8033))) (q (q (w 0xd4c5d041299072 0x4be39885b30836 0x197c09bc6f30295 0x20fa09cc73b0e72) (w 0x149c49a413f848e 0xe541b2802309de 0x258a011c361004a 0x160c137870f06ca)) (q (w 0x10e401183e10152 0x2a608d82ba804b 0x1b208dc0e111a5 0x1b605f80d3158a) (w 0x10dc2b9836d0011 0x34e00381ec817f 0xc820a5c0070631 0x1c16d414d800e)))) (q (q (q (w 0x5960038a46829f 0xd5a0bac00704ad 0x1c2aa41bf800e 0x7760038b8c83af) (w 0x30da0f6c007158d 0x1c18f41ff800e 0x8360038370840b 0x23e2107c0070615)) (q (w 0x1c54d4211800e 0x87e00387aa8437 0x1ca111c0071995 0x1c0914073800e) (w 0x8be00385808247 0x1e0a11dc007156d 0x1c12d4253800e 0x96e003839684af))) (q (q (w 0x24ea137c007061d 0x1c0644279800e 0x46600381188193 0x1ba13ec007097d) (w 0x1c00d406f800e 0x6e16484a0800f 0x8ea141c52f0f65 0x234a14bc2e10a76)) (q (w 0x16cc43442ab85fe 0xb2c1d842c5806a 0xb361238730858f 0x1dac075c0d701d5) (w 0x1a843a582c717c6 0x13b439d82450d6e 0x10ec17f854511ba 0x151c08a42c78fee))))) (q (q (q (q (w 0xb1e2d982c685a7 0x15142d982a50f19 0xb3401b894b058e 0x10ec1ad85890fee) (w 0xde3fb82cd0662 0x1fdc01b829f12f1 0x1a643fb843b0346 0x68e123882c806f)) (q (w 0x47621d890b0239 0x6e201bc7f7006e 0xa0421d85bb0c26 0x16c401b87f70d12) (w 0x4bc049883c854b 0x24e3fb82a50b62 0x1e8a097c3310371 0x15144aa88eb0f3a))) (q (q (w 0xd3c06c857e854b 0x1ab4348870f03e2 0xbcc17c8303054a 0x1514289824109da) (w 0x36612083070f1a 0x1c413a836f14f5 0x1e3406c80fd184a 0xc1c2e4843b0b66)) (q (w 0x16ec31082c50482 0xcc409784c50876 0x24c3fb80370d32 0x18442c440379296) (w 0x1fdc1db843b0b76 0x104c0df4037806e 0x1fdc08e803680e3 0xe5420086e8806f)))) (q (q (q (w 0x72433f8051038e 0x13bc27d817f0dfe 0xd742a285130a72 0x209c18387848127) (w 0x16c41f6868881b3 0x55201bc7f7006e 0xce208ec2930692 0x15431a412f8c86)) (q (w 0x8ac50c89d280ab 0x7261118ccc837f 0x4fa111c03712f9 0x1bdc5fa86310ea2) (w 0x197432f86df0d6a 0xd3407487650caa 0x209c4558035113a 0x120424384891166))) (q (q (w 0x93e0c1824e827f 0x2052149c6750209 0x4fc01782a58666 0x91a09fc2230fee) (w 0xa2c44d883d032e 0x195417986df1756 0xd4074876511a6 0x203a123c0c10fee)) (q (w 0x122c1238825062a 0xa942f187f708fe 0x21143af4247805e 0xbcc35a86f71756) (w 0x1d9419d865d0cbe 0x121c240847f0596 0x1fdc12388150666 0xbc437834d005e)))))) (q (q (q (q (q (w 0x12209fc223027e 0x39c06e860b0c5e 0xbc16f40498c62 0xd4427e42478fee) (w 0x6ec0e08a4f0092 0x1c4c37982770216 0x1ad44aa89450cb2 0x1ab435786b10d66)) (q (w 0x3041208a4d1352 0x21ba024c2cb049e 0x91c02480c1805e 0x4fc3fb829f006a) (w 0xadc41040498446 0x12209fc8971166 0x16cc3b540498b62 0x15c0c1891a8377))) (q (q (w 0x39c0b481a10c6a 0x12242898293057e 0x12602481ba82d3 0x21dc2d8802f10cd) (w 0x9b2024c049006e 0x60e3fb84c51736 0x220a024c5b10092 0xbc0d140838106)) (q (w 0x68601b87f70106 0x211c025829d0805 0x724232404b806a 0x184c02581331152) (w 0x6844398867105a 0x1fdc041802f0092 0x352025c17d006e 0xfd400440d585e6)))) (q (q (q (w 0x293400d83d08343 0x1c3c1f3830305f2 0x19cc20c8a310d5a 0x144c12085450912) (w 0x217c39d87428037 0x5a4081876d03ca 0x12242a2841901ce 0x13d2073c2410a26)) (q (w 0x122439780e718ee 0x1e32073c5130482 0xb0408b833b01aa 0x1e3206ac3311202) (w 0x11946428ccd052e 0x4cc2fe80d508a6 0xd442380490a92 0x1fdc041802f10e6))) (q (q (w 0x11a426540d5806e 0x35414f84028207 0x1fdc041802f10e6 0xbc433804b006e) (w 0x35601b87f70106 0x30c20b4c2810371 0x29340ee86b30a86 0x23a416082ef0a4e)) (q (w 0x68e2fe82411202 0x68c232844d0231 0x4cc2fe81690806 0x144c19880490036) (w 0xd4423886701aa 0x20c017804b10e6 0x119200dc0370fee 0x68c19485fd199a))))) (q (q (q (q (w 0x39c201878d0266 0x144c00d80e901c6 0x211c025804901aa 0xbc4338873006a) (w 0x6e01b87f70106 0x6c01b80c10105 0xaea00dc1830fee 0x2cca024c06300be)) (q (w 0x27ac43a404b86c2 0x6e2d8801a80bf 0x6c2ba819d1059 0x219a060c5b30fee) (w 0x2f9434f863d0d4e 0x226a06ac2230182 0x1fdc01a8037108e 0x170c1d3800881c7))) (q (q (w 0x17dc2ae81ef114e 0x121c2fc81651756 0xbd417d847f0902 0x6c65a8ba905e6) (w 0x88c07487f7069a 0x11fc60c893881cf 0x1bdc54385c703e2 0xbec4a288cd0d6a)) (q (w 0x197c1b382f305ea 0x32d432b86550cba 0xd3400d810501ce 0x842073c22301d2) (w 0x466126885508ca 0x85c34780890211 0xb2416184270072 0x45c0a180f30caa)))) (q (q (q (w 0x1e3410c82fd077a 0x31405d8c250232 0x21ac433887501ce 0x6c2ba80e310e6) (w 0x88c06a80e90182 0xe640a85b10fee 0x11fc5b48c251969 0x1a7c3c6863d0842)) (q (w 0x21d45f282ff117e 0x304056843d1216 0x88c07480390fee 0x1fdc14f88150b62) (w 0x22632082228073 0x1f2413640398072 0xe430785b1104a 0x1fdc11180c10036))) (q (q (w 0x1fdc01c857511aa 0xe63fb829f0036 0x6c2ba819d0371 0x81a056c0390fee) (w 0x114c01640bb8806 0x1f0c55a81ef03d6 0x1fdc43585b110e6 0xe4244801b0b66)) (q (w 0x153406082f90446 0x1ef4420824f0c6a 0xd42d98869103e 0xe424480c10fee) (w 0x1e840c8402d8446 0xb04172823106c2 0x21cc42785e3005a 0x15d42d980350b62))))))) (q (q (q (q (q (q (w 0xb63fb80390036 0x1fdc00d82a910cd 0xb61118641005a 0x8cc0f5403990ea) (w 0xb2c474859908a6 0x11fc3b583ff0a6a 0x2a1408c824d0012 0x181406080ad0706)) (q (w 0x3063fb801b0072 0x127c232855d03b9 0xcb43b5821f155e 0x2b4060878d0432) (w 0xe430284c50446 0xdc35f87f70036 0x6c02f88668037 0x16b4044802d0fee))) (q (q (w 0xb60b886608037 0x21ca01bc1f312b9 0x21441340138026 0x22604288908073) (w 0x197c08280330955 0x219a019c5b70e4a 0x21445940138026 0x3061028aa4815b)) (q (w 0x552062c4010341 0x1cf421283dd096e 0x90c1f5808e81ab 0x75c33240e380b2) (w 0x2f0c10185a10012 0xcc06e805481cf 0x10202ac1050216 0x10653782bb00ba)))) (q (q (q (w 0x8da06ec08510e9 0x31402040f388c2 0x2fe07e80be8083 0x42611782270771) (w 0x10dc2128141012d 0x20b4320882e812f 0x4662798768822f 0x13e2021c01b0085)) (q (w 0x1a8437d8289159a 0xa1a0a0c73b0e6a 0x1ab436f88eb0232 0x6c0b641198762) (w 0x59619881d88287 0x32e20b4c01b0479 0x2b4a0b6c01b02f2 0x1a320c1c01b0532))) (q (q (w 0x40406941918036 0x68e16882b68343 0xb9a0dcc8bb143d 0x1a3441941bb8036) (w 0x726346880e8383 0x293426582cf0269 0x74435686eb0e1e 0xbec4fd8241032e)) (q (w 0x4d60748c9f06b2 0x131c07980df025d 0x276c06f885e81e7 0x27ec09a80f30b9a) (w 0x123426381f481bf 0x4aa079c5450ee6 0x4ae00d82730b46 0xbfc16081190ee1))))) (q (q (q (q (w 0x51a08cc08510ea 0x1c1423f88d301ae 0x58c2ef80b708a6 0x166c2d185a10232) (w 0x23ec5e1836910d2 0x16a417f887311e6 0x15d4042886510ea 0x7842d5801b02f2)) (q (w 0x2143e488748233 0x462097c1e10b56 0x466198812f03b2 0x33c00484b702d5) (w 0x3bc5e682eb0a72 0x6c05a89990542 0x27cc0d3812281df 0x144443484e11012))) (q (q (w 0x188c077876b0426 0x21bc43584c50662 0x1aac3c685a910e6 0x6c0bc808510ea) (w 0x9c11381a08247 0x31451d807f0ede 0x11dc035815903ae 0x1940bc899904ea)) (q (w 0x144443440278036 0x1dac0c48213084a 0x1c143a5847f004e 0x1314091845303f2) (w 0x21cc17f886f10d6 0x21d4355878d0b52 0x145c3e84065810a 0x219443a886f00ca)))) (q (q (q (w 0x4640f085ab010a 0x96c1a34065825e 0xf92035c82d0036 0x2ffc0b88a9115ba) (w 0x1aa03fca1113a6 0x27a035c0650b56 0x90c5ff89d3003e 0x94c020401f8036)) (q (w 0x1e40ad899901f6 0x1b4c0988102813f 0x27c43280e90912 0x7c3a580690576) (w 0x19fc32f886b1422 0x1bcc38d88cd0e4a 0x21bc28b85b70e46 0x56c06681250b92))) (q (q (w 0x21443a86ab0f1a 0x288c021801b0a7a 0x6d200fc453105a 0x159c1c6807504ba) (w 0x3b40af83ab07a6 0x138439e8809084a 0x244434874b10ca 0x118c35e80f300fe)) (q (w 0x21ac00f876b08b2 0x1c6c43a86ab0f1a 0x1c8c37987250cbe 0x145c2db87210e26) (w 0x288c2e4886f0086 0x2140358065105a 0x11a00fc01b069a 0x3d415d40478036)))))) (q (q (q (q (q (w 0x266405a804080d3 0x21413340418036 0x11c0ba804080eb 0x2e45fc404182be) (w 0x132c56e81710c5e 0x1dac31886bd1422 0x1d2c03a88650082 0x1bcc511801f178e)) (q (w 0x16dc39287230cbe 0x1aac3c680430a2e 0x21d4435886f105a 0x1ac0328085069a) (w 0x1154065807e803f 0x66c363406588b6 0x16ac00f406b97b6 0x32c01d819e803f))) (q (q (w 0xee2418bff13a6 0x2c200fc01f03c1 0x117445a852f0542 0x6c0bc887108a6) (w 0x1c9c0a4879680eb 0x14bc5e188b70b42 0xbc45a8881000e 0x1d4021883b0522)) (q (w 0x6c457887102f2 0x1d600f882302ca 0xb5a03fc01f0fe9 0x20ec03f801b0472) (w 0x1d600f88af00ea 0x14bc5e185a10291 0x5e42d788b500ff 0x22bc0f1888110e2)))) (q (q (q (w 0x15c016409f8036 0x2eb415880a30222 0xea4333884316de 0x133c24683ef075e) (w 0x294c22f87270996 0x97a016c2ff1582 0x1a8432f857d14aa 0xb437b88130d6e)) (q (w 0x1e5c17f88a3013e 0x27e438845f0e4e 0xbc45a80071101 0x22dc2d7801b10e2) (w 0x27e4578871013e 0x22bc3fa801b04b5 0xd34411809f1076 0x21c403a80f90eee))) (q (q (w 0x3841554075803e 0x3bc1758797016e 0x114c22e88b50542 0x220426285e30c46) (w 0x6c438883b0f92 0x151c5328026813f 0x9e00d817901de 0x168c2d0825902d5)) (q (w 0xe6a051c01b016a 0x7e43cb8755004e 0x188c0bc809f0e4e 0x220426285750bc6) (w 0x20ec43882ff0f92 0x1b543a840278036 0x204c00e87b716ee 0x42c06d80e500b6))))) (q (q (q (q (w 0x1d4200ec45f020a 0x197c35a86f70f6e 0x3fa00ec01d0cba 0x117c0fc801d07c6) (w 0x294c013877701f2 0x228c438883b05fe 0x64c5318020803b 0x28743738233048a)) (q (w 0x22013c0e105fa 0x266411d820d0e92 0x2a4202dc01b0b7a 0xaec379803106f2) (w 0x9a459083ab0d3e 0x2dc06381630b46 0xa9c02d8797004e 0xa842ef89ef0a72))) (q (q (w 0xbc45a88810b7a 0x114c22e845508b6 0x5e42ba88a310e2 0x10c00e88b71076) (w 0x61c02d409f8036 0xa8425c80a3133a 0x21c401788b51102 0x16bc02dc01b02f2)) (q (w 0x15d443880270f2e 0x7445b883b02f2 0x82051c01b0086 0xaec0698249034a) (w 0xeac0c380490eaa 0xbf42d1826903f2 0x16c150879702c6 0x5e40808575116a)))) (q (q (q (w 0x28c05b85af0036 0x22dc41d8871013e 0x208c03a8043003a 0x13aa024c01f069a) (w 0x5e42d185a5028e 0x1c42d3405b8036 0x82038c01b0756 0x15bc1168227070e)) (q (w 0xdbc0eb823b141e 0x10bc21a853b0a72 0x16c03885a10292 0x22d405585bd02f2) (w 0x21c401788810972 0x10ac1c740218036 0x18c1b083e1072a 0x16e06b8a7d087e))) (q (q (w 0x48411d808102ad 0x5ac16c814f0532 0x8400580030696 0x22d444084b900b6) (w 0x117c07c8179005e 0x16bc00d88710eee 0x12407c80270f2e 0x10c41d801d116e)) (q (w 0x208c438834d02f2 0x6c03a8575003e 0x124409c88c28017 0x1dc10e8c68803b) (w 0x19c09d83cb0062 0x1934324808f011a 0x196c246868711d6 0x114c22a845b0caa))))))))) (q (q (q (q (q (q (q (q (w 0xfac0528bff138e 0x1043aa80590486 0x1e5c4cc80b5008e 0x15d44518871003a) (w 0x19aa010c01b0542 0x217c4678663021e 0xa8c248813914a6 0x192013c0e1061a)) (q (w 0x192c32686590de2 0x114c09d806701c6 0x6540c281c48063 0x2b141e1807703b6) (w 0x19c33886490276 0x23c04684990c56 0x197c33f864f1422 0xfac0188bc70dee))) (q (q (w 0x1043aa80590486 0x1e5c4cc80b5008e 0x2dc06380bd004e 0xa840b2883b0042) (w 0xd3401788b51102 0x15d441188a310e2 0x49400f800b00ea 0x8600f82910036)) (q (w 0xeac1ae8a6502d5 0x2262018c01b09d6 0xbf419a82850a12 0x106120888101c2) (w 0x2204150803d03b1 0x21c4262802f116a 0x22dc00580750aea 0x8600d801f0042)))) (q (q (q (w 0x4da020cc850081 0x16bc01040438cba 0x2202010c01f10e2 0xbc45a853d007a) (w 0x1042d788b71076 0x228c43884c5003a 0x2a01ec01b0aea 0x9a4018404183b2)) (q (w 0x6c2ba85a30b4a 0xdac4c486ea8063 0x18ac56e86bb0c62 0x123406d80e502e2) (w 0x65c2898907180e 0x5c1f488990a8a 0x5e438845f1146 0xd0429d89b9023d))) (q (q (w 0x11e00d853d0296 0x54444c847f1619 0xaec053804701aa 0x58c51e801714fa) (w 0x14f42ba84c50062 0x22dc052875502be 0xf43cb888114c2 0x21c407c877708be)) (q (w 0x2a406940178036 0x11fc0aa807d00f2 0x35444c8545120e 0x6340c7814b14fa) (w 0x29840af88b7002e 0xbc45a88810082 0x1e5c05287550aea 0x3e43bb845f007a))))) (q (q (q (q (w 0x1d400588710042 0x6c00f834d1046 0x2e00f88710b5e 0xaec4908bcf024d) (w 0x5e00d871f0756 0x9cc11d827d0131 0x4ca00fc01b0e3e 0x2eec03980830a92)) (q (w 0xf6c416884f10e6 0x8600d819d0b6a 0x70c350810d1521 0x41c22d803180a6) (w 0x27d432a8afd0dce 0x27940708727135a 0x294c0cb88a70f32 0x277a01ec8b905fe))) (q (q (w 0xaec0c782090962 0x166c2d0894915de 0x114c0d880b5002e 0x272c1ca40418036) (w 0x13bc48c858d01ae 0xaec0c783610412 0x5c2d0894915de 0xdcc0de40478036)) (q (w 0xbfc01e8041008e 0x8f445c889b032e 0xfb45dd843b08ce 0x8401780830656) (w 0x100a010c01b006a 0xd34010882507da 0xf3c03440218016 0xb042d185a11292)))) (q (q (q (w 0x1e3405a82b7002e 0x14fc43283530ed6 0x5a40cb87c90346 0x5e00d85b507b6) (w 0x26b405080570001 0x8643c68c3b103e 0x9c2000c01b032e 0xd74004403d8aba)) (q (w 0xf437382f303fa 0x834027812b016e 0x400f859b1626 0x3a40cb84c5024a) (w 0x11fc40340018036 0x102c2cd80b303fe 0x6fc3c6874b003e 0x43fd826b0372))) (q (q (w 0x2c64302835301d2 0x5a40cb801710ea 0x16bc2da83db105a 0x2c1a686e3033a) (w 0x43436740018042 0xa1412581c30d42 0x38415189b11402 0x5e0be82ff032e)) (q (w 0x2b0437380eb0ea5 0x306c518401f82fa 0x44c5488add0dd2 0xd406b80e502e2) (w 0x8600d82ff047a 0x27e414680310509 0x1e5400f80c70042 0x117c22d8775002e)))))) (q (q (q (q (q (w 0x10ec458819d113e 0xbfc529823d032e 0x27740be8035112e 0x21bc01780831776) (w 0x1bf403d40178036 0x204c35b86a10c6a 0x3943ba802d0dee 0x227c603801f01b6)) (q (w 0x21bc393879505fe 0x1ba4497401f82fa 0x8f44fc80d70226 0x1d4a010c01b05fe) (w 0x84028805905a6 0x1e5400f850f1332 0x27740cb80170e4e 0x20c5dd843b047a))) (q (q (w 0x225c43788b1005e 0x6c0be819d006a 0x2c410886f0b5e 0xefa000c001069a) (w 0xf2c0c7836100c2 0x2d431089230576 0x5e00d8bbb0876 0x1dac2a1806f1579)) (q (w 0x149c217820b0e22 0xd841d584ef0b42 0x6f443982bb031e 0x21d456f85fd1246) (w 0x144c19a878d0eba 0x2eec2da83db032e 0x6c11e82410876 0x126c38b83c6803f)))) (q (q (q (w 0x1642418ae30cfe 0x150408a40218482 0xfac010402d8a8e 0x2d401687590043) (w 0x22e4455879b1332 0xcd428981970aea 0xc600d875d0836 0x1e6400b80210ead)) (q (w 0x131401885fd114e 0x10ec5dd83310aea 0x106c19a8513032e 0x116c22a823d0eba) (w 0x21a010c01b003e 0x117c01087790bfa 0x8f43ae801f1776 0x19e424140218036))) (q (q (w 0x2d40164031978e 0xae2016c01b1332 0xeaa01ec6f71026 0x6f421782bb0b42) (w 0xf4265847f1242 0x301c06b80db01ca 0x1d640168c710ef6 0x6c45c88ab0f36)) (q (w 0x16845358c06805b 0xaec3bc83ab0186 0x1d5c49181bd002e 0xb42fe8799151e) (w 0x15d426280210062 0x7c21d8bbb0662 0x1d7419a8513032e 0x73a010c01b047a))))) (q (q (q (q (w 0x16bc010402d8036 0x1ff42394021803e 0x23ac32c86f314aa 0x1ab435886b50dbe) (w 0x90417f877f14a6 0x22742fe8c98807b 0x7c0108313007a 0x16d401a8bbb047a)) (q (w 0x16bc041401f8036 0x6c11e800a8043 0x7f46668008807b 0x2d8406f40418bfa) (w 0x1d2c1d1804110e6 0xbd402880590f1a 0xd9417982fb05fa 0x327c31f8359140e))) (q (q (w 0x21ac432887501d2 0x144c0cb8241003e 0xbc04140418eba 0x17403082ba808f) (w 0x13e2d780468093 0x400f803d0082 0x21a2020c34d0016 0xd3400f8041009e)) (q (w 0x7e000800b006a 0xf2c15d802d0e89 0x197c33f89210076 0xd3c20c871708fe) (w 0xbc2898575069a 0x2d44138307197a 0x242c06c8815008e 0xd440d882510ba)))) (q (q (q (w 0x401e82410016 0xaea017c01b003e 0xfac011874515e6 0x144c05a802f07c2) (w 0x90406c8815008e 0x209c0008cbd007a 0x206c412885d1216 0x6c0058035003e)) (q (w 0xee0de82ba805f 0x1d1423f802315e6 0x2d1c052890707c2 0x32f401781d5136a) (w 0x2174485882701b2 0x90440a8825008e 0x206c000803d0a26 0x16bc0058035003e))) (q (q (w 0x20b200fc01f102a 0x3ca011c01b0d1a 0x144c32a865b0e26 0x116c22a806a805f) (w 0x12341f186528083 0x115422d802f0082 0x6c011868d106a 0x2d40138786805f)) (q (w 0x6c41a8125013a 0x1e1c09c8650804f 0x9c02481151332 0x24c01780310e8e) (w 0x10ec34688350c42 0x15d426280471776 0x144c0cb85e30046 0x8c2d7801b0a8a))))))) (q (q (q (q (q (q (w 0x9e00d80350382 0x6f448c80490229 0x301c3c3847f01ae 0x24c094801d120e) (w 0x144c2a280c308be 0x20cc3b38621032e 0x2eec21d868d106a 0x8c2ba8035098a)) (q (w 0x13c00d80270bc6 0x23f45dd401d8046 0x8c00e85af008e 0x4005834d007a) (w 0x2c00f81c9003e 0x6c0b140018036 0x7600d82548017 0x63200fc01b0309))) (q (q (w 0x6c0c740278036 0xc600d827a805f 0xb6201ec01b0541 0x6c14d40418036) (w 0x13e00d814e8093 0x297a029c01b0169 0x6c178405b8036 0x18600d820e80bb)) (q (w 0x6ba031c01b0755 0x6c1be40658036 0x1a600d863280cf 0x33a035c01b0795) (w 0x6c137406f8036 0x1ce00d827e80e3 0xa3a03ac01b02f1 0x6c00340778036)))) (q (q (q (w 0x1e600d81aa800f 0x7a200dc01b0315 0x1ffa03dc887006a 0xfb4651407d8002) (w 0x1f4446800110ce 0x1c72040c0011116 0x223404080470002 0x206000886700fa)) (q (w 0x5b428e83f700ed 0x1c203bc8730c2a 0x5b4605800f07ee 0x2ecc15e80750c2a) (w 0x2ecc15940718102 0x762038c0710102 0x20403883311766 0x21401f87c680e3))) (q (q (w 0x20e038803f9446 0x113c17f823315f9 0xa403b83db00be 0x1a040ef87f301d2) (w 0xa40b482908053 0x1de04080710106 0x150c2cb82330509 0xa34350873b0bce)) (q (w 0x219430d819701d2 0x101c17f887107b6 0x1c404180290b5e 0xa203bc0770102) (w 0x16bc02f40858522 0x20c03b8029010a 0x4a014c08100e2 0x16a400080138b56))))) (q (q (q (q (w 0x141cd405f8052 0x17c43880291076 0x1f5202fc0811766 0x17c08b803f033a) (w 0xfe2b880298052 0x104c0c0833d06c5 0x2bcc49282bb08fe 0x1cec0b3840914de)) (q (w 0x2bf435082331472 0x10dc17f80e1143e 0x2fa4005405f832e 0xd8403184ef0b46) (w 0x1cc48a806b005e 0x1e542538b5702ba 0x4fa02fc43700be 0x22c402f877505a2))) (q (q (w 0xfc457887d02d2 0x13c42f180290102 0x225c01a878a807f 0x22ba01fc029007e) (w 0x20e40c880051446 0xfe0148081007e 0x2b445989eb115d 0xfe0148081007e)) (q (w 0xa401f864710fd 0x20545d987928053 0x401488191042 0xfc2018c9a807f) (w 0x1ea014c029102a 0x5a4446403f8eba 0xa202fc00100fa 0x402f8867007e)))) (q (q (q (w 0x1f40c8888c807f 0xfe000803f1062 0x16ac5db83450281 0x106c2a2851102e6) (w 0x4c21b87cf05fe 0x17e0008029007e 0x1dbc00a406b8b52 0x1d54119822902c2)) (q (w 0x20ec44a877f14c6 0x2edc41d4015800a 0xab2038c8b5000a 0x22545ba8a1f14c6) (w 0x1c439d86b70d42 0x1c645a80051076 0x1c43cb89650029 0x22d4002883b05fe))) (q (q (w 0x1ac43888990b5e 0xfc0b480750052 0xfc2f18096802b 0x5600a80290aea) (w 0x1d7444c887d1135 0x17c01f80150052 0x1c613688b480d7 0x1c4002887d1075)) (q (w 0xfc000805f00d6 0xd40b2801480bf 0x4009806b80be 0x1c4002883a8027) (w 0x17c01a806b0026 0x16a4002c03f0002 0x543ae81ad0027 0x21c200ac029000a)))))) (q (q (q (q (q (w 0x1201fc82d0322 0x54009803f0b5e 0x21940488346800b 0x21c2009c0050b56) (w 0x11c3f9401582d2 0x1401fc5af0d02 0x8a00ac013002a 0xfc43883db0eba)) (q (w 0xa400280150026 0x4e06e8870800b 0x4a00ac0891119 0x16ac00940238b5e) (w 0x8c038403f800a 0x1400a88b70036 0x1e5a00dc001007e 0x212c03082f30236))) (q (q (w 0x16bc03840238c02 0x3e445b80010046 0x129400d80050026 0x5401f8881116e) (w 0x4c1cf80050002 0x6e0b48015800a 0x4644880111119 0x65c01483d70135)) (q (w 0x6c00a8035110e 0x5400081bb0002 0x168453581528047 0xaec00b80630e9e) (w 0x10ec5dd89230bfa 0x221c28981970aea 0x224425c8015006a 0xa44188241000a)))) (q (q (q (w 0x8c3c880530036 0x32465140178002 0x540148575002e 0x8c3c884b910ce) (w 0x5e00080051122 0x8c00b85af0019 0x1400088671122 0xd419a889c801b)) (q (w 0x40e9873e802f 0x5c3cd84a710ea 0x5421c8191107e 0x3400280290036) (w 0x79c017804a8047 0x21f45ab826d0576 0x129c0de88750002 0x64441f80170f36))) (q (q (w 0xa400d80150872 0x14011877b001a 0x3600a800d13d6 0x3400a80010f51) (w 0x4cc39f8874802f 0x3400a80050002 0x1600a801713d6 0x1440a81690f25)) (q (w 0x561208144801b 0x208a00bc00d0052 0x2064413803913d6 0xea00dc001000a) (w 0x2d5c2d58823004a 0x90400b8785094e 0x342898437102a 0x178c04b881b0a8a))))) (q (q (q (q (w 0x142ba80011032 0x1e4a000c0290036 0x2054000880f0322 0x600280bb000a) (w 0x27406840058286 0x39c078802b0f66 0x2fe40198057129a 0xa0400580b70956)) (q (w 0x1454420841b003a 0x40348869000a 0x191455a400d8f1a 0x150c29084ff05aa) (w 0x8fc3a5840b0b26 0x3040c981c70466 0x740bf80270332 0x1454140841b103a))) (q (q (w 0x40348869000a 0x8b4206874a802f 0x13c11580c10442 0x5c00682c10082) (w 0x19fc4aa88eb0f1a 0x1c9438d82150d6e 0x207400e88670b6e 0x1c43a88410502)) (q (w 0x1a443480050a2a 0x167419e400d8002 0x185454085db001e 0x58408e400f801a) (w 0xd1411580c10e96 0xbcc18286b70f1a 0x1042db87b10e4a 0x1454006800f0582)))) (q (q (q (w 0x21a420d8005003a 0x21d4479800100d2 0x36439886f000e 0x4006804910e1) (w 0xf4401b8262801b 0x293411a8521121a 0x1c8435b88eb0e26 0x144c12087250e36)) (q (w 0x16dc007c545000a 0x3428988710026 0x14000806910d2 0x802006c0010092) (w 0x12400680178b92 0x6e2d5800d8002 0x24229856103d9 0x150c2a38079088e))) (q (q (w 0x8cc11f85930eaa 0x1244182852f000a 0x2601e828315a2 0x19643798a590845) (w 0x2c5c35886b50a9e 0xc14529849112fe 0x1ddc22f838a8047 0x207400280230012)) (q (w 0x226442c800d0502 0x252004c00100d2 0x1141d183a100ce 0x6dc47883b9147a) (w 0x102c0368593045a 0x74119823f0eaa 0x14bc002800100d2 0x5ec55980d28047)))))))) (q (q (q (q (q (w 0x9600e80530576 0x29940d481771869 0x14bc1c783a309ca 0x3f400e8031004a) (w 0x1fc013802f040a 0x164a014c40b0002 0xddc0db8251045a 0x1643aa840b0052)) (q (w 0x14bc002806900a2 0x7403f80270182 0x9407c8a090002 0x8140c980230062) (w 0x5fc013802f0182 0x74004879700fe 0x22342f18001000a 0x6c45788b5001a))) (q (q (w 0x22d400388b68013 0x24003c01b115e 0x2dec084844e8013 0x9e2011c00100d2) (w 0x154429c85a100ca 0x10dc05f842f0866 0x9e253800101fa 0x6c45780231169)) (q (w 0x1e00380090bc6 0x1a444c85450ab1 0x1d52004c0050002 0x943fc806f005a) (w 0x16c0f781fb03ee 0x144c45a8281103a 0x1400080691132 0x4f44834023824a)))) (q (q (q (w 0x1ddc22f84e3168e 0x34140881d0046 0x2c5c3cb851310b2 0x15140028241111a) (w 0xbcc00080691132 0x6c00482f90606 0x144c24e4023800e 0x8a012c545000a)) (q (w 0x64c0128a4d0582 0x7400482f3154a 0x9044468b170f2e 0x1a444c8545000a) (w 0x26003801b0002 0x2400a80270f2d 0x1a400d8899116a 0x2600280070002))) (q (q (w 0x117c37e86f709b9 0x1bc08287770cbe 0x1ebc017800b016e 0x2aa42ba801d01ae) (w 0xb041208337055e 0x216402186b5149a 0x40068281103a 0x2e002801b000e)) (q (w 0x7dc00f866f05ed 0x64c0e581c700ae 0x2934179800b052a 0x10c35a867d066e) (w 0x34140881d003a 0x226428988590482 0x1c002800100d2 0x4b410d400b8036))))) (q (q (q (q (w 0x98404a40158002 0x54068816f00ce 0xc022839907a6 0x3dc0ab81b70ade) (w 0x1345f5822d082e 0xad425c80190892 0x2c3cb80fd0652 0x14034801d0022)) (q (w 0x1c2ba80010662 0x22d400488b70b7a 0x13c59c40038036 0x18040458327029a) (w 0x22d445b85bd0006 0x16bc00080090036 0xe0008049001a 0x219401080078366))) (q (q (w 0x16411240098006 0x5fc1198257039a 0x17042a18bc30b26 0x142ef85e50b36) (w 0xf4057876a8017 0x114c1f0800b0582 0x21ac2448a73099a 0x23ac392867f1082)) (q (w 0x16dc39186f30e36 0x1a443485150006 0x152005c0050002 0xce4132895f0f4e) (w 0x8cc12b86fd0a42 0x113c3b581830a86 0x219c02e861516f6 0x21ac34088f30016)))) (q (q (w 0x1c6c475884110de 0x1a7400986b7046a 0x14542db87250cbe 0xc438806910d2) (w 0x5c00280010012 0x40248009073e 0xc2d4800e8007 0x21c400985130b6e)) (w 0x14000806910d2 0x124003839f0006 0x38002 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,182),(1,65),(36,2039991),(397,1581239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (w 0xc000831b1059 0x16ac18d883a800b 0x12400280030002 0x2) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h44 h58 h59 h64 h92 h100 h106 h114 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1105 85),(R u100 Z2050 100),Z3293⟩,⟨⟨Z343,Z4130,Z343,Z343⟩,Z1341,Z2383,Z3517⟩,⟨(R Z559 u76 76),Z1561,(R (R Z2620 u49 49) u59 59),Z3810⟩,⟨Z894,(R u100 Z1846 100),(R Z2883 u64 64),Z3963⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4061,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3314⟩,⟨⟨(R u1 Z411 1),Z4155,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 Z1431 92),Z2412,Z3579⟩,⟨(R Z669 u69 69),Z1592,(R u101 (R u85 Z2742 85) 101),Z3862⟩,⟨Z959,(R u101 Z1895 101),(R u121 Z2942 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4081 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1200,(R u37 Z2285 37),Z3337⟩,⟨(R u12 Z471 12),Z1500,Z2432,Z3651⟩,⟨(R Z747 u16 16),(R u92 Z1639 92),Z2803,Z3900⟩,⟨Z1005,Z1957,(R u121 Z3138 121),Z4006⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4101,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1230,Z2343,Z3445⟩,⟨(R u12 Z518 12),Z1538,(R u121 (R u114 Z2516 114) 121),Z3722⟩,⟨Z812,(R u114 (R u100 Z1754 100) 114),Z2842,Z3943⟩,⟨(R u85 Z1061 85),Z2011,(R Z3210 u122 122),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4047,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R u100 Z2055 100),Z3297⟩,⟨⟨Z359,Z4136,Z359,Z359⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2388,Z3524⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1569,(R (R Z2642 u116 116) u123 123),Z3820⟩,⟨(R u114 Z924 114),(R u100 Z1855 100),Z2889,Z3967⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4065,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),Z2201,Z3318⟩,⟨⟨(R u65 Z440 65),Z4159,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 (R Z1441 u76 76) 92),Z2416,Z3612⟩,⟨(R Z693 u16 16),Z1598,Z2767,Z3868⟩,⟨Z971,(R u37 Z1906 37),(R u58 (R u57 Z2947 57) 58),Z3987⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4085,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,(R u101 Z2313 101),Z3384⟩,⟨(R u12 Z475 12),Z1511,(R (R Z2456 u44 44) u64 64),Z3666⟩,⟨Z762,(R u92 Z1651 92),Z2813,Z3905⟩,⟨(R Z1013 u28 28),(R u37 Z1961 37),Z3158,Z4011⟩⟩,⟨⟨⟨Z284,(R Z4117 u106 106),Z284,Z284⟩,(R u121 Z1271 121),Z2354,Z3458⟩,⟨(R u12 Z522 12),Z1543,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3756⟩,⟨Z819,Z1785,Z2852,Z3947⟩,⟨(R u85 Z1066 85),Z2026,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R u121 Z2102 121),Z3302⟩,⟨⟨Z400,Z4140,Z400,Z400⟩,(R u92 Z1372 92),Z2392,Z3563⟩,⟨(R Z644 u5 5),Z1582,Z2652,Z3828⟩,⟨Z930,(R (R u100 Z1868 100) u116 116),(R Z2907 u116 116),Z3972⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,(R u85 Z1171 85),(R Z2220 u123 123),Z3322⟩,⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1455 21),Z2421,Z3616⟩,⟨Z706,Z1606,(R u114 Z2791 114),Z3881⟩,⟨Z981,(R u101 Z1932 101),(R u58 (R u57 Z2953 57) 58),Z3992⟩⟩,⟨⟨⟨Z141,Z4091,Z141,Z141⟩,Z1218,Z2325,Z3417⟩,⟨(R (R Z507 u76 76) u106 106),Z1516,Z2462,Z3691⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),Z2824,Z3913⟩,⟨(R u92 Z1020 92),(R u101 Z1986 101),Z3198,Z4015⟩⟩,⟨⟨⟨Z291,(R Z4121 u106 106),Z291,Z291⟩,Z1282,Z2369,Z3495⟩,⟨Z538,Z1547,Z2594,Z3761⟩,⟨Z830,(R u100 Z1797 100),Z2856,Z3955⟩,⟨(R u21 Z1077 21),(R u100 Z2042 100),Z3252,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4056,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1133 21),(R (R Z2139 u41 41) u44 44),Z3306⟩,⟨⟨Z404,Z4151,Z404,Z404⟩,(R u92 Z1422 92),Z2401,Z3572⟩,⟨Z651,Z1587,Z2700,Z3854⟩,⟨Z946,(R u101 Z1889 101),(R Z2911 u116 116),Z3979⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1191,Z2255,Z3327⟩,⟨⟨(R u12 Z460 12),Z4167,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u85 Z1487 85),Z2427,Z3620⟩,⟨Z721,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u114 Z2796 114),Z3885⟩,⟨Z989,(R u101 Z1938 101),(R u92 Z3097 92),Z3998⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4097,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1223,Z2333,Z3434⟩,⟨(R u12 Z513 12),Z1532,Z2484,Z3715⟩,⟨Z805,(R u101 (R u65 Z1704 65) 101),Z2838,Z3917⟩,⟨(R Z1038 u116 116),(R u101 Z1997 101),(R Z3205 u122 122),Z4019⟩⟩,⟨⟨⟨Z331,Z4126,Z331,Z331⟩,(R u92 Z1316 92),(R Z2377 u106 106),Z3510⟩,⟨Z555,Z1557,(R (R Z2615 u49 49) u59 59),Z3784⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1801 100),Z2869,Z3959⟩,⟨(R u21 Z1083 21),Z2046,(R Z3262 u123 123),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),Z2052,Z3294⟩,⟨⟨Z346,Z4131,Z346,Z346⟩,Z1358,Z2385,Z3519⟩,⟨(R u12 Z567 12),Z1562,Z2636,Z3814⟩,⟨Z897,(R u100 Z1848 100),(R Z2884 u64 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3315⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1433 92),Z2413,Z3602⟩,⟨(R Z670 u69 69),Z1595,(R u101 (R u85 Z2745 85) 101),Z3863⟩,⟨Z962,(R u101 Z1898 101),(R u121 Z2943 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4082 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1201,(R u37 Z2291 37),Z3339⟩,⟨(R u12 Z472 12),Z1501,Z2434,Z3661⟩,⟨(R Z749 u16 16),(R u92 Z1643 92),Z2806,Z3901⟩,⟨Z1008,Z1958,(R u121 Z3143 121),Z4008⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4102,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1231,Z2344,Z3449⟩,⟨(R u12 Z519 12),Z1539,(R u114 Z2573 114),Z3724⟩,⟨Z813,(R u114 Z1757 114),Z2849,Z3944⟩,⟨(R u85 Z1062 85),Z2019,Z3211,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u100 Z2056 100),Z3298⟩,⟨⟨Z372,Z4137,Z372,Z372⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2389,Z3525⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1571,(R (R Z2644 u116 116) u123 123),Z3823⟩,⟨(R u114 Z925 114),(R (R u100 Z1865 100) u116 116),Z2893,Z3968⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4066,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),Z2205,Z3319⟩,⟨⟨(R u65 Z441 65),Z4160,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 (R Z1445 u76 76) 92),Z2417,Z3613⟩,⟨Z700,Z1599,Z2768,Z3874⟩,⟨Z972,(R u37 Z1907 37),(R u58 (R u57 Z2949 57) 58),Z3988⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R u101 Z2316 101),Z3394⟩,⟨Z484,Z1512,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3668⟩,⟨Z764,Z1656,Z2814,(R Z3907 u106 106)⟩,⟨(R Z1014 u28 28),(R u37 Z1969 37),Z3178,Z4012⟩⟩,⟨⟨⟨Z287,(R Z4118 u106 106),Z287,Z287⟩,(R u121 Z1274 121),Z2358,Z3465⟩,⟨Z528,Z1544,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3758⟩,⟨Z823,(R Z1787 u36 36),Z2853,(R Z3950 u106 106)⟩,⟨(R u85 Z1068 85),Z2031,(R (R Z3236 u59 59) u64 64),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),(R u121 Z2106 121),Z3303⟩,⟨⟨Z401,Z4148,Z401,Z401⟩,(R u92 Z1375 92),Z2394,Z3564⟩,⟨Z645,Z1583,Z2654,Z3829⟩,⟨Z936,(R (R u100 Z1869 100) u116 116),(R Z2908 u116 116),Z3976⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4072,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,(R Z2221 u123 123),Z3323⟩,⟨⟨(R u65 Z450 65),Z4164,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1475 85),Z2424,Z3617⟩,⟨Z715,(R (R Z1628 u28 28) u64 64),(R u114 Z2792 114),Z3882⟩,⟨Z982,(R u101 Z1933 101),(R u58 (R u57 Z2956 57) 58),(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4092,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1220,Z2329,Z3427⟩,⟨(R (R Z508 u76 76) u106 106),Z1525,Z2465,Z3707⟩,⟨Z774,(R u101 (R u65 Z1692 65) 101),Z2829,Z3914⟩,⟨(R u92 Z1023 92),(R u101 Z1987 101),Z3199,Z4016⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4122 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1288,Z2370,Z3505⟩,⟨Z550,Z1553,Z2601,Z3762⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1798 100),Z2858,Z3956⟩,⟨(R u21 Z1078 21),(R u100 Z2043 100),(R Z3258 u123 123),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),Z2170,Z3307⟩,⟨⟨Z405,Z4152,Z405,Z405⟩,(R u92 Z1424 92),Z2408,Z3575⟩,⟨Z656,Z1588,(R u37 (R u21 Z2710 21) 37),Z3858⟩,⟨Z953,(R u101 Z1890 101),(R u121 Z2939 121),Z3980⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4076,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1193,(R u100 Z2257 100),Z3328⟩,⟨(R u12 Z462 12),(R u85 Z1490 85),Z2428,Z3644⟩,⟨Z722,(R u92 Z1633 92),(R u114 Z2797 114),Z3886⟩,⟨Z992,(R u101 Z1939 101),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3999⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4098,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1224,Z2340,Z3436⟩,⟨(R u12 Z515 12),Z1533,Z2485,Z3716⟩,⟨Z806,Z1712,Z2839,Z3940⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),(R Z3206 u122 122),Z4020⟩⟩,⟨⟨⟨Z333,Z4127,Z333,Z333⟩,(R u92 Z1325 92),(R Z2378 u106 106),Z3512⟩,⟨Z556,Z1558,(R (R Z2616 u49 49) u59 59),Z3787⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,Z2878,Z3960⟩,⟨(R u21 Z1085 21),Z2047,(R Z3263 u123 123),(R Z4039 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),Z2053,Z3295⟩,⟨⟨(R Z349 u69 69),Z4132,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1362 u25 25) u28 28),Z2386,Z3521⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1563,Z2639,Z3816⟩,⟨(R Z908 u50 50),(R u100 Z1849 100),(R Z2885 u64 64),Z3965⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1158 85),(R (R Z2195 u44 44) u59 59),Z3316⟩,⟨⟨(R u65 Z434 65),Z4157,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1435 92),Z2414,Z3604⟩,⟨Z671,Z1596,(R u101 (R u85 Z2746 85) 101),Z3864⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1202,(R u101 Z2304 101),Z3341⟩,⟨(R u12 Z473 12),Z1503,Z2435,Z3663⟩,⟨Z751,(R u92 Z1644 92),Z2811,Z3902⟩,⟨(R Z1010 u28 28),(R u37 Z1959 37),(R u121 Z3144 121),Z4009⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4114 u106 106),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1265 121),Z2345,Z3452⟩,⟨(R u12 Z520 12),Z1541,(R u114 Z2577 114),Z3746⟩,⟨Z817,Z1765,Z2850,Z3945⟩,⟨(R u85 Z1064 85),Z2020,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4049,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),Z2057,Z3300⟩,⟨⟨(R Z378 u16 16),Z4138,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1366 u28 28) u59 59),Z2390,Z3545⟩,⟨Z618,Z1572,(R (R Z2645 u116 116) u123 123),Z3824⟩,⟨(R u114 Z927 114),(R u100 Z1866 100),Z2899,(R Z3970 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4068 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R Z2217 u123 123),Z3320⟩,⟨⟨(R u65 Z443 65),Z4161,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R Z1446 u76 76) 92),Z2418,Z3614⟩,⟨Z701,Z1600,(R Z2778 u50 50),Z3875⟩,⟨Z979,(R u37 Z1908 37),(R u58 (R u57 Z2950 57) 58),Z3989⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,(R u101 Z2317 101),Z3395⟩,⟨Z491,Z1514,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3670⟩,⟨Z771,Z1659,Z2815,Z3908⟩,⟨(R Z1015 u28 28),(R u37 Z1972 37),(R (R Z3182 u61 61) u64 64),Z4013⟩⟩,⟨⟨⟨Z288,(R Z4119 u106 106),Z288,Z288⟩,(R u121 Z1277 121),Z2359,Z3467⟩,⟨Z531,Z1545,(R (R u114 Z2592 114) u122 122),Z3759⟩,⟨(R Z824 u76 76),(R Z1788 u36 36),Z2854,Z3951⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2033 u36 36),Z3239,Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4054 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),(R u121 Z2109 121),Z3304⟩,⟨⟨Z402,Z4149,Z402,Z402⟩,(R Z1393 u123 123),Z2395,Z3569⟩,⟨Z647,Z1585,Z2656,Z3830⟩,⟨Z941,(R (R u100 Z1870 100) u116 116),Z2909,Z3977⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4073,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1187,(R Z2222 u123 123),Z3325⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,(R u85 Z1481 85),Z2425,Z3618⟩,⟨Z718,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2793,Z3883⟩,⟨Z983,(R u101 Z1934 101),Z3052,(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4095,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1221,Z2330,Z3432⟩,⟨(R (R Z511 u76 76) u106 106),Z1527,Z2482,Z3708⟩,⟨Z775,(R u101 (R u65 Z1698 65) 101),Z2832,Z3915⟩,⟨(R u92 Z1026 92),(R u101 Z1995 101),Z3200,Z4017⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4123 u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1305,Z2371,Z3508⟩,⟨Z551,Z1554,Z2604,Z3763⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1799 100),Z2859,Z3957⟩,⟨(R u21 Z1080 21),(R u100 Z2044 100),(R Z3259 u123 123),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4059,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),Z2188,Z3308⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,(R u92 Z1427 92),Z2409,Z3577⟩,⟨Z660,Z1589,(R u37 (R u21 Z2716 21) 37),Z3860⟩,⟨Z954,(R u101 Z1891 101),(R u121 Z2940 121),Z3981⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4077,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1197,(R u100 Z2266 100),Z3333⟩,⟨(R u12 Z463 12),(R u85 Z1493 85),Z2429,Z3645⟩,⟨Z723,Z1635,(R u114 Z2798 114),Z3898⟩,⟨Z995,(R u101 Z1940 101),(R u121 Z3132 121),Z4000⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4099,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1228,Z2341,Z3437⟩,⟨(R u12 Z516 12),Z1536,Z2486,Z3719⟩,⟨Z807,(R u114 (R u100 Z1750 100) 114),Z2840,Z3941⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R Z3207 u122 122),Z4021⟩⟩,⟨⟨⟨Z334,Z4128,Z334,Z334⟩,(R u92 Z1328 92),(R Z2381 u106 106),Z3514⟩,⟨Z557,Z1559,(R (R Z2618 u49 49) u59 59),Z3789⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,(R Z2880 u64 64),Z3961⟩,⟨(R u85 Z1103 85),(R u100 Z2048 100),Z3291,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R u100 Z2054 100),Z3296⟩,⟨⟨(R Z352 u69 69),Z4134,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2387,Z3522⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1566,(R (R Z2641 u116 116) u123 123),Z3817⟩,⟨(R u114 Z922 114),(R u100 Z1853 100),Z2887,Z3966⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1159 85),(R (R Z2196 u41 41) u59 59),Z3317⟩,⟨⟨(R u65 Z437 65),Z4158,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1438 92),Z2415,Z3610⟩,⟨Z690,Z1597,Z2753,Z3866⟩,⟨Z969,Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3986⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4084,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1205,(R u101 Z2307 101),Z3351⟩,⟨(R u12 Z474 12),Z1504,Z2437,Z3665⟩,⟨Z756,(R u92 Z1650 92),Z2812,Z3903⟩,⟨(R Z1011 u28 28),(R u37 Z1960 37),(R u121 Z3150 121),Z4010⟩⟩,⟨⟨⟨Z247,(R Z4115 u106 106),Z247,Z247⟩,(R u121 Z1268 121),Z2348,Z3454⟩,⟨(R u12 Z521 12),Z1542,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3752⟩,⟨Z818,Z1782,Z2851,Z3946⟩,⟨(R u85 Z1065 85),Z2025,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4050,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,Z2061,Z3301⟩,⟨⟨(R Z379 u16 16),Z4139,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u92 Z1369 92),Z2391,Z3547⟩,⟨(R Z643 u5 5),Z1579,(R Z2646 u123 123),Z3826⟩,⟨(R u114 Z929 114),(R (R u100 Z1867 100) u116 116),(R Z2906 u116 116),Z3971⟩⟩,⟨⟨⟨Z87,Z4069,Z87,Z87⟩,(R u85 Z1170 85),(R Z2219 u123 123),Z3321⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1449 21),Z2420,Z3615⟩,⟨Z705,Z1601,(R u114 Z2790 114),Z3880⟩,⟨Z980,(R u37 Z1909 37),(R u58 (R u57 Z2952 57) 58),Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,(R u101 Z2320 101),Z3399⟩,⟨Z502,Z1515,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3689⟩,⟨Z772,(R u37 (R u1 Z1666 1) 37),Z2823,Z3909⟩,⟨(R u92 Z1017 92),(R u101 Z1985 101),Z3186,Z4014⟩⟩,⟨⟨⟨Z290,(R Z4120 u106 106),Z290,Z290⟩,(R u121 Z1280 121),Z2365,Z3491⟩,⟨Z532,Z1546,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3760⟩,⟨(R Z829 u76 76),(R u100 Z1796 100),Z2855,Z3952⟩,⟨Z1076,(R Z2034 u36 36),Z3245,Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,Z4055,Z35,Z35⟩,(R u21 Z1132 21),(R Z2112 u106 106),Z3305⟩,⟨⟨Z403,Z4150,Z403,Z403⟩,(R u92 Z1421 92),Z2399,Z3570⟩,⟨Z648,Z1586,Z2665,Z3832⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),(R Z2910 u116 116),Z3978⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4074,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1190,(R u100 Z2254 100),Z3326⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,(R u85 Z1484 85),Z2426,Z3619⟩,⟨Z720,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2794,Z3884⟩,⟨Z985,(R u101 Z1937 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4096,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1222,Z2332,Z3433⟩,⟨Z512,Z1530,Z2483,Z3710⟩,⟨Z776,(R u101 (R u65 Z1703 65) 101),Z2837,Z3916⟩,⟨(R u92 Z1029 92),(R u101 Z1996 101),Z3204,Z4018⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4124,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1309 u25 25) u28 28),Z2375,Z3509⟩,⟨Z554,Z1556,Z2613,Z3764⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1800 100),Z2866,Z3958⟩,⟨(R u21 Z1081 21),Z2045,(R Z3260 u123 123),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3309⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1429 92),Z2411,Z3578⟩,⟨(R Z665 u69 69),Z1591,(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨Z956,(R u101 Z1894 101),(R u121 Z2941 121),Z3982⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4078,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1199,(R (R Z2272 u76 76) u106 106),Z3335⟩,⟨(R u12 Z470 12),Z1496,Z2430,Z3649⟩,⟨Z724,(R u92 Z1637 92),Z2799,Z3899⟩,⟨Z999,(R u101 Z1941 101),(R u121 Z3137 121),Z4004⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4100,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1229,Z2342,Z3439⟩,⟨(R u12 Z517 12),Z1537,Z2487,Z3721⟩,⟨Z811,(R u100 Z1751 100),Z2841,Z3942⟩,⟨(R u85 Z1060 85),Z2009,(R Z3209 u122 122),(R Z4023 u106 106)⟩⟩,⟨⟨⟨Z335,Z4129,Z335,Z335⟩,(R Z1339 u122 122),Z2382,Z3515⟩,⟨Z558,Z1560,(R Z2619 u59 59),Z3792⟩,⟨Z883,(R u100 Z1845 100),(R Z2881 u64 64),Z3962⟩,⟨(R u85 Z1104 85),(R u100 Z2049 100),Z3292,Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

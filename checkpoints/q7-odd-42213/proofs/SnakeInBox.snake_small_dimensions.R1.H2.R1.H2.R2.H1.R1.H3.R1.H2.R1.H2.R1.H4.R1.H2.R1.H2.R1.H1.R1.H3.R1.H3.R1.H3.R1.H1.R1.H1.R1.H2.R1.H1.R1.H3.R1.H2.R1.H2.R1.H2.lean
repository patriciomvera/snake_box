import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2717196 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16845889723) (lf 141303419363561) (lf 9518817198302440767492)) (node (lf 10268876947) (lf 1859779) (lf 3350935) (lf 10268876947)) (node (lf 123708011454623) (lf 14094467220) (lf 125353990062096) (lf 123708011454623)) (node (lf 12819226791) (lf 1071984270166999206) (lf 105565330604086) (lf 12819226791))) (node (node (lf 10134560903) (lf 139101174472877) (lf 991285) (lf 10134560903)) (node (lf 47832447000599) (lf 963883583311200390) (lf 3350935) (lf 47832447000599)) (node (lf 125905424130181) (lf 14967070875) (lf 10201530392) (lf 125905424130181)) (node (lf 132503030849681) (lf 132506789388457) (lf 125357211287616) (lf 132503030849681))) (node (node (lf 92918464454789) (lf 106115691405495) (lf 139105000063164) (lf 92918464454789)) (node (lf 7895918115861830975622) (lf 14027432133) (lf 3473751) (lf 7895918115861830975622)) (node (lf 127005875298439) (lf 140202833862863) (lf 1376291) (lf 127005875298439)) (node (lf 837769598330101906) (lf 139104396091565) (lf 123159664394326) (lf 837769598330101906))) (node (node (lf 10035389090457605750792) (lf 9371810785588751483038) (lf 141304359002337) (lf 10035389090457605750792)) (node (lf 720662262378037388) (lf 6510223439) (lf 3342703) (lf 720662262378037388)) (node (lf 1925307) (lf 1053968771944571074) (lf 1376376) (lf 1925307)) (node (lf 855784546461073558) (lf 132507192058031) (lf 15301804132) (lf 855784546461073558)))) (node (node (node (lf 1204359) (lf 1548349) (lf 9445818464107209818288) (lf 1204359)) (node (lf 99516339658901) (lf 13758931077) (lf 3383707) (lf 99516339658901)) (node (lf 123708011454621) (lf 188022797295638) (lf 11275534360) (lf 123708011454621)) (node (lf 16040583343) (lf 1908841) (lf 123157516910646) (lf 16040583343))) (node (node (lf 11208417415) (lf 139100905971869) (lf 17114833147) (lf 11208417415)) (node (lf 87421443301523) (lf 1477237857751433224) (lf 3522881) (lf 87421443301523)) (node (lf 1026919682631049348) (lf 53332555702301) (lf 125354795368476) (lf 1026919682631049348)) (node (lf 106114751766673) (lf 1941739) (lf 12885884992) (lf 106114751766673))) (node (node (lf 86321394720901) (lf 106115691372703) (lf 210015244632126) (lf 86321394720901)) (node (lf 1677893641) (lf 13758931085) (lf 3375457) (lf 1677893641)) (node (lf 128104447385737) (lf 122609976598687) (lf 15301640227) (lf 128104447385737)) (node (lf 99517749035156) (lf 139104127393965) (lf 138552827412566) (lf 99517749035156))) (node (node (lf 7674638256168252850312) (lf 106115691421857) (lf 141304224686305) (lf 7674638256168252850312)) (node (lf 88521357615255) (lf 7584096337) (lf 3482023) (lf 88521357615255)) (node (lf 15906250925) (lf 1062977070778040516) (lf 105565196386356) (lf 15906250925)) (node (lf 4362526745) (lf 140203773452463) (lf 131956831289446) (lf 4362526745)))) (node (node (node (lf 10000343173) (lf 106115557187765) (lf 2056403) (lf 10000343173)) (node (lf 12147957909) (lf 5839118407) (lf 3375385) (lf 12147957909)) (node (lf 8264866511433774596240) (lf 14967038103) (lf 10201096216) (lf 8264866511433774596240)) (node (lf 35737416605713) (lf 8121032807) (lf 131953610063926) (lf 35737416605713))) (node (node (lf 1122313) (lf 35738356244535) (lf 17114816699) (lf 1122313)) (node (lf 100615582834823) (lf 1794253) (lf 3424585) (lf 100615582834823)) (node (lf 10846928735012479320070) (lf 69825498701915) (lf 100066161770526) (lf 10846928735012479320070)) (node (lf 132503030800529) (lf 1941613) (lf 15033983072) (lf 132503030800529))) (node (node (lf 918828892453707908) (lf 140200686117023) (lf 140204578824415) (lf 918828892453707908)) (node (lf 10805780617) (lf 14966989007) (lf 3514795) (lf 10805780617)) (node (lf 1044928033423917192) (lf 8265145767599913156766) (lf 12215189558) (lf 1044928033423917192)) (node (lf 4228309031) (lf 69826572574823) (lf 15772418144) (lf 4228309031))) (node (node (lf 14161191059) (lf 1153027620231151792) (lf 1157564758318907584) (lf 14161191059)) (node (lf 8191210140077751713934) (lf 132506252353743) (lf 3359103) (lf 8191210140077751713934)) (node (lf 15906218125) (lf 1062977070777794724) (lf 123157382692916) (lf 15906218125)) (node (lf 8120705077) (lf 9372026984762365821102) (lf 1925240) (lf 8120705077)))) (node (node (node (lf 13221601413) (lf 139100906021021) (lf 1728691) (lf 13221601413)) (node (lf 1237015) (lf 127008023109831) (lf 3326247) (lf 1237015)) (node (lf 95119098552453) (lf 1843415) (lf 125354526933016) (lf 95119098552453)) (node (lf 97318524493969) (lf 8121098345) (lf 12885450816) (lf 97318524493969))) (node (node (lf 84122371432583) (lf 69823350956063) (lf 141304224653501) (lf 84122371432583)) (node (lf 100615985488007) (lf 1794243) (lf 3293515) (lf 100615985488007)) (node (lf 100616656707719) (lf 69825498701903) (lf 125354929586206) (lf 100616656707719)) (node (lf 12148170899) (lf 139104396091621) (lf 983107) (lf 12148170899))) (node (node (lf 113810124972175) (lf 105015642808479) (lf 1153061709118423230) (lf 113810124972175)) (node (lf 102815008776339) (lf 13893165199) (lf 3424615) (lf 102815008776339)) (node (lf 1433773) (lf 193520556818512) (lf 14362673238) (lf 1433773)) (node (lf 104465887019174) (lf 110621361578709332567638062) (lf 126459138850916) (lf 104465887019174))) (node (node (lf 7748434236364146507923) (lf 1153027620096835744) (lf 3227907) (lf 7748434236364146507923)) (node (lf 88521357598865) (lf 1761491) (lf 3539327) (lf 88521357598865)) (node (lf 11879702695) (lf 1612345848116068390) (lf 131953475846196) (lf 11879702695)) (node (lf 12819341499) (lf 13577312605488510992464) (lf 139654083887216) (lf 12819341499))))) (node (node (node (node (lf 1106053) (lf 12550824091) (lf 141303419314385) (lf 1106053)) (node (lf 10537312403) (lf 1613893) (lf 3449251) (lf 10537312403)) (node (lf 88521223381137) (lf 1761367) (lf 9664659472) (lf 88521223381137)) (node (lf 11745419407) (lf 1044962122311188646) (lf 12214362166) (lf 11745419407))) (node (node (lf 11208302727) (lf 139101174472861) (lf 1024101) (lf 11208302727)) (node (lf 47832446984211) (lf 1035941177349128326) (lf 3375425) (lf 47832446984211)) (node (lf 125906229502117) (lf 16846119067) (lf 138548666662936) (lf 125906229502117)) (node (lf 106114751766697) (lf 131957033582820) (lf 126456722931776) (lf 106114751766697))) (node (node (lf 92919001325701) (lf 106115691405471) (lf 140754468831420) (lf 92919001325701)) (node (lf 7896026205551422750854) (lf 15906513101) (lf 3490135) (lf 7896026205551422750854)) (node (lf 1035927981531652230) (lf 140202699612375) (lf 12080021539) (lf 1035927981531652230)) (node (lf 1482805) (lf 139104127590605) (lf 125358687682646) (lf 1482805))) (node (node (lf 6493974569610265067656) (lf 1581121) (lf 141304359002305) (lf 6493974569610265067656)) (node (lf 846764701413179532) (lf 62128917192783) (lf 3375473) (lf 846764701413179532)) (node (lf 128655344124076) (lf 1876069) (lf 16912810108) (lf 128655344124076)) (node (lf 4362526773) (lf 140203907735727) (lf 138553766936676) (lf 4362526773)))) (node (node (node (lf 1597575) (lf 35738222026781) (lf 9445818464106941382832) (lf 1597575)) (node (lf 10537345173) (lf 15369543813) (lf 3178761) (lf 10537345173)) (node (lf 106113677861009) (lf 188022327394326) (lf 98966247473176) (lf 106113677861009)) (node (lf 16040452239) (lf 62129454243941) (lf 125356540198966) (lf 16040452239))) (node (node (lf 13355901063) (lf 139100905906333) (lf 16980599003) (lf 13355901063)) (node (lf 100615582834835) (lf 12175328519692063703106) (lf 3547567) (lf 100615582834835)) (node (lf 1368103) (lf 68725987057693) (lf 10469965852) (lf 1368103)) (node (lf 132504104607917) (lf 1958123) (lf 138551351017536) (lf 132504104607917))) (node (node (lf 95117487743109) (lf 140200686117047) (lf 210015244501054) (lf 95117487743109)) (node (lf 1261021641035644936) (lf 15906480269) (lf 3440993) (lf 1261021641035644936)) (node (lf 792726454291169416) (lf 140202699579551) (lf 983075) (lf 792726454291169416)) (node (lf 846776247694688404) (lf 8855504637150434525356) (lf 139652339056726) (lf 846776247694688404))) (node (node (lf 7674638256168252833928) (lf 141300197744801) (lf 141304224686273) (lf 7674638256168252833928)) (node (lf 7010483411371519295630) (lf 6510223377) (lf 3449251) (lf 7010483411371519295630)) (node (lf 12684992677) (lf 1062977070778040484) (lf 12080144436) (lf 12684992677)) (node (lf 8120705079) (lf 131407143362735) (lf 15436021862) (lf 8120705079)))) (node (node (node (lf 11074084997) (lf 139101174472891) (lf 2056371) (lf 11074084997)) (node (lf 12147990677) (lf 6912925767) (lf 3473689) (lf 12147990677)) (node (lf 319523) (lf 14430036119) (lf 13087473688) (lf 319523)) (node (lf 62125695672337) (lf 66528037642341) (lf 12214796342) (lf 62125695672337))) (node (node (lf 1140924421) (lf 69823350956091) (lf 9372081034554964132026) (lf 1140924421)) (node (lf 118209782161559) (lf 1925325) (lf 3457353) (lf 118209782161559)) (node (lf 100617059377319) (lf 53332690001999) (lf 105563719991326) (lf 100617059377319)) (node (lf 132504104607889) (lf 62129722662989) (lf 15301640259) (lf 132504104607889))) (node (node (lf 9961593105863934074886) (lf 105015911309471) (lf 140204578824383) (lf 9961593105863934074886)) (node (lf 720660063086346376) (lf 16040730831) (lf 3539297) (lf 720660063086346376)) (node (lf 1044931881915957384) (lf 1843297) (lf 12886278208) (lf 1044931881915957384)) (node (lf 4228309015) (lf 69826438291535) (lf 15033368672) (lf 4228309015))) (node (node (lf 10403111059) (lf 1153027620231151776) (lf 1157563658807279808) (lf 10403111059)) (node (lf 88521357631641) (lf 132505178595473) (lf 3383707) (lf 88521357631641)) (node (lf 1433647) (lf 1892455) (lf 125356405981236) (lf 1433647)) (node (lf 8120606745) (lf 9372022478413690945710) (lf 16913358972) (lf 8120606745)))) (node (node (node (lf 11074183301) (lf 106115557138605) (lf 137454121795762) (lf 11074183301)) (node (lf 30238650343447) (lf 118211393151111) (lf 3309867) (lf 30238650343447)) (node (lf 125905692598437) (lf 1761433) (lf 126454038577176) (lf 125905692598437)) (node (lf 132503030849705) (lf 132506789404901) (lf 13087801408) (lf 132503030849705))) (node (node (lf 92918464454791) (lf 69823216705591) (lf 140754468946156) (lf 92918464454791)) (node (lf 118208171532423) (lf 1053962173398220994) (lf 3342667) (lf 118208171532423)) (node (lf 127005875314855) (lf 69825498701855) (lf 126454441230366) (lf 127005875314855)) (node (lf 12550856883) (lf 132507057823949) (lf 1597560) (lf 12550856883))) (node (node (lf 96217938911367) (lf 140200551833775) (lf 1153061708313116862) (lf 96217938911367)) (node (lf 981886983952629915) (lf 16040845519) (lf 3457383) (lf 981886983952629915)) (node (lf 1532077) (lf 193520556802128) (lf 15033761888) (lf 1532077)) (node (lf 104465887019158) (lf 110621361574202983892762670) (lf 15301697636) (lf 104465887019158))) (node (node (lf 1220629) (lf 1614019) (lf 3252619) (lf 1220629)) (node (lf 106113677910169) (lf 1794259) (lf 98965710602256) (lf 106113677910169)) (node (lf 12819243183) (lf 13208364209916567142438) (lf 12080578612) (lf 12819243183)) (node (lf 12685107355) (lf 13577312605488510992432) (lf 16912449656) (lf 12685107355))))) (node (node (node (node (lf 1204357) (lf 16845856923) (lf 9445818464107210014896) (lf 1204357)) (node (lf 12147925139) (lf 6778560517) (lf 3514795) (lf 12147925139)) (node (lf 106113677893785) (lf 52232641372183) (lf 86871619387416) (lf 106113677893785)) (node (lf 16040452263) (lf 1071984270166769830) (lf 13087719478) (lf 16040452263))) (node (node (lf 13355786375) (lf 103915996946589) (lf 1024053) (lf 13355786375)) (node (lf 47832447049751) (lf 1477237857751449668) (lf 3440961) (lf 47832447049751)) (node (lf 125906229436549) (lf 1126021967331868826) (lf 139648178307096) (lf 125906229436549)) (node (lf 97318390276241) (lf 893035) (lf 15772155968) (lf 97318390276241))) (node (node (lf 92919001391241) (lf 140200686117051) (lf 2089087) (lf 92919001391241)) (node (lf 1253401) (lf 14027432077) (lf 3539287) (lf 1253401)) (node (lf 92919941079177) (lf 140202699612319) (lf 12214255651) (lf 92919941079177)) (node (lf 103366241173668) (lf 139104127590573) (lf 15772336214) (lf 103366241173668))) (node (node (lf 7674566190327676371080) (lf 4362592305) (lf 141304358904001) (lf 7674566190327676371080)) (node (lf 1302559) (lf 6510223437) (lf 3441009) (lf 1302559)) (node (lf 11879686309) (lf 13134568226422339960868) (lf 17047027838) (lf 11879686309)) (node (lf 3691421721) (lf 132507191861423) (lf 139653278580836) (lf 3691421721)))) (node (node (node (lf 1597587) (lf 35738221977629) (lf 9445818463007429755056) (lf 1597587)) (node (lf 99516071190661) (lf 1026932878448541828) (lf 3326223) (lf 99516071190661)) (node (lf 123708011454617) (lf 1540282755446259734) (lf 100065759117336) (lf 123708011454617)) (node (lf 8781505959783715618958) (lf 7047274597) (lf 126456051843126) (lf 8781505959783715618958))) (node (node (lf 13356032135) (lf 9298023808194401632412) (lf 16980598971) (lf 13356032135)) (node (lf 87421443301511) (lf 1695949) (lf 3375433) (lf 87421443301511)) (node (lf 56628540203047) (lf 1826911) (lf 139648446742556) (lf 56628540203047)) (node (lf 106114751733905) (lf 1925347) (lf 139650862661696) (lf 106114751733905))) (node (node (lf 112711552835717) (lf 106115691307167) (lf 1720444884026638398) (lf 112711552835717)) (node (lf 10805780631) (lf 1695823) (lf 3473761) (lf 10805780631)) (node (lf 1044931881915957412) (lf 140202699514015) (lf 16912449571) (lf 1044931881915957412)) (node (lf 103366241058964) (lf 9298240007368015970476) (lf 125359358771296) (lf 103366241058964))) (node (node (lf 10134659219) (lf 106115557105825) (lf 141304224555201) (lf 10134659219)) (node (lf 8191075032088930599054) (lf 7583965201) (lf 3219847) (lf 8191075032088930599054)) (node (lf 15906218149) (lf 1044961022799544484) (lf 13087703092) (lf 15906218149)) (node (lf 8120623129) (lf 140203773255855) (lf 139653412798566) (lf 8120623129)))) (node (node (node (lf 13221568645) (lf 103916399665309) (lf 1859795) (lf 13221568645)) (node (lf 12147925125) (lf 56630687948871) (lf 3522841) (lf 12147925125)) (node (lf 1351717) (lf 122609976533143) (lf 117657945423896) (lf 1351717)) (node (lf 62126769446929) (lf 7584161893) (lf 138550679928886) (lf 62126769446929))) (node (node (lf 1677860873) (lf 35738356211743) (lf 2072701) (lf 1677860873)) (node (lf 100615985488019) (lf 1695939) (lf 3195211) (lf 100615985488019)) (node (lf 96218610196615) (lf 69825498701911) (lf 117658348077086) (lf 96218610196615)) (node (lf 12282405043) (lf 62129722662957) (lf 15302418532) (lf 12282405043))) (node (node (lf 87420906365063) (lf 140200551866551) (lf 1153061709118554334) (lf 87420906365063)) (node (lf 87421711769747) (lf 14966972615) (lf 3391845) (lf 87421711769747)) (node (lf 1044931881915941000) (lf 1585320401457348688) (lf 1376323) (lf 1044931881915941000)) (node (lf 1396149973036613654) (lf 69826438291503) (lf 138553498501216) (lf 1396149973036613654))) (node (node (lf 14161207443) (lf 9445602264933595480224) (lf 3162371) (lf 14161207443)) (node (lf 88521357631633) (lf 132505178579089) (lf 3441023) (lf 88521357631633)) (node (lf 7449468967) (lf 1612349146718330950) (lf 126455917625396) (lf 7449468967)) (node (lf 8120705049) (lf 1974385) (lf 16107110512) (lf 8120705049)))) (node (node (node (lf 13221798021) (lf 106115557138589) (lf 1024121) (lf 13221798021)) (node (lf 47830836387863) (lf 127008023044231) (lf 3326251) (lf 47830836387863)) (node (lf 99517145063557) (lf 1843353) (lf 15771828248) (lf 99517145063557)) (node (lf 106114751783057) (lf 128108608659625) (lf 117660629778496) (lf 106114751783057))) (node (node (lf 92919001325703) (lf 69823216672815) (lf 1153060609606910140) (lf 92919001325703)) (node (lf 118209782210711) (lf 1679437) (lf 3359063) (lf 118209782210711)) (node (lf 127004935774343) (lf 69825364418591) (lf 10604183582) (lf 127004935774343)) (node (lf 12282388627) (lf 132507057823917) (lf 16912449603) (lf 12282388627))) (node (node (lf 113810124955783) (lf 140200551833759) (lf 1148555359906676926) (lf 113810124955783)) (node (lf 981886983818403986) (lf 16040714383) (lf 3506535) (lf 981886983818403986)) (node (lf 1532079) (lf 15101321377) (lf 15302197348) (lf 1532079)) (node (lf 100617260679318) (lf 140203907735783) (lf 15772450916) (lf 100617260679318))) (node (node (lf 29139004497941) (lf 1630403) (lf 3293443) (lf 29139004497941)) (node (lf 106113677910161) (lf 1728659) (lf 100065222246416) (lf 106113677910161)) (node (lf 11879702671) (lf 131407143297191) (lf 138550545711156) (lf 11879702671)) (node (lf 16845873339) (lf 13577312605488242360368) (lf 17046683768) (lf 16845873339))))) (node (node (node (node (lf 1597573) (lf 9224227824150620029082) (lf 8892402629997261095088) (lf 1597573)) (node (lf 86321931657349) (lf 15369609413) (lf 3547567) (lf 86321931657349)) (node (lf 106113677893777) (lf 188022797295686) (lf 10200834072) (lf 106113677893777)) (node (lf 12819226767) (lf 1071983720075411622) (lf 117659958689846) (lf 12819226767))) (node (node (lf 13355835527) (lf 139100905971885) (lf 827445) (lf 13355835527)) (node (lf 47832446984199) (lf 1477237857751449608) (lf 3506497) (lf 47832446984199)) (node (lf 1026915284316102788) (lf 53332555816989) (lf 98966515908636) (lf 1026915284316102788)) (node (lf 132503030833321) (lf 909419) (lf 131954281152576) (lf 132503030833321))) (node (node (lf 684626317392527492) (lf 106115691372719) (lf 210015244632158) (lf 684626317392527492)) (node (lf 1677910037) (lf 15906480325) (lf 3318163) (lf 1677910037)) (node (lf 97318121808009) (lf 140202699579599) (lf 12885426211) (lf 97318121808009)) (node (lf 103366241173652) (lf 130307497500845) (lf 14362280022) (lf 103366241173652))) (node (node (lf 7674638247921714299016) (lf 1441187619047702576) (lf 141304358772929) (lf 7674638247921714299016)) (node (lf 10551960982613777367054) (lf 62128917192781) (lf 3457393) (lf 10551960982613777367054)) (node (lf 12685025453) (lf 130307497435301) (lf 100067638165556) (lf 12685025453)) (node (lf 8120623157) (lf 140203773452495) (lf 15435915366) (lf 8120623157)))) (node (node (node (lf 106662426886276) (lf 35738221912093) (lf 2056419) (lf 106662426886276)) (node (lf 10268876933) (lf 1630279) (lf 3522833) (lf 10268876933)) (node (lf 123708011454609) (lf 14967038151) (lf 105563317338136) (lf 123708011454609)) (node (lf 1450033) (lf 7584161895) (lf 15772074038) (lf 1450033))) (node (node (lf 7305658333200028598407) (lf 1564735) (lf 17114816731) (lf 7305658333200028598407)) (node (lf 100615985504407) (lf 1679555) (lf 3408201) (lf 100615985504407)) (node (lf 56628540137479) (lf 53332690034775) (lf 98966650126366) (lf 56628540137479)) (node (lf 132504104607913) (lf 2056427) (lf 14362894422) (lf 132504104607913))) (node (node (lf 918828891648401540) (lf 140200686117039) (lf 141304358756543) (lf 918828891648401540)) (node (lf 10268893321) (lf 14027448519) (lf 3490145) (lf 10268893321)) (node (lf 8560081976655523119240) (lf 9371954918371161194702) (lf 12080971828) (lf 8560081976655523119240)) (node (lf 1499191) (lf 1957999) (lf 126458870415456) (lf 1499191))) (node (node (lf 12013707411) (lf 869299194305052832) (lf 1157564759124345056) (lf 12013707411)) (node (lf 8191210140627843072142) (lf 62128917192721) (lf 3416479) (lf 8191210140627843072142)) (node (lf 15906349229) (lf 1062975421309026468) (lf 117659824472116) (lf 15906349229)) (node (lf 4362510361) (lf 8855513644349823500462) (lf 983147) (lf 4362510361)))) (node (node (node (lf 11074117765) (lf 139100906021045) (lf 1859763) (lf 11074117765)) (node (lf 6641530511650192507012) (lf 56630687883271) (lf 3522847) (lf 6641530511650192507012)) (node (lf 99517413531813) (lf 999917328870719638) (lf 123155503644696) (lf 99517413531813)) (node (lf 106114751783081) (lf 8121032805) (lf 139650191573046) (lf 106114751783081))) (node (node (lf 9739988966106397196292) (lf 69823350956087) (lf 139105067180221) (lf 9739988966106397196292)) (node (lf 118209782145171) (lf 1794255) (lf 3244363) (lf 118209782145171)) (node (lf 127005338443943) (lf 53332690001951) (lf 123155906297886) (lf 127005338443943)) (node (lf 12550840499) (lf 68727060930637) (lf 16107724912) (lf 12550840499))) (node (node (lf 96217938927759) (lf 140200551866527) (lf 1153061709118554302) (lf 96217938927759)) (node (lf 120407194837147) (lf 16040714439) (lf 3359079) (lf 120407194837147)) (node (lf 10994736881380318609442) (lf 193520556818524) (lf 1597608) (lf 10994736881380318609442)) (node (lf 105015642742935) (lf 110620845065368920025317422) (lf 139653010145376) (lf 105015642742935))) (node (node (lf 12013756563) (lf 1153027620231053472) (lf 3187075) (lf 12013756563)) (node (lf 106113677910173) (lf 1080987069898670284) (lf 3506559) (lf 106113677910173)) (node (lf 7449468943) (lf 1612349146718330918) (lf 15772057652) (lf 7449468943)) (node (lf 1531963) (lf 62129856913489) (lf 138554572243056) (lf 1531963)))) (node (node (node (lf 7231862348606289805445) (lf 139101174472885) (lf 991333) (lf 7231862348606289805445)) (node (lf 47830433718279) (lf 1035945575865442498) (lf 3359031) (lf 47830433718279)) (node (lf 125906229469349) (lf 15034138776) (lf 131951596797976) (lf 125906229469349)) (node (lf 132504104607919) (lf 132506789404841) (lf 123158187999296) (lf 132504104607919))) (node (node (lf 84122371432581) (lf 69823216672799) (lf 140754468946108) (lf 84122371432581)) (node (lf 118209782145159) (lf 6241787981) (lf 3424599) (lf 118209782145159)) (node (lf 127005875364007) (lf 140202833862875) (lf 139648580960286) (lf 127005875364007)) (node (lf 12550824083) (lf 139104396091597) (lf 16913031292) (lf 12550824083))) (node (node (lf 927837191354310790) (lf 140200551768223) (lf 141304359002353) (lf 927837191354310790)) (node (lf 981886983952621714) (lf 1712209) (lf 3211631) (lf 981886983952621714)) (node (lf 1925295) (lf 15504023779) (lf 1925288) (lf 1925295)) (node (lf 104465886920854) (lf 132507192058063) (lf 131956697071716) (lf 104465886920854))) (node (node (lf 99516071190675) (lf 1728707) (lf 3326211) (lf 99516071190675)) (node (lf 123705863954577) (lf 14161584277) (lf 13087408144) (lf 123705863954577)) (node (lf 16040468655) (lf 1071984270166999238) (lf 139650057355316) (lf 16040468655)) (node (lf 12819325083) (lf 13577312604388730732592) (lf 139654889193596) (lf 12819325083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc1a300c1eb0aa1 0x82422046038526 0x181e0da81da8c0b 0x58a304c23f0895) (w 0x1352122c245049e 0xb2402744d589de 0xb2627984bc809f 0xe02277c33b0c11)) (q (w 0xf442244609882e 0x47c08b83ca8c17 0x106417f82c70396 0x38c0fd80de8c1b) (w 0xb2424840df81c2 0x13d422540e18612 0x10ea0fdc4bf0906 0x13cc27844838852))) (q (q (w 0x18460fd83088c1f 0x15ca309c0a5067a 0x18562bc857d0772 0x185e121824d02c5) (w 0x18662148463087d 0x174c29e81010b51 0x16841dc84828c37 0x3ec29b461d8b4e)) (q (w 0x10a421f4537821a 0x188610f86188c3f 0x143c311c5230a4a 0x189e27984c88c4b) (w 0x18ae1ac862989e2 0xd62316c4c906b1 0x129e2538485099e 0x17ec2fe84630b51)))) (q (q (q (w 0x136c27484c08c5f 0x18ce12e81de8c63 0x12f231ac25d03b5 0x12f418346378c4e) (w 0x18dc18346398912 0x18f609d83828c77 0x99a267c4d1099d 0x121427b44a7894e)) (q (w 0x18fe315844a890b 0x58a320c4290879 0x190e08b811f0bba 0x58a322c4610c3d) (w 0x6bc13c46478346 0x192e048854e8c93 0x159a326c4f309c5 0x2442bd464f8122))) (q (q (w 0x194e1dc84428ca3 0x15e232ac0910afd 0x131c25c46578122 0x12e60ab82ab0936) (w 0x71a32cc13903b9 0x9c232dc0850372 0x87c21f465d835e 0x3ec12882768cbf)) (q (w 0x55c240849c8cc3 0x198e09c81de893b 0x8a421f46658492 0x19a621681628ccf) (w 0x58a335c1b5038d 0x16ec007466d82ca 0x147c1c985188b77 0x19c609981de8cdf))))) (q (q (q (q (w 0xc02339c25502c5 0x13cc26b46758832 0x55e24d815689af 0xfca24dc64d09e1) (w 0x12f418444f185ae 0x12f626484898912 0x193619a84f386b2 0x19de082822304f1)) (q (w 0x19e60c0817904dd 0x3ac16a8321069d 0x13ac25f434f81de 0xc1c33dc4f5097f) (w 0x19fe27584b08cfb 0x1a0e15386818996 0x10a422a468586b2 0x1a2605285048d0f))) (q (q (w 0x58a345c2e90c59 0x19d40e4468d844e 0x1a3610b868c8ceb 0x7541ac8627093d) (w 0x7220eac235066e 0xcd41834235836a 0x35e06b8324893f 0x86610c822b02c5)) (q (w 0x18fa313c6290895 0x11fa31fc2390676 0x6e403c447f8902 0x94c0b581628903) (w 0x6d430381c9038e 0x1a460dd841a8d1f 0xcec27b84cf06a9 0x1344261435589de)))) (q (q (q (w 0x13be0dd816289a3 0xd5a349c2e906b1 0x10c40b146958c76 0x121e24384948d2f) (w 0x224ac2ef06b1 0x9c223cc47b08f2 0x76a23dc18102f2 0x71234cc13f09de)) (q (w 0xbac27d469b836a 0x1a7e09b81628d3b 0xd6a350c1230d35 0x6fc20d46a38d02) (w 0x12dc15546a58862 0x1a9e1088162896f 0x896112821502c5 0x1334273c4e909cd))) (q (q (w 0x1aae1ad83ff0d53 0x35e217834501ad 0x12ca356c16b038d 0x702249c49309d2) (w 0x124071407780ee 0x1abe1e2836a8967 0x11d623b84750001 0x11de2618485088d)) (q (w 0x9ba242c3af0d2d 0x10a422b44c381fa 0x1ac604e85308d2f 0x1172359c28b06d9) (w 0x18dc1ac46b584ba 0x6f420d46b7861a 0x35403c46b985fa 0xba435b40798106)))))) (q (q (q (q (q (w 0x35602280688107 0x106a309c23f0c25 0x99a102c2050406 0x86c35346bb832a) (w 0x3560d880d48d4f 0x1af619e82390895 0x9dc139819d0d4d 0x9e40d482448d7f)) (q (w 0x5940e246c184e6 0x5960b4843d0826 0x1a2361c2ed054d 0xf4422346c580ae) (w 0x1b2627584f48d8f 0x302365c35f0705 0x58a366c0050006 0x2dc2dd46cf87d2))) (q (q (w 0x87c2f986a68da3 0xdec318830a8da7 0x6dc09381c48dab 0x124c065412782b6) (w 0xb5c1f8415b854e 0x1b5e1af83808927 0x1362272c4eb09c9 0x13a426d46c98d92)) (q (w 0xf3c147838689b7 0x1b66015838689d3 0x9da258c4e50961 0x86c353861702f2) (w 0x9e40d4861689cb 0x15c0c646db84e6 0x1a9c2728617033a 0x71a272c6db0436)))) (q (q (q (w 0x6ac0b146dd8826 0x9cc13c8241048e 0x1b86236843e8dbf 0xc22371c24102c5) (w 0xee421e467b8cf6 0x19b60bd866c8dcb 0x19b2373c0250705 0x9e40e381cd036e)) (q (w 0x5600a836c8dd3 0xaa2375c4170389 0x105c0e446ed85da 0x1bc616580508ddf) (w 0xdea23fc47f0001 0x7e4130437b8526 0x19ce12d867284c3 0x762379c1250391))) (q (q (w 0x96c22b86f5830a 0x6040ee46f78852 0xa9a37cc1b50c0e 0xbb41e883fd0962) (w 0x181c37c82608963 0x1ab635681c884c3 0x3ba254c4ab0951 0x60e12c81df0306)) (q (w 0xde237dc6730c0d 0x19ec35e43798526 0x1a3c130467b867a 0x9860da81c70df2) (w 0x1a3e1e882930da9 0x1b560da86f70d19 0x1bde080861704ed 0x58a26cc4eb09b1))))) (q (q (q (q (w 0x14ba275c2210426 0x9240ef46fd867a 0x125e25584968dff 0x1c060da80af0c69) (w 0x1ba420983a90879 0x1ba610f8273038e 0x10ca00cc019009d 0xeac1f9404f875e)) (q (w 0xfbe1d583ee875f 0xa8a14fc27d053d 0xa041b042a384fa 0xa8613e82a086c3) (w 0xfc2146c27b0519 0xea41e543f18756 0xf361d483cc8797 0x1da1f9c3ab09e1))) (q (q (w 0xeac24940778406 0x44e08981308407 0xf6a098c3a707b1 0xe9c1eb43d9874e) (w 0xf6e05c866487af 0x5921bcc38d06f1 0x3f436d4165844e 0xea61d4860c8867)) (q (w 0x1392249c38f0d1d 0xe3c25844e581fa 0x623e80008963 0xaaa23ec4b50555) (w 0x12ac24742ab8976 0x11f6276847c891f 0x1232000c4c70001 0x128424c448d8942)))) (q (q (q (w 0xad615a800e8933 0x3a13fc27f001d 0x9f4007427b84f6 0xa06140800e84fb) (w 0x3a157c2af001d 0x155c00742b98572 0x12ae2da800e8943 0x3a25ac59b001d)) (q (w 0x16dc00744bb8b7e 0x13b62d7800e898f 0x3a278c585001d 0x16c400745138a26) (w 0x15b62b6800e8aaf 0xaea007c4ff001d 0x1c15d400d801a 0x2e00582ba800f))) (q (q (w 0x75215dc69903bd 0x342dd41d5814a 0x13fe2f880070016 0x161605880ab0b75) (w 0xf2c2cdc16f087d 0x1ab411681c68b5f 0x7222d8c4130862 0x16de08f85b58372)) (q (w 0x159a2dfc67303b5 0x15d2306c1eb03e2 0xf442ba46658526 0x4740e4468f8af2) (w 0x17e236dc1b50d33 0x1642381c5e50726 0x162a1c9c58b0726 0x16bc21d4705872e))))))) (q (q (q (q (q (q (w 0x1c1e20f85e28b5f 0x10842b94709883a 0xe5c2b9470b883e 0x2c405584a08e1b) (w 0x18161d886048e1f 0x9cc0ce81a90dc5 0x91c13b41a984f2 0x6a4275819d0dc7)) (q (w 0x5ec0c380628353 0x1c4e00d81c48e23 0xaa2093c127036e 0x5a433446a38d46) (w 0x1162334c443087e 0x49c0e347158852 0xb9c1554127836e 0x104c22042e385c6))) (q (q (w 0x1c5e314835685cf 0x2f438cc24903b5 0x164c29e81b50e37 0x1c7e19883568e3b) (w 0x10fa390c34309fd 0xc9c38f4723885a 0x1c961e883748e3f 0x1c005800d0969)) (q (w 0x1ca623187148e4f 0x1246225860f0921 0x1a32368c0bf0da1 0x19aa395c3ab030a) (w 0x87c34d472d843e 0x1cc6209843e8e5f 0xc02399c21f0396 0x7413d473585f2)))) (q (q (q (w 0x3400584aa8e6f 0x16943934739800e 0x89c1e086408e4f 0x187e22f861e8e77) (w 0xe021ebc4e107ad 0x13b2270c3e1027e 0x171400680070016 0xd6434082a889db)) (q (w 0x1a0617c83168b8b 0x1102341c68306b5 0x1234029473d885a 0x10b421e405381ce) (w 0x123638b844a81cf 0x139435f81890d4d 0x58a219c0fd0866 0x9120d5c1ab033e))) (q (q (w 0x104c0e444e58e76 0x87610e81cc8e2f 0xd8239dc08504f9 0x1c4c0e34361875a) (w 0xefe1df8482875b 0x1c4e0498225038d 0xa3239fc09b0a69 0x137c0984741858e)) (q (w 0x1d1609981d88e87 0xac16a83150541 0xc56052830885ab 0x15723a3c2eb06b1) (w 0x10742b14749883e 0x1d3623686e88e97 0x71a3a7c41d0ac1 0xcf418447518c96))))) (q (q (q (q (w 0x1d5619683068ea7 0x1b8a3abc3b90875 0x1b7c10984eb0356 0x130426d83748dbf) (w 0x1d6e16782a08eb3 0x1b9a258c2930961 0x1d3c2b146e78046 0x13ce17484f28ebb)) (q (w 0xdda3afc4bd06ad 0x136622684f509b2 0x1b7a3b0c4630d2d 0xb2430146df88d6) (w 0xc240e9844a8ec7 0xffa3b2c2c90c1e 0xbbc355476785de 0x1bcc38742ef832a))) (q (q (w 0xa4c35b46ab836a 0x1132387c2e9066e 0x1aa41ad476987a2 0xf14220476b87fa) (w 0x1dbe210854e8edb 0x10842a7864b0e59 0x1d2a3b8c75d0ac2 0x48c1b54773843e)) (q (w 0x1d942644775877a 0x1de610f875c8eef 0x153c3bdc1e70ac1 0x1de63b885510ef2) (w 0x1dc63b8877b0aa1 0xc0400e83670e81 0x71c20984190882 0x70c325801d839a)))) (q (q (q (w 0xd9e3bc874f0ac6 0xd9e1b387710a9d 0x18042a781b50ea1 0xd9c2a9856103e2) (w 0x1d463bb83588e9f 0x1d223b8c33706b1 0x192c34686f90d56 0x15840f886010a9e)) (q (w 0x1d3c1b385530abe 0xfc06943678eba 0x62437a403f810e 0x13dc26786928c03) (w 0x14240fa85608c97 0xa4c18646ab86ce 0x1d3e11186188deb 0x76403680290941))) (q (q (w 0x1d223aec1b503b6 0x91c12081630246 0x1cb439783ad0eba 0x6d435585530abe) (w 0x7cc2a781ed0aa2 0x15843a583670a12 0x15840f9854f0ee6 0x1aac2a983670a12)) (q (w 0x5a60b4827086cf 0xfe2284c7590619 0x3dc06e449b8936 0x12c207bc0f101de) (w 0xb2418544b1806a 0x154e149830a8aa3 0x1122070c0e10195 0x43c0d446ab8d92)))))) (q (q (q (q (q (w 0xc2e050830a8353 0x7ea3acc35f0835 0x7320fdc335046e 0xd0422d475d823e) (w 0x1dce11184428683 0xf1421482210879 0x3e402280d28eef 0x1dee05d83168ef3)) (q (w 0x54a3bec3b906d5 0xa6c18b477f807a 0x1e0630b826e8537 0x16f42d9821f0eb9) (w 0x160a2dec41d083e 0x6bc206478383da 0x39e1dc80e68f0b 0xdb23c3c1710799))) (q (q (w 0x11b432f478986be 0x65417683fc8f17 0x1e3e0b783cc8f1b 0x11323c8c67f0949) (w 0x1e0c2dc47938c56 0x1e561f284048f07 0x15ac3c180910a21 0x16f42dc858303ce)) (q (w 0x79c2aa85990ad6 0x160e2dc858303d6 0x10ea2ccc07f0b6d 0x16de21483b908be) (w 0x7722dec4610905 0x2440e447838276 0x1e660da811f0f2f 0x107c2b585b30aaa)))) (q (q (q (w 0x19022aac5830842 0x15542dc416982d2 0x36606c82068aab 0xfc22b5c11f0469) (w 0x6dc0e245b382fe 0x65c3234641823e 0x4dc0cd81528c8f 0x1e761ee83848f37)) (q (w 0x1e7e11d823d0971 0x1cf23d0c35f0c79 0x144a39ec1630432 0x1474003800b001a) (w 0xbf404284808f47 0x7fe0ff80dc8903 0x17a61c883990bd1 0x58a34bc6730d2d))) (q (q (w 0x10fc21d816f03f2 0x6c008814a8f4b 0x3b60ff80ec8023 0x1e820ffc3c706dd) (w 0xb741f743c7873a 0xcd418447a18316 0x1ea607c80d28f4f 0x1af2185c4d10615)) (q (w 0x18c418647ab8c1e 0x762318c29306f2 0x91c3a247ad8276 0x1a6604a86988f5f) (w 0x152a32cc0bf0cb1 0x107c2a447b1883a 0x1ec42a6872f023e 0x7d428347b38a96))))) (q (q (q (q (w 0x107c2a4811f0f2e 0x1ecc2a3854b036a 0x27433d47b38a82 0x4e403980c08cf7) (w 0x1b5e09f86d680e7 0x13723dac4190391 0x48c357430b8616 0x1ede07d827289bb)) (q (w 0x1d723dcc2df06b1 0x141c20f85490122 0x1ecc2a2854103da 0x152c0f58547043e) (w 0x111a283c7b30a8a 0xcac1ad4541866a 0x151e04c83168a8b 0x19022a4c0fb0f01))) (q (q (w 0x1ec42a647818422 0x104418045078a0e 0x2840fd87a68a9b 0x1e9e0cc86c483f7) (w 0x141c2a184210a95 0x150e36486c68a0f 0x1e1a288c5550a21 0x118c3bb42cb8596)) (q (w 0x15561cf879a8a97 0x16c2364c38b0e49 0x119427245b18852 0x6a623681a889cb) (w 0x199a392c1170e5d 0x199e04982290dba 0xdd23bbc2c70885 0x177439c47878526)))) (q (q (q (w 0xf0411384428e73 0x1ec620f85e48f37 0x37239dc0950e75 0x37607780f101e6) (w 0x1782078c7090bf5 0x87c07884230e12 0x1ece20e85f081e3 0x1eee08e80f10399)) (q (w 0xdbc00f83a10595 0x87c3dd828b0d66 0x10c08e81cd0dde 0x9ec18042cb8122) (w 0x1ef614683008f77 0x172e19d83370b95 0x172c29a83350a7d 0x14fe21185e08a6b))) (q (q (w 0x108c32145cb8bf6 0xe641cb85de8f7f 0x1ece3d986d28f83 0xa40a581970c8e) (w 0x47c0e484190f76 0x24406780f10b32 0x1a9a067c2110596 0x52c09a86a78f66)) (q (w 0x1eec01e80d304da 0x166408f81c90832 0x33e06782cb0122 0xba1aac2eb06a9) (w 0xac43de47b3853e 0x33c078435186a2 0x12ac20f85ba819f 0x6e43ae877f01e3)))))))) (q (q (q (q (q (q (q (w 0x12ae0cb8091038e 0x6e43ae813501e1 0x1172078c091038e 0x2943af47c387d2) (w 0x107c2c585c30a72 0x164c18a85c68f8b 0x132416487c50a7a 0x62436c47c586ae)) (q (w 0x30e069826f0186 0x11041a887c308dd 0xc0414682c7055a 0xe8c2a480c304d6) (w 0x65c07884ab0292 0x1d7418d82cb02be 0x106420b84130cd6 0x73408b81c70372))) (q (q (w 0x17c2061c091019e 0x58c32180f1883e 0x45c0e381b70186 0x30e04880cf039a) (w 0x65c32387bf0be5 0x9ae0e682790dd2 0x17ea146c2b30f79 0x197c384852b0656)) (q (w 0x9c412285350f8a 0x41407d828d0c8e 0x104c3ae82cb04d6 0x45c0e381b70832) (w 0x244067866b039a 0x1772061c0c30636 0x244067875d01e2 0x354201815281e3)))) (q (q (q (w 0xd542fe426b808a 0xa3629e85930a06 0x71c20c875d0f79 0xbac35b42b38122) (w 0x171c2f585030526 0x155406980990e12 0x9ac15982af007a 0x1d741378679030e)) (q (w 0x6bc04881c70372 0xc6c232853508d6 0xa34195852a84d7 0x41408587090bf6) (w 0xb2c235846504d6 0x6dc0b1866b0eba 0x6bc0788549038e 0x2440e681170186))) (q (q (w 0xab43de4105819e 0x15543dd802f053e 0x11ec06680d1030e 0x58c082864904e2) (w 0x45c06181af01e2 0x73420c81b9036e 0x244067875d038e 0x1732061c31b0596)) (q (w 0x2943a940cd883e 0x1d7406685d2819f 0x1752068c0c30122 0x34410f80f1883a) (w 0x17ea061c0c30ba6 0xeac36740d18846 0x18ac3634105870e 0xa3620a830084d7))))) (q (q (q (q (w 0xace1ac82bf06ad 0x11fa15fc50708e9 0x141c23c42cb8a0e 0x6283800086a3) (w 0x12720abc50702ad 0x141c25c43558a0e 0x100e283879e8757 0x1056290831b0b8d)) (q (w 0x119611c833b0895 0xe0223ac60903b9 0x11e61af813b073a 0x101c02882dd00cd) (w 0xab615683b90e7a 0x4a223dc4250bf5 0xebc20342ad855a 0x46c09083b9055a))) (q (q (w 0x4cc23d84270bc2 0x1140aa81530276 0x1d1c17485030bea 0x11140e1835905be) (w 0x63c27b84cf0676 0x164c2f8836704ce 0x7bc0f8852103c6 0x8e423284f90952)) (q (w 0xe8417485f48473 0x109e21385e0855b 0xd9c11c8359055a 0x119427b84cf03e2) (w 0xe2c26c42398676 0x107c28c42ad87a2 0x54c009814c88cb 0x5c40b780e28027)))) (q (q (q (w 0x127634f838488ff 0x12ae09e829d0705 0x12de199832f096d 0x76c25cc13309dd) (w 0x12e42df44cf83be 0x19cc22e44b983be 0x13be21085f089b3 0xdfa27cc0250541)) (q (w 0x1dea283c381005a 0xa4c1524549853a 0x18ae05781de8bbb 0xa8a324c1b50f2d) (w 0x192c2a04679805a 0x71a2a0c33507a2 0xcec135464b8122 0xed41d983aa8d9f))) (q (q (w 0xa4c33e86c68757 0x1b6601382a2876b 0x1ba619c83d3088d 0xbf40de80b500f1) (w 0x1cf601582a080f3 0x15dc397841f0c85 0x57c0fa81f30b4a 0x14742f8855f02c2)) (q (w 0x183c36345f38be6 0x17cc0f6858e8d8f 0x17c420e851d0be2 0x17ce12482768a3b) (w 0x1dca3a9c31d0a39 0x1d4c2e8475d88da 0x157c06185a48ba3 0x1e5a2afc58f03d6)))))) (q (q (q (q (q (w 0x6d41b3841f0c86 0x17c428e816102be 0x15dc2af84ef0aee 0x17c41a9851d09de) (w 0x9418b415f8ba2 0x13be128872882c3 0x14762ca86210b2d 0x157e10f846d04f1)) (q (w 0xe0a2bbc6230a15 0x91c0b1458f8282 0x16960af81db0482 0x1a5a2e8c055005d) (w 0x57c33945f182be 0x187630e85aa8c47 0x15cc2be85b70af1 0x92c39446438afe))) (q (q (w 0x1a5e23685d68ce7 0x1ca623184610b3d 0x1a5e39486970b59 0x159a394c24b08b1) (w 0x1cbc2b8451d8a3a 0x1d4e2ea85890b3e 0x2ac3bdc0b10975 0x6d437986ad0df6)) (q (w 0x148c2f185950bfe 0x1ca22ffc15f0afa 0x15fc2b385690852 0x1ca620783688df7) (w 0x15fc2b484630df5 0x9160af82448df7 0x185a0b1c15f02c5 0x57c15d461782be)))) (q (q (q (w 0x8660af82188577 0x19b2112c15f0449 0x57c37b466d82be 0x13ae0af84ea8def) (w 0x982346c15f0d19 0x57c36a426182be 0x1afe0af86be8dab 0x1a2dfc15f0b7d)) (q (w 0x57c360400782be 0x19a60af86688d83 0x32005c15f0015 0x57c389400d82be) (w 0x10ce0af84328e27 0x13920d5c15f0355 0x57c36f44e582be 0x6a60af81a88dbf))) (q (q (w 0x191a3cbc15f0f49 0x57c267464782be 0x13660af84d8899f 0x1a7a24ec15f0939) (w 0x57c25c469f82be 0x15a4277857e82bf 0x40428244b98a5e 0x77a277c5370a2e)) (q (w 0x180426c45378172 0x1e7e10d824489b3 0x9cc13c81a30489 0x46c1de836a8f4b) (w 0x18d42098458877b 0x191a3ddc0af04ba 0x19843d287bd8426 0x1e96231852f01f6))))) (q (q (q (q (w 0x9da272c4e50cb9 0x118c27247bf8c8e 0x65c33444e5843e 0x191a2afc21f0abe) (w 0x1f1613c82730482 0x84c27586470dc5 0x97c0b146e38f8a 0x17407680ee8f8f)) (q (w 0x3a4039405d815a 0x58c0dd820703b2 0xe743c4407382be 0xe841dc837081d3) (w 0x57e21484d881db 0x1432103c25f0f85 0x3a21b8c1f503d6 0x188c3a240e9823e))) (q (q (w 0x1d1602b806289b3 0x1e2614783c70cc9 0x198a3e1c25b0f2d 0x69c0b146638162) (w 0xadc06e47c98336 0x14c206ec7a107de 0x47c34d47a18202 0x96412981628f97)) (q (w 0x9661e385ec84a7 0x1ca2f9c7bd0be5 0x92c13881970346 0x4d402d802e80e7) (w 0x15c42b585cc805f 0x14042cc800e8f7b 0x3e01e80450086 0x16523e6c1bd0ad9)))) (q (q (q (w 0xf4017477b8ef6 0x1f3e010814a805f 0x58a3e8c1bd0f05 0x6d43c142418482) (w 0x1e0c20b863c8fa7 0x1e863d085888fab 0x14da2afc46d0abd 0x17cc3e245378272)) (q (w 0x87c36e865e8be7 0x11b408085f28dbb 0x1f160d186168be7 0x1bda3dbc7b704f2) (w 0x88410986f78c8e 0x90612382408faf 0x1f6609a803d0295 0x52c0a983a10251))) (q (q (w 0x18541d084048fb7 0x16223eec5790ae6 0x80c23c47bd8f7a 0xe7c3ea47df878e) (w 0xe841dc87288fab 0x4a40a647298eae 0x2d42dd47e18026 0x80c1c047e38172)) (q (w 0xff635483fc8fcb 0x6d435685a504c1 0x1ebe3d786a68b4b 0x1eba060c7cf0181) (w 0x13e40a947af836a 0x19f633e86bc8f9f 0x16ea3f3c11b0d5d 0x102a3f4c0a9015a))))))) (q (q (q (q (q (q (w 0xd1427f475b8eb6 0x13fe01185ba868b 0x17aa3f5c4690ead 0xdaa249c12b0926) (w 0x58a3f6c3b90742 0x1a3432086eb0d5e 0x19060a8815502f2 0x7322a9c6370aa5)) (q (w 0x189a112c089044a 0x47c3204637846e 0x6dc08b81628c83 0x11723f7c1c7039a) (w 0xf414047f187da 0xe8432087ed0086 0xd123f9c11f0b32 0x1f243e74345869a))) (q (q (w 0x1f540dd860905ae 0x131a3e7c13b0f06 0xf9c15044c7807a 0x133e12984ce8fab) (w 0x50a355c6ab06ed 0x2e425d414382f2 0x61c13b40b5816a 0x1d9e0ca876682f3)) (q (w 0x88410986170f7d 0x17f23dbc0fb0f6e 0x1efe196833d0ce6 0x6bc1e0824104e1) (w 0x1b8c21480728feb 0x6541fe849480e7 0x2a405684b4892b 0xfe435483588153)))) (q (q (q (w 0x9e43e282728d53 0x1f5e08087d70f8b 0xa823e2c1010f89 0x152c1224027804e) (w 0x1c523fbc4590a97 0x1fe6214845705b6 0x185a3fdc06d03b9 0x10f621e82710782)) (q (w 0x1ff62f083950be9 0x1d823ffc64702a5 0xfa41c0476187d2 0x191c34f814c9003) (w 0xd7c3c0811f0fce 0x14643bf82a08f03 0x101424e83b9059e 0x6bc27583e10816))) (q (q (w 0xb3e10982210d3e 0x1b5a1f7c17f07dd 0x1f941c1477f82fe 0x200e12081d88fcb) (w 0x20160da813b0e4a 0x13ac11082450ec1 0x1c9639282408ec3 0x1e82023c021008d)) (q (w 0x14e23d0c0a1013a 0x1f822e6c5cd0be6 0x17cc29747e18266 0x39e07381aa900f) (w 0x20060b1869f1001 0x58c34f83eb0701 0x2026215842d0e4e 0x110c1e0c3c102c5))))) (q (q (q (q (w 0x10fc207842d09c2 0x6860d086c49017 0x86411583e30be1 0x95e12b87c687c7) (w 0x1a62259c0870965 0x117c1f145f1836a 0x26004805c87c7 0xeaa02ec15902bd)) (q (w 0x11ac3fa415f874a 0xeae1ce8780874b 0x1f3a039c46300e5 0x103c4044699873e) (w 0x8a4049801c8d8b 0x8a61c68786803b 0x1f5a004c2b70011 0x10b41e0478188da))) (q (q (w 0x133a1e0c43f0886 0x47c3f640b98172 0x1a6416b873c899f 0x1fc234cc479078e) (w 0x1fba1a6c34d04be 0xe5c2ae473d8d1a 0x1f1e20b81da8abb 0xf3c0f0822f0899)) (q (w 0x2641c18385082e 0x183c24f8309051e 0x142a3e7c3350592 0x2bc3e347d783ea) (w 0x1a3439181628f8f 0xe5c1c885d88e47 0x155427c849c8fdb 0x10fa24ec15d07c2)))) (q (q (q (w 0x6243ef44f9881e 0x1f5e0f887d68fbf 0x12e21fec3fd06b1 0x12e61968335066e) (w 0x102a30cc7610c31 0x67433447ef87c2 0x166c241427584ea 0x1dbc2b0459b8852)) (q (w 0x1dbe09f81628cd3 0x1fc61e1828706dd 0x534009816d0251 0x1fd619a875e8253) (w 0xc7a0bdc17b02c5 0x7bc2d448098606 0x1032407c57b101b 0x13aa408c1af074a))) (q (q (w 0x6bc34c82210fc2 0x80a3f0c46d1016 0x104c1c0863d0c02 0x202e09d843f09f2) (w 0x2743df803501c1 0x1e040d4853d0a06 0x19a440785931012 0x1e06210856881c3)) (q (w 0x484359480f8fae 0x203c070481386be 0xa0413e863c901f 0x1f7e3ef84788503) (w 0x55e105820f02ad 0x1f32105c39d0e15 0x19c40ec80130042 0x13ac134826d0ffe)))))) (q (q (q (q (q (w 0x1f8430c880b0426 0xc0c23686e303e6 0x1d8403940138276 0xf3c23b849e80e7) (w 0x1c2c1e38479051e 0x10842b884b90afe 0x1f32009c01304c6 0x9040ef81d90056)) (q (w 0xd7c1e387e71026 0x1cc009420f8276 0x19a4181880f0416 0x10842b3401381c2) (w 0x142a009c0e10026 0x4c29080130842 0x1222039c1ed0027 0x79400940e18142))) (q (q (w 0x38619a80e08027 0x4e03980130af5 0x1ce28584210a41 0x10842e940138026) (w 0x2c006827a84db 0x203224fc28b050e 0xd4c404466983e6 0xe7c09d87ce8ec3)) (q (w 0xa3c146863c8f9b 0xa3615482a70506 0x9d2153c353063d 0x38c23f80190482) (w 0x42418f40198446 0x10fc20883010032 0x164c29582230ee6 0x1f403d83030842)))) (q (q (q (w 0x2022071c6690026 0x38e33480e308da 0x38c2b487d70af5 0xaa63eb856884eb) (w 0x12e419e88070ae1 0x82c146447f84c6 0x6a427d839905da 0x82c34985708417)) (q (w 0x32424484ad0992 0x153c23f807b018e 0x9d42bd85670026 0x1532063c0e30af2) (w 0x4243ae843f0032 0x1ee200cc22308da 0x1f3420681098992 0x1f8410785710252))) (q (q (w 0x4ec1cf81af08fe 0x31c2a7846b0606 0x31e071856704ea 0x7b42bd40e383ca) (w 0x1a2a063c0c701c6 0x14b2071c33501c2 0x642cb41298c32 0x19a4094874f0bae)) (q (w 0x4c03e80c700f6 0x12f43b8401383ca 0x1d840094019866e 0x1f605086b08027) (w 0x31c2bf86190551 0xfea009c0130af6 0x4c03940c782be 0x4a6274830680e7))))) (q (q (q (q (w 0x9b2105c0ab0fa1 0x1ca107c073063a 0x4a42264223863a 0x83c11185708253) (w 0x8fc0528610841f 0x9b621085ba8447 0x13aa13ac35507ad 0x60613b82790302)) (q (w 0x1c2a146c41903b1 0x162a154c21f0b6e 0x1b943854355883e 0x1d221ebc2a90852) (w 0x10a437283d709ca 0x107c30e42a98552 0x107c2d043d7886a 0x113608b81c487f7))) (q (q (w 0x197421e86170826 0x140a21ec21f035e 0x25c180447f806a 0x34003800b04fe) (w 0x70204bc3c3093e 0x1be20d830100de 0x1d5c394842b093d 0x9fe27583c08383)) (q (w 0x58a1e0c4210ae1 0x10b43f387c90f2a 0x12e61d083b9081e 0x1f6a1a0c24f0681) (w 0x4cc33886cd008e 0x6bc2f981a90482 0x7d42b4404782b2 0x14dc25a41a983e6)))) (q (q (q (w 0x12e40e041f384a6 0x1396310870a8973 0x15da1a0c3ed0681 0xfb622284350842) (w 0x116c1e7830b06e9 0x186412285750cca 0x916310859b0842 0x98c12284210df5)) (q (w 0x17a2122c621088a 0xfb4122830b8c32 0xc742728097067e 0x9162de874f0c42) (w 0x197c08f84130389 0xd04275433f843e 0x107c2ef43418c8a 0xfb61ce880086eb))) (q (q (w 0x87c22683cb0885 0x1c8a226c5af0826 0x67c27544e98f36 0xfd431083d68a5b) (w 0x14de048830087af 0x9fa2a6c03901a5 0xd6416f840b07c2 0x10842bc440b88d6)) (q (w 0xd5c19382e28b7b 0x30c38542e386b2 0x18461fd836706a6 0x1e1230ec0af0ef1) (w 0x1641d7466588d6 0x3e402280d50f4e 0x1a642ba4059880e 0x1e642b440d58ace))))))))) (q (q (q (q (q (q (q (q (w 0x96612c8596875f 0x14bc2bc846b0f6d 0x30c2d044078186 0x7ac385841f0cd3) (w 0x4c2349c36706a6 0x136c27b87870d7a 0x176430184c109a2 0x5cc23e855509be)) (q (w 0x24439e85db001e 0x14441b3870b083e 0xba41598611018a 0x3e1ac82eb05c2) (w 0x1c2c20f801d0a51 0x3e1ab800f064e 0x140429c861d0b15 0x3c385841f0122))) (q (q (w 0xd6417482eb06ea 0x1762007c69306ce 0x180c2c580990fa6 0xb24385841f0612) (w 0xd9c349800f0992 0xb240848664801f 0xee43f983150ad2 0x7ac0f383670742)) (q (w 0x169c06185788213 0xd4c052810909e6 0x7ac0f3800f06ce 0x1fcc20385688213) (w 0x1d442bf413187ea 0x30c20387a505d2 0xace0f3836706a6 0x1d942d183ed0b59)))) (q (q (q (w 0x5741ac84c90ec6 0x1cf417486ef02b2 0x15a42d3811f0122 0x7ac08481310566) (w 0x3c1b3835303ce 0x101416981c08213 0xe8423581af0cca 0xd9c3f987810772)) (q (w 0x1e2431c4131801e 0x10841ac85670992 0xd4c06185bd05d2 0x706084800f06ce) (w 0x7042c08421075d 0x42400783670262 0x1e2433e86428263 0x10d41fa87f30c1a))) (q (q (w 0x15aa0e0c1f106c6 0x79e2c885790cae 0xace0f887890c19 0x5640ae83ed0b19) (w 0x24439e82350dde 0xa3c12c82b3023e 0x13241648603060e 0x79c17483590c7e)) (q (w 0xd9c09881f10382 0x1620e0c109001e 0xb7c17584fb0362 0x16dc3b184c906b2) (w 0x183429780d50d32 0xc0c1d083b90fe6 0x4dc1c1405983e2 0x8d4377858d073a))))) (q (q (q (q (w 0xacc08f80910e7a 0xb243018307051e 0x79c17483590992 0x70409881f100b2) (w 0x3e00783670212 0x16606187a50afd 0x3561d382290bcd 0x42629780910e79)) (q (w 0xde423e81750e85 0xba06ac0d50452 0xa2c13d829f0152 0x1cf433a8207069a) (w 0x47c04885990852 0x7ac2b485ad0a66 0xc0c349842100b2 0xcd4196836706a6))) (q (q (w 0x172017c00f066e 0x14c42978109036a 0x1c2c380835480b3 0xcdc017842100b2) (w 0x1ec41b3800f065a 0x16202ec00f066a 0xcdc19683670842 0x13c202cc02f001e)) (q (w 0x1174145817f0fb2 0x166439e825f0cea 0x10a42b3864f023e 0x1ae40dd80dc8153) (w 0x1f1c0ed86710276 0x97405786b50c56 0x1642db84210152 0x3c19683670852)))) (q (q (q (w 0x15aa02cc05d005e 0x165c210857f0caa 0xd9c017805d00b2 0x3e3b0800f066a) (w 0x15fa017c46b0879 0x136434640598842 0x15d202ec1b5044e 0x11ac32e40a98842)) (q (w 0x1cba084c21f0e4a 0x107c2ec4131823e 0x7061c8800e8363 0x3a0f3c4630551) (w 0x146a0f3c1e70616 0x88c2f6425980e6 0x101a111c58d0a76 0xd9c1a980cf0842))) (q (q (w 0x1c141678652819f 0x33c2358389072e 0x102c26482c900b2 0x11ac3db85350446) (w 0xe2418183f5035e 0x16f41b38259001e 0x3a067c1c103ce 0x33e3c080cf0732)) (q (w 0x4c0f3c1c10151 0x1642009c0cf018a 0xb041b440cf8732 0x183400942238586) (w 0x96622f83d68027 0x1baa14fc6690a31 0x47c267850f043e 0x168a14fc29f0fe6)))))) (q (q (q (q (q (w 0xa7a154c51b0186 0x3c1b38353072e 0x12f4205429f8026 0xbc0d7833500fa) (w 0x7b42c085970b1a 0xe241b38259053e 0x1f60e08013001e 0x1fcc38241c183d6)) (q (w 0x3c1b381c10a1a 0x1f603e81f50026 0x169a0e0c3730bd1 0x19ba12cc0c30732) (w 0xaa412c850f0756 0x18842d041c18382 0xfdc23b4259883e 0xd6420f85df0612))) (q (q (w 0x1c0c19a80e10992 0x3c0e080a104b2 0x169a070c35306ce 0x7062f483990756) (w 0xd9c0e080e10725 0x38603e8013001e 0x3a0e0c7c1001d 0x131c32042598bd2)) (q (w 0xe241cc851f0b32 0x6dc1d4841a853f 0x17e42148801042e 0xdac14f81fb0732) (w 0x3a41af881309ba 0xd9c0e0811f04b2 0x384067800f0712 0x4e007801300fa)))) (q (q (q (w 0xbe29c802f0b41 0x1fba03ec7ed001d 0x15d2067c4e90336 0x4cc0a640e18722) (w 0x1f2c10b868d0f92 0xd9c03e81e7023e 0x1f6009800f0712 0x79e00784210e19)) (q (w 0xe2410580b10501 0x79c2f887d3063e 0x1f400783530606 0x1f434c83670026) (w 0x1f600983670606 0x1f40e041e784b2 0x198c31187de8383 0xa8401587d300e6))) (q (q (w 0xf1c1af82d70fce 0x1f40f381c108f2 0xd9c00783890026 0x4e2ad800f8606) (w 0x35a039c09d0aa1 0x3c066407d85f6 0x27418e8464813b 0x35e18e809c819b)) (q (w 0xbc2c586130bc9 0x107c2b981090c42 0xbe1fd83670842 0xcf42e681ed0b15) (w 0x107c2ef85e5076a 0x3341b3800f09ca 0x144a0e0c3fb005e 0xa5c18641e7812a))))) (q (q (q (q (w 0x7d4066409f813e 0x1faa0e0c1c1019b 0xd04122420b8972 0x82e234820a848b) (w 0x2442cf81eb0f79 0xd8c28b85710186 0x3c1b381c10842 0xcfa140c31d04b3)) (q (w 0x2e4282429788da 0x144c29283b5067a 0x1f2c042822700ba 0x7ac286856b0be2) (w 0x147c28582970a1e 0x108412c820b0502 0x1d4a05cc1c106ce 0x10842b8811f03da))) (q (q (w 0x1f2a12cc00f086a 0x7d412c405d80ba 0x91414b857e84b3 0x7b42c042458416) (w 0x15a42d6805d0503 0x9640078697048a 0xd9c0e080b90842 0xed42f986fc80bb)) (q (w 0x91614b85790ace 0x21411381f30a65 0x15ac2f887cb067a 0x169c2b48581076a) (w 0x96410581ed048a 0x70405c805d0842 0x17605c81f506ce 0xc7428d40b98362)))) (q (q (q (w 0x6c6007805d0b9e 0x173c05c82970151 0x2a61b3800f00ba 0x6c405481f50b45) (w 0x6b4261405d80ba 0xf2c3bb83008153 0x1e2c221816d0822 0xfec236821f0e66)) (q (w 0x13bc309850c8173 0x189428788050abe 0x174007843501ae 0x35e3a4870b013a) (w 0xbc38580b90139 0xd4176815a8173 0xa3c0f6859109fa 0x1c8c1388189070e))) (q (q (w 0x10b41e4869f0c8e 0x110c27c810f0f42 0x87c2af878b089a 0x174007846d100a) (w 0xfec3a4870b013a 0x35c01780b900f6 0x33c178849c805f 0x11a43cd839f09d2)) (q (w 0x1c2c04e805d0606 0xbe066802e813b 0xbc2ae809d0f81 0x167c1d583c0805f) (w 0x276007802f00ba 0x155a05cc00f0781 0x3362cc8641007a 0x2e406681f50a2d))))))) (q (q (q (q (q (q (w 0x4c1ce8813013a 0x4e02e802f001e 0x3e02e800f041d 0x1b9c304817f029d) (w 0x12d404ec69f02c6 0x72205cc1b9036e 0xbfc20d40cd823e 0x204c36280b9019a)) (q (w 0x1fc414b80e90fce 0x3c1ce835f023e 0x174017801306ce 0x6dc04e827a8173) (w 0x15ac1b8409d8372 0x3c00980b9063a 0x106a066c02f06ce 0x3a404e836b086e))) (q (q (w 0xd7c1ce87e7023e 0x2743e58370813b 0x3a440980cd05fe 0xd9c007831d073a) (w 0x2e402e802f0026 0x4e23585a8801f 0xcd42d183b50b4d 0x17631b8358805f)) (q (w 0x112a04ec00f0ac1 0x25437940b98476 0x8f409686aa819b 0x35e0f68566819f) (w 0x3c2ce40e98a16 0x56e210856e825b 0xa020d8c41f0b85 0x1b8c2b041c183ea)))) (q (q (q (w 0x9fa0f9c00f08da 0x11e2368109008e 0xed42f58805041d 0xd4c04e80470bea) (w 0x19cc00785fd0606 0x98c30d87bf06ba 0x11e0f9800f06a6 0x42602383190ab1)) (q (w 0x56a0f9c3190b8d 0x11c0f983190262 0x107c2e341098212 0x42402381318b86) (w 0x19c427540478632 0x1dbc1c3410984d2 0xc74023415b86be 0x7ce210856c808f))) (q (q (w 0xdfa107c38f0bb9 0x11c211dc3e70532 0x8f622184410852 0x366216821301b1) (w 0x91609286ef0d65 0x1f1410d82110ded 0x83411c421186ce 0xaec0c484748437)) (q (w 0x20a12cc159027e 0x3c2b740838526 0xa06174854484d3 0x116c239842908b9) (w 0xa7e20e85ba852f 0x16ec0fa831b0f45 0xaa615782b50572 0x1282159c41d0975))))) (q (q (q (q (w 0xa7c25d42bb8f96 0xad41548727043e 0x13c214fc2af0572 0xc6c28981ed0576) (w 0x16ec14f841f0e72 0x7cc15c82b5055e 0x3c15941f38b76 0xabc0f984ed0b76)) (q (w 0x3214fc2b9056a 0xd7c14c841b0646 0x120417e82048533 0x2442b581b0840b) (w 0x7ac2c381f10ade 0xaa61b381f50a2a 0x1ada157c3bb06d1 0x782159c33305c2))) (q (q (w 0x1ae409d81630402 0xad605b84e1037a 0x17f42b2811f00b1 0x1e3a02cc5fd0f62) (w 0x80c23a42b9843e 0x1e4a12cc31304b2 0x2f4117852f0676 0x105c1e787830f5a)) (q (w 0x4ec12c863d070a 0x65425842598afe 0xb0634e86848577 0xb0e22b83ef04e1) (w 0x9a4167c41d0af9 0x67c27580e685a7 0x3a605b80e881cf 0x15b40f687d10acd)))) (q (q (q (w 0x142c1af84ab1026 0x204c2b680e90636 0xd7c2a783890956 0x38618d870d01c2) (w 0x35a074c6a51001 0xc920cfc30f078e 0x10bc20d86b900ee 0x3a408d836d093e)) (q (w 0x159a03bc39d06be 0x15e417481ed04b2 0xbe411d807681d3 0x67c074839d06be) (w 0xc6c28583190ae2 0xd7c25588130ada 0x35a03bc54f073a 0x12ac409856d056a))) (q (q (w 0xd7c03b839b077a 0x1de2a7831b0a16 0x15ea06bc0bd062d 0x11ac07340e9883a) (w 0x67e2a587f881cf 0x67a11dc4630fed 0xcec1ac425988c6 0x9fe235827e856b)) (q (w 0x10742be831b04d1 0xc0c16942698af6 0xb5e11f879285a7 0xf6c36f803b0221) (w 0xe842b3877302a6 0x107c38581ed0c2a 0x11ac0d783f50a16 0xd4c13480e90afa)))))) (q (q (q (q (q (w 0x7b42b381390af6 0x15e40fa856906ce 0x772176c2b505d2 0x1cd2178c1bd016e) (w 0x104008814b0e6e 0x15f2008c2f10ada 0xb3a17ec32b04fe 0x149c08383078dbe)) (q (w 0x159c008813305fa 0x460d9836703da 0x1a3a083c33b06ad 0xc1c0d440ed81da) (w 0x10220d9c1ed0ace 0xe941cf824707e6 0x11ac084881104e2 0x15e40d9841d0afa))) (q (q (w 0x159c22282df05d2 0x6ce0d481ad03da 0x11ac36f810904e1 0x15f403b822f0d1e) (w 0x1074385844b088e 0x6cc15a84c90c1e 0xcec0f685670626 0xd9c0d683190ae2)) (q (w 0xc6c285857b0352 0xa2c09080ec8213 0x183c385844700ee 0x15e2076c57b0992) (w 0xad408382e90022 0x3b416740118352 0x2fc2b6801101db 0x7b42b38367016e)))) (q (q (q (w 0xcec18d850b0af6 0xc5a083c3190ae2 0x14bc17c81070212 0xa3c2a380ca820f) (w 0xbac2698685090e 0x41c27d8747006a 0x38417c852f0676 0x142c2bd83190ae2)) (q (w 0xb6407b40358636 0x6ec0de82a3056e 0x9241ed87190276 0x35c05e80f78dfe) (w 0x6a40f68567006a 0xc6c28582f906ce 0xcec16040358af6 0xa3c07b852f020e))) (q (q (w 0x15c407082f9062e 0x159c0d483670632 0xc6c285857b03da 0x13ec076874681af) (w 0x15b429781070676 0x35c05b80bf017a 0xd9c0f680c90ace 0xc642b8831b0a16)) (q (w 0x1f7201ac0350af6 0x1a3c07383f508d6 0x111c2be8077079e 0x107c38583670352) (w 0x142c264860f083a 0xd4196857b0636 0x2a4008852e80ef 0x19c40ef84eb0272))))) (q (q (q (q (w 0x2a60f685670352 0x92429782ed0021 0x159c20e857d0152 0x13ec1b381a903da) (w 0x1dc2bd850b0e8e 0x15c401a832d0622 0x1cd2008c31b0632 0x117c1df40358516)) (q (w 0x1e5c0c4868680ef 0x2a622f842908b2 0x1e32064c18907e1 0x59c0bd40d7872a) (w 0xdcc06a40e183f2 0x1b5c0c481e081ab 0x7e433540ed827e 0x3dc03a860681ef))) (q (q (w 0x1b4303407180e2 0x106c0fe82010cd6 0x1b60da835f00e2 0x48c1b5816f0d35) (w 0x1b41af813f02c6 0x1c40da87fa80e3 0xdac0b781ca80eb 0x18040b140f78246)) (q (w 0x1c41c0807501ee 0x1b60da835f00da 0xbec24f82af0015 0xac0f082010836) (w 0x58c0da837d0542 0xf7c1af84e10eea 0xdb4359827a80e3 0x4941e384a080eb)))) (q (q (q (w 0x1c41c1814100ea 0x1d2038c35f00da 0xdfc0a0827d024a 0x41e036835f0702) (w 0x1d603a8125053d 0x48c07b82ff06d9 0x80c22986230836 0xe0c01580ed03c2)) (q (w 0x6d41af80750282 0x41c038810700da 0xd7c036807480e3 0x3b614e858e80db) (w 0x1b61af807100da 0x1d2a038c41d0b55 0xe742b080f7801e 0x1b41ce855900da))) (q (q (w 0x4261438300820f 0x9f405b84810532 0xa7417c873b006a 0x422083c1b5020e) (w 0x1cb411e410985f2 0x13c06d822b078a 0xb6c1a3834902b6 0xc8c18c8109001a)) (q (w 0x2dc2408205062e 0x106c083806d0736 0x13e1af81b505f2 0x78416d84510191) (w 0x2fc0a08317070e 0xd604a80348193 0xd40f98085009d 0xd7c17c841b0192)))))))) (q (q (q (q (q (q (q (w 0x41c036839b036a 0xe7407b8558806b 0xe742b0803500da 0x48c0ff403580da) (w 0x90435386a0809f 0x1ab42df826080db 0x127c1b440c9836a 0x3de0dd866c81b7)) (q (w 0x16ea083c08503cd 0x1532091c081011e 0x91c3384125815a 0x41e0488106827f) (w 0x9120a0c1030965 0x90c06c415b812a 0x1b6123806c81b3 0xaca0b7c3a704e9))) (q (q (w 0x5f402f417b8522 0x148a02fc06b00ca 0x1c14f4065883a 0x1ae19d82d6800f) (w 0x15f20bec2190881 0x6262108709023e 0x169436d80ab0ef5 0x1b4c34d41b3839e)) (q (w 0x79e18e85d483c3 0x158a0f9c1eb0bf5 0xd4c0f985ab0186 0x6cc2b141e783ce) (w 0x6ce0f385950122 0x6cc222841f0bfd 0x79c2fd81c3018a 0x3e409241b38122)))) (q (q (q (w 0x5a61108168824b 0x67c1a180970875 0x10a43a7831b0476 0x1c2c008857f08c6) (w 0x462bd80e90afa 0x117204bc2690a15 0x1a42074c4110eaa 0xd620f3c163090a)) (q (w 0x98c0d441f385c2 0x15ea04bc0970af6 0x442b741a985a6 0x4604b85690352) (w 0x1b6204bc1710de1 0xb44004417185b2 0x1a403182c505ee 0x142004c0550072))) (q (q (w 0x6743888069058a 0x49c0d5403982b2 0x1460d7821f01ce 0x42031c6a70021) (w 0x21406040e7843e 0x17c405a81970266 0x16540f0856b027e 0x1c240fa81ed0b56)) (q (w 0x10740d985230312 0x1c2205ac00f0606 0x152c16140c1801e 0x1c82093c429033e) (w 0x16c4008413f868e 0x87c02882788313 0x67600785f680a3 0x2fe05f80b7053d))))) (q (q (q (q (w 0x67e011802103bd 0x2d62e480b50ac5 0x17020d4c1b30a45 0x3c2e141ab801e) (w 0x5a6125816883c3 0x7e60dc80850395 0x24e00880930439 0x3ba02ec2e900b9)) (q (w 0x8fc24640fd81fa 0x1e7c35f41fd8676 0x71c00841ff8d82 0x806050873e838f) (w 0x1e006800b000d 0x1d7a005c01d0021 0xad2006c32f064e 0x2142da401d8c4e))) (q (q (w 0x8161db84028407 0xfe07a80af007d 0x1aa07ac1ff0021 0x1884008406b87a2) (w 0x8661d6801083ff 0x87613b852d04e5 0x7ca10fc27f049a 0x22400841f38666)) (q (w 0x88630380108113 0x420dcc1b90021 0x7140084117822e 0x7260e48010838b) (w 0x42048c0910021 0x73400841cb8396 0x1fe03f8010839b 0x42042c0850021)))) (q (q (q (w 0x254008408d811a 0x47608e8010812b 0x420dac1b50021 0x85400841b7836e) (w 0x85e10b8010842b 0x4208fc11f0021 0x1a6c0084227844e 0x8d611a80108457)) (q (w 0x420b2c1650021 0x1b5400842418d1a 0x91637c80108487 0x42123c6eb0021) (w 0x1c74008424d8dde 0x9a6397801084c3 0x4213ac72b0021 0x10cc008427b8e26))) (q (q (w 0xa6632f801084fb 0x42157c56b0021 0x199c00840c38186 0xad62d280108567) (w 0x42160c7af0021 0x157c00842c38f96 0xb3e3a68010858b 0x42168c6dd0021)) (q (w 0x192c0084225844a 0x1be0e1806e85a7 0x420e1c7230021 0x844008415b82b6) (w 0xb5e29b80108423 0x4215cc2b90021 0x1b400842ed8cb6 0x326064801080db)))))) (q (q (q (q (q (w 0x4203ac0750021 0x1dd4008404f809e 0x41e083801085f7 0x42066c0cd0021) (w 0x6cc0084035806a 0xbf638b80108367 0x4217fc7b50021 0x6a400843078c92)) (q (w 0x14602880108353 0x4205ac0b50021 0x80c00841f983f2 0x10c40db841a8023) (w 0x6dc10a81ca8407 0x174c32285fc8397 0x148210ac337067a 0xcdc318430988ca))) (q (q (w 0x108405a430b814a 0x5a62318168816b 0x30a10ec46b0439 0xc362ce8559063a) (w 0x17a10fc46b043d 0x37c15b82b105ee 0xc043803f0092 0x171a002c103000a)) (q (w 0x3c201fc30d0552 0x80434440498356 0x21e05f822080bf 0x37e214844f0f85) (w 0x171a078c19706cd 0x79429041978dea 0xb3a0d5c31d0842 0x4360d5810d0122)))) (q (q (q (w 0x6ac08082c506cd 0x32c10a84908203 0x17c290853d08fe 0x7b428a405f801e) (w 0x164117805f0b8e 0xb440e2827100f6 0x4341628647021e 0x10b420980e70c8a)) (q (w 0x40423681ab0532 0x1a02cc31906ce 0x3c290405f8786 0x16a2080c31d0a2a) (w 0x4c4007810d83d2 0x174a080c10100b2 0x3e400441ab863a 0x8062a186c88013))) (q (q (w 0xd9a04ec0450139 0xec2dd42158956 0x192020c3670082 0x1192032c515001e) (w 0x143c1b881f1055e 0x1964032422186ce 0x7c40da8221020e 0x196287837106ce)) (q (w 0x148208dc11b06cd 0xe841b341f1883a 0xabe16183668443 0xe0a09dc13b06cd) (w 0xd9a158c3810faa 0x126c2244045808a 0x82e1058366856f 0xd9a161c39f06cd))))) (q (q (q (q (w 0x4741b340c38186 0x5560aa8366823b 0xd9a08bc11706cd 0x4f41b3403d807a) (w 0x47e08f8366827b 0x7220e3c417038d 0x14203fc07f0372 0x52c1b3405188d6)) (q (w 0x4de09b83668297 0x14f4295832b03f9 0xc7406141fd8b26 0xb0616083668187) (w 0x17aa0a8c15106cd 0xd9a162c38f0732 0xd9a167c1b50cb2 0x45c11541398272))) (q (q (w 0xbde007858685a3 0x15da0a7c14f06cd 0x6fc06c430d8186 0x6fe214823a81b3) (w 0x33a11dc1b51005 0x61c01c40cf87aa 0x68e0d183668073 0xd9a0d2c1a506cd)) (q (w 0x4641b341a7834e 0x6b60d683668233 0xd9a0d7c1af06cd 0x66c1b3430f873a) (w 0x6660cc83668337 0xd9a0a3c14706cd 0xec1b340438086 0x4ce09983668077)))) (q (q (q (w 0xd9a09ac13506cd 0x5241b341218242 0x5160a283668293 0xd9a0a6c14d06cd) (w 0xd2c340415382a6 0xc5608f836c8627 0xa5a191c1b505a5 0x58a192c25f07d2)) (q (w 0x1b0a197c1a70336 0x1ca199c50308fe 0x4e40ec40738526 0xd7c187836a867f) (w 0xd1e00785228683 0x77411784170251 0x4ec244809903be 0x1432094c60f0592))) (q (q (w 0x2ac14f4357808e 0x47418340b18162 0xd7c09086b286bb 0x92c0434363861e) (w 0x23408e81cc810f 0x5540a18150811b 0x77407b81528287 0x4cc0b140f783be)) (q (w 0x16fc31181bb03be 0xd9e0d381548497 0x18cc0de81390b75 0x47c18343698c6a) (w 0xdc608f8234860f 0x1262e983030091 0xdd609d82c302a5 0x10c0a4807f053d))))))) (q (q (q (q (q (q (w 0x21414f4149807a 0x3de07b815086fb 0x5521bfc1af0ced 0x4d40118163022e) (w 0x39c39881c48047 0xd0c02f84828703 0x92a02fc259037e 0x6fe33981690622)) (q (w 0x10fc163821300dd 0x10a40ff85af0906 0x3d608780f480df 0xdaa011c0230299) (w 0x9b2087c3c50236 0x6f408dc03d0086 0x4e401d814a8427 0x9b611382d084b3))) (q (q (w 0x10fa168c0490b81 0x192121c4290486 0x47c1d141f583ea 0xa7a188c14b02a6) (w 0x66c01181550086 0x88404482250396 0x148a044c11f00fe 0xcc37641cb86ae)) (q (w 0x86409982408687 0x16fc31180bf03b2 0xd9a05fc1b504da 0x3840a54357822e) (w 0x118c09341d783ae 0x46c1978374824f 0x11d40ec80ab04aa 0xf74161813b0c12)))) (q (q (q (w 0x9560db81c48157 0xb0c0cd813702a5 0xec05d85d082a7 0x3da197c29d027a) (w 0x1b2c15880250056 0xae09d835f061e 0x97c02b81990319 0x1e3a02bc3e9026e)) (q (w 0x30c28c418d858e 0x10740d442b18b42 0xa6e05d829a86cf 0x143a1bac31b03e9) (w 0xe0e18d83750382 0x1c41c18421017d 0xa418b407186ea 0x2fe21083668053))) (q (q (w 0xa8c33c80250621 0x108420e830c804b 0x21a151c44500e2 0x21e0da82c10432) (w 0xa8c0f684450a39 0x21c20e80710842 0xa7a038c0710842 0xd840374087811e)) (q (w 0x1dc231861900be 0xdfa037c1bf05f2 0x3ec10f41bf88d6 0xb841e98792843f) (w 0x88c00342a38672 0x1034202840f07ca 0x2a403b813e8447 0x7be0f7852085c3))))) (q (q (q (q (w 0x540a7430d8636 0x1f942dd877f0242 0x4ec187835f01da 0x3141818414802b) (w 0x1d5c1dc822281db 0x53e0cc87448243 0xbc20ccc3d1056d 0x48200ac0150276)) (q (w 0x6bc3ab82210856 0x1db2090c01304fe 0x6ec099816309d6 0x2f438d81df0826) (w 0x7942c940bd8492 0x2f618685a9017a 0x164c00a86cf0bd5 0xba405e853d03ca))) (q (q (w 0xc342d481210bea 0x148421385d3088a 0x17c03785ae802b 0x17f4317842905c2) (w 0x10d418685a9002a 0x11c2c9401588f6 0x16a423d804780b2 0x560768015061a)) (q (w 0xe202fc2630241 0x34c0a584eb0036 0x1140c0821d04f2 0x32a00dc1af0216) (w 0xa54100403988fe 0x11c18f406f866a 0x2f623d85a9002a 0x187a076c2d50209)))) (q (q (q (w 0x7bc05e412187c6 0x6060808592817b 0x9ca0f2c64d0bf9 0x3ec12880f109d6) (w 0xa7a0f7c4630cc2 0x4dc09e816301b2 0xd8c1af83850d5e 0x51406940d9861e)) (q (w 0xd8c06c83850fd2 0x79206cc0fb061e 0x542e385f505d2 0x1c3c30c85ea83cb) (w 0x2f40f281ef0a7a 0x17d400a85c70bf6 0x7bc29e41e58b52 0x80619a83370bfa))) (q (q (w 0x50410ec58501a5 0x4f414f4141808a 0xc3c06c83850102 0xb6401340d986c6) (w 0x5e40344027869e 0x140c16f80450216 0x13243a3835904fe 0x4c10081af0912)) (q (w 0x5405e85c70b52 0x136c17280d48217 0xa4c00684c10d6e 0x171c2dc819702f6) (w 0x17ec08581e481ab 0x5e60d181628217 0x92a085c4250215 0x14f4052859302d2)))))) (q (q (q (q (q (w 0x5a62fd809903de 0x9cc13b80f109d5 0x3ac19080da83cb 0x10e40c583eb01de) (w 0x3ba06dc35f09d6 0x9bc2d982dd05b6 0x9c06c81e501b6 0xd7c187810f0c2e)) (q (w 0x48c069402781f6 0x109a004c0450012 0x17ac052853d004e 0x5a42fa85fd0a82) (w 0xd4c04c85fb0b8e 0x34a013c015017a 0x4a431640d98236 0x17ac013859301b7))) (q (q (w 0x8042fa82e90a82 0x2f40b485fd0bf6 0x17aa013c0150b8e 0x1d1c26481290ec6) (w 0x6c05285030b26 0x4c10f81bf0a7a 0x8040b485fd004e 0x42c04c85a90bf6)) (q (w 0x4e00a85c7017a 0x4a00dc0310d05 0x9e0f18013884a 0x17ac174833501b5) (w 0x164c2fe85f50a82 0x36e00a85c7004e 0x4ec0ee821301ed 0x20404340eb8586)))) (q (q (q (w 0x1a406980550103 0x140c16f80f9008a 0x99c3a38359031e 0xcd43b184a30992) (w 0x20406940558bfa 0x1d1c28180f9008a 0x77c09c87630992 0x3ac2f58055045e)) (q (w 0x83410d853d015e 0x171c2fe83350026 0x9c2c980db002a 0x1e406c4055817a) (w 0x1a604580af01e6 0x1d1c28181030281 0x8e43d582090992 0x4c04580690a7a))) (q (q (w 0x542e385fd066a 0x14ac05e80270b26 0x78c2c9402780aa 0xd1405440558026) (w 0x10040aa407780ee 0x1eec35a80dd034e 0x6f40dd84130496 0x4cc09d825d03b6)) (q (w 0x7a03cc0af0c66 0xd14026808f0512 0x92c021811900f2 0x154026c0af06d2) (w 0x1ff203cc027017a 0x2062fa82c50056 0x1aec1e7822f052d 0x79a043c2630f1a))))) (q (q (q (q (w 0x52c20b85850232 0xfa40ec81df051a 0xff42f5818f0276 0x10a422e83cf0c06) (w 0xb2419b847b05d2 0x21c28180450992 0x12a426684e70102 0x17d4174877109a6)) (q (w 0x1e429e81e30b26 0x9c00a85c7041a 0x2a605e83530026 0x7c09d828b0745) (w 0x464025814b02aa 0x7e0d28045011e 0xb242e383370c05 0x5b40b582e68097))) (q (q (w 0x7c2c281dd0296 0x1140548623034a 0x12a410680870a06 0x4ec26684e709a6) (w 0xac2f084230bf6 0x1324040804b0bd6 0x78c2c982e90ee2 0x9c05e80790a7a)) (q (w 0xd4c00a85c70026 0x63c1fe401f8bea 0x4641c3814b079e 0x161416a81050236) (w 0x77c20b81bb037a 0x17ac09d833703b2 0x9c05e80810096 0x17d417487710992)))) (q (q (q (w 0x1e429e81e30b26 0x7c00a85c70026 0x108c2fd801f01be 0x12c2f5802b0bc2) (w 0x17d417487710992 0x14f40f18593004e 0x542e3801300f2 0x23e1958694803f)) (q (w 0x1784125809901a9 0xfd422285b70b36 0xa4c04785fb08be 0x2f400f80ab0bd6) (w 0x78c2c98337004e 0x171c00980790a7a 0x18143b3401f802a 0x17d40098353010e))) (q (q (w 0x87203cc0270852 0x160818045000a 0x5640ae841701d9 0x37c0be81d903be) (w 0x140c3b380790762 0x12c2f5813b000a 0x132426684a909ce 0x1a429e877109a6)) (q (w 0x171c00984290116 0xba400f852b06a6 0x15405e80810bea 0x14fa002c015004e) (w 0x132402585eb0056 0x17ec026853d0ee2 0x9c05e8055000a 0x17d417480150b8e)))))))))) (q (q (q (q (q (w 0x14090847a800b 0x15400f852b004e 0x52c1878492800b 0xc7405e401382aa) (w 0x16a2002c0050ba6 0xf3200ac5fb008e 0x7e0aa836b0346 0x183c1bd81d10c15)) (q (w 0xffa013c3d109ae 0xbd4003402b89c6 0x162108004800f 0x762022c3490535) (w 0x3c40bc404b8266 0x72c02c8522809b 0x161c038859680ab 0x170403885d680b3))) (q (q (w 0x1e617b859480d3 0xdea040c12d0b55 0x1c42e14087879e 0x9343be408b8bca) (w 0x2a6002811f0442 0xfa055c0b30569 0x1418d81b3001e 0xc3c09b8608815f)) (q (w 0x8dc3c985eb079e 0x2ce17483350a82 0x5fc1b581490295 0x1c5422e843904ea) (w 0x89c08f8257068a 0x17aa05ec0050482 0x20c095828f020a 0x29419b81d50d6e)))) (q (q (q (w 0x2cc2fe80bd0a7a 0x90411381b705d2 0x17d42c981ab000a 0x73412682fd0fe2) (w 0x47c05482350392 0x16a42e380050122 0x30c0d9831b015e 0x98c0fa4083800a)) (q (w 0xb0415740a98106 0x2a42d581ed0b2a 0x2a600280830a46 0x852057c46b0701) (w 0x10dc3ac40b3861e 0x2f600281b903f2 0xd0405e821500e9 0x47c1c485e906be))) (q (q (w 0x58a05ec00505f2 0x1b9c0a840d381e2 0x3341be40d9827a 0x140da82cf06e2) (w 0x2be00280ae81b7 0xa6c3b680d30049 0x141419680bb062e 0x143417c806b04d6)) (q (w 0x104c0e6810701b6 0xba407381c5036e 0x146c08f80af0a3e 0x2cc0388525000a) (w 0x47c0e68247020e 0x15428b800501ce 0x156054808300ca 0x52c196802102c1))))) (q (w 0xec407881350d52 0x104c3b682e702c6 0x47c07381c5036e 0x2f417c8065800a) (w 0xbb40e68095053e 0x2bc2c882e901ce 0x1ae00280db023e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(2,53),(3,1085487370991157393),(4,39881383569101950889294879028392632440),(5,16979828788),(6,436899197472710678),(7,16979533911),(8,11007057972),(9,4645107603701037671551661154951190),(10,123703380607040),(12,436896997979709462),(13,5054876303890152292422),(14,4685909895568496771103),(15,5111761501465225093726588936421512),(17,8560127016499953066036),(18,8855473096557933756468),(19,124826276857169123924959287),(20,8191322758108935413895),(21,15200626082875171274800),(23,72544035543912610829885504),(26,127008962437172),(28,10330825265596065824788),(29,9731907719),(30,10268778631),(31,117658012532788),(32,80274080735352),(33,10268778629),(34,968389382498410631),(35,139103321989240),(36,15033172055),(37,104465887019183),(38,12953534641),(39,8449626711987856973876),(40,1139543209829204020),(41,67962582286406772106685809587392741382),(42,1031442520490319896),(43,1148544910317838481),(44,819724409534857270),(46,4685981954812741689399),(47,1139543212245393528),(49,106115557081140),(50,344403808836607126179057901335163884544080),(52,1008875593884500054),(53,626466878814544569570234736694),(54,1031430430359216180),(55,38387564200851428122222671),(57,1860043276791570457),(58,8560320698770512724020),(59,1148557009374929016),(60,963870384137904182),(62,140202430685341),(63,90170222338100),(64,963875881696043072),(65,15369183356),(66,10000425012),(67,13208945174268498075686),(68,1085493414815014964),(69,1026889992394014806),(70,103364361756724),(71,4612122919274128392221),(72,10268876852),(73,106113879220276),(74,10000310324),(75,130302598029444),(78,1139494828096168023),(79,12618036868861837647879),(84,138553834045561),(85,9371914363979919687732),(87,139104395731108),(88,100615582834820),(90,138552827412601),(92,1720444882952609847),(95,16912424984),(96,15301812311),(97,12953264180),(99,500914421684384458613345004665379018375214),(100,864791743836618804),(102,125906027847732),(103,572014334193360943),(104,16912416869),(106,35559404767996022862574927887997313046),(107,13577312605488040910865),(108,1044962122310910087),(109,15369691319),(112,12819341489),(113,4685981954812271845401),(115,139101174472756),(116,103372566488501108851007558),(120,12953460911),(122,9445881507352281227316),(126,67102504287595721525436558),(128,1139536065151549495),(131,81922609283096),(132,125908511465620),(134,105561169780761),(137,1324087980348203014),(139,11611185204),(142,11074052148),(143,15369281588),(146,716156463324733575),(147,77078356133924276696260796),(148,15238051037011849756759),(150,1139528366354800704),(152,15302574166),(153,12282355879),(154,11745419399),(155,15503581351),(156,12282290311),(157,15503646887),(158,15503515783),(159,1148540514956050552),(161,8560325178182092259462),(162,11208532105),(163,11879620745),(165,96768164659336),(166,127555161342116),(167,6457081089159628685448),(168,127554490237064),(169,132506654728328),(170,127555161325704),(171,14905446628856040898589),(173,127558717841460),(175,279807395833728110513388732462),(177,12483674284),(178,1153060604707446836),(183,33854018585804027250196524),(184,15436669071),(189,53332153065494),(192,9335079445721494503544),(193,8191178623676855869590),(196,9408969986661927780404),(198,1135039063399112893),(203,12618536782715201241110),(204,38387564223371075929112638),(205,16174686383),(206,1080932088410931287),(207,104465886683271),(208,72845455265533977341075592),(212,138546787024920),(214,12953460881),(215,16174817457),(216,125358687854678),(218,12282388532),(219,12550823988),(224,105565331071001),(225,1153060604506112052),(226,103366039732276),(227,124807187431476),(228,97867541938228),(230,103365100077108),(235,7047507517102942773384),(240,1139536064412590180),(248,10201571352),(249,193520556761167),(250,105563317805121),(252,103365100068916),(253,4685909891719199383577),(254,55011954666224288915193953),(255,140204712665140),(257,1148542163887808564),(258,172884213875453066930966378404622432133164),(259,9408965504507206557855),(261,139104396026081),(263,12101573075742046683204),(264,1153045212618285108),(267,139100906020916),(268,103366039478324),(272,16175145189),(274,783716505653289012),(276,1612349146651205719),(277,103366375276596),(285,869295344940531764),(286,9335133494965008072892),(288,139100905914420),(289,1153061709319430196),(290,100617059221556),(291,124807187562548),(294,124805576818740),(297,105015642783903),(298,103366643712052),(300,824255499839086727),(304,7932969212397511671838),(308,1139516820879081524),(309,4685981958111478136912),(310,139100503253044),(317,97868213100596),(318,1153027618150424628),(319,139104395731118),(320,1585335795895246877),(332,1153060609606557748),(335,9798992004),(336,117661570228358),(337,572013784035090494),(339,14362542177),(340,117655865049153),(341,15053020595190753755202),(342,38387564200851427920691238),(343,125906699345972),(344,1026875694917255192),(345,140754468184116),(348,8855504620655411175476),(349,38387564200843729392836625),(351,1751936540138848260),(352,106115557154868),(353,16175145191),(354,15435964521),(356,3383639),(357,1842008532686258180),(359,118209782014004),(360,15034138720),(361,103366039642164),(363,115461875507252),(368,1148557009375387768),(369,1010265461698437987236542169117),(374,12617670708),(375,34156139369260889183625233),(381,8892375604550803234868),(382,137999716352052),(383,116009483796532),(387,125906363555892),(388,15302066200),(389,31133566534276586880155679),(391,15638257893),(393,1148536115768320150),(394,1044961022799544372),(401,103366375186484),(402,631421964108125508378056581279),(407,1040449722094067847),(409,99137230411186905348096025),(415,104465887019143),(416,129757876101284),(417,12101573076290526912517),(418,1148540514217484408),(419,684615321202122776),(422,1148555357825917087),(424,1787965337157812228),(426,125356540370998),(427,1085495065156059188),(430,100615582687284),(432,15436906723),(433,15504023685),(440,125906363514932),(444,1612345298226176038),(474,572019281996005463),(492,13503584176538181550126),(574,14499618272979467206722),(575,79172890468361),(579,3547417),(583,3547409),(586,279807698175895012607363915793),(587,3547423),(588,3350823),(591,125908712800453),(595,29319919473864323361112112),(596,3547457),(603,119687567288493311217205314),(607,3449175),(618,3416421),(619,3383655),(627,3481969),(639,752181411314696312),(643,1071984270166999175),(644,33249297426092078395867158),(671,15301845112),(672,572019281996030039),(676,8523395679382683246727),(681,194070715228182),(705,1491011),(706,824242854582845560),(733,80273342496888),(738,3837359668177857445896),(741,16913301624),(773,1720444884228038718),(775,3383679),(779,106115691282591),(785,140200551833772),(788,3137889),(797,194070111248454),(799,572010484359241759),(808,84122639728692),(829,572004985794191385),(831,3449161),(837,226506979418206),(849,3837359667078345818120),(860,137454121574547),(861,11806425149670295044113),(867,1860056472676524126),(870,963857191877664901),(872,968374535333118072),(880,1139548159779283132),(883,1044962122310688903),(884,1720444883556900943),(899,138553766936697),(903,4169428084752130498582),(911,1585336894333083677),(928,130307430326404),(931,193520556818449),(941,633898146676441614016524451974),(945,227056064118871),(948,14093884491596093440062),(949,34156213156237184021954608),(968,2695489),(969,4685968444013859700798),(974,9408924972660920205478),(980,5866753748655930482824),(984,139653278580857),(985,569517103203430547493825347719),(1009,824246153117728888),(1012,716156463525953656),(1016,1139536614974398628),(1018,572010485164728342),(1022,131956697137257),(1028,15033630807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2717196,get4 s2717196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2717196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xf442c6830f0a0d 0x1b842c4806b079e 0x164404a8413053e 0xbb40e68247038a) (w 0x1640e080e7015e 0x1540f6811f01b6 0x15600280a9001e 0x4b408f826900f1)) (q (w 0x15428a82a903da 0x1404180a9001e 0x17f41e8806480ab 0xbe42f582c5024e) (w 0x16ec05785f505d2 0x39c0fc81cd012a 0x16ea02cc005023e 0x85c042819b0046))) (q (q (w 0xdc411080cd0482 0x164c2fa81b5055e 0x1408f81e90a82 0x9043f181828047) (w 0x6d415780ff019a 0xcb419e85930a7a 0xaec1da81e90a06 0x1410585f50bd6)) (q (w 0x7a402c85a880cb 0x15404185210bf6 0x16a402385d280b3 0x36c2c981e900b2) (w 0x1542fd80830a42 0x17e02f85a880b3 0x17ec041852103d2 0x8c02f406b80aa)))) (q (q (q (w 0x20c29085410bea 0xdcc02c85c70bf6 0x1942d4402380aa 0x171c01185d3008e) (w 0x20c290837300b2 0x16ea011c0550bf6 0x16a415c82ed01b2 0xd8c0f4806b0fe2)) (q (w 0x164c08f830f0682 0x20c290835f006a 0x17e00280550bf6 0x20c02f8059054d) (w 0x1960f4859280b3 0x11c23085a90486 0x8c2fe80590ba6 0x14842fd805f0bd6))) (q (q (w 0x8e00280550106 0x8b2017c02f0b3d 0x14110808905f6 0xd040c6836c808f) (w 0x47c0118435061e 0x15042f54055800a 0x15401781eb0bea 0xfc16881b7008e)) (q (w 0xc7412681cd0392 0x244061811f0636 0x7c40028023086a 0x127c16b402f8046) (w 0x10740114059869a 0x1f402c822480bf 0x1404882fd05fe 0x1ae052870e80b3))))) (q (q (q (q (w 0x4ac22a84d7010d 0xd6c0a5832d0992 0xcac00d808f02ce 0x14f402c852b045a) (w 0xb14174829300d6 0x10742fe85f50bd6 0x6dc023847300aa 0xbf40e6824d05a2)) (q (w 0xc6c18e803f0392 0x10d404880c3023e 0x7c4002802f0046 0x14049401b8046) (w 0xfe41988204805f 0xf4413586e90c16 0xcca01fc1cf0b06 0xc4c147817101fa))) (q (q (w 0x26c29e82510696 0x2022023c2c50132 0x140084055818a 0x55427f814c8023) (w 0x4411081af02b6 0x7a02cc005023e 0xc5403a82c70dce 0x10d41af830f0682)) (q (w 0x1408f80110046 0x183c273803e803f 0x132426685030326 0xba4140827d0ed6) (w 0x174c237832b03fa 0x14ac2f781cf086a 0x142fa83d1088a 0x47c01780230632)))) (q (q (q (w 0x7c2f585f5058a 0x7b40f485a900b2 0x4a01fc0050036 0x12b419981ad0082) (w 0x171c05080270526 0xb1408f8011007e 0x16400f85eb0bea 0x6c0f681e90b52)) (q (w 0xae41b74013800a 0xa0c03d81cd049a 0x9e00286a30196 0x18c127818508b9) (w 0xfe00281cd05fa 0x2542dd802d0051 0x11fc0d6814b007e 0x4409f80270062))) (q (q (w 0xba419582f9058a 0x19fc02384d3090e 0xc642e982810996 0x8c08f802f0a56) (w 0x16a402c85f5003e 0x7b400985fd03d2 0x58a013c0050036 0x18c1238203009e)) (q (w 0xc40d6814b026a 0x25406580390b76 0x9c143810900f6 0x132c243867f008e) (w 0xc642e9828109a6 0x4400f802305f2 0xbc29580590bea 0x17f40f485a9023e)))))) (q (q (q (q (q (w 0x1400d81ed0026 0xa62a98280804f 0x14f419980730959 0x174c233821101ea) (w 0x28400282930052 0x4c2fe80270b8e 0x17d416285eb0a56 0x47c02c801f005e)) (q (w 0x6c0f681e90b52 0x2aa009c0050046 0x67a00dc0050122 0x4e40a6815101c2) (w 0x67c078814a803f 0xabc08f806d00c6 0x1482011c0050272 0x17c0098593060e))) (q (q (w 0x36c2c94027800a 0x1aea014c01300be 0x96428183330f22 0x17d419f822f01c2) (w 0x16ec00f83890442 0x47c15780110412 0xa4c01381b5019a 0xd42f580290b8e)) (q (w 0x1402f80130b26 0x8c00885ba803f 0x164c0da80cd023e 0x17c00f85a90026) (w 0x10c0a14013800a 0x9540b1401f853e 0x5440b281350482 0x8e002803d02aa)))) (q (q (q (w 0x2340a881370481 0x8c14f801f0086 0x71200fc00500fe 0x140e44023800a) (w 0xa600281cc804f 0x252016c0050109 0x140da402f800a 0xfe00281b6806b)) (q (w 0x1942020c00501cd 0x141154047800a 0x1660028240809f 0x98202fc0050489) (w 0x140c44063800a 0x1c600281fe80db 0x862039c00504f5 0x1414c4075800a))) (q (q (w 0x1fe00282b280fb 0x2a041c0050385 0x14169400b800a 0x21e00282d6810b) (w 0x322044c00505d9 0x14083408f800a 0x256002823a8127 0x14204dc0050351)) (q (w 0x140484051800a 0x28600280c28123 0x472054c005038d 0x1408b40ab800a) (w 0x2f600283228167 0x9b2046c0050119 0x141ab40c3800a 0x32e00282ce8193))))) (q (q (q (q (w 0xd72066c0050581 0x1415840d3800a 0x16002802481b3 0x9602480690ba5) (w 0x1a02fc05f00b1 0xc22003c06705e6 0x4c09880130636 0x1a620e853e80cf)) (q (w 0x7b41aa40db8026 0x7b42d440dd8026 0x37403240df8b02 0x37e03380df00cb) (w 0x1d60448075053d 0x6e222801b03e9 0x386016802f053d 0x39e01780ab004d))) (q (q (w 0x1b4414f802d011d 0xd400d80cb01ce 0x16403a401b81be 0x94c0ef81330272) (w 0x4c2075c0350186 0x23a00dc0130036 0x39c14f802d016e 0x1674016c0350196)) (q (w 0xd9200dc0df0036 0x1ea4281408f8762 0x2e206fc031016f 0x9c205cc3590c52) (w 0x3b602081af08d6 0x2bc07680b30c2d 0x2ae0558028815f 0x24e0448093053e)))) (q (q (q (w 0xd406580cd00e9 0x98c20f80d880eb 0x1d406e40cb8026 0xa7c01780aa819b) (w 0x6c06680ca805f 0xbe044802e8157 0x22600980ab0361 0x2ae04480130b95)) (q (w 0x25c00340cb8016 0x1f422181870856 0xbc001803b04fe 0x3b423581af0082) (w 0x28405780510222 0x8fc174801c8007 0xc2fa80750b26 0x1e2e9853d0676))) (q (q (w 0x2a40e9807b0071 0xa74197813d070e 0x9ac22385eb079e 0x1324243860f0896) (w 0xbc174835909a6 0x1140028316803b 0x2ec0af81f7009a 0x7441bb40058a92)) (q (w 0xfe40cc84e309ae 0x17ac1e880cf000a 0xcb419883390a92 0xbc3fe82e9003a) (w 0x1042f085b905f2 0x18c2fa80a10a42 0xc003801301ca 0x6c05585c70ba6))))))) (q (q (q (q (q (q (w 0x2fa001c0890196 0x4c2f08005801e 0xaac24b8052800f 0x13142848175025e) (w 0xe3418582a305d6 0xca431f81970526 0x160c19a8303064e 0x8dc29585ef039e)) (q (w 0xc29e80a50b52 0x1c29e80a50fea 0x6e001800f0016 0x4940d080590125) (w 0xb7c281809d01f2 0x1d8c26483590e8e 0xcd4048800f0036 0x26c00785210006))) (q (q (w 0xc00384230006 0x6c00285f48037 0x108c04040058006 0x140f485a10b52) (w 0x1600980030606 0x1640b1803f0109 0x6e16181530192 0xe140b782cd0541)) (q (w 0x5cc09b83e10322 0x16405c8793094e 0x140c04982eb0412 0xb0c00d809d007a) (w 0x3c2d485eb046e 0xc00283350606 0xc04d800f0a42 0x1400785f4800b)))) (q (q (q (w 0x1c21180030136 0x7ec04040058006 0x14086841d0606 0x3c04d40058006) (w 0x762c2805e800f 0x14842c980d3017a 0x14001809b000e 0x4c383400581b6)) (q (w 0x4e402c802e800f 0x15400240398266 0x3c2d540058006 0xd1c290403b8b52) (w 0x11605a85fa8083 0x164a003c0070bf5 0x6742fa404d80f2 0x14050880880a3))) (q (q (w 0x30c04a40058006 0xcd402e40398072 0x14e001803b000a 0x26c05e800f0039) (w 0x13401a80e70082 0x76001830300a6 0x4c2f081e10bc5 0x13d425f809e80ab)) (q (w 0x17615687690226 0x1741198265018d 0x1c7c24c808302e6 0x1bc26484e305c6) (w 0xcd41c583d10d8e 0x4a4345405d8186 0x17bc295805d0bd6 0x1c007807f0b72))))) (q (q (q (q (w 0xfd42388335003a 0xec02a8445000a 0xc1818053009a 0xe4026400781b6) (w 0xc0c020804501c6 0x1c05080050006 0xa002c01300d2 0xc64001c0050092)) (q (w 0x1e18e8002800b 0x4c200ec7e301d5 0x152002c013000a 0x141818039883e) (w 0x4c2f0803b883a 0xc0c0c08002808b 0x126009803b000a 0x1242fd84230089))) (q (q (w 0xec29f40458076 0x14f433d80048093 0x11401a80e7003a 0x17ec0038041002a) (w 0x124002803b0006 0x30404540038026 0x1600180130bc2 0x171c2fa82e10bf9)) (q (w 0x1e002841f0006 0x94295833701a9 0x14f418e80a50016 0xc0c020800f009a) (w 0xc04d8005000e 0x5620f8004800f 0x3c29e806b0049 0x13418e800300ce)))) (q (q (q (w 0x1c03383030082 0x1dc2fe40078136 0xd343d9401d8006 0x2cc0b1805b026a) (w 0xa4056803d007e 0x1fa2017c02f010a 0x240a78155002e 0x65428180f9013a)) (q (w 0x74005831d031e 0x3a41804009801e 0x8a410783cf0506 0x129416484d70cfe) (w 0x5e14982e90946 0x3426b815f0055 0x74c118837902f6 0x2400b826703a2))) (q (q (w 0x82402c817304be 0xe2c1d182e9005e 0x94295801d00a2 0xc742fe800b00da) (w 0x104007804d008e 0x98c00380670606 0x26c002858306e6 0x108c03280030026)) (q (w 0x1b435c4005800a 0xb401c4007853e 0x12a004c00504c6 0x1a007c03504b6) (w 0x1074004400781c2 0x2cc0eb804e8013 0x7740ec80210c46 0x39c03980070272)))))) (q (q (q (q (q (w 0x17f4003c00f006a 0x98c1b98361000a 0x1600980030012 0x2600980030f61) (w 0x1e72007c06500cd 0xf40a281470eb6 0xb0c22f801b003e 0x17f42f080d107ba)) (q (w 0x3c18180050bd6 0x4c00180150a42 0x178400580d0802f 0x62005c013002a) (w 0x37a00cc2e9014a 0x494049401b8686 0xbbc103850300b2 0xaf419483b3068a))) (q (q (w 0x142f585fd0bc2 0x4c00185210122 0x135408a808e803b 0x16425780290882) (w 0xcb41828207054a 0xc401980b6803f 0x1784142801f0b8a 0x4c00180990bfa)) (q (w 0x7cc148863a803f 0xb2c1a882ab096e 0x142f58327003e 0x6429e801d05d2) (w 0x108c2fd85830bde 0x244131806d0bc2 0x2c29585fd0a42 0x29c00b85f50ffa)))) (q (q (q (w 0x3c00a85930146 0x1a8a00fc0030026 0x19fc2f082850036 0x4c174835b0996) (w 0x8241d8823c8037 0x98c01b86bb05de 0x5dc0ab402586a6 0x65435d80d700c2)) (q (w 0x24404e87a88053 0x140c01280288057 0xafc000848b0056 0x12a424784e70036) (w 0x7c1ad84d3099a 0x26405380a303a6 0x17ec17485210122 0x14ac00c853d0846))) (q (q (w 0x5c2fa87fd0016 0x17bc2f08593001e 0x600980150b06 0x110420c8741010d) (w 0x6e009808d010a 0xf64281832d0929 0x98c0b98057064a 0xd4c00285eb0bfa)) (q (w 0x6a00fc0030bea 0x11f426f801f00b2 0x74000817b001a 0x108c2fd80190a7a) (w 0xba4005852b00da 0x24400b85f50ffa 0x17842f7858304c6 0x148400785930bfa))))) (q (q (q (w 0x60018013002a 0x3141a98809001d 0x40406840018002 0x42e9800f0606) (w 0x4c00a85e10b26 0xd8400385ec8003 0x382003c0130006 0x8c01381d70042)) (q (w 0x76400486230166 0x98c003813b03ba 0x1e0008035000a 0x2c402181d70119) (w 0xa7c01081d68013 0x1b3401a80110046 0x9740598009005a 0x4ec0ee81d90c46))) (q (q (w 0xd400385fd0bd6 0xc13180050002 0xc3d885fc8003 0x1c42fd40038026) (w 0x108c00085a90006 0x980150bc2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h20 h28 h36 h44 h58 h64 h81 h92 h106 h108 h110 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2717196 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1488 85),Z2890,(R (R u1 Z18 1) u5 5)⟩,⟨(R u106 Z489 106),(R u101 (R u65 Z1704 65) 101),Z3328,(R u106 Z489 106)⟩,⟨Z813,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3910,Z813⟩,⟨(R u85 Z1166 85),(R Z2642 u123 123),Z4050,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1541,(R u58 (R u57 Z2950 57) 58),(R u65 Z116 65)⟩,⟨Z522,(R Z1813 u100 100),Z3613,Z522⟩,⟨Z925,(R u101 Z2317 101),(R Z3937 u124 124),Z925⟩,⟨Z1218,Z2686,Z4071,Z1218⟩⟩,⟨⟨Z179,Z1580,(R (R Z3209 u110 110) u122 122),Z179⟩,⟨Z560,(R u101 Z1932 101),Z3721,Z560⟩,⟨Z982,Z2416,(R Z3981 u20 20),Z982⟩,⟨(R Z1282 u81 81),Z2794,Z4124,(R Z1282 u81 81)⟩⟩,⟨⟨(R Z378 u16 16),Z1603,Z3293,(R Z378 u16 16)⟩,⟨(R Z719 u110 110),(R u36 Z2016 36),Z3825,(R Z719 u110 110)⟩,⟨(R u85 Z1073 85),(R Z2537 u81 81),(R (R Z4031 u20 20) u124 124),(R u85 Z1073 85)⟩,⟨(R Z1393 u123 123),Z2839,(R Z4145 u124 124),(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1500,Z2909,(R u65 Z25 65)⟩,⟨Z497,(R u106 Z1756 106),Z3341,Z497⟩,⟨Z819,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3922 u20 20),Z819⟩,⟨(R u85 Z1170 85),Z2647,Z4056,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1545,(R u121 Z3132 121),(R u65 Z128 65)⟩,⟨Z539,(R (R u36 Z1844 36) u44 44),Z3619,Z539⟩,⟨(R Z934 u81 81),Z2344,Z3953,(R Z934 u81 81)⟩,⟨Z1222,(R u101 (R u85 Z2736 85) 101),(R Z4076 u124 124),Z1222⟩⟩,⟨⟨Z284,Z1585,(R (R (R Z3233 u59 59) u61 61) u64 64),Z284⟩,⟨(R u28 Z579 28),(R u101 Z1938 101),Z3758,(R u28 Z579 28)⟩,⟨Z1031,Z2426,Z4001,Z1031⟩,⟨(R (R Z1338 u92 92) u122 122),Z2799,Z4131,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z404,Z1635,Z3304,Z404⟩,⟨Z751,(R u36 Z2028 36),Z3830,Z751⟩,⟨(R u85 Z1106 85),(R Z2588 u122 122),Z4035,(R u85 Z1106 85)⟩,⟨(R u28 Z1400 28),Z2850,Z4150,(R u28 Z1400 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1527,(R u121 Z2940 121),(R u65 Z63 65)⟩,⟨(R u106 Z501 106),(R u36 Z1770 36),Z3432,(R u106 Z501 106)⟩,⟨Z825,(R u108 Z2203 108),Z3926,Z825⟩,⟨Z1196,(R u36 Z2655 36),Z4061,Z1196⟩⟩,⟨⟨Z141,Z1554,(R u121 Z3144 121),Z141⟩,⟨Z546,(R u101 Z1891 101),Z3654,Z546⟩,⟨(R Z957 u20 20),Z2385,Z3965,(R Z957 u20 20)⟩,⟨Z1227,Z2753,Z4086,Z1227⟩⟩,⟨⟨(R Z298 u69 69),Z1589,Z3251,(R Z298 u69 69)⟩,⟨(R u108 Z609 108),(R u101 Z1986 101),Z3763,(R u108 Z609 108)⟩,⟨(R Z1039 u92 92),Z2430,(R Z4018 u20 20),(R Z1039 u92 92)⟩,⟨(R u28 Z1346 28),Z2811,Z4136,(R u28 Z1346 28)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1654 u92 92),(R Z3315 u124 124),(R u65 Z441 65)⟩,⟨Z776,Z2045,Z3880,Z776⟩,⟨(R u85 Z1112 85),(R Z2593 u122 122),Z4041,(R u85 Z1112 85)⟩,⟨(R u28 Z1407 28),Z2856,(R Z4157 u124 124),(R u28 Z1407 28)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1536,(R u121 Z2944 121),(R u65 Z68 65)⟩,⟨Z512,Z1808,Z3506,Z512⟩,⟨Z921,(R u108 (R u106 Z2250 106) 108),Z3932,Z921⟩,⟨Z1214,(R u36 Z2664 36),Z4065,Z1214⟩⟩,⟨⟨Z172,Z1563,Z3199,Z172⟩,⟨Z555,(R u101 Z1898 101),Z3668,Z555⟩,⟨Z970,Z2390,Z3973,Z970⟩,⟨(R u121 Z1271 121),Z2790,(R Z4097 u124 124),(R u121 Z1271 121)⟩⟩,⟨⟨Z335,Z1596,(R Z3260 u123 123),Z335⟩,⟨Z656,(R u101 Z1997 101),Z3787,Z656⟩,⟨(R u85 Z1060 85),(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z4024 u20 20),(R u85 Z1060 85)⟩,⟨(R (R Z1389 u92 92) u123 123),Z2830,Z4141,(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨Z455,(R Z1658 u92 92),Z3321,Z455⟩,⟨Z808,(R u121 (R u106 Z2093 106) 121),Z3886,Z808⟩,⟨(R u85 Z1156 85),(R (R Z2618 u49 49) u59 59),Z4046,(R u85 Z1156 85)⟩,⟨(R u85 Z1475 85),(R Z2880 u64 64),Z4164,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1490 85),Z2902,(R u65 Z19 65)⟩,⟨(R u106 Z492 106),Z1712,Z3333,(R u106 Z492 106)⟩,⟨Z814,Z2170,(R Z3915 u124 124),Z814⟩,⟨(R u85 Z1167 85),(R Z2644 u123 123),Z4051,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1542,(R u58 (R u57 Z2951 57) 58),(R u65 Z117 65)⟩,⟨Z528,(R Z1814 u100 100),Z3614,Z528⟩,⟨Z927,(R u101 Z2322 101),Z3938,Z927⟩,⟨Z1219,(R (R Z2694 u100 100) u124 124),Z4072,Z1219⟩⟩,⟨⟨Z181,Z1582,(R (R Z3210 u110 110) u122 122),Z181⟩,⟨Z564,(R u101 Z1934 101),Z3722,Z564⟩,⟨(R Z988 u81 81),Z2420,Z3983,(R Z988 u81 81)⟩,⟨Z1288,Z2796,Z4125,Z1288⟩⟩,⟨⟨Z400,Z1606,Z3294,Z400⟩,⟨(R Z723 u110 110),Z2019,Z3826,(R Z723 u110 110)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2541,(R Z4032 u20 20),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u28 Z1395 28),Z2841,Z4146,(R u28 Z1395 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1503,Z2910,(R u65 Z27 65)⟩,⟨(R u106 Z498 106),(R u106 Z1758 106),Z3351,(R u106 Z498 106)⟩,⟨Z820,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3923,Z820⟩,⟨(R u85 Z1171 85),Z2648,Z4057,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1546,(R u121 Z3137 121),(R u65 Z129 65)⟩,⟨Z541,(R u37 (R Z1888 u5 5) 37),Z3620,Z541⟩,⟨Z936,Z2345,(R Z3958 u124 124),Z936⟩,⟨Z1223,(R u101 (R u85 Z2742 85) 101),Z4077,Z1223⟩⟩,⟨⟨Z285,Z1586,(R (R (R Z3234 u59 59) u61 61) u64 64),Z285⟩,⟨(R (R Z587 u16 16) u44 44),(R u101 Z1941 101),Z3760,(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1036 u92 92),Z2427,(R Z4011 u124 124),(R Z1036 u92 92)⟩,⟨(R Z1339 u122 122),Z2802,Z4132,(R Z1339 u122 122)⟩⟩,⟨⟨Z405,Z1642,Z3305,Z405⟩,⟨Z771,(R u36 Z2029 36),Z3861,Z771⟩,⟨(R u85 Z1107 85),(R Z2589 u122 122),Z4036,(R u85 Z1107 85)⟩,⟨(R u28 Z1401 28),Z2851,(R Z4151 u124 124),(R u28 Z1401 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1530,(R u121 Z2941 121),(R u65 Z64 65)⟩,⟨(R u106 Z504 106),(R u36 Z1773 36),Z3436,(R u106 Z504 106)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 Z2205 108),Z3927,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1198,Z2658,(R Z4062 u124 124),Z1198⟩⟩,⟨⟨(R u36 Z154 36),Z1557,Z3155,(R u36 Z154 36)⟩,⟨Z548,(R u101 Z1892 101),Z3656,Z548⟩,⟨Z967,Z2387,Z3966,Z967⟩,⟨Z1228,Z2765,Z4087,Z1228⟩⟩,⟨⟨(R Z323 u5 5),Z1591,Z3252,(R Z323 u5 5)⟩,⟨(R Z612 u92 92),(R u101 Z1987 101),Z3764,(R Z612 u92 92)⟩,⟨(R Z1040 u92 92),Z2435,(R Z4019 u20 20),(R Z1040 u92 92)⟩,⟨(R u28 Z1347 28),Z2823,(R Z4138 u124 124),(R u28 Z1347 28)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1655 u92 92),(R Z3316 u124 124),(R u65 Z443 65)⟩,⟨Z804,Z2047,Z3881,Z804⟩,⟨Z1129,Z2594,Z4042,Z1129⟩,⟨(R u28 Z1410 28),Z2858,Z4159,(R u28 Z1410 28)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1537,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z69 65)⟩,⟨Z518,Z1809,Z3524,Z518⟩,⟨Z922,(R u108 (R u106 Z2253 106) 108),Z3933,Z922⟩,⟨Z1215,Z2674,Z4066,Z1215⟩⟩,⟨⟨Z173,Z1566,(R (R Z3205 u110 110) u122 122),Z173⟩,⟨Z556,(R u101 (R Z1904 u69 69) 101),Z3670,Z556⟩,⟨Z971,Z2392,Z3974,Z971⟩,⟨(R u121 Z1274 121),Z2791,(R Z4098 u124 124),(R u121 Z1274 121)⟩⟩,⟨⟨Z343,Z1597,(R Z3262 u123 123),Z343⟩,⟨(R Z668 u69 69),(R u101 Z1998 101),Z3789,(R Z668 u69 69)⟩,⟨(R u85 Z1062 85),(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z4025 u20 20),(R u85 Z1062 85)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2832,Z4142,(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨Z459,(R u101 (R u65 Z1692 65) 101),Z3322,Z459⟩,⟨Z809,(R u121 (R u106 Z2096 106) 121),Z3901,Z809⟩,⟨(R u85 Z1157 85),(R Z2619 u59 59),(R Z4047 u124 124),(R u85 Z1157 85)⟩,⟨(R u85 Z1481 85),(R Z2881 u64 64),(R Z4165 u124 124),(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1493 85),Z2907,(R u65 Z21 65)⟩,⟨(R u106 Z495 106),(R u36 Z1728 36),Z3337,(R u106 Z495 106)⟩,⟨Z815,Z2188,Z3919,Z815⟩,⟨(R u85 Z1168 85),(R Z2645 u123 123),Z4052,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1543,(R u58 (R u57 Z2953 57) 58),(R u65 Z118 65)⟩,⟨Z531,(R (R u36 Z1839 36) u44 44),Z3616,Z531⟩,⟨Z929,(R Z2325 u110 110),Z3939,Z929⟩,⟨Z1220,(R u37 (R u21 Z2710 21) 37),Z4074,Z1220⟩⟩,⟨⟨Z184,Z1583,Z3211,Z184⟩,⟨Z565,(R u101 Z1935 101),Z3724,Z565⟩,⟨Z1018,Z2424,Z3985,Z1018⟩,⟨(R (R Z1336 u92 92) u122 122),Z2797,Z4128,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z401,(R u28 Z1611 28),Z3299,Z401⟩,⟨Z724,(R u36 Z2022 36),Z3828,Z724⟩,⟨(R u85 Z1103 85),(R Z2564 u49 49),(R Z4033 u20 20),(R u85 Z1103 85)⟩,⟨(R u28 Z1397 28),Z2842,Z4147,(R u28 Z1397 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1512,Z2911,(R u65 Z32 65)⟩,⟨Z499,(R Z1761 u100 100),Z3390,Z499⟩,⟨Z822,(R (R Z2195 u44 44) u59 59),Z3924,Z822⟩,⟨Z1180,(R u36 Z2650 36),Z4058,Z1180⟩⟩,⟨⟨(R u65 Z130 65),Z1550,(R u121 Z3138 121),(R u65 Z130 65)⟩,⟨Z543,(R u101 Z1889 101),Z3652,Z543⟩,⟨Z954,Z2382,Z3960,Z954⟩,⟨Z1225,(R u101 (R u85 Z2745 85) 101),Z4078,Z1225⟩⟩,⟨⟨Z292,Z1587,(R (R Z3236 u59 59) u64 64),Z292⟩,⟨(R u108 Z598 108),Z1958,Z3761,(R u108 Z598 108)⟩,⟨(R Z1037 u92 92),Z2428,Z4013,(R Z1037 u92 92)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2803,Z4133,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z434 65),Z1646,Z3306,(R u65 Z434 65)⟩,⟨Z772,(R u36 Z2030 36),Z3868,Z772⟩,⟨(R u85 Z1109 85),(R Z2591 u122 122),Z4037,(R u85 Z1109 85)⟩,⟨(R u28 Z1404 28),Z2852,Z4153,(R u28 Z1404 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1532,(R u121 Z2942 121),(R u65 Z65 65)⟩,⟨(R u106 Z505 106),Z1782,Z3439,(R u106 Z505 106)⟩,⟨Z883,Z2214,Z3930,Z883⟩,⟨Z1202,(R u36 Z2659 36),Z4063,Z1202⟩⟩,⟨⟨(R u36 Z159 36),Z1559,Z3158,(R u36 Z159 36)⟩,⟨Z550,(R u101 Z1894 101),Z3663,Z550⟩,⟨Z968,Z2388,Z3971,Z968⟩,⟨(R u121 Z1265 121),Z2766,Z4088,(R u121 Z1265 121)⟩⟩,⟨⟨Z331,Z1592,(R Z3258 u123 123),Z331⟩,⟨Z645,(R u101 Z1995 101),Z3776,Z645⟩,⟨(R Z1041 u92 92),(R (R Z2456 u44 44) u64 64),(R Z4020 u20 20),(R Z1041 u92 92)⟩,⟨(R (R Z1367 u25 25) u59 59),Z2824,Z4139,(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),Z1656,Z3317,(R u65 Z447 65)⟩,⟨Z805,Z2053,Z3883,Z805⟩,⟨(R u21 Z1142 21),(R (R Z2615 u49 49) u59 59),Z4043,(R u21 Z1142 21)⟩,⟨(R u28 Z1413 28),Z2859,(R Z4162 u124 124),(R u28 Z1413 28)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1538,(R u58 (R u57 Z2947 57) 58),(R u65 Z71 65)⟩,⟨Z519,Z1811,Z3525,Z519⟩,⟨Z923,(R u108 (R u106 Z2262 106) 108),Z3935,Z923⟩,⟨Z1216,Z2677,Z4069,Z1216⟩⟩,⟨⟨Z175,Z1571,(R Z3206 u122 122),Z175⟩,⟨Z557,Z1905,Z3716,Z557⟩,⟨Z972,Z2401,(R Z3978 u124 124),Z972⟩,⟨(R u121 Z1277 121),Z2792,Z4099,(R u121 Z1277 121)⟩⟩,⟨⟨Z344,Z1598,(R Z3263 u123 123),Z344⟩,⟨(R Z669 u69 69),(R u101 Z2000 101),Z3791,(R Z669 u69 69)⟩,⟨(R u85 Z1066 85),(R u108 Z2468 108),(R Z4026 u20 20),(R u85 Z1066 85)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2837,Z4143,(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨Z471,(R u101 (R u65 Z1698 65) 101),Z3325,Z471⟩,⟨Z811,(R u121 (R u106 Z2100 106) 121),Z3902,Z811⟩,⟨(R u85 Z1158 85),Z2639,Z4048,(R u85 Z1158 85)⟩,⟨(R u85 Z1482 85),(R Z2884 u64 64),(R Z4166 u124 124),(R u85 Z1482 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1496,Z2908,(R u65 Z23 65)⟩,⟨Z496,(R u106 Z1755 106),Z3339,Z496⟩,⟨Z817,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3920,Z817⟩,⟨(R u85 Z1169 85),(R Z2646 u123 123),Z4055,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1544,(R u58 (R u57 Z2955 57) 58),(R u65 Z127 65)⟩,⟨Z532,(R (R u36 Z1843 36) u44 44),Z3618,Z532⟩,⟨(R Z932 u81 81),Z2333,Z3944,(R Z932 u81 81)⟩,⟨Z1221,(R u37 (R u21 Z2716 21) 37),Z4075,Z1221⟩⟩,⟨⟨(R Z189 u100 100),Z1584,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z189 u100 100)⟩,⟨(R u28 Z568 28),(R u101 Z1937 101),Z3756,(R u28 Z568 28)⟩,⟨Z1027,Z2425,Z3987,Z1027⟩,⟨(R (R Z1337 u92 92) u122 122),Z2798,(R Z4130 u124 124),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z402,(R (R Z1630 u16 16) u64 64),Z3300,Z402⟩,⟨(R Z749 u16 16),Z2025,Z3829,(R Z749 u16 16)⟩,⟨(R u85 Z1104 85),Z2586,Z4034,(R u85 Z1104 85)⟩,⟨(R u28 Z1398 28),Z2849,Z4148,(R u28 Z1398 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1514,(R u121 Z2939 121),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u106 Z500 106),Z1765,Z3399,(R u106 Z500 106)⟩,⟨Z823,(R u108 Z2201 108),Z3925,Z823⟩,⟨Z1182,(R u36 Z2653 36),Z4060,Z1182⟩⟩,⟨⟨Z139,Z1553,(R u121 Z3143 121),Z139⟩,⟨Z544,(R u101 Z1890 101),Z3653,Z544⟩,⟨Z956,Z2383,Z3964,Z956⟩,⟨Z1226,(R u101 (R u85 Z2746 85) 101),Z4084,Z1226⟩⟩,⟨⟨(R Z296 u69 69),Z1588,Z3247,(R Z296 u69 69)⟩,⟨(R u108 Z600 108),(R u101 Z1985 101),Z3762,(R u108 Z600 108)⟩,⟨Z1038,Z2429,(R Z4017 u20 20),Z1038⟩,⟨Z1341,Z2806,Z4134,Z1341⟩⟩,⟨⟨(R u65 Z440 65),(R Z1653 u92 92),(R Z3311 u124 124),(R u65 Z440 65)⟩,⟨Z775,Z2031,Z3875,Z775⟩,⟨(R u85 Z1111 85),(R Z2592 u122 122),Z4040,(R u85 Z1111 85)⟩,⟨(R u28 Z1406 28),Z2855,(R Z4156 u124 124),(R u28 Z1406 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1533,(R u121 Z2943 121),(R u65 Z67 65)⟩,⟨Z506,Z1785,Z3467,Z506⟩,⟨Z920,(R Z2222 u123 123),Z3931,Z920⟩,⟨Z1213,(R u36 Z2661 36),Z4064,Z1213⟩⟩,⟨⟨(R Z162 u20 20),Z1560,Z3193,(R Z162 u20 20)⟩,⟨Z554,(R u101 Z1895 101),Z3665,Z554⟩,⟨Z969,Z2389,Z3972,Z969⟩,⟨(R u121 Z1268 121),Z2767,Z4096,(R u121 Z1268 121)⟩⟩,⟨⟨Z334,Z1595,(R Z3259 u123 123),Z334⟩,⟨Z648,(R u101 Z1996 101),Z3784,Z648⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z4021 u20 20),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1384,Z2829,Z4140,Z1384⟩⟩,⟨⟨(R u65 Z449 65),(R Z1657 u92 92),Z3318,(R u65 Z449 65)⟩,⟨Z806,(R Z2058 u100 100),Z3885,Z806⟩,⟨(R u21 Z1145 21),(R (R Z2616 u49 49) u59 59),Z4045,(R u21 Z1145 21)⟩,⟨Z1447,Z2865,Z4163,Z1447⟩⟩⟩,⟨⟨⟨Z87,Z1539,(R u58 (R u57 Z2948 57) 58),Z87⟩,⟨Z521,(R Z1812 u100 100),Z3572,Z521⟩,⟨Z924,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3936,Z924⟩,⟨Z1217,Z2680,Z4070,Z1217⟩⟩,⟨⟨Z178,Z1572,(R (R Z3207 u110 110) u122 122),Z178⟩,⟨Z558,(R u37 Z1907 37),Z3719,Z558⟩,⟨Z980,Z2411,Z3980,Z980⟩,⟨(R u121 Z1280 121),Z2793,Z4100,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z352 u69 69),Z1599,Z3292,(R Z352 u69 69)⟩,⟨(R Z670 u69 69),Z2011,Z3820,(R Z670 u69 69)⟩,⟨(R u85 Z1068 85),(R u121 Z2516 121),(R Z4029 u20 20),(R u85 Z1068 85)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2838,Z4144,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z488,(R u101 (R u65 Z1703 65) 101),Z3327,Z488⟩,⟨Z812,(R u106 Z2152 106),Z3905,Z812⟩,⟨(R u85 Z1159 85),(R Z2641 u123 123),Z4049,(R u85 Z1159 85)⟩,⟨(R u85 Z1487 85),(R Z2885 u64 64),Z4167,(R u85 Z1487 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

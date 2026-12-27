import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2696165 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 110514274869385) (lf 132507192058031)) (node (node (lf 92919001391241) (lf 1835104) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446953) (lf 123709085573321) (lf 68727732019293)) (node (node (lf 47832446984199) (lf 138552693194836) (lf 47832446984199) (lf 47832446984199)) (lf 4094124083) (lf 53332555767885) (lf 3490073)) (node (lf 106113677910169) (lf 106115557105825) (lf 1044961022799544484) (lf 3408201))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 1794255) (lf 141303419347153)) (node (node (lf 7674638247921714299016) (lf 138549069316126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 5839167571) (lf 1153060609606910140)) (node (lf 100615985488007) (lf 11658630518499585720364) (lf 1135030266232471756) (lf 3408169)) (node (lf 55528894275589) (lf 55531042086981) (lf 9076870068535266164902) (lf 3424597))) (node (node (node (lf 9597689991) (lf 100065222246416) (lf 9597689991) (lf 9597689991)) (lf 11611185293) (lf 14832738445) (lf 2023651)) (node (node (lf 29138736029715) (lf 126455917625396) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834789) (lf 51132995510293) (lf 141303419248833)) (node (lf 1261025489527685128) (lf 35738356211743) (lf 6510321745) (lf 3424565)) (node (lf 30239724216359) (lf 1630279) (lf 15638012073) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 109961363914776) (lf 22541666230281) (lf 22541666230281)) (lf 11745419407) (lf 1712209) (lf 17181884648)) (node (node (lf 117110136283269) (lf 125357211287616) (lf 117110136283269) (lf 117110136283269)) (lf 34638307680295) (lf 1540278906820018198) (lf 3547567)) (node (lf 88521357615255) (lf 105015642808479) (lf 194620404039779) (lf 3408193)) (node (lf 127005875314855) (lf 127008023109831) (lf 139104396091565) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 128106595131529) (lf 131407076245678)) (node (node (lf 6198790635083801870468) (lf 2064508) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91882494582086001678942224) (lf 123709085556937) (lf 1711436586065690684)) (node (node (lf 87421443301523) (lf 131955757547606) (lf 87421443301523) (lf 87421443301523)) (lf 12685107355) (lf 12839366271999406669900) (lf 3326235)) (node (lf 123708011454623) (lf 869299194305052832) (lf 61029808136231) (lf 3539273))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 6241787981) (lf 9445818464107210014928)) (node (node (lf 1204243) (lf 109962437656616) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 5839151123) (lf 1007727)) (node (lf 6715326495144419672198) (lf 139101174472891) (lf 6510272591) (lf 3522857)) (node (lf 99517413531813) (lf 11953940565911115702276) (lf 16175145191) (lf 3359063))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 663631) (lf 2056403)) (node (node (lf 46730922074117) (lf 109963377180726) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136125476) (lf 12544200348022960848916) (lf 3195139)) (node (lf 720660063086346376) (lf 4362592287) (lf 1585320401323032608) (lf 3359031)) (node (lf 56628540153895) (lf 47833655336967) (lf 62129722662989) (lf 3490145))) (node (node (node (lf 79790579942186610048679940) (lf 125354526933016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1450033) (lf 53331750395977) (lf 2097384)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 1396149973036711958) (lf 1108003719927611542) (lf 3326217)) (node (lf 1318945) (lf 1581121) (lf 59930162520101) (lf 3522881)) (node (lf 819750800968704134) (lf 963883583378350214) (lf 1080994217999302828) (lf 3506535)))) (node (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957412) (lf 1044945627757707400) (lf 62129856716849)) (node (node (lf 87420906365063) (lf 105563719991326) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607919) (lf 132506252353737) (lf 1711436585126035516)) (node (node (lf 100615985504407) (lf 138553498501216) (lf 100615985504407) (lf 100615985504407)) (lf 1548349) (lf 139103322218715) (lf 3227941)) (node (lf 123708011454609) (lf 1153027620096835744) (lf 1612349146650951718) (lf 3260747))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 7315497029) (lf 1007715)) (node (node (lf 10134659219) (lf 125355600674856) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 14295916691) (lf 17249050865)) (node (lf 1253401) (lf 139101174472877) (lf 794655) (lf 3309867)) (node (lf 125905424130181) (lf 117111478853765) (lf 16175145189) (lf 3490135))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 909391) (lf 1728691)) (node (node (lf 10182981044251920580612) (lf 125356540198966) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 103915996995749) (lf 121510330671253) (lf 3293443)) (node (lf 87971199090824) (lf 4228309039) (lf 140752589652176) (lf 3506487)) (node (lf 56628540137479) (lf 12027664488512367419398) (lf 68726792429645) (lf 3309923))) (node (node (node (lf 92919001325703) (lf 1294366) (lf 92919001325703) (lf 92919001325703)) (lf 35737416622097) (lf 53331750395921) (lf 8389615675)) (node (node (lf 17044108140551) (lf 126457259802696) (lf 17044108140551) (lf 17044108140551)) (lf 105015642742935) (lf 745555) (lf 3277077)) (node (lf 35736342749201) (lf 11806208975238779502624) (lf 1603340847750594596) (lf 3260741)) (node (lf 26940786663461) (lf 44535120453701) (lf 7584211047) (lf 3309933)))) (node (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 745551) (lf 13577312605488510795824)) (node (node (lf 113811198713999) (lf 123155906297886) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833321) (lf 8855446076609906966728) (lf 139105067180221)) (node (node (lf 118209782161559) (lf 131956831289446) (lf 118209782161559) (lf 118209782161559)) (lf 35738221977645) (lf 139103322218701) (lf 3227943)) (node (lf 29139809902597) (lf 42336097181701) (lf 9076870068535266394310) (lf 3293521))) (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 15906513101) (lf 811059)) (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 981902380739747986) (lf 141304224555201)) (node (lf 18143619751945) (lf 35738356244535) (lf 712735) (lf 3309873)) (node (lf 810742502202318980) (lf 125908377182341) (lf 15638241449) (lf 3277149))) (node (node (node (lf 40134925950983) (lf 92369177608216) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 16040714439) (lf 2023607)) (node (node (lf 117110136283283) (lf 109964048269376) (lf 117110136283283) (lf 117110136283283)) (lf 99517749035156) (lf 120960574849172) (lf 3449251)) (node (lf 119857371898002) (lf 106115691372719) (lf 140752589553824) (lf 3178813)) (node (lf 100617059377319) (lf 127007486189767) (lf 13429788191944442740780) (lf 3424613))) (node (node (node (lf 110510650499205) (lf 1572928) (lf 110510650499205) (lf 110510650499205)) (lf 62125695672361) (lf 62128917192721) (lf 16980599003)) (node (node (lf 47830433718279) (lf 123159530176596) (lf 47830433718279) (lf 47830433718279)) (lf 1107986125593821334) (lf 1810525) (lf 3375385)) (node (lf 53330676293657) (lf 1441187619047604256) (lf 130307766132901) (lf 3227975)) (node (lf 1333091880732508196) (lf 1477220814650114056) (lf 7584210991) (lf 3309935))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (lf 92919941079177) (lf 128107132035271) (lf 131407143362735)) (node (node (lf 110511187435657) (lf 1867876) (lf 110511187435657) (lf 110511187435657)) (lf 62125695639569) (lf 132505178595529) (lf 68727731888189)) (node (node (lf 84022336846697872777953286) (lf 123159664394326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8254906427) (lf 68725987057749) (lf 3522841)) (node (lf 123705863954585) (lf 141300197728433) (lf 1062975421309026468) (lf 3424585))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 14631420108) (lf 141303419347121)) (node (node (lf 7674638256168252850316) (lf 98967321215016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320616) (lf 6107603027) (lf 1153060609606779068)) (node (lf 118208171532423) (lf 11658900736126696767532) (lf 6510305367) (lf 3424553)) (node (lf 10773132750418941878276) (lf 55531042021381) (lf 9076870067985174806694) (lf 3473749))) (node (node (node (lf 10134560903) (lf 105562780467216) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 8707854109071898083468) (lf 2023635)) (node (node (lf 46730922074131) (lf 131953475846196) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834773) (lf 1531274456545771588) (lf 1157563658807279808)) (node (lf 1261025489527668744) (lf 4362592311) (lf 6510321697) (lf 3473717)) (node (lf 25841275035655) (lf 47834058006599) (lf 8855486620552901755048) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 116558433779736) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 53331750412361) (lf 17181884648)) (node (node (lf 810731505810817156) (lf 126456722931776) (lf 810731505810817156) (lf 810731505810817156)) (lf 34638307680279) (lf 135254360342726) (lf 3383707)) (node (lf 7010483411371519295630) (lf 864796144299327662) (lf 15504023779) (lf 3440961)) (node (lf 127005875364007) (lf 118211393151111) (lf 139104127590605) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 1044949476249747652) (lf 1974385)) (node (node (lf 7379454313395251101828) (lf 92369580261406) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 91882494649641645491191824) (lf 132505178579145) (lf 1711436586065559612)) (node (node (lf 100615582834835) (lf 125359358771296) (lf 100615582834835) (lf 100615582834835)) (lf 16845873339) (lf 12839492374438441861196) (lf 3211553)) (node (lf 106113677861009) (lf 1153027620231151792) (lf 1612349146651181126) (lf 3162443))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 7315529805) (lf 9445818464107210014896)) (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 6107586579) (lf 1007679)) (node (lf 7895918115861830975622) (lf 139100906021045) (lf 794711) (lf 3162411)) (node (lf 125905692598437) (lf 117111747322053) (lf 15638257865) (lf 3408215))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 7449747535) (lf 2056371)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674136125460) (lf 1531274456545656852) (lf 3227907)) (node (lf 87971199107220) (lf 34638576148511) (lf 141302345474257) (lf 3408183)) (node (lf 56627600613383) (lf 56629748359175) (lf 62129722662957) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 126454038577176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416622121) (lf 62127843418185) (lf 2056315)) (node (node (lf 17044108140563) (lf 117661166649416) (lf 17044108140563) (lf 17044108140563)) (lf 1396146124410372118) (lf 135254360244374) (lf 3457297)) (node (lf 18144022437905) (lf 35738356260913) (lf 55531981545509) (lf 3547567)) (node (lf 1035923583082487942) (lf 1035941177416278150) (lf 1135039063399170220) (lf 3539303)))) (node (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 1044949476249747592) (lf 62129722499121)) (node (node (lf 113809185431687) (lf 109961766567966) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 123709085524113) (lf 141304224768237)) (node (node (lf 118208171548823) (lf 126459138850916) (lf 118208171548823) (lf 118208171548823)) (lf 35738222026805) (lf 139103053766869) (lf 3309861)) (node (lf 1351717) (lf 1613893) (lf 131407277777123) (lf 3293515))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 7315628109) (lf 1007699)) (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (lf 11289668611578937106450) (lf 14698602707) (lf 17249050849)) (node (lf 18143619768341) (lf 139100905971885) (lf 745559) (lf 3326251)) (node (lf 99517413499013) (lf 125907571875973) (lf 132506789388489) (lf 3539287))) (node (node (node (lf 1122313) (lf 138548129792016) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 647183) (lf 1126035161941164210)) (node (node (lf 10182981059645083369476) (lf 126456051843126) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 103915996881045) (lf 120960574963908) (lf 3326211)) (node (lf 1270064574955216914) (lf 4228309023) (lf 123709823778976) (lf 3522871)) (node (lf 10846928735012546469894) (lf 12027736546106405347334) (lf 68726792429613) (lf 3342691))) (node (node (node (lf 110511187370119) (lf 1376296) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446959) (lf 62128917192777) (lf 1007707)) (node (node (lf 30238650343447) (lf 131954818023496) (lf 30238650343447) (lf 30238650343447)) (lf 855784546461073558) (lf 745499) (lf 3211543)) (node (lf 53330676293663) (lf 1441187619047702576) (lf 1603336999258325028) (lf 3293509)) (node (lf 22542605918217) (lf 40136939708425) (lf 62129856897103) (lf 3342701)))) (node (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 181425459019852) (lf 1657386792661942320)) (node (node (lf 113810124955783) (lf 125354929586206) (lf 113810124955783) (lf 113810124955783)) (lf 106114751766673) (lf 8855378520966094717072) (lf 141304224653501)) (node (node (lf 100615985488019) (lf 138553901154406) (lf 100615985488019) (lf 100615985488019)) (lf 68723839311925) (lf 139103053717709) (lf 3309863)) (node (lf 55528894308389) (lf 55531042054213) (lf 9076870068535266394278) (lf 3342673))) (node (node (node (lf 2617434119) (lf 1179664) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 14832738501) (lf 679987)) (node (node (lf 14161207443) (lf 109963242962996) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 1744981) (lf 17248952545)) (node (lf 10330320810210796666888) (lf 35738356244511) (lf 647199) (lf 3309875)) (node (lf 1026915284316102788) (lf 954875284611965060) (lf 128108474212521) (lf 3342685))) (node (node (node (lf 22541666164741) (lf 98966247473176) (lf 22541666164741) (lf 22541666164741)) (lf 11879702671) (lf 13893165199) (lf 16577781975)) (node (node (lf 99516071190661) (lf 116561118134336) (lf 99516071190661) (lf 99516071190661)) (lf 846776247694688404) (lf 1761367) (lf 3457285)) (node (lf 119859250946194) (lf 106115691372703) (lf 1153045214430625952) (lf 3244349)) (node (lf 96218610196615) (lf 113812943986823) (lf 139104396091621) (lf 3457381))) (node (node (node (lf 92919001325701) (lf 1638472) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605713) (lf 101553310987325458780586000) (lf 16980598971)) (node (node (lf 47832447000599) (lf 125358553464916) (lf 47832447000599) (lf 47832447000599)) (lf 1107989974220062870) (lf 53332555817045) (lf 3408153)) (node (lf 53330676293649) (lf 1441187618913386528) (lf 128108474179749) (lf 3293511)) (node (lf 1333088032240467976) (lf 1477224663142154248) (lf 7449927759) (lf 3342703))))) (node (node (node (node (node (lf 141838207991812) (lf 3482023) (lf 141838207991812) (lf 141838207991812)) (lf 128104447402149) (lf 114912455614601) (lf 131957436235982)) (node (node (lf 110512261177481) (lf 1884262) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446929) (lf 132506252353743) (lf 68726792364093)) (node (node (lf 84023517438318590189256710) (lf 125358687682646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94905178124558541550665754) (lf 68725987057741) (lf 3195163)) (node (lf 106113677910161) (lf 141300197728417) (lf 1062977070777794724) (lf 3457353))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 1679437) (lf 132507057660081)) (node (node (lf 7674638256168252850312) (lf 100066832859176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497320592) (lf 5704933395) (lf 1139548160517701820)) (node (lf 118209782210711) (lf 11658900734477227950124) (lf 794715) (lf 3457321)) (node (lf 10773348923201055662084) (lf 11953868503918762827780) (lf 132506789404901) (lf 3490133))) (node (node (node (lf 11208302727) (lf 109960827043856) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 1695823) (lf 2023603)) (node (node (lf 46732801122323) (lf 138550545711156) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 1531274456545771540) (lf 3162371)) (node (lf 88520954929301) (lf 35738356146207) (lf 6510223393) (lf 3506485)) (node (lf 56628003282983) (lf 56630151028807) (lf 1941613) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 117657945423896) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 62127843434569) (lf 2097398)) (node (node (lf 954846693886673028) (lf 131954281152576) (lf 954846693886673028) (lf 954846693886673028)) (lf 34638307581975) (lf 118211594469526) (lf 3178761)) (node (lf 720663361889681550) (lf 864796144299262110) (lf 15436906723) (lf 3473729)) (node (lf 127005338427527) (lf 127007486173319) (lf 139104127590573) (lf 3424615)))) (node (node (node (node (lf 9798992004) (lf 3391859) (lf 9798992004) (lf 9798992004)) (lf 128104447385737) (lf 936859236700815496) (lf 62129856946257)) (node (node (lf 95117487743109) (lf 98966650126366) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 132506252353741) (lf 14020088513050138345532)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 12819325083) (lf 12839492372788973043788) (lf 3293473)) (node (lf 123705863905425) (lf 1153027620231151776) (lf 1612349146651181094) (lf 3195211))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 5436448781) (lf 9445818464106941382832)) (node (node (lf 5570224147) (lf 117659019165736) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 14430150867) (lf 909375)) (node (lf 7896026202252887867526) (lf 106115557138605) (lf 794703) (lf 3195179)) (node (lf 99517145063557) (lf 125907840344261) (lf 15638257833) (lf 3424599))) (node (node (node (lf 11208417415) (lf 125353990062096) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 647239) (lf 1859795)) (node (node (lf 46732801122309) (lf 117659958689846) (lf 46732801122309) (lf 46732801122309)) (lf 1387137825643986964) (lf 121510330785989) (lf 3252619)) (node (lf 84122707067016) (lf 4228341815) (lf 141302345474209) (lf 3424567)) (node (lf 30239724199943) (lf 56630687948871) (lf 68727060930637) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 131951596797976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26941189333009) (lf 44535388905489) (lf 1024123)) (node (node (lf 30238247673875) (lf 123158724870216) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036613654) (lf 1108003719927611542) (lf 3358995)) (node (lf 35736342749209) (lf 35738356260897) (lf 59930162274341) (lf 3178821)) (node (lf 1035927981531652230) (lf 1035945575865442438) (lf 1135037413527748780) (lf 3178861)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 1044949476249731208) (lf 1657386792662171728)) (node (node (lf 96217938927759) (lf 116558836432926) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766697) (lf 132505178546321) (lf 141304224768221)) (node (node (lf 100615582834823) (lf 131956697071716) (lf 100615582834823) (lf 100615582834823)) (lf 68723839311931) (lf 123709890928845) (lf 3326245)) (node (lf 29140078370853) (lf 46734412161093) (lf 128108608643271) (lf 3342667))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 14027432133) (lf 1007667)) (node (node (lf 14161191059) (lf 131952670539816) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 14430134419) (lf 17249050817)) (node (lf 13745439023113) (lf 1135012671898730668) (lf 745503) (lf 3178801)) (node (lf 125906229502117) (lf 125908377247941) (lf 132506789388457) (lf 3178845))) (node (node (node (lf 22541666164743) (lf 1245208) (lf 22541666164743) (lf 22541666164743)) (lf 7449600047) (lf 14027448519) (lf 2023655)) (node (node (lf 99516071190675) (lf 131953610063926) (lf 99516071190675) (lf 99516071190675)) (lf 103366241173668) (lf 120960574963860) (lf 3350935)) (node (lf 1270064576834289691) (lf 106115691405495) (lf 140752589652128) (lf 3359035)) (node (lf 10847144907794660253702) (lf 12027736550504854511622) (lf 13429734148748914294828) (lf 3375461))) (node (node (node (lf 110512261111943) (lf 1474612) (lf 110512261111943) (lf 110512261111943)) (lf 35737416605737) (lf 53331750363153) (lf 1007675)) (node (node (lf 47830836387863) (lf 138551887888456) (lf 47830836387863) (lf 47830836387863)) (lf 1107989974220161190) (lf 16846135515) (lf 3227927)) (node (lf 35736342700049) (lf 1441187619047702560) (lf 1603340847750348836) (lf 3342661)) (node (lf 26940786663433) (lf 44535120437257) (lf 62129856897071) (lf 3211631)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375485) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 483375) (lf 1695949) (lf 1657386792527724592)) (node (node (lf 82209907429036952849072136) (lf 126454441230366) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607917) (lf 8855446076609906966672) (lf 141304224522429)) (node (node (lf 118208171532435) (lf 138554572243056) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311917) (lf 1135030266232520916) (lf 3326247)) (node (lf 55528088969221) (lf 46734143692805) (lf 8781695141208057757862) (lf 3375445))) (node (node (node (lf 4764917767) (lf 86871082516496) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 15906480325) (lf 1666398938913718322)) (node (node (lf 7748434236364146507923) (lf 123157382692916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 51132995625029) (lf 17248952513)) (node (lf 1261025489527685140) (lf 4362592315) (lf 12913153246644708950046) (lf 3375413)) (node (lf 1026919682631049348) (lf 1026932878649892996) (lf 16175145161) (lf 3211615))) (node (node (node (lf 40133852209157) (lf 100065759117336) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 16040714383) (lf 16577781943)) (node (node (lf 117108257235077) (lf 117660629778496) (lf 117108257235077) (lf 117108257235077)) (lf 103366241058964) (lf 5839151175) (lf 3482023)) (node (lf 1302559) (lf 106115691307167) (lf 1859683) (lf 3350935)) (node (lf 127005338443943) (lf 127008023060679) (lf 132507057823949) (lf 3506533))) (node (node (node (lf 110511187370117) (lf 1736788) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446957) (lf 101553901283135817486237712) (lf 138555311210682)) (node (node (lf 47832446984211) (lf 126458065109076) (lf 47832446984211) (lf 47832446984211)) (lf 9076653868811560468630) (lf 68725987057755) (lf 3424537)) (node (lf 10625756950164884619280) (lf 141300197744829) (lf 1062977070778040516) (lf 3342663)) (node (lf 1333091880732508168) (lf 1477224663142137864) (lf 7449927727) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (lf 128104447402121) (lf 128106595147913) (lf 131957436039342)) (node (node (lf 110512261243017) (lf 1966192) (lf 110512261243017) (lf 110512261243017)) (lf 91880723694654925561987088) (lf 123709085573265) (lf 1711436586065690716)) (node (node (lf 84023517546408279781031942) (lf 126458199326806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819341499) (lf 68725718556749) (lf 3293467)) (node (lf 123705863954577) (lf 141300197630113) (lf 1892455) (lf 3490121))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (lf 12483674284) (lf 5436448837) (lf 141303419117745)) (node (node (lf 7674638256168252833928) (lf 105564391079976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 6107619411) (lf 1153060608667254972)) (node (lf 118209782145159) (lf 106115557187765) (lf 6510305311) (lf 3506473)) (node (lf 10773348927599370608644) (lf 11953940561512800755716) (lf 15638257893) (lf 3539285))) (node (node (node (lf 13355786375) (lf 116557896908816) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 5436465223) (lf 2056419)) (node (node (lf 29138736029701) (lf 105565330604086) (lf 29138736029701) (lf 29138736029701)) (lf 33538661720085) (lf 1531270608053633044) (lf 3187075)) (node (lf 720660063086346376) (lf 4362592303) (lf 53332555735073) (lf 3522869)) (node (lf 30239321546759) (lf 56630687899719) (lf 68727060930661) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715618958) (lf 62128917192783) (lf 2015464)) (node (node (lf 954862087049461892) (lf 138551351017536) (lf 954862087049461892) (lf 954862087049461892)) (lf 1396149973036711974) (lf 135254360342678) (lf 3227913)) (node (lf 855771900802154638) (lf 860289795624386718) (lf 1876069) (lf 3506497)) (node (lf 127005875298439) (lf 127008023044231) (lf 1135039063399366828) (lf 3457383)))) (node (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 8560226109437932765320) (lf 62129856946225)) (node (node (lf 112161729912964) (lf 100066161770526) (lf 112161729912964) (lf 112161729912964)) (lf 106114751783057) (lf 123709085556881) (lf 14020088513050138345532)) (node (node (lf 87421443301511) (lf 131956428636256) (lf 87421443301511) (lf 87421443301511)) (lf 9224227824150620029082) (lf 123709890978005) (lf 3178789)) (node (lf 123708011454617) (lf 1153027620231053472) (lf 1612345298024710182) (lf 3244363))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 6241755205) (lf 9445818463007429755056)) (node (node (lf 82814444134824463330082835) (lf 123156577386536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 14698586323) (lf 210014909087806)) (node (lf 7896026205551422750854) (lf 139101174472885) (lf 6510207007) (lf 3244331)) (node (lf 125906229469349) (lf 125908377215173) (lf 128108608430249) (lf 3473751))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 7449731143) (lf 1859763)) (node (node (lf 10182836929063844724740) (lf 123157516910646) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1387141674136010772) (lf 121510330785941) (lf 3260675)) (node (lf 87971199107208) (lf 34638307647519) (lf 141302345375905) (lf 3473719)) (node (lf 56628540203047) (lf 56630687883271) (lf 68727060930605) (lf 3228003))) (node (node (node (lf 84122371432583) (lf 138548666662936) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688745) (lf 62128917192781) (lf 8389615707)) (node (node (lf 47830433718291) (lf 125357748158536) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579116744491030) (lf 761947) (lf 3178773)) (node (lf 53328528793625) (lf 35738356162593) (lf 1603340847750594628) (lf 3227973)) (node (lf 1384489) (lf 1646665) (lf 1957999) (lf 3244397)))) (node (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (lf 1044931881915941000) (lf 647245) (lf 1657386792662171696)) (node (node (lf 113810124972175) (lf 117658348077086) (lf 113810124972175) (lf 113810124972175)) (lf 97318390276241) (lf 132506252353681) (lf 141304224768189)) (node (node (lf 118207768879239) (lf 138553766936676) (lf 118207768879239) (lf 118207768879239)) (lf 68723570860085) (lf 139103322218709) (lf 3211559)) (node (lf 55528357437477) (lf 55530505183301) (lf 128108608413863) (lf 3211601))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 14832771277) (lf 811091)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 14698569875) (lf 141304224686305)) (node (lf 18143619768329) (lf 1564735) (lf 712783) (lf 3211569)) (node (lf 125906229436549) (lf 117111747289221) (lf 15638241481) (lf 3244381))) (node (node (node (lf 40133852209159) (lf 86871619387416) (lf 40133852209159) (lf 40133852209159)) (lf 11879702695) (lf 16040730831) (lf 2023639)) (node (node (lf 117108257235091) (lf 138550679928886) (lf 117108257235091) (lf 117108257235091)) (lf 103366241173652) (lf 117112082825364) (lf 3416479)) (node (lf 102265185853586) (lf 106115691405471) (lf 1153045214430625952) (lf 3391803)) (node (lf 10847144912193109417990) (lf 118211393167559) (lf 13429788193594314162220) (lf 3391845))) (node (node (node (lf 84122371432581) (lf 1490998) (lf 84122371432581) (lf 84122371432581)) (lf 26941055115281) (lf 62127843385361) (lf 8255135803)) (node (node (lf 30238247673863) (lf 117661971955796) (lf 30238247673863) (lf 30238247673863)) (lf 1107989974220161174) (lf 1126020867820241050) (lf 3277079)) (node (lf 53328528744465) (lf 11806208975238779502624) (lf 130307766132933) (lf 3211591)) (node (lf 26940786647049) (lf 1477224663142154308) (lf 7584211023) (lf 3285391)))) (node (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (lf 163831125229612) (lf 1794253) (lf 132507057856721)) (node (node (lf 7674566190327676371080) (lf 131951999451166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 1728595) (lf 1153060609606910172)) (node (lf 118209782145171) (lf 68723570810925) (lf 1135030266232520908) (lf 3375401)) (node (lf 55528894341157) (lf 55530236715013) (lf 9076843046387410583718) (lf 3391829))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 15906611405) (lf 2056439)) (node (node (lf 1220629) (lf 125356405981236) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 46734814781461) (lf 17248821441)) (node (lf 1261021641035644936) (lf 35738356211759) (lf 1843297) (lf 3391797)) (node (lf 1368103) (lf 1026937276964839556) (lf 16175145129) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 105563317338136) (lf 40134925950981) (lf 40134925950981)) (lf 12819226791) (lf 1071971074416623758) (lf 16577650871)) (node (node (lf 117110136316053) (lf 123158187999296) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 5839052823) (lf 3514795)) (node (lf 4228112411) (lf 105015911309471) (lf 6913040483) (lf 3375425)) (node (lf 100616656707719) (lf 118210990497927) (lf 132507057823917) (lf 3539301))) (node (node (node (lf 110512261111941) (lf 1753174) (lf 110512261111941) (lf 110512261111941)) (lf 35737416572945) (lf 101553901350691461298487312) (lf 2072701)) (node (node (lf 47832447049751) (lf 131955623329876) (lf 47832447049751) (lf 47832447049751)) (lf 4228358203) (lf 68725718605909) (lf 3473689)) (node (lf 88521357598865) (lf 141300197744801) (lf 1062977070778040484) (lf 3375433)) (node (lf 1333091880732491784) (lf 128106595147973) (lf 13503521126143398363182) (lf 3408241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbce179864505f5 0x1bf417dc8170f89 0x248615a82f6923f 0x248e34386330985) (w 0x1b6436e88230f46 0xe6c2ba87d90fb6 0x1f400646dd8b8e 0x20843eb492580e6)) (q (w 0xb2a494c7ff124f 0x24b6154892b8196 0x1dfc497c82d0f51 0x24ce41687489263) (w 0x24de17489358df2 0x32c49cc2a9027a 0x24f6410881e9277 0x16c002493f8f86))) (q (q (w 0x704173494180aa 0x1cbc0d2821f06a2 0x1b2c36386cd0e1e 0x4f24a1c0050d8a) (w 0x17c4357494581f6 0x23c04980a0928f 0xbc1de49498846 0x1a7c26984d50bb6)) (q (w 0x55a4a5c4af0cf2 0x24bc37c494d8166 0x254631a82e8929f 0x254e34f864909a9) (w 0x13124aac2a905d1 0x36c00649578942 0x20b4415495981aa 0x324aec81d12b7)))) (q (q (q (w 0x13aa4afc109021e 0x135a272c4e50c86 0x1ffa275c0e10762 0x18543438961927a) (w 0x23142ed88be92c7 0x1acc46f48c59186 0x1afc47349658d6a 0x1a7a488c9651222)) (q (w 0x60c0a749658c7e 0xd5c1ae822692cf 0x25a60c0814e86af 0x1e724b5c55f0b15) (w 0x1d824b6c7a9105a 0x206c3c6496f9042 0x63c0c0889892e3 0x131a4bac14f12e7))) (q (q (w 0x202c31e497792da 0x205c3a0480b8dc6 0x25ee40d872c92f3 0x22424bac97511bd) (w 0x53c4ba818f0306 0x1f9c40287ae92eb 0x25fe499873c92fb 0x23244c0c5c10cd1)) (q (w 0x261631b85729307 0x261e44989811115 0x23824c4c8210f3d 0x21a24c5c8a70b72) (w 0x15f24c6c8610b6e 0x1f2c3e4498f8b76 0x26464b7873e8f93 0xb324c9c3dd09d1))))) (q (q (q (q (w 0x205c3d049958022 0x1b7c3a282cc932f 0x1f0c2a449998f4a 0x134a4cdc79f0dae) (w 0x19b435743ab8756 0x267e3b0837a933b 0x1d7a4d0c3df09c9 0x206c38249a3905a)) (q (w 0x26963af83788e0b 0x1abc4d3c82b0dc6 0x26ae416881c9353 0x19a24d6c9330ebd) (w 0x6a411349af8b7a 0x26ce32282d69363 0xde24dac295044d 0xa841c849b78686))) (q (q (w 0x26e63a482e68543 0xb324ddc4910ab5 0xcdc1bc49bd8552 0x270641687fc937f) (w 0x18d435749c38fc2 0x271e32586a0938b 0x106c39887bf0f25 0x195c33249c9843e)) (q (w 0x273632c86649397 0x273e06c82b905ad 0x199a4e8c0d90019 0xf7c00649d38b82) (w 0x275e19786a293ab 0x276627c83110d45 0x1cce10f86d50e65 0x15ca4edc4ad09a9)))) (q (q (q (w 0x19ec11349dd8c72 0x1bd640a86f493bf 0x104a4f0c2b505ad 0x89a4f1c411086a) (w 0x208439f49e5846e 0x1e943e5874493cf 0x27ae4cc84c693d3 0x20143d149ed8552)) (q (w 0x27c626389ef8fb6 0xf7c27449f38ae6 0x268e4d1882a93eb 0x1e924cdc99b0995) (w 0x194427449f78f96 0x27ee2e286a693f3 0x1f544fec82d0fc1 0x190c32882f893ff))) (q (q (w 0x280e4ff858e9403 0x131a502c67909ed 0x1cc410f4a078c76 0x20ae4e0882a8e63) (w 0x116430449c18d5e 0x282e21e86289413 0x162a506c43b0845 0x85a507c6e30fc2)) (q (w 0x269c4a342998532 0x284631f86a2934f 0x32509c65f05f1 0xdd250ac1150216) (w 0x25e44114a17935a 0x286640b882292f3 0xb3c50dc9790d15 0x274607089d0943b)))))) (q (q (q (q (q (w 0x1d8450fc34306e9 0xaa4165873f0dae 0x288e27a86529443 0x289606e80d70019) (w 0x1a2a0a4c0830291 0x5a41bd4a278cda 0x24cc40e4a2984d2 0x19b41a1868b05ce)) (q (w 0x28b61a182e69457 0x23fa517c6e30e92 0x236c47d86bd0b8e 0x28c634586890a06) (w 0x28ce1a18a1705cd 0xdd451ac96f103d 0x1cfc4108720946f 0x1c8c40b87629473))) (q (q (w 0x28f621e85ea9477 0x28be4db8a2f0ebd 0xb2251fc3af0b01 0x18ec1654a419436) (w 0x2916058800c9487 0x134c26a84e7005e 0x1fd2523c4ad09ea 0x1fd62ff841b12e2)) (q (w 0x1eb2524c19303f1 0x292e41887ad902e 0x1f14526c8170f05 0x1d32528c3fb149f) (w 0x294e418874d902e 0x1b2a52ac0651071 0x90c2f54a57902a 0x85a52cc57d0b02)))) (q (q (q (w 0x296e2f5823d0486 0x1c8a52ec333044d 0x29864008a5f902e 0x1e3a195c32b14b9) (w 0x295e20d800514ae 0x29762a4893f0d15 0x29624d8c9b105b1 0xaa41644a638772)) (q (w 0x299e40a878e94cb 0x1e02534c2b505b1 0x26e2535c79f1042 0x178c2be49b98dc6) (w 0x29b631c82e68bc7 0x15ca537c2a905cd 0xc341b14a718336 0x1dfa1b1c16702ca))) (q (q (w 0x1b543694a739266 0x8f43118a3c8da7 0x6bc2bf82170b02 0x2fc0b4899a8dab) (w 0x29d631b856e947b 0x1b5c3cf87d70986 0xd7c11f82268faf 0xad449082d905ae)) (q (w 0x29e63e587b094ef 0x1e420a4a7b8ea2 0x29f60cd81f880f3 0x1a1a53fc2bb044d) (w 0xd0c5374a818cda 0x2a160cd85749507 0x2a1e470839b11b1 0x2a2646885c711a9))))) (q (q (q (q (w 0xb2c545c99106e9 0x2a3e2398548951b 0x2a46316823d0c51 0x17b2549c28106f1) (w 0x1a22548c6291522 0xc6c1bd8a95946a 0x2a6653d82ea952f 0x1bea54dc5cf0d11)) (q (w 0x1f2c3c34a9d927a 0x1a22550c727153f 0x1b843814aa38c1e 0x2a9603383fa8e07) (w 0x198a553c0e90281 0xe6c2614aa98caa 0x2ab64cb88229557 0x17141c986870996))) (q (q (w 0x1312557c57f0b02 0x208c3d2868b0c66 0x1d043a286d90dbe 0x1cbe397821e8dbf) (w 0x1d0600286cb0d9a 0x2ac636686cb0009 0x18ec36c87a10989 0x1b7c34582cb1046)) (q (w 0x1e8631d84c48db3 0x18a2559c06710f5 0x10e42f64ab588c2 0x23ca55bc62b0c5a) (w 0x2a4a55cc8ef0b8e 0x232447981790686 0x6e2549c8a911b2 0x19c1fc4abb8062)))) (q (q (q (w 0x22ec1cd88be957b 0x32c18d86d8957f 0x1fee39987fa9583 0x2b0e468839b1191) (w 0x21ca562c4310d0d 0x19543334ac79566 0x132a565c5971593 0xad416a4acd817e)) (q (w 0xbee17d8722959f 0x1d4a391c6e10e51 0x11cc1fd47298dc2 0x26f2568c0670ea7) (w 0x1b843a349bd8196 0xe8c1ce88ee8dc3 0x2b56298887095a7 0x2b3a56bc5c50d0d))) (q (q (w 0x10f41dd4ad9836a 0x2b76527854895b7 0x1b7e31a86df0595 0x2b06560831b0196) (w 0x2b7e3438aad0989 0x207426286330d0d 0x18c42b74ae18f3a 0x1e3e3c7841a95c7)) (q (w 0x220a572c327044d 0x28d43484ae78b8e 0x192c18589b095d3 0x130c319868a9363) (w 0x2bae36b879f103e 0x1f1c401c8051005 0x152452783f695db 0x2bbe239839b149f))))))) (q (q (q (q (q (q (w 0x1bea578c39b07ed 0xeea579c73f1042 0x249c3c04af58062 0x2be61408a7c95ef) (w 0x1c8257dca070599 0xb416b4afd924e 0x2c0611f82d695ff 0x24ea581c0cb0599)) (q (w 0x198a582c0f306a6 0x1ad43314b078d62 0xb5434b86529613 0x2c2e0bc88788d2f) (w 0x1bfc3c2c8050f09 0x2c3e0658874961b 0x131a588cb0d0285 0x5bc5824b1394d6))) (q (q (w 0x11cc23c8844960b 0x2c5e3b18378962b 0x2c660338b110ea5 0x2c6e0a1891f0a91) (w 0x250a58ec5e50afd 0x24d40a04b1f8332 0x262437d4b2185da 0x130a592c4c71647)) (q (w 0x1b140024b278a02 0x1b1e07b86c58d8e 0x1c92594c92f0e79 0x2cae37f8725900a) (w 0x2514596c94f09c1 0x1382597c4a101f6 0x1b845814a999532 0x1314591813c9663)))) (q (q (q (w 0x2cd6295887e9667 0x1d8436b881f144d 0x3dc0a04a1f943e 0x1b2c4a08005166f) (w 0x1ad443c46cb8d9a 0x1bf640b86fc8d9b 0x2ce609e89418ec6 0x3ec46a4b3b86f2)) (q (w 0x25be4b7879e967b 0x50c59fcaf30599 0x2d0e15482ea9683 0x2d1605f84f909a9) (w 0x2d1e28d85130845 0x13825a4c3b90b01 0xc40064b4b8c76 0x2d3e4a08140969b))) (q (q (w 0x50a5a8c0670281 0x66c0fd4b53818e 0x1b8c3a482ea96ab 0x285e50b8a6e8dc7) (w 0xb2c5abc6350d15 0x1b5e36b873f103e 0x222a39fcb0d0281 0x2d5240fc89300ce)) (q (w 0x19b43464b0d80ce 0x1f2c3ee85748d1b 0x2d6e29588f696b3 0x1c7a5aecabb0af9) (w 0x1d263a48b5f905a 0x2cc0b24b6195f2 0x2a2e54582c88167 0x1cb640d872d043d))))) (q (q (q (q (w 0x21f23fdc7fb0bfd 0x171c3434b638a06 0x2d9e25684e696cb 0x2da62e7831f0d11) (w 0x1ef620d89710f79 0xdea4b8c08702a1 0x29ec2704b6b84fe 0x209c5b24a7b85de)) (q (w 0x2b961968ae496db 0xcd25b7c23f0669 0xb2a5b8c221044a 0x26b41764b7392fe) (w 0x10f42bf49ad86f2 0x2dde1c984d896eb 0x130a5bcc4550aa5 0x2dee1cd8691155a))) (q (q (w 0xdea530ca6103f9 0x12b426b4b7d9672 0x2e0641687d496ff 0x15c25c1c11105ed) (w 0x2e1e1668b858c72 0x1dac40b87470fb2 0x29ea3a3c8291046 0x50a5c4c35301fe)) (q (w 0x2e2e03381fd1656 0x185a5c6c06703f9 0x18dc2c549c19382 0x2b925c8c4e1171f) (w 0x2e4e1c7838d051e 0x1914350857905a9 0x2e5633486650c7e 0x1a84325823705a9)))) (q (q (q (w 0x205c4184b97847a 0x87c4bd87169733 0x198a5cdc1d712f7 0x19542d48b9d8d76) (w 0x8841118364973f 0x169c2b1859e9743 0x1c0954ba38caa 0x29ac1fe4ba58012)) (q (w 0x2ea635f89ca974f 0x1a2450cca190fb1 0xcd25d6c5751757 0xb45678baf860e) (w 0xad457f8ace9763 0x2ece25984e295ff 0x197c08f84b509d1 0x2ede4c284c6976b))) (q (q (w 0x47c0064bb98736 0x2ef631886869777 0x2d7c3d44bbf8ade 0x19c03088449783) (w 0x2f163e587e89787 0x1f825e3ca87098d 0x163434489ab9356 0x199a5e4c55f0b8e)) (q (w 0x25f42704bcb8b6e 0x2f143c34bcd8b22 0xadc0dd82d48f0f 0x20843f14bc58446) (w 0x13c02882f8979f 0x2f4e0c982dc97a3 0xfe25eac4590c0d 0x17f44e44bd795ee)))))) (q (q (q (q (q (w 0x18dc2c74bd98bf6 0x185c4e1858a97b7 0x2f7e49883f897bb 0x20025f0c5ab0ccd) (w 0x1f9430b8be3902e 0x2f9e12f81ea97cb 0x2fa63288a0105ee 0xd341a885331391)) (q (w 0x1abc224842b0b9e 0x1ff4418861b0c2e 0x1f843f2882d102e 0x17c433681c90b22) (w 0x2f965f2858c97d7 0x1140a74bed8b8e 0xbdc5e88be697df 0x2f9e08c84e905f2))) (q (q (w 0x2f2633685f11791 0xf1c4ab896d09c1 0x17c45f64bf18942 0x8c16c4bed8abe) (w 0x185a5f9c0db02a2 0x1fa42c74bf59252 0x1ec63d886390f96 0x185a5fbc5f10b15)) (q (w 0x18c42c54bf98be2 0x13843d88a7a97f7 0x1464244855a8f63 0x1324556868e94f7) (w 0x2ffe1d085d117fb 0x1f723ecc8170fb1 0x27bc2b74c018f96 0x30162e286a09807)))) (q (q (q (w 0x15625cccb990fc9 0xa741ab4c0788c2 0x1f9a604c38d0722 0x2f3c3cf47e7900a) (w 0x128455f84c68f3f 0x2d7c3f04bcf87de 0x2d7e2e386888fc3 0x2eb61cd85c71759)) (q (w 0x1e92605c3f50ae9 0x1a3a3d2c5c716b2 0xbe25acc5751432 0x1f6a606c4e90b2e) (w 0x840a547db900a 0x169c3334c0f829e 0x16a43344c118caa 0xb5c1838b6e9827))) (q (q (w 0x2f8c3c14b6f85b2 0x11dc1fe861d0f07 0x95c1c74be380ca 0xcb45728357182b) (w 0xe4414d8356982f 0x2541334c19871a 0x2b9460b8357051e 0xb5a04acc19065a)) (q (w 0x2fc3518c178c96 0x306e26184c709f2 0x64c3258c050ae9 0xbd2602c2dd05ae) (w 0x2f6c27041e383c6 0x2f4e05f8bd297b7 0x23f260ec5db0d41 0x241a60fc8ff0be2))))) (q (q (q (q (w 0x23ca610c8fd0942 0x1ea2611c909078e 0xe6c27085731702 0x27923d4c55f078e) (w 0x11c2cf49e584b2 0xb7415b89e49703 0x135a612c39105ae 0x258430e4c2781be)) (q (w 0x193c16a4c298d0e 0x30b623b83fc9857 0x309a617c64f05b1 0x1b4c0024c31895a) (w 0x30ce3368c288da7 0xe3261ac06507f9 0x2b9261bc311066e 0x78c57242918522))) (q (q (w 0x79e0f382f89873 0x227a61dc3c70f61 0x164261ec8d501fe 0xc1c1b24c3f878e) (w 0x31060db82d886cb 0xad4490825f05f1 0x18fc33d82271887 0x186c3c183fa988b)) (q (w 0x1632623c4770be2 0x19740f14c498abe 0x2484621836483c7 0x2c0658082d89897) (w 0x4be0048007025d 0x2142626cb1307f1 0x542428c28104fe 0x1dac3b44c4f8a9a)))) (q (q (q (w 0x1dae19b82f48ed3 0x1872628c25705e5 0x157c2c74c5388ee 0x8dc1514c55878e) (w 0x310c53b8c4a98af 0x21b2625c2b505ae 0x2f3262cc8390506 0x273262dc5f1078e)) (q (w 0xa0c47f4c5d8d7e 0x30043804c5f908e 0x23cc14188449803 0x6241ab838e98c3) (w 0x2c00380e498c7 0x319e02682f498cb 0x1f923d2c7a5098d 0x145c26a47e5902e))) (q (q (w 0xd64628838e98d3 0x31ae1ad82f298a3 0x210c636c28311c9 0x31c63368bac98df) (w 0x4440a54c739106 0x106c533876e98eb 0xa741c84a67874e 0x30941c6429d865a)) (q (w 0x3fc4694c25865e 0xe6c48b4c77913a 0x9040dd4c7991ea 0x196449040298052) (w 0x31ee32b86608483 0x199a63ec6590cc5 0x1aec4d74c7f8cae 0x2e0e32c8b829903)))))))) (q (q (q (q (q (q (q (w 0x2e5a641c65517c1 0x61460c4b978666 0x2fa63218be89833 0x2f8a5ffc50717fd) (w 0x61404a4be38506 0x29de6218a76812b 0x12368c6d10009 0x1b3c00246c98d92)) (q (w 0x7636d801c800b 0x87a057c6ed015d 0x1cec159421f8e56 0x1b3e3aa83048567) (w 0x106a182c7570609 0x1e3420d46db8f16 0x1cae3c8841a8ddb 0x106a39dc7930835))) (q (q (w 0x1f3c2b0441b8f2a 0x1d5e3e985608eab 0x18f22b0c7d10ac1 0x203c31e478b901a) (w 0x1e46409863c8f1b 0x2ba31ec8110c79 0x20b436740af905a 0xc1641083048d9f)) (q (w 0x1baa3c5c8210f15 0x201400e46eb900a 0x1e3640b878c803b 0x87a380c7cb0e01) (w 0x206436d421f9032 0x1b2640d86c88db7 0x1b9a376c81b0dd9 0x205438846e7902a)))) (q (q (q (w 0x1c6640a87188e23 0x1de23b7c8150edd 0x20543aa4779902a 0x1dc63fb87708eab) (w 0x1caa002c7f70009 0x1efc383472b8fee 0x1c363df870c8e0f 0x1dea3b9c7bf0ee5)) (q (w 0x1efc3cc477b8f7e 0x1b463df86d08f27 0x1c5239dc7bf0e75 0x1d7438447158eba) (w 0x1c763ae871c8e13 0x252a374c75d0dd1 0x18fc523475d883e 0x1b562dc86d48f2b))) (q (q (w 0x25223ccc65f17cd 0x66c5c347bf800e 0x66c4ee82c88f97 0x1f4618d88888f9f) (w 0x1f4e15682ab0e81 0x1fde16782cb0332 0x12442d983af0829 0x2c0401181ba900b)) (q (w 0x249c3e7480d85b2 0x2e1416447cf93ce 0x20a441186e10fb2 0x203e0cd85c70d12) (w 0x20460f0865d0b3d 0x1a8a409c72905d1 0xb6240ac5e9048a 0x37400648178572))))) (q (q (q (q (w 0xa142e38c529033 0x8bc21889c89037 0x2ac2410c5710ae6 0x454006482d8792) (w 0x252e0d682d89293 0x1a7a4eec31b10e9 0x1f6c2b84815902a 0x18c45c3c743148f)) (q (w 0x66c40782c917cf 0x203e40786350b8e 0xb52629c179151d 0x2f1415b8c85805a) (w 0xe345cb8259044e 0xe925e2cc250722 0x1b6c0ce8c258eda 0x11cc23385710ade))) (q (q (w 0x18c433785030a0a 0x200c5af86910c3a 0x1d843b28927127a 0x321e14085c706f6) (w 0x249c49e8bbd0ae1 0x12942518a56977b 0x2e165c282e89913 0x19c645c47307f9)) (q (w 0x32364808c7911ea 0x21ec563839b1915 0x2c8c2654ac790fa 0xff2648c143191f) (w 0x64c2b94add95ba 0x130c05f863705ba 0x90c2f44c938996 0x26244938c92992b)))) (q (q (q (w 0x325621f8c949927 0x191435086a305aa 0x281c1654c978c7e 0x277a503c9e71312) (w 0x277e35386a3047a 0x1d0236cc6df0db1 0x2f1236fc1c50396 0xa3c1134bc5865e)) (q (w 0x3b4558428f8536 0x326619b83888537 0x157c2f881c90b19 0x32760cb87309937) (w 0x327e233846f0835 0x327a650c5c90c29 0x19d43994ca38a4a 0x14943088c9f0d5e))) (q (q (w 0x32960e48c488c23 0x329e0a082e503f9 0x1d02654c0ed14ad 0x7ec173819d055e) (w 0x32b6356861a9957 0x32be10f87590649 0x329a658c28106f5 0x32b2653c7230e06)) (q (w 0x1437b4cad9012 0x30c01d81071967 0x50c0a081fd0192 0x176265ac7230e06) (w 0x130a65bc73b0fe2 0x3dc3694cb99912 0x50c0a080c90186 0x3b4061813c9977)))))) (q (q (q (q (q (w 0x16c02a86d2997b 0x32f665e8cbb197f 0x1524280852d0835 0x330e65e8cc1993e) (w 0x186c2e485f70835 0x327c3e388030c3a 0xba2662ccbd1986 0x1ccc36982af01da)) (q (w 0x6740cb81c70382 0xba2663c1ff03fa 0x332e0768cc98562 0x32fe6658cbf198d) (w 0x24cc3e28cc10e4a 0x331437c86ff0dfa 0xd6c17b47c58a4a 0x197c15a8cc7824a))) (q (q (w 0x30c07886d2999b 0x5a41c64ccf8192 0x27ee27c89fa99a3 0x334e06180eb0279) (w 0x14943b186fd1989 0x33062928cc0998b 0xe22048c09102cd 0x4740064cd5851e)) (q (w 0x1bc266cc12319af 0x34c07b86f1800a 0x5040ff8ccb002e 0x1c0c3948ca70286) (w 0xd0c43c4ca78e46 0x3376070800c99b7 0x163a66fc12509cd 0x1c8c65f4ce18392)))) (q (q (q (w 0x146c1d54ce38e52 0x339e07084d499cb 0x18725fbc55f17ed 0x11cc1fe81ff0ada) (w 0x18d41734ce980ce 0x33b61ee888499d7 0x33be033839b07f9 0x242678c1c705d5)) (q (w 0x333443b40918246 0x33344644cf39616 0x5bc679887099eb 0x238466688d099e7) (w 0x154078814099ef 0x33ee3818cc299f3 0xbac14dc0f70535 0x33fe092889099fb))) (q (q (w 0x1cca676cced10f5 0x18466518611069a 0x2682651c0f305d1 0x256c37c49a18246) (w 0x340e2e3856e9a03 0x2d7a682c5030a91 0x1d641904d078cda 0x140c5de4321843e)) (q (w 0x32f46604d098b8e 0x27d609189f49a17 0x2a02686c6710d15 0x2a02687c7c3127a) (w 0x196c2714a818b8e 0x2eee0938bba9a23 0x344e126824f0d5d 0x7ea68accbd0835))))) (q (q (q (q (w 0x1c0c02a81410076 0x1bb43cb4d178e46 0x132a68dc47d1a33 0x1fb42eb4d1d8266) (w 0x34861178d1f8db6 0x344a691c19303f5 0x3496126824b19d6 0xa2c39ac21f0e69)) (q (w 0x349e00c85748517 0x175a694c34d05cd 0xf5c21145d7845e 0x34a61578d289a57) (w 0xbaa696c6d30ee9 0x1c0c394814103ea 0x34c600c81429a5f 0xbb2699c6390b1d))) (q (q (w 0x7ea69ac24d0496 0x9341734d37833a 0x34ee11686909a73 0x2efa69ec3151a19) (w 0x34a5dfc5d1084e 0xf42c740d38de2 0x93c1258c488de3 0x16c06481429a7f)) (q (w 0x132c1d08c889a83 0x11442c54d43898a 0x50c03383a49a8b 0x1dd636980d30eea) (w 0x1b4a698c05b1a61 0x6740a181410156 0xcbc44441f783ee 0x352619789e09a8f)))) (q (q (q (w 0xba2378c03b0de1 0x10ac2eb4d4b8c72 0x353e2af856e9a9b 0x15d2693c19d1a4d) (w 0x14326a8c42f0866 0x1cac55887b90186 0x32a4697450d8f1e 0x15c42ba86391a62)) (q (w 0x1c0c68b8d511a42 0xb6c32586a29953 0x348631c856e9a2f 0xdd2697c4330add) (w 0x171434f4d318622 0x174c11686889aa3 0x355619e83749aa7 0x355e34085691015))) (q (q (w 0x34a6accae30d11 0x19c0a14d5b8156 0xc5419d83749abb 0x17862f081ba9abf) (w 0x7ea59bc055166d 0x2b42624d61802e 0x8bc69d40ad8186 0x67402d81fe9a77)) (q (w 0x3596380813c9ac7 0x7fa6b3c65f1241 0x35ae0a18d699656 0x15d26b6c12505f9) (w 0xf042724d6f8326 0x224a6b9c0e91ae3 0xd141bc4cf599ea 0x35de33a86ae9aeb))))))) (q (q (q (q (q (q (w 0x35e626b843b0a3d 0x35ee213842b1245 0x35f639d87f10ba9 0xc546aa4d7f8856) (w 0x9ac13a87309aab 0x34f451a8d5e9b03 0x34f451a8d549abf 0xde451d81fc9b07)) (q (w 0x361e1888a269b0b 0xb943978d371561 0x2cdc0a0833901da 0x1da4381872306ea) (w 0x361269bc68b1052 0x54a6c4c1c1067e 0x1bf40a080f301da 0xdd43af87630d9e))) (q (q (w 0xc543388339055e 0x362c6c08ce29b17 0x106c1fe87090f12 0xd0c29685410e76) (w 0x1c2603384fd0a0a 0x67402d8d270039 0x15245588427085a 0x1f643e48ccb166e)) (q (w 0x209441387290e06 0x174434388291046 0x9ac13a872f1392 0x32fc2e8841a803b) (w 0x24cc49e8a5f0d0e 0xde43af87610ec6 0x19b42968525003a 0x13a200ecd830686)))) (q (q (q (w 0x10b632f83df024e 0x130a528ca510a91 0x1d8c1ba4d8b8946 0x332c3654d8d8dfa) (w 0xe5c39487030f1e 0x152456e87cd073e 0xd7c11346cb80ce 0x25064a0814286bf)) (q (w 0xff26c7c7030281 0x1a3a6c8c6ff0f0a 0x8ac11685710c62 0x364e49e8927045e) (w 0x7242b98afd03f5 0xfe41ea8d958abe 0xd341a887329b2f 0x1c943438cbf0ba6))) (q (q (w 0x1be437f893d1266 0xf5265fc66d0df6 0x27f46528779166e 0x1f04356878f0e06) (w 0x152436583970f9a 0x14b40338a5115ba 0x1f840fd46cb8a4a 0x36660e481fa94a3)) (q (w 0x1a1c6cdca190add 0x163a6cec5d1084e 0x1b4c1e8819d14a2 0x7242af80ed01ee) (w 0xbb41a6873094a3 0x32fc4998d931a6a 0x29440a086fb0df2 0x1e3c20d873b0ef2))))) (q (q (q (q (w 0x113c2c74a518392 0x32fe0e4855f194a 0x32fc2c7877d07a1 0x1f0438189fd197a) (w 0x34d60e4855f0f9a 0x1f3469a8703166d 0x120c24584229a6b 0x135c21d83bc9b27)) (q (w 0x2406c8d9f89aa 0x368e210851e9b43 0x332a51bca37144d 0x2ac465e8da5926a) (w 0x2b3a6d3c78f0836 0x1d8c1ba83111a46 0x50c37f86fd0e4a 0xbe419b80bf037e))) (q (q (w 0x348e092824114ee 0x50a6d4c5311141 0x1d8c6984c019802 0x50400686fd15fe) (w 0x34c60748127023e 0x36ae5678aff0375 0x7ea6d6c5311135 0x348c56a4daf9656)) (q (w 0x4a2691c657056a 0x368427384e3009e 0x2ac2094c657095a 0x33e667c8cd31a82) (w 0x1e1426b839307f1 0x50400686ff01c2 0x138c07481230782 0x195c2568da109ce)))) (q (q (q (w 0xc742e98b589b63 0x14944e44b59832e 0x2b745ac846308d2 0x7f26d9c5030cda) (w 0x130c52f8c890386 0x32d41bc87a70ec6 0x36cc231846904d6 0x32446c18add0192)) (q (w 0x348c43b41c38a06 0x135a691c8791566 0x36ca506c4d5141a 0x140c0e18d83068e) (w 0x7c429688208387 0xde431c82af0382 0xd0c17482ed0a4a 0x1be449986fb124e))) (q (q (w 0x3a40a086fd0ec6 0x360e256865709ce 0x4a46c18db111dd 0x1faa6c1c13105be) (w 0x36d61738db38e52 0x1c046658b370ee9 0x1dd638f87271266 0x1cea54aca9506e9)) (q (w 0x36046dbc52d0a4a 0x7ec2b68a95062a 0xe7c1cb877503fa 0x723bac3430cda) (w 0x1dd63ba87098e12 0x1b4c3578a531995 0x14943fc841b0bfe 0xe7c1cb8db70a5a)))))) (q (q (q (q (q (w 0x71c384866d0686 0x1dd2384c7750382 0x7ea384c7090392 0x1c8c6718b3703ee) (w 0x9ac6c441f78e06 0x14b4292878e8eeb 0xe5c6dcc29b1b13 0x36ee1a18b21073e)) (q (w 0x7dc2ff88370d5d 0x14b46db841b0ff2 0x9d46554dbd8a4a 0x1e2465387290e46) (w 0x3b43ba846907fa 0x36ec1a18b2101ee 0x6743c48d969957 0x106c3bc829b03ee))) (q (q (w 0x14b42928cab1b12 0x36ec1a18b2101ee 0x2ac46d2814083ef 0x365e6c48cab8536) (w 0x36961a1839f072e 0x338c4ad8d771b01 0xf5455e87890efe 0x106c3fc87790bfe)) (q (w 0x14b41a18db71b12 0x7c465445ff8a4a 0x1e243c08ca7124e 0x17fc23486cb07fa) (w 0x7243ba852d0a4a 0x1c240fb81c71b4a 0xafc6c188e911f6 0x36c409441f78c16)))) (q (q (q (w 0x7dc46c88db0e13 0x348c16f8ab30262 0x76281801c83ef 0x1fe633a8caf1465) (w 0x1cc420d866f16b1 0x30c06486d10da6 0x2b74648846308d2 0x131a5acc39b0a06)) (q (w 0x19c469b4ca79312 0x1dd42818b59062a 0x15bc6a68cee9953 0x1d2c3a789270f0a) (w 0x1fbc39782af05ce 0x157c6ca819d1956 0x32be59080f70736 0xabc4dcc9b90e3d))) (q (q (w 0x65c657872f03fa 0xe6c6ca819d1956 0xdc2657cb2101ee 0x9ac19281fd1476) (w 0x32ac3ad8caf043a 0xe6c6ca819d032e 0x1b2a192cb2101ee 0xdc66de850108d2)) (q (w 0x9d41b886350ff1 0x743ba8d85064a 0x761a1860b057e 0x1cb46c0819703fd) (w 0x118c1ea87770ef6 0x1c943c28cef07f2 0xce417281410dfe 0x71c0e081c90736))))) (q (q (q (q (w 0x2d6410d8ca886e3 0x17fe28085fe8437 0x118c23480c91b4d 0x17fc2928add1922) (w 0x1e1455e45ff8736 0x182c2ff475b8f46 0xdc40e381c10392 0x256c357401d803a)) (q (w 0x7600e887a86e3 0xa6c0d38daf0281 0xe546cb47f98e22 0x744414a3b95a6) (w 0x2d665588d88803b 0x2acc0fb801d10f1 0x384506401d9a46 0x32a639281fa83ef))) (q (q (w 0x194c006879503ed 0x170c2ca812707c2 0x31fc6d084e709c6 0x7de15a8657095a) (w 0xde43b18a4d158d 0x7bc0928241066e 0x14c440f45958502 0x23cc46481f70b2a)) (q (w 0x7bc03388ef11b2 0x23240fb88e88b2b 0x2b446d8889e83ef 0x3a40a086ff0f0a) (w 0x12b427184e70782 0x2cac0a047958cae 0x3a4655c1fd103f 0xad417a8921037e)))) (q (q (q (w 0x36140df82f8995f 0x32bc19b8d3119c7 0x23fc4658281056a 0x14c43ca4d238cae) (w 0x7de0f781f71a46 0x6fc37e8aa705f1 0xcdc1bc8d850ec6 0x232414082b5195e)) (q (w 0x32d43c44aa791e6 0x64c6544d2399de 0x6fc0a18acf0dfe 0x310c17c80bf0656) (w 0x49453b81c31112 0x235444f839b056a 0x338a0e1c657122a 0x32d415a8125195a))) (q (q (w 0x11cc69188d11136 0x14c432b81c30502 0x165432b81f7154e 0x2a4a0e1c879003a) (w 0xa0416f81ef198a 0x356a0fbc8f311b2 0x5040a181f71ac6 0x1d8c0e386fd14be)) (q (w 0xa041a18a931b0a 0xafc47788d911e6 0x7de55982df03de 0xc922cac1310e11) (w 0xd0c10d85ff0392 0x3dc0e38b208437 0xafc3ba83430436 0xb7c48a859511fe))))))))) (q (q (q (q (q (q (q (q (w 0x4a40ae87948437 0x200c67441298262 0x1d8c3b28a5f149a 0xc9614088fb136e) (w 0x50c1fe84c118a5 0x1d9c37e8a4d0f92 0xc944db84730ec6 0xb7c094821b0502)) (q (w 0x1e143e38cc08437 0x1c0c65d847307fa 0x2a1c23983fd0f12 0x4a410d88e511b6) (w 0x70c0fb8ab305be 0x115424c401d803a 0x2e4c1328ae48387 0x2560c28c19012a))) (q (q (w 0x2eda0fbc6bd1395 0x50c37d8989124e 0x2b3c4f08193017e 0xc9667b8dac8437) (w 0x13b22cac1f70039 0xfe432880e90782 0x1bec3c082d70282 0xe6c6488c93017e)) (q (w 0x1c2607282d88bff 0x211463084791865 0x12641c28383014e 0xac01284f905ba) (w 0x135c4ed8b4d076e 0x23d40068ab901c2 0x368435a853f11e6 0x2bfc00643b7895a)))) (q (q (q (w 0xad417a837d0933 0x2b2c1db80670252 0x138c2e183e707c2 0x7bc2568c7f1b42) (w 0x14c467a41298cae 0x1c0c3e485251986 0x140c3438829104e 0x23a447a866d1572)) (q (w 0x140c46b43b791e6 0xc941cd85ff0436 0x1c0c68a421b86d2 0x247464687890a5a) (w 0x17fc27d85030a02 0xb8c405432580ce 0x2cdc25f87571476 0x1c0c0a08143197a))) (q (q (w 0x2b742a487cd0f82 0x245c239866d0a06 0x19c10d8325122a 0xad461c42e3876e) (w 0x11cc36544bf90ee 0x17fe6a388870a06 0x140c2a4893f1461 0x245448b84730cda)) (q (w 0xdf425f85ff0d97 0x161c43e82e30622 0x4a41db83690cae 0x12fe2ca801d0d6a) (w 0x50c3788d271ab5 0x1c0c49389fd0282 0x185440487ff0ffa 0x11cc2f885c70abe))))) (q (q (q (q (w 0x23fc47d890111fa 0x1fe46c4477580ce 0x258c56983950b9e 0x17c4336850315ba) (w 0x72448a891708e6 0xafc10d82e3064a 0x2f2210dc3b700ce 0x221c6398caf03e2)) (q (w 0x17fc43b88851a8e 0xdf4365831100ce 0x12fc3ba821b0622 0xafc35a8129076e) (w 0x165400e83690cae 0x4a632882d6803b 0x1a8200ec01d1395 0xb5c16e864b192a))) (q (q (w 0x140c2e387d68437 0x94053883a85c7 0xef40e183830056 0x276c5a6843b05ba) (w 0x1af41f38cdd09ae 0x170c27184ad1b42 0x1af432b84ad18fe 0xe6c17187808387)) (q (w 0x221c4418889158e 0x1ad40e1887b10fa 0x7bc29f8b0b0d7a 0x7600e817702d2) (w 0x70e44980951089 0x272a192c0951099 0x24cc174401d803a 0x12b427543b78ebe)))) (q (q (q (w 0x1656574837a897f 0x13922ffca3506f5 0xf5c27146cb87ba 0x1e5608e8b668eeb) (w 0x12fc3ca89f50019 0xefc2084795895a 0x195c3ca47d793c6 0x166413181e88ff3)) (q (w 0x1bf458b493f8b3e 0x1f1614087c493c3 0x1f144434a3b8686 0x278c24e47c58686) (w 0x94205449d8826 0xefc20549e38826 0x2a9e0e48d849527 0x9fc6364ab38686))) (q (q (w 0x2ba63e48cc2958f 0x26b258bc531111d 0x36426b4bb78392 0x743fc8ad49873) (w 0x292652f8a4898c3 0x2c02636c0e514d1 0x1c63681bb01ca 0x310c17c81eb0016)) (q (w 0x4c415a8ad5024a 0x195c33385ab03de 0xb5a56acc61003a 0x28ec44a4c6d990a) (w 0x224444d888f113e 0xa9c6364c738a62 0x1ca41ba8a2d0622 0x2352642c3430ed2)))))) (q (q (q (q (q (w 0x2b5448a88ff0f8a 0x195c33385bd18c2 0x110c69547c5803a 0xa41ff84438806) (w 0x13a434a86790d26 0xae408e86530d2e 0xb5a349c9f5001a 0x6ec384469581ca)) (q (w 0x194425a86950666 0x1b0c0f786928d2b 0x7bc09886950a7e 0x1a4e29f86c30aca) (w 0x72464d8c850fd5 0x21dc3498a3b11fa 0x318456a8c730b56 0x7432b86670b7a))) (q (q (w 0x18d41b846938f8a 0x7241bc8a2f0ebe 0x234448983430be2 0x16ac3e282810d26) (w 0x2b5400e86570cce 0x1fac2928cfa86e3 0x23944718c9b1a6a 0xdc447088c711b6)) (q (w 0x16f42d58c6115aa 0x741f786570cce 0xffc61c800c86e3 0xffe25f84ad07be) (w 0x138a349c531113d 0x2fb234ac4ad07fe 0x1a5e47e89010392 0x1a1a384c66d134d)))) (q (q (q (w 0x140c3368c9b1356 0xdc433247c58b8e 0x1de41e843718cae 0x19f24d3c52d1b12) (w 0x2ed400644f589ea 0x12fc256842d07fe 0x31240f8861687ff 0x2c5a33ec8030ae2)) (q (w 0x1a4a1ffc3ff0f2a 0x49c2724693999a 0x12d4006479587be 0x28ee29888949357) (w 0x351a56ac5311139 0xbd40df8ad51792 0x3457f831106fa 0x16ac33284e7023e))) (q (q (w 0x333415a86570cce 0x2f244444bb58f2a 0xbd40df8ad518c3 0x3457f831106fa) (w 0x16ac35a8bb5096a 0x199466682b50cce 0x1a4c6d687950cae 0x195c33286bd199a)) (q (w 0x31240e589a68d27 0x11bc40e89fd17ee 0x140c33689630d0e 0x235c46585f11512) (w 0x1a4c46888d511a6 0x1ad435e83ef07fe 0xdc433385ab0cca 0x199a1ffc01d0cae))))) (q (q (q (q (w 0x346a349c6570d2a 0x14b46ce8a5100c2 0x19b469a85490a4a 0x246448e855f0a06) (w 0x2ba234ac91511fe 0x149441488270e06 0x140c33685c70d0e 0x18524d3c91b11fa)) (q (w 0x171c13782790c22 0x20cc68589010d2e 0x1f9c38187c90ffa 0x326c3f587e913fa) (w 0x342a308c9a70be2 0x1fac3f487030f92 0xc4449e8a308d2f 0x341758c6d0e96))) (q (q (w 0x139432884b501d2 0x18e41e089a109c6 0x72434b858d0b22 0x244c6d6866d0be2) (w 0x1a5430888fb122e 0x1ad42d583ff0d26 0xda433286670d7a 0x741f7865706e2)) (q (w 0x22143e2888886e3 0x220c679887d110e 0x1ad42d588710ff2 0x2c2c33286670d7a) (w 0x195c00e837102de 0x1f943b1401d90fe 0xffe079889686e3 0x1a8463685e105a9)))) (q (q (q (w 0xf522f0c63f0c8a 0x11341fb46118efa 0x15ba34ac4630d27 0x138a34bc3970ba2) (w 0x15c1ea47c58782 0xf423fcc3fd07ee 0x27dc26149a7807e 0x11242a44a318fba)) (q (w 0xcfc0e782e694a3 0xa6c0e882ea95d3 0x2ed6398872f0da2 0x31ce22584470b15) (w 0x28a642c3c107ed 0xdea00fc0a5003e 0x76417a40a384f6 0x323611981a284f7))) (q (q (w 0x324e1d180c90995 0x108a654c31b0d11 0x32d628a8caf8a1e 0x147225cc0bb0971) (w 0x40a28ec521083e 0x19a2081c0050dee 0x32f62de85218d7a 0x1562660c0e905e5)) (q (w 0x19b44b14cc38902 0x1e2c4174cc58be2 0x338e359866499bb 0x8ec0138441011d) (w 0x2702013c09f014a 0x32220c5c70cda 0x36c0a849c180e6 0x1964671407d80fa))))))) (q (q (q (q (q (q (w 0x33ce28b84d899d3 0x39e073800b0115 0x186a0f3c65d03cd 0x18dc5fe4cf59006) (w 0x17443474bfd8c62 0x33de1e38c468d1f 0x2e0267dc11309cd 0x1140a64b81808a)) (q (w 0x366c3484d0b85f2 0x15ba68ac31b0b8e 0x4642734d1b8b8a 0x34c603b81509a47) (w 0x285269ac6b50cc9 0x1ac43324d3780ee 0x46450084e89a9b 0x195c25a84e69ab7))) (q (q (w 0x3656087814e9b07 0x162a037c06f02fe 0x326cbc5f3078a 0x3540064d9b8212) (w 0x186c57685489b4b 0x17862f08c9695db 0x369e018857b0375 0x5426d7ca190d21)) (q (w 0xb726d8c14b0086 0x940188151070a 0x36f61e085989b77 0x36fe362876d074d) (w 0x370616c8b010375 0x166a6e1c5c71865 0x2e0a6e2c5991596 0x158c2bf4b8386c2)))) (q (q (q (w 0x37262d886629b8f 0x372e2d385630af9 0x326e6c5bd0d85 0x374608d8dcf8242) (w 0x9026e9c4ad09d1 0x319e15a865918ce 0x7aa6eac6b11b91 0x158c6e24dd7809a)) (q (w 0x198a6ecc6550b4e 0x272a6edc6550b4e 0x3e43694ddd8d6a 0x25946ea4ddf81de) (w 0x157c68149658bb6 0x37864be858e9a07 0x369a415c82b0c29 0xe6c4f94de39602))) (q (q (w 0x61466a4de58abe 0x379e1d784d299ab 0x2e4649789fd1721 0xfea6f4c4610c35) (w 0x12443174deb8efe 0x37be5cc86ae9bdb 0x316a6f8cc03098d 0x49c6e94df38942)) (q (w 0x6fc09082f89beb 0x37e61cd84ca9bef 0xdea6fdc55f0ae1 0x131269dc31d1a76) (w 0x13826fec4ef09e2 0x158c3294dff81f6 0x380e15482ca9c03 0x1d12702c34305d1))))) (q (q (q (q (w 0xc6c4074d659aca 0x134c01784d49c0f 0x1d3c3f3858e9c13 0x323e647813c9c17) (w 0xb7416b82b91699 0x38360bc813c969b 0x2a8e1b98aa30d5d 0xb2a707c1830aa9)) (q (w 0x12442a84e1193d2 0x1adc24b85569c27 0x38560d782dc8aaf 0x56a70bc05307f1) (w 0x6040ac4e198612 0x386e32d84e882b3 0x52a70ec2430371 0x196c4c94e1f8302))) (q (q (w 0x38861d784d69327 0x131a549c9e31525 0x1b843ef4e238f3a 0x389e0c7814a9c4b) (w 0x522714c65709cd 0x1cf4165414982fe 0x146c4ed4e2b9016 0x328e1548ca28a37)) (q (w 0x1322716c5ab1551 0x281c3d544c989f2 0x135421d84d69c5f 0x35e66bc84d49c63) (w 0xdd2719c829144d 0x9fc1bc4e35876e 0x38e635f86689c6f 0x328a71dc2a90f15)))) (q (q (q (w 0x1b841664ca386a6 0x138c02784e69c7b 0xf8e1f184e49c7f 0x12b471f41238246) (w 0x195c5ce4e418cae 0x15bc49486149c87 0xfe44988dfe9253 0x1982722c0671263)) (q (w 0x254c67986430aee 0x1fac3948a2c92a7 0x391e038821499e7 0x392631f86491c7d) (w 0x1362725c16d06e9 0x12d405e4e4d875e 0x2f608680d50572 0x38821f1c11707c5))) (q (q (w 0x38442634e4f8962 0xf842568d109c23 0x2a6e18e8a9a9a23 0x3ec702c2a91c09) (w 0xa1423b861a9ca3 0x395612285ea9ca7 0x199a72bc4b31c7d 0x29343b14e598b5a)) (q (w 0x3976140861a9cb7 0x203272fc4b51325 0x2c8c09f4e61810e 0x39960df82109cc7) (w 0x138a733c3af0815 0x147c2108e6987d6 0x37c4ed4e6b9c62 0x39be25984e69cdb)))))) (q (q (q (q (q (w 0x1822738c64d0af9 0x38742be460984ba 0x393a70ec64d0b02 0x1cc0a74e4f81ae) (w 0x342e08a8d0a9ce7 0xbf24dfc9bf05f9 0x13e46a84e758cbe 0xb143c54d518ade)) (q (w 0x39e60f082f89cef 0x356a73dc0df05b1 0x356e32f8045008e 0x2d9a73ec6590ccd) (w 0x16a45834e7f8cbe 0x3a0e32c8bca9d03 0x3a160d780d505b1 0x53a743c087029d))) (q (q (w 0x39840a64e8982d2 0x3a2e38c81d69cc3 0xdd2746c1af14d1 0xf9c4d54e8f8636) (w 0x3a4632d84e509ce 0xbac19c80ab0e81 0x199a574c2e715d2 0x28aa749c65f0b62)) (q (w 0x181a74aca330a86 0xadc16a4e9784ba 0xa344da4e99835e 0xbc26883be936b) (w 0xf1c0f983f89d37 0x13bc20d4e9d98aa 0xd444e44e9f8866 0x8fc55d4ea1869a)))) (q (q (q (w 0x74a55dc57f0afa 0x3a8e2c5858f04a6 0x3a960bd81731079 0x3a9e06280cd0da5) (w 0x2ca575c50315d5 0x12cc50240b38162 0xc340ad44b38a22 0x1204244842282b7)) (q (w 0x5c3698e9e940b 0xb2434582cb0d12 0xb4010820e9d53 0x1f4e3e982ca9d57) (w 0x1a2a0adc15b02c9 0x4642724165863e 0xeae28a83aa9d5b 0x1c440808cf10349))) (q (q (w 0x3abe398872f0da2 0x4f23d4c4a10f51 0x8e47554d8d9b1a 0x3ac61ac827a9d57) (w 0x252a759c5c70ae1 0xe6c2b9494b81c2 0x3ade03081429d6b 0xb626adcd5b029d)) (q (w 0x17a43504eb98ca2 0x6041c64ebb8a32 0x3afe2568e209d7b 0xd0c760ca530d5d) (w 0x1e2c3d58dfe9d87 0x199c3228e7a9d8b 0x3b261938e989d8f 0x166c1f4c45907d1))))) (q (q (q (q (w 0x3b3621c857c9d97 0x3b3e32a85a90ccd 0x19b4405881d16bd 0xf04230840a9da3) (w 0x2fc5bb4ed38726 0x3b5637087ea96ef 0x3b5e21984290c39 0x156a76cc9e90989)) (q (w 0x1b62514cded1452 0x1ec0a84edb8a06 0x397e0868e5e9dbb 0x3b7e0c684970ab1) (w 0x3a6a770c4ad18d1 0x12b47144e9b8876 0x371632a8dc49dc7 0x37d2700c6551c01))) (q (q (w 0x1ac44b24df58cbe 0x1d76289875c92cb 0x36ea6cec4291b39 0x19746064dbb805e) (w 0x368e20e8da2981b 0x16762ce86410b41 0x36822d0c2b91d09 0x10a45df4da18962)) (q (w 0x35ee2838d7a977f 0x3a16208802f0fad 0x3b9627d85010835 0x2182538c55f14e1) (w 0x231a52acbc314aa 0x39dc2634cff99fe 0x2ac37887409dcf 0xb34164824d05fe)))) (q (q (q (w 0x1b8453782eb03f2 0x72415487290e46 0x7e411682c89dd3 0xaa439186e11dd2) (w 0x26e40fc4ee98392 0x32940e48d3f04aa 0x1bc405586d09373 0xb342b982eb0032)) (q (w 0x1c7c4f389271266 0x66c2af82a90e42 0x26547744d3f8392 0x1e424cac2a90dc2) (w 0x1b441d2866f094a 0xfcc218860f0bae 0x15cc2b88821002a 0x7e401c89950fbe))) (q (q (w 0x1dcc3f68d3f03f6 0x163c65f8731043e 0xaa44dc855f0392 0x1e422ebcca50336) (w 0x1e42255c6770956 0x1dbc33883a51912 0xe96218878f1a3e 0x1e4436284a31849)) (q (w 0x175c1d286770956 0xfcc218860f045e 0x26543ef85730ae2 0xe40fc8ca5197e) (w 0x157c0e4858f03f6 0x12ae3ab880a874b 0x130a33bc1a10599 0x12841cd8773974e)))))))) (q (q (q (q (q (q (q (w 0x72c02a81fa8fdb 0x26564f482ce9043 0x1a8427c8311098a 0x16fc58349b98d3e) (w 0x30963cf8c5493d3 0x1e143ed8e9d0ae5 0x2aac3ce87a313fa 0x1a9a65fc55f0942)) (q (w 0x378c73d4d3f887a 0x19943218645184e 0x253c6ff4de381be 0x3ec03383c7027e) (w 0x15fc21d8af49dd3 0x25962ed89650afa 0xf1c25480ef09c1 0x3bae2df8c7c95eb))) (q (q (w 0x3bb61668e250ae5 0x2fc2777c0db1429 0xc041734ef181f6 0x29b42c64ef385fe) (w 0xc42bd83bc94db 0x37c6138e310af7 0x3bde038800c9deb 0x157c77cc3c70b15)) (q (w 0x3bf607d813e9df7 0x295a77fc03703a5 0xf1c2704f01879a 0xe5c2e4856e9e07) (w 0x36cc1754f058c6e 0xac41754f0798aa 0x2b142614f0981fa 0x3c2e49e89890a0e)))) (q (q (q (w 0x33e36286ef019d 0x34c2786c22b034d 0x3540a54d3181b6 0x7747354f0f821a) (w 0xe04097820f15ca 0x544704814d0302 0xad4322807b000e 0x37c0d682dd065e)) (q (w 0x39ae4a5865109d6 0x32788c9b5071d 0x76c1074e479c8e 0x26043218ef49e27) (w 0xe1410a820f0cca 0x274c1de4ef58702 0x19143288e3109ae 0x3c5606f8e1505ae))) (q (q (w 0x5426d7cdaf1bf5 0x37c102820d1dea 0x391a102ce6b1e2a 0x8240a84e479cd6) (w 0x21c6d042098702 0x8240d782151c8e 0xfb424e438181be 0x7746bc8ab70842)) (q (w 0x12c46d0810d04c6 0xe14026800d044e 0x80c0a8814d0316 0x6bc10282090702) (w 0xc9c197832d01be 0x89a0c5ce6b1e2a 0x3403889b51e26 0xc9c0c582d90572))))) (q (q (q (q (w 0x39ac06f8f15065a 0xaa418d8e948317 0x3f408080ce83bb 0x94c30d420381f6) (w 0x249c3e542058496 0x186c1178cb68413 0xc7434543818c2a 0x28e0ba80a2893b)) (q (w 0xd0c15483b706e5 0xb9c01d8104876f 0x1442724ab785d2 0x11c2724d79809a) (w 0x172c4e44e478086 0x39ae2b985710862 0x3a561a980ff05d9 0x3bd6369877d07a5))) (q (q (w 0x3c4e29985371391 0x3c56414876906e5 0x108a495c2ab1255 0x2c1a247c48f090e) (w 0xd247254f178cae 0x3c662dc8e7c9c97 0x244a78dc6571a99 0x234a78ec5ad0b72)) (q (w 0x3c7e73e86670caa 0x3c864e483970add 0x3c8e48086b111fd 0x752792c6b11dd5) (w 0x39f2793c6d10e36 0x1c6c0e94f298b82 0x3cae05586f10da2 0x2c1a796c3cb0b1d)))) (q (q (q (w 0x308c48c4b078cb2 0x3cbe2df85ad0b82 0x22b2798c0cb1519 0x85a799c9050336) (w 0x1b9279ac5c1010e 0x3ce60368f378d8a 0x3cee0d286d10e25 0x3cf6397871903a5)) (q (w 0x360279fc4730c35 0x3d061ba837b0672 0x3d0e23183c307ed 0x27f417586390b19) (w 0x29ba7a3c7291e8b 0x73c2fe83511d82 0x197c08f84e69d83 0x10ec69f4f49896a))) (q (q (w 0x34fe0cd82cc8877 0x17444e44f4b8552 0x3d3e325869e9e9b 0x166a7a8c0cb10f9) (w 0x3d4e32786450b5e 0x39fa5ebcbd70add 0x1ed42844e7f8232 0x5c79d4f558db6)) (q (w 0x1d5a79dc2c90596 0x3d5e1e383c91d4e 0x3d6629485230f1d 0xbcc17b81d914fd) (w 0x36c6204f5b8cb2 0x3d7e1ca8a569ebb 0xba232ec65d1cf1 0x168a73cc2a901f6)))))) (q (q (q (q (q (w 0x19446134f6183d2 0x37c6d882d7169a 0x166c02885989ec7 0x1e3c3bc83d29ecb) (w 0x53c05881509ecf 0x3dae3a481fc9ed3 0x3cfa7b6c1c914dd 0x19b44a34f6f8be2)) (q (w 0x11027b9c95b1ee3 0x14d45ec4f758be2 0x5ac0a04f778d5e 0x3dee065813e9ef3) (w 0x2f2a7bec703027d 0x12b47344f7f8cae 0x1642734c6571c82 0x173c4e44f819ae2))) (q (q (w 0x3e162db86689f07 0x2fda7c3c6391df1 0x66c1674f898782 0xd3411a85d69f17) (w 0x279c1548f6d0592 0x15c438f89fd1266 0x157c0cd8721124e 0xbd46eb82f69f1b)) (q (w 0x3e3e1cd8cbe9baf 0x5427c8cf8d03f1 0x1840fe4f9381ba 0x3e5e2e386169f2b) (w 0x2fba5aecb5d0afd 0x4640a74bef809a 0x3e6e0f98a2c9f33 0x3e7628b84ad1c11)))) (q (q (q (w 0x3e7e1a4816d06f1 0xbca500ca0109cd 0x189c2074fa18222 0x15c41d181a2881f) (w 0x8c411a85709f47 0xc4c18c87329f4b 0x26464c883729f4f 0x3e427d4c6771769)) (q (w 0x1b7a7c8c1c90336 0x2b027d5c2ab055a 0xc744e44fad8a06 0xe6c5384faf862a) (w 0x1ae79b806a9f63 0x2f6e1e7810117b5 0x1a1a79bc17906f1 0xb9a7d9c66f09fe))) (q (q (w 0x34ce39489fd1a66 0xb527dac16906f1 0x19c0ff4fb78c8a 0x330619b8cc09f73) (w 0x27227ddc05107d5 0xb1c1bd4fbd8bea 0x29f43f08c489f7f 0x37ec4ff85d69f83)) (q (w 0x203c18f83170336 0x7240ee4fc38b8e 0xba40558f3a83bb 0x7441548f6d0596) (w 0xc6c5418a9b16be 0x20dc37087290cda 0xd0c7b8882f127a 0x3f1e1e08ad09f8b))))) (q (q (q (q (w 0x20944fe87d90cf9 0x19f62af881d1046 0x2fda7e4c3371ee1 0x256c7e44fcb878e) (w 0x3dcc3ea4fc98faa 0x2fa27e7cdfb1f9b 0x251a5f4c4e500a2 0x20cc5af861706d6)) (q (w 0x27f43f3893d0ffa 0x19b42f885c70fc6 0x3f460658a0686d7 0x2bde2b78af707ed) (w 0x7fa7e9c3371f41 0x17244e44fd58326 0x27f464d4fd78b96 0x3f6e33e86869fb3))) (q (q (w 0x1a1c7eecaad1555 0x3f861b58bf69fbf 0xb227f1c31106e5 0x294c7b84fe58336) (w 0x3f9e78a8b5e94a7 0x268e7b889a306e5 0x3aca7f4c04b07d5 0x131a759c55f0336)) (q (w 0xa6c3974feb8736 0x3fbe076813c9fdb 0x15ba7f8c1bf1891 0xb22646c573191a) (w 0xabc1734ff38556 0x32c1cd8a069feb 0xe6c27f8d8a9fef 0x65c13a81fe9b17)))) (q (q (q (w 0x346668c847e832f 0x3fe60ce83a30ae5 0x35da7fdc5370835 0x6fc17a4ffd867a) (w 0x11242fb861a9fff 0x400e03383fca003 0x401639781c71561 0x1a1a7eac0671fa9)) (q (w 0x1a22803c66f09de 0x2724804c671062e 0x40362e78ea0a017 0x403e18e827d06e5) (w 0x404630d822f0c29 0x142a747c1791d1d 0x10bc395c72b0f72 0x40562808548a027))) (q (q (w 0x405e34384290c29 0x752349c4490d25 0xcf4398497b92f6 0xa047f15019868e) (w 0x2fee5fd89469fc7 0x542785c4a11e15 0x6fc2c8501b804a 0x407e2308772a03b)) (q (w 0x163268fc5251a3d 0x1d6419150218c62 0x4045584323843e 0x2f6e0e88bda8eb3) (w 0x95612882550b19 0xdcc53781f10591 0x7c63b487290dc2 0x261255bccb3156d))))))) (q (q (q (q (q (q (w 0x5ec71b49858736 0xd9e0c083669967 0x4fa71bc0cd1561 0x1382811c05501f2) (w 0x40966ef86d3079e 0x34be1d08d2f0985 0x409420d83cd1a89 0x35164fe892f0942)) (q (w 0x142a036c17500d9 0x14cc20d44198832 0x106c6c583d2a04f 0x1a221e9c6d30efa) (w 0x92c0eb50298ba6 0x4fa815c1fb03fe 0xfc0fd502d80aa 0x40c63388688a05f))) (q (q (w 0x7f2819c3430d5d 0x245a786c1fb1e1a 0x299a6a4c8d11a92 0x4fc226801507e6) (w 0x131c2178dfd09c2 0x2be21f9c4a1098a 0x1b441594dfd8dbe 0x19b4785841a8567)) (q (w 0xb3a81ac5330a6e 0x1b281bc319033e 0xc74814406d8072 0x40e618a9030a053) (w 0x40ee1ce83c314ad 0x40f619786b90721 0xd561aa8359044d 0x17146b7503f85ee)))) (q (q (q (w 0x358268bc6a71a2e 0x63441e4d618022 0x113c30a4d6f8306 0x9b43975041888e) (w 0x65418c82ce84db 0xd7e1b0835ea087 0x250a1b0c5110845 0x41160cd82a9032a)) (q (w 0x411e36983d30ead 0x1b6c3b883c3074d 0x10bc28587b50f72 0x9e4137872e8ee3) (w 0x1ee621985d88f6b 0x412628384ff0f1d 0x3fca136c27704d9 0xd143974277862e))) (q (q (w 0x105c20c433b8676 0x131c2178dbe882f 0xc0c4054419898a 0xf2481d430385ce) (w 0x60c4384dbf872a 0x40be01c902e9fe7 0x138401d803503f5 0x404c263502fa05e)) (q (w 0x10c430e503b898a 0x13bc76b872a8863 0x10c420d4ed7a002 0xb044054431993e) (w 0x3db43568590a097 0x1aac25546ad8392 0x12ae17582e90392 0xfe2285c4ef0a15))))) (q (q (q (q (w 0x1642826c3c900b2 0x3b5c261504f8392 0x414e355880aa0a3 0x414c664c0fd1991) (w 0x540fd50538562 0x415678486d30036 0x415e00c8dbf1de9 0x9b282cc2af1015)) (q (w 0x2ac403581f51a52 0x9b6157830280d7 0x40a181c233034d 0x8d42ea41038156) (w 0x366e6cd814a9a53 0x13bc395505b9b62 0x41663389058a0bb 0x25cc433818910ad))) (q (q (w 0x41860c78880a0bf 0x1cc2831c2810c39 0x330c2115065867e 0x36940a550678306) (w 0x32763688c9c9b4b 0x61643c81851075 0xacc38d821d03a5 0x25ac2c683cf0da2)) (q (w 0x157c4fe880b0abe 0x8764b68f0283a7 0xace440818910e1 0x16d40d585df0b09) (w 0x41a60c4838c8bbf 0x21c2835c8030c2d 0x19ec75d506d8302 0x2e5c4da89df1d92)))) (q (q (q (w 0xcbc81e82a1051a 0x26c0ad8166851b 0x32c42e42a1821e 0x3a8a5cbc8b90cf7) (w 0xc6c3484ebb8de2 0x3b2631a82c88d23 0xb2479d822b06e5 0xc4c18c8730a07b)) (q (w 0x46e08d800ca0df 0x41c643380cb1179 0x20ea839cec90d15 0xf24270507582ea) (w 0x21ec0c18970a0ef 0x157c2b9507990e2 0x41f62498558a0f7 0x41fe43680cb1185))) (q (q (w 0x21a2840cb0f10a9 0x41da841c8bf0196 0x3fcc44050858202 0x421e0bf883a9fe7) (w 0x171c2ba508990e2 0x42360c4888ea117 0x40a847c1af159d 0x67c1644103819a)) (q (w 0x63441d50918632 0x295e1d18a56a127 0x197284ac5f50c35 0x193c4085097856a) (w 0x7522d7c5af0cba 0x4234467481184a2 0xa3635c828ca11b 0x275e1978c1713ad)))))) (q (q (q (q (q (w 0xe4460bc29506ad 0x26d46314ebd9d7a 0x6f284cc3310652 0x16d610782150b6a) (w 0x1b4a7afc39d1ebd 0xfca84dc0c30192 0x131a84ec4c70736 0x17e4357509fa136)) (q (w 0x428e03d800ca143 0x3e82852c03507f1 0x21c4b34fa186be 0x42a621483fca14f) (w 0x13fc20d80c91bbd 0x26242af8d2ea157 0xafc8404d2f924e 0x2fc7f98146a103))) (q (q (w 0x42be11982c8a15b 0x4064357860f06e5 0x19b418d868916d2 0x42ce6898372a163) (w 0x412285ac5f90c2d 0x130c06280cd1562 0x410477a50b7898e 0x42ee38c878ea173)) (q (w 0x54285ec2310349 0x60c0a550bf841a 0x3152861c1112183 0x167a862cf0312fa) (w 0x166a765c5ad1d96 0x1e041fc50c797aa 0x432e4be8f02a193 0x433648b8c790ae5)))) (q (q (q (w 0x3d4c179826517a9 0x16be0f085af0cba 0x159432980bb0019 0x21c46e88a768177) (w 0x14e432c8a69035a 0x40fc625465d817e 0x21d25eac2b51602 0x3ac4572465d8cba)) (q (w 0x249c7d184c69d63 0x274c4494f539312 0x128444d889d1bca 0x64c74685390cb2) (w 0xd7c32c8e5914d2 0x197632e82b51602 0x7640f089b10175 0x6b432e8c6705ea))) (q (q (w 0xad47468a6905ae 0x3aac1af40bb8cb2 0x103c10b42f185e2 0x10842e08eeb07da) (w 0x2f2425c887b110e 0x15944418653218a 0x2214074865909b6 0x221c2f88be4881f)) (q (w 0x171413486230aba 0x161463e82170b02 0x170414c44b98b72 0xc2c43d8887066a) (w 0x220c20790c51792 0x128425d88850972 0xc440748369056a 0x7640f0832b1112))))) (q (q (q (q (w 0xbc17882f5037e 0x2bfc5d281ad0042 0x2c477780e5000e 0xad426d84bb0176) (w 0x1aec77540bb8cb2 0x3dc45cc859083c3 0xf1c0f088870be2 0x14ac44089d310f6)) (q (w 0x131a14cc659110a 0xa6444442f19ebe 0x2d462286528533 0x423c07281a90aca) (w 0xa641958aff159e 0x6fc0ef8bd512b2 0x90462182f9066e 0xad425d80bb212e))) (q (q (w 0x45407240b58cb2 0x2dba05dc0b1000e 0x9ea14cc2d70656 0xb5c5808ae506aa) (w 0x3ac213dc659056a 0x2ec24c830b856a 0x12ec43c827b0162 0x6a4567427b8cb2)) (q (w 0x9ec43c830b207e 0x2d615a80b50cb2 0x2f3a13dc6591cb1 0x2fda185c8bf184a) (w 0x2d443a440f8f3e 0x12662d68aa8816b 0x426a25cc96116bd 0x40d453c84c7210a)))) (q (q (q (w 0x12843a587511312 0x19761578f128ca7 0x131a3cfc6010b35 0x1e1470b49619cc6) (w 0x131c59189449363 0x37846ff4b998942 0x2f3e1d0872a974b 0x876250821d1555)) (q (w 0x26243808a7907e5 0x89a622c74b0ea2 0x63c1464b1d963a 0x3a646158b1c851b) (w 0x84c10b82570656 0x37867ee868a963b 0x5446d882b92145 0x43c4b34e1785b2))) (q (q (w 0x36c0068e8d80e2 0x21c47f98e1701aa 0x19a270bc5390a7e 0x3aae2df8e998d76) (w 0x3ac67f9905b10e1 0x3ac484580bf13e1 0x3aac29f839b110e 0x2224250853910f6)) (q (w 0x27c670b8193035a 0x2202571cae316c9 0x2f6c3694e178a56 0x385a758c5290836) (w 0x1ec77b49f193e2 0x3c0c00b82029dd7 0x249c49784c70ae6 0xfdc3c0877f1312)))))))))) (q (q (q (q (q (q (w 0x3bbe250855f078e 0x198c19a86bd0bd5 0x191415b8245087a 0x30bc16c85810afe) (w 0xcd60d785b91c2a 0x242a70acf731039 0xcd44414fa38a56 0x160456d857e866b)) (q (w 0x220c2dc86670c82 0x27c419a80db0976 0xcd40d78882866b 0x2ac47ac433593e2) (w 0xefe1df841493e3 0x95c742805103d9 0x170479a821305b2 0x274c32a8645010e))) (q (q (w 0x107422a83be9d0b 0x14e444e43bf8fae 0xe4c4f9855f1eb3 0x12840c1854f082a) (w 0x14ac486454f8caa 0xe4c4f9855f1fbb 0x153c3618627082a 0x220c1c386550942)) (q (w 0x854730814f017e 0xefc1f68051009e 0x3a140c981ad0fae 0x191432a86690daa) (w 0x17044e980870c82 0x2d426d84bb066a 0x153e6718e16866b 0x131a36ac2d90c8a)))) (q (q (q (w 0x23541e3840f881e 0x128446488d31586 0x1a7c21c8550a12f 0x3a3444e50a3902a) (w 0x14c4b350cf801a 0x2fdc1fc80e9113e 0x12841cd83c71e06 0x34746889292cf)) (q (w 0x259e29c90cf12ce 0x259a867c60d07ed 0x1e8c49789fd0f0a 0x428c27c84c50f3a) (w 0x3aac671863f0caa 0x36c70b84a10d66 0x1b5636a80bf01aa 0x220a4b3c7691011))) (q (q (w 0x27bc60d46d58daa 0x440674c05980a 0x4043ee8a9f07f2 0x37943d4857301fa) (w 0xe6c250855f078e 0x15ca60dc885019f 0x153c19a4a319462 0x434667188808a9f)) (q (w 0x4c405a8c1b10ed 0x153c43d86550326 0x153e44183350daa 0x3bac36ac1af1639) (w 0xcd42a785b90b42 0x1ff46f484148a9f 0x17c44f989fd0726 0x2434487855f17ee))))) (q (q (q (q (w 0x1ac435984a10a56 0x398413480bf1106 0xfb4028804f042a 0x6b43eb83bf0782) (w 0x1b543348e850326 0x274c0438c830c8a 0x12ec19a854f0b82 0x2352027c0b509b6)) (q (w 0x235c46988c71fc2 0x232446983c7066b 0x3ec4098828877f 0x153e3368b5f0686) (w 0x246c48c88e310d6 0x21b43368ec48b43 0x37fc43746d5923a 0x1fa43c58a790cda))) (q (q (w 0x157c36a8bf70fc6 0x308c76888f48dab 0x16842af86d5078e 0xb7416c8311054e) (w 0x348417445a189b6 0x131c3d186530fb6 0xe6c2e3834301f6 0x246c48c88e310d6)) (q (w 0x21b23ebc4a111e2 0x24bc4fe8dff17ee 0xe6c1e384c70f3a 0x1c547a947e98942) (w 0x1104417827d206a 0x19b42f883430d5e 0x23d447988d91572 0x1f5e3eb855f0fd2)))) (q (q (q (w 0x1afc1df85a1017e 0x224a1dfc4a10d76 0x3d6436a83c70a72 0x168419689b518c6) (w 0xb6415382b710ee 0x1f5a2d0c4a105ba 0x1e1461646d58942 0x131c42787a300c6)) (q (w 0x21ac7ac839b012a 0x1f5e25088f11232 0x1b543eb87e910f5 0x16fc2d080bf212e) (w 0x2d40f783bf0cc6 0xd0c7b843bf809e 0x1aec35f891511c2 0xefe1df88828b43))) (q (q (w 0xd0c07d865305d1 0x194e48e88e510da 0x8641a181d505dd 0x426c0d1820310be) (w 0x131c38a871d002e 0x14dc4cb90850836 0x141c27f8729125e 0x3784414881d1046)) (q (w 0x12843368c7116be 0x42a428640178736 0x3241e185330272 0x131c8428dff06ea) (w 0x1e1453c875f1556 0x1d3c3a889331312 0x3ec1a182e90e96 0x194c00b886f1222)))))) (q (q (q (q (w 0x236200bc4a10736 0x218447a88f30a9e 0xb6418882a7002e 0x6fc109401785ba) (w 0x3ec09f82ed00a6 0x239443681398686 0xfe2177c7030e52 0x1abc00985ef1b7a)) (q (w 0x8c42ae8ea10346 0x15bc28384ff0e22 0x422c5b2904916be 0x14361cd866d0b8e) (w 0x143443781391221 0x1f6c41382ef0a6e 0x1ca4381895b0f0a 0x1e9c3ce87a313ee))) (q (q (w 0x7bc250839b098e 0x21ec2d68aa9009e 0x7bc43b8017017e 0x161c29f804f016a) (w 0x16b455486bf173e 0x2e7200bc883077e 0x14ac46741398b7e 0x3c0c4be8efa85df)) (q (w 0x243c48680fb0be2 0xefe250852b10ce 0xefc286c52b11d9 0x16fc2d682ef1f46) (w 0x2d400b83bf8cce 0x17bc55a4017809e 0x153e1e38efb07ee 0x19546ac85c5110a)))) (q (q (w 0x37fa36ac39b0622 0x21bc48d871d878e 0x1f6c41386d511ae 0x27dc49789fd0f0a) (w 0xe6c263879d0f46 0x1aec43d86550942 0xb6405f8fb70b7e 0x1fa448c46d58c8a)) (w 0x1f6c6ac8a890b8e 0x131c4fb88270f46 0x3ebc4a10736 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(11,41875671904548459190990903421059113012),(14,8412530502476195242009),(15,7674638256168252850309),(19,66800826099900788803485832),(20,125355601207437),(39,6678482547138361991220),(53,51509045306345168170716267565698564100),(54,5354734420190529641733038620614660),(55,87421443252359),(60,8560226109437798129797),(62,905323041642455173),(72,7932955723595909308551),(74,1153027619626934417),(81,11806208974138261053457),(86,12544200348019135275027),(87,124824616366432827151122451),(89,720663361554112654),(90,824251646380515380),(93,954863736451145863),(94,968373436022988947),(103,2089338279361330552385824536952856),(105,3099287203109908037636),(115,524947029589566521212081873028),(129,210466129132569437224426446854),(141,824246153117745284),(145,118211392823431),(148,116011094679700),(151,963870386419851397),(156,135256105296041),(164,7416307274094698725521),(172,8043649699386536173714),(173,65893504545896808691417230),(178,14020088513049064284205),(194,88521356869648),(197,8265100717857529208985),(203,10920927390935567114248),(225,77378632022259989718745104),(233,4605269959570605377019250422324011772013592580),(238,37782732329121247551463465),(240,132506252140713),(241,1040435979809603759),(243,1040432131183132807),(248,1072075721353374567144484126761),(251,16174997697),(257,3209981195393813356548),(258,1657386790648406055),(260,126041880375618785197236244),(269,633901773527669423647929835668),(270,31133566511758590756855830),(271,213858904293420),(288,104465887043734),(298,1612345298024652847),(310,124833028297934009629335590),(315,1387177408666705956),(317,15503646889),(325,33852284393686771224117264),(326,9335065917328211648665),(327,106115355779217),(328,1085473625753428145),(332,7084410011351044702356),(333,1787959290313760772),(334,9445818439364506919072),(336,65894094841707167598395527),(345,106113677393950),(369,126035128889805808591347780),(375,123157516836918),(376,6896242120141338596751410060214278),(377,104465886920854),(381,2892073),(385,10773389486384832880644),(386,126035017979635242799349786),(389,4624835079179773564950567679475732),(400,2361457992901419450412),(401,4575080794195117850668),(402,77379665039928123292680208),(405,139100905971886),(410,623994323835375601396826554422),(413,1783461190794838047),(426,106115691372716),(427,106115691282591),(431,105015642783903),(432,1139534415615606988),(433,58035154740059337426911374),(434,864796144500588702),(435,58337718290411612655591577),(437,13245325257006199382081),(440,2941249),(448,7464233777429770628539699872514124),(466,59488956659663841706005026728650768388),(469,1013427028241260745),(475,2398346975800010866710),(479,4990037330863450473493146536435797),(489,462804790268966318773661319349645105741828),(497,118211392774279),(500,1076477972109123718),(505,6937425968304082457275573987360788),(511,7895918079571503816727),(519,279805582444976172770781593620),(523,1567320846489067599),(524,6896266878942124277306173086023684),(525,224306412503116),(534,968389382095954055),(536,1010270297401675909507230244912),(541,1153060606586691772),(544,4612194985665198800944),(545,4787225613019065034864830428250252),(583,123709689569425),(588,17181761705),(590,14020088513049064382509),(597,8377645419075637493668444786466838),(601,1139534415481462938),(604,13614260143428863828028),(607,968391031363379333),(612,12544781312374891642900),(626,14430027926),(629,959382182841196677),(634,138555311235258),(645,1567320846489067596),(646,123158724796488),(653,1139528917520588948),(654,138553499295956),(656,16175136961),(679,487338852971504678199287786194376615075908),(683,9335137992517052792977),(688,222108194734179),(701,1049450876786745509),(714,37782916774043986845630496),(718,1071984270166769830),(720,945863871910669446201509445687),(727,8855477597407708258454),(730,596741507091464576815783280772),(747,886396201694690895436865437737),(751,1085493417432424617),(752,77380587620352029118341288),(753,9335097462319832735940),(767,1715907196182986784),(772,131407076245681),(776,15053002578593220976646),(798,1927607717301207090),(809,343044506590778530173465261029019766677554),(814,3210075772637134831660),(827,11363649242107861958661),(829,6715299436706505596949),(830,115154353777909426801123369),(838,1711436585126035516),(839,114852565098902885036040252),(840,14020088505352482988085),(841,180325209153604),(842,1477234009393668164),(843,13134644785966536564809),(854,108210298300744259275759657),(866,213856219611140),(867,14351814601070975533060),(868,216055242866692),(869,127008023060630),(870,17249050688),(871,124826092160020613624643610),(872,222652312633348),(873,224851335888900),(874,23021405258063329799764730928869709712327940169813),(875,15385147558008749203476),(876,4612100396326377136148),(877,213861052039244),(878,37783101282031965672382500),(879,31131979875570177766735876),(880,3547445),(881,1860016886029533206),(883,3252489),(884,3350793),(885,3481873),(886,216060075294796),(888,1612345298024325127),(890,3252503),(894,3449113),(896,3514649),(897,3547417),(898,3219739),(899,3318043),(900,37783101291024319976439840),(902,3318049),(904,3252517),(906,3350821),(908,3252519),(910,103366957998188231062380569),(913,3547433),(914,3481897),(916,3547447),(917,4575224926977527496780),(918,216057927548972),(919,217707194990636),(920,222105241501740),(921,224854020571180),(922,167679415926828),(925,222657145061452),(927,1481701871268839432),(928,2140029502323630850052),(931,14056905428455328612372),(932,2548009),(934,3449143),(937,12101573072442572193800),(938,218259904036963),(939,224307217989731),(940,14647106637931078631428),(941,12581008259530182959129),(942,9445872508950864896200),(948,3547457),(949,1107986125593821247),(951,3252549),(952,2515266407878315379145049138307076),(953,27808430166968156451012616),(954,1108003719927685321),(956,3252551),(957,3318087),(961,3023177),(962,3481929),(963,2941257),(965,1878068121400131634),(966,1896082519909613618),(967,217709342736460),(968,1945622115810689074),(969,3318097),(970,118210990366855),(972,69521167673649411661299865),(975,74357830281905344559308966),(976,1531274456545517588),(978,309519165702374335941162860564),(980,31133566489239492302766102),(982,3449175),(984,255041945254946268964603609110),(986,1783487578738401321),(988,13429788191944442880044),(990,192970331111500),(991,539804728798110070748749037703),(994,135254360342599),(996,3514721),(997,107605761626495690282967060),(999,15385039458423552778281),(1000,138542827675701),(1001,762589200042650530362150666244),(1003,2676402521487931695160194080385023747293675540),(1004,3449189),(1005,3481957),(1008,2941225),(1010,3449191),(1011,3481959),(1012,4868154669781910146590401945329684),(1014,30528771538038851413549064),(1018,33854018585810625662386222),(1019,762589200042650530363560067078),(1020,6653437517734143567478510691319833),(1021,33854018585804027250196524),(1025,3481969),(1026,8892362091552025682056),(1029,1860053722890649650),(1030,8412530547011919970441),(1031,4612194980714644938793),(1032,10847144917140509089798),(1033,1950092727203282966),(1034,77380587633869427754893516),(1035,99516809379987),(1036,959350843269857414),(1037,111225787599526599590420497),(1039,1337586683192983560),(1040,10920936384940078211079),(1045,1724940787072729168),(1046,14647106647829904506884),(1064,1080943079768596521),(1122,8744567407048492089396),(1160,141295566454848),(1167,2892057),(1168,1107989974220185750),(1169,114860497212369227316109380),(1170,110511187443849),(1171,3416421),(1172,34156213174253781957345348),(1173,11363577188362718978073),(1174,11363577188362450542617),(1175,3383639),(1176,215426352508498191853126098952),(1177,3383607),(1178,2547993),(1179,1265545583842967574),(1180,18740379584583234373206036),(1181,25691961310803128658108438),(1182,3416445),(1183,609136625549358428175966994566),(1184,1445673074249859080),(1185,51509613221243524374061317447175159812),(1186,10330568524683647590420),(1187,1720442135448969278),(1188,824242854582960260),(1189,959366238378991749),(1190,102265185853589),(1191,2810137),(1192,1396183508611162134),(1193,633901773121827542679359742100),(1194,1396149973036736534),(1195,1531274456680013844),(1196,99516071190662),(1197,3383679),(1198,3137917),(1199,87421443301508),(1200,25692699239097478362071048),(1201,37783433377478385121067088),(1202,76473450466229846103720136),(1203,3023169),(1204,869282149525799048),(1205,1612349146651205702),(1206,2810197),(1207,2793793),(1208,905316444572688532),(1209,869283249036984350),(1210,5645379301272462032926),(1211,1544781406935744532),(1212,3121461),(1213,30829748429675369062522886),(1215,2548021),(1216,17181515945),(1217,1153021571506962486),(1218,13134536690778379984932),(1219,1153008370857607198),(1220,3416405),(1221,1049444273005002792),(1222,1049422282772512792),(1223,8707894651363880632489),(1224,1391648023146627120),(1225,1040449725517078678),(1226,1535760461839237140),(1227,3449173),(1228,1535756613347213332),(1229,29319845709414273399390228),(1230,210015110414398),(1231,1873533183140954144),(1232,118210990170247),(1233,37783101291024319976538160),(1234,1855518784765689888),(1235,12027664488512367419431),(1236,4501500985682430394400),(1237,118211661054084),(1238,19647332212727234408218646),(1239,17181843657),(1240,1914105163078484036),(1241,135802303979668),(1243,1441187618577842208),(1244,5192923331761277002917761473871892),(1245,9445818456959310438560),(1246,11363577185613537116185),(1247,6490980194982786978697902001881120),(1248,905307647540011140),(1249,3023207),(1250,210014103388211),(1251,1153060608666992819),(1252,3320765255823988736044),(1253,2097367),(1254,2097335),(1255,117110606307475),(1256,117110136283270),(1257,16510427305),(1258,968384434159108228),(1259,9445872497404247711892),(1260,1153060609605738557),(1261,120960709206164),(1262,98964435640381),(1263,9445872497403912134830),(1264,1265547233580154912),(1265,1044949476249747589),(1266,105015844151461),(1267,3416373),(1268,139104731668649),(1269,25692699239112873404039188),(1270,25692699239113973116993556),(1271,2924885),(1272,3579060205249884110852),(1273,30528992889958886600376340),(1274,9076766473647195152519),(1275,3514709),(1276,1108003719122149526),(1277,1153060605445120093),(1278,3383655),(1279,2941285),(1280,1108003718115410070),(1281,1607841698397339686),(1282,123709689569481),(1283,15384967400829514850324),(1284,131407076188334),(1285,77380144857964063808397509),(1286,981901830849675412),(1287,1860047126156558406),(1288,1153060609405452476),(1289,968374537145335958),(1290,100615582834820),(1291,19647332235249081842450464),(1292,3121509),(1293,1391681012522254396),(1294,37783433282875301464145940),(1295,4612100385331260874784),(1296,2398346975800010735636),(1297,9076816019291618558130),(1298,117108257235078),(1299,208915598639164),(1300,435603969843311442845647254387574379651132),(1301,37782326356633689086378022),(1302,1396151622304153638),(1303,2398324455052759318560),(1304,30528992921485734199197732),(1305,2398346975799809458208),(1306,3121473),(1307,4612100385331395133472),(1308,2531625),(1309,116558836539476),(1310,48664761806122536823029828),(1311,8560320698775009566884),(1312,37783433282875301464260644),(1313,1387154318989631508),(1314,83023128215684),(1315,1914089222039158820),(1316,1896106156053831718),(1317,3137879),(1318,3449161),(1319,29319845686892427106353184),(1320,1585320401323024416),(1321,1400688211173105726),(1322,900803498021822473),(1323,250091091902885959773685170182),(1324,76171182117838041390874820),(1325,76171182140357687318487176),(1326,37783433305410893599178784),(1327,3449129),(1328,1661854653530554376),(1329,623994323909329235074650570885),(1330,1387141674270367780),(1331,30226466255621554296102916),(1332,100617461989524),(1333,2793801),(1334,108210298332287599078989862),(1335,1396149973036736550),(1336,13134545706772720951337),(1337,2695479),(1338,1603340847750471748),(1339,9076622342513382047892),(1340,3514711),(1341,9445872500153832251552),(1342,10920927384338698674214),(1343,100617327853740),(1344,1711436585461653596),(1345,1396151622304178214),(1346,13134568224770857803817),(1347,8412616123095850721344),(1348,8855464076159572877366),(1349,19647332235247982129479712),(1350,19647332235247982129446932),(1351,12987016787981905764384),(1352,633901471333153050184327495884),(1353,70126110207823587592184006),(1354,37783433354935644885319712),(1355,37783433354935644281241632),(1356,26297162157928486757777430),(1357,14020088513050473668653),(1358,3121433),(1359,3514697),(1360,2695465),(1361,7748821399743472795646815998820412),(1362,12101424440460527869977),(1363,255035295425001063863829135368),(1364,17181769959),(1365,12544240884268099321929),(1366,3121493),(1367,4706086072895540145821421006397460),(1368,218254266122244),(1369,31132238179530654026563592),(1371,51509329277412593564895366843241381892),(1372,8855464086055177527368),(1373,71335183677961894706446504),(1374,12101392913613734617113),(1375,8412616116498780954676),(1376,4612100396326712680473),(1377,8412616117598292582454),(1378,14020088513049064480837),(1379,1080969466973855761),(1380,1900775),(1381,15503777959),(1382,1531305793096949828),(1383,103366375415972),(1384,99136086609449551411879961),(1385,1026930671908069381),(1386,126454441230433),(1387,1711498158918287452),(1388,1031427681043259565),(1389,1067469673342738564),(1390,29319845686892426971840520),(1391,37783433354950489835978772),(1392,15200680126069894455316),(1393,940942028867029695485570678852),(1394,106115557138606),(1395,125352715100269),(1396,51509674085803495879067913687473897476),(1397,15385147560759206117436),(1398,34156213124709237045723168),(1399,279804977834523939713378205728),(1400,12101519022650443767878),(1401,2531609),(1402,12618036865012607426579),(1403,32644723813294625893433412),(1404,89464680070542517336350758),(1405,102770058244436240212721684),(1406,2924841),(1407,103366375415941),(1408,99517749108884),(1409,11363577184513824161817),(1410,3579051186508106293273),(1411,139104396050615),(1412,139104731594945),(1413,105559626096665),(1414,89464237222577360865640473),(1415,98961750958101),(1416,1481701871268823048),(1417,1481731012152557588),(1418,900799097895395409),(1419,100066162122806),(1420,279803768023161506162335227924),(1421,29319845686869884097691656),(1423,421966751508426952579226069704959160631302),(1424,18740379517029239962648584),(1425,2793753),(1426,1265558230038773780),(1427,12544222866021097775172),(1428,2810165),(1429,2433305),(1430,1265559329550417942),(1431,26297272838392927807021076),(1432,15975263202941212065817),(1433,27808430166941764950343700),(1434,1753185),(1435,10330424401798990340103),(1436,1445673074249875476),(1437,19647332181193240051105812),(1438,8855256872091256037399),(1439,1265540635704983572),(1440,16020111946448387969286152),(1441,1396146124611698710),(1442,117112081981461),(1443,139103053717710),(1444,8560320698775009263749),(1445,1540278906014556182),(1446,887312492832915590),(1447,1445673074249875464),(1448,10330505466592283009046),(1449,10330415389651463372805),(1450,10920927384338228887560),(1451,1711436584052031539),(1452,436890946504802308),(1453,117661972045908),(1454,71335183677961894102401192),(1455,14020088513050473963580),(1456,93998151894097376741498918),(1457,116556621946973),(1458,14020088513050473963612),(1459,135254360367254),(1460,14020088513050473570349),(1461,11806208974137992675345),(1462,15790975944126590918748),(1463,9298023809293577765012),(1464,138551351550127),(1465,1400652473018236948),(1466,8560320698774472663204),(1467,120960573808661),(1468,1013430876330582176),(1469,309517654545131344502293340220),(1470,19647258394216945212899348),(1471,118211795779732),(1472,9076843046387410083975),(1473,824256600089026713),(1474,881507003707162507061395488790),(1475,1391671665264181284),(1476,26297162157928486757777439),(1477,22064667280066536146149396),(1478,10920801280799883444249),(1479,1612349146651058246),(1480,15237506057473788264470),(1481,9445602264933125587089),(1482,1153060608197230773),(1483,6715425574331791884309),(1484,26297272829385728552280084),(1485,30829748465705265861550086),(1486,135256105353441),(1487,16175128801),(1488,105565935476894),(1489,127008962560166),(1490,255045269985471697525504524313),(1491,1535771458297954312),(1492,15101255873),(1493,1607853794636169276),(1494,309521886228262385869476298788),(1495,1135012672032972972),(1496,623979815286653655155748282501),(1497,135254628819142),(1498,51509674068472335329081600336944316420),(1499,255035295425001063863829135382),(1500,107606942186582415551791124),(1501,118209782145156),(1502,15385147566807594008612),(1503,14021128846212858519629),(1504,2810153),(1505,900799093062967305),(1506,77380587534764394274947232),(1507,841868142865338988141386137620),(1508,4612194981816908087334),(1509,16510656713),(1510,33249260460539738727956502),(1511,307039658661913323962951647301),(1512,1107994922022486151),(1513,103366240018453),(1514,1107986125795016852),(1515,32644723813290777401393160),(1516,4095641104608263618604),(1517,13209409044479287418887),(1518,34156213174254881468891184),(1519,1544774809060671496),(1520,16510673097),(1521,4169450589554852831249),(1522,34156213174254881468710950),(1523,1391679912071176228),(1524,69521167678153010617573526),(1525,309519165776170312837313724457),(1526,4612194981816907989030),(1527,91819959591047),(1528,31133234447846165530722324),(1529,815249399827603589),(1530,1607847196761096240),(1531,1612350795918647366),(1532,1657386792527913008),(1533,115465624150921100168577086),(1534,309517654471344368206515503124),(1535,309521885785468468857410125844),(1536,1607802660835196936),(1537,1535786853340037188),(1538,5192923313020897940780125247914052),(1539,140752589160529),(1540,9445818439364976574623),(1541,107598382897330015296585737),(1542,70428452356703584127434902),(1543,87971199107205),(1544,1892581),(1545,17181843687),(1546,9445602264932722991264),(1547,869299743322611871),(1548,1153027620096696465),(1550,9445872513900143747260),(1551,1080990368634101844),(1552,1035945576267300947),(1553,8855401035659521876039),(1554,12581143384562709635110),(1555,959382182505652377),(1556,37783433377477284535599152),(1557,124807187701924),(1559,124806717800596),(1560,968391031027835033),(1561,4612194984565083340848),(1562,12101424440460393652241),(1563,1153027618216861757),(1564,959382182505652371),(1565,255041945254959779763485720598),(1566,8855256897381701705751),(1567,13208364209365737611302),(1568,1031423832416747653),(1569,1107986125795221654),(1570,93997672215712058747043860),(1571,34155954762193717279465480),(1572,1612349146651205670),(1573,9076662876011016405140),(1574,25692699261640218597556232),(1575,9482639885309171630216),(1576,9445602261084432236694),(1577,106389641527147772022104089),(1578,13208332683068834390054),(1579,8855301943827497287845),(1580,8855121781692070961176),(1581,34155954825250710810312726),(1582,15101075639),(1583,8855391997672062066729),(1584,9297667976539134197798),(1585,9445746381770133438623),(1586,116558434312327),(1587,104465887043719),(1588,1139534415078768788),(1589,869295344537821334),(1590,103366241173637),(1591,8855301925678172479529),(1592,37783101282028116576272420),(1593,1612345298024800335),(1594,824246703410585748),(1595,8486322015906839584791),(1596,9298185943824139460677),(1597,17181769943),(1598,17181769911),(1599,1900759),(1600,16175079625),(1601,1892553),(1602,1477290084553793604),(1603,309519165702428369790305640480),(1604,3136320334185749331972),(1605,12101573072442572177416),(1606,881501563282706316697627066372),(1607,27808430103891370167156756),(1608,27808430103891370167140360),(1609,12544240884268098854917),(1610,1080994217999442085),(1611,77380587620358628872519861),(1612,869298093987987519),(1613,13208377720165559099433),(1614,250081419057316350360830394372),(1615,1837530776884428881),(1616,13577312605488041033805),(1617,1396146124611641369),(1618,13208364209366676987945),(1619,1878047779361161236),(1620,14020088513050138124341),(1621,14508622639543973983731720),(1622,1945617166800248880),(1623,1013431426489106636),(1624,11806425149670160670752),(1625,11806353092076256960529),(1626,123709890928846),(1627,37480722248671019093557292),(1628,841827035144207538489986695172),(1629,123622995615113317506555912),(1630,16174883009),(1631,255046176864326375480163336233),(1632,100616454529047),(1633,1153045213558153376),(1634,4612194984565821636688),(1635,9076766464300138512543),(1636,1396163717401862163),(1637,1396149973036507155),(1638,968380035039142047),(1639,15089819475306847854613),(1640,1153027620231151649),(1641,10330559504839942021139),(1642,7121298999747663880337),(1643,968361341193601156),(1644,118208171532420),(1645,12885418039),(1646,1724945734069534770),(1647,1108003719927488671),(1648,13208332681418425950249),(1649,16980558049),(1650,1139527817807634633),(1651,990909030104211589),(1652,16980385975),(1653,1396183508611162150),(1654,118210855485512),(1655,99135643833552435346219033),(1656,11437229051169969717255),(1657,1616828004045307942),(1658,1914091971422060592),(1659,34155954825245761330094088),(1660,119996218156261733401092121),(1661,1108003719927292057),(1662,119997324825803115358003204),(1663,7932964725840985636894),(1664,3137817),(1665,13134644792563942072388),(1666,12987070831176964505632),(1667,1711436585461653564),(1668,126035128889805808591347748),(1669,9076622340863711936647),(1670,1711436584052031547),(1671,194072191795292),(1672,127008023158991),(1673,210014908588079),(1674,309519165702432888233877053493),(1675,7221171720672784290419942993207364),(1676,33853465129440271045066768),(1677,1603411766250586180),(1678,102762089250996396344156183),(1679,37480832969671706287898668),(1681,1108003719927488665),(1682,1720545485649223727),(1683,13134568224769045602309),(1684,13429734148748914294845),(1685,981902929958609095),(1686,178671847522308),(1687,15385048483766427336781),(1688,815239503753126021),(1689,130881457447797740938911782),(1690,16980558017),(1691,824242854582952073),(1692,11437229051170506792998),(1693,114859759342597481028755488),(1694,1711436584052072507),(1695,11363649242107862130708),(1696,10330559509787811454981),(1697,841829755485587614731245502468),(1698,68623484613248909801704885667422683140),(1699,106115557138556),(1700,68915892976479219582009398),(1701,1396170314471628822),(1702,16980558065),(1703,1603340847884836932),(1704,881490688558824548731148017732),(1705,14020088513049668231213),(1706,1441220604597854240),(1707,1022576255403432186992226877477),(1708,114861087508179586625601596),(1709,7932924198398115102855),(1710,10330505466592283009044),(1711,4612100385331193577503),(1712,1333088032240345093),(1713,10920927381589449711621),(1714,1391629878721429524),(1715,968378385771700374),(1716,1265537886321934344),(1717,14508622630536774728974344),(1718,74356870862035935812698271),(1719,1013398437112299536),(1720,14429634631),(1721,14428987415),(1722,11806208967541325561887),(1723,210014103388219),(1724,14429773959),(1725,14021056788617746849869),(1726,33853944789827131569438764),(1727,33853944789827131770781740),(1728,1819489987478298665),(1729,14429634707),(1730,19647332181198188725927944),(1731,208919893876828),(1732,26575904844),(1733,12544348975607361216585),(1734,19647332235236435579551764),(1735,1950076232515371016),(1736,1265555480655724552),(1737,132505782591689),(1738,720663361822457991),(1739,13208377720165357969481),(1740,10920936392636995239944),(1741,5903674260050381160580),(1742,4612235513113841639501),(1743,8412674679794329354372),(1744,1026937826452086931),(1745,138553499295951),(1746,6678442014745943916676),(1747,1049447026616762533),(1748,138549069316193),(1749,8412562074958963245224),(1750,125354929586273),(1751,37782916823603376103587876),(1752,87971199090823),(1753,2941239),(1754,1616826354777866278),(1755,27179884620),(1756,3579010654109580845060),(1757,9482513769128321556613),(1759,27204041057644087159070738),(1760,8412530547011919970436),(1761,4612194980716792643632),(1762,130857454854370),(1763,1062977070912282788),(1764,140753999110373),(1765,129757876101316),(1766,9482761489100945563840),(1767,824246153117843588),(1768,100615985488004),(1769,1108003720128938134),(1770,139104731668709),(1771,74357424264358147099312296),(1772,15973802213),(1773,17181761765),(1774,16980304065),(1775,1842020078028251140),(1776,309521885785499995704404811836),(1777,9445782421562604191897),(1778,31133566480230643780583444),(1779,1031445275242807497),(1781,1855527031841275912),(1782,77380144848956865694474416),(1783,197370525368382),(1784,32644723813297375276466196),(1785,34155954825252360077754390),(1786,968391031162069127),(1787,9076622340864114483239),(1788,12544240884268099248148),(1789,1603340847884836900),(1790,402913099869169875388582631721283182804996),(1791,12617964804669589348377),(1792,1126026915805282482),(1793,1387141674270367764),(1794,1396151622304178198),(1795,4612194980714980483113),(1796,120960574963845),(1797,1400676115538296870),(1798,10330613566177009647636),(1799,1153045214430224537),(1800,25692699239116721896177684),(1801,1153054010859290825),(1802,1715940185089040446),(1803,1835095),(1804,119859452272786),(1805,1040449725517054102),(1806,70126147096801536703266948),(1807,869282149525799060),(1808,1031441426750709908),(1809,1855529781224308756),(1810,2924853),(1811,1013416029299327124),(1812,14430126230),(1813,36875853429412795251048468),(1814,17181761737),(1815,12654849277920501211156),(1816,117112082899092),(1817,237502900961340),(1818,19647332235249081641074710),(1819,14647097629632178044934),(1820,15571099841),(1821,15385134050509878386741),(1822,1950087779065298964),(1823,135254360342663),(1824,14430150791),(1825,132506722246871),(1826,215426352508498191853126230041),(1827,14429528199),(1828,16846086279),(1829,1441187618913247257),(1830,1031445275242733716),(1831,1031441426146336915),(1832,11437373174605322559513),(1833,13577312605486161862673),(1834,1135039063399170237),(1835,135254628819079),(1836,16510673065),(1837,2695489),(1838,13577312605486631624745),(1839,1040449724912705683),(1841,1535741218305245192),(1842,1044931881915940903),(1843,8560320691627848442054),(1844,1035946126091075784),(1845,7220817623877866079342033702862884),(1846,990910129817165977),(1847,135254628819094),(1848,1062977070777917636),(1849,905311496300576903),(1850,7932955736241568268438),(1851,126035018141776923609833493),(1852,11437373172956055117849),(1853,959366238378950809),(1854,1900727),(1855,118211795673241),(1856,139104731668711),(1857,15369576631),(1859,905316444572688534),(1860,84122706968609),(1861,14647174191377277050886),(1862,1013402835562471559),(1863,96718677692073663508422681),(1864,127008022642820),(1865,132506520838327),(1866,1396163716931960863),(1867,131957436039345),(1868,16175136993),(1869,125359158239381),(1870,7261914757906635710466344683380773),(1871,224307687694414),(1872,3320765255824324354092),(1873,886453927976544622506294968326),(1874,711647912471830561),(1875,1842018980395655174),(1876,63144577091463313614227046648068063238),(1877,16175079593),(1878,118210789040281),(1879,421966752096624259329823143097241952206852),(1880,59489889650504402048450135514624966660),(1881,107599010140683813456879657),(1882,13134536697925339783204),(1883,10330361346455935025169),(1884,116010624778388),(1885,886453927976544622506294968343),(1886,77378373745318368485040281),(1887,1031442526463664276),(1888,549495783079452719),(1889,1400686561704026167),(1891,1044952223686361241),(1892,1387176309222187044),(1893,609136323133382041684688552070),(1894,8560320698774741164228),(1895,1974503),(1897,1044945619904946245),(1898,2941237),(1899,13577362146732874113072),(1900,1391662868097286164),(1901,4612122914324513988628),(1902,761196308224704645),(1903,1153054010858741905),(1904,1139534415213011092),(1905,14430150806),(1906,1837521980522930254),(1907,8458606640825314068308624958464037),(1908,255041945254959775914255392788),(1910,30528992813381748808515604),(1911,2089338279361330583920918607093812),(1912,255043456596755788029891911700),(1913,1396149423549374502),(1914,30830486416546749686530052),(1915,761192459464155268),(1916,13208364209366475923529),(1917,13208364209366677250121),(1918,10330568524683177787400),(1919,10846928735012546469897),(1920,255042852133805447216663412740),(1921,12618036865013211799574),(1922,13134590742770001485897),(1923,255046176679795867854066466838),(1924,1396163716931960851),(1925,15385147574503235821645),(1926,732948758531360015135107252228),(1927,968373436425642131),(1928,9445602264933461205152),(1929,391854952915779628),(1930,1715907196317302832),(1931,139104396050647),(1932,15369429161),(1933,16980517079),(1934,128104446869604),(1935,15570092086),(1936,59152836562759460663617828604738912300),(1937,1157541660789178452),(1938,139104395649193),(1939,30829305680793252013326340),(1940,13490380969),(1941,59485042142216731330278984096908746756),(1942,13208332681418627137543),(1943,1049456372263813191),(1944,210469454010749894714980565017),(1945,8412679160296561352741),(1946,905320293467455641),(1947,11806353092076257017881),(1948,21762140573662811898560516),(1949,6247229764068414440926157362839558),(1950,17531416839961858464342022),(1951,13577312605487772540976),(1952,122113313990051685577596960),(1953,12101501009351378804804),(1954,124833028351988749761298454),(1955,130881457479341079802462230),(1956,14429905043),(1957,11363649243207575085076),(1958,309517956776577237110430744620),(1959,1153060608667254963),(1960,116551789518869),(1962,3542193746401240399948),(1963,247617931981227831982626873365),(1964,126454441230423),(1965,855784546058444950),(1966,1031423832416788613),(1967,27203967239142594794635270),(1968,4990062091780815668180820811907206),(1969,959370086870941849),(1970,9076870068535266394247),(1971,30830929165428868883472390),(1972,87971199082632),(1973,1400645875143065608),(1974,11437445230550093045801),(1975,13577312601639481843760),(1976,1720443784716410942),(1977,1860055373164896318),(1978,4612194981816908103728),(1979,945823066051900363057360371743),(1980,10330316306611169271816),(1981,10330559516384411435016),(1982,1950072384023330824),(1983,15369691337),(1984,13208837113166678515750),(1985,309519165997544756920166334510),(1986,17181745353),(1987,13208364209365737611315),(1988,1612398075589746789),(1989,11363649245956354154516),(1990,10957829906074121445417),(1991,31133566511758590756855849),(1992,3800484172986658979881),(1993,959354691828908165),(1994,10920688686960707051537),(1995,13577366650333441073200),(1996,968374535937269896),(1997,93694149344588813329276937),(1998,1139534415213011077),(1999,1441187618107940889),(2000,824253300950163609),(2001,125359358771287),(2002,1603336999258267693),(2003,1842007985816510510),(2004,28320028678259935607549568080527988089690947485714),(2005,31131795439656287464644612),(2006,4612122914324849532953),(2007,37782252628212986168188974),(2008,107598198429891477224464425),(2009,1711436585126027349),(2010,1441240395807178800),(2011,135802303979684),(2012,10920801280799883427865),(2013,1035941177416278183),(2014,279808000370424894123485380652),(2015,96716463884617087231197205),(2016,33249260523574189116170278),(2017,37783101291044110716018729),(2018,4612194981814492127285),(2019,99139259521501017833545753),(2020,1607890078721253479),(2021,13208377720165559361609),(2022,1607853794032148542),(2023,37783101313563211451580452),(2024,15384967400829514850329),(2025,824250001945468991),(2026,10921215625709966663705),(2027,34156176249234388490338350),(2028,15237519568273609777193),(2029,2535603291982257610035363467460649),(2030,126458870415447),(2031,309521886043794948981476966473),(2032,4612194981816908169281),(2033,11806767449630455611433),(2034,11363649245956354228265),(2035,309521886228262374873621823536),(2036,1035941177416278159),(2037,12544240880419607224340),(2038,17531453733450004876681220),(2039,10330424396850718212115),(2040,1612380483202375781),(2041,88520954478622),(2042,1396149973305188390),(2043,126034243319974085320417305),(2044,13134536697925339521029),(2045,224306412576844),(2046,210014103412795),(2047,1107989974220161063),(2048,202317723459632),(2049,12101424440460393652249),(2050,143617668984422448746939432964),(2051,208915598770267),(2052,1711436585125765173),(2053,7707625167041774001019491640000556),(2054,309519165997544756920166375479),(2055,11806479219254303899693),(2056,1657386792661942317),(2057,4575224926977527496773),(2058,12986944723789992796192),(2059,940945655644529074519124312141),(2060,222105711403052),(2061,887297097791078533),(2062,1612380483202375750),(2063,63169768658624990138630152),(2064,1612356293946564646),(2065,10330568516986596392967),(2066,1012738319093439253095324467204),(2067,224306211176524),(2068,14020088513049668362285),(2069,732949363068065805943653335046),(2070,10330361342607443001351),(2071,103374078441400680801665031),(2072,1711436585125773371),(2073,1720442135247331383),(2074,1878225353374883925),(2075,11363649248705133256724),(2076,1711436585125814331),(2077,841836706956646873289265365012),(2078,435612606965040863805064487948814198652934),(2079,9076667379610442629270),(2080,1657386792527716423),(2081,11363487112520941248532),(2082,6287690594801260494776427457069060),(2083,462804790268961367013504177828545509244932),(2084,1783494178157273166),(2085,124826092322162294972129317),(2086,12101455965657785245703),(2087,13208364209364596613161),(2088,7464768570851398579205981627514928),(2089,124833028297936759951908883),(2090,8296273140181610834894861233340422),(2091,16949482578549265417196542980394205190),(2092,15237573608719084118071),(2093,720663361822556292),(2094,558499136593838156),(2095,869283245211238424),(2096,106113677860960),(2097,13577312604387119996969),(2098,14905261980171605827628),(2099,77379554472066318922408089),(2100,9445746381771073093791),(2101,1914091971422289968),(2102,106113677860894),(2103,1819489987679658030),(2104,8264952076524132671509),(2105,114859316620739711664037924),(2106,79169199546393),(2107,12617964804669790404615),(2108,8301796025628896067614),(2109,1603338098971279396),(2110,1153045213155164305),(2111,8855247886883912065045),(2112,83568588398613),(2113,8412526029114077519893),(2114,12617964804669790674951),(2115,88521357598736),(2116,88520953937936),(2117,13134644792563807584292),(2118,7121262956101197283358),(2119,1031427681043259561),(2120,11363649248705133297709),(2121,123705863905296),(2122,13577312601638340788271),(2123,39881505392317426991495610716043788308),(2124,77380587521253595929714847),(2125,1842018978516606982),(2126,56831393532343114407287293854401871892),(2127,123625209224417008475643910),(2128,1720442135448633391),(2129,77380587633869427754934492),(2130,12101392913613734469639),(2131,8301940149613803806870),(2133,2535531483601038758157806876155925),(2134,5645379301272461754389),(2135,11363685274753373192237),(2136,1000371018179327175831755169845),(2137,115464222238879153125818415),(2138,1657386792527462447),(2139,841837008782237374678699515910),(2140,7464206541237453801638947182395396),(2141,162184005533772),(2142,10773348932546904498180),(2143,8596943937406124630164),(2144,1013397337601654932),(2145,1013410532143866004),(2146,31133566489237843035340822),(2147,609139043437913678974176051366),(2148,1873537581858717704),(2149,13245226163519336554518),(2150,881489478710442563079510859812),(2151,99136086672519737605931076),(2152,16980557920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696165,get4 s2696165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5c46b87e91235 0x13c05a86d510f6 0x2fc7db83110caa 0x1b5600b864505b2) (w 0x14ac433871d1219 0x131c3ce892f05de 0x143432a84a10736 0xb6405f88830daa)) (q (w 0x13c05a80170c8a 0x426c07c9076802f 0x14dc4fb841b098e 0x13fc3ea87dd125e) (w 0x235436e85750a0e 0x128446b885d1512 0x33c43546d58736 0x421484f841a819f))) (q (q (w 0x13fc497853713ee 0x1b743ea87dd0a0e 0x3ec3d489192116 0x1c761cd84a1019e) (w 0x1ffc3ebcd132169 0x249c2838f1312b6 0x1b7418a831d0faa 0x217c2e38c712116)) (q (w 0x25f6336839b10da 0x412449790851561 0x15cc51885370faa 0xe6c25086530c72) (w 0x26d64be80c90186 0x421455ad09b0835 0x141c27f892f0a6e 0x26d484586dd0faa)))) (q (q (q (w 0x1b764be839b0942 0x18e43ed908b0ca5 0x1b7426389f30f46 0x1c742d68aa90d7e) (w 0x194e1cd804f0942 0x1ffc176820503a9 0x15d43ef89270e52 0x1c6c20d85c908d6)) (q (w 0x426c36883c30a66 0xe6c25090851bfe 0x32406180fb0f52 0xba431c90cc83ab) (w 0x1ecc3d58729124e 0x1e9c31c88128dbb 0x1b740ea84c713e6 0x16b455489110686))) (q (q (w 0x247407d87a91236 0xe6c36a865310de 0x13c05a81ef0942 0x75629f80170326) (w 0x202c2c682e10d5d 0x37ec3ea89fd12b6 0x3bd2329c55f0be2 0xbb46ff86d5807e)) (q (w 0x1f7c3ea8729125e 0x1d2c17446dd81f6 0x130431c8bbd0e3b 0x32436e908b0ae2) (w 0x1b7607d84a10186 0x4f409f806d1bfd 0x1b607d870114f2 0x1b43a887dd1709))))) (q (q (q (q (w 0x412437387a50746 0xd0c29b86dd15be 0x16b455486bf11b2 0x1284336865311e2) (w 0x28c2036c0fb03de 0x2ac420d90490742 0x1b7606180c92136 0x23d44798ab900d9)) (q (w 0x2d40ea88c910c2 0x1b600b8193009e 0x7567818a4b128d 0x220a373cf7d0f65) (w 0x3512036c13900da 0x3243ea850709fe 0x37942b98a310156 0x2174469855f0f52))) (q (q (w 0x221209cc39b0942 0x4e406780fb0f52 0x1ea2067c6550326 0x235c437891b01f6) (w 0x33e32a8193019e 0x5c02780b510f6 0xefa036c88300da 0x1b400b80b5019e)) (q (w 0x3e8c036850d009e 0x1ac4334401780da 0x1264442406d8b7e 0x215209cc6b3019f) (w 0x3d3c16c43bf809e 0x131c2b780bf0b8a 0x64c27c8989124e 0x37fc3d4821d0f56)))) (q (q (q (w 0x157c1e383bf01f6 0xe6c25086b30272 0xefe32a8e588273 0x219c43684731ddd) (w 0x3b9448747a58736 0x3bec84d844b0c1a 0x1f9c263856f07ee 0x7444c489270f0a)) (q (w 0x87486287ab0f5e 0xf1c3d280fb1bfe 0x1b41df8fdd0abe 0x12841cd88770272) (w 0x21ec00b804f016a 0xbc56d40179106 0x4fa017c5810afe 0xbc16c413980a6))) (q (q (w 0x199c225c6410c8a 0x12ec00b85b9035e 0x9a40c98e64802f 0xd0c22086530b1a) (w 0x17c42af85c706d6 0x21ac436885f0cda 0x1e9642e886910de 0x74c0c987d51bf5)) (q (w 0x2fc06180c905b2 0x2a400641d38942 0x1044558807500fe 0x37c482483930746) (w 0xf3c1e681d315be 0x157c33685f10782 0x234446a8a89066a 0x1e9444281ef11ae)))))) (q (q (q (q (q (w 0x1acc250804f0b82 0x274c32289810d7e 0x2d400b8c831902 0xf3c0e887b08153) (w 0x14dc29986dd03a7 0x128448e88e50686 0x194a19ac55f01f6 0x35da329c66d0b8e)) (q (w 0x1b7633a82af19ba 0x1ca44ad89c505d1 0x14cc73587df0faa 0x12841a186dd0a6e) (w 0x194c444481381f6 0x2fc16c8193066a 0x9f478943358942 0x2f247ba8bff039e))) (q (q (w 0x22241a184a10cda 0xd0c36e8fb70622 0x194e250855f0be2 0x73c1768db31891) (w 0xd0c32981931026 0x21e42f8855f01f6 0x19146408335110e 0x260435986bf13a6)) (q (w 0xfcc0649024866b 0x262481a87ad1996 0x20bc41887290e06 0x245c2d08343106e) (w 0x2a407d833511c2 0x1afc35987a5110a 0x12846418c811302 0x5c2e0804f016a)))) (q (q (q (w 0xeb472a404f9c2e 0x3edc2c080a98afe 0x17044e98c810c82 0x73c2c640b5835e) (w 0x17347c143358bea 0x194e29588668b43 0x13c00b80b51c2d 0x1e963598980809f)) (q (w 0x21d400b804f1c2e 0x13e60184c2802f 0x13c4fb863116d9 0xde2409c5c70986) (w 0x3544261497d92ce 0x131c0098e62936b 0x28c612986ae938b 0x1284555896d2109))) (q (q (w 0x18c4413868692db 0xe84261804f13ee 0x27840a04a4b8ba2 0x42141e48bde9573) (w 0x106c1e1893095b7 0x2c762508adb2136 0x29625b6cd910281 0xe543954b858776)) (q (w 0x233c75588d497bf 0xcaa60dc9cd1807 0x198a616c0e91886 0x33762dc81af0896) (w 0x157c2a785c5009d 0x1e143ce89fd0736 0x34862508aab0f46 0xba26a2c39b009d))))) (q (q (q (q (w 0x1ebc39487e71f0e 0x108a6a8cf030f66 0x36f62888d918a32 0x1a841c685e506ad) (w 0x1eac4c48ee68bcb 0xe6c2508f030f52 0xb142b947a98abe 0x2624493878b098e)) (q (w 0x29e484290b6858b 0x1d2c3a885371312 0x37a6154834305d2 0x3a9c72cc1a113d9) (w 0x141c824841b1562 0x3f4080853709fe 0x14dc8128e9e9cc3 0x1e740d08d57055a))) (q (q (w 0x131c4f98df10f56 0x157c33684a1058a 0x15b46544d578196 0x1eac370893d059e) (w 0x3d9a731c31b0f66 0x4fc27085370072 0x399625086fb0f56 0x39826f4c4a11bd1)) (q (w 0x42ca730c39b0942 0x6843e98e85868e 0x1e9c37082cf206e 0x131c5038761105e) (w 0xf2406290469d8b 0x1384263856f2082 0x24bc4cb87d91006 0x68440e8823104a)))) (q (q (q (w 0xe6c5d68b5f0f52 0x12842e38b7b0a0e 0x41041e483d29da3 0x27dc3ff8f0309c2) (w 0x1f543ee8927125e 0x37c42b780c5019a 0x2dec2838ed10c62 0xf4e2e384a10736)) (q (w 0xfc06280cd2171 0xbac16584e10abe 0x1b84497880b1006 0x20a440e88250e52) (w 0xaa42e384a116be 0x3a41e990789da3 0x14fc00b8ff30296 0x3b9e00b831b0a72))) (q (q (w 0x3c4c775c2732169 0x40dc777c2cb0556 0x3b9c05f8ef597fe 0x20a441286e11006) (w 0x128444385c716be 0x3b9e33680170636 0x3e47a7c057027d 0xe6c7fb8ec50df6)) (q (w 0x355c7324f538942 0x12843368bff140e 0x1c0409c4d5789fe 0xb3c1e087450822) (w 0xe4c731856d09c2 0x3d4c56084a11aae 0x2cf209cc31b0cda 0x23cc2e081391e52))))))) (q (q (q (q (q (q (w 0x5c18d866d1ea6 0x40947fd41398d76 0x3fea59ec4a11cca 0xb2c1568b3d1bbe) (w 0x24f40d086e1125e 0x1a243a38829103a 0x2ffc27f8f530272 0x41fc436866d1582)) (q (w 0xc6c35d82bf0942 0xf248524139802e 0xf4c6f08e610206 0x208c52684a10736) (w 0xc6c5af85390196 0x3b4473e885c97ff 0x355e06588610b82 0x16bc01e8bf710d5))) (q (q (w 0x3a4065885d0206 0x3f140808f26807b 0xf415485af945a 0x3bac5ff88611aae) (w 0x32c06280cd0a72 0x20a439485c703de 0x2094401881d13fa 0x3bd400b831b16be)) (q (w 0x20a441286e11006 0x171c18d84a116be 0x355e336803d802e 0x4e635d8ee70272) (w 0xd0c496897f1cf1 0x398e436897f91aa 0x2ffc15485af1da1 0x7bc06280cd172e)))) (q (q (q (w 0x3bac4148729057e 0x19b45af88251006 0x3bd42e380170636 0x20a441286e11006) (w 0xc6c250866d16be 0xfb22d7c5c7002e 0x2ffe208841508aa 0x1e7209cc1391111)) (q (w 0x3bd626389f32096 0x14dc49e85a11951 0x7543d58347067a 0x32a20eac66d1e06) (w 0x4e44414f678c1e 0x1e3c78187548273 0x14dc299878b14f2 0x37a43a58751072a))) (q (q (w 0x19b415484a105d2 0x1b8481e4de98686 0x13fc7af4f7d8ed2 0x1e9c41490b7144e) (w 0x40407e85371efa 0xc6c25083431bd2 0x2f6c7534de98552 0x29e439d82cb0ac2)) (q (w 0x40d43c58f0b0fce 0x1d4429b853313ce 0xd0c174874b0e9e 0xaa418d84a10cda) (w 0x1c044fb83f29f07 0xfce39e8745125e 0x3e0c43b4f87925a 0x3a42b380171e32))))) (q (q (q (q (w 0x131c5568ca89ff7 0x16042bf83930b8a 0x281c37d813e955b 0x38ba81ac01b0026) (w 0x106c81a902514ce 0x2ab42b188d30a6e 0xb2c16782ad0326 0x2b041f9850709fe)) (q (w 0x3d6a717c85d172e 0x13bc5f84f5b86be 0x52c46480bf03aa 0x235478f8183214e) (w 0x128429c8f83111e 0x37a443b5035802e 0x3f14478504783de 0x21da825c8c911e6))) (q (q (w 0x30f463b90779f8a 0x40d4823904b214e 0x16e42b380171822 0x64c2b18aac98ef) (w 0xfcc0ea82cf11a6 0x19b418d85670942 0x43220eacac109fe 0x3d7c5588fd100ba)) (q (w 0xc6c1e385372092 0xbc27e8cac109fe 0xb3c3a2853713ee 0x234c2b18aad0326) (w 0x75407780f91fa2 0x21745cb8ac109fe 0xafc0f784a11bd2 0x19b400b831b0ace)))) (q (q (q (w 0x12847c18e2e83ab 0x19b418d8567057e 0x3a9c3ab8790955b 0xd0c7e281011efa) (w 0x12840628b970552 0x1e46336831b057e 0x20a441b87611545 0x3f41658f7d13ce)) (q (w 0xc6c15483430202 0x1e4443b8aa38cda 0x31dc73181d5155a 0xc6c2dc856703de) (w 0x3ec7c341d5802e 0x3fec78c81d4955b 0x4e644486bb0272 0x106a63bc6410b01))) (q (q (w 0x19bc75387811e86 0xe6c6f0896d15d6 0x25b625085031496 0x2bac164856d0d21) (w 0x140c18d89e7127a 0x148c75846918552 0x1b52717c0cd018a 0x128427082eb089a)) (q (w 0x398e29c88988dab 0x1a2236ac2a90da9 0x24f43c582c90ad2 0x39846f0456993ce) (w 0x85404388ed1cc3 0x28b41748269037e 0x15a43b0874b06e6 0x242c154866d0686)))))) (q (q (q (q (q (w 0x3ac618d84a1119e 0x2bc209cc1391c2d 0x37bc6244f438f02 0x3e1e0c98dfa9efb) (w 0x2a625e8cbd10019 0x3f461e48adb006e 0x220481ac6bf10f1 0x2da475086aea08f)) (q (w 0x14cc40e8f0b106a 0x2e443d58a790a6e 0x12842f88f03078e 0xb9435748358cda) (w 0x1e744fe895b0b22 0x14cc07e8f5f098e 0x17c41e388350a6e 0x411a825c66d0942))) (q (q (w 0x26c43d141398272 0x3d7c82590b7215a 0x14dc29980fd0202 0x14e425083c7106a) (w 0xf1c5c88dea9363 0x3b441f94deb8be2 0x39e2768c0cb125a 0x3a8473c50478e52)) (q (w 0x141c27f87290a6e 0x2f1c56f831f0f4e 0x12842b385c707a6 0xf4e1f7866d0196) (w 0x2f1e28384ff1391 0x12842e38adf0a6e 0x412e3368ec10cda 0x131a83cc5b90ccd)))) (q (q (q (w 0x26243c589bd0ad6 0x141c27f8e6513ce 0x12842e3904b15be 0xc7c18b82a90196) (w 0x15ae33680fb1da2 0x1c3c0d2801b1389 0x204a10fc351043e 0x3d7c1fc48138736)) (q (w 0x4e62958138938b 0x3b460bb84790a91 0x3e0c17485690e95 0xaa4336831b0942) (w 0x39846f445698686 0x3986336831b0942 0x1ea410e86810add 0x1eac493855f0736))) (q (q (w 0x27c27c1c4a11e06 0x1f8c71786d50202 0x1a44525874b0f56 0x1b6406680c50942) (w 0x3bba348c31b0a06 0x1d1c3708803033e 0x171c5af8829104a 0x141c33680cb0636)) (q (w 0x12342ad46d59582 0x26f410f82e893e3 0xfcc6228317063e 0x25064a08374843f) (w 0xfca525c0fb0ad1 0x12844968e110736 0x38be07d82a90196 0x157c2a785c51be1))))) (q (q (q (q (w 0x412e2dc8c7c9ddf 0x220c7738d5710d9 0x4e48258eab10f2 0x53c7b489489aaf) (w 0x23447e28f1c9293 0x19a42dc8ee7122a 0x1e42773c139002e 0x21b442e85690b5e)) (q (w 0x2a8a3c8c01703de 0x21743c885690b5e 0x5c0f78ee710da 0x2f5c02990ac8ad3) (w 0x157c07480ff1be2 0x2a1c2e383c71f06 0x16b42dc898b11c6 0x231c4c088d90cd2))) (q (q (w 0x355c2b4885f11ca 0x4e400b81ef0942 0x15a64448eab0a7e 0x32c48a866d1ea5) (w 0x18c46f847918636 0x12842e3839b007a 0x32c09887911106 0x4e48258eab002e)) (q (w 0x1b54477403d8ad2 0x412c755803d11e6 0x5c2b481391302 0x157c24c88e2807b) (w 0x238454385c71be2 0x412c4c0803d11ca 0x32c75581390942 0x25fa01ec0170ad2)))) (q (q (q (w 0x5c18d81310b5e 0x1b560658aac8b5f 0x1b544688ffb03a9 0x75600b831b0b5e) (w 0x239407d83d30ad5 0x3aac2b481d5118e 0x1b521e9c017007a 0xaa407d83d3043e)) (q (w 0x128401e81d5118e 0x15a40658eab03de 0x433c6f8403d802e 0x246c2af83c71df6) (w 0x1e8c4fe87850932 0x31e447a84c70f3a 0x12848258981122e 0x1e9c1b6904683ab))) (q (q (w 0xe6c71784c71732 0x214a10fc0cb0942 0x24ec0b4817520fa 0x142a1e9c0fb0686) (w 0x2ccc5cc87bb085e 0x39e419f836d0e66 0x87c18c8313188a 0x3ec1e988f51c5e)) (q (w 0x239c48e81d511ae 0x3aac2b480cb007a 0x4e400b84a10a7e 0x7562df8668807b) (w 0xdac7e5421f8272 0x1434295890d121e 0x260410f81390932 0x4e48258fa30272)))))))) (q (q (q (q (q (q (q (w 0x3aec34b90ba843f 0x27f43ed85290a46 0x1e8c7c1855f078e 0x126455588e30f3a) (w 0x23844c0850311b2 0x7bc250821f11be 0x412c16f803d002e 0x14ac46f421f8272)) (q (w 0x24347308f8287a7 0x5c0f788ed119e 0xc6c4b686d88a17 0x16fc2a7450d8a06) (w 0x143446a88d30a9f 0x2bac2e287810fc6 0x12841cd881316f6 0x140c00b831b0272))) (q (q (w 0x143434888c88a1b 0x4e44c080170a16 0x5c75888668a17 0x142c29585ad0ace) (w 0x26046f488ec8a17 0x198a286c1ef119e 0x14ac28645698b72 0x142e28580170272)) (q (w 0x142c7d68a4b119d 0xf4c10f803d002e 0x21ea01ec889007a 0x16b471c421f9302) (w 0x142e4428e1707a7 0x53c05f80531899 0x2154286c18f1c4e 0x3a41e3839b0942)))) (q (q (q (w 0x15ae440850b1f06 0x207475e831116bd 0x19b429c880b130e 0x157c47981ef0942) (w 0x19a42df818f0552 0x5c01e81391302 0x26044c188ed10c2 0x5c4e6850b0ad6)) (q (w 0x2462285c03d0272 0x142a2b5c5bf0b5a 0x3bbc067450b8a56 0x1e143ce89fd0b7e) (w 0x12841cd84c70f46 0x31ac44f45af8196 0x3d40df85c71512 0x31546f88dff01d2))) (q (q (w 0x159c2af83c71f06 0x131c3ce89fd125e 0x1a4606584a10736 0x33a3c8c6551d95) (w 0xf409c85af0d22 0x87a285c0170a16 0x2202285c50b0272 0x412c44145af9d56)) (q (w 0x24764c088ee8d23 0x26c22d7c52b0b5d 0x245441ac83501d2 0x16e478e88d110d2) (w 0x20d4486496d802e 0x215471c890f05de 0x1a442d7896d0932 0x5c09c803d0a16))))) (q (q (q (q (w 0x16be2dc866885df 0x4e41778835923a 0xe32177c52b0a16 0x25b619b83530566) (w 0x311471782e90622 0x39e24bfc2a901f6 0x25b6622831112da 0x220c825897f10ed)) (q (w 0x32c285803d0272 0x1b524bfc01705de 0x412c4c180fb12da 0xf409c897f123a) (w 0x5c17780cb0a16 0x4e619b8cd0807b 0xf6444852b0079 0x251a177c3cf1e01))) (q (q (w 0x164431881bf1fa6 0xf1c4fe895b1df2 0xa5c107450b8be2 0x2060408fa10356) (w 0x1e144a1801307f1 0x1e8c18c83130e52 0x27b42638e110f4e 0x14cc7af420f8552)) (q (w 0x40407e820f052f 0xf1c2f885371aa2 0x186a48ec3430942 0x6c263447988f2) (w 0x279c4c482cd0832 0x5ec14283788833 0x3a9c235841a92db 0x10a4354861492ff)))) (q (q (q (w 0x130c18c878b0f72 0x40f47ab87f30836 0x42142708ea720ae 0x24cc4018a790ebe) (w 0x1284174874f0ea2 0xaa401e867f03de 0x279c29985370686 0x1ee600b80c51312)) (q (w 0x261e1fb87830c29 0x1e2c21984290d52 0x3d7c3ab841b0986 0x1ee408084df1d4e) (w 0x14cc29b82a90942 0x1aa600b80c51312 0x130c2198429130d 0x4047538f5f0836))) (q (q (w 0x1aa41e385f11aa2 0xd0c00b84a1018a 0x1aa64c485330a6e 0x1aa42638bdf0989) (w 0xf433f84a11312 0x83a354c5330a6e 0x137c7af83f712fe 0x1eac1748cc9210a)) (q (w 0x14cc354874b0f02 0x5c15484a10a6e 0xc640d246a98686 0x13123abc2cb059a) (w 0x1e2e4c484c7179e 0x1dc23dcc3a114ad 0x131c26284e10036 0x279c4c48a79059a)))))) (q (q (q (q (q (w 0x1284174874b0ea2 0xe8c72c47718552 0x18d477a8ec492ff 0x261e15687b90c72) (w 0x106c39785c91dd5 0x1b8433b86d31562 0x38443d383190626 0x1e2c3ff87b9098e)) (q (w 0x1e2c38e47b9930e 0x128429b85330686 0xf3c54c49878552 0xce483249b183a2) (w 0xca41ab8f1093db 0x295e0c08ebd0662 0x1dc629983430ee1 0xbfc551c2310645))) (q (q (w 0x2bae0428216955b 0xff2599d013194d 0x3b5c214828500d2 0x200c20d86e51556) (w 0x3a9c36289890f0a 0x38147e8874b0e9e 0xf433f81ef0942 0x31415485330a6e)) (q (w 0x5c354839b019a 0x1dc64c3877096f7 0xf44c3c6b31101 0x2f3e07d87709733) (w 0x19a25ccc52b1731 0x1d4453c84e11e5e 0x300c25084db1c0a 0x3fcc0a54bd7939a)))) (q (q (q (w 0x2f5c0748855017e 0x32c2958b990a72 0x1b44794bd7802e 0x234c674890c80db) (w 0x1cae235872a97bf 0x1e743bf83f70986 0x242c040884a98d7 0x11842ac8899119e)) (q (w 0x3f2c63583950702 0x6fc3fe87e71ca6 0x3c0c6f98b910f5e 0x14cc29b867f0942) (w 0x2f5c2f885391fe6 0x2e6424c8bdf078e 0x52a040c03d0a56 0x2fc7f9808101d2))) (q (q (w 0x31aa040c5390a56 0xe6c7e583c713fa 0x412c24c886910d6 0xafc2508081172e) (w 0x32c5cc803d0cfe 0x14cc29b852b002e 0x201c775408197ae 0x3f2c1fb8f27153e)) (q (w 0x27f423585c91506 0x3a9c635841b1266 0x1aa408084df0736 0x7bc250808116f6) (w 0x334062803d0cfe 0x14dc29580170196 0x2e6410f8bd70a66 0x1aa624c8bde8103))))) (q (q (q (q (w 0xfe41fb846d00d1 0x1b4c3c086e50836 0x83c4bf878b0d8a 0x40407e84df1ebe) (w 0x128429b85330ee2 0xf433f801703de 0x306c036820f8102 0x2e6401e81311302)) (q (w 0x27341078c0280db 0x31f443b46e59732 0x1eaa2b5cb990ad6 0x12847818bf11666) (w 0x18e42af87568f17 0x1b44389871b1d46 0x27f43c283f900ba 0x1e9c3ce87a30dc2))) (q (q (w 0x3bc07c8f5f098e 0x15ac3abc3c70f16 0x19fc00b81ef0942 0x14cc29b803d0102) (w 0x5c3728bcf0dca 0x15ae01e80810cfe 0x23ca036c06d10a9 0x21dc792865913a6)) (q (w 0x5c2b5806d179e 0x14ac01e80810cfe 0xe6c2858e2280db 0x412c674890b1132) (w 0x425c468450b8942 0x182c28586690b72 0x103a285c58707de 0x217482588690736)))) (q (q (q (w 0x128435483c70a16 0x1d5c5cc80ce881f 0x14e429b8533081e 0x19fc00b81ef0942) (w 0x1b40408b99007a 0x27344c1440f8a56 0x103e5cc840f0a17 0x19fc00b8bcf041e)) (q (w 0x14ac2078081007a 0x3f43dc8834841f 0x14dc29987710202 0x2e6401e867f0942) (w 0x103c00b806d0102 0x26d201ec52b041e 0x1eac3358989124e 0xe6c2508f030f52))) (q (q (w 0x19ac4da406d8abe 0x2064c48927058a 0x31544b585f51e55 0x157c03680810fc6) (w 0x3341e384a10736 0x2bc4306896a841f 0x37c404087810fc6 0x3aea162c39b0abe)) (q (w 0x3e436887e30e36 0x1b40d0808101de 0x12846f2839b0abe 0x153a207c3c70196) (w 0x153e3c087e30b8a 0x233c2b5c5b91c71 0x1a44306c8d1118e 0x242a107c1ef041e))))))) (q (q (q (q (q (q (w 0x1832348c56919c6 0x83c16286910cb2 0x1aa41e38c1b0942 0xe6c040420f8a16) (w 0x14ac10740818abe 0x37c2107c0171732 0xe6c04087e90a9e 0x2262162c4a10abe)) (q (w 0xe6c07480ff0a1a 0x220c1e384a100da 0x38e4440450d94ae 0x1434306c5b90a9f) (w 0x215443c80171732 0x2e64107852b043e 0x83e5cc8499110a 0x2cf210fcc170719))) (q (q (w 0xe8c499892f20a6 0x87e10f83908a1b 0x224c348c1892132 0x14e433485c111da) (w 0xc4409c8e788d53 0xf1c7178c45165e 0x4c45cc86a9058a 0x4e600b80fb0196)) (q (w 0x13e41888a110ad1 0xb147788e2f11c2 0x4c409c898111b2 0x2e64107852b0196) (w 0x62410f4139802e 0x38bc1888f59043f 0x238c486898111e2 0x5c107852b0272)))) (q (q (q (w 0x142a09ccb990932 0x273446742c59732 0x223c825889a8a17 0x14e434881ef081e) (w 0x14ac09c850b058a 0xb165cc820f002e 0x236463e840f1315 0x26040f782c5118e)) (q (w 0x2e6410780170272 0x1432067cb99019e 0x384439e89e70742 0xaa406584a1125a) (w 0x27f41d241398a66 0x3bb439e83a3041f 0x66c2af8f8d059a 0x66482242c58552))) (q (q (w 0xe946d9806a881f 0x66c7c88f8d03f6 0x2c7a035c1c90552 0x7f40fd834d0456) (w 0x1d2c39080531eda 0x4044b98419029e 0x128407480fd01fe 0x142e16281c90552)) (q (w 0x131c000842f14cd 0x14cc4c48419098a 0xbac54c874b079a 0xb144c6850b1362) (w 0x60e482a90942 0x318a20cc1011361 0xe4444088710662 0x14e439281fd04d2))))) (q (q (q (q (w 0x3a402982eb0e9e 0x2634830814b02a2 0x334062841900d6 0x21cc0e48001017e) (w 0x33c250852b0cd2 0xa3c07340018552 0x1ae198832918c6 0x39e49989fd0d59)) (q (w 0xe441c6825913bd 0xb2c262831109f2 0x2fc7138880851f 0x1cf43ce828f10aa) (w 0x2e24074905f01ce 0x14ac43981c91532 0x33c2508001078e 0x195467140018552))) (q (q (w 0xca645988af051f 0xcc60cd839b13d5 0x2212285cddb1215 0x14364408ce30caa) (w 0x2214348cddb1105 0x1ab632a86648d53 0x6000852b0a19 0x66c286c9990989)) (q (w 0x71c1e48a988dcb 0x180c22e83628e37 0x600088788eaf 0x244a23ac4751869) (w 0x21da3b8c5a90b62 0x14ac86887a98cb2 0x83a000c0010f73 0x15c43ef87d50e46)))) (q (q (q (w 0x83e154855f0336 0x32523f4c93304d9 0x198c35085b70b7a 0xb7416b89b30c96) (w 0x216c430832f13ae 0xe441b3838a906b 0x17a41108223047a 0x10fc33485b70b7a)) (q (w 0xb5c35186a11176 0x8f619788748447 0x18fc32286590446 0x405f88351a6a) (w 0x34d45ca85e08447 0x230a1b3c85b065e 0x13142de879d1fb2 0x22e446088bb0cd2))) (q (q (w 0x19542f088bf1146 0x18fc35184f90cb2 0x3e145ca88ba906b 0x8f469a84a1106a) (w 0x88e00080cf0446 0x216c19789b31a69 0x21d410d89d690b7 0x25fe1cd8c048437)) (q (w 0x260e2d487711182 0x22c24c5c52b1179 0x352444d8b890392 0x2f14153818112fe) (w 0x260c1e3898b05ae 0x198c33f84a10436 0x15e44e3421b99c6 0x86c4c582dd05ae)))))) (q (q (q (q (q (w 0x86e11e8ce30cc6 0xfbc45f8abf197d 0x25fe0748e268af3 0x22f62958c5b117a) (w 0x7242bc8567118a 0x228c46088b909f2 0x12844d986a10d46 0x196432a863f0cfe)) (q (w 0x25fc86245798436 0x25fe25088bf1316 0x230a4c1ce391315 0x25fc4c185b1117a) (w 0x228c46088b90392 0x195432c8579065e 0x86e250885b0436 0x2afc4518cbf1181))) (q (q (w 0x15e61f785e1117e 0x316c2f280ff1119 0x23144c581c9031e 0x19fc45188c11172) (w 0x1ec242dc5670d42 0x22d446a8c3d0392 0x15e45ca885a917b 0x18fc25086a309f2)) (q (w 0x15e669a86590caa 0x303c0a7806b1119 0x316c0c780e901fe 0x260c2d888c31316) (w 0x230445c81c90616 0x19642bc832f1146 0x2fc1b38d350caa 0x12ec11183ef0436)))) (q (q (q (w 0x21e400080cf0942 0xfa449f40018d9a 0x86e4018f3e80d7 0x2fda111c1771d6d) (w 0xbe2185c53305de 0x88407281eb0162 0x18e44f9436798ca 0x131a2bcc33107d3)) (q (w 0x279c4fb8e650742 0x26f2366c9bd0e8a 0x1d2c62289e70336 0x216e06580fb1cf2) (w 0x12840cd83310d99 0xcc615480fb0196 0x40ac0ff87190f69 0x4fc25586f88d9b))) (q (q (w 0x26f40ca81f30e66 0xfcc1a6835105d6 0x3ec154885b188a 0x15e20f9c0cb0942) (w 0xcc21f9c19b0736 0x3c0a162c0cb058a 0x14dc14b43318dce 0x15e66b4813e8957)) (q (w 0x230445c8ee91175 0x7cc29982c490b7 0xb3c4ec84c4858b 0x1f7c3ee86e113ee) (w 0x157c4dc85c50ae2 0xb1446988d10336 0x3d7a162c0cb0942 0x1ea2446c0f901de))))) (q (q (q (q (w 0x1ad4162856703e6 0x34d432c86550c7e 0xd8435141f38002 0x22a41888a7b1986) (w 0x3ec2af806d0272 0x1b5418885e48273 0x222c0c481391162 0x22bc45288b30a72)) (q (w 0x1ad400080cf03e6 0x34d432c86550c7e 0xcbc2f041398a56 0x5a42ac41f38d6a) (w 0x7ce0f98874858b 0x2e521b0c6b51f09 0x2c3c42d45e5865e 0x7cc1b085e50942))) (q (q (w 0x33c32c86550d6a 0x21cc09c8d350002 0x1f6c3e54001819e 0x33e3d387a30dc2) (w 0x1982000c00110f1 0xe6c6f841398b6e 0xa345ca8bc483e7 0xa3619786b5031e)) (q (w 0x19da1b0caf3027d 0x27222f2c0cd1db2 0xfa42f246d58bf2 0x16022f2c0cd0746) (w 0x167a3d4c3b3036e 0x3fe41d2404d809a 0x1d3c49387250fce 0xaa40cd855f0e96)))) (q (q (q (w 0x13144fd87ca90b7 0x1f2e4f38989124e 0x345a451caf3059d 0x26244938aab09f2) (w 0xeb42f148a58736 0x22ce716887a8bc7 0x95c31548b98d62 0x21ea315c6010f3e)) (q (w 0x3db23cfcb070b7a 0x21ac45dc34310b6 0x1f6c6fd48bf90ba 0xb3c4dc87430b8a) (w 0x22ec43b48c18336 0x220c00088851187 0x1e7e43a88b90f3e 0x18fc3208abb1839))) (q (q (w 0x22e62d886b10bb6 0x15fa3cfc79f1baa 0x21ca11bcb5d046e 0x3e3c441479f8f3e) (w 0x40a462c4f9110a 0x2043c0904d0a72 0x2c1c2d48bdf00da 0x12841f9839b0196)) (q (w 0x1b644182df0d62 0x105c032842908fd 0xf1c65f83f907ee 0x221427c8d208103) (w 0x2aa4330863f0d46 0x14e47f941038d62 0x1a9c30f855b082f 0x40c2d488bf118a))))))))) (q (q (q (q (q (q (q (q (w 0x32c03686b11102 0x40e250800107e6 0x1b8416482a910ed 0x1a7c2e28a850fbe) (w 0x2aa433088c50c7e 0x22122adc39b0336 0x1eec2ad85a90102 0x1e048268ea70f36)) (q (w 0xe6c08183110f9e 0x182c33f84a107e6 0x1e7c295806d0d62 0x198a036c8751106) (w 0x1ac403685b11172 0x16946e3406d90e6 0x40e2e58ae88103 0x185a2adc9cd11a9))) (q (q (w 0x22ec2ad479f8ffe 0x1064081455b9232 0xaa442d81c9041e 0x2081c88510ee) (w 0x17143cf455b8ab6 0xc2a353c6a70f96 0x1cf471589fd055a 0xc4446082cf0cd6)) (q (w 0x27cc1d183a10d4e 0x66c250855f0be2 0x2212185c0010502 0x1c8c2e58af90dbe) (w 0x1e9c06782ad0556 0x66c262850d0bca 0x13e418588848a1b 0x4250855b0a1a)))) (q (q (q (w 0xc2e03688b31106 0x40a286cbf51bf5 0x21ec4418ce91c5a 0x385c18580cd110e) (w 0x21cc000806d0942 0x27c12d82a28207 0x4440a7425b814e 0x156e3598e168617)) (q (w 0x1d2453741038206 0x179619f81c115f2 0xe843e7876106e5 0x3a9c368841b20de) (w 0x3812353c0c5019a 0x1a9c08081c716c2 0x1a9e14083430bca 0x21ea3cfc5f120d5))) (q (q (w 0x223a081c1031f0a 0x10ac65b47bb8692 0x40a3e5ce5d0c2e 0x32740fc41038ab6) (w 0x216e5ed83351ff2 0x9b44938a5f1992 0x1d8c499892f13fa 0x12841b9875f0ec2)) (q (w 0x9b60e4855f0502 0x21d2459c0550281 0x5e458c41038206 0x22fe15589c89173) (w 0x31aa40ac4391029 0x205434f48c19ebe 0x12841f98690902b 0x200c82187ca8d23))))) (q (q (q (q (w 0xa043d387a30dc2 0x14dc299903b0f97 0x243c285890d0be2 0x41f9867f0a56) (w 0x2234626450b8942 0x19fc25080670f16 0x14dc2998855078e 0x14cc3e5478b910a)) (q (w 0x19fc29b88850be2 0x1f2e00084a107e6 0x247429c8e0f111d 0x1f2c4ab84f9110a) (w 0x1a443c58ce9110e 0x12841f9850b0a7e 0x106446043f38002 0x14dc29986a68833))) (q (q (w 0x376c443888310ee 0x385c1f9800119d2 0x14dc29984188a17 0x21dc1e382a901ce) (w 0x142c6748887110a 0xfcc0628e170a7e 0x552073c67f0942 0x39c439415589e6)) (q (w 0xfce02c875281cf 0x41ba073c55b01cd 0x2a84645441984e6 0x258426f8abc8a17) (w 0x156e1cd84a100ce 0x3b5a073c0e710e9 0x1fb4348ca9f100e 0x1a9e033828119de)))) (q (q (q (w 0x1b603680e70205 0xd041a28e8b0675 0x40e2f98fbc81cf 0x2e321a0c1950591) (w 0x1640fe43458e46 0xd0c4c882ca8ea7 0x40438d478b8552 0x1f2e32b8ce28e37)) (q (w 0x2802446c2b51eb9 0x1e9405a48c18cbe 0xa8600582a0816b 0x25920e9c10103a5) (w 0xd3436e48c58b62 0xe960cd83a48dbb 0x1a8c12289af0bd1 0x19a42bb8e09077a))) (q (q (w 0x1a7c32184d3087a 0x1acc332863f0a2e 0xa8621082a08aef 0x38b248ec6551d01) (w 0x19c77e49658d66 0xd7c05882f692ff 0x2bfc16b81b501ca 0x260e15a8659159e)) (q (w 0x1d8a4c5c0e91885 0x23124ccc57f1492 0x216a462cdd50c82 0x27f43f487db1e12) (w 0x1e8c3948723125e 0x72425087a70f3a 0x30947f547e98abe 0x1964868485b8942)))))) (q (q (q (q (q (w 0xb5c1b38daa9363 0xd9e15a865915fe 0x22024d8c52b1361 0x13124b2c52b12ca) (w 0x1d2c4c48d2f20ba 0x242c0e482ed0a6e 0x14ac1a184a1121a 0x5a42aa49b581f6)) (q (w 0x5d483e883a9373 0x1d44380894502d2 0x1acc44281c905da 0x41a1867f136a) (w 0x311417649b581f6 0x14ac1a1890d0392 0x271e2b3800101f6 0xf0441d84930825))) (q (q (w 0x4fc6ff817500a6 0x1d443808a79128a 0x271c44281c905da 0x12844b289b50b6e) (w 0x21dc07d80010686 0x1ac44d7496590f6 0xafc41a8664936b 0x242c136890e906b)) (q (w 0x221441a83110a56 0x9b600083430942 0x1ca439190551d3d 0x1fac5f284c5098e) (w 0x14dc0e987e98fd2 0x157c1408c9b0be2 0x21ac434886d0392 0xdca4e3c3430942)))) (q (q (q (w 0x246414084c512de 0x275e0c18cc292df 0x3a5464d9067113d 0x1e9c3ce872913fa) (w 0x27660e484a1098a 0x108c29c89d71135 0x144428c896f13b2 0xc4431f90a309f2)) (q (w 0x1284136883519c6 0x9b600089c70686 0xa0464d85f10fd1 0x14ac29b81d3121e) (w 0x7241a184a10abe 0x9b435988851106 0x26d47c2826d8002 0x26c443b89651906))) (q (q (w 0x3ed40a747e980da 0x1c94039810f0eca 0x64c06a81f9001a 0xdca41acfb71366) (w 0x20d4188869b1332 0x14ac48788990502 0x194c33386410f52 0x1acc29c8fdd0392)) (q (w 0x26d413685b70fd2 0x443b83431906 0x21ec03689b112ca 0x262c4b0426d90e6) (w 0x19643b8839b0656 0xcc2329c6b118fa 0x23141b38653185a 0x128425d8659123a))))) (q (q (q (q (w 0x19c43b813107de 0x194e4c48fea86cf 0x3fac3d187850ab5 0x31f42d388830942) (w 0x260a2adce170d66 0x246444f8331185a 0x1aa234dc6590262 0xd143c446a98ace)) (q (w 0xbe41fc81bf068b 0x3a407780f91ebe 0x1aa41e383310a66 0x170c34d82810a6e) (w 0x196415a8c7d0ab6 0x19c1f784a10976 0x385c35980010a72 0x131a198c87706ce))) (q (q (w 0x24bc6648dff1b7e 0x1be429989891266 0xcc41a1897f0df6 0x32198c0010942) (w 0x52c21180d50542 0x15544af85110a32 0x14e4447818317e6 0x26c442e8ce30c8a)) (q (w 0xa861988e170d66 0x24bc664902f1ebd 0x20243fe87290e46 0x42147af43678942) (w 0x1c7c499892f1992 0xd9c83183f503fe 0x15f42c085c50326 0xd9e14084a10726)))) (q (q (q (w 0x26243fe8ed70995 0x3f43f189fd1ebe 0x17c462d85910a66 0x74e0e483c703a6) (w 0x7cc2ba86391f35 0x17c369841b0856 0x1ca41cd8c4d07ee 0x1e8c3ed87850f4e)) (q (w 0x72442d41f39fd6 0x228cc86b10d2 0xf1c427455b86e6 0x14cc29b8edf03e6) (w 0x3324842855b04fe 0x1e743b48729125e 0xd0c2508feb0f4e 0x178444183110002))) (q (q (w 0x2474359851919c6 0x231419882a11c2e 0x19a20f9c3ef0976 0xfbc67186550b86) (w 0x14660f98e170d66 0x14dc0e9455b9822 0x1284436886b0502 0x421417841d38686)) (q (w 0x24cc49789891992 0x12841b9875f0ec2 0xbc61a185330a6e 0x22f4074806f1b49) (w 0x34c40e483c70f62 0xa044288919031a 0x74c5ca831105e2 0x1acc0f985190ab6))))))) (q (q (q (q (q (q (w 0xb7c1a18e170a7e 0x4250867f0542 0x1b413688730662 0x74c01e800083a7) (w 0x7ce1c984c883a7 0x9b64fe87250749 0x26fa150c2ef0b1d 0x180419542f1837e)) (q (w 0xeec246843b0c52 0x158c040857d036e 0x2062ed86b70b4a 0xcc63d38d330f39) (w 0xb3221dc6e30df1 0x19cc4e444c98332 0x156e0bc88548a33 0x1d2c697853305dd))) (q (q (w 0xbbe0e487b105da 0x3ec5d286391531 0x1840ba8ab88b4b 0x262440390508bc3) (w 0x11ac8018781153e 0x10421b3c367163a 0x142c0ff469b8b6e 0x6ec0c1812e8a17)) (q (w 0xb645808151029a 0x33a46718645101a 0x1d2c6a5804e825f 0x1a8445284f90b8a) (w 0x20ea027c39b0d46 0x1184236862d0526 0x5d42ab883a8527 0x1fb45b684f902d2)))) (q (q (q (w 0x13c19586010526 0x128429b85330f1e 0x16a400083430d66 0x1cba027c39b01f6) (w 0xba40cb81c1055e 0xa4e3a5872105da 0x229419586990c55 0x2ac402786470526)) (q (w 0x19c441839b15b6 0x128406480c301f6 0x41a186b3017e 0x2b6a027c5a90caa) (w 0x11ac353429380b2 0xa4c84d85330836 0x220c443839b0a6e 0x13c00084a10cfe))) (q (q (w 0x38b443d88550a7e 0x136c09788730d66 0xbbc442404f817e 0x32406180fb1106) (w 0x21cc02788550942 0x136c09787b90686 0x470b81d3017e 0x33a443b404f80da)) (q (w 0xa4e3598f84825f 0xd9a177c1c91875 0x221c14085370a66 0x221404085630b4e) (w 0xa4c43d806705de 0x128425d867f01f6 0x215400083430a7e 0x385c0e9812f10e6))))) (q (q (q (q (w 0x416a040c04f00da 0x33a429c888f0306 0x30f44288cf68527 0x60c0c68d6f113a) (w 0x3fc0a6814b00a6 0xbbc442436781d2 0xd0c05f84a106ce 0x222c07490c086cf)) (q (w 0xca42f885391aa2 0xd0c43d8367116a 0x30443228c410526 0x33a46718f85118a) (w 0x128425d804f0102 0x1acc29f81d3017e 0x13e03680011c2e 0x251a036c8030e9d))) (q (q (w 0xf40274081a042 0x9cc39940018002 0x3a4702404f84fa 0x19c0cd8b4083a7) (w 0xca6000887c8527 0xab40778d650599 0xb3c0d087d286cf 0x279c104446da06e)) (q (w 0x1c5c01b81d68413 0xc4c18c82510e5a 0x21f42bb8880806f 0x13620ebc52b0002) (w 0xee45a48557805a 0xdd420c83788c03 0x89a315d0190833 0x1ad424c425984b2)))) (q (q (q (w 0xdec13e90188933 0x864837462d86ea 0xb2a315c62b0c5a 0x431c5d1462d8556) (w 0xb3c115837a8c8f 0x15dc43e46998632 0x1a9e22a84228d43 0x108a354c27f03fd)) (q (w 0x1db41d446b7876a 0x1dc607c88b28edb 0x1ec60cd81951d5d 0x36023dccfbf03fd) (w 0x1fa61bd8375067a 0x1ee23d8c2a90f61 0x27a3dcc7690e46 0x3423f6c02b004a))) (q (q (w 0x29ba068c6c50dde 0x20fa377c3510382 0x22d241ac281050a 0x1b4241ac83510a2) (w 0x14e4448485b80b2 0x22ce0808cf0914b 0x22f63e78b77059d 0x38824afc9911fc9)) (q (w 0x176c1d785b31ce2 0x25966f1866892c3 0x25be28984af09a5 0x260e09e8af31c05) (w 0x262e321865105e9 0x215a4c8c0ff05dd 0x34fa4ccc0ff01f6 0x1f7c39186e11ac2)))))) (q (q (q (q (q (w 0xaa40cd820f1bf6 0x16f4330420f8392 0x31543f08b549363 0x228e4518142937f) (w 0x382a39fc73f07f5 0x271e54c82eb0c6e 0x2a122d2c5a50c76 0x389416749d78726)) (q (w 0x277e0e48c5493b3 0x15ce0ce839f0ae5 0x7242d2c0fb0b49 0x7241e385a493f7) (w 0x7941f285a28b4b 0x12042a841e58c06 0x280605880e28c07 0x39e2508c4890aa1))) (q (q (w 0x2cfc4bf4a4996e6 0x145c4a98c6894af 0x29ee04d845e92a7 0x2a1623484630835) (w 0x1aa2550c26b06f1 0x5cc43846a980ca 0x2a861a38aa082e7 0x108a554c2390545)) (q (w 0x27b255cc40d07b6 0x2aee1bd837504fa 0x322a15dc2bb19a9 0x2d4a55fc05f073e) (w 0xf344b54adb80b6 0x3f43ac43cd8be6 0x18dc26e858a8eb3 0x2ba62dd8a3e89bb)))) (q (q (q (w 0x3872578c3c71579 0x281420a4b0781ba 0x1054023840a9633 0x2e441728590963b) (w 0x1cd414442e593fa 0x2c7e2bb8e168e6b 0x27ee1e389fb10ed 0x322c831856d03fd)) (q (w 0x1e1439284730502 0x5ec41d4b2f9006 0x1f3e3e7899e9667 0x1c943b382f11719) (w 0xbc614086ff0e02 0x2a52171c39b05c5 0x18ec4f9499f8636 0x2cf60cd839b1dda))) (q (q (w 0x138a59fc0e11881 0x3a409f4b41895a 0x5b41a4899e96c3 0x290e52184c4933f) (w 0x4f25b9c8030701 0x16ac2cc4b778196 0xabc2d0868896f7 0x2e5e0e090049713)) (q (w 0x346558904901a1 0x256c4148f670d5d 0xb2c3c5873d0dc2 0x134a3c5c66d0552) (w 0x32583c4d9160e 0x2e5c67e4ba39b06 0x2e9615480c1018e 0x2f161a881cf1ef9))))) (q (q (q (q (w 0x166c2cc805103d1 0x30241488c62979f 0x29e484e429d853a 0x2f5e250870113ee) (w 0x2f6e0cc839d13d5 0x29625f2c25f1829 0xc240ab4bf18c82 0x126a05bc161016e)) (q (w 0x58620f84210eba 0x5842488de71029 0x12bc3aec5110cf2 0x187c78b887e97eb) (w 0x1a7c20f84210936 0x1862601c6790a22 0xd0c1bc861992ce 0x241c46685f1050a))) (q (q (w 0x196446e89091092 0x124440a81390cae 0x1a7c2e284611c5a 0x212633c85111806) (w 0x196439f80fb1195 0x18c47e8661078e 0x247430f8863108e 0x108424d816111d2)) (q (w 0xdda0b0c461083e 0xd0c14285f10c32 0x236c42388fd11fe 0x190c32c875d1196) (w 0x38b424888150272 0x1714424800102c2 0x19e4351869f0622 0x6242a8846102d2)))) (q (q (q (w 0x14442aa81870306 0xdde000887e82c3 0x55c272800b07d5 0x18663518309016e) (w 0x196c73780b70d45 0x155433c84210c32 0x2de25981610a22 0x12ce34f861f0cd1)) (q (w 0x392a30cc6790a22 0x17c430a88090ed2 0x6446ed88dd120e 0x186424d85e91212) (w 0x1a7c18885c5048a 0x2dc44b88650d46 0x155433c841f0842 0x584288855108c2))) (q (q (w 0x3e1440a42458002 0x19e412285e98922 0x17a2122c5110aa2 0x17a628885510cf2) (w 0x6342f484b30935 0x19e420f8421048a 0x91628885510aaa 0x253224dcbf510f9)) (q (w 0x12bc63484f70612 0x23da184c5110cf2 0x1a8c18488950a72 0x5842888679016e) (w 0x124c24d40b7848a 0x14442a880b7048a 0x58601a8142816f 0x9160ba816d1079)))))))) (q (q (q (q (q (q (w 0x914448816b1085 0x9164938d4e82d7 0x1a82184c39b1a9d 0x2e1c69f449b86ee) (w 0x126c35c89ca8967 0x17a608b800c8a23 0x3240a180150995 0x1f0c4c487cd0e06)) (q (w 0x504008813c8c33 0xc7418a8f128c3f 0x332c30f86d28cf3 0x1d7c3b189330dfa) (w 0x50c01a8d428c3f 0xd0234fcc93027a 0x30bc5a44341863e 0x8c44e446a1836e))) (q (q (w 0x1ae630e81f90852 0x1ae413c82810641 0xd400a8c888d73 0x4f40a184cb098a) (w 0xe601c858e8ebb 0x163e322865109c5 0x20561a1866d1fcd 0x176639987f30bb1)) (q (w 0x2732423c46f1941 0x169c2c048498d76 0x233618d8372912f 0x268a2ecc46f0bb1) (w 0x2c4095494d8502 0x2fd635e89cc970f 0x50c07480bf14ed 0x9452d4c038282)))) (q (q (q (w 0x29261548a4894b7 0x3faa602c01d1159 0x191a604cb3d0c6e 0x277451346478b4e) (w 0x30562198f5493bb 0x205229ec7bd0a79 0xf141fb47bd8502 0x33455b4c1798e6)) (q (w 0x272255bc2a9018a 0x31471b4c1b889a 0x309625284c4983b 0x2e42616c45507d5) (w 0x256c2f88f711982 0x25f64be8f3e9723 0x35da617cf730ebd 0x32c6044c35869a))) (q (q (w 0xe542e689229813 0x16344d3858a9877 0x291e3188a46934f 0x30f60bc82811ad5) (w 0xaa439e826d0e85 0x313635f898084db 0x191a594cb291bfd 0x12e430b46478caa)) (q (w 0x12e62e385f10cda 0x316e142817506f5 0x1a2a635c11309c9 0xc744f64c7989fe) (w 0xaa418d8e349927 0x32762e68686992b 0x30ea650c3f10add 0x365c4e44c3b8a0e))))) (q (q (q (q (w 0x30c06486d0994f 0x33062d08686997f 0x181a661c5250a5a 0x98e2cf859904c6) (w 0x3dea2ccc779134d 0x27941c8459f80ce 0x16dc52c49e5871a 0x2b7c52387a299a3)) (q (w 0x67c7644a47898a 0x199266acb69063e 0x2c8c7f54cf18d7e 0x3d0a67bc4a112fe) (w 0x1382171c47305c6 0x3b3452c44e18c66 0x129e253905899fb 0x345e31986311a89))) (q (q (w 0x1a1a690c0dd09ad 0x3043644d179a2e 0x332473c80d29a5f 0x1284594892c9a67) (w 0xdc61b88cb09653 0x2a4a6a1ca351961 0x135a1ecc5ab07b2 0xb742bdce310af6)) (q (w 0x24f45ab8fe49a8b 0x5ec5b54b5793ce 0x279c49e907282f7 0x3040cd836696d7) (w 0x249c4c284c29a93 0x207c0ff49859312 0x354628285489a97 0x7245a14d5788d2)))) (q (q (q (w 0x295e1548a569687 0x38722abc0310aad 0x1af46e44d65875e 0x38826b7c6591ad3) (w 0xc6c5454d659aca 0x3696140897c9517 0x36ce0e483c7138d 0x3740118c4f0aad)) (q (w 0x233614088cc989f 0xb246e3c63516bd 0x1f7c3ed86e1104a 0x39ba164c5c71bf6) (w 0xb426b4de3823a 0x40fa6f2c4ad0062 0x14543534a7f94fe 0x37a62aa85590a1e))) (q (q (w 0x36626f8c45909c9 0xec0a04d9980ce 0x13449f4e0b80ae 0x19c40f8b54809b) (w 0x196c1f084e2903f 0x24fe65a85568cb7 0x27c2707c55f1dd9 0x12c461c49f18a2a)) (q (w 0x384618b8b969873 0x11f62a4844908f9 0x19a21d4c4270751 0x383a70ec6bb0b62) (w 0x11943954e0f8336 0x121435d85508e57 0x225e2b188969c47 0x280a690c3b11a41)))))) (q (q (q (q (q (w 0x280e2af8a710392 0x3f94501839f04d9 0x36426a4a038552 0x16f478b4e258962) (w 0x135c2a6901a9c5f 0x15ec73d4e379c12 0x54400684090172 0x309c2a6814b1b62)) (q (w 0x153426c40b989aa 0x2c0473d8db11b4e 0x2e432884b1001a 0x313c75c8e368173) (w 0x36046ba40b98172 0x11a4231873b1392 0x34f469d85490a4e 0x1c0c49e87670f9a))) (q (q (w 0x102628186fb0e02 0x19bc343849d0ba9 0x11cc231878f1b16 0x26243f7850308d2) (w 0xcec1bc449d927a 0x15243e687691a76 0x24f469e8d81093a 0x149c542433b8a06)) (q (w 0x1b4c19d87c30a92 0x35045a880f10da2 0x5e42048cf919a6 0x36dc398433b8a06) (w 0x12762db8e668813 0x98c20e845707b1 0x247c5a8426396f6 0x15542428cae87b3)))) (q (q (q (w 0x3dd222bc9f10ab2 0x1a22242c4b9186e 0xe3c18883371c2a 0x171c24282690722) (w 0x60c22b44858cda 0xebc66847ef8d76 0x27c632186410756 0x200c5b284ef0d71)) (q (w 0x1d2c3a7893d0e4a 0xc542e3866d05da 0x11042fb85f9102a 0x329235cc3430502) (w 0x1f641844a859bde 0x18dc7ef4b019046 0x2d9441187d90ade 0x2f1a5bdc66d16a3))) (q (q (w 0x20542fb8315063a 0x30de1a182810882 0x3622627c5f7178d 0x27e417e4caf8ef2) (w 0x16342c581bf0782 0x16662cc872e85fb 0x1ca40e48ceb1509 0x3f5a4fccca50fd6)) (q (w 0x31246bb8617038a 0x14ec4fe895b1006 0xde43af87650a6a 0x2a16140816d0692) (w 0x3a42675c6b11361 0x1c0714cd999b2 0x1ca43f28a6c9a77 0x6740648d6a8fcb))))) (q (q (q (w 0x34f63c1906294db 0x6f26bac3490e11 0x4945b341bd852a 0x32844b542958cbe) (w 0x207441189fd0fb2 0x10f452d4ca18abe 0x6c60d8857f0b02 0x164252dc05d07f9)) (q (w 0x20726f7cad10f0e 0x412271bc8291e8e 0xabc5cb482d905a 0x3dc0e3843a9cb3) (w 0x3e5221dc63b166e 0xd441904e618506 0x1f944184321869a 0x304a3f2c6af106e))) (q (q (w 0x19646634c138d7a 0x39961c98b7e998f 0x27f4657ccaf134d 0x2c065808d169ccf) (w 0x13b6092865f09d9 0x345e02e80571561 0x3d7a691c65f1a45 0xc82738c3cb078a)) (q (w 0x13e44ee43218686 0x195c0898e6e93bb 0x3a2e32b8b409d03 0x334274ac5c720c5) (w 0x334671083af0c9a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,220453289377796),(11,92914571714612),(14,8412530502476195242009),(15,7674638256168252850309),(19,66800826099900788803485832),(20,125355601207437),(23,70126147164364328548991125),(27,252559415383350816358554460169),(28,13208332681416278089735),(30,92914571714625),(38,609136625549358428175966994583),(39,1842034374364053553),(53,40878608940755437874414784485063458950),(54,3023159),(55,87421443252359),(60,8560226109437798129797),(62,905323041642455173),(64,115465624150921100168511526),(72,7932955723595909308551),(74,1153027619626934417),(81,11806208974138261053457),(84,5111761501465225093724939937620132),(86,12544200348019135275027),(87,124824616366432827151122451),(89,720663361554112654),(90,1031448023216332969),(91,140754468741339),(92,636371608423672212854582485140),(93,954863736451145863),(94,968373436022988947),(103,12581165902558564524052),(104,309513120224451282288920018948),(105,3099287203109908037636),(115,30830006760653594594369542),(129,34156250045217882449068076),(141,824246153117745284),(145,118211392823431),(148,116011094679700),(151,16980385846),(156,140753999012041),(164,7416307274094698725521),(170,155035032076315),(172,8043649699386536173714),(173,65893504545896808691417230),(176,10330320810210863775751),(178,14020088513049064284205),(181,864777999537676313),(185,86867928686625),(189,11806353092076122742801),(194,88521356869648),(197,8265100717857529208985),(203,10920927390935567114248),(216,76171182117838041390588037),(222,68915892971991565893673092),(225,77378632022259989718745104),(233,1396198901975277621),(234,17181843625),(235,2072663),(238,37782732329121247551463465),(240,132506252140713),(241,1040435979809603759),(242,9076838540037728886919),(243,1040432131183132807),(248,1072075721353374567144484126761),(249,12544781373947744239636),(251,16174997697),(257,3209981195393813356548),(258,1657386790648406055),(260,15385071001762416369684),(263,3984960646211910934569),(269,15680241429890661425200),(270,31133566511758590756855830),(271,9445746381770938720415),(273,10330613552982870097937),(283,71335183677961894102442152),(286,139101174472756),(288,104465887043734),(290,1878060425154437188),(298,1612345298024652847),(300,105015844151468),(301,4868293345967529398097962876371080),(305,4990067043843388867178495424929990),(310,93393320049403090404974596),(315,1387177408666705956),(317,15503646889),(325,33852284393686771224117264),(326,1139534413736353945),(327,16980435169),(328,1085473625753428145),(329,250085952787434856848778534932),(330,118211795673247),(331,26297272874431622913605638),(332,7084410011351044702356),(333,1787959290313760772),(334,77380144799395826363531423),(336,7261357683377394186456379252948996),(345,106113677393950),(349,58337681405931214582571153),(354,140752589553697),(356,37783101291044111051563044),(369,37783101282034714451451974),(370,124825649622825273462874167),(375,255041945254959779763485745174),(376,382518257892126928557053662288384251658265),(377,104465886920854),(381,2892073),(382,7261711769593399810143896663285858),(385,10773389486384832880644),(386,126035017979635242799349786),(388,13134568225872584286281),(389,824246703410585736),(400,283760315320401964),(401,4575080794195117850668),(402,77379665039928123292680208),(404,16980279383),(405,139100905971886),(408,12581143367518601535526),(410,13208377720165357772847),(413,309514329408746014522569121817),(416,11363757328498919055401),(418,12138286389664713850905),(426,106115691372716),(427,106115691282591),(431,105015642783903),(432,1391626030229389320),(433,58035154740059337426911374),(434,864796144500588702),(435,26296092093637178211598355),(437,13245325257006199382081),(440,13245271187419505696800),(443,16980295765),(448,7464233777429770628539699872514124),(466,7261835529744121302002566739337220),(468,11953940565911451246596),(469,1013427028241260745),(475,2398346975800010866710),(479,1892521),(486,13208377720165559361615),(489,127008694083753),(492,13023730101353877544982),(497,118211392774279),(500,30528513261094473547677716),(505,99136086609449551411879943),(511,7895918079571503816727),(516,436890949189484588),(519,767540355810700743991263117318),(523,88520954478679),(524,122113314206227216940310560),(525,224306412503116),(534,968389382095954055),(536,1010270297401675909507230244912),(541,3062407236757427003399),(544,4612194985665198800944),(545,4787225613019065034864830428250252),(549,74659729681894429093699748),(555,1153054010859233440),(566,762601591975086493424551100422),(570,12101501001654058950673),(572,13577312605487772336145),(574,7140240110045289796707033200984080),(578,77378373619193386508279909),(583,123709689569425),(588,139103724642473),(589,16980386006),(590,1031441426616492230),(595,124826203002631686776643639),(597,3210116314930593546246),(601,267425577478387965482737369108),(604,4612194981816908087344),(607,968391031363379333),(612,11363433067675876753413),(622,1612349146651091027),(624,1540298698364862486),(626,14430027926),(629,959382182841196677),(630,968389381894627487),(634,138555311235258),(645,279803768023152502811975254024),(646,34156213174254881670037540),(648,16980385985),(652,4538250364688819142700),(653,1139528917520588948),(654,138553499295956),(656,16175136961),(670,3542180233402932363294),(679,15570837600),(683,120960574595205),(685,83569393803297),(688,222108194734179),(692,140753999012009),(693,125909182455977),(697,13134536697924534214661),(699,16980386005),(700,14508622630532926236950536),(701,8597142120531425009812),(711,14430027955),(714,37782916774043986845630496),(716,59485184131476656944752196224475840556),(718,1071984270166769830),(719,84627943648308485461057558),(720,37783101318059662709833774),(722,3800421132487614603289),(727,17181745321),(730,596741507091464576815783280772),(747,886396201694690895436865437737),(748,2515298598248603998718671251161132),(751,1085493417432424617),(752,19647332181198187853430801),(753,9335097462319832735945),(754,34155880939180379420876841),(756,968358042658816132),(767,1715907196182986784),(768,8560320698775479427205),(769,1153045214430617801),(772,131407076245681),(774,125907034775648),(776,15053002578593220976646),(780,13023815693936053395461),(783,1012731970720109119572107509766),(789,14906410425564845744160),(790,1387141674538803220),(798,1927607717301207090),(803,8855477612803756769446),(809,15385039467770878173204),(813,127008023134415),(814,3210075772637134831660),(827,11363649242107861958661),(828,4612077873380773568558),(829,6715299436706505596949),(830,115154353777909426801123369),(838,1711436585126035516),(839,114852565098902885036040252),(840,12138516108983529087024),(841,180325209153604),(842,1477234009393668164),(843,13134644785966536564809),(844,96725429056282854917668884),(845,1031434828875595912),(847,6896712542192339286123809593303060),(848,8560320691626036068485),(851,119860794851527),(852,10920801290145732263953),(854,2097383),(859,1031444175731146949),(860,2535581005433112568661072075341846),(866,213856219611140),(867,14351814601070975533060),(868,216055242866692),(869,127008023060630),(870,6003873047959521407133030128091142),(871,124826092160020613624643610),(872,222652312633348),(873,224851335888900),(874,34156249986664490223484972),(875,15385147558008749203476),(876,4612100396326377136148),(877,213861052039244),(878,495449840583925815),(879,31131979875570177766735876),(880,3547445),(881,1860016886029533206),(882,250091696365813768841123405844),(883,1544748417559986184),(884,3350793),(885,3481873),(886,216060075294796),(887,1396146124611772457),(888,1612345298024325127),(890,3252503),(894,3449113),(896,3514649),(897,3547417),(898,3219739),(899,3318043),(900,37783101291024319976439840),(902,3318049),(904,3252517),(906,3350821),(908,3252519),(909,26297162171439285639913479),(910,1873531533537984534),(913,3547433),(914,3481897),(916,3547447),(917,37480869804610860333277257),(918,216057927548972),(919,217707194990636),(920,222105241501740),(921,224854020571180),(922,33852062992223840661471248),(925,222657145061452),(927,24181209932196912868540424),(928,2140029502323630850052),(931,14056905428455328612372),(932,2548009),(934,3449143),(937,10920801280799883444231),(938,218259904036963),(939,591805161882311353947127013526),(940,1787976884513071108),(941,12581008259530182959129),(942,6896712539471997906047565113270292),(948,3547457),(949,1107986125593821247),(950,14315123807345938309124),(951,3252549),(952,10330568516987066195975),(953,27808430166968156451012616),(954,1108003719927685321),(956,3252551),(957,3318087),(961,3023177),(962,3481929),(963,2941257),(965,309519164374105167747145441300),(966,1896082519909613618),(967,217709342736460),(968,69823804974946434319433862),(969,3318097),(970,118210990366855),(972,69521167673649411661299865),(975,1914091971288031280),(976,1531274456545517588),(978,139103322054825),(980,8560320698774204096645),(982,3449175),(984,51509349549918677013035279974718914564),(986,1783487578738401321),(988,1072075721021279122924192833544),(989,819741997962616886),(990,37783101282017120587538473),(991,539804728798110070748749037703),(994,135254360342599),(996,3514721),(997,16980386007),(999,250084442072927238925756735520),(1000,138542827675701),(1001,762589200042650530362150666244),(1003,14094969864054763257903),(1004,3449189),(1005,3481957),(1008,2941225),(1010,4501501006573151379494),(1011,3481959),(1012,14906410399176231034912),(1014,7674732831760427630725),(1015,1085491219549905049),(1018,33854018585810625662386222),(1019,762589200042650530363560067078),(1020,6653437517734143567478510691319833),(1021,33854018585804027250196524),(1025,3481969),(1026,8892362091552025682056),(1029,1860053722890649650),(1030,8412530547011919970441),(1031,4612194980714644938793),(1032,10847144917140509089798),(1033,37783101282031965672456265),(1034,37783101282017120587538480),(1035,99516809379987),(1036,959350843269857414),(1037,111225787599526599590420497),(1039,250085952787394322802864758806),(1040,10920936384940078211079),(1045,1724940787072729168),(1046,2535531483601038758156160695681028),(1050,1080956279209861169),(1059,13577312605488041173069),(1060,16175079607),(1064,1080943079768596521),(1069,14942191485018731257860),(1094,1031424932129742981),(1099,127008962543780),(1105,18135842811238431282331656),(1106,105563720179776),(1113,11437373169107428777991),(1116,279803768023161519357078741012),(1117,31133566480221296723927081),(1118,8458527442285725207711897794977828),(1119,27203708975707367282163756),(1120,118209782268054),(1121,55009925276655107587874857),(1122,1139543212245549256),(1126,96718677764131257546350633),(1160,141295566454848),(1166,16980517095),(1167,2892057),(1168,1107989974220185750),(1169,114860497212369227316109380),(1170,110511187443849),(1171,3416421),(1172,34156213174253781957345348),(1173,11363577188362718978073),(1174,11363577188362450542617),(1175,3383639),(1176,215426352508498191853126098952),(1177,3383607),(1178,2547993),(1179,1265545583842967574),(1180,18740379584583234373206036),(1181,25691961310803128658108438),(1182,3416445),(1183,1013427027972497541),(1184,19647332235236435579535368),(1185,51509613221243524374061317447175159812),(1186,10330568524683647590420),(1187,1720442135448969278),(1188,824246703007793284),(1189,959366238378991749),(1190,37783101291024319976538153),(1191,2810137),(1192,1396183508611162134),(1193,9445872502354197782676),(1194,1396149973036736534),(1195,1531274456680013844),(1196,99516071190662),(1197,3383679),(1198,3137917),(1199,250083535267882063511752671273),(1200,9335137994715606622356),(1201,37783433377478385121067088),(1202,1153038614743285913),(1203,3023169),(1204,869282149525799048),(1205,1612349146651205702),(1206,11806425167262682431505),(1207,139102919499972),(1208,905316444572688532),(1209,869283249036984350),(1210,5645379301272462032926),(1211,1544781406935744532),(1212,3121461),(1213,30829748429675369062522886),(1214,279807697917532493240246599712),(1215,84628017435285879810891796),(1216,17181515945),(1217,18135916674775919785852948),(1218,126034243351505880654315556),(1219,17249050720),(1220,3416405),(1221,116011228913830),(1222,1049422282772512792),(1223,8707894651363880632489),(1224,255041945254959779763485745183),(1225,1040449725517078678),(1226,1535760461839237140),(1227,3449173),(1228,711652309847171095),(1229,29319845709414273399390228),(1230,210015110414398),(1231,37783433354935644281102361),(1232,118210990170247),(1233,37783101291024319976538160),(1234,1855518784765689888),(1235,886463599641378489965073776712),(1236,4501500985682430394400),(1237,118211661054084),(1238,19647332212727234408218646),(1239,17181843657),(1240,140753999110345),(1241,135802303979668),(1242,16980517065),(1243,1441187618577842208),(1244,140752589652001),(1245,9445818456959310438560),(1246,11363577185613537116185),(1247,255046176679795866753950859272),(1248,905307647540011140),(1249,3023207),(1250,6652853204897370955191805829775366),(1251,31133049903827740552118294),(1252,3320765255823988736044),(1253,2097367),(1254,2097335),(1255,117110606307475),(1256,117110136283270),(1257,16510427305),(1258,968384434159108228),(1259,13134969048988199067689),(1260,1607818055877165076),(1261,120960709206164),(1262,1711489366516277313),(1263,108202661339699891323461673),(1264,1265547233580154912),(1265,1044949476249747589),(1266,9445602263833949544608),(1267,3416373),(1268,139104731668649),(1269,25692699239112873404039188),(1270,1819489987813892140),(1271,2924885),(1272,76171440408283870276526281),(1273,30528992889958886600376340),(1274,9076766473647195152519),(1275,3514709),(1276,4058747622507218919465),(1277,6715078761425551040537),(1278,3383655),(1279,2941285),(1280,810731505945059460),(1281,255046176163273525740431646761),(1282,123709689569481),(1283,15384967400829514850324),(1284,131407076188334),(1285,77380144857964063808397509),(1286,981901830849675412),(1287,1860047126156558406),(1288,1153045214430601417),(1289,968374537145335958),(1290,100615582834820),(1291,19647332235249081842450464),(1292,3121509),(1293,1391681012522254396),(1294,37783433282875301464145940),(1295,4612100385331260874784),(1296,2398346975800010735636),(1297,9076816019291618558130),(1298,117108257235078),(1299,208915598639164),(1300,435603969843311442845647254387574379651132),(1301,37782326356633689086378022),(1302,1396151622304153638),(1303,2398324455052759318560),(1304,1720442132025958439),(1305,2398346975799809458208),(1306,3121473),(1307,4612100385331395133472),(1308,2531625),(1309,116558836539476),(1310,48664761806122536823029828),(1311,8560320698775009566884),(1312,37783433282875301464260644),(1313,102770058275970783923052564),(1314,83023128215684),(1315,309517654545131344502293037076),(1316,26296424243129542303227924),(1317,37782141979267693317365785),(1318,3449161),(1319,29319845686892427106353184),(1320,1585320401323024416),(1321,1400688211173105726),(1322,900803498021822473),(1323,215423631761244696245591810068),(1324,76171182117838041390874820),(1325,12101424440460393521157),(1326,37783433305410893599178784),(1327,3449129),(1328,1661854653530554376),(1329,623994323909329235074650570885),(1330,1387141674270367780),(1331,30226466255621554296102916),(1332,100617461989524),(1333,2793801),(1334,250089579380385722654288576517),(1335,1396149973036736550),(1336,13134545706772720951337),(1337,2695479),(1338,1603340847750471748),(1339,9076622342513382047892),(1340,3514711),(1341,8781587041620981964935),(1342,10920927384338698674214),(1343,9076667379610174193814),(1344,1711436585461653596),(1345,1396151622304178214),(1346,279807698139019522912918167577),(1347,8412616123095850721344),(1348,8855464076159572877366),(1349,37781330218939061262123040),(1350,19647332235247982129446932),(1351,12987016787981905764384),(1352,633901471333153050184327495884),(1353,70126110207823587592184006),(1354,37783433354935644885319712),(1355,37783433354935644281241632),(1356,26297162157928486757777430),(1357,14020088513050473668653),(1358,3121433),(1359,3514697),(1360,1441187618040913952),(1361,4575080794195117850661),(1362,12101424440460527869977),(1363,255035295425001063863829135368),(1364,8855301950424768430248),(1365,12544240884268099321929),(1366,4575080795294830805029),(1367,4706086072895540145821421006397460),(1368,218254266122244),(1369,31132238179530654026563592),(1370,27203967239144241109311494),(1371,51509329334359951176778211917119528966),(1372,65894131933376791251583111),(1373,122113314206227216806109216),(1374,12101392913613734617113),(1375,99136086627477144262221829),(1376,4612100396326712680473),(1377,8412616117598292582454),(1378,14020088513049064480837),(1379,1080969466973855761),(1380,1900775),(1381,15503777959),(1382,1531305793096949828),(1383,103366375415972),(1384,99136086609449551411879961),(1385,1026930671908069381),(1386,126454441230433),(1387,1711498158918287452),(1388,1031427681043259565),(1389,10330415394599735599109),(1390,29319845686892426971840520),(1391,37783433354950489835978772),(1392,15200680126069894455316),(1393,940942028867029695485570678852),(1394,106115557138606),(1395,125352715100269),(1396,8449626716386238996644),(1397,8560194570494699405457),(1398,34156213124709237045723168),(1399,279804977834523939713378205728),(1400,99135717629532080812924953),(1401,2531609),(1402,12618036865012607426579),(1403,32644723813294625893433412),(1404,89464680070542517336350758),(1405,102770058244436240212721684),(1406,2924841),(1407,103366375415941),(1408,37782916823603376103792713),(1409,11363577184513824161817),(1410,3579051186508106293273),(1411,574473397349116151990498689177),(1412,139104731594945),(1413,105559626096665),(1414,89464237222577360865640473),(1415,98961750958101),(1416,1481701871268823048),(1417,1481731012152557588),(1418,900799097895395409),(1419,100066162122806),(1420,8560302679977648226440),(1421,29319845686869884097691656),(1422,1044949476249731207),(1423,16980287575),(1424,18740379517029239962648584),(1425,2793753),(1426,1265558230038773780),(1427,12544222866021097775172),(1428,26297272838395678129823769),(1429,2433305),(1430,1265559329550417942),(1431,1052283189273656539128162230280),(1432,15975263202941212065817),(1433,79171347292193),(1434,1753185),(1435,10330424401798990340103),(1436,1445673074249875476),(1437,19647332181193240051105812),(1438,30528992889953937791459348),(1439,1031441424804364421),(1440,135254360367302),(1441,11437445226701668032534),(1442,117112081981461),(1443,139103053717710),(1444,8560320698775009263749),(1445,1540278906014556182),(1446,887312492832915590),(1447,1445673074249875464),(1448,2535603291982183791527822849810500),(1449,10330415389651463372805),(1450,10920927384338228887560),(1451,126035128835757662777286697),(1452,436890946504802308),(1453,117661972045908),(1454,71335183677961894102401192),(1455,14020088513050473963580),(1456,1261090910469521416),(1457,116556621946973),(1458,14020088513050473963612),(1459,135254360367254),(1460,14020088513050473570349),(1461,15385147558008749203492),(1462,24181209923189713613799432),(1463,9298023809293577765012),(1464,138551351550127),(1465,8620331124837915842704693195817036),(1466,8560320698774472663204),(1467,10330559516384881221654),(1468,1013430876330582176),(1469,309519165960700816065833803844),(1470,19647258394216945212899348),(1471,118211795779732),(1472,9076843046387410083975),(1473,824256600089026713),(1474,5111761501465225093730987721425028),(1475,7895918115861831000198),(1476,63140865403075485482535976146993307694),(1477,22064667280066536146149396),(1478,10920801280799883444249),(1479,1612349146651058246),(1480,1022593786930853520905731760198),(1481,9445602264933125587089),(1482,1153060608197230773),(1483,17531453724441157293981700),(1484,141298586280021),(1485,30829748465705265861550086),(1486,135256105353441),(1487,16175128801),(1488,105565935476894),(1489,118207567413380),(1490,8052884153005523859052699559600149),(1491,1535771458297954312),(1492,15101255873),(1493,1607853794636169276),(1494,309521886228262385869476298788),(1495,1135012672032972972),(1496,623979815286653655155748282501),(1497,135254628819142),(1498,51509674068472335329081600336944316420),(1499,255035295425001063863829135382),(1500,107606942186582415551791124),(1501,118209782145156),(1502,15385147566807594008612),(1503,14021128846212858519629),(1504,2810153),(1505,900799093062967305),(1506,4501501006575768625199),(1507,37782363340203724858834988),(1508,4612194981816908087334),(1509,16510656713),(1510,33249260460539738727956502),(1511,609138438975003871658447847592),(1512,9076694401208206639236),(1513,103366240018453),(1514,1107986125795016852),(1515,129660504269983906628026388),(1516,4095641104608263618604),(1517,210474592351280099663320088581),(1518,34156213174254881468891184),(1519,1139537156407820342),(1520,16510673097),(1521,4169450589554852831249),(1522,1153027619224346784),(1523,1391679912071176228),(1524,69521167678153010617573526),(1525,309519165776170312837313724457),(1526,4612194981816907989030),(1527,91819959591047),(1528,76171440408285519812329668),(1529,815249399827603589),(1530,16174817463),(1531,1612350795918647366),(1532,1657386792527913008),(1533,115465624150921100168577086),(1534,309517654471344368206515503124),(1535,70126184003803232857030790),(1536,1607802660835196936),(1537,693320777690042823561326043144),(1538,68916667739741308687400985),(1539,140752589160529),(1540,102762421292392473237463065),(1541,107598382897330015296585737),(1542,70428452356703584127434902),(1543,87971199107205),(1544,1892581),(1545,16175128769),(1546,4021822604766240997454),(1547,108210962383546307593183300),(1548,1153027620096696465),(1549,3320756245875954925612),(1550,1787975784867209222),(1551,1080990368634101844),(1552,1035945576267300947),(1553,8855401035659521876039),(1554,1531274456545263635),(1555,959382182505652377),(1556,37783433377477284535599152),(1557,124807187701924),(1558,1035942826683719814),(1559,1445724207446810686),(1560,968391031027835033),(1561,4612194984565083340848),(1562,210014103363639),(1563,2535581005434145721444336396517417),(1564,117111143178387),(1565,114860497212371975625351241),(1566,279803767727882993844539785224),(1567,13208364209365737611302),(1568,1031423832416747653),(1569,1107986125795221654),(1570,93997672215712058747043860),(1571,34155954762193717279465480),(1572,1612349146651205670),(1573,9076662876011016405140),(1574,123708548587689),(1575,309519166071345247860969291820),(1576,9445602261084432236694),(1577,106389641527147772022104089),(1578,13208332683068834390054),(1579,8855301943827497287845),(1580,8855121781692070961176),(1581,11806425149670160539665),(1582,15101075639),(1583,8855391997672062066729),(1584,9297667976539134197798),(1585,9445746381770133438623),(1586,116558434312327),(1587,104465887043719),(1588,1139534415078768788),(1589,118210788843673),(1590,103366241173637),(1591,8855301925678172479529),(1592,37783101282028116576272420),(1593,1612345298024800335),(1594,824246703410585748),(1595,1112516666678870180),(1596,14020088513048997437500),(1597,17181769943),(1598,17181769911),(1599,1900759),(1600,16175079625),(1601,1892553),(1602,1477290084553793604),(1603,309519165702428369790305640480),(1604,3136320334185749331972),(1605,12101573072442572177416),(1606,881501563282706316697627066372),(1607,27808430103891370167156756),(1608,27808430103891370167140360),(1609,14905532197249095278647),(1610,37781330218940160975044630),(1611,77380587620358628872519861),(1612,869298093987987519),(1613,13208377720165559099433),(1614,14020088513050473889869),(1615,1837530776884428881),(1616,115154243088435036375621705),(1617,1396146124611641369),(1618,13208364209366676987945),(1619,59485244978705468047328414006407184428),(1620,14020088513050138124341),(1621,14508622639543973983731720),(1622,1945617166800248880),(1623,7261375016049396649245190178570312),(1624,11806425149670160670752),(1625,11806353092076256960529),(1626,123709890928846),(1627,37480722248671019093557292),(1628,841827035144207538489986695172),(1629,123622995615113317506555912),(1630,16174883009),(1631,1824004580007124998),(1632,7707625171273862982956177433247790),(1633,940872213290266480160555876398),(1634,4612194984565821636688),(1635,968380035039117471),(1636,1396163717401862163),(1637,1396149973036507155),(1638,968380035039142047),(1639,15089819475306847854613),(1640,76171182104318444939321492),(1641,10330559504839942021139),(1642,114859316620751259287593005),(1643,968361341193601156),(1644,127008022716548),(1645,12885418039),(1646,9445764406615614070953),(1647,1108003719927488671),(1648,13208332681418425950249),(1649,16980558049),(1650,1139527817807634633),(1651,990909030104211589),(1652,16980385975),(1653,139104731668681),(1654,118210855485512),(1655,99135643833552435346219033),(1656,16510623937),(1657,1616828004045307942),(1658,1914091971422060592),(1659,250090185208498719256916205588),(1660,119996218156261733401092121),(1661,1108003719927292057),(1662,76171182117838041390915780),(1663,7932964725840985636894),(1664,3137817),(1665,13134644792563942072388),(1666,12987070831176964505632),(1667,1711436585461653564),(1668,126035128889805808591347748),(1669,9076622340863711936647),(1670,1711436584052031547),(1671,194072191795292),(1672,127008023158991),(1673,210014908588079),(1674,309519165702432888233877053493),(1675,1787969185918369801),(1676,33853465129440271045066768),(1677,1603411766250586180),(1678,102762089250996396344156183),(1679,37480832969671706287898668),(1680,959382182840967301),(1681,118211594346649),(1682,1720545485649223727),(1683,13134568224769045602309),(1684,13429734148748914294845),(1685,981902929958609095),(1686,178671847522308),(1687,14499379546461262888964),(1688,815239503753126021),(1689,6287762404088583343475557809569796),(1690,16980558017),(1691,824242854582952073),(1692,11437229051170506792998),(1693,810731505810817159),(1694,12138466566637774970921),(1695,11363649242107862130708),(1696,10330559509787811454981),(1697,14056927926662725967904),(1698,70427788251393435224154260),(1699,106115557138556),(1700,30528586917451534510006291),(1701,14508622630536774728990728),(1702,16980558065),(1703,1603340847884836932),(1704,12987070831176628936736),(1705,14020088513049668231213),(1706,1441220604597854240),(1707,12987070831176427577376),(1708,114861087508179586625601596),(1709,7932924198398115102855),(1710,10330505466592283009044),(1711,4612100385331193577503),(1712,1333088032240345093),(1713,10920927381589449711621),(1714,574473397090807682966138028164),(1715,968378385771700374),(1716,135256105328833),(1717,14508622630536774728974344),(1718,74356870862035935812698271),(1719,132506520658103),(1720,14429634631),(1721,14428987415),(1722,37783101291024319036784671),(1723,210014103388219),(1724,14429773959),(1725,14021056788617746849869),(1726,33853944789827131569438764),(1727,33853944789827131770781740),(1728,1819489987478298665),(1729,14429634707),(1730,19647332181198188725927944),(1731,208919893876828),(1732,26575904844),(1733,12544348975607361216585),(1734,19647332235236435579551764),(1735,1950076232515371016),(1736,1139534415615705294),(1737,132505782591689),(1738,720663361822457991),(1739,13208377720165357969481),(1740,89464311009554755215458329),(1741,5903674260050381160580),(1742,4612235513113841639501),(1743,8412674679794329354372),(1744,1026937826452086931),(1745,138553499295951),(1746,279807697917532493240246542368),(1747,1049447026616762533),(1748,138549069316193),(1749,8412562074958963245224),(1750,125354929586273),(1751,37782916823603376103587876),(1752,87971199090823),(1753,31133049917338539434254358),(1754,1616826354777866278),(1755,27179884620),(1756,3579010654109580845060),(1757,9482513769128321556613),(1758,139103322218702),(1759,27204041057644087159070738),(1760,8412530547011919970436),(1761,4612194980716792643632),(1762,130857454854370),(1763,14020088508101865996339),(1764,140753999110373),(1765,129757876101316),(1766,9482761489100945563840),(1767,824246153117843588),(1768,100615985488004),(1769,1108003720128938134),(1770,139104731668709),(1771,74357424264358147099312296),(1772,15973802213),(1773,17181761765),(1774,16980304065),(1775,1842020078028251140),(1776,309521885785499995704404811836),(1777,1108005919286091923),(1778,118211795525765),(1779,1031445275242807497),(1780,1153045213960790176),(1781,34155954825249611298553864),(1782,77380144848956865694474416),(1783,2292184663154700393794776561139737),(1784,131406069620886),(1785,34155954825252360077754390),(1786,968391031162069127),(1787,9076622340864114483239),(1788,12544240884268099248148),(1789,1603340847884836900),(1790,402913099869169875388582631721283182804996),(1791,12617964804669589348377),(1792,1126026915805282482),(1793,1387141674270367764),(1794,1396151622304178198),(1795,4612194980714980483113),(1796,120960574963845),(1797,10330505465492771381255),(1798,10330613566177009647636),(1799,31133566403653505653219348),(1800,2535452245765937192140834678652932),(1801,1153054010859290825),(1802,1715940185089040446),(1803,1835095),(1804,119859452272786),(1805,1040449725517054102),(1806,16175112417),(1807,869282149525799060),(1808,1031441426750709908),(1809,132506252443855),(1810,120960574726291),(1811,1013416029299327124),(1812,14430126230),(1813,36875853429412795251048468),(1814,17181761737),(1815,139104395911369),(1816,117112082899092),(1817,237502900961340),(1818,19647332235249081641074710),(1819,14056914436754229215254),(1820,15571099841),(1821,15385134050509878386741),(1822,1950087779065298964),(1823,135254360342663),(1824,14430150791),(1825,132506722246871),(1826,215426352508498191853126230041),(1827,14429528199),(1828,16846086279),(1829,1441187618913247257),(1830,1031445275242733716),(1831,1031441426146336915),(1832,11437373174605322559513),(1833,13577312605486161862673),(1834,1135039063399170237),(1835,135254628819079),(1836,16624611785777595736539140),(1837,2695489),(1838,13577312605486631624745),(1839,1040449724912705683),(1840,10920981420936486133777),(1841,123155906297943),(1842,118211795386437),(1843,8376907544250238522562288999301192),(1844,1035946126091075784),(1845,7220817623877866079342033702862884),(1846,990910129817165977),(1847,135254628819094),(1848,31133160651856074234175506),(1849,905311496300576903),(1850,7932955736241568268438),(1851,126035018141776923609833493),(1852,11437373172956055117849),(1853,959366238378950809),(1854,1900727),(1855,118211795673241),(1856,120410952949913),(1857,15369576631),(1858,14094753691269427855407),(1859,905316444572688534),(1860,84122706968609),(1861,14430150854),(1862,1013402835562471559),(1863,96718677692073663508422681),(1864,127008022642820),(1865,132506520838327),(1866,111225787599526600060182569),(1867,131957436039345),(1868,16175136993),(1869,125359158239381),(1870,7261914757906635710466344683380773),(1871,224307687694414),(1872,3320765255824324354092),(1874,711647912471830561),(1876,63144577091463313614227046648068063238),(1877,16175079593),(1878,118210789040281),(1881,107599010140683813456879657),(1882,13134536697925339783204),(1884,116010624778388),(1887,1031442526463664276),(1888,549495783079452719),(1889,1400686561704026167),(1891,1044952223686361241),(1895,1974503),(1896,12987016787981905371153),(1897,1044945619904946245),(1898,2941237),(1901,4612122914324513988628),(1902,761196308224704645),(1903,1153054010858741905),(1904,1139534415213011092),(1905,14430150806),(1906,1837521980522930254),(1909,1657386792527601711),(1910,30528992813381748808515604),(1912,255043456596755788029891911700),(1913,1396149423549374502),(1915,761192459464155268),(1919,10846928735012546469897),(1921,12618036865013211799574),(1922,13134590742770001485897),(1923,255046176679795867854066466838),(1925,15385147574503235821645),(1926,732948758531360015135107252228),(1927,968373436425642131),(1929,391854952915779628),(1930,1715907196317302832),(1931,139104396050647),(1932,15369429161),(1933,16980517079),(1935,15570092086),(1936,59152836562759460663617828604738912300),(1937,1157541660789178452),(1939,30829305680793252013326340),(1940,13490380969),(1942,13208332681418627137543),(1944,210469454010749894714980565017),(1945,8412679160296561352741),(1946,905320293467455641),(1947,11806353092076257017881),(1948,21762140573662811898560516),(1949,6247229764068414440926157362839558),(1950,17531416839961858464342022),(1951,13577312605487772540976),(1952,122113313990051685577596960),(1954,124833028351988749761298454),(1956,14429905043),(1957,11363649243207575085076),(1958,309517956776577237110430744620),(1959,10330505457795518857223),(1960,116551789518869),(1964,126454441230423),(1965,824253301151490198),(1967,27203967239142594794635270),(1968,4990062091780815668180820811907206),(1969,959370086870941849),(1970,9076870068535266394247),(1972,87971199082632),(1973,1400645875143065608),(1974,11437445230550093045801),(1975,13577312601639481843760),(1976,1720443784716410942),(1978,4612194981816908103728),(1979,945823066051900363057360371743),(1980,10330316306611169271816),(1983,15369691337),(1984,13208837113166678515750),(1986,17181745353),(1987,1603372184301789285),(1988,1612398075589746789),(1989,11363649245956354154516),(1990,10957829906074121445417),(1991,31133566511758590756855849),(1992,3800484172986658979881),(1993,959354691828908165),(1995,13577366650333441073200),(1996,968374535937269896),(1998,1139534415213011077),(1999,1441187618107940889),(2002,1603336999258267693),(2003,1842007985816510510),(2004,28320028678259935607549568080527988089690947485714),(2005,31131795439656287464644612),(2006,4612122914324849532953),(2007,37782252628212986168188974),(2008,107598198429891477224464425),(2009,1711436585126027349),(2011,135802303979684),(2012,10920801280799883427865),(2013,1035941177416278183),(2016,33249260523574189116170278),(2017,37783101291044110716018729),(2018,4612194981814492127285),(2019,99139259521501017833545753),(2020,1607890078721253479),(2021,13208377720165559361609),(2022,1607853794032148542),(2023,37783101313563211451580452),(2026,10921215625709966663705),(2027,34156176249234388490338350),(2029,2535603291982257610035363467460649),(2031,309521886043794948981476966473),(2032,4612194981816908169281),(2033,11806767449630455611433),(2036,1035941177416278159),(2037,12544240880419607224340),(2038,17531453733450004876681220),(2039,10330424396850718212115),(2040,1612380483202375781),(2041,88520954478622),(2042,1396149973305188390),(2043,126034243319974085320417305),(2046,210014103412795),(2047,1107989974220161063),(2048,202317723459632),(2049,12101424440460393652249),(2051,208915598770267),(2052,1711436585125765173),(2053,7707625167041774001019491640000556),(2054,309519165997544756920166375479),(2055,11806479219254303899693),(2056,1657386792661942317),(2058,12986944723789992796192),(2059,940945655644529074519124312141),(2060,222105711403052),(2062,1612380483202375750),(2063,63169768658624990138630152),(2064,1612356293946564646),(2065,10330568516986596392967),(2066,1012738319093439253095324467204),(2067,224306211176524),(2068,14020088513049668362285),(2070,10330361342607443001351),(2072,1711436585125773371),(2073,1720442135247331383),(2074,17248821312),(2075,11363649248705133256724),(2076,1711436585125814331),(2080,1657386792527716423),(2081,11363487112520941248532),(2084,1783494178157273166),(2086,12101455965657785245703),(2087,13208364209364596613161),(2095,869283245211238424),(2096,106113677860960),(2100,9445746381771073093791),(2102,106113677860894),(2103,1819489987679658030),(2104,8264952076524132671509),(2106,79169199546393),(2107,6715177854913017815093),(2108,16510656681),(2109,1603338098971279396),(2111,8855247886883912065045),(2112,83568588398613),(2113,8412526029114077519893),(2114,12617964804669790674951),(2115,88521357598736),(2116,88520953937936),(2117,13134644792563807584292),(2118,7121262956101197283358),(2119,1031427681043259561),(2120,11363649248705133297709),(2121,123705863905296),(2122,13577312601638340788271),(2125,1842018978516606982),(2128,1720442135448633391),(2133,2535531483601038758157806876155925),(2135,11363685274753373192237),(2136,1000371018179327175831755169845),(2142,10773348932546904498180),(2143,8596943937406124630164),(2145,1013410532143866004),(2149,13245226163519336554518),(2152,16980557920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c44fe895b17f5 0x526089814897f7 0x18dc27183c10b15 0x2544819458b893e) (w 0x2c9e1ca8b2692a3 0x6f610a81bd0425 0x386a65cc0c91971 0x47c17c4e1b87ce)) (q (w 0x1ffa751c65f057a 0x270c30a4245848a 0x3a9e4938d029387 0x29167208a451dc5) (w 0x276a69dc00b1a75 0x3abe2568e09148a 0x3562659c3431965 0x181a758c927127a))) (q (q (w 0x91430b426584ca 0x29d47f542458be2 0x249c4c4839b0b8e 0x94c23289c894eb) (w 0xa045c690030c2e 0x34be0638d2e9d6f 0x9624b4c11312d1 0x35b212cc3070472)) (q (w 0x139432883c1203a 0x2ac2183c12509ce 0x3bb2075c0eb01e2 0x12dc51140f18c6e) (w 0x6dc5a4800c896f 0x2d3c6584a23801a 0xbc617881429693 0x2b661aa8ae515b1)))) (q (q (q (w 0x79a6b6c16d10e1 0x32c275dc00d022a 0x5b45a74ebd8622 0x19c1784b4f9f3e) (w 0x218c000886485e3 0x3b261bb887c9d8b 0x22b645580011159 0x7f4637c85118dd)) (q (w 0x121c0504ecb94aa 0x5c444c4097812e 0x34ec26b40a19096 0x16ac73e484b895e) (w 0x17e45df86789d9b 0x3a563368e9516be 0xbaa76bc5391129 0x3faa408c2e91022))) (q (q (w 0x1c4c3628cbf094a 0x1b1602b805d0e1e 0x1a2265cccb90995 0x3b6618e8373045e) (w 0x131a773c1830615 0x196469a4995932a 0x284628a8a109dd3 0x1a824a9c6b312a5)) (q (w 0xd6456c46a181c2 0x356e08a8d5a95b3 0x191a1d2c2a90749 0x1b0414e46478ac6) (w 0x1b061cd8984853b 0xd9a2f0c27f0bc1 0x3345ed43678182 0x29b602d8a6c930b))))) (q (q (q (q (w 0xbf2131c65504c5 0x21c20942fd8cbe 0x3bbe2268ea097b7 0x3bd61548c4505d5) (w 0x2a42051c31d0145 0x195c4e94a0b9416 0x3bee35e86629df3 0x13bc3454efd8b7e)) (q (w 0x11a480a4f018cde 0x1b4c84d8fee9e13 0x3c4665d805d00ae 0x7e21aac35505e9) (w 0x14e482f4d399a72 0xbfc1744f1d8262 0x36c16e42ff8602 0x540088eec8603))) (q (q (w 0x3e3453281fb04da 0x66c2af82a90392 0x390e2d88e4284db 0x24bc6ff8eef1cf1) (w 0x324c1bc4eef9266 0x251465f8d811e82 0x251638187690ee2 0x324e02d80c9027d)) (q (w 0x18d41708ed9172d 0x2342792c2b1055e 0x3cae46b88c71fc2 0xfaa797cc371501) (w 0x154472484e30912 0x1226324863f083a 0xd0c1748f2505d9 0xa7e14f8aea9e4b)))) (q (q (q (w 0xf660bc83d918a5 0xea61fd83a907f1 0x25de25089771e05 0x2542575c4a11fd5) (w 0x1fac3f387291066 0x9a410849518686 0x3f5c73586170326 0x3d060658fea9cd7)) (q (w 0x3269ecd3d19dd 0x65c5cb4f43981e 0x27e27a3c2811ac6 0x17c43f24f538be2) (w 0x1d241764f558392 0x1f9c1d24f57971a 0xbac0fd874f00b6 0xe927aec19b1f1a))) (q (q (w 0x1d2c4f38d3f018e 0x3d9e3a787e70e4a 0x1284781894f0b3d 0x12845898af0929f) (w 0x1e9c31c8b309627 0x32c0cd8c09167a 0x26244938bb89663 0xea669683a89773)) (q (w 0x379a1f4c3e913d5 0x3f02604c4af0a1e 0x72477a4d2d8392 0x1d643da4ef581f6) (w 0x3dee2f2906e9ee7 0xaa47b6834d1285 0x250e0cc819b032a 0x252e4a5865109d5)))))) (q (q (q (q (q (w 0xad406d80d517a1 0x128c2528f5e9efb 0x39ca7c1c4cb098a 0xad45094e73822e) (w 0x3e5636189ca9427 0xb6418881931b5d 0x3eca6d7c5c705ae 0x1ddc4fb86ed104e)) (q (w 0x162464483d51fd6 0x2af423584650076 0x2e3430b813f1ac6 0x1c843c087ff0c3a) (w 0x29d42e382810df6 0x3ada1eac0670736 0xe6c2e38c3b2062 0x209449387ff153e))) (q (q (w 0x1f744fb8d8b0fb6 0x184684d86108ddb 0x9d418e85d30b29 0x106c64f8d508b2b) (w 0x38a291c5290a46 0x3c5481845298166 0x130a6a8c315067a 0x1bb44fb8315178e)) (q (w 0x32242ae856f0fba 0xfc2f782530b46 0x2af47cb81bf0782 0x1ffc6b18b8d032e) (w 0xa042e387210f02 0x5e4682456f80ce 0x17d40e2858c8ddb 0x17442838fde8beb)))) (q (q (q (w 0xc541578e349a0b 0x1f2430f85229b17 0x3cdc4d68767039a 0x7360bc80fb04e6) (w 0x24cc4978b4b05d1 0x17dc5e38c9c8c3f 0x428435783150cf2 0x208c418900f06e6)) (q (w 0x139a418c66d0ec6 0x32760748b4b893e 0xecc75bc07f0829 0x12b45228d9e9e2b) (w 0xf043ad8aaa9f37 0x1d6e27384e5093e 0xc7413a85ff2051 0x18ec8658ce08bff))) (q (q (w 0x106a7d0cdb30c72 0xf145274f119e22 0x11cc6424a4f88c6 0x18741188c0a990b) (w 0x3e8e13e85cb06f6 0x345c0a18ccf0281 0x14bc669841b0f1e 0x154a293c5271e12)) (q (w 0x5bc29349dd93ba 0xe9e3b783a68a4f 0x3d3a3b7c04503d9 0x1b140d14ccf81ee) (w 0x1b1622d8fe88347 0x334e15c80d505ad 0x3ed619786b50719 0x1af41c68291071d))))) (q (q (q (q (w 0x1ca43918d388523 0x2b9443a4d398382 0x2b162178ac49f7b 0xd5c57281b505b9) (w 0x136c00e435d86ba 0x11443078d7c9f7f 0x20a435783731952 0x279c370895b0ec2)) (q (w 0x45c70d460f8e7a 0x39661588e589c37 0x221a73dc2b51cf5 0x365265ec87b197a) (w 0x2e5464b4d9580e6 0xcbe69a832f0d6a 0x7ec37780610515 0x3e447b38ef3046a))) (q (q (w 0x186107826d1f1a 0x22225cac5030989 0x32c76d43298652 0xdde1bb8888992f) (w 0x18276dc1c91eb9 0x1860e482a90336 0x3db2779c7470d0d 0x3ea27aec2a91ece)) (q (w 0x20a425289330dc2 0xaa43438adf15c2 0x25e40b24ae18196 0x2f643fd41658682) (w 0x3b6e1548eda9ecf 0xba417f82511545 0x10bc00d8db905d6 0xb1c15484c7098a)))) (q (q (q (w 0x1a144eb84d885ff 0x39cc00649d789f2 0x102a03ec07d1e1e 0x294434f4f9187b6) (w 0x29465a68b7e8d3f 0xaf472f84b50f31 0x39cc7438c0f001a 0x2c3c43e47998232)) (q (w 0x11402182f2961f 0x39ce11982ce9cbf 0x190c258812b17a9 0x6ce0d983009d0f) (w 0x21fa7d4c0210019 0x1af43034fd183ae 0x15fc1da85ea9fa7 0x3f662d38563112e))) (q (q (w 0x5b46c24fdd8372 0x29ac2654fdf80ce 0x3f4c317860694d7 0x8841dd841d086a) (w 0x15f411b8b5d0062 0x2a8483787e88063 0xeee2d38e7c846f 0x298c1dc843f1b95)) (q (w 0x10d62d385630c02 0x2bea21fc66d152d 0x20243ff86e11312 0x376c35f88808c0f) (w 0x1fa635980b68c5f 0x32a2531c31b10f1 0x44814afb8c6a 0x19b44cf4b5d90fa))))))) (q (q (q (q (q (q (w 0x372e4bc8ca8933f 0x226a59ccb391e6d 0x2e6446e4fe58a72 0x9ee13d88769fcf) (w 0x3fa628184a11025 0x138a315cdb70c55 0x204c7f7c3c1093e 0x275a171c50305c6)) (q (w 0x249c5de8209017e 0xfc56849d78336 0x1c843c08b550d9a 0x2d92366c19b00ce) (w 0x171c281866d0e8e 0x3f1e7e38e8a977b 0x3fe65408823149a 0x215405cc0df0171))) (q (q (w 0x9ec4e686550cce 0x40d43324ffb90ee 0x52c69b8150a00b 0x2894019846c9a6f) (w 0x20fc0c68d37017e 0x1b84401881b1dd6 0x22a46838829104a 0x381c18d88591d9a)) (q (w 0x19547fd8875200a 0x6362e3827b10ee 0x27dc3ed88271ab1 0x9ec439483f8f46) (w 0x21ea69bce0710b3 0xb5c0c9831118e2 0x21d415a887d14d2 0x36c06a8eba98e3)))) (q (q (q (w 0x1cca6acc855056a 0x35646384ebb863a 0x63469b88751906 0x1954678887910ee) (w 0xb2a0c6cc111106 0xc6c31d86331b96 0xe6c41f8fea98e3 0x2bec165483f8b8e)) (q (w 0x1e9c4fb86e1104e 0x19341314afb8636 0x98e2d583dd1326 0x21e21eec4f91581) (w 0x1c8c76545ab9752 0x315c04b81bf1052 0x24fc4c5812b1a0e 0xc445b880071bca))) (q (q (w 0x20345ea8b6f0052 0x29a416b8dc10af6 0x199c6d082b50cfe 0x317443c412b98ba) (w 0x2ebc6d5498b90ee 0x319c0f381211742 0x5d45a44993856a 0x4ac04b884d14aa)) (q (w 0x379449f8e8701d2 0x20345ea8c570052 0xc445b88a690af6 0x264c0068aff01c2) (w 0x19fc32a8da10cce 0xda464182b50262 0x21f41cd908a812f 0x1c84493888310f6))))) (q (q (q (q (w 0x64c17a81bf03f2 0xad433f8a6916de 0x20fa095c28106d2 0x21fc43d887d0942) (w 0x165c50941f99106 0x3f7a2cbc12509ca 0x23a444a893f8692 0x2d261ea887a9327)) (q (w 0x2d24477893f1135 0x2ec249fc2811326 0x24fc0df82f51742 0x7e426d86670b2e) (w 0x2fc1b482b50cfe 0x320c4c580970256 0x1954608827b031a 0x7e643b8aff0622))) (q (q (w 0x220c43e8aeb07a9 0x6fc5c687211312 0x7e407280b105f2 0x25c09580bf10f6) (w 0x304432a898b0502 0xad40c6813104f6 0x9ec43988771906 0x220c7038878812f)) (q (w 0x30444398c5d0163 0x25c43a827b10ee 0x22243e58ec8812f 0x2cc447540e5812e) (w 0x22b44828ec511ee 0x236c59888d88257 0x15dc072418d91c2 0x22f204bc0971112)))) (q (q (q (w 0x2d5a072c19b13ce 0x221a072c0e509f2 0xd640f14097812e 0x7e60eb888883c7) (w 0xde457c803703fd 0x66c3b087211962 0x1545ac40378502 0xa044748a6d187a)) (q (w 0x3cda02ac1790336 0x1ee45978cad0eca 0xa040bc847300ce 0x21ec598888284f7) (w 0x3a43e2873e86b3 0x291a1eac06709ce 0x2ef22cbcef30c66 0x236c473819b0196))) (q (q (w 0x11cc1ea47b991c2 0x194456584e88f8b 0x2b2c27248bd85e6 0x19484448eb9182) (w 0x21dc08c88ea91ef 0xd6c45e48eb90aa 0x22f60928655198e 0x14c444982e31141)) (q (w 0x34d445e8c831106 0x22f47718a3b0caa 0x22f6608888710ee 0x21d437f827b0285) (w 0x236c00e8179165e 0x136c32a8b6700ce 0x9ec5b388e884f7 0x21d213dcc830caa)))))) (q (q (q (q (q (w 0x12b43e2493f803a 0x238447d88ef02f2 0x9ee641865504f6 0x420c1ea865105e1) (w 0x23bc00e817908e6 0xbc609884db11c2 0x303405f849f1fd5 0xad462586671312)) (q (w 0x2cc467788750f02 0x1524c5c65508e6 0x279c2e48b03055a 0x66c06580370412) (w 0x236400e817910ea 0x12ec178898b006f 0x21dc32a858704f6 0x320c47584db110e))) (q (q (w 0x15645e88591822 0x19c0bc82811a95 0xbc625683d484f7 0x9ec67f88db02de) (w 0x22f623980e90336 0x238447d817905e1 0x21d443d8473117a 0x23ac44386551f7e)) (q (w 0x21646088c8300aa 0x65401f80e6917b 0x9ec45c8b3b1956 0x238444d81790502) (w 0x39e06580671662 0xde25d803711dd 0x22f401b80e7127d 0x23ac26d88870b0e)))) (q (q (q (w 0x21dc02a812501d2 0xde42c8c111906 0xad457f81e315c9 0x5bc178890081cf) (w 0x23d445084731662 0xfc5cd41e3922e 0x1cfc40f8d4b0496 0x21ec0cd847300ce)) (q (w 0xc5c18f80e90b0e 0x320c6ee81e3101e 0x221c42c88eb024a 0x39c43a86551822) (w 0x21dc02a8bbb006e 0x1b344eb889484f7 0x9ec0b788931662 0x161c2e3880f062e))) (q (q (w 0x39c43a8ddd03c6 0x4946418bbb006e 0x2164475887700aa 0x36b444386551822) (w 0x21dc6088055024a 0xc4c19e895e806f 0x2c7c43f40558556 0x2cf431b83e881cf)) (q (w 0xde01b8b3483c7 0xde01b80971101 0x25e041817f0615 0x229c0c6c18d10bd) (w 0xbc61ac887284f7 0x32a427c85c51451 0x1b843b08829144e 0xc6c336849113ce))))) (q (q (q (q (w 0x1e6c5df847e8617 0x33bc82683c32136 0x1e143ed8827157a 0x11fe0ba87a313ee) (w 0x78e1cd819b03c5 0x21dc01b85a91cf9 0x1b362d48c7e806f 0x11943cdc3c91569)) (q (w 0x171c0338d3d1262 0x128440984ff0a0e 0x3e5a42cc0011112 0x31c441f48bd8502) (w 0x20fe06585c70636 0x23ae154819b1dd9 0x262e287865b1419 0x2b8a4c9cb0b07a9))) (q (q (w 0x275e2e38927127a 0x134a506cdbb10e9 0xcfc0e64a29895a 0x7360bc85230e66) (w 0x402a19cc3391b15 0x16b42a74a4796d2 0x29b65cf88868a9f 0x19a255ac3430f15)) (q (w 0xec55b4acb9fce 0xee15482e905ce 0x220250cca191501 0x1afc3564ab79752) (w 0x14d40be4ae39102 0x11042fc8f2e8a6b 0xbb2572c2810686 0x2f8a58fc2e91cb2)))) (q (q (q (w 0x2cee47288430b8e 0x2cf65718cdb006d 0x2d262e3839b1d61 0x17520f8c2a903e1) (w 0x1fc410c826b12be 0x10cc228873b0fea 0x289c34486af09de 0x8660f88829106e)) (q (w 0x8622eacfa51e41 0x86618d82a90cda 0x1fec3fa84f30d9d 0x17a4748445188a2) (w 0x17a6536888089e7 0x11dc1bc85351391 0x20a4614876908d6 0x1cb45728bc70e16))) (q (q (w 0x354418e85f90bee 0x19b42e388150882 0x21cc43e88830502 0x199464180b910f6) (w 0x17a401b86550cce 0xefc59e828f1112 0x2e642a88811822 0x5a439481d30295)) (q (w 0x171c5af8a951052 0xc6c3c580bf0cda 0x17dc0e38ea88a6b 0x24cc4f390331506) (w 0x1d8441488370156 0x23340f883b70ebe 0x1e2c29a88b10502 0x2e443a82a90636)))))))) (q (q (q (q (q (q (q (w 0x19b401b85e91822 0x2cf4440828f1112 0x2e5a05cc3bf10aa 0x2e443c40ab8156) (w 0x171c5a840b995c6 0x32147c66d0736 0x276c70480d71c36 0x294443a4535895a)) (q (w 0x1b3e18f8e108bd3 0x13ce279810d1d21 0x3864006804102c5 0x44c60789691e1e) (w 0x14d447f41638302 0x1a2c68384f90a06 0xaa416586e11052 0xc4405f816310ea))) (q (q (w 0x3a0408983890296 0x304c01b88710302 0x13ca0b1c66d0172 0x1c2e0c08113181e) (w 0xba418b8d270155 0x1b843ec8d3f05ce 0x9e4154880f0e52 0x30cc43a88291046)) (q (w 0xdf427c8f631502 0xb8c44a89cb0a6a 0x224c2e3847320da 0xcdc385889f1116) (w 0x304c1df8c830caa 0x14d2055c0b9006e 0x11cc619889509f2 0x227c44985c705c6)))) (q (q (q (w 0x58c134870b0caa 0x2e46098c830156 0x58e60988868157 0x220c05585310171) (w 0x44c60740ab9822 0x1c2e6ee888886fb 0x21fc6ee80ab1111 0x1e2e29580b88157)) (q (w 0x21fa055c8790156 0x2ac42a478b8f16 0x1fc61108fdc8157 0x1fd60cd85c71de5) (w 0x225a10cc3430431 0xb5c43a47fb96ea 0x222e1a1803685af 0x5fc0378d311b35))) (q (q (w 0x294629f8f94912f 0x19fc05583690172 0x1b363c586cd0f16 0x22223c5cc111105) (w 0x216c7bd46cd8d9a 0x257c28580c5019a 0xd0c154819b03c6 0x23de47b815090b7)) (q (w 0x29b6454839b1155 0x2b8e366891d110d 0xb7247bc05311ed 0x2cbc0c987651fc6) (w 0xe6c29888f70a16 0x21d443e83430502 0x2ac3c580b9006e 0x21f41cd885a8a17))))) (q (q (q (q (w 0xdc140850b10b7 0x1e2c57180ab0172 0x142e43d83bf10e6 0x146c2898d110845) (w 0x142e366850b0a6a 0x144e2568e1b1449 0x36c43a885b10f5 0x2e4285803709e6)) (q (w 0x2b8c05582810f16 0x142c28983bf10e6 0x2f8442a86cd1fa2 0x1f340e640ab8caa) (w 0x7366b18b968173 0x24f417490a11711 0x1d7c3b0893312b6 0x13ce1a1866d06e6))) (q (q (w 0x1be43948c931e49 0x187c3d9875f103a 0x12841a180fb1bfe 0xffe07d83fe8a17) (w 0x144e1a188351359 0x238442182831f2d 0x200c81988a711ca 0x19b437c86ff12b6)) (q (w 0x24f454088828a37 0x2640f44535905e 0x221a2cec59d08be 0x14d633690330a6a) (w 0x14d4448853911b9 0xb7c27c854d0eae 0x3914481461f8bde 0x3ae2366c8af11da)))) (q (q (q (w 0x155e67380e10aae 0x301241ace25001a 0x169c1df80ab0a56 0x367c3288dc090b7) (w 0x216e42d888091ef 0x1c9476549ad9d16 0x19544d6866695c7 0x26b41f3885a935b)) (q (w 0x352a1f3cac9106a 0x23944218bc30506 0x21fc07d8513114e 0xc540e647bf8f7e) (w 0x403c6838281171a 0x21ec44388731106 0x1c8c49e8ccb0686 0x20dc41787690e52))) (q (q (w 0x3ec2f041cd8686 0x168c5b881e8906b 0x24143de890883d3 0x1d3c2438ae28f7b) (w 0x6fc02482ed08be 0x73435785ef0b46 0xf9433681310686 0x2a744bf45a381f6)) (q (w 0x238446c88e51a0e 0x1ef63de88dc90b7 0x14dc443828109e5 0x216c4d6c0fb0a66) (w 0x19e242dc8730f7a 0x108c44385f9084a 0xd0c0e685a30d5e 0x19e643f866d10f2)))))) (q (q (q (q (q (w 0x12bc256885b10e6 0x1b54443485b8c9a 0xc5435785330a6e 0x21fc43c8343039a) (w 0x19e46158da70452 0x21e20e6c66d0622 0x3e6c0e687bd135a 0x222433386650d7e)) (q (w 0x2ac1df8b9f19c6 0x107c2128655006e 0x216c2698873077a 0x155c00688f7017e) (w 0x338c33288890d7e 0x38941f38b9f1822 0xefc05580370caa 0x35120e6cc8310ea))) (q (q (w 0x21c21dec4cd09a2 0x168c29c859314f6 0x21fc211887907ca 0x19540708a45001a) (w 0xf9e44480ab006e 0xef41f3812909ad 0x36842a585150a1e 0xefc5cf851710e6)) (q (w 0x4a632a86670622 0x135c1dec65118d9 0xf9e6d0800d169a 0x370220fc4ad1315) (w 0x133e0038651099e 0x2364013851b12fd 0x117430f85350086 0x15342a584f90bde)))) (q (q (q (w 0x2fc28785150846 0x5ac50f8878804f 0x9c22f80930136 0xf943de84cf1b3e) (w 0x13e400384231c82 0x21cc2a585150a1e 0x2ac1df85171112 0x9e0948b9f006e)) (q (w 0x24e4708b3b11b1 0x214429984f3110d 0x3512049c0fb0126 0x116c2ce80991552) (w 0x1fb41df803705be 0x940158093014e 0x2ac01b84d70726 0x11146d0800d01c2))) (q (q (w 0xf9c5b88aa88127 0x3407083bf003e 0x3d8200fcb9f1b42 0x195400f845b0132) (w 0x108c1df803705be 0x19540f483bc803f 0x266326803705be 0xd8c0b58a1f1149)) (q (w 0x26422d83e716e2 0x187c049864d003e 0x108c20f87bd025a 0x4a4013800d01c2) (w 0xdc16f8da110e6 0xefc27c80ab0262 0x152c28a850f173e 0x7e28b88890a9a))))) (q (q (q (q (w 0x2f3c700822509e9 0x1954006806b0572 0x169c2b1803705be 0x64c0b587be804f) (w 0xa8c7ec808f04b6 0x158c5c080ab006e 0x2292035c6550b4e 0x21fc1ff816b0a26)) (q (w 0x6d42bf8247013e 0x1340df875700d6 0x2e041f2864708ba 0x196c01381e51eca) (w 0x10d452c84cd0d6e 0x153400f85630b4e 0xdc16f86550a96 0x143c5cf83bf0156))) (q (q (w 0x30ca00fc5170a2a 0x239442185c7158e 0x20d4426402791c2 0x370c443406b920a) (w 0x9c1a1885100d6 0x23a049c461090e 0x23e052809f0476 0x23944218477004d)) (q (w 0x3a5443f402791b2 0x249c49e8803110e 0x1ac4db87610eca 0x9c1a1853510a2) (w 0x1ae29c8870804f 0x5a4013818710fe 0xdc43980930ab2 0x22245cf83bf0156)))) (q (q (q (w 0x7c28b84f91bb6 0x145428784231a22 0x240a00fc65519e2 0x7c4404027980a) (w 0x26600e88728127 0x2ac6088e170126 0x320c0e6801f077e 0x204c444401f90ea)) (q (w 0x23e4476890f1216 0x22dc17188b48127 0x7445488ab1162 0x3d1c516409b89b6) (w 0x18ec252874b0e42 0xe6c01b809313ae 0x354405588ed00ce 0x23e42d3890b0b8e))) (q (q (w 0x24e48782811112 0x110404985f9186d 0x237c44482810686 0x23e4457890f1216) (w 0xefc05586550136 0x1a42049c0370b4e 0x13bc39540a58502 0x242c46f80a519de)) (q (w 0x23e445788ed121e 0x169c1df80ab0132 0x24e049867f09b6 0x1b044018fa30345) (w 0x2b743b48989124e 0x1f343e187c70c32 0x29b40bc8c5308e6 0x229c45488ab116a))))))) (q (q (q (q (q (q (w 0x34744db4099915e 0x1da4394898905d2 0x1dcc3c487810c76 0xd0c033839b19de) (w 0x4cc0e38f56814b 0x1d6a094c4cb1972 0x65c6b18b1f01d2 0xe6c3d387290e46)) (q (w 0x4b61a1828100ce 0x2aac65c81290875 0x2942358465025a 0x237c1cd82810686) (w 0x7447c88ed121e 0x26626d88750132 0x76485801d1161 0x320c32a80930131))) (q (q (w 0x169c26d801d003e 0x2ac43a83bf006e 0x71c2328610803b 0x4fc5c68cef157a) (w 0x1e8c38187230f0a 0xa04033839b0f4e 0x22b47f488888127 0x22a445588b1116a)) (q (w 0xf644704099915e 0x502052c5031fd2 0x24540bc8aab1646 0x128428180a511ca) (w 0x19c07d80011112 0x50459786fe814b 0x236c47f88fb02f2 0x29607d8067014a)))) (q (q (q (w 0xce418e89450171 0x5e40008889190e 0x236447788f311d2 0x2162052c0fb014a) (w 0x242c46f8cf70736 0x29447c88ed121e 0xdc00e80270132 0x320c43a83bf0156)) (q (w 0x204a00ec5a7003e 0xf0c1e48ab12092 0xe6c06480c31262 0x296250806719ee) (w 0x106c7dc83031f65 0x27dc2358723104e 0x412426187730f4e 0x426c65f8ab10e26))) (q (q (w 0x2e603380c90186 0xf2405c8b2512fd 0x128403389310786 0x1d9c4138f248173) (w 0x2ac07d8bd7188a 0x1d447924129806e 0xdc05580fb0ece 0x37fc2998dbe825b)) (q (w 0x1284055803714f2 0x5ac413812c82d7 0x2e456981290186 0x320c05288e10502) (w 0x401b88890156 0x11fc6c740a58b4e 0x2ac48248aab0f4e 0x30c49883c30792))))) (q (q (q (q (w 0x245467b839b0192 0x222425080a511ca 0x7429f85a70002 0x2ac033803701f6) (w 0x41340e38344814b 0x1ca41a18d328173 0x22f2094c0370156 0x1f7c40488291d2a)) (q (w 0x2ac14080b90252 0x2bf46b140b9806e 0xa0405580b91a4e 0xd0c58f40b98b8e) (w 0x24cc392831d1ac6 0x1bec37c86ff1d62 0xdc07d80b912fe 0x2e62e382810156))) (q (q (w 0x1bec380893d0259 0x37fc1f8861c825b 0x4a425487b31012 0xdc055828101a6) (w 0x1ae2069c39f0b8e 0x4b44bf80d3038e 0xdc07d80b9073e 0x23fc19488fb0156)) (q (w 0x169c00f80a511b6 0x324c5958d62814b 0xc743a68b1e8173 0x2e41a188151062) (w 0x23a414080011112 0x29446c88ef11e6 0x2ac00f8c8301f6 0x1842052c5a7006e)))) (q (q (q (w 0xfec0a18e5d089e 0x71c52686fd1006 0xde46c287630eca 0x11840b4828100ce) (w 0x15ba05cc5510aaa 0x17dc2358ae5127a 0xd0c2e384411a7a 0x2e2069c2810736)) (q (w 0x3a404940b98686 0xf8424f84e50986 0x2e427c8d910cb6 0x34c44486b30fd2) (w 0x2ac01b86550b0e 0x21fc44188870736 0x24e2d3887d10f6 0x21e205cc5c716f5))) (q (q (w 0x7c64180a50126 0x41041fb401d803a 0x24e3ff878108ca 0x2b241df801d10e5) (w 0xf840268df0803b 0x2ac04d8880809b 0x1afc608832f077e 0x2e204dc6550cca)) (q (w 0x32406186cd105a 0x33dc1cd84a10a6e 0x23b448588f9121e 0x222401380990a56) (w 0x304433286bf0136 0xdc32a801d065e 0x320c43a83bf0156 0x1fea00ececf003e)))))) (q (q (q (q (q (w 0x1d0200fc5a70ac6 0x2a846658b371a82 0x1da439487031aaa 0xc445e940278686) (w 0x249c5a48a752116 0x140c14740998736 0x29644f88a10137 0x362204dc09b110d)) (q (w 0x266c07684691a2e 0x2e61cd8c8f1922 0xda069cef916b5 0x1cba094c5ef186a) (w 0x3dc14d8f3904e2 0x26dc189814301da 0x126446e81791c1a 0x34fc33b82311e66))) (q (q (w 0x1c043af892d1606 0x1d2c3a8893313ce 0x241406580370552 0x4b6055801d03ae) (w 0x1bf43e48ee50d3d 0x1d8c3b3852d1312 0x1b4c12589b70ec2 0x28b466580f71e4e)) (q (w 0x23740bc83431c0a 0x34fc33b8f330932 0x32c15485871606 0x740eb8905006e) (w 0x7d44bd416b8156 0x26dc0a183191a4a 0xd0c51683750626 0x25f20d1c2a902f2)))) (q (q (q (w 0x1fe20e6c24b04a6 0x18ac296877d085e 0x1f243af8733151e 0xc4c18c82730f0a) (w 0x28bc3a787511266 0x11cc1548a831466 0xc4c4bd41e582f2 0x1d7c8488e0b06ea)) (q (w 0x1d4449989e70e02 0x2bcc33b41e98e96 0x2ac468b81f596a6 0x24ec6c480ed01ee) (w 0x32c05c85010552 0x7d602e81f4844b 0x172c0cf86070c29 0x8c63c7872f0bee))) (q (q (w 0x1c0402b87511021 0x1c6414d8b7716da 0xd341a881f50462 0x2e428084fb044a) (w 0x89623980cb0552 0x204425286530e95 0x8c638c829b1562 0x3d3a078c0f113d5)) (q (w 0x3fdc14d82310df6 0xd341a88aa30e5e 0x8c60cf80cb0552 0x15c4aa8a7307f9) (w 0x3c14644423b81ee 0x26244938feb0a5a 0x1e0c10242478e96 0x29bc09b8f2707fa))))) (q (q (q (q (w 0x8ec1238ccb05d2 0x3c411284730462 0x3c40d082a90196 0x238454388e501e3) (w 0x4de06583ef0552 0x2e40fa85011b71 0x5e406583431276 0x1d9c31540b98552)) (q (w 0xa6c68b8b530e02 0x89607681791b12 0x89428083951335 0x24ec05c891508e6) (w 0x89606581790686 0x4c4112818d026d 0x29b4078413787de 0x32c15488b51162))) (q (q (w 0x3c61f7813706d2 0x26240a185430995 0x400c3c487810e06 0x63623980670196) (w 0x4fa112cb311169 0x3c9a118c7510e02 0x8ee7028ccb01ee 0x8ea0fac0c703e9)) (q (w 0xbaa0e6c1cd03d2 0x279c4998d3f0266 0xaa45aa87210e3e 0xe5c3c741e980ce) (w 0x2afc8018ab10477 0x1d0c3c285250a5a 0xaa407681331a7e 0xd8469f424788e6)))) (q (q (q (w 0x9c61898a8c84b7 0x2fc26a8d11168d 0x7a40e3824704b6 0x21cc716887b00ce) (w 0x221c1df86b5095a 0xdc1548b0b10fe 0x2474055801d03ae 0x91e32a8d34838f)) (q (w 0x7d40f283d50399 0x7361a182a908e6 0x7340f2cc8310f5 0x71c32a8587110e) (w 0x75c48e887f095a 0x21e401b80ab003a 0x1ab20e3c87d048e 0x71e3c581c7130e))) (q (q (w 0x256c38087610345 0x5ac39e874513ce 0x2e449d812d01ee 0x32c2c381790686) (w 0xdc6088905038e 0x2e6055801d03ae 0xefc35a8e2d0255 0x2ac098801d03ae)) (q (w 0x2372095c1c70976 0x30440eb812b0172 0x2b4c1d08db88173 0x4b60078cd88257) (w 0x327c6c485011335 0x4ac096829b0da6 0x2c1406588ef1126 0x24ec07b80ed0a4a))))))))) (q (q (q (q (q (q (q (q (w 0x98a095c1790686 0x2e460884bb123a 0x5e41a1893b01d2 0x71c01b801d0156) (w 0x4b409588f2825b 0xdc2c38369026e 0x12ec48e867f003a 0x2e460880ab038e)) (q (w 0xbac49a859e8257 0xaa43978b970536 0x4de6dc859e825b 0x26f40b5c7450e02) (w 0xe741ca81368347 0x3fbc5684137831a 0x2624499878505fe 0x4dc37d86f90dfe))) (q (q (w 0x6341ce83950346 0x4dc0b5892c826f 0x3c40c6839d072a 0x19542c3887b077e) (w 0x247433f8037003a 0x304405581c70976 0x89205cc12b0172 0x2e44798915077e)) (q (w 0x2474055801d1906 0x1acc4408c11038e 0x3c644480b98d5a 0x4ae3368ec31c09) (w 0x1a3a09bc3431c69 0x16c12d416b8a0a 0x32f446c418d818e 0x196c65a8eae8347)))) (q (q (q (w 0xe5475041c7895a 0x2e54265852d09e2 0x1d144ad89f70d5e 0x2abc0c982cd0e7a) (w 0x17bc64b831f0cda 0xaa42b185a71bb2 0x236428180cb006e 0x740558fad1906)) (q (w 0x14941a88f4c839b 0x19b429686af0d0e 0x75e01b8dc50bde 0x1e3c750829b12a9) (w 0x1a1c31e85d10946 0x209c394866d0a5a 0x67c154867713ee 0x37e43d386e1137a))) (q (q (w 0x75c2ae85030196 0x27dc413879d12b6 0x24b418b89bd033e 0x23646fc87a70dc2) (w 0x140c0658c831f5a 0x16b400e80370156 0x3eb40e688e104f6 0x7405581310976)) (q (w 0xbb20e6c0f11906 0x1e3c369829b1c16 0x15b427e86950836 0x19b454a816b0d16) (w 0x2a2c64188e903ea 0x5e418d8a8d0182 0x1d7c49980370552 0x1bf45268761127a))))) (q (q (q (q (w 0x740558e8f0ec6 0x287a0b5c8fb1116 0x2a3405f89db09f2 0xc6c608816b1116) (w 0xaa40e6887902f2 0x7407880ab006e 0x736033825a82d7 0x3f4a0ebcff910e5)) (q (w 0x376c21a804d0fe2 0x19542b185a71bb2 0x7415f803705be 0x1361df8c130172) (w 0x8960268c831f35 0x13e443d81d71105 0x1340b182251c12 0x320c05584ad077e))) (q (q (w 0x66c2cb404d81e2 0x23a445480cb0a06 0x2cc443e41638b8e 0x896055801d03af) (w 0x2ac00e81631979 0x220c11281639906 0x22d2112c0f1009a 0x89445582e31826)) (q (w 0x3c432a888302c6 0x1cba0b1c3bf009a 0x2944494225863e 0x3b42052c87d1136) (w 0x21c2111c223123e 0x50c0798063030a 0x3ce1b48169027a 0x7415f80310afd)))) (q (q (q (w 0xc62d385631906 0x20a2123c04d10f9 0x2abc34381931c7a 0xaa4018866d0b8a) (w 0x37642d38563006e 0x140c00e80ab0196 0x3c40f782470063 0xe22123c163009a)) (q (w 0x99474b870101e6 0x2e14166841d0e8a 0x325c0d881930622 0x140c018866d155e) (w 0x2e401b82a90196 0x320c026801d01e2 0x37642d385630156 0x3ce026887d02c6))) (q (q (w 0x1af42b480311155 0x3c432a824701e6 0x5ac43d8163009a 0x320c17840319906) (w 0x18bc2a7801d0156 0x22040e3887c809b 0x1144819404d809a 0x19b42838e852052)) (q (w 0x27dc414888b0996 0x1d143708761105e 0xe6c4968ff70e7a 0x71c43e8b0f107e) (w 0x21ec43c88830636 0xdc15482bf0b0e 0x222400e8c830156 0x136440804d0172)))))) (q (q (q (q (q (w 0x183c3b088291db1 0x141c27f89e70dc2 0xd0c336831b125a 0xc4608804c81e3) (w 0x25e4701403190fe 0xfc371404d8d12 0x15c0a0873f0df2 0x93c39840f381ee)) (q (w 0x335480486150c3a 0x1d3c4f3893d1006 0x1b3a0b1c5c70e96 0x3ec407881f1a92) (w 0x3ac20b5c2a903ea 0x20443a5816307ea 0x15c69786d10e2e 0x7d42e38141027a))) (q (q (w 0x19bc77741b18552 0x33545af83970c66 0x1be44f3893d1d62 0x6c20e3c5c70df6) (w 0x3ec0e3813d0182 0x9444bd41b182d6 0x4f437c893305d6 0xaa400180c11272)) (q (w 0x3c142328a468007 0xf2484280f309c2 0xbac12890071e4e 0x24f4499892f1cf2) (w 0x3ec37d86f9124e 0x5ac15481f50b8e 0x58c4938c0a81e7 0x1b4438b88110e96)))) (q (q (q (w 0x4f402b82c71a5e 0xc5c00180f30282 0x7d40b581b1063e 0xc407d82a90b0e) (w 0x171c00e80370156 0x14ac018400383ca 0x58e60888b081e7 0x380c094831f0e59)) (q (w 0x1bec37c89e712b6 0x204438b8d2f027a 0x9443c8859b0066 0x161c73c82eb037e) (w 0x320c00e82a90caa 0x2ac01880fb09b6 0xce2b185ad006e 0xc6c44083d310f1))) (q (q (w 0x17ac2bf4129803a 0x29941148193003e 0x15c06081291e76 0x279c3808141027a) (w 0xaa4019874b0ea2 0x182c01b80fb0172 0x16b4055803103ca 0x7400180f302c6)) (q (w 0x4dc470401f8ac6 0x3ec00e82a907a6 0xce01b80ab0062 0x238435f821f1fc9) (w 0x242c01983110636 0x740798163003e 0x55200fc0310006 0x1ec425480af02be))))) (q (q (q (q (w 0x2e943838a570332 0x70473c872f0e62 0xaa407d893305d6 0x148c25385088067) (w 0x1b4436987b70ac2 0x1a2c2e680c11562 0x24ac80489830332 0xcc18b82770ce2)) (q (w 0x24cc3e683411166 0x1be438189e7127a 0x7c03381410df6 0xaa42c3800303ca) (w 0xdc055803101f6 0x1b6c3b64003803a 0xd0451c8fb8803f 0x21ca019c279032a))) (q (q (w 0x2e5a057cac90b5a 0x6340e683170182 0x2bc40781e90066 0xc407d82a90f16) (w 0xc00e80370156 0xe05c888903ca 0x7618f90af0d11 0xc56485a9110d)) (q (w 0xc678c88768007 0x2144358c5b109d 0x25746834033810e 0x2184794885c806f) (w 0xb2c260868c8157 0x2be4f3893d1d62 0x2f1c081904112d5 0x1a3481c8fb30a0e)))) (q (q (q (w 0x17b46f640b98b8e 0x2a44504825d0442 0x1eea079c4911526 0x8ac80c41298686) (w 0x3dc46fd86170ef6 0x256c3ec8803134e 0x2074411882518e6 0xdac2af8a8112c6)) (q (w 0x4de33685c70be2 0x11344d387792091 0x1afc0c7848482ab 0x11841c9892882bf) (w 0x58e0438bdb0822 0x137429986dd1cd5 0x2f1462481bf0abe 0x20bc493836b079a))) (q (q (w 0x17c481988331006 0x636432816b8cda 0x2dc50886030845 0x2de44486b30a2e) (w 0x21a20d8c6b30cd1 0x21d405a8ef9031a 0xc43585c11f8a 0x17040d888890156)) (q (w 0xf040b140ab90f6 0x17c42af85c71fc2 0x58c018888282c7 0x220a018c8890b82) (w 0x3f1443a80b502c6 0x222443d85c10062 0x58e00188848063 0x17040d880ab0062))))))) (q (q (q (q (q (q (w 0x313443c403190f6 0x23720c6c87b0157 0xc40c641b1802e 0xc475588868063) (w 0x3abc2878d2a8063 0x70606c8816831b 0x171c49e8dc7015d 0x154c0f98414815f)) (q (w 0x227442781870926 0x3b4c30a40338066 0xcc2f88fe11a9e 0x31c457d88230fb2) (w 0x32c2e38b5f18b6 0x1d8472587ff0cda 0x30bc72540338636 0x3f1446841c78692))) (q (q (w 0x139a0e6c913122a 0x154a0f2c4b5023a 0x7a6249818707ba 0x114c0d280130139) (w 0x3c0420d87110892 0x1bac399872f059e 0xcf41a389e7127a 0x1d843b285cf0b9a)) (q (w 0xa1462d843f1346 0x223c0f4884102ea 0x32c0f78fc5038e 0x2ad4469409d8636) (w 0xc6c0658003013a 0x380c0788a1a813b 0x19b4065809d11aa 0x74c273409d8636)))) (q (q (q (w 0x1cf424f86571266 0xf47018e2b1212 0x246446a855f0552 0xc6c33680cb0006) (w 0xf643d8031013a 0xf45af893d0065 0x21ec2e08003013a 0xce18d866d0062)) (q (w 0xca01ec193155d 0x21ec4448f291d56 0x198432b8ec88067 0x21ec2e080330d66) (w 0x328c1a98a528067 0x21ec01980aa813b 0x3f841b581548067 0x24242af81370be2))) (q (q (w 0x6c400b8905120e 0x3be475587a51112 0xc0198875016a 0x3252019c87b189a) (w 0x1acc33040ab8686 0xce019887c816b 0x12b474583ab0319 0x334478a852882ab)) (q (w 0x23544698f2b111e 0x63679485c10006 0x6340d2ce5110fd 0x20a43b487291c96) (w 0x554098831b13ba 0xf042408c4d0cfe 0x1454287842308b6 0x3134018887910ea))))) (q (q (q (q (w 0x8520c6c03310f6 0x8fc04781ed054a 0x2d340e0840116e2 0x252c4e8800d09ae) (w 0x31342e08003031a 0xf6c240867f1e52 0x143c211845b10f6 0x2602047c0330a2a)) (q (w 0x23e43d808f0a9a 0x69446a8c5b1081 0x289c41487690e52 0x23420c6c8790636) (w 0x69646a88d31b5e 0x23820d8d075143d 0x6c447188e51b5e 0xae44e78311034a))) (q (q (w 0x3a6c006818d10ea 0x12744f1808500ea 0x170400184130816 0x320c6c4f91e52) (w 0x23c25884cd1d6e 0x108c240818d07b6 0xc462685150a1e 0x21ec2e0803302aa)) (q (w 0x210414284b8811f 0x41d451088d511a6 0x21e405f831b039a 0x12c443a84d51bce) (w 0x21403a800d1c4a 0x302458c407f80fe 0x5ac4414085875e 0x21dc442887f110e)))) (q (q (q (w 0x21443c85c10006 0x554794800300fe 0xc40478c4d0b82 0x260203fc87b0066) (w 0x2dc43d807f0d76 0x21fa019c87b0066 0x21f42d78f7f1732 0x3be42e08aca80ff)) (q (w 0x11bc733408f91b6 0x171c5b28963103a 0x2de336855f0be2 0x5ae4c086b51111) (w 0x325c18f831715c1 0x5ac33685030b8e 0x240a0b5c55f066a 0xcc0b58b9918fe))) (q (q (w 0x23c65e89810b82 0x38ec25e8d4e82d7 0x157c33685c71502 0x1f8c444893d124e) (w 0x260435a8cbd02d6 0xa7c427416b811e 0x1f241668ed10326 0x2d9441488270dc2)) (q (w 0x243448d866d0a06 0xcc00182a902d6 0x260435a8cbd0b82 0x2da0b5c0cb011e) (w 0x14ac78f818d8a5a 0x1ad44448cbd0a06 0x69473e88ce834b 0x26042e0803302d6)))))) (q (q (q (q (q (w 0x5c481416b811e 0x14ac0c68906834b 0x3be444481a50a06 0x32f4019800302d6) (w 0x5ae04789810d6a 0x14142a089c3195d 0x171c2af852d016e 0x5ac06988f8816f)) (q (w 0x5ae03f88830066 0x241c05bc5f1016d 0x2e6465e80031df2 0x1fc44188891302) (w 0x63604789810d6a 0x185c0c982691e69 0x20cc49388031bf6 0x6fc5f641a5905e))) (q (q (w 0x170479a821304d2 0x3fc410a41b1810e 0x14343ea826913fa 0x21c0d881931bf6) (w 0x242c43385f10b8e 0x1704001890d1222 0x7040c680d28383 0x23c65e898102d6)) (q (w 0x143203fc03300fe 0x23e13e85cb033e 0x16dc26b86430ccd 0x195c5d940d3875e) (w 0x6366f48e8a82d7 0x7060da832d05a9 0x25a408980771745 0x259443a41cd80de)))) (q (q (q (w 0xe8c0d08eec83d3 0x7b60898e1e8343 0x31aa0f9cc6d10e9 0xebc58341f587ae) (w 0x348c5f488c08427 0xc6c36c42158232 0x8861208874843f 0xb2a114c2b910e9)) (q (w 0xdec1268699117e 0xc6c50f422b86ea 0x91e57f88748483 0x21d207fc0ff1b65) (w 0xb5443a41a98352 0x94616c8874849b 0x21d212dc92110e9 0xcb443a425d864e))) (q (q (w 0x37e06f887484c7 0x21d2132c2db10e9 0xafc071427b85ba 0x35606a887481c7) (w 0x21d206cc0d910e9 0x38443a40db81b6 0x6b60d6887481c3 0x21d214fc2b510e9)) (q (w 0xadc43a42a385a2 0x6be0d78874854b 0x21d20dac1b510e9 0xafc0dc41b7836e) (w 0xad616988748373 0x21d215bc33310e9 0x29dc43a42b9959e 0xb465348874858f))))) (q (q (q (q (w 0x21d2169cc2710e9 0xcac43a42d59862 0xb6e625887485b3 0x21d216ecc4310e9) (w 0x310443a42e997e6 0xbc65c9887485db 0x21d217fcc2b10e9 0x359c43a4327901a)) (q (w 0xcb66d088748657 0x21d2197cccd10e9 0x351c43a433389d6 0xd064e888748673) (w 0x21d204ac09510e9 0xc9443a434598ce 0x70e0e18874864b 0x21d205ec0bd10e9))) (q (q (w 0x12fc43a436192b2 0xe26736887486c7 0x21d21cbcec710e9 0x3c3c43a418b8316) (w 0xef669888748757 0x21d21dfcfb710e9 0x2f5443a43c3911a 0xf4e15f90708793)) (q (w 0x21d21ebc2bf0b69 0xafc83f42998532 0xf6e847887487b3 0x21d21eec9b310e9) (w 0x337443a43e18896 0xa36146887487cb 0x21d21f3c7a910e9 0x1a8443a43f59806)))) (q (q (q (w 0xa7614e887487ff 0x21d2200c2bf1401 0x273c43a44139872 0x10d656c8874883f) (w 0x6f221dca2310e9 0xafc42541bd857e 0x110615f8d3a887f 0x21d2225cb3f10e9)) (q (w 0xc0443a444f9426 0x11467be88748603 0x21d2229ce7b10e9 0xa4443a407d80fa) (w 0xd761ae88748523 0x21d222ecfb510e9 0x334c43a41b38366 0x11de15f8d6488bf))) (q (q (w 0x21d223fc89710e9 0x70443a40998132 0x84e15f82128383 0x4c263863b1605) (w 0xc47e42bf802a 0x121e07b902c8903 0x12662af85f1134d 0x4141a5834f0e61)) (q (w 0x1600286d10dee 0x3fb2082cb111915 0xd2e15482eb0dde 0xd3e26286370b19) (w 0x4e2118c23105d5 0x140c01e449f8d7e 0x132201ec0cb137a 0xd341a544a7818e)))))))) (q (q (q (q (q (q (w 0xd2e0cc819514de 0x1d0c49987251b32 0x9cc51744a98e7a 0x1da431544b5839e) (w 0x1741cc8104897b 0x30d45da89c9018e 0xaa4499895b1996 0x1762f885250a5a)) (q (w 0x314c30a8fa71d3d 0x1d7c3e087fd06ea 0x25f413e852d00ba 0xd0c2f88179096a) (w 0x7aa02ec2a908e6 0x53c17c8bef040e 0x81e107885c820b 0xe662408001120d))) (q (q (w 0x18d416589790171 0x1ffc3f182c9033e 0xe205cc31b015e 0x1bc438c813b1dfe) (w 0x1b84495846d0e5e 0x2e40268ca91052 0x32c2e3837b04e6 0x1d84164819f0abe)) (q (w 0xc6c05787e30df6 0x10ec3268e208073 0x102c20a80470682 0x3dac175404d8826) (w 0x2e618a8eba815f 0x4ee5cb87530da1 0x393425884411f51 0x340a042cde7010a)))) (q (q (q (w 0x38fc00642c99f9a 0x11b63368f768877 0x27f4173863919c1 0x12d6000888885cf) (w 0x94225fc58f04a1 0x3c2c75044c78c8a 0x7243f182790fca 0x17c4336904f17d6)) (q (w 0x1b02264c5330a6e 0x262452144cd8336 0x16cc2be44cf93ce 0x6e2268c3ad0bba) (w 0x15f426b802d0486 0x6e6320864318ee 0x3dba121c3431ea5 0x131c33244d58502))) (q (q (w 0x251c6bb8518898f 0x9f4232846b12b6 0x91449487d504e6 0x17c42af839b0612) (w 0xcdc70a8ca889c3 0x6fc17c82f3053e 0x17c4336836b1892 0xdc7b842f38b8e)) (q (w 0x18d46799020806f 0x13c61a187e509d7 0x1d3c3f287e72041 0xd0c54185f109e7) (w 0x7241a187e489eb 0x131c321857a8a13 0x171c2818b008a1f 0x3da440c81508a27))))) (q (q (q (q (w 0x146e3ed907a8a33 0x752289c513016d 0xc6c50b41d58d7a 0x29c400c83a48a47) (w 0x22a1d2c2a91a7e 0x131c19380230b6e 0x191433481511b62 0x13cc7b643278cca)) (q (w 0x32247a044f38392 0xa760c4829c8a53 0xebc29ac5b70829 0x147a2a0ce4f124a) (w 0x16dc109454b886e 0x12bc2a08a050a96 0x364c21c85ea8427 0xebc574898f0356))) (q (q (w 0x84c2a084af0c9a 0x18e42fa87d28357 0xb3c16581950332 0x10e613790948427) (w 0x193420885e30d4d 0x24941d781ab0b6e 0x6ae72784af0a82 0x34e0d580df01a5)) (q (w 0x302428a8a051571 0x340398de7075e 0x6ae0698d211c9e 0x11545a38bf11795) (w 0x379c21b83af0806 0x34039869b01a6 0xebc0698d211c9e 0x393c00680730a6a)))) (q (q (q (w 0x11560698d21075e 0x3229ac9c10829 0x15060698d211c9e 0x177c4c0862707ad) (w 0xf5c0dc866687af 0x393c690853505a6 0x1cc208805101a6 0x15041d784550b66)) (q (w 0x263c310898080a3 0x19045e54073875e 0x3884010808900e6 0x12542418423095e) (w 0xebc208840b086e 0x2202039c5b300a2 0x188463d408982aa 0x8401684150b0a))) (q (q (w 0x291475f85b3075e 0x6e44d8402d9d7e 0xebc1f780330d76 0x1ac431440d38b66) (w 0x11640698da30bb6 0xc5ff83ed080a 0x16cc1d78073005a 0x1344402851e805b)) (q (w 0x258423b864d00ea 0x1c220843f1c42 0x16cc02883af005a 0x12c430080e2805b) (w 0xb426984d90c9a 0xb62d98051075e 0x1ce21184831f21 0xebc01684130019)))))) (q (q (q (q (q (w 0x1cc2458b1c80eb 0xf9c326833280e7 0xebc039807481a7 0x1ce2d9802d01a6) (w 0x1d62d986410ccd 0x6e64448d0f0a91 0x6e40b483911615 0x189431088551102)) (q (w 0x28fc2be82b50b8a 0x13e458e846100ea 0x25bc0068e2109a6 0x34c0398c09095e) (w 0x1441d7802d0826 0x37445c3402d8b66 0x1d665b861c80e7 0x32069cbbb0655))) (q (q (w 0x6e675f836301b2 0xae201fc03f1e79 0x8d41b941b5836a 0x185211ac27d0c2e) (w 0x32c01d42b588ca 0x5ac72b83ea8077 0x122435342d38cae 0xcae32484e30aa2)) (q (w 0x269a183c65f060d 0x1abc39686310eee 0x92c81043639aee 0x1084169424b9a26) (w 0x95465342d38006 0xf5e60e8f8286e7 0x162a132cacd04c9 0x195c05a43e78be2)))) (q (q (q (w 0x346c35240b58b6e 0x1642202c66b0c62 0xd2c4de44219ae6 0x3d4484088628697) (w 0x10fe1f384c4886f 0x1e8a09dc13b0e61 0x11066fc839b0a36 0x24cc4ad8a3114dd)) (q (w 0x1b4411b445586a2 0x256c040445995b6 0x2dfa040c5f113fa 0x2d1434544778042) (w 0xf6e1ed88728907 0x3cb2244c66f18f1 0xab40cc82130dbe 0xb2c16786390556))) (q (q (w 0x20e462c84788333 0x3b4363421390da 0x12565b188888917 0x12be4c4893d1245) (w 0x1c0c391882108b1 0x12f440444d18ed2 0x1bf43ae44d39cba 0x18ac3b087631312)) (q (w 0x1366576846f08ce 0x50c2c4821b0dfd 0xa0403388b91716 0x20ac357421b82f2) (w 0xd1403982208a37 0x85e10b887280e7 0x53a28fcab710fd 0x21ca29ac1171c8e))))) (q (q (q (q (w 0x194416b41af835e 0x35411482508a83 0x6ce13181b28a97 0x23c20dbc1b70601) (w 0x23bc001854f816e 0x15866078ef68aaf 0x60408989690756 0x62c33f8531014a)) (q (w 0x21fc28f8ef90a7e 0x62e32b9078814b 0x21fc385887f014a 0x29432b8efc814b) (w 0x46416e40a590fe 0xeac29a800c8ac7 0xc3e152830e8ad3 0x12c13381c1044d))) (q (q (w 0x18140ac8651061e 0x38fc6bc8e4909ca 0xc32b83e31cae 0x3408b837f070e) (w 0x272c1c286bd08be 0x170c4ea84e48097 0x117c00681170096 0xc63f8569070a)) (q (w 0x110a025c9cb0d7a 0xa40ab858f09ee 0x194415285c30bce 0x7cc0db83010c96) (w 0x6cc004800318fe 0xb5428e80db03da 0x272c35e8ddd141a 0x10741f5858e8013)))) (q (q (w 0x193c15185830bd6 0xe1403e82e90b86 0x1c0d98a0d0012 0x272c63f86bd0096) (w 0x21fc05280031bba 0x13a2004c51f0a7e 0x45c0a680470a82 0x11e04087fc8053)) (q (w 0x22025c64b05ad 0x41e443940a58a56 0x296052888082af 0xb5c15286bf13c9) (w 0x56613d80a5031e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,231),(2,1744443222983347055652775141621764),(4,106113140441140),(11,92914571714612),(14,114859316620756203868667949),(15,30226466282644251840389124),(19,8782592869083066629900508305031193),(20,74356870853012241870020660),(22,132506520821961),(23,70126147164364328548991125),(24,123706400112664),(25,15100878920),(27,4612194981816908103740),(28,20771479601470699758852753018302234649),(29,767548819398283230912360726549),(30,419266428303705335464614551135905145856025),(31,21460573363691889757585447),(35,1661890391819403302),(37,138001326964788),(38,70126147105815334437290036),(39,1842034374364053553),(40,125908377215129),(42,3726535069304258691113),(46,279805582297348167638721142809),(48,277329702366310821784260517913),(53,1294423),(54,3023159),(55,87421443252359),(57,64684541936372975169208372),(58,61147003104701658305468266212588126252),(60,8560226109437798129797),(62,968384431541919796),(63,954873633263124544),(64,1860048775423705126),(66,574473397533615127272243789877),(68,118211795820640),(71,34156213151735781605679149),(72,7932955723595909308551),(73,15348200035463169908804),(74,1153027618150424628),(75,905324141086974097),(76,126035128889805807785943092),(77,8855000160865853546569),(78,37783101291018821814181913),(80,8264852992934283845665),(81,11806479192864682352657),(82,123158255575092),(84,5111761501465225093724939937620132),(85,4611978782643293782038),(86,12544200348019135275027),(87,16624574910303846759841800),(88,8412580057467071143977),(89,720663361554112654),(90,1139536614907371721),(91,37783101291044113534861384),(92,1842040971433844782),(93,954863736451145863),(94,968358592548855860),(103,12581165902558564524052),(104,309513120224451282288920018948),(105,968378385771298868),(106,84122639949876),(108,117107988783156),(109,84122639835188),(111,117108257234996),(112,117107988668468),(113,684629066775560245),(114,126038375570805974517588009),(115,16980295893),(117,1787946096174227460),(120,309515236398312673870271127577),(121,42540407629094653273488819960527028425),(127,31133049917338539434254367),(129,34156250045217882449068076),(130,4990049712076604849407683971981462),(141,824246153117745284),(145,118211392823431),(148,100066161860671),(149,4612181450124217982998),(150,115708135135096561370970298714948842438660),(151,16980385846),(155,309519165776233375328805388353),(156,140753999012041),(157,49182916603560622927600243270150668292),(164,7933005262641651941521),(170,123709488275657),(171,16510656552),(172,869298092444385332),(173,65893504545896808691417230),(175,68009198485654813012713573),(176,10330320810210863775751),(177,102),(178,37783433282871452972195881),(181,14698602694),(185,86867928686625),(189,11806353092076122742801),(194,88521356869648),(197,15369691305),(198,1153045214095122592),(203,10920927390935567114248),(204,59489200073338491438781840408640299028),(208,30528992889942942473682949),(209,109958679560256),(210,7768660581177143586614182725607525),(212,95119098552372),(213,1031448024021803161),(214,92919806599220),(215,125905154768936),(216,497702978959822764238860771429),(218,1031427681043193908),(220,8449577176790337634356),(222,574473094121338893473657421877),(224,1031430429486719028),(225,77378632022200064992854032),(227,37783101291024319842082841),(230,968380033428299921),(233,1396198901975277621),(234,16174817449),(235,7821874390950945824793),(238,37782732329121247551463465),(240,132506252140713),(241,3726625148993387438100),(242,135254359924883),(243,1040432131183132807),(244,1153038613870747700),(248,130868618329269356340879401),(249,103366039478324),(250,968387732828315801),(251,16174997697),(252,1015895),(257,3209981195393813356548),(258,1657386790648406055),(259,450656117465984422183696670744),(260,15385071001762416369684),(263,3984960646211910934569),(265,911196410071675537309932265496),(266,1035946124077498521),(267,1044931881580167208),(268,37783064393032572460245033),(269,279805582297348167637781389332),(270,31133566511758590756855830),(271,4612100396326712680468),(272,104465886789684),(273,34155733486817281222803473),(274,14610384289870383587374),(276,12013690932),(277,53175367036407343559691659083895799828),(280,16624574865259053319356424),(282,111232981829720293580980269),(283,14906410399175761272864),(285,14610276219423587639365),(286,139101174472756),(288,4612100385330925314080),(289,4169428086949677555753),(290,4169450606049742061616),(291,103366375022644),(293,14094924821460748214319),(294,103366039732276),(296,97867541938228),(298,1612345298024652847),(300,12819341489),(301,1107989974219931700),(302,106115557187636),(305,106115557072948),(306,841856052795360005665344487476),(310,3800484175735572308009),(312,19647332230744382502076436),(315,1387177408666705956),(317,103365100077108),(325,33852284393686771224117264),(326,1139534413736124468),(327,4612194980716792684617),(328,1085473625820364852),(329,250085952787434856848778534932),(330,118211795673247),(331,26297272874431622913605638),(332,7084410009701508612148),(333,1787959290313760772),(334,1085491218207727668),(335,12282388532),(336,7261357683377394186456379252948996),(345,106113677393950),(346,13577312605488510787657),(347,139100905906228),(348,103366375276596),(349,58337681405931214582571153),(351,841892317138354110433968857093),(354,140752589553697),(355,9076622330418150146100),(356,4612194981816908152894),(360,100616321007668),(361,14698602696),(363,103366039601204),(364,139100905914420),(365,9076662876008936013876),(366,1107986125392363572),(369,609131483703406362285637804105),(370,124825649622825273462874167),(371,1022632168001088806074351689766),(374,1031422181135917108),(375,255041945254959779763485745174),(376,9445602264931716177972),(377,609121813219240698730718732353),(381,2892073),(382,886430054901723552358106718306),(383,124807187562548),(385,10773389486384832880644),(386,126035017979635242799349786),(387,108206793811245551428943975),(388,13134568225872584286281),(389,6267898465674821210152483473072181),(400,283760315320401964),(401,4575080794195117850668),(402,77379665039916024704958480),(403,77377451282005096542634036),(404,14228095063),(405,633901169286129554618282885335),(406,1026937826451808308),(407,968380035038961716),(408,12581143367518601535526),(409,959382182840803380),(410,13208377720165357772847),(412,106115556671540),(413,309514329408746014522569121817),(416,117107988676660),(418,104465886666804),(421,767615914781240316533848457241),(423,886467830881747137868582928404),(426,9076667379610442629286),(427,106115691282591),(428,8412616064269830922265),(430,8449478085501089120308),(431,105015642783903),(432,84122639843380),(433,63477898173745781884998598458960363564),(434,864796144500588702),(435,3209972179399069605907),(437,13245325257006199382081),(440,13245271187419505696800),(441,59485244978705468047328414006742827052),(443,14362312789),(446,968361891486441605),(448,7464233777429770628539699872514124),(452,990910129816936500),(459,1044952222545420340),(460,1139537163924963430),(466,7261984144513478249273217291558953),(467,14647165196274395291652),(468,6652877963395740726913522567528452),(469,968361891083739188),(475,2398346975800010866710),(477,15504023735),(478,720660062750679092),(479,135802303840308),(481,1031424930250530868),(484,1107986123714625588),(486,13208377720165559361615),(489,8264825944947502260245),(490,609131486839204220631637032985),(491,983027153281842940166491512838),(492,8855121764102300934165),(493,1031427681042202664),(494,135802303709236),(496,74659729681894429093560372),(498,9445764406615613972532),(499,13208976760489456230483),(500,30528513261094473681895444),(505,99136086609449551411879943),(506,693320777689943685545651806216),(511,1044961021926613044),(512,684630166488514613),(514,107603732989098573951705156),(516,436890949189484588),(519,767540355810700743991263117318),(521,117111142899764),(523,88520954478679),(524,122113314206227216940310560),(525,224306412503116),(527,117110606028852),(528,13208837091175975665687),(534,968389382095954055),(536,1010270297401675909507230244912),(538,1031430430359216180),(539,116558433525781),(540,13577312601638340780073),(541,1108003719927185540),(543,7261944511690882585574825632899092),(544,31133566511757490439618580),(549,1031441424602669108),(551,968374536339898420),(552,9076694401206528942132),(553,959367336950964276),(554,1860053720004730927),(555,1153054010859233440),(556,6491064339237534456891779808641030),(558,1139516821348810804),(566,945823972746265074029241401375),(570,12101501001654058950673),(571,968391031027474565),(572,13577312605487772336145),(574,7140240110045289796707033200984080),(575,716156463324733492),(576,14227914836),(577,114855812122189821278388245),(578,77378373619193386508279909),(579,10330424401798520537095),(580,1711436583985127484),(581,1751930493294796804),(583,123709689569425),(586,138552692973661),(588,886463599752058956056598528072),(589,16980386006),(590,1031441426616492230),(591,1108011417515663553),(595,11363433067675876794373),(596,765078076811692448469817278489),(597,3210116314930593546246),(599,15385147566806989971524),(601,267425577478387965482737369108),(602,8322211925),(603,9076816019291618295955),(604,4612194981816908087344),(606,130870389374335216179912736),(607,968382782542872628),(611,140748495421492),(612,309519165776170321084657623081),(614,126034243351505880654192681),(615,15384998935372755279892),(616,8782538393676266190182704407060498),(617,2292184661340684488582377582698528),(618,111225344832630635264221225),(620,153825908700827766292210273257325781524500),(622,1612349146651091027),(624,279807093676109726595594854462),(626,14430027926),(629,4538394494720771809318),(630,968389381894627487),(632,495452588222111782),(633,4058747601066272399401),(634,4169428067157797150758),(644,4501501006573352706089),(645,309511307094183467151689850905),(646,34156213174254881670037540),(647,77380366196364504288362548),(648,16980385985),(649,37783101291044113534861397),(652,959354691828908166),(653,4501514521223411400766),(656,16175136961),(657,37781330218940160975093792),(659,106395802739664542721368089),(660,56494238554702276953355641851438219268),(666,118208238657671),(670,3542180233402932363294),(677,90170222338100),(679,569512868974450638629460688968),(683,68916150978675429117444168),(685,83569393803297),(688,6235720156976914776201),(689,9076766458802043297844),(693,125909182455977),(697,13134536697924534214661),(699,16980386005),(700,14508622630532926236950536),(701,8597142120531425009812),(714,37782658519626953905217568),(716,59485184131476656944752196224475840556),(719,84627943648308485461057558),(720,37783101318059662709833774),(722,3800421132487614603289),(725,15101255744),(746,59152836562759460663617828604940337198),(747,886396201694690895436865437737),(748,2515298598248603998718671251161132),(752,2398355975300804952081),(754,34155880939180379420876841),(756,7933059321779763331124),(762,13208377720165357707305),(767,37783433323410446352719904),(772,131407076245681),(774,125907034775648),(776,252565763055637102942576877574),(789,96718234970221941994463264),(790,1387141674538803220),(814,3210075772637134831660),(829,6715299436706505596949),(830,115154353777909426801123369),(841,180325209153604),(843,13134644785966536564809),(844,96725429056282854917668884),(852,10920801290145732263953),(866,126457260597391),(868,216055242866692),(869,127008023060630),(871,309503447969474753250602401796),(872,222652312633348),(873,224851335888900),(875,15385147558008749203476),(876,4612100396326377136148),(878,495449840583925815),(879,31131979875570177766735876),(880,3547445),(882,250091696365813768841123405844),(883,1544748417559986184),(884,3350793),(886,106390084249001693230407705),(887,1396146124611772457),(888,1612345298024325127),(890,3252503),(894,3449113),(896,3514649),(897,3547417),(898,3219739),(900,37783101291024319976439840),(901,14429986940),(902,3318049),(904,3252517),(906,3350821),(909,26297162171439285639913479),(910,1873531533537984534),(913,3547433),(914,3481897),(916,3547447),(918,216057927548972),(919,217707194990636),(920,222105241501740),(921,224854020571180),(922,33852062992223840661471248),(925,222657145061452),(927,24181209932196912868540424),(931,14056905428455328612372),(932,2548009),(938,218259904036963),(940,1787976884513071108),(948,3547457),(949,1107986125593821247),(951,1035927981531652233),(952,10330568516987066195975),(954,1108003719927685321),(956,3252551),(962,3481929),(963,2941257),(966,1896082519909613618),(967,217709342736460),(969,3318097),(970,118210990366855),(972,968384433085481113),(973,1825632291588037695523162335420437),(975,1914091971288031280),(976,1531274456545517588),(982,3449175),(986,1783487578738401321),(988,41875306781559091843070366139881431065),(994,4990005140187978568627219251593241),(996,3514721),(997,16980386007),(999,250084442072927238925756735520),(1000,138542827675701),(1003,14094969864054763257903),(1004,3449189),(1005,3481957),(1008,2941225),(1010,4501501006573151379494),(1011,3481959),(1015,1085491219549905049),(1018,309521886228262389716424663060),(1019,762589200042650530363560067078),(1025,3481969),(1029,1860053722890649650),(1031,4612194980714644938793),(1037,111225787599526599590420497),(1040,10920936384940078211079),(1059,13577312605488041173069),(1060,16175079607),(1105,18135842811238431282331656),(1117,31133566480221296723927081),(1120,118209782268054),(1121,55009925276655107587874857),(1122,1139543212245549256),(1126,96718677764131257546350633),(1141,30528992813382848521510932),(1160,141295566454848),(1171,3416421),(1172,34156213174253781957345348),(1177,3383607),(1179,1265545583842967574),(1182,3416445),(1183,8412152194057900466201),(1184,19647332235236435579535368),(1185,767553956226171408569478561798),(1187,1720442135448969278),(1188,824246703007793284),(1190,37783101291024319976538153),(1191,255041945365640239257001074710),(1192,1616852743728062486),(1193,1139536614907355284),(1195,1531274456680013844),(1197,3383679),(1199,250083535267882063511752671273),(1201,37783433377478385121067088),(1203,3023169),(1204,968380033428299912),(1205,1612349146651205702),(1206,11806425167262682431505),(1207,139102919499972),(1208,905316444572688532),(1209,869283249036984350),(1210,5645379301272462032926),(1211,31133049971391631775154196),(1212,3121461),(1214,279807697917532493240246599712),(1218,25692699261630871540932613),(1220,3416405),(1222,1049422282772512792),(1224,255041945254959779763485745183),(1225,4990005140190893154194715799003161),(1226,25692699239116721896062996),(1227,3449173),(1228,711652309847171095),(1229,29319845709414273399390228),(1230,210015110414398),(1231,4612172442924828844057),(1232,118210990170247),(1233,37783101291024319976538160),(1234,1855518784765689888),(1236,4501500985682430394400),(1237,118211661054084),(1239,17181843657),(1240,140753999110345),(1242,16980517065),(1243,1441187618577842208),(1244,140752589652001),(1245,9445818456959310438560),(1246,11363577185613537116185),(1247,255046176679795866753950859272),(1250,6652853204897370955191805829775366),(1251,31133049903827740552118294),(1252,3320765255823988736044),(1253,2097367),(1254,2097335),(1257,16510427305),(1258,968384434159108228),(1260,1607818055877165076),(1261,120960709206164),(1263,108202661339699891323461673),(1264,1265547233580154912),(1265,1044949476249747589),(1267,3416373),(1268,139104731668649),(1270,1819489987813892140),(1271,2924885),(1272,76171440408283870276526281),(1273,30528992889958886600376340),(1274,9076766473647195152519),(1275,3514709),(1276,4058747622507218919465),(1277,6715078761425551040537),(1278,3383655),(1279,2941285),(1281,255046176163273525740431646761),(1282,123709689569481),(1283,15384967400829514850324),(1285,633901471333153050184327495877),(1287,1860047126156558406),(1290,100615582834820),(1292,1607853794032132188),(1293,1391681012522254396),(1294,37783433282875301464145940),(1295,4612100385331260874784),(1298,117108257235078),(1299,208915598639164),(1300,120960709206212),(1301,37782326356633689086378022),(1302,1396151622304153638),(1305,2398346975799809458208),(1306,3121473),(1307,4612100385331395133472),(1309,116558836539476),(1310,48664761806122536823029828),(1312,37783433282875301464260644),(1314,118211795394692),(1315,63140865403075486146672815893079564334),(1316,26296424243129542303227924),(1317,37782141979267693317365785),(1318,3449161),(1319,31133418937801602228584480),(1320,1135039061922676833),(1322,900803498021822473),(1325,12101424440460393521157),(1326,37783433305410893599178784),(1327,3449129),(1328,1661854653530554376),(1329,105561505374261),(1331,30226466255621554296102916),(1333,1481734860644581396),(1336,13134545706772720951337),(1342,10920927384338698674214),(1343,9076667379610174193814),(1344,1711436585461653596),(1346,279807698139019522912918167577),(1347,8412616123095850721344),(1348,8855464076159572877366),(1350,19647332235247982129446932),(1351,12987016787981905764384),(1354,37783433354935644885319712),(1355,37783433354935644281241632),(1356,26297162157928486757777430),(1357,14020088513050473668653),(1359,3514697),(1360,1441187618040913952),(1362,12101424440460527869977),(1363,255035295425001063863829135368),(1365,12544240884268099321929),(1366,4575080795294830805029),(1368,218254266122244),(1369,31132238179530654026563592),(1373,122113314206227216806109216),(1376,4612100396326712680473),(1377,8412616117598292582454),(1378,1711436586065436741),(1382,1531305793096949828),(1384,99136086609449551411879961),(1386,126454441230433),(1387,1711498158918287452),(1390,29319845686892426971840520),(1391,37783433354950489835978772),(1395,125352715100269),(1397,12544240881519320178708),(1398,34156213124709237045723168),(1399,279804977834523939713378205728),(1400,99135717629532080812924953),(1402,12618036865012607426579),(1403,32644723813294625893433412),(1404,89464680070542517336350758),(1410,3579051186508106293273),(1412,139104731594945),(1413,105559626096665),(1414,89464237222577360865640473),(1417,255041945365640247503338283028),(1418,900799097895395409),(1419,100066162122806),(1421,29319845686869884097691656),(1422,1044949476249731207),(1424,18740379517029239962648584),(1427,12544222866021097775177),(1428,26297272838395678129823769),(1430,1265559329550417942),(1432,3726625148993387438105),(1433,79171347292193),(1434,1753185),(1436,240180014953544966570481205268),(1440,135254360367302),(1441,11437445226701668032534),(1443,139103053717710),(1444,126035128889805807785943100),(1445,135254359851091),(1447,2398292919408463626248),(1454,1139533865390080096),(1455,14020088513050473963580),(1456,1261090910469521416),(1459,135254360367254),(1460,14020088513050473570349),(1461,15385147558008749203492),(1464,138551351550127),(1465,8620331124837915842704693195817036),(1468,1013430876330582176),(1470,19647258394216945212899348),(1471,118211795779732),(1473,824256600089026713),(1475,7895918115861831000198),(1477,22064667280066536146149396),(1478,10920801280799883444249),(1479,1612349146651058246),(1480,1022593786930853520905731760198),(1486,135256105353441),(1488,105565935476894),(1491,1535771458297954312),(1492,15101255873),(1493,1607853794636169276),(1494,309521886228262385869476298788),(1499,255035295425001063863829135382),(1500,15385039467770273890324),(1501,118209782145156),(1504,2810153),(1506,4501501006575768625199),(1507,37782363340203724858834988),(1508,4612194981816908087334),(1509,16510656713),(1510,33249260460539738727956502),(1512,9076694401208206639236),(1515,129660504269983906628026388),(1516,4095641104608263618604),(1518,34156213174254881468891184),(1519,1139537156407820342),(1522,1153027619224346784),(1523,1391679912071176228),(1525,309519165776170312837313724457),(1526,4612194981816907989030),(1527,91819959591047),(1530,16174817463),(1531,1612350795918647366),(1532,1657386792527913008),(1533,1860048775423770686),(1534,309517654471344368206515503124),(1536,1607802660835196936),(1539,140752589160529),(1540,1031448024424554697),(1543,87971199107205),(1546,4021822604766240997454),(1547,108210962383546307593183300),(1548,1153027620096696465),(1549,3320756245875954925612),(1550,1787975784867209222),(1551,1080990368634101844),(1552,1035945576267300947),(1553,8855401035659521876039),(1554,1531274456545263635),(1558,1035942826683719814),(1562,210014103363639),(1565,114860497212371975625351241),(1567,13208364209365737611302),(1571,34155954762193717279465480),(1572,1612349146651205670),(1575,309519166071345247860969291820),(1576,9445602261084432236694),(1577,106389641527147772022104089),(1578,13208332683068834390054),(1582,15101075639),(1583,8855391997672062066729),(1584,9297667976539134197798),(1585,9445746381770133438623),(1586,116558434312327),(1588,1139534415078768788),(1589,118210788843673),(1591,1080969473349263401),(1593,1612345298024800335),(1594,824246703410585748),(1595,1112516666678870180),(1598,17181769911),(1599,1900759),(1600,16175079625),(1602,12101960390808229716036),(1604,3136320334185749331972),(1606,881501563282706316697627066372),(1608,27808430103891370167140360),(1611,4612122914324513988633),(1612,869298093987987519),(1613,13208377720165559099433),(1614,135254359302167),(1615,1837530776884428881),(1616,115154243088435036375621705),(1618,13208364209366676987945),(1622,1945617166800248880),(1624,11806425149670160670752),(1625,11806353092075787198481),(1627,37480722248671019093557292),(1629,123622995615113317506555912),(1630,12952928328),(1631,1824004580007124998),(1632,7707625171273862982956177433247790),(1633,940872213290266480160555876398),(1634,4612194984565821636688),(1635,968380035039117471),(1636,1396163717401862163),(1639,10330505474288394600455),(1640,76171182104318444939321492),(1643,968361341193601156),(1647,1108003719927488671),(1649,16980558049),(1650,1139527817807634633),(1652,16980385975),(1653,139104731668681),(1654,118210855485512),(1658,1914091971422060592),(1659,250090185208498719256916205588),(1660,119996218156261733401092121),(1661,1108003719927292057),(1662,76171182117838041390915780),(1663,7932964725840985636894),(1664,3137817),(1665,13134644792563942072388),(1666,37783433323421443952320585),(1667,1711436585461653564),(1668,126035128889805808591347748),(1669,9076622340863711936647),(1670,1711436584052031547),(1673,210014908588079),(1674,309519165702432888233877053493),(1675,1787969185918369801),(1676,33853465129440271045066768),(1679,37480832969671706287898668),(1680,959382182840967301),(1682,1720545485649223727),(1684,13429734148748914294845),(1685,981902929958609095),(1686,33249260523575288963399721),(1692,15975128093302922223652),(1695,11363649242107862130708),(1697,14056927926662725967904),(1702,16980558065),(1703,1603340847884836932),(1704,563009331411771440),(1705,14020088513049668231213),(1706,1441220604597854240),(1707,12987070831176427577376),(1709,968374535937269895),(1710,10330505466592283009044),(1711,4612100385331193577503),(1712,1333088032240345093),(1716,135256105328833),(1717,14508622630536774728974344),(1718,86865780940825),(1719,132506520658103),(1720,14429634631),(1721,14428987415),(1722,37783101291024319036784671),(1724,14429773959),(1725,14021056788617746849869),(1726,33853944789827131569438764),(1727,33853944789827131770781740),(1728,1819489987478298665),(1729,14429634707),(1731,208919893876828),(1732,26575904844),(1734,19647332235236435579551764),(1738,905311496703254663),(1739,13208377720165357969481),(1740,89464311009554755215458329),(1742,4612235513113841639501),(1743,8412674679794329354372),(1745,138553499295951),(1746,279807697917532493240246542368),(1748,138549069316193),(1750,125354929586273),(1752,87971199090823),(1753,31133049917338539434254358),(1754,1616826354777866278),(1755,27179884620),(1758,139103322218702),(1764,140753999110373),(1766,9482761489100945563840),(1767,824246153117843588),(1768,100615985488004),(1769,1108003720128938134),(1770,139104731668709),(1771,74357424264358147099312296),(1774,16980304065),(1775,1842020078028251140),(1776,309521885785499995704404811836),(1777,1108005919286091923),(1778,118211795525765),(1781,34155954825249611298553864),(1782,77380144848956865694474416),(1783,2292184663154700393794776561139737),(1785,34155954825252360077754390),(1786,968391031162069127),(1787,9076622340864114483239),(1788,12544240884268099248148),(1789,1603340847884836900),(1790,402913099869169875388582631721283182804996),(1793,1387141674270367764),(1795,4612194980714980483113),(1796,120960574963845),(1799,31133566403653505653219348),(1801,1153054010859290825),(1803,1835095),(1806,16175112417),(1809,132506252443855),(1811,1013416029299327124),(1812,14430126230),(1813,36875853429412795251048468),(1815,139104395911369),(1816,117112082899092),(1817,237502900961340),(1819,14056914436754229215254),(1820,15571099841),(1824,14430150791),(1825,132506520920279),(1827,14429528199),(1829,1441187618913247257),(1832,11437373174605322559513),(1833,13577312605486161862673),(1834,1135039063399170237),(1837,2695489),(1838,13577312605486631624745),(1839,104465886683271),(1840,10920981420936486133777),(1841,123155906297943),(1842,118211795386437),(1844,1035946126091075784),(1847,135254628819094),(1848,31133160651856074234175506),(1849,11363685274753373151252),(1850,7932955736241568268438),(1851,126035018141776923609833493),(1854,1900727),(1855,118211795673241),(1856,120410952949913),(1857,15369576631),(1860,84122706968609),(1861,14430150854),(1862,1013402835562471559),(1865,132506520838327),(1868,16175136993),(1870,7261914757906635710466344683380773),(1871,224307687694414),(1873,118209782268051),(1874,711647912471830561),(1875,15385147569556507369540),(1877,16175079593),(1878,118210789040281),(1879,14765711573),(1881,107599010140683813456879657),(1882,13134536697925339783204),(1886,11806767449630455439392),(1887,1031442526463664276),(1888,549495783079452719),(1893,732933046185684404675587416102),(1896,12987016787981905371153),(1898,2941237),(1899,116558836457556),(1900,114859759342613973703311405),(1901,31133566345106709893292054),(1902,761196308224704645),(1903,1153054010858741905),(1904,1139534415213011092),(1905,14430150806),(1906,1837521980522930254),(1907,1013410532143865992),(1908,16980123831),(1909,1657386792527601711),(1912,255043456596755788029891911700),(1913,309521886043794948979329105940),(1914,2089335803481251900559381196120084),(1917,135256105353409),(1921,12618036865013211799574),(1923,255046176679795867854066466838),(1924,12986944723789791436832),(1925,15385147574503235821645),(1926,732948758531360015135107252228),(1928,5679297543922090788354788400824345),(1929,391854952915779628),(1931,139104396050647),(1932,15369429161),(1933,16980517079),(1934,869283249036984407),(1937,1157541660789178452),(1941,623990695655919133978085867574),(1944,210469454010749894714980565017),(1947,11806353092076257017881),(1951,13577312605487772540976),(1953,720660063086329990),(1954,124833028351988749761298454),(1956,14429905043),(1957,11363649243207575085076),(1960,116551789518869),(1962,4501514517372033490985),(1964,126454441230423),(1965,824253301151490198),(1966,31133566376633007601950745),(1967,27203967239142594794635270),(1971,277332119812184743360990658604),(1974,11437445230550093045801),(1976,1720443784716410942),(1977,279800745155142597782351831044),(1978,4612194981816908103728),(1980,10330316306611169271816),(1983,15369691337),(1984,13208837113166678515750),(1985,102762089251001896586608646),(1986,17181745353),(1987,1603372184301789285),(1988,1612398075589746789),(1989,11363649245956354154516),(1990,10957829906074121445417),(1991,31133566511758590756855849),(1993,959354691828908165),(1994,1135039062526845120),(1995,13577366650333441073200),(1996,968374535937269896),(1998,1139534415213011077),(1999,1441187618107940889),(2000,31133049917346786107006998),(2003,1842007985816510510),(2005,31131795439656287464644612),(2007,37782252628212986168188974),(2008,107598198429891477224464425),(2009,1711436585126027349),(2012,10920801280799883427865),(2013,1035941177416278183),(2014,106115557081140),(2016,33249260523574189116170278),(2017,37783101291044110716018729),(2018,4612194981814492127285),(2019,812153653392835682141341032473),(2020,1607890078721253479),(2021,13208377720165559361609),(2023,37783101313563211451580452),(2026,10921215625709966663705),(2027,34156176249234388490338350),(2029,2535603291982257610035363467460649),(2032,4612194981816908169281),(2034,125354929586263),(2037,12544240880419607224340),(2041,88520954478622),(2042,1396149973305188390),(2046,210014103412795),(2047,1107989974220161063),(2048,202317723459632),(2049,12101424440460393652249),(2052,1711436585125765173),(2054,309519165997544756920166375479),(2055,11806479219254303899693),(2056,1657386792661942317),(2059,940945655644529074519124312141),(2060,222105711403052),(2063,63169768658624990138630152),(2064,1612356293946564646),(2065,10330568516986596392967),(2066,1012738319093439253095324467204),(2067,224306211176524),(2073,1720442135247331383),(2075,11363649248705133256724),(2076,1711436585125814331),(2081,11363487112520941248532),(2084,1783494178157273166),(2087,13208364209364596613161),(2095,869283245211238424),(2096,106113677860960),(2100,9445746381771073093791),(2106,79169199546393),(2107,6715177854913017815093),(2108,16510656681),(2109,1603338098971279396),(2112,83568588398613),(2115,88521357598736),(2116,88520953937936),(2117,13134644792563807584292),(2118,7121262956101197283358),(2121,123705863905296),(2125,1842018978516606982),(2133,2535531483601038758157806876155925),(2136,1000371018179327175831755169845),(2142,10773348932546904498180),(2143,8596943937406124630164),(2145,1013410532143866004),(2152,16980557920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54404186bf064d 0x3d62041c18f12e2 0x24620d9c0031bd6 0x12840d988d505de) (w 0xcdc2308ed70006 0x25417885b10ab2 0xc9c02980230376 0x7a40a880e9098e)) (q (w 0x38e4713887b0d7e 0x63c0ac82630012 0x131a041c8730106 0x1afc0c78e39217e) (w 0x2429588810106 0x20c62e80a48107 0x21dc4c888708107 0xcdc4398ed70942))) (q (q (w 0x221c14e829103aa 0x37c0048c5d197a 0x59a052c18f0106 0x170c02081c106ae) (w 0x43c7468d95029e 0x34305818f0b0e 0x20c06d80d5014a 0x1afc33286451c72)) (q (w 0x223c26488948083 0x20c06f88730a72 0x294146888918ba 0x56600483c70082) (w 0x21ec0ac83e51fc9 0x1afc04180df0012 0x294146888902be 0x3e147f240838082)))) (q (q (q (w 0x1afc0af80410106 0x24052828d1112 0x21ca004c0091c2e 0x240b1404180e2) (w 0xaa46d988728013 0x2964e688768107 0x220a0acc065188d 0x385a0d9c885090a)) (q (w 0x221a052c0a50d7e 0x14ac78e80030366 0x38e42dc8eab0d7e 0xb320dbc52b1102) (w 0x1c7c4f389331286 0x2fc02981fd0e42 0x3a407e8e27029e 0x128438d81c90106))) (q (q (w 0x14e43980090552 0x14dc198904912ad 0x389c1c780bf066e 0x14c074875904d2) (w 0x22140e48083078e 0x1afc2958f1d0006 0xaa443989851c2e 0x2425080a5036e)) (q (w 0xc7c281b280a7 0x14ac78e887b0d7e 0x14e0298cbd1c2e 0x12ec03f855711d9) (w 0x21fc1b4818b0066 0x220a041ccbd00a6 0x32052c8851f86 0x25a46c18c0f1c8e))))) (q (q (q (q (w 0x14c444981810226 0x3dfc05241b791da 0x240418873036e 0x32f4029887f0006) (w 0x20e029887f1752 0x57c0dbc513119d 0x3dfc3cc88d311a2 0x21fc65e80830006)) (q (w 0x360c7a141e980a6 0x23240f6c1191ab6 0x20c029887f03d2 0xda403f821483d3) (w 0x21fc43d84bb0006 0x6dc468407f80a6 0x21ec7bf807f11a6 0x32f404181e9031e))) (q (q (w 0x1fe029887f0006 0x20e02981f710fd 0x6de0f785c30ccd 0x14c43f86570006) (w 0x159c041807f07de 0x1fc041809a83d3 0x25a46c185608137 0x360a0fbc1810226)) (q (w 0x57c44f410d821a 0x57e001889d1132 0x6ca0fec083110d 0xc0c7c18f0d7e) (w 0xb2448641b38ace 0x57c1a981fd0366 0x7dc1cd80030136 0x1fc04181e910e6)))) (q (q (q (w 0x7b204dc05310fe 0xb8c0d988cf20c2 0x1fc029887f0cae 0x2ea4487409b8136) (w 0x7dc04d889f0a62 0x14c43f81e910e6 0x391c04540838106 0x22e0c08969181e)) (q (w 0x227441e828302b1 0xc27283c10116 0x2ba045c87307de 0xaa40e4828300ca) (w 0x44c447889d107a 0x21cc10a808b01d2 0x226a045c0030012 0x21c204dc18b03ee))) (q (q (w 0x21fc04d808b039a 0x1fc0fe808300a6 0x2ea4486407f8a62 0x2ea4467408b8006) (w 0x5660c58882815f 0x20dc3948f6d10e6 0x7b405783531ee2 0x1fc04581fd0012)) (q (w 0x4184029887f0106 0xdf4006408380fe 0x199435f85351132 0x43403f808312e6) (w 0x14e029887f0cae 0x14c25a870b10fd 0x1fe32b8cfa80a7 0x21f438580e71111)))))) (q (q (q (q (q (w 0x14c43e408380a6 0x34e4145813a80a7 0x17c03283170e46 0x26fc50187eb01fa) (w 0xaa41e389df1e0e 0x83c2e9819b0392 0xc4482f8c988117 0x80429585391ee2)) (q (w 0x4c40d881a51792 0x31fc43f85f10106 0x190c69081bd037e 0x14404385c113a6) (w 0x144441800900a6 0x20c0288ae700a6 0x56443f408780a6 0x2be04185c70a56))) (q (q (w 0x171c001818f1215 0x2be057860d0106 0x418444086bf0721 0x185430b847304d2) (w 0x1ff4344831110f6 0x226a09dc083103a 0x22640af8e390b72 0x1c42958975021e)) (q (w 0x374522800d10fe 0x14c041836901ae 0x22642b58d9e80e3 0x52c00681090962) (w 0x4c482f8edd1b62 0x3e24271410980a6 0x21fc32b809b095a 0x14c03881090a56)))) (q (q (q (w 0x2bc09d89fd0c16 0x20c33685f1010e 0x2ea473f88ce80e3 0x14c429c835310fe) (w 0x4ec4ad8f7100e2 0x19b40298087015e 0x21da038c5f10106 0x2262043c88118ba)) (q (w 0x14c5d484ad00fe 0x24f43fe90168137 0x27f413c85a11392 0x2fac29b85330fc6) (w 0x14447683c70b22 0x7242f8866d1216 0x24f42418e02815f 0x137c827410993ce))) (q (q (w 0x17c43a587e305d6 0x190c084410f8392 0x19941c68311021e 0x26c43f80af0d7e) (w 0xcdc1a9834d20be 0xaa47e18ec109e6 0x14c0048131010e 0x21cc2f880830cda)) (q (w 0x1fc438407180e2 0x1c4298852b10fe 0x1fc2568b3480ff 0x14e0b1807100a6) (w 0xc6018880f10e5 0x16c443b808b1105 0x272c334887310fe 0xda435e8bf503aa))))) (q (q (q (q (w 0x14c65e80830012 0x14e029888702c6 0xc4418d81a90571 0xcf413a873280e3) (w 0x2a847d3837506f6 0x2da41b98f7080ff 0x24f44fe895b2012 0x141427e87ff0ffa)) (q (w 0x171c2af8cc50c2a 0x20e2f884730cda 0x21e2e685051989 0xa7c0f98b711bad) (w 0x26e6b688548117 0x20ea057c55b1101 0x21c40b8800d00ee 0x52c6d881510216))) (q (q (w 0x196417c410f82d2 0xd8405d8bef0277 0x5a414f810f01be 0xa7c022813a8177) (w 0x2ec77380bb0222 0x43c1b090c2821f 0x3a9405040bb8176 0x454085800d077a)) (q (w 0x28605d81690222 0x51c03b8b331101 0x28405d816901b6 0x42e32c83c880ef) (w 0x3205dc0bb1101 0x3540b98b3300de 0x28405d810b00ee 0x220c18881b480ef)))) (q (q (q (w 0x221444382f3129a 0x15dc43986bb1112 0xbe463281df0cca 0xcdc1af86590216) (w 0x48414f81e7015e 0x48411080770136 0x2152050c0770136 0x125c44340bb80ee)) (q (w 0x25340468021014e 0xcdc1af829904b2 0x7cc045831116e2 0x21cc4428369053e) (w 0xbe416e81ea8117 0x22c444408d853e 0x23408d86590006 0x220a045c6590006))) (q (q (w 0xf1c4438fe120f2 0x2224045803303c2 0x221432c887f0936 0x2f2444340338006) (w 0x3aac0df80711106 0x2347ad88891e32 0xcc09287cb089e 0x196405d9075110a)) (q (w 0x26c05780a10006 0x2bc2019c07702d2 0x27a443940718f02 0x22e0018e6880ef) (w 0x126a046c00317bd 0x3c2c25a40a18f96 0x2ee01689f0814f 0xd52085c02d19a1))))))) (q (q (q (q (q (q (w 0x1964685410f853e 0x4862fe8bc4822b 0x92a09dc0cd0341 0x5e459c4147849e) (w 0x56606482be8297 0x2a120afc63f0655 0x1a0473b41718be2 0x5c2af821d0612)) (q (w 0x1f9c3c28e9d10e6 0x249c83d89770f5e 0x12d42508f030f56 0x16fc43940178736) (w 0x62e0d488728303 0x21ca0c7c5b910e5 0x16ec43941a18b82 0x6a61058872834b))) (q (q (w 0x21ca03dc07b10e5 0x76443941ad835a 0x6ce0ed88728363 0x21ca0dac20d10e5) (w 0x84443941bd83be 0x7560f781ea839b 0x170a0ddc1ef0375 0x10d412d41d983de)) (q (w 0x31544ff8eb483b7 0x60474c41df8abe 0x79e35d866483c3 0x1b420f4cd130e69) (w 0x32ea0f5ccbf184a 0x12ca0f6c33f13c2 0x33c262863b0c6e 0x17ec4b540cf8336)))) (q (q (q (w 0x21ac02988e283df 0x6c1d441f38006 0x2bd45c681ff0396 0x19c1e387ad14be) (w 0xad20fbca4d15e2 0x397c00641fd8be6 0x10400641ff9292 0x1841a18f5c8403)) (q (w 0x30415682cc8417 0xec45dd84e6841b 0x31fa108c4ad0cbe 0x1e540ea4215831e) (w 0x19c1408aa6843b 0x12c408a800c8497 0x10c6e941158ca2 0x684333404387be))) (q (q (w 0xe6703803884cf 0x2f2c026864119f9 0x2dfa145c3af0b6e 0x76463f428d8772) (w 0x202a148c00317ea 0x3a2a14cc9fd07ce 0x6fc7c0429d8782 0xa8e2f889fd1182)) (q (w 0xa9627286c502cd 0x252215acd7117f5 0x143c33442bf9f26 0x19a2164c66501be) (w 0x63c73e42d58302 0x36c0d6827a85c7 0x114c08a857a85d3 0x3208ace7d01be))))) (q (q (q (q (w 0xb42175cbd11bea 0x2692177c0e11bca 0x49411082a3066e 0xa045db42f18066) (w 0x34fc76a8bf68603 0x105420681a10782 0xc3e15a875e8613 0x752193c02508ed)) (q (w 0x47c75182f704be 0xf0c08a411f857a 0x2a7c60b80d0822b 0x109c68c40d193fa) (w 0xbde2358cb684bf 0x29f2195c1af05a1 0x94e1378f9704a6 0x3219fc3170c59))) (q (q (w 0x10403d81b50a96 0x36044f68ff4836b 0x9640e6435584ea 0x17f44ce425985ea) (w 0x19641334357868e 0xab47d582a086c3 0x174c27f86811c56 0x1f6c4fb8dfb098a)) (q (w 0x1cf43a1874513fa 0x27cc16783a10746 0x12d4250855f0336 0xf3c59690228543) (w 0x72427a437381f2 0x25ac12a8c1a86fb 0x19b42af8bd90d5e 0x174c0cf857084ab)))) (q (q (q (w 0xdfe18f85d31756 0x98c7de81b1021d 0x89c0c582168363 0x236a022c1b3008a) (w 0x18c7bc41b38a22 0x23c4435889d109e 0x11602281cc80c7 0x106020807b0019)) (q (w 0x113a03dc18b0571 0x1ea093c1bd024e 0x13c20d407b856e 0xade0df8c3e809f) (w 0x54c33882af0609 0xa2439b87050e5a 0xa26288886e82a7 0x992157c28508f1))) (q (q (w 0x16142bf83930c9e 0xc161e583f284cb 0x1b3a130c26103a9 0xe162cf8b8d01da) (w 0x167c1c2829b0f69 0xbe17f802e870b 0xac615884a51015 0x122c09a870f1e19)) (q (w 0x303c0ff42ff9ac2 0x126024826083ff 0x986466803306f1 0xe1e463800910b9) (w 0x1212dc11904b5 0x3d7a002c035026a 0xc5c686403580b2 0x4d618d8a4080b3)))))) (q (q (q (q (q (w 0x17a20f8c31b03e1 0xe2406f869d0052 0x345c85e820c8053 0x14b46c485290e22) (w 0x215a02bc05702b2 0x3ec44414389824a 0x150c03f8ee48723 0x1fc20d43a18a5a)) (q (w 0x1fe29284690a8a 0xd61fb803507f5 0xea62fc826f1e7d 0xb2e1658aad0599) (w 0x13a138c2ab04e1 0xaae28084fb0a5e 0x1d9c37e87c90a4d 0xaac1bc43b98ec6))) (q (q (w 0x32c0bc82710772 0xe2608c83888557 0x32b21dcc52d009d 0xcf423983b9097a) (w 0xf8e32f82668773 0xf964b68967055d 0x5621f5c113029d 0x1d8414d89e71312)) (q (w 0x272420c814b03da 0x3b9439d878f009e 0x32c138850109f6 0xaa40bc8f310632) (w 0x52e00d8a66809f 0x13e1a1852d009d 0x1c044f387670455 0x192c35241598df6)))) (q (q (q (w 0xb3c81b814a83db 0x5820a5c9e7140e 0xab43b181070dfa 0x58654683751b1a) (w 0x262437e80570285 0x5843b0876313ce 0x362415586f50c56 0x1da02bc0cb0a02)) (q (w 0x1dfc64241618cae 0x406408982b509ca 0xe6c2988db710e2 0x6842f8887b011e) (w 0x195c10a88830cce 0x221c00188850a02 0xee402b422b82c2 0x13c43b83e310f6))) (q (q (w 0x221c11580af10aa 0x14fc26d84fb0a02 0x3b8a027c87d02c2 0x15e06b800d022e) (w 0x15c06bc40116cd 0x13c25689db1c12 0x2942027c4f90cae 0x63c331405786d2)) (q (w 0x13e027805682c3 0x13c02bc18118fd 0x8ae32b8266809f 0xaae0cd89d914e1) (w 0x140c156ceaf10f9 0x410c03a42cf89f2 0x1d843b289e71006 0x1c8c6fe40758502))))) (q (q (q (q (w 0x1f3c3ef83190626 0x39721dcc28114e2 0x1d9403a88030be6 0x23c36f8fc080eb) (w 0xf8e2f8828100aa 0x21f41f9c4f91d5d 0x1e3c2f9861a87ef 0x72c1dc8c1d0a8e)) (q (w 0x249c39187ff15f2 0x140427d8a710fbe 0xa0426080cd018a 0x11cc2a184d28773) (w 0x21da1fdc5f10a02 0xdf443d84019d06 0x221c1dc888307f6 0xfee0e284088773))) (q (q (w 0x17c402a808f1f82 0xe82206c2810813 0x1404206847300ea 0x1004441407589f6) (w 0x1d4206837d10f6 0xfdc28083b9110e 0x1d60b182cf009e 0x35a1d0c5b11e2d)) (q (w 0x195c25689db1c12 0x3c5c2d8888281af 0xfde2d88c7e8773 0x21f2200c3b9122e) (w 0x23ac43b440d81ae 0x28a44ed8393017e 0x1ac44e6887d0abe 0xe4c05f82aa8833)))) (q (q (q (w 0x24043e88a2913b6 0x13c27c84010832 0xaae03a8163059e 0x66c707863b07d1) (w 0xee44e688c2859f 0xaac25d84950d62 0x13e027816300ea 0x1d635d8e1305a5)) (q (w 0xd0c49981d30569 0x1a8c3b48ebc83a7 0x118472e815f1012 0x57e2aa855102d2) (w 0x47a078c8bb01e1 0x2e32b80030016 0x28145bc8fbb1181 0xc0928e6f09ca))) (q (q (w 0x253208fc5530cae 0xaae43688570692 0x256c4f38e7308d9 0x392c138875f0ec2) (w 0x227c0b68349133e 0x5b618d83d910da 0xdc25c836f0071 0xe618d81c71136)) (q (w 0x215c4348349006d 0xc6c0b681570072 0x5b63e588888073 0xc2c7c542719102) (w 0x1aec1ac88830b7a 0xdc2185c31b1c86 0xcdc08f830702d2 0x71c4a685f110e2)))))))) (q (q (q (q (q (q (q (w 0x3c443b830b110e 0xc442831b09f2 0x2204840827110aa 0x55c1798882823f) (w 0xe47e28877024a 0x141c44281e1110e 0x1034440811f04e2 0x195c001804f09f2)) (q (w 0x47e1be88768073 0x12342a84271910e 0x388c35d80750846 0x9c203ac88109f2) (w 0x3fcc0ff42f399d2 0x46419b83490016 0x1f444438271129a 0x1d444082f31112))) (q (q (w 0x14f203ac003110a 0xdac01b8d970692 0x221c44180310abe 0x1f4427f8507110a) (w 0x78410a87cb1112 0x4c4156888100ea 0x13e426d80030072 0x13e406b4039809e)) (q (w 0x1d635e82d4809f 0x12a20ffc4951101 0x30b404f42ad8392 0x17c428d409f8d8a) (w 0x234c582889c85ab 0xe46ee88788617 0x21ac774820686b3 0x4e2103c8690006)))) (q (q (q (w 0x13c0ff436f8cae 0x19c600404f86b2 0x3f0c47d41ff94e2 0x68433443599202) (w 0xdc61ce8a5a8343 0xcfa1dcc5f9189d 0x184c4e48a4712f2 0xf66336826f04f2)) (q (w 0xe443c8ba9009d 0x17142ae8bdc809f 0xf0401185850b02 0x8e1d989e3082a) (w 0x15743fe83c1141d 0x281467e861b02d6 0x16dc1d9802308c2 0x14c01c88788047))) (q (q (w 0x14c43c4039809e 0x5ae19a8598809f 0xcd625284a31ce1 0x8921f4ca1b1c05) (w 0x1e8469f4225862e 0x2b42200c9e71312 0x1bec3c0859f1ae6 0x110e2e380ce8833)) (q (w 0x20a4231876900fd 0xc6c3368a2714ba 0xe74535837080ff 0x132c1ce81ea86e3) (w 0x1d1422a89f70e62 0x4b2227c0cb0e7a 0x115425384c5094a 0x1bec37c89e71312))))) (q (q (q (q (w 0xe12096c2a90196 0x26f4253840f0e92 0x167c66780ed089e 0xc7c18b82a9025a) (w 0x3b633680cb0db2 0x13b432880491ce9 0x6c1d340498d8a 0x132c5408ac5044a)) (q (w 0x262449e8455137a 0x19b437d86f913ce 0x3cfa096c0cb0db2 0xe162f881c914c2) (w 0x1b6377806d0751 0xa32024c04902cd 0x3b5469f40dd81ba 0xe9e15187fc82cf))) (q (q (w 0x17c415187fd055d 0x17c41d3861a855f 0x60c0ad8048874f 0x3d2432f81191cde) (w 0x353a0adcead0d8a 0x293c3ed84691a3e 0xe6c0cf87a31336 0xe121d4c4411bf2)) (q (w 0xea141c0650506 0xee26681e30e96 0x24f402c8c3b1391 0x28d446640599312) (w 0xe1618d8349144e 0x66c7798be71e95 0x14b42928b72881f 0x113e1cd83950f8e)))) (q (q (q (w 0x186c39c8205050d 0x27f44018db71892 0x12f43e642058b92 0x11cc4cd8549072a) (w 0xe02143c0cb02f2 0x200c0a3901100b2 0xe6c1ca89fd12b6 0x1f043e3852d0a4a)) (q (w 0x2a3c4cd8aed0f86 0x29820a3c5f108e6 0xe0621c826f038a 0xaa415682cb09e5) (w 0xe542928cb68873 0x400c29690110c2a 0x114e23987810ffe 0xaee1ad82bb198d))) (q (q (w 0x1b64469845f8622 0x246c44e884f01da 0x118e065800311c6 0x10e4267845f11ad) (w 0x239c450885308a6 0x118c1c085f11662 0x11cc06585310446 0x113c4cd443980ce)) (q (w 0x1362227c4730a92 0x117e06581790502 0x1312234cba70995 0x1be44c489fd171e) (w 0x32440a183f10df6 0x131419a8aa488ef 0x1bec37f89890f0a 0xd219ac06708d2)))))) (q (q (q (q (q (w 0x128c1e586f10f0e 0x13140568f830c6e 0x1ca40e4834a815b 0x1f845c6434b8dc2) (w 0x3e0c1f881cb0b22 0x122241c4650996 0x3a40b4889906b6 0x8942cf814301d6)) (q (w 0x19c1b88381066a 0x233c56088df121a 0x32c36c88ed01da 0x120c25183d88093) (w 0x11ac2f880cb098a 0x27bc68140eb88ca 0x167a1ecc39b0996 0x20c441446581d2))) (q (q (w 0x221c385865702ae 0x17443b408382c6 0x494438405d90f2 0x12b4273853108d7) (w 0xa8c3e0448b8cae 0x236c51d8c53024a 0xe40b1805d0916 0x8143d1405d8106)) (q (w 0x37e4494819f0f3a 0x2a1c0bb855f0882 0x17c4143814711c2 0x1740ab80cb08e6) (w 0xe404181630cae 0xfa02ec855110e 0x31245fb803f9ffa 0x9cc4fe895b03a6)))) (q (q (q (w 0x23c2a48aed0f82 0x1e147e340838be2 0x48c00641478dfe 0x276c4388b4703ca) (w 0x3a409f80bf051a 0xf540b781471dc6 0x12b423980670cae 0xa6c49b84868247)) (q (w 0xe543c782cb1f06 0x14b429289e71312 0xaa420c837108d2 0x5e446988fd00da) (w 0x1b623980671636 0x13941e085f11bdd 0xaa40e4823101d2 0x3274262419f80ce))) (q (q (w 0x106419a89890b3e 0x1b4239819f1196 0x4fc29680ac80db 0x238c20c83351312) (w 0x5e40368ee911b6 0x19c32b80031636 0x21f406584730cfe 0x264a091c12300db)) (q (w 0x1b42398657095a 0x48c0ec86610d6a 0x1b644380030cae 0x47444e8b43111d) (w 0x1e243948e41001a 0x135c5dd83932006 0x3a409f80bf051a 0x51c1ea816f1dc6))))) (q (q (q (q (w 0x11cc03386570006 0x2d84771411d895a 0x37ba091c067028e 0x16436f8103078a) (w 0x65425284a3067e 0x2624262863b059a 0xe0421c80cb13ce 0xe540b7817908c6)) (q (w 0xdc423482231636 0x19c43e84190196 0x20ea02cc47300da 0xac0038e8b013e) (w 0x5dc26b8d9f004a 0x48c1ea80bf02d2 0x11cc02c84ad023a 0x215444380030cae))) (q (q (w 0x1e43d803900ba 0x5e418d8d43144d 0x3a44a88bf6804b 0x195c2718ee30782) (w 0x2202015c5f1095a 0x1c7202cc0070f96 0xd0c1f481090266 0xc6c154866d0482)) (q (w 0x1b6256887900bb 0x171c5408ca11989 0x242c081c5f1013f 0x40c471411d921a) (w 0x2ea402e812391c2 0x4ce2568003023a 0x4760018ba90239 0x171c14a899f1139)))) (q (q (q (w 0x226a09fc91311a6 0x3cac7f08147852a 0x4fc0e38b410782 0x4cc08e81230636) (w 0x222432b8003042a 0x215c1a48f70823b 0x217440e829512b6 0x217c18d8fc5144e)) (q (w 0x47443588671752 0x227a08ec8890006 0x20a414a87691c96 0xc6c02e8a2711aa) (w 0x21b44878ba911ca 0xe42568889023a 0x23f202ec059000e 0x220a08ec913051e))) (q (q (w 0x27e08e85f1013e 0x4ce32b800302ae 0x4fe4718ac111f9 0x16401c81331111) (w 0x2b04472405980ba 0x21ec02c888680bb 0x4945a7889880b3 0x3e74522413381d2)) (q (w 0x12b44408c6902df 0x1afc159818c82ef 0x63404e8886831b 0x1b601c806d02c6) (w 0x63647183851139 0x20a40ca86e10331 0x1b5c3458a1d0fc6 0x298c0c681958cda))))))) (q (q (q (q (q (q (w 0x2eec14680bf110e 0x1b443b8ba9052a 0x5dc44488811dc6 0x16400180070072) (w 0xc02c8657036e 0x1fac1a7406d90aa 0x5de1a581c90f4e 0xd1c1b681cb0fed)) (q (w 0xad40a18b8d2086 0x1e7438187230dc2 0x66614080670f4e 0x18dc72e82990ff9) (w 0x1314241863b0c66 0x19c14081330332 0x243c2f88177119e 0x1c0c23282a28267))) (q (q (w 0x12407587a70f3a 0x4cc46f8ee91112 0x17c41e98177119e 0x195c486890f11f2) (w 0xb1423b40498006 0x262405640eb88c2 0x36f43ff859f088a 0x3ac0af8e5d066a)) (q (w 0x1acc001887d00ce 0x21e47a881630be2 0xb4c44380390a22 0x1c02c806d0092) (w 0x3b446940ad8072 0x33d43a740eb91fa 0x11842478b4318be 0x6242ac84a70536)))) (q (q (q (w 0xaa444a82ad0e5e 0x3b62f884f3069a 0x3b4099c0cb02ed 0xaa404e8ec102ca) (w 0x3ac43b85f10cda 0xb4c00186bf139a 0xc6c7a88194813b 0x21e2075c13f11b6)) (q (w 0x27400180eb1582 0x23fc5d4805c813b 0x1240568889013a 0x1b402c80070072) (w 0x2242003c87b10aa 0x3b8c08980498a62 0xac441405980a6 0x46402c8531111e))) (q (q (w 0x58c4438ee30226 0x53202cc007042a 0x2244089814f147a 0x17646d8a870a62) (w 0x42240a7811310e1 0x1b62f8834307ca 0x223c04181131d11 0x174298806d11a2)) (q (w 0x10410a805302c6 0x244a02ec473021a 0xe6c4c489fd087e 0x15244cd87c30f82) (w 0x3e640a68169017e 0xc02e811910fa 0x43402082150cae 0x176003803908e6))))) (q (q (q (q (w 0x5340b480bf0751 0x14c444f8113029e 0x17448c88ff122a 0xc01c867f00b2) (w 0x1c0868041042a 0x164361866480b3 0x16600380530cae 0x243473f802b119d)) (q (w 0x854485890f0006 0x3222015c05311be 0x7442e48aab0d26 0x4ec270877f0f3a) (w 0xaa41a181d309ea 0x2b3202ec39b0abe 0x464151814d0f3a 0x23e41cd805d119e))) (q (q (w 0x243c46f890b0056 0xc01c8059121a 0x434020821500a6 0x390428c402b800e) (w 0x199402cceaf0a9a 0x17608680410cae 0x206c05f909302a1 0x171c68a87ff17fa)) (q (w 0x23f4489839b1692 0x464151406d8636 0x3f1451388d1103a 0x48c18d806d0206) (w 0x8540298003110e 0x338c444810d0082 0xe4015805d0cae 0xa92015c87b000e)))) (q (q (q (w 0xcdc421811302fe 0x14c427982831122 0x3408b84e68083 0x12b433381d901ba) (w 0x17608686570006 0x10647185f10081 0x5a444880bf18e9 0x14b42a485311f06)) (q (w 0x1dfc3ce87c1060a 0x10446381190546 0xc471805d11b6 0x58a020c47300a6) (w 0x44c771405d86fa 0x39fc298888f00db 0x3622041c04100ba 0xc142968b2707ae))) (q (q (w 0x26244fe8a4d07ce 0x13543ff87fd1002 0x104041887d02c6 0xa92020c8810cae) (w 0x2244041c1130306 0x238c279833706a6 0x19b4531868a813b 0x33a41518889103a)) (q (w 0x17c404e88c70232 0x276029800311c6 0xd0c18d81f11c65 0xac02e809c815b) (w 0x63202ec039000e 0x234469888902b6 0x23629f80530006 0x406206ec30f06f1)))))) (q (q (q (q (q (w 0x394c2e7817d0e1a 0x1da44018cb117f2 0x268c5138829104a 0x4bc44483850636) (w 0xa0429f81310be2 0x3b6001815a81d7 0x27402e80eb0119 0xe4003802b0082)) (q (w 0x1bc7a14041910e 0x2c54449805d82fe 0xe14449408d8a62 0x23b467480ed11ea) (w 0x232408c83a7011a 0xc478810d06fa 0x23cc02988d90502 0xe4003802b0082))) (q (q (w 0xae05b88fa800f 0x2072020c0b710d1 0x19b42af8a810532 0x2766638da8811b) (w 0x2dc46840eb91ae 0x25bc6958e8a81db 0x45e2568ce5075e 0x195c3ba8b4701ad)) (q (w 0x8ac00340d7895a 0x4be0b38ca48247 0x17c4097817711f5 0x4ee44381630552) (w 0x172c0e4800503f5 0x83c7c689f91db6 0x23ec47e8c1f0336 0x4ec06080cb018e)))) (q (q (q (w 0x136c33385b701ae 0x1644386570006 0x2d9a097c2a9025d 0x4ee4998b4301d2) (w 0xc8a002c0051111 0xd44103826d0b96 0x13cc09c898d069a 0x21bc2f886b50cce)) (q (w 0xe4002886b10be 0xfbc44386570006 0x36da002c123000e 0xd3434387310b9a) (w 0x13cc0b28ec1103a 0xaa42f8866d0276 0x4ee32b8003110a 0x16dc09fc4431225))) (q (q (w 0xac43ce41518006 0x33020adc1eb1562 0x1b8440588290946 0x1d540ad84a70e7a) (w 0x17dc2fc82250e62 0xc5c154866d02ca 0x119c2378c8882b7 0x108a0afc96315be)) (q (w 0xecc1d6800d1bc6 0x27d40af85c50b0a 0xf40c9864d0eea 0xaa432b89bd094e) (w 0x132c5628db6807b 0x11544fb88290e62 0x19b439e87450dc2 0xc2c2b3815b007a))))) (q (q (q (q (w 0xaa4336816505be 0x4b42438c97062e 0x4fc0a8800307de 0x330a01ec00311fa) (w 0xaa4253829b1c6e 0x17c4279834d0392 0x19b476083e9044a 0x14b407b83d0825b)) (q (w 0x24cc4fe8b43209e 0x8943bc812d0e7a 0x19b41f48ec10be2 0x221c09d803d09b6) (w 0x3afc052403d87de 0xf405f8f510006 0x48c00388870072 0x327c043403d800a))) (q (q (w 0x1cc439985251b6e 0x13cc0b28ec1069a 0xf443585f10cda 0xaa444380030072) (w 0x103a01ec0050246 0x32c09c89130b8e 0x243447188fd0d7e 0x127c1ac40a58006)) (q (w 0x4ca07bc8f911b6 0x22405280f70be2 0x22633f88870cae 0x21ac7e18f7f10d1) (w 0xe4002803d0112 0x1c44381230006 0x422c73288fc800b 0x3bcc3ec80bf0196)))) (q (q (q (w 0x66c54085c71046 0x246c7bf866d1226 0x7cc47188d31dd2 0x3ba4470403d8006) (w 0x3a2a044c91711a2 0xa9c04e40a58806 0xc9c1d880a50612 0x10b4333800b001a)) (q (w 0x195c06b88e711ae 0x3dfc04484ad110e 0x27f414e8bf6813b 0x2dfc1c98a710faa) (w 0x3dfc044809d017e 0x3eac372409d910e 0x172c1d18c4907ce 0x100406782cf0fc6))) (q (q (w 0xd8a052c5f11196 0x17d417e83370a5a 0x1f8c41785cb19fe 0x236c20080cf0a62) (w 0x3de2af85f109b6 0x3ac3288cdf1b51 0x195c05280f71dd2 0x226044803d07de)) (q (w 0x24044658ee911b5 0x2747bf80890196 0x220a044c887007a 0x3ae336809d8fea) (w 0x374c15e84b71a55 0x38c41d88bbb001a 0x3ac05f8b7f13b6 0x3dfc2b280ed085a))))))))) (q (q (q (q (q (q (q (q (w 0xf426d86570006 0x3de25683ef110e 0x36b418882bb1099 0x32c64b87f50446) (w 0x3dfc07687b90056 0x221c01e84db0cda 0x22407b867f07de 0x21bc7bf80408057)) (q (w 0xfbc42f885d1dd2 0x221c01e802b09b6 0x231c28888ce8057 0xac48889cd1112) (w 0x244c06587f4807b 0x234c0aa8e8311fa 0x2342020c003121a 0x2267bf8a891fb6))) (q (q (w 0x8c637849300f1 0x2dfa011c5b70766 0x1e60758211017e 0x1e43368f510139) (w 0x1042f880891efe 0xac01e866d110e 0x21a450c8eb2807b 0x219c42e8e830512)) (q (w 0xac01e886b10be 0xc01c8887000a 0x15d2002c123000e 0x249c4018fd70862) (w 0x1d9429685251f4e 0x179402a895f0ec2 0x21ac4898f370336 0xd0c154828106fa)))) (q (q (q (w 0x24647ae89148057 0xd0c015803d90da 0x338c70388888057 0xc1be890d1226) (w 0x3dfc1a1802b007a 0x292015c6570006 0x234406b88cb0cf6 0x234c0128f7f11ae)) (q (w 0x195c001885d11aa 0x17c44fe8306807b 0x39742ec86168083 0x1d7c39e87fd0d32) (w 0xcdc19e83470082 0x1062f882811352 0x10403cc6ab01b9 0xa042988895024a))) (q (q (w 0x2762f8845e8113 0x5e404e8f510111 0xa0403c40898cfe 0x1e4840804080f3) (w 0x218c42b8389015e 0x19fc0b185310112 0x159c09c86c3022e 0xda401e853f0cae)) (q (w 0x35c48b403d8056 0x17241fd404191f6 0x154286808f1f82 0x27402080798336) (w 0x9614085f1004a 0x17c4012807910d1 0x221c140803d02c6 0x1400381230072))))) (q (q (q (q (w 0x12646398e5c804b 0x157c2f887e30ffe 0x16c0838578807b 0x29c41f181710032) (w 0xf44f38927041a 0x72c39686f30eee 0x1540478fc1038a 0x22142f888830336)) (q (w 0x136c01583ef0006 0x48c0028f7f0502 0x26844d54019800e 0x2eec18d82ab1c52) (w 0xda405a802310de 0x8e001886b0be2 0x1ddc60e84010079 0x7140e5872d0e5e))) (q (q (w 0x21a402a808f1f82 0x17c40aa88630046 0x64435886710ba 0xfbc00180390502) (w 0x1c09180050056 0x16443802509b6 0x171c16182c10e8d 0x23840468a810062)) (q (w 0x6632b888703e6 0xd4c05f81491121 0x34b4279812f18de 0x11e2011c8870be2) (w 0x122012c84318de 0xa8c3fe8025012e 0x221c2f88ce911be 0x238401188c70232)))) (q (q (q (w 0x8ac09881f31efe 0x2dc46f402380a6 0x238401188e70032 0xfbc44384db1efe) (w 0x66029813103e6 0x8e4438e83023d 0x1400c822b02c6 0x2342015c039000e)) (q (w 0x10941be82810812 0xdec151875e8063 0xabc843403d8502 0x108c01887990226) (w 0x8ac0b181f51d02 0xabc84440318032 0x2c5c3cc81190a62 0x8ac0b1837d0062))) (q (q (w 0xbcc44440318032 0xdf446888cf1c0e 0xc4115801902c6 0xe400380050056) (w 0xc6c86888888083 0x4643cc8169007a 0x8ac32b80310082 0x1401581630032)) (q (w 0x164438039000e 0x604003c6571df5 0x85a00cc00510f2 0x182015c1cd0ede) (w 0x1444188550c16 0x142d881630032 0x6414888768063 0x6601880050b62)))))) (q (q (q (q (q (w 0x1bfc7d587251619 0x50c149839f045a 0x66c0ff88a31ad6 0x75c441403180ce) (w 0x1400c8006807b 0x1fc444400790f2 0x10678d80048033 0x660bc80390031)) (q (w 0x406439088210da1 0x28dc5b580c70182 0x165418d866d143a 0x23c447788f50336) (w 0xfdc00180410032 0x5e401c800500ae 0x145c2064019800e 0x2272020c4bb1102))) (q (q (w 0x233a024c8d3052a 0x15cc36f405583ce 0x2c340cb8277041a 0x1540a3819b0abe) (w 0x1b843ec8e4b0092 0x20a441187690e46 0x222418d8a27015a 0xc01c80670082)) (q (w 0x23b2020c0050cae 0xfdc32b804103ce 0x64003800500ae 0x15c1fb803c800f) (w 0x2154002800710f6 0xfbc65e8878800f 0xf671788888033 0x10632b85bd0ccd)))) (q (q (q (w 0x1a024cac111f1 0x23f2003c0050082 0xee47889130076 0x1c943f383a51105) (w 0x1d2c3a789e7124e 0x136c1a1803b1eda 0x13c2d8800310ee 0xee036815d00ae)) (q (w 0x222202ac2191235 0x3c5c43b805503ba 0x15c30580030076 0x18ec09a403b809e) (w 0xc6c336819b1bc2 0x16e478891b1226 0x5ec1c8805d1089 0x20a441187690fb2))) (q (q (w 0x16c444831b144e 0x21f4089810d0006 0x1b401d8e931a9a 0xee02780570cae) (w 0xc4c3f385d71105 0x3db4519874f0632 0x21dc15483430392 0x27342d88173110a)) (q (w 0x17600186b11e2e 0x36a2030c05511a5 0x1b60308b1703ba 0x182c001805d1cfe) (w 0x1e601d8057009e 0xec02b805d009d 0x224c3ec839080bb 0x289c298805b1046))))) (q (q (q (q (w 0x36a4749887d0636 0x13c305800300da 0x17403c803b00ae 0x16e0f088808077) (w 0x220402ec65703cd 0x1e64e688c680db 0xee020803b00d9 0x1a020cc8111bd)) (q (w 0x1601c80050076 0x17c44fe82b71721 0x1f5c2ea4007878e 0x1ff44198b5f2012) (w 0x14dc3f3881d0faa 0x3f2c2af800709de 0x24a201cc5c70cda 0xee219842f0852))) (q (q (w 0x1b639087ff04a5 0xdec74f822f0e65 0x289c34483571aaa 0x1c0449e895b0ece) (w 0x1fe33686fb0df2 0x24f4060801d02a5 0x1d2c524824f13ce 0x39441a183b70256)) (q (w 0x19b418d82a901f6 0x289c60a8688803b 0x52c80c40898cda 0x32c0a189410df6) (w 0x23e18d8158811b 0x377c00980151329 0xc6c046808f027a 0x106c39d84a10196)))) (q (q (q (w 0x271a00acac10a0e 0x4122046c2a90392 0xa5c261408f8eb2 0x25e1e384a10662) (w 0x42c461d84890e75 0x1d9441287a31066 0x1459a409d8636 0x2382056c881014b)) (q (w 0x236a05ac86900a6 0x121205bc86300a6 0x2344060c539211a 0x234c29f8669031e) (w 0x29fa06bc6bf0006 0x3761c6838f0472 0x17c44ad82e51ee1 0x2394029886c81d7))) (q (q (w 0x173c2e68f1281db 0xcf43368281152e 0x68207bc94d068e 0x2ec09c41078d7e) (w 0x8405980e28177 0x1054085842308b6 0x28142a68515093a 0x30241d780bb010a)) (q (w 0xacc24240218b6e 0x19a40c785391106 0x1afc00188850a7e 0x21ec05d8882810b) (w 0x21dc04285a51f86 0x1afc001888518ba 0x216444805310aa 0x73c40381fd1391))))))) (q (q (q (q (q (q (w 0x13fc3428317063e 0x2ca454c8bd70a0e 0x128415480fb1de2 0xe41ec40b3878e) (w 0x21dc32c81611106 0x2214083887b0166 0x14c42a86bf0006 0xd6c62880dc8073)) (q (w 0x3d432c88710566 0x16944a7887701d2 0x14c42a8003110a 0x2ee7e18ef48167) (w 0x1b47d983cd148d 0x33c3418ac50fc6 0xa8416782090e8e 0x3a0c44185c70336))) (q (q (w 0x2cc43d80bb10ee 0x21443e84370072 0x1afc42a85111112 0x1443f853f00a6) (w 0x222201cc003110a 0x220a036c0ad0142 0xc44282e31fc2 0x1443f83c720ee)) (q (w 0xe443c8003110a 0x21ec1b09076810b 0x21e40018885010a 0x221c056806d0072) (w 0xc1388884810b 0x221c01c808510f2 0x14cc04440a1815a 0x14fc0fb88230a6e)))) (q (q (q (w 0x221444388790502 0x430a059c4bb0006 0xafc4388e5f144a 0x25340b483370692) (w 0xc6c059885501ee 0x221444388791c0e 0x26c07b40b38006 0x2cc43d81ab0042)) (q (w 0x19fc002887f0142 0xe405888790636 0x221c042806d015a 0x272010c003110a) (w 0x14dc29985a10f3e 0xc6c4a68347067a 0x221c00188850502 0x8c43d409d90fa))) (q (q (w 0x2140588021013a 0x221401c887900da 0x14056887f110e 0x2fc5be40218006) (w 0x14c46c40238622 0xaa407f403990c2 0x216002887e80db 0xc4718c5d11a5)) (q (w 0x26640298890813b 0x1b61548db300da 0x286448805310ad 0x2c60298c5d10b9) (w 0x72059c93d0111 0x14e4055853302ea 0x1d4010401d81f6 0x74444407590f2))))) (q (q (q (q (w 0x2ae002849a803b 0x19b405dc1090e95 0x33e321831b1ca2 0x8430580ab0039) (w 0x21dc04280ad00ea 0x76010818118fa 0x2b203aca4b0969 0x76010801d0d76)) (q (w 0xc04289fb1109 0x10446c40ab803a 0x182c05280ab197a 0x15dc46540418042) (w 0x37646784b51112 0xc03089b511e1 0x23b2030c0210c16 0x38e3588577135e))) (q (q (w 0x38c5ae8c8111d1 0x242a071c4b51112 0x233c476820b005a 0x33c46440f58c16) (w 0x3d435d8c810cca 0x2ac05280e300c2 0x84042801d0082 0x3c402440cf800a)) (q (w 0x23a2024c8cf11f2 0x12464088c900ea 0x18405280e3019e 0x8400280410156) (w 0x2202020c01d010a 0x21e4052804118ba 0x8dc213873a8093 0x1c043c2876715e2)))) (q (q (q (w 0x19c39f81410dfe 0x18629b8533078e 0x1ac402086591b91 0x8ea03ac8830042) (w 0x2ac4578853303de 0x72c06387890fd6 0x26fc018836709a2 0x7403380750336)) (q (w 0x1240b18085078e 0x5a422b88808063 0x14ac01086b10062 0x2cc3b04031810a) (w 0x1fc07780f908b2 0x14ac299853700c2 0x97c55240618636 0x2244118a4d15e2))) (q (q (w 0x5d41e385330a6e 0xc4444831b00c2 0x14ac25d80210c16 0x21400e81630092) (w 0x84675887a8063 0x18601880410cb2 0x23b203ac18708ad 0x1fe01685b1173a)) (q (w 0x23bc48586bb1361 0x17446fd407f80fe 0x256c3ec827704aa 0x207441186e113fa) (w 0x14cc29b80891052 0x157c1bf819b0636 0x12404284bb0cda 0x1964018807f003a)))))) (q (q (q (q (q (w 0x22240b180210082 0xc643e80a500c2 0x2c4c1b980ef0955 0x12840658163129e) (w 0x7600e80850062 0x5a444086bb1375 0x294010801510f6 0x1b6427f84f9003a)) (q (w 0x12429b80cb0636 0x560428031096a 0x76001809d1219 0x152018c01510a9) (w 0x106010860b0006 0x12644081e10041 0x220402ac49b1111 0x62442f4061800a))) (q (q (w 0x7cc03684570306 0x1aec002801510fe 0x26e4291406d8042 0xaa41a18a2b09f2) (w 0x1b402081c90636 0x1b633f80210d76 0x14e441c807510ad 0x66c07287210d52)) (q (w 0x196433085b110d2 0xc6c002887f10ba 0x8435d80b100f2 0x14e44474085802a) (w 0x1b404289cd0fde 0x8435d887f00c2 0x1405288810092 0x84071887e80c3)))) (q (q (q (w 0x3204430406d800a 0x282042c021002a 0x1400a887f0a72 0x28b432180ba8113) (w 0xaa4010807f0cda 0x19fc02081c90636 0x10418d826d0092 0x19fc04287ef0112)) (q (w 0x2204010804900da 0x2322020c061014a 0x18402089cd1902 0x8405288810d76) (w 0x29402d404190fa 0x59439840498042 0x412404b834d06a2 0x72425a866d0a6e))) (q (q (w 0x23407e86d10eb2 0x1c6c4c281f3078e 0x21fc02084a10552 0x16e0248005002a) (w 0x18642f8d6f10b9 0x16c030805300f1 0x5405288810d76 0x72c068405b8042)) (q (w 0x3340ef87d50fba 0x66c7d8855f018a 0x2d47c781e30736 0x10425a81f300b6) (w 0x1400a804910fe 0x1420b887e802b 0x8435d84f90aaa 0x16e05288810062))))) (q (q (q (q (w 0x29342998c070069 0x87c7f98823018a 0x1aec29c8537144e 0x12d400a831b0042) (w 0x29444080310082 0x58c002887f078e 0x26bc43d805b0092 0x1601080ad0d76)) (q (w 0x5635e905f08ad 0x60c0888b830209 0xfb2010c6590006 0x2402018c40b163a) (w 0x14ec6be40358366 0x23e2020c50709fe 0x7240234049806a 0x21dc44284d50686))) (q (q (w 0xa2023c87b110e 0xa600289cb0cae 0x14408a405b9112 0x254c4404051800a) (w 0x16c00280df166a 0x10c208405b9112 0xebc0dc83df0b6e 0xbaa021c0050cae)) (q (w 0xa7c17780618016 0x1e6070828c80db 0x1fe1a185f11b49 0x1fc42b82f110b9) (w 0xc435855b0a62 0x3b8203fc0050502 0x1fc433808582de 0x10c43083a110da)))) (q (q (q (w 0x854444805b10be 0x3a41a1830080ff 0x224c1788b671192 0x23cc47882810a62) (w 0x10c32b800311b2 0x221a044c0050742 0x195c58580890f8a 0x233a044c3a1095a)) (q (w 0x19c1408ab300da 0x237c057890d121e 0xe84044808511da 0x1fc00186570086) (w 0x1410a888900b6 0xd0202dc8891bba 0xf6c1958259037a 0x63c0d78659053e))) (q (q (w 0x16c073406d800a 0xefc584405b9112 0x215203fc005047a 0x17c428440098012) (w 0x260028008810b 0x942044c93305cd 0x1e2046c22901b2 0x355c7d74079800a)) (q (w 0x1f341ab852506ea 0x1c04381895b0ece 0x23204ec52d0df2 0x214442408d800a) (w 0x169444240a58cda 0xd546ab8db68157 0x1c7c39389330f92 0x274590814305fe)))))))) (q (q (q (q (q (q (w 0x5e403381c91566 0x139a04ec0050686 0x284056ce4119ae 0x19b42f887e506a6) (w 0x7cc0e48657095a 0x16c1c383f701da 0x2be002821500f2 0x2174435808510d9)) (q (w 0x2cc086843a8167 0xc02d866d07ee 0x85432b84ad00f2 0x2212057c87f015e) (w 0x21dc43d8881013a 0x85402180030ace 0x92c443409d80b6 0x21dc1a1887b110a))) (q (q (w 0x390400681e50136 0x4c4001809d1c86 0x1e410a80430cae 0x3954311802a8087) (w 0x31dc2bf83b516e2 0x55c1df86690c82 0x16c33f81af031e 0x21fa015c0050006)) (q (w 0x21e2021c0af0086 0x21fc02186571ad2 0xe0c12e80448137 0x143338669077e) (w 0x23741ff800d008b 0x6bc10a818f011a 0x2b4438409d800a 0x1e432b84ad0a62)))) (q (q (q (w 0xd4c0568898815f 0x2bc48785f10fca 0x1e432b84ad0392 0xc442805b0cda) (w 0x10c04e809b0b56 0xaa021c87f10ee 0xb2442a407986d2 0x1429588810d76)) (q (w 0x2762d2887a8137 0xc021809b110a 0x2812016c02d00f2 0xebc2db804d1812) (w 0x214443404d800a 0xb402d866d00f2 0x3e82016c003110a 0x24cc7a24079878e))) (q (q (w 0xb601688768137 0x17c0fd801b07f1 0x10a02fc77f0e3e 0xa2c01c40ad8a56) (w 0x2be002805b0cfe 0x23400680450055 0x140c783ff035e 0x16c33f828a8057)) (q (w 0x38744404045800a 0x28423f8c6e811b 0x217c06f853917d6 0x7cc1e380ed00b6) (w 0x318a059c005015e 0x2fac0e080a104d2 0x1afc33286450a72 0x2bc1e3802b0166))))) (q (q (q (q (w 0x16c0f9888101da 0x237a050c005011a 0x21ea026c8d9009a 0x28404685a5008a) (w 0xb4056802b0086 0xae43b8003110a 0xb62d88c7f1669 0x196443f806105c5)) (q (w 0xac002829f0896 0x234050c52b0087 0xa7c32c8060811b 0x28c4e44061800a) (w 0x355422484271a32 0x14cc1ab8aa507f2 0x1c044ad87850ece 0x227c1fa86f90dfe))) (q (q (w 0x23cc61180670a72 0xc32c886d1232 0x882051c0050066 0x224c056c3450236) (w 0x23c43848539066e 0x2be00280330006 0x14e419b80ad10ad 0xcc001886b0e12)) (q (w 0x6fc3b540ad800a 0x1c943b38b8d04c2 0x21c41fa86ff0e02 0x2bc05680670a72) (w 0x28c14080330cb2 0xa7c22580610086 0x144050808d008a 0x14015806d00b6)))) (q (q (q (w 0x243c62e88e4808b 0x2204058885e80c3 0x346fb805e8147 0xe4c2138413003e) (w 0x1dfc4488af1154a 0x14dc00385390a66 0x12ec2b3804d078e 0x10c00e865900b6)) (q (w 0x114051808d00c2 0x28414f844b00da 0x1401582df00a2 0x76c6e88e62800f) (w 0x10c32c800718ba 0xac050829f0896 0x7643e8007800a 0x17c404281c909d5))) (q (q (w 0x15242928d7e803f 0x1494788402b8a5a 0x24f456b82648087 0x3d9a022c0051312) (w 0x40cc69281e908e2 0x1f0c41789b70dda 0x14b402287610e96 0xc4418a831d0a4a)) (q (w 0x19b40d78179143e 0xac343404d800a 0xc7401387cd1052 0x9e0bc866d143e) (w 0xae3438d290d15 0x21fc33480011e45 0x63c44480071efe 0x16e63f837680a3)))))) (q (q (w 0x63c02888c511fe 0x19a2028c889000e 0x1c2db805b1e46 0x1c46288fe80b7) (w 0x3b2030c05b1112 0x22240018f1b008e 0x12d443f805b00a2 0x3dfc59a405180c2)) (w 0x1867ca887e80b7 0x3b41b4806d8a56 0x14fc028867f005a 0x5b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,231),(2,53),(3,1876181),(4,1581080),(5,118209782112297),(10,72846082625987407018967064),(11,3800484190580992712726),(12,13489799232),(14,1876052),(15,508963387104223273),(16,8597196148882070036633),(17,57127242399285560157085718),(18,7464521003396424211307206332121129),(19,20771459311632247203994928415039103001),(20,139102651064473),(21,940944446718709459339522572364),(22,1031424377742958616),(23,574473397053909695616869638196),(24,70126184003807081819349188),(25,100609676443681),(26,1013426472713093184),(27,4612194981816908103740),(28,109955995140120),(29,4169459612149284053069),(30,132505581199484),(31,7748152836864412503717249489895463),(32,309518863766134897506087436319),(33,5679314875082640783678636988563481),(34,8458339278118914870601858576777301),(35,72544035579971644418433065),(36,954831297166606400),(37,138001326964788),(38,315820088189588765655977944754791429505049),(39,1253440),(41,1581209),(42,15101247612),(43,16174997544),(44,9482639882014663319688),(45,15369576545),(46,16175079639),(47,15200445917995127324677),(48,1135039062526656598),(49,693315942613850076918548578326),(53,1294423),(54,1135039062526656609),(55,87421443252359),(56,125732085661053922656460825),(57,64684541936372975169208372),(58,9445818456958840332433),(59,139104731668520),(60,3800421132487614603286),(61,1139511322648936488),(62,968384431541919796),(63,139103791751332),(64,1860048775423705126),(65,69521536631058230643253401),(66,4501514517372234817577),(67,4612194981816639815757),(68,124825391219775708923764774),(69,118211795861704),(71,309513120556767426531526107140),(72,7932955723595909308551),(73,15348200035463169908804),(74,1153027618150424628),(75,140211623058158282380569559946671958409222),(76,126035128889805807785943092),(77,15237506057471640518678),(78,7379161548077886939161),(79,69521647297970637164478537),(82,8486065285986584551465),(83,1878068120661958733),(84,5111761501465225093724939937620132),(85,8485894127209840713753),(90,125351036977176),(91,116553870213144),(92,1842040971433844782),(94,968358592548855860),(96,42539210820818770106483111925218205750),(105,968378385771298868),(106,84122639949876),(107,557131355064395384474229456936),(108,117107988783156),(109,84122639835188),(110,819723308345516086),(111,117108257234996),(112,117107988668468),(117,124826203070192278257057847),(118,131948912050200),(121,42540407629094653273488819960527028425),(129,4612194981816908349513),(130,4990049712076604849407683971981462),(134,14429659283),(135,9076667379610039926836),(142,569521334664975459652079419465),(144,549495786166476847),(147,968374534258720808),(148,100066161860671),(155,309519165776233375328805388353),(171,16510656552),(177,102),(181,487303127007544443287889510947295469166636),(182,15101255804),(185,86867928686625),(192,16175145000),(194,88521356869648),(197,95118829191208),(199,15638241320),(209,109958679560256),(210,128108474212392),(212,128104984256552),(214,90718635196456),(215,125905154768936),(216,9076667382909312073768),(218,1049422835011190824),(221,1026915284114505769),(222,100616522227752),(224,1031430429486719028),(225,77378632022200064992854032),(234,1035923583015108649),(236,8855486620552901754921),(237,9076829514694921470004),(239,31133566489239492302782500),(240,16175079464),(242,135254359924883),(246,1139540462862303411),(249,6845628440),(252,1015895),(256,689131016531509288),(257,3209981195393813356548),(265,911196410071675537309932265496),(266,15369691176),(269,279805582297348167637781389332),(270,69521167633117014746521641),(272,104465886789684),(277,14430052392),(282,111232981829720293580980269),(289,4169428086949677555753),(290,4169450606049742061616),(291,103366375022644),(294,103366039732276),(296,97867541938228),(301,9076766462650870865972),(305,106115557072948),(307,16510427176),(317,103365100077108),(321,34155954870281758073757713),(335,12282388532),(348,103366375276596),(355,9076622330418150146100),(356,1153038616018231348),(360,100616321007668),(362,4501514520123564228670),(363,103366039601204),(364,139100905914420),(365,9076662876008936013876),(366,1107986125392363572),(369,15369429032),(372,846760851511083048),(373,74356870965618727242055812),(374,1031422181135917108),(375,968391030155026484),(376,532369531115534466318107836464),(379,2515298598248603967193475201966124),(381,2892073),(385,10773389486384832880644),(400,283760315320401964),(402,77379665039916024704958480),(404,14228095063),(406,1026937826451808308),(407,968380035038961716),(409,959382182840803380),(412,106115556671540),(413,309514329408746014522569121817),(416,117107988676660),(418,104465886666804),(427,1720443784045010991),(430,8449478085501089120308),(431,105015642783903),(432,13490380840),(434,864796144500588702),(437,13245325257006199382081),(439,140752858046665),(441,31133049957863237821300743),(443,14362312789),(451,819690320177823768),(452,968374535332282392),(459,1044952222545420340),(460,1139537163924963430),(469,968361891083739188),(476,37783101327068511701778476),(477,15504023735),(478,720660062750679092),(479,135802303840308),(481,1031424930250530868),(484,1107986123714625588),(494,135802303709236),(496,74659729681894429093560372),(501,968361891486441608),(505,14430150749),(507,16175112407),(514,107603732989098573951705156),(525,224306412503116),(527,117110606028852),(528,13208837091175975665687),(538,1031430430359216180),(551,2515298598550724750642088180449300),(552,9076694401206528942132),(553,69122371079414176226451591663152603161),(558,1139516821348810804),(565,118209782145054),(566,945823972746265074029241401375),(570,12101501001654058950673),(574,7140240110045289796707033200984080),(576,14227914836),(578,77378373619193386508279909),(586,138552692973661),(589,16980386006),(599,15385147566806989971524),(602,8322211925),(607,968382782542872628),(622,1612349146651091027),(624,279807093676109726595594854462),(626,14430027926),(632,495452588222111782),(645,309511307094183467151689850905),(649,37783101291044113534861397),(656,16175136961),(679,569512868974450638629460688968),(689,9076766458802043297844),(699,16980386005),(720,37783101318059662709833774),(722,3800421132487614603289),(725,15101255744),(752,2398355975300804952081),(762,13208377720165357707305),(767,37783433323410446352719904),(772,131407076245681),(776,252565763055637102942576877574),(814,3210075772637134831660),(830,115154353777909426801123369),(843,13134644785966536564809),(868,216055242866692),(869,127008023060630),(873,224851335888900),(878,495449840583925815),(883,1544748417559986184),(884,3350793),(886,106390084249001693230407705),(894,3449113),(896,3514649),(897,3547417),(900,37783101291024319976439840),(904,3252517),(906,3350821),(914,3481897),(916,3547447),(919,217707194990636),(920,222105241501740),(925,222657145061452),(948,3547457),(952,10330568516987066195975),(956,3252551),(966,1896082519909613618),(967,217709342736460),(969,3318097),(973,1825632291588037695523162335420437),(986,1783487578738401321),(996,3514721),(997,16980386007),(1010,4501501006573151379494),(1011,3481959),(1025,3481969),(1040,10920936384940078211079),(1059,13577312605488041173069),(1060,16175079607),(1120,118209782268054),(1122,1139543212245549256),(1171,3416421),(1172,34156213174253781957345348),(1182,3416445),(1183,8412152194057900466201),(1184,19647332235236435579535368),(1187,1720442135448969278),(1197,3383679),(1201,37783433377478385121067088),(1214,279807697917532493240246599712),(1220,3416405),(1227,3449173),(1230,210015110414398),(1236,4501500985682430394400),(1250,6652853204897370955191805829775366),(1252,3320765255823988736044),(1253,2097367),(1258,968384434159108228),(1263,108202661339699891323461673),(1275,3514709),(1278,3383655),(1285,633901471333153050184327495877),(1290,100615582834820),(1302,1396151622304153638),(1307,4612100385331395133472),(1309,116558836539476),(1318,3449161),(1322,900803498021822473),(1327,3449129),(1344,1711436585461653596),(1348,8855464076159572877366),(1351,12987016787981905764384),(1354,37783433354935644885319712),(1357,14020088513050473668653),(1373,122113314206227216806109216),(1377,8412616117598292582454),(1378,1711436586065436741),(1386,126454441230433),(1390,29319845686892426971840520),(1397,12544240881519320178708),(1398,34156213124709237045723168),(1399,279804977834523939713378205728),(1402,12618036865012607426579),(1403,32644723813294625893433412),(1417,255041945365640247503338283028),(1434,1753185),(1445,135254359851091),(1473,824256600089026713),(1475,7895918115861831000198),(1477,22064667280066536146149396),(1478,10920801280799883444249),(1488,105565935476894),(1492,15101255873),(1494,309521886228262385869476298788),(1500,15385039467770273890324),(1501,118209782145156),(1504,2810153),(1507,37782363340203724858834988),(1508,4612194981816908087334),(1509,16510656713),(1510,33249260460539738727956502),(1512,9076694401208206639236),(1522,1153027619224346784),(1525,309519165776170312837313724457),(1526,4612194981816907989030),(1532,1657386792527913008),(1533,1860048775423770686),(1543,87971199107205),(1548,1153027620096696465),(1552,1035945576267300947),(1562,210014103363639),(1572,1612349146651205670),(1582,15101075639),(1584,9297667976539134197798),(1585,9445746381770133438623),(1586,116558434312327),(1589,118210788843673),(1595,1112516666678870180),(1599,1900759),(1600,16175079625),(1606,881501563282706316697627066372),(1608,27808430103891370167140360),(1613,13208377720165559099433),(1625,11806353092075787198481),(1630,12952928328),(1631,1824004580007124998),(1634,4612194984565821636688),(1635,968380035039117471),(1636,1396163717401862163),(1653,139104731668681),(1654,118210855485512),(1659,250090185208498719256916205588),(1660,119996218156261733401092121),(1664,3137817),(1665,13134644792563942072388),(1666,37783433323421443952320585),(1667,1711436585461653564),(1668,126035128889805808591347748),(1704,563009331411771440),(1705,14020088513049668231213),(1710,10330505466592283009044),(1711,4612100385331193577503),(1719,132506520658103),(1722,37783101291024319036784671),(1724,14429773959),(1725,14021056788617746849869),(1728,1819489987478298665),(1731,208919893876828),(1739,13208377720165357969481),(1740,89464311009554755215458329),(1742,4612235513113841639501),(1745,138553499295951),(1748,138549069316193),(1750,125354929586273),(1754,1616826354777866278),(1755,27179884620),(1764,140753999110373),(1766,9482761489100945563840),(1767,824246153117843588),(1768,100615985488004),(1770,139104731668709),(1774,16980304065),(1775,1842020078028251140),(1782,77380144848956865694474416),(1783,2292184663154700393794776561139737),(1785,34155954825252360077754390),(1789,1603340847884836900),(1803,1835095),(1806,16175112417),(1820,15571099841),(1824,14430150791),(1825,132506520920279),(1837,2695489),(1838,13577312605486631624745),(1840,10920981420936486133777),(1854,1900727),(1875,15385147569556507369540),(1878,118210789040281),(1879,14765711573),(1882,13134536697925339783204),(1893,732933046185684404675587416102),(1896,12987016787981905371153),(1900,114859759342613973703311405),(1903,1153054010858741905),(1909,1657386792527601711),(1917,135256105353409),(1924,12986944723789791436832),(1926,732948758531360015135107252228),(1929,391854952915779628),(1937,1157541660789178452),(1962,4501514517372033490985),(1976,1720443784716410942),(1977,279800745155142597782351831044),(1978,4612194981816908103728),(1983,15369691337),(1985,102762089251001896586608646),(1987,1603372184301789285),(1991,31133566511758590756855849),(1994,1135039062526845120),(1995,13577366650333441073200),(1999,1441187618107940889),(2012,10920801280799883427865),(2014,106115557081140),(2020,1607890078721253479),(2021,13208377720165559361609),(2023,37783101313563211451580452),(2026,10921215625709966663705),(2032,4612194981816908169281),(2034,125354929586263),(2037,12544240880419607224340),(2047,1107989974220161063),(2048,202317723459632),(2054,309519165997544756920166375479),(2055,11806479219254303899693),(2060,222105711403052),(2063,63169768658624990138630152),(2064,1612356293946564646),(2066,1012738319093439253095324467204),(2067,224306211176524),(2073,1720442135247331383),(2076,1711436585125814331),(2084,1783494178157273166),(2100,9445746381771073093791),(2116,88520953937936),(2125,1842018978516606982),(2133,2535531483601038758157806876155925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696165 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c791836f1669 0x12d401e887e80a3 0xbc13d403d80a2 0x1c4628888805f) (w 0x140c026403d807a 0x9a026c01d0b62 0x159c00e804d0a06 0x16c4290803d10f2)) (q (w 0x10a013c877005a 0x1d9c37e87c91e12 0x221a016c1790ec6 0x1c0174027804e) (w 0x85443f402f800a 0x724040403d896a 0x11c01e40438686 0x9c30580031efe))) (q (q (w 0xf600e84b510fe 0xda4305853f00d9 0xf6013803d0cfe 0x140d7818f005d) (w 0x215401e804e805f 0x3b4417d8e60808f 0x1460028338809b 0x209c3e48a8f10f5)) (q (w 0x3312036c66d0d16 0x14942d0806d0a8a 0x20744ad8c350a5a 0x924028866d0d16) (w 0x21e403f8fbd092a 0x6bc01783110be2 0x22140028007031e 0x9c01e800300b6)))) (q (q (q (w 0x23d435a81c2805f 0x14948064051800a 0x11cc296808712c6 0x20ea036c66d0be2) (w 0x21c414186b51832 0x140c43d84950672 0x61422e407f800a 0x2fc438835d1112)) (q (w 0xf141e589891f06 0x159c0288def08a6 0x17c4298807f009a 0x7402d800710f2) (w 0x21ea026c0050392 0x13433687e500da 0x7242f8853100fe 0x7402d8879000e))) (q (q (w 0x9c0178003110a 0x9e43b803d008e 0x942017c0050499 0x1416b403d800a) (w 0x1360028262808f 0x352028c00504f5 0x1406c405b800a 0x1fe00280da80db)) (q (w 0xa7a043c00501c1 0x140d3408d800a 0x28e00282b88143 0xb1a056c0050441) (w 0x1416840af800a 0x2ce00282468163 0xb7205dc00505b1 0x1417640c5800a))))) (q (q (q (q (w 0x32e002832c818f 0x24fa066c0050665 0x141a240cf800a 0x356002832481a3) (w 0xe5a05ec0050179 0x1410140d9800a 0x38600283aa81b7 0xefa071c0050779)) (q (w 0x141e140e5800a 0x3be0028f0c81cf 0xc0a078c0050791 0x141ee40f5800a) (w 0x3e600283e081ef 0x107a07fc0050641 0x1421a4107800a 0x42e00282da8213))) (q (q (w 0xd02088c0051919 0x140874115800a 0x45e0028450821f 0x70203ec00500f9) (w 0x14197411b800a 0x2560028094823f 0x26206fc00501bd 0x1425f4099800a)) (q (w 0x34e00280d28247 0x76a095c005035d 0x14039412d800a 0x12e002804a80e7) (w 0xca097c0050359 0x140c54033800a 0x4d600282c88267 0x6d209cc0050ac5)))) (q (q (q (w 0x14174413b800a 0x1ee002807a827b 0x49a09fc00505e1 0x140d84127800a) (w 0x52600282ee828f 0x96a0a5c005070d 0x9c4404005800a 0x2260e48088804f)) (q (w 0x22404b805f011d 0xf1c0e485370686 0x22603c80fd0202 0x23e07280a918ed) (w 0x25e4438e1d004d 0x19b449e8d870089 0x3f600188e2808b 0x1c5436981cb01dd))) (q (q (w 0x106c27f802a81df 0x30c077402b8fe6 0x1b9c57a40ef8192 0xe5481386d31bbe) (w 0x14dc1b98b13073a 0x1c2080c0670942 0x4092038c0a7158a 0x32425080ef1782)) (q (w 0x1c401540a78186 0x8d480082f68057 0x1ff472e86170ce6 0x10c2f880850ebe) (w 0x9a021c2810686 0x36d4810407182da 0x1cc2077c7e50c6a 0x1c20a8c27904de)))))) (q (q (q (q (q (w 0xc10a8097014a 0x54e210809a814b 0x238a0aacf7f10f5 0x27f40a941599752) (w 0x3400780a082a7 0x1ed40c380910e22 0x36645c68ecb04f2 0x20c42f81530e3e)) (q (w 0x195c5d4889103ca 0x3d5419b834d06a6 0x159c0ac81c90be2 0x1c433680270c16) (w 0x25c0aa83ef014a 0x2a2007c003042a 0x190463b80e50d66 0x23a40d281570cd2))) (q (q (w 0x23a038c12b000e 0x69409581570c82 0x3c43f887b0002 0x25c305802700e2) (w 0x1c627880348003 0x19b40428e3911b5 0x16dc0e485f100e2 0x1c600388e90902)) (q (w 0x20e336808502c5 0x9c000807106ee 0x21e2000c00f012e 0x401385b71c72) (w 0x26c38f8e608003 0x6000887a80e3 0x4ac0c780f902ad 0x21600083ef000e)))) (q (q (q (w 0x12d401a80430731 0x21fc00185671112 0x9c0078001010a 0x212013c007012e) (w 0xd601380970106 0x3ac02f834d1ee5 0xf1c03c8f5517d6 0x21fc01a81f30392)) (q (w 0x19b40078001010a 0x21fc0558097004e 0x400780850006 0xfc040400190ee) (w 0x3e4ad85f117f6 0x2b2013c2811f3d 0xb8c0004035866e 0x31c5dd810a807f))) (q (q (w 0x10e000865f011a 0x8cc3bc8fb907a1 0x186c21589c90f1e 0x200c2fa81cb17f2) (w 0x27f40408bfb14be 0x18c433986750a76 0x26a43af87630eca 0x17c414083491f3e)) (q (w 0x39c5e88eac80bf 0x1e6000865f011a 0x1cbc2368d0119f1 0x32fc07a88208103) (w 0x324425787250192 0x33e41ca86fb0dfe 0xfc03385670102 0x11f2041c72f0e22))))) (q (q (q (q (w 0x24f43e686ed1af6 0x33e437d87031312 0x140c6c0872f0f26 0xcec13f827504d6) (w 0x1392042c5031abe 0x39c50a808f822e 0x375443680430123 0x3e5204bc0010cbe)) (q (w 0x25e1b4809707ee 0x432f8dd51111 0x26c298890e8137 0x20428380828137) (w 0xeec042890d11da 0x25c00e8f7f0066 0x360413a826b0136 0x2a52040c03f0002))) (q (q (w 0x20418a8a370082 0x159c13a866d0692 0x7404d803f0066 0x19b44d440418002) (w 0x140c824890d0bf6 0x1147ea88ec8103 0xfc7bf801d0a62 0x297c37e8cf90102)) (q (w 0xd247cf87610ec6 0xcc1dd85b10082 0xfc04b801d0002 0xcec47940418136) (w 0xfc04d8041121e 0x10604b8f7f003a 0x1160628c6503a9 0x1c09280af1182)))) (q (q (q (w 0x432f803f0776 0x4c402088710103 0x20c3984041812e 0xc7418a846d0a0e) (w 0x256c1ab83491282 0xcc03381430df2 0x21b47bf88f3003a 0x2fc01f800b00f2)) (q (w 0xeec48c83690086 0x43e588891c86 0x20444f40838082 0x10472180790106) (w 0x10601f80010016 0x197c298809110cd 0x20e00083690086 0xeec298805f1219))) (q (q (w 0x10400084db0066 0x752041c083007e 0xe2446080c51af2 0x41dd803f0cbe) (w 0x86c44940858106 0x4c40408899113a 0xfc1dd8083010a 0x10402180bf1efe)) (q (w 0x21aa041c3690002 0x357447840859aea 0xd243b187090dfa 0x10c05f8f7f1f3e) (w 0x2c03c808506d2 0xa0404187cb1112 0xeec0198041007e 0x3ffc5c540858002))))))) (q (q (q (q (q (q (w 0x22744498709066e 0x1e4040808510ae 0x2fc04187cb1112 0x2c02082810086) (w 0xeec046865f1efe 0x40198369007e 0x10429c887e8083 0x106020887e8087)) (q (w 0x1c17c8045015d 0x196401f83bb011a 0x14cc4e240798002 0x208c3818a4d0ee2) (w 0x30c053802b1052 0x159c03383c70202 0x12d43368537007e 0x372435d8e168057))) (q (q (w 0x19e02080010cb2 0x28545c181830209 0x21b4040c0e70cce 0x243c5e588f30056) (w 0x19c48c889f0a56 0x10c01983bb011a 0x10400e80010cb2 0x2cc01180c68057)) (q (w 0x8e03c80e91ba2 0x39c50a80350e11 0x10c1dd8857113a 0xac00e84b50502) (w 0xfc00080330082 0xeec0468080806b 0x2f32033c0010cb2 0xf1c07483371ffe)))) (q (q (q (w 0x21ac03c85f10e12 0x2f2c43d803500ce 0xa041dd808d1102 0x14ac2508659007e) (w 0x104015801d096a 0x21c200ec0010066 0x7409880230086 0xfc1408033011a)) (q (w 0x21e400ec02b0002 0x21c429888808047 0xac5d4887e8057 0x331c43f402b8046) (w 0x404680230056 0xe201ace170057 0x18c43e80ed1be6 0x7ec39387010282))) (q (q (w 0x2f940b4819114aa 0x64c01a8bcb0d7e 0x740038b870162 0x4b40748d6f00a6) (w 0x196417a81d5037e 0x34401f83bb011a 0x136c00080230212 0x1afc63140078056)) (q (w 0x95c08d8007006a 0x23432c82f503aa 0x424068803f0776 0xf2000c0010046) (w 0x42a003c087025e 0x1c5dd800d00da 0x7632f808d024e 0x11d2011c0011105))))) (q (q (q (q (w 0x89a015ccb31cb6 0x2f4028830d0266 0xd609e800d00b6 0x4e4365821d1181) (w 0x4bc02840398cbe 0xf6083800d010e 0x3faa01fc0cf10a9 0x27dc04985f10c22)) (q (w 0x1f74493892915ee 0x19ac35284050b8a 0x1061cd86330c62 0x452021c35f0159) (w 0x21fa028c2f9037a 0xf202bc06100ae 0x272c7208eaf0d3a 0x1a201ec05710fe))) (q (q (w 0x2ee441740118022 0x251c05f805b8326 0x7b4335804b005e 0x16c017404b8d4a) (w 0x13e402081ed0d5e 0x149420d909b089e 0x17c4239867f0a5a 0x106115887a805f)) (q (w 0x2d2c36e405b90fe 0x14b443889c90226 0x1862f8855f0a62 0x18e0b483eb02e5) (w 0x12c03082490175 0x172c2e485c509f2 0x12e1a1852509c2 0x113c1e582850021)))) (q (q (q (w 0x12c5778aed15ba 0x14b4292841b0dd2 0x21f41cd84e10b92 0x11cc2f8867f0686) (w 0x3ad400981108023 0x3c3bf87d507fa 0x1c4c80c897d04e6 0x24a42e485cb1b6e)) (q (w 0x18c008887d0736 0x17c42af8c7f0276 0x195c03b888708e6 0xf4011805b10aa) (w 0xc442805710fe 0x1ec0928042801f 0x2aec188802e8023 0x3bc016873b03a2))) (q (q (w 0x5e41a1852d0a4a 0xe6c49485c90b8a 0x4e2af85f108e6 0x21c4009801110ed) (w 0x221c020853110fa 0x21fc32b80770046 0xf4001800f110a 0x3e440887900ae)) (q (w 0x22a008c1811df5 0x221a009ceaf1b46 0x4a008c6570022 0x153c47a402d8456) (w 0x2222017c00111de 0xb424a802f013e 0x3c008822b0006 0x3c6ee88810002)))))) (q (q (q (q (q (w 0x373463f400f90fe 0x33c43640119396 0x3c008802919d6 0x21ec0008cbd0cae) (w 0x2340a482ea8023 0xa401f402d8cae 0xfbc00780130002 0x16f444340118022)) (q (w 0x3c2009c6570cce 0x4c43d40298232 0x1bc071800c8027 0xac438883b2112) (w 0x21f4441839b0a62 0x23c014400d8002 0x195c00688770232 0x3c2006c879021a))) (q (q (w 0xae1c488c1008a 0x4c0068001007d 0x33c0048011001e 0x264408001001e) (w 0x217c434824310d5 0x724278400d8002 0x1ff40bf80248023 0x326c29889fd1122)) (q (w 0x182c2f8801111c2 0x1fc0a640118002 0x31ac0f289d5080e 0x44298889d0226) (w 0x3463f81d900fa 0x430586570006 0x4e08c80388023 0xc63f81d910ee)))) (q (q (q (w 0x3c00480110c16 0x14c401540258002 0x9442e800b005a 0x2400886570006) (w 0x400780cf001e 0x2fb46db81508023 0x30d404a86b51112 0x20cc42b88470426)) (q (w 0x27f43f385310ffa 0x7cc64d85f10392 0xda430580cf016a 0x36b2012c00100a6) (w 0x4401288d1023e 0xae0008009001e 0x19f434383f31195 0x235c3368a890a26))) (q (q (w 0xbe00085f10c16 0x31243f18d091b51 0x2eec0c988c1037e 0x47c2f880b30146) (w 0x43c0df8c608073 0x28ec01c8311009a 0xbc08f800b005a 0x377401286570056)) (q (w 0xae00780090022 0xac469811f15a9 0x3c0018011004a 0x4c0ec40118012) (w 0x4305800318fe 0x17c09f88988027 0x233c019801310ce 0x2400782810486))))) (q (q (q (q (w 0xc008890d1216 0x9e407f40138002 0x19b40e48f5517da 0x17c42e3867d1a0e) (w 0xae19b8fce804b 0x2cc05180d30326 0x341c1888025119e 0x377444485c70cfa)) (q (w 0x24342f8801311be 0xc00480111216 0x2643f8001001e 0x6ea007c0f70ccd) (w 0x3c321823f019a 0x406f866701b2 0x14ac004400f8b7a 0x14407840099102))) (q (q (w 0x303c1004011811a 0x60c08980e1029e 0x48c0a284e48027 0x21fc02e8008805f) (w 0xd9401a4039910e 0x49c32f80050272 0x13c42a403580a6 0xfe0f08008807b)) (q (w 0x1972020cc810011 0x1a5c76c8a2d06ae 0x249c49e88330cda 0x1f9c44487690e52) (w 0xd0c24d87eb0fc6 0x21742af89df0392 0x10443d813510d6 0xc01c84db0046)))) (q (q (q (w 0x10e01f80090d76 0x3b6451686970cb9 0x1da43948927127a 0x72409087eb0fc6) (w 0xe4240855f13be 0x1161a180230cda 0x156403284f9203d 0x3b7c0c1884f0aaa)) (q (w 0x14e4044886b113a 0xe402284a10736 0x10443d86bb0006 0x21dc011803f0012) (w 0x24021849b1112 0x217a021c03909b6 0x3e1f7800f197a 0x4d429c801510bd))) (q (q (w 0x1aec01c853f001e 0x2baa007c03f0012 0x1f8c0ce898901b6 0x21ec4ef801703be) (w 0x72400780b71902 0x2402181f30296 0x3e01f80390046 0x56001809d11e1)) (q (w 0x14e442780751139 0xd0c00a85a50bc2 0x2435d800301f6 0xfc01c804110ee) (w 0xca401c4041801e 0x18246f640438082 0x1074018843d1416 0x16f4021867f01e6)))))))) (q (q (q (q (q (q (w 0xc01c84db0922 0x402080090d76 0xe400a803e8063 0x142c682879a802b) (w 0x14dc6108cf70a66 0x8c00a85a5008a 0x19b4007803f0006 0x136c020803100aa)) (q (w 0x42aa00ac0090072 0x3e3c5898d050a6e 0x234c56184a1002e 0x19b400a88cb1192) (w 0x24020803100aa 0xc01c84db0046 0x56000800f007e 0xc05540178032))) (q (q (w 0xe400b81a310ee 0x3e00a800f007e 0x2200ac0bf15d5 0x3e443800f1092) (w 0x5e43b8885003e 0x6643f80030456 0x171c43e84e11109 0x8c094801f801e)) (q (w 0x764009813b00b2 0x272c63f801910f6 0x3c30587cb1112 0x4004887f0006) (w 0x20bc1f88ea68027 0x171c7f08f7105aa 0x1f2c43088890cda 0x21ac1a1800d04ce)))) (q (q (q (w 0xda4009886910ba 0x21fc32b8003001e 0xba006c0010012 0x45c01a8ba10376) (w 0xa4010810500fe 0xc08c80050272 0x2473e808d0cae 0x21fc00688550002)) (q (w 0x40e41dc400586d2 0x24f44ce8a9b1502 0x19b43af876112b6 0x22006c00f0b8e) (w 0x111c0b5401382da 0x3f841b584e105aa 0x171c33685f10abe 0xfcc0814019801e))) (q (q (w 0xc007887b110a 0x8611580130046 0x4c001801f11d1 0x6200fc3430456) (w 0xd0c0078037062a 0x7c006900f110a 0x4c001800f0686 0xcf413e8bc6801b)) (q (w 0x40c1228d97068e 0x2b0c2af836b09c2 0x3446988cb1192 0x8ac01080230b8e) (w 0x40098003001e 0x21ea006c003002e 0x171c43e888509c2 0x11ac0564017801e))))) (q (q (q (q (w 0x8c00b83370692 0xc1b4801d0456 0x4fc44d40178026 0xcc001891300be) (w 0x1400680170502 0x3e5a00cc001001e 0x24f44018a810772 0x3dd43b0876511fa)) (q (w 0x171c6a88349004e 0x225200ec00f0502 0x4dc2fa844d178e 0x157c7f0836b027e) (w 0x39f430581d907de 0x7414085c71aa2 0x19b4019800f0bfe 0x5c005802d0032))) (q (q (w 0x140018013001a 0x33b4272401f8002 0x7400f889d024a 0xb41f780190bfe) (w 0x39f400b800b03b2 0x4c336800d0066 0x14007860b0006 0x3a002c87f0002)) (q (w 0x142d5400b804a 0x22002c87f0012 0x6c364400d8aee 0x332468185710f2e) (w 0x3674394892708f6 0xb5441b882f050a 0x14fc1a190331eea 0x14dc2e3866d0012)))) (q (q (q (w 0xdac7e5855f0be2 0x140078fe1079e 0x222401188770027 0x2212006c163001a) (w 0xca400240138026 0x8c43b80030026 0x15dc024400d801a 0x2429f84b51112)) (q (w 0x13743c64013800a 0x207441182e113fa 0x1468380371792 0x157c00785f10cda) (w 0x660068878802f 0x6a46fd8fc90715 0x5c18880e50326 0x38e433280230b8e))) (q (q (w 0x4c00780190d7e 0xc442800d0012 0x5c06b88c6802f 0x4c002800f0012) (w 0x340094017801a 0x354c01d8f128027 0x19f45f6834d1502 0x7247aa855f0242)) (q (w 0x2d40f985c70be2 0x19b400b800d000a 0x66000800f0026 0x34470800b11c5) (w 0x40018013002e 0x47f280048017 0x72403880d48037 0x3c489801b0be2)))))) (q (q (q (q (w 0x6e000800501f6 0x221200ec06b0009 0x6c00e8189090a 0xc0078013002e) (w 0x2400586bf0032 0x234c06080dc8017 0x231c46880030d7e 0x2429f800d0016)) (q (w 0x2e0008005001e 0x28a006c1f90009 0x20bc18889271f0e 0xbd419b8f71006e) (w 0x17c41b58c49037e 0x171c0058659011a 0x373a009c00d001e 0x1c1b080110196))) (q (q (w 0x740058659011a 0xd8400540078002 0x400988828023 0x265c00a80b08027) (w 0x341c5d688230326 0x1ffc20d8eeb0172 0x26468284ff0126 0x23c408e85c70736)) (q (w 0x19b400180131226 0x21f4250800f001a 0x14003800b0022 0xd6c83440158002) (w 0x196400486bf028e 0x3f200bc01d0016 0x236404c87e31f96 0x21f400a801711c2)))) (q (q (w 0x3400280070022 0x2212003c001001e 0xf4008c0030026 0x2c62e80088027) (w 0x64c01580728013 0xc4405180b3008e 0x4c098867d1a0e 0x23400284db0be2)) (w 0x23842e380070016 0x3400780110012 0x4400488e30002 0x6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u124 := (R (R (R Z3958 u14 14) u60 60) u78 78)
  have good : Claims4 f s2696165 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,Z1848,Z2839⟩,⟨⟨Z184,(R (R Z3952 u14 14) u78 78),Z184,Z184⟩,Z1200,Z2042,Z3166⟩,⟨⟨Z532,Z4122,Z532,Z532⟩,(R u21 Z1452 21),Z2340,Z3437⟩,⟨Z809,Z1646,(R Z2591 u122 122),Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u101 Z1895 101),Z2899⟩,⟨⟨Z402,Z3979,Z402,Z402⟩,Z1226,(R u57 Z2067 57),(R Z3206 u122 122)⟩,⟨Z555,(R Z1521 u14 14),(R Z2381 u78 78),Z3509⟩,⟨Z903,Z1729,Z2645,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3902,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1108 85),(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨⟨Z462,Z4043,Z462,Z462⟩,Z1293,Z2135,Z3310⟩,⟨(R (R Z590 u28 28) u44 44),Z1559,(R u47 Z2437 47),Z3566⟩,⟨Z941,Z1765,(R u124 Z2693 124),Z3758⟩⟩,⟨⟨⟨Z158,Z3928,Z158,Z158⟩,(R u85 Z1167 85),Z2011,(R u124 (R (R Z3099 u108 108) u122 122) 124)⟩,⟨⟨Z505,Z4071,Z505,Z505⟩,Z1352,(R (R Z2194 u44 44) u59 59),Z3339⟩,⟨Z751,Z1596,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3615⟩,⟨Z971,Z1808,Z2794,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,Z1860,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z188,(R (R Z3959 u14 14) u78 78),Z188,Z188⟩,Z1205,Z2048,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z539,Z4129,Z539,Z539⟩,(R u85 Z1481 85),(R Z2351 u14 14),Z3449⟩,⟨Z813,(R Z1653 u92 92),Z2613,Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u37 Z1907 37),Z2906⟩,⟨⟨Z406,Z4022,Z406,Z406⟩,(R u57 Z1239 57),(R u57 Z2080 57),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z559,Z1530,(R u47 Z2387 47),Z3515⟩,⟨Z920,(R Z1737 u33 33),(R u124 Z2678 124),Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3908,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u47 (R u37 Z1960 37) 47),(R u121 Z2940 121)⟩,⟨⟨Z474,Z4053,Z474,Z474⟩,(R (R Z1310 u28 28) u58 58),(R Z2142 u58 58),Z3319⟩,⟨(R Z613 u108 108),(R u63 Z1563 63),(R (R Z2461 u44 44) u64 64),Z3572⟩,⟨Z945,Z1774,Z2765,Z3762⟩⟩,⟨⟨⟨Z162,Z3932,Z162,Z162⟩,Z1182,Z2022,(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,(R (R Z1364 u28 28) u59 59),(R Z2220 u108 108),Z3359⟩,⟨Z777,Z1606,Z2548,Z3619⟩,⟨(R Z983 u81 81),(R Z1813 u97 97),(R Z2802 u117 117),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u92 92),(R Z1868 u108 108),Z2869⟩,⟨⟨Z331,Z3966,Z331,Z331⟩,Z1217,Z2054,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z544,Z4139,Z544,Z544⟩,Z1500,Z2358,Z3491⟩,⟨Z823,(R Z1658 u92 92),(R (R Z2619 u52 52) u59 59),Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z434 65),Z4026,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R u121 Z2100 121),(R u124 Z3301 124)⟩,⟨Z565,Z1541,(R u63 (R u47 Z2392 47) 63),Z3524⟩,⟨Z925,Z1753,(R u124 Z2684 124),Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3914,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R u47 (R u37 Z1972 37) 47),(R u121 Z2944 121)⟩,⟨⟨(R Z481 u14 14),Z4057,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1319,Z2161,Z3325⟩,⟨(R (R Z617 u92 92) u108 108),(R u63 Z1571 63),(R (R Z2482 u108 108) u111 111),Z3578⟩,⟨Z956,(R Z1787 u33 33),Z2770,Z3773⟩⟩,⟨⟨⟨Z175,(R (R Z3940 u14 14) u78 78),Z175,Z175⟩,Z1190,Z2026,(R u57 Z3112 57)⟩,⟨⟨Z517,Z4107,Z517,Z517⟩,Z1384,(R u47 (R u37 Z2287 37) 47),Z3417⟩,⟨Z785,(R Z1627 u28 28),(R (R Z2563 u52 52) u58 58),Z3637⟩,⟨Z990,Z1819,(R u63 Z2811 63),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R u37 Z1879 37),(R Z2883 u64 64)⟩,⟨⟨Z336,Z3972,Z336,Z336⟩,Z1221,Z2058,Z3193⟩,⟨⟨Z548,Z4150,Z548,Z548⟩,Z1511,Z2369,Z3501⟩,⟨Z897,Z1725,Z2641,Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z446 65),Z4034,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1271 121),(R Z2112 u97 97),Z3306⟩,⟨Z576,Z1554,(R u63 (R u47 Z2401 47) 63),Z3550⟩,⟨(R Z930 u81 81),Z1758,(R u124 Z2688 124),Z3746⟩⟩,⟨⟨⟨Z151,Z3922,Z151,Z151⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z495,Z4067,Z495,Z495⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2169 u108 108) u122 122),Z3333⟩,⟨(R (R Z666 u69 69) u78 78),Z1584,(R (R Z2486 u108 108) u111 111),Z3598⟩,⟨Z967,Z1797,(R Z2778 u53 53),Z3778⟩⟩,⟨⟨⟨Z180,(R (R Z3946 u14 14) u78 78),Z180,Z180⟩,Z1195,Z2031,(R u121 Z3137 121)⟩,⟨⟨Z521,Z4115,Z521,Z521⟩,(R Z1391 u92 92),Z2329,Z3432⟩,⟨Z796,(R (R Z1631 u28 28) u64 64),Z2580,Z3645⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z1842 u44 44) u52 52),(R u63 Z2815 63),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1018,Z1850,Z2851⟩,⟨⟨Z185,(R (R Z3953 u14 14) u78 78),Z185,Z185⟩,Z1201,Z2043,Z3168⟩,⟨⟨Z533,Z4124,Z533,Z533⟩,(R u21 Z1462 21),Z2341,Z3439⟩,⟨Z810,Z1647,(R Z2592 u122 122),Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2900⟩,⟨⟨Z403,Z4017,Z403,Z403⟩,Z1230,(R u57 Z2070 57),(R Z3207 u122 122)⟩,⟨Z556,(R Z1524 u14 14),(R u47 Z2383 47),Z3510⟩,⟨(R Z904 u17 17),Z1732,Z2646,Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3903,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),Z1957,(R u121 Z2937 121)⟩,⟨⟨Z463,Z4046,Z463,Z463⟩,Z1294,(R (R Z2138 u44 44) u58 58),(R Z3314 u127 127)⟩,⟨(R (R Z591 u28 28) u44 44),(R u63 Z1560 63),(R u47 Z2439 47),Z3568⟩,⟨Z942,Z1770,Z2696,Z3759⟩⟩,⟨⟨⟨Z159,Z3929,Z159,Z159⟩,(R u85 Z1168 85),Z2016,(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩,⟨⟨(R Z506 u78 78),Z4072,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1353,(R (R Z2217 u108 108) u111 111),Z3341⟩,⟨Z771,(R Z1601 u127 127),(R u121 Z2516 121),Z3616⟩,⟨Z980,Z1809,Z2796,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,(R Z1865 u108 108),Z2859⟩,⟨⟨Z190,Z3963,Z190,Z190⟩,Z1206,Z2049,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,(R u85 Z1482 85),(R Z2353 u14 14),Z3470⟩,⟨Z820,(R Z1654 u92 92),(R (R Z2615 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),(R u37 Z1908 37),Z2907⟩,⟨⟨(R u1 Z408 1),Z4023,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R u57 Z2083 57),(R u63 (R u47 Z3227 47) 63)⟩,⟨Z560,Z1533,(R u63 (R u47 Z2388 47) 63),Z3517⟩,⟨Z922,Z1749,(R u124 Z2681 124),Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3909,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨⟨Z475,Z4054,Z475,Z475⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),Z3321⟩,⟨(R (R Z614 u92 92) u108 108),Z1565,Z2475,Z3574⟩,⟨Z946,Z1775,Z2766,Z3763⟩⟩,⟨⟨⟨Z163,Z3933,Z163,Z163⟩,Z1187,Z2023,Z3105⟩,⟨⟨Z513,Z4104,Z513,Z513⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2221 u108 108) u111 111),Z3395⟩,⟨Z782,Z1608,Z2551,Z3620⟩,⟨(R Z985 u81 81),(R Z1814 u97 97),(R Z2803 u117 117),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),(R Z1869 u108 108),Z2875⟩,⟨⟨Z333,Z3969,Z333,Z333⟩,Z1218,Z2055,Z3186⟩,⟨⟨Z545,Z4141,Z545,Z545⟩,Z1501,Z2361,Z3495⟩,⟨Z883,Z1712,Z2621,Z3668⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1256 u17 17),(R u121 Z2102 121),(R u124 Z3302 124)⟩,⟨Z566,Z1544,(R u63 (R u47 Z2394 47) 63),Z3525⟩,⟨Z926,Z1754,Z2685,Z3724⟩⟩,⟨⟨⟨Z141,Z3916,Z141,Z141⟩,(R u21 Z1142 21),(R u47 (R u37 Z1973 37) 47),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z484 u14 14),Z4058,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1331,(R (R Z2164 u108 108) u122 122),Z3327⟩,⟨(R (R Z640 u5 5) u14 14),(R u63 Z1572 63),(R (R Z2483 u108 108) u111 111),Z3579⟩,⟨(R Z957 u17 17),(R Z1788 u33 33),Z2771,Z3774⟩⟩,⟨⟨⟨Z176,(R (R Z3943 u14 14) u78 78),Z176,Z176⟩,Z1191,Z2028,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z518,Z4110,Z518,Z518⟩,(R Z1388 u92 92),(R u47 (R u37 Z2291 37) 47),Z3424⟩,⟨Z787,(R (R Z1628 u28 28) u64 64),(R (R Z2565 u52 52) u58 58),Z3639⟩,⟨Z992,Z1822,Z2812,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z344,Z3973,Z344,Z344⟩,Z1222,Z2060,Z3199⟩,⟨⟨Z550,Z4152,Z550,Z550⟩,Z1513,Z2372,Z3505⟩,⟨Z898,Z1726,Z2642,Z3696⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3896 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1105 85),(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z447 65),Z4038,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),Z2117,(R u124 Z3307 124)⟩,⟨(R Z586 u28 28),Z1556,(R u63 (R u47 Z2402 47) 63),Z3560⟩,⟨(R Z932 u81 81),(R Z1760 u97 97),Z2689,Z3749⟩⟩,⟨⟨⟨Z155,Z3923,Z155,Z155⟩,(R u85 Z1158 85),(R u101 Z1997 101),(R u121 Z3039 121)⟩,⟨⟨Z499,Z4068,Z499,Z499⟩,(R Z1339 u122 122),Z2170,Z3334⟩,⟨(R (R Z669 u69 69) u78 78),Z1585,(R Z2487 u108 108),Z3601⟩,⟨Z968,Z1798,Z2790,Z3780⟩⟩,⟨⟨⟨Z181,(R (R Z3949 u14 14) u78 78),Z181,Z181⟩,Z1196,Z2033,(R u121 Z3138 121)⟩,⟨⟨Z522,Z4116,Z522,Z522⟩,(R Z1392 u92 92),Z2330,Z3433⟩,⟨Z797,(R (R Z1632 u28 28) u64 64),Z2583,Z3649⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z1843 u44 44) u52 52),(R u63 Z2823 63),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3830,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1019,Z1851,(R (R Z2853 u117 117) u127 127)⟩,⟨⟨Z186,(R (R Z3954 u14 14) u78 78),Z186,Z186⟩,Z1202,Z2045,Z3178⟩,⟨⟨Z534,Z4125,Z534,Z534⟩,Z1470,Z2343,Z3443⟩,⟨Z811,Z1648,(R Z2593 u122 122),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),Z1905,Z2901⟩,⟨⟨Z404,Z4018,Z404,Z404⟩,Z1232,(R u57 Z2074 57),(R Z3209 u122 122)⟩,⟨Z557,(R Z1525 u14 14),(R u63 (R u47 Z2385 47) 63),Z3512⟩,⟨(R Z906 u17 17),(R Z1734 u33 33),Z2674,Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),Z1958,(R u121 Z2938 121)⟩,⟨⟨Z469,Z4048,Z469,Z469⟩,Z1296,(R (R Z2140 u44 44) u58 58),Z3317⟩,⟨Z592,Z1561,(R u47 Z2444 47),Z3569⟩,⟨Z943,Z1771,Z2753,Z3760⟩⟩,⟨⟨⟨Z160,Z3930,Z160,Z160⟩,(R u85 Z1170 85),Z2017,(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124)⟩,⟨⟨(R Z507 u78 78),Z4075,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1358,(R (R Z2218 u108 108) u111 111),Z3351⟩,⟨(R Z772 u111 111),(R Z1603 u127 127),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3617⟩,⟨Z981,Z1810,Z2797,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3835,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1031,(R Z1866 u108 108),Z2862⟩,⟨⟨Z285,Z3964,Z285,Z285⟩,Z1213,Z2051,(R Z3182 u64 64)⟩,⟨⟨Z542,Z4134,Z542,Z542⟩,(R u85 Z1487 85),(R Z2354 u14 14),Z3473⟩,⟨Z821,(R Z1655 u92 92),(R (R Z2616 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),(R u37 Z1909 37),Z2910⟩,⟨⟨(R u1 Z421 1),Z4024,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1245 57),(R u121 Z2093 121),(R u63 (R u47 Z3231 47) 63)⟩,⟨Z562,Z1537,(R u63 (R u47 Z2390 47) 63),Z3519⟩,⟨Z923,Z1750,(R u124 Z2682 124),Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),(R u47 (R u37 Z1969 37) 47),(R u121 Z2942 121)⟩,⟨⟨Z479,Z4055,Z479,Z479⟩,(R (R Z1312 u28 28) u58 58),Z2148,Z3322⟩,⟨(R (R Z615 u92 92) u108 108),(R u63 Z1566 63),Z2477,Z3575⟩,⟨Z953,Z1782,Z2767,Z3764⟩⟩,⟨⟨⟨Z164,Z3936,Z164,Z164⟩,Z1188,Z2024,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z515,Z4105,Z515,Z515⟩,(R (R Z1366 u28 28) u59 59),(R Z2222 u111 111),Z3401⟩,⟨Z783,Z1609,Z2560,Z3632⟩,⟨(R Z988 u81 81),(R Z1817 u97 97),(R Z2804 u117 117),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),(R Z1870 u108 108),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z334,Z3970,Z334,Z334⟩,Z1219,Z2056,Z3187⟩,⟨⟨Z546,Z4144,Z546,Z546⟩,Z1504,Z2366,Z3496⟩,⟨Z894,Z1723,Z2623,Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1265 121),(R u121 Z2106 121),(R u124 Z3303 124)⟩,⟨Z567,(R Z1550 u78 78),(R u63 (R u47 Z2398 47) 63),Z3545⟩,⟨Z927,Z1755,Z2686,Z3742⟩⟩,⟨⟨⟨Z149,(R (R Z3918 u14 14) u78 78),Z149,Z149⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z488,Z4061,Z488,Z488⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2166 u108 108) u122 122),Z3328⟩,⟨(R (R Z642 u5 5) u14 14),Z1580,(R (R Z2484 u108 108) u111 111),Z3589⟩,⟨(R Z959 u17 17),(R Z1791 u33 33),(R Z2776 u53 53),Z3775⟩⟩,⟨⟨⟨Z177,(R (R Z3944 u14 14) u78 78),Z177,Z177⟩,Z1193,Z2029,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,(R Z1389 u92 92),(R u101 Z2310 101),Z3425⟩,⟨Z794,(R (R Z1629 u28 28) u64 64),(R (R Z2567 u52 52) u58 58),Z3641⟩,⟨Z995,Z1831,Z2813,Z3820⟩⟩⟩,⟨⟨⟨⟨Z61,Z3873,Z61,Z61⟩,(R u21 Z1050 21),(R u101 Z1889 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z378,Z3974,Z378,Z378⟩,Z1223,Z2061,Z3200⟩,⟨⟨Z551,Z4163,Z551,Z551⟩,Z1515,(R Z2378 u78 78),Z3506⟩,⟨Z899,Z1727,Z2643,Z3707⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3897,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z455,Z4041,Z455,Z455⟩,(R u121 Z1277 121),Z2122,(R u124 Z3308 124)⟩,⟨(R (R Z588 u28 28) u44 44),(R u63 Z1557 63),(R u47 Z2404 47),Z3563⟩,⟨(R Z934 u81 81),(R Z1761 u97 97),(R u124 Z2690 124),Z3752⟩⟩,⟨⟨⟨Z156,Z3924,Z156,Z156⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R u121 Z3040 121)⟩,⟨⟨Z500,Z4069,Z500,Z500⟩,(R (R Z1340 u92 92) u122 122),(R u47 Z2181 47),Z3335⟩,⟨Z724,Z1587,Z2488,Z3613⟩,⟨Z969,Z1799,Z2791,Z3782⟩⟩,⟨⟨⟨Z182,(R (R Z3950 u14 14) u78 78),Z182,Z182⟩,Z1197,Z2034,(R (R Z3155 u117 117) u127 127)⟩,⟨⟨Z528,Z4117,Z528,Z528⟩,Z1393,Z2332,Z3434⟩,⟨(R Z799 u14 14),Z1636,(R Z2588 u122 122),Z3651⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z1844 u44 44) u52 52),(R u63 Z2824 63),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,Z1854,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z187,(R (R Z3957 u14 14) u78 78),Z187,Z187⟩,Z1203,Z2046,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z538,Z4126,Z538,Z538⟩,(R u85 Z1475 85),Z2346,Z3447⟩,⟨Z812,Z1652,Z2594,Z3658⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1906 37),Z2905⟩,⟨⟨Z405,Z4019,Z405,Z405⟩,Z1235,(R u57 Z2076 57),(R Z3210 u122 122)⟩,⟨Z558,Z1527,(R u47 Z2386 47),Z3514⟩,⟨(R Z908 u17 17),(R Z1735 u33 33),(R u124 Z2675 124),Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3907,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨⟨Z473,Z4050,Z473,Z473⟩,Z1305,(R (R Z2141 u44 44) u58 58),Z3318⟩,⟨(R Z612 u92 92),(R u63 Z1562 63),Z2450,Z3570⟩,⟨Z944,Z1773,Z2764,Z3761⟩⟩,⟨⟨⟨Z161,Z3931,Z161,Z161⟩,Z1180,Z2019,(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩,⟨⟨(R Z510 u78 78),Z4077,(R Z510 u78 78),(R Z510 u78 78)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2219 u108 108) u111 111),Z3353⟩,⟨(R Z775 u111 111),(R Z1605 u127 127),Z2541,Z3618⟩,⟨Z982,Z1811,(R Z2801 u117 117),Z3789⟩⟩⟩,⟨⟨⟨⟨Z35,Z3837,Z35,Z35⟩,(R Z1036 u92 92),Z1867,Z2863⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3965,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1216,Z2052,(R Z3183 u58 58)⟩,⟨⟨Z543,Z4137,Z543,Z543⟩,Z1496,Z2356,Z3488⟩,⟨Z822,(R Z1657 u92 92),(R (R Z2618 u52 52) u59 59),Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),(R u37 Z1910 37),Z2911⟩,⟨⟨Z429,Z4025,Z429,Z429⟩,(R u57 Z1248 57),(R u121 Z2096 121),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z564,Z1539,(R u47 Z2391 47),Z3521⟩,⟨Z924,Z1752,Z2683,Z3721⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨⟨(R Z480 u14 14),Z4056,(R Z480 u14 14),(R Z480 u14 14)⟩,(R (R Z1314 u28 28) u58 58),Z2150,Z3323⟩,⟨(R (R Z616 u92 92) u108 108),Z1570,Z2481,Z3577⟩,⟨Z954,Z1785,Z2768,Z3769⟩⟩,⟨⟨⟨Z172,Z3938,Z172,Z172⟩,Z1189,Z2025,(R u57 Z3111 57)⟩,⟨⟨Z516,Z4106,Z516,Z516⟩,(R Z1367 u59 59),(R u47 (R u37 Z2278 37) 47),Z3412⟩,⟨Z784,Z1614,(R (R Z2562 u52 52) u58 58),Z3635⟩,⟨Z989,Z1818,Z2806,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u92 92),(R u37 Z1873 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z335,Z3971,Z335,Z335⟩,Z1220,Z2057,Z3188⟩,⟨⟨Z547,Z4146,Z547,Z547⟩,Z1507,Z2367,Z3500⟩,⟨Z896,Z1724,Z2630,Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),(R u101 Z1933 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z443 65),Z4032,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),(R u121 Z2109 121),Z3304⟩,⟨Z570,Z1553,(R u63 (R u47 Z2399 47) 63),Z3546⟩,⟨Z929,Z1756,(R u124 Z2687 124),Z3745⟩⟩,⟨⟨⟨Z150,Z3919,Z150,Z150⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z489,Z4063,Z489,Z489⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2167 u108 108) u122 122),Z3331⟩,⟨(R (R Z665 u69 69) u78 78),Z1582,(R Z2485 u111 111),Z3591⟩,⟨(R Z962 u17 17),Z1796,(R Z2777 u53 53),Z3776⟩⟩,⟨⟨⟨Z178,(R (R Z3945 u14 14) u78 78),Z178,Z178⟩,Z1194,Z2030,(R u57 Z3124 57)⟩,⟨⟨Z520,Z4114,Z520,Z520⟩,(R Z1390 u92 92),(R Z2325 u111 111),Z3427⟩,⟨Z795,(R Z1630 u64 64),Z2579,Z3644⟩,⟨Z1001,(R (R Z1839 u44 44) u52 52),(R u63 Z2814 63),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1891 101),Z2897⟩,⟨⟨Z401,Z3977,Z401,Z401⟩,Z1225,Z2064,(R Z3205 u122 122)⟩,⟨Z554,Z1518,(R Z2379 u78 78),Z3508⟩,⟨Z901,Z1728,Z2644,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨⟨Z459,Z4042,Z459,Z459⟩,Z1288,Z2126,(R u124 Z3309 124)⟩,⟨(R (R Z589 u28 28) u44 44),Z1558,Z2435,Z3564⟩,⟨Z936,(R Z1763 u97 97),(R u124 Z2691 124),Z3756⟩⟩,⟨⟨⟨Z157,Z3925,Z157,Z157⟩,(R u85 Z1166 85),(R Z2009 u111 111),(R u121 Z3041 121)⟩,⟨⟨Z501,Z4070,Z501,Z501⟩,Z1341,(R u47 Z2188 47),Z3337⟩,⟨(R u47 Z740 47),Z1591,(R u57 Z2490 57),Z3614⟩,⟨Z970,Z1800,Z2792,Z3783⟩⟩,⟨⟨⟨Z183,(R (R Z3951 u14 14) u78 78),Z183,Z183⟩,Z1199,Z2035,Z3158⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,(R u21 Z1449 21),Z2335,Z3436⟩,⟨Z808,Z1642,(R Z2589 u122 122),Z3652⟩,⟨(R (R Z1015 u28 28) u52 52),Z1847,(R Z2829 u53 53),Z3827⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

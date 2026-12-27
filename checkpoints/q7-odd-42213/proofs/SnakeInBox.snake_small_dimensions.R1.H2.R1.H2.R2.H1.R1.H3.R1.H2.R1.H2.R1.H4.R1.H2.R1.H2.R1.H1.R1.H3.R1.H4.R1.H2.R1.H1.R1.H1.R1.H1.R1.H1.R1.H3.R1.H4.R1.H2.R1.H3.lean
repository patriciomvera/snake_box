import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2639297 : Store4 := (node (node (node (node (node (lf 548871) (lf 7315267629) (lf 139103053717661) (lf 3408255)) (node (lf 113811198828687) (lf 100067639099544) (lf 925737) (lf 14228414548)) (node (lf 118208171532435) (lf 581701) (lf 2072701) (lf 125358553464916)) (node (lf 18144022437905) (lf 5839167571) (lf 3440961) (lf 18144022437905))) (node (node (lf 4630814725) (lf 11879702695) (lf 123710025195735) (lf 85772107743256)) (node (lf 7674638256168252833928) (lf 8389107741) (lf 132507057823917) (lf 123156577386536)) (node (lf 10805780631) (lf 1925339) (lf 141303889133792) (lf 126458870415456)) (node (lf 123705863954585) (lf 1540282755446259734) (lf 3375445) (lf 123705863954585))) (node (node (lf 1122313) (lf 3288670225) (lf 8302034753247350751392) (lf 131951596797976)) (node (lf 46730922074117) (lf 1441185969645944864) (lf 1076488969238724782) (lf 15772057652)) (node (lf 85837127663781805736230924) (lf 6376005711) (lf 3457297) (lf 138553901154406)) (node (lf 95119098552453) (lf 1117015867454554264) (lf 3490145) (lf 95119098552453))) (node (node (lf 756688309946753156) (lf 33538661834773) (lf 15503769766) (lf 12215107614)) (node (lf 47830433718291) (lf 117111747289221) (lf 2039989) (lf 14228676692)) (node (lf 86441664369572614550798350) (lf 1712209) (lf 3227941) (lf 86441664369572614550798350)) (node (lf 11879653541) (lf 68725718556749) (lf 3375481) (lf 11879653541)))) (node (node (node (lf 1335429) (lf 11879686285) (lf 6510338139) (lf 83572547584016)) (node (lf 1187857) (lf 4228341787) (lf 876643) (lf 15436374118)) (node (lf 118209782210711) (lf 663561) (lf 1711436586065559612) (lf 131955623329876)) (node (lf 6509830175) (lf 1744981) (lf 3547567) (lf 6509830175))) (node (node (lf 7231862348606289805445) (lf 16040452263) (lf 123710025097375) (lf 92369177608216)) (node (lf 5570224147) (lf 139100905971869) (lf 139104127590573) (lf 15771959336)) (node (lf 1269787) (lf 7315529805) (lf 3227907) (lf 136354475212896)) (node (lf 123705863938193) (lf 118761685827734) (lf 3539285) (lf 123705863938193))) (node (node (lf 1677795333) (lf 97318524493969) (lf 9445746396616225063072) (lf 92369446043676)) (node (lf 46732801122309) (lf 175925887369248) (lf 1153054011731837136) (lf 1597622)) (node (lf 86322065875085) (lf 7449862223) (lf 3375385) (lf 16644923512)) (node (lf 96218610196615) (lf 122060556427418) (lf 3342691) (lf 96218610196615))) (node (node (lf 95117487743109) (lf 1387141674136010772) (lf 6913040425) (lf 125354929586206)) (node (lf 47830836371475) (lf 1026932878448541828) (lf 1876181) (lf 15301640259)) (node (lf 122606218076311) (lf 7584096337) (lf 3244331) (lf 122606218076311)) (node (lf 10994736881380318609442) (lf 105180088500219139439820828) (lf 3506553) (lf 10994736881380318609442)))) (node (node (node (lf 1597575) (lf 15906349229) (lf 6510338127) (lf 12214992912)) (node (lf 114908697059469) (lf 1548349) (lf 1941613) (lf 16912449571)) (node (lf 7896026202252887867526) (lf 1695949) (lf 210014909087806) (lf 125358687682646)) (node (lf 2214797329) (lf 1531270608053633044) (lf 3162443) (lf 2214797329))) (node (node (lf 9597689991) (lf 8781505959783715618958) (lf 1004422578034032798) (lf 13087473688)) (node (lf 15944596496403) (lf 516155) (lf 7584211047) (lf 12215287860)) (node (lf 120407194837147) (lf 15906513101) (lf 3326211) (lf 15772450916)) (node (lf 417827) (lf 119311441764505) (lf 3490135) (lf 417827))) (node (node (lf 2751668233) (lf 132503030833321) (lf 7315693605) (lf 125354795368476)) (node (lf 86321931657349) (lf 811075) (lf 1153054011597390000) (lf 15302312036)) (node (lf 8117288054694580748428) (lf 14966989007) (lf 3490073) (lf 138554572243056)) (node (lf 127004935774343) (lf 68725718605909) (lf 3342701) (lf 127004935774343))) (node (node (lf 918828891648401540) (lf 12282405017) (lf 8121016361) (lf 136350046027806)) (node (lf 87421443301523) (lf 6912925767) (lf 2105593) (lf 16107044931)) (node (lf 8191075032088930599054) (lf 132506252353743) (lf 3375413) (lf 8191075032088930599054)) (node (lf 1433763) (lf 121510733455517) (lf 3375485) (lf 1433763)))) (node (node (node (lf 2483101701) (lf 4228259887) (lf 6376087583) (lf 126453501706256)) (node (lf 7674566190327676371080) (lf 4094074925) (lf 68726792429613) (lf 11274838056)) (node (lf 1261025489527685140) (lf 1695939) (lf 141304224686305) (lf 131955757547606)) (node (lf 88521357631641) (lf 1761367) (lf 3342667) (lf 88521357631641))) (node (node (lf 11208417415) (lf 7583703087) (lf 1585320401457348640) (lf 125354526933016)) (node (lf 46732801122323) (lf 105015911309471) (lf 110620845065368920025317422) (lf 123157382692916)) (node (lf 981886983818403986) (lf 15906480269) (lf 3514795) (lf 15435915366)) (node (lf 55528894308389) (lf 123709622493337) (lf 3318163) (lf 55528894308389))) (node (node (lf 92918464454789) (lf 1080961229026328744) (lf 131407143297191) (lf 136349911810076)) (node (lf 117108525670533) (lf 5704884293) (lf 1666398938913718322) (lf 16107618416)) (node (lf 8117414157133615890572) (lf 16040845519) (lf 3490077) (lf 8117414157133615890572)) (node (lf 6715398561535624495238) (lf 53332555767837) (lf 3482023) (lf 6715398561535624495238))) (node (node (lf 96216999387271) (lf 16711606425) (lf 991333) (lf 12080021539)) (node (lf 118208171548823) (lf 118211393151111) (lf 8389615707) (lf 16912449603)) (node (lf 8191210140077751713934) (lf 123709085556881) (lf 3522869) (lf 8191210140077751713934)) (node (lf 1053944579064430754) (lf 139103322218701) (lf 3506557) (lf 1053944579064430754))))) (node (node (node (node (lf 9518817198302440767492) (lf 7315234853) (lf 139103053652125) (lf 3441023)) (node (lf 783713206245908614) (lf 136351657132200) (lf 991273) (lf 15033720928)) (node (lf 118209782145171) (lf 4765294601) (lf 68726792364093) (lf 126458065109076)) (node (lf 2214846489) (lf 5704933395) (lf 3473729) (lf 2214846489))) (node (node (lf 9463472261) (lf 12819243183) (lf 123710025195679) (lf 86871619387416)) (node (lf 1543675923) (lf 68723570810925) (lf 139104396091597) (lf 125355600674856)) (node (lf 10268876937) (lf 1053962173398220994) (lf 3162371) (lf 15033262176)) (node (lf 123705863954577) (lf 122609976533143) (lf 3391829) (lf 123705863954577))) (node (node (lf 22541666164743) (lf 7583703081) (lf 9445746397716005191840) (lf 136349643374616)) (node (lf 46732801155093) (lf 175926021685296) (lf 1974385) (lf 136351522422836)) (node (lf 88521223397525) (lf 7449747535) (lf 3178773) (lf 16107044971)) (node (lf 125905692598437) (lf 6376104027) (lf 3514795) (lf 125905692598437))) (node (node (lf 1155085) (lf 1387141674136125476) (lf 130857387475110) (lf 10603749406)) (node (lf 17044108140551) (lf 125907840311429) (lf 2072805) (lf 14362001475)) (node (lf 88521357615255) (lf 6510223439) (lf 3309861) (lf 88521357615255)) (node (lf 11342749833) (lf 51132995575837) (lf 3408249) (lf 11342749833)))) (node (node (node (lf 1597573) (lf 12684992677) (lf 53332690034719) (lf 85771570872336)) (node (lf 82208726765350394861289480) (lf 12819341499) (lf 1007723) (lf 16107462768)) (node (lf 118209782145159) (lf 1477224662940811272) (lf 1711436585126035516) (lf 136353669906516)) (node (lf 18143888220177) (lf 51132995510293) (lf 3408201) (lf 18143888220177))) (node (node (lf 1105927) (lf 12819226767) (lf 122610245099679) (lf 98966247473176)) (node (lf 10403111059) (lf 139100905906333) (lf 8855504637150434525356) (lf 131952670539816)) (node (lf 10404369013426366930962) (lf 7315497029) (lf 3252619) (lf 138553498501216)) (node (lf 123705863905425) (lf 122060220711062) (lf 3359063) (lf 123705863905425))) (node (node (lf 22541666230281) (lf 132503030849705) (lf 106993846205060452603936802) (lf 12215091228)) (node (lf 83418980732527781374738436) (lf 565315) (lf 1153054011731837104) (lf 14228570196)) (node (lf 103914386186389) (lf 7449731087) (lf 3408153) (lf 16912449643)) (node (lf 127005338443943) (lf 1810525) (lf 3178861) (lf 127005338443943))) (node (node (lf 95118293082253) (lf 12282290327) (lf 925799) (lf 126454441230366)) (node (lf 47830836371463) (lf 1026937276495052932) (lf 1876149) (lf 15302418532)) (node (lf 122606218076303) (lf 6510223377) (lf 3309867) (lf 122606218076303)) (node (lf 1433773) (lf 105181121517887267174711324) (lf 3539321) (lf 1433773)))) (node (node (node (lf 1335443) (lf 15906218125) (lf 53332689936415) (lf 116557896908816)) (node (lf 114910844559503) (lf 4094124085) (lf 68727060930661) (lf 16912769148)) (node (lf 1253401) (lf 1679555) (lf 210014908956734) (lf 126458199326806)) (node (lf 6509830169) (lf 12544200348022960848916) (lf 3195211) (lf 6509830169))) (node (node (lf 13355786375) (lf 1450033) (lf 1843297) (lf 116558433779736)) (node (lf 29138736029715) (lf 516143) (lf 7584211023) (lf 12080144436)) (node (lf 120407060603027) (lf 14027432077) (lf 3350935) (lf 131956697071716)) (node (lf 811043) (lf 136904298930391) (lf 3178845) (lf 811043))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 59930162274341) (lf 126454307012636)) (node (lf 99516339658901) (lf 1614019) (lf 1007699) (lf 15436529766)) (node (lf 8117414157133615939732) (lf 14966972615) (lf 3522841) (lf 138555109113976)) (node (lf 100617059360903) (lf 68725718605853) (lf 3211631) (lf 100617059360903))) (node (node (lf 1171471) (lf 16711606453) (lf 843817) (lf 138549069316126)) (node (lf 118207768879251) (lf 5839052807) (lf 2040025) (lf 16107724912)) (node (lf 8191210140627843104918) (lf 123709085573265) (lf 3391797) (lf 8191210140627843104918)) (node (lf 1532079) (lf 139103053766813) (lf 3391869) (lf 1532079)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 6376054863) (lf 131951059927056)) (node (lf 7674638247921714299016) (lf 4094074909) (lf 110016382146554406048989228) (lf 13087604776)) (node (lf 1261021641035644936) (lf 1794255) (lf 141303956250849) (lf 136353804124246)) (node (lf 88521357631633) (lf 1540282755446358086) (lf 3359055) (lf 88521357631633))) (node (node (lf 13355901063) (lf 3288703017) (lf 1585320401457250336) (lf 126454038577176)) (node (lf 29139004497941) (lf 105015642808479) (lf 132507192058063) (lf 125356405981236)) (node (lf 1286173) (lf 8707854109071898083468) (lf 3547567) (lf 15772467302)) (node (lf 55528894341157) (lf 136903762026649) (lf 3375457) (lf 55528894341157))) (node (node (lf 92919001325701) (lf 3959857203) (lf 15973802182) (lf 138548935098396)) (node (lf 7822230218758660702340) (lf 6778691653) (lf 2072825) (lf 16644489336)) (node (lf 1302559) (lf 14966972559) (lf 3522845) (lf 1302559)) (node (lf 1384489) (lf 68725987057741) (lf 3359091) (lf 1384489))) (node (node (lf 96217938927759) (lf 12148088985) (lf 8120999977) (lf 1490979)) (node (lf 118207768879239) (lf 127008023044231) (lf 8389615675) (lf 16913031292)) (node (lf 1318945) (lf 132505178579089) (lf 3350935) (lf 1318945)) (node (lf 1417261) (lf 123709890863261) (lf 3539325) (lf 1417261))))) (node (node (node (node (lf 1106053) (lf 7315365933) (lf 9298167940976811278492) (lf 3473791)) (node (lf 927837190414786694) (lf 136351522816152) (lf 893035) (lf 15301640227)) (node (lf 100615985488007) (lf 663621) (lf 1711436586065690716) (lf 14227955796)) (node (lf 53328528793625) (lf 6107619411) (lf 3506497) (lf 53328528793625))) (node (node (lf 13221568645) (lf 12819226791) (lf 123710025162959) (lf 10200834072)) (node (lf 1812127763) (lf 68723570810909) (lf 139104396091565) (lf 126455112319016)) (node (lf 14563877013) (lf 1679437) (lf 3187075) (lf 15772418144)) (node (lf 88521223381137) (lf 122060287959238) (lf 3424597) (lf 88521223381137))) (node (node (lf 1677795335) (lf 7583703057) (lf 9445746397716005126304) (lf 138548666662936)) (node (lf 29139004465157) (lf 175926021685280) (lf 62129856946225) (lf 138550545711156)) (node (lf 88521223397517) (lf 7449731143) (lf 3211543) (lf 16108052592)) (node (lf 125905424130181) (lf 6241869907) (lf 3539297) (lf 125905424130181))) (node (node (lf 42333143965709) (lf 1387141674136125460) (lf 8121016421) (lf 116558836432926)) (node (lf 47830836387863) (lf 1026937276964839618) (lf 2072789) (lf 15033172035)) (node (lf 122606352326811) (lf 7583965263) (lf 3162411) (lf 122606352326811)) (node (lf 792726454291169416) (lf 68725718556701) (lf 3424633) (lf 792726454291169416)))) (node (node (node (lf 1204359) (lf 11611185293) (lf 53332690001999) (lf 86871082516496)) (node (lf 82209907429036952849072136) (lf 12685107355) (lf 1941739) (lf 16643981347)) (node (lf 6715326495144419672198) (lf 745551) (lf 1153060608667254972) (lf 138552693194836)) (node (lf 2214830105) (lf 1531274456545771588) (lf 3424585) (lf 2214830105))) (node (node (lf 1543577607) (lf 16040583343) (lf 122609976598687) (lf 12215058456)) (node (lf 84672462880915) (lf 1135011022429913260) (lf 9298226494919463764140) (lf 136350717116456)) (node (lf 87421711769747) (lf 7315628109) (lf 3260675) (lf 126459138850916)) (node (lf 725166411895472272) (lf 123709622509781) (lf 3408215) (lf 725166411895472272))) (node (node (lf 1677860873) (lf 132503030849681) (lf 1876069) (lf 116558702215196)) (node (lf 86321931657363) (lf 581699) (lf 1085498367919390896) (lf 14362787926)) (node (lf 121506572230797) (lf 100949364644900102929432590) (lf 3424537) (lf 16913358972)) (node (lf 100616656707719) (lf 53332555817045) (lf 3244397) (lf 100616656707719))) (node (node (lf 112710479126669) (lf 104465886920854) (lf 7584145449) (lf 10604077086)) (node (lf 10256524826167014998022) (lf 1630279) (lf 2039929) (lf 15435874371)) (node (lf 122608365592731) (lf 7583965201) (lf 3326251) (lf 122608365592731)) (node (lf 1532077) (lf 139103322218715) (lf 3187075) (lf 1532077)))) (node (node (node (lf 1597587) (lf 8707709976289488437388) (lf 6510338079) (lf 123154966773776)) (node (lf 114910844559501) (lf 8389107771) (lf 68727060930637) (lf 98967321215016)) (node (lf 18143619768341) (lf 1794253) (lf 210014103650366) (lf 14362173526)) (node (lf 6509830161) (lf 1531274456545656852) (lf 3244363) (lf 6509830161))) (node (node (lf 11208351879) (lf 3288719401) (lf 53332689952801) (lf 117657945423896)) (node (lf 46730922074131) (lf 516127) (lf 7584210991) (lf 116560312827956)) (node (lf 120409073885339) (lf 15906480325) (lf 3416479) (lf 136354743648356)) (node (lf 1368227) (lf 123709622509721) (lf 3293533) (lf 1368227))) (node (node (lf 92918464454791) (lf 132503030800529) (lf 129757741613220) (lf 15771861020)) (node (lf 117108525703317) (lf 1630403) (lf 1007667) (lf 1491051)) (node (lf 8117414157133615939724) (lf 16040714439) (lf 3326235) (lf 8117414157133615939724)) (node (lf 127005875364007) (lf 53332555767885) (lf 3285391) (lf 127005875364007))) (node (node (lf 9961593105864873598982) (lf 12282306713) (lf 925797) (lf 11274616867)) (node (lf 87421443301511) (lf 56630687948871) (lf 17249018073) (lf 16643981379)) (node (lf 8191210140627843104910) (lf 132505178595473) (lf 3424565) (lf 8191210140627843104910)) (node (lf 1925295) (lf 139103322218709) (lf 3416479) (lf 1925295)))) (node (node (node (lf 2483134469) (lf 4228243471) (lf 6376054815) (lf 136349106503696)) (node (lf 7674638256168252850316) (lf 8389107765) (lf 139104396091621) (lf 116559507521576)) (node (lf 1261025489527685128) (lf 1925327) (lf 141304157634800) (lf 138552827412566)) (node (lf 123705863954589) (lf 1540282755446358038) (lf 3457359) (lf 123705863954589))) (node (node (lf 13356032135) (lf 3288702993) (lf 1585320401323032608) (lf 10201423896)) (node (lf 46731190542357) (lf 105015844192430) (lf 132507192058031) (lf 126455917625396)) (node (lf 51129237069845) (lf 1695823) (lf 3383707) (lf 131956831289446)) (node (lf 55528894275589) (lf 136904298930329) (lf 3408225) (lf 55528894275589))) (node (node (lf 92919001391241) (lf 3557187603) (lf 15973802150) (lf 92369580261406)) (node (lf 1237015) (lf 5704818693) (lf 2040037) (lf 16912924796)) (node (lf 52231030448159) (lf 16040714383) (lf 3359007) (lf 52231030448159)) (node (lf 3288670217) (lf 53332555702301) (lf 3391859) (lf 3288670217))) (node (node (lf 113810124972175) (lf 16711590057) (lf 827433) (lf 1491107)) (node (lf 118209782161559) (lf 963883583311200390) (lf 1007707) (lf 117661971955796)) (node (lf 18144022470681) (lf 132506252353681) (lf 3375425) (lf 18144022470681)) (node (lf 3288703013) (lf 139103322218653) (lf 3359103) (lf 3288703013))))) (node (node (node (node (lf 1204357) (lf 12685025453) (lf 1826911) (lf 3539327)) (node (lf 927837191354310790) (lf 4228358203) (lf 909419) (lf 15302156388)) (node (lf 118208171532423) (lf 565257) (lf 1711436586065690684) (lf 15772319828)) (node (lf 2214846481) (lf 5839151123) (lf 3522881) (lf 2214846481))) (node (node (lf 13221601413) (lf 11745419407) (lf 123710025162911) (lf 10939990040)) (node (lf 3422740499) (lf 139100906021021) (lf 132507057627309) (lf 11275165736)) (node (lf 7969714099905612644488) (lf 6241787981) (lf 3195139) (lf 131956428636256)) (node (lf 123705863938201) (lf 122060287959190) (lf 3490133) (lf 123705863938201))) (node (node (lf 13745036271621) (lf 91882494582086001678942224) (lf 9445746397715736690848) (lf 86871887822876)) (node (lf 46732801187861) (lf 175926021586976) (lf 132507192107217) (lf 1491011)) (node (lf 103914654638235) (lf 5302181903) (lf 3277079) (lf 16643981419)) (node (lf 100617059377319) (lf 14967070875) (lf 3309923) (lf 100617059377319))) (node (node (lf 86321394720901) (lf 1387137825643986964) (lf 843877) (lf 123155906297886)) (node (lf 47830433718279) (lf 954875284410613892) (lf 2072757) (lf 15033983072)) (node (lf 122606352326807) (lf 6510223437) (lf 3195179) (lf 122606352326807)) (node (lf 385069) (lf 68725718491165) (lf 3449251) (lf 385069)))) (node (node (node (lf 1335431) (lf 12684992653) (lf 6510338135) (lf 92368640737296)) (node (lf 82209907429036952849055752) (lf 12819325083) (lf 1958123) (lf 16644333688)) (node (lf 7895918115861830975622) (lf 12175328519692063703106) (lf 210014909087838) (lf 123159664394326)) (node (lf 6509830173) (lf 1531274456545771540) (lf 3490121) (lf 6509830173))) (node (node (lf 1543626759) (lf 16040452239) (lf 1008928926708973774) (lf 10201096216)) (node (lf 1220629) (lf 1564735) (lf 1957999) (lf 138549740404776)) (node (lf 102815008792731) (lf 14027432133) (lf 3293443) (lf 15301697636)) (node (lf 303139) (lf 136903762043093) (lf 3424599) (lf 303139))) (node (node (lf 2751602697) (lf 97318390276241) (lf 7315693637) (lf 123155772080156)) (node (lf 117108525670547) (lf 680003) (lf 1153054011731607728) (lf 15033876576)) (node (lf 6936696433977169445004) (lf 14027448519) (lf 3473689) (lf 136355548954736)) (node (lf 127005875314855) (lf 68725987057755) (lf 3309933) (lf 127005875314855))) (node (node (lf 112711552966797) (lf 12282405033) (lf 991335) (lf 131951999451166)) (node (lf 10256777031044682629126) (lf 5839118407) (lf 3080313) (lf 15436636262)) (node (lf 7010483411371519295630) (lf 101553901350691461298487312) (lf 3211569) (lf 7010483411371519295630)) (node (lf 1925293) (lf 123709890977949) (lf 3219847) (lf 1925293)))) (node (node (node (lf 873787397950718084) (lf 1433647) (lf 6376087639) (lf 125353990062096)) (node (lf 6493974569610265067656) (lf 68723570860085) (lf 68727060930605) (lf 12215189544)) (node (lf 10330320810210796666888) (lf 1925325) (lf 141304224751857) (lf 15772336214)) (node (lf 87046200935750735069642768) (lf 990910679573102740) (lf 3293515) (lf 87046200935750735069642768))) (node (node (lf 13355835527) (lf 3288719377) (lf 1585320401457348688) (lf 123155503644696)) (node (lf 29139004465171) (lf 4228341791) (lf 7449927759) (lf 117659824472116)) (node (lf 837756402579759250) (lf 13758931085) (lf 3449251) (lf 138553766936676)) (node (lf 1351717) (lf 136903762043033) (lf 3342685) (lf 1351717))) (node (node (lf 84122371432581) (lf 797232803100295312) (lf 1892455) (lf 131951865233436)) (node (lf 99516339626117) (lf 1613893) (lf 679987) (lf 1925302)) (node (lf 8117414155484147122316) (lf 13893165199) (lf 3440925) (lf 8117414155484147122316)) (node (lf 127005875298439) (lf 68725987057749) (lf 3342703) (lf 127005875298439))) (node (node (lf 87420906365063) (lf 16711606441) (lf 7584129065) (lf 11275624488)) (node (lf 100615985504407) (lf 127008023109831) (lf 1024123) (lf 16644595832)) (node (lf 8191210140627843072142) (lf 132506252353741) (lf 3506485) (lf 8191210140627843072142)) (node (lf 1925307) (lf 123709890928797) (lf 3441021) (lf 1925307)))) (node (node (node (lf 2483200005) (lf 7449600047) (lf 6375989279) (lf 138548129792016)) (node (lf 7674638256168252850312) (lf 8389107757) (lf 132507057823949) (lf 117659019165736)) (node (lf 1261025489527668744) (lf 1794243) (lf 141304157634784) (lf 125359358771296)) (node (lf 88521357598865) (lf 1540278906820018198) (lf 3178833) (lf 88521357598865))) (node (node (lf 7305658333200028598407) (lf 7583703085) (lf 9445746397716005191888) (lf 15771828248)) (node (lf 29138736029701) (lf 4228358177) (lf 1080995317913600174) (lf 12080472116)) (node (lf 85837127663781805736280084) (lf 5436465223) (lf 3211535) (lf 136354877866086)) (node (lf 88255274378863047984037892) (lf 1117012018962530456) (lf 3440993) (lf 88255274378863047984037892))) (node (node (lf 756688309946753158) (lf 1482805) (lf 130857387475110) (lf 98966650126366)) (node (lf 17044108140563) (lf 55531042086981) (lf 2040021) (lf 14227767363)) (node (lf 86441664369572614550798358) (lf 8781650092566125265038) (lf 3326241) (lf 86441664369572614550798358)) (node (lf 11879653543) (lf 68725987057693) (lf 3252619) (lf 11879653543))) (node (node (lf 96217938911367) (lf 16711491737) (lf 991345) (lf 14227767331)) (node (lf 100615985488019) (lf 1035941177349128326) (lf 1007675) (lf 123159530176596)) (node (lf 2214846493) (lf 1080978823360118928) (lf 3408193) (lf 2214846493)) (node (lf 4094042157) (lf 121510330736797) (lf 3383707) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe6a3aac2f10735 0x16fa17ac2f5081a 0x10e43abc54d0bce 0x1d6e27b85128eb3) (w 0x53a3aec3810739 0x144a0a7c20b041a 0x16ac1d0420b89a6 0x83608e85490a7a)) (q (w 0x992038c33700e1 0x17fc2d5475f8186 0x1d8e2fa85f28ec3 0x8bc04247658b7a) (w 0x12c62588510845f 0xe743b3c7610a91 0x10a421183228ed3 0x1db626b839c8ed7))) (q (q (w 0x17f23b7c381071d 0x1dce2f887718bfe 0x13dc20e85090a26 0x1dde05d82648eeb) (w 0x14523bcc4d70536 0x17823bdc53d0bfa 0x1df627785fd0bfe 0x155a3bfc77b0af9)) (q (w 0x15fa3c0c5750bce 0x17bc2c947838bea 0x1e162ff85ba8b27 0x13623c3c43b0bfa) (w 0x144a2edc53d0bb6 0x1e262be853d0bfa 0x168a3c5c5e70ae9 0x1e3e2de878d8bea)))) (q (q (q (w 0x1e4629b85e509dd 0xe6c3c2c7850b55 0x1dee3bd85ba8f27 0x16143cac5c30b81) (w 0x15ca3ccc43b0f2f 0x13dc287479b8f06 0x1e7e2f385a48f3b 0xe4e0a083930aae)) (q (w 0x143a2abc427074d 0x10f23d0c39b09a6 0x1e8e2d185350b7a 0x144a2dfc7910b7d) (w 0x13dc28847a58f0e 0x1ea60e8803e8f4f 0x13ba3d5c5ff0af9 0x1ebe29a87ad8bc6))) (q (q (w 0xb1c3c8c7910b01 0x14f42be82c68f63 0x151407647b38bfa 0x15160cc816e81db) (w 0x1ed62c0878b04d1 0x1ebc2b947b78582 0x1ee60cc81708f5f 0x1eee27084db0d89)) (q (w 0x1c2a2acc5390ab1 0x1efe26d87bd89ca 0x1f0627384e50d69 0xc3c2b585b90b2d) (w 0xd2c3d047c383d2 0x14cc2b64347868e 0x664093456d83d2 0x1a5413a86b08f43))))) (q (q (q (q (w 0x9ec13886968f8b 0x17d42b947c58f8a 0x1a3c37b80168f8f 0x1a9c13a86d48def) (w 0x9d413f86da8f93 0x1f36251850c8f97 0x1f3e2d385c30aed 0xe522fec7ab0bf9)) (q (w 0x170c2d347a38f46 0x69c0cc86668f57 0x1f4e2f385e48fa3 0x13bc1c8878d0bc5) (w 0x49a3ebc3810fab 0x13f428947d9834e 0x1f7626a85128fb7 0xe423efc3f9087d))) (q (q (w 0x15ac0f447e189ae 0x1f8e1aa84c08ad7 0x17da099c1330791 0x179c2fb478b8f16) (w 0x9a43c585088fcb 0x1f9e27b85088f17 0x18b23f4c4f70a0d 0x17ca3f5c629039e)) (q (w 0x1fb616287838f06 0xd4c1e3c3c7085d 0xe6a217c17702de 0x135c13247ef881e) (w 0x1fce0c486228fe3 0x12e418785930ba5 0x174e2f385ae8b27 0x179c2c647f58c06)))) (q (q (q (w 0x13e02786088b1b 0xc2b485df0a51 0x14d42f985088fef 0x1fee3b285088ff3) (w 0xfcc1e447fd887a 0xaac0fc47ff8262 0x10543d242a7854e 0xa3c15e47a5856a)) (q (w 0x14c215ec17702e2 0x1d842f845318a66 0x16c62e185b08a67 0x10e428482bf0eb5) (w 0x14dc2dd85f10c06 0xe6c2d585af0a7a 0xafe1eb84f70702 0xe3a29ec4f70a09))) (q (q (w 0x18e22d5c3d9018e 0x1d9421e45af88fa 0x6e43f547658a0a 0x17dc29b857504c6) (w 0x135c27b829d0a12 0x17dc29b85a5071a 0xb6c27b829d0a12 0x18ac26e863907ae)) (q (w 0x18cc26d864509c2 0x1e4c21c47eb89be 0x20063cd82c48f27 0xda421e480384ca) (w 0xd3c2538322900b 0x201e16a84cf0996 0x7623fdc7fb0871 0x141a404c22103be)))))) (q (q (q (q (q (w 0xa74164880b8f06 0x203e24b8506901b 0x170c2c74811853a 0x204e0e786ca8b1f) (w 0x47c2a9c53b0aa5 0x205e21583a6902b 0x1e94191866505fa 0x132c1b0834f0662)) (q (w 0x13dc38382d5099e 0x90c249880c8f4b 0x103c1d386fc9033 0xd842e0843b080e) (w 0x12442c284c90a72 0x1e94119880d0592 0xa7413588190e12 0x204c34e82810326))) (q (q (w 0x13cc35a870109ee 0xf427084df09ba 0xe52140c7eb08b2 0x73c35845c185b6) (w 0x1e963cf85f68d6b 0x169c28484d3071d 0x15dc29b85390bee 0x1eac2e045398aea)) (q (w 0xa7428486d10bf2 0x15d627b80c307ae 0x14a629585290005 0x1ad426e81cf0ae9) (w 0x16941c7452b84fa 0x9942fb84d70a6e 0x47a29bc5390a12 0xa7429b45758eb2)))) (q (q (q (w 0x1fac06183d70b4b 0x16922d3c4f70502 0x1ad606185a589ee 0x11f435d475987ae) (w 0x133c19884ac9027 0x120439944ad8996 0x88425648198d46 0x9cc0ec881903d6)) (q (w 0x206e0da86bb0e62 0x1aac1b484930ec9 0x7ac1108193095a 0x1a5413984f703b2) (w 0x11f428081b50d52 0x1d961eb85011036 0x1a5a40dc12f02e5 0x1d9240ec69504e6))) (q (q (w 0x14ac22c803d09ba 0xa062d387eb0502 0x1b42295c56d0bad 0x124426645a788fa) (w 0x207e16d86d08ecb 0x1412140c4f10501 0x14ec2bc432b8656 0x15e63fb81e88a77)) (q (w 0x14e626a853904c9 0x7a23fbc6b50d29 0x11f439945698ad2 0x165418748218902) (w 0x1e0e3c1850a8b2b 0x17cc1c684d30a11 0xf22411c5350b46 0x10408f48258262))))) (q (q (q (q (w 0x15cc2fa854a904f 0x20ae41086aa9053 0x15cc2d187e104cd 0x47c2a585a38a6a) (w 0x20be0618266905b 0x10f2418c06702b1 0x152a419c11f0eae 0x20de1c888358f1a)) (q (w 0x148e29285230005 0x30c16d81b91059 0x14426e87bb0e6e 0x1eee23e87368a4b) (w 0x1b740e785250d5d 0x1fac14084db0326 0x1fae17687ee8a4b 0x1fba416c051023d))) (q (q (w 0xf6421c48398702 0x20f623b87509077 0xe8215fc40f057d 0x20d408c483f81ba) (w 0x6c44174841871e 0x17cc3f34843835e 0x4c419148458a6a 0x15362f3854c908f)) (q (w 0x103c3c945e78b02 0x20260da88088f27 0xbf2424c3d90c95 0xac4295484b85aa) (w 0x143c289821f0972 0x11de23b87308a57 0x1c32426c0bf023d 0xa0626d85250502)))) (q (q (q (w 0x1374292c47d0e01 0x214601e884a909f 0x272140c4df0501 0x1354284485380d6) (w 0x15cc2f9885584ca 0x1e1421d45358a6a 0x94c04e45738742 0x1e1623e86508be7)) (q (w 0x1e4a42bc47d0e21 0x2b23c9c3cf070a 0x2152067c0cf025a 0x10f242cc5f90aee) (w 0x1eec357485b8f2e 0x217e13c828090bb 0x1abc0f584ad1079 0x6d413f880903b2))) (q (q (w 0x217c1408459007a 0x136c26e87370e9a 0x2004131480989e2 0xbf61a982fc9003) (w 0xbf241ec27f03b1 0xab217ec2d50746 0x89c04243a3851a 0x218612082c8844f)) (q (w 0xa0401e81b51079 0xa0623e869c807b 0x137425688210d2d 0x7d411081cb0a02) (w 0x13c442f803d03d6 0x211a01ec80908b2 0x1dac0bb817306ae 0x634164422185aa))))))) (q (q (q (q (q (q (w 0xad428944598542 0xf9429b44ad883a 0x1e94284476b854a 0x31c1f2876f0f4b) (w 0xcc42654809854a 0xf943b744cf899e 0x1e941c7476f817a 0x1ec04f47a587ca)) (q (w 0x211e21283a4907b 0x12fa42fc4210749 0x109c223486386aa 0xdc4212844690cb) (w 0x21a61fd844890cf 0x21ae21083ef0885 0x8c2436c4930a0d 0x1f942f2486f80f6))) (q (q (w 0x17823f2c5090bcb 0xeb41d348718ec2 0x14c6298800290e7 0x1dd243ac07b02ed) (w 0x16242c34775856a 0x21de1be80a08b0f 0x107425687f50739 0x202243cc4f70feb)) (q (w 0x13dc256487b89ee 0x21f615a87b0895b 0x1ece25682b50f65 0x1c2117c35d045d) (w 0xd41134071804e 0x89e24784c0806b 0xb9217fc2d505fd 0xb4c17342e585a6)))) (q (q (q (w 0xba616982e885cf 0x762175c2d305d5 0x123c25f41d9836a 0x12ae24684aa86bb) (w 0x218a25fc48f0fc5 0x121424d44c1891e 0x12e624384b88937 0x6fa225c4890895)) (q (w 0x7bc40341bf835e 0x1dae063876a8fc7 0xd1a110c19d0441 0x14bc00143478836) (w 0x149e29380028a5f 0x7a2001c52d0005 0x159c0f4452d8aca 0x15962c8830e83d3))) (q (q (w 0xc3a2b3c597061d 0x166c1a6430f8b32 0xd362ce834c8b23 0x112a2cbc5c90895) (w 0x177426c444b8b8e 0x15762ff855c89b3 0x13622c8c5ff0b21 0x17642a044d98bea)) (q (w 0xd362ec834c8a83 0x156a2a8c5c30aa1 0x17b4296455b8b12 0x15962f685648a5b) (w 0x7a2293c5ef0a4d 0x177c2b041e98bde 0xe2ea80028ac3 0x14ba2c4c5b90b69))))) (q (q (q (q (w 0x16e42b3452f8b72 0x15562bd85548acf 0x5a2afc57b0abd 0xb4c00b43198632) (w 0xb5616a801685a7 0x5a189c313002d 0x1a6c00b431f863e 0x166637580168af7)) (q (w 0x5a2cdc6e1002d 0x1bcc00b459d8df6 0x16e636480168b6b 0x5a2e1c6ef002d) (w 0x1b9c00b45c78c62 0x5600a8322802f 0xc8a005c00b0645 0x6cc2cb40118022))) (q (q (w 0x6ce0d9844a8647 0x1662225c6770af5 0x1a042cd457b8d0e 0x1666349859c8b2f) (w 0x16e22cdc68b0b69 0x1a242e1459d8cfa 0x16e631385c68b6b 0x196a00bc683002d)) (q (w 0x15e22e1c29b053a 0x1bda2bcc25d04b6 0x1d240058011002a 0x17260e784608b8f) (w 0xe841c382f30a51 0x11e433445d5873a 0x177623c86d08bb3 0x10fa2efc4790e01)))) (q (q (q (w 0x11e435d45ed86e2 0x17d623c87368bdf 0x20122ffc1cf08b9 0x8ac04b46318326) (w 0x2f41ca46838446 0x1a6e41a83948d17 0x1f8413246c9823e 0x14da370c7c70f1a)) (q (w 0x10243ed45378a72 0x102e20584388a73 0x2b2373c42b0ffd 0x151a375c12d0202) (w 0x10e2001c0ef0006 0x102a077c3cd0812 0x37c08c440b879a 0x10ac2e34547816a))) (q (q (w 0x1ac04b46ef885a 0xadc28946f380ee 0x122c283874a856f 0x13dc43646fb890a) (w 0x1f8624585048fb7 0x14f227dc4fb0a11 0x41c37b47ff8ec6 0x86c28848058202)) (q (w 0x86c28a48078432 0x15942cf48358432 0x218e15d886e8b3f 0x42e08581030b31) (w 0x142a3f0c4850fc1 0xa5427d486f83fe 0x21fe2a985ea89f7 0x220624584870a1d)))))) (q (q (q (q (q (w 0x220e15884ff0a25 0x104421d83430a1d 0x221e15882c4910b 0x2a605a80a9071d) (w 0x2c00a80110af5 0x21be100886e9113 0x9b2445c5510231 0xdd404e488d8212)) (q (w 0x173c24d488f80fa 0xa5444348918ace 0x8d411d856a852b 0x12f40ea845c910f) (w 0x120c23e87349127 0x225e2c382c4912b 0xb1244cc7890589 0x47a44dc54d0b02))) (q (q (w 0xfcc2e3489d8bce 0xabc105489f8806 0x10140cd80989143 0x101618d807d06ea) (w 0x169a3f6c7ed0fcd 0x1fea44ac89504e6 0x229620a88a389ee 0x159a405c80b0589)) (q (w 0x45a453c4110812 0x1d5c21d41178a9a 0xf5c36e4757823e 0x125c3c182c89153) (w 0x8a40ec4783853e 0xe3a0ecc46108b6 0x1ec04e478f8f1e 0x1dc04b48ab849a)))) (q (q (q (w 0x27c011809c915b 0x22be11e82c88047 0x141a209c4130875 0xec17e48b1853a) (w 0x20ee0c7883a85fb 0x155a459c03305fd 0xe9a45ac3b501f2 0xd4c17f48b781fa)) (q (w 0x1a9245cc3a9074e 0x103c35048bb88de 0x22fe23f86aa917b 0x230622d803d08b9) (w 0x14c2345c2db0d15 0xc3c2ea80e101ce 0xd1c2c845d58b2a 0x1dc43b084b305de))) (q (q (w 0x4a6094813e868f 0x59e0b3816902a1 0x5a614f886f0591 0x164627b877d0a21) (w 0x1f52437c87109dd 0x1f5616582cf0186 0x4622bbc88b0aed 0x103c41d48718d36)) (q (w 0x222e23c86e89077 0x230e28c837d0889 0x178a040c08102ed 0x31c1324845908a) (w 0x231e2f484ee918b 0x1a62464c86f073d 0x10a404048cb8906 0x211642284ee8103))))) (q (q (q (q (w 0xea2466c373088d 0x4fa467c3a706a6 0x13423c0c2650f02 0xecc2ab48d186f6) (w 0xe9401d83a68aaf 0x235608383aa91a7 0x118401c83b30751 0x67422148d785f6)) (q (w 0xb3c061839091b3 0x13408e48db8596 0xb3c16687ee91bb 0xabc0398176859f) (w 0x237e0c2843880e7 0x238617d81d108c1 0x474471c551118d 0x239e0c182c491cb))) (q (q (w 0xf223c8c7910591 0xa7c40748e98842 0x23ae27b876a901f 0x1452476c29d04c5) (w 0x1b405048ef8f0e 0x6dc22a48f186f6 0x23d60c782c491e7 0x9e437a82751195)) (q (w 0x13a436f48f78d8e 0x222c47b862f0faa 0x1acc13788ca9117 0xb12359c6c71116) (w 0x542cb488b853a 0x232e38380110016 0x1ea617d80770f51 0x23e61fd806d02a1)))) (q (q (q (w 0xa9c25e824b0995 0xe0446448fb8a1a 0xcb41e1830e9193 0x1fce0c987f291fb) (w 0x23fe05c80c90a61 0x23a2480c3d71045 0x11fc39e48e987da 0xa2c0fc490388de)) (q (w 0x15e62bc8264920b 0x14223d0c0f50f41 0x7cc15649078546 0x6c4476490983d6) (w 0x1df410541af835e 0x107415a886f073a 0x1df644d81188363 0x21be277887f023d))) (q (q (w 0x6c243fc8e30231 0x5fc16241b181ca 0x238e24186749137 0x23b6139868d04de) (w 0x1a32025c04b023d 0x1543d448e391c6 0x13dc207850e8f53 0x23b6476867a9217)) (q (w 0x47a486c36b0879 0xd54425418b8316 0x1f1c0d7490f88ba 0x17220d7c8ed0cf2) (w 0x13743424911921e 0x178c277868d08fa 0x1a3413b8675035e 0x19ec0d785e309de)))))))) (q (q (q (q (q (q (q (w 0x19e43d78842835f 0x84c255467591da 0x9d433d42138672 0x1a3433a862511c6) (w 0x6bc26d86908673 0x139433f43398672 0x6be0d786910672 0xb1219cc2491079)) (q (w 0xc9c1f54625856a 0x19d61be886487d7 0x6ca317c8f70c5d 0xb4419141b385a2) (w 0xc8e46d862e85a3 0x1ea233cc7d50c5d 0x6a447c467b820e 0x1a1624288fc8cff))) (q (q (w 0x1012346c00d1171 0x8fc3c144058622 0xd1e20d83468d23 0x17e02f800500c1) (w 0xc3a030c365068d 0x22ea1a3c3cd07aa 0x14402747838906 0x14341098158809f)) (q (w 0x129412984d08427 0x1ebe3e782688f53 0xbc41c380e1073d 0x210e1df84428fab) (w 0x1d9e08c87670eb9 0x4e2432c7311111 0x4e60bb81790332 0x1e341f0832b0719)))) (q (q (q (w 0x11fc3a8432b8ec6 0x11fc23c87329113 0x22ee23787409173 0x236e1bb83fb0889) (w 0x22ba3f2c7e509dd 0x83c48248af8322 0x1ee40a881530456 0x105c287420f82e6)) (q (w 0x68c0b8422b89fa 0x105c20d87c289fb 0x96c3af48e3835e 0xde41b9800a8ebf) (w 0x10ec193843891db 0x14ae0d7852a864f 0x149a291c1af0a45 0x6bc2984527835e))) (q (q (w 0x14a60d785288a63 0x15aa297c1af0a5d 0x6bc2b6456b835e 0x15a60d785688adb) (w 0x7a2296c1af0a59 0x6bc00141e9835e 0x1f0e0d787c28007 0x1752443c1af110d)) (q (w 0x6bc2bc45d5835e 0x6be0d788fe8af3 0x239a47bc3630f85 0xa743f348e7856a) (w 0x190c1d8871a91f3 0xebc1dd863491fb 0x34437b43af91fa 0x62440143bb819a))))) (q (q (q (q (w 0x23f615a84150fba 0x23fe32282750db9 0x57c0b0802f0a61 0x2416062813d016e) (w 0x57e0af802f02c1 0xfac05c81af0256 0x15942aa85b3120a 0x10ec1938343061e)) (q (w 0x15f42ae84870872 0x1bd4095c5850f2a 0xb142c087d309de 0x14e43ad85150312) (w 0xad420a851309fe 0x137c36f43eb91fa 0x15fc095878d0646 0x13fc47e83eb058a))) (q (q (w 0x6243ad85390a26 0x4ae20a82b50a2a 0x13321f5c0c31005 0x225c3034555844e) (w 0x62415a812b112f 0x6fc29785628257 0x2c00880168ac7 0xc3a00bc725002a)) (q (w 0x5940ac48fd8a62 0x2ec326415782ae 0x16cc1f441658186 0x7c2b145b38aca) (w 0xe6a00fc26304ca 0x3b2482c41b05de 0x31c42a40ed8a4e 0x21563b187c707ca)))) (q (q (q (w 0x23f2462c29b1189 0xbec46a491385b2 0xc5c232886491ab 0x12c218ec321063a) (w 0x125c3e1432189ee 0x9b4176883e892f 0x146c1be84c88963 0x123424788c10e4a)) (q (w 0x1d2424186a8907f 0x7bc12b8259107e 0xfdc22241f583ea 0x96624785fe84af) (w 0x20fe15a8183058d 0x7d60fa82590dad 0x245614e84e30e99 0x564038806705cd))) (q (q (w 0x215405783cb0caa 0x1d3415687d71046 0x13a427182d70e0e 0xb240bd81e108aa) (w 0xc5c0fb81ef122a 0x161c12f8233091a 0xc5e27785e30bd6 0x25422482550a39)) (q (w 0x18fc0ac83b500e2 0xf2c05786550e4a 0x1b8442a89010186 0x1c1c3a682ad1046) (w 0x115427484e305ae 0x7bc164817b03c2 0x97c119848d03ee 0x13b418b8717122a)))))) (q (q (q (q (q (w 0x13bc2f185eb0b0e 0x1c60fa873b063a 0x1b0423284eb0e61 0x1c60fa873b00e2) (w 0x25614982990ad9 0x1c43a482770dad 0x7d4239873a80e3 0x9b2038c0710d52)) (q (w 0xb1a0f0c2af01ba 0x22cc09341ef8326 0x11bc39d41f58752 0xab61eb88f883ef) (w 0x9dc35484dd08ed 0x123c03884cb0e8a 0x1c627886d7091a 0xb2218bc0c30dc1))) (q (q (w 0x17f4161431d913a 0xdc17f43218642 0x11de16d839088cb 0x123620884b70a1d) (w 0x123e06182db0dc1 0xfdc21383ad0881 0x18fe29685ca89e3 0x33a1b7c59f06dd)) (q (w 0x120c3a440cf81fe 0x15ba2cfc6a900e2 0x91c02480450a4e 0x38407385308cab) (w 0x1b0601d884a8d53 0x222a383c2d70fad 0xf5421e47178326 0x25c0a681708e4b)))) (q (q (q (w 0xacc158856a829b 0xcae1c0832a8e63 0x16aa39dc3430f85 0x7da3a2c8c509ae) (w 0x167c038874904b2 0xd143ce40718dae 0x141a0fbc41b0736 0xc0c08d42598932)) (q (w 0xc0e1c08391073e 0xd16242848b1161 0x167e0dc829b04d1 0xb3435482ef061d) (w 0xa640dd82688daf 0x96614f82588377 0x1d2616e82ef11f9 0x176a3a6c1d708c1))) (q (q (w 0xada244c48b0912 0x12d428a42b789fe 0x176e03b803e89ff 0x1652411c5670365) (w 0x115242ac3e107a2 0x87403a449d893a 0xb64179874880eb 0x1d260d08646843b)) (q (w 0x1822445c25d0a61 0x1c40fc46098482 0xa9e03882a683f3 0x2a110c0710441) (w 0x1c4008400b80e2 0x5603880148023 0x23b2459c07111f5 0x1c410748c580e2))))) (q (q (q (q (w 0x18bc05180ec80e3 0x2c00a859c8147 0x93425e886281db 0x442da420f83aa) (w 0x1152431c00b002a 0x112a476c1c30942 0x18b247dc00b002a 0x142a47ec6b10186)) (q (w 0x13541314915853a 0xa4c14c856a922f 0x246e15086489233 0x1ae631b80c30d71) (w 0xe7a48ec9170a11 0x30c31c491f85e6 0x1f443a4864e9243 0x6640cf860a8e93))) (q (q (w 0x191c0d2860c8c17 0xa643e1460b8c16 0x1f4612480968c8f 0x248e125825103f1) (w 0x1ac492c12f03f1 0x54e153815902a6 0x7e248fc0eb123d 0x28a493c2bb0572)) (q (w 0x1fc01f40a38192 0x4b4038403f8392 0x1fe00888fa80e3 0x158a076c01101d9) (w 0xc3a0e4c0210532 0x3bc19386a9067e 0x103c08a80c10876 0x3c403840ef859a)))) (q (q (q (w 0x3c616e891280e3 0xb3605a80c10a61 0x1c219fc4b50a21 0x13042ff40718026) (w 0x80c13145638b92 0x14641b8844484c7 0x249c40d81f891f7 0x244e40382c29037)) (q (w 0x2e4064852910a9 0xe6a494c391071a 0x3fc37b46d78dae 0x243c230492b820a) (w 0x24b6260845c921f 0x2f632c80bd0c85 0x1e543ae80ef0735 0x21e2077c3810b62))) (q (q (w 0xf643c7492f81ca 0x1e923c7c3811076 0xe4a150c4f70542 0x1961f182df00ca) (w 0x117216fc04d0c39 0xfbc2e34393897a 0x110c46d8371097b 0xde42e347a5888e)) (q (w 0x654486483b86e6 0x14641be8448921b 0x24ce21485c69263 0x23ea49ac4670e7d) (w 0x63442049378852 0x2f63218659017a 0x5da379c0550de5 0x93c37948418446))))))) (q (q (q (q (q (q (w 0x125624a84968de7 0x125e1f783fb0029 0x12f249cc3fd11b1 0xacc48944bd87f6) (w 0x39c022811a9227 0x24f6257845e9277 0x103c3f385330eb9 0x31c3c7453387ae)) (q (w 0xf841e887c28f1f 0x18fe31f849a927f 0xe6c177821d1251 0x180c1e8878d0ba6) (w 0x1dd407480eb0c02 0x3a643c84ad083a 0x64402682450639 0x9b210ec61d01d7))) (q (q (w 0x73c2b188798576 0x12f41bb84488ac7 0x1e9421184290b8e 0x24a60c181188f4b) (w 0x24f24a0c13102a1 0x9240fc493d85da 0x7244174249849e 0x171a0e4c0c304ca)) (q (w 0x1e924a1c3ed07f2 0xb023d2c19d077e 0x1d7c398856d046e 0x15443e385850376) (w 0x63414d80c30a96 0x47c02386a8846f 0xc3c2b382370232 0xa6c061838100ca)))) (q (q (q (w 0x11e20b841b031a 0x1f42ad812909f9 0xe3c2e380dd0b52 0xf2c1f683f9017a) (w 0x11c30e81a31086 0xe041cc8389080e 0xa6c06181130dea 0x9b2023c659031a)) (q (w 0x9e43694065924e 0x4a61de8446817b 0x111211bc0e51251 0x212a160c353069e) (w 0xb2c0784037806e 0xd4e29d826881e3 0x1d3a223c8290235 0x11822adc73508ea))) (q (q (w 0x115439a40398072 0x24b649684609253 0x231a4a2c4e30e69 0x20a413440ef81de) (w 0x231e239873e9053 0x1cfa4a3c4810e9d 0x128c268494988d6 0x20f6126883c9297)) (q (w 0xf224a6c1051095 0x17f43ee494f826a 0x254e493817692a3 0x1ab44aac47d1289) (w 0x11b4396495789b6 0x11b439049598e66 0x25762bf82c292b7 0x4724afc2b50cc1))))) (q (q (q (q (w 0x1443ab40438086 0x69c22449618326 0x75443c4963877a 0x1204239873c83ab) (w 0x259623586a490f3 0x24624b3c2790d2d 0x259c31449698472 0x20c6068883092d7)) (q (w 0x200a4b6c7710fb9 0x1f74132495192a2 0x15f42bf87710f8e 0x120435647dd8586) (w 0x14c37b496f8e9e 0xec61d888b692e3 0x28a278c19d09e1 0x121424a40a38186))) (q (q (w 0x14ae440852a892b 0x1c2379c19b0de5 0x11cc31d4071819a 0x25d613b862c92e7) (w 0x13408f497784fe 0x1fac2e449798322 0x24ce21189328fd7 0x6343b380dd00c9)) (q (w 0x1964023837d0f52 0x14644bc87a50c3a 0x1cfc3a78553039e 0x11dc23384750b52) (w 0x1a3c1c083990712 0x1ca426d87470c86 0x1d8411b87eb0ce2 0x16a42d0873f0aa6)))) (q (q (q (w 0x138c39a847708ce 0xe0432189570db6 0x255c13a84db0d86 0x11e27384db0db6) (w 0x168649388751035 0x4623b3c4670e69 0x4c40b947a5831a 0x1fae4a882c48f53)) (q (w 0x49a43ac47d0e59 0x674222495180ae 0x25f61b9844492f7 0x192a4bfc46d0cad) (w 0xaf24c0c6b1018e 0x24cc22242bd9082 0x3943fa4841833a 0x255c13b88fc8feb))) (q (q (w 0x9f44ab827f008e 0x9bc36d498392ae 0x8e42b6498592ae 0x1f2c4ab4987847e) (w 0x260c02380c30c86 0x11c4c286c2808f 0x11e435140479306 0x255e02387cb8906)) (q (w 0x255a45fc483117d 0x11e4023495789c6 0x1fbc17684609307 0x178438f87ef8ec2) (w 0x17740e784ef08f2 0x261602389570702 0x185c1e581a31261 0x30c1df8979071e)))))) (q (q (q (q (q (w 0x18e2498c3890226 0xe64498898984ea 0x26144ab84ed0702 0x178c3c685eb0aa6) (w 0x11c4c186bb09de 0x1b42498c9830da2 0x260c33481b11312 0x24c602389571262)) (q (w 0x260c396c46f0e59 0x24c627180471262 0x1af224ec1b70939 0x9d431d46bd88de) (w 0x261623786d29307 0x24c6498826f12ad 0x1772396c4790e59 0x18e2498c0471262))) (q (q (w 0x11e4343495788f2 0x24c627189309317 0x138c49888b9008d 0x24c623f86d8808f) (w 0x1a1a4c6c47d0e3d 0x462343c67708fa 0x15dc13347698ed2 0x1da22bbc25d01c2)) (q (w 0x15e21c3c38701c2 0x6f60dd8269037a 0xb123b4c0e70739 0x11c3df498f8e62) (w 0x264427682849323 0xb144b482c69327 0x1a524cac73112d3 0xfe446549978906)))) (q (q (q (w 0xefc224499987da 0x5dc1a8809e9337 0xabc136435180fa 0x88e11181f8933b) (w 0x1cd2488c1cf1221 0xad43f5499f88ea 0x268e26f86ca9343 0x99444282b30c8d)) (q (w 0x135c26983850416 0x103c3f78883064e 0x17843b885eb0a76 0x64c27785e90f2a) (w 0x78416246478dfe 0x1cc2441c18d0f4a 0x1c1432349a5847e 0xa6c44146478dbe))) (q (q (w 0x12bc258845e9107 0x134c105850f055e 0x1dc43b0840f0fde 0x139432387c08417) (w 0x264c0e78991008e 0xfd41fe864c88bf 0x232c211884287eb 0x1a0428c88b30946)) (q (w 0x752258c19d1332 0x193425884c1129a 0x154c11b88830cca 0x13bc1aa85eb0b0e) (w 0x13943e0845d0b92 0x13b4023839908be 0x8de4c981cf1322 0x117e16289a50591))))) (q (q (q (q (w 0x265422f81e71231 0x8dc27185dc83cf 0x11fc32042379322 0x11c272863288bf) (w 0x82a11bc2370983 0x96c13244d3839e 0x13bc26985e08c83 0x9a40fe82c88c8f)) (q (w 0x68c46147ef8532 0x230e0d488c29167 0x75249cc3bf1271 0xa9c4cd833302ce) (w 0x108c46584e30426 0x1a041cc89390852 0x1c2c0d88665033a 0x24dc2584167808e))) (q (q (w 0x19940ce839902ce 0xa14023870b0362 0x1b2c37f864d07ea 0x2ec057804709ca) (w 0x134c1424167846e 0x1b2c38584ef0bc2 0x59e023816709ca 0x8320eac47f0cdd)) (q (w 0x25ba106c04505e6 0x11fc3844213917e 0x8de27280470e16 0x146402384e50dfd) (w 0x1c2a0b3c167046e 0x11c27286cb0c8e 0x11c3e08167050a 0x10e073804282cf)))) (q (q (q (w 0x59a106c0e70419 0x64446e416789b6 0xb141588886846f 0x9404c43338592) (w 0xe72012c2e9004e 0x32a1cec417070a 0x32e31785230a86 0x54a0b3c1670981)) (q (w 0x135448941538336 0x12c623f872687eb 0x6fa260c0770131 0x1db4132401d803a) (w 0x152c2a487c70ec2 0xf1c0bb44d38232 0xd4603d835102de 0x1aaa1e3c829023d))) (q (q (w 0x10f2291c87912ca 0xb1a1eec36707ba 0x12e211ac2b3046a 0xd4225cc50f043e) (w 0x2cc298424d849a 0x59c31d4351817e 0x150e23c86508a63 0x220a265c2270995)) (q (w 0x11bc31d46818176 0x1f060d184448edb 0x226a414c10504d9 0x2fc29748838536) (w 0x1cb6271872c910f 0x214622d885108b9 0x19f2414c1d71051 0x54a44dc00f1222))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c0fc420f841e 0x22fe0d484448fc7 0x1a9a465c29d1015 0x120c3e448dd8906) (w 0x1f2636a82790e8e 0x24de06184e50e09 0x118e17b84bb08c5 0x1afa49cc4bb08b5)) (q (w 0x202a4a6c273053a 0x12144a682b50306 0x155a4a6c74b0916 0x25364a6866d0212) (w 0xd1435f826f11b9 0x1b5427785e30ec6 0x18f44a687470e96 0x253636a87150f92))) (q (q (w 0x22024b7c2ff0755 0x1dc408c851102ba 0x13bc2f585e10aa6 0x122c06e81090cda) (w 0x76c142415d890e 0x11bc39c499389da 0x1a9c4cac26d039e 0x1dc428882af1326)) (q (w 0x24dc0ae84ef0bc2 0x121c24584e70d7e 0x1b5438a87c90c7a 0x136c3a3415d929a) (w 0x232a0aec94d02ba 0x2652273c183056a 0x121c2458511055e 0x220420a866d0212)))) (q (q (q (w 0x1c8c27785e10ee2 0x1b5438a815d11ba 0x11f426e872e82bb 0x122e3a382770d4e) (w 0x46231ec7f1071d 0x574245466d8186 0xa943fd415d8daa 0x124445846bf87be)) (q (w 0x21541e980ca8e2b 0x32e31785290b2a 0x10ea391c0fd04d9 0x16c418147c9832a) (w 0x4da181c5510f56 0x58c055828d028e 0x23a40b183a6851b 0x110c3de80470e36))) (q (q (w 0x177a2d8c4db07da 0x215602384e509c6 0xe9c440c4790e21 0x215427183c902c6) (w 0x58e1f684430b62 0x138c1d380fd0bb9 0x16c602384e31102 0x117444981b503f1)) (q (w 0xe94469810d05fe 0x143425284c7074e 0xc6c4748135028e 0x4cc0b1843f0886) (w 0x11c440413387da 0x58c22181ad0266 0x10fc1be84e30b62 0x11fc38c413587da))))) (q (q (q (q (w 0x138c2554147808e 0xa3409b850d03da 0x51c47483a70156 0xc6c09a837f0352) (w 0xfb4221843f062a 0xdf40d6413582c6 0x14340f684e30956 0xe9c055828d026e)) (q (w 0xfb421f8443062a 0xdfa055c8e902c6 0xc6c05581a90266 0xfb421f8443062a) (w 0x4ce26d871a8157 0x2ae09a80470156 0x2ac0998121074d 0xfb42218047026a))) (q (q (w 0x138c2ef87be8157 0x210a055c0ab09ca 0x60c30641338346 0x264438d41358322) (w 0xd3c00882fe826f 0x58e21288cc828f 0xe6a055c4210155 0x2b20d6c79d127a)) (q (w 0xb541d240ad8206 0xa360d1867483db 0xd3e36680470d95 0x4aa255c29b0255) (w 0x90c19044c7853a 0x1c0413b82808487 0xc860c888608503 0x6dc26a871508a9)))) (q (q (q (w 0x16c614e826904ca 0xcbe188832f0aa9 0x2400982790b39 0x1556313868f001e) (w 0x1a4c33ac4e31315 0xabc391859c8e2b 0x6d400780090026 0x117425785908e47)) (q (w 0x1a2438a8723036a 0x6d4007890e8e2b 0x16ca344c6890e2a 0x11bc3444715865a) (w 0xe3a2aac5550c4e 0x229c39846278706 0x1c8e23585b48d13 0xe5a3ffc7ff0bc5))) (q (q (w 0x130c496484387ee 0x4c39181f1036a 0xb220dac00f0012 0x12a0f8c2450322) (w 0x105c3b4404b8322 0x2cc1f4852f070a 0x162405f80c30176 0xb06160884a8b13)) (q (w 0x14ba3b4c1090b41 0xd7205ac0b50182 0x130c230845b0452 0x1c8c0da831905aa) (w 0x8a61dc8842836b 0x1eca1aec42111a5 0x13fc2b54723830e 0x2cc29344ff8e62)))))) (q (q (q (q (q (w 0x1ece0ca88608a4f 0x210e3e387631239 0x15de05981b90aed 0x24e242ac3e70f85) (w 0xa74400486185ee 0xdac42d87b29003 0x10341b1857290b7 0x116c1ac83a4881b)) (q (w 0xe601c81d886b3 0xe961ff83f10015 0x1e422b9c2f7108d 0x1c2423c2050402) (w 0xe8c0ac40718332 0x10841d343a382a2 0xdc428d843e9103 0x14ec3b185b09197))) (q (q (w 0x8a2466c5eb0bc6 0x136c4a2422981aa 0x2376238874091a7 0x1b0a2dfc5bf0879) (w 0x103c45148e989de 0x243e13b86b09147 0x1fb2093c0d1024d 0x904391491d856a)) (q (w 0x24de1bd894a8e47 0xe9c083810103d9 0x24f635e86c283db 0x5d24a5c10910e5) (w 0x11429441758262 0x13a417445298092 0xedc07c83a685d3 0xbd617a87c2929b)))) (q (q (q (w 0x262e20a82b50a29 0x130225cc4b90a25 0x66c3b4499180a6 0x10441b184368ed3) (w 0x265617d83a89327 0x237a3ecc0d50fb1 0xfc441248df882a 0xfc4928170904b)) (q (w 0x66c08380770de6 0x5c61f88940807f 0x104a492c1a90881 0x14a42ca441386c6) (w 0x1afe27b86be9283 0x14ec06387f10b55 0x16ae2de878d0b8a 0x9e013833705cd))) (q (q (w 0x106c398832d0acd 0x1e7428885070a12 0x14ec3b885fb0456 0x149a173c4f70ae2) (w 0x81c1114337817e 0xd40b742238516 0x1bda145c12f04da 0x6d42cd45278906)) (q (w 0x166e17d874c836b 0x19123a6c7ff09dd 0x11c34f47f18362 0xdcc04d47ff8d3a) (w 0x11c38d409b80fa 0xf0c2c949998e16 0x144410d84c50692 0x17ac2c382c30a26))))) (q (q (q (q (w 0x140437d85e10ee2 0x1f9c27b88b1065a 0x144e2f18763053a 0x142c10c83290f85) (w 0x5a427d82c9058a 0x62e05d818a82d3 0x23da27dc37d117d 0xc9c21c843b079e)) (q (w 0x22fe44088c48a17 0xe4210fc21f0f39 0x109c4a547af8f5e 0x20c60d28830918b) (w 0x1f62461c3fd1185 0xbdc1ac47d98772 0x16860cd85a086b3 0x1032197c335065d))) (q (q (w 0x233c0fa433585de 0x10360ca885a83eb 0x5a20e4c2cb0391 0x30c36241698fc2) (w 0x1c1c46647e18c8a 0x1244479470789de 0xb5c1c589151086 0x23221c5c29d0ec6)) (q (w 0x19ca0f0c59103c2 0x37407288ed00ca 0x73c3eb88c905ae 0x11c34985c905da) (w 0xfbc211897a90b7 0x23ce13787e091db 0xd7a14fc29f115d 0x2c0da435f86e2)))) (q (q (q (w 0x23de098812d115f 0x1226244882309b1 0x84c1cc89111261 0x158a411c4ed1206) (w 0x10740ea8931020a 0x1dc441181d1035a 0x222427785e10ec2 0x13b402382131206)) (q (w 0x12bc0f041058702 0x158e2e485ff05da 0xc3c07881af0fad 0x7dc20b85630daa) (w 0x13541c081ad0656 0x1d842f1867904ba 0x208e27785e10ee2 0x216e47f88f310b5))) (q (q (w 0x11c41186dd04ea 0x216a411c1d10056 0xbb4257827503c2 0x78602385c90bfe) (w 0x24140d684170acd 0x13643b087710366 0x13bc2f185e10656 0x1b1c36e86d509ee)) (q (w 0xe04023882303c2 0x7442268457020a 0x1b142b186b08367 0x11c0e884eb0366) (w 0x78624186ae8367 0x120c2b1c4eb0d29 0x11c38381e08b93 0x1bec18748238b92))))))) (q (q (q (q (q (q (w 0x12e426c841704c2 0x19e40d785d705a2 0x1dc40fb85c91046 0x17843b1832b0ec2) (w 0xe0427b84ef0bc6 0xac22b81050986 0x11c0d981e1089a 0xabc28985ee8057)) (q (w 0x1f2c22b882904de 0x176423c85dd0dd2 0x1dc43b081ad083a 0x17d41c084ef0bc2) (w 0xac3e581d1008e 0x1f2c13d85ee8057 0x14f4483849a8367 0x2e40d780cb0ba2))) (q (q (w 0x6cc05cc4f70192 0xcac3b181050986 0x1dc40fb84f70bc6 0x17d427785e10ec2) (w 0x1ba43978381008e 0x3c2064c4790c72 0xf444648489014e 0xe043eb838f0602)) (q (w 0x29e23c832b0f1a 0x175c18784170971 0x29c16680c881e3 0x11e439786e901e2) (w 0x1dc41c0876103ee 0x13bc2f1832b0bc2 0x115c02385f509ee 0x2622064c1050986)))) (q (q (q (w 0xbcc46485dd01ce 0x3263e584790192 0x8bc09789230999 0x5dc0b983610112) (w 0x211c157830b032e 0xe2c4c084910936 0x22c4289876b0e0e 0x1d8c22687c504f6)) (q (w 0x37424185e90b1e 0x18b433084071192 0x172c26180f10abe 0x13dc19586d50aca) (w 0x7dc1cd84170bc6 0x13bc2f087710ec2 0x198431681a10702 0xe6421989111136))) (q (q (w 0x32422b802b020a 0x7ec24d88b0832f 0x224c2e586491036 0x19740d085650ed6) (w 0x19dc35385c90d2e 0x105c19581970c52 0x41426184f703ee 0x178c3b180c9089a)) (q (w 0x232406e84830ee2 0x1d841c0839b080e 0x232401684ef0bc2 0x41c082f3123e) (w 0x627785e10ec2 0x407382f31191 0x1a9c48886d48003 0x1f5c16580a6832f))))) (q (q (q (q (w 0x1d840fb84f70bc6 0xe0427785e10ee2 0x1b1c16680f0814f 0x29c06185c91222) (w 0x120c22b8399032e 0x17843b8876103ee 0x178c27b832b0702 0xac08284c309de)) (q (w 0x18b2078c0010192 0x2e42e489110f8a 0x130c1cc8197014e 0x1d8c317844d08ae) (w 0x1dc43b081f70906 0x13dc19583810bc2 0x401584ef0bc6 0x608280c901e2))) (q (q (w 0xe640f089110db9 0x602380010056 0x11bc3c189831309 0x39c053402b8002) (w 0x1af401580c30606 0x11bc39c898504de 0x22ec27785e90f06 0x1f92000c001008e)) (q (w 0xf0c284402b87ae 0xdc443240a789f2 0x17f447340b986ee 0xd9c39240c9895a) (w 0x34081896e81e3 0x4161528776801b 0x65e02384e50e05 0x1c4a0d7c12d09f9)))) (q (q (q (w 0xad43ee4197832e 0xad43c486248367 0x136c396873e845f 0x9ee0cc87a884c3) (w 0x11da165c2770db9 0xb2c35742d18702 0xc0c26e87ba8607 0x4c41f783c88657)) (q (w 0xcac000875287df 0x103c3a580ee88ef 0x3be23b872b0ea6 0x17843b083011071) (w 0x1cac3a984ef0fae 0x1d4a077c0ef08ee 0x78423b872b0c8e 0x9d435741e18ea6))) (q (q (w 0x3bc322875308e2 0x3be36e81e10e82 0x258408f8305106d 0x19143f0819300a2) (w 0xe0439b84eb04f2 0x1b7420786af01de 0x1abc23e84770e56 0x76642581d883c3)) (q (w 0x3be0f082cb01dd 0x7861e883e106dd 0xe5a165c0510ae9 0x137435d42e185c2) (w 0xc06487869508fa 0x23a2182c19d10d1 0x20a4488436f8602 0x11742578511055e)))))) (q (q (q (q (q (w 0x1b0a1cbc1cf0732 0x197a23bc3010bde 0x1dc427b81b1072e 0x59c362836f0bc2) (w 0xdbe18086c30226 0x265a1cbc06b0be5 0xdbe18086c306de 0x197a23bc44d08ed)) (q (w 0x164415782b5111a 0x17fc25784e30d8a 0x1adc0e784770d76 0xdbe18086c306de) (w 0x1aec18085c90d85 0xdbc34a847b06de 0x204a1b7c3010d86 0xc0436181db0b92))) (q (q (w 0xdbe1b7862b0f8a 0x47c08e80e30599 0x151c18785950a52 0x3c620580f10826) (w 0x24f2166c0d112a1 0x1412180c36f0602 0xca61ed84370652 0x1ac2078c18501e1)) (q (w 0xfdc49241858602 0xa0c02d81268603 0x119202dc0f903da 0x7fc39d412786ae) (w 0x14e415b83270876 0x1e54312898b106a 0x17842f485870ee2 0xad40c487b10bd6)))) (q (q (q (w 0xade28c87de83ff 0xc9e211842910c9 0x24fa1b7c1b70429 0x1d6c28888070692) (w 0x17c42c387710586 0xcfc448440b8bf6 0x1d6c28883490f86 0x1f0c11c88908827)) (q (w 0x106c36b875c886f 0x1cd42ab8711086e 0x174c161802109de 0x180c2c386e10fa6) (w 0x22c420986070c02 0x1d7c13284d70816 0x1d6438f86e90e5e 0x2242010c6b507c2))) (q (q (w 0xb0c4588349098a 0x15fc2fd875b0a22 0x15c43e3853b0ee2 0xd2401082688693) (w 0x1ba439786b507c2 0xdec251833a8043 0x102e35986f48693 0x1c3207dc0fb1329)) (q (w 0xfba209c71d01de 0x11c38443ef8846 0xd6c0b7443789ca 0x1e4118417382e6) (w 0x80c134407983a6 0x1d7a0e9c2a30fd2 0x246419942318526 0x9e43194333846a))))) (q (q (q (q (w 0x994059801e88cb 0x11de27b880c803f 0x22c21d4c26b0751 0x13dc273447b89aa) (w 0x12463bd84388913 0x1c443348381125d 0x23f440f83908947 0x131649d81bc8973)) (q (w 0x9dc36884750db1 0xde422444d989ba 0x137423a881889cf 0x11ec13244fd89b2) (w 0x1eac29d85f908f7 0x1102282c29d0b52 0x14f62138109117e 0x20aa2afc8570ffd))) (q (q (w 0x136626c84dd09fa 0x263227ec8950309 0x1ed4190456589ba 0x9dc35045758186) (w 0x6122b2c6cf0aca 0x1dac3c2458f84e6 0xf2c3fc85ac8b23 0x118417682c1073e)) (q (w 0xa040ce88570702 0x1400380dd021e 0x9e414e826b09ee 0x146c26f8273030a) (w 0x2a087c4dd09b2 0x1822160c86b11b6 0x161c2a982c9023a 0x15d415a860c873f)))) (q (q (q (w 0x14942d780c30efa 0x5140a18029036e 0xddc172800b0792 0x17ec3f383cb087e) (w 0x6a4027805f073e 0xd6417e82c102f6 0x43c1d9810908c2 0x37426f84dd053a)) (q (w 0x146c139818503b6 0xa6135827909b2 0x137c26e85910501 0xa4139818509ee) (w 0xcaa014c4dd0b4e 0xa6014804f89b6 0x1df202fc0051095 0x1974087c2b50306))) (q (q (w 0x118425d805f0212 0x1a74061829d08ba 0x9e413b826b0c52 0x9cc0c280dd09be) (w 0x136401484db0656 0xf2c46c864a80bf 0x109c14e85370ed6 0x44408688fd0766)) (q (w 0x1b2c270827f030a 0xcac27b805f0d2e 0x146c26f802909b6 0x1e002800709b2) (w 0xa7428284510f5d 0x1b440c288fd0972 0x1384014c81f0702 0xcac26f86cb09ba)))))))) (q (q (q (q (q (q (q (w 0x17e26f86cd069e 0x40414e810f0cc1 0x61447e832b0b3a 0x17c27084db11ae) (w 0x1b2c00380dd0c5a 0x4a202fc56509be 0x3cc0ec82fd06e2 0x48401c803b05aa)) (q (w 0x146c33e805f04fe 0xe62b2800709b2 0x40c2bd847d0895 0x117401d84bb0d82) (w 0x136400384dd08c2 0x157a003c26b04ee 0x11f432e405f82ce 0x1594003803881e7))) (q (q (w 0x13141fa8264800f 0x15fc2a586010a76 0x1a8c168848f0b52 0x30c34f86a70d32) (w 0x7ec0104039853a 0xa7406182af124e 0x128c35a83d109ee 0x2e419387a88043)) (q (w 0x112205cc19d06ee 0x67401080b909e6 0xf2c27b85910946 0xa040c280390d6a) (w 0x9e413b805f0656 0x146c26f8273000e 0x11f42b284dd09b2 0xa0402f832b0072)))) (q (q (q (w 0x61426f827909ba 0x2682010c27704e6 0x3cc33440398306 0x17e14e80c30072) (w 0xad42be896d1001 0x19940dc818311ce 0xa7402f869d0e02 0xcac1d38557080e)) (q (w 0x137401083b309b6 0x9cc0c284df000e 0x16ba010c2770aca 0x9e4314805f89ba) (w 0x9dc343802104ee 0xa4195402189ba 0xa636586cd069e 0xe9c14e84070071))) (q (q (w 0x136c2ab83030cc2 0x11f447e80290766 0x137c3658113030a 0x13742b280070da2) (w 0x11f434b40078042 0x1b44003827d0053 0xa2003c02109ba 0x1b44003862d04fe)) (q (w 0x169a003c4dd0042 0x25dc34b402189ba 0x1d644d140298042 0x1a5c014827d030a) (w 0x1b72014c0070042 0x9dc014c02909b6 0xa7442186008173 0x18e431a81b91216))))) (q (q (q (q (w 0xf5c3ac82790c52 0x10c443826881e7 0x161c2a9853b0666 0xa740dc86070aee) (w 0x1bf434e890b0326 0x119438087050dbe 0x61426e841301e6 0x137c05c802904e6)) (q (w 0x1c46084af09b6 0x1c01e83a88087 0x1dfc38b403d8052 0x1dcc28a40f388ca) (w 0xabc07983d70fce 0xa741d3826d080e 0x1d64452862281e7 0x4063f9829d07ae))) (q (q (w 0x42408084c70cc9 0x9e4279803d01e6 0x137c0148273030a 0x10c00388c1095e) (w 0x2e426e84db10ba 0x1c5c2fe875a800f 0x2c1d282e08053 0x10e0cf8990807b)) (q (w 0x1aba05cc44d1041 0x4445740f39236 0x6a42734101802a 0x21ac0b181008207) (w 0x238a080c1a90206 0x19c1bf410d85b2 0x1600288f702a2 0x7ba087c4b30929)))) (q (q (q (w 0xa4c40141118b0e 0xa8c13185068243 0x19a421387108253 0x51616b85b08287) (w 0x40a0b1c51b0a45 0x1c4b2410387f6 0x7662578764833f 0x5a20f7c41503fd)) (q (w 0x1c3564169814e 0x109446541ff8d4a 0x9ae1bb82b684c7 0x137c34e875912d5) (w 0x2502139c81d0d5e 0x86417a427d8faa 0x1c5c16484d704b6 0x161413287ef079e))) (q (q (w 0x15443e385350ec2 0x64c14e854b0a92 0xa061c5890084cb 0x14d2069c0d30309) (w 0x9962a5826507b6 0xa4e27c83cf0ff5 0x52e0a5822302dd 0xade0c680bb0fdd)) (q (w 0xb2445881fd122d 0x36a0fec299108e 0x35c0c240db84be 0xb06275818481af) (w 0x612137c26f0309 0x97c142427184e2 0xa0e12f8282850b 0x1fda0c2c2a90309)))))) (q (q (q (q (q (w 0x97c48442a984be 0xb6612f86b885a3 0x59a170c25f0a61 0x97c1d1416784be) (w 0xbd612f87e085cb 0x20ba02dc25f00b5 0x6c00c839109ae 0x1c2c00387028037)) (q (w 0x62e026818a84bf 0xb1a133c0af04cd 0xe1a039c08d00e6 0x1d8c23d408d8162) (w 0xe432140b18f8e 0x67446d42fd8ce2 0xcce28984ee864f 0x16a077c04701dd))) (q (q (w 0x16e1da8007084e 0x18f21acc87b01dd 0x11221bfc7c70f1a 0xc4a1c3c8671286) (w 0x126a066c0d1019a 0xa7428488b1065a 0x1c23987128717 0xe8e44287c2873f)) (q (w 0xf5c2d2829d0501 0xe960f784ee8503 0x1f2a0cfc19f0d59 0x107c2d943a989d2) (w 0xdac3e443c98832 0x80414a83a287eb 0x244c3c883db079e 0xa743f388b10326)))) (q (q (q (w 0x1dc42f5858709ee 0x13bc2f487950bc2 0x229c10f85388747 0x172c2e788910a5a) (w 0x87e281849b1326 0x1ab2138c2710d2d 0x20421d4c3a909be 0x13dc29d82e70bf6)) (q (w 0x12b415a889685cf 0x112e4b386ac8833 0x1ab2228c4e30d5d 0xdf43e0446589ba) (w 0x13743c186ac88f7 0x87a24dc457092b 0x1d341948287040a 0x13dc3ad802b07ae))) (q (q (w 0x81606189788057 0xa740618145062d 0x35c0ac41458ec6 0xad43ad40d780ce) (w 0x13bc2f08771043f 0x434f84270cba 0x158a143c3a90d3a 0x17ac2f1853b028a)) (q (w 0x1a7400386ad09de 0x18a427186af0752 0x212194c49b0d4a 0x6840f681770a7a) (w 0x197444980fd0b36 0xa1c15782b50d2e 0x17843b886770eb6 0x1a7c1da886109de))))) (q (q (q (q (w 0x1ab41d4869d0002 0xca424d86a5000e 0xac228408588a2 0x1dc43ca80850d42) (w 0x178c2f085e90ec6 0x113434c86a709de 0xea434e80070d5a 0x84c24d86a50986)) (q (w 0xae24d86a5000e 0xb04042c2810f59 0xea434e80070d5a 0xca627182878d5e) (w 0x51224dc3b5116d 0x128e2f585e30a76 0x126c31484ad89de 0xca4350802b080e))) (q (q (w 0x1c35684e30d5e 0x1a5c1d4869d0582 0x217c1ae82fe8653 0x12521aec3b305ff) (w 0x445e43298652 0x1a74194869f0056 0x112e22584958752 0x5120cfc495033d)) (q (w 0x183c102854b0f8e 0x1aac28d84fb0b1e 0x1a5c2258629033e 0x1a8434e80ef080e) (w 0x1ffc24a86ad04e6 0xac194869f0752 0x6840b18442828b 0x1e7c3b78629077a)))) (q (q (q (w 0x3cc1f285090bee 0x13dc32e81450c92 0x1c13986a1083a 0x1ffc07784950d5a) (w 0xac20383290d3e 0xd72015c3a90d3a 0x2112079c0070636 0x1ab401583cb1236)) (q (w 0x2184109414589ba 0x137435680010d3e 0xfb403f83a90d3a 0xac0a286af07f2) (w 0x1fe26e86ad0f06 0xf2c422829d04e1 0xff435784650056 0xb020a2c07f0056))) (q (q (w 0xff435786290552 0xac1d4869d0796 0x1a82015c07f028a 0x1e0c0158501050e) (w 0x1a8428082730d5a 0x5a2015c4510056 0x210a03fc341053a 0xa7448a890108a6)) (q (w 0x7fa0a2c76307ae 0xac35187cb08ce 0x58e1fc87cc8057 0x218a0b4c42912f9) (w 0x97a0cfc5c7000e 0x10842e341a188e6 0x11f4470802a83ff 0x16402a86f68427))))))) (q (q (q (q (q (q (w 0x25d401542718056 0x115c19982c084e7 0x11e431c876d0c5e 0x9bc0154287855e) (w 0xaa645486ca84df 0x1c3a983d704bd 0x2124365431b88ae 0x1b2c00086cc8653)) (q (w 0xa7407443338d9e 0x9dc36640e98702 0x1f421aec39f0056 0x1a0c0fc439f80f6) (w 0xef623c857a8753 0x1b4a1f6c00712b5 0x10ac00b43f988d6 0x8ec2b64017885a))) (q (q (w 0x25416282c90562 0x138c3884095846a 0x15e211dc479046b 0x14ec16282b70432) (w 0x1e442f5802d0b0e 0xa6c277886f10fe 0x11fc39f42198176 0x60c31b441d88d6)) (q (w 0x190a215c7f30cce 0x190a225c6710306 0xd7a228c659031a 0x14640b1435f8976) (w 0x114e272834e82c7 0x3b411282f90bb5 0x1ec03680530272 0x54c0ac859d03e6)))) (q (q (q (w 0xa0c0c280d301ae 0x69433e8071129a 0x1a0a069c0f90dce 0x54415380cd00a6) (w 0x1b40d2816d02aa 0x143426d852081af 0x1dc04b867d0296 0x694260833106f6)) (q (w 0xa0a09cc05300da 0x55c3d08185076e 0x5bc09782490272 0x6940298077012e) (w 0x35c036842701f2 0x19f4373842d01da 0x6141cf828281af 0xb344188057076e))) (q (q (w 0x167209cc0f9034a 0x54c0a88139025a 0x69433e80d7019a 0x1b9c21680ed00da) (w 0x4bc0a483a8819b 0x34c3dc81770de6 0x19f406a834f019a 0x1dc02980f5034a)) (q (w 0xce4036814681af 0x34c33d803f073e 0x14c0d286e7019a 0x114c33e80d702a6) (w 0x19c1cf8152807f 0x34c2ce805d01a2 0xfc22980cd00e2 0x3b201fc1a50cfa))))) (q (q (q (q (w 0x1bda029c40307e6 0x137c17540cd88e2 0x12b42cb40d189ba 0x137437b84e90582) (w 0xb4c2aa84e30b32 0x35e23c86f681a7 0x346069857b01a2 0x16d2069c2270991)) (q (w 0x3b6347800708ce 0x3d601582770b39 0x15ec07686750b31 0xef2076c59909c6) (w 0x67a09cc59909c6 0xc4c18f813908ce 0x138c2bd80ed0632 0x109c00b40ed8b32))) (q (q (w 0x4e615f80ee802f 0x2f20a3c0070d19 0x36401e40bd800e 0x5260d18168807b) (w 0x18fa0a5c80901dd 0x121c2c94157890a 0x5b6242889082d3 0x2c2087c4b5021d)) (q (w 0xae414540b1853a 0x6161eb81e082df 0x6a0d2c4f71225 0x9fc015401b8182) (w 0x786127802a8183 0xaa0f9c2510055 0x9dc01541c18382 0x92612a802a844b)))) (q (q (q (w 0xaa125c24b0055 0x17401541df83be 0x16602c802a80bb 0xaa02ac0550055) (w 0x71c015424f84ea 0x72e0e5802a838f 0xaa0e8c1d10055 0x70c01541cf839e)) (q (w 0x7160e2802a8387 0xaa0f1c1e30055 0x79401541cd839a 0x7960ed82848057) (w 0x9920edc1db0505 0x73c2ce4251853a 0xb5423785b508c2 0x3d437b42558906))) (q (q (w 0x9540cf847304aa 0x67e18c831f0626 0x15ea12ac1cf08c1 0x67a132c4790582) (w 0x3320cfc1130aaa 0x336234857b09ba 0x3342da80070a4d 0x34406188cc819b)) (q (w 0x13bc076819f0b72 0x3461de84dd0dee 0x33637b80cd01e9 0x137c2cb40d181a2) (w 0x15ea06bc0d701a2 0x3442cb80d709d2 0x13bc2f283a281a3 0x64414f898e81af)))))) (q (q (q (q (q (w 0x334068826481db 0x67e0d4887681eb 0xaa132c0670492 0x9de1248275839e) (w 0xde40da80d90009 0x25c04d80a100ee 0x118445d400587ee 0x7340eb88dc812f)) (q (w 0x7cc0e1802a8137 0x19cc12787f081b3 0xcc38e80d900ca 0x25c24182fb0076) (w 0x222404d85f51176 0x99c05640338d26 0x71428880f509aa 0xac29d8771036e))) (q (q (w 0x13bc11985eb0bc2 0xa3c32281830f62 0x9b4339824f055e 0x117425782c100ca) (w 0x1a4c1c980d903f2 0x8cc09a887c8077 0x19cc0e2802b04ee 0x3f4084810b0c8a)) (q (w 0x604472402b8076 0x191433980590c3e 0x37407e81090216 0x101c439403b8082) (w 0xbd43b8870d0a2a 0x13bc437872b0bc2 0x1be43228183074a 0x85204dc2b50e96)))) (q (q (q (w 0xb5c01383170522 0x128427484550e1a 0x13bc03285e303e6 0x93c322809b0ce6) (w 0xac020803b03c6 0x117425783551096 0x22ec04b84830582 0x9e34988890bea)) (q (w 0x1a40f080590141 0x17ac00c83528057 0xa6c277821910de 0xcc01340198176) (w 0x62019c1cf004f 0x1be43a5803b831a 0x2d4313852e80d3 0x10ec2088346812f))) (q (q (w 0x92c0fc409b887a 0xa7417e40ad83e6 0x10940ff40b58ea6 0x42e1d9826281b3) (w 0x4d637e84270cc9 0xc605080310139 0x6061cc8167032d 0x3020cbc2b50a25)) (q (w 0x716003872108e6 0x55a0e6c2970c81 0x15445641ff865a 0x168406681e100d6) (w 0x9a210cc19b019e 0x72c1c9424b888e 0x4400a80f48397 0x10942f6400b8016))))) (q (q (q (q (w 0x1ac0f082148023 0x14bc4b440158386 0x8564c3830e8387 0x26603380590131) (w 0x18443308053007d 0x15842e640538c96 0x1a432d41bf837e 0x6fc1c540698c8a)) (q (w 0x98e03e800a837f 0x5160a282810da1 0x3d200ac4a90029 0x260098009001e) (w 0x282007c3770015 0x4e0cd806b03c2 0x74402a81070bb5 0xf840ab410785f6))) (q (q (w 0xb920e8c5090a0e 0xa744ae41e1815e 0x13432a42678502 0x15402c81b484ef) (w 0x54409680d0836b 0xffc036805500b2 0x192a068c24911e2 0x192c0c686c70032)) (q (w 0x23c4131809e84ff 0xdd4005409f8336 0x27e12488f1013e 0xfe36e803f0c21) (w 0x17403e82bd0299 0x1b743088053007e 0x1b74029842d0276 0x188a01fc0f90276)))) (q (q (q (w 0x93c33040538212 0x177427182a8829b 0x93c01f4263849e 0xe640ae83a5121a) (w 0x1d8c2df807f0332 0x17a43ca84390bc6 0x98c27785eb0b0e 0xe640ae83a5029a)) (q (w 0x138c013407f8c5e 0x1db44ab81cf010a 0xfa03fc07f0c5a 0x5342f1824f028a) (w 0x5ec0c4819509de 0x138c322403f80fe 0xfc4ab808500ff 0xe0c1838390807f))) (q (q (w 0x14ec3c6801b0006 0x17ac2f181ef005a 0x13bc33c887f10de 0x30c1cc815d0326) (w 0x93c310401b807e 0x14ec3c687450c96 0xfe27785eb0bc6 0x19e400c84e30a85)) (q (w 0x44c0c9875900d2 0x6c1cc815d007e 0xe8c271870c8033 0x178c3b186df0e0a) (w 0x1b2c127863309de 0x254a00cc0190bbe 0xdd403e8397085a 0x6e004819b0212)))))))))) (q (q (q (q (q (w 0xd9c21a8095061d 0x93c321403f8812 0x96c0904069844a 0x15343ca80f0810b) (w 0x14a04ac5810b0a 0x14ec3f7405381fa 0x66c04f40f18b0e 0x27a090c04101fb)) (q (w 0x1874338805d0dce 0x1760bd81950312 0x25e408f81210c39 0x1cd416b849c8243) (w 0x30c24786e104d2 0xd8c04d41458f8e 0x17143f787c30ada 0x15442a987c70b0a))) (q (q (w 0x19c437381210a96 0x1bd43a382b1056a 0x5142bf409b8186 0x91c0884189858a) (w 0x1d5c21d804d0b8a 0x7a445383630ade 0x62414c89190f86 0x1d1c261809b010a)) (q (w 0x23ba026c0c30dea 0x26e2088363096e 0x1760c9805d0c85 0xf541e6804d00d1) (w 0x1b6a026c6db00ba 0xdbc2d1406980d2 0x7cc252854b00de 0x1b9c03281210b8e)))) (q (q (q (w 0x30c0e784630212 0xc2440a406f8012 0x86c4c588ef0c0e 0x19c420a8095107e) (w 0x1d1c03480c300de 0x1b6c159805d0dea 0x119c39f82db054e 0x24026821711a6)) (q (w 0x176271855a809b 0x1363df84db009a 0x1b62034c2251345 0x93c36d406f844a) (w 0x161c2a98680812b 0x14a410a831c8223 0x4862ca825d04b6 0x13432c83d90f7d))) (q (q (w 0x13411283288313 0x1360c484df0312 0x35407c819903e9 0x6261cc8643075e) (w 0x71c0ef8227099d 0x10b401482af04da 0x4240c484070dde 0x5b20cac4c70ce2)) (q (w 0x26c40581fb08ce 0x13dc14e82af124e 0x1f8a04dc0090326 0x2b413681c7097e) (w 0x5e409781310012 0x6541d581270136 0x1cfc0c486db0212 0x131c33884c30dea))))) (w 0x137 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123703179010133),(1,25994340227052891329839108),(2,326708461102071424518298853211619086925960),(3,2040039),(4,163),(5,14631420108),(6,8486502191234995904659),(7,1085491219885859022),(8,77380144799410672119767247),(9,62870525909568882736169000),(10,76473007546182902513541160),(11,1004420928095117408),(12,7933054781343073214504),(13,72845713664078841734471825),(14,10773348923201055662093),(15,51177306242105847302383458256748224518),(16,16711598121),(17,7674638256168252850309),(18,68916446482411162749247630),(19,1135007722552393849),(20,4612122919272450531353),(21,7674624745369370665000),(24,7674638256168252833927),(25,9298199445277173030952),(26,113260906021007),(27,117661570228367),(28,3468258130974176649236),(29,4464589483685653487641),(30,8043753310768690602117),(31,6490633545776819408144616527405097),(33,7674561691126296838279),(35,16979255381),(37,1261030437329993745),(38,76472490731062278247325736),(39,2039932),(41,968374535332282392),(42,79723788034088),(44,79723788017704),(45,38386022452819496450914544075192606773),(46,139104865878136),(47,136899398541336),(48,227056735150159),(50,6752283041383941660822),(52,16710795304),(55,136905304703016),(56,8191345248066774179987),(57,435606627913749041256376095974953524011016),(58,9961593115210722435078),(60,71938096854073946101915783),(63,125904282943512),(64,68009715161149554038136982),(66,279255616047022100),(70,3468379716619109343251),(74,136349710483496),(75,1002834193910409017964586123268),(76,62870046285209169761968168),(77,191584598571167628217855816166283692050067172316586024),(79,596752991296396552040602468392),(81,3136185199805092503558),(83,1711436584253612092),(84,12544200348019135275027),(85,9445872500154771898583),(88,1878069771338424340),(90,623996739030503505970575351828),(92,16106954793),(94,16711360614),(96,16711360552),(100,562997786203906073),(101,20771337599837721755763337266649415684),(102,80273342496888),(103,959367336615452819),(104,40047314033869947483589748285824737320),(105,77380144848955765042036910),(107,37783396452457890665898009),(108,9150598493086072537208),(109,7822104116319625445429),(116,37782842964560689389543455),(117,508939744919584785),(118,122113314260292952322678801),(119,8322211925),(120,1950087778729721876),(121,136904298946775),(122,9798992004),(125,1040450275608043655),(126,72845824128356207287140392),(128,633897843965317322347839201425),(129,9445746394416463192209),(130,11363757328498918924313),(131,8523364123394603802664),(133,9187564039927376830671),(134,2150170652891814121086016708526124),(135,37783101327077308130410554),(136,15975704617827302613017),(139,15532302638996890222600),(144,1260136398395951854121500414948531639704297492),(148,114859316620756203868667949),(149,53330340913183),(153,42540326459839134726127979782456148113),(154,8302039252440206442526),(155,139104865665144),(156,53332153114694),(161,8412728730129971986462),(162,8458391277344917656434328134393881),(163,1121515068900688019),(164,9445746396615620681873),(165,549486988999696413),(166,86871686578206),(167,6383316631413488566420),(169,626464157218677831915835392145),(171,33853944789819433645621292),(174,876630),(175,86441664369572614550798343),(177,1139543211977056444),(178,954848886466486293),(179,1139537709519003701),(180,277332120254960645426268094510),(182,277331515718263861816842534956),(183,510087820219872651512143593616),(184,66196547657539709675143308),(185,7637807818416556556438),(186,67103463518288104782012558),(192,1139494275454263349),(194,2535578531065224425210870703341584),(197,1261037034668236817),(203,13909408037609945866271),(207,72846082459334432886194312),(208,116556286296105),(210,1720550987905073199),(214,945889561694751009135110316114),(215,557140118928181498678174949518),(216,66526292205593),(217,3468258130975317549076),(218,1080944184649654312),(221,1387164214124453908),(222,6247244631740855176926266120110086),(223,63140865403075183619903355176106631172),(224,95118829854760),(225,53171412006145085447069421624235180036),(226,136904231297120),(228,51177306289150288878322039418528088070),(229,132506654728232),(230,1387177408666705940),(231,127005875298344),(232,63140865403075183620047479161483542572),(233,14020912673427523215380),(234,131951999524894),(236,1085481871217647725),(237,136351656091689),(240,623988277066311086771290939413),(241,11074084904),(242,136349642825769),(243,14906410425567597207584),(246,8191327264454925869188),(248,1441214007192264721),(249,132503030833192),(251,14094852772111974023247),(252,102266259734690),(254,940931155286215545139826630688),(255,33853944789828779494457388),(258,1261054628464893969),(261,15238051037014467027031),(262,423386195876323335),(263,42041723999407240355317562715971682449),(265,127008022519909),(268,302206136233263227042171148994126489255976),(270,74958714018894318900813844),(271,210015110283295),(272,68009604521225754697244822),(273,105016045478050),(274,16711606312),(276,1013427027301343385),(277,210014103625815),(279,549490835612499999),(280,1387155418434150425),(282,139102583029846),(283,153933305790481),(285,139102583201878),(289,4612194981814290841641),(292,132503030603816),(293,18135842811234582790307848),(294,40047537162667575893057693577821429896),(295,12282175528),(296,46691668915620048241965111133295812628),(298,127006882062376),(299,77379554490085665703985309),(300,1711436586065633325),(303,116556286443604),(304,16980426854),(306,72846082373759442292351016),(307,69215615295851844900134960),(309,9335137992517187469517),(311,12281348136),(312,9150242665829321605160),(313,136899398533144),(314,8523220017553651859496),(315,2271793298505211346592743012057097),(317,67103463518287554891948182),(318,56826647010265992777517147403539652617),(319,6715317470899714039833),(320,15385615950514420883509),(323,860271100101074968),(326,77380144799408473028944017),(329,4612122919274396745760),(330,175930249535520),(336,562996688168656916),(339,1139514621251829917),(342,1711436584387780661),(347,11807303344999421419545),(352,1876020),(357,29319919527894322736472084),(359,188022998622275),(360,138551150108725),(364,8264825944947502260245),(367,1116971880478351369),(368,9334737104521325355032),(370,623988277066311086771828523061),(371,6267574086694400671307309401997365),(372,117111680180356),(382,614066017663774076246428131348),(383,8486515704233572622542),(384,68010268680586249578455185),(385,138555176222760),(386,77379554463061318959358109),(391,15053020595190753755202),(395,15384967400829514850329),(397,9298199461219823001693),(400,1441184868859060241),(401,186922681524277),(403,77380144799411770892738717),(405,16913473660),(407,8892366584155462828206),(409,963886880704634976),(410,436896997912608790),(411,14499438108649850052614),(415,1720442135448633391),(418,208915598762037),(420,76473450412173454421926028),(422,128452427041132916653998094),(424,15089733919008555704326),(428,47834460495901),(430,16711860310),(431,72846304040975437431095438),(447,15384998935372755279892),(451,42540427928838137373727211241558245496),(459,72845455256526777952116878),(462,188022595969046),(465,940872213253341466814000308249),(466,544993835538202655),(471,977398225181523992),(472,999917329071923353),(477,9150292209824074612856),(483,18135842811238431282331656),(484,2150173131190039546540496714457116),(494,1585320400316006429),(501,25691961333321128002977817),(502,1121519460101652521),(503,123709756268701),(506,193520556818449),(508,15436529777),(514,5111763974927156791759565879345288),(517,2031683),(518,436899745416683537),(521,138552828133500),(524,562997786203914271),(526,16644882545),(533,123155906756641),(535,554661822473859659052858130574),(539,139104327958615),(549,1116979579208007713),(552,1116978479696379937),(553,16980295862),(556,1441220603456757785),(559,131951596871704),(561,1085494518219399334),(571,563009330606374944),(573,77380144799411771899371665),(580,563009330606235673),(581,12281905259),(582,1720442134777831503),(583,15385039467769401614361),(584,4058720597063177322528),(587,1013431426018943123),(589,1013431976378949785),(593,13909876424616851185689),(597,53329870970909),(600,131956428709984),(606,9150598491985956544632),(610,419274401176634167214013678438018506235924),(611,68725986730015),(613,77380144848955764907573422),(615,1153054011731583152),(617,232759023736076107084845989908),(632,8302003224201131188381),(638,15301247017),(639,122115601602514899060604972),(645,58488567378209363114481932416573603872),(649,13909408037609945940021),(660,1787965337627672585),(661,115456917283210310982418476),(663,1823994134176776196),(665,4612122915425703395350),(666,15385147558008749203476),(667,4612100396326377136148),(669,3547445),(672,3481873),(674,57429843203460139597349006),(675,10330559504839942021139),(678,3449113),(680,3514649),(681,3547417),(684,3514653),(685,136355549839480),(686,3383583),(688,3252517),(691,14942340130748496445506),(692,1783483730447679532),(693,1819512527466643500),(694,1842030525603495980),(697,1040455223477985487),(698,25691887514813037763829777),(700,51177427936563469212387987540404125700),(707,3547457),(708,67299104108408413215215053980158861333),(710,3449161),(714,14610298737421724516418),(719,11363649242107258052628),(720,549700692145365843257385468049),(722,563000536660877332),(725,13023838211936069525533),(729,2150173130585465956269840052797468),(736,1531279404817883156),(737,138548934582325),(739,1117012568181407864),(745,3449175),(746,56826646987983072070380302455355416580),(748,125354929758238),(749,59847953106111429574983815),(750,15302312057),(751,125358553636948),(755,2629913),(762,138553766936697),(766,3137857),(773,725163654659670032),(791,548888),(792,1585329197751697433),(822,10330559516384881221654),(831,8301958157414907936913),(834,15053034108739421585474),(836,32040113316021723254480940),(837,12544240884268098887705),(840,563012082002665504),(845,1265562078530797588),(852,15089828501747556081668),(858,563000536660877337),(863,4612122919271846379549),(868,27808430103891370167140360),(880,15384967400829514850324),(883,1139531116677685405),(885,968361341596369043),(887,9150589481488032718968),(891,1116972980930379896),(906,2211045119104011747347490360803356),(907,11806479210458009477145),(913,562997784928837649),(920,222108462866476),(932,725163659088871452),(938,1540287703718486098),(940,563003285439946777),(941,210015110283326),(944,3383639),(945,3416445),(947,136354743648359),(948,549710363957796167558068674705),(952,3383679),(954,563000536795152415),(956,1387154318519672857),(960,227799103071384259407772860436),(962,125354794885148),(963,1724931989905735712),(965,37783433282875301464145940),(966,3416405),(967,436896998315434013),(969,4612122917624860950560),(970,3514721),(971,2892097),(972,1445708813008764960),(973,2629941),(974,210015110414430),(975,3449173),(977,29319845709414273399390228),(978,1261023840260243476),(979,210015110414398),(985,1441205211099373585),(987,18740564052032768300023828),(990,139104864895060),(991,16979525716),(993,262470492037476332793191841836),(995,3416373),(999,2793781),(1004,8301994186211859808392),(1005,1711436585461653564),(1011,208915598639164),(1012,208915598770236),(1013,3468267142023198539796),(1014,563000535117430816),(1015,11807303344999421444116),(1018,549486988798189593),(1021,37783433305411993916112928),(1022,37783433305410893599178784),(1025,2287666510258040471572),(1026,9150553421901131186296),(1029,4612235516959716245536),(1031,1711436586065731629),(1035,986407080079646870),(1037,4503148070659668846165739286274198),(1042,999919528094982301),(1043,1261083214357930004),(1044,1040435979809448071),(1046,1261030437799796756),(1049,29319845686869884097691656),(1053,9150598490336890331256),(1054,72845455265533977341075592),(1055,175925081923609),(1056,5192910944804508034723052925460600),(1058,68727597662268),(1061,117661570228358),(1062,10330415389651463372805),(1063,136903425425449),(1064,130857387606222),(1065,62870636653085369849487502),(1066,20771337599841348607198328976205774877),(1068,15790975927630359339028),(1072,132506655056079),(1078,14020088513050473963580),(1080,27808430103891370167156756),(1081,1013431976379195542),(1082,126459138850857),(1084,16108011561),(1088,1013430327178879126),(1089,1441185969176043549),(1093,15089733919010300411908),(1094,968378385771577503),(1095,72845418376549429549342860),(1097,132506654793903),(1100,549490835746947104),(1102,1445673074249859080),(1103,9335169515514481582200),(1104,210019539468371),(1105,4612122918174616682528),(1109,72845455265533977341075596),(1112,1711436586065690677),(1113,76473450434700800018342033),(1114,123709487833241),(1115,999917878961954969),(1116,16107995257),(1117,138553901154425),(1121,9335137992517186986129),(1122,1013428127954034847),(1123,136354877866025),(1127,118761685901462),(1128,9445818463005617553553),(1129,16979525732),(1130,1040453574142976135),(1135,1585320401322631193),(1139,175925887229977),(1141,68725181423645),(1142,9445746396065931976861),(1143,4058720597062372016160),(1144,72845344589573134576918664),(1146,1441205211233746973),(1148,208915598639157),(1149,76473450434700800018735264),(1153,16108011641),(1154,188022327492687),(1162,1711436585126035509),(1166,563000534982983711),(1168,8412399899736201928725),(1171,860288145685758111),(1172,9150648017835143397476),(1173,9150409306713055330424),(1174,131956898906278),(1176,16107618425),(1177,9150598493085333971064),(1178,136354877866085),(1179,9445872508949925068945),(1180,132506654990534),(1186,139104864895076),(1187,136355548954665),(1188,136354877866097),(1191,999920078253678749),(1194,139104864895017),(1195,125354527105048),(1196,1080990369707753513),(1199,12215107647),(1201,77380439947315850935247001),(1208,74959046177398833338679416),(1209,126454038077464),(1212,153933305774097),(1215,1080949679388434460),(1218,15436529785),(1222,125359358738473),(1225,193520556802127),(1228,1139547059529613432),(1230,100616455241791),(1231,136354743648369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2639297,get4 s2639297 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2639297 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x205c01e86eb01e9 0x35407c80fb119e 0x2b61cc8643075e 0x12bc1b0899d11dd) (w 0x1bbc25384cf09a2 0xc2a07dc109080e 0x202c2c0858d089e 0xdac44682af0e2e)) (q (w 0x9d402080590c3a 0x235417680cd0382 0x7cc39a80fb0756 0x33c084806509d2) (w 0x2b40c986db039e 0x19c427b829d0136 0x147c02cc009098e 0x19641e783db0866))) (q (q (w 0x1d4c1eb870b07be 0x13a42ad409b809a 0x3ee0e7888c819b 0x124c093c4e90e69) (w 0x26c066870a82f3 0x26e026875307ae 0xf5c066c2250d95 0x26c181809b09be)) (q (w 0x11f4093404d809a 0x682093c70b0137 0xf5c093818989be 0x11f44694195809a) (w 0x1340ca87530343 0x71e3df87528383 0x1c0ca84db0e81 0x11b438441958382)))) (q (q (q (w 0x13423981948383 0x65626f81c0809b 0x18e20efc2250d9d 0x3a0a1c1430072) (w 0x42c28d896301e6 0x1a60c48068801f 0x50a0c4c29d0365 0x520a1c407053a)) (q (w 0x36c17240158556 0xcec19782e304a6 0x127c1bd806d1156 0x36e00d819b0016) (w 0x8140d9c5e70641 0x51c40b80da83d3 0x239a06dc0070212 0x51e333842b113a))) (q (q (w 0x1b3c0f4861501b6 0xf2c23e80510e3e 0x18dc16c829d0712 0x6cc02540db8656) (w 0x127c45580d28097 0x34e0cd837b00da 0x7ac12984a10995 0x6c06980170ed2)) (q (w 0x51c00384f50012 0xa7402586cf0c2a 0x1c7c02882d90656 0x5e31b80db08fa) (w 0x1fbc06dc2dd037d 0x5c0ef41478b0a 0xfb40ef40178e4e 0x13403484db002e))))) (q (q (q (q (w 0x50a00bc04d038a 0x15d430641439242 0x50c0dc822f0c46 0x5ec203829d09ee) (w 0x40c21f83050892 0x146c079800b06ee 0xf2c1cc84dd0216 0xde400541438766)) (q (w 0x13744ac41b386e6 0xcac0a180b9000e 0x1a600b806909b6 0xa7436c895f0485) (w 0x9e400388b50da6 0xcac03483cb001e 0x2262007c01709b6 0x5ec14e84f712be))) (q (q (w 0x10fc1828449080e 0x3cc005822506ee 0x1a61d9810b0a36 0x894034846b0db1) (w 0x3c00382250da6 0xf2c26d832b002e 0x101c10f8134801f 0xddc2b8843f0ee2)) (q (w 0x3cc380800b0b3e 0xe6426e810b0a36 0x59406681c10766 0x97c37f864d0c66) (w 0x13a00bc4df009e 0x1e12034c64f07ca 0x2e602783e509ba 0x13c1f282250c95)))) (q (q (q (w 0x1341e580170172 0x137c37f4017801e 0xad413c8660809f 0x101c213817b1132) (w 0x2c1bb843f0892 0xedc085851b01e6 0x1c0a05cc4f7032a 0xcac2e180b909be)) (q (w 0x304027800709b6 0x5ec1178748809f 0x13dc21f8449080e 0xcac2e1837707ca) (w 0x146c07984db0016 0x1a41db83cb0216 0xcac1f2897e80d3 0x30405e806909b6))) (q (q (w 0xf2c0078017009e 0xcb41e4400f809a 0x112c15a84891132 0x190c37a87470ce2) (w 0x1ef200bc4f7053a 0xbfc2e3404f801e 0x5c278837706e2 0x1c2c1d6813b08ae)) (q (w 0x13c3a9804d0e52 0x209401e4069801e 0x15cc00b842703da 0xeb409d80690e7e) (w 0x1d4c02687290e16 0x5e004800f009e 0x644122817908ed 0x1d3c28e81010c3a)))))) (q (q (q (q (q (w 0xeb432183cb002e 0x1d4c02687290e16 0x2a00bc00f009e 0x109c0ce832711f6) (w 0x112c413403d8a32 0x92421380d911e2 0x81430e88c30352 0xd7a027c6430186)) (q (w 0xf4005808305ee 0x84c46181f9129e 0x1cfc06c84a50396 0xa4423381630a1a) (w 0x1cd4027854b028a 0x190c28c895509c6 0x1a64a3803d8012 0x161403981090db5))) (q (q (w 0x1ce2a785510a82 0x26440281af01e9 0x7e2041c19d084e 0x4b409781b50026) (w 0xa9c005806d02aa 0x20ec041807b00fa 0x24373819d020e 0x8141b6807280f7)) (q (w 0x187416f8191048a 0x1d3c213819d00f6 0x1ca401e805c80e7 0x3c00b83cb009a) (w 0x17600781e4807b 0x4c015805501e9 0x2400d8769001a 0x360ce842706fa)))) (q (q (q (w 0x1d8c18b848f028d 0xf1c2a585510f8e 0x187416f8191040a 0x1b6a02ac29d0186) (w 0x1343948055001a 0x1d4c27b805d0986 0x3c3218017007a 0x14541a08184801b)) (q (w 0xc5c2c586010616 0xb6c494407b853a 0x1334257807b05ae 0x22340aa82af0422) (w 0x10407a82ed025a 0xac03583ab03c6 0x4243b481cf0026 0x22421386f50e8e))) (q (q (w 0x34083824906fa 0x134394819d00aa 0x1d4c27b84c30796 0x3c3218017007a) (w 0x3c36d800900ba 0x80c247816c801b 0x107c2bf87c704d2 0x19c417e848911ce)) (q (w 0x30c37a84c3001a 0xf841e8829d0c86 0x3c01e8753002e 0x18741f7883a801b) (w 0x67422280eb00ab 0x13439483cb084e 0xa7432180170186 0x3428e874f0ea6))))) (q (q (q (q (w 0x1e9a02ec00f007a 0x2142be810f0ee2 0x112c15a848911ce 0x343a7805d0ce2) (w 0xf43a9829d07a2 0x190c00b80c30dea 0x22dc36d400d801e 0x226200bc3b5084e)) (q (w 0x1b6a01ec61d030e 0xddc06c405d8762 0x1ee28c83870886 0x48c04381eb05c9) (w 0x1b44788031013a 0x94c0f081888107 0x19c403680830466 0x13dc15a803d0ea6))) (q (q (w 0x101c21280d906ee 0x1d4c14e80170ce2 0x5e1da81a700f6 0x5e00b849b0db5) (w 0xf2c0268729001a 0x2540078947001e 0x19c2006c00f001a 0xa6c20384270072)) (q (w 0xf632c86430176 0x1c2c041c8c50db5 0x1964026872907ca 0x2a042c00f001a) (w 0x146413580ab0022 0x160406e81168023 0x21433888e7074e 0x190c05d84510536)))) (q (q (q (w 0x19640268729007a 0xc3a044c00f001a 0xad420f88031116 0x1240228671016a) (w 0xf4c1f38089010a 0x1d1c00880858ea6 0x2ec228829b0dea 0x3401e86590c86)) (q (w 0xf2c007804d0e52 0x5142bf88e68113 0x22cc338829b0ea6 0x5142a582050c3a) (w 0xeb438583e50ea6 0x1964321829b0112 0x134394800d007a 0x872044c3cb001e))) (q (q (w 0x81204cc4411076 0x18740f885810a9a 0x42444080990346 0xa6c041870b0db6) (w 0xf432c86430176 0x1f0c0dd8944807b 0xfac11884d5067e 0x1f1c272870b07c6)) (q (w 0x15fc1e1841f0ee2 0xad447380390afa 0x1bd43a3803d0ce2 0x190c05d84510536) (w 0x134394800d0cb2 0x3c044874f0796 0xa6c37a8747010a 0x196432180bb08a2))))))) (q (q (q (q (q (q (w 0x251201cc00f001a 0x1c2c1f2875308ea 0x3432c8039075a 0x2243a7804d0e52) (w 0x6e44a24039801e 0x31c30e82410f6e 0x19c415a87bd012a 0x1ec213817b0356)) (q (w 0xed432c829b0022 0xf6240824e8023 0xf2c008874f0db6 0x3c3948039001a) (w 0xd2c0654011809a 0x1dc40b0815f0a2a 0x31409e857d0aba 0xad43f58883016e))) (q (q (w 0x101c213867102fe 0xa6c3a3804d0e52 0x1d4c1f380390226 0x3c00686590022) (w 0xf94385803900ba 0x3432c80110ea6 0x1e1c246400d801e 0xfc4005400f86c6)) (q (w 0xdac419401187fe 0x171a01cc61d05be 0x23e43a9404d911e 0x18c42de876309ca) (w 0x17600687290e9e 0xb405484d70391 0x19b41c785c1023e 0x17438580c30f46)))) (q (q (q (w 0x16f42a9853b0f1a 0x341b486310b8a 0x190c394874f0326 0x10e41ee868880bb) (w 0x16142e282b711ea 0x152c2a885530f8e 0x1e0203dc29b0326 0x124001825d014a)) (q (w 0x1ec3d2811f005a 0x2ec14d81930956 0x1bd43a3800d0732 0xe39486430cb2) (w 0x47c10d80df04ed 0x161c2a982c70232 0x237c14c84910b8a 0x64c09582b5082a))) (q (q (w 0x10241b38058805b 0xa7427b87fb0ffa 0x3427287530a3e 0xd2202cc7290326) (w 0x10403686c905ae 0x6c04f889f0b8e 0x19c408488170336 0x1d6401c8753005a)) (q (w 0x16438583c10186 0x1ca40c986f5001a 0x17400186db0986 0xd8c01f40038c86) (w 0x154c2c285c5087a 0x144165811f0aa2 0xd8c2c3803e8037 0x1f9c3fe87fb0bf6))))) (q (q (q (q (w 0xa016c29d09ee 0x1d1c00d40398136 0x340c980c30dea 0x1ca432180390e16) (w 0x240fc40038006 0xe600489268037 0x19202cc0091035 0x242d0405d8012)) (q (w 0x1ee004815280cb 0x1da2041c009041d 0x2411140858012 0x16e004805a8113) (w 0x25a004c0090431 0x8fc11c85790f9e 0xdfc2bf81e70592 0x152c08f80450092))) (q (q (w 0x34272870b06fe 0x11443a786f50e8e 0x196414d86430176 0x7427b878a812f) (w 0x8e414485690ac2 0x4fc0a08459058a 0x14d434885590afe 0x113404b875310b2)) (q (w 0x11443a78747001a 0x196414d86430176 0x21200ec74f133e 0x1cc20e4097884e) (w 0xc00e83fd0c86 0x1240e140738e9e 0x1b242c380e301be 0x112c2d482b510e2)))) (q (q (q (w 0xb6c03983950ce2 0x34272870b0186 0x1d3c32186f50e8e 0x1c2a039c4e30e6a) (w 0x147408040998d6a 0x17ec2c381f10c3a 0x13a439a8493122a 0xa7404c83ad07ee)) (q (w 0x1d3c00e80730ea6 0x763218003001a 0x1ce36d88c50ce1 0x1144001800d123a) (w 0x26404fc6590536 0x190c00684e30ea6 0x6dc13a8934814b 0xb7c13482490db6))) (q (q (w 0x16a4364853b0082 0x190c05d868b05b6 0x27c3a940a98536 0x2a438587bf013f) (w 0x196422880a50e6a 0x262052c01d001a 0x34271875309d2 0x1a6c02740a98c86)) (q (w 0x139438580c305b6 0x13e0018643001a 0x17ec2c388e700e5 0x190c001800d0fce) (w 0x1ce3a98099053a 0x2940548735009e 0x76321800d003a 0x1c2c416837f0a95)))))) (q (q (q (q (q (w 0x13c272809e809f 0x196422880bb0536 0x13e321801d001a 0x13c1fe80690f79) (w 0x34039801d0006 0x16ac21e40038c86 0x13e04a8002803b 0x1ef2034c74f0902)) (q (w 0x15fc01f40738712 0xdfc00e84391326 0x31c0c7829b0b56 0x1d1c37a800d0f7e) (w 0x7602787290cb2 0x1d1c37a800d0059 0x1ca40278659031e 0x247200ec01d0ea6))) (q (q (w 0x1cc338875302fe 0x196414d800d118a 0x684027401d803a 0xfc4758752807f) (w 0x196436d801d0e16 0x1bbc13d85c6803b 0x1cfc239804e80e7 0x1ce07c8072812b)) (q (w 0x2b204fc47d009d 0x77418540a58226 0x134417682d706c2 0x12840a783ab08aa) (w 0x1bbc2e380650262 0x127c46840a98466 0x143a054c2330152 0x94c2578085080e)))) (q (q (q (w 0x127c1bd84d10992 0x2a413382af00e6 0x3e40cc84f70a3e 0xa04300858b10c2) (w 0xa74206861d0db6 0x3439485a5015e 0xc00e80a50e16 0x27c39a80950ea6)) (q (w 0xfe034804f007e 0x27c26388d30ea5 0xfe01f86710e52 0x1a400b85730979) (w 0x74001803f076a 0x8943694003812a 0xc2358017800e 0x1c43c800300de))) (q (q (w 0xb43a0401d8006 0x1b42016c4730dda 0xfe00386d308ce 0x8943688467002d) (w 0x136c001401789ba 0xfc245802c809f 0xc0c98007001a 0xc00b84dd009e)) (q (w 0x1b4c462866a805b 0x161c47384730e42 0xcac14e87e70bf6 0xc003800d009e) (w 0xfe0168003002e 0x1ad4309828d0cc9 0x239c4c683b30a36 0x1f9c2fd85870642))))) (q (q (q (q (w 0xfc26d832b053a 0x7400b84dd005a 0x5c4b9800d0006 0x1d02006c003000e) (w 0x30200ec7030eb2 0xc00682790042 0x1d4c0b389488007 0x86001871b001b)) (q (w 0x412016c12f0035 0xa740c680bb0242 0xfc3cd81e6807f 0xfe2b385b3031a) (w 0x21042c381f100a9 0xf9c45886590bf6 0x1ca401f8325065a 0x1d1c37a83c3081e))) (q (q (w 0x147427b874f0796 0xa7406486710a02 0x79a027c0030e36 0xfc1b481930f32) (w 0x244002403f8ace 0x20ec0da81750126 0x1d6c240861d055e 0x21042c3877103e2)) (q (w 0x17c4499819d019e 0x22c439486590bf6 0xc9419683db07ce 0x19c427b874f0796) (w 0x1c6c36d829d0192 0x1dc40d640058006 0x1cd43ed85f10ec2 0x1b6c3a781cf09d2)))) (q (q (q (w 0x1401f83c503ca 0x1d1c37a870b009e 0x190c001871b053a 0x84280851d1292) (w 0x40c49940058e9e 0x1ca432c861d0266 0x1d640a583bf01d6 0xf2c00283890186)) (q (w 0x19c4280851d09ee 0xc38d829d0192 0x163a780210c86 0xbc26b8481003d) (w 0xd941a683a10736 0xc38d86f505de 0x1d8c2e9880f10da 0x1e7430086030c0a))) (q (q (w 0x14259841b05ce 0x1bd4010829d09ee 0x1c6c3a786430e8e 0x343a740058006) (w 0x6ca006c0030e36 0x44432c8257104a 0x1b6c280851d039e 0x18c439481a30132)) (q (w 0x7c430e85f90f2a 0x19c43f385fb0b0e 0xc38d829d0eea 0x7e3a784810e9e) (w 0x13a405f81bb0e69 0xac42ea856709fe 0x101c499875b064a 0x14ec3a386f5003e)))))))) (q (q (q (q (q (q (q (w 0x18404c87710ec2 0x1e5431887290be2 0x1d3c3f385fb0bf2 0x1c6c14e87750ce2) (w 0xbb422d401f8006 0xe14115839b095e 0x1dc43b0801f082e 0x1c6c14e87e70be2)) (q (w 0x143a7841d0006 0x134a002c643001a 0x83419a830f06a2 0x7e0e7845c801b) (w 0x1bdc0b980790059 0x1f41cb80231256 0x134a010c4bb06ea 0x39405d817d054a))) (q (q (w 0x1d9c22688d28047 0x944426402d8ea6 0x3435483510092 0x3c10683db061e) (w 0x64c27b840f1146 0x9c407e400f853a 0x3e3c9800e805f 0x64c3a386f5005a)) (q (w 0x1cfc17886430e52 0x142a016c0030e36 0x3742dd805d03f6 0xf6c0e7800d0416) (w 0xacc15886db0526 0x1bd420788a30052 0xa7432181930e8e 0xc38d81670ea6)))) (q (q (q (w 0xa620c8670801b 0x59c3a9829d001a 0x64c001871b005a 0x360f286430e52) (w 0x1f1c3b087790735 0x1efa016c54b0a92 0xfe38d875301de 0xb408f404f8006)) (q (w 0x1c6c32c84510176 0x2152016c6430006 0x106c3f381a5056e 0x1dc43b1829d082e) (w 0x7342a885850a92 0x1bd42a587c70176 0xc38d86590e8e 0x50202ac04f0c86))) (q (q (w 0x16541f388590ab2 0x18c14e84170836 0xdf412485290142 0x187407080410346) (w 0x1540c58119023e 0x3400287470dea 0x114438d86590176 0xa402786430006)) (q (w 0xa74001871b08a2 0x8042b64029809e 0x20202ac2c90d0a 0x1a1440540618576) (w 0x1640fd87310fda 0xc9441285c700c2 0x1aa4385852f061e 0x30c05980dd01ce))))) (q (q (q (q (w 0x1bd408f811d109a 0x67414e86430e8e 0x13dc20386db001a 0x1c6c20d8417009e) (w 0x69402a40698006 0x16143f38507052a 0x15242a887630ee2 0x13dc20d80690a96)) (q (w 0xc38d87470dea 0x16202ac04f053a 0x1a6009883d1256 0x10416f826506fa) (w 0x1432186db00aa 0x34014819d080e 0x33c412802e80ab 0x1432180c30e16))) (q (q (w 0x80c0d2856c805f 0x1dc42c281cd0d0a 0x15443e385350162 0x46c125854b0a92) (w 0xefc220406f853a 0x9c403e8009092e 0x19400988530056 0xbc03780dd0013)) (q (w 0x1d1c37a841b0db6 0x101c02780030e36 0x341be8029033a 0x1540c8861d0492) (w 0x1a2015c0050c86 0xac02086db04ca 0x1540c8861d06fa 0x340028643033a)))) (q (q (q (w 0x1062014c029080e 0xa4015c6710896 0x13c14e80030e36 0x1f9c38a85068053) (w 0x794014405589ee 0x1740fd852a8053 0x1cfc01681cf05de 0x1de4082875509aa)) (q (w 0x15243e387610ee2 0x19c436d80dd0a96 0x2ec01184d3023e 0x130c38d865908a2) (w 0xa743218003000a 0x7fa011c029009e 0x2c42c287ef037a 0x152c2a887c70a6a))) (q (q (w 0x1d2016c29d023e 0x1e74045808f0686 0x15f42c187710a82 0xacc2b580ed047a) (w 0x1a627b88990562 0x187401780d11265 0x7ec172806300d2 0x14bc29f83f70ad6)) (q (w 0x2fc05983370e16 0xac401680af0186 0x1bd410688990566 0x140400284c30e8e) (w 0x8c0ce815b053a 0xa436d84f7001a 0xc38d8643009e 0x24ac1388264805b)))))) (q (q (q (q (q (w 0x674004402f81fe 0x9a410180da8013 0x1d8c05886e1091e 0x1e72031c29d0f8e) (w 0x6943aa81f702d2 0x1a62bf85ad0c02 0xf4403480af00c5 0x54438580990702)) (q (w 0x274138816b019e 0x12f4192806d11e2 0xbc00484291266 0x64430e837d0492) (w 0x1bd427b86db005a 0xc00284c30e36 0xa4027829d0c86 0xac0068023033a))) (q (q (w 0x13c14e80030e36 0x7643ce400983ca 0x3c42fd86070a0e 0x23444c852f0e62) (w 0x1bd432c84510176 0x114014829d0e8e 0x924006837d0092 0x24028800505be)) (q (w 0x13dc001871b0c86 0x108c0324023809e 0x8c07e8013005e 0x1c6c06486710db6) (w 0x104027829d0006 0x2416f837d00a2 0x16002800d0c86 0xda004c1cf00b9)))) (q (q (q (w 0x1d3a006c42f06ae 0x4e36d8005007a 0x8e36d824f0009 0xa61fa87970f65) (w 0x71a015c1d70bb5 0x103c0c7878f0d7e 0xe6a016c0030e36 0x1d84176800d1142)) (q (w 0x15c4b8402f8ee2 0x1062008082807b 0x8647880210b8d 0xb94008c4050021) (w 0x1d6c157802104a6 0x19c0b880410ea6 0x33c01e802b01ea 0x187432c801301aa))) (q (q (w 0x1b6c07b802f0ee2 0xb401180290c16 0x103c0958671000a 0x86001871b0866) (w 0xc6c17980a30b49 0x266407785330272 0x4ac001871b0e16 0x94c478804c805f)) (q (w 0x1406a817105ca 0xe4006802a808b 0x114033806b0dee 0x17c43a987e70796) (w 0x33c0108041007a 0x1964009802f01aa 0x8c014860b0c3a 0xc38d840f0866))))) (q (q (q (q (w 0x4ac33880f7005a 0x932006c6db000a 0x100403d40218576 0x10cc00880448057) (w 0x1dc09785448023 0x1ac37b80390036 0x84015801100ce 0x1c2c06a80cf007a)) (q (w 0x3439f82f10272 0x19c430e860b01ee 0x103c002812b0052 0x10cc001871b0db6) (w 0xb432c80230026 0x3414e803e801b 0x76c011400d8006 0x8609280048023))) (q (q (w 0x3bc3a386f501d1 0x21a014c0030e36 0x81c03588530062 0xae0ac82e505a2) (w 0x49a016c8c70045 0xc38d802306b2 0x13a4012402f8cb2 0xc040d3831106b6)) (q (w 0x1f62012c2290772 0xc607b80cf007a 0xac18a806705d1 0x35401280310862) (w 0x441dc83010452 0x1401781a7026e 0x34394837d0006 0x94c0cf40258026)))) (q (q (q (w 0x1c4032803d00d6 0xe5c032402b81ee 0x19c407b893300fa 0xf2c1fd84bd0eea) (w 0x82404481588063 0x128401084cd0442 0x3dc01781a71272 0xdc41888011000a)) (q (w 0x4c25d800d0e52 0x1641b88441005a 0x69c01680131126 0x3dc0068729005e) (w 0x1e9a010c011000a 0x118201cc2c30bfa 0xabc0bb8037006a 0x8442884af0072))) (q (q (w 0xb414e847d0e6a 0x1c8c33880f70482 0x4dc3a9871b0c3a 0x8c0178003034e) (w 0x44002800d0e52 0xd604d80228043 0xac4300876303a1 0x7ec01c879d0566)) (q (w 0x224c428801b095e 0x5bc01a870b08fa 0xa7426184070852 0x3dc120802d09ee) (w 0x1c6c30e87230ce2 0xc0d381370ea6 0x1ca40118013005e 0x6e0088005001a))))))) (q (q (q (q (q (q (w 0x14ac1c682b10219 0x1e7c0fd81a50586 0xe0402c85870ee2 0x1842fd85f10bee) (w 0x12f43f3870b067a 0x6c01083cb07ee 0x904391867101ee 0x8c3a386f50c3a)) (q (w 0x13dc38d829d0986 0xc0d381370ea6 0x343948013005e 0xb422b80050022) (w 0xb940b583968037 0x1b402183bb0cfe 0xa4338802b1266 0x4dc00880250e16))) (q (q (w 0xc002802f034e 0x34394801b06fa 0x6c1be80310026 0x4dc3a9829d0e36) (w 0x4c0178003034e 0x14008800d0e52 0x1400386d2800b 0x1400383f8801b)) (q (w 0x21e411240118db2 0x4600280070022 0xd72009c01d0e41 0x12001c0050006) (w 0x894365801b89be 0x1d64367401d800a 0x9f2010c00301de 0x16b4300811f03ee)))) (q (q (q (w 0x30c1c080630a96 0x1ad41e883e109ee 0x11ec308402381de 0x8c0348191080e) (w 0x1b4c36a866100c6 0x1ad41e583e107a2 0x1400384f70192 0x30c1c080110986)) (q (w 0x1b1c00180ef053a 0x14112801d0042 0x1b3c178800e803b 0x146c36e86c70daa) (w 0xc008801d0a2e 0x1b3a006c00d000a 0x7428d800d0326 0x1411280050022))) (q (q (w 0x6c4278004801b 0x23b4005400f801a 0x146c0a4837d01a6 0x21d4329866b0c32) (w 0x4400280070026 0x1fd415080470036 0xf2c02584f70702 0x3bc061829d0a6e)) (q (w 0x11cc0068003001e 0x1402f8003801a 0xc0608272800f 0x2f40038003800a) (w 0xe0018473000a 0x8b4337888d0e31 0x7c1d2892d0416 0x24c43788743039e))))) (q (q (q (q (w 0x13bc2f0847f1206 0x120c00184b10006 0xc8c36f40058006 0x3623f8002800f) (w 0xa007c27f0005 0x231438440118076 0x178c473848f0cde 0xc27785eb0b0e)) (q (w 0x30c27287088027 0x47c2a382768037 0x85c0c1883f0fde 0x25c496870903aa) (w 0x5436c81cf09ca 0x6c4bc861b1172 0x143a880110cae 0x161c39e87430de2))) (q (q (w 0x13bc2f5853b0aa6 0x1c2200ac003001a 0x4c46287330946 0xa7447386d90cde) (w 0x17ac2c38005002a 0x4e001800d09de 0x4e00984830005 0x13a439981a50989)) (q (w 0x14ec2a985870e12 0x13bc2f087710bd6 0x1d4414e86f10e86 0x212a00ac003086e) (w 0x186c0a482551052 0xabc196858901da 0x21143f4851d0cde 0x10cc27681b10a26)))) (q (q (q (w 0x1d8c2f585870e7a 0x13bc2f087610bc6 0xfdc21b8751053a 0x1bc43a180110cae) (w 0xc38c80010e12 0x1400080150db2 0xc00680130e32 0x18a002c0030906)) (q (w 0x11bc002400d8186 0x16001845f0006 0x4e00182611175 0x9a00ac4e50db9) (w 0xc00a81cf09ca 0x1c7a00dc013002b 0x1c7200ec72b09c6 0x6c00e8019046a))) (q (q (w 0x1b7200dc00308f2 0x1084005401d8066 0x185c12488c3126e 0x118c08882050ca2) (w 0x138c2ef85dd039e 0x154c23c823b0a32 0x7400184ef0bd6 0xc009801b002a)) (q (w 0x13a4209400b800a 0x2c0c085f50732 0x2e00184830006 0x4e15184990fd1) (w 0x1b3400c84e90bb9 0x35a00ac6cf0006 0x198a00dc00302ba 0x1c5c26382af111a)))))) (q (q (q (q (q (w 0x6c37686e3039e 0xc27785eb0b0e 0x7623c81568037 0xcb4084800903f6) (w 0xac445888450cce 0xa7428982b50566 0x6c37287210e1e 0x13dc00284c3002a)) (q (w 0x13bc2f187630016 0x2600184830006 0xdf406e82370c21 0x5621384f110e6) (w 0x3c00a800d0d95 0x13dc00284c30cc2 0x17ac2a985e30016 0x1b340cb800309de))) (q (q (w 0x13bc00586c702ba 0x1762007c0090006 0x161c47388c509d2 0xc14e84ef0bd6) (w 0x178c27b800c802b 0x1992006c00309de 0x144c157870301f6 0x178c3c68015000e)) (q (w 0x17ac2c3829d11ce 0x130c006800309de 0x14ec0e9801c800f 0x1dc42f58587034a) (w 0x13dc458832d0bc2 0x211427785e30ec6 0x14aa00ac003053a 0x16dc1f4830d014e)))) (q (q (q (w 0x13a438882590ada 0x1b8c28980110562 0xcb400680070dfa 0xa744588845034a) (w 0x14261800f02ba 0x17ac2c3800b09ee 0x17843b885e30ec6 0x24219800309de)) (q (w 0x52003c0030906 0x13bc2f5853b039a 0x13a438f40098006 0x162437f873104b2) (w 0x17843b085130746 0xa74422832d068a 0x178c3b184f71162 0x1b92007c00309de))) (q (q (w 0x1d84004800f059e 0x3400184ef0bc2 0x241402a40098986 0x4a408a84d7073a) (w 0x542c4873103fa 0x161c28980110562 0x17843b085eb0a76 0xa74422832d068a)) (q (w 0x178c3b184f71162 0x10cc205800309de 0x130c276800d0012 0x1400384830006) (w 0x1b72003c00b0006 0x11bc003400988a6 0x2e31680078006 0xa1c15a805304d9))))) (q (q (q (q (w 0x1fc001862f0a26 0x255c277800b039e 0x1c31d86350006 0x4c27486388017) (w 0x18dc0008633003a 0xac419681cf0416 0x21143f481a50c5a 0x18ec31784c30a26)) (q (w 0xb84322829d000a 0x1d8c2f58587000e 0x13bc2f087710bc6 0xc23780030016) (w 0x93c000c0030906 0x1e00185dd000b 0x532005c0050d99 0x192c15a81a700b6))) (q (q (w 0x18bc27788eb0a26 0x1b2c00180010226 0x2c00386cf09d2 0x138c36e400b800a) (w 0x1b4c00380050016 0x13a4003400b800a 0xc0028332800f 0x160058399000e)) (q (w 0x1d8c12782ad0d95 0x1400380010bc6 0x2e00184ef08ae 0x4005824f0011) (w 0x115c00280070032 0x93c00189850006 0x600184830002 0x413740038582)))) (w 0x600084fc800b 0x1e36d80030bb9 0xc00380010009 0x18001002e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h27 h28 h32 h36 h44 h52 h58 h59 h63 h64 h92 h100 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2639297 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1080 21),Z2374,Z3882⟩,⟨Z346,(R (R u92 Z1441 92) u96 96),(R u52 (R u36 Z2666 36) 52),Z3996⟩,⟨Z551,(R u52 (R u36 Z1821 36) 52),Z3158,Z4116⟩,⟨Z782,(R u57 Z2067 57),Z3616,Z782⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1156 85),Z2409,Z3918⟩,⟨Z405,(R u32 Z1516 32),Z2792,Z4025⟩,⟨(R u92 Z597 92),(R u101 Z1901 101),(R (R Z3315 u96 96) u127 127),Z4134⟩,⟨Z810,(R (R Z2195 u44 44) u59 59),Z3707,Z810⟩⟩,⟨⟨Z141,(R u32 Z1199 32),Z2483,Z3936⟩,⟨Z474,(R u32 (R Z1627 u28 28) 32),(R Z2858 u127 127),Z4045⟩,⟨Z697,(R u37 Z1960 37),Z3395,Z4152⟩,⟨Z921,(R Z2275 u100 100),Z3762,Z921⟩⟩,⟨⟨(R Z193 u100 100),Z1294,(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z3965 u27 27)⟩,⟨Z516,Z1756,(R u122 (R u121 Z2976 121) 122),Z4082⟩,⟨Z748,Z2011,Z3491,Z748⟩,⟨(R u92 Z1026 92),Z2346,Z3858,(R u92 Z1026 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1105 85),(R u63 Z2385 63),Z3895⟩,⟨Z353,(R u21 Z1461 21),(R u37 (R u21 Z2719 21) 37),Z4004⟩,⟨Z557,(R u52 (R u36 Z1837 36) 52),(R (R Z3181 u58 58) u64 64),Z4120⟩,⟨(R u32 Z787 32),Z2117,Z3620,(R u32 Z787 32)⟩⟩,⟨⟨Z87,(R u85 Z1168 85),Z2417,Z3922⟩,⟨(R u1 Z421 1),Z1545,Z2797,Z4029⟩,⟨Z618,(R u37 Z1908 37),Z3321,Z4138⟩,⟨Z818,(R (R Z2220 u105 105) u123 123),Z3715,Z818⟩⟩,⟨⟨(R u36 Z156 36),Z1214,Z2487,Z3943⟩,⟨Z479,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2906 u116 116),(R Z4052 u27 27)⟩,⟨Z702,(R u37 Z1972 37),Z3432,Z4157⟩,⟨Z968,(R (R Z2325 u105 105) u125 125),Z3774,Z968⟩⟩,⟨⟨Z285,(R (R Z1314 u28 28) u58 58),(R u52 Z2651 52),Z3973⟩,⟨Z525,(R Z1761 u100 100),(R u122 (R u121 Z2980 121) 122),Z4087⟩,⟨Z763,(R u36 Z2028 36),Z3521,Z763⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2351,Z3863,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1111 85),(R u63 Z2390 63),(R Z3902 u27 27)⟩,⟨Z383,Z1500,Z2753,Z4013⟩,⟨Z562,(R u101 Z1889 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4125⟩,⟨(R u32 Z794 32),(R (R Z2141 u44 44) u58 58),Z3661,(R u32 Z794 32)⟩⟩,⟨⟨(R u65 Z115 65),Z1180,(R Z2434 u127 127),Z3927⟩,⟨Z460,(R u63 (R u32 Z1557 32) 63),(R u63 Z2811 63),(R Z4034 u27 27)⟩,⟨Z648,(R u101 Z1934 101),Z3327,Z4143⟩,⟨(R u21 (R u1 Z847 1) 21),Z2253,Z3722,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u36 Z161 36),Z1221,(R u52 Z2554 52),Z3953⟩,⟨Z496,(R u37 (R u1 Z1678 1) 37),(R Z2911 u116 116),(R Z4057 u27 27)⟩,⟨Z719,(R u101 Z1986 101),Z3437,Z4163⟩,⟨Z972,Z2335,Z3817,Z972⟩⟩,⟨⟨(R Z296 u69 69),(R u92 Z1423 92),(R u52 Z2656 52),Z3978⟩,⟨Z539,(R u36 Z1773 36),(R u122 (R u92 Z3091 92) 122),Z4095⟩,⟨Z772,Z2045,Z3563,Z772⟩,⟨(R u85 Z1065 85),Z2362,Z3873,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1131 21),(R u63 Z2398 63),Z3911⟩,⟨Z401,(R u32 Z1511 32),Z2771,Z4020⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1894 101),Z3304,Z4129⟩,⟨Z804,Z2170,Z3670,Z804⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1191 32),(R (R Z2458 u44 44) u64 64),Z3932⟩,⟨Z469,Z1591,Z2829,Z4041⟩,⟨(R Z669 u69 69),(R u101 Z1941 101),Z3337,Z4148⟩,⟨Z898,Z2262,Z3756,Z898⟩⟩,⟨⟨Z179,(R Z1230 u96 96),Z2639,Z3958⟩,⟨Z503,(R u36 Z1723 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4061 u27 27)⟩,⟨Z723,(R u101 Z1998 101),Z3456,Z723⟩,⟨Z983,Z2342,Z3830,Z983⟩⟩,⟨⟨Z332,(R u92 Z1430 92),(R u52 (R u36 Z2661 36) 52),Z3983⟩,⟨Z545,Z1809,(R u57 Z3111 57),Z4099⟩,⟨Z776,Z2052,Z3570,Z776⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2369,Z3878,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1083 21),Z2375,Z3883⟩,⟨(R Z347 u69 69),(R (R u92 Z1442 92) u96 96),(R u52 (R u36 Z2667 36) 52),Z4000⟩,⟨Z554,(R u36 Z1822 36),Z3178,Z4117⟩,⟨(R u32 Z783 32),(R u57 Z2074 57),Z3617,(R u32 Z783 32)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1157 85),Z2412,Z3919⟩,⟨(R u1 Z408 1),Z1518,Z2793,Z4026⟩,⟨(R u92 Z605 92),(R u101 (R Z1904 u69 69) 101),Z3317,Z4135⟩,⟨Z812,Z2214,Z3708,Z812⟩⟩,⟨⟨Z149,(R u32 Z1200 32),Z2484,Z3937⟩,⟨Z475,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2859,Z4047⟩,⟨Z698,(R u37 Z1961 37),Z3412,Z4154⟩,⟨Z922,(R u37 Z2278 37),Z3763,Z922⟩⟩,⟨⟨Z247,(R (R Z1310 u28 28) u58 58),(R (R Z2646 u113 113) u123 123),Z3967⟩,⟨Z517,Z1757,(R u122 (R u121 Z2977 121) 122),Z4083⟩,⟨Z751,(R u36 Z2016 36),Z3495,Z751⟩,⟨(R u92 Z1029 92),Z2347,Z3859,(R u92 Z1029 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1107 85),Z2386,Z3896⟩,⟨Z374,(R u85 Z1475 85),(R u37 (R u21 Z2720 21) 37),Z4010⟩,⟨Z558,(R (R u36 Z1840 36) u44 44),(R (R Z3184 u58 58) u64 64),Z4121⟩,⟨Z788,Z2135,Z3653,Z788⟩⟩,⟨⟨Z88,(R u85 Z1169 85),Z2421,Z3923⟩,⟨(R u65 Z443 65),Z1546,Z2802,Z4030⟩,⟨(R Z643 u5 5),(R u37 Z1911 37),Z3322,Z4139⟩,⟨Z821,(R (R Z2222 u105 105) u123 123),Z3716,Z821⟩⟩,⟨⟨Z158,Z1215,Z2511,(R Z3945 u27 27)⟩,⟨Z481,(R u37 (R u1 Z1666 1) 37),(R Z2907 u116 116),(R Z4054 u27 27)⟩,⟨Z703,(R u37 Z1974 37),Z3433,Z4158⟩,⟨Z969,Z2329,Z3810,Z969⟩⟩,⟨⟨Z287,(R u92 Z1375 92),(R u52 (R u36 Z2653 36) 52),Z3974⟩,⟨Z530,(R Z1762 u100 100),(R u122 (R u121 Z2981 121) 122),Z4088⟩,⟨Z765,(R u36 Z2029 36),Z3524,Z765⟩,⟨(R u85 Z1060 85),Z2354,Z3864,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1112 85),Z2391,Z3907⟩,⟨Z389,(R u32 Z1501 32),Z2764,Z4014⟩,⟨Z565,(R u101 Z1890 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4126⟩,⟨(R u32 Z796 32),(R Z2142 u58 58),Z3663,(R u32 Z796 32)⟩⟩,⟨⟨(R u65 Z118 65),Z1182,Z2435,Z3929⟩,⟨Z462,(R u63 (R u32 Z1562 32) 63),(R u63 Z2814 63),Z4036⟩,⟨Z651,(R u101 Z1935 101),Z3328,Z4144⟩,⟨(R u21 (R u1 Z849 1) 21),Z2255,Z3742,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨Z172,Z1224,Z2560,Z3954⟩,⟨Z497,(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),(R Z4058 u27 27)⟩,⟨Z720,(R u101 Z1995 101),Z3439,Z4165⟩,⟨Z979,Z2339,Z3820,Z979⟩⟩,⟨⟨Z300,(R u92 Z1424 92),(R u52 (R u36 Z2657 36) 52),Z3979⟩,⟨Z542,(R u36 Z1774 36),(R u122 (R u92 Z3094 92) 122),Z4096⟩,⟨Z773,Z2046,Z3564,Z773⟩,⟨(R u85 Z1066 85),Z2365,Z3874,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1133 21),(R u63 Z2399 63),Z3914⟩,⟨Z402,(R u32 Z1512 32),Z2776,Z4021⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1895 101),Z3307,Z4130⟩,⟨Z805,(R (R Z2191 u44 44) u59 59),Z3680,Z805⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1193 32),(R (R Z2460 u44 44) u64 64),Z3933⟩,⟨Z471,Z1596,Z2838,Z4042⟩,⟨Z671,Z1957,Z3339,Z4149⟩,⟨Z901,Z2265,Z3758,Z901⟩⟩,⟨⟨Z181,(R u57 Z1242 57),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3959⟩,⟨Z509,(R u36 Z1726 36),(R u122 (R u121 Z2973 121) 122),(R Z4062 u27 27)⟩,⟨Z724,(R u101 Z1999 101),Z3458,Z724⟩,⟨Z989,Z2343,Z3833,Z989⟩⟩,⟨⟨Z334,(R u92 Z1434 92),(R u52 Z2662 52),(R Z3985 u27 27)⟩,⟨Z547,Z1811,(R u57 Z3112 57),Z4100⟩,⟨Z777,Z2053,Z3613,Z777⟩,⟨Z1076,Z2370,Z3879,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1085 21),Z2379,Z3884⟩,⟨(R Z349 u69 69),(R (R u92 Z1446 92) u96 96),(R u37 (R u21 Z2710 21) 37),Z4001⟩,⟨Z555,(R u52 (R u36 Z1830 36) 52),(R (R Z3179 u58 58) u64 64),Z4118⟩,⟨Z784,(R u57 Z2076 57),Z3618,Z784⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1166 85),Z2413,Z3920⟩,⟨(R u1 Z417 1),Z1519,Z2794,Z4027⟩,⟨(R u92 Z607 92),Z1905,Z3318,Z4136⟩,⟨Z814,(R (R Z2217 u105 105) u123 123),Z3710,Z814⟩⟩,⟨⟨(R u36 Z150 36),(R u32 Z1202 32),Z2485,Z3938⟩,⟨Z476,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2863,Z4048⟩,⟨Z699,(R u37 Z1970 37),Z3424,Z4155⟩,⟨Z925,(R u37 Z2281 37),Z3764,Z925⟩⟩,⟨⟨Z262,(R (R Z1311 u28 28) u58 58),(R u52 Z2649 52),Z3970⟩,⟨Z519,(R Z1759 u100 100),(R u122 (R u121 Z2978 121) 122),Z4085⟩,⟨Z754,(R u36 Z2017 36),Z3517,Z754⟩,⟨(R Z1038 u116 116),Z2348,Z3860,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1108 85),Z2387,Z3897⟩,⟨Z378,(R u85 Z1481 85),(R u101 (R u85 Z2736 85) 101),Z4011⟩,⟨Z559,(R u37 Z1879 37),(R Z3208 u125 125),Z4122⟩,⟨(R u32 Z789 32),(R (R Z2138 u44 44) u58 58),Z3654,(R u32 Z789 32)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1170 85),Z2426,(R Z3924 u27 27)⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1548 u96 96),Z2804,Z4031⟩,⟨Z645,(R u37 Z1913 37),Z3323,Z4141⟩,⟨(R Z824 u96 96),Z2250,Z3718,(R Z824 u96 96)⟩⟩,⟨⟨(R u36 Z159 36),Z1218,Z2541,Z3950⟩,⟨Z486,(R u37 (R u1 Z1672 1) 37),(R Z2908 u116 116),(R Z4055 u27 27)⟩,⟨Z706,Z1983,Z3434,Z4159⟩,⟨Z970,Z2330,Z3813,Z970⟩⟩,⟨⟨Z288,(R (R Z1393 u89 89) u123 123),(R u52 Z2654 52),Z3975⟩,⟨(R Z533 u27 27),Z1765,Z3052,Z4089⟩,⟨Z766,(R u36 Z2030 36),Z3525,Z766⟩,⟨(R u85 Z1062 85),Z2358,Z3866,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1128,(R u63 Z2392 63),Z3909⟩,⟨Z395,(R u32 Z1504 32),Z2767,Z4017⟩,⟨Z566,(R u101 Z1891 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4127⟩,⟨(R u32 Z797 32),(R (R Z2143 u44 44) u58 58),Z3665,(R u32 Z797 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1187 32),Z2444,Z3930⟩,⟨Z463,(R u63 (R u32 Z1563 32) 63),(R u63 Z2815 63),Z4039⟩,⟨Z654,(R u101 Z1937 101),Z3331,Z4145⟩,⟨(R u85 (R u65 Z868 65) 85),Z2256,Z3747,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z173,Z1227,(R (R Z2590 u113 113) u116 116),Z3956⟩,⟨Z498,(R u101 (R u65 Z1698 65) 101),(R u57 Z2925 57),(R Z4059 u27 27)⟩,⟨Z721,(R u101 Z1996 101),Z3449,Z721⟩,⟨Z980,Z2340,Z3823,Z980⟩⟩,⟨⟨(R Z326 u5 5),(R u92 Z1428 92),(R u52 (R u36 Z2659 36) 52),Z3981⟩,⟨Z543,Z1782,(R u92 Z3097 92),Z4097⟩,⟨Z774,Z2047,Z3566,Z774⟩,⟨(R u85 Z1068 85),Z2367,Z3875,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1143 21),(R u63 Z2401 63),Z3915⟩,⟨Z403,(R u32 Z1513 32),Z2790,Z4023⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1896 101),(R (R Z3312 u96 96) u127 127),Z4131⟩,⟨Z807,(R (R Z2193 u44 44) u59 59),Z3684,Z807⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1196 32),(R (R Z2461 u44 44) u64 64),Z3934⟩,⟨Z472,(R (R Z1601 u96 96) u127 127),Z2839,Z4043⟩,⟨Z678,Z1958,Z3341,Z4150⟩,⟨Z903,Z2268,Z3759,Z903⟩⟩,⟨⟨Z184,(R u57 Z1245 57),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3963⟩,⟨Z512,(R u36 Z1727 36),(R u122 (R u121 Z2974 121) 122),(R Z4063 u27 27)⟩,⟨Z734,(R u101 Z2000 101),Z3460,Z734⟩,⟨(R u52 Z1008 52),Z2344,Z3835,(R u52 Z1008 52)⟩⟩,⟨⟨Z335,(R u92 Z1435 92),(R u52 (R u36 Z2663 36) 52),(R Z3986 u27 27)⟩,⟨Z548,(R Z1813 u100 100),(R u63 (R u57 Z3117 57) 63),Z4114⟩,⟨Z778,Z2057,Z3614,Z778⟩,⟨(R u21 Z1077 21),Z2371,Z3880,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1104 85),Z2382,Z3886⟩,⟨(R Z352 u69 69),(R u21 Z1449 21),(R u37 (R u21 Z2716 21) 37),Z4002⟩,⟨Z556,(R u52 (R u36 Z1834 36) 52),(R (R Z3180 u58 58) u64 64),Z4119⟩,⟨(R u32 Z785 32),(R u57 Z2080 57),Z3619,(R u32 Z785 32)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1167 85),Z2415,Z3921⟩,⟨(R u1 Z420 1),Z1536,Z2795,Z4028⟩,⟨Z613,(R u37 Z1907 37),Z3319,Z4137⟩,⟨Z816,(R (R Z2219 u105 105) u123 123),Z3713,Z816⟩⟩,⟨⟨Z152,Z1205,Z2486,Z3940⟩,⟨Z478,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2888,(R Z4051 u27 27)⟩,⟨Z700,(R u37 Z1971 37),Z3427,Z4156⟩,⟨Z967,(R u101 Z2317 101),Z3773,Z967⟩⟩,⟨⟨Z284,(R (R Z1312 u28 28) u58 58),(R u52 (R u36 Z2650 36) 52),Z3972⟩,⟨Z521,(R Z1760 u100 100),(R u122 (R u121 Z2979 121) 122),Z4086⟩,⟨Z757,(R u36 Z2022 36),Z3519,Z757⟩,⟨(R u21 Z1044 21),Z2349,Z3861,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1110 85),(R u63 Z2388 63),Z3900⟩,⟨Z379,(R u85 Z1487 85),(R u101 (R u85 Z2742 85) 101),Z4012⟩,⟨Z560,(R u37 (R Z1888 u5 5) 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4124⟩,⟨(R u32 Z793 32),(R (R Z2140 u44 44) u58 58),Z3658,(R u32 Z793 32)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1171 85),(R Z2429 u127 127),Z3926⟩,⟨Z459,Z1553,Z2806,Z4032⟩,⟨Z647,(R u101 Z1932 101),Z3325,Z4142⟩,⟨(R u21 (R u1 Z836 1) 21),Z2252,Z3719,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1220,(R u52 Z2553 52),Z3952⟩,⟨Z492,(R u37 (R u1 Z1677 1) 37),(R Z2910 u116 116),(R Z4056 u27 27)⟩,⟨Z718,(R u101 Z1985 101),Z3436,Z4162⟩,⟨Z971,Z2332,Z3816,Z971⟩⟩,⟨⟨Z293,(R u92 Z1422 92),(R u52 (R u36 Z2655 36) 52),Z3977⟩,⟨(R Z538 u27 27),(R u36 Z1770 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4090⟩,⟨Z771,Z2035,Z3546,Z771⟩,⟨(R u85 Z1064 85),Z2359,Z3868,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1129,(R u63 Z2394 63),Z3910⟩,⟨Z400,Z1507,Z2768,(R Z4018 u27 27)⟩,⟨(R Z586 u28 28),(R u101 Z1892 101),Z3301,Z4128⟩,⟨Z799,(R Z2165 u105 105),Z3668,Z799⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1190 32),(R (R Z2456 u44 44) u64 64),Z3931⟩,⟨Z465,(R u63 Z1569 63),(R u63 Z2823 63),Z4040⟩,⟨(R Z665 u69 69),(R u101 Z1938 101),Z3333,Z4146⟩,⟨Z883,Z2259,Z3749,Z883⟩⟩,⟨⟨Z178,(R Z1229 u96 96),Z2594,Z3957⟩,⟨Z502,Z1712,(R u57 Z2928 57),(R Z4060 u27 27)⟩,⟨Z722,(R u101 Z1997 101),Z3454,Z722⟩,⟨Z982,Z2341,Z3825,Z982⟩⟩,⟨⟨Z331,(R u92 Z1429 92),(R u52 Z2660 52),Z3982⟩,⟨Z544,Z1808,(R u63 (R u57 Z3106 57) 63),Z4098⟩,⟨Z775,Z2051,Z3569,Z775⟩,⟨(R u85 Z1073 85),Z2368,Z3876,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1144 21),(R u63 Z2402 63),Z3916⟩,⟨Z404,(R u32 Z1515 32),Z2791,Z4024⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1898 101),(R (R Z3313 u96 96) u127 127),Z4133⟩,⟨Z808,(R (R Z2194 u44 44) u59 59),Z3689,Z808⟩⟩,⟨⟨Z139,(R u32 Z1197 32),Z2482,Z3935⟩,⟨Z473,(R u32 Z1609 32),(R Z2856 u127 127),Z4044⟩,⟨Z694,(R u37 Z1959 37),Z3384,Z4151⟩,⟨Z906,(R Z2273 u100 100),Z3760,Z906⟩⟩,⟨⟨(R Z192 u100 100),Z1288,(R (R Z2643 u113 113) u116 116),Z3964⟩,⟨Z513,Z1729,(R u122 (R u121 Z2975 121) 122),Z4081⟩,⟨Z747,Z2009,Z3475,Z747⟩,⟨(R u92 Z1020 92),Z2345,Z3854,(R u92 Z1020 92)⟩⟩,⟨⟨Z343,(R u92 Z1440 92),(R u52 (R u36 Z2664 36) 52),Z3995⟩,⟨Z550,(R Z1814 u100 100),(R u63 (R u57 Z3118 57) 63),Z4115⟩,⟨(R u32 Z780 32),(R Z2060 u100 100),Z3615,(R u32 Z780 32)⟩,⟨(R u21 Z1078 21),Z2373,Z3881,(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

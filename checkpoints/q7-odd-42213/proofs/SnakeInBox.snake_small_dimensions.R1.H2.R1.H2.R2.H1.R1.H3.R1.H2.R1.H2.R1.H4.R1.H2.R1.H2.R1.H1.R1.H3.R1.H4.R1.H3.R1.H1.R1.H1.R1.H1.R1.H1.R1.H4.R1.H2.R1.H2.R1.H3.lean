import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2752161 : Store4 := (node (node (node (node (node (lf 57349) (lf 3557187603) (lf 68725718605909) (lf 3227943)) (node (lf 3422724115) (lf 12819325083) (lf 1908841) (lf 3473751)) (node (lf 14966546583) (lf 15503843527) (lf 679987) (lf 3408255)) (node (lf 101716168319113) (lf 1712209) (lf 69827243663455) (lf 101716168319113))) (node (node (lf 11074117765) (lf 1387141674136125460) (lf 1576329145188302926) (lf 3375413)) (node (lf 3556941829) (lf 12685058221) (lf 15638257833) (lf 3342691)) (node (lf 10773348923201055662084) (lf 15638143173) (lf 16712130743) (lf 138550545711156)) (node (lf 3288703013) (lf 14698569875) (lf 9445881521099197104318) (lf 3288703013))) (node (node (lf 11208351879) (lf 1396149973036613654) (lf 59930162520101) (lf 3408193)) (node (lf 5838659591) (lf 12819292335) (lf 130307497500845) (lf 3285391)) (node (lf 30239321546759) (lf 1679437) (lf 1153058410315186392) (lf 1753174)) (node (lf 3288719399) (lf 52232641372183) (lf 3350935) (lf 3288719399))) (node (node (lf 1155205) (lf 136901614297257) (lf 61029808365639) (lf 3293515)) (node (lf 172041) (lf 1459221259950268420) (lf 131407143362735) (lf 3473785)) (node (lf 127005875298439) (lf 5436465223) (lf 17114816699) (lf 139654889193596)) (node (lf 16040583343) (lf 16711885013) (lf 3375385) (lf 16040583343)))) (node (node (node (lf 1204357) (lf 11289668611578937106450) (lf 139103053766869) (lf 3408169)) (node (lf 10403094675) (lf 9224227824150620029082) (lf 8121032807) (lf 3244381)) (node (lf 122058542629006) (lf 15503777927) (lf 2023635) (lf 3539327)) (node (lf 8560081976655523119240) (lf 1728595) (lf 1720444884832075838) (lf 8560081976655523119240))) (node (node (lf 7231862348606289805445) (lf 103916265447589) (lf 140202699579599) (lf 3506485)) (node (lf 12147925139) (lf 1135011022429913260) (lf 16712016041) (lf 3457381)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 16577781975) (lf 1490998)) (node (lf 7315234853) (lf 1531274456545771588) (lf 17249059068) (lf 7315234853))) (node (node (lf 7305658333200028598407) (lf 105015777091735) (lf 13134568226422340206628) (lf 3227973)) (node (lf 10256777044238822162438) (lf 1144019321196298414) (lf 1957999) (lf 3441009)) (node (lf 56628540137479) (lf 6241755205) (lf 1153058409375531192) (lf 139652339056726)) (node (lf 3154436111) (lf 1540282755446259734) (lf 3547567) (lf 3154436111))) (node (node (lf 1171591) (lf 136351858475176) (lf 13208364209916567371814) (lf 3293521)) (node (lf 1532059) (lf 15369674949) (lf 131407076245678) (lf 3219847)) (node (lf 1384489) (lf 7449731143) (lf 68726792364093) (lf 1384489)) (node (lf 3288719401) (lf 8255152219) (lf 3522841) (lf 3288719401)))) (node (node (node (lf 2483101701) (lf 12550856883) (lf 14832804045) (lf 3195179)) (node (lf 14161207443) (lf 68723570860085) (lf 7047258153) (lf 3211615)) (node (lf 55528357437477) (lf 14027382981) (lf 2056371) (lf 126455112319016)) (node (lf 385069) (lf 6107619411) (lf 141304358985967) (lf 385069))) (node (node (lf 4764803079) (lf 828761849185206420) (lf 1144036915530088654) (lf 3424567)) (node (lf 14295408773) (lf 4228309039) (lf 7315693613) (lf 3408231)) (node (lf 99517413499013) (lf 647245) (lf 25233924200) (lf 139650191573046)) (node (lf 15906250925) (lf 119311307530437) (lf 3187075) (lf 15906250925))) (node (node (lf 1188972292462395396) (lf 7010591510958326464662) (lf 130307766132901) (lf 3211591)) (node (lf 12282159239) (lf 499761) (lf 8523735119) (lf 3359091)) (node (lf 10847144912193109417990) (lf 14832771277) (lf 8389615675) (lf 2064508)) (node (lf 91277957943850287122137102) (lf 8191327264458147414166) (lf 3227913) (lf 91277957943850287122137102))) (node (node (lf 96766553849992) (lf 4094124059) (lf 127008828350631) (lf 3391829)) (node (lf 14832279693) (lf 125908377182341) (lf 1657385143260479536) (lf 3391869)) (node (lf 10920940892388331929636) (lf 14027448519) (lf 1711436585126035516) (lf 10920940892388331929636)) (node (lf 401453) (lf 6376087579) (lf 3326235) (lf 401453)))) (node (node (node (lf 4630814725) (lf 1482805) (lf 1826911) (lf 3326251)) (node (lf 1220629) (lf 68723570810925) (lf 15638257893) (lf 3318163)) (node (lf 29140078338053) (lf 14564253833) (lf 1126035161941164210) (lf 1474612)) (node (lf 1532077) (lf 14698586323) (lf 140204578824383) (lf 1532077))) (node (node (lf 10134560903) (lf 34638307680295) (lf 15504023779) (lf 3211583)) (node (lf 1237015) (lf 11732696719070832541742) (lf 68726792429613) (lf 3539303)) (node (lf 1026915284316102788) (lf 1695949) (lf 25233924200) (lf 126458065109076)) (node (lf 15906349229) (lf 972894631594852500) (lf 3260675) (lf 15906349229))) (node (node (lf 11342520453) (lf 9076653869361651826838) (lf 1044961022799544484) (lf 3162443)) (node (lf 963870385950048390) (lf 46734412128261) (lf 69826438291503) (lf 3375481)) (node (lf 100616656707719) (lf 15906611405) (lf 17114833147) (lf 139653278580836)) (node (lf 16040468655) (lf 9076798001593970114710) (lf 3522835) (lf 16040468655))) (node (node (lf 114361021612168) (lf 8254906427) (lf 8781695141208057757862) (lf 3539285)) (node (lf 120958896783500) (lf 56630687883271) (lf 1007699) (lf 3506557)) (node (lf 101716168335525) (lf 16040714439) (lf 1153060609606779068) (lf 101716168335525)) (node (lf 97318457409704) (lf 14967070875) (lf 3309861) (lf 97318457409704))))) (node (node (node (node (lf 155653) (lf 3959873587) (lf 68725718556749) (lf 3309863)) (node (lf 3422740499) (lf 16845889723) (lf 7047274597) (lf 3490135)) (node (lf 104463940632718) (lf 13893165191) (lf 1666398938913718322) (lf 3441023)) (node (lf 128105521160357) (lf 184723389923404) (lf 69827243532351) (lf 128105521160357))) (node (node (lf 11074183301) (lf 1387137825643986964) (lf 140202699612375) (lf 3391797)) (node (lf 5704425477) (lf 139100905971885) (lf 16712016101) (lf 3375461)) (node (lf 10773348927599370608644) (lf 14564237449) (lf 17114783975) (lf 139650057355316)) (node (lf 4094042157) (lf 981902380739747986) (lf 9445881518900173848766) (lf 4094042157))) (node (node (lf 11208417415) (lf 11437260579116744491030) (lf 55531981545509) (lf 3522881)) (node (lf 5838921751) (lf 140200551833775) (lf 139104127393965) (lf 3342703)) (node (lf 56628540153895) (lf 5436448837) (lf 1153058410315186360) (lf 125358687682646)) (node (lf 4228259887) (lf 1540282755446358086) (lf 3416479) (lf 4228259887))) (node (node (lf 1417357) (lf 136901614280873) (lf 56631493189671) (lf 3342667)) (node (lf 153933104447496) (lf 14295867589) (lf 140203773255855) (lf 3506553)) (node (lf 819750800968704134) (lf 6376005711) (lf 16846119099) (lf 819750800968704134)) (node (lf 16040452239) (lf 136354006221012) (lf 3408153) (lf 16040452239)))) (node (node (node (lf 9798992004) (lf 12282405043) (lf 14832853205) (lf 3457321)) (node (lf 12013707411) (lf 1548349) (lf 7047274537) (lf 3277149)) (node (lf 122058542596238) (lf 127008023109831) (lf 2023603) (lf 100066832859176)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 1720444884831944766) (lf 8560118005452542083208))) (node (node (lf 1105927) (lf 101716973625493) (lf 14967038159) (lf 3522869)) (node (lf 14295408787) (lf 1564735) (lf 1941613) (lf 3506533)) (node (lf 99517145063557) (lf 1044953874094915720) (lf 16577781943) (lf 125356540198966)) (node (lf 7315365933) (lf 1531274456545771540) (lf 17249059064) (lf 7315365933))) (node (node (lf 1122313) (lf 101717107859607) (lf 13134550210374361710628) (lf 3260741)) (node (lf 12282159251) (lf 4228358193) (lf 8523735143) (lf 3457393)) (node (lf 10846928735012546469894) (lf 7315497029) (lf 2056315) (lf 1867876)) (node (lf 7449468967) (lf 122610110881991) (lf 3383707) (lf 7449468967))) (node (node (lf 13892706439) (lf 136351858458792) (lf 13208337187768711561254) (lf 3342673)) (node (lf 1794203) (lf 14295801989) (lf 139654017433774) (lf 3277179)) (node (lf 26940786663461) (lf 5302181903) (lf 1711436586065690716) (lf 26940786663461)) (node (lf 3288719401) (lf 6241869851) (lf 3195163) (lf 3288719401)))) (node (node (node (lf 4630585349) (lf 12282388627) (lf 16980353237) (lf 3244331)) (node (lf 12013756563) (lf 4094074925) (lf 66527500738601) (lf 3244383)) (node (lf 29139809902597) (lf 14564253893) (lf 1859795) (lf 138549740404776)) (node (lf 483375) (lf 5839151123) (lf 141304358953199) (lf 483375))) (node (node (lf 2617434119) (lf 846776247694688404) (lf 1859683) (lf 3473719)) (node (lf 14295670933) (lf 8523341879) (lf 8389501005) (lf 3424615)) (node (lf 125906229502117) (lf 745549) (lf 25233924200) (lf 117661971955796)) (node (lf 12684992677) (lf 117112149942421) (lf 3195139) (lf 12684992677))) (node (node (lf 11342520455) (lf 9076653869361651925158) (lf 130307497435301) (lf 3227975)) (node (lf 14429642887) (lf 175926021685296) (lf 8523735087) (lf 3391859)) (node (lf 100617059377319) (lf 15906513101) (lf 8523833435) (lf 2080894)) (node (lf 11879702695) (lf 9076798002144061571222) (lf 3326217) (lf 11879702695))) (node (node (lf 114358739894408) (lf 8254890043) (lf 131407143297191) (lf 3424597)) (node (lf 103364428988556) (lf 1026937276964839556) (lf 1657385142991847472) (lf 3416479)) (node (lf 10920940888539839889416) (lf 14966989007) (lf 141304224653533) (lf 10920940888539839889416)) (node (lf 401449) (lf 14967087323) (lf 3178789) (lf 401449)))) (node (node (node (lf 10000343173) (lf 33538661834789) (lf 69825364451415) (lf 3457327)) (node (lf 3556941843) (lf 12685107381) (lf 128108608659625) (lf 3342687)) (node (lf 55528894341157) (lf 15637995657) (lf 17114800375) (lf 125356405981236)) (node (lf 1532079) (lf 14295916691) (lf 9445881521099734106334) (lf 1532079))) (node (node (lf 11208302727) (lf 1396149973036711974) (lf 15436906723) (lf 3277119)) (node (lf 3691175955) (lf 12819325111) (lf 13429788191944442740780) (lf 3309933)) (node (lf 1368103) (lf 1794253) (lf 136905775325369) (lf 136353669906516)) (node (lf 15906218125) (lf 990909030104334484) (lf 3293443) (lf 15906218125))) (node (node (lf 1122437) (lf 9076653868811560468630) (lf 1062975421309026468) (lf 3195211)) (node (lf 188437) (lf 55530505150469) (lf 13503584176538181550126) (lf 3408249)) (node (lf 127005875314855) (lf 15906480269) (lf 16980599003) (lf 138553901154406)) (node (lf 12819226791) (lf 14564384981) (lf 3211543) (lf 12819226791))) (node (node (lf 114361021595784) (lf 12819341499) (lf 9076843046387410583718) (lf 3359063)) (node (lf 120958896734348) (lf 1468220762757849094) (lf 1007667) (lf 3539325)) (node (lf 101716705222823) (lf 16040845519) (lf 1139548160517701820) (lf 101716705222823)) (node (lf 1466419) (lf 14698569883) (lf 3326245) (lf 1466419))))) (node (node (node (node (lf 155655) (lf 3691405331) (lf 1567303803656110156) (lf 3326247)) (node (lf 82814444134824463330082835) (lf 12550824091) (lf 66527500755045) (lf 3539287)) (node (lf 122056126677134) (lf 15503909063) (lf 2056439) (lf 3473791)) (node (lf 6789194545579406164104) (lf 1712335) (lf 69826438225983) (lf 6789194545579406164104))) (node (node (lf 13221666949) (lf 1387141674136010772) (lf 14967070935) (lf 3424565)) (node (lf 5704687637) (lf 16980091061) (lf 136904835899561) (lf 3391845)) (node (lf 99517413531813) (lf 1044953874766020804) (lf 17114783959) (lf 116560447045686)) (node (lf 7315267629) (lf 1744981) (lf 9408965512754617893054) (lf 7315267629))) (node (node (lf 13355901063) (lf 101717107957927) (lf 59930162274341) (lf 3547567)) (node (lf 47832446984211) (lf 17114325175) (lf 130307430383788) (lf 3375473)) (node (lf 56627600613383) (lf 6241787981) (lf 1153058410315055288) (lf 126458199326806)) (node (lf 7449485359) (lf 1540282755446358038) (lf 3449251) (lf 7449485359))) (node (node (lf 1679501) (lf 101717040857256) (lf 61029808136231) (lf 3178833)) (node (lf 155037179789339) (lf 15369609413) (lf 139654017630414) (lf 3539321)) (node (lf 1035923583082487942) (lf 7449747535) (lf 1144052860663316666) (lf 1035923583082487942)) (node (lf 8781505959783715618958) (lf 6376104027) (lf 3473689) (lf 8781505959783715618958)))) (node (node (node (lf 1089541) (lf 12550840499) (lf 16980353243) (lf 3522857)) (node (lf 14161191059) (lf 4094124085) (lf 66527500754985) (lf 3293533)) (node (lf 1351717) (lf 127008023044231) (lf 2056419) (lf 1376296)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 1720444884026638398) (lf 8560118009301034123400))) (node (node (lf 1543577607) (lf 846777897163571364) (lf 17114587351) (lf 3359031)) (node (lf 117110136283283) (lf 4228341815) (lf 8389501029) (lf 3539301)) (node (lf 125906229469349) (lf 1044953874766020744) (lf 16577650871) (lf 126456051843126)) (node (lf 11879686309) (lf 1531270608053633044) (lf 17249042680) (lf 11879686309))) (node (node (lf 2751537159) (lf 135802102669463) (lf 13134568226422339960868) (lf 3293509)) (node (lf 14429642899) (lf 516157) (lf 7449927759) (lf 3482023)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 8523849851) (lf 1884262)) (node (lf 4228243471) (lf 119311441649815) (lf 3178761) (lf 4228243471))) (node (node (lf 1433743) (lf 4228358203) (lf 13208364209916567142438) (lf 3277139)) (node (lf 14698111123) (lf 15369543813) (lf 7449976881) (lf 3342715)) (node (lf 22542605918217) (lf 7449862223) (lf 1711436586065690684) (lf 22542605918217)) (node (lf 401455) (lf 6376087635) (lf 3277083) (lf 401455)))) (node (node (node (lf 2483200005) (lf 12550824083) (lf 16980353229) (lf 3260715)) (node (lf 14161240211) (lf 8389107765) (lf 8121032745) (lf 3277151)) (node (lf 55528894308389) (lf 13356277897) (lf 1859763) (lf 139649252048936)) (node (lf 163831125229612) (lf 12470404365078758055954) (lf 141304358887647) (lf 163831125229612))) (node (node (lf 4764917767) (lf 846777897163456660) (lf 6913040483) (lf 3506487)) (node (lf 117110136283269) (lf 8523341871) (lf 8389500973) (lf 3457383)) (node (lf 125906229436549) (lf 745551) (lf 3080313) (lf 1736788)) (node (lf 11611185293) (lf 990910679573217476) (lf 3227907) (lf 11611185293))) (node (node (lf 1122439) (lf 9076653869361651925142) (lf 1062977070778040516) (lf 3293511)) (node (lf 14429905047) (lf 1613893) (lf 7449731119) (lf 3424627)) (node (lf 96218610196615) (lf 14832738501) (lf 8523833403) (lf 126459138850916)) (node (lf 12819243183) (lf 9076770979996205891734) (lf 3391763) (lf 12819243183))) (node (node (lf 936845489046913160) (lf 4228341811) (lf 9076870068535266394310) (lf 3473749)) (node (lf 120956615032972) (lf 1630279) (lf 1657384043480219696) (lf 3441021)) (node (lf 10920940892388331929608) (lf 16040730831) (lf 1153060609606910172) (lf 10920940892388331929608)) (node (lf 11879702697) (lf 16846135515) (lf 3195173) (lf 11879702697)))) (node (node (node (lf 11074084997) (lf 33538661720085) (lf 69825364418639) (lf 3522863)) (node (lf 5704425491) (lf 139100906021045) (lf 16712016103) (lf 3514795)) (node (lf 55528894275589) (lf 14564335813) (lf 16712130791) (lf 126455917625396)) (node (lf 12483674284) (lf 14698602707) (lf 9445881521099734106302) (lf 12483674284))) (node (node (lf 13355786375) (lf 1396149973036711958) (lf 1876069) (lf 3350935)) (node (lf 5838659603) (lf 140200551866551) (lf 139104127590605) (lf 3342701)) (node (lf 30239724216359) (lf 1794255) (lf 141303956054201) (lf 138552693194836)) (node (lf 8707709976289488437388) (lf 990910679573102740) (lf 3318163) (lf 8707709976289488437388))) (node (node (lf 11342520453) (lf 101717107974313) (lf 1062977070777794724) (lf 3244363)) (node (lf 1543675913) (lf 55531042021381) (lf 140203773452495) (lf 3424633)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 16980598971) (lf 139653412798566)) (node (lf 11745419407) (lf 136903762043093) (lf 3277079) (lf 11745419407))) (node (node (lf 1204243) (lf 12685107355) (lf 9076870068535266164902) (lf 3408215)) (node (lf 10403111055) (lf 1468229558850871302) (lf 811091) (lf 3359103)) (node (lf 101716168335497) (lf 16040714383) (lf 1153060608667254972) (lf 101716168335497)) (node (lf 3691421747) (lf 9224371956933029675162) (lf 3162407) (lf 3691421747))))) (node (node (node (node (lf 141838207991812) (lf 3959840787) (lf 1567320846287716428) (lf 3375401)) (node (lf 10134659219) (lf 16845856923) (lf 57731273498665) (lf 3178845)) (node (lf 122058542629014) (lf 14430036103) (lf 2023651) (lf 3506559)) (node (lf 8560118009301034123428) (lf 1712333) (lf 1720444884832075870) (lf 8560118009301034123428))) (node (node (lf 13221798021) (lf 101716973740181) (lf 17114587355) (lf 3473717)) (node (lf 46732801122309) (lf 16980091053) (lf 15638241449) (lf 3424613)) (node (lf 95119098552453) (lf 972891882010476680) (lf 17114783927) (lf 117659958689846)) (node (lf 4094009381) (lf 51132995510293) (lf 141304359002361) (lf 4094009381))) (node (node (lf 13356032135) (lf 105015777091751) (lf 13134568226422340206660) (lf 3178821)) (node (lf 47832446984199) (lf 17114325167) (lf 138554371571884) (lf 3408241)) (node (lf 56628540203047) (lf 7315529805) (lf 1121531562716496056) (lf 138552827412566)) (node (lf 4228243495) (lf 1540278906820018198) (lf 3514795) (lf 4228243495))) (node (node (lf 11610988677) (lf 136351858475188) (lf 13208364209916567371846) (lf 3244369)) (node (lf 1269907) (lf 13758931077) (lf 139654017630382) (lf 3187075)) (node (lf 1035927981531652230) (lf 6375989319) (lf 2072701) (lf 1035927981531652230)) (node (lf 1450033) (lf 6241869907) (lf 3490073) (lf 1450033)))) (node (node (node (lf 1409359877) (lf 12148170899) (lf 139103053717709) (lf 3162411)) (node (lf 10403111059) (lf 8389107771) (lf 8121032805) (lf 3342685)) (node (lf 29140078370853) (lf 1035945575865442438) (lf 2056403) (lf 125355600674856)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 14093884496544365527102) (lf 8560118009301034107016))) (node (node (lf 2617319431) (lf 846777897163571348) (lf 17114587343) (lf 3408183)) (node (lf 12147925125) (lf 8523341883) (lf 7315693645) (lf 3359079)) (node (lf 125905424130181) (lf 1044953874766004360) (lf 2039929) (lf 138550679928886)) (node (lf 12685025453) (lf 1531274456545656852) (lf 3162371) (lf 12685025453))) (node (node (lf 2751537157) (lf 100617327796375) (lf 130307766132933) (lf 3342661)) (node (lf 118209782145171) (lf 516145) (lf 7449927727) (lf 3539313)) (node (lf 10847144912192706764806) (lf 14027432133) (lf 8389615707) (lf 2031736)) (node (lf 7449600047) (lf 9076798002144061571270) (lf 3211529) (lf 7449600047))) (node (node (lf 1695887) (lf 4094124083) (lf 128108608413863) (lf 3375445)) (node (lf 14832328845) (lf 125908377247941) (lf 1657385143260479568) (lf 3375485)) (node (lf 10920688686960707141640) (lf 6375989263) (lf 1711436586065559612) (lf 10920688686960707141640)) (node (lf 3288703017) (lf 8255168603) (lf 3293467) (lf 3288703017)))) (node (node (node (lf 4630683653) (lf 837769598330101906) (lf 1135028616763703500) (lf 3309867)) (node (lf 7748434236364146507923) (lf 8389107757) (lf 136904835916005) (lf 3293535)) (node (lf 55528088969221) (lf 14564335815) (lf 1728691) (lf 100067638165556)) (node (lf 1433773) (lf 14430150867) (lf 141304358887615) (lf 1433773))) (node (node (lf 4765048839) (lf 1499191) (lf 194620404039779) (lf 3522871)) (node (lf 954862087049461892) (lf 69823216672815) (lf 68726792429645) (lf 3506535)) (node (lf 810742502202318980) (lf 181425459019852) (lf 25233924200) (lf 125358553464916)) (node (lf 15906218149) (lf 990910679573217428) (lf 3252619) (lf 15906218149))) (node (node (lf 11342520455) (lf 9076626847213796245654) (lf 1062977070778040484) (lf 3342663)) (node (lf 118209782145159) (lf 55531042086981) (lf 69826438291535) (lf 3252619)) (node (lf 127005338443943) (lf 15906480325) (lf 13946306041455445753914) (lf 136354743648356)) (node (lf 11879702671) (lf 9076798002144061472918) (lf 3490067) (lf 11879702671))) (node (node (lf 114361021612172) (lf 4228341787) (lf 9076870068535266394278) (lf 3490133)) (node (lf 120958896783508) (lf 56630687948871) (lf 1007715) (lf 3473789)) (node (lf 10920940892388331913224) (lf 14966972615) (lf 1153060609606910140) (lf 10920940892388331913224)) (node (lf 11879686313) (lf 16846151899) (lf 3227941) (lf 11879686313)))) (node (node (node (lf 13221568645) (lf 1387141674136125476) (lf 1576312102422495310) (lf 3309875)) (node (lf 46732801122323) (lf 16980091067) (lf 136904835915945) (lf 3309923)) (node (lf 10773132750418941878276) (lf 14027366537) (lf 16712130775) (lf 136351522422836)) (node (lf 1417261) (lf 14430134419) (lf 9445881521099733975230) (lf 1417261))) (node (node (lf 10134610055) (lf 1396146124410372118) (lf 59930162520133) (lf 3375425)) (node (lf 3691175943) (lf 17114325179) (lf 139104127590573) (lf 3260783)) (node (lf 56628003282983) (lf 14631420108) (lf 136904835801273) (lf 139652204838996)) (node (lf 1433647) (lf 1761367) (lf 3326211) (lf 1433647))) (node (node (lf 1384585) (lf 136901614297269) (lf 1892455) (lf 3260747)) (node (lf 188425) (lf 1459212463857246212) (lf 140203773452463) (lf 3449251)) (node (lf 127005875364007) (lf 1695823) (lf 17114816731) (lf 139654620758136)) (node (lf 16040452263) (lf 16711885015) (lf 3293463) (lf 16040452263))) (node (node (lf 1543675923) (lf 16845873339) (lf 9076870067985174806694) (lf 3424599)) (node (lf 12819062935) (lf 14430101703) (lf 811059) (lf 3383707)) (node (lf 128105521160359) (lf 8781650092566125265038) (lf 2089087) (lf 128105521160359)) (node (lf 3959857203) (lf 1810525) (lf 3211559) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9623b1c4890e59 0x8d2128c2510a16 0x96605781310542 0x8d23b2c20b04a9) (w 0x162a3b3c0af0256 0xe2c1e247698a9a 0x6cc0da80f28ed7 0x15ac27c83a88edb)) (q (w 0x1dc627c858a8edf 0x1a923b9c4a10651 0x1dde36387758de6 0x7f43bcc0a50441) (w 0x149421483ce8ef7 0x1dfe37f867a8efb 0x1bc23c0c6ff0c59 0x4f411d47838de6))) (q (q (w 0x184c0908195056e 0x16d42d885b70be6 0x11da3c2c0070b5e 0x16223c3c50b0a2a) (w 0x1dfc2f047898996 0x162c27d823c8f17 0x17142e387030c6a 0xf123c6c67f0d06)) (q (w 0x2ac005478f8a02 0xed41db80250f23 0x1e5628783b68f27 0x7f411e47978aea) (w 0x1e6e2ac85748f33 0x1bbc3cec6ff0df9 0x8cc0c0822e8f3f 0x39c05480f28f43)))) (q (q (q (w 0xf4428483d68f47 0x1e96126822e87a3 0x2d43d3c2eb0771 0x1eae2d3879a8f53) (w 0x1b623d6c43508cd 0x19ba3d7c6fd0dfe 0x1ece33d87b18dfe 0x196a3dac6f30c81)) (q (w 0x15642bc47b78dd2 0x172c36885028f73 0x1eee2d385408da3 0x1d443a7851d093a) (w 0x18923dec74d0ea6 0x122427947bf8dbe 0x1ad436686808f83 0x1f163c086208f87))) (q (q (w 0x9523e3c2c504a1 0x19c23e4c527058a 0xc1423d47cb8de6 0x1ed63da86228f9b) (w 0x19ca3e7c30507a9 0x13e42c347d18dbe 0xed23eac3c30fa7 0x15642bb47d785c6)) (q (w 0x1f6e10587c88fb3 0x1494216830707ad 0x1f76092819c87af 0x162a3efc30707a1) (w 0x1bfc31f47e18566 0x1f96242874a8fc7 0x8ea2f5c6e90bd5 0xef20e4c1cd0392))))) (q (q (q (q (w 0x18b411d41cd85c6 0x1fa60fe82228fcf 0x13ec0ff85870571 0x1fb637f86c48fd7) (w 0x19822dec5bd0bbd 0x65419b86170d32 0x1fbe0ac82568bbf 0x2a3f8c20f045d)) (q (w 0x170430c47f3860e 0x1bcc36d4619832a 0x1fde29a87f58c46 0x149c12a47f98fd2) (w 0x1ff627f844a8ff7 0xeda3ffc2a50af1 0x104419f48018826 0xd3c19648038816))) (q (q (w 0x6b40ce48058656 0x20263798622900f 0x202e33b869d0c51 0x203e1d6880d8446) (w 0x204635486cd0ce9 0xf52409c44b075a 0x2ac1de4815860e 0x8ba40bc2e30822)) (q (w 0x54c1284819854a 0x207615e819c9037 0xeea3f1c7e30df9 0x19da40fc2330a2e) (w 0x169c2a148218d3a 0x98c2a148238a36 0x209e255857c904b 0x1b6a414c6df0db9)))) (q (q (q (w 0x14d41d6882b8f96 0x1bfc357482d8716 0xeb2418c6a3105f 0x185c0ca48338a02) (w 0x1fb63f686fc8c2f 0x5740c648358b12 0x3b41fe48378942 0x1dc41e240ed8742)) (q (w 0x20ee29682569073 0x8fa40cc20b1031 0x188441ec5cb0c5a 0x1efc37a483f8442) (w 0x1e4a420c2210f7f 0x1b7c37a47939006 0xfd61fa85189087 0x104417180b10779))) (q (q (w 0xe641cd833f0016 0x10440e648458f26 0x211e1cc833f039b 0x8ea424c04b065d) (w 0x1bcc304484b8566 0x5c4427c623109b 0x4540f98491043e 0x214e1ab84c690a3)) (q (w 0x40c1bb83f90861 0xba422c41038216 0x158e2b1851887f3 0xf843c980b3108d) (w 0x211e28082208f27 0x19fa42ac10d02e1 0x215e381867f8dbe 0x15642cd48598786)))))) (q (q (q (q (q (w 0x1c0c36f863090b7 0x217636b85b48c63 0x131a42fc0070c26 0x218622a8459036e) (w 0x218e14e82a30339 0xcdc003885d0cb9 0x2196178886090bb 0x1972433c1fd043d)) (q (w 0x13dc22448698dae 0x21b6105823090d7 0xff22e5c5cb0fcd 0x11523f3c0eb081a) (w 0x12f422b486f897a 0x8542ae851890e3 0x21d6145822e90e7 0x8ea43bc4ff0475))) (q (q (w 0xa9c0ce487983fa 0x454225429f853e 0x41414082c890f7 0x17042df42818216) (w 0x16fe10780968593 0x63c22c81b110a5 0x1706131812d08ae 0x111a43ec55f0a31)) (q (w 0x19c435283a909fa 0x6cc0ce46a58b86 0x1d94118822f0576 0x2a4005487f8416) (w 0x220e10885189103 0x18d4442c69d0d05 0x222602d832e910f 0x2c3f8c0a90fe1)))) (q (q (q (w 0x2a440c488b8ece 0x223e08a8170911b 0x8440ce48918922 0x225605788189127) (w 0x21e244bc54d0ad5 0xa543bd48998566 0x227614a82209137 0x166a44fc38b0785)) (q (w 0xf2c2a048a18796 0xf742a048a38b46 0x229e1f08540914b 0x5ee0e9817b02c5) (w 0x8fa454c5610339 0x7f41e488ab910e 0x12d42b648ad8186 0x17a2458c295115f))) (q (q (w 0x10941e945e98b92 0x22d6256856a9167 0xeaa3e8c7d10de9 0x1bd433b856f09f2) (w 0x189431485c50b8e 0x16dc2da80068b8f 0x171433983aa8b6b 0x15bc11086f50a02)) (q (w 0x213433845b78b8e 0x189614a85b68b8b 0x1892339c0e9020d 0xd2c2b54625814a) (w 0x57c44982548cef 0x22de04c83ae909b 0x183245cc20b0459 0x172431b460d8b92))))) (q (q (q (q (w 0x22ee0ab819c8c6f 0x1fa245ec0e901f1 0x172431547e9814a 0x217e42f81948b93) (w 0x88245fc1331171 0x2942e3c4fb0b8e 0x652312c625052a 0x1f441d546138c26)) (q (w 0x13e42b548c18ad6 0x230e33786ef0756 0x231627d85011181 0xcda463c4f7088d) (w 0xa6c0ce465d8cba 0x1b3436548c98542 0x156445085408d97 0x232e07583fc9143))) (q (q (w 0x115a466c55f084e 0x5e419f819d0982 0x166c0b1855f0ac2 0x228c1e581db048e) (w 0x233e02385410a86 0x88a448c1f31121 0x8c11748d19066 0x23560d9822e91a7)) (q (w 0x85a46bc0a50445 0x97c45c40938126 0x236e074828891b3 0x115a46ec25f0ec9) (w 0xb541d648df897e 0x238e27d858a91c3 0x16bc00348e59096 0x98c44545af8b62)))) (q (q (q (w 0x170c33883aa8b63 0x8bc01188809117 0x82c12f88c911b2 0x239e3bf86209103) (w 0x1794474c6cd0c15 0x1e2e3c583c68bcb 0x8940ce828b1179 0x218408681b700ca)) (q (w 0xf1a45ec45908aa 0x2e41e448eb9156 0x23be16285a491db 0x23c6105825f0f91) (w 0x1672440c15f1101 0x13ec2c348f38ab2 0x23de0fe823e91eb 0x1e4a47cc2e508a9))) (q (q (w 0x151a3c9c0470602 0x140411f48fb87c2 0xbc422c48fd878e 0x18b433d88fc91ff) (w 0x16c233dc0c30c5b 0x15aa2d8c1571192 0x21f2480c5c30de2 0x15fc2d4487d8742)) (q (w 0x241614a856c9207 0x2112483c0e701ed 0x15ba422c04707c2 0x188c378822109f6) (w 0x7ec12a45c38b86 0xe6c10985188c47 0x2ac07380968de3 0x242e1cd82131213))))))) (q (q (q (q (q (q (w 0x882486c2bf0b49 0x1bfc303490f89f6 0xa1c14285189223 0xcdc3db8690850f) (w 0x9f613e82a88f6f 0x15840b182bd0b49 0x158448642a98336 0x158605c83c6857b)) (q (w 0xf1a486c67d078d 0x90e1218887910e 0x182c2b686cd0ded 0xa54428889109f6) (w 0x15343f0460b895a 0x12b4166856c8fc3 0x11541ad80749227 0x904489874b122b))) (q (q (w 0x1bfc34e86ef0c6a 0x30c44f862d0d06 0x1cd439487510e82 0x229c18b83130632) (w 0x10641bb8541067e 0x16742d1854b0abe 0x7740ed88f31146 0x5ec17a813b02c6)) (q (w 0x115c3a5417b808e 0x1bbc2b684ab095a 0x30c14a862d0dfe 0xbd439487410e32) (w 0x4ec2a585590ea2 0x1f163e282208c5b 0x1ca43a088ad0e31 0x4ec316859b0832)))) (q (q (q (w 0x5ec0bc882505ea 0x1474237847108e6 0xa54420856c8c5b 0x1d2c25681fd014a) (w 0x1ca438c87350ea2 0x10b42cd854b119e 0x18b418588a1114a 0x11bc28e817b104a)) (q (w 0x11520bdc47308e2 0x1d44305874b0982 0xcfc189870d0e32 0x157c45483770a82) (w 0x97c479859d0b46 0x5ec0ad815f048e 0x11c4237851d0276 0x11bc28e854308e6))) (q (q (w 0x97c2a1417b8ea6 0xdde424816e8617 0xef2316c35708ad 0x12ac278484185aa) (w 0x1f463e883a89093 0x23e244fc60d02e1 0x6742af833f0982 0x11c28e82a90b4a)) (q (w 0x1d4c239847108de 0xaa60af830102d2 0x4dc29e801d065d 0x11541a984c1109a) (w 0x109c19f82e508b2 0x5a4238846f0a3a 0x182c3a582a90602 0x4ec2d387510e32))))) (q (q (q (q (w 0xb1405c817b0ea6 0x1d4c05c88f10ea6 0x29442287349143 0x229616287529147) (w 0x88445e850111c1 0x1a7437986290ce2 0xaa2338c5e70bc6 0x1d4c172833f084e)) (q (w 0x7e403d42a98602 0x115403283870982 0x38c02582a910c2 0x1cd431283ff0ce2) (w 0x182c3a588a3108a 0x11c4237813b052a 0x1d4c0b485a70ea2 0x22840af830102f6))) (q (q (w 0x220438c42a9914a 0x42a154c0470552 0x19ec3a083cb079a 0x8842a386210dfe) (w 0xa540fe88a304ca 0x11bc17a851d0432 0x76c0ee87290602 0x169c3a882a902c6)) (q (w 0x5a409d817b0ea6 0x245443043cb808e 0x18d412089130e96 0xf1c27d86830d3a) (w 0x1cd4377838b11d6 0xc6418b83130dfe 0x1d04061867b0f26 0x11c423782f5060a)))) (q (q (q (w 0x58c0ee81d30e52 0x4ec2d387510552 0xf2c38c804702d2 0xdda0eec17b0ea6) (w 0x116422a810d06a6 0x21f4005431790c2 0xc5c17282ed067e 0x18d412089130e96)) (q (w 0x7ec27d86830d3a 0x181c1c588eb078e 0x1e4c37f87350dde 0x14743a080c30cf6) (w 0x11c4237804705ea 0xaa4394830103e6 0x1c6409d85a70ea2 0x7740bd87530796))) (q (q (w 0x228c41f41dd860a 0x1d4409d829503fa 0x1c340ad87290b4e 0x5ee0bd875303ba) (w 0x30c0bd85b10e31 0x1c340ad8729008e 0xc143a0830103ba 0x77627f844882f7)) (q (w 0x18ac35382a98446 0x1bec37a86450dbe 0xdde41a84f0862f 0xf2e23384f70b1d) (w 0x8b21e6c51508b5 0x6c42bb8511035a 0x22e401187a488df 0x1b403c44718416)))))) (q (q (q (q (q (w 0x16c626585868b1f 0x1c0a305c7ed09e5 0x10e423d462b8dbe 0x3ea338c51d092e) (w 0x210c353467b80c6 0x82c46988d88dff 0x1e961cf83d48f27 0xeaa41ac52d019e)) (q (w 0x151a3d9c76b0f66 0x1f0c1e3483f8946 0xde4275484588da 0x135c26c85de90fb) (w 0x228627e846a9103 0x151a451c43908ed 0x1b7c36448a5893a 0x1b2623486b309e2))) (q (q (w 0x11243bbc77709e1 0x1a7435b846a915b 0x119a341c68309fe 0x1a0c12148bd89ee) (w 0x1b7c3534243878e 0x1a9e40884468d07 0x1bf2315c62b0d65 0x1b3435a46fd8f62)) (q (w 0x1abe48886ae8d6b 0x1aa23d8c4ad0ad9 0x125c2a346a98d9a 0x1b40f248118a3a) (w 0x4ec17a847a919f 0x23860af825291a7 0x1b762b788430db9 0xf1a421c54d0a62)))) (q (q (q (w 0x1dfc36c48a19142 0x1ebe3d7853091e3 0x23e629888f10789 0x1ebc3b449118716) (w 0x245616a844a9227 0x20ae298882b0755 0x11ea0eac1d5100d 0x14541164807807a)) (q (w 0x2466291847a922f 0x1a48dc5150461 0x58412b42c98592 0x247e36384ee923b) (w 0x2072490c06d0215 0x4d4118481d8586 0x16740ef82529247 0x249629385590586))) (q (q (w 0x82c3b281db04ad 0x24a621a8468924f 0xcb2495c52b0ec9 0x2354118492d8612) (w 0x4ec155825091ab 0x24c626584f0925f 0x190a499c4c90b49 0xaac12946438c8a)) (q (w 0x24de21a846a926b 0x15ba43fc92710fd 0x1bc1bf49398a9a 0x82c49288629277) (w 0xec0208070927b 0x2506315858c927f 0x11d2359c6df0d65 0xe2c3d949438872))))) (q (q (q (q (w 0x251616a83248f67 0xb8419b88690c91 0x67415f859e90d3 0x14142d149479152) (w 0x6d409c45a18b42 0x148446e40218042 0x24e1428092836b 0xf5a142c5210615)) (q (w 0x15c41b430b81a6 0x168e12f879287af 0x11ba126c24d08e1 0x14ac42642a38546) (w 0x11c60fe87ea88df 0x1a2ddc5bb000d 0x16e400345b38b66 0x16e62ea8084800f))) (q (q (w 0x2122eac5d70109 0x183c0ca40858bb2 0x176630881948baf 0x7420cac6150329) (w 0x18740e8460f8c36 0x82630f820883a3 0xcda308c659066d 0x197c19b46158cb6)) (q (w 0x187633083368c37 0xe5219bc663066d 0x1a8421b43958cda 0x10de34f84368c3f) (w 0x140a32cc6d30a05 0x1bac2ab45038daa 0x155e37685568cb7 0x19622dcc6f30b71)))) (q (q (q (w 0x1b3430746598de6 0x140e36f85028c1f 0x17522f3c69d0bcd 0x191404245d58d3a) (w 0x74632281d0810b 0x175a2fec6e70bf9 0x1b9c30845d78dce 0x17d637485f48c23)) (q (w 0x17622d9c6e90b65 0x1ba430a45d98dd2 0x174636b85d08c2b 0x18022fbc6d70bed) (w 0x1b5c32446018dae 0x192636b86528c8b 0x192a329c6c10d7d 0x1b04003464b8d82))) (q (q (w 0x6563608194800f 0x17ba30dc6c10c35 0x1a6432645ef8d32 0x195634c86548c9b) (w 0x1a3232fc6990cd1 0x1a6434b46618d32 0x16ee34c85ba8cc7 0x17ea30ec6990c39)) (q (w 0x18f42f845fb8c7a 0x181631e86048be3 0x9422e9c63d0ba5 0x12942e0446f88de) (w 0x18f627f82228b83 0x87a154c1150551 0x217a334c1150ffa 0x44c336c20103fe)))))))) (q (q (q (q (q (q (q (w 0x4e2346c2250442 0x1a5e11888d5003a 0x19a640487750cd1 0x172434181dd043d) (w 0x12b42b686fb0dea 0x11ea341c1150922 0x1a760ad86998a56 0x1c2434fc6370479)) (q (w 0x1afe0dc85788d43 0xd5c28786c1898a 0x14cc3fa82208d9b 0x8c236ac1fd0da7) (w 0x1fea36bc12d041e 0x4ac11846df903a 0x15d2374c20b0dcf 0x1e343b546c18d82))) (q (q (w 0x1bb635484488dd7 0x87c27b86f38c4e 0x12b408a84910d06 0x1fae16a83ba8f27) (w 0x1a0e34184fb0f25 0x152c23f84c90b11 0x7ec11e47938a1a 0x112427b856a8ffb)) (q (w 0x217241bc7750f06 0x13121c7c38f071a 0x237620a884d836e 0x20243e588330441) (w 0x16de2e385b69067 0x171e09f814510bd 0x16d24a4c5590b3d 0x50c234494b8176)))) (q (q (q (w 0x15ea4a6c4350996 0x19411984c50a22 0x253e07d802100c6 0x24a24a8c50f07a9) (w 0x177406449538286 0x83446d45dd800e 0x255e101885e92ab 0x156c212839d0fcd)) (q (w 0xe7c06680968fcf 0x2a4073820f012f 0x187435d84ba92b3 0x256e102823c8d77) (w 0x23a4370495d8176 0x1d5a4b0c53912bf 0x25223abc4950922 0x25224b1c525085a))) (q (q (w 0xffc41349658a4a 0x25a61ac84c492cf 0x216a4b5c5010479 0xf6c1db496d8832) (w 0x25c621683ce92df 0x10d44b9c14308d5 0xc9e181832692eb 0x25de20980b3076d)) (q (w 0x1df24bcc3590af1 0x103c3eb477d85fe 0x10d426584668faf 0x25f622284f492f7) (w 0x8fa4bfc4fb0475 0x16c03d49818282 0x18c038498380c2 0xdb4277498580d2))))) (q (q (q (q (w 0x252e05f894a930f 0x1f7a4c4c4cb09dd 0x15343d847df81a6 0x205606988149317) (w 0x16924c6c5510add 0x7142c4498f8a4a 0x82c13449918386 0x19924c9c2350466)) (q (w 0xc141e746658c22 0xb2432749958a52 0xf4a4cbc01705be 0x233a4ccc39707b6) (w 0xb144a448cf8582 0x267627f846a9337 0x267e25b82d70d49 0x15aa4d0c28f1319))) (q (q (w 0x268e25b8343118e 0x24a24d2c03508d5 0x1b824d3c1c50382 0x14dc22489a98d52) (w 0xdb423349ab886a 0x269601989a4935b 0x26be1a4834d0899 0x26c611985110af1)) (q (w 0x26ce15785550b15 0x11d24dac34d088d 0x10d44d249b7860a 0x26ee25585749373) (w 0x2a463c8c70ad9 0x57c12d49bd804e 0x270600a8172937f 0x270e08b804f02ed)))) (q (q (q (w 0x27161cb83db0f9d 0x5da4e3c16d047d 0x25840bb49c98bca 0x272e155858a92c3) (w 0xf424e6c0d504b5 0xd1c35249cf8832 0xbd44e746a58686 0x27462aa8588939f)) (q (w 0x274e29b86b50dc1 0x1dbe1a183470edd 0x185a4eac29710bd 0x264a0f4c1e903de) (w 0xae24ebc0b3054a 0x14342d249d98c76 0xc1c06b83d493b7 0xe341d449dd8a5a))) (q (q (w 0x27862ae857a93bf 0xd0c2b586ff088d 0xda423549e3896e 0x50c21a848712a6) (w 0xf6c1cb899493cb 0x279e2648586932b 0x97c45c85a30271 0x166c286847493d3)) (q (w 0x27b631b86b893d7 0x23922e5c5cb0c0d 0xf741db48e58f3a 0x1c242c649ef872e) (w 0x27ce264858c93e3 0x1f624fac0d50f91 0x82c4fa49f78b4e 0x27ee25884ee93f3)))))) (q (q (q (q (q (w 0x27f605c82f507b1 0x27fe1ec851308f5 0xcfa500c775088d 0x840794a0385fe) (w 0xd0c22340218466 0x281e056800a940b 0xcba3d4c3970f51 0xf3a504c38705ce)) (q (w 0xcb2505c2ff0856 0xe141964a0d80aa 0x2014179832a941f 0x11d40ef81629423) (w 0x16c5044a1388f6 0x28561b9832c9413 0x285e196801f0649 0xee250cc2f30649))) (q (q (w 0x7842744a1b815a 0x287e4b2885b143b 0x9024bcc97913ed 0x15342c34a2193da) (w 0x97c49e89e89447 0x238616088e093d3 0x289605988c9045d 0x27a42bb81b711b1)) (q (w 0x97c2d38559127a 0x27a61ba84ea927b 0xea2513c03705f5 0x13e4355c6ab1042) (w 0xd0c25b89e3088e 0xac40a3823a896f 0x28a60a4823e93c7 0x185c30985bb1296)))) (q (q (q (w 0xd941b084669457 0x28be0a98252945b 0xeba518c423079d 0x14c2519c2dd0146) (w 0x5ec23b48299052 0x15fc51ac47502f7 0xba409c4a378a36 0x28ee32c87009473)) (q (w 0xdda078c0f100e5 0x20aa1bbc4ad0a9a 0x149c4794a3d8716 0x290620c83c2947f) (w 0x13ba227c44f0d81 0x2472521c6810d96 0x12ac22e491d8a56 0x201e01d8806948b))) (q (q (w 0x15c2523c4cb0b19 0xbac51c46ff8dfe 0x292648d84589473 0x292e2d7864705c1) (w 0x150a526c4bf0af5 0x1b642984a4f8a3a 0x125c21c845494a3 0x1b40e9807094a7)) (q (w 0x295e1cb83d494ab 0x28e61f08a390779 0x59252cc1610ce1 0x125c2a14a5b8086) (w 0x13442c34a5d8a3a 0x29863e1846a94bf 0xed23f6c7ed09dd 0xf7c2a34a63872e))))) (q (q (q (q (w 0x2522533c4a314cb 0xf7c4524a698a36 0x29ae0e98164914b 0xeb2536c62b0b11) (w 0xa8445f46a78d4e 0x29be0688256917f 0x29c621a84830891 0x255a539c10101e9)) (q (w 0x90411e895d028e 0xf941f683aa92af 0x29d606183c687db 0x14c253bc8f10a69) (w 0x1e0436c4a799352 0x29f611e853514f7 0x88253fc4390a31 0xa543414a8183fa))) (q (q (w 0xed401283b69507 0x2a1e3e583a8950b 0x8ca544c80b0441 0x1dfc52843cd879a) (w 0x2c417583bc94a3 0x14cc4d484469517 0x29de53b83c69353 0x148c26e830108e9)) (q (w 0x2a3e0968234951b 0x14ca548c529136d 0x2a1c36d4a938926 0xba41dc4a878a6a) (w 0x2a5e29483d4952b 0xeea3e7c5290f9d 0x294453a4a9988a6 0x2a6e182832a94a3)))) (q (q (q (w 0x29d254ec4130af5 0x285c50c4a9f8efe 0x1a7e34f86849433 0x1172550c43907f1) (w 0x227c3564aa385d2 0x2a962e486ac913f 0x2a9e28f83dd07a5 0x2aa636886210441)) (q (w 0x1502534c5a714d1 0x2ab624e8aab8a3a 0x2abe182849d1009 0x1622558c4a30a81) (w 0x125c5554ab38566 0x2a7e54f86a29557 0x2ad61e7804507a5 0x2ad255bc3570989))) (q (q (w 0x2ad628f839707ba 0xf441b9839d067d 0xf7c196880507aa 0x2ae601d80430a3e) (w 0x11ea55dc0d307b1 0x130409b4ab99572 0x2af6159823c8983 0x2941d64abf83fa)) (q (w 0x166c50e859e9583 0x1f5a50ec51b0b37 0x29f2561c39707b6 0x143c2bc4a7d89f6) (w 0x2b1e21587de958b 0xc2421c815d1231 0x2b262558a9c9233 0x131a565c39b076d))))))) (q (q (q (q (q (q (w 0xe6c54a4acd8376 0x2b4621c8458959f 0xb4a544ca890759 0x19407c4ad38566) (w 0x22be14b88ae95ab 0x151a56bc0c3157d 0x7cc2794ad9893e 0x2b7614a857095b7)) (q (w 0x27c256fc21904c9 0x2ae450949f18c6e 0x2ae624e83050a3e 0x14ec1174ae18872) (w 0x280433e453b8a16 0x2b8e086845c9403 0x62a572c3010659 0xba45314ae782ba))) (q (q (w 0x22ce1ce88b294c7 0xb4a574c15b0315 0x12ac27a4aeb83e6 0xb1412d4aed8af6) (w 0x23be29388ee95df 0x95a2a2c5a70a89 0x18040a84af182b6 0x2bd606d822095e7)) (q (w 0x8ba577c52715dd 0x4b44364af784ba 0x1740c5486d84ba 0x1e3c11f4af98942) (w 0x255615f895495f7 0x8b257ec1d909d5 0x94a57fc12d041a 0xe2c53b4b018a56)))) (q (q (q (w 0xd341f2833694ef 0x271629489c49607 0x4da441c52b1105 0x72c0a54b05804e) (w 0x1a72583c46708d6 0x12b44d44b098872 0x24ee1c2893a9353 0x27860ce829f13c1)) (q (w 0x2c2e04f80a70591 0xaec4318a4d0339 0x207451f4a4d8582 0x6e413d819c947f) (w 0x85a586c5790aea 0x88210bc08b044e 0xe7451842278cda 0xa642b7466d8a4a))) (q (q (w 0x2c2624d8b089463 0x17dc06389810241 0x2c3e30b86130b76 0x13a2588c1a90ae1) (w 0x87a589c1e306fa 0x1e0c40482991622 0x8fc01b83c69623 0x1b9436c86370efe)) (q (w 0xd8417e4b15818e 0x2c662488448962f 0x140e28187030b15 0xf2258dc3e1076d) (w 0xffc4214b1d85ea 0x2d43734b1f8776 0x1fbe06b87ee8dcf 0x23823d4c3db0f51))))) (q (q (q (q (w 0xb0412848e18a56 0x106447c4b2182a6 0x57c45148f98b4a 0x1f4e3e983c49147) (w 0x2c8e29b8a7b047d 0x2a52134c16904d1 0x26da592c39707b6 0x147445249b78872)) (q (w 0x25064a08468914b 0x2c9e15986310b11 0x14ca594c2e90775 0xbd42b04b2b892a) (w 0x2cb61a9832e8ac3 0x151a597c35308a9 0x209a598c52104c2 0x6ec26248278516))) (q (q (w 0x12a42a14b3386b6 0x210259ac52104c2 0x1fdc10f48418132 0x2ce60fa858e966f) (w 0x236a451c52b1145 0x202c1d54b3b8422 0x104c1cb896e967b 0x2cfe31585b092df)) (q (w 0x2a9a566c35b1599 0x146c2a24aa7872e 0x298e1ed8a628a8b 0x24da5a0c25d0dd1) (w 0x12144dc4937890a 0x2abe1ef8aae9373 0x1fba53fc51d14fd 0x122c4a647ef8a5a)))) (q (q (q (w 0x25ee241897a929b 0x25e24d5c4851355 0x149450f49798ab2 0x26a624789a8943f) (w 0x12da3c9c5050f25 0x141c23e44b78806 0x121c4a9447988f2 0x254e2d3897888fb)) (q (w 0x1a924bcc403133d 0xd144d146a5868a 0x1dbe201876e9347 0x2d0e19580251421) (w 0x2d1624684930ea9 0x1fe23d2c0870f49 0x10d443d4b47822a 0x26c42878a9890f7))) (q (q (w 0xa9420985790afa 0x2adc1dd4a998166 0x26c42be850f036e 0x104c05982a50ffe) (w 0x15f459980fa9693 0x14dc41986da9667 0x1fc4d2885e9697 0x88c10f81c304da)) (q (w 0x172443c823f02e2 0x50c0fe86370c1a 0x5c40d1821e969b 0x7f430685c9169a) (w 0x172c0b841a38286 0x50c24389a7039e 0x1fc2dd45cb88fa 0x112c11f8017134a)))))) (q (q (q (q (q (w 0x20243ba87810446 0x10d40fe86090c0e 0x2d360a18487022a 0x17240d1800f0445) (w 0x13b422441a383fa 0x5c40d1c1a30d5a 0x121c30b8b4d02e6 0x7f42e584350286)) (q (w 0x11f22e5c47d022a 0x121c0b981710346 0x184a0d1c4350286 0x4741114b4d8962) (w 0x14841308542969f 0x202e405822496a3 0x15dc1ff828b0756 0x10343ff4b538aea))) (q (q (w 0x1dfc57d4b558ab6 0x2f41e34afb8f02 0x2a942254b578726 0x149c4cd4b598446) (w 0x16ec26986169337 0x13ec10081ff0b0e 0x2d6e25884450446 0x8ee136826f0475)) (q (w 0x70c43bc87708d1 0x11f438641c3838a 0x38a5aec7290e9a 0x2f41e24b5f8186) (w 0x2d8e17b885c96c3 0x2d963b583c3017a 0x2d9e30a86910841 0x281a5b4c4af088d)))) (q (q (q (w 0x10041d440b5816a 0xb245258a07866e 0x314102823e96d7 0x100c33b83a896db) (w 0x275233bc7830f96 0xeac1d4856f002e 0x48a4eac7830f96 0x2bec36c4b6f8342)) (q (w 0x11e2549c0c31526 0x164428c4b7189be 0x137c2d245938b26 0x21ae43587b096e7) (w 0x216a37fc6ff14e1 0x13e452f4b758b4e 0x2dde3ba82a894bf 0x14dc37286db0b92))) (q (q (w 0x2bda5bdc0a516f3 0x1b7429a4af78416 0x2df614b856e8dbb 0x177a305c60b0b19) (w 0x112c224834b0962 0x154c20d858696ff 0x2e0e53e85889703 0xeb25c2c65705f9)) (q (w 0x10742ef42d985b2 0x190c1694b878836 0x7fc3bc4b898df6 0x2e2e28983ba8ef3) (w 0x2e362dd86030299 0x2a863a18aa10e89 0x52a4dbc499136d 0x11da5c7c5bb0c06))))) (q (q (q (q (w 0x2e4621c815b0936 0x157412b81530339 0x17325c9c5050a22 0x17e22e6c0510b5e) (w 0x1cc25cac1210b76 0x2e5e5a885430a36 0x52e30986010295 0x16325ccc51b16e9)) (q (w 0x14743ae4b9b883a 0x13fc2344b9d8a36 0x2e7e31b882f047e 0x88a5d0c6e50db2) (w 0x740c34ba3822a 0x128423b4ba5831a 0x3ea5d3c5150a16 0x11e25d4c1bb0372))) (q (q (w 0x1a1c2024bab9176 0x545ca4bad8c22 0x13ba5cac21f0442 0x1e74268858706c6) (w 0x2ebe37086cb0db2 0x22e24ecc19513b1 0xc3423d4bb184ba 0x224a5d9c52902ba)) (q (w 0x94412a889382a6 0x1b7a5dac2610a42 0x169236fc2511126 0x14ac5784893903a) (w 0x1b9e12e86e695e3 0x2ede0fe80c30479 0x5da5dcc52b1721 0x192417e4bbb822a)))) (q (q (q (w 0x257c0ba4bbd8cba 0x50c43c495f8a6e 0x2f062a68788977f 0x38a5e1c4cb06ed) (w 0x19941c14bc5814a 0x2f1e2f480e28ccb 0x177a533c51f14cd 0x50c5494bc9896a)) (q (w 0x2f2e0a181749527 0x296e1298a5b04a9 0x88244fc89f0891 0x148c2ce48f591ea) (w 0x2f3e17a8478979b 0x2e125e8c0c315f5 0xbd44764b858592 0x11fe295847f04b6))) (q (q (w 0x23b622b8b0508a9 0x58a582c0c50789 0x22400541638086 0x18dc4724089804a) (w 0x8b2472c6e50db2 0x25ac53a4bd383f6 0x1b9431b80c317ab 0xeea5ebc6d90efe)) (q (w 0x82c1294915922a 0x2f6e1e0824097b3 0x6ac2244bdd926e 0x1ed416941ab834e) (w 0x2f0e2418bc28f6b 0x2f7e0ff82010b8d 0x18dc0a1899d1095 0x267636c882f0dca))))))))) (q (q (q (q (q (q (q (q (w 0x228617c80c71141 0x184a5f0c16903f1 0x2f9608f8be38bee 0x2f9e2a784010ad5) (w 0x18dc0a18bdd1525 0x2a4e36c882f0dca 0x2674472863717b5 0x23960a182b30dca)) (q (w 0x24a2361c6190d85 0x267644786af8d5e 0x45453888310b95 0x12b434182990522) (w 0x2f6e2a6856c9063 0x88411e807f1729 0x1ec40a481fd177e 0x153414a8899115e))) (q (q (w 0x1e0c38485c90c6e 0x2e561598bc10e02 0x2f0a5eec10d031d 0x28043b54be983e6) (w 0x13c416587889403 0x1e0c36287050f62 0x12b4358882f0d6a 0x177a5f5c54d0996)) (q (w 0x1a825f6c4b1095e 0x30c3f0878d0f1e 0x21642d846a18566 0x1f8608a821e8f1b) (w 0xb4a42ccb890f61 0x28aa3f1cbc10fc6 0x184a5c4c0a10136 0x8c09b4bef9296)))) (q (q (q (w 0x2fce145822097e3 0x277a5fac1ff043d 0x7bc0bb4bf78802 0x32c48441ef8222) (w 0x38a484c39b0426 0x112a5fcc0bd013a 0x24da5fdc11705ba 0x2d2a5fec14505f2)) (q (w 0xabc4e84b4b814a 0xd8452f83c297ff 0x26de29489b694bf 0x300630981410b69) (w 0x15aa601c1f309e9 0xb22602c54f07ca 0x15b2603c0bd0182 0x1d92604c5510522))) (q (q (w 0x15342d84c0b84ba 0xa5c0f882d2981b 0x304616a882c981f 0x1eca609c5ad0b39) (w 0x1a2c2034c158186 0x17440284c178c36 0xc42da4c198cba 0xc401788fc9837)) (q (w 0x39260ec0c311fb 0x17642ff427784ee 0x30861a284f4983f 0x12cc2b5834509dd) (w 0x1b8436586db0f06 0x309625684ee9847 0x168260fcc1f0299 0xabc30b4c278b5a))))) (q (q (q (q (w 0x22f43c44c29856a 0x30b64dc8a769857 0x1a3233bc38b0ced 0xcda617c225021e) (w 0xc5422e4c3186d2 0x4ec120431b8636 0x30d627b84689867 0x16d261bc4cb0b62)) (q (w 0x5ac43c4c39818e 0x524450416b85a6 0x71c0e784689143 0xbf41b484f29877) (w 0x3042d98651162e 0xe2c3b583c3017a 0x30fe36c877f187b 0x310602680c101c5))) (q (q (w 0xdc0ba4c438592 0x311e17e8c458062 0xcdc3288c07078e 0xd8c27946158c2a) (w 0xfb430a8c4986da 0x30fa61ecc3d0c2b 0x185429b86e10d96 0xd2436c877f0c1a)) (q (w 0x1f2c1c583ab075a 0x7cc37086cb0db6 0xeb416e85370dca 0x14dc36d87cb0716) (w 0xeb41a48c3c8c2b 0xf1a61ec38b0756 0x3840ba4c3f86ce 0x2c0c52583a89897)))) (q (q (q (w 0x11943e084f1068e 0x312417c82c91896 0xe2c06d876b078e 0x1b6c3e586e50c1a) (w 0x27405186d90efe 0x14dc37086cb03e6 0xb2417c83c69897 0xf944ef4c4d980e)) (q (w 0x277e327833705c2 0xbe40ba802d14ed 0x14dc372860d028a 0x31466148b9a989f) (w 0x82413a826f05a5 0xea4581844698a7 0xd9c1f7865d05ae 0xe2c06d876b078e))) (q (q (w 0x1dfc36d87750f96 0x314c36885370db2 0xe2c62685bb0b6a 0x1b643bf86e50c86) (w 0x313c04e80a30a6e 0x26d41d44c4f886a 0xb8450349b585ae 0xfa43684a078c9e)) (q (w 0x1a3c629840718ab 0x315e3bf8c4d0b76 0xf1c1f68367182d 0x190c62b80bd0ed6) (w 0xd2410c877f0dca 0xe2c1d682dd0756 0x2ff421a86db0f96 0x315e29b86d9105e)))))) (q (q (q (q (q (w 0xcdc5b282f71359 0x20bc3bf838b189a 0x177c25c89aa935b 0x220262cc13f02da) (w 0x316449481710222 0x20bc2a686d1040e 0xf1c1b38b67086a 0x26b405e8bf90ed6)) (q (w 0x18342f4838b0802 0x2ff421a877f0dca 0x315c29b86d9105e 0xeb416e83ab0692) (w 0x14dc36d87cb0716 0x26b617c8c2c840f 0x1b9430682071879 0x1b8436586d90efe))) (q (q (w 0x1f2c1c583ad05ba 0x81e0f985370db6 0xfb45fcc68f080d 0x1dfc1e383c3180e) (w 0xeac1d683490db2 0x30b636d87cb0716 0x1c3261ec335080d 0x7cc6274207840e)) (q (w 0xf1a627c2070432 0x311660382c9188a 0x1dac1e38367188d 0x311432b80db0716) (w 0x1dfc372860d0716 0x27405185370db2 0x10042a786dc98af 0x313c0f98c5698b3)))) (q (q (q (w 0x2172103c70d040e 0x30745de814316da 0x2d7c1f6834905ba 0x17a431b83ab075a) (w 0xd9c36d87cb0dca 0x30c3b5838b14ea 0x313e29b86d90efe 0x2d3430981111355)) (q (w 0x2a4c2da82ad0562 0x2a4e36c882f17fa 0x27405183671709 0x904167817498af) (w 0x2a4c62b8141009a 0x18dc62780a3013a 0xe2c53a86e50c1a 0x1b643bf80c30ed6))) (q (q (w 0x307460c4a938a6e 0x2d7c1f6834905ba 0x29d41b383ab075a 0x313e061876b0716) (w 0x81e1038a930e19 0x542549c2750411 0x7060b981770382 0x30b434383670c21)) (q (w 0xeb41a483ed080e 0x1b6c3e5838b0756 0xf1c01b8172985b 0x292a62bc0c1009a) (w 0xd240608c5b817a 0x317e09d847a98bb 0x31862bd854b0b0d 0x318e00c81f302ed))))) (q (q (q (q (w 0x15442b64c658026 0xeb46328c5c98cf 0x1f2c372860d0756 0x244429b838b0db6) (w 0x5d40c8815098d3 0x312c0e08b6f0246 0x16cc2dd85ff0bf2 0x31a405180dd0323)) (q (w 0x1b9430682070432 0x244406080bd0186 0x183463141c18a6e 0x31041a48c5b0026) (w 0x1b942f48207075a 0x1b6c3e5838b0756 0x13c4344c4b8a6e 0x312c1e380e306ce))) (q (q (w 0xeac1d683ed0692 0x1b942f482070716 0x1b643bf86db0f96 0x642625c1c10a6e) (w 0x30c06080a3013a 0x14dc10c86e50c1a 0x6461038c4b01ba 0x31141648b6f18ad)) (q (w 0x11942c44c458bf6 0x7a416781730aaa 0xb4a62bc5f916de 0x48c36881a70b06) (w 0x5d40bb8c5308c6 0x16ec5c285f918ae 0x311a2c1c3670f3a 0xd9c2c182f903e6)))) (q (q (q (w 0x1dfc6228657078e 0x5045c2458381c2 0x18dc15988e50482 0x108419989de91cb) (w 0x274321858293bf 0x1b64372860d0146 0x1f2c4ef838b0a6e 0x1a6c1e383670db6)) (q (w 0x1dfc051809d188a 0x14dc372860d0db2 0x239437245838716 0x1b643bf83c706ce) (w 0x160c4ef838b0a6e 0x1a6c0e083c706ce 0x28c04e8191188a 0x183436c877f1896))) (q (q (w 0x1f2c10c82070dca 0x6461c585370db6 0x5ce0b98b6f02e9 0x1c320e0c3491495) (w 0x4c43441918322 0x81e1e380e306ce 0xeb41a4876b07da 0x9022c1c38b0756)) (q (w 0x223a472cb8308ca 0x7a41048b8108ca 0x1f2439141e99366 0x2dbe2e3889093bf) (w 0x45411281ff0526 0x31144ef8716988b 0x10d436881fb03d2 0x101c19a83e9170a))))))) (q (q (q (q (q (q (w 0x8920f4c5bb0f3a 0x15a65bd81150ad2 0x7a42008b650c29 0x30c05c85c90c1a) (w 0xeac1d683490182 0x310c34786db0f96 0x1b643bf838b0786 0x1b942f48911017a)) (q (w 0xeb44888c5d0a6e 0x1b6c3e5838b0756 0xe2c1d68c650a6e 0x1b6c3e586e50c1a) (w 0x244413580db0a6e 0x14da0f4c52f0322 0x316c1034615985a 0x1c624efcc410efe))) (q (q (w 0xeac37285c90ad2 0x1f2c0f486150716 0x15a60c885370db6 0xeb41a483ed13bd) (w 0x17a42b4838b0756 0x1b6436d87cb0dca 0x1c620f4c1e90a6e 0x16ec1044569814a)) (q (w 0x153433b83368413 0x15a230ac41b083a 0xeb20c8c1e90322 0x1f2c1c580a318c6) (w 0x14dc372860d0db6 0x8920c8c191009e 0x30c20f4c2930236 0x30a42c5858d07d2)))) (q (q (q (w 0x7a460389df8b76 0x2f41a480a505ba 0x6443864b7b8182 0x38c01880509863) (w 0x174e2e98c07078e 0x148c26f82c711e5 0x42c58985a49887 0xbf423086d0988b)) (q (w 0x1e7419a83e91702 0x27ce4f98478988f 0x277a625c28f18cd 0x2bcc30949df8592) (w 0x314e13986d095e7 0x24be61b892f148d 0x95262bc16108f5 0x316e282854b1396))) (q (q (w 0x5da4e0c00f1381 0x13ba007c00f002a 0x8921b0c36106d2 0x5da62ec10f0526) (w 0xda460b4c63834a 0x31962c5858d0aa6 0x1e12633c4d30b19 0x1e1608a81fd021e)) (q (w 0x1872024c0690091 0x238c2c38a9306d2 0x9b42c54a9389f6 0x192c1704c698aaa) (w 0x192e1a484070d16 0x1972345c52704b5 0x2fd2635c4030802 0xcc461e4bf58522))))) (q (q (q (q (w 0xeac0e083ac987b 0xfa413985568383 0x305c1a68c2084e7 0x1b421f4cc4907ca) (w 0x3142ea421b8436 0x30860a1846c8bab 0x1936170864d0bf1 0x256a636c50d08a9)) (q (w 0x12fc09b495b818a 0x31c610186d098df 0x48a629c20318a5 0x15446384c738352) (w 0x31d6068825098e3 0x185a63bc36716cd 0x5a40c84c798562 0xd8c1b68c248323))) (q (q (w 0xd6c5d484c4984b 0xa941adc0fb0af6 0x313419b4ba98ab2 0xeac1d4809d05ae) (w 0x1eb263dc38b1466 0x2d9c1b3836d13a6 0x31f61c583a905ae 0xf1a63fc36d0f59)) (q (w 0x8742b84c8185ea 0x20ae052882a843b 0x261a641c1fd1629 0x12b46028b6706c6) (w 0x32166418b0a930f 0x108236fc2c50dbd 0x1122643c3310666 0xb1c0ce4c89886a)))) (q (q (q (w 0x1c7404e8c4c9917 0xe2c642471d8716 0x32360308028990b 0x1cba647c4450241) (w 0x29f2648c71715ba 0x29f633b8571059a 0x29f2649c031078d 0x1f2c1d4834b0f06)) (q (w 0x129c5244a7d8716 0x13ec10f4a49825a 0x325e12e8c30992b 0x90401b89571709) (w 0x186430f4957859a 0x1964158843f08c6 0x206040895b16da 0x255a21fc0c314f9))) (q (q (w 0x2d9c1f78c5916fa 0x32664c382e094fb 0xd9c1e38c070c9e 0x1b643bf878316ce) (w 0xea400b86e10d96 0xe2c29886db0f96 0x4b41e64c9b947a 0x12ac14584ad0e56)) (q (w 0x26464d8c0518b2 0xea416a8783147a 0xe2c29886db0f96 0x191c64c43cd9862) (w 0xf1c03f80c70b5e 0x1b643bf878306ce 0xea400b86e10d96 0xe2c29886db0f96)))))) (q (q (q (q (q (w 0x2044ab4647947a 0x31645be80c3078e 0x191c5b383ef180a 0x1dfc3728637079a) (w 0x1f2c1d480170db2 0x1e0c4d08a3d0716 0x1162040c5310db6 0xa2c1e6c2330a2a)) (q (w 0x15c4385812d094e 0xb5c1a5843f0e56 0x28f404c81910102 0x1f2c1d482d50f06) (w 0x2061c585310db6 0x1d424abc49b15a1 0x126c39640818102 0xd9c1b6845d08ce))) (q (q (w 0x4342228b670e56 0x316427d84f7043e 0x324414a84ab0ade 0x17240c8870b0e2e) (w 0x1b6441787830dca 0x1b6c3e583a905aa 0x1c2e1c580810a62 0x27453a80c314f9)) (q (w 0xeac1d480170c8e 0x1c2c3c1838b0f96 0x1b643bf86e50c6e 0x3242323c5310db6) (w 0x1e0c323834b087e 0x14c436d87cb0752 0x185a21fc38b0102 0x1c82323c28d0526)))) (q (q (q (w 0x1f2c1d5843f014a 0xe2c04085310db6 0x31f43e4875c8103 0x301c578864f05c2) (w 0x2d9c1b383c70172 0xea400b86d90efe 0xe2c29886db0f96 0x20464b820b147a)) (q (w 0x224c26484ee887f 0x149c1458235024a 0x19dc3ac85710a96 0x10fc16b83430696) (w 0x26420c8c3110da 0x1b843658783147a 0x14c436d87cb0752 0xd0e0408c970716))) (q (q (w 0x1b6c3c188750add 0x28f404c8c970a62 0x2041a183ef0416 0xb5c6128b668687) (w 0x1f2c1d486e10d96 0x10fe1c585310db6 0x1c74385c69b190d 0x1c2a43ac2f51612)) (q (w 0x1c6c43a83c7180e 0x10fc64d834b15ba 0x1e0c36c877f0102 0x1b6c3e583a9002e) (w 0xd0c51e838b0a62 0x1b2c4c3434b9862 0x1e0c1a583330dc2 0x281a21fc5310db6))))) (q (q (q (q (w 0xe2c17a8b090e3a 0x301c503471b8e36 0x29421f871b078e 0x30c41a583350666) (w 0x5c36c877f0102 0x14c436d87cb0752 0xd0e1a18a3d0716 0x1d9a1a5c64d0241)) (q (w 0x32c0a9800b1192 0xb143e4825301a2 0x644389820b0a4e 0x20464b83430ec2) (w 0x1f2c05283aa8103 0x20429887210db6 0x1122040c38b0686 0x218c08681bf169a))) (q (q (w 0x7ec101822f0462 0x10d44d686590b6a 0x20bc36d87750716 0xcaa1a1c5370db2) (w 0x7ec3d082330306 0xe2c21a83430cb2 0x1e820c1c5370db6 0x128458a832b03f6)) (q (w 0x60c17a874d170a 0xefc1d283e3054a 0x14dc618852f0716 0xd9c5b383ef05ea) (w 0x1dfc040872914ea 0x27404c8a330db2 0xea416b82d50756 0xe2c29b86db0f96)))) (q (q (q (w 0xa9425383cc8307 0xeac04c874b025a 0x1b6c3e583a905aa 0xd0e040838b0a6e) (w 0xd0a1e6c36714e9 0x20620c1cc310306 0x1b6c3e583ab0132 0xe2c0c18c970a6e)) (q (w 0x15a41d540818102 0x20429b86db0f96 0xb1c5b940818716 0x19c00541838a46) (w 0x3dc07480e7033a 0x7b426d434381f6 0x564129443f89de 0x2ec4092881d0016))) (q (q (w 0x82c152888d112a 0xe2c528464d8a4e 0xd9c06d8a768e27 0x20420183e516ce) (w 0x1c76253845c8e37 0x13bc39584ab025a 0x29d41b68363130e 0x1b2c38d83ad05aa)) (q (w 0x1b843e587830efe 0xd9c29b86db0db2 0x30c41f2838b16ce 0xfa238dc0810806) (w 0x1a6c3298c4d087e 0xd141a684210d2a 0x28c04e83e5182e 0x1f2c3bf86cb075a)))))))) (q (q (q (q (q (q (q (w 0x1b6c36c86e10692 0x1c4c1b38537182e 0xf941c5871b0e5e 0x313426d443f8102) (w 0x194c0e280a3013a 0x1a6c27783e9075a 0x1b2c1a283490d2a 0x305c21087cb0efe)) (q (w 0xd9c36d86d90dc2 0x15ec38984ab0a62 0xf941ff838b054a 0x1ca42ac85670102) (w 0x12b422641c5887e 0x194e0968956887f 0x4ec0ad88450e99 0xd9c1b682530172))) (q (q (w 0x149c5b382c50f92 0x2041f2838b0806 0x1c340e28c970416 0x19343a846958322) (w 0x1c340e28c970d2a 0x100c5b341c58322 0xd9c040864d87ca 0x71438c46958e26)) (q (w 0xa7c0fa8070838b 0x18407a80fb01fa 0x1c6e036807081fb 0x1c8604083e516cd) (w 0x16d44ad82770ba9 0x321411183ad0032 0x1b8c1c58c8303fa 0x1f2c37285c90c6e)))) (q (q (q (w 0x160a13bc5f10db6 0xfa2371cc4f0186 0x30b400c822505a2 0xd0e14f83428f43) (w 0x3dc03180e90339 0xeb2422c29f01f6 0x10841a4869b1616 0x1a2243ac3e516ce)) (q (w 0x21d461e868f04ee 0x1f2c1c58c8307ca 0x17cc09042778db6 0x16bc22281a910eb) (w 0x89427d80190ada 0x30405e8b4b0da6 0x1e0c446c191014a 0x1b9436d8a770b92))) (q (q (w 0x2d9c1b38531052a 0x20420181c507ca 0x175c0a781d0930f 0xb4416682930bfa) (w 0xdb434381ff08ce 0x18f4112836706de 0x460b84070446 0xeb461683490032)) (q (w 0x1b642e487cb105e 0x29429b86e50db6 0xf940c8838b130e 0x9da1b7c1c50102) (w 0xdbc2998081130e 0x4b45d841c5838a 0xb0415d819c84ef 0x1d6412888bf06df))))) (q (q (q (q (w 0x1d7423687ad0276 0xdb41e380b915e2 0x2c1a236c20b06ce 0x11b45b345fd886a) (w 0x14c436c877f105e 0xf941c58723192e 0x20420181910e2a 0x30fa31ec1c50e62)) (q (w 0x100c1c58721111a 0x1b942e482950102 0x1b643bf86db0f06 0x18f634a863d0a62) (w 0x305c34ac3490759 0xe2c40c846d0132 0x64438a808107ca 0x325c0e2863d0ec2))) (q (q (w 0x1dfc36d87cb0e62 0x71429b86d9105e 0x172431e87a088db 0x20437086cb0dca) (w 0x1f2c1c580a5075a 0x11b439185370db6 0xac2d9446d838a 0x108407386910016)) (q (w 0xa9407d80f700c2 0x28c04e80a50e46 0x1f2c3bf86e30132 0x1b6c36c86370bd2) (w 0x1c4c1b385370dca 0x2041f283ff0322 0x11b40e2863d0ec2 0x3de06189108103)))) (q (q (q (w 0x16cc52585ff0bf9 0x110c13986d0838b 0x88c1108b4f0592 0x4945d84273875a) (w 0x6ce0d9857c88db 0x17f638c886d0e95 0x244405c87db0e51 0x1ca231ec7190102)) (q (w 0x3dc31e8719192e 0x10bc19f463d8102 0x22141e14715884e 0x172414a888c8e43) (w 0x14dc36d87830dca 0x1e8600c81c08e47 0x1f240fd822304e6 0x9ca3edc38b075a))) (q (q (w 0x129c345874b03f6 0x17c195417f82fe 0x5fe1d682d502fe 0x9ce3a68b090e95) (w 0xb14391817f0fb5 0x30405e83c305ea 0x17243e5877f0172 0x1b6c36c89110e52)) (q (w 0x14dc41580f70dca 0xefc1d283e30ad2 0x864040852f0716 0x2060c8870d0c7a) (w 0x5fe149811b043d 0x21721f1c427067d 0x2043a9463d85ba 0x1a2e1058af08103)))))) (q (q (q (q (q (w 0x128457885150d39 0x1f6e0e3814c8e47 0x185242ec15b1601 0x1dfc371488d980e) (w 0x1b6431b85e90f96 0x14dc371c6e50db6 0x56463a49878322 0x26b6155810a9343)) (q (w 0x281e431836f1035 0x90423281cb0299 0x2a0a6c2b31706 0x174a519c0cb01a2) (w 0x6441c583a705ba 0x28c25c811e8ba7 0x174c1d684470896 0x1a2c3a68c7b086a))) (q (q (w 0x18542fd86e91466 0x1b942f481910716 0x1dfc36d87750f96 0x107420d85310db2) (w 0x20461885fd192e 0x23545198a068973 0x17ee1058b4115ee 0x325c2fd84b90ea1)) (q (w 0x17fc0a644b99862 0x90405180370b66 0x30c4c3871312ba 0x64425c87290566) (w 0x1b643ce86e50c6e 0xb220a6c0810a62 0x81a25cc09d0146 0x1b942f48a3d0ba6)))) (q (q (q (w 0x1b643bf86150836 0x14c436d86770716 0x1cb2103c0810a9a 0x11642198439160e) (w 0xb74395812d094e 0x181425c83ad05aa 0x6441c58615111a 0x1b6441786db0f96)) (q (w 0x3041e080810a62 0x17f61a48c168bf7 0x1f2c1c582070759 0x1d2a103c5310db6) (w 0x12ac38e460585ba 0x4b413b828b0ada 0x81c2fd8c070c0a 0xcdc16a87830a9a))) (q (q (w 0x107420d8a3d0692 0x1f2c1c58099075a 0x305c04085310db6 0x107420d8a3d0692) (w 0x1f2c1c58099075a 0x261c04085310db6 0x536618814d0132 0x9da103c4d30b11)) (q (w 0x17ee3aa875b10c6 0x218c5d8812506dd 0xcdc0518c068c0b 0xea42a686770802) (w 0x1b6c3e5838b075a 0xda404089110a62 0xe2c1e1879d1446 0x20429886d90efe))))) (q (q (q (q (w 0x1f2c21a89b48dd3 0xd144c447138eea 0x30f42038b85069a 0x82432b868f188e) (w 0x1b641c580a30972 0x26cc29886e10d96 0x1dfc1e180350f3a 0xeb403f83a90db2)) (q (w 0x14c436d87cb0716 0x53437480811222 0x1fc1d389d48dd3 0x19640418a9280ff) (w 0x28f42008bbd08c2 0x19dc15a836900fe 0x1b6c2a689131446 0xf0c01a879d1366))) (q (q (w 0x14c436c877f0716 0x244203fc0811222 0x2b42041c14d01b6 0xda44fd4461825a) (w 0x195c4ef8b85162e 0x118439585d305ba 0x1b942f4872d0942 0xd437086cb0f3a)) (q (w 0x1b643bf838b0786 0xd2416a89110a62 0x206a2e9c081147a 0x1d543ad85fb149a) (w 0x154c2d845fb8d16 0x17ec345c2f7182e 0x316c1a483ff05ba 0x311c20345fb8416)))) (q (q (q (w 0xb2410486570d1e 0xf0c01a879d1366 0x82636c877f0716 0x129c22c82a5122d) (w 0x17ec395872f025a 0xe2c1e18c310f3a 0xb5405c86d90efe 0x28f41a4820905ba)) (q (w 0x534488807f0106 0x82637480810a62 0x82464b868b0ba5 0xe2c1e18c310f3a) (w 0x1fc29886d90efe 0x20c51e8349029a 0x244405e86e90102 0x1c640a680f7029a))) (q (q (w 0x2c2443e8b9080ff 0x5741a140838a56 0x13b416940f782ae 0x22c4614814d8b12) (w 0x8262a682950ada 0x14c436d87cb1581 0x6721a1c07f0716 0xb4a2e9c36f0ce6)) (q (w 0x82403f45fb9322 0x1e743c186e50c86 0x1b6c33b861d0db2 0x106c20e854d0a62) (w 0x6464746738102 0xa542b682250352 0x1c7626984f08dd3 0x20420e841b0bf9))))))) (q (q (q (q (q (q (w 0xe2c41586730686 0x16d4635467380fe 0xeb41d4809f014e 0x31ac2fb86e8911b) (w 0x22342a68783074e 0xd43ce8a2306d2 0xe2c3e5877f0786 0x27c053885e8dd3)) (q (w 0x210c1d58a3118d2 0x288c01a81cf0dd2 0x1e0c3bf879d0786 0x1b6c36c85c90f96) (w 0x244c29889110dca 0x2040c8838b0a9a 0x89204fc67300fe 0x70400c8191859a))) (q (q (w 0xe9c1c58b7b017a 0xf0c1a48c65006a 0x172404f876b0716 0x1e7436d87cb0dca) (w 0x1fc29886d90efe 0x20604086730686 0x1fc040838b1055 0x8840d3812080ff)) (q (w 0x110c52540818446 0xeb411183490032 0x23241b78a2e813f 0x82c290822f11aa) (w 0x19ce065800a8687 0xa2374c87d08ed 0x21f2014c45d159a 0x2e9c128882b83c2)))) (q (q (q (w 0x1c8e0ad872315e2 0x11b242fc07f0e9d 0x11b6160836f1192 0x217c1a180af1465) (w 0xd0c23681b48687 0x4221a1c71910be 0x19c079446d9626 0x1ee62d387b880cf)) (q (w 0x127c3c3882b0d39 0x148412b851504a2 0x223624f8a4e9057 0x1c7a488c12911bd) (w 0x1fc1a1826104ba 0x1c7e31589288687 0x25e444283cd16cd 0xf361c5862f0c6a))) (q (q (w 0x2d9c4bc84b7123d 0x12de256836708ca 0x25e435a8c7f16cd 0x12dc53a867d0d02) (w 0xf361c583cd047e 0x247e0ce88a912a9 0x29d460283670841 0x1a8c354877f0dee)) (q (w 0xdb45218a748843 0x25565b3836706c6 0x305a4c3ca6114e9 0x22142c1498985ae) (w 0x18bc31a87cb0bce 0x261602989849367 0x67245ec4cb1179 0x237c0ce49b5897e))))) (q (q (q (q (w 0x277e2508ae693ab 0x27ee25083091685 0x218c57f891713a9 0x27560c5818f03a6) (w 0x281e24f84df146d 0x2322517c8c9123d 0x28c611a891b140e 0x214e22c885308ad)) (q (w 0x28f6377879d1781 0x2752355c6ab0895 0xfbc46049d5825a 0x1c721f7c95507ca) (w 0xdc5c249919322 0x292e317823c9487 0xcdc63582d70d55 0x27405184b90b6a))) (q (q (w 0x29365e386848d57 0x2b62527c0e50109 0x5241214a518a3a 0x28ec4e84a6185f2) (w 0x16222aac5550406 0x1e7451dc23d09f6 0x1a6c2104a778c6e 0x1a8c3bf876b189a)) (q (w 0x28c118810d14e2 0x30c1c58099013a 0x15c4ef4421895a 0xce4179877294fb) (w 0x11e40ec8afd13d2 0x15c0ae83d70612 0x146c2d388248ee7 0x8d410687dc9527)))) (q (q (q (w 0x2b0646487dd845e 0x1854118862f0ff9 0x298435584b9021a 0x106c20e838b086a) (w 0x1aae04c80c30dd6 0x1aac3a685a91119 0x185a355c7510afe 0x18742aa89a703e2)) (q (w 0x10d45f584cb1786 0x2234460874d0806 0x153435585a9095a 0x1d443a5841d0836) (w 0x15fc1c582b30dd6 0x217c1a187290186 0xe9c4aa8a008aab 0x30c1c584030802))) (q (q (w 0x153c25b46ab895a 0x1b4411f8a750ed6 0x1bec37786370efe 0x30c1c586ab0ae2) (w 0x16ea25bc435095a 0x1d9c30b800b0056 0x12dc145828f052e 0x27421081fb041e)) (q (w 0x26456081bf0146 0x112417a8a9e8843 0x137c08684331756 0x10843a68a31140e) (w 0x26456081970336 0x10863a984ad0716 0x29c402f81f517b9 0x30c3b5867d0eea)))))) (q (q (q (q (q (w 0xb5c46483ef096f 0xe2c25684350d4e 0x1a9c16b895487df 0x1aae200838b095a) (w 0x247c3fec1f71309 0x153c1e644b7896e 0x12dc35588c1118a 0xfbc3b387f10016)) (q (w 0x30c3a9838b086a 0x7d40c643cd895a 0x55c5d583ef8632 0x232414d82a109be) (w 0x132445644b78ea6 0x11ec23c810d0866 0xf5c18489df03ce 0x1fc4005805702ba))) (q (q (w 0xf343a684b70ece 0x146c2a384ad0842 0x1d44394874b0ea6 0xd0c42f85550952) (w 0x108633e8c4c879b 0x1d343178713066d 0xac3b9823d0972 0x2c20e841b03f6)) (q (w 0x1d9c3f886eb045e 0x1d2c06182b3054a 0x12a41c583a50e52 0x2a25bc0990afe) (w 0xa943b387f10ee6 0xe94355c74d0aab 0xd34353488d8952 0x10d460b88ad85ae)))) (q (q (q (w 0x15fc2b3838b111a 0x11943a6488d8e96 0x13ec00585890ee6 0x29d415287670fe2) (w 0x1dfc3ce8241047a 0xeac33c866f0c6e 0x1bac20e841b111a 0xe9439480c30566)) (q (w 0x12dc2bf84a90716 0xf342548a930ea6 0x17021e6c85f0686 0x292448d84b78646) (w 0x17062548547025a 0x12a421c84b708c1 0x133c0a3846888c3 0x1dce2598bc8896f))) (q (q (w 0x4b4118850b0b81 0x8fc4648bd28b83 0x15c0c5813b02aa 0x26cc05480af0016) (w 0x12a404c87290186 0xd0c2e0812d087a 0x1b5a1a1c3cd10be 0x15c02e800b0152)) (q (w 0xf341a1805d93aa 0xd0e38c885f0952 0x13fc01b8b691779 0x1aa4120823d14ea) (w 0x19bc33a86370efe 0x30c1c583a90cf2 0x223660e80e28b83 0x247e27a836509e1))))) (q (q (q (q (w 0xd0e1a1826310bd 0x250a271c4e30b49 0xd0c38c49438992 0x1ad438383ca8687) (w 0x135c1e18681110a 0x17ea1e5c2f7083a 0x47411385fb856a 0x19e42e4822503d2)) (q (w 0xeb441986410e02 0x1dac1b0864c92ab 0x189c3bf86cb078e 0x2d9a4c2c2210c42) (w 0x1b2c1e3876b06c2 0xe2c37786f70efe 0x241427d898486c3 0x29414a838b06c2))) (q (q (w 0xd0c31284010806 0xcdc26a84f086c3 0x46c1138c0703da 0xc5c2e486cb023a) (w 0xc5e06086fb0dee 0xd0a26ac1ed0e39 0xbd41e1471d814a 0xcbc1b8830e930b)) (q (w 0x1c7c3c4430f8656 0x277e0ad882a8e3f 0xeb4409821b0cdd 0x280627689048437) (w 0x129c09782ed08b9 0x28c66248b66940f 0x88421b88a11615 0x19dc35a88850c3a)))) (q (q (q (w 0x106c40486150cb2 0x18bc3198635083a 0x1534159823d0dd6 0x10de0fe82950716) (w 0x18561e38c770ed5 0x1dfc2f388210b05 0x38a33bc6210c52 0x6400888330bc6)) (q (w 0x2b461b78bb4953f 0x290a56cc0191065 0xf1c3b5823f06ce 0x11042b64a438716) (w 0x20243c18659043e 0x9442cb878695cf 0xd822cbc15b15e2 0x2e42d4857f095a))) (q (q (w 0x67c440871e95e3 0x95409d82ab06de 0x2aa40fd81ff04ae 0x277c2a6874d086a) (w 0x98429082950ea6 0x2d941e081c49103 0x188416e877f105e 0x56c11086a70e9a)) (q (w 0x1ec43e384fb09ee 0xd8405e80c1062e 0x2bc4440857f095a 0x5a41c5823704c2) (w 0xa5431284010806 0xe2c3430b5a 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,10920940892388331790341),(16,68915708509054978114142356),(20,623991905946860888497117528197),(36,891803995751907463),(46,9335097462317013967017),(51,846771848037433477),(63,66527433515093),(64,762659319474213650280250245124),(65,9371986446864738533545),(66,130869245464505973024653331),(68,108312298430598),(73,100067639189659),(75,968371786755506323),(79,462835196298502862872817886938162387894278),(90,117110136283270),(118,1126021967399051411),(120,995409876858552456),(123,9335092953768577523860),(126,76472675419209087589613701),(129,9371909869178868383886),(165,17531416839961858464342022),(166,115464222261428490498195516),(177,819750800968704151),(181,792375319181330021054232731685),(185,6004316231099598000573751083728900),(189,616568497283720817802066059390),(191,1387164214124494893),(193,1148555359436914863),(200,1387143323403452436),(202,220455974060076),(209,886454532439467932373360123940),(213,13134550210374361653293),(217,9445872506202152607909),(218,1121500773102297238),(224,841829452995864751357164568580),(225,886458763716739078921877053478),(226,42706560984947678744463983534351753236),(228,1396146124410445839),(230,118761551667348),(232,130870278536229392593764366),(234,105015844151461),(238,13134568226422339821604),(244,1387164214124453908),(247,10920940921525658525704),(259,1720444884831682607),(260,122115602805093649527840821),(267,837771247731761301),(269,20272836556412256590050347215369969684),(270,114852565035847539832954901),(275,762589200042650530362150666244),(285,1396149423549374502),(289,2109625640725028670359478737354774),(294,9113538349759926034565),(296,855785096552431766),(300,101167217877125),(308,136351858475049),(313,891813342875533412),(315,1031427681043259561),(318,1135011022027194523),(320,9371945888628964769934),(322,1153058409375260853),(323,1108009767241474203),(335,16980091054),(337,9445872477612233072813),(340,881506399244266231986032812052),(350,1148553160883421371),(356,224851335888900),(364,12544168821175965876229),(389,140202229817479),(391,70126184012817578937352326),(397,1062975419496824969),(403,7969930302377627287687),(411,224306412503116),(417,761165517469425716),(421,30225949706237499448532996),(429,9335178526562966798484),(432,418461819053948858102494961686),(439,12819292332),(443,38388006954236044078727216),(455,3136320334185749331972),(458,14757800630218742456338),(485,38387232159450403762200638),(486,564556275180318198496364240948),(488,999917878962077846),(491,1040432680804884615),(497,140202699505868),(500,13577362141785004679216),(502,1531276106215890964),(503,70125704320893974740279462),(506,9076816019291618558130),(508,1044961022799683748),(528,125743375140492324460707844),(539,2576175536109344539565026663899158),(543,13134644787616005259300),(551,633901773896644844117984641221),(560,76171514154727767931265193),(566,1076486769678467226),(567,8523251547150365327510),(568,945882303675396962261567692846),(572,1071984270166769830),(574,13208364209366676987945),(575,56829324605287432133439569433671221335),(603,13208337187768711438383),(604,224855832305670),(608,71637304344289428509073540),(618,1657394489109315631),(625,77078245480477032680243375),(641,38387896219722907459764274),(669,9187591057124946780308),(674,1148557009912266936),(682,5152358507113623650449522351841449),(683,15053110685878018850874),(688,1540340484101824594),(689,9076816018191502762162),(692,12080291861),(705,846853755896494440585397190676),(711,114361021882504),(713,9482775003198496850098),(715,636378257774015576790543966358),(717,77380661420849021262217422),(720,1153061708313116862),(721,1121499673590669445),(727,213856219611140),(728,1720444884832018526),(729,216055242866692),(730,218254266122244),(731,4612100396326377136148),(732,126033542186047456325828627),(733,222652312633348),(734,3318039),(735,7748447747163028619411),(736,141574414344807836618231640667723705860151),(737,15385147558008749203476),(738,2793769),(739,31131979875570177766735876),(740,3547445),(741,886396201694690895436865437737),(742,180153881303498756),(744,3252489),(745,999899734268543126),(746,1062178850868946647605405974547),(747,213858904293420),(748,216057927548972),(750,3173083187703512612868),(751,3320765255823988736044),(754,2433305),(755,3514649),(756,3547417),(757,3219739),(759,3318043),(760,3350811),(762,3219749),(763,3252517),(765,14094753694022032130095),(766,558497487125069893),(768,3252519),(770,9334912789443322953897),(773,38387453524886736060530736),(774,3547433),(775,128452426897000134244352014),(776,213861052039244),(777,217707194990636),(778,846789071355323762020052467734),(779,222105241501740),(780,224854020571180),(781,220458121805900),(782,222657145061452),(783,224307217989731),(785,9076653869361651695667),(786,68725651447861),(789,3137895),(790,8560320698774472663204),(792,3137847),(795,3547447),(798,250091091902885959773685170182),(801,3547457),(802,3252549),(803,222105442885678),(804,3252551),(805,4575242941376036904964),(806,4649142508761272459342),(809,1040457421158785193),(810,3318087),(812,1878068121400131634),(813,14757962780698666025018),(814,217709342736460),(815,3318097),(816,3318109),(817,3318111),(818,49483459706956),(820,126034354072493372836585513),(822,1148538315999994054),(824,1121523316177813670),(825,100615448477828),(827,11400538245349700190228),(829,120958896939156),(831,3449175),(833,563005482785480745),(837,7748194942845417449259861054947399),(838,762589200042650530363560067078),(842,12544204851622588293140),(843,68915560935102388437680265),(844,8560329705973257527462),(846,8560329705973257527465),(847,1544768760739938326),(848,572025878461734967),(850,15385052987366054699085),(852,3481957),(853,5152358507113512897912092692389990),(855,10957861432924002099238),(857,3449191),(858,3481959),(861,37480722248671019093557292),(863,9445872513899875238061),(864,9445872513899271258316),(865,201764276387884),(868,33249445004553216239992870),(869,3481969),(870,77380587575316034992365765),(872,1860053722890649650),(873,4464580473187864035348),(874,4464580473187998277652),(875,8449437547607555735699),(878,563017031751532604),(879,9408668240540165546134),(881,13909236891477518647316),(883,7859137233649826865285),(884,628947897455209185316324098214),(885,38386863152510234679238678),(886,15680218908594258329636),(888,9224480046622218576019),(889,11400574283493642354724),(894,3137877),(895,37782916823603376103587876),(901,224308828561485),(905,126034354081518715711144013),(906,17114587340),(909,96768768442504),(910,761165517469425685),(911,314473646274736963223181312038),(912,1932095923027591238),(913,9371986422125726867606),(939,136354743525417),(945,1035927977974374454),(946,9076653869361651949718),(947,846777897163497605),(948,1720444885033271358),(949,1540282755446382614),(950,95118830026900),(951,14021056788617746849869),(952,1720444882952806462),(953,4612176960270029504558),(954,3416421),(955,1607845547359404080),(956,1387155418501308469),(957,1387155418501275701),(958,1148536666665402575),(959,3383639),(960,3383607),(961,3416445),(962,51510160846302823079829717666335080452),(963,1071984270166614182),(964,1720444884832018494),(965,1265559329550417942),(966,38387896242240905932324934),(967,1540282755446104086),(968,117107988676740),(969,115461677079162465094197310),(970,1130524467246309524),(971,77380587570808037050065044),(972,1396149973036736534),(973,1153061709319864540),(974,3383679),(975,3137917),(976,6896266878942124263804720187064326),(977,103366240919692),(978,9076770979995400183955),(979,972894631594459269),(980,118211795656837),(981,1148557009912430812),(982,13208364209916567396422),(983,25703686248),(984,1711436586065633340),(985,3468402264857574031380),(986,169878707732528),(987,192970331111500),(988,1148557009912299708),(989,9408979025203304399064),(990,972846797067059302),(991,3121461),(992,13577348634285194215472),(993,2941271),(994,1400652473018236948),(995,1148519072331514006),(996,1148519072331612310),(997,3416405),(998,9076843046387410722982),(999,1040450275608510614),(1000,1715922041267961924),(1001,115465033918161135642271766),(1002,115465033918161135642271814),(1003,1139529467276443853),(1004,1153061709319864508),(1005,10847144917140509089798),(1006,6936804533563708219540),(1007,122060287959175),(1008,11363649245956354228265),(1009,4686036001304657494064),(1010,125352446599271),(1011,16980336855),(1012,1387155418165714980),(1013,990909030103941189),(1014,1724939137671037008),(1015,7932928714643804070023),(1016,103366442524819),(1017,118210855846020),(1018,3088693),(1019,2531449),(1020,544965795038658580),(1021,9408695262688423854230),(1022,11611218055),(1023,1153060609606779061),(1024,1139529467276443796),(1025,14832804046),(1026,1044953874564694152),(1027,9076843046387410083975),(1028,3416373),(1029,1535760461839237140),(1030,1535756613347213332),(1031,25692699239112873404039188),(1032,1121523316177961144),(1033,257522057164249056065618214932),(1034,1108004270019068039),(1035,118761551667347),(1036,1139511873076895892),(1037,7010591510958125162646),(1038,140200551833772),(1039,66498779274588898083504276),(1040,3514709),(1041,1148557009912398008),(1042,9445854497302006636713),(1043,1153060607592603709),(1044,28253823080),(1045,628948804112468715316786282646),(1046,544983389372448788),(1047,3383655),(1048,4612149944718035689513),(1049,15384967400829514850324),(1050,972895730301067411),(1051,126035128867289459990429732),(1052,115465033918152339079282710),(1053,7932928714643804045462),(1054,1860016886029533206),(1055,1121531562515169464),(1056,990910679572062229),(1057,4686036011203080978492),(1058,139102986289300),(1059,1387154318989631508),(1060,1657454962383061040),(1061,1396185707164614694),(1062,130307430383781),(1063,2531625),(1064,3726512548007385571366),(1065,9298203974172413362340),(1066,10921215642752396894246),(1067,3137879),(1068,4612235513111425548336),(1069,9445881522749001547998),(1070,8523251547150365376681),(1071,136346421878869),(1072,9298203974172413624516),(1073,139100905971886),(1074,76170886956420413016080517),(1075,1387141674270367780),(1076,3689754181594427990020),(1077,940942028867007175288410308644),(1078,1031424932129874068),(1079,9335097462319832735940),(1080,9335097462319832735908),(1081,9335160511064274591891),(1082,14315123785353289572356),(1083,886458763938104537795170590758),(1084,1396149973036736550),(1085,107598235332395619655786537),(1086,139654017376430),(1087,9076626847213997441172),(1089,9224412492627606724791),(1090,3514711),(1091,1400667318371532822),(1092,1044953874766004357),(1093,1878051627853299732),(1094,846844688952788766475017158663),(1095,89464348029142593159110694),(1096,1333121018595975206),(1097,77078245480485829779841196),(1098,1139511873076895877),(1099,1711437685778645084),(1100,1396185707164639270),(1101,1387177410411552821),(1102,1387177408264028180),(1103,267426484283635801780595769380),(1104,108211478896886720403791879),(1105,8781695141208258961583),(1106,136904701567160),(1107,1153058410315186389),(1108,140204578291884),(1109,1544764912113598486),(1110,257522057164285086512844480532),(1111,208915598884909),(1112,1711436586065240109),(1113,1108005919353659542),(1114,1711436586065633372),(1115,1531305793096949828),(1116,846777897297813668),(1117,1040433780048076967),(1118,13208440781555660283974),(1119,1031425482020004013),(1120,37783433354950489835978772),(1121,15200680126069894455316),(1122,4612172457770383466516),(1123,940942028867007175288410374204),(1124,12685058222),(1125,1126021967399051474),(1126,140202498285778),(1127,1071957328440713382),(1128,102770058244436240212721684),(1129,9076843046387409543207),(1130,828761849185280148),(1131,1387155418031472676),(1132,1121499673590669476),(1133,1126004373065261234),(1134,1139541013155258533),(1135,9335097462319832473764),(1136,1040432681274720431),(1137,1720444882952634419),(1138,7748648029807154386458399899836438),(1139,2810165),(1140,3481897),(1141,26297162157928486757777430),(1142,71335183677961894102401192),(1143,1148555359906676919),(1144,3088727),(1145,9445881522749001547966),(1146,945879281988109298831693619220),(1147,1396146124611698710),(1148,42374213577183543791396743290506854422),(1149,1121531562716471480),(1150,103374594950219899986845703),(1151,8560320698775009263749),(1152,1878069772278399068),(1153,17249042559),(1154,1711436586065690677),(1155,120958896734355),(1156,14295687315),(1157,117110270509203),(1158,1873545279245434902),(1159,1387176309222187028),(1160,9335097462319832473769),(1161,4686036011203080994878),(1162,7221082576900328431826064871538724),(1163,1022420481855627428),(1164,9408884439714383601799),(1165,1022418282630906004),(1166,8523224525002509566087),(1167,1657384043480211504),(1168,122058542801046),(1169,8449437547608159715461),(1170,77380661434325732129390767),(1171,9076626847213997645974),(1172,13208364209916567396390),(1173,8523251547150365401238),(1174,8560329700476370092167),(1175,7748766889280406320438367570681950),(1176,13577375654783514107952),(1177,9408965512753543889007),(1178,9076626847213796245567),(1179,13208413748962578186278),(1180,1711437685778513980),(1181,130856783569094),(1182,77078356174455570743861416),(1183,96768231571591),(1184,314470019275912684102266372134),(1185,9076843046387611910255),(1186,1044953874766020677),(1187,9445881518899099713708),(1188,9445881522749001416894),(1189,218256749289476),(1190,13208440770560342286377),(1191,76472970796818191118303380),(1192,9261373529272213880982),(1193,1148557009912176828),(1194,21103969137146765621025590898126389254),(1195,1040457421158686884),(1196,14429888659),(1197,1396163717401862163),(1198,170428463505427),(1199,4464580466589988864008),(1200,4464580466589988847624),(1201,1153061709319692478),(1202,9445881522747390746814),(1203,1153060605445120093),(1204,130307430523052),(1205,1396161518378606614),(1206,9445881522749001547871),(1207,139102651064468),(1208,9408947481861890392262),(1209,108202698242201285109932073),(1210,108202698242202934377373737),(1211,1139529467276443829),(1212,15385147564608570695757),(1213,1612358492500041798),(1214,111225012782220763120140325),(1215,1396183508611162150),(1216,11437229051169969717255),(1217,13960085637),(1218,1540340480276619346),(1219,257522661627167870579594682406),(1220,37480427069240642818916421),(1221,1711437685778587708),(1222,1711436584052031547),(1223,9408965508355497582782),(1224,115465993148859566548385839),(1225,9150431836806961201300),(1226,127008492937429),(1227,3099395315889445421062),(1228,1108007568553975958),(1229,1153061709319749815),(1230,272378244514577812723161440294),(1231,126035128849273411609469005),(1232,855785096552456327),(1233,114861087508177387602452557),(1234,13208337187768711176199),(1235,13208337187768912715823),(1236,563016480653590596),(1237,544994935452770340),(1238,122055858176063),(1239,13134550210374026240036),(1240,77380587498732848476881044),(1241,11474325221644538396692),(1242,1139541013222080686),(1243,130857387729111),(1244,13208413748962577801223),(1245,1153060609606778989),(1246,108312969494662),(1247,74357461157846294518423702),(1248,10920940888539839766533),(1249,10920940921525859852293),(1250,127008023158934),(1251,93693780387184392930508809),(1252,10367538570177045364744),(1253,1720480069539807326),(1254,9076766462650871070886),(1255,972895727079120967),(1256,1720444884026376251),(1257,24093073512),(1258,76473118411300978417803400),(1259,9335169511114757439652),(1260,4648863265240792809516),(1261,9408947493957323702462),(1262,972895731106373767),(1263,76775977064510341225193622),(1264,1139540462862188716),(1265,1396172513025081391),(1266,13208332683068297371689),(1267,1720506457818873950),(1268,139654017458350),(1269,633902378211985201893505482950),(1270,2941239),(1271,1121517267924459668),(1272,1400689310483333182),(1273,945856316234855744563084771390),(1274,1148536114828992690),(1275,1148557009912430780),(1276,1148536114828992693),(1277,571997214891512016748615368839),(1278,9076798001593969074199),(1279,609136625549340423124380074134),(1280,14020088513050339352625),(1281,119861197504711),(1282,107598382910851810973065293),(1283,129757741392005),(1284,127557846016133),(1285,1108004270019068111),(1286,1044953874766020743),(1287,1044953874698911880),(1288,70126110225840184721735812),(1289,609136625549358428175966994566),(1290,8560293671679284527240),(1291,1044953874766020741),(1292,70126110225840185393381574),(1293,7969952822025031950483),(1294,77380661420850670529659086),(1295,77380661434351023514378446),(1296,1616826354777767958),(1297,1720444885033402462),(1298,959367887847833774),(1299,1468220762757849127),(1300,11437445226701466550279),(1301,6287802010311564371225781291073540),(1302,13208337187768711651407),(1303,140199880671404),(1304,111225824452479052969246768),(1305,12282159236),(1306,75264709141079201391853694),(1307,9408961004756541432034),(1308,75263749797764388233715860),(1309,115463853326540416083222550),(1310,1715941285405974590),(1311,9445881522748464226476),(1312,1540353673946349638),(1313,56830784619348350871457587738250985476),(1314,1044961020786016365),(1315,1720444883556876350),(1316,8449491592453157101716),(1317,1873531533537984534),(1318,188567720722440),(1319,8782981583767186716637715365003283),(1320,1121523315305283753),(1321,1121526065091354820),(1322,96218475757704),(1323,9076770979996407218326),(1324,9187519006128649724039),(1325,609136019573626447386241253544),(1326,1153058409308528824),(1327,115465033918152339079438415),(1328,257522661221316971963724513287),(1329,125908847091925),(1330,1121531562716487864),(1331,136904567349432),(1332,1148557009912316094),(1333,1035925232349929606),(1334,1616862093402554430),(1335,9076626847213796245639),(1336,1603340847884836900),(1337,1004423673317326988),(1338,1540278906820018231),(1339,130881457555906122228359190),(1340,23958855784),(1341,3088695),(1342,1040432680335081607),(1343,9224493560170953719986),(1344,1387141674270367764),(1345,68726255165481),(1346,990910679573217413),(1347,544986138151632964),(1348,25692699239116721896177684),(1349,120960776315013),(1350,1148545463832297679),(1351,8449455563656138137748),(1352,1071984270166999255),(1353,9408979025202364457129),(1354,1031443076219551892),(1355,8523368657784919343254),(1356,1153060608197435573),(1357,8560329700476840345736),(1358,1139548160517644476),(1359,25691887514810837801009157),(1360,70125593703468927250366550),(1361,1062977070777933988),(1362,2924853),(1363,1121518367436087446),(1365,1153058409308528856),(1366,140754200355032),(1367,1121523315238346888),(1368,1153058410315161816),(1369,1720444884832075831),(1370,1121518367436087431),(1371,130307430326444),(1372,9187519004480523124904),(1373,9076798001593970114695),(1374,1396185707164614678),(1375,1396185707164639254),(1376,828761848916811924),(1377,139102651064525),(1378,1153060607593439420),(1379,118761685901447),(1380,1139548158973935725),(1381,990910679572709523),(1382,16913375373),(1383,1031443076219043987),(1384,1121496924073304214),(1385,1441221703773904944),(1386,120960037912730),(1387,1396185709312139317),(1388,126033652911562739270451205),(1389,1657385142991847465),(1390,1711436585126035509),(1391,101717040758837),(1392,9187519006129790566568),(1393,1062977070777794597),(1394,8560329700476370673800),(1395,1032479776197330569059077890098),(1396,70126220762173494038659208),(1397,175926021685289),(1398,911200342696493439754925899824),(1399,1148518522240155798),(1401,30829748465705265861550086),(1402,1387141674136125463),(1404,8523224517305122979973),(1405,15237433991081509568534),(1406,139654017433777),(1408,8523251547150365376678),(1409,1837528577726980174),(1410,12617996332616565317651),(1411,7261830578286269596025549368918022),(1412,1040457421293019305),(1414,9445872513898734149806),(1415,421966752096624259329823143097241952206852),(1416,15385147558008279416877),(1417,16040902799),(1418,13909236889828251287559),(1420,13134568224772870971428),(1421,1121517267790217364),(1422,1540340480276619286),(1423,4320673239637131629404750017790012),(1424,828762948495548566),(1425,4464580470438883541014),(1426,125908511531156),(1427,1400689311288770615),(1428,1031445275242807444),(1429,25233924137),(1430,8744801644812892143752),(1431,8560320698774741164228),(1432,1121523865061089449),(1433,9445872501804106219668),(1434,140754199961769),(1435,544968543817842724),(1436,114360954724488),(1437,1126004373065261239),(1438,1391662868097286164),(1439,1616862093402497118),(1440,824258248953725061),(1442,1035953266741813289),(1443,4464566959640202780692),(1444,1153060608130326709),(1445,4464580486932766097461),(1447,11363649242107861958661),(1448,1153058409375260841),(1449,5192923331761277002917761473871892),(1450,140754468692149),(1451,188022327394323),(1452,257522057164172478927826354196),(1453,520002634509167612554314797401548288737284),(1454,13208904684757167489125),(1455,1261055728110698504),(1456,1540282755446358035),(1457,255042852133805447216663412740),(1458,56826586140754261115400559110198968324),(1459,567505785891438668),(1460,13134550210374361784388),(1461,56494725369673081613575009960063975428),(1462,1396163716931960851),(1463,6003848288856504240121924827627524),(1464,9408884439712303276198),(1466,9408979025203304448222),(1467,1032535084037082625523725967380),(1468,36573991008492343938850836),(1471,7220795340957158942497085518626852),(1472,1720444884026613847),(1473,115457101791187840623108118),(1474,3763487110841554223108),(1475,38386900045993434027507756),(1476,6287802010311564384738779330871317),(1477,1022438075987951764),(1478,30829305680793252013326340),(1479,16322195845417701916852228),(1481,76473819184913245789298838),(1482,572025879065452597),(1483,77380439978821254500040758),(1484,1148557009912447198),(1485,14093884489945752133694),(1486,136905774579814),(1487,1072180899670766655730818007062),(1488,113945317250806005604073494),(1489,11363649242107862130708),(1490,8560118009301034123397),(1492,9408979013656687059092),(1494,418884249006489676),(1495,13909417055807135875151),(1497,8560329705974398263431),(1499,1396163717401862197),(1500,1071983720276615337),(1501,89464348029142593159110664),(1502,3763541157889266212870),(1503,11437445230550093045801),(1504,1720444885033345086),(1506,1261054628464869384),(1509,89464348038150891925479432),(1510,9445881521099197178046),(1511,1071984270166507591),(1512,1860038328989442086),(1514,103374594950228149008785430),(1515,1697904892972613687),(1516,9076653869361651949734),(1517,1711437685778645052),(1519,31131795439656287464644612),(1520,97318457409577),(1521,161082346160172),(1522,17531343052985563626119172),(1523,1711436585126027349),(1524,4686036001307274756137),(1525,13245334270802591015013),(1526,4021845121114304888878),(1527,2140070035821533782020),(1528,810742502202318997),(1529,1387212592636117012),(1530,1387177408666705956),(1531,1531292598890307652),(1532,1837536823929946188),(1533,107598235323386772274356229),(1534,108203325431501441642864647),(1535,210015244632123),(1536,143617668984422448746939432964),(1537,1657384043480219689),(1538,1711436585126060123),(1539,224855966539780),(1540,1711436585125765173),(1541,9076653868811761819798),(1542,1720444885033345118),(1543,175930249560109),(1544,887275652884635668),(1545,77078319285482022296731838),(1546,3468402264857574301716),(1547,558497487125069900),(1548,27203708975700217637683204),(1549,1787968085936906244),(1550,12618969110134265028615),(1551,30829748429675369062522886),(1552,108202919607636518030991401),(1553,13909408048608015351885),(1555,9408974521053384261822),(1556,222109872152620),(1557,945894393560854487196821405758),(1559,93089501958331363368271878),(1561,1396207697866973206),(1562,13208422760010325221414),(1563,115465624213968196417077286),(1564,14647106637931078631428),(1565,13208337187768711503919),(1566,191323345494095),(1568,1261055727171174407),(1569,1153061709319823535),(1570,77078245480481431733387414),(1571,68628007662391953244709155911043006470),(1572,1657381843852976176),(1573,208915598770235),(1574,123625283092460846325055492),(1576,122115601665567492397457452),(1577,15237452002731642806327),(1578,15237452008780970213426),(1579,74357498236005667501957255),(1582,1387137825308483604),(1583,9076843046387410583591),(1584,945862663279975253389777682526),(1585,89464532510089730620424200),(1587,1720444882952634415),(1589,1783494178157273166),(1590,1130533264413204676),(1591,76473302878739515617616004),(1592,15237573608719084118071),(1593,10773389486384832880644),(1595,567505785891422279),(1596,1819488887966720044),(1600,1540340479806816278),(1601,13909236889828251312135),(1604,13134568226422474448932),(1605,140200551858348),(1606,882795696851320965),(1609,12617964804666367746055),(1610,1387176309222187044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752161,get4 s2752161 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752161 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc18bc3670c99 0x1dfc5db876b14ea 0x30c3bd86210f02 0x1d2c31281c50e52) (w 0xa5410c838b0ad2 0x127c2cb41c58686 0x7160e287508b2f 0xd842558a071465)) (q (w 0x71405c85a90afe 0x1164176800a86c3 0x1f244d085150426 0x16a436f8129058a) (w 0x714252826106c2 0x30c33b43618b5a 0x1ca40fe85690442 0xa540e2843d0432))) (q (q (w 0x59a0e2c3610686 0x4ec11f416783a6 0x7160e2875086c3 0x177a326c49b15d1) (w 0x151a353c4030802 0x110c1d646df894a 0x8f4573862e8887 0x153414a838b086e)) (q (w 0x96a21bc2b303fa 0xbd452048818582 0x10de06184369483 0x29d43b583170755) (w 0x1884314877f1042 0x18bc1ff888a862f 0x30c1c583169117 0x217c0e28b34862f)))) (q (q (q (w 0x10dc18b877a838b 0xd0c14a80a50e52 0x6320e2c751038a 0xc5e0ad869d0632) (w 0x291a21bc2f916c5 0x15fc2d5462b8c56 0x70400c83ac9553 0x2b9e40487cb0446)) (q (w 0x1e248cc4a71231 0x26241d54af180de 0x18f24c4c7cb075a 0x64325463d85ae) (w 0x1f2c11183ad0756 0xe2c11e862f1012 0x1a7c3b54af783fa 0x2bfe5f181208d3f))) (q (q (w 0x173c2f58a4f0b65 0xa342e48b4f00a2 0x2c2e1d68a890cf2 0x2c2c16b82dd1831) (w 0x2944c485e301c6 0x13ec10d89549617 0x80431e821b89fe 0x184c25784d4962f)) (q (w 0x2d3c16485b5066e 0x19e4149828d0b92 0x18f631e83ad1512 0x262458586c7017a) (w 0x159c0b4838b162e 0x2a261a180a5038a 0x178c33e8c9301c5 0x17d42e74b0b8182))))) (q (q (q (q (w 0x38c00880510242 0xeac001864a8b9f 0x178c3e58ae7075a 0x88446b82930b9e) (w 0x173e05286770716 0x17d61d685fd0755 0x17d2325c5bb1851 0x19846284b438f96)) (q (w 0x2d362fe840709a2 0x197c112838312f9 0x162c61482cd059e 0xb5c5a683350aa6) (w 0x1b2c38381e9075a 0x1a0444285c90f96 0x1dac3d986850cfa 0x2940e285670716))) (q (q (w 0x1b1c31e4b638686 0x2fe231ecb171312 0xeb41d582dd180e 0x13ca5b9c0a50716) (w 0x88452f8b9b0596 0x17243bf879d0d96 0x2dcc33c866f0cea 0x30431e84d10662)) (q (w 0x159c0528b63017a 0x297e1c58343038a 0xdac0a781ed03a1 0xf0c5b286171852) (w 0x172433f85ff03d2 0x1c2438185b30b76 0x7fc10d858705ba 0xcc42688a5f09f6)))) (q (q (q (w 0x159c0b4838b0c7a 0x30c1a180a5038a 0x53e5b180c1017a 0x7a404f8c290a05) (w 0xeb416e85bb0756 0x1dfc62383c2813f 0x301c32b809f0c42 0xe2c1d683ab05ba)) (q (w 0x154c06080bd014a 0x2d3c325858a813f 0x19bc2e4879d03d2 0x2f4052809f0cf2) (w 0x182a04fc5530182 0x30a40f684d30706 0x12c437941d18c2e 0x19ac0e881e90236))) (q (q (w 0x86c16e8c070b76 0xccc04f84ff03fe 0x2f4060814f066a 0xd0c052838b16c6) (w 0x134414988f4829f 0xeb41a485fd169a 0x19f444287cb0e0e 0xe2c3b587b30cee)) (q (w 0x2624525436b814a 0xe2c20e841b0566 0xab463c450383fa 0x106c1598af68c97) (w 0x19de25f87d88caf 0x1f2c41987a10449 0x31b42ba47a19012 0x17f247ac4bd05ca)))))) (q (q (q (q (q (w 0x17243bd498986ce 0x1dac34f82cd0d0a 0x9ca34fc0c303fa 0xb442c084cb12aa) (w 0xf1c1f484ef05ea 0x1f2c3bf86cb1616 0xd141a6866f0cea 0xe2c2fe8c17075a)) (q (w 0x8642b4841b083a 0x159c42f85a70ea6 0x17322c0c343038a 0x8841128201153e) (w 0x1f2c58585c902d2 0xeac33c85e901c6 0xe2c1a182190ad2 0x173c27d87888bfb))) (q (q (w 0x17f41668a8904e6 0x1e7458583c705ea 0xeac33787cb0efe 0x10740b4838b0b02) (w 0x1d4c10c85690836 0x7141a185a70ace 0x17c0c7427390be 0x7dc3a584a50252)) (q (w 0x2f40608ad10c7a 0x10741c582730172 0x8642b482610836 0x159c42f85a70ea6) (w 0x195a139c343038a 0x160606185038a06 0xd0c1398729014a 0x7142d387530ace)))) (q (q (q (w 0x2ee43a6427390be 0x1c1c5c085b10992 0xdac3b58553110a 0x4ec4a045fd8e96) (w 0x10cc12a82570556 0x4a426588df0a2a 0x2e44ef8ad10e9a 0x53c3a584a50bfa)) (q (w 0x159c1a182610a42 0x217c0e285a70ea6 0x1a7c394414f84e6 0x53e1a18273029e) (w 0x255a139c637157d 0x187a2fec10d05aa 0x2d44394461f8592 0x2cd442f49418952))) (q (q (w 0x7c40a54955829e 0x25564aa872893bf 0xdac44287071701 0x159c2c04a4b8ed6) (w 0x25541a1871d038a 0x16064aa83430d3e 0xeac1f6898914e9 0x18d43e58885075a)) (q (w 0x25241558bb70c5e 0x1a7c20c87530a36 0xe2c2c08955014a 0x217c0e285670686) (w 0x222c586414f829e 0x20bc0d141c5976e 0x1c7608987848b03 0x1d2a3c2c8ab0789))))) (q (q (q (q (w 0x1c7242fc74d14ba 0x19e4337863718a6 0x203640683aa8e3b 0x88c089861f0e39) (w 0x7f433c85c90442 0x4ec17a88ea8c3f 0x2efa38ec47708ea 0x22ae31b888b8566)) (q (w 0x13841bd837d0501 0x78c08186708503 0xdf627581df03c2 0x1e741e280b9125d) (w 0x1602497c77f105e 0x112435686a30c1a 0x2522224c435022a 0x16062ac859d06f6))) (q (q (w 0x204a1bec28106f9 0x29343b5481389fe 0xbd409d867092ab 0x27264e480e29313) (w 0x19d42e486a90551 0x77c1284a4d8cf2 0x1dd425582a894bb 0x1a1433e857d0b92)) (q (w 0xe2c3d983c507fe 0xeb45ad82a894bf 0x17243e587750e0e 0x19f4442804f009a) (w 0xe2c1e289550d0a 0x17241124a89814a 0x297c3b5828b0d0a 0x7fc2e34a5f822a)))) (q (q (q (w 0x20bc36884b11252 0x1b4621a866f149a 0x2a7e11288270551 0x251a57bc3850651) (w 0x252416388630cee 0x236e46d819c8cef 0x2d3a37ec6fd0b19 0x40a59ac0a7167a)) (q (w 0x5043c2410383c6 0x204c59a41e3818e 0x116259ac0a705ba 0x116259ec45518de) (w 0x11ea5a6c2ed026a 0x124c3a54b638086 0x123c3a54b658e1a 0x2dee26f847696e7))) (q (q (w 0x2df6176812f12ad 0x18cc47486b50345 0x1e7461b41a3822a 0x259c1544b91905e) (w 0x20243e587750756 0x96c0af88da8553 0x40c23d48db8a56 0x8441228787033a)) (q (w 0x19e45cf866e8207 0x23c43b549678756 0x14d2478c0c30a6a 0x17f43fc46e38dc6) (w 0x22ec5bd45fd905a 0x21ba45dc523033a 0x24445c9486f85ca 0x15c4fd4b7b8a1a))))))) (q (q (q (q (q (q (w 0x2e4e206857893f7 0x88a46dc36f11b5 0x2cec0ce48e391c6 0x2e6e13285429677) (w 0x12ac35484871911 0x4541128b530c4e 0xafc6454b9f8ab2 0x2e9e2488a4c857f)) (q (w 0x137419f4bab8eb2 0x2dd628e8bab16ea 0x224424e830118bd 0x15dc3ac833f0a1a) (w 0x14745ba84ab13ee 0x18f25bac6790c1a 0x4540bb802f017a 0x1d2c0f988910922))) (q (q (w 0x10645ba841d0836 0x159c1c583c3078e 0x19bc3bf86790c1a 0xe2c5d383aa96eb) (w 0x224424e8c5e974f 0x2e9c25585770a1a 0xeac33c860d0a3a 0x2dd43a582f50716)) (q (w 0x1d2a5bac38b0756 0xa2c2e48225022a 0x2941d58b750cf2 0x2dbc3ae4b758716) (w 0x27dc2558b1896df 0x203414684ff16de 0x1aa43068115044a 0x19e42e48c5d0cea)))) (q (q (q (w 0x124459a4b198756 0x45440682011632 0x13ec10086d09633 0x2c6459a880d0996) (w 0x1d2c3a6848b022a 0x1a32368c38b0756 0x122c23581bf05f2 0x7fc3aa85c7053e)) (q (w 0x44c08a84ff0402 0x1b4414582250442 0x19bc2e4882f18ba 0x1b461c583ab0cf2) (w 0x291a0ddc1bb01e5 0x1b42455c8ab0e12 0x103420a8b75014a 0xe1403946d187fe))) (q (q (w 0x2e9c41382249633 0x19e42e4874b022a 0x1d4a413c38b0756 0xa7a5b7c5790ab2) (w 0x2dbc3a98b759886 0x2dd65ba85789757 0x11fa4dfc36f137d 0x162c09d84c90556)) (q (w 0x1c0444884f107d2 0x2e6c304867d0d8e 0x7cc248849d0552 0x12ac28685110a96) (w 0x159c1c5857d0af2 0x37c52f4b9b8a3a 0x7cc248817707d2 0x89431388e90d96))))) (q (q (q (q (w 0x159c08a8b9b0516 0x1b444138bab0e96 0x1d345cf8752904f 0x297e1c58b6f0516) (w 0x1a341e180350ed5 0x1b142e4877f18ba 0x23cc26484f10d9e 0x6fc50e8419058e)) (q (w 0xa2c14f84ab0672 0x146c2bc85750d82 0x1d640f9848b0ab2 0x1b161c58a5f0eaa) (w 0xaa450ec6c709e1 0x1d340f984910996 0xaa61c5857d0956 0x12444bd83e90d15))) (q (q (w 0xeb416b874d03e6 0x1e7436588210756 0x18843138629105e 0x454154828b044a) (w 0x1b143a585670716 0xaa605286d1104e 0x1b22313c77714e1 0xaa438646c58276)) (q (w 0x1cc0eb81f88553 0x169c3a941d780f6 0x1b461b7846e83f3 0x1b441b785150205) (w 0x2d6a3bbc8db0207 0x19bc10d85c90f3a 0x2e9c4068b350cf2 0x124408a838b0756)))) (q (q (q (w 0x1a3c61e81d08437 0x30460385bb0cd6 0x17141d641d1817a 0x7a22e2c2dd1386) (w 0x7fc34281d10b92 0x2e14199809f0786 0x86c3478c3d0c7a 0x2a2406080bd180e)) (q (w 0x7cc24885c50ace 0x2c2c58b409f8716 0xe2c1d5880d0f96 0x26ba0e8c41b083a) (w 0xfa460b86c70eea 0x159c20e841b03a2 0x12c4614860a83a3 0x22b43138c3d0706))) (q (q (w 0x86c2dd866b0d1e 0x2f460384350996 0x744544809f0182 0x7cc2b3838b0b8a) (w 0x191a04fc491022a 0x27c3a541d18b76 0x1c3405282a903f2 0xd545718b52813f)) (q (w 0x26d210dc8f5097a 0x1c544cd42a98aba 0x203641187528c7b 0x86c31e48238946) (w 0x1d4c411855904ca 0x18f604f838b0946 0x15ec25f836f1675 0x18f60fc863c9047)))))) (q (q (q (q (q (w 0x209e25e84150ae9 0x1d3231ec0a50c79 0xb34523858d1286 0x1dfc3ce83c305ea) (w 0x2552456c38b0cde 0x19f246dc0c1009a 0xdac1e283eb0b72 0xdae10080bd0f66)) (q (w 0x1a2c59e84390e99 0x70416a8349001a 0x18a441083ab075a 0xb4c1e182b5185e) (w 0x1e84320867d0e02 0x7cc21e85670716 0x1a2e3188a4687d7 0x70416a800d1679))) (q (q (w 0xe2c45688f5875a 0x250e38688db087a 0xdae2b3838b06d5 0x122c26586c504b5) (w 0x1d3451982c10956 0xffc00688230af6 0x143428a84330872 0x22b44a183ab0382)) (q (w 0x236c0f9838b0516 0xfac21e836b0e1a 0x10f429088db06d6 0x23d2006c4a30e1a) (w 0x3143a6861f0872 0xacc37581e31156 0xe2c006872903fa 0x36251870d087a)))) (q (q (q (w 0x88c08688df0eed 0x78e21c84fb0a96 0x4ec2dd811302dd 0x132426984770c8e) (w 0x2f406f81e30b12 0x7cc2bf83bf0172 0x293a0f1c4390516 0x19445c285eb0402)) (q (w 0xf1c07182fd009e 0x17a4146845f03c6 0x1aea0f1c5c90c1a 0x132c56d84f1068e) (w 0x2c2c0f1874d0916 0x1f2c3bf879d0d96 0x17d433c866f0cea 0x10f42b3838b0526))) (q (q (w 0x2d0c32041e383e6 0x159c1c581e305a6 0x2c2c61741e383e6 0x17d433c87cb0b92) (w 0x14840f182b5059a 0x78e25185670716 0x18bc5df861f0be9 0x195c06280c715ce)) (q (w 0x78c39481fd0566 0x1c34006841d0836 0x29421e85670716 0x3638c809f0c7a) (w 0xa7c2bc82a90af9 0x78e0af8880813f 0x6ce25f81b311bd 0xd72154c4df1145))))) (q (q (q (q (w 0xb9420a838700ca 0x343a7436b897a 0x17ae087821e87d7 0x6cc04f8103137d) (w 0x892081c52b0872 0x14ac0f141b38f6a 0x2541fd83a283c7 0x8444418289012b)) (q (w 0xacc3da82208513 0x132447743fb83fa 0x1b9a31ec4190c3f 0x121c43d46418416) (w 0x1aee24489308caf 0x2faa362c48d1795 0x149c44946e78906 0x21ee29489fe8eef))) (q (q (w 0x165a2eac2050ba9 0x1374140459784c2 0xc5e25083168503 0x70a440c0c714c1) (w 0x121c4ce41c3828e 0x112624384489127 0x2daa313c4830c4d 0xa943f8438f871e)) (q (w 0x114c0db8ab69157 0x14442bd85170776 0x2cc11a8413045e 0x2a645a448ad854a) (w 0x17561c985d491b7 0x29ba411c29f1045 0x82c28e800b02c2 0x3412f88ab112a)))) (q (q (q (w 0x13744b687b29157 0xffc394833f0186 0xa945aa87ff12a6 0x1d4c2d385590a3a) (w 0x296a3d9c00d1156 0x97c2d38925058a 0x1d4c46fc20b0a42 0x2e62477c7b3001a)) (q (w 0x30544b384190992 0x23d60a180c30716 0x23d2492c3ff0ffd 0x106433b48f58916) (w 0x1d3449288f48cef 0x1c3439485a70ab2 0x343d988ef0ea6 0x4ec35781708f67))) (q (q (w 0x28cc45c8257021a 0x132c1058895054a 0x97c3a5848b03e6 0x6d2357c74d0a42) (w 0x225445f8a3306de 0x3445586af04be 0x2e1453a46af8f66 0x18dc3bf8b0b12b6)) (q (w 0x17d433c866f0f96 0x124420d841d0b8a 0x159c3a586eb03e6 0x30c22f82b30716) (w 0x284c021837c8b8b 0x1474180893b0ce2 0x4121bec439093a 0xc2403486710086)))))))) (q (q (q (q (q (q (q (w 0x103407580ed0016 0xdac1be833f0ab6 0x2d34375841906fb 0xefc24e85c50872) (w 0x1ca406182b30afe 0x1dac1f28c168b8b 0x1f2c38988850756 0x9041e5862f0c6a)) (q (w 0x1d343a58143090e 0x159c06182b30716 0x50c4d982408797 0x10f406182b30e9a) (w 0x1abc39485c50796 0xf2e386800d0f66 0x20342e2c2610e51 0x120c0a746af893e))) (q (q (w 0x12fc14f89f68e27 0x1c544a482c7128e 0x12a4389872b0436 0x1cb428d85590b4e) (w 0xe2c13087170e62 0x12a45cb421b8d5e 0x86e1e5821b03f2 0x252415582c70389)) (q (w 0x1a7c28d85590832 0x7e41c587190ea6 0x138457e41c58436 0x2c041088787033a) (w 0x2be45d2812706de 0x7e60ad87231466 0x9541d582ab0df9 0x2444411851507fe)))) (q (q (q (w 0x2e45688b7b032e 0x14841c585671496 0x1174189893a8437 0x2b440cb812909ce) (w 0x1034503833f1466 0x7e45988573082a 0x2e40fd85ce89cf 0xb040a98ad104a6)) (q (w 0x173e2908169032e 0x14342ae89110339 0x139c2e786af9046 0x10742fa87cb1616) (w 0x159c10d84190836 0x120c3a584cb0716 0x12a42bf81f90e9a 0x1c643948941029e))) (q (q (w 0x53e0e283cb0b8a 0x1c6406185030d3d 0x53e0e2814f0ace 0x1aaa0e2c3030651) (w 0xd0c1d2874b0906 0x12a4549805d0432 0x1d3c1e5814f04c6 0x1414288825a80bb)) (q (w 0x7e6640869c829f 0x15ea10dc50d0af5 0xd0e1ff82d518da 0xf2e26884cb1709) (w 0x139e1b789210ba5 0x24ea281c9ed08d5 0x5c22e2c42f09ba 0x1b0c26d45cf8916))))) (q (q (q (q (w 0x41e075810689b7 0x88a34fc80911c5 0x1e7434f46ab8226 0x1a7e08a86090c0e) (w 0x17404c825f1031 0x13fc47546c3801a 0x8237ec0c3130e 0x11ec06c8515011e)) (q (w 0xa0419481630072 0x17041bf82d509c2 0x23e1df845f0602 0x90c36484af086d) (w 0x1d340a184cb086a 0xcfc0378385011e 0x124459983ff082a 0x7cc152838b0e96))) (q (q (w 0x106c20e84190e1a 0x2d5406182b30dd6 0x10e45a6837c811f 0xb4c0d3812282c7) (w 0x17e4474863f02e2 0x9042dd86330f02 0x1d340a1848b1102 0x23c21e81630247)) (q (w 0xe2c1df853f0a7a 0x14ec38681f30432 0xacc3758419054a 0x23e3a987290186) (w 0x5bc0a081431709 0x23a44428a7501c2 0x43411e86330c6a 0x23c117823503f6)))) (q (q (q (w 0x7cc15986eb083a 0x28c04e80c3054a 0x1b0c394870d0ea6 0x17404c838b001a) (w 0x17041808944811f 0x28844a6416f8e9a 0x12740b742438286 0xcfc1c282430e9a)) (q (w 0x253c1ff840d082a 0x1c34152874b0922 0xacc375841b083a 0x128c0b1416f8186) (w 0x10640b7843d0246 0xacc06186eb03e6 0x1d4c39480a3013a 0x3436182190e1a))) (q (q (w 0x2641c583bf011e 0x128c195400d80ba 0x343a7408f85da 0x169c28d8676801b) (w 0x1ffc46e87d88247 0x138a0b1c2a50ab2 0x8ca0b7c42f058e 0x2bec0fd860710aa)) (q (w 0x1bc58c42438f0a 0x2d721bfc06306fb 0x2e6435a84c909ba 0xaac11e842f0c66) (w 0xcfc119858103f6 0xa945aa816312a6 0x169c28d80990186 0x17449e87290e96)))))) (q (q (q (q (q (w 0x58e00683eb0e9e 0x169c46f84970509 0x125c26e8a36886f 0x48c12144e38872) (w 0x138c3a681430916 0xa945aa8827067e 0x156404c838b0186 0x10dc0f987290b4e)) (q (w 0x1c3402e83eb02c6 0x28d2006c00d0e9e 0x1e22091c33f09c2 0xc042e24163986a) (w 0x13644f889e28487 0x146c3dd43eb8566 0x13862b4805c886f 0x1d341528a8f0aa9))) (q (q (w 0x98c02e8099074a 0x3425484e11526 0xbb402b800a8a77 0x15e52486d713aa) (w 0x15c3a584830799 0x26413182190a76 0x3427084a900ba 0x7c40f68618801b)) (q (w 0x17643187dc80af 0x1c42006c00d0e9d 0xf365a2870f090a 0xe2c41683430755) (w 0x1b6c3e5807f0902 0x1d321a1c00d0a6a 0x1c32270c70d091a 0xb34487453b892a)))) (q (q (q (w 0x15564c2847a8a7f 0x1706283851504a9 0x1716006853b00fd 0x1e822fcc7e50e99) (w 0xd0c06080bd0516 0x10f41c580a50b06 0x1b6c3e586e50bd2 0x3429a86d90efe)) (q (w 0x19de28685788687 0x34361cb7300fd 0x145410888ba8daf 0x1bae0ad881d1602) (w 0x20a387c48f00fd 0xdbc12d408383c2 0x2b9c295815b03f6 0x2f43a684bf0172))) (q (q (w 0x12241a185830182 0x171403f838b0e32 0x1b942f486d7087a 0x1b643bf86db0f96) (w 0xd0e2b4800d0a6a 0x1ca22c1c4890e99 0x17142b487190bfa 0x17f61a1800d0dae)) (q (w 0x17f43b185690dc5 0xd0c2e2816900fe 0x2e455f4343801a 0x3460886528bfb) (w 0x160c2e286d70686 0x1ca2371c00d00fe 0x17141a1809910da 0xa944d847118dae))))) (q (q (q (q (w 0xffc096852f0b56 0xe2c36d87cb0752 0x26429a865305aa 0x342e283430dae) (w 0x3b400547138dc6 0x2a344788419067e 0x4b44388b7d1232 0x1c44389855907fe)) (q (w 0xe2c36d87cb0752 0x10e429a865305aa 0x12042e283430dae 0xd0e00686e300fe) (w 0x341a1858300fd 0x20243ba8a9e801b 0x4741134343822a 0xf12113c1e9044a))) (q (q (w 0x20245bb43a98182 0xcb433f8b1c8b8b 0x182c2c683810e06 0x182c2698af28c17) (w 0xa4c166869f1122 0x182e24881f3051a 0xf143e983930795 0x18843bf879d0792)) (q (w 0x37c027860b044a 0x182e08a804b009a 0x182434f88090321 0x4540f9860b02ee) (w 0x171450e41918922 0x16e4380460b8922 0x162407283930402 0xcdc2a585f10592)))) (q (q (q (w 0x182c25584af0af6 0xbf41c9890c8be3 0x2fb432a85bb0b8a 0xb342f884d30c8e) (w 0x12440f9828b051a 0x16145f6860a8be3 0x16160f982af056a 0x13406f804f0be1)) (q (w 0x2fb427d82068be3 0x20242e2879d0446 0x17c40bb86090c0e 0x10742c281b3051a) (w 0xf8420981910836 0x117c00687350ea6 0x1d3c248811503e6 0x1d3c2d388a68323))) (q (q (w 0x343a581910e6a 0x64638687190a56 0x6460c8849d0e9d 0x2dd20a8c02f02a1) (w 0x1ca20d9c5590b4e 0x8c51c41918322 0x115459e81b70ae6 0x1cd417483f9114e)) (q (w 0x161624b851d0872 0x6463a78191001a 0x1716055839b1001 0x3442f8c0550091) (w 0xef2329c1610612 0x1a7e17888ff0046 0x1afe2ac86bf0f35 0xcfc1dd83211519))))))) (q (q (q (q (q (q (w 0x233400580b1150a 0x58454e84c30b56 0xa9c28885170426 0x11bc2e0825504a2) (w 0xc86297826b0a56 0xc8619082c50b55 0x11be11082ab0c45 0x17c60b083090be1)) (q (w 0x65c1a1809f0e95 0x1b6c29d86d10826 0x27e297826b0e6a 0xc8629784130641) (w 0xa7a311c00d0e69 0xeec07d851711c2 0x104c17580610162 0x188c04f86d79466))) (q (q (w 0x14bc006853504d6 0x2c407d409f8322 0x1b5c19046e380c2 0x14bc135809f0c46) (w 0x1ca438687190322 0x646037810a813f 0xc8648586e30015 0x1c4621c849907f1)) (q (w 0x1c4e08681150e96 0x1c5e0d481a109e9 0x56c13085971055 0x1c8e13088fa8b2f) (w 0x17c07e4763893e 0x188c3b1874e81fb 0x1d8e394809f0a56 0x11dc34e81e310f9)))) (q (q (q (w 0x14ac2bc86770a22 0x16243a9478782b6 0x152c23b84c9059a 0x14ac20985790cee) (w 0x1e2636c879d02b6 0x1e862ac84130af1 0x1e2629a86230f12 0x156434e85610f0d)) (q (w 0x140420985790cee 0x172431187890442 0x14d437286d90efe 0x62402c8a328ac3) (w 0x43414f81f503c6 0xa2c110822503f6 0x14d437285c90ac2 0x2a722b0c71902b6))) (q (q (w 0x22ec08681890362 0x7ec28a82110446 0x56c577855902b6 0xc8428a88068423) (w 0x56c2958aef0422 0x2c407e42118826 0x84620982111466 0x60c5b885011481)) (q (w 0x844145829f0442 0x1b642e4877f0e6a 0x56c00685350dca 0x4bc47f42118ab2) (w 0x84438c46778872 0x1d8c2b0852f0b56 0x7d44674211813e 0x20c5dc456189be))))) (q (q (q (q (w 0x1d8e32382268107 0x8823c3c2cd044d 0x128404f4789859a 0x2bb204fc7290422) (w 0x882108c28b05a2 0x9cc37247b383fe 0x2f5a139c0c30a6a 0x2e0c29a84c9179e)) (q (w 0x1e0461980c30f3a 0x9b460f47bb8186 0x2a040e38c1d034e 0x1dfc5db823f16be) (w 0x1b6431b85e90b92 0x7f43fc85350dca 0x1fe44e387d38186 0x2d7c38c80c303fa))) (q (q (w 0x14d437286370bd2 0x13123ecc09f08be 0x6744f080e915aa 0x241a262c1f703ea) (w 0x1ba433847dd8156 0x6240fa84c50872 0x2c0ae849f0a3a 0xa2c08686e30fba)) (q (w 0x202420982210446 0x7f455f862f0e9e 0x30c071804b0afe 0x6ce20981b28313) (w 0x343a787350ea6 0xcfc5f98952898b 0x169c5348581084e 0x62439a46e38ea6)))) (q (q (q (w 0x131404f87d9001a 0x1f643a741898fb2 0x131428e86e2898b 0x1e045db8abf0556) (w 0x6242f185e11012 0x1c6404f81fd0186 0x131624e88fa8313 0x1b8e28e800d0e6a)) (q (w 0x1d3a3eec51d0989 0x27c11b82650dc6 0x229a04fc7d90312 0x1e5a0c4c51d093a) (w 0x104c40083bd0d9a 0x1a7418983ba8d9b 0x1b8e250850d0a1e 0x2e2c603838903f1))) (q (q (w 0xd0417183370776 0x1b3425086e30d82 0x28cc08141f98826 0x1dfc0fc849b0cee) (w 0x1d3c29a84130db2 0xefc20d841d0e52 0x27c050857f0132 0x152c4f3847e8207)) (q (w 0x1e744e5850d0a22 0x1f520fcc54b0efe 0x2c245dc82f50992 0x12841c4855488ff) (w 0x1b041ab83bb1716 0x7e423f84130aea 0x14d436c877f0f3a 0x1ca43a7852b02b6)))))) (q (q (q (q (q (w 0x40e081809f0132 0x5da0fcc2ef067d 0x14ec0f980e10e26 0x1b94306870d0e9e) (w 0x27c081874f0a6a 0x40e554800d0e6a 0x1b442f882a70641 0x1c62190c4130dae)) (q (w 0xe6446541038206 0x1d3a23fc4130ab6 0x40e081871904e6 0x9ce08a810f161d) (w 0x127c28e87230e51 0xf141c48b1a8aab 0x127c2cb8b508be3 0x1cd42aa81028b2f))) (q (q (w 0xac5c24555801a 0xe2417583c70016 0xf8440085c5077a 0x26c209845f083a) (w 0x104c2f880990142 0x2eea015c77f0132 0x16162c2874b0922 0x161206dc0db013d)) (q (w 0x36c015860701c2 0x27c006870d03e6 0x2a015c5550206 0xedc18482eb0736) (w 0x12741f0832d065e 0xe6c403800a81b7 0xedc1de801f0a26 0x147424e83e101b6)))) (q (q (q (w 0x36e13284c4803f 0xcfa015c02b0c45 0xb8c38e84c586ea 0x20041de83890a26) (w 0x106423f83e1003e 0x18dc44287091072 0x127c1598abf0c6a 0x7f4061851d0132)) (q (w 0x8dc28e80db0826 0x188c04f81030056 0x40e5c9833e8057 0xe6c1888c570015) (w 0xedc00f82eb0a26 0xc4624e851d077a 0x9ca015c02b0e31 0x3dc2b0427383fa))) (q (q (w 0x104c190884504d6 0x26401587530e52 0x7d40f240f7813e 0x137c0f2c06d0e1a) (w 0xb3410f884504e6 0x2edc15882ad0556 0x7f4061823f0276 0x14d437286370b92)) (q (w 0x28407b874f0ea6 0x26401584130136 0x3de0068735013e 0xc42139c2e30775) (w 0x26407b841307c2 0x48c4f44311813e 0x144c1cc82e30e3a 0x7c40083bd0712))))) (q (q (q (q (w 0x104c28e849f07c2 0x147406d81fd0186 0x1cc404f809901ee 0x2e6200fc02b0622) (w 0x7a04fc4dd085e 0x40a00fc0f70366 0x310c04f829f12a6 0x7c39f85a70ab2)) (q (w 0x7e07b802b001a 0x1c62015c40f067d 0x1024015409f803e 0x106c1c883c48057) (w 0x3de1c98b0481b7 0x40e15b813d10f1 0x1312091c06900e5 0x31c4c041b3869e))) (q (q (w 0x4540ee87e08623 0x19a404c87ea83bb 0x210411243218686 0x213c11243438cd2) (w 0x1ed43f0434f82ee 0x131641785ca881f 0x15561128201132d 0x158620483990769)) (q (w 0x2c8a0cac1950cb5 0x16160fe848d0286 0x16122e5c1151355 0x2e8429b45858186) (w 0x8fc27e85028be3 0xd8423d450391d6 0x1bf4280850286c3 0x1d2c2e5874c8a07)))) (q (q (q (w 0x172e38c874f0e1a 0xeea311caa50449 0x140a32dc45b17e2 0x19de0a185038186) (w 0x24ba360c7c5176d 0x2e42366c5b109f2 0x50c2f846d18286 0x1d342c287288be3)) (q (w 0xaac2648bcd147e 0x190c36582d309e2 0x1c6429986e50dc2 0x1e6c35f84ab11b6) (w 0x7cc2ac828b0a76 0x1b5e209870d0ea6 0x143428782e90cb5 0x196e35d84ab0aea))) (q (q (w 0x26ea371c09f0e99 0x1dd419081dd0a1e 0x27c32d874c83bb 0x172436581dd0e96) (w 0x14cc37286db0dc2 0x14ec46d82a70e32 0x1c340f986d70516 0x1e843a941dd8826)) (q (w 0x132c2f8432183ba 0x12ac35d86e28be3 0x86438681f30642 0x14ec29986e10d96) (w 0x104c46d857d0e32 0x2cc5d441dd83ba 0x155433443218826 0x1eb22aac1150fc2))))))))) (q (q (q (q (q (q (q (q (w 0x13c232dc4cd05ee 0xe1419f46699266 0x2e02371c3870daf 0x31461c46fd8996) (w 0xbd41e08360818b 0xf061c28ae486c3 0x1f4a389c38515e1 0xda42328b850142)) (q (w 0x19543014369806e 0x1b363ce86cc8c07 0x207a38ec153119d 0x26ac223810d05aa) (w 0x1c8e21a857b0956 0x11323cdc4a707f1 0x1b62009c0110026 0x5e412d444d8d9a))) (q (q (w 0x5e628a85070b82 0x1b36388812d013d 0x1c8c086850f1229 0x1e8621a852f1326) (w 0x19923dac9d31841 0x1f1627884f3095e 0x15523e9c4ff1875 0x12ac257857b0516)) (q (w 0x15563a587190b96 0x155415280b30f41 0x1b6c3ba85c9001a 0x1b9436c882f17fa) (w 0x1d2c2d585590a72 0x77429784890e1a 0xe6446645558826 0x5bc1b5833f0b97)))) (q (q (q (w 0xf8a3d0c559053e 0x149c2ac882302de 0x13c4264877707c7 0x15ec25584bd097e) (w 0x161439485270f42 0x7cc29c86e10d96 0xe040e245858ab2 0x5dc601833f0096)) (q (w 0x12f41cd83990016 0x43409a84510956 0x2cc4eb857b1652 0x15642c28719054a) (w 0x77429781f30b56 0x1b8436586e50c1a 0x104c17484890a72 0xc92025c70d0aaa))) (q (q (w 0x96a0bbc32f007a 0x12c3a641c581a2 0x16ec0628a288097 0x316156864b0c26) (w 0x2dfc0a581a10d75 0x24a45c082f917da 0x10d4265897b0cb6 0x1e7441786db0eea)) (q (w 0xabc37086cb0db2 0x23945eb4451856a 0x1b9431b80c30566 0x1722aac6d90f3a) (w 0x28cc005881b015a 0x17612e86411342 0x17602e82c10c09 0x192c04d80a10b75))))) (q (q (q (q (w 0x7f4166817f0442 0x2f447c45859142 0xbe45c746058726 0x19623d0c9290f5a) (w 0xae41c8827904ea 0x1c2da863b0cba 0x30417c83c884eb 0xcfc1a082748573)) (q (w 0x165421784270c0a 0x1d4c39485270556 0x18161c98b6084eb 0x9d430fc61f0f41) (w 0x1ca421a8c3b0ea6 0x18ee050878684eb 0x1b6c15c860504ea 0x161421a8c3b0cb6))) (q (q (w 0x172436c877f105e 0x1e2213ac5390dca 0x1e8232ec2010136 0x1eb417c865d0c76) (w 0x9d231dc4351876 0x132447985a50832 0x161439485270c76 0x20bc3bf86e50b92)) (q (w 0x1d4c2ac85390db2 0x2cc39142758556 0x161638c8413054a 0x1b6c3ba816904ea) (w 0x9d63a985590a72 0x1b9431b8bb70b09 0x161629c86db0eea 0x79c1ad871d053d)))) (q (q (q (w 0x191c3b182d30132 0x18143d085bb0992 0x1b942e4864302d2 0x14e436c882f0efe) (w 0x187c39441e78e52 0x9c41f8819486b7 0x2140bf86590442 0xe4c05e82010136)) (q (w 0x159c0f3841906b6 0x1b942e486db02d2 0x10d429c86d9105e 0x842042c7530ab2) (w 0x89c16d865f0706 0x474050844b0ec6 0x1dd437285c9010a 0x10d437086cb0db6))) (q (q (w 0x14e436c882f0cb6 0x1e82042c7530ab2 0x1400082b90c7a 0x20bc3bf8169010a) (w 0x1d4c2ac85390db2 0x2b2427840058e52 0x6fc0f684cf053e 0x1b843658413000a)) (q (w 0x1d4c2ac85850a72 0x1402e8718800b 0x156413a85850e52 0x1d2c2fc804b0ea6) (w 0x15540b48450800b 0x269c4ef405d8a72 0x24a44e882f90f8a 0x132c32d897b1702)))))) (q (q (q (q (q (w 0x1b2c3ce816900ba 0x1b6441785550dc2 0x14025874b0a72 0x113429840058bf2) (w 0x1174519817880bb 0x2162538a0708aa 0x18dc5db82cd0da9 0x29d20bcc5390dca)) (q (w 0x7c425584f106d2 0x2e2c062838908aa 0x26404d80a10776 0x8fc17484a702f2) (w 0x30c0fe8bb713c6 0x1b643bf86e50c6e 0x104c29c86e10d96 0x11fc19f417982d2))) (q (q (w 0x2140b784bd07c6 0x149c17482c51046 0x5e439484130ab2 0xe0402f8b38832b) (w 0x21425584cb09de 0xba425386af0582 0x5e439481950ea6 0x14e437086cb0826)) (q (w 0x104c0598b8a810b 0x1c6409682e90f36 0x12c0028489010a 0xc8404f40058e9a) (w 0x12025c0050ea6 0x2aa40254085813e 0x12e297808511b6 0x8ca0bcc2b30f75)))) (q (q (q (w 0x15ea0cac57b109a 0x5840e241e786ae 0x9742958bd882c3 0x114c11941c582b6) (w 0xcfc1848af68423 0xe6c1cc800b100e 0x2cc59442278a12 0x1b340ee8573044e)) (q (w 0x1264174845510de 0x1c4404281350872 0x1d62002c04b000a 0x652025c75d0892) (w 0x143c28b8a9d06ae 0xa9429e8977077a 0x21620980b3115a 0x11cc0cac37909d1))) (q (q (w 0x143c0a783d903be 0x776293859f0b42 0x89e18284a108f5 0xeaa138c3950cb1) (w 0x127423a4275908e 0xb0609e8c008573 0x162216dc4ab1209 0x17243ce86fb1402)) (q (w 0x7f411083fb0c42 0x10cc22b43218a9a 0x1ad40b88469021a 0x1244278417191d2) (w 0x252c11f435b895a 0x7f404d80a10582 0xadc0a3871e86d3 0xe5628388608727))))) (q (q (q (q (w 0x2e8a023c04704b5 0x29ec43c43e38de6 0xfee282895087e3 0x2a224c40b0b95) (w 0x140a226c0d7019e 0x2e1a228c14905f2 0x16aa229c297051e 0x13a62be857b0ab2)) (q (w 0x147421c849708e9 0x14f614c85ea8a07 0x1556159854d10b1 0x20a437a8a79118d) (w 0x186435e84ba8ae7 0x15ee24b84588977 0x2ba22bec29505a5 0x11722c2c261093e))) (q (q (w 0x88408684fb05b6 0x1b0216dc295044a 0x1439a45cb83fa 0xa5459b45eb801a) (w 0x15343d785888c3f 0x18f63db841e8c77 0xef4323c3ff0ae1 0x1976244807e8cb3)) (q (w 0x196616a84450cb1 0x1abe2348a2708cd 0x29d235ec4f70dd9 0x12b42b946c191ce) (w 0x1b3606a8aee8ae7 0x89a1d3c3a70ae1 0x106c1d442278a52 0x26c20285bb0722)))) (q (q (q (w 0xea633080a1014a 0x139a376c02f01c5 0x12cc2b544e781aa 0x1bce2d389628ad7) (w 0x11ec23a81df09d5 0x1b4624586d08deb 0x3ca388c49d1425 0x128c430471d80c6)) (q (w 0x230435e86748e3f 0x12b45bc46758756 0x46c64a46bd892a 0x1c42391c8b10532) (w 0xf841da47118a3a 0x1e6e25288608f0f 0xca23d0cb2f10c1 0x6dc1a98137003a))) (q (q (w 0x288a3d6c86108aa 0x79a3d7cc4909a2 0x16ca0f3c50d06aa 0x15409147b78136) (w 0xe2c360877a8f77 0x12741808a188d83 0xd5c22785408f8b 0xef43cb85090a1e)) (q (w 0x10d444f444f876e 0x50c47b47978286 0x173e0f985ce8fab 0x1ec23ecc1f30af9) (w 0x1bdc10f87e189f6 0x29c435686a90b92 0x191416f46a9895a 0x334069800a8d5b))))))) (q (q (q (q (q (q (w 0xde41bd83d08def 0x1fae5b18a128fcb 0x1a62406c43516b1 0xe6c50d48198872) (w 0x207e1b38bbc9037 0x2eb2411c1fd0c3d 0x39c07a48298692 0x3d413e80fa9057)) (q (w 0x203608a880c84fb 0xb6a2bdc4390af5 0x7e216dc5c90f06 0x102c1db482d884a) (w 0xe6c05683b69073 0x2e740bd85029083 0x15143a8417b8872 0xce41ba87c4908f))) (q (q (w 0xf2215cc2b90dea 0x30c3bf8bd111a6 0x1f16536847c8793 0x134414782970d4d) (w 0xacc0f983770aaa 0xb1437945558922 0x50c4bf87c48de7 0x11f623e86b90c6e)) (q (w 0x26642128a0307a9 0x1f1606a83971586 0x1ace31b86b310ed 0xb02426c0d504c9) (w 0x1acc381484f8406 0x422359c5890e12 0x3a4079485581d6 0x2166086896081d3)))) (q (q (q (w 0x22c1e983f70a31 0x33400543f7810e 0x35429683d890c7 0xc7e18f83bc90db) (w 0x1692438c54d0db9 0xe5c1e7446d88da 0x1baa440c51f07ba 0x144c38f4895835a)) (q (w 0x1c7e1f08a9505d2 0xcf41b88881082d 0x1e74615437186a2 0xcfa44fc4cb105e) (w 0xc92450c4250856 0xf6c56182e91406 0x22b65be800a9157 0x93e28b824f07b1))) (q (q (w 0x10e424c81df08f5 0x13942758529060a 0x22e63f2893a89cb 0x95a460c30d152d) (w 0x233e2968213019e 0xba41cd80ab0775 0xb8c20883b491a7 0x6ac5f248dd9142)) (q (w 0x237e05887908357 0x2ad455380870015 0x239606988c091c7 0xff2465c40b1195) (w 0x1da044c3b50112 0x78442d407780d2 0xff62ac859f161a 0xf7454288e313dd))))) (q (q (q (q (w 0x13dc36448e3872e 0x239e15984cb0d66 0x231e3ba8783118d 0x15ea474c1e109d5) (w 0x5f40c0847b062a 0xc5628e84390946 0x1074614834d0c39 0x288c2c4856d0ade)) (q (w 0x17243ce86fb1702 0x1eda477c54d0c42 0x13ec29e47b78142 0xe1c3dd48f1915e) (w 0x14ac1848c568f77 0xfd61d083f491e7 0x11da2b1c3a10ac5 0x8bc123881d11d2))) (q (q (w 0x23d6105852b0512 0x82c117824b0b7d 0x228c0f0825a8b7f 0x23d20f0c52b02be) (w 0x1a6412d837904f6 0x66410584390a56 0x2341cf839b0a1e 0x91c11748f58122)) (q (w 0x214a123c20b04f6 0xa24495829d0452 0xe6c28781990872 0x11da048c091073e) (w 0x234048824711ea 0x1a62048c4390a56 0x24428c88a90dd2 0x66c29584390416)))) (q (q (q (w 0x8ac429419b8332 0x66c2df80871256 0xa1c2ae827f0506 0x14ac0cc80910a32) (w 0x8ca048c20b0872 0x4cc22b81b90152 0x82c21c815f033a 0x1664474419b8122)) (q (w 0x21c046825b0a32 0x11dc34c83790416 0x66e29584390336 0x4cc22b81b90465) (w 0x67406581e08453 0x10e4048819b0452 0x10e447940918416 0x10e45a680910016))) (q (q (w 0x4d447f800a8123 0xc3462b40cb8016 0x1264048419b8a56 0x159419e84ea8123) (w 0x586295816083c3 0x2a06bc0d71239 0x1c32114c0a9015e 0x7e422a422b95b6)) (q (w 0x91c260857a848f 0x7e624b843903f2 0x1e7437286430299 0xa542a689050db2) (w 0x23f20a6c6db0f06 0x1b643bf86e50c6e 0xbf430187da848f 0xce419d843084f7)))))) (q (q (q (q (q (w 0x5ee24b817a84ff 0x4d4117820f0015 0x1f6c11f4283846a 0x6942b64287847a) (w 0xeb20d2c29705a6 0x221c12042899016 0x5ea14ec38b0186 0x14b44e6417b88be)) (q (w 0xcf61cc88ca85a7 0x9ea1b8c37306e1 0x12343da427b806e 0x1306243880c8863) (w 0x17c2275c4870f2d 0x147415c455d8916 0x159648c88ac8573 0xcfa2ccc2131159))) (q (q (w 0x101444b45bf81d6 0x17c630886870ee6 0x15be2a783e50add 0x1162301c54d1169) (w 0x1a6624c861185da 0x9b6137826d0479 0x14a421c84990f99 0x1ba603287ba84df)) (q (w 0x2b2a3b9c2b30d65 0x207c1e247978156 0x29423dac0c314ea 0x28c07147bb84c6) (w 0x69416047cd809e 0x81410184fb0472 0x80e2aa8602834b 0x8e600680050e71)))) (q (q (q (w 0x18f22aac4bb09dd 0xd242b547db87da 0x8f40d282408ad7 0xc1406c41a58566) (w 0x6c011832b0b0a 0x21c4fd80b7004a 0x18dc3828a3a8037 0x8e15986b90d6a)) (q (w 0x7cc47384ab02e1 0x9624584cb0286 0x2862043c4cb08f9 0x247205bc32506aa) (w 0x204c407417181a2 0x1ae6245893088fb 0x5ae31b864302d5 0x3e408283f3082d))) (q (q (w 0x38c0b687e881f3 0x1e1434285e90b92 0xe2c06180a50ed6 0x278c062410583fa) (w 0x157c075846c818b 0x157c213859e87e7 0x8a40928a7c882f 0x91a236cac1145e)) (q (w 0x82c41d402d805a 0x1c16181832c848f 0x8c4145810d0dfd 0x283237fc4ad045e) (w 0x1dfc5ea480b8612 0xd4c22e480d8f02 0xb9440283250302 0x25404985188303))))) (q (q (q (q (w 0x2560938af88127 0x61c32681b10635 0x2c2424d86eb0252 0x22a4441412782b6) (w 0x11cc2d24187833a 0x15642d6431b87b2 0xb142168c4488e7 0x10b42d681dc8c9b)) (q (w 0x11aa375c0d5058a 0xe2427e823f13fa 0xac42eb43898a02 0xfc61f885329027) (w 0x1dea40fc36708cd 0x5ac43347f78fee 0x49c041416b8b92 0x2a041c15b1602))) (q (q (w 0x22f42d841279182 0x20ee102884e8b63 0x1d123d3c0b10f4d 0x25a2a0c5410a3e) (w 0x2ac07389990a16 0x1e9c0054097819a 0xf6c1cb87df012e 0x51c0e1860e812f)) (q (w 0x70e15b81c909b2 0x157c21180ed0fe5 0x72631b896a81db 0x1faa15bc05b1919) (w 0xf6c3e2460f8872 0x1fae0d482248f8b 0x1d12427c0a50e71 0x17ac3a042398472)))) (q (q (q (w 0x1f1629687c490a7 0x15ec22b82ef098d 0xf3a441c4970872 0xc14272839f142a) (w 0x204428e800b062a 0x221e24b84391766 0x6ea441c1371105 0x6e63b684570372)) (q (w 0xcfa0ddc28d0ef1 0xd6452945638ac6 0x10e434f886505e2 0x1474378800b092e) (w 0x7e419f42f18872 0x1bc40f0855f09c6 0x6640cb84390a3a 0x29fa0fcc0911106))) (q (q (w 0x23b21acc55f0742 0xf7c54d44e3898e 0x84c1cf8a7e8d3f 0x125c21c819b137a) (w 0xbc42c885a88337 0x10e447983e10312 0x109c0834189892e 0x4dc00e869e820f)) (q (w 0x244529857b036e 0x10e454842f1892e 0x164443e46f1892e 0x23b40cd819707f6) (w 0x24424b843908ae 0x22cc19f419b9556 0xf7c3f2819b06ae 0x147417880d50de2)))))))) (q (q (q (q (q (q (w 0x27c2d4419b8e52 0x24455582f18e82 0xfee27d890486af 0x1be422b82210956) (w 0x19e4410810d0b92 0x2941c583ad0512 0x62439a4289852a 0x10dc3a887410512)) (q (w 0x1c6424b843906ae 0x2cb443041898122 0x4dc00e84970872 0x15ec0488a53036e) (w 0x19e604f874086af 0xb540c48a3705e1 0x10e4555867906ae 0x174a0c4c091092e))) (q (q (w 0x15ec43081b704fe 0x217c125831314a6 0x62421e845f0b52 0x125c23b84751146) (w 0x75a125c4390a3a 0x138c56683530632 0x10e443e819711da 0xec428c41d7892e)) (q (w 0x66414481e10e6a 0xce443084e305aa 0x11ec37a815f048a 0x92c2d4885f03ae) (w 0x10e421e851d08be 0x1c643a88189092e 0x7e4005415f8122 0xa2439a82ef10ca)))) (q (q (q (w 0x1c6424b843905aa 0x15ea0ccc7510122 0x10e452c81990f5a 0xe8a0ccc091092e) (w 0xcec0c3800907c2 0x15ec43081b7026e 0xaa4048843914a6 0x6240cc8313092e)) (q (w 0x125c21c815f146e 0x66c3a087290336 0x61e006874082bf 0x2440cd867902bd) (w 0x23cc2cc415f8e52 0x1ca40af82610106 0x1612041c439092e 0xde418c8afd112a))) (q (q (w 0x147434e8477062e 0x57e0ad8261093e 0x2540d68a7d0ce5 0x145442e836f02b6) (w 0x2e941eb8672812b 0x57c2cb815b012a 0x256130849f1662 0x1ca20afc15716e1)) (q (w 0x1e5c0054095812a 0xbac00541899516 0x2a0c38c41998656 0x6b61fd82208337) (w 0x75e08a88090685 0x168c3f881710015 0x82c12f88e11192 0x2a14226812682e3))))) (q (q (q (q (w 0x27ba093c4130b8a 0xc1415c41e18826 0x49a0fcc49d07be 0x103a122c39707ba) (w 0x7fe0ff828d055e 0x12b43ba878310d5 0x9fe3ee87348497 0x1c343a581710335)) (q (w 0x34452874082e3 0x1ca413f81710ea2 0x1f3a0b8c083012a 0x7e41ef819b8a26) (w 0x1d04122884d0de6 0x1ef204fc25f013e 0x1d42122c52f07be 0x97c38c8a83013e))) (q (q (w 0x1ca43a5870d02e2 0x2222041c083012a 0x256405800b05d6 0x1ed204fc8c901f5) (w 0x1e043bf85e7111a 0x188431484030802 0x30c052877b0c4a 0x343a882950716)) (q (w 0x9fe0f9835a82e3 0x2272144c76f0bbd 0x16a455842a983fa 0x16c02a800a855f) (w 0xe5c1ee83b48573 0xbc601887b485df 0xcac23c81b30659 0x1714058800a8367)))) (q (q (q (w 0x16ea0f0c8e503c2 0x5fc32580c7002a 0x8fc5b6821f0442 0x7f431b85c910f2) (w 0x18dc3bf8a42802b 0x2afa063c6fb0dde 0x106405c858d0c62 0xc5e15983cf07aa)) (q (w 0xc141ef84790992 0x21ea18cc0830a3a 0x2afc44c80b90276 0x61e0c387348677) (w 0xacc1bb84d30405 0x902101c49103e6 0x20e21a1c23d1076 0x196412543538732))) (q (q (w 0x92e3c184ad118e 0x24b21abc62d0af5 0x25c42d44377900e 0x2ae21d1c51306f3) (w 0x20c11b83df0336 0xec62d383fc8337 0x821eac387065d 0x2b8440a81010452)) (q (w 0x144c1e7819b0a2a 0x1eec04182371572 0x61c152851d060a 0x1b416381088043) (w 0x28bc464871c8203 0x2a407381010213 0x3ac0c181088337 0x18c51741098abe)))))) (q (q (q (q (q (w 0x2a1ebc10101e6 0xcfc1fdca090dd2 0x1274121819b0212 0x19441541098ea6) (w 0x842d48aac87fb 0x1f340d2440f8e32 0x18fc37785e10c6e 0x30c53a880d0d0a)) (q (w 0xff20d2c38b0566 0x10e450c80b70452 0x285c405800b0e22 0x1eec24e8083046e) (w 0x3e43078a10816f 0x8a4031805500d2 0x4244648a2f015e 0x147438a80eb0306))) (q (q (w 0x12743dd8083046e 0xcfc2af857f0042 0x2de12180b7070e 0x18dc60787cd0685) (w 0x2034342863f0bc2 0x1c3405b82f514ea 0x30c39a838b0f76 0x191c07a40f98106)) (q (w 0xfec3a580e7095a 0x165438a817b00ca 0xb3418482290212 0x15fc33e8783016e) (w 0x39e24e8aad01f2 0x39c53a82f5016d 0x1d0420787350716 0x1c6401080830ea2)))) (q (q (q (w 0x8dc1d18ab8816f 0x2dc28e83050106 0x1c6455687bb0042 0x104c12185a88043) (w 0xb8c205833f155a 0x1b5c04a40b79036 0x2dc05983530822 0x2de0108719093a)) (q (w 0x10e01c80430365 0x2541c28353067d 0x127442080b3039a 0x8638c8021016e) (w 0x25628b83b30421 0x2de3e685e51385 0x80c5f38a310ed5 0x1e0c4bc877f0d9e))) (q (q (w 0x30c30486070c1a 0x31c62540e783e6 0x1ed2063c83b0582 0x1e0c4bc877f17ce) (w 0x27407185e30bc2 0x7bc0ba8141018e 0x31e06180b70716 0x18f207ac5530c79)) (q (w 0x262453a40f986da 0x1c0c31b867f0482 0x30c1598ab30e12 0x72438441098106) (w 0x30c1598ab30212 0x10e41ab41098106 0x6c403a4183892e 0x2b3418e8323098e))))) (q (q (q (q (w 0x10e422b857b0306 0x42203ac021092e 0x10433841098a9a 0x15ec03a83130e22) (w 0x1c6411b8a2f0266 0x1d4c26f80830872 0x843a884c90212 0x8423087188083)) (q (w 0x5ec17a81a480eb 0x1d438680410a06 0x61c39a87510106 0x10601083df0e82) (w 0x140427c8b270479 0xf7c01040758566 0x81407285b88213 0x1ed42da85ed0cfa))) (q (q (w 0x100c2008c6b0c36 0x20f20bdc38b0186 0x19d446188c502da 0xd94625817a82db) (w 0x1e0c365827f1806 0x10043da867d0d02 0x134070816d0806 0x7cc07380b7018e)) (q (w 0xe2c06184ad0922 0x1d443a5845f0e1a 0x22d205bc7410106 0x31e20182d70fa2) (w 0x11b40ab83ef02bd 0x98c41289030ea6 0x14740c3849d016e 0x42402080210e32)))) (q (q (q (w 0x8601083e10e6a 0x10610c801f0e81 0xcfa05bc3df0042 0x782073c40d082a) (w 0x86439a8679072e 0x3f2084c0b70042 0x2844196837301ce 0xc641e7801b02fa)) (q (w 0xe940fc85130f9e 0x12742a38265086e 0x91418282370a3a 0x42422f82190cf2) (w 0x20c01080b70ace 0x2df444389b68037 0x10dc33c82650036 0x147405b849d0a8e))) (q (w 0x8410c8083046e 0x27a4336833e8037 0xc540ab832d06ea 0x2b844db826f0302) (w 0x12740418237060a 0xb79022 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102516093015),(3,220453289377796),(6,16979255381),(7,10920940892388331790341),(9,13134568226422339477509),(10,130869946607432654112858150),(13,16980582631),(15,1139537711398051893),(16,16711999540),(17,1616862092596797462),(18,128456928654698691613351977),(20,623991905946860888497117528197),(21,139103053717710),(22,1697904891965546503),(32,139103724814389),(33,70126220915314025257164935),(35,74356280566225577106915463),(36,891803995751907463),(37,628943061603883831368224251945),(43,27448000561),(46,455617247499285297906276089943),(51,846771848037433477),(58,572017631386066966),(59,114361021595783),(63,66527433515093),(64,762659319474213650280250245124),(65,16711999542),(66,9482766001496934490293),(67,4685936921013343674409),(68,5071152112789361040432389019574406),(71,9187509991782569017477),(72,127008962437301),(73,619044376919488645341228990619),(74,71637304380335269904613557),(75,14899929301),(79,990891435501977740),(90,117110136283270),(91,1121523316177961175),(98,6287802019076571733857219320627204),(99,4612235513112969232461),(101,70126147164364877029589126),(107,8523364137141049639047),(109,1540300897656692758),(115,16980353230),(116,103366643581068),(118,9408830389920846110852),(120,995409876858552456),(122,4686026989708967002188),(123,1540282755446136851),(124,499951791480946764),(128,140202632143002),(129,11437553313092724973609),(130,3468379745757912539177),(131,140202430939286),(145,114358605643911),(147,76473081459283080420933815),(165,17531416839961858464342022),(166,1697926886896156725),(167,1130507972356915350),(168,10847144912193109417993),(176,1040435979809603719),(177,945894393560854487196821340198),(179,1035927981732978822),(181,15975159623998408925225),(183,1148555360443424943),(184,459414996452302901),(185,6004316231099598000573751083728900),(187,1044953874766004359),(188,124830151204862004552196151),(191,1387164214124494893),(195,16980295892),(196,120960776315014),(200,122059683774614),(202,131407076188334),(204,70125667490463916739330182),(205,140202632192147),(209,11474338740137988890665),(213,484579372508127600532970643475291483447300),(214,114859316620748507757060116),(218,1121500773102297238),(220,8560320698772324827284),(221,169330495414325),(224,841829452995864751357164568580),(225,8620910540316525224013882622099503),(226,1040435979809628329),(230,118761551667348),(232,2250741493062791380996),(234,105015844151461),(235,8458309563629885174702225714749481),(238,77380661294731186580938902),(241,1040432131183337622),(242,1071961176664227880),(243,1139535514053419196),(244,1387164214124453908),(255,4685927890723740713001),(259,1720444884831682607),(260,122115602805093649527840821),(267,837771247731761301),(269,1139540463332327612),(270,114852565035847539832954901),(275,1040455773166313638),(276,12147925126),(277,1657417029231902800),(284,1139537163924217958),(285,1396149423549374502),(289,17114652879),(291,7932928714644005372054),(293,1032507282617245916112880443452),(294,9113538349759926034565),(295,74357129229051205103542439),(296,855785096552431766),(300,101167217877125),(308,136351858475049),(310,1396149423549374486),(311,127008962699430),(312,8458755193630028336461811087196178),(313,990909030104408212),(314,102770058275970783923052564),(315,1031427681043259561),(317,3763487110844574400551),(318,9298149904035225960588),(319,1657393389731881001),(320,1076487318427582614),(321,8449455563656137965702),(322,1153058409375260853),(323,767611684168060962188527058950),(324,63145226128560959319472702295252516908),(334,3210116313280856645670),(335,16980091054),(337,9445872477612233072813),(340,1387177408398270484),(343,9372081033456257900760),(347,107763146588293),(348,1196169),(350,1148553160883421371),(351,17114325164),(352,17531453724441157293981700),(356,224851335888900),(361,968378385771675814),(364,12544168821175965876229),(365,1072182113098154825430533054484),(375,1121517267924459716),(376,6936836651420926546700976905445385),(389,140202229817479),(391,70126184012817578937352326),(392,11437373169107428777991),(394,9187519006127777194121),(395,4990007617582793537149608980308021),(397,42374213577181429352227435052864430230),(399,8117540287063730061449),(400,38388006738039069622050836),(403,7969930302377627287687),(411,224306412503116),(413,6288121451133903653367543031586869),(414,137453853434069),(417,93694038664121072536961028),(421,30225949706237499448532996),(423,257509664014224383754369138696),(425,120411020501140),(428,77078208519438739946487955),(429,13577366648683569217577),(432,51512574883901990418802218112551149618),(436,983018085083682111700768989205),(437,16980418765),(439,12819292332),(440,9298280530967294255311),(443,74357498236005668710121607),(444,77682782177257344107954374),(446,13892681864),(447,13892952200),(452,59489240967485719974240879451782438950),(455,6896328780477671077391603794493444),(457,314473646274736963223181254703),(458,9298271529816292950212),(467,114852565035843692616187925),(468,1002834799664626950784156082197),(472,9408979025203304317148),(480,1044962121640173704),(484,1022612829947960112727198457911),(485,4685972933314735030276),(486,1035953269896061033),(488,999917878962077846),(490,1044953874564677768),(491,9408839380075388551316),(497,2190757759251544510709586683265044),(500,13577362141785004679216),(501,4685936917164583174191),(502,1531276106215890964),(504,4464580474287509905446),(505,9408947489558941622462),(506,9076816019291618295955),(507,609134811717862121814629720211),(508,1044961022799683748),(523,1153061708849963198),(528,125743375140492324460707844),(536,4464607518426269147177),(539,1148557009912398040),(543,13134644787616005259300),(545,102762421355449467036540948),(548,17114554581),(551,77380587629354832205881492),(552,468430991934283783),(553,38388006886672702141603886),(567,6247591280041382783849506246402068),(568,945882303675396962261567692846),(569,141304358985976),(572,1071984270166769830),(574,257522056684620191652699734036),(575,139103120875733),(603,13208337187768711438383),(604,224855832305670),(605,37480722248663321169739820),(608,31133566403653505653219348),(610,1022569606016082725675769102377),(618,1657394489109315631),(621,38085258954455229361668140),(624,126455112474729),(626,1144045712361316558),(627,122060220588204),(628,1139547061006074044),(629,32644797613767974040444964),(669,11275280489),(670,11363757328498919055401),(671,1387176309423513620),(672,77380439978846546421399638),(674,1148557009912266936),(682,61147003097275227364510479565839515692),(683,15053110685878018850874),(686,4686017986905678094358),(688,1139531116745236676),(689,74357276762474696936931475),(690,1148544913941799058),(692,12080291861),(693,1711436586065436741),(695,1711436584253612092),(697,4612231011163682930748),(702,1441220604396478512),(704,9445881522749001294014),(705,15436030057),(711,114361021882504),(713,9482775003198496850098),(717,77380661420849021262217422),(720,1153061708313116862),(727,213856219611140),(728,115465624213968196417077318),(729,216055242866692),(730,218254266122244),(731,4612100396326377136148),(733,222652312633348),(734,3318039),(735,13826097307),(736,1022421581367271574),(737,15385147558008749203476),(739,31131979875570177766735876),(740,3547445),(741,3210012724991399206932),(742,180153881303498756),(743,1333122117302272036),(744,3252489),(746,15827698258648691277843),(747,213858904293420),(748,216057927548972),(750,3173083187703512612868),(751,3320765255823988736044),(755,3514649),(756,3547417),(757,16979533911),(759,3318043),(760,7707630123939865902925464048451630),(762,102763269865144461029916692),(763,3252517),(764,126459139006569),(765,14094753694022032130095),(766,1396198906136027189),(768,3252519),(769,1711437685778587740),(770,188022797295635),(773,33249444991014926211686420),(774,3547433),(776,1044961022799282309),(777,217707194990636),(778,846789071355323762020052467734),(779,222105241501740),(780,224854020571180),(782,222657145061452),(783,563016477431971876),(785,1607818055877165076),(786,68725651447861),(787,4058770141607484588068),(789,1616862092127354942),(795,3547447),(797,4686036011203483729982),(798,427891448395448396),(800,959367338091946117),(801,3547457),(802,3252549),(804,3252551),(805,222105577119788),(806,77078245480481431263568022),(809,15503646855),(810,3318087),(811,13134545706772720951337),(813,13208337187768913027151),(814,66527366406229),(815,3318097),(816,3318109),(817,3318111),(818,49483459706956),(820,7464558159130790783854953674637360),(822,1148538315999994054),(826,2535568626940742411793932958859284),(827,3837386685926659776553),(829,120958896939156),(833,563005482785480745),(837,1400689310013571134),(838,762589200042650530363560067078),(842,12544204851622588293140),(843,68915560935102388437680265),(844,1040457423171911813),(847,9187523510828929679496),(848,572025878461734967),(850,15385052987366054699085),(851,37782363340203724858834988),(852,4612149944718371233828),(853,11363433067675876753413),(854,1787975236655292420),(855,886463599641382996314285588558),(857,314473646274736963220564008998),(858,3481959),(860,13577375654783446548521),(861,13577375661930608123952),(862,4612231009511194042388),(863,1153061709319733421),(864,3210116313280722427957),(865,125352446451797),(866,89464975227449398050234376),(868,33249445004553216239992870),(869,3481969),(870,1148536114761842854),(872,15237582618667923202089),(873,4464580473187864035348),(874,4464580473187998277652),(875,14631444684),(878,563017031751532604),(879,9187586560124268249257),(881,1786065),(883,1616862093603823717),(884,1679495),(885,1148556460089335991),(886,1261029337617039367),(890,76775866388575340004491462),(891,14429642884),(894,1720444883556851799),(895,455616644918064994844874154076),(898,8560262142083845914759),(901,224308828561485),(903,66527232188501),(905,13892976776),(906,17114587340),(907,1657381842846064677),(909,96768768442504),(911,9298280535365206507668),(912,1932095923027591238),(913,14020912673430744506413),(939,136354743525417),(945,122112871430319654238846982),(946,9076653869361651949718),(947,846777897163497605),(948,1720444885033271358),(949,1540282755446382614),(952,1720444882952806462),(953,38387896273771601955577894),(954,3416421),(955,9408965508355497320620),(956,1387155418501308469),(957,1387155418501275701),(958,1148536666665402575),(959,3383639),(960,3383607),(961,3416445),(962,28412966863738020437475350),(963,1121517267790217412),(964,1387143323403567124),(965,1265559329550417942),(966,38387896242240905932324934),(967,1540282755446104086),(968,117107988676740),(969,115461677079162465094197310),(970,1130524467246309524),(972,1396149973036736534),(973,76171514145718918536790185),(974,3383679),(975,3137917),(976,9298203974172413665476),(977,103366240919692),(978,9076770979995400183955),(979,118761551708293),(980,118211795656837),(981,1148557009912430812),(983,115465993148861215547187248),(984,1711436586065633340),(985,1387141674538803220),(986,846781817800406072595333963782),(987,216057591799814),(988,1148557009912299708),(991,3121461),(992,13577348634285194215472),(993,2941271),(994,139102651064503),(995,1148519072331514006),(996,1148519072331612310),(997,3416405),(998,1261054627659563013),(1001,13208337187766362595375),(1002,11437445226701668032534),(1003,1139529467276443853),(1004,1441220604396478505),(1005,102762199935973787097989140),(1007,122060287959175),(1008,1711436584656011315),(1009,4686036001304657494064),(1010,1076479072627450006),(1011,16980336855),(1012,1387155418165714980),(1013,11363685274753373151252),(1014,1724939137671037008),(1015,7932928714643804070023),(1016,103366442524819),(1017,118210855846020),(1018,3088693),(1019,544982288182992949),(1020,544965795038658580),(1021,9408695262688423854230),(1022,11611218055),(1023,1153060609606779061),(1024,1139529467276443796),(1025,14832804046),(1026,1044953874564694152),(1028,3416373),(1030,15237402456538739040278),(1031,25692699239112873404039188),(1032,1121523316177961144),(1033,1751934893556162604),(1034,1108004270019068039),(1035,118761551667347),(1036,8560329707622524969126),(1037,972894630655205523),(1038,140200551833772),(1039,108202919607636519910367311),(1040,3514709),(1041,563016477566214180),(1043,1153060609606852813),(1044,418884249006489669),(1046,8449613206687674122437),(1047,3383655),(1048,4612149944718035689513),(1049,15384967400829514850324),(1050,972895730301067411),(1051,126035128867289459990429732),(1054,1860016886029533206),(1055,1121531562515169464),(1057,4686036011203080978492),(1058,139102986289300),(1059,1148554808674156668),(1060,1657454962383061040),(1061,1396185707164614694),(1063,1035944469373296661),(1064,3726512548007385571366),(1065,16980295801),(1066,122060489080974),(1067,3137879),(1068,6087970537056890069000),(1069,9445881522749001547998),(1072,9298203974172413624516),(1073,118207634522244),(1075,1387141674270367780),(1076,3689754181594427990020),(1078,999917328870719671),(1079,1139538264443338957),(1080,572025880273715260),(1081,9335160511064274591891),(1082,14315123785353289572356),(1083,886458763938104537795170590758),(1084,1396149973036736550),(1085,70126220933327874010955926),(1087,9076626847213997441172),(1088,1121518367436087494),(1090,3514711),(1093,11437553339481138307113),(1095,89464348029142593159110694),(1096,1333121018595975206),(1097,33249260523574189116170278),(1099,1711437685778645084),(1100,1396185707164639270),(1101,1387177410411552821),(1103,15237582619218283118654),(1104,14967038156),(1107,1153058410315186389),(1109,76473118411319672397537488),(1111,208915598884909),(1112,1711436586065240109),(1115,1531305793096949828),(1116,8191327264457946087574),(1117,77077581330138582339649705),(1119,1031425482020004013),(1121,15200680126069894455316),(1122,4612172457770383466516),(1123,126035128867289459990233148),(1124,12685058222),(1126,140202498285778),(1127,968375087236694163),(1128,102770058244436240212721684),(1129,125908847075475),(1130,828761849185280148),(1131,1387155418031472676),(1132,1121499673590669476),(1133,140754468642997),(1134,1004421478589571282),(1135,14295408774),(1137,1121518367771648213),(1141,26297162157928486757777430),(1143,93394205601235258371964972),(1144,14020912673427523215401),(1147,1396146124611698710),(1149,1121531562716471480),(1152,1878069772278399068),(1154,1711436586065690677),(1156,14295687315),(1161,4686036011203080994878),(1163,1022420481855627428),(1165,1022418282630906004),(1166,8523224525002509566087),(1167,1657384043480211504),(1169,8449437547608159715461),(1171,9076626847213997645974),(1172,13208364209916567396390),(1178,9076626847213796245567),(1179,13208413748962578186278),(1180,1711437685778513980),(1181,130856783569094),(1183,96768231571591),(1187,9445881518899099713708),(1189,218256749289476),(1194,3468379745755697676296),(1195,1040457421158686884),(1196,14429888659),(1198,170428463505427),(1199,4464580466589988864008),(1200,4464580466589988847624),(1202,9445881522747390746814),(1204,130307430523052),(1207,139102651064468),(1209,108202698242201285109932073),(1210,108202698242202934377373737),(1213,1612358492500041798),(1214,111225012782220763120140325),(1217,13960085637),(1221,1711437685778587708),(1222,1711436584052031547),(1223,9408965508355497582782),(1224,115465993148859566548385839),(1225,9150431836806961201300),(1226,127008492937429),(1231,126035128849273411609469005),(1233,114861087508177387602452557),(1234,13208337187768711176199),(1236,563016480653590596),(1238,122055858176063),(1240,77380587498732848476881044),(1241,11474325221644538396692),(1243,130857387729111),(1244,13208413748962577801223),(1248,10920940888539839766533),(1249,10920940921525859852293),(1250,127008023158934),(1252,31433842382078812067364872),(1255,972895727079120967),(1256,1720444884026376251),(1260,4648863265240792809516),(1261,9408947493957323702462),(1262,972895731106373767),(1265,1396172513025081391),(1266,13208332683068297371689),(1269,633902378211985201893505482950),(1271,1121517267924459668),(1273,945856316234855744563084771390),(1274,1148536114828992690),(1276,1148536114828992693),(1281,119861197504711),(1282,107598382910851810973065293),(1284,127557846016133),(1285,1108004270019068111),(1287,1044953874698911880),(1291,1044953874766020741),(1292,70126110225840185393381574),(1295,77380661434351023514378446),(1297,1720444885033402462),(1298,959367887847833774),(1301,6287802010311564371225781291073540),(1302,13208337187768711651407),(1303,140199880671404),(1305,12282159236),(1307,9408961004756541432034),(1310,1715941285405974590),(1314,1044961020786016365),(1315,1720444883556876350),(1318,103064911087296948547690516),(1320,1121523315305283753),(1321,1121526065091354820),(1322,96218475757704),(1323,9076770979996407218326),(1326,8818399452329718177942),(1329,125908847091925),(1330,1121531562716487864),(1331,136904567349432),(1333,1035925232349929606),(1336,1603340847884836900),(1337,1004423673317326988),(1338,1540278906820018231),(1339,130881457555906122228359190),(1344,1387141674270367764),(1345,68726255165481),(1346,990910679573217413),(1347,544986138151632964),(1349,120960776315013),(1350,1148545463832297679),(1352,1071984270166999255),(1354,1031443076219551892),(1358,1139548160517644476),(1360,70125593703468927250366550),(1361,1062977070777933988),(1363,1121518367436087446),(1365,1153058409308528856),(1366,140754200355032),(1367,1121523315238346888),(1368,1153058410315161816),(1369,1720444884832075831),(1373,9076798001593970114695),(1374,1396185707164614678),(1375,1396185707164639254),(1377,139102651064525),(1378,1153060607593439420),(1379,118761685901447),(1383,1031443076219043987),(1385,1441221703773904944),(1387,1396185709312139317),(1388,126033652911562739270451205),(1389,1657385142991847465),(1390,1711436585126035509),(1391,101717040758837),(1397,175926021685289),(1399,1148518522240155798),(1402,1387141674136125463),(1405,15237433991081509568534),(1407,30225285519868054475153412),(1409,1837528577726980174),(1411,7261830578286269596025549368918022),(1416,15385147558008279416877),(1417,16040902799),(1418,13909236889828251287559),(1423,4320673239637131629404750017790012),(1424,828762948495548566),(1426,125908511531156),(1429,25233924137),(1430,8744801644812892143752),(1438,626467786025566774630070681732),(1439,1616862093402497118),(1440,824258248953725061),(1443,4464566959640202780692),(1445,4464580486932766097461),(1446,1044961022799421573),(1447,11363649242107861958661),(1450,140754468692149),(1451,188022327394323),(1452,257522057164172478927826354196),(1455,1261055728110698504),(1458,125355600846953),(1459,567505785891438668),(1460,13134550210374361784388),(1462,1396163716931960851),(1465,15301812329),(1473,115457101791187840623108118),(1475,38386900045993434027507756),(1476,6287802010311564384738779330871317),(1477,1022438075987951764),(1478,30829305680793252013326340),(1482,572025879065452597),(1489,11363649242107862130708),(1494,418884249006489676),(1495,13909417055807135875151),(1499,1396163717401862197),(1503,11437445230550093045801),(1504,1720444885033345086),(1506,1261054628464869384),(1515,1697904892972613687),(1517,1711437685778645052),(1519,31131795439656287464644612),(1520,97318457409577),(1521,161082346160172),(1523,1711436585126027349),(1524,4686036001307274756137),(1526,4021845121114304888878),(1527,2140070035821533782020),(1530,1387177408666705956),(1531,1531292598890307652),(1533,107598235323386772274356229),(1535,210015244632123),(1537,1657384043480219689),(1538,1711436585126060123),(1540,1711436585125765173),(1541,9076653868811761819798),(1542,1720444885033345118),(1543,175930249560109),(1545,77078319285482022296731838),(1549,1787968085936906244),(1551,30829748429675369062522886),(1553,13909408048608015351885),(1555,9408974521053384261822),(1556,222109872152620),(1562,13208422760010325221414),(1568,1261055727171174407),(1570,77078245480481431733387414),(1572,1657381843852976176),(1573,208915598770235),(1574,123625283092460846325055492),(1578,15237452008780970213426),(1582,1387137825308483604),(1584,945862663279975253389777682526),(1585,89464532510089730620424200),(1587,1720444882952634415),(1589,1783494178157273166),(1592,15237573608719084118071),(1593,10773389486384832880644),(1595,567505785891422279),(1601,13909236889828251312135),(1606,882795696851320965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752161 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c10a81b91175 0xcfc17483590126 0x2dc00d851d0f36 0x10e451b8591151a) (w 0x2aac1328565093a 0x8410c8083046e 0x2cb452940939022 0x99418a809305ca)) (q (w 0x8410c8083046e 0x6c2d48811093a 0x8542b140939556 0x164c0458352816f) (w 0xe8400d85a9146e 0x3f605583528117 0x1274049808b05e5 0x2619f8009155a))) (q (q (w 0x1e1c1dc821707e9 0x14742a38083046e 0x1d02045c3a1093a 0x1a7a084c73502e2) (w 0x42424e822702fa 0x20c11b845f04ca 0x2404580210432 0x14742a3833f016e)) (q (w 0x117c0844009893a 0x19b2045c0210106 0xcfc2d4808b060a 0x1e9a05bcaad0036) (w 0xc24005833f0732 0x6620afc0b70012 0x57c23d815d02fa 0x8dc0048265016e)))) (q (q (q (w 0x151c01082190106 0x16a2004c49d0a3a 0x6c5568009151a 0xbc60f4009893a) (w 0x1e640718ba3038e 0x1a1431b85e90b92 0xf1c47582990522 0x30c052838b0d82)) (q (w 0x7f43a0874b0e6a 0xdcc212833e816f 0x22c18283cf1432 0x144c049849d0a3a) (w 0x6c2d440938012 0x57423c415f8afe 0x57c3a9859504ca 0x8410c8083046e))) (q (q (w 0x127428e8547155a 0x24c286833d0612 0x2a0afc009067e 0x57c2058a8501fa) (w 0x240498513067e 0x11e40be83c08013 0x8dc13285a909ba 0x6c04180210432)) (q (w 0x2ab424e851d0a8e 0x2aba004c0090602 0xf52049c22702fa 0x42407ec2e300be) (w 0x2424e802108be 0x24c52841098106 0xde2049c0090212 0x2ab4289801b060a))))) (q (q (q (q (w 0x22a049c0930a3a 0x2424e809301fa 0x8dc13285468013 0x2401082190106) (w 0xf22004c49d0a3a 0x1dec310878106c2 0x1ed2045c1fd0d82 0xfb440783ab0692)) (q (w 0x7f4082838b0622 0x18843bf8781014a 0x1d043f486291042 0x241ef808308be) (w 0xf8439a8021022a 0xa542e540938012 0x9ec17e86510f6e 0x117c1e383c506ce))) (q (q (w 0x30c010801b0ea2 0xa4460f40fd8106 0x1edc1118a810236 0x2edc14381c70bfe) (w 0x3f434286370b92 0x6c3a881fd08be 0x20c06180930042 0xf8422f80b68127)) (q (w 0x6c004875107be 0x2de041843d0042 0x24e05b80370125 0x3f600483df0e81) (w 0xfb4071840305e1 0x1f2c06180a50756 0x18d42f388850e6a 0x24c11f87850c5e)))) (q (q (q (w 0x117c07e80c3016e 0xf84041802103fa 0x24e00d80090ea2 0x24c07e838b0e69) (w 0x1cd2049c00907c2 0x22a004c00907c2 0x243a58439052a 0x1d4424e80830a3a)) (q (w 0x3f404980210036 0x15b43df8a808013 0x2a041b486128037 0x1c62010c1fd0a7a) (w 0x1e7c4c5408384c6 0x231c1d382208117 0x2b5a049c8090f06 0x24a05bc2b30d16))) (q (q (w 0x24e25687830fc2 0x3f61cf80cd07a5 0x1d6c39c800d0a81 0x46c31341058012) (w 0x22e2084c1f10962 0x57e19f8a030856 0x204a0b6c1430b9d 0x104c545417b855a)) (q (w 0x102404483b682fb 0x4745ac40898ab6 0x10bc0c8418185ba 0x64628783b88307) (w 0x1b6c3c18bad0c05 0x13f422188d68333 0x1f2c37285c909fe 0x1b620d2c0a50db6)))))) (q (q (q (q (q (w 0x6ce15986e514ee 0x1c620dcc0b30e31 0xa542db41c98dfe 0x6d60da871883c3) (w 0x27a0f7c20f0e31 0xb1420b409f8166 0x7e615087188167 0x1c62098c1310e31)) (q (w 0x8b438c4125824a 0x83e11887188407 0x1c62108c2590e31 0x8bc38c42158eca) (w 0x89e12f8718842f 0x1c62116c2330e31 0x1e8c38c422f846a 0x8ce3b387188463))) (q (q (w 0x1c62057c0af0e31 0x2b438c40a98152 0x4ae0958718815b 0x1c6211ac25d0e31) (w 0x83438c420b8416 0x91614d8718841b 0x1c62096c12d0e31 0x4d438c41338266)) (q (w 0x96610c826a826b 0x4da12ec21904cd 0xa9438c41378432 0x98e3ff871884bf) (w 0x1c62132c8d90e31 0x232438c426790fe 0x936126871884d7 0x1c6213dc2850e31)))) (q (q (q (w 0x235438c42858546 0xa6e4938718850f 0x1c62150c9230e31 0x246c38c42a3922e) (w 0xbc64ac8718854b 0x1c62188c6970e31 0x26c438c43159326 0xc7651287188633)) (q (w 0x1c6219ec9f90e31 0x1ea438c4357917e 0xd865aa871886b3 0x1c621b2c8db0e31) (w 0x190438c40b5816a 0xdb6605871886d3 0x1c621bcc2190ad1 0x1fc438c4399945e))) (q (q (w 0x9de13b87188743 0x1c621d1c2191679 0x86400f43a7969a 0x7160e28718803f) (w 0x9f2042c0850e31 0x206c38c42198432 0x32e065871884fb 0x1c62114c2290e31)) (q (w 0x24438c42838506 0x91e12387188123 0x1c621d9cb410e31 0xf5c38c419b8336) (w 0x25604a8718876f 0x1ce204fc09f0e31 0x1a621e0c73b0012 0x12641d183d58872))))) (q (q (q (q (w 0x1aba1d1c9570872 0x1da21ebc4350996 0x3e62a6858901f2 0x1b2c36c879d0f5d) (w 0x2b6411243ef8dc2 0x1b942e486db014e 0x194172835c87eb 0xfee5c5845a86bb)) (q (w 0x1aaa1fec4c50c0d 0x30140cc44098142 0x1e0c2a684ad175e 0x11cc2d041998db6) (w 0x1d12206c5230b4a 0x177a1e0c3c1001a 0x1e0c5f386a7133e 0x19ec1cc440f895a))) (q (q (w 0x914116441784d6 0x144c54a4443841a 0xcbc01e80b50196 0x116201ec27d064a) (w 0x40413540b5854a 0x2f8c63940cb876e 0x1aa2080c4ad096a 0x1df208dc2990236)) (q (w 0x6b213ec39707b6 0x1e42152c8090f06 0xbec4b943b79516 0x5e60bc86d8889b) (w 0x26da22dc00d0ea1 0x142c107446189ca 0x20243e5827488db 0x11ce0878c6284eb)))) (q (q (q (w 0x2412043c2b3010d 0x94410582ab147a 0x1b9c494813b04ae 0x11d625684cb0a9a) (w 0x30d2045c08b1781 0x132c31986b30d6a 0x1dca24bc2b31132 0x5ec43a449d8286)) (q (w 0x72c0e783f082f7 0x15442568afe839f 0x1e0c36e8b110ae2 0xc9e1c28326893f) (w 0xca401d803904b5 0xee02280468073 0x116217850713b5 0x167201cc03b0071))) (q (q (w 0x2ac567403b903a 0x96e02a8326808f 0x2c941ac80ad0015 0x9ac0988314815b) (w 0x1f2412c81b8864f 0x1044287851104e6 0xd66098822c84e7 0x22c2099c1330459)) (q (w 0x15342e488ef0df6 0xec628d83b0898b 0x7c410f81a909e1 0xdc0a544e38526) (w 0xa3614687b28297 0x7c415f854b0cd1 0x7c60cf88af096a 0x3ea281c2b518cd))))))) (q (q (q (q (q (q (w 0x219a07dc061015e 0x43446841a18342 0x29422a845705aa 0x13dc32886ae8a0f) (w 0x14464e885890bb2 0xce43c80330f31 0xec228cc8b70459 0x2ebc207451d885a)) (q (w 0x15344578c4b09aa 0x1b2c36d8783095a 0x114c045453d8dc2 0x122c08287568117) (w 0xcc60f41058902 0x15060198b8c88a7 0x15e22a8cb3f12f5 0x2f022adc57712d2))) (q (q (w 0x1e7430e88af1852 0x308c20d841d0f06 0x14c402e86db0db2 0x2e1a02ec4cb0a9a) (w 0x30346118bff056a 0x1b643ce84cb1782 0x153436d8783115e 0x20bc3ce81628abf)) (q (w 0xa5404945638996 0x15962a788288127 0x15a605d80bf0b5d 0x14d427c89010db5) (w 0x158c303456d950e 0x15ee3f685888af3 0x1c322c2c2750db5 0x4b4386418f831e)))) (q (q (q (w 0x164636f870c825b 0x1c322c9c49500fd 0x2bc116418b8316 0x10d44f2844c8b2b) (w 0x2b0c0448a02889b 0x3d2044c307072e 0x5444b040f5868e 0x9aa0a8c115111e)) (q (w 0x8d4105825302a6 0x74c188807082a7 0x65c03481648623 0xb1421684e70216) (w 0x27c0ef8c1289cf 0x1c204fc41104e6 0x1b4030807180b6 0x10bc4018a7283bf))) (q (q (w 0x1fc04f873484e7 0x1d0442984e100ca 0xdb4273874f067e 0x2bbc08381b50306) (w 0x27e293820b058a 0x29ac0b2806d00e1 0x1c6519806101a2 0x89c0ef81d9184d)) (q (w 0xb14293820b04a6 0xe64135835881a3 0x1fc39a827301a2 0x89c3a7885309c2) (w 0x149c105807104a6 0x28cc03080af058a 0x8ca038c0d50e82 0xb14038823502a6))))) (q (q (q (q (w 0x1c604f85271466 0xaf40df83270339 0x312c48f84c909b6 0x7cc2bf84ad04fe) (w 0x9cc29381f10e1a 0x1b8439a87830d96 0x1d4429b807f0db6 0x1844298b65015e)) (q (w 0x1d3c3a587411466 0x354048845f0012 0x27e03882c5038a 0x3ec0988355056d) (w 0xcfc118800b015e 0xe64135818300c6 0xb140b081e3020e 0x1c6038809f0416))) (q (q (w 0x1d3204fc52104cd 0x1fbc36c83cd0ac6 0x1d4c005853501ae 0xaac1b7821106ae) (w 0xbc412382150276 0x1c4105852d01aa 0x1ff448e84e081a3 0x1cd41d0800b00fe)) (q (w 0xdbc18e826b0422 0x35e10582150536 0xc741b4806d0621 0xdbc12986c30e6a) (w 0x2bc150821100c2 0x35e10580d71466 0xa2c0138b1f0e69 0xecc23686c3079a)))) (q (q (q (w 0x28cc05782a1049a 0x9e29585090416 0x1d44295805d0e99 0x1d043a980d710a6) (w 0x9da02ec07101a2 0x17e42708b2104d6 0x35c295802700ba 0x1d4c3a088530ea2)) (q (w 0x24fa013c07101a2 0x18c005826503aa 0xaec05780a904d6 0x27c12b829b06de) (w 0x82c3a78521036a 0x2954129405d804e 0x1841b7826b003a 0x2bc1438217041e))) (q (q (w 0x1743a78a330a42 0x2fda00ec0270416 0xc04436402785aa 0x143c20a80e71142) (w 0x97c429857709d2 0x2443a584ad0ea2 0x89c3a784cb0e9a 0x1bc4d6405d8956)) (q (w 0x105407385891142 0x15dc27480d50a96 0x27e3a7825f10a6 0xb342b78b870c79) (w 0x18ec51183ef056a 0xd1c04f8751096a 0x12ac02e8bff0456 0x1b6c3c181f30b56)))))) (q (q (q (q (q (w 0x1b8436586d90f3a 0x1c43a9853b0a66 0x8d438682270e9e 0x664489405d803a) (w 0x262c29e89a3059a 0x27e36d87830eea 0x26407088590629 0x8a442240a98e1a)) (q (w 0xeac15583ff02c2 0x82c2a9838d0b16 0x1a9405487db0cca 0xd9406a873503c6) (w 0x1d4412f88530bd6 0x1d34048874b013e 0x17448f84f50d76 0x1b843e5879d0d96))) (q (q (w 0x7cc29986db0db2 0x1c3410585ab0a76 0x1d3c0388753046a 0xcfa00ec01d044e) (w 0x2eb202ec4230852 0x8e41e04071868a 0x2a629380b2813f 0x93a059c4830cb5)) (q (w 0x2141b240d18a16 0xee293803a810b 0xfda06bc4d90725 0x29c0c0408d811a) (w 0x3ee004840c814f 0xc82098c2950549 0x109c1f94153852a 0x606291831a82c3)))) (q (q (q (w 0xf5a0c1c54d0bf5 0x120c23a41998906 0x6fe0fb870c836b 0x1c32092c1250e19) (w 0x12a438641c5894a 0x77e24d870c83ab 0x1c320f1c4a70e19 0x98438641f18942)) (q (w 0x7d60fa870c83ef 0x1c3202fc05f0e19 0x14c386405980b2 0x4ae095870c80a7) (w 0x1c3210ac2350e19 0x55c386415582aa 0x5760ae870c82af 0x1c320adc15b0e19))) (q (q (w 0x4bc38641298252 0x5660ac870c825f 0x1c32041c0830e19 0x6343864185830a) (w 0x5960b48164831b 0x4da09cc1690271 0x5a412c413782d2 0x5a60b48ade842f)) (q (w 0x8ae14c847317b5 0x4da118c12d08b1 0x4de22a8459036e 0x8ce295815b08f5) (w 0x28407180110445 0x26e40178bc4846b 0x5660ac800a805f 0x3ee16384df01f5))))) (q (q (q (q (w 0xafc07f81f900cd 0xc4c1e94067815e 0x13f41f140ff87b2 0x45452683ab0a02) (w 0x1c1c35b85b0848f 0x93e546830e849b 0x95e09782ed0051 0x23da034c06902c9)) (q (w 0x13f40618a7508c6 0x7c002809e84b3 0x285c005409f877e 0x10e4272837506ee) (w 0xc1429489b70932 0x26c100822284c3 0xc401a80e28447 0x73420883b68063))) (q (q (w 0x9f4224830b067e 0x99e4018a8a806b 0x99c336840b01d9 0x2dcc2b940ed84fa) (w 0x1340ba42738e96 0x195430486b1089a 0x444266864b081e 0x10d425684eb0d92)) (q (w 0xac40f9848b0286 0x2c9439a4277855a 0xea13fc099014a 0x1d2c04c860b0992) (w 0x113c255816903e6 0x1eac0ea84a306ca 0x15642d384130d7e 0xee3a88847086e)))) (q (q (q (w 0x28ac2f780e50ba9 0xac43258629023a 0x1aa431782790a9e 0x7f400d85cb0552) (w 0x1ca408d82950262 0x2a0c0ea854703ee 0x243a6851b095a 0xed412d88028037)) (q (w 0xba40bb87a10a26 0x2c00d874b0946 0x2640dc80b10156 0x93a00dc5670e9e) (w 0xe6c12d800b00b6 0x57423c40ab8772 0x20c2a340e58612 0x273c44f424f83aa))) (q (q (w 0x25ea12dc79d148e 0x2a9c17a84190c56 0x90213cc51f14ae 0x20c0a180250c66) (w 0x96159883f0946 0xa6e0fb81d50a8d 0x75c3ce828b18c1 0x4da0ebc6090c0e)) (q (w 0x76c0b241378a26 0x84c06788cf04aa 0x122c2bc8174819f 0x59c0c5416583e6) (w 0x84c0ac4167831e 0x2d9a0acc7c90f8e 0x132c26241db868a 0xd6c0e5888e8427)))))))) (q (q (q (q (q (q (q (w 0xa443d941cb83d6 0xf1c1b383c483d7 0x56c0ef881884ab 0xa960ea88fa8543) (w 0xa6e29083e10535 0x30417c878b1881 0x13c089834e856f 0x122c0a184968577)) (q (w 0xba409b8786857b 0x23450141378946 0x2b0c4f7800b0f4a 0x10ec1f08397102a) (w 0x161429b408d8012 0x18dc0a188768603 0xc2636c882f0dca 0x6f2034c06d00d1))) (q (q (w 0x1b60948063037e 0x4a625f812908ad 0x6c60d881b7031d 0x7720dbc5270c99) (w 0x77621682c501aa 0xcf202bc057066d 0x4ac1164215842a 0x8f4114800b03f6)) (q (w 0x8b617880b901a6 0xe04030805900e5 0x2c4c06984f30016 0xb3c2d28c450992) (w 0x1ce21685250556 0xcfa11ec3e718a9 0x1dc03c806500d6 0x16b42ac81b680d7)))) (q (q (q (w 0x14bc39481dd01aa 0x6fc09d818480ef 0x1e615582bf10f2 0x1e6403c80b91889) (w 0x156421682cd00be 0x1fdc3f48751021a 0x1b9431b85c91136 0x1dc11b853504ba)) (q (w 0xd2a03bc5250a5e 0x20cc20181a9088a 0x189409883f5044a 0x1b942e486db052a) (w 0x1dc39a4079814a 0x61603f874080ef 0x1e43a841a98b06 0x1dc0d4431190a6))) (q (q (w 0x1e603c853480ef 0x3232036c4bf00d9 0x1dc39a431385da 0x8843e989d880ef) (w 0x78c12b41eb83d6 0x1dc10a872884af 0x8a41838aba842b 0xc1e101822f0a2e)) (q (w 0xe9c00580d301fd 0x130c19f40ff8462 0x6fc03181bd06fa 0x8b462282bf024a) (w 0xdfc15f407380e6 0x3fa0dec59f0b36 0x3fe0de850d0a1e 0x66c12f87e700e5))))) (q (q (q (q (w 0x1d442ac842d00be 0x1b9431b852500ee 0x85429886e10d96 0x6425b81aa80e7) (w 0x1b6c3ba84351352 0x6ae29886d9105e 0x78c29282f101fd 0x159c2d6805f085a)) (q (w 0x17c0de40ff8a5e 0x6ac3d8854b085a 0x1d2c2568c4b14e2 0x159c2d6874d01fe) (w 0x149403b852f00e6 0x14c436d87830eea 0xb5c5b44073842a 0x1ce039818480ef))) (q (q (w 0x2f9c48f828909e9 0xb5428a851881ff 0x616255845d08ae 0x1ce39a858300e5) (w 0xf520c2c28b0309 0xe74439800b025e 0x21bc094833f033a 0x55c0ae843903e2)) (q (w 0x1e43a8412984de 0x148c21c8a8d0252 0xb341f8407983e2 0x43402f818b0276) (w 0x7c439487f70ff2 0x1e412e8b73014a 0x145436640798a5e 0x7c403c815b0466)))) (q (q (q (w 0x14d203cc073060a 0x4a203cc0790622 0x7c42918439151a 0x57411484168253) (w 0x2a3423d84df01ce 0xc140f885231522 0x12ac16a856c8357 0x10e4096845708b2)) (q (w 0x80e1068202837b 0xe141c387e7067d 0xbcc0868594842b 0xca416a81e70896) (w 0x6ac28a8433042a 0x4a418281f100be 0x97c36d877500e6 0x16400541ab80f2))) (q (q (w 0x6fc03d41e780a6 0x6ac3a5407b80c6 0x1cc0948b730a6e 0xf540ae800a8253) (w 0x4a43a841ab84de 0x6f60ef81bc8253 0x27aa0d5c2f10355 0xe0403d41bf8a46)) (q (w 0x79c0df84c909de 0x1d2c5b984ad05e2 0x3ec4a381250356 0x1b2c0f88305085a) (w 0x159c2d685350dc2 0x1cc291852f0252 0x31dc1e4412980f2 0x1ca4200840314ea)))))) (q (q (q (q (q (w 0x10e404881bd0efe 0x14d42408b730db2 0x214c3a8807f0716 0x1cc291857f0e82) (w 0x122039c12900f2 0xc340ae805301a6 0x1ce03987348093 0x302427c8c83183d)) (q (w 0x12b439187b1002a 0x1b6c3c186e50b92 0x187c0bd82950a6a 0xb1c0f2401583fa) (w 0x1dda048c4df02ae 0x4a60cb82c314ba 0x1fec4c7819501a1 0x354216812904a2))) (q (q (w 0x14bc3948217058a 0x343a0855900e6 0x1ca40ee81a8801b 0x36297800d0b5a) (w 0xab4087811317dd 0x278c5df87d502da 0x183431b81fd0e9a 0x1cc00685350dca)) (q (w 0x34644d8750801b 0x6dc0858069029d 0x602034c2c501aa 0xb144fa87c70a2e) (w 0x156410b842d01aa 0x1ca4039800d0a5e 0x42e29787290dd6 0x1f9c121836b067d)))) (q (q (q (w 0xde40688b470e96 0x14e437285c90216 0x360068073092a 0x3403985930e81) (w 0xc1c086816c801b 0x97c00e82690e52 0x1b9430685250a5e 0x3403984950a72)) (q (w 0x247c1c140d18e9a 0x1d4421680d08217 0x2c3f98aba81a3 0x8fc10281c0821f) (w 0x13c02680df01c2 0x1b9430686370d8a 0x125429c86db0f96 0x90c19f404d8286))) (q (q (w 0x84400581298dd2 0x3ec17887e70732 0x14bc216801d04d2 0x1d4400680d100e6) (w 0x4408080fe81a3 0xc240b686c5099e 0x1e0c3e5860d03e6 0x303c37086cb0db6)) (q (w 0x125429c86e50c86 0x1b943218aeb051e 0x1baa008c4950a62 0x1ca4080c5670a5e) (w 0x4413b804c829f 0x53c0a1838903e6 0x1b9436c8637105e 0xefc006874d0a62))))) (q (q (q (q (w 0x34403984950a4a 0x13608080d08023 0x43c005839d0251 0xbc407d89470422) (w 0x1cc29785ad04d2 0x1342b38525001a 0x3621680d10022 0xa0a008c1f90265)) (q (w 0x16c189404d8452 0x343a040d1826a 0x3639a80730b26 0x15a406e85f302e5) (w 0x3ac06540739382 0x76c1e240dd884e 0x153c601891f0ae2 0xa5c45784b509f2))) (q (q (w 0x3c5af40eb83e6 0x312417e400f809e 0x50416080f716ae 0x195415681f30286) (w 0x3de06180eb0c96 0x2db44af802d0b75 0x3ac31b864b01ee 0x1dfc37086cb0186)) (q (w 0x3c36d87830db2 0x1b942f4860d03e6 0x3c1a184951656 0x18dc24a81f301d6) (w 0x1e0c372860d0bd2 0x1b2c36c877f0db6 0xb60618b2b0dc2 0x82075c2911319)))) (q (q (q (w 0xab42e48637052a 0xa540b540218562 0x17404483ce81ef 0xf6c1cb85251586) (w 0x341ed803481f7 0x1fcc40b8a02806b 0x9f41ed826701da 0x8601080f681db)) (q (w 0x10c1a883b7063d 0xc144e2832b064a 0x1632021c2e307b6 0x74207bc5870a7e) (w 0x40c159816b0066 0x7dc53241018c6e 0x21a2081c52d03aa 0x20cc11281e90032))) (q (q (w 0x283c19f41299012 0x218c1e941339406 0x21bc22e8513025e 0x1f7c28f82e5097a) (w 0x2c02c808e8283 0x50450183cf073e 0x77c22b408f8fbe 0xb8c02e85a88283)) (q (w 0x53e28f81d5114e 0xcfa0aec1c50a85 0x195a0b5c8cd0efa 0x20b20b6c1150c46) (w 0x209c02e41738856 0x1762ac83b10b4e 0x7fc08485c71125 0x57a0bdc4cb03e6))))))) (q (q (q (q (q (q (w 0x57e1ef87e706d6 0x454260850108f9 0x5cc3a54181890e 0x147c531808c82e7) (w 0x1cd41ee8397150a 0x5b40b9408d87fe 0x2416a82950e9a 0x27bc04c82ef11c6)) (q (w 0x1d4447182ef029e 0x2361ff808d0e6a 0x147c0b6c3df1561 0x57e06a815e82e7) (w 0x243a682bd0e52 0x8f420341958e96 0x175c5d186870c42 0xd2416e813f17be))) (q (q (w 0x6040ff81091126 0x159c2658195086a 0x7cc1bc80090e9a 0x4543118a708303) (w 0x174255828b0e96 0x6043a987ab0f72 0xde41ff80090e9a 0x141c145821a80bb)) (q (w 0x1c042e487cb0ef6 0x228452384bd0e12 0x17f412d41818832 0x23a0cac2b30f02) (w 0x1ca415987e70302 0xffc28f854703ee 0x1d2c0e280090e9a 0xa9c036408f80ba)))) (q (q (q (w 0x23e1ef808e80db 0x1d8c31b895d0b75 0x291c0a486210e12 0x125c0ca80a707d6) (w 0x120c21a81fd0566 0x40e0818728814f 0x101a053c379014e 0x1a8c3b180770cc2)) (q (w 0x6540a481470c42 0x40c2418435092e 0xde42b380a707ca 0x243a6808f07be) (w 0x14743a9405d80ba 0x17604683ff00ba 0x147c2bf85a902d9 0x1d2c0b48a66811b))) (q (q (w 0x10b4034408f9506 0x23c004808d0ea6 0x1a63a88a830e96 0x3540da815d0e95) (w 0x2e542d4872903ee 0x1d343a8851f0afe 0xe74099408d8012 0x3f40058a0902d6)) (q (w 0x7541ef830b00be 0x147c0468753085a 0x17602e83ff00d2 0x1a60e2812f0c21) (w 0x1c6a02ec05d0e9d 0x132c2bd408f83ea 0x52641e88c2828f 0x57614882990c25))))) (q (q (q (q (w 0x2a0b5c4ab048d 0x24244ee8a0b04ce 0x5b61ed83970a5a 0x67202cc05904ad) (w 0x3a6047829f01d2 0x17244ae81bb1455 0x1d420c0c1fd0c6e 0x25ea0cac7350c4a)) (q (w 0x9e417a80b90046 0xe5c28f82b3062e 0xdcc44040238996 0x158401588ab1406) (w 0xe5c3eb82e914c6 0xdac099419787be 0x65c3a541ab80be 0x3f2011c3df0046))) (q (q (w 0x1ba4053800b0832 0x6ac099874b1412 0x8c39a87e700be 0x147c004874d0ea6) (w 0x8e3a781d507be 0x1d3c011808d0ea5 0x8c081874e8047 0x2e5442781528047)) (q (w 0x53c1da408d8566 0x10dc07688031102 0xe5c13e83df03aa 0x75421b8194814f) (w 0x8c02e80a707be 0xdc40bb40238e9e 0x128c1ef880311be 0x29e53182e9164a)))) (q (q (q (w 0x2244428823b07f9 0x12c0d181430962 0x12e0fe875d0eb2 0x12c00482bd0e99) (w 0x2411b816914ce 0x299c0af81688097 0xf7c28f8ab10b52 0x6645168ada81db)) (q (w 0x132c24586b10d8e 0x3244e44103886a 0x195c0bd8017009e 0x40c40487750446) (w 0x5142ec85db0ca2 0x7fc0848893027e 0x122c265874b022a 0xefc02580090e9a))) (q (q (w 0x1d3c01180ed03e6 0x5a42a240178ea6 0x9241e8404b87be 0x13e17f84290b02) (w 0x1d3439488310e95 0x12c0b4875114ce 0x29c39a404b8012 0x9fc2d3875103c2)) (q (w 0x29e1ef851f1562 0x39c052816b0f55 0x414027874b0e6a 0x159c07d85a70a8a) (w 0x29c02583df0a3e 0x1d44541874a8097 0x8c00b80a70096 0x1e3200bc74f00ba)))))) (q (q (q (q (q (w 0x1542011c2f7083a 0x12e2a682f7083a 0x154412684f90e41 0x1082027c2f7083a) (w 0x1f8c61481290232 0x88411280570402 0x29414a82130376 0x15e19b861d0716)) (q (w 0x11da02ec4390281 0x29e21c815b03be 0xbdc3bf8b670ed5 0xa5444d86c10c42) (w 0x215c06d40ed88b6 0x40e209884481f7 0x19f420184010c29 0x116c1c5813103c2))) (q (q (w 0x4a62558130820b 0x1b5a099c0090e99 0x29d417a832d100a 0x1d431a847f110a) (w 0x2dc0618ad70832 0x14c3a987290996 0x1d0420984370312 0xf8414d81d5002e)) (q (w 0x144c3d040758e9e 0xf84174832f0f0e 0x4cc03a8750816f 0x2a2c09b40758e9e) (w 0x2fb407d86fc8267 0x13c4498627027e 0x1d2c265811503fe 0xf8401d81330ea6)))) (q (q (q (w 0x1d34245874103e6 0x1d4420980170012 0x2e1c0eb404f8e9e 0x4fc4e184ab095e) (w 0x424449817b0c4e 0x1d2c265811503fe 0xf8401d81330ea6 0x122c209804f017a)) (q (w 0x1d04004874d0ea2 0x1d40f9874f002e 0x5c3a0845b0e6a 0x1d61818802809f) (w 0x79c05b832b061e 0x75400482e9008e 0xe14382404787c2 0x2c02f86e9067e))) (q (q (w 0x1e6406282eb00fa 0x92c19f862f0156 0x47400d8449039a 0x120c354811b0ea6) (w 0x1d2c0fe8b950186 0xf8402387290876 0x1d343a081d50536 0x159c0048017052a)) (q (w 0xaba023c74f009e 0x104438f83950036 0x1d2c17481330946 0x1d041f085671506) (w 0x1d3c0278047002e 0x170403481588037 0x1a610e8836808f 0x23403ec0c301d9))))) (q (q (q (q (w 0x23631284010806 0x11e16281f7008d 0x41409782ed1489 0x75402380b91466) (w 0x15a023c7530e9e 0x100c1c5854d0046 0xcda011c6250802 0x47405e8c4d0166)) (q (w 0x1aa4082867d0d62 0xa5425684830126 0x189420084030716 0x1b1c17282da80af) (w 0xd7c624833f0d9e 0x19f4302409396ce 0x31ac43485b51066 0xd72055c4010806))) (q (q (w 0xf0c1c3867d0252 0x2ac1af82f7067e 0xadc15d81610126 0x128c02381f30916) (w 0x1d4c16280570e96 0x23439485210046 0x18941ff84030802 0x1d3439a83790716)) (q (w 0x1d3c00480170e82 0x5e02782950036 0x1894200840300f9 0x1a3200dc45b02e2) (w 0x14ac05340238306 0x13e11c875a808f 0xb3416883e90ee1 0x5c5a583ad075e)))) (q (q (q (w 0x2ec0804057814a 0x1f6203ec637157e 0x2bfc112408d93b2 0x52c23440938ef2) (w 0x7b427680a788ce 0x2ae27f81eb0afa 0xea2034c78300d1 0x8ac5ed8c29069a)) (q (w 0x1b94306814d1086 0x1b643bf86db0f06 0x2de14a80170a6a 0x1724321846f15d5) (w 0x1d7401a87448177 0x1c9c01a8730817b 0x1d8401a8746818b 0x3ee204807c81db))) (q (q (w 0x1d04080c0350ea5 0x4260fe8b88820b 0x2af401981d115e9 0x2840fe81c30566) (w 0x17ac3a8411b8136 0xa643f581ac823b 0xa4c0d08ad28253 0x1c9c4db872a825f)) (q (w 0x42c27a41338e5a 0x15041f8410b8976 0x5c29c86e50c6e 0x12bc50284ee826f) (w 0x1b8436586db0eea 0x1d244b7873e8283 0x1cbc0818724828b 0x2262081c15b02ae))))))))) (q (q (q (q (q (q (q (q (w 0x1d2a0a5c2b308a6 0x1c92023c133008e 0x11e40ad810311be 0x1d040f8830501ca) (w 0xb3c4be822481cb 0x1f6c2a9858b059a 0x69403b861d0706 0x134402380e500ae)) (q (w 0x1f2c37285c90992 0x1b643ce86db0eea 0x1d3429c86e10d96 0x26543a04057802e) (w 0xd8c2aa41338e6a 0x4cc1f6841f0662 0xb44180414d8832 0xfb430e84071892))) (q (q (w 0x53409981a500ee 0x52c02b80f70832 0x185c335868f0d36 0x172431b828d0c32) (w 0x1b6c3ba87cb0dca 0x1b8436586d90f3a 0x15e00b874d0a72 0x1d3203bc2b3026d)) (q (w 0x26c03b80a501ca 0x318203bc0570142 0x163414582cb1092 0x12ac2d5857481cb) (w 0x4840a082df088e 0x152c27b80e5043e 0x16342c3802b08e2 0x4cc39a841906f6)))) (q (q (q (w 0x1b942e4852f0ea2 0x1b643ce86db0eea 0x5c2bf86e10d96 0x193c31c85f70992) (w 0x2ffc30c85d90c26 0x29405080770992 0x1b643ce874d00ae 0xfc202bc0170a72)) (q (w 0xa3436a82cd08a6 0x14e437285c90c6e 0xd43a04077802e 0x39604c80a5028a) (w 0x1d0a03bc01700ee 0x1d02090c759006a 0x31407687350f8a 0x1e43a94133802e))) (q (q (w 0x1dc03cc133074a 0x15e00b805701da 0x13cc62480f5040d 0x13542698503056a) (w 0x155c138407783da 0x1c3338383066a 0x2d3c220894b0592 0x101a003c34703fa)) (q (w 0xeb41d78689071a 0x2d3c22280071296 0x12ac1a3805d0242 0x1fe427884f3021a) (w 0x73c3cc803312ba 0x172431b81fd0562 0x1b2c36d87cb0dca 0x7b40c985390dc2))))) (q (q (q (q (w 0x39400b8079002e 0x15c03b80bd01da 0x1b64370879d0d96 0x1c92003c0170a72) (w 0x10c19f40338542 0x10e4ca842b084a 0x982019c0330e6d 0xf6c3948b73106a)) (q (w 0x27ca02bc305006a 0x226419d813b0832 0x1e7437286370566 0x35443d405d8db2) (w 0x3dc20c872902b6 0xcc05280470992 0x1b942e4848f00ae 0xc1402e86d90f3a))) (q (q (w 0x1d3424080170a6a 0x5c01a8753000e 0x137402240078e82 0x27c3a84045951a) (w 0x2a02003c017000e 0x15e00b87f9034e 0x264052896f0e71 0x14d43fa805680f3)) (q (w 0x1740a2409f802e 0x172402b8099014a 0xd41df85350dca 0x1d3418281f1002e) (w 0x7c4021405d800e 0x3961b782d281ab 0xfb420386450d11 0x13242c3834905c2)))) (q (q (q (w 0x13ec08c82751066 0x8841128033008e 0x1f2c2e4874d03d2 0xefc36c879d0db6) (w 0x5c29a86e50526 0x5fc0fd80e4808f 0x29401987250206 0x172406a80470132)) (q (w 0xc140cf85350dca 0x5c02e80070e9a 0x8cc28a80e48067 0xcc062804782b6) (w 0x67c0f8830500ba 0x1c3a68017077e 0x294021873c8067 0x1cba021c1f1013e))) (q (q (w 0x7c41828043008e 0x1c0cf874d0066 0x219c0868aa08067 0x294399829302fe) (w 0x14d437285c900ae 0x13c00f81f1000e 0x10e00b81fd0066 0x2c03080b101d1)) (q (w 0x4341d140479212 0x7a411282d50e86 0x11c39980a51066 0x1b6c2e4805f0ca6) (w 0x5c0cf85350dca 0x10c00f87270526 0x5c019804f000e 0x44c03e40078ea2)))))) (q (q (q (q (q (w 0x1e429a87f90dca 0x7e00b83bf017a 0x1b940fe85c901f5 0xce00380170a6a) (w 0x27141ed87a70ded 0x1bdc1404043872e 0x26dc24c83d50dea 0x2d1c08681210872)) (q (w 0x10c39f80a50fd2 0xcc29a86e50b92 0x1c00f8529060a 0x8dc00b8035077e) (w 0xf6c0938728803f 0x1e243b84033872e 0xccc20f85f50a02 0x18040a8810b0662))) (q (q (w 0x185c309865f0cc6 0x183424a81f300ee 0x1b643ce86db0f96 0x172414686e10d96) (w 0x1cd400b85350dca 0x1cd2021c033077e 0xcc0218047814a 0x1d4c00f80070e9a)) (q (w 0x11a01ac017006a 0x1b942e48c5d0066 0x1c00b85350e9a 0x1e3a88035003e) (w 0x5c0038041009d 0x7d42c740078ea2 0x3340be800a803f 0x228404487df07a2)))) (q (q (q (w 0x24da019cac307b6 0x5c0528031005e 0x4fc15a8162805f 0x207a01ac48d09b2) (w 0x2acc288858d09ee 0x135c17d40418566 0x13fc021c0a7160e 0xc00080c9046a)) (q (w 0x19542de882f0bd2 0xa342ec85ff0c2e 0x14cc36c86e50b92 0x1bb42354001802e) (w 0x16ec001c031134a 0x404084ff0402 0x17a430b85d70be6 0x172414686d9105e))) (q (q (w 0x600b85330dca 0xc2ee85cd01c5 0x89427f82010232 0x17a400082930da6) (w 0x1b6441786e50b92 0x10a000c0170a66 0x17642ff86170caa 0xc613f874a8007)) (q (w 0x1a4a021c0330e69 0xd9c357841f0c92 0x163427b855308ce 0x20bc26c82b50b12) (w 0x5c29986d90f3a 0xe3420f8770808f 0x6426b8663075a 0x1fa40c080410c2e))))) (q (q (q (q (w 0x1f2c32182b3025e 0x1b643ce882f0db6 0x17240dd80a5008e 0x10600b85330dca) (w 0x10d401781e90005 0x2940dd80410002 0x17a41df80470086 0x1b6441786e50b92)) (q (w 0x214c00b80070a66 0x1c00b8489002e 0x1e9c067800a8003 0xf6c1cb852d13ba) (w 0x222c22f87350e52 0x123429986e50c6e 0xd1c0854003802e 0x7cc26586b90f82))) (q (q (w 0x197c37086cb091a 0x17240dd8c5d0c2e 0x1e7401a8003014a 0x14cc37286d9105e) (w 0x16ea020c017091a 0x10d45fd802f0446 0x317430b8041022a 0x17a400180a50376)) (q (w 0xd436d87750b92 0x1b9436c882f0f3a 0x214c00b848d0a66 0x14bc0008217002e) (w 0x214a000c017000e 0x1d4a001c0170202 0x40014007801a 0x15403540018ea2)))) (q (q (q (w 0x1cfa001c9830016 0x112419f402f801a 0x78c5514035808a 0x1b942e481288083) (w 0x1cd2021c6db0f06 0x1163a6874101aa 0x145c00587a10071 0xba41dd88d31716)) (q (w 0xf0c06082fc8073 0xcd420d839101b6 0x2941fa8092808f 0x19543308047080a) (w 0x2f6c10488b10966 0x15340c188711316 0x1b942e48643052a 0x1e0c36c879d0efe))) (q (q (w 0x11e00b85350db6 0x200c46f80650431 0x194c371803500f6 0xb14054805f0486) (w 0x1ca42d681f1001a 0x14bc023874d0ea6 0x157a01ac0170ace 0x882023c0170912)) (q (w 0x4c414680430156 0x1b942e48643052a 0x122436d86d9105e 0x1d4005404f802e) (w 0xba402c83290072 0x159456e403983c6 0x9cc05984ad0f62 0x17c37180390e96))))))) (q (q (q (q (q (q (w 0xb1422489090a4e 0x13c04c87530e52 0xd432e8047005e 0x1e0c36c882f0ace) (w 0xa5400b85350db6 0x22c427c8b14806b 0x1b6c3c18015171a 0x56158801703fa)) (q (w 0x1c5c11e84cd00e1 0x122412c810909c6 0x8d424f809b002a 0xaa415682b111ee) (w 0x2b5c5db80c30036 0xa5401a81fd1046 0x1b942e485e90c6e 0x1b8436586d90efe))) (q (q (w 0x400b85350db6 0x121408d8728802b 0x18dc2e4882f02da 0x1b9436c86e1008a) (w 0x41401887350a6a 0x5400b80a50e82 0x11140c180928037 0x4c4419879d044a)) (q (w 0x1b6402186430b92 0x14d41fa86e50db6 0x1ca2018c017052a 0x1b942e482a902da) (w 0xc43a087350a6a 0x6c00a8001002e 0x5600b8015020a 0x1a9c24a81f307dd)))) (q (q (q (w 0x17243ce828d0306 0x1b9436c80430c86 0x5c052853503c2 0x5b43a0401b852a) (w 0x14d437280210e52 0x12ac1fd4031802e 0x2fd460483ff021a 0x1e0c37285c901d6)) (q (w 0x6c39a40358db6 0x6e00080150062 0x190c62082950045 0x1e7437285c90bd2) (w 0x1b6c3c188b10db2 0x8e2a680170a6a 0x5c24a80e1016d 0x54000801b0046))) (q (q (w 0x2841a486ac8037 0x1af421f815d00d2 0x1a0c08a81cb095a 0x1b6c3ba86e50c1a) (w 0x125429c86e10d96 0x41400b4023802e 0x95458140318036 0x80405c82c90f1e)) (q (w 0x88405d82bb0a02 0x17a462081ad0b86 0x1b6c3c186e50b92 0x125429a86d90efe) (w 0xe60f98295002e 0x232021c007002d 0x38401a895f038e 0x149c17480390132))))) (q (q (q (q (w 0x85c39487530e96 0xa540f9802115d6 0x23c424a86430a5e 0x1b6c3c186e50b92) (w 0x10c1d280230a6a 0x5400b80310036 0x1b8c00140018002 0xe5c46e80968007)) (q (w 0x1194559401587b6 0x100c20080f8802f 0x86077837c8037 0x8e000825f1539) (w 0x257412080370795 0x30c15981b317ae 0x7cc306800f0c6e 0x125429c86e50bd2))) (q (q (w 0xf6c563802a801f 0x43a88a63015a 0xae3a880050e82 0xc600080830b21) (w 0xef2015c02b0e9d 0x97c4008023012a 0x1e5400084130372 0xf8400084130372)) (q (w 0x62a011c7510056 0x110c0ce402b8276 0xde1518456806b 0x131a01cc4cb0939) (w 0x6e40088b8b0822 0x428a80230ace 0xba40f1804107f2 0x1d02008c001025a)))) (q (q (q (w 0x3c0164015802a 0x4400a8023001f 0x72008c7290e9e 0x46008801d8002) (w 0x1e8428981b91529 0x159c17484a3007a 0xf8400080110046 0x4ec49a40118022)) (q (w 0x24e40c288968047 0x122c01c402d8002 0x6bc0d880368073 0xde000812d031e) (w 0x2bc19f842b021d 0x2b1418c8505097a 0x1f9c12f826309d2 0xd201ec00105e2))) (q (q (w 0x1bc38980f103b2 0x1b450186e31276 0x4b43f380e7082a 0x80a01ac00100be) (w 0x158a020c001048a 0x2d2021c2b30286 0x4b402983230452 0x16c01440458002)) (q (w 0x2c114813505da 0xf7c17885a90616 0xa600084a302e6 0x672023c00101a1) (w 0x63c01b818b03a6 0x40968041008a 0x10622d8740806f 0xc0c49d81d90731)))))) (q (q (q (q (q (w 0x1ba4091833f00c6 0x116000819b0572 0x11411480470015 0x116000819b0006) (w 0x128c04180370061 0x1b8c02240318002 0x11e000820e808b 0x6e2027c001045d)) (q (w 0x40f740538002 0x15e000811e80ab 0x83202cc0010415 0x412f405b8002) (w 0x18e000826480bb 0x9ea032c00104d5 0x414240698002 0x1b6000828680d7))) (q (q (w 0xc72037c00105e1 0x41b040758002 0x1e6000839880ef 0x72203ec0010109) (w 0x411340818002 0x22600080ca810b 0x8a2046c0010335 0x420b40938002)) (q (w 0x20e0008082812b 0x4aa04bc0010259 0x4092409b8002 0x960008024813f) (w 0x19a050c001049d 0x402640678002 0x1ce0008072809b 0xeaa000c00101b9)))) (q (q (q (w 0x20c53340a58d2a 0x1dac385838e814f 0x2214051809d0972 0x26cc17b82f90f96) (w 0x90414e862f0c6a 0xb204ec1430186 0x1f2c3c1879d0036 0x1cd429a86db0db2)) (q (w 0x18f200dc2b30022 0x228401a4027804e 0x16ac04b803d06d6 0x1d3a016c57f0a5e) (w 0xb60168035814e 0xcfc0698281136d 0x1dc1b5804d0e9a 0x9a436c804300ba))) (q (q (w 0x14bc24a85350b56 0x59201ec02d0afe 0x1d340a1802501be 0x1d3c004851f07be) (w 0x1d44159802d007a 0x13f4052863c804b 0x10c423483ed06ce 0x20bc24a84cb0da2)) (q (w 0xb60a1855d00e6 0x25c01283bf0035 0x9a00dc03503c6 0xd7c4308a231846) (w 0x118424c84c90672 0x15342b3857f136e 0xb43a684390f3a 0x1b9430686db0f96))))) (q (q (q (q (w 0x125401285350db2 0x4439a83bf0036 0xe43a64027887a 0x9c016c74f0012) (w 0x6e012854d0036 0x6a429a81df02f1 0x4400d87410e6a 0x16a401b8548804b)) (q (w 0x1d3c04181c50afe 0x4400d8187004a 0x942c9802c804b 0x61c3a087510a9a) (w 0x6e00887350036 0x1a6c2d984b905b1 0xd9c31e841f0d22 0x13dc27c855308ce))) (q (q (w 0x16244ae8a47017e 0x1f2c37286371706 0x1b643ce882f0db6 0x212a012c4cb0a72) (w 0xacc09e820709f6 0xe3a013c79d0f02 0xbc39d402d8f9a 0xd6082874e805f)) (q (w 0x4400d80070e9d 0xde03280f2800f 0x1c3a9851b0061 0x343a740318036) (w 0x19bc102802c8073 0xb63c283410bc2 0x2154083803f01b1 0xa201ec045011a)))) (q (q (q (w 0x1d4c00381730b4e 0x2bec01640298036 0xaac01e84190e2a 0x114406182f7013a) (w 0xe2c0a1848b0cee 0x1d4c3a687410082 0x6c008843d0e6a 0xc401480070012)) (q (w 0x18a003c01d0e52 0x1cd2008c28b021a 0x74c3c94015802a 0xc14035855b17c2) (w 0xe003805d0006 0x23c17385bf006d 0x26c0308c8d06fa 0x17c037800b0126))) (q (q (w 0xa00dc74d0092 0x3fa001c06f0fce 0x1d442568c0f051e 0x9c1348aeb0006) (w 0x1e0c3e5801b03e6 0x1b2c36c879d0db6 0x1d2c2bf85ab0dc2 0x190c39482b316e6)) (q (w 0x1c3a685350dca 0x1ca45b982b3004a 0x743a78007002a 0xf7c05040038e82) (w 0xc3a080158a3e 0x9600e87288037 0x1d343a5801b010e 0xe00380030012)))))))) (q (q (q (q (q (q (w 0x63200dc06d0271 0x1f43a8402783ea 0x1c001811d0e9e 0x203400b82408053) (w 0xc06187810f3a 0x13fc55e40178566 0x9b42f8856b1352 0x2ebc1d280c301b6)) (q (w 0x262c3bf86e50c6e 0x1e744c886db0f06 0x1b8436584ad0db2 0x1d2c24780030a62) (w 0x9400380290a9a 0x51c0388602805b 0x1a8415986ef0836 0x12c25683a5002e))) (q (q (w 0x1d2c241854d0006 0xb43a780090e9a 0x2f0200bc0070052 0x20bc3ce89290046) (w 0x1d3424184cb0052 0x21402c874b0012 0x1d3c00b87290a42 0x29c2011c007005a)) (q (w 0x1bbc351898b0022 0x1d3400b87290046 0x12b4016874f0012 0x46003874b0052) (w 0x1a8415980d70115 0xe2c22d854d018e 0x1d3c004874d0906 0xc00887350e1e)))) (q (q (q (w 0x2fa200bc0070e96 0x1a412981d50556 0x1ca402c80850a42 0x1b9c494813b002e) (w 0xefc0c3857f0b52 0x1d3424184cb08b6 0x1cd4387874f0012 0x1c3a580030022)) (q (w 0x1c00d80468007 0x175c2f980568023 0x6e003874a802f 0xc076803310a5) (w 0x8c00287508047 0x8e0018034800b 0xc002802f08b6 0x268c5d640058e9e))) (q (q (w 0x22bc38b85710a9e 0x12b46258017052e 0x29c405984b70032 0x1dd421a84ad1352) (w 0x1b6441786db0f06 0x1fc29986e10d96 0x6c0028729090a 0x1600e874f0046)) (q (w 0x1e200bc0030ea5 0x17c371809100f6 0x143a6800d0892 0x200a002c74f002e) (w 0x360c883bd02de 0x10200cc51b0549 0x5540134029802a 0x27c04d819d0016))))) (q (q (q (q (w 0x672013c05b00aa 0x62c0c78155035e 0x16c013804f02ce 0x9e04180090102) (w 0x140418019002d 0x1b8c00f80948033 0x754013800107fe 0x6439a401f80be)) (q (w 0x9e00280290033 0x19f402887750025 0x2d9c2e8876b12aa 0xc201840118d6) (w 0x2cc3e182548027 0x524086802a8053 0xa400988c50cea 0x114402f801f0132))) (q (q (w 0x1d04241838b0186 0x6c25680170e9a 0x20c004801503aa 0x1ca401380050032) (w 0xbac0064005803a 0x16402980750022 0x622006c0050a4e 0x23418182b90042)) (q (w 0xcfc217893b0112 0x460298353039a 0x14082800f0239 0x1d52007c7290006) (w 0x1d5c248848b0012 0x3a009c007000a 0xf8401d400f803a 0x5600b800f0e9e)))) (q (q (q (w 0x50c36484c90021 0x241f0874d086a 0x1d2c3a78729095a 0x3c00b81f30026) (w 0x460038005002a 0x1d3c1f080850019 0x3600780170022 0x1fc011400f8e6a)) (q (w 0x3c3af87590926 0xe400380050006 0x306c4ba4003801a 0x18243588b6d02ea) (w 0x45c20786130c5e 0x133c26684eb0222 0x12b421a81430d92 0x3600780050026))) (q (q (w 0x346258c710ddd 0x12b40f9838b086a 0x27d2006c00f000a 0x1f92008c059010a) (w 0x259442d8a1f00ce 0x4e28f80090b4e 0x32341be82e7067d 0x24c15c80610002)) (q (w 0x13ac08680fd0616 0x2c0098751095a 0x1d340f9830b01fa 0xf7c28f80090e96) (w 0xc2168007000a 0xc0088729002e 0x343a04001802e 0x3c00d80010082)))))) (q (w 0x9400180090e9a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h56 h58 h59 h64 h79 h100 h112 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have u78 := (R (R (R Z3952 u14 14) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2752161 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1245 57),Z2335,Z3501⟩,⟨(R u1 Z414 1),(R u85 Z1487 85),Z2647,Z3721⟩,⟨(R u79 Z763 79),(R u100 Z1797 100),(R u57 Z2928 57),Z3882⟩,⟨Z1029,Z2011,Z3225,Z1029⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1311 u28 28) u58 58),(R (R Z2406 u15 15) u48 48),Z3563⟩,⟨(R u12 Z473 12),(R u78 Z1543 78),(R u100 Z2683 100),Z3774⟩,⟨(R Z906 u17 17),(R u100 Z1858 100),(R u121 Z3029 121),Z4048⟩,⟨(R u21 Z1077 21),(R u121 Z2109 121),Z3261,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1366 u28 28) u59 59),Z2548,Z3615⟩,⟨(R u12 Z521 12),(R u79 Z1596 79),Z2798,Z3823⟩,⟨Z944,Z1905,(R Z3099 u122 122),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u21 Z1130 21),Z2188,Z3328,(R u21 Z1130 21)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z1429,Z2606,Z3668⟩,⟨(R u16 (R u12 Z576 12) 16),(R (R Z1735 u33 33) u36 36),Z2851,Z3862⟩,⟨Z982,(R u37 Z1959 37),(R u121 Z3144 121),Z4167⟩,⟨(R u85 Z1170 85),(R u100 Z2263 100),Z3432,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1256 u17 17),Z2361,Z3509⟩,⟨(R u65 Z437 65),Z1496,(R u56 Z2652 56),Z3745⟩,⟨(R (R u79 Z774 79) u80 80),(R u100 Z1801 100),(R u121 Z2937 121),Z3886⟩,⟨Z1038,Z2064,(R (R Z3233 u59 59) u64 64),Z1038⟩⟩,⟨⟨Z87,Z1325,Z2425,Z3569⟩,⟨(R u78 Z491 78),(R Z1548 u96 96),(R u100 Z2693 100),Z3780⟩,⟨Z922,(R u100 Z1867 100),(R u121 Z3039 121),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u21 Z1083 21),(R (R Z2138 u44 44) u58 58),(R (R (R Z3314 u96 96) u112 112) u120 120),(R u21 Z1083 21)⟩⟩,⟨⟨Z139,Z1373,(R Z2563 u58 58),Z3635⟩,⟨(R Z538 u15 15),(R Z1601 u96 96),Z2806,Z3828⟩,⟨Z956,(R u37 Z1910 37),(R Z3104 u122 122),Z4132⟩,⟨(R u21 Z1141 21),(R (R Z2195 u44 44) u59 59),Z3339,(R u21 Z1141 21)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z1445 u76 76) u96 96),(R Z2616 u59 59),Z3694⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1752 100),(R (R Z2855 u117 117) u120 120),Z3868⟩,⟨Z989,(R u37 Z1970 37),Z3178,Z989⟩,⟨(R u32 Z1187 32),(R u37 Z2284 37),Z3439,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1274 121),(R u78 Z2373 78),Z3519⟩,⟨(R u65 Z447 65),Z1507,(R u56 Z2660 56),Z3752⟩,⟨Z896,(R u100 Z1845 100),(R u121 Z2941 121),Z4027⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),Z3239,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1338 u122 122),(R Z2429 u112 112),Z3575⟩,⟨(R u78 Z503 78),(R u32 Z1558 32),(R u56 Z2766 56),Z3786⟩,⟨Z926,(R u37 Z1873 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4064⟩,⟨(R u85 Z1106 85),Z2145,Z3318,(R u85 Z1106 85)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1388,Z2580,Z3644⟩,⟨(R u79 Z555 79),(R u32 (R u16 Z1620 16) 32),(R u56 Z2814 56),Z3833⟩,⟨(R Z962 u17 17),(R u101 Z1933 101),(R u57 Z3112 57),(R (R Z4139 u48 48) u112 112)⟩,⟨Z1154,Z2218,Z3353,Z1154⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R u21 Z1455 21),Z2636,Z3708⟩,⟨(R u78 Z715 78),Z1758,(R (R u56 Z2881 56) u64 64),Z3874⟩,⟨(R Z1011 u28 28),(R u101 Z1985 101),(R (R Z3184 u58 58) u64 64),(R Z1011 u28 28)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u37 Z2291 37),Z3449,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1288,Z2382,Z3525⟩,⟨Z459,Z1518,(R u100 Z2676 100),Z3756⟩,⟨Z900,(R u100 Z1853 100),(R (R u121 Z2945 121) u122 122),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u85 Z1062 85),(R u121 Z2096 121),Z3252,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1352,(R u121 Z2516 121),Z3608⟩,⟨Z512,(R Z1579 u15 15),Z2771,Z3792⟩,⟨(R Z932 u81 81),(R u101 Z1889 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4117⟩,⟨(R u85 Z1111 85),(R Z2167 u122 122),Z3323,(R u85 Z1111 85)⟩⟩,⟨⟨(R u72 Z179 72),Z1392,(R Z2591 u122 122),Z3661⟩,⟨(R Z562 u76 76),Z1730,Z2824,Z3858⟩,⟨Z970,(R u101 Z1939 101),(R u121 Z3132 121),Z4147⟩,⟨(R u85 Z1159 85),Z2222,Z3410,(R u85 Z1159 85)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R u21 Z1462 21),Z2643,Z3715⟩,⟨(R (R u78 Z721 78) u80 80),Z1785,(R u57 Z2924 57),Z3878⟩,⟨Z1017,(R u101 Z1996 101),(R Z3207 u122 122),Z1017⟩,⟨(R (R Z1230 u96 96) u120 120),(R u101 Z2317 101),Z3495,(R (R Z1230 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1248 57),Z2346,Z3505⟩,⟨(R u1 Z420 1),(R u85 Z1488 85),(R u56 Z2648 56),Z3722⟩,⟨(R (R u79 Z771 79) u80 80),(R u100 Z1798 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3883⟩,⟨Z1030,(R (R (R Z2033 u8 8) u36 36) u48 48),Z3227,Z1030⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1312 u28 28) u58 58),Z2420,Z3564⟩,⟨(R u12 Z474 12),Z1544,(R u100 Z2687 100),Z3775⟩,⟨(R Z908 u17 17),(R u100 Z1859 100),(R u121 Z3036 121),Z4049⟩,⟨(R u21 Z1078 21),(R Z2112 u97 97),Z3262,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1367 u59 59),Z2551,Z3619⟩,⟨(R u12 Z522 12),Z1597,Z2799,Z3825⟩,⟨Z945,(R u37 Z1906 37),(R Z3100 u122 122),Z4125⟩,⟨(R u21 Z1131 21),(R (R Z2191 u44 44) u59 59),Z3331,(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z1435,Z2610,Z3670⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u100 Z1749 100),Z2852,Z3863⟩,⟨(R Z983 u81 81),(R u37 Z1960 37),(R u121 Z3150 121),(R Z983 u81 81)⟩,⟨(R u85 Z1171 85),(R (R Z2272 u76 76) u112 112),Z3433,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1265 121),(R u78 Z2362 78),Z3512⟩,⟨(R u65 Z440 65),Z1500,(R u56 Z2654 56),Z3746⟩,⟨(R (R u79 Z775 79) u80 80),Z1808,(R u121 Z2938 121),Z4018⟩,⟨Z1039,(R u57 Z2067 57),(R (R Z3234 u59 59) u64 64),Z1039⟩⟩,⟨⟨Z88,Z1328,(R u79 Z2426 79),Z3570⟩,⟨(R u78 Z492 78),Z1553,Z2753,Z3782⟩,⟨Z923,(R u100 Z1868 100),(R u121 Z3040 121),Z4057⟩,⟨(R u21 Z1085 21),(R (R Z2140 u44 44) u58 58),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u21 Z1085 21)⟩⟩,⟨⟨Z141,Z1375,(R Z2565 u58 58),Z3637⟩,⟨(R u79 Z550 79),(R u32 Z1608 32),(R u56 Z2811 56),Z3829⟩,⟨(R Z957 u17 17),(R u37 Z1911 37),Z3105,(R (R Z4133 u48 48) u112 112)⟩,⟨(R u21 Z1142 21),Z2201,Z3341,(R u21 Z1142 21)⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z1446 u76 76) u96 96),(R Z2618 u59 59),Z3696⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1753 100),(R (R Z2856 u117 117) u120 120),Z3870⟩,⟨Z990,(R u37 Z1971 37),(R (R Z3179 u58 58) u64 64),Z990⟩,⟨(R u56 Z1189 56),(R u37 Z2285 37),Z3443,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1277 121),(R u78 Z2374 78),Z3521⟩,⟨(R u65 Z449 65),(R u32 Z1511 32),Z2662,Z3753⟩,⟨Z897,(R u100 Z1846 100),(R u121 Z2942 121),Z4032⟩,⟨(R u21 Z1050 21),(R u57 Z2080 57),Z3242,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1339 u122 122),Z2488,Z3577⟩,⟨(R u78 Z504 78),(R u32 Z1560 32),(R u56 Z2767 56),Z3787⟩,⟨Z927,(R u37 Z1875 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4114⟩,⟨(R u85 Z1107 85),Z2152,Z3319,(R u85 Z1107 85)⟩⟩,⟨⟨(R u72 Z173 72),Z1389,Z2586,Z3645⟩,⟨(R u79 Z556 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 Z2815 56),Z3835⟩,⟨Z967,(R u101 Z1934 101),(R u57 Z3117 57),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u85 Z1156 85),Z2219,Z3359,(R u85 Z1156 85)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R u21 Z1456 21),Z2639,Z3710⟩,⟨(R (R u78 Z718 78) u80 80),(R Z1763 u97 97),(R (R u56 Z2884 56) u64 64),Z3875⟩,⟨(R Z1013 u28 28),(R u101 Z1986 101),Z3198,(R Z1013 u28 28)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u101 Z2304 101),Z3488,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1293,Z2394,Z3540⟩,⟨(R u12 Z462 12),(R u78 Z1532 78),Z2677,Z3757⟩,⟨Z901,(R u100 Z1854 100),(R u121 Z3026 121),Z4042⟩,⟨(R u85 Z1066 85),(R u121 Z2100 121),Z3258,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1363 u28 28) u59 59),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3610⟩,⟨(R u12 Z515 12),(R u79 Z1591 79),(R Z2778 u53 53),Z3816⟩,⟨Z936,(R u101 Z1891 101),Z3088,Z4121⟩,⟨(R u85 Z1112 85),(R Z2168 u122 122),Z3325,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z1393,(R Z2592 u122 122),Z3663⟩,⟨(R u16 (R u12 Z566 12) 16),Z1731,(R Z2832 u53 53),Z3859⟩,⟨Z971,(R u101 Z1941 101),(R u121 Z3137 121),Z4152⟩,⟨(R u85 Z1166 85),(R u100 Z2251 100),Z3424,(R u85 Z1166 85)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R u85 Z1475 85),Z2644,Z3716⟩,⟨(R (R u78 Z723 78) u80 80),(R (R Z1787 u33 33) u36 36),(R u57 Z2925 57),Z3879⟩,⟨Z1020,(R u101 Z1998 101),(R Z3209 u122 122),Z1020⟩,⟨Z1235,(R u101 Z2320 101),Z3496,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1251 57),(R (R Z2351 u14 14) u48 48),Z3506⟩,⟨Z429,(R u85 Z1490 85),Z2649,Z3724⟩,⟨(R (R u79 Z772 79) u80 80),(R u100 Z1799 100),(R u121 Z2935 121),Z3884⟩,⟨Z1036,(R u100 (R u72 Z2044 72) 100),Z3231,Z1036⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1314 u28 28) u58 58),(R u79 Z2421 79),Z3566⟩,⟨(R u12 Z475 12),(R u78 Z1545 78),Z2688,Z3776⟩,⟨Z920,(R u100 Z1865 100),(R u121 Z3037 121),Z4054⟩,⟨(R u21 Z1080 21),Z2117,Z3263,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1369,Z2560,Z3620⟩,⟨Z528,(R u79 Z1598 79),(R (R Z2802 u117 117) u120 120),Z3826⟩,⟨Z946,(R u37 Z1907 37),(R Z3101 u122 122),Z4126⟩,⟨(R u21 Z1133 21),(R (R Z2193 u44 44) u59 59),Z3333,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z1441 u76 76) u96 96),Z2613,Z3689⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1750 100),(R (R Z2853 u117 117) u120 120),Z3864⟩,⟨(R Z985 u81 81),(R u37 Z1961 37),(R Z3155 u117 117),(R Z985 u81 81)⟩,⟨Z1180,(R u37 Z2278 37),Z3436,Z1180⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1268 121),(R u78 Z2365 78),Z3515⟩,⟨(R u65 Z441 65),(R u32 Z1501 32),Z2656,Z3747⟩,⟨Z883,Z1811,(R u121 Z2939 121),(R (R Z4025 u48 48) u112 112)⟩,⟨Z1040,(R u57 Z2070 57),(R (R Z3236 u59 59) u64 64),Z1040⟩⟩,⟨⟨(R u1 Z90 1),(R Z1336 u122 122),(R u79 Z2427 79),Z3572⟩,⟨Z495,(R u32 Z1554 32),(R u56 Z2764 56),Z3783⟩,⟨Z924,(R u100 Z1869 100),(R u121 Z3041 121),Z4058⟩,⟨(R u85 Z1103 85),(R (R Z2141 u44 44) u58 58),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1377,(R Z2567 u58 58),Z3639⟩,⟨(R u79 Z551 79),(R u32 (R u16 Z1609 16) 32),(R u56 Z2812 56),Z3830⟩,⟨(R Z959 u17 17),(R u37 Z1913 37),(R u57 Z3106 57),(R (R Z4134 u48 48) u112 112)⟩,⟨(R u21 Z1143 21),Z2205,Z3351,(R u21 Z1143 21)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R u21 Z1449 21),(R Z2619 u59 59),Z3703⟩,⟨(R u78 Z651 78),(R u100 Z1754 100),(R u56 Z2863 56),Z3872⟩,⟨Z992,(R u37 Z1972 37),(R (R Z3180 u58 58) u64 64),Z992⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u37 Z2287 37),Z3446,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1280 121),(R u78 Z2375 78),Z3522⟩,⟨(R u65 Z450 65),(R u32 Z1513 32),(R u56 Z2665 56),Z3754⟩,⟨Z898,(R u100 Z1848 100),(R u121 Z2943 121),Z4033⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2086 u33 33),Z3245,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1340 u122 122),(R u57 Z2490 57),Z3578⟩,⟨Z505,(R u32 Z1562 32),(R u56 Z2768 56),Z3789⟩,⟨Z929,(R u37 Z1879 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u85 Z1108 85),(R Z2164 u122 122),Z3321,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z1390,(R Z2588 u122 122),Z3649⟩,⟨(R u79 Z557 79),Z1712,(R u56 Z2816 56),Z3837⟩,⟨Z968,(R u101 Z1936 101),(R u57 Z3118 57),Z4141⟩,⟨(R u85 Z1157 85),Z2220,Z3403,(R u85 Z1157 85)⟩⟩,⟨⟨(R u72 Z402 72),(R u21 Z1458 21),Z2641,Z3712⟩,⟨(R (R u78 Z719 78) u80 80),Z1765,(R (R u56 Z2885 56) u64 64),Z3876⟩,⟨(R Z1014 u28 28),(R u101 Z1987 101),(R Z3205 u122 122),(R Z1014 u28 28)⟩,⟨(R u72 Z1214 72),(R u101 Z2310 101),Z3489,(R u72 Z1214 72)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1305,Z2399,Z3543⟩,⟨(R u12 Z463 12),Z1533,(R u100 Z2681 100),Z3763⟩,⟨Z903,(R u100 Z1855 100),(R u121 Z3027 121),Z4043⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2102 121),Z3259,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1364 u28 28) u59 59),Z2541,Z3613⟩,⟨(R u12 Z516 12),Z1592,Z2796,Z3817⟩,⟨Z941,(R u101 Z1895 101),Z3097,Z4122⟩,⟨Z1128,(R Z2169 u122 122),Z3326,Z1128⟩⟩,⟨⟨(R u100 Z183 100),Z1422,(R Z2593 u122 122),Z3665⟩,⟨(R u12 Z567 12),Z1732,Z2849,Z3860⟩,⟨Z972,Z1957,(R u121 Z3138 121),Z4153⟩,⟨(R u85 Z1167 85),Z2252,Z3427,(R u85 Z1167 85)⟩⟩,⟨⟨Z406,(R u85 Z1481 85),Z2645,Z3718⟩,⟨(R u79 Z761 79),(R (R Z1788 u33 33) u36 36),(R u57 Z2926 57),Z3880⟩,⟨Z1023,(R u101 Z2000 101),(R Z3210 u122 122),Z1023⟩,⟨(R u57 Z1239 57),Z2325,Z3498,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1254 57),(R (R Z2353 u14 14) u48 48),Z3508⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),Z2651,Z3742⟩,⟨(R (R u79 Z773 79) u80 80),(R u100 Z1800 100),(R u121 Z2936 121),Z3885⟩,⟨Z1037,(R u100 (R u72 Z2050 72) 100),(R (R Z3232 u59 59) u64 64),Z1037⟩⟩,⟨⟨(R u65 Z71 65),Z1317,(R u79 Z2424 79),Z3568⟩,⟨Z479,(R u78 Z1546 78),(R u100 Z2689 100),Z3778⟩,⟨Z921,(R u100 Z1866 100),(R u121 Z3038 121),Z4055⟩,⟨(R u21 Z1081 21),Z2135,Z3291,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1372,(R Z2562 u58 58),Z3632⟩,⟨Z532,(R u79 Z1599 79),(R (R Z2803 u117 117) u120 120),Z3827⟩,⟨Z954,(R u37 Z1908 37),(R Z3102 u122 122),Z4131⟩,⟨(R u21 Z1140 21),(R (R Z2194 u44 44) u59 59),Z3337,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1443 u76 76) u96 96),(R Z2615 u59 59),Z3691⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1751 100),(R (R Z2854 u117 117) u120 120),Z3866⟩,⟨(R Z988 u81 81),(R u37 Z1969 37),Z3158,(R Z988 u81 81)⟩,⟨Z1182,(R u37 Z2281 37),Z3437,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1271 121),Z2372,Z3517⟩,⟨(R u65 Z443 65),(R u32 Z1504 32),(R u56 Z2658 56),Z3749⟩,⟨Z894,(R Z1817 u97 97),(R u121 Z2940 121),Z4026⟩,⟨Z1041,(R u57 Z2074 57),(R Z3237 u59 59),Z1041⟩⟩,⟨⟨(R u1 Z91 1),(R Z1337 u122 122),(R u79 Z2428 79),Z3574⟩,⟨(R u78 Z502 78),(R u32 Z1557 32),(R u56 Z2765 56),Z3784⟩,⟨Z925,(R u100 Z1870 100),Z3052,Z4063⟩,⟨(R u85 Z1104 85),(R (R Z2143 u44 44) u58 58),Z3317,(R u85 Z1104 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1381,Z2579,Z3641⟩,⟨Z554,(R u32 (R u16 Z1614 16) 32),(R u56 Z2813 56),Z3832⟩,⟨(R Z960 u17 17),(R u101 Z1932 101),(R u57 Z3111 57),(R (R Z4138 u48 48) u112 112)⟩,⟨(R u21 Z1144 21),Z2217,Z3352,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R u21 Z1452 21),Z2630,Z3707⟩,⟨(R u78 Z706 78),Z1755,(R (R u56 Z2880 56) u64 64),Z3873⟩,⟨(R Z1010 u28 28),(R u37 Z1973 37),(R (R Z3181 u58 58) u64 64),(R Z1010 u28 28)⟩,⟨(R u32 Z1193 32),(R u37 Z2290 37),Z3447,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1282 u81 81),(R Z2376 u112 112),Z3524⟩,⟨Z455,(R u32 Z1515 32),Z2675,Z3755⟩,⟨Z899,(R u100 Z1849 100),(R u121 Z2944 121),Z4034⟩,⟨(R u85 Z1060 85),(R u121 Z2093 121),Z3246,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1341,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3579⟩,⟨(R Z509 u76 76),Z1571,Z2770,Z3791⟩,⟨(R Z930 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4116⟩,⟨(R u85 Z1109 85),(R Z2166 u122 122),Z3322,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1391,(R Z2589 u122 122),Z3651⟩,⟨Z558,Z1729,Z2823,Z3854⟩,⟨Z969,(R u101 Z1937 101),(R Z3129 u53 53),Z4145⟩,⟨(R u85 Z1158 85),Z2221,Z3408,(R u85 Z1158 85)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R u21 Z1461 21),Z2642,Z3713⟩,⟨(R (R u78 Z720 78) u80 80),Z1782,(R u57 Z2923 57),Z3877⟩,⟨(R Z1015 u28 28),(R u101 Z1995 101),(R Z3206 u122 122),(R Z1015 u28 28)⟩,⟨(R u72 Z1220 72),(R u101 Z2316 101),Z3491,(R u72 Z1220 72)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1310 u28 28) u58 58),(R (R Z2404 u15 15) u48 48),Z3560⟩,⟨Z469,(R u78 Z1536 78),Z2682,Z3773⟩,⟨(R Z904 u17 17),(R u100 Z1857 100),(R u121 Z3028 121),Z4047⟩,⟨Z1076,(R u121 Z2106 121),Z3260,Z1076⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1365 u28 28) u59 59),Z2547,Z3614⟩,⟨(R u12 Z520 12),(R u79 Z1595 79),Z2797,Z3822⟩,⟨Z943,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3098,Z4123⟩,⟨Z1129,Z2170,Z3327,Z1129⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z1424,Z2594,Z3666⟩,⟨(R u16 (R u12 Z570 12) 16),(R (R Z1734 u33 33) u36 36),Z2850,Z3861⟩,⟨Z980,Z1958,(R u121 Z3143 121),Z4166⟩,⟨(R u85 Z1168 85),(R u100 Z2257 100),Z3428,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u85 Z1482 85),Z2646,Z3719⟩,⟨(R u79 Z762 79),(R u100 Z1796 100),(R u57 Z2927 57),Z3881⟩,⟨Z1024,Z2009,Z3211,Z1024⟩,⟨(R u57 Z1242 57),Z2329,Z3500,(R u57 Z1242 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

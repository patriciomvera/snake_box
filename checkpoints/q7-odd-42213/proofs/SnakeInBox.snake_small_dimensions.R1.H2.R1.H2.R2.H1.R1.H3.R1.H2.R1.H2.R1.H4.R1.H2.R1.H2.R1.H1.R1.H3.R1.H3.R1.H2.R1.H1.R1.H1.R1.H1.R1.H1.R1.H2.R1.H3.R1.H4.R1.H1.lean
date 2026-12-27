import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 57349) (lf 57349)) (lf 1384489) (lf 15906480269) (lf 15906480301)) (node (node (lf 756688309476966532) (lf 1245208) (lf 756688309476966532) (lf 756688309476966532)) (lf 16040583343) (lf 119311307530437) (lf 2023603)) (node (node (lf 14295408787) (lf 139653412798566) (lf 14295408787) (lf 14295408787)) (lf 34088551858214) (lf 68725718556749) (lf 9445872513900345000124)) (node (lf 10403094669) (lf 2089151) (lf 1153045214430691536) (lf 3293455))) (node (node (node (lf 2508919334607006007301) (lf 3293523) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1044931881915957384) (lf 14966972615) (lf 132507192058031)) (node (node (lf 11745239183) (lf 131952670539816) (lf 11745239183) (lf 11745239183)) (lf 11879702673) (lf 119311441748167) (lf 2007221)) (node (lf 47830433718279) (lf 4228341811) (lf 139103053717709) (lf 141304358887615)) (node (lf 122058542629006) (lf 17181409456) (lf 57731273252903) (lf 3244321))) (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 12396716465226540220432) (lf 508967238281003088)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 119311441764505) (lf 9445854497302812360920)) (node (lf 12282159251) (lf 1423205656064114732) (lf 123710025195735) (lf 17249067233)) (node (lf 12148088997) (lf 1468229558850871302) (lf 9076870068535266164902) (lf 3162411))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 13745036271623) (lf 13745036271623)) (lf 4228259887) (lf 6107619411) (lf 9445818463007429755056)) (node (node (lf 7748434236364146507923) (lf 136353669906516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988906012708) (lf 6376087635) (lf 17114816731)) (node (lf 119307280507017) (lf 16980091053) (lf 9371954918371161194702) (lf 3227907)) (node (lf 10847144912193109426215) (lf 5436448837) (lf 136905372803241) (lf 3162431)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (lf 57727649128487) (lf 7449747535) (lf 62129856897103)) (node (node (lf 1207006484530044932) (lf 126454038577176) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 26941189333009) (lf 8117540287063797563540) (lf 1859795)) (node (node (lf 14295441557) (lf 138555109113976) (lf 14295441557) (lf 14295441557)) (lf 105015642841255) (lf 123709890978005) (lf 2089087)) (node (lf 14832328845) (lf 140200551833775) (lf 15906709701) (lf 3326229))) (node (node (node (lf 13221568645) (lf 3244381) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 14966972559) (lf 140203773452495)) (node (node (lf 13892706439) (lf 1474612) (lf 13892706439) (lf 13892706439)) (lf 97318390276241) (lf 135804250415303) (lf 16712130775)) (node (lf 10256632912558071889926) (lf 12819341499) (lf 9298167940976811344076) (lf 9445881521099733975230)) (node (lf 158331889188880) (lf 14295867589) (lf 61029808136231) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 132506252353741) (lf 508967238012370992)) (node (node (lf 3422740499) (lf 1736788) (lf 3422740499) (lf 3422740499)) (lf 12282405043) (lf 136904298930389) (lf 1153058410315186392)) (node (lf 14429642887) (lf 16980091067) (lf 140202833862871) (lf 141304224686305)) (node (lf 11611185285) (lf 127008023044231) (lf 62129454243881) (lf 3309867))) (node (node (node (lf 22541666164741) (lf 1179664) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 14698586323) (lf 811091)) (node (node (lf 46732801122323) (lf 126458199326806) (lf 46732801122323) (lf 46732801122323)) (lf 103915996995749) (lf 16846135515) (lf 68727732019293)) (node (lf 118757524684936) (lf 1432179320012849198) (lf 53332689952801) (lf 3318163)) (node (lf 96218610196615) (lf 7315497029) (lf 68727060930605) (lf 3309887)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 468396903785332744) (lf 7449862223) (lf 69826438291535)) (node (node (lf 11610988677) (lf 139648178307096) (lf 11610988677) (lf 11610988677)) (lf 62125695672361) (lf 9003002018649834291348) (lf 16980582645)) (node (lf 12147925125) (lf 1107989974220161174) (lf 14832853205) (lf 69826438225983)) (node (lf 120958896783500) (lf 17248542909) (lf 1099008067021586628) (lf 3293463))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 62128917192783) (lf 1080995317645164718)) (node (node (lf 2951623176328392572936) (lf 126455917625396) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879653521) (lf 9076798002144061571270) (lf 17114783927)) (node (lf 100615582834835) (lf 16845889723) (lf 53332690001999) (lf 141304359002361)) (node (lf 29140078370853) (lf 116561924366468) (lf 495453140528185382) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 1080987069898670284) (lf 132507192074417)) (node (node (lf 10403094675) (lf 1966192) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 1117015867454570708) (lf 8389615707)) (node (lf 18143619768341) (lf 1548469) (lf 17114603743) (lf 17249018097)) (node (lf 30239724216359) (lf 745549) (lf 16712016103) (lf 3244337))) (node (node (node (lf 9740061028098481635332) (lf 126453501706256) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 11879702695) (lf 981902380739747986) (lf 2023669)) (node (node (lf 46732801122309) (lf 139652339056726) (lf 46732801122309) (lf 46732801122309)) (lf 1098977826827436180) (lf 9224371956933029675162) (lf 68727664902204)) (node (lf 155037179535378) (lf 12819325111) (lf 53332622934048) (lf 3211529)) (node (lf 127004935774343) (lf 14027432133) (lf 16980517101) (lf 3195205)))) (node (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (lf 792726454291169416) (lf 14027448519) (lf 13503584177088541343790)) (node (node (lf 1216014783430647814) (lf 116559507521576) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11216124826914795126800) (lf 51682885648454) (lf 2072821)) (node (lf 1237015) (lf 1531963) (lf 15101305045) (lf 69826371108926)) (node (lf 14966513807) (lf 140750240579760) (lf 1099008066618687652) (lf 3293467))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 53331750395921) (lf 62129856946257)) (node (node (lf 792713258540826760) (lf 1490998) (lf 792713258540826760) (lf 792713258540826760)) (lf 8855234388183685070992) (lf 9076798002144061472918) (lf 2039929)) (node (lf 14429659287) (lf 1548349) (lf 69825364418639) (lf 141304358969569)) (node (lf 99517413531813) (lf 56630151012359) (lf 9076870068535266394310) (lf 3227943))) (node (node (node (lf 13355901063) (lf 3309935) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 1728595) (lf 9445818464107210014896)) (node (node (lf 12013723795) (lf 117661971955796) (lf 12013723795) (lf 12013723795)) (lf 33538661834789) (lf 1117015867454554264) (lf 13946306041455445753914)) (node (lf 17593863946260) (lf 2072765) (lf 140202699579599) (lf 3162371)) (node (lf 56627600613383) (lf 1794253) (lf 136904835915945) (lf 3244349))) (node (node (node (lf 84122371432581) (lf 139647641436176) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 50583239802948) (lf 2007219)) (node (node (lf 10268876947) (lf 138553498501216) (lf 10268876947) (lf 10268876947)) (lf 34638307680295) (lf 68725718605909) (lf 141304224768189)) (node (lf 1794203) (lf 1564855) (lf 1013431976714764496) (lf 3326221)) (node (lf 127005875298439) (lf 14832738501) (lf 139104396091565) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 1695823) (lf 1135039063399170220)) (node (node (lf 756688309946753158) (lf 116558433779736) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040452239) (lf 117112149942421) (lf 2056419)) (node (node (lf 117110136283283) (lf 136355548954736) (lf 117110136283283) (lf 117110136283283)) (lf 34088551858198) (lf 12839366271999406669900) (lf 9445872513899808129212)) (node (lf 12684845205) (lf 140200551866551) (lf 1859683) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3342675) (lf 9463472261) (lf 9463472261)) (lf 1044931881915941000) (lf 16040714439) (lf 140203907735759)) (node (node (lf 13892722831) (lf 138549740404776) (lf 13892722831) (lf 13892722831)) (lf 16174686383) (lf 119311441748119) (lf 16443416757)) (node (lf 47832447000599) (lf 4228341787) (lf 14832804045) (lf 140204578824383)) (node (lf 122058542596238) (lf 1613893) (lf 61029808365639) (lf 3277089))) (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (lf 4094009357) (lf 132506252353743) (lf 508967238281003056)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 136904298930391) (lf 1153058410315284712)) (node (lf 14429642899) (lf 1423205656064065580) (lf 140202833862875) (lf 141304224751857)) (node (lf 11342749829) (lf 127008023109831) (lf 9076870067985174806694) (lf 3195179))) (node (node (node (lf 22541129293831) (lf 3342715) (lf 22541129293831) (lf 22541129293831)) (lf 7449485359) (lf 5839151123) (lf 1007715)) (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (lf 32988906012692) (lf 8255168603) (lf 17114816699)) (node (lf 84122707067016) (lf 1564735) (lf 1843297) (lf 3252619)) (node (lf 10847144907794660253702) (lf 6241787981) (lf 1117024664621465768) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 6375989319) (lf 62129856897071)) (node (node (lf 9731940485) (lf 131951596797976) (lf 9731940485) (lf 9731940485)) (lf 62125695688745) (lf 9003002018649834406036) (lf 1859763)) (node (node (lf 99516071190661) (lf 139654620758136) (lf 99516071190661) (lf 99516071190661)) (lf 100617327796375) (lf 139103322218715) (lf 69827243663455)) (node (lf 103364428988556) (lf 17114325175) (lf 15906709669) (lf 3211543))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (lf 163831125229612) (lf 16040714383) (lf 140203773452463)) (node (node (lf 13892968591) (lf 116560312827956) (lf 13892968591) (lf 13892968591)) (lf 132503030833321) (lf 119311441649815) (lf 16712130743)) (node (lf 10256777027746147745798) (lf 16845873339) (lf 1826911) (lf 9445881521099197104318)) (node (lf 158336117121048) (lf 117111747289221) (lf 495453140528414790) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3260781) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 123709085556881) (lf 508966138500743216)) (node (node (lf 5570224147) (lf 1753174) (lf 5570224147) (lf 5570224147)) (lf 12550840499) (lf 123709622493337) (lf 1153058410180968664)) (node (lf 14429905047) (lf 139100906021045) (lf 15101321431) (lf 17249050865)) (node (lf 12148056197) (lf 117661570228358) (lf 66527500754985) (lf 3326251))) (node (node (node (lf 22541666230281) (lf 116557896908816) (lf 22541666230281) (lf 22541666230281)) (lf 4228243471) (lf 14295916691) (lf 811059)) (node (node (lf 29138736029701) (lf 131955757547606) (lf 29138736029701) (lf 29138736029701)) (lf 846776247694688404) (lf 14832853147) (lf 68727731888189)) (node (lf 118757524668552) (lf 1432213954964701238) (lf 53332555735073) (lf 3326211)) (node (lf 127005338443943) (lf 5167947789) (lf 62129722466349) (lf 3326271)))) (node (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (lf 468400752277372936) (lf 6375989263) (lf 69826438291503)) (node (node (lf 13758472325) (lf 98967321215016) (lf 13758472325) (lf 13758472325)) (lf 62125695639569) (lf 1761367) (lf 2040053)) (node (lf 14295408773) (lf 1107986125593821334) (lf 16980353243) (lf 69827176546398)) (node (lf 120958896734348) (lf 17248542897) (lf 1099008067021586596) (lf 3326231))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (lf 12483674284) (lf 53331750412305) (lf 1144046262788145326)) (node (node (lf 2951695233922430500872) (lf 131953475846196) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16174686377) (lf 8191327264458147414166) (lf 16577781975)) (node (lf 118207768879251) (lf 12550824091) (lf 69825498701911) (lf 141304359002353)) (node (lf 29139809902597) (lf 1630279) (lf 128108608413863) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 1080978823360118928) (lf 141303419347121)) (node (node (lf 12013707411) (lf 2031736) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 1008925627905638552) (lf 8389615675)) (node (lf 13745439023113) (lf 16980091061) (lf 140202699612375) (lf 17249018081)) (node (lf 56628003282983) (lf 745551) (lf 15638257833) (lf 3277107))) (node (node (node (lf 84122371432583) (lf 131951059927056) (lf 84122371432583) (lf 84122371432583)) (lf 12819243183) (lf 1744981) (lf 2056437)) (node (node (lf 10182836929063844724740) (lf 126458870415456) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 9002857884217955877012) (lf 1810525) (lf 68727664771132)) (node (lf 155037179789339) (lf 1564859) (lf 53332622835744) (lf 3326217)) (node (lf 100617059360903) (lf 14832771277) (lf 16175177933) (lf 3227973)))) (node (node (node (node (lf 2483200005) (lf 3162451) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957412) (lf 14966989007) (lf 13503584176538181550126)) (node (node (lf 9731956871) (lf 117659019165736) (lf 9731956871) (lf 9731956871)) (lf 11879702697) (lf 51682885648406) (lf 16980549845)) (node (lf 30238247673875) (lf 4228358203) (lf 139103322218701) (lf 572024230268092478)) (node (lf 104463940632718) (lf 17181425852) (lf 1099008067021340836) (lf 3326235))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 936845489248256140) (lf 116560447045686) (lf 936845489248256140) (lf 936845489248256140)) (lf 1466419) (lf 9076798001593970114710) (lf 136905775456473)) (node (lf 100615582834823) (lf 68723570860085) (lf 12913153249393756520526) (lf 17249067257)) (node (lf 95119098552453) (lf 56630687883271) (lf 9076870068535266394278) (lf 3260711))) (node (node (node (lf 13356032135) (lf 3342703) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (lf 33538661834773) (lf 6376104027) (lf 17114833147)) (node (lf 13745371906056) (lf 12685058221) (lf 14967038159) (lf 3187075)) (node (lf 30239724199943) (lf 1794255) (lf 16712081641) (lf 3277117))) (node (node (node (lf 92918464454789) (lf 92369177608216) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 50583239802900) (lf 2056439)) (node (node (lf 99516071190675) (lf 139653010145376) (lf 99516071190675) (lf 99516071190675)) (lf 34638307680279) (lf 53332555767885) (lf 141304224653501)) (node (lf 12550627475) (lf 17114325175) (lf 1153045214564942040) (lf 3162383)) (node (lf 819750800968704134) (lf 15906480325) (lf 132507057627309) (lf 3162439))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (lf 22542605918217) (lf 5436465223) (lf 1957999)) (node (node (lf 756688309946753156) (lf 117657945423896) (lf 756688309946753156) (lf 756688309946753156)) (lf 8781505959783715618958) (lf 119311307415701) (lf 2056403)) (node (node (lf 10268876933) (lf 138554572243056) (lf 10268876933) (lf 10268876933)) (lf 30239925518358) (lf 12839492374438441861196) (lf 9335178535360133824700)) (node (lf 14832328853) (lf 17114325179) (lf 23757373539) (lf 3227925))) (node (node (node (lf 10000343173) (lf 3178845) (lf 10000343173) (lf 10000343173)) (lf 385069) (lf 13893165199) (lf 140203907735727)) (node (node (lf 113811198713999) (lf 139649252048936) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849681) (lf 122610110881991) (lf 17114800375)) (node (lf 47832446984211) (lf 8254906427) (lf 16980353237) (lf 9445881521099734106334)) (node (lf 999903581216882830) (lf 46734412128261) (lf 61029808365607) (lf 3293473))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 123709085573265) (lf 4169459615997977296944)) (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 123709622509721) (lf 1153058410315284696)) (node (lf 118209782145171) (lf 12685107381) (lf 15101321435) (lf 141304224751841)) (node (lf 99517413499013) (lf 118211393151111) (lf 1908841) (lf 3244331))) (node (node (node (lf 22541666164743) (lf 98965710602256) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 12470404365078758055954) (lf 1007699)) (node (node (lf 29138736029715) (lf 139652204838996) (lf 29138736029715) (lf 29138736029715)) (lf 29140413874196) (lf 4501428942933745877018) (lf 1144052860663316666)) (node (lf 972861642219094152) (lf 69823216705591) (lf 53332690051153) (lf 3260675)) (node (lf 10847144912193109417990) (lf 7315529805) (lf 1941613) (lf 3244351)))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (lf 216195324652584968) (lf 7449731143) (lf 69826572574799)) (node (node (lf 11611021453) (lf 136349643374616) (lf 11611021453) (lf 11611021453)) (lf 62125695688721) (lf 9002984002601856041108) (lf 1728691)) (node (node (lf 117108257235077) (lf 139654889193596) (lf 117108257235077) (lf 117108257235077)) (lf 855784546461073558) (lf 15101305051) (lf 69827243663423)) (node (lf 120956615032972) (lf 17114325167) (lf 15637979301) (lf 3227927))) (node (node (node (lf 11074117765) (lf 3293533) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 8781650092566125265038) (lf 131407143362735)) (node (node (lf 927837190414786694) (lf 117659824472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686289) (lf 135804250415255) (lf 17114783975)) (node (lf 10256777044238822162438) (lf 12819325107) (lf 53332690034775) (lf 9445881518900173848766)) (node (lf 158336117121040) (lf 13758931077) (lf 495453140528414758) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 132505178579089) (lf 141303419363565)) (node (node (lf 3025491222364862709779) (lf 1835104) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12148170899) (lf 136903762026649) (lf 2056315)) (node (lf 118209782145159) (lf 16980091067) (lf 140202833862863) (lf 17249050849)) (node (lf 810742502202318980) (lf 126457663250566) (lf 66528037642281) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 117657408552976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449600047) (lf 14698602707) (lf 679987)) (node (node (lf 46730922074117) (lf 136353804124246) (lf 46730922074117) (lf 46730922074117)) (lf 1098981675319574692) (lf 16846151899) (lf 68726792364093)) (node (lf 1269787) (lf 1432213954964701230) (lf 53332622934096) (lf 3350935)) (node (lf 100616656707719) (lf 7315628109) (lf 1639371844329504812) (lf 3350935)))) (node (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (lf 468400752277356552) (lf 7449731087) (lf 69826438094895)) (node (node (lf 918828891648401540) (lf 100066832859176) (lf 918828891648401540) (lf 918828891648401540)) (lf 11215841098488869093392) (lf 52232641470487) (lf 16712114389)) (node (lf 14295670933) (lf 1107989974220062870) (lf 123709890928845) (lf 69827176546366)) (node (lf 10403111055) (lf 17248526513) (lf 1062977070576468132) (lf 3244315))) (node (node (node (lf 13221798021) (lf 3293535) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 62127843434513) (lf 1144045712428351662)) (node (node (lf 2951695242168969052172) (lf 138550545711156) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 132503030800529) (lf 9076798002144061571222) (lf 16577781943)) (node (lf 10268893319) (lf 16845856923) (lf 69825498701903) (lf 141304359002337)) (node (lf 1315075283132653572) (lf 56630687948871) (lf 127008828350631) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3260783) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 1080987069898670224) (lf 141303419314353)) (node (node (lf 14161191059) (lf 2064508) (lf 14161191059) (lf 14161191059)) (lf 837769598330101906) (lf 1117012018962530456) (lf 8523833435)) (node (lf 18143619768329) (lf 1548461) (lf 14967070935) (lf 17248952545)) (node (lf 30239321546759) (lf 181425459019852) (lf 136905372803303) (lf 3178813))) (node (node (node (lf 92918464454791) (lf 136349106503696) (lf 92918464454791) (lf 92918464454791)) (lf 11879702671) (lf 51132995624981) (lf 2007267)) (node (node (lf 10182981044251920580612) (lf 131956428636256) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1098981675319459988) (lf 53332555817045) (lf 563017030879117372)) (node (lf 1269907) (lf 17114325179) (lf 53332488618016) (lf 3178765)) (node (lf 127005875364007) (lf 15906513101) (lf 16175177901) (lf 3260741)))) (node (node (node (node (lf 4630683653) (lf 3227987) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 16040730831) (lf 140203907735783)) (node (node (lf 96216999387271) (lf 123156577386536) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 47834259308566) (lf 16980549813)) (node (lf 47830433718291) (lf 4094124083) (lf 15101305037) (lf 141304358985919)) (node (lf 122056126677134) (lf 140750240579760) (lf 1892455) (lf 3178785))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 12396716473473078771788) (lf 62129856716849)) (node (node (lf 936845489248256136) (lf 117659958689846) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691421747) (lf 123709622509781) (lf 141303956283609)) (node (lf 118207768879239) (lf 68723570810925) (lf 12913288357932669026382) (lf 141304358904033)) (node (lf 11611218085) (lf 1468229559387799623) (lf 8781695141208057757862) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 12013756563) (lf 126458065109076) (lf 12013756563) (lf 12013756563)) (lf 29140480991253) (lf 6241869907) (lf 16980599003)) (node (lf 17593863946248) (lf 139100905971885) (lf 17114587351) (lf 3195139)) (node (lf 56628540203047) (lf 14631420108) (lf 16175145129) (lf 3309885))) (node (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 16040452263) (lf 46734747664404) (lf 2023651)) (node (node (lf 117108257235091) (lf 131956831289446) (lf 117108257235091) (lf 117108257235091)) (lf 30239992635415) (lf 68725987057749) (lf 9445872513900345131228)) (node (lf 14698111123) (lf 1564847) (lf 1153045214564942032) (lf 3211535)) (node (lf 1035923583082487942) (lf 13758931085) (lf 16980484301) (lf 3211591))))) (node (node (node (node (node (lf 141838207991812) (lf 3162443) (lf 141838207991812) (lf 141838207991812)) (lf 57727112241189) (lf 6376005711) (lf 69826572574823)) (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 9003002018649834406084) (lf 2056371)) (node (node (lf 12147957909) (lf 139654083887216) (lf 12147957909) (lf 12147957909)) (lf 34088551759894) (lf 12839492372788973043788) (lf 9445872510601273245884)) (node (lf 12684845197) (lf 12819292335) (lf 1892579) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3195229) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 16040845519) (lf 132507191861423)) (node (node (lf 11745222791) (lf 100067638165556) (lf 11745222791) (lf 11745222791)) (lf 11879686313) (lf 122610110881943) (lf 16712130791)) (node (lf 47832446984199) (lf 4501284810151336230938) (lf 16980353229) (lf 9445881521099734106302)) (node (lf 53328528744465) (lf 178125984538628) (lf 56631493189671) (lf 3326241))) (node (node (node (lf 2582715319200744800263) (lf 3195245) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 11879686309) (lf 132505178595473) (lf 508967238280806448)) (node (node (lf 1812127763) (lf 139650191573046) (lf 1812127763) (lf 1812127763)) (lf 11289668611578937106450) (lf 136903762043033) (lf 1121531563521933528)) (node (lf 12282159239) (lf 1548475) (lf 123710025162959) (lf 17249050873)) (node (lf 12148121765) (lf 127007486173319) (lf 66528037642343) (lf 3260715))) (node (node (node (lf 13745036271621) (lf 100065222246416) (lf 13745036271621) (lf 13745036271621)) (lf 3154436111) (lf 14430150867) (lf 1007667)) (node (node (lf 46730922074131) (lf 123159664394326) (lf 46730922074131) (lf 46730922074131)) (lf 32988905898004) (lf 14967087323) (lf 2072701)) (node (lf 118757524684948) (lf 69823216672815) (lf 53332690051105) (lf 3293443)) (node (lf 100617059377319) (lf 6241755205) (lf 68727060930637) (lf 3277119)))) (node (node (node (node (lf 9798992004) (lf 3293515) (lf 9798992004) (lf 9798992004)) (lf 468400752277372964) (lf 5302181903) (lf 69826572574767)) (node (node (lf 13758505101) (lf 138548666662936) (lf 13758505101) (lf 13758505101)) (lf 26941055115281) (lf 9003002017000365523092) (lf 9224480056518695862450)) (node (lf 117110136316053) (lf 1107989974220161190) (lf 139103053766869) (lf 69827243532351)) (node (lf 120958896783508) (lf 12819341489) (lf 15906414757) (lf 3277079))) (node (node (node (lf 13221601413) (lf 3342685) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 1712209) (lf 140203773255855)) (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 16174686381) (lf 122609976533143) (lf 17114783959)) (node (lf 10268893331) (lf 12819325083) (lf 69825498701915) (lf 9408965512754617893054)) (node (lf 1351717) (lf 14295801989) (lf 468430992672604198) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 132506252353681) (lf 132507192107185)) (node (node (lf 10134659219) (lf 1884262) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 136904298930329) (lf 8523849851)) (node (lf 1253401) (lf 12685058221) (lf 15101321423) (lf 141303956250849)) (node (lf 1368103) (lf 647245) (lf 16175145191) (lf 3211569))) (node (node (node (lf 9740061023700435124228) (lf 123154966773776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4058562945784431820814) (lf 14430134419) (lf 67076786634802)) (node (node (lf 46732801155093) (lf 138552827412566) (lf 46732801155093) (lf 46732801155093)) (lf 1098981675319574676) (lf 14967070875) (lf 68727664902236)) (node (lf 155035032051730) (lf 1432213954964668462) (lf 436900847076114464) (lf 3178761)) (node (lf 127005875314855) (lf 6241755149) (lf 1639378441399271468) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3293521) (lf 4630585349) (lf 4630585349)) (lf 97318121824393) (lf 4058707078566841466894) (lf 13503521126143398363182)) (node (node (lf 1216014783430656015) (lf 1376296) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 11216124826914795126824) (lf 52232641372183) (lf 16712114357)) (node (lf 117110136283269) (lf 9076653868811560468630) (lf 139103322218709) (lf 69827176415294)) (node (lf 14966546575) (lf 12752224432) (lf 1099005867595432100) (lf 3277083))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 62128917192781) (lf 1974385)) (node (node (lf 97316511015053) (lf 139650057355316) (lf 97316511015053) (lf 97316511015053)) (lf 16174686353) (lf 9076770979996205891734) (lf 16577650871)) (node (lf 12282175639) (lf 9224227824150620029082) (lf 69825364451415) (lf 17249067261)) (node (lf 1315079681447600132) (lf 47834057990151) (lf 131407143297191) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 1080987069898653840) (lf 9445818464107210014928)) (node (node (lf 10403111059) (lf 2080894) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 1117015867454570648) (lf 8523833403)) (node (lf 18143619751945) (lf 16980091053) (lf 17114587355) (lf 9482770506747171700960)) (node (lf 56628540153895) (lf 1695949) (lf 132506789404841) (lf 3195197))) (node (node (node (lf 92919001325703) (lf 138548129792016) (lf 92919001325703) (lf 92919001325703)) (lf 16040468655) (lf 51132995510293) (lf 2007251)) (node (node (lf 10182981059645083369476) (lf 136354475212896) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1499191) (lf 68725987057755) (lf 68726725247036)) (node (lf 1532059) (lf 12819292335) (lf 141302345490649) (lf 3244301)) (node (lf 127005338427527) (lf 14027432077) (lf 139104396091597) (lf 3293509)))) (node (node (node (node (lf 4630814725) (lf 3277139) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 14027448463) (lf 132507192058063)) (node (node (lf 113809185431687) (lf 126455112319016) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849705) (lf 51682885550102) (lf 2007253)) (node (lf 30238247673863) (lf 8254890043) (lf 16980386013) (lf 141304358887647)) (node (lf 122058542629014) (lf 17181425840) (lf 61029942616135) (lf 3211553))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (lf 3020201997) (lf 12396644407632502292496) (lf 62129722499121)) (node (node (lf 936845489248239752) (lf 123157516910646) (lf 936845489248239752) (lf 936845489248239752)) (lf 3959857203) (lf 136903762043093) (lf 141303956185305)) (node (lf 118209782161559) (lf 1423171021246464044) (lf 12913288357382577635406) (lf 17249067249)) (node (lf 99517145063557) (lf 1468220762757849094) (lf 9076843046387410583718) (lf 3326247))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 14161240211) (lf 131955623329876) (lf 14161240211) (lf 14161240211)) (lf 33538661720085) (lf 8255152219) (lf 16980598971)) (node (lf 17593863929864) (lf 16980091061) (lf 17114587343) (lf 3219847)) (node (lf 56628540137479) (lf 1679437) (lf 16712016041) (lf 3326269))) (node (node (node (lf 92919001391241) (lf 100065759117336) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 50583239688212) (lf 2023635)) (node (node (lf 12147925139) (lf 138553901154406) (lf 12147925139) (lf 12147925139)) (lf 34638307581975) (lf 68725987057741) (lf 9445872513900345131196)) (node (lf 14698373275) (lf 17114325167) (lf 1153045214564909264) (lf 3244303)) (node (lf 1035927981531652230) (lf 15906611405) (lf 16980484269) (lf 3227975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x243e1da85310931 0x244646085c71185 0xc52489c5250e09 0x562186c30d0d02) (w 0x19e417a431581de 0xb2418842eb85d6 0x4440df82ea922b 0x24663678716922f)) (q (w 0x62a48dc45b0935 0x11e248ec24f04a2 0x8ca48fc6ef0cca 0x1c5a1bac37506fe) (w 0xff404a49218cca 0x1c1c33987029247 0x1c1e07782e28e07 0xd441774925857a))) (q (q (w 0x165433a859a924f 0xd9c0e883008b2b 0x1ea43e281b50456 0x1d643b0875b0ec6) (w 0xa0c056459b800e 0x1a0434585ba9253 0x24b609181589257 0x1a6c36e85f10df9)) (q (w 0x24c63338302925f 0x24ce2a7854507b9 0x3a49ac66d0935 0x122c01989378202) (w 0x19dc2444939890e 0x1a1424544898922 0x19de15e83028923 0x24ee34d86db0df9)))) (q (q (q (w 0x12d249ec45b08f5 0x42c007493f8d5e 0x4d4007494181f6 0x19fc25c4943825e) (w 0x19c417744b38966 0x1eee42b87ba8973 0x251645985f11169 0x251e46f85f111c5)) (q (w 0x25263a3875311f1 0x8ca4a5c67b0df9 0x23224a6c37306fa 0x133c466494f899a) (w 0x22044a9c8d312a3 0x1b6c39b870092ab 0x1cec3a3890c92af 0x1b2c33886c892b3))) (q (q (w 0x1b2e43088088d93 0x255a425c8571095 0x12624adc3530d3a 0x1a54360495d88b6) (w 0x1b6c1ae870092bf 0x171c32449618e6a 0x233426288ca92c7 0x242439b890a92cb)) (q (w 0xe2c186490b92b2 0x1ac41c5831092cf 0x25ae35b831092d3 0x12d24b6c6910d89) (w 0x1994389496f8a96 0x1bfa4b9c49912e3 0x1b7c19b49758db6 0x25e63c5812892ef))))) (q (q (q (q (w 0x8ca4bdc78b0255 0x99c180497d854e 0xaf4172426784d6 0x1a9435488f092ff) (w 0x260e2f887029303 0x23823b4c7690f21 0x203a3c8c6910d36 0x8ac1ea87c9106e)) (q (w 0x261e35486c4930b 0xbba4c4c6ab0d89 0x2636081898b859a 0x25ca081c103001d) (w 0xe624b9c40f082a 0x189432c498f8566 0x264e1a987009323 0xe041cf49958d3a))) (q (q (w 0x13cc19c8700932f 0x8ac3b687ca9333 0x266e35883108f97 0xde44cec1ed0619) (w 0x26861c081a2933f 0xd4c0dc83750731 0x269636f82329347 0xc4a3c6c85d0f19)) (q (w 0x1a6c24549a78cf2 0x148c1ee49a98a4a 0x1e4a4d6c5111357 0x91c11947938eda) (w 0x149c2fb8702935f 0x26ce22d847c9363 0x26d646984c71195 0xc324dbc35f05dd)))) (q (q (q (w 0xe0c11949b983ce 0x26f634684b69377 0x26fe159874b0741 0xc4a4e0c6d50e2d) (w 0x19624e1c67f0d1a 0x1ac418949c58be2 0x2726336847c938f 0x1b123e4c7c90455)) (q (w 0x181c38c49cb8d4a 0x273e28f8994939b 0x19824e8c2b3073d 0x26824e9c5f90556) (w 0xa6c11049a18aa2 0x275e083816a93ab 0x26de164869d136d 0x24e24ecc3590741))) (q (q (w 0x45c0814939935a 0x45e2f285928207 0x1bca4edc4f30de5 0x1a4c36349dd8d9e) (w 0x9e4138839693bf 0x278e082816a93c3 0x15824f2c3fb0c05 0x68c0cd842109de)) (q (w 0x27a633682e293cf 0x185c1ea86cb10a1 0x27ae299849890a3 0xf2c49cc4671271) (w 0xd8c18049ed80b6 0x27c615e830093df 0x68a4f9c6db0e49 0x21743b049f58232)))))) (q (q (q (q (q (w 0x27e600387c513ef 0x16442cb82530c05 0x934129822293f7 0x1b9434749fd8c06) (w 0xd2c1ae823293ff 0x1c4fb880a9403 0x7c10849f787aa 0x1d743af89789407)) (q (w 0xcc4372475f800e 0x25e6168868f0622 0xc12502c6870e5d 0xebc4fd4a07839e) (w 0x282e15e82e09413 0x27aa506c2c905e1 0xe8c23c4a0f88b6 0x284e0bc84f09423))) (q (q (w 0x28560bc851309e1 0xbb250bc5fd0b25 0xd841194a19838e 0x1db43b5434d869a) (w 0x93432989e48ed7 0x7042c982230b2e 0x45e08b86ee8edb 0x286e34786cd0ddd)) (q (w 0x1b3c50ec5e50ddd 0x2886167868e943f 0x288e0d184ab0d8d 0xe9a512c3790621) (w 0x201c513c75b0fde 0x3fc4c54a2987aa 0xd8c36687169317 0x28b616782329457)))) (q (q (q (w 0x1bba517c111136d 0x1b743474a318d9e 0x28d633383009467 0xb9251bc4fd13b9) (w 0x1a9c3614a39835e 0x28f61b8839a9477 0x196420c85fb07b9 0x124c26945fb8cbe)) (q (w 0x197c1268656947f 0x290634986c28caf 0x8ca521c4210795 0x48c24f4a458dc6) (w 0x292615e8304948f 0x2532523c533148d 0xe841cf8a4b86aa 0x293e21d8572949b))) (q (q (w 0x1a528c6970d85 0x16423b0c7630ec2 0x9c41cc47638d26 0x19b423d4a5384f2) (w 0xe8c23f4a5585ca 0x67a52bc6930b2e 0x1a9c5204a5982ee 0x1bca52ec5b314b7)) (q (w 0x1ac0ae4a5f8672 0x11cc2b184d294c3 0x29962f2865a94c7 0x1bba533c11902b1) (w 0x21142f64a6987d2 0x29ae1ea88070eb6 0x29b60fa8a2d0621 0x25e2537ca1d0ec5))))) (q (q (q (q (w 0xd400783b107b2 0xbb24bcc7630b26 0xcc43474a718592 0x8cc53682cf14e7) (w 0xb340074a7583ea 0x29e6177891714ef 0x25e253dc1eb0465 0x1b1c25584a10d26)) (q (w 0x5dc0c849798d26 0x29fe077897e94fb 0x29be27e86cf14dd 0x13f445480ef08fd) (w 0xe5a537ca6f0746 0x27e41154a818562 0x16d42d98a6e93f3 0x2a0e0d78a5494df))) (q (q (w 0x29c2537ca6f1101 0x29d41c88a85838e 0xfec1d84a87922a 0x164c2cb80291513) (w 0x2a2e34b81c10eda 0x1b94118897903f5 0x11bc16683d90d1e 0x164c01a800f0762)) (q (w 0x25e6349805b0ec6 0x2a3636784fd1439 0x2a342c981c112f1 0x16cc353870914de) (w 0x1a4c37384730b6a 0x70439d897894df 0x286a4bcc6930b26 0x72c007846f059a)))) (q (q (q (w 0x286e2f2869300b6 0x7ec11687510c05 0xfec1d88033141a 0x25e45458a1b0b2e) (w 0x25e634986e700b6 0xb8a50dc0ef14a9 0x2a0c52b4a8d857a 0x25e439d88b701de)) (q (w 0x16d42d986a714de 0x297427e84731102 0x1f163e2822a92f3 0x1bba52bc66b0601) (w 0x22e2537c47b0cca 0xf52541c89703de 0xd14119480b9016 0x29e653c8a8f86b6))) (q (q (w 0x11e4548c6650de5 0x265434382f29527 0x1b842ab8a12952b 0x2a5e30085929427) (w 0xb9254cc02913f9 0x93c1774a9b9392 0x2a7e07782e4953b 0x1a44550c7470d85)) (q (w 0x37606e82d49547 0x21a2552c08d04b5 0x1a9c5514aa78876 0x22c0c94aa98b66) (w 0x2ab615d82f29557 0x2a82557c5ff0e09 0x2ac62d98aa18d4e 0x1c5a559c5ff0b25))))))) (q (q (q (q (q (q (w 0x1d640034ab58cce 0x5d40cf475b8eb6 0x2ae61bc8396956f 0x25e64bc8aa911a9) (w 0x1b1a55dc1230939 0x289c3ac4abd89a6 0xce41cb4759800e 0x158c3538abc944f)) (q (w 0x1a4c4bc84730b66 0x2af608c849e92f3 0x2afe27e80ef1279 0x15c2560c45b1575) (w 0x155c3974ac389fa 0x29e653c81fa958b 0xda2563c11f02b9 0x20244308ac98fc6))) (q (q (w 0x1b6c3934acb87aa 0x2b3e075815e959b 0x2b4607184f30915 0x29e24f6c4bf13d9) (w 0x40c34b81ef03d6 0x72c0074ad380b6 0x1a5c56ac68f08d6 0x1274336830495af)) (q (w 0xebc2cb4ad98246 0xbc4166800f15b7 0x2b5a56ec6970206 0x16cc2da8add05d2) (w 0x1b92174c6a700b6 0x1a9c36182e90e76 0x8c455486970b66 0xba602d83cb07b6)))) (q (q (q (w 0xba41e184bf1271 0x9c41cb869700b6 0xcac56a42e984f2 0x2834177824f0466) (w 0x2b4c17481fb0592 0x16d402d86a70206 0x129451141038d2e 0x16cc35386c711b2)) (q (w 0x40c13c827b0d2e 0x7d445d8ad912f2 0x25e444081cf0766 0x2a1c0fd42e98206) (w 0x236425584a11516 0x1a9c36385b500b6 0x2aa452e86970b66 0x28fc17489790206))) (q (q (w 0x1a9c34b81030d8e 0x1cba081c5b30ac6 0x19e418842e98716 0x25e64bc88c89273) (w 0x1a9c506c4bf0d8d 0x288e4bc86950b66 0x28fe4778a471189 0x279a543c05b0795)) (q (w 0xc0418283630232 0x2b4e0ba818e9517 0xaf454384251515 0x73c51187090ac6) (w 0x1b9406e868e9517 0x109421081a502ee 0x4641b18a8707b6 0x27ac24f891908b2))))) (q (q (q (q (w 0x28fc54588bd0a66 0x1a9c1d987091446 0x40c55488810b6a 0x3a0d2c9790d2a) (w 0x23405d4a239412 0xb8c33386f2947f 0x27b64f68a869517 0x2a1e0d2873b118d)) (q (w 0x23c24f6c69513d9 0x4641824ad595b2 0x27b41e18ad495af 0x25e444081cf0766) (w 0x6960d28a870e76 0x288a4f6c37913cd 0xde40d089ed01ae 0xf5c2da85b30ac6))) (q (q (w 0x16c1e58421084a 0x1cec3a886c7097e 0x1a5455485b30d4e 0x122206bc1a512f2) (w 0x1c7437241a5875e 0x1a1453a8311045e 0x14cc452471d8d0e 0xb4434749ed9136)) (q (w 0x14cc2b84a2388d6 0x4040ba80e094eb 0x40c06b88a8950f 0x1a542d986a70d86) (w 0x23c22840d792f2 0x22da081c0b9017a 0x37c238497993d6 0x1a9c26389de81bf)))) (q (q (q (w 0x1a3a554c0d70b66 0x1a543634ad588e2 0x131c3634add899a 0x2b86292848a95bf) (w 0x63a4fac52b13e9 0x283c4774ae382f2 0x2b7436388e3098e 0x16cc06b89590766)) (q (w 0x1a9c3618ab10d4e 0x11ea558c6930b66 0xc2456a4ae581c6 0x1c740ce89e702ea) (w 0x37c347471d884a 0x67419780dd0dca 0xf2c1ed842513ce 0x108438e40df898e))) (q (q (w 0x1b1c26383cb07b6 0x16cc02d86a715ba 0x1b9c06b85630b6a 0x1b1a38ec6931562) (w 0x158c02d8add01be 0x2b7c1e540df85ae 0x1c7406f842100b6 0x35c2da85b30d4e)) (q (w 0x37e55886930dce 0x27fa38ec4670969 0x1a9c56e4ad585aa 0x1a3a56fc0d70b66) (w 0x29ca19ac3350666 0x2b5419a81a1065a 0x109409b812f08e2 0x1b1c26383cb07b6)))))) (q (q (q (q (q (w 0x16cc02d86a715be 0x2ac437380d70b6a 0xcb606f869305ae 0xcb402d84af1485) (w 0xcf437840df81be 0x1b2c418432d8bd2 0x1b2e29f85b587aa 0x37a521c27b0159)) (q (w 0x10ec2ba40df8e76 0x2816502896894e7 0x22ac22d873b12f1 0x2aa406f83b3115a) (w 0x1a9c2d980d715ba 0xd444f08a7881bf 0x22ae34b805b1282 0x7d44bcca8f05dd))) (q (q (w 0x1a5c4a088ab0592 0x35e02d80d701be 0x1c4a06fc1cb05e1 0x35c52d48ab8c1e) (w 0x6bc17340d78b66 0x296e1fd85929283 0x297406b875311f5 0x123252eca5d0e76)) (q (w 0x4dc1884a7988ce 0x197c1fa86589553 0x283634a8a0c9563 0x16aa56ac3c309a5) (w 0x2b9e24e8adf8cd2 0xe7c1cd82a1151d 0x1bfc2c582ec95d3 0x2bb62ff837495d7)))) (q (q (q (w 0xe6c1d082ad06e9 0x261e261898695df 0x1bfc343824705d9 0x71c4a64af1849a) (w 0x2bd605581a095e7 0x1c4a57bc0a10179 0x13243624af98c0e 0x1d3c3614afb8d2a)) (q (w 0x2bf635385d50e9f 0x1a9c2e885870b7d 0x2c06315823295ff 0xe6c13b82490571) (w 0xd1c1194b03873e 0x2c161cf839b0492 0xbaa583c145001d 0x21a2584c3a1048e))) (q (q (w 0x17443614b0b80d6 0xd1c1aa8232961b 0x2c462a88728961f 0x2c323f8c8610fe1) (w 0x16c1894b0d8d4e 0x108c3194b1380b2 0x18443098984962b 0x2c6633485ae962f)) (q (w 0x16ea58dc6930d89 0x75c2d84b1d8b0e 0xe7a590c607163f 0xddc5874b238546) (w 0x28f2592c39f0742 0xabc1518233161e 0x1b3c3894a3d964a 0xe84157894c964f))))) (q (q (q (q (w 0x151c2bf4b298736 0x14342bd4b2b8886 0x4ec0fe4b2d8a82 0x2cbe187831104e2) (w 0xc4a598c58d0919 0x940b34b338232 0x17444ef4b3582d2 0x9c41cf4b378d4e)) (q (w 0xd3c547894d1673 0xe84156894c9677 0x2841424b3d8736 0x2a3c59d894d0542) (w 0xbba59dcb3d069e 0x1d4c5864b3f8d0e 0xddc15782329683 0x2d0e1cd83a106e2))) (q (q (w 0x12725a0c6931681 0x147c3804b199632 0x2d1e1b88232968b 0xc3a5a4c177066d) (w 0x1c725a5c6b106f6 0x9c175471d897a 0x5dc0c74b4d804a 0x2d462e588ce969f)) (q (w 0x23725a9c5f10dfd 0x273a5aac8df0c0e 0x9cc4d749cf8e9a 0x2d5e02785be935f) (w 0xbbc17a82cb135d 0x181c59342f58742 0x19d434582ec96b3 0x19d434582f096b7)))) (q (q (q (w 0x2d7e13b872696bb 0x1a5b0c375073e 0xd8c1cd476b8ed6 0xa8c5474b638672) (w 0xddc59c830e96cb 0xe7c1bb8a8e9673 0xa4c43c4b678742 0x1a8406f4b69920e)) (q (w 0x2dae2ed86c881bf 0x26ea5b6c0a10345 0x9f418749bb8712 0x2dc635a891496df) (w 0xc3254eca9d05e1 0x190a5b9c1cf06c6 0x18143974b758c0e 0xc3413d81a296ef))) (q (q (w 0x9c41864b79870e 0x1794366870496f7 0xdec358891496fb 0x2e06522872696ff) (w 0x2e0e43b82931209 0x2e1602680530171 0x2e1e468829310d1 0x1b0a5c4c94d073d)) (q (w 0x145c2454b8b8bb6 0x2e3e13b8a44971b 0x2e461a682771599 0xe7a5c9c5870b71) (w 0x12325bdc37716f6 0x19c4086816b0052 0xde41864b958cfe 0x2e663558b1a972f)))))))) (q (q (q (q (q (q (q (w 0x1c525cdc13702cd 0x1a4c4c34b9d8d9e 0x1ca43128a44930f 0x179c5144b9f8e5a) (w 0x2e8e2e688d09743 0x2e96164813712d1 0x2d965b38b651685 0x2d9e1a782af0741)) (q (w 0x1bf45d3c6830b31 0xd4c17a839a9753 0x1cac33d872c85eb 0x1cb621589288e57) (w 0x290a491c02f1245 0x1aac48a492980a6 0x37619980dc9487 0x249a199c6a91419))) (q (q (w 0x1a0425c4a0d820e 0x258634e89608973 0x285a4cfc147133d 0x1a645594a178d32) (w 0x2aa63558aa89567 0x24e256dc69f15b5 0x1a645d449398d56 0x2bc61ae8af09753)) (q (w 0x25ca536c6b514d9 0x1a7c50449738a72 0xe561ca8b909413 0x2c823b6c6970ed9) (w 0x1d9c0034b218b92 0x1d763ae80068ecf 0x8aa003c765000d 0x1f0c11547658f82)))) (q (q (q (w 0x8ae3e3822a8f83 0xf52163c7d3058d 0x20241ea47c3900e 0x1f4e40683d48f8f) (w 0xf52403c80f07a9 0x208423243d59022 0x203640e84649013 0x1192407c81f08c9)) (q (w 0x206c23248119046 0x206e41f858488cb 0x161240ec8430b09 0x21042c2481f907a) (w 0x161641d85849043 0x1f8236cc8630db1 0x217c3bd47e190be 0x1ed642f87b48ef7))) (q (q (w 0x1d923fdc85f0ff5 0x217c3e1476590be 0x119642f84648f87 0x1eaa2c2c85f0b09) (w 0x21843eb47ab90c2 0x208e43088268faf 0x1d72413c861108d 0x21843e0475d90c2)) (q (w 0x1f1e43087c68f83 0x1e1240fc861103d 0x21743d6478590ba 0x1ee642e87b88f5b) (w 0x1ffa3f9c85d0fe5 0x217440647ff90ba 0x206e42e881a901b 0x21523d7c8570f5d))))) (q (q (q (q (w 0x215c3fa483b90ae 0x200642b88008feb 0x8aa003c857000d 0x215c3e9422b90ae) (w 0x1e0641b87808fa7 0x1e923ccc8370f31 0x20dc3fb47a5906e 0x200e41b88028fef)) (q (w 0x20b240bc837102d 0x20dc41a482d906e 0x1d9e41b8766906b 0x2022403c837100d) (w 0x1fb43f54809906e 0x1ece3f687b28fd7 0x1efa3cdc7ed0f35 0x1fb43b947bf8fda))) (q (q (w 0x1e263f687888ee7 0x1de23efc7ed0fbd 0x1fb43d347798fda 0x1fb634e8af08f4f) (w 0xe5241bca6d0619 0x177c3b6438f871e 0xb0415f89f8872b 0x1db617382e30366)) (q (w 0x20f609d8131001d 0x7bc41fc6b50b7d 0x210e4dd899a9083 0x3a423c1bf05e1) (w 0x1ac10a485588d6 0x1cac1248b8e90af 0xe041cf839b0e52 0x215a42ec6af0aba)))) (q (q (q (w 0xdfc1cf48578526 0x2d1a1c7c34d071e 0xe841cd82a1055a 0x21861bb839e90bf) (w 0x218e42f834d0542 0xbb21c7c38f0735 0x11744fb4a6d8062 0x27241714af188be)) (q (w 0x1c0412689a49393 0x7644fc49a58e06 0x1b6c3944b4783a6 0xab41508232971f) (w 0x2eae08d87609723 0x27025d6c363072d 0x10dc1ea49c18a5e 0x3fc0074baf8862))) (q (q (w 0x31e06381709763 0x2d225d9c685096d 0x11b450a4bb58596 0x38250ac6dd0aaa) (w 0x5d4166846f0286 0x2e4443a4bb781fe 0x2eee003878e9773 0x5441814bbd825a)) (q (w 0x201c42685ee977f 0x2f0e1f4847e9783 0x46c5e2c2c50605 0x2f260a58a24978f) (w 0x11e25e5c6b70592 0x14bc2b84bcd89ea 0x7941074bcf89ea 0x1abc2ae8b8e97a3)))))) (q (q (q (q (q (w 0x2f563578b8e97a7 0xdae1b5822906dd 0x231a1b7c01f08fd 0xf725ebc3790702) (w 0x26c0d14bd98aa6 0x2f76388856c97b7 0x1cdc2ae838117a9 0x2f7e003878697ab)) (q (w 0x122a5f0c1d70b5d 0x1a742928be3822a 0x2f9e1ff870097cb 0x2fa62ad855507b9) (w 0x2df63208b7d0e25 0x2e3a5f5c1d50609 0x13cc23d4bed8e6e 0x2fc61c0839c97df))) (q (q (w 0x2fce3f586d706d1 0x2e25edc14917b5 0x15d25fac09b011a 0x47c5d54bf7886e) (w 0x2fe630386409757 0x2fee3b287d5067d 0xdec3ab4bfd863e 0x1f9a5ffc3a1072e)) (q (w 0xc6c600c36d0456 0x1bdc5fe86ee9807 0x30161b1839c97fb 0x12ca603c2c30cdd) (w 0x1b4c3794c098ab6 0x3036357872e9817 0x303e0a18149001d 0x1c52583c14d160d)))) (q (q (q (w 0x1c62608c26104c6 0x25d2609c26104c6 0x28d46084c158e6e 0x2fc251ac26104be) (w 0x1d943e64c178e7e 0x204a60dc2991833 0xb241774c1d8f86 0x30861c58b8e983f)) (q (w 0x16ba556c1af1559 0x97c1834c238cd6 0x9841804c2584c2 0x30a611c86f6984f) (w 0x16ba07bcbdf01ed 0x3b40af4bdf8086 0x10442d54c2b80d2 0x1045ef4c2d8816))) (q (q (w 0x30be2ae890c97bf 0x197a618c32506d9 0xd4c5384c338c3a 0x1d2c4614c358d3a) (w 0x39c2834c37918a 0x202c3e987611056 0x30ee1b487149873 0x1c5a61ec6870e01)) (q (w 0x1d2c4834c3f8dae 0x1cfc4864c418e6e 0x2a52620cc41120a 0x119c2474a958d3a) (w 0x15cc20487129887 0xd40074c458a6a 0x2b1e0328ac6988f 0x30a2624c01b0421))))) (q (q (q (q (w 0x8141824c298476 0x313608a848e9897 0xd8c38b4c4f88ce 0x314e29584b298a3) (w 0x314a62ac68d0969 0x1c5a629c1190766 0x1b5c38a4c578a6a 0xd742fc897498b3)) (q (w 0x111c05d435d8d3a 0xf0c2164c5b8146 0x156c05184470c3e 0xf841f2891e98bb) (w 0x3186157839c98bf 0x318e39f8381173e 0x96a632c85b0c2d 0x1bca633c08d0bf2))) (q (q (w 0x7d42dd4c698da2 0xce44ee4c6b8c42 0x1adc58384b498db 0x31c623384ba98df) (w 0xf72639c45d08f1 0x2e7a63ac5270a26 0x2e0263bc73f06ea 0x1cfc15782a306ea)) (q (w 0xd4408a8c1e9703 0xadc1ce4c798d46 0x31f604580ba98f7 0x201a63fc6df0dfd) (w 0x202a640c5350a5e 0x2f32641c5350a5e 0x15744724bcd88ba 0x119c25f848a990b)))) (q (q (q (w 0x32262ae88d6990f 0x25d2645c14b12d1 0x108c3974c8d8e62 0x2ba41408a8e991f) (w 0x15d259dcb3d1676 0xa8c11944398872 0xd741ba4c91855e 0x4641d984ba86bb)) (q (w 0x325627e88c49927 0x21a264bc35105d5 0x5e40c54c999676 0x16e413e81fa9937) (w 0x29b41774c9d8b7e 0x327e140863094db 0x3a5f3cbe71919 0xb246454c8d88de))) (q (q (w 0x328e04781929943 0xa9615280a10175 0x18ca4bcc11512f1 0x30b42b94ca5883a) (w 0x329e02283be985b 0x32a61d387f71099 0x91400e8cab8bda 0x77c1824cad88f6)) (q (w 0x1f143b38bab195f 0x10142d54cb18f92 0x16b2616cc2d0812 0x1b34331872f0c0a) (w 0x29742dd4cb38de6 0x297635287090b72 0x11c265ac4230799 0x131c362447181b6))))))) (q (q (q (q (q (q (w 0x1d144b64cb78d52 0x32e634a848c92db 0x1d041ba834f1611 0xbd634e82f49613) (w 0x145c2444cbb8e9a 0x32fe12682b8997b 0xde45bd834d0735 0xe3a661c1371983)) (q (w 0x1c0a1c7c37b0d62 0x218265fc3a1197e 0x2d0c1a4834d1922 0xdec5bd8b04998b) (w 0x18745c04b058e82 0x13c1e64cc78d5a 0x131409c896e9993 0x261e3a9898692df))) (q (q (w 0x272a5abc04d16ad 0x1cdc1c749cb8e76 0x9f42db81fc871f 0x1cdc5664ccb80b6) (w 0x33163a58cc4999b 0x1b12667c0a10335 0x64a668c6910e8e 0x1a4c4e54cd3820a)) (q (w 0x335e21d864a99ab 0x2d861aa8b61161d 0xf3266cc6a11419 0x12dc66dc4b50842) (w 0x5a266ec6a908de 0x17c460a4cdf826a 0xae2670c69d06a6 0xdd41cd4ce384ee)))) (q (q (q (w 0x5aa673cb6719cb 0x165a674c1670096 0x1cb43974ceb96ba 0x183c36b898499db) (w 0x126438c8717081a 0x33c6156839699df 0xe5a676c68719d9 0x71c1754cf386aa)) (q (w 0x17d40e3859299eb 0x163e2c7848e99ef 0xbbc343868d0e0a 0x16e406b85ba99f3) (w 0x33f62c3859299f7 0x33fe082807902c5 0x34062e885870ec5 0x12da5b7c28116dd))) (q (q (w 0x7e457f4d0388ce 0x2e2e3a18b8a9a0b 0x2932683c05703f9 0x255a684c3471722) (w 0x190a685c3590a4a 0x161c67d4d0d850e 0x11ea687c6a70ba2 0x18343894d1181de)) (q (w 0x105e4b984169a27 0x1a4c2f8894b1715 0x2e2e23384869297 0x2c3a684cd091679) (w 0xe041cd872b04ee 0x2dbc5224d15949a 0x345e4dd872b0e52 0x286268cc11101bd))))) (q (q (q (q (w 0x2e441cb4a19869e 0x347639d87289a37 0x68a68fc5170e05 0xd6c5424d2180a6) (w 0x2ec60888bb09a47 0x349627b852d0ae1 0x349e26d84e108f5 0x26ba694c74b1305)) (q (w 0xcbe1d0839b065e 0x34ae34985870d1d 0x122a696c7530af5 0x1a54697c4870066) (w 0x34ce03e89e29a63 0xbac17782cd188d 0x34d61ac8700988f 0x4541a88c47091d))) (q (q (w 0x34e615e866e9a6f 0x34b269dc7471325 0xa0c0d14d2d899e 0x122a69fc72b1a7b) (w 0x1a643804d418d3e 0x35160e082ea9a87 0x351e356861d0e49 0x1bf26a4c31f180d)) (q (w 0x1caa6a5c5f10d32 0x353e3118d4d8a9a 0x35462bf841f0345 0x7326a9c6b3096d) (w 0xd643814d5584a6 0x356615989d89aaf 0x59a6adc2b3132d 0x18a42e14d5d8232)))) (q (q (q (w 0x358634c8d349abf 0xcbc1754d638e6e 0x35962a8872a865f 0x188c6b3c55f0e55) (w 0x244e34d89129ad3 0x1a6436d83570dfd 0x1eb40da4d6b8bfe 0x35be34d8b8c9adb)) (q (w 0x1b226b8c5fd0e09 0x108425b4d738bbe 0x12fc25a4d75896a 0x1d145a24d778d52) (w 0x35e603f8162968b 0x35ee24583f90919 0x35f626787530d91 0x35fe1438363073d))) (q (q (w 0x360635385d50d81 0x12d26c1c5d10d81 0x12ca6c2c4b100b2 0x36126c3c149078a) (w 0x36263548467097e 0x16e40fb84270c65 0x52425d4d8b8b7e 0x1a9c3498d829b1b)) (q (w 0x363e30081cc9b07 0x364635385d11481 0x1ca26c9c1350345 0xbba64fc725193e) (w 0x38c1714d958d2e 0x36660d38a4e9b2f 0x2b826cdc3c50975 0x1304570c69b0212)))))) (q (q (q (q (q (w 0x25341cb4d9d88ce 0x36861a98d449b3f 0x68a6d1c42f0ad9 0x1a146c24da58152) (w 0x4d40b14da78cf6 0x36ae3038b9c9b53 0x38c6d6c3511a89 0x36c61a8818e9b5f)) (q (w 0x122a6d9c2b30cc1 0x17c463f4db588d6 0x36de12c860298ff 0x264a6dcc5870b2d) (w 0x1a645a949938e9a 0x342e34d8d0a96a7 0x13c62a186e109e1 0x34aa6ddc2570c05))) (q (q (w 0x17643634d2b8d4e 0x1bec01982ea9b7b 0x165c2c98a170762 0x36fe34881c10666) (w 0x2daa6e0c6db16a5 0x23c05f4b6b8ea2 0xd7c4c14dc3889a 0x371e20e86589b8b)) (q (w 0x35126e4c0e31519 0x63a6e5c351020e 0x13f423c4dcd820e 0x11b42aa84b49b9f) (w 0x374e0e782129ba3 0x10841e6804f02d1 0x58a6eac4b7096a 0x1d244c14dd781c6)))) (q (q (q (w 0x376e35b83169bb3 0x1b6c2f887330df9 0x1ac41744ddd8d32 0x145c34d848685d3) (w 0x145c39a893a9bbf 0x37860f783129277 0xb8a6f1c10902cd 0x3ec1784de58576)) (q (w 0x3826f3c6a10382 0x12142cb417d82fa 0x37a6077892c890b 0x2ed26f5c9350609) (w 0xf246464ded870a 0x323635984b3096a 0x37be07c8105001d 0xbb26f8c2770c65))) (q (q (w 0x25f26f9c1c10596 0x1ad4187497d8536 0x37de22d849c9beb 0xf2a6fcc6ad0b71) (w 0x37ee2dd85bd0d66 0x37f61f684db07a9 0x2612510c6b51441 0x257a6ffc36506ce)) (q (w 0x48c48d495f8992 0x380e01a81cc9c03 0x2172702c5871081 0x1d2c3814e078e82) (w 0x3c43b54e0986b2 0x13f45494e0b81d2 0x48c49a83029527 0x383e19482329c1b))))) (q (q (q (q (w 0x384638086fd04ae 0x1bc400d876b1bf9 0x384e17086f305c6 0x385649481370619) (w 0x8e01680230431 0x9601880250431 0x59a018c33d0de5 0x7c3af4e1789a2)) (q (w 0xb8c17382bd0582 0x18042cc4e1988ee 0x38162e98e048c03 0x19d434183590dfd) (w 0x49c5f581b49c37 0x1f243e287670f5a 0x387e12086f69c3b 0x3886141842b0c61))) (q (q (w 0x387e19e8e1f05c1 0x2d84711c6871671 0xdec3a0839b161e 0x11424e4b618d62) (w 0xf02712c127060a 0x14cc48d4e27880a 0x38ae0e08c349c53 0x1a74716c2c91419)) (q (w 0x1cbc295849a9c5f 0x2c760fa8b1c9c63 0x57a4b8c9710935 0x177c3614e3380d6) (w 0x38de0e38ab29c6b 0x2b3271cc2870739 0x1b271dc61d0d5a 0xa1c1cb4e3d8ee6)))) (q (q (q (w 0x39062638b369c7f 0x390e302852b0e55 0x391639786850975 0x2be2723c34f06e9) (w 0x1c4a724c6cf0a66 0x2942725c6cf0a66 0x13f449e4e4d8e76 0x39462f686f09c9f)) (q (w 0x36b2729c6ad0e51 0xfec4fe4e55821e 0x37ea72bc5930b2e 0x37ca6fdc5bd0832) (w 0xe5a6f9c6a1068a 0xdd45914e5986a2 0x2c8e6738b67151e 0xf2a4e8c37b13a1))) (q (q (w 0x396e2dd8ce78846 0x397609d807702c5 0x190256bcad702cd 0x396c4204e5f8c0a) (w 0x398e0f883ca9cc3 0x2902732c7eb07a9 0xc3a733c5df0e76 0x1aac3634e69859e)) (q (w 0x39b63a48d4a9cd7 0x592737c3590735 0x6a42b9416589a2 0x39ce27d8bf69ce3) (w 0x1f6a73ac73316a5 0x39de1a083a70fea 0x2eba71ac6ab1c69 0x1c02037c06f0ee6))))))))) (q (q (q (q (q (q (q (q (w 0x1a142474e798a4a 0x39e636d8e789cf7 0x260a73ec6250699 0x106c2c04e7f8a4a) (w 0x101433289ea9d03 0x1ad458e4e83988a 0x2d261678b48963b 0x5aa742c4fd1515)) (q (w 0x149c37e4e8780fa 0x3a2e01a83b09d13 0x17de2fb84490cc1 0x2d4a746c28713b1) (w 0x12f45c64e8f86b2 0x26c25c6c4670d36 0x5e44ff49b186b2 0x3a461c0839693ff))) (q (q (w 0x321a6dbc4011b6d 0x119c6bb4c878d2a 0x35ae39b8d6a9aef 0x393271dc7331c75) (w 0x1d2c4d84e4d8d4a 0x313e3518c4e9363 0x33ea749c2b7182d 0x1a846914cfb8d4e)) (q (w 0x34763528d1c9a47 0x252a63fc69918fd 0x1a5c69d47438e86 0x264e34e89929297) (w 0x24ba69dc3511b99 0x3466e492f8a1e 0x2f9e36d8be699bb 0x25e24d1c7371345)))) (q (q (q (w 0x1cfc59149798d46 0xd7639f835c9647 0x34da431c74d10c5 0x1ac468b4d378d46) (w 0x36fe2ef8dbe9a2f 0x20e04180090109 0x21622b83d708a9 0x11562de867d0b81)) (q (w 0x2f9a22bc2cd1bcd 0x140462f45bd8e62 0x13d427d83d48b83 0x2a54342858e97cf) (w 0xd7c29287010e06 0x2d4444b458f822a 0x317e5858880952b 0x8426e6c81d0cdd))) (q (q (w 0x27ca6f3c1d900ca 0x1aac3614e958e6a 0x3a660eb83049d2f 0x1c0a40bc8171099) (w 0xfe47454e9b87f6 0x1d0c2c885931d17 0x47424e47438be2 0x13542bd4e9d88c6)) (q (w 0x30863588c209d3f 0x3a8618d831d0601 0x98c1308a570b59 0x3a8e091815a94af) (w 0x394e36d87371ca5 0x223c4628ba51219 0x47424d4ea5916a 0x1dc0f6821e9d4f))))) (q (q (q (q (w 0x4f4099800e9d53 0x1f1c418853c9d57 0xf5427c84789d5b 0x3ac63b587591d5f) (w 0x3ace09282c50609 0x3ad62808a6908f1 0x3ca75bc2690c35 0x6da75cc75b0f06)) (q (w 0x3ec0b34ebb846e 0x132c0b54ebd8266 0x3b06315872e9d7f 0x2c063568b010b85) (w 0x15ea761c43b11a1 0x1cc44f94e819d02 0x3b1e27e856c9d8b 0x48c09281271d71))) (q (q (w 0x1abc2a484ba9d93 0x112428e857c9d97 0x1374270856c9d9b 0x97c13486489d9f) (w 0x344e3328d129da3 0x2d2a588c3811621 0x8ec5e04ed383de 0x203a76ac6410c92)) (q (w 0xe3457a44e189c2 0x9fc12a8e0e901f 0x67c0ce818d031e 0xc04020812a833b) (w 0x13c259412b8606 0x50c64642558096 0x1c4a13fc00b0a96 0x1c5257ac6d50a6e)))) (q (q (q (w 0x20141e049319262 0x14dc29c89849c1f 0x1c1e15f87069daf 0x123a76cc7351841) (w 0x15c2344c6750d12 0x39aa76dc57307c6 0x7b41104e6b8bbe 0x1ef40f14edd80ee)) (q (w 0x1f4c4154edf8ece 0x3b8e49583129dc3 0x161c0f785d30b75 0x3b9e3ad876e9dcb) (w 0x3ba60da87670f61 0x3a5c36186a5118d 0x3b163528ec49dd7 0x1c62776c5390e31))) (q (q (w 0x109c1ee4eef8a66 0x139c1ee4ef189ce 0x33345c786291de7 0x256c1ff87370d5a) (w 0x3bd61a9869d182a 0x3bc66668ef1171d 0x30544ad83ff0e6e 0x16b277bc3530d3a)) (q (w 0x3bee1828ef98cd6 0x17946864efd83ae 0x18141ce888b1a1b 0xd4c34e8c150e6e) (w 0x2234670888b0b8e 0x3bd44448ef70d4a 0x139c2af83dc9deb 0xffc39b8ef50e56)))))) (q (q (q (q (q (w 0xd4c34e8c1512b6 0x3bde6b583749deb 0xd9c4f84ef59dea 0xfe474d4eff83ba) (w 0x39f673e8ccc9d37 0x64a780c4c50b01 0xc42781c25904ae 0x3c16346867f027e)) (q (w 0x3c1e3e188250a05 0xb84171801b1dd1 0x2e7413489f09e13 0x140427c8dff130a) (w 0x1902785c33d0676 0x3c363068713080e 0x1acc0f883c90b7d 0x3c460618eb89e1f))) (q (q (w 0x3c4e298852d1015 0x28b278ac2630c2d 0xc341888f1783ce 0x3c5c4214f198d56) (w 0x26ec3974843861a 0x378635a8de09e2f 0x3c6e15e81230605 0x246278ec6b51dc9)) (q (w 0x13c1e54f1f8a66 0x3c8e2e785ba9e43 0x3c9640587ff0781 0x3632793c81b1015) (w 0xf2c2e14d8d8792 0x3cae3408a0c9e53 0x3cb615e81d70601 0x56a797c0f902cd)))) (q (q (q (w 0x307421f4f3181de 0x3cce2f48984983b 0x48c79ac1d71491 0x3ce609981669e6f) (w 0xc4279dc1d70425 0xc1a683c30f1a0e 0x43475f4f3d8e22 0x3cfe19d8a8c9d7f)) (q (w 0x37aa7a0c6ad0e4d 0x1ac1094f438246 0x3d1e3b58e0e9e8b 0x2af618b83b31579) (w 0xec27a4c6b50b86 0x19b455d4f4b8066 0x380c2c84f4d860a 0x118c3374f4f8b26))) (q (q (w 0x3d4e40d866e9ea3 0x67a7aac70f0cdd 0x126c066852b02da 0x3d66092849a9eaf) (w 0x3caa7adc6ad1999 0x130c1e54f2b8ce2 0x1a6c2338d2e9ebb 0x4e40b14f5f8a2e)) (q (w 0x3d8e0a5830c9ec3 0xae0c8802b031d 0x25ea7b2c679061d 0x6cc10a497b8eba) (w 0x3b9e773806c9ecf 0x2c661dd81271631 0x3da636884f90ddd 0x308e0eb8c230601))))) (q (q (q (q (w 0xbb27b5c13f0619 0xc1a7b6c6710d02 0x3a43af4f6f83ae 0x3dce02d83cc9ee3) (w 0x1bc27bac60b1309 0x116423d4f778d9e 0xd441d04f79896a 0x3df61bc8f629ef7)) (q (w 0x3dfe12a852b164d 0x32324e4c0ef1391 0x5a27c0c139166a 0xce45454f8380e6) (w 0x3e1e02a83cc9f0b 0x3e2607580e51961 0x15b27c5cbab0f89 0x3944fb4f8d89ee))) (q (q (w 0x3e4615f82e09f1f 0x3e4e29a86110e25 0x8427cac7651089 0x5045434f978b52) (w 0x84a543c46b05a2 0x7543b04f9984ca 0x75c6f54f9b8f8a 0x1b4426d86ee9f3b)) (q (w 0x246c0a8893c9f3f 0x15cc27b8bae9f43 0x4843b54fa38ae2 0xe043974fa5823a) (w 0xcec3784fa78d5e 0x3eae4c28fa98da6 0x26127d6c3590731 0x73c5cb4faf8472)))) (q (q (q (w 0x198c4b885ad0232 0x3ece57c8fb18c0e 0x3ed63e9882b0a09 0x5c41934fb78a72) (w 0x3eee1f38fb49f73 0x48c01f803d1e99 0x3efe26b89a89f7b 0x5ca7e0c4f31d3d)) (q (w 0x1f043db41738646 0x3f0e1f1864a8647 0x3f161c08741073d 0x179c37783e30c81) (w 0x1c760a5871c9f8f 0x1c72191c32303c5 0x297c1cb471d8d6e 0x2ebc2f3864094bf))) (q (q (w 0x3f2e30385b09f93 0x37227e6c45b1d69 0x147c6ab4dc98672 0x44c0d24d578e9a) (w 0x3f3e0178192834b 0x246c08c81071c2d 0x3f4e33185ac9fa3 0xd027eac60715f2)) (q (w 0x3aca7ebc7650faa 0x13fc21c4fd983ae 0x3f6e29683d48873 0x1f127eec1270ec1) (w 0x77c58c4fdf9ada 0x99413685ac9fc3 0x27c410182e09fc7 0x2eee5dd812a9fcb))))))) (q (q (q (q (q (q (w 0x58a7f3c4fd0de5 0x9143254fe980fa 0xd8c0e789f09fd7 0x3fbe07887609fdb) (w 0x3fc6032812102b5 0xfc7f9c0450425 0x101c3244ff58782 0x10c7884ff78822)) (q (w 0x116c48d84991ff3 0x3b662a88ed89ff7 0x12727fec01f0429 0x49c3b54fff8816) (w 0x400e39a8b8ea003 0x1272802c75908f1 0x401e7d2876b0776 0x40262e085e70c95))) (q (q (w 0xf541d384db18e5 0xec6fb500b8ff2 0x40360ec83bb0426 0x3abe3fc83a71d5d) (w 0x2c9a807c4df0cdd 0x14e424c9011881a 0x40561e98504a027 0x3fca80bce270931)) (q (w 0x3e943b5849d00ca 0x38ee1c58e3a9fe7 0x14f2634c4f918d1 0xa1c6e950199066) (w 0xd4455c8379061a 0x2dc44634dd3918a 0x1a745eb89571202 0x304c7cc501b86be)))) (q (q (q (w 0x15cc36b836902aa 0x141480d87130e32 0x407637384f30232 0x245635a83791229) (w 0x79280fc8ff118a 0x4086108821504be 0x22fc811c6db139d 0xd7c60f88c7204b)) (q (w 0xd4425c50278d3a 0x3e945f35029861e 0x11ec2b3853102b2 0x1940ad502b88b6) (w 0x127408c901aa05b 0x84280dc40b0a72 0x19424e902f808a 0x1cdc39450318242))) (q (q (w 0x22fc2998bd7118e 0xbcc3408687139e 0x14ac34e89b706be 0x394e1c08e52a067) (w 0x1c6281ac8250a09 0x2fce5f3871317e6 0x48481bc11d0eb1 0x1c4a81dc3e72073)) (q (w 0x40fe382903d8d9a 0x33864618ce1118d 0x261442286d31ca1 0x792820c4f90f86) (w 0x3aec0db8213044a 0xd4c55c5043a042 0x230c3668af8a08b 0x411445f85f1139e))))) (q (q (q (q (w 0x13cc81f8bf3208f 0x231a5f9c3530d3a 0x256c5f990499572 0xa1c5f9c35309e6) (w 0x84410a81d30b52 0xed43ac8017003e 0x246c090811d0246 0x11ec23e83e70932)) (q (w 0x103480e504b88b6 0x1f941e08e2707a6 0x1ef43dc88231006 0x5c00f90210f6e) (w 0x484091904b2076 0x11f41f384991236 0x3962411c45b08f6 0x374c5938e5997ae))) (q (q (w 0x412e5cb88c4a03b 0x10341ea87bf2041 0x412c27c901d0b52 0x84410a81cf050e) (w 0x208c81d8017003e 0x46423d847d07ce 0x126448d81210246 0x2f9c2b8482388b6)) (q (w 0xbcc34389cf117e 0x26dc1a9869d035e 0x411c6ab88be939f 0x1d641f0856f204e) (w 0x16a41438bf308f2 0x273c108821504be 0x1ec482183b5136e 0xb5c3ae87b70ece)))) (q (q (q (w 0xbaa4e7c45b0932 0x1d0445f4bf3835e 0x409e71f8214a03b 0x2fce5eb835117e6) (w 0x140423c83e91462 0xed44e78dd31d62 0x1d9c3db87b12086 0x5440a98fa50eba)) (q (w 0x48441180e301da 0x126408c8123023a 0x208e16b845b1236 0x40d22d2c5a50cdd) (w 0xc9a4e7c7c32082 0x14e43e15035818e 0x256c2829049104a 0x410627986e706a6))) (q (q (w 0xc6c18e85a51739 0xa3c3678985139e 0x40840d6853d0526 0x1f4c3df87a71066) (w 0x97c2b3845b07aa 0x396429c82150422 0x73c2b390412096 0x30ac10a82870422)) (q (w 0x48c81b8017003e 0x3fc44118d270232 0x116c23d847d07ce 0x102c0348a288fa7) (w 0xf9c3e9849d02b6 0x116c23d847d1a4e 0x14e45f947d39046 0x11e24e7c4db07aa)))))) (q (q (q (q (q (w 0x48c22d89cf206e 0x253471c49cf8242 0x6bc0e3874d042a 0x374c4db9033117e) (w 0xfa423c4bf386a2 0x14f45f985011462 0x2fce1e883cf08b6 0x2f9c23c83e10ae9)) (q (w 0x20c44e783cf17e6 0x208c22d875d0ed6 0x46407380ed01c6 0x54c0a881210246) (w 0x3aec81849cf8fa6 0x2fce3d98ff30ed6 0xcfc11e82390429 0x3aec7fa4dd38da6))) (q (q (w 0x1d6c3d783bb2062 0x2fcc40287d50fb6 0x39661f083a69c73 0xd443508c1f1171) (w 0x389455690309fe7 0xc143888ef8955b 0x2ab47a381d7060e 0x14f47f983510d42)) (q (w 0x127420584db1fe7 0x116c16b8bf31072 0x40c607680e701c6 0x102c1d383d11fe5) (w 0x2fcc41c87f9093a 0x40c422d847905ae 0x3fce07680e701c6 0x40c6462895b118d)))) (q (q (q (w 0x40ce1088ebb0425 0x192c1458c2917f9 0x338472f872aa083 0x307c46388c50e6e) (w 0x33861a88bd70d42 0xb0c2d6826d06d9 0x75c18383050cd6 0x2ab43ae8f470fc6)) (q (w 0x12741a88ce10d42 0x1bdc0ab8dd2955b 0xfa455685750dde 0x38c1d38e3907c2) (w 0xb5c5f987f9093a 0x3fcc2998be708f2 0x273c24e840b17e6 0x14ac3e980ed01ce))) (q (q (w 0x1f4e16b845b1046 0x28a2411c0170eb1 0x12740ad840b002e 0x159c00b815e939f) (w 0x116c23e847b2056 0x33860bb819a955b 0xf9c48d8d27139d 0x374e22d847b08fa)) (q (w 0xb9a3e9c7d3112d 0x3b6445b4e398dda 0x397e45388b5115e 0x246a7f9c2391fad) (w 0x116c23d847d2076 0x410c5ba8944a057 0xd641ce82870bca 0x22d472f874d1aae))))) (q (q (q (q (w 0x25164538379115e 0x271a81dc26d06d1 0x1d043588b110d0e 0x73c2d48b27116e) (w 0x22bc4a290332086 0x40ac0778153114e 0x1d743b387b70f62 0x48408e81230232)) (q (w 0x251622d84991236 0x22d41bc874d1f59 0x3fca4e3c8a7115e 0x271c54f82e7057e) (w 0x16a481049c7850e 0x2c9c20689849f5b 0x411c5eb8396a08f 0xb9c15f8339067a))) (q (q (w 0x271c27c88a9153e 0x84410a828704be 0x11ec23e83e7003e 0x48c4a280ed00d2) (w 0x1f4c22d891b0932 0x3fc481b89ce928b 0x11ec23e83e71a4e 0x2e7a4e3c94508b6)) (q (w 0xf524e7cc6306aa 0x14dc29c86cf1f9a 0x1d3428f8e9ea06f 0x413607788a8a093) (w 0x22a24e3c7d3138e 0x16ac810504f8fa6 0x26143e084110f6e 0x4146108821504be)))) (q (q (q (w 0xb9c33582bf0472 0x125c10a904f153e 0x3a8c0ad83e7003e 0x1a423d847d1a4e) (w 0x25144e3800101da 0x1efc7d6494588b6 0x271e10883d51daa 0x22cc4e3840d16f9)) (q (w 0x255c1ce88b70e96 0x1a64143837906b2 0x30ac00f856b042a 0x13f445a902b00d2) (w 0x11f427984f509f6 0x48422d849908f6 0x3eb648d8123114e 0x11e42b783e10eb1))) (q (q (w 0x1ec482183b517ce 0x3e943ae87670f6e 0x3eb4076815102a6 0x246c090811d0246) (w 0x3f5a2b7c45b0932 0x85415f823904be 0x7c54f82e70422 0x13ec27e88232072)) (q (w 0x15bc077847b08fa 0x116c48d811d0242 0x3eb639b839a8adf 0x2192815c38106b2) (w 0x22cc19c81a71d26 0x22d482086f70aea 0x11e41f083e92056 0x39c5f983d517ce)))))))) (q (q (q (q (q (q (q (w 0x116c45b8aad01da 0x15bc29685330a62 0x2ab2432c9450fa6 0x25142b7886501de) (w 0x294c18b456f8fa6 0x1c041ce867b134a 0x411a3e9c6990e9a 0x2196593891904da)) (q (w 0x2b2a4a2c56f112d 0x223a565c40d04da 0x21f444388912046 0x18ac1c68acc97e7) (w 0x3b6446b4acd8d5a 0x3ec0074e939172 0x1ad41898a6d03f2 0x19ba811c2c9183e))) (q (q (w 0x2bd41e090398b46 0x170a823c3d309be 0x1c4c444860514a6 0x17fc445823315f2) (w 0x1b3436f87031306 0x264c3a6867b0d06 0x116c24c83b306a6 0x7c7cb8f24a09f)) (q (w 0x2c9c2068a29002e 0x13cc827888f09f2 0x116c24c804307ce 0x3a7a827c87d1236) (w 0x413c44887410aa2 0x124c23986b9110e 0x116c23d84f308fa 0x19bc4018820a09f)))) (q (q (q (w 0x414e1e984df0782 0x208c0eb8a030eb1 0x1ecc2d390329407 0x32426f87f90cde) (w 0xf9c3ac8a29074e 0x2dec46250558086 0x415e1d08353151e 0x415c3a687551209)) (q (w 0x23d41a98d28a0af 0x10fa694d05711f2 0x8544e3843f8526 0x34a669488a8938f) (w 0x2bd43e18813138e 0x85410882870b52 0x13cc08c9055003e 0xed448d804307ce))) (q (q (w 0x2bd2409c45b0932 0x32426f866f0b46 0x204c00b88231452 0x126402183e7076a) (w 0x410a409c91b08b6 0x1fbc3fc87b50f66 0x17bc32049c7874e 0x389c2068d290522)) (q (w 0x1ef441388030782 0x85481082870f6e 0x13cc08c89c7003e 0x23ca413c04307ce) (w 0x1a741a988bf2046 0x1b34454901f1326 0x3243f785850cde 0x209c00b8823074e))))) (q (q (q (q (w 0xf9c27981191026 0x246c22d84990086 0x3c942068eec9027 0x84417f82fd20a6) (w 0x280c4118759003e 0x209e1f38043024a 0x204a677c29119dd 0x246c22d8499104e)) (q (w 0x243433d89929027 0xb245bf831311f6 0x259c4534827a062 0x209e4138993916e) (w 0x34a63d887f7074d 0x397c4ad8e9311f5 0xe82749c4f31d4a 0x2432811c3530e9a))) (q (q (w 0x23ea7e2d0231f8a 0x3f1447c904392b6 0x85414388a91f8b 0x4944118759003e) (w 0xf9c27988131d26 0x246c22d84990086 0x7c7cb83c09027 0x10344058a290ffe)) (q (w 0x116c24c8043164e 0x40744634e939236 0xd44350832f183e 0x229a7cbc1071a76) (w 0x3e5c45788b7160a 0xe84723839e960b 0x23347cbc8d70e82 0x85480ec2871152)))) (q (q (q (w 0x2c140928759003e 0xf9c27981191d26 0x246c22d84990086 0x3a4e4a2881309f2) (w 0x4942068b271609 0x3a4c00b88231452 0x2514827881309f2 0x11f41f384f30232)) (q (w 0x116c24c804308f6 0x74c4c248139236 0x38bc4634e93876a 0x2e965d288c2a09f) (w 0x103410882ff1dd9 0x208c3ac8f25003e 0x415602181251406 0xe9c4e38e3d0ff1))) (q (q (w 0x38f600b8ffc938f 0x22427fec40d1e49 0x3bd643e888f1dea 0x1d2c126825d0571) (w 0x40fc1cd839706d2 0x2bc34e8363064a 0x271c80f8eed0e26 0x1fbc487840d0fc2)) (q (w 0x10c08c83a71452 0x3c92057c49920aa 0xd8c38c840d0b52 0x8541088287072e) (w 0xd440578017003e 0x20da057c4990086 0x22c481f83790bfe 0x464514890f081a)))))) (q (q (q (q (q (w 0x22ca3f0c6990932 0xe5c3a5836319de 0x7c10a828713b2 0x229c1ac87e1002e) (w 0x126482a80af116a 0x1f867169030815f 0x6a42f7884b0f45 0xa4c14887a38c82)) (q (w 0xa1c2b983a11882 0x7c202840d042a 0x280c41187591e4a 0xd4435087e1024a) (w 0x10c1f384f3128a 0x13d448d845b0932 0x1b6c6b147e189fa 0x3bd43f088b5116e))) (q (q (w 0x116c48d8945015e 0x13f427a83e709e6 0x116c23d847d1026 0x3f545b989cc815f) (w 0x204e0fc85be8fc3 0x212e3808a2b0735 0x19ec3668c510621 0xdc41bb8232938f)) (q (w 0x3122515c3111407 0x6c10a4c498026 0x413c4484c518026 0x358e3a689d899df) (w 0xd4446286a1183d 0xbac57983969ddb 0x3fec628828706a2 0xb5c05780e3128a)))) (q (q (q (w 0x1264021875e95e7 0x22fa77ac91b08b6 0x1f12818c9b71976 0x747fc42898512) (w 0x116c48d84790932 0x40fe05789451ff3 0xb9a827c0f11ee1 0xf5282ac1b10472)) (q (w 0x1c5c20690578daa 0x2bd451450598e32 0x1d6282dc3b50c0e 0x1264021905d824a) (w 0x11ec23e83e71236 0x10c7b8505f88b6 0x3c448d845b0932 0x3fec7468c509ee3))) (q (q (w 0x2bcc05788af0e9a 0x1a6461e4e8d928a 0x6cc82f47d38fa6 0x1a1c5154c3d92fe) (w 0x17fc38088c30cf6 0x1d3438186991bb2 0x417e1bc839a9bb3 0x1c5c40d831b0f89)) (q (w 0x1c04366866f1156 0xce46ec905b0d32 0xb0417282e30362 0x126448d81191dea) (w 0x11f41f384f30e9a 0x792830c45b08f6 0x1f046ec87b715f2 0xafc19c823904be))))) (q (q (q (q (w 0xb9c10a82110cce 0x41840d9801705ca 0x246c24c80430232 0x116c23d84f308fa) (w 0x3c43af41e5987a 0x3dc40f24dd98086 0x418e05a8ee6a0c3 0x419611c8243042a)) (q (w 0xd041b286d70e35 0x3d1c206840f20ca 0x1c6e3b087d91c4e 0x2640d8906505c1) (w 0x3cb41b383650f8a 0xe9c1e783e11e8e 0x1d843bf8e0b0ff2 0x419e15e80e901e2))) (q (q (w 0x166a834c365187d 0x350a835c2bd0362 0x75c40e866f0d9a 0xce41a08239041e) (w 0x13cc834906b05c2 0xaf40d5906708f2 0x1d843d087d920c2 0x79407880e91c16)) (q (w 0x126402189450e9a 0x3a34373891b08b6 0x350e2ff859883cb 0x416c4798587106e) (w 0x6cc1bc8cc511ea 0x126448d8119035e 0x11ec23e83e70746 0x416e34c88bf08b6)))) (q (q (q (w 0x208c1088b731569 0x22fc82d82e50582 0x246c24c80430232 0x116c23d847d07ce) (w 0x416e7b88b73987a 0x8e410a805f02c9 0x41a483582e10682 0x1d843ec905b057a)) (q (w 0x2dcc07180f101d2 0x1b9c74681e5110e 0x251424984730d72 0x116c24c80430232) (w 0x2bcc45441659236 0x13e419d886483cb 0x126416082e311aa 0x116c23d847d07ce))) (q (q (w 0x16a4593834090cb 0x1d943dc87d52042 0xafc12f90550f8a 0xb941738211042a) (w 0x126402181b3002e 0x2bce22d847d1236 0xb0417281b110c9 0x10c8278af31dea)) (q (w 0x219648d845b0932 0x246419e83670f89 0x3a3604d805c96e7 0x8e410781d70e35) (w 0xb845b981ab0682 0x1e843ec906920d6 0x3c47058761100a 0x219415e8125187a))))))) (q (q (q (q (q (q (w 0x1264021816503ca 0x5964a2845b1236 0x1f1c3dd890f2041 0x40820f2c78b0f1e) (w 0x8443e28e930f72 0x13ec0f281288e37 0x7400d8479179a 0x12640218ffb0026)) (q (w 0x79648d80c308b6 0x201c14888591e29 0x416420686d70f96 0x75c27d87190e2e) (w 0x11e45e68c1305fe 0x7400d8c510422 0x2bc0f28ffb0026 0x116c24c891b128a))) (q (q (w 0x243c51441e582ca 0x1b5c18d871690cb 0xb041718e771827 0x11f40d981b11dea) (w 0x116c23d84fd09f6 0xb045798ef49d27 0x10c8278e9305ca 0x2bce48d845b0932)) (q (w 0xbfc1a08239041d 0x3bd62068f469d27 0x2dcc7498f2d0e32 0x1f64834906b05c2) (w 0x49461e80f10ec2 0x25140f28af3057a 0x246c22d84990086 0x3bb445a416582ca)))) (q (q (q (w 0x84c134864483cb 0x161c6fc4af38516 0xf7261ec5cf0c3a 0x3bb62218e938892) (w 0x416e1f381b30eb1 0x11ec23e83e70eb1 0x116c24c804320c3 0x13e41a0506d9236)) (q (w 0x97c3b2871b0faa 0x5c108821520aa 0xb9417382bf20da 0x11ec23e83e720b6) (w 0x246c22d84990086 0x20ac3fa83a6a0b7 0x39da3fac3e70a0a 0x1612415c3e709f2))) (q (q (w 0xe9c51487ef076a 0xf9c3fa86eb0cde 0x1b421e80b49cef 0x2e22036c2130c86) (w 0x255c2ff88fb0e9a 0xa1c46a86990b32 0x2240d585ef00da 0x1e9c42688150132)) (q (w 0x1fcc3bd87730ef2 0x169c3f787f90fee 0x160c82983a70b46 0x13e4415866f0452) (w 0x116c73b83d309be 0xce41f383a309e6 0x1dce410866e816b 0xb8c0d781b10169))))) (q (q (q (q (w 0x416c00182c105ca 0x1264021847b08fa 0x2514057891b08b6 0x1ac418b40b582ca) (w 0xa4414587c48ef3 0x20561f685ee8f4f 0x20ae28084f91015 0x2332144c28f0511)) (q (w 0x3b9c108428f8a3e 0x1d843e2828904be 0x3e4619d8f90a0a7 0x4052582cb051101) (w 0x30c6ec5015879e 0x10f405882989bb3 0x10f421f8640887b 0x10fe8318212887b))) (q (q (w 0x416e5a39053041d 0x8e433785a7041d 0x416c19e83410db2 0x1262831c7610fb2) (w 0x25147b84dd99bb2 0x30c3af4f71816a 0x116c24c804320db 0x190414c506f9236)) (q (w 0x13cc58250718162 0x2514837801d08f2 0x116c08c80b502ca 0x1f1205acf711236) (w 0x40548024b0583a2 0xc7c36c4f71879e 0x744107500589be 0x3c40d9897ea0df)))) (q (q (q (w 0x41cc22d9060a0e7 0x1dac4178f70a0eb 0x1b6044806c9ee3 0x41de1f783e3087d) (w 0x2064133826d00da 0x1dc43b087770ed6 0x168c03650798eba 0x26419290770cde)) (q (w 0x1dac40c90791c3a 0x1dc43b0877f0eee 0x1b67a381d70eba 0x41c221ec0890879) (w 0x168c21e83ef07c6 0x387404c83250cde 0x20540368a570416 0x1ddc3b5884f1032))) (q (q (w 0x3d1c0eb87d10efe 0x1b63b087a10356 0x19021f7c26b0131 0xc9414c866f0b46) (w 0x295c1058e1d0162 0xf841f483eb087e 0x6ac03684790eb2 0x1f443d082bd0362)) (q (w 0x3d1c79683ef03ae 0x1d843bf845b1ee2 0x8e4750905280db 0x75c036820f05c2) (w 0x116c15e8f711e8e 0x1b4c582843e80db 0xf3c207866f0112 0x1d9c7a38e271042)))))) (q (q (q (q (q (w 0x1d843bb876b100a 0xa661f486f68163 0x1d844158eb108f2 0x27c413087c4887b) (w 0x2c433782030da6 0xb7c21e83b51042 0x1d8422d82bd0362 0x416c05847718ece)) (q (w 0xb8419d833d20a6 0x116c15e81ab0ee2 0x41d403687610f42 0x49c092894520e6) (w 0x1b47fd80ae80db 0x246c4a2845b0932 0x199c37740b1816a 0x2c480e8c508ee3))) (q (q (w 0x246c24c806d015e 0x1b622d80b502ca 0x2c63ac88231ecd 0xc7c33788651041) (w 0x1fdc0d887df0682 0xe9c17182e50ff2 0x1c6a05ac0030582 0xb9410882bf04be)) (q (w 0x2c40d9907320aa 0x11dc05a87591046 0x246c22d84990086 0x39c2058c4fb09ea) (w 0x27c404482050166 0x4014192822705c2 0x41b415e866f0db2 0x243c202840f1042)))) (q (q (q (w 0x1d843d087770ece 0x2d624c80430186 0x1b6480283251fc9 0x208483682bd0cde) (w 0x1d9c5f3890f016a 0x11f406180f11c16 0x10c27a84fb0162 0x2c648d845b0932)) (q (w 0x3c43ac83e10ad9 0x2c423d84790186 0x246c22d84990086 0x2c64a2816500da) (w 0x382c20283e11d5d 0x11ec23c856d01e2 0x126402180b109fa 0x2c6036845b1236))) (q (q (w 0x22dc45a8ddd1165 0x264c4ad8cee816b 0x3dec05a41e583ca 0x6c10a82871882) (w 0x15ca207cffb0026 0x3c94202840d0f46 0x75c20782910526 0x84424c81cf03ca)) (q (w 0x4009801b042a 0x116c48d8ffb0232 0x13ec27a80e3128a 0x13f427980b1015e) (w 0x2d2036c16500da 0x40fa057cc41132a 0x241a036c06d0162 0xc9a058c8c7147a))))) (q (q (q (q (w 0x26ec5c741658686 0x1bf446185ff0d62 0x79634c86db1a96 0xd0e39a873311e9) (w 0x18ac1ee834d1ae1 0x1cbc0bc842b1c42 0x1ac41c5819f0346 0x1a640f287331186)) (q (w 0x14c0fe440f8db6 0x1a1c312861d0ef2 0x1dde35887290e56 0x1ccc44581371185) (w 0x2ea20f2c40f03ca 0x17c44c183391282 0x1ccc61088b8881f 0x1ddc0d1477f8a56))) (q (q (w 0x22fa3bbc1370716 0xfc81747a39842 0x206661088c28fa3 0x1274020803b0421) (w 0x110c1ee47d18fa2 0x352c2be86dd1047 0xf7c4668749051e 0x23d45b088c2851f)) (q (w 0x1dfc40c4865920e 0x1ddc482477f8a56 0x2c43bf888f118a 0x103a058c52b1882) (w 0x1d34661440f8e96 0x1dfe44588f51186 0x38540d1440f881e 0xde409b844f0886)))) (q (q (q (w 0x241447c87550afa 0xe8c207888f118a 0x103e23d847d09e6 0x1662227c5f11c11) (w 0x382c3e881af1c36 0x116c34c85f107aa 0x13cc23c828f0746 0x1dfc22d874b089e)) (q (w 0x1dfe3aa8a3c851f 0xa3c462890511f2 0x14cc29b8539081e 0x2514295845b0162) (w 0xfa432540b180da 0x3ed41f68fc2851f 0x1e8e3d188fa881f 0x103e7fb84db081d))) (q (q (w 0xa3e5d7828f07a9 0x2066358837b17d9 0x23ea4a0cb470b59 0x2f5c73749938e9a) (w 0x23145b088f8960b 0x1cdc4c94ba9921a 0x330e5d48b051327 0x83c32581b11781)) (q (w 0xc341cb81cf050e 0x231c5eb813706b2 0x2c1658287371122 0xdec35881371409) (w 0x2c14486888f118a 0x13ec2b28ed50c0a 0x34341ce4a058a56 0x1cac3028359182a)))))))))) (q (q (q (q (q (w 0x1a64582c73717ae 0x343602f8212982b 0x58c1438ddd839e 0x4dc1ac8397061a) (w 0x305444888c717ae 0x4dc70b4c158a56 0x305444788c51c2b 0x14b4502847b01c6)) (q (w 0x1ae466185630a62 0x251422d849308e6 0x11f2502c0b100da 0x14e422d847b1f76) (w 0x281403685330a6e 0x14e429b8a28982b 0x3852738c0f11987 0x221a70acb250e9a))) (q (q (w 0x385445c4eafa092 0xf841f4864b050e 0x38c24984731ce2 0x3d9e0bc83dc9ce3) (w 0x1d342be818f088a 0x385445f835910ce 0x103c1ef82870526 0x39c423c84f31f6a)) (q (w 0x1ae460a80e31d5e 0x251422d849308e6 0x14e429b85330a56 0x28160588a0500da) (w 0xce42cc824d072d 0x305623e82e30746 0x17c03c8b830425 0x72460a80e302c6)))) (q (q (q (w 0xaec33c82d1001e 0x161c35a88370622 0x73c029827b03fa 0x4dc1bc830d0346) (w 0x116c502888f118a 0x18dc036852b128a 0x49406640b18162 0x1fd42988a288393)) (q (w 0x11ec23e8d2707ce 0x3d1a3fac45b20e6 0x402a502c30503ae 0x14f25c1c3d307a2) (w 0x2e0c60ac8391ee2 0x385622d80e91c16 0x166c1b286d7064d 0x166e15e81b105be))) (q (q (w 0x75c79687110b61 0x89404c90649ce3 0x2074337831f0682 0x166c17080999ce2) (w 0x14e40b883d507c2 0x6ac70a90670a6e 0x1e74705845b057a 0x1c3cb875b0faa)) (q (w 0x3856074875d0efa 0x3a4705845b1829 0x75c3878dcc982b 0x262738c3050606) (w 0x166c1708e71092e 0xf8c60a81ab02e2 0x11e426d8505202a 0x1e74705882f1c2a))))) (q (q (q (q (w 0x1c3cb875b0faa 0x1fd4074875d0efa 0xaf4712907300da 0x2664a280b108b6) (w 0x23f2282c4971409 0x166e74789071ca6 0x23fc1c0861d1e81 0x31042cd890d120a)) (q (w 0xb844f882030c8a 0x8a418f83250c36 0x207433786cd0db2 0x6a218fc85b057a) (w 0x1864739864b0526 0x75c79685b104da 0xf841f48505063e 0x14b47898be708f2))) (q (q (w 0x1e7404c85310a66 0x382c3ad876110b6 0x14ac4a287f501d2 0xaf4712907300da) (w 0x23ca04cc0b108b6 0x19c435687010a3e 0x1d62058c6db0e52 0x2c5c2d8431f8582)) (q (w 0x206c41881d30a7a 0x141640587c7130a 0x16c22cdc7f9074d 0xe9c3f7858503a6) (w 0x1414208859b0f96 0xcec3758e770cde 0xc7c17282e30362 0x349c23d850109fa)))) (w 0x18fc45b08fa 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(17,792726454290980997),(18,792726454291046533),(21,120958896783493),(24,563017029805056045),(54,50779349004306307181355049),(55,2292152472784079615701248995540996),(65,92369178460297),(66,131956429430928),(76,415985334364876313903940149289),(87,76473782453523345652449332),(88,633902378470167538238770430048),(90,8117378109642684366900),(99,155037179535383),(107,1121523314164293729),(110,100067639189659),(111,99517748904069),(123,3099287203109908037636),(129,72543814246061062355009672),(139,73753035303646265017843804),(149,84023517582450822507331602),(178,6409548480758195788527804875112474),(185,155037179830299),(190,8080619758073133826195),(206,999920073891299476),(210,120960776315013),(228,26297162090371741957390355),(242,77078356052853977992577048),(277,220455974060076),(298,999917878961578119),(307,30239925592079),(319,1040455223477985427),(324,1783457341564592145),(327,1010193228048634083570570797104),(332,563000536124137532),(338,1085481871150817420),(355,14757656497436332810258),(372,1148555359906676919),(373,103366241058964),(378,140754468380820),(390,104465886920854),(394,382835107532316694),(399,20771297039972995024830152098602598404),(401,30829748429675369062522886),(406,563017031214342189),(407,1153024870847832212),(409,136904768676053),(410,9076897086833086128283),(417,1157565308946219104),(422,16980091054),(430,1148557009375191221),(437,174830805049398),(439,414377897445457925),(442,17114325164),(455,17114833079),(458,77682782190773638266167432),(490,224306412503116),(503,1216014784571498502),(519,37480869840641306955325488),(523,38387453479846891496267846),(540,563003284902903825),(542,309510702520629221440601767940),(543,1159747648657206751264525863732923117592428548),(551,16980517084),(554,1071984270166769830),(555,99517144965267),(562,14351972260597132320786),(568,981902380739747991),(578,73753035303675407981904021),(580,990910679573102740),(584,9261364524272049627284),(601,999917878962077846),(604,135802303979668),(624,14757823148216879308818),(632,9408852908469007302810),(695,6198574430962116272153),(706,26106183779),(711,1153060609204068533),(714,129757942939812),(722,4501505510174120886311),(730,192970331111500),(734,9408979025203169960124),(736,68725181653069),(763,77380587593332632860598448),(765,633898146676441616215547707565),(768,9003029034199143522468),(811,9445818464106941382829),(827,34088551882774),(836,1022438075987951764),(868,140754200363224),(869,4649007398023202455628),(897,1153060608667254972),(899,382838957635182617),(909,9500764294615695641006561732046626002703617163270),(910,1013431976379195575),(917,1153061708313116862),(918,131401304367238),(929,76473745668184818457526484),(935,9187586568372283572449),(940,342311506039324676),(941,213856219611140),(942,216055242866692),(943,1992356458997280194564),(944,218254266122244),(945,1121526065158439108),(946,213858904293420),(947,222652312633348),(948,3318039),(949,224851335888900),(950,18135842856281025699545094),(952,68726725247027),(953,1819521326512750642),(955,77380661380303427321790617),(956,9408695262138332397718),(957,3186959),(959,16175079607),(960,3318031),(962,3252501),(964,3350805),(966,3252503),(968,139104663568468),(969,3350807),(972,3318043),(973,3350811),(977,77380587516765934992490550),(978,3318049),(979,1783487578738401321),(981,3219749),(982,3252517),(983,3285285),(985,3350821),(986,3186983),(988,3252519),(989,3285287),(991,3350823),(992,216057927548972),(993,213861052039244),(994,217707194990636),(995,216060075294796),(996,222105241501740),(997,224854020571180),(1000,3837314625581896466439),(1001,633901772974231055597194109078),(1003,3219773),(1007,3350845),(1008,55313890842610679671480414),(1013,3350847),(1014,1153060604975915181),(1016,3219781),(1017,3252549),(1019,3318085),(1021,3187015),(1023,3252551),(1024,3285319),(1025,3318087),(1027,222657145061452),(1028,14942268070955837972498),(1029,217709342736460),(1030,14647120165776485146642),(1031,1148539964663128218),(1032,15052948535398095282194),(1033,74357498236005667501957255),(1034,1639378441399410732),(1035,2990417),(1036,140204712902839),(1037,26643054691),(1038,27381252195),(1039,26374619235),(1040,27112816739),(1041,1085491219885859020),(1043,544743793241672071908442947636),(1045,1783494178157273166),(1046,3318109),(1050,3318111),(1051,1040435979809554582),(1053,3285359),(1054,100615582834820),(1055,8560329705973257527462),(1056,8560329705973257527465),(1057,9408695262137929769110),(1059,9002826357370692731013),(1061,77380587606836832189276254),(1064,33854018585810625662386222),(1066,117112149426308),(1067,4169432557562009690129),(1070,17181958359),(1071,140750106321041),(1072,140749770719407),(1073,139103321907345),(1074,1080933187318448182),(1109,572024230469419055),(1157,141295700902008),(1159,463924093772251215),(1160,8855473083358559150134),(1161,1139548160517644476),(1162,127005875413142),(1163,103366241099909),(1164,69827377741886),(1165,51682885672982),(1166,95118830026900),(1167,563009333223923780),(1168,69825297276990),(1169,108313439240333),(1170,382838957366747161),(1171,134152566751380),(1172,113260906021007),(1173,1071984270166614182),(1174,391843406298685460),(1175,1153060609002791125),(1176,572017629976780822),(1177,15101321420),(1178,51682885394454),(1179,117107988676740),(1180,1121531010141839510),(1181,1148557009039925461),(1182,50583374045204),(1183,9408839395470833500310),(1184,2231322579063310783879495375011844),(1185,10268893316),(1186,756661917842055193),(1187,1067469668241768532),(1188,141303955292256),(1189,1139548161390117045),(1190,1564844),(1191,136903761535060),(1192,136903761535072),(1193,119307280253024),(1194,119305065463832),(1195,1148557009576755388),(1196,141303955308668),(1197,140204712886453),(1198,51682885673030),(1199,9445854497302006997205),(1200,9408979012007419617453),(1201,4464621033075656753200),(1202,119307280056406),(1203,140200014823574),(1204,140200014921878),(1205,968378385771675798),(1206,1139547611433017560),(1207,1108009217821393049),(1208,572017632124526614),(1209,69824827482127),(1210,9445881522748867313852),(1211,9334908288592877338778),(1212,117110136520878),(1213,3172948079714691497988),(1214,12483698857),(1215,30240126828564),(1216,136905774579798),(1217,1153060609002799292),(1218,3320765255823988736044),(1219,16711950551),(1220,1153058410180837559),(1221,134153036538003),(1222,1098995419684708499),(1223,1153054008510218409),(1224,77380661380311127191584943),(1225,141304223744096),(1226,1153060609606779061),(1227,17181958320),(1228,9445872513900343959613),(1229,1148522370866495638),(1230,855784545856962695),(1231,12282306695),(1232,140202833264782),(1233,9408978987815210918053),(1234,77380587606836832189685934),(1235,1108020210789826710),(1236,1139529467276443796),(1237,121510666346702),(1238,14832804046),(1239,105015844151461),(1240,16980517069),(1241,47834460618772),(1242,119307280253014),(1243,139100503318676),(1244,855784546259771542),(1245,140200551833772),(1246,9076770979995400429718),(1247,139104395690153),(1248,69825498669118),(1249,116010759012502),(1250,9445872508952140120240),(1251,9261089781600605954142),(1252,382843355748802585),(1253,140204444647640),(1254,572019281996005438),(1255,9445881518900375175358),(1256,1153061708514123945),(1257,77380587593332631719485609),(1258,1044931332160143496),(1259,118759403757704),(1260,17181941936),(1261,121504424476732),(1262,69827377725500),(1263,136905708339416),(1264,12617900199),(1265,118757524570245),(1266,1135039063399112876),(1267,76775054650753708889129102),(1268,45633759518740),(1269,572010484829143110),(1270,9371909852130196578344),(1271,105007051849766),(1272,34088551882790),(1273,9445881522749001547998),(1274,104463134875671),(1275,3320765255821304053764),(1276,2140029502323630850052),(1277,76171329727821077353693380),(1278,76171182140357687318487176),(1279,5152356035465265054677792481231003),(1280,139100905971886),(1281,12819292332),(1283,91812912316438),(1284,76171182117836391251017861),(1285,32989040255012),(1286,134152566751385),(1287,572010484829167686),(1288,108308070047826),(1289,140202498285778),(1290,16980336855),(1291,1139538264241840292),(1292,134152566751405),(1293,414377898519330841),(1294,130300517498972),(1295,130300651741276),(1296,75566866777478066511241399),(1297,75566940623001156706558099),(1298,135252212596886),(1299,12752126013),(1300,405366852517666820),(1301,1107986125593870486),(1302,100617327853740),(1303,139100503318661),(1304,69827377856604),(1305,76473634987712128990462130),(1306,69822679752751),(1307,572025878663045180),(1308,90713266470932),(1309,1153058410180968679),(1310,17181843639),(1311,936845491127328910),(1312,140754200477928),(1313,1121500773102297238),(1314,140204578291884),(1315,4685909891719534927897),(1316,30240126844950),(1317,1564861),(1318,2097328),(1319,508960090515308561),(1320,1153058410315186357),(1321,140750106255527),(1322,414377898519330836),(1323,3837386668333064380454),(1324,122058542899350),(1325,9003056067342384013476),(1326,9408961004756541432034),(1327,855780694613246044),(1328,184665178586136593),(1329,977398777084911701),(1330,8892402627796626964589),(1331,83015275585556),(1332,563017029805252677),(1333,4132561614353581309996),(1334,1098981675319574661),(1335,563009333223923732),(1336,1098981675453816996),(1337,508960090381090833),(1338,572010485164728352),(1339,99517815898244),(1340,9002984003701568995476),(1341,1040433780048076967),(1342,120958897053836),(1343,382836208453320729),(1344,104466222489745),(1345,127004800630824),(1346,1098981675453817005),(1347,14295687315),(1348,130306356584580),(1349,563000534983155732),(1350,32989040254996),(1351,12685058222),(1352,68725651431484),(1353,563003285440069692),(1354,126455112474729),(1355,9003056067342383816868),(1356,623994324093810174514926264453),(1357,382843355278901268),(1358,1098977826827509908),(1359,382835108740366361),(1360,1139547611298857191),(1361,139104933036264),(1362,8707709976289488437393),(1363,79172421296209),(1364,1121500773102272665),(1365,990895282047819909),(1366,3579096240098713477140),(1367,9335178535359059820717),(1368,9445818464106941358256),(1369,1139538264241578148),(1370,69825297104947),(1371,122058542596243),(1372,12617965744),(1373,391858252256043033),(1374,609126650398519927660924878935),(1375,4612122915425703338009),(1376,391859901523484697),(1377,563003286044188704),(1378,9408965512754617868478),(1379,247720521641435143),(1380,1765445692438265902),(1381,33551012250551835888664630),(1382,1153061709319823535),(1383,238708374114467845),(1384,9002984002601855197205),(1385,120958896734355),(1386,69823731201487537983512728),(1387,7969682571953065836582),(1388,391851654179504153),(1389,1044959372659425413),(1390,1121531562716471449),(1391,495453140528291910),(1392,1139529467276443801),(1393,120960977436820),(1394,81919790981202),(1395,4058752127208035762198),(1396,140750240522385),(1397,633901773896676369313228562610),(1398,140204713025727),(1399,140754602655889),(1400,3136320334185749331972),(1401,34156139369251540314693640),(1402,69826371084375),(1403,936845491261546632),(1404,572024230469492830),(1405,1153058410315129045),(1406,1121530463808970977),(1407,136904701427878),(1408,77077544414117043620905126),(1409,9445813961054250926224),(1410,631425893596645541858207662134),(1411,118209782145156),(1412,1148541612856877204),(1413,79167588868105),(1414,140754200461543),(1415,1548462),(1416,1153061709118619873),(1417,1107994922022486151),(1418,1144046262788087982),(1420,3837386685925653004295),(1421,140754200477912),(1422,1071984270166646959),(1423,4058752127206894788649),(1424,4685981958109665878057),(1425,17114734773),(1426,17181368496),(1427,69827377872990),(1428,17181843644),(1429,9445818456959042117839),(1430,1153045214363582679),(1431,609136019573621941037767655577),(1432,73753072152125359902728340),(1433,1107986125593821207),(1434,118757524684933),(1435,16711999704),(1436,1153056756819443887),(1437,17181352081),(1438,17181409425),(1439,1130537659506532500),(1440,16711999713),(1441,140753663131831),(1442,9335178538109449806012),(1443,31131979875570177766735876),(1444,1126004373065261239),(1445,140200014921894),(1446,103366240837765),(1447,120958897053844),(1448,126451958226985),(1449,1153060609606951100),(1450,8855473099851636269140),(1451,9076843046387410083975),(1452,572025879736934494),(1453,124807187701924),(1454,124806717800596),(1455,77380661420849018577494191),(1456,17114603703),(1457,17180385341),(1458,140753663090869),(1459,140753663074477),(1460,9372026932528314458153),(1461,16712081624),(1462,999903582626168977),(1463,1108016912255041711),(1464,1040435979809628310),(1465,980486899120903332527761449013),(1466,4685981960860727042096),(1467,9408965512753543889007),(1468,122058073038998),(1469,140749770711190),(1470,42041784819391696973237511897744130128),(1471,140200014946454),(1472,1148553161084879025),(1473,1837520880877084676),(1474,792725353370058887),(1475,131951059410985),(1476,17181311148),(1477,9003002018649968648388),(1478,1139534415213011092),(1479,9445881522749001416894),(1480,12483698833),(1481,1108016365787996358),(1482,1112507869511753861),(1483,12282282134),(1484,140754200232119),(1485,118759537975444),(1486,69827377872958),(1487,77380661402831873436532908),(1488,37783101318059662709923844),(1489,131949516365865),(1490,9408920441018511130678),(1491,1130537662727880868),(1492,1134976383652200502),(1493,1787959290313760772),(1494,12617908287),(1495,1837530776884428881),(1496,12147925126),(1497,9261373529272213880982),(1498,1126004373065261237),(1499,14429888659),(1500,1116994974048518160),(1501,212944427136656475319624056836),(1502,3173083187703512612868),(1503,2287643990609495269397),(1504,4575283472122610548780),(1505,490942942623146004),(1506,34088551628819),(1507,34088551653395),(1508,135254360121522),(1509,14429905077),(1510,53332421550148),(1511,572010485097603104),(1512,5963285945831363328468749115490310),(1513,1153061709319692478),(1514,17114833111),(1515,12818825270),(1516,1148540514956067020),(1517,999917327528108167),(1518,4685972947613352853567),(1519,468430992672219143),(1520,3837386691973973729321),(1521,9003002018649834406069),(1522,1139529467276443829),(1523,1837521980522930254),(1524,14967038156),(1525,247725470047715335),(1526,1148557009710989502),(1527,121501739794452),(1528,140754602655920),(1529,5608377720136916172824),(1530,792728651904909447),(1531,508960090381459488),(1532,4685981960860727042128),(1533,274751466596843564),(1534,4612172457768168833068),(1535,76171477301769266433286320),(1536,567488191557648428),(1537,567488191758975020),(1538,140750106263615),(1539,549493036112371767),(1540,972895730905170070),(1541,68725651243067),(1542,9408965508355497582782),(1543,14429642884),(1544,69827176046639),(1545,69825297096763),(1547,140203907317936),(1548,167679415926828),(1549,4132331908230449299472),(1550,3542180230654153293840),(1551,1098981675453816980),(1552,1153061709319749815),(1553,3837386676580274069545),(1554,30239858483222),(1555,247725470584791078),(1556,68725651152941),(1557,382828510462550021),(1558,3837386691975785865248),(1559,1135029716073300092),(1560,1432213958991274030),(1561,77380661380308928101482672),(1562,139100503318692),(1563,1157525168114761782),(1564,2515249074903823188992562502352900),(1565,96114288681857373186736174),(1566,140203907670214),(1567,69825297104955),(1568,141295700902000),(1569,9003002018100078477460),(1570,572024229395554336),(1571,9002898420463094104198),(1572,468396903785209861),(1573,2029367050631890780169),(1574,9003002017000365523125),(1575,990910129817288885),(1576,468400752277233669),(1577,972895723387936791),(1578,9076798002144061317270),(1579,572024229395554366),(1580,69826370846779),(1581,1085481321462112396),(1582,1085494518219399313),(1583,83572547723273),(1584,1153054008510218413),(1585,1148553161084747964),(1586,15053047628335000698926),(1587,76473450268042321884119185),(1588,68725584339004),(1589,74357830281905344559374511),(1590,103912372674652),(1591,8191327264458147291268),(1592,9076798001594171441302),(1593,50583642480708),(1594,16980353230),(1595,1148553161084747948),(1596,14295687349),(1597,1153054008510218385),(1598,936845489248256133),(1599,1153060609002537147),(1600,1824027674583752780),(1601,1783495277937418316),(1602,1004420928631717972),(1603,1121517267924459668),(1604,14967038078),(1605,140202162446514),(1606,8523395679932774531204),(1607,77078245480477032680317118),(1608,16174760113),(1609,9076798001593969074199),(1610,9297978721614351212598),(1611,12148048020),(1612,17181351952),(1613,120409140920460),(1614,609136625549358428175966994566),(1615,633902378359595187678180262094),(1616,140202162446517),(1617,990904630581035153),(1618,1144046262788169902),(1619,1468220762757849127),(1620,200665972908036),(1621,4132561606656395673604),(1622,277331515423093440838376136765),(1623,463901001544548359),(1624,2089231806845254059076751080964100),(1625,42374132388109497791028127430919815206),(1626,131407076188294),(1627,1153058410180829337),(1628,9187451443338951557268),(1629,139103321890964),(1630,9335065929974743072916),(1631,633901773527633376708029382800),(1632,140754468397206),(1633,4685900884520682954756),(1634,16980517047),(1635,140203907670193),(1636,126457663250569),(1637,131404995559591),(1638,1148557009711120574),(1639,855780146803818641),(1640,139104933036248),(1641,990895282383323269),(1642,17114800344),(1643,4169450606599229276177),(1644,12148162713),(1645,609136020532996765652402487430),(1646,9187514495383337353363),(1647,118757524570247),(1648,104466155225230),(1649,8855513613009849483408),(1650,140754602655916),(1651,131406002446470),(1652,118757524668551),(1653,9003056050848098713748),(1654,631423777164660390964994629766),(1655,9372085499664435429400),(1656,104466222522513),(1657,12752126125),(1658,103366241132692),(1659,9003096603038974386349),(1660,626471412470925673997687627924),(1661,9187550532977523703905),(1662,1099008067021627556),(1663,84122707042437),(1664,136905037242564),(1665,9076770979996407218326),(1666,1121523314097315975),(1667,74357424264358147099312296),(1668,2097297),(1669,17114833109),(1670,617050326775963686),(1671,136905171460193),(1672,414377900465627161),(1673,572019281391935567),(1674,17181958366),(1675,9445881505702342967468),(1676,12148162693),(1677,104466222629009),(1678,1148555360644874430),(1679,9445872506202488479932),(1680,999903582089298055),(1681,12282405037),(1682,563003285842878496),(1683,52232909922324),(1684,161083554308100),(1685,1126036811544150194),(1686,1121520017173348505),(1687,9003002018649834406021),(1688,9187469459386929922181),(1689,118758598451333),(1690,1153060609606975708),(1691,990909030104211590),(1692,549493036112338997),(1693,120958427021465),(1694,1076482369484349590),(1695,9445881505702812704918),(1696,990910679573217428),(1697,9335151503864080212132),(1698,103366241099924),(1699,9445881521099398504670),(1700,441397847553171511),(1701,1153060609606951132),(1702,9445881514501254799550),(1703,9445881516150522241214),(1704,77379554490087314904563862),(1705,8523368657784919343254),(1706,1067452079008948356),(1707,16980476129),(1708,140754468872361),(1709,140754603090089),(1710,118757524668439),(1711,77078097838972647616594086),(1712,140754468946140),(1713,16980385968),(1714,1153061708313141438),(1715,1153061708312993982),(1716,1153061708514320574),(1717,17114833069),(1718,1787953244006555652),(1719,9335065929974743187604),(1720,9335178535359059959996),(1721,140754200232105),(1722,9076770979996205965462),(1723,1121518367436087446),(1724,761192459732680849),(1725,9002984002601856114836),(1726,136904768757913),(1727,17180385329),(1728,9445854496203099398360),(1729,140754200355032),(1730,9076798002144061571207),(1731,999917878962151559),(1732,1121518367436087431),(1733,5152341178370962201361577613508743),(1734,9076838537839242788999),(1735,8744680027829260558468),(1736,17181909223),(1737,999903581149708423),(1738,1121499673456427156),(1739,81917643235378),(1740,508960090515251217),(1741,74357129229057803783684231),(1742,139102651064473),(1743,12617908396),(1744,139100369002644),(1745,114905475432540),(1746,999912929481638023),(1747,1130525566757953671),(1748,84122572750983),(1749,572025879736934462),(1750,12148088980),(1751,12148088853),(1752,120958427021460),(1753,9445818463007429755049),(1754,9003002018649833898131),(1755,138554573168781),(1756,1099005867930976420),(1757,1135039063399170237),(1758,9187586568371612352681),(1759,77682819084261787967070377),(1760,1153061709319905468),(1761,1085480221950484616),(1762,1153060609002799285),(1763,77380144848956864620781744),(1764,103913848496181),(1765,12148088985),(1766,1837535725022232626),(1767,563003285440184388),(1768,1108005919353659542),(1769,391859898503315476),(1770,74357424381469331744301206),(1771,84122706968597),(1772,1906761930002791852081350944415765),(1773,7932955736241568268438),(1774,752176461297090601),(1775,9335065929974743187652),(1776,1040432131183288470),(1777,118761551241366),(1778,98410317651988),(1779,3837386660635610390535),(1780,3210116305033915269145),(1781,423386197419933718),(1782,1148555356550946997),(1783,10268876934),(1784,1144046262788145329),(1785,12550840489),(1786,1040435979809603750),(1787,47834460635158),(1788,9408911461862038323398),(1789,71939646596776409890603142),(1790,1837528577726980174),(1791,38386715538020300621275180),(1792,423386199433338905),(1793,887308094182588581),(1794,127006882062505),(1795,17114603735),(1796,139104396083420),(1797,1842018980395655174),(1798,423386197889835033),(1799,1837524728295251974),(1800,77380587633871626241040558),(1801,2535603286540910613948541442342918),(1803,74961665921338909469622420),(1804,230282539526668469289428901894),(1805,140754468831459),(1806,1764713253186827332293595865694212),(1807,563000534513369133),(1808,131957436235919),(1809,1153059509826412719),(1810,391858251249369095),(1811,1468229559052197894),(1812,572010484829167638),(1813,139100503318697),(1814,134152700993689),(1815,139100503318681),(1816,631424986976139899957829845014),(1817,184665178586120209),(1818,1153058410180567209),(1819,1139538264241643693),(1820,4612176961917619044372),(1821,1148557009375518903),(1822,468412297619251205),(1823,12752224305),(1824,136904701567129),(1825,1153061705090981983),(1826,631423777755100336306609701014),(1827,140200551882933),(1828,4686036006804967399511),(1829,572025879535558743),(1830,140204444549301),(1831,563003285574426644),(1832,110016861820450414577287212),(1833,140204712976606),(1834,117110136447129),(1835,623995533130310265679107096712),(1836,178126320082948),(1837,609136625549358436973200851078),(1838,824251650810216583),(1839,6641395388264651079732),(1840,4990047236500344315675665480597638),(1841,8523359645637123842215),(1842,175378145067084),(1843,140204444663977),(1844,1107989974488637606),(1845,1121530462130856105),(1846,1139548160853287132),(1847,17181941950),(1848,1010197458956893768208167018518),(1849,508960089911697440),(1850,1148557009979580604),(1851,15952622436367634313726001083280932868),(1852,9445881522748867125436),(1853,9261364524271848161428),(1854,9408979023553701068989),(1855,1153060609002741948),(1856,1153045214430691535),(1857,4685909891720273322016),(1858,4612122914324513988628),(1859,972870438513442949),(1860,9445872513900345131213),(1861,121510263562405),(1862,7305658333200229924999),(1864,17114300592),(1865,1085491219885859022),(1866,9408979023553500029150),(1867,1153058410180968631),(1868,463901001544704022),(1869,1153060606586691772),(1870,47833453633555),(1871,633900261816965561004399952024),(1872,33539064520742),(1873,391843405828882440),(1874,9297726534876007923736),(1875,423386199231766547),(1876,8560113501852780404871),(1877,118207768879236),(1878,4649011904371877331020),(1880,309510702520629230236694790148),(1881,47832447107091),(1882,563017029335531597),(1883,13503584176538181550119),(1884,1918569481602930360324),(1885,1315079681783144452),(1886,972895729159970963),(1887,1013427024415490181),(1888,77078245480481981489201327),(1889,131947905556497),(1890,1148557009912447198),(1891,563003286044188752),(1892,3209981195393813356548),(1893,9408852905719624155286),(1894,1153054010859307213),(1895,53332421533776),(1896,508963937866604583),(1897,1148544910854865065),(1898,307043285955930541509908742220),(1899,38386900045993434027507756),(1900,140204712927415),(1901,53332622811168),(1902,8560113505701406646407),(1903,30829305680793252013326340),(1904,191870819483724),(1905,74357719601440899416244374),(1906,1108016365720494249),(1907,885524789128048197636),(1908,1623493642813708484612),(1909,9445854496202494558262),(1910,132506252427473),(1911,572017632325853246),(1912,77380661434359819540201662),(1913,122610379243724),(1914,4095636590559383044100),(1915,17114833087),(1916,495453140528029734),(1917,4058752127205888016406),(1918,4058752127205888040982),(1919,572013781216305199),(1920,9445746396616157954201),(1921,130306893258900),(1922,968389931113570457),(1923,3542193746401240399948),(1924,18135842874295424141901830),(1925,314474552341826793549437788213),(1926,4686022496006420889679),(1927,8560329705974398263431),(1928,1918569482702643314692),(1929,1783478785128718412),(1930,13503521126143398363185),(1931,77078245480485829779841196),(1932,9187334333253415149718),(1933,391847256133115929),(1934,130857387352233),(1935,572025878663061566),(1936,117661570228361),(1937,9076883582632683389094),(1938,3763541157889266212870),(1939,459421593857802316),(1940,609138438938087858917432672390),(1941,16577372313),(1942,463904850171043881),(1943,118757524684947),(1944,382835107062530056),(1945,309519165997544756920166334510),(1946,463901001746030614),(1947,3800421122591875735577),(1948,972895727280881811),(1949,3837386668332997222408),(1950,4685972946511357853718),(1951,562982392705753108),(1952,9445881521099197178046),(1953,423386197419933721),(1954,3837138962656239230993),(1955,3763487110841554223108),(1956,4827785482278566801817606686490711),(1957,116561924366485),(1958,3210048751038498021398),(1959,73753182904654541010337960),(1960,549493036447842323),(1961,1787996129121157170),(1962,4685914399718014181426),(1963,470462552856782844539892301843),(1964,423386199232012307),(1965,1148557009174192318),(1966,9187491977934352736390),(1967,9335065929974877429893),(1968,118207768854664),(1969,118210252169382),(1970,1108020211259728038),(1971,13826097307),(1972,68726725238869),(1973,968378385771577497),(1974,135802303979684),(1975,463904850170945558),(1977,126457663250599),(1978,279808000370424894123485380652),(1979,69827377856572),(1980,609133602681357503401523060756),(1982,14429905062),(1983,65289926976209045049811054),(1984,1040453574210543769),(1985,972861642219069575),(1986,851249055224209428),(1987,126457663250575),(1988,2089231806845364757556692634509333),(1989,17531453733450004876681220),(1990,563003286044237904),(1991,222852783928994738480156295172),(1992,68723436593188),(1993,572024229798355023),(1994,200664764760108),(1995,123707206271102),(1996,3837206520499544596488),(1997,143617668984422448746939432964),(1998,3800452665381587591190),(1999,68726725271643),(2000,3468402264857574121497),(2001,15053106176229332729888),(2002,1842020078028251140),(2003,1148555359906676951),(2004,68726724976693),(2005,309517654139239919536151314476),(2006,140204712640700),(2007,27203708975711765798461486),(2008,453124442311629951161336578135),(2009,55313042229327946379411543),(2010,4575224926977527496780),(2011,314474250221097398578958753868),(2012,698235057715145910666859528210),(2013,4575224926977527496773),(2014,391843405828792327),(2015,626472621544323758562007515284),(2016,633900261816965557705730359389),(2018,8117382640730236747872),(2019,4612235519711716900941),(2020,1010196855158192875277879296077),(2021,4685981958661636407334),(2022,563017029469773901),(2023,990900232534524037),(2024,5030592243528567699607638325780565),(2025,554003234286264358),(2026,4685981958661636603942),(2027,558479892791279660),(2028,463918594066292755),(2029,15052980065543490486348),(2030,14647106637931078631428),(2031,2140029502325107499012),(2032,468430991934283783),(2033,468430992672546863),(2035,563017030140862524),(2036,761192459732680837),(2037,4169432579004164341805),(2038,105014568083509),(2039,14647097629632178044934),(2040,391835709247488007),(2041,558479892791304238),(2042,98531291680769657035685929),(2043,508963938873499696),(2044,28413151353713248478363669),(2046,4095636601008636354566),(2047,427889798859579414),(2048,15089828495700107870212),(2049,9408979023552627589310),(2051,123616465476733266517180420),(2052,4612194982365590298672),(2053,15052971052846073610244),(2054,31435871731119442756968455),(2055,441403896880578610),(2056,572025878461669447),(2057,572025877991931983),(2058,1567320846489067599),(2059,98531217857769513719308294),(2060,14757962765303624187982),(2061,5131994378048815085822415953584182),(2063,9297974247153862492214),(2064,727940178934492589958258294790),(2065,139103321890992),(2066,9408978988365301678134),(2067,7010609481916931670024),(2068,7010587006259187466388),(2069,2089213),(2070,184661330094096391),(2072,1139510221459947574),(2073,88255421988844984502124548),(2074,698235057715145910666859528215),(2075,15053115190025522962517),(2076,4501505510174121058354),(2077,1432205708627492918),(2078,137997233012830),(2080,309519165960714326864380198953),(2081,9335061428571990900832),(2082,139100503318704),(2083,6612379995671306050116424070217734),(2084,76473708689117831549845656),(2085,1134998375629815862),(2086,98961750958101),(2087,25691666153874806527926278),(2088,9500853508487851755403542096947454462464077398022),(2091,1837538475210555468),(2092,15053115172981817532478),(2093,17282053177007426723718187985863229444),(2094,26296940792496000803586052),(2095,17181409463),(2096,3136315798696392441860),(2097,167847792802907513046433987859752513623760760409859061509169135620),(2100,69825297080375),(2101,2576009637333004807194080471728132),(2102,1992356458997481521156),(2103,3837170491702525632548),(2105,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fcc42687a71ca1 0x10410983a70fee 0x28a4205849d0076 0x6c433382bf05b2) (w 0x1fdc41042d98fa2 0x104402085b1074e 0x39dc514866f093a 0xc7c16c82e30dd6)) (q (w 0x349c23d850109fa 0x414216cc45b08fa 0xafc19e825f0e36 0xb9c10882150cd6) (w 0x40d9801705ca 0x11f4693850105b2 0x1d6212fc45b08f6 0x199c23b86f507d2))) (q (q (w 0x116c16e87d105b6 0x3ffa16cc0e901e2 0x1f443b0882b0ebe 0xc7e07480f108b6) (w 0x116c16e82d908f2 0x187479142d984be 0x1ca2282c6ad0b0e 0x3d1a2cdc6b106f6)) (q (w 0x127416f833b20c6 0xf3c1e8875f087a 0x382c3fc9037074e 0x116c16c80e901e2) (w 0x1ab4460443d84be 0x18665eb859b0e52 0x1b4c3d385ed0ded 0x1fcc2c2884d0cde)))) (q (q (q (w 0x16c41d387ef0fee 0x127401d80410426 0x3c4756840b0822 0x1f4416f81b108ee) (w 0x2774634829908b6 0x11dc21e87d105be 0x26412f845b05b2 0x28a214cc94500da)) (q (w 0x14c429686f707d2 0x10f43e882df0532 0x26412f80f108ee 0xa6622d894500da) (w 0x4a620581290939 0x382c00383d50f1e 0x10f607480f108b6 0x19162f6881b1091))) (q (q (w 0x17b40ec83bb1f95 0x1b3c33786f11036 0x1f1c42688310a7a 0x13f422d882b100e) (w 0x1bc236cc50109b6 0x166a322c66f0c8a 0x186237ac8bf0e7e 0x191436686f50e7a)) (q (w 0xdac7dc461990ca 0x206c3f287950f8a 0x190414586e90cde 0x235c10985b10c32) (w 0x14e424e803b0082 0x1b6420584070822 0xc7c0d882df087a 0x11e427e84db0a02))))) (q (q (q (q (w 0x97c07482d90532 0x264036852b128a 0x417424e425f88b6 0xb8c27e85011cee) (w 0x41cc23d847d1a4e 0xa6622d82bd1c4a 0x7444f88261087d 0xaf40d880891c3a)) (q (w 0xb82044c75b0eea 0x19bc36980890dd6 0x10440d58b1f103a 0x20ac20584070826) (w 0x1d8470584fd0a02 0xa64074875b0f3a 0x41cc22d82bd1c4a 0x382c8398b828113))) (q (q (w 0x116c15e8e250532 0xa2483787c88357 0x1bdc0d482df0676 0xf841f485751c3e) (w 0x20e415e83d50a7a 0xb641e783a685b3 0x1e7404484790356 0x1d9c3b087f9206e)) (q (w 0xa640748e0b0eb6 0x41cc04c806d128a 0x97c22d82bd1c4a 0x26674f88868113) (w 0x23e445f8c35115d 0x23e44c987a28357 0x97e29585310a72 0xa6638586070ee5)))) (q (q (q (w 0x40ca16cc7f70f61 0x127401d80411a52 0x28a418fc0010816 0x3eec23d436b8002) (w 0x1b422d847d1a4e 0x16c40e78826887b 0x397c75281192036 0x102c2088539093a)) (q (w 0x116c23d84f3087a 0x10f6044806d128a 0x1ac476a838b16ed 0x22dc45380b50db6) (w 0x33bc58281e4816b 0x159427d80b50d3a 0x14ac22d847b09e6 0x14cc752852d0a62))) (q (q (w 0x2240368945087a 0x79600e8a28816b 0x22a221ec6830b21 0x22446a80e32062) (w 0x2064453443f816a 0x14cc2958619916e 0x1b665d2888a8c8b 0x231c5eb83531f59)) (q (w 0x14cc0718645136e 0x2d421f85331d4a 0x2d6044806d128a 0x10fe356862b1d29) (w 0x1c046a588fd1402 0x23d2322c69d0db6 0x1b6c1a186451a96 0x1bae2e785908c8b)))))) (q (q (q (q (q (w 0x240448385870be2 0x15f2322c69d0c8a 0x4945e246f58892 0x2cf42fe84528e37) (w 0x410c1a9857d0e06 0x104458f86450c6e 0x264c75684030816 0x3d5438d44538a56)) (q (w 0xbf424e4645858a 0x7c00b82110782 0x2084322866f0ed6 0x8423b9c53908b6) (w 0x3acc3b5801f002e 0x1d2c6b188f48eeb 0xa1c148877d932a 0x3b5c00f8017042a))) (q (q (w 0x191436686d70ed6 0x7440eb88210ee6 0x1f1c1ea87fd0eea 0x14e422d836b100e) (w 0x13cc69388a908a6 0x11ec23e83e70746 0x9d4547445388b6 0x3f141c089a10736)) (q (w 0x102c24e81190e82 0x1e3e47c890d1d5a 0xf9c22988b51f6e 0x11ec23e8d2709e6) (w 0x1414459445388b6 0x3d1a3f9c8b71162 0x264c17a47f5803a 0x209e584839a8fef)))) (q (q (q (w 0x754424c03f2065 0x754424849c909b 0x21263d5875d024e 0xf02432c5ff0399) (w 0x1dd43fd8a0183ae 0xe9c3d987ef109a 0x1caa502c3d12016 0x16bc302866b13de)) (q (w 0x1272582c1d7163e 0x73c2824b179d92 0x20c4502853c9707 0x22c25d2c45b1092) (w 0x2e3c05886ad06be 0x1fde3fb88b68163 0x2e9438d83630161 0x1fdc4c9801d0a56))) (q (q (w 0x281480c4ba581c6 0x75c1dd8eb3000e 0x116c58b801d174a 0x30c3ac4ba5803a) (w 0xf3c205831f093a 0x2e9600e845b174a 0x306a375c5870dd5 0x1eb46128289046e)) (q (w 0x1f444268ff50586 0x21243fe87f51c4a 0xf02144c01d08b6 0x1432288211006) (w 0x14e422d8289178b 0x1eb43d34c15892e 0x38944268ff50586 0x21243fa8cef8ffa))))) (q (q (q (q (w 0x190a3fac01d08b6 0x1f143d388070bd6 0x1c441b288211036 0x3acc38d864503a2) (w 0x14dc22d8c150fea 0x17ae2298ba50a72 0x264c29583810161 0x1b422980e30fee)) (q (w 0x80404486e7016a 0x1fac579836c8163 0xf8c41c82c30026 0xc1c1828eb907da) (w 0x102c24b8ead0a7a 0x75c5828eb31632 0x13cc26d80af0162 0x1fdc5d286db08f2))) (q (q (w 0x38c295845b1326 0x22437380b508a6 0x2be100856f00da 0x31c3ef81650f95) (w 0xa643378799103a 0x2c632082910e16 0xbf40588b3f0ef9 0x84414381d105fe)) (q (w 0xf8c009801b18a2 0x3ed4764835f07da 0x38c24e88a90d3a 0x14e429b808908a6) (w 0x11e4279806d015e 0x116c10086e7016a 0x207c36b8c068163 0xa443fe88030f92)))) (q (q (q (w 0x462883c1184a 0x21246778f46818f 0xbe449840c7818e 0x216436686170cde) (w 0x1ff4401877d103e 0xf041088287184a 0x4009801b18a2 0x309411b87c482cb)) (q (w 0x21347fa82c30f5a 0x3d1c3fe8e250fa2 0x14e406381651092 0x116c23c84f3015e) (w 0x2d422980b1092e 0x80403680890dce 0x2d40578539178a 0x1b4058845b0dce))) (q (q (w 0x80404488a90402 0x742f58b16815f 0x2d4229845b015e 0x80403686e70112) (w 0x2c66248eb8815f 0x31e0eb8eb31632 0x2240368453015e 0x80437380b50ade)) (q (w 0x22400e8eb8815f 0xa220b2c2010ade 0x594093849d0fea 0x1b9c05a808908b6) (w 0x80403680af0a62 0x22dc72988b082cb 0x17ae618866e8513 0x1ff4402881f0fd6))))))) (q (q (q (q (q (q (w 0x1c6c24e81d10782 0x1409280c51d66 0x1b9c05a845b02ca 0x1b405785330a62) (w 0x2c6475c41658402 0x75c044856f1d66 0x80437380b5003a 0x3714483416582ca)) (q (w 0x1b9c76a895b1882 0x3acc62480f28e17 0x3adc38582888efb 0x1e0c3be870b83ae) (w 0x13ec40387c310b2 0x59423c84f30aca 0x14ac2b7808908b6 0x14cc29886e7016a))) (q (q (w 0x80403680af0a5a 0x2164385877482cb 0x13ec403836b17ce 0x11ec23e84f30aca) (w 0x14ac044845b02ca 0x14cc29886e7016a 0x80403680af0a5a 0x3142f5871a815f)) (q (w 0x743ba876b03a2 0x206c1b581658fd6 0x14cc29883d51e26 0x383c24e45eb8a5a) (w 0x198c7128ec902ca 0x116c46a8fcd0cce 0x14cc29880af0112 0x17ac00e820100da)))) (q (q (q (w 0x804044806d08b6 0x30a411e8bd08bd7 0x1f5c3df833f044a 0x12741e087fd100a) (w 0x1ebc0db470b9e22 0x1f44079823d0f0e 0x1bdc369870b000a 0x2d40f283e91f9a)) (q (w 0x2242b7845b0bd6 0x804036852d0a62 0x1b622f5c01d08ee 0x9040db46d99646) (w 0x241475b8ed48e17 0x1e2463188590efa 0x13ec5f38351100e 0x243435684790aca))) (q (q (w 0x373c05a88b511fe 0x14c4299852d0bd6 0x14ac2b7808908b6 0x17ae057820100da) (w 0x1614337831d058d 0x31a438587a90f5e 0x2d40f284e31f3e 0xc7c3e88005003a)) (q (w 0x116c100806d0112 0x1fbc2c2866e858f 0x138c75883a7018a 0x2d4036845b03ca) (w 0xc7e163801d0402 0xb1c18f906d1ffd 0x8042b7801d00da 0xec81942c788b6))))) (q (q (q (q (w 0x3fd418fc49d0082 0x1272385c7d11d76 0x2004385906d0782 0x14f441888330f56) (w 0xf3c1e883e91462 0x1b42b7845b058e 0x11dc10080b50112 0xc7a163c5eb003a)) (q (w 0x1e1c3e187af0816 0x1400080f30f06 0x12742058f24863f 0x1da409447bfa0da) (w 0x40843db87bd0f8e 0x1efc00180130036 0x11e426d8501063e 0x22422d80b5058e))) (q (q (w 0x4a6100806d0ade 0x49c1b58a050939 0x804044806d08b6 0xdb418d86f2858f) (w 0x138c337881d0fd6 0x9146ff431f9d5a 0xc7c29b89dd1462 0x314759871b03a2)) (q (w 0x127420582c71d72 0x224036845b1d92 0x4a42f582010ade 0x2a3a062c01d08ee) (w 0xe04395839b0c56 0x206c32242c78e82 0xdac1ea880b0ed6 0xb1c48685370a72)))) (q (q (q (w 0x31445a88ff11f2 0x1b4295808908b6 0x4a42f580af0402 0x1c2c0b240c5803a) (w 0x20e43d5881f1002 0x7429e88311066 0xc7e097800e82cb 0xfa40b28a3111a9)) (q (w 0x116c06283cf07a2 0x2bc100808900da 0x31623b81290bd6 0x596479850511e9) (w 0x209c1cf8277151d 0xb1c486470b8e82 0x140445a88ff11f2 0xb1e26d852b1d5a))) (q (q (w 0x3b5c38a82911e29 0x3ae416182f918a2 0x74442c86450cde 0x1df4403881b03aa) (w 0x1b3c280882b0f12 0x15bc044845b206e 0x1916100806d09b6 0x116c23c84db1f69)) (q (w 0x367a3b4c20100da 0xb412880951722 0x34ec0c982eb02ee 0x1da41ef88b506a2) (w 0x15bc1638645111e 0x2bc100808900da 0x11e427985eb01c6 0xb622d8129018a)))))) (q (q (q (q (q (w 0x59646b8f9702c9 0x20743cd90350f95 0x190437486ed0cde 0x5943f942518522) (w 0x74417e82ff04a2 0x31446248287039e 0x136c2f580891d92 0x31429c841108f2)) (q (w 0xb4205849d080e 0x116c094820100da 0x4a43c788b48253 0x22401683cf0a72) (w 0x136c27985eb015e 0x1b422d80c508f2 0x1b4c603402d8402 0x22cc39f8776818b))) (q (q (w 0x1ebc75d4129916e 0x3ae43c387d1201a 0x15bc044845b01e6 0xa1c10741658402) (w 0x9461758397035e 0x231c0e782c92051 0x9465eb86d904a2 0x94443e8129114d)) (q (w 0xce40b28fd90402 0xf841f490410dee 0x13f46e7801d03ca 0x14ac044856f08b6) (w 0x14cc298802d01c6 0x4a6100806d0a5a 0x22409480c70169 0x31e01682010ade)))) (q (q (q (w 0x1cac0d187771c41 0x22dc09b838b0e82 0x4a6457887d114e 0x231c0b2c351183d) (w 0x5960b288be84a3 0x1d04584870b0e55 0x1a841288165058f 0x2d92094c12904a3)) (q (w 0xd4459442fd8eaa 0x38b446185eb8eaa 0x9d46c9800e8c8b 0x71c0e58b910572) (w 0xbac1cb82cb059a 0x36ac1b18351141a 0x1a840b286450c6e 0xb24350892682cb))) (q (q (w 0x4a4454816510fe 0x1b429580890ade 0xb42ce80e30402 0x15bc05840c7818e) (w 0x3acc58c82010112 0x2354063802d03ae 0x75c3b9402d815e 0x38b2058c7750ffe)) (q (w 0x221c45788bf0d42 0x393c10080890ade 0x348c68b40c7805a 0x224443f87410592) (w 0x22da094c251020e 0x31c09488a716c2 0x1b429580890ade 0x31e0168e4f0402))))) (q (q (q (q (w 0x7c1a88381204d 0x58c02f906111ae 0x464092810708fa 0xdac756840b093a) (w 0x1b4693847d0112 0x116c23d8e4f0a02 0x31e01680c70402 0x262094c7411a29)) (q (w 0x31c44388910e82 0x15bc35c849308e6 0x393c100806d0a56 0xb422d847b09e6) (w 0x31e10080891152 0x75c75b8ed51881 0x201c3ba839b10b2 0x13ec5f3835106d6))) (q (q (w 0xe0423d847d0aca 0x243422985310a5a 0x116c06380b5116a 0x2bc100808900da) (w 0x206c41540af805a 0x28340b282bb0cde 0x31e36786a1020e 0x73c0b2c1470619)) (q (w 0x3fc0d7820f001e 0x346460f8a71050e 0x1a841a883791572 0x804063887f0592) (w 0xe5c1258cd2818f 0x14c5878233001e 0x68c13d817702ea 0x4dc1bc830d033e)))) (q (q (q (w 0x13cc063887d114e 0x201c1b580b0818f 0x22422d90371056 0x80403685390a6e) (w 0x11f406385010d9e 0x2242b7845b127a 0x14e4299802d0a56 0x2c6100806d015e)) (q (w 0x14cc05884530169 0x224036802d015e 0xec109402d8402 0x9a41328b9c80db) (w 0x2be1a8839a8113 0x345a058c6191169 0x2d6164873512c2 0x31e016894510f5))) (q (q (w 0x2ba128ca8f0735 0x2c92057c7410702 0xd144be436b8566 0xe043a0839f0736) (w 0x15be448888708a7 0x23d230cc0af11f1 0x2242322c7410e7e 0x2c3a36cc8b71a22)) (q (w 0xe7c1cd86e98536 0x22bc1bd87410e17 0x22723b4c0ef114e 0xaf471242c7858e) (w 0x2e223bace0b0ee7 0x1dde3aa82b316ce 0xb422d8ae5058d 0x19146ad88f4858f)))))))) (q (q (q (q (q (q (q (w 0x1df67398a288c8b 0x1904614826317f9 0x745148ba12012 0x17743508cea8f0f) (w 0x36bc063478f8382 0x189458747af927a 0x1cfc159872b182e 0x29145a447bf8702)) (q (w 0x2ffc14d82a712fa 0xfa479947d18702 0x1bcc37b825d0da6 0xa3a3ebc339161e) (w 0x1f44143887f0eea 0x158c06386b9072e 0x223c1c0845b1b9e 0x1efc44587d71116))) (q (q (w 0x116c447887d1b9e 0x15a43c347d1818e 0x373c3df88b30efa 0x1f4407680ef116a) (w 0x14ac22d85310a5a 0x4a4443477d818e 0x1df4295845b0db2 0x1e1e3d7845b0db2)) (q (w 0x1f5a3e8c52b0f7d 0xdd23ebc33918d2 0x1fce1cd83a1054e 0x102c3e888b30fae) (w 0x22bc3a084791576 0x1e1c3b480ef116a 0x1ebc36c80c70efa 0x2d3236cc93d08b6)))) (q (q (q (w 0x33a4097800f06a2 0x158c268816702d6 0x1ae42498473058e 0x116c23d80e30a56) (w 0x193c3288590858f 0x19f43128b0f182e 0xe044e7872b0ce2 0x193e1d1852b0e7e)) (q (w 0x38fc00e90091451 0x14c429687d70702 0x1da622d847b08f2 0xe7414390090eb1) (w 0x387c78483810672 0x2d8444a82bd0ee6 0x22843b4889d0e82 0xb1c44980e90c9e))) (q (q (w 0x228c23d8479003a 0x1b64016845b114a 0x193e03e800e858f 0x4d4340872d1c61) (w 0x67c0d083370232 0xa9c4be8a4502ee 0xe041cb829b0562 0x33a4097864e866f)) (q (w 0x1344327c16702d6 0x6a2396c0e308e6 0x158c396428d851a 0x1b6416386b90926) (w 0x59c09484d08e5b 0x3ab4205849d0232 0x1bcc37b84e307d2 0x1ae4249847308f2))))) (q (q (q (q (w 0x116c29583370672 0x138c09488f889c7 0xb1c071872d0a56 0x17d42ca41298db2) (w 0x235a163c5dd037a 0x1f12094c93d0252 0x68a146c7a1051a 0xe2c4b48d7919da)) (q (w 0x138e3588e5d026e 0x22ba36cc97d072d 0x3bc396c4732092 0x268c165897c8ed3) (w 0x1a741a982eb05de 0x1fcc1a4897c8efb 0x263a3c3c737132e 0x25f41cf435d86ba))) (q (q (w 0x1cdc1ae47af86ea 0x40ac094435d86a6 0x367c0de82228253 0x408c6f9897c8fa3) (w 0xe6c1b8897c8faf 0x25f443047f58742 0x1fde3fa8349069a 0x21fa094c12911ad)) (q (w 0x1dd2418c8a701de 0x22c01b477588b6 0x213633382e09093 0x36e242cc07f10d1) (w 0x169c0f148618ba6 0x221c07788ae90f7 0x213642686f2924f 0x79c0078a8f122d)))) (q (q (q (w 0x25a418781470282 0x24c616486b10716 0x18a4708851b07b9 0x1ab474a8b8f0c56) (w 0xf7228dc7350db6 0x38840d149458bfa 0xe3469f49618e56 0x222c07788b29327)) (q (w 0x1ab41c68ec09347 0x5747de8c38940b 0x2314447812301da 0x13f426d84f312b6) (w 0x4a429884fb0ace 0x3c1a88916941b 0x228c70b812f026a 0x256c07186b90926))) (q (q (w 0x13cc0168473141a 0x283609484fd0ac6 0x13cc4ad8aad111d 0x8a582c12909fa) (w 0x203c0d082751252 0x2a3c0c3808b071a 0x1f40df8917006e 0x385c0978135001e)) (q (w 0x2c144ad88a3020e 0x11cc506847d0746 0xb435c845b0926 0x13f42b184f30a56) (w 0x70453840238252 0x283649880c6901f 0x28340a78e2f1d49 0x4a427e802305ee)))))) (q (q (q (q (q (w 0x2b0405788be8047 0x3ab420580c70ade 0x1864094850109b6 0x186a30cd025015f) (w 0x98c07680e7200e 0x1904207847d1076 0xf8c1f388331072 0x17942058fb50a7a)) (q (w 0x2fcc38283431582 0x13cc22d835f132a 0x1b9c011812909b6 0x2bc30c869d0db6) (w 0xd4419b40af8046 0x1d041974263913a 0xcbe0838d3b06a2 0xb4279845b04c6))) (q (q (w 0x2bc01181290a56 0x1a840e08860815f 0x7bc2d888f284c7 0x102c208830f039e) (w 0xd0e3588ead0716 0xb2409484db0a02 0x8c016889d015e 0x103c71588f8881f)) (q (w 0x8c016889d015e 0x3ab42058df6881f 0x140426d89690232 0x2bc01182c90252) (w 0xb405a88a28047 0x2bc20780231262 0x8e09484f30a56 0x136c27e85011d59)))) (q (q (q (w 0x102c05ac129015f 0xd543d7440f9582 0x18663a087f3068e 0x13f4457802d1126) (w 0x2e230dc0230252 0x1e1c44947af8142 0x8c30d88b5005a 0x186e0f78e208047)) (q (w 0x3792030c06102b9 0x191432083430dda 0x2bc203841109b6 0x221c493840f117e) (w 0x2274280802305ae 0x2be09484fd005a 0x3a1a1c13b1339 0x5d40c180a71fd2))) (q (q (w 0xe040cf81a3161e 0x102c24e83370232 0x2274295845b016a 0x4a427e80af005a) (w 0x2d670288f2815f 0xb5c4188aad10fd 0x1c6c0b981c8866f 0xb9423e801f0ec2)) (q (w 0x116c3b982bd0eea 0x181476a41738f36 0x1b6c399872f1116 0x7264478c210716) (w 0x1ac42b2852b01de 0x14c45f38173066e 0x4a426d84fb1e26 0x2ab40e4440f8046))))) (q (q (q (q (w 0x103c35885310a56 0x3c4c5f38173066e 0x136c298856509f6 0x374a0e4c0230252) (w 0x97c7da43378246 0x116c23e83e709b6 0x7244438927066e 0x2bc01182d70252)) (q (w 0xe3c27188a28393 0x103e0bb823284bf 0xd340c9818f011a 0x2bc81588c489c7) (w 0x2f9c27d880b02e6 0x8c09484db0a62 0x1e6e4cf800e8c8b 0x4141c787f39146))) (q (q (w 0x1cba12fc25f01f2 0x1ccc4b381a30c36 0x19121c7c1370716 0x2bc0e4802d04be) (w 0xe3c3d1425f8a56 0x14ac45f86b10db6 0x23e4016889d0392 0x11f20e4c0af04be)) (q (w 0x14f41f388391c16 0x20a21c7c4db1d5a 0xe3c80a882f02e6 0x72422d877309b6) (w 0x8c09480af04be 0x9043d481b48047 0x199c00f86f10eb6 0x4744e482e305ce)))) (q (q (q (w 0x2be01680ef0242 0x2d84094c6191129 0x1e1c4624173805a 0x228c40c88948393) (w 0xe3e016889684bf 0x8e1c786190045 0x8fe11f82370165 0x203a29ec87b0cdd)) (q (w 0x19161a8861b8d42 0x11f2011c02311ad 0x5dc36c473387ce 0x1e8e23990488db3) (w 0x1d7a407c9311189 0x15c400e80431f42 0x24f406184790932 0x203a3afc45b1236))) (q (q (w 0x13f427980c712b6 0xacc7698630901f 0xe6421386790536 0x1cdc1ac8ccd12ae) (w 0x229c45a86b106f6 0x13cc063880f0162 0x2c6011875f09fa 0x1d7e42182a719e5)) (q (w 0x246c418811906f6 0x203e16b80c71c9e 0x203c6888787111d 0x1d7a3c3c0c708b6) (w 0x246c08c81c917ae 0x2c43c384fd018e 0x380444040b18046 0x2c601180b10393))))))) (q (q (q (q (q (q (w 0x385a3afc11916fd 0x11cc49e878781c6 0x158c35c880f8926 0x3cba414c91b0232) (w 0x7c830483389a2 0x210e81588d49077 0x8c058882909fa 0x20a609488be8163)) (q (w 0x22ba430c0231235 0x20a43af887b8c32 0x31c058802d10c2 0x38042b7887c8ebf) (w 0x2c401180c70ebe 0x15be08c891a818f 0x15441c0899304a1 0x224c48d87410232))) (q (q (w 0x385a128c02d113a 0x11cc49e80e308a6 0x246c08c86b90926 0x3f44279832e88a7) (w 0xcbe35c849308e6 0x114a0cec1750339 0x2c40638251065e 0x8c128887b0046)) (q (w 0xb4400740c78162 0xcbe05888cc84a3 0x126400f84f91ced 0x25fc171847b08fa) (w 0x11f441d82e488a7 0x5dc4be839c8ebf 0x150c4a24829961e 0x3bc827483b8a9a)))) (q (q (q (w 0x5cc19748618086 0x21ee28e83dc82e7 0xe74119824b0326 0x10ac587817702f2) (w 0x26844c9819f0e56 0x4643a085510702 0xcbc07180231236 0x4a476c8ba88497)) (q (w 0x5cc15e84528253 0x31c058802308b6 0xb409441738496 0x7c11e8ee88253) (w 0x4944bf82e308fa 0x4a415e87731236 0xb422d824b02e6 0xcbc06380b10046))) (q (q (w 0x182c324402391ae 0xd345a782328163 0x4a627e8ff8818f 0x5ce2688d5d1235) (w 0x1c6c125c26503c5 0x10141ea432f9d66 0x15cc5e78edb1f4a 0x114e299815101da)) (q (w 0x223a094c5330251 0x114c43e81291b42 0x14cc48d838f01c6 0x4a622d802313d6) (w 0x22e451780ff0f35 0x4a47278dad11aa 0x14cc0e488a9071e 0x36bc1c741298046))))) (q (q (q (q (w 0x1e6e0718d448393 0xe3a451c94d0db1 0x1440cf49319b5a 0x146451894d0342) (w 0x170c1e38f210431 0x23044a2c60503e2 0xe5c1b18dab0e2a 0x6e41538b5b1eda)) (q (w 0x3c3bb88c300a2 0x1b3c2958493117e 0x3fc088861b06a2 0x24c4011838f06a2) (w 0x6e445149318252 0x264e1a88db105d6 0x36ac38a89451111 0xa9c6ff8b5b1eda))) (q (q (w 0x3c02882350372 0x222c48b899301fe 0xcdc443877706a2 0x4a41c784931262) (w 0x3f3429c85370a56 0x72423d84f30d9e 0x63a028c02308b6 0x14445447779146)) (q (w 0xe5c153877680a3 0x245e067800e8eef 0x24c644387d7111d 0x251645f89b711f1) (w 0xb2451581410fe5 0x6e40df8cbb118a 0x1fca4c9c2eb0972 0xc3c0a08671108e)))) (q (q (q (w 0xddc0f382c92096 0x264c1a98a8f118a 0xb44988337128a 0x25f40688976908f) (w 0x41141a981bf001e 0x6ac4cf83790592 0x2312068c8bf11f2 0x33c3f941ab8fae)) (q (w 0x25f40f3904b004a 0x1f5c30d8345151e 0x211c01680d10356 0xe3c09480511b5e) (w 0x1446d78931066e 0x22d2012c38f0252 0x1ae424980250e5a 0x96028852b0252))) (q (q (w 0xc1438783670a79 0x168c41040518606 0x1b3c38983210cde 0x19bc2d18f248643) (w 0x126456587128a7b 0xbec29e45a388b6 0x103440383210b46 0x13e424c87130086)) (q (w 0x246449e891b0a02 0xbee011845b0d9e 0x246c08c87e1203d 0x6ac17e87d7120a) (w 0x4a4011884701a2 0x940e482fb071e 0x344700893081a3 0x4a41c781c905f6)))))) (q (q (q (q (q (w 0x1d343fb4025804a 0x9601288a881a3 0x960128dcb071d 0x672094c0771b51) (w 0x94454419d825e 0xe84153894c804b 0x25f45c441ab8736 0x7260d583570692)) (q (w 0x2a3c17942fb8e9a 0x14f6307871485fb 0x3ed22d1c19d001d 0x1cb61da8af90daa) (w 0x1ad47028b151dc9 0x11cc07780988faf 0x58c03e85a28133 0x11f40718e5d026e))) (q (q (w 0x11e4279852b08b6 0x90417045a388b6 0x11f407788808fe7 0x168e2d1802508b6) (w 0x3bc44587490131 0x181c78e88888133 0x22e2423c6410c0a 0x168e01688970b46)) (q (w 0x24c65018a590465 0xde458786d9033d 0x14ac09b86d996f2 0x14e429b8fba928b) (w 0x29324bbc0230a66 0x22e24c9c7550566 0x440074945928a 0x1fbc0a38141074e)))) (q (q (q (w 0x14e43678fcd0f86 0x190a3f7c0230a6e 0x1fbc36c49958c1e 0x168a36cc5a30a56) (w 0x168a3f7c6d912ee 0x1fbc49e80f11986 0x211a4bbc0250046 0x2644bb83e107d2)) (q (w 0x1ae4249893d0a3e 0x14cc44385a30a56 0x1fbc688888f0046 0x1b644a2845b004a) (w 0x1b663aa8e9e8133 0x1f2460889951186 0x2bc19e833b0dda 0x3ed440386cf1ba6))) (q (q (w 0x20c468884f307ce 0x251404c88bf10fe 0x1ae422d849308e6 0x14cc295802505ae) (w 0x168c01185390a6e 0x20aa04cc02d112e 0x11e407480f10ec2 0xc841b440af88fa)) (q (w 0x13e43e388070fc6 0x103413686cf1f9a 0xc8622d8499164e 0x304c07480f113f1) (w 0xc844ee847b0062 0x1264593804304da 0x116c36789191236 0xc8604c80250046))))) (q (q (q (q (w 0x168e0f780d111fd 0x246c23e88610931 0x1f1e04c802508b6 0x17742f886990879) (w 0x153c1ee443d9a96 0x3443bf89048fdf 0x1b5c11a87ca908f 0x1c5c82c82330c1e)) (q (w 0xd8c1b883770e32 0x211c39685a3061a 0x4642b183e70046 0x168e22d84991236) (w 0x2b221b5c75506d5 0x2642d1472d8f82 0xb922d1c7c70642 0x1d2c6ac4847836a))) (q (q (w 0x3a4a2c8d511a2 0xc844a2497780ee 0xe5c1a687568643 0xd8c14389b9073e) (w 0x101420687190c92 0xc8431b87e11e4a 0x1c2435c88cd09ea 0x1264021811907ce)) (q (w 0x1f1c2d1891b08b6 0xc8645c80230132 0x10343248d7f0e31 0x376448d45a3880a) (w 0x116c23d8d110132 0x32fa04cc0250642 0x26444b4321869a 0x8f40da4099805a)))) (q (q (q (w 0x19bc2d383c08f8f 0xc0c3de870f1006 0x14e424b8051060a 0x1b3c7858e1280a3) (w 0x1f404a470f857a 0x3c0c0c98dd71af2 0xf7c46a8d5706b2 0x158c27980e31f6a)) (q (w 0xf9c00f89f6932b 0x1c3c4ca847d05ca 0x14424e8119024a 0xaf401685370a72) (w 0x94011845b0ee6 0x168c05749958132 0x264c2bb88d511a2 0x1f4007819d05f6))) (q (q (w 0x38c0b38dd70252 0xd9c82c45a388fa 0x8f43b587610f8a 0xb944cecc13003e) (w 0x11de23b83e71c32 0x246c08c81250b46 0xaf40a7899512ba 0x94011845b0ee6)) (q (w 0x223a2d1c4f30132 0x1274092870f0f46 0x14ac29c80511582 0x8c01686b90926) (w 0x26422d8773057a 0x10340574051804a 0xf7c49940af964e 0x40544478fb50f46))))))))) (q (q (q (q (q (q (q (q (w 0x20144179047015e 0x1ae4249847d0eea 0x158c22d8773057a 0x246c092847712ba) (w 0x168c0288e0112ba 0x8c22d8773057a 0x2332028c099004a 0x14401180af8a66)) (q (w 0xb8c1f3899c88ef 0x168e15e847d05ca 0x90e12182390165 0x6a4121823f05c1) (w 0xd9c1b285730f8a 0x2f9c82c840512e6 0x1e844ae82bd09f6 0x8fc70b8926847f))) (q (q (w 0x1d843ad876f00e2 0x168c07180f10eea 0x257448d8119024a 0x11cc02884771c02) (w 0xb5c01686b90926 0x94011845b0ee6 0xa64320402d8132 0xf541f083e9128a)) (q (w 0xaf429b8539206e 0x1d9c3ba84790046 0x11ec074877301e2 0x9404c845b005a) (w 0x27741b28b7280a3 0xbec46a423f9232 0x10041ee42439c2e 0xd642a785450326)))) (q (q (q (w 0x223c3d1851f1aae 0x38c2398243110e 0x90c72c856c8487 0x14448d8119047e) (w 0x3c43ba87610ff2 0x344423c847b01d2 0x1dcc35c8493005a 0x264012802308b6)) (q (w 0x32441ce4023871e 0x1fd43748b24804b 0x176472d85be805b 0x26658a85ba80a3) (w 0xde2ca8db7006d 0x116c48d84530931 0x90e1228bfa847f 0x29d217dc52b16ed))) (q (q (w 0x3c84110438f89fa 0x2c5421182330556 0x176449588410502 0xc4c167868b061a) (w 0x13f423d43e18d56 0x11de3498e3488a7 0x2aca374c5d91475 0x18842dd470f837a)) (q (w 0x111422583dc8f47 0x8cc5228dec8897 0x24ce313865c8feb 0x2fd24a2c55707b9) (w 0x8c469497380ea 0x17c42ee8592932b 0x26862ff8232933b 0x337a18fc129063d))))) (q (q (q (q (w 0x18ac52e49c980ee 0x1f44bb4a0d8bb2 0x27964f2859292ef 0x164a517c6bf0445) (w 0x2a3c1754a719512 0x88c10f8271020e 0x177c0e0845712ee 0x133c4b64457932a)) (q (w 0x17862f0874e92db 0x36f23a7c0451e8d 0x178430149778d4e 0x164c340825707f6) (w 0x2d7417882eb0b2e 0x17860e085df0d2e 0x165c2c980331511 0x19f43a98a508067))) (q (q (w 0x177c34b85e10066 0xbc22f0c4730382 0xbc633e86810066 0x294426987450bc1) (w 0x177c0e082f10d8e 0x265434b849308e6 0xaa44b9445788ae 0x1b1e2f38f328bc3)) (q (w 0x11e243dc50d10f5 0x22a24b9c4fd08b6 0xe0468e445788ae 0x2ab63a386e89513) (w 0x27ea317c62f0e5d 0xbc45284ab38762 0x16ea560c5df0382 0x157c4a24acb9cc6)))) (q (q (q (w 0x2b0634b8ac0928b 0x2c161cd85ff1299 0x181422a4b098dfe 0x2c660f783e0962f) (w 0xf2a59fcfa507a9 0x38843974b5d8c52 0x7bc0284b618346 0x2d965018f1880a3)) (q (w 0x246c182840b0e9d 0x24aa3a7c45b093a 0x7bc6f0830d0e42 0xf42d747218bb2) (w 0xfec03e89fc96cf 0xb442cb8593001e 0x7fa4fecea90d16 0x87e111821f04e2))) (q (q (w 0xa9c5b9cb0f072d 0x2dde1bc8b651372 0x161c72b4b7f826e 0x2e963a988cc9713) (w 0x13e44c24ba9932a 0x177c4ef4bc58a02 0x2eb619c8bac93bf 0x11cc2688d331285)) (q (w 0x2ea444685630926 0x9946014bd18046 0x3c6c5f9c30517cf 0x116c6888bd097eb) (w 0x115c5d4890909fa 0x158c4074bd18046 0x2f445d4890909fa 0x116c6888023111a)))))) (q (q (q (q (q (w 0x8c48484fd08ae 0x3e542f6480f9752 0x70c5c4821e9213 0x2dfc4454b898d26) (w 0x4dc4404b7f8ea2 0x216642c816297a3 0x93c03e8a2f1669 0xa9c1688397001e)) (q (w 0x22444cf8b650622 0xbdc39d853317ae 0x177c4fe4a2f8d56 0xc441538397049e) (w 0x1d441bc89391e32 0x222249cc80f0d56 0x224458c86cf15f2 0x2dfc5e88a2f1272))) (q (q (w 0x2ea4407873b0926 0x1f42ef8b889273 0x27f609a812f001e 0x4644fe8e291121) (w 0x203c39d87511272 0x14cc46b49fd9752 0x3b0c2b64a2f8e76 0x393c27e80e310b2)) (q (w 0x2ea44078751145e 0x10ec0d48ac290b3 0x1d743cf856d0a66 0x3a40788e29024e) (w 0x21fc44885331c9e 0x24e446889fd10b2 0x1cec5d4845709fa 0x1e7e46a880f0ea2)))) (q (q (q (w 0x15ba42cc1a714e5 0x1e7c55f890b0a66 0x2ddc5d4802308ae 0x3804462456f901e) (w 0x2afc48585330ade 0x2ea422b80230f3e 0x25f41c98e6888af 0xe161c28a588adf)) (q (w 0xc5a3cfd0170ad9 0x7bc3eb8387870e 0x25f41a381aa901f 0x115e22b8347949a) (w 0x6822c0c4490b01 0x1aac02848299052 0x1a4c3744051828e 0x24e62ec86c89217))) (q (q (w 0x29024fec1790319 0x134c3644a2f8bbe 0x24945b1830294b3 0x27da539c2bd0246) (w 0x2c5a4fbc3bb076a 0x1b5457c4b178766 0xe4c76e4b198a6e 0x1ad440743438686)) (q (w 0x2ae61588ab8901f 0x1a6473686831339 0x2dde19c819296cb 0x3e925bfc29b1349) (w 0x8f47eb406780ce 0xe625d4c31b1713 0x2f4615985f91406 0xe74710829b1051))))) (q (q (q (q (w 0x1ab439583590f7e 0x115a3dfc38117da 0x15fa22bc9950e8e 0x4943af4829899e) (w 0x142c7084bed824e 0x1b6c5c7851b087e 0x146e4cc82e2887f 0x7224ccc94d0735)) (q (w 0x6cc8354bff88ae 0xaf422d8bec980f 0x58c1438d0c97db 0x38c44089d9182b) (w 0x75c24d811917da 0x308622d8533112e 0x75c15e8bed0609 0x38c56b888097db))) (q (q (w 0x255444b81d717da 0xaf45ff86b91842 0x2fb61ac8b0895af 0x269228dc51b1279) (w 0x24f6526839b04e6 0x23ca5a2c3591689 0x2c344674c21961a 0x15f256bc69115ae)) (q (w 0xf2a612c4210832 0x4643f04c3180aa 0x298c6684c638936 0x33444aa84930d56) (w 0x298e35c887f0d56 0x1b0c51d86ab1181 0x32ee2e888c09477 0x13cc70d8a110b31)))) (q (q (q (w 0x26bc50189a50bfe 0xe6c1398cbb06e2 0x1a4451d835913b2 0x22e21b8c45b15ae) (w 0x22e2508c6c30d56 0x28442ed88d118c6 0x2b5c22d85330d22 0x2d1445f437186e2)) (q (w 0x2846348867b0d56 0x25b445f835920bd 0x2b5c53183711422 0x284677b872886e3) (w 0x2e0251dc35912ad 0x3cb45eb46518ca2 0xe6c1b185d11202 0x1a4436188a506b2))) (q (q (w 0xd646b58ce494c7 0x2fb2531cbff14c6 0x298e3488a630cf6 0x298a56bcbef1349) (w 0xd8c796437186e2 0x1c9c2138b8e94c7 0x1fb44a64b458db6 0x22a41a9839b0742)) (q (w 0xb2c575437186e2 0x1fb63f682330dbe 0x1e9a575cce71939 0x1d1c1b84b818ec2) (w 0x29860d38a6086e3 0x1e9a5c7c1a71c65 0x2fb681082150f72 0xc1453f820502b5))))))) (q (q (q (q (q (q (w 0x2fbe0778123057a 0x22e2631c8631615 0x32ee44b8bef97de 0x217c1cf83491721) (w 0x330608c8cc0997f 0x33040778c6302b5 0x53c249847309a6 0x1d1c3488cbb0d8a)) (q (w 0x134c6684c63912e 0xe6c1be87ec9977 0x22a452883532046 0x1a4424984731976) (w 0x2ffc6318747029e 0xd4c58447ed86e2 0x1fb43558bee9613 0xaf428d4bef86e2))) (q (q (w 0x1a440778bef112a 0x19ec3a3837117fe 0x22a21b8c7ed0d56 0x19ec3a386911612) (w 0x341a1b8c3710fda 0xc3228dc30f14a6 0x9f431847ed84fa 0xdc42e28aa29613)) (q (w 0x1d0e34887429547 0x23425f7c6a7119d 0x171433e85c90e86 0x2ffe0e488968e87) (w 0xdc42398bef0e86 0x8ca1b8c7471546 0xdc44ca4743814e 0xec41ab8e9a932b)))) (q (q (q (w 0x16442c980351c06 0x161c34c85f10b9e 0x2dee09b8b7a9547 0x165a5f7c37111a5) (w 0x219634c859110ca 0xec202bc0570b7d 0x32ee0e58c639d36 0x2012660c29b0731)) (q (w 0x116c23d879f1c16 0x11cc16b8aa29987 0xd3431089c4999b 0x334e63f8c90938b) (w 0x333466fcba3112d 0x33360e4899517de 0x233a672c97d0441 0x17344834ccd999a))) (q (q (w 0x3bdc7784ce7914a 0x1ab44ab897507fe 0x33ae551869919ce 0x17144e2cc911389) (w 0x18ac7ad4ced8692 0x339c677cef7069a 0x2642675cceb19da 0x2d4c1a4834d1922)) (q (w 0x17142e688fd0be2 0x32ec45449918db6 0x161c2f885930b22 0x26542e284730d32) (w 0x17344494cbb999a 0x38dc4cc4ced9166 0x32ec67685c50b0e 0x32ee6668bef132a))))) (q (q (q (q (w 0xd241a989c519d9 0x2fbc4ca85c51976 0x29ec10d49c5999a 0x37cc0e0870f12fa) (w 0x7244e2497d8b0e 0x264444f41c9919e 0x318c2c849919202 0x161c4ce85f10386)) (q (w 0x1d2c66f499d8d32 0x227c2e688fc938b 0x2fbc4e2899498c7 0x1e1c2d14cbb8392) (w 0x246c6618119024a 0x11cc15e8e2513d6 0x168e299845b0926 0x124c23980f902e5))) (q (q (w 0x22e41a1800e82e7 0x14cc69985a302e6 0x124c23984d1119a 0x22a43a685c506e2) (w 0x22044be873711ae 0x26542e28cbb0392 0x1d2c4684173919e 0x172c2e38bff0393)) (q (w 0x5ce0b98bef0046 0x16fa2d1c2771639 0xdcc5da40998132 0x26562fe89748f0f) (w 0xe9427a8ffd0e25 0x418423d866713d6 0xe9622d89b30ebe 0x8044678aa31745)))) (q (q (q (w 0x8c23982d70b96 0x2ed64a680249547 0x2e8c2c38e3718fe 0x22a42e585c5119e) (w 0x2642551c0231546 0xd64551499199d6 0x225c5e888b89547 0x2ffe0d588a097a3)) (q (w 0x13cc091870317a2 0x8fc22d847b1236 0x32ee551889697a3 0x260c330850b1045) (w 0xacc46685f70be2 0x17de01185c51976 0x230a411cb7f0739 0x23d40688b7f9c02))) (q (q (w 0x2f4455185f71142 0x443ac45f79546 0x21941f38121023a 0x26cc1d1847b1236) (w 0x224c63180ef0b0e 0x2f4601185c508b6 0x22c43eb83771981 0x22c60a780ef1062)) (q (w 0x1a6423d84f31095 0x1c245e888b108b6 0x380401185c70c6e 0x17144be89109097) (w 0x32ee44b861b1163 0x380401186371096 0x235a2fbcaa30bee 0x1fdc5bf484b9b82)))))) (q (q (q (q (q (w 0x2492425c84b1142 0x3bca3e3ca7f0f8e 0x25d43948b4507fe 0x1ab434c8ef712ae) (w 0x1fdc46389110db6 0x18dc23989911c02 0x2646011884b0b8e 0x2dfe2e2897d1201)) (q (w 0x380444b87f71161 0x8c42586371322 0x1da22fbcaa30bee 0x267431a4769829e) (w 0x274c2fc84430cb2 0xacc1ce894d06fa 0x17142398897119a 0x14cc3848aa30046))) (q (q (w 0x18d65518bff0bee 0xde41ce85a315ad 0x171463188950d32 0x124c3b483370356) (w 0x14cc2958aa308b6 0x8c2e386370bee 0x412444e45a38c6a 0x1da60a7849308e6)) (q (w 0x32ec3b4879b066d 0x8c31a86370b46 0x17dc299852b1546 0x224c539825e8b47) (w 0x14ac55186e7114a 0x5cc5f785a30bee 0x1efc46b425f86e2 0xdc42d185f70a56)))) (q (q (q (w 0x97e0b98bef04be 0x2dfa1aec35d11ad 0x2b922fbc9070b8e 0x17dc4ad877d09e6) (w 0x8c22d889706ba 0x2fbc55185a304be 0x97e1ac837102e6 0x246c7f8811d0749)) (q (w 0x33b447a89a30a66 0x53c10085cd0b96 0x14cc5e8435d8046 0x8c450889d0b8e) (w 0x14cc493435d86ba 0xdc60a783371c02 0x167c1d280b5117d 0xecc3af86670e26))) (q (q (w 0x246c24c8121023a 0x22a4057802308b6 0x5cc1b8835d209a 0x97c3a6874b17de) (w 0xde408c8b70815f 0x8fc7008dd3186e 0x172c47a88fd0a66 0xcda05ac0230b9a)) (q (w 0x3804299889d1b5e 0x1b9c05780b51976 0x1d2c5f7802302e6 0x235a05ac25f0e9a) (w 0x2d20b9c25f0e6e 0x2be0b980af06a6 0xd3205ac54f1aa1 0xe6a0b9c6590c42))))) (q (q (q (q (w 0x97e1a981c71406 0x8ca1aec5130e01 0x31ac38183718bf2 0xe9638086830dbe) (w 0x8ca289c6b51dc5 0x91c2c945a39692 0x73c58b45f79e9e 0x19662e78cfc8c6b)) (q (w 0x1c0212cc2590315 0x20da3afc607207a 0x10cc2b947699406 0x1df609b81688867) (w 0x168a3cdc6df1341 0x168e38285ff1406 0x3d3a3dfc5fd1d11 0x2dd2425c6fd0d06))) (q (q (w 0x301c17048b18b92 0x2646032815c92b7 0xd34380879b0e05 0xe1e0fa83868f37) (w 0x2c72432c3b110c9 0x18247ba499d8c56 0x268e0d882e09343 0x271a4e9c1051555)) (q (w 0x1ad41c349c78d0e 0x29c1418f28870f 0x1a442de4a738156 0x2a8e25e8f5e8b7b) (w 0x2c422c7c6a10b1d 0x1ad46354aab8e82 0x1efe34c87be95af 0x3cea572c5c716e9)))) (q (q (q (w 0x1ac478b4b118b96 0x1fd654787f49693 0x1e6a4e8c73f13a1 0x152c7c0479b8d32) (w 0x209e3a0882696eb 0x25f2178c67105e1 0x9ec539497d8ba6 0x295e0ee8a5694e7)) (q (w 0xcba4e7c381139d 0xd9462c432f800a 0x2f4639b87f696ff 0x168a21fc6ad087d) (w 0x2bc475845a38d32 0x1a742928cf897df 0xd7e1af811505d6 0x6725bac4c516e9))) (q (q (w 0x1cfc4e7419d81f2 0x10fe39a843e939f 0x8ca2d1c34d0b45 0x10642dc473584ee) (w 0x318e2698b3697ff 0x1c0438186df06e1 0x1c3c1194371869a 0x31ae2d186830dbe)) (q (w 0x32ee33d8687062d 0x330630686071e8d 0x24c2661c2450c85 0x3c925b6ca0316da) (w 0x5e40cf4ccd83aa 0x33b60d982e499d7 0x18be2af838d0c5d 0x161c2e8862914b9)))))))) (q (q (q (q (q (q (w 0x171c2e588a094bb 0x8fe299823e99e7 0x33e644e85cd11e9 0xc4267ec3f10761) (w 0x3d3a683c67d0d16 0x93e2c38659049e 0x181418b83630e31 0x4642df84550d16)) (q (w 0x1ad44f5849b0766 0x167c24c4d0d8a66 0x1a0c33a87008b3f 0x22444ce8c6a9a23) (w 0x381478e842318ea 0x23442e388ce933b 0x345e16082e498d7 0x126268ec11d02b1))) (q (q (w 0x200c4038e2709ba 0x34a6090849a9a47 0x25c469dc4631981 0x1d163a2895e9a7f) (w 0x3516287852107b9 0x3546080846b1351 0xa2629585330511 0x27b6295881913d9)) (q (w 0x2bc3c885d11541 0x14cc40c88909543 0x33bc4ab4d598a56 0x2a8655088d29ab7) (w 0x35761ce82a11349 0x23926b1c41907b9 0x235a6b5c8df1c76 0x15c429585331032)))) (q (q (q (w 0x1a6c6ad88d69af3 0xd326b5cd6b1aff 0xde415b8d5d15ee 0x232446888690d36) (w 0x35ac2998573085e 0x2bc5c7815f00be 0x11843b58bae95ef 0x15cc2188f4713d6)) (q (w 0x35fc46449eb8a66 0x564034811d13d6 0x2bc57b8ff102be 0x225c6bc84f30b3a) (w 0x219c1ac8b3c95ef 0x2bdc44a8b8f10cf 0xde465f886a95ef 0x32fe0578525167b))) (q (q (w 0x7d434385331e91 0x2694380887904ee 0x356c6888d5d073a 0xde459e869b06b2) (w 0x219c0d38cbf015e 0x235a433caf7034e 0x2bde2ce88d113d6 0x2bda65fce830ae5)) (q (w 0x57c0ac8069023a 0x2bde39b874b1fe2 0x199c55a903b0e25 0x1fa417382e51826) (w 0x10c44f58d23002a 0x15c476d85730076 0x229468e815f02b2 0x2bdc44989ed1142))))) (q (q (q (q (w 0x1674249874b0e6e 0x2fb2449c8b910ce 0x23224f6c2e71826 0x11845d74ab5815e) (w 0x1db23cfc56d0f3e 0x192c57987a71826 0x21143cf856b102a 0x1d6c3b587610ffa)) (q (w 0x6c40d985330eba 0x235c299879f93da 0x22a42e6859d0dce 0xaec18b481591a2) (w 0x4740aa881493db 0x224c7f887370e96 0x127a40acaa110ce 0x2394299849b1a7e))) (q (q (w 0x33044b84af391be 0x235c57bc533093e 0x118c1608f5697db 0x118c57b4cc197da) (w 0xa2614488b70936 0x64443c808b001d 0x51c24d816d0a66 0x30423182c1019a)) (q (w 0x23441448bed1982 0x56c0348af30a4a 0x1d2c0d38359102a 0x2bc2ce8ff10e6e) (w 0x306433889306f2 0x1b9c08e81550f3d 0x1a469d40cd8a66 0x56c24d849f12e2)))) (q (q (q (w 0x30444b40cd819a 0x14cc7f880cc8183 0x30dc39b85cd118e 0x224c0608895114e) (w 0x2a842ce86e710ce 0x280c0fa89ec8183 0xce41ab834d05c6 0x7d411940cd8d6a)) (q (w 0x306060888082db 0x64a0c8c1b32041 0x3d1a144c08b0226 0xb0449a849d0816) (w 0x28c0d1479f8cda 0x26940fa8cba902b 0x2332433c39d0e02 0x33443348938182))) (q (q (w 0x145c34d811906f2 0x1a6c6ae40cd8e9a 0x280a433c74d0a2e 0x347c62f88670bfe) (w 0x1a43cf82e30672 0x1d342ce80cd02b6 0x192a066c8a91fe2 0x225a3cfc241046e)) (q (w 0x33655a8893019a 0x219e3a683591279 0x22ec45f869b0a2e 0x33606080af019a) (w 0x7d43168c250b85 0x17fc2fe823307ba 0x344438086df0dba 0x1a6c3a686b51a3e)))))) (q (q (q (q (q (w 0x2bc44188870a2e 0x304066887f06b2 0x7bc39083e08183 0x8766f8821c819b) (w 0x170a139c2730465 0x39821f0cca50832 0x2b6a449c1ef0d6a 0x2af244ac5870386)) (q (w 0xd8c30284551256 0x343433289210e26 0x872453c6b50a66 0xb9442081af0846) (w 0x7bc15d868b1256 0x8745ab8892843b 0x139210ec6b50d16 0x210629b84610daa))) (q (q (w 0x17c10e8b3302b5 0x1d2c39b856f0442 0x15be0f786b50fee 0x15bc45788a7116d) (w 0x2f4406881ef0926 0x15be45c80c10ba6 0x224c10e8147070d 0x124c2c385d30fae)) (q (w 0x15bc43e887f0e12 0x6bc5b2421d8182 0x2bc441851705ce 0x1d242eb83a50672) (w 0x1a6c43f86b5043a 0x21f405788830a2e 0x24ea10ec0c10ade 0x874448843f1076)))) (q (q (q (w 0x2bc2b788830d36 0x7bc2e988a6843b 0xe9615f82e2870f 0x221c1c385d31339) (w 0x15bc43f80c1043a 0x8762318ede8183 0x3ef411e831b0645 0xc147518a8d04ca)) (q (w 0x48c15e897f1e36 0x37ac31a8970887f 0xe045a2456f948e 0x25fc625843e8c6b) (w 0x3a8c4548123057a 0x2b4a060c0c10b3a 0xd9c10e47498202 0x48c7068deb0936))) (q (q (w 0x14cc091856e843b 0x103e20781a08adf 0x114420e841b050a 0x11462648d828837) (w 0x127a060c0c11101 0x49c18287d7808a 0x16ec21183dc9077 0x123c53d83a90b7e)) (q (w 0x19ec34286df0dba 0x229e2e985870d36 0xc32457c3a907b9 0xfc7a3493b80b2) (w 0x54c24f8971081a 0x267629980e501d6 0x1a6c1ac85251279 0x27b61ac8e7e934b))))) (q (q (w 0x3ac090815113d5 0x135474049eb81ca 0x64c277840107ba 0x147c6ab9049031e) (w 0x298459e440186b2 0x251a277c0af13d6 0x2cf24a3c0af0dce 0x38242798571034e)) (q (w 0x226427788df128e 0x100446d85330356 0x124c4d288bb06b2 0x304071859d015e) (w 0x803 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(17,66527433515093),(18,1153054008510218426),(21,120958896783493),(22,17181368489),(24,563017029805056045),(25,9003056067342853505173),(27,623994323909180582197724250245),(40,75264155684703895750516887),(43,74357498236005667501695111),(48,144128933447737351),(51,15089828479207433445385),(54,3837138962656239214599),(55,2292152472784079615701248995540996),(65,92369178460297),(66,131956429430928),(68,69827377356839),(76,628947897750361596845895303334),(87,16979255381),(88,4169432591649823129647),(90,9445746394416597680278),(96,9335092931777203462164),(98,563003834994483255),(99,1139531663682142356),(102,77682671429237805780639894),(104,139103321907369),(107,1121523314164293729),(110,100067639189659),(111,99517748904069),(123,3099287203109908037636),(129,72543814246061062355009672),(139,73753035303646265017843804),(148,92919001415815),(149,84023517582450822507331602),(178,104465886920839),(182,1040433780786299047),(185,633901773564598946642567602352),(190,8080619758073133826195),(200,5963285945831363350983996258435077),(206,122060555886739),(210,120960776315013),(213,17181409449),(228,17249050736),(242,405366852517666837),(270,2576118587844743103549962817945604),(271,70126183859670450447646854),(277,220455974060076),(287,4685909891720541315093),(289,490925898380771374),(293,10847144917140509089798),(295,604187585659805520469285044392),(296,100617327526020),(298,999917878961578119),(300,1067456477390913684),(303,1153060605110165669),(305,127006747828393),(307,30239925592079),(313,105015844151468),(319,1040455223477985427),(324,990909028627521669),(326,119687825367244666030006296),(327,1010193228048634083570570797104),(332,122106193763040056035655730),(338,1085481871150817420),(355,132504305901737),(364,2662693),(372,1148555359906676919),(373,103366241058964),(376,1112516665537896612),(378,140754468380820),(381,9408965512751395758175),(382,9002826357371028406420),(390,104465886920854),(394,382835107532316694),(399,761192459799789700),(400,77380587588822432740606096),(401,30829748429675369062522886),(406,563017031214342189),(407,10847144930335655264275),(409,136904768676053),(410,9076897086833086128283),(411,391859900516605972),(417,9482671389616916078727),(419,2097321),(422,16980091054),(430,9445872513900344991932),(431,16980287669),(437,132506252140713),(439,414377897445457925),(440,9445872510601608790190),(442,17114325164),(450,140202632241302),(451,8523220013702877814871),(455,4686035998007800537120),(458,77682782190773638266167432),(466,32989308690452),(490,224306412503116),(496,5152341178370925285346085134778534),(503,1216014784571498502),(512,348491185593017248962010556596039350394905),(519,999903582559240334),(523,38387453479846891496267846),(525,4868332965187901954337640759476366),(537,436900846203306001),(540,563003284902903825),(542,9445872508950931865769),(543,30830818381368988665061396),(549,123709689569425),(551,16980517084),(552,1153058409308496085),(553,563003285440184340),(554,1071984270166769830),(555,1157518019946799189),(562,14351972260597132320786),(568,981902380739747991),(571,140754199961769),(578,73753035303675407981904021),(580,990910679573102740),(584,9261364524272049627284),(601,999917878962077846),(604,135802303979668),(624,14757823148216879308818),(625,1139531663681945745),(632,9408852908469007302810),(642,140203907670182),(649,8781695141205171814550),(653,633899657538379061644565561512),(670,572024230469156911),(695,70126220505421030774726681),(704,9445818456959310561485),(706,26106183779),(711,140754468642997),(714,129757942939812),(717,1153061709118423223),(719,4095650118955552137298),(721,1139548159443656878),(722,4501505510174120886311),(730,192970331111500),(734,1148557009912176828),(736,68725181653069),(752,95119098388615),(757,16175079605),(763,73753182904654541010378920),(765,633898146676441616215547707565),(768,9003029034199143522468),(780,17114603689),(781,103366375415977),(791,1148555360443424943),(794,1153061709319946447),(802,12282405033),(807,118758598451348),(808,1148553161084838065),(811,9445818464106941382829),(812,1099010816069132452),(827,34088551882774),(836,1022438075987951764),(867,37783101318059662709833774),(868,140754200363224),(869,4649007398023202455628),(876,614091105568215151004958228632),(884,1153058410180960425),(885,1099010816069132484),(890,9445818456959444811981),(897,1153060608667254972),(899,382838957635182617),(901,17181425833),(903,1139538264241578153),(909,47832917008403),(910,1013431976379195575),(912,77682892871240829436764310),(917,1153061708313116862),(918,283758665985802284),(921,418881500093194260),(922,131404123218092),(929,102266125279367),(930,9335174032859749687509),(932,120960574783635),(935,252566065286988412263367589892),(940,342311506039324676),(941,213856219611140),(942,216055242866692),(943,5192923329947298441580963664027742),(944,218254266122244),(945,1121526065158439108),(946,213858904293420),(947,222652312633348),(948,127005875339414),(949,224851335888900),(950,18135842856281025699545094),(952,68726725247027),(953,391858251249393671),(954,15089828512194930057237),(955,990896384243998868),(956,9408695262138332397718),(957,3186959),(958,118759537975432),(959,16175079607),(960,3318031),(962,3252501),(963,137451571470517),(964,3350805),(966,3252503),(967,1085475274483900564),(968,139104663568468),(969,3350807),(972,3318043),(973,140754468700334),(975,508963937866588197),(977,74357830281905344559308966),(978,3318049),(979,1783487578738401321),(981,3219749),(982,3252517),(983,792729751416569992),(985,3350821),(986,3186983),(988,3252519),(989,3285287),(991,140754468946125),(992,216057927548972),(993,213861052039244),(994,217707194990636),(995,88254721026087579625398276),(996,222105241501740),(997,224854020571180),(1000,1044938479455510664),(1001,633901772974231055597194109078),(1003,423386196346060807),(1007,3350845),(1008,55313890842610679671480414),(1013,3350847),(1014,1076464776828543126),(1015,123710025187532),(1016,3219781),(1017,490925348289396781),(1018,140199880671404),(1019,140754468397225),(1021,3187015),(1023,3252551),(1024,3285319),(1025,3318087),(1027,222657145061452),(1028,14942268070955837972498),(1029,217709342736460),(1030,14647120165776485146642),(1031,76775645023116464361906326),(1032,15052948535398095282194),(1033,74357498236005667501957255),(1034,999912929481638033),(1035,2990417),(1036,140204712902839),(1037,26643054691),(1038,27381252195),(1039,26374619235),(1040,27112816739),(1041,77380587606836832323993769),(1043,1148541612655550612),(1044,9445854485756463677593),(1045,1783494178157273166),(1046,3318109),(1048,6715425574331791884309),(1049,74961665921338909469622419),(1050,3318111),(1051,1040435979809554582),(1053,423386197420032007),(1054,100615582834820),(1055,8560329705973257527462),(1056,572007736318550042),(1057,2089084),(1059,88253540411943916274876420),(1060,7231862348606625349765),(1061,5192923329947888935600837761532072),(1062,563000534983155748),(1064,33854018585810625662386222),(1066,117112149426308),(1067,4169432557562009690129),(1068,508960090381033489),(1070,17181958359),(1071,140750106321041),(1072,3136266277794537988117),(1073,139103321907345),(1074,626467785914823264191076696196),(1075,139104597319900),(1085,15101305038),(1097,70126220951341721758015622),(1098,1044962121438535813),(1105,103365637120155),(1107,626473528496969908161036492948),(1109,572024230469419055),(1111,119861063303365),(1112,4685981960860659482665),(1156,4132561606655657492524),(1157,140754200354985),(1159,463924093772251215),(1160,8855473083358559150134),(1161,1139548160517644476),(1162,127005875413142),(1163,83023128215684),(1164,69827377741886),(1165,51682885672982),(1166,95118830026900),(1167,563009333223923780),(1168,69825297276990),(1169,108313439240333),(1170,382838957366747161),(1171,8264952076524132671509),(1172,113260906021007),(1173,1071984270166614182),(1174,391843406298685460),(1175,1153060609002791125),(1176,999899734268543126),(1177,77380144848943670346776751),(1178,51682885394454),(1179,117107988676740),(1180,1153058409308422313),(1181,896320791733649543),(1182,1153060609204125884),(1183,9408839395470833500310),(1184,2231322579063310783879495375011844),(1185,10268893316),(1186,17114587340),(1188,141303955292256),(1189,1139548161390117045),(1190,1564844),(1191,136903761535060),(1192,136903761535072),(1193,119307280253024),(1194,119305065463832),(1195,1148557009576755388),(1196,141303955308668),(1197,2576014589999930154452790685089798),(1198,51682885673030),(1199,9445854497302006997205),(1200,77380661375804228358357142),(1201,4464621033075656753200),(1202,119307280056406),(1203,140200014823574),(1204,140200014921878),(1205,968378385771675798),(1206,1139547611433017497),(1207,1108009217821393049),(1208,572017632124526614),(1209,563003285574426692),(1210,9445881522748867313852),(1211,1121530463137759401),(1212,117110136520878),(1213,3172948079714691497988),(1214,139103724544169),(1215,30240126828564),(1216,136905774579798),(1217,1153060609002799292),(1218,3320765255823988736044),(1219,16711950551),(1220,1153058410180837559),(1221,134153036538003),(1222,1098995419684708499),(1223,1153054008510218409),(1224,184665178586136583),(1225,16175079593),(1226,9445881522748867059900),(1227,17181958320),(1228,17181409452),(1229,1148522370866495638),(1230,314467601165946955474302836745),(1231,12282306695),(1232,34156250045217882449068076),(1233,270245118056177705),(1235,1108020210789826710),(1236,1139529467276443796),(1237,121510666346702),(1238,14832804046),(1239,105015844151461),(1240,16980517069),(1241,47834460618772),(1242,119307280253014),(1243,139100503318676),(1244,855784546259771542),(1245,140200551833772),(1246,9076770979995400429718),(1247,139104395690153),(1248,69825498669118),(1249,116010759012502),(1250,1157564203730411625),(1251,1130504121851306078),(1252,118758598451335),(1253,140204444647640),(1254,572019281996005438),(1255,140204243296478),(1256,140203907276969),(1257,990895282383364229),(1258,1044931332160143496),(1259,118759403757704),(1260,17181941936),(1261,121504424476732),(1262,69827377725500),(1263,136905708208297),(1264,12617900199),(1265,118757524570245),(1266,623995533130310265680986210468),(1267,76775054650753708889129102),(1268,45633759518740),(1269,2576145824943828100149078040698901),(1270,140754468872405),(1271,105007051849766),(1272,34088551882790),(1273,9445881522749001547998),(1274,104463134875671),(1275,31133160660864922755940356),(1276,2140029502323630850052),(1277,76171329727821077353693380),(1278,120960977109132),(1279,5152356035465265054677792481231003),(1280,98530332310453589293457414),(1281,12819292332),(1282,1148555359436914863),(1283,91812912316438),(1284,76171182117836391251017861),(1285,32989040255012),(1286,9408961000907847622825),(1287,572010484829167686),(1288,9445881522749270048990),(1289,140202498285778),(1290,16980336855),(1291,1139538264241840292),(1292,134152566751405),(1293,414377898519330841),(1294,130300517498972),(1295,130300651741276),(1296,75566866777478066511241399),(1297,75566940623001156706558099),(1298,135252212596886),(1299,12752126013),(1300,405366852517666820),(1301,1107986125593870486),(1302,100617327853740),(1303,140754200477865),(1304,69827377856604),(1305,76473634987712128990462130),(1306,69822679752751),(1307,572025878663045180),(1308,90713266470932),(1309,140204713083100),(1310,17181843639),(1311,936845491127328910),(1312,140754200477928),(1313,1121500773102297238),(1314,140204578291884),(1315,4685909891719534927897),(1316,30240126844950),(1317,1564861),(1318,2097328),(1319,508960090515308561),(1320,1153058410315186357),(1321,140750106255527),(1322,414377898519330836),(1323,468430989786751023),(1324,77380439978843247753199768),(1325,9003056067342384013476),(1326,140204444541135),(1327,855780694613246044),(1328,436871705521209361),(1329,860244157368016937),(1330,8892402627796626964589),(1331,83015275585556),(1332,563017029805252677),(1333,4132561614353581309996),(1334,1098981675319574661),(1335,563009333223923732),(1336,73753035303672658129092740),(1337,9076838540038198648975),(1338,572010485164728352),(1339,99517815898244),(1340,9002984003701568995476),(1342,120958897053836),(1343,382836208453320729),(1344,104466222489745),(1345,127004800630824),(1346,1098981675453817005),(1347,14295687315),(1348,140204511797470),(1349,563000534983155732),(1350,32989040254996),(1351,12685058222),(1352,68725651431484),(1353,563003285440069692),(1354,126455112474729),(1355,9003056067342383816868),(1356,623994324093810174514926264453),(1357,382843355278901268),(1358,1098977826827509908),(1359,382835108740366361),(1361,1139534415213011077),(1362,8707709976289488437393),(1363,79172421296209),(1364,1121500773102272665),(1365,140204511772897),(1366,1139547611298848937),(1367,9335178535359059820717),(1368,9445818464106941358256),(1369,623995533130310265681993105540),(1370,16980279383),(1371,122058542596243),(1372,103366375317649),(1373,391858252256043033),(1375,4612122915425703338009),(1376,1153058408033067177),(1377,563003286044188704),(1378,9408965512754617868478),(1379,247720521641435143),(1380,1765445692438265902),(1381,4990062092083231716643599101255849),(1382,1153061709319823535),(1383,238708374114467845),(1384,9002984002601855197205),(1386,69823731201487537983512728),(1387,8892375605650314944687),(1388,391851654179504153),(1389,1044959372659425413),(1390,1121531562716471449),(1391,495453140528291910),(1392,1139529467276443801),(1393,120960977436820),(1394,4686017992406793510960),(1395,4058752127208035762198),(1396,140750240522385),(1397,4990064567963310287404147288637574),(1398,140204713025727),(1399,140754602655889),(1400,3136320334185749331972),(1401,5152326314623028769999547864760324),(1402,69826371084375),(1404,572024230469492830),(1405,1153058410315129045),(1406,1121530463808970977),(1407,136904701427878),(1408,77077544414117043620905126),(1409,9445813961054250926224),(1410,140754468839612),(1411,118209782145156),(1412,1080995317645164711),(1413,79167588868105),(1414,140754200461543),(1415,1548462),(1416,4464575966839121977352),(1417,1107994922022486151),(1418,1144046262788087982),(1419,1044962118283944007),(1420,572019281995980887),(1421,140754200477912),(1422,1071984270166646959),(1423,4058752127206894788649),(1424,4685981958109665878057),(1425,17114734773),(1426,17181368496),(1427,69827377872990),(1428,17181843644),(1429,9445818456959042117839),(1430,1153045214363582679),(1431,609136019573621941037767655577),(1432,73753072152125359902728340),(1434,118757524684933),(1435,16711999704),(1436,1153056756819443887),(1437,17181352081),(1439,27204041026120535947534340),(1440,16711999713),(1441,140753663131831),(1442,9445881522749001294014),(1443,31131979875570177766735876),(1444,9408965508355497320620),(1445,140200014921894),(1446,103366240837765),(1447,120958897053844),(1448,126451958226985),(1449,1153060609606951100),(1450,8855473099851636269140),(1452,572025879736934494),(1453,124807187701924),(1454,9408915964910768808070),(1455,77380661420849018577494191),(1456,631424986976148929156377723030),(1457,17180385341),(1459,3837386691973973352455),(1460,9372026932528314458153),(1461,16712081624),(1462,999899734134145169),(1463,1108016912255041711),(1464,1040435979809628310),(1465,12752126126),(1466,127008694263961),(1467,120956212314173),(1468,122058073038998),(1469,140749770711193),(1470,42041784819391696973237511897744130128),(1471,69826370822199),(1472,34154294447124747430969348),(1473,140203907670055),(1474,792725353370058887),(1475,131951059410985),(1476,558479892791279653),(1477,9003002018649968648388),(1478,1139534415213011092),(1479,436871705521192977),(1480,12483698833),(1481,1108016365787996358),(1482,1112507869511753861),(1483,12282282134),(1484,140754200232119),(1485,118759537975444),(1486,69827377872958),(1487,77380661402831873436532908),(1488,37783101318059662709923844),(1489,131949516365865),(1490,17249017952),(1491,1130537662727880868),(1492,558480992504234021),(1493,1787959290313760772),(1494,11811676221),(1495,1837530776884428881),(1496,12147925126),(1497,9261373529272213880982),(1498,1153054008375984300),(1499,14429888659),(1500,1116994974048518160),(1501,212944427136656475319624056836),(1502,3173083187703512612868),(1503,2287643990609495269397),(1504,4575283472122610548780),(1505,490942942623146004),(1506,37782363340203724858834988),(1507,34088551653395),(1508,135254360121522),(1509,14429905077),(1510,53332421550148),(1511,572010485097603104),(1512,140204712583337),(1513,1153061709319692478),(1514,17114833111),(1515,12818825270),(1516,1148540514956067020),(1517,999917327528108167),(1518,4685972947613352853567),(1519,468430992672219143),(1520,3837386691973973729321),(1521,9003002018649834406069),(1522,1139529467276443829),(1523,567488191758958631),(1524,14967038156),(1525,247725470047715335),(1527,37782068160772245918105604),(1528,140754602655920),(1529,38083487882363923601915926),(1530,2555799030065094259274660068925462),(1531,508960090381459488),(1532,4685981960860727042128),(1533,274751466596843564),(1534,4612172457768168833068),(1535,74357719601440902302277839),(1536,567488191557648428),(1537,567488191758975020),(1538,140750106263615),(1539,314454301432251563378183651334),(1540,972895730905170070),(1541,68725651243067),(1542,9408965508355497582782),(1543,14429642884),(1544,69827176046639),(1545,69825297096763),(1546,53500612897255211049230374),(1547,140203907317936),(1548,167679415926828),(1549,4132331908230449299472),(1550,3542180230654153293840),(1551,1098981675453816980),(1552,9445854496201957490784),(1553,3837386676580274069545),(1555,247725470584791078),(1556,68725651152941),(1557,382828510462550021),(1558,3837386691975785865248),(1559,1135029716073300092),(1560,117661570228367),(1561,77380661380308928101482672),(1562,139100503318692),(1564,2515249074903823188992562502352900),(1565,96114288681857373186736174),(1566,140203907670214),(1567,69825297104955),(1568,141295700902000),(1569,9003002018100078477460),(1570,572024229395554336),(1571,9002898420463094104198),(1572,468396903785209861),(1574,9003002017000365523125),(1575,990910129817288885),(1576,468400752277233669),(1577,972895723387936791),(1578,9076798002144061317270),(1579,572024229395554366),(1580,69826370846779),(1581,1085481321462112396),(1582,1085494518219399313),(1583,83572547723273),(1584,1153054008510218413),(1585,9187519003380944634008),(1586,15053047628335000698926),(1587,76473450268042321884119185),(1588,68725584339004),(1589,131956831363177),(1590,103912372674652),(1591,8191327264458147291268),(1592,9076798001594171441302),(1593,50583642480708),(1594,16980353230),(1595,1148553161084747948),(1596,14295687349),(1597,1153054008510218385),(1598,936845489248256133),(1599,1153060609002537147),(1600,1824027674583752780),(1601,1783495277937418316),(1602,1004420928631717972),(1603,1121517267924459668),(1604,14967038078),(1605,140202162446514),(1606,8523395679932774531204),(1607,77078245480477032680317118),(1608,16174760113),(1609,9076798001593969074199),(1610,9297978721614351212598),(1611,12148048020),(1612,17181351952),(1613,120409140920460),(1614,609136625549358428175966994566),(1615,633902378359595187678180262094),(1616,140202162446517),(1617,990904630581035153),(1618,1144046262788169902),(1619,1468220762757849127),(1620,200665972908036),(1621,4132561606656395673604),(1622,277331515423093440838376136765),(1623,463901001544548359),(1624,2089231806845254059076751080964100),(1625,42374132388109497791028127430919815206),(1626,131407076188294),(1627,1153058410180829337),(1628,9187451443338951557268),(1629,1130507972356915350),(1630,9335065929974743072916),(1631,4685909895568966672416),(1633,4169459613796068098093),(1634,16980517047),(1635,140203907670193),(1636,126457663250569),(1637,131404995559591),(1638,252566971723193293342576549927),(1639,855780146803818641),(1640,139104933036248),(1641,1153060609002537137),(1642,17114800344),(1643,4169450606599229276177),(1644,12148162713),(1645,609136020532996765652402487430),(1646,9187514495383337353363),(1647,131952670613609),(1648,104466155225230),(1649,8855513613009849483408),(1650,1044937379474096264),(1651,9372026945722454581353),(1652,118757524668551),(1653,122060489080982),(1654,238718270792957957),(1655,140204712976573),(1656,104466222522513),(1657,1080956277666685031),(1658,103366241132692),(1659,9003096603038974386349),(1660,8855446054064213532768),(1661,9187550532977523703905),(1662,116562259910788),(1663,84122707042437),(1664,136905037242564),(1665,9076770979996407218326),(1666,1121523314097315975),(1667,124807321936022),(1668,2097297),(1669,17114833109),(1671,136905171460193),(1673,572019281391935567),(1674,17181958366),(1675,29139474219027),(1676,12148162693),(1677,104466222629009),(1678,391830761445163027),(1679,9445872506202488479932),(1680,999903582089298055),(1682,563003285842878496),(1683,52232909922324),(1684,423386199231766535),(1685,1126036811544150194),(1686,1121520017173348505),(1687,9003002018649834406021),(1688,9187469459386929922181),(1689,118758598451333),(1690,1153060609606975708),(1691,990909030104211590),(1692,549493036112338997),(1694,1076482369484349590),(1696,990910679573217428),(1697,9335151503864080212132),(1698,139103053717710),(1699,9445881521099398504670),(1700,441397847553171511),(1701,1153060609606951132),(1702,9445881514501254799550),(1703,9445881516150522241214),(1704,139102718173331),(1705,8523368657784919343254),(1706,1067452079008948356),(1707,16980476129),(1708,76471310283556749046374424),(1710,77380587606836832323993745),(1711,77078097838972647616594086),(1712,140754468946140),(1713,119860794851527),(1714,1153061708313141438),(1715,1153061708312993982),(1716,1153061708514320574),(1718,1787953244006555652),(1719,9335065929974743187604),(1720,9335178535359059959996),(1721,140754200232105),(1722,9076770979996205965462),(1723,1121518367436087446),(1725,9002984002601856114836),(1726,136904768757913),(1728,9445854496203099398360),(1729,140754200355032),(1730,9076798002144061571207),(1731,999917878962151559),(1732,1121518367436087431),(1733,5152341178370962201361577613508743),(1734,9076838537839242788999),(1735,8744680027829260558468),(1736,17181909223),(1738,1121499673456427156),(1739,81917643235378),(1740,508960090515251217),(1741,74357129229057803783684231),(1742,139102651064473),(1743,12617908396),(1745,114905475432540),(1746,999912929481638023),(1747,1130525566757953671),(1749,572025879736934462),(1750,12148088980),(1752,120958427021460),(1753,9445818463007429755049),(1754,9003002018649833898131),(1755,138554573168781),(1757,1135039063399170237),(1759,77682819084261787967070377),(1760,1153061709319905468),(1761,1085480221950484616),(1763,77380144848956864620781744),(1764,103913848496181),(1766,1837535725022232626),(1768,1108005919353659542),(1770,74357424381469331744301206),(1773,7932955736241568268438),(1774,752176461297090601),(1775,9335065929974743187652),(1777,118761551241366),(1779,3837386660635610390535),(1780,3210116305033915269145),(1781,423386197419933718),(1783,10268876934),(1784,1144046262788145329),(1786,1040435979809603750),(1787,47834460635158),(1788,9408911461862038323398),(1789,71939646596776409890603142),(1790,1837528577726980174),(1791,38386715538020300621275180),(1794,127006882062505),(1795,17114603735),(1797,1842018980395655174),(1798,423386197889835033),(1800,77380587633871626241040558),(1803,74961665921338909469622420),(1806,1764713253186827332293595865694212),(1807,563000534513369133),(1809,1153059509826412719),(1810,391858251249369095),(1813,139100503318697),(1820,4612176961917619044372),(1822,468412297619251205),(1823,12752224305),(1824,136904701567129),(1825,1153061705090981983),(1826,631423777755100336306609701014),(1827,140200551882933),(1828,4686036006804967399511),(1829,572025879535558743),(1830,140204444549301),(1831,563003285574426644),(1834,117110136447129),(1842,175378145067084),(1843,140204444663977),(1845,1121530462130856105),(1847,17181941950),(1848,1010197458956893768208167018518),(1849,508960089911697440),(1850,1148557009979580604),(1852,9445881522748867125436),(1853,9261364524271848161428),(1854,9408979023553701068989),(1856,1153045214430691535),(1858,4612122914324513988628),(1859,972870438513442949),(1861,121510263562405),(1862,7305658333200229924999),(1864,17114300592),(1865,1085491219885859022),(1867,1153058410180968631),(1868,463901001544704022),(1870,47833453633555),(1872,33539064520742),(1873,391843405828882440),(1875,423386199231766547),(1877,118207768879236),(1881,47832447107091),(1882,563017029335531597),(1886,972895729159970963),(1887,1013427024415490181),(1889,131947905556497),(1890,1148557009912447198),(1891,563003286044188752),(1893,9408852905719624155286),(1894,1153054010859307213),(1895,53332421533776),(1896,508963937866604583),(1898,307043285955930541509908742220),(1901,53332622811168),(1903,30829305680793252013326340),(1904,191870819483724),(1907,885524789128048197636),(1909,9445854496202494558262),(1910,132506252427473),(1911,572017632325853246),(1914,4095636590559383044100),(1915,17114833087),(1916,495453140528029734),(1917,4058752127205888016406),(1918,4058752127205888040982),(1919,572013781216305199),(1920,9445746396616157954201),(1922,968389931113570457),(1923,3542193746401240399948),(1924,18135842874295424141901830),(1925,314474552341826793549437788213),(1926,4686022496006420889679),(1927,8560329705974398263431),(1929,1783478785128718412),(1933,391847256133115929),(1934,130857387352233),(1935,572025878663061566),(1936,117661570228361),(1938,3763541157889266212870),(1939,459421593857802316),(1941,16577372313),(1942,463904850171043881),(1944,382835107062530056),(1946,463901001746030614),(1947,3800421122591875735577),(1948,972895727280881811),(1950,4685972946511357853718),(1951,562982392705753108),(1952,9445881521099197178046),(1953,423386197419933721),(1954,3837138962656239230993),(1955,3763487110841554223108),(1957,116561924366485),(1958,3210048751038498021398),(1959,73753182904654541010337960),(1960,549493036447842323),(1961,1787996129121157170),(1964,423386199232012307),(1966,9187491977934352736390),(1968,118207768854664),(1969,118210252169382),(1970,1108020211259728038),(1971,13826097307),(1972,68726725238869),(1973,968378385771577497),(1974,135802303979684),(1975,463904850170945558),(1977,126457663250599),(1979,69827377856572),(1980,609133602681357503401523060756),(1982,14429905062),(1983,65289926976209045049811054),(1985,972861642219069575),(1986,851249055224209428),(1987,126457663250575),(1988,2089231806845364757556692634509333),(1989,17531453733450004876681220),(1990,563003286044237904),(1991,222852783928994738480156295172),(1992,68723436593188),(1993,572024229798355023),(1994,200664764760108),(1996,3837206520499544596488),(1997,143617668984422448746939432964),(1998,3800452665381587591190),(1999,68726725271643),(2001,15053106176229332729888),(2002,1842020078028251140),(2003,1148555359906676951),(2004,68726724976693),(2005,309517654139239919536151314476),(2007,27203708975711765798461486),(2008,453124442311629951161336578135),(2009,55313042229327946379411543),(2014,391843405828792327),(2015,626472621544323758562007515284),(2016,633900261816965557705730359389),(2019,4612235519711716900941),(2020,1010196855158192875277879296077),(2022,563017029469773901),(2023,990900232534524037),(2025,554003234286264358),(2026,4685981958661636603942),(2027,558479892791279660),(2029,15052980065543490486348),(2030,14647106637931078631428),(2031,2140029502325107499012),(2032,468430991934283783),(2033,468430992672546863),(2035,563017030140862524),(2037,4169432579004164341805),(2038,105014568083509),(2039,14647097629632178044934),(2040,391835709247488007),(2041,558479892791304238),(2043,508963938873499696),(2048,15089828495700107870212),(2049,9408979023552627589310),(2051,123616465476733266517180420),(2055,441403896880578610),(2056,572025878461669447),(2057,572025877991931983),(2070,184661330094096391),(2073,88255421988844984502124548),(2076,4501505510174121058354),(2084,76473708689117831549845656),(2091,1837538475210555468),(2093,17282053177007426723718187985863229444),(2095,17181409463),(2096,3136315798696392441860),(2100,69825297080375),(2102,1992356458997481521156),(2105,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13be200874d1199 0x26a422c89eb0935 0x14cc071849309ae 0x1d2c3a688d10b3a) (w 0x269622c849a928f 0x22c4d4c175001d 0x15b4279818f0326 0x11443582130c7a)) (q (w 0x298424f89710072 0x17344f5899d15e6 0x237c1ac83871132 0x13bc29989471176) (w 0x1c24071859d015e 0x10043a580c101d6 0x126c22c8fbe870f 0x100605788e10926))) (q (q (w 0x26421c3c38711a5 0xe1c45444ef8242 0x1a6c1ac8822870f 0x18f628f90490e9a) (w 0x14ac31e8fbf11b5 0x11422c8a47093e 0x124c1008edf0ee6 0xaf40918305015e)) (q (w 0x18f678d836706c6 0xe6a411c1b11c39 0x346c43748998e9a 0x63c10a817700d6) (w 0x7546038525050e 0x227467c88db072e 0x20ec77a486f9132 0x21bc2998a4712e2)))) (q (q (q (w 0xd8c1b2863d06b2 0x38c0578f1b060a 0x39407582bd0246 0x23dc29984008c7b) (w 0x1e44470852510ce 0x38c2ce80af0c7a 0x30606083870246 0x3c6c200c3631cdd)) (q (w 0x306060874b070e 0x48c6f587d70439 0x30606088a8843b 0x3362ec80cd1d2d) (w 0x2c321c3c6911559 0x30431ec7470d22 0x1e461ae83dc8183 0x208a3ebc37d1ab9))) (q (q (w 0x30446b4823857a 0x30e2060cab51a16 0x157c7624867880a 0x16f43c8486f8c52) (w 0x1a44566886f069a 0x126a2dec7310db6 0x21be29b879188c2 0x1e0e3ad878301e9)) (q (w 0x22663c1801b05c1 0x220244ec4631eb1 0x118c24d40c18182 0x1e0a4a3c78320da) (w 0x7444f849918186 0x424060499d86ce 0x3f4086800e93d7 0x1d3474088ae94f7))))) (q (q (q (q (w 0x35bc2348cbd0a2e 0x27ae06089eb0996 0x1f2a550c589091d 0x1c6c44e8e7104ca) (w 0x301c23181251d66 0x25fc546823d057a 0x2ad60938bea955b 0xa62556c2bd155a)) (q (w 0x1c6c0ea84950ece 0x3a8462c8c130606 0x25fc0d98aad06ca 0x27ac4664495857a) (w 0x2af63e58c6493d7 0x226615e88991519 0x1c0c36f85f91769 0x15dc0d146df8e02))) (q (q (w 0x2b4e34c8658959b 0xa12579c0190369 0x173c1274af78c4e 0x1a34187424f8be2) (w 0x48c5304b338cfe 0x2d5e08782f4967b 0x39f25b2c4cd19a1 0x1a3a1abc35706ea)) (q (w 0x29844344bb588d2 0x2fb61ab8dc097d7 0x309634d85251a69 0x352c21e86dd115d) (w 0x30de50385be887b 0xd241a68c911265 0x24ce2a18d468693 0x35a2625c10f05dd)))) (q (q (q (w 0x351421e4c658702 0x32f63dc8852887b 0x2b62660c6051acd 0x2c1468f4ad983ae) (w 0x7dc1e385c2960b 0xd645824cf98c5a 0x343633f848e960b 0x377a688c4cd0d91)) (q (w 0x19ec3a24d238d0a 0x1c042c48d228e8b 0x162628b869b1a3e 0x377c34287bf07b9) (w 0x16243a24d1f915e 0x132428b869b0e02 0x23442e488ce8a2f 0x1d161b287c88b13))) (q (q (w 0x3142691c3631c85 0x304c44e87831fe6 0xaf455a8533133a 0x22741b2895a9a77) (w 0x301a4adc2bd156a 0x256c1708ab5187e 0x1e0a4adc2bd113a 0x33043214783913a)) (q (w 0x227c6798bf1050e 0x17946a28b450d5a 0x229477b897512ae 0x39e244fc69b1142) (w 0x21e2452c3590d36 0x35744838b6919ae 0x1c0c2f285ff129a 0x22da4abc69b0a4a)))))) (q (q (q (q (q (w 0x339c4ab49758b1e 0x27b41ac889f114a 0x2be41928368913f 0x4dc5cb4325939a) (w 0x255e7618872914b 0x1b3438b83631aba 0x15c42b984f30e02 0x227c1ac85330d36)) (q (w 0x34ec24a4b4593da 0x125629985cd12b6 0xd8c34d8d5d10d1 0x13cc38086cd0e2e) (w 0x1a6c5a28571149e 0x2d161ac889f0a66 0x2ab25cbc1f91be9 0x14cc4ad8c131a76))) (q (q (w 0x228405786e719be 0x22845ab88b29143 0x22860a7905f1186 0x21cc29287d70f35) (w 0x1a6c450888b034e 0x22861438c048faf 0x1254459d05f1171 0x53c05786e7112e)) (q (w 0x256c5ab88a892b7 0x69c6ae887092b7 0x2be438b888906c6 0x30429287010d9a) (w 0x3f52556c5330d36 0x163c5564b5783ae 0x227c4f687d712b6 0x123a3ebcb4506b2)))) (q (q (q (w 0x178c425489f821e 0x1a6c2ce8ae50bca 0x39e447d484b8d72 0x256e3eb83590d36) (w 0x181c42588a10e29 0x17fc36689eb11e6 0x23d434d87030e02 0x256c1ac89ed0fae)) (q (w 0x212e3038efc8faf 0x163e292858f0fad 0x244a283cee10a0d 0x1cc0b147d7938e) (w 0x256e0348fa49143 0x2b3a4e3c89d2001 0x14cc65f49eb80d2 0x27341328324955b))) (q (q (w 0xbfc4b843259faa 0x1c4c1368616968b 0x248633289210c2f 0x126424d80431e49) (w 0x48c63c88b8980b 0x304e46788810182 0xde461fccf1106d 0x158c0e4858e9983)) (q (w 0x2be47d888b88393 0x39941924cd796ae 0x181c5ab890f15ea 0x23441e8768864b) (w 0x339e08481930512 0x192c09b85e50fad 0x339c5c388690876 0x233c45484951172))))) (q (q (q (q (w 0x335c292835906be 0x18dc0a780af0dce 0x1cdc46b88970392 0x235c29985630b1e) (w 0x7262b1858f0e6e 0x14cc57c86650649 0xc9421b8b7c864b 0x2f92192c5330c0e)) (q (w 0x233c24d80c108b2 0xd6429983251826 0x235c46884d70a4a 0x1ae434d8493112e) (w 0x158c2c7874b0e6e 0x27142c741c98392 0x3a0e4c1c90ac6 0x1d2c6d943258072))) (q (q (w 0x228c048800e892b 0x4a40c9818f0e92 0x724292810906b2 0x1f5e0928fdc8b1f) (w 0x6d2451c6830b85 0x3943b549c58036 0xc6c5468b7d81d6 0x12625f2c7eb06da)) (q (w 0x118426f8af52072 0xaf406088890a0e 0x32fc05786e705ae 0x22442998edb0ae2) (w 0x21f226fc58f1a16 0x163c26f8c1386be 0x3b6c230886689bf 0x127c24d85730ae2)))) (q (q (q (w 0x89c18d8f0890cf 0x1d7413287e306da 0xaf478d80e5060a 0x219c2998dad116e) (w 0x5740718fbd0026 0x1b9c26f812302b2 0x137e68581c90402 0x2732433c74b13d9)) (q (w 0x222c7ea8607168a 0xb5c060888910ce 0x163c68588910a66 0x27b24e6c58f1826) (w 0x2d1637389ed9882 0x16a47a380eb087d 0x241a609c045081a 0x1b9c609897113da))) (q (q (w 0x127c44e81c90402 0x31044ba49ed8246 0x32f40f149758dce 0x25c420685a91242) (w 0x72410089ed12ea 0x48c24f80450936 0x19041f683d492eb 0x24045d783b50ada)) (q (w 0x304c060897117ca 0x126c230804505ae 0x37ac7068265093e 0x36b24f6c89d0246) (w 0x22de45b8be5822a 0xf04609c8030f79 0x22dc6898af903c6 0x114332897513da))))))) (q (q (q (q (q (q (w 0x37ac24f849b04ca 0x163c0e482011c1a 0x25d64e681231a16 0x2e43a583f70835) (w 0x26c0e78d5d017a 0xc141b180750bc2 0xa2415e8f1b001e 0xd6429287490562)) (q (w 0x25d42998879116e 0x137c4e68123034e 0x342c0e485630d36 0x106e5e881c887ef) (w 0x21f226fcfb31115 0xfdc43f81c91c56 0x331426f45e18b1e 0x178416b80c11112))) (q (q (w 0x21fc6ac841b1122 0x3a20dc3f70b1e 0x1d243bb84df8226 0x22e44cf837906b2) (w 0x15c427983f70392 0xac41ac83968bc3 0x22de5eb887d90f2 0x141e29685310a0d)) (q (w 0x38fa4bacb45120d 0x141c1f6864b06b2 0x2f5c05786e70aea 0x10ec43e45078a66) (w 0x342c5eb89750a0e 0x178429983f70392 0x17861d985b08a0f 0x21ca43ec3f71171)))) (q (q (q (w 0x7241ac89bf1572 0x21f420d8507034e 0x21e45eb8a8090e7 0x342c43983591f66) (w 0x141c0d383f70392 0x22da439c87d0836 0x206629585331032 0x21cc43883591571)) (q (w 0x163c0e480c11032 0x106c28381a707ee 0x31ac1fbc35f10fa 0x141e4be8c6a8837) (w 0x1f4220dc8670835 0x17f404a807f0562 0xd6445381931226 0x30438785250212))) (q (q (w 0x106c2838587112a 0x219c1fb85c50392 0x1d3458281c9919a 0x11a450941c98392) (w 0x106e11b8ae487ef 0x127a283c0e51a39 0x3a9a2c7c1210776 0xeec573470f88c6)) (q (w 0x371c21e47d18242 0x72c1d78598887b 0x18c621186309033 0x8ca275c4eb0a51) (w 0x1b8c56b85b90bf6 0x331c7a086830dc2 0x17ee1bd873f0c3a 0x3baa439cb0f0731))))) (q (q (q (q (w 0x7bc2ec8721134e 0x1a4c39d8b0c8e43 0x128e25189c290fb 0x2e4a453c5f11aad) (w 0x22bc24348b78c3e 0x25d64f4847a9227 0x25f60f382b310e5 0x39aa4cfc1d11f35)) (q (w 0x2eac18249a78d26 0xaf407280eb133e 0x10a402480ac937f 0x2b60b0819f0336) (w 0x16ec2dc805b03f5 0x27362a88d149387 0xc5a4f4c6af1555 0x19c47b249ed80b6))) (q (q (w 0x1b742858d609427 0x147c69a450b8e9a 0x30d2540c74d0d32 0x2ce41a6425f84be) (w 0x2ae63a686870cf6 0x72455c851711a5 0x100438a45178e9a 0x145c47288a716aa)) (q (w 0x1b343a6825f0182 0x347a12fca810db6 0x12f45518c6f0a8e 0x1d3428588cb08ce) (w 0x22b212fc25f1192 0x2bc07180ef136e 0x464035815a8803 0xd646ae87d310da)))) (q (q (q (w 0x1a642ff8a030a3e 0x22142008d571136 0x1d3412f80d1015e 0x97e529830e81a3) (w 0x344501814b0fa5 0x1d341ac8d570bfe 0x161c0b685c281a3 0x34628f80d082db)) (q (w 0x1fdc4318b7b0641 0x147c068874d198a 0xc863488cb681a3 0x131428f854b0af5) (w 0x4e40b444018e9a 0x145e33d8bb28a17 0x1f4e29a860d0e31 0x37e21fbc51107ed))) (q (q (w 0x12623fbc6290786 0x562431cb27162e 0x400a453c15d0026 0x25aa456c6af0a92) (w 0x8c415c49b786f2 0x16c2824a81845e 0x1454243405b987a 0xcf44d14aa3915e)) (q (w 0x1e0e3c189469347 0x2bc24a3c4f707a9 0x11fc23d803b002e 0x12c255cc15902be) (w 0x22ea582c6810d1a 0x17ba586c8bd015e 0x165a58bc7cb109e 0xa042894b398ba2)))))) (q (q (q (q (q (w 0x2d1611681f5106e 0x2d5667d86051c95 0x32425bdc7511479 0x1340074b93859e) (w 0x19025d9cb35061a 0x15645ec4bd19342 0x165c6aa8762986b 0x2902620c5db0d26)) (q (w 0x17c45694a418bb6 0xfb61f68f0695a7 0x39d22dac5b50a75 0x3c45dd4c6f8db6) (w 0x39125ddc2bd01d2 0x68c35784250856 0x32f60748fee996f 0x3a465fc45f08f5))) (q (q (w 0x339e3528e6699af 0xa52520c7511481 0x329c2d54c199832 0x14642444ca78b5a) (w 0xfce1f9857a99e3 0x15ea679c5190af5 0x20b42814d1d8a12 0x118429b8d289a3f)) (q (w 0x3bc07285030ece 0x37d2416c82d01d6 0x2ddc3784d2986f2 0xc5a5bbc5e51b6e) (w 0x34d635b814b06f2 0x12ea69dc14b16d9 0x179c3774d3f8aba 0x16e413e86329a97)))) (q (q (q (w 0x1ffc653427d8b7e 0x17245ab4ca79016 0xe6c4d783a096af 0x2a262ae8a889aab) (w 0x355e21d82930c95 0x313635184f31899 0x33c20b6cb6f02d9 0x1a8c44f4cf18996)) (q (w 0x197434f8aa0913f 0x199424e4aa18cbe 0x2ed63708bb49ab3 0x356e7fb860d164d) (w 0x3da6b0c0e50eb9 0x32e238dc71b1e36 0x24322c6c2eb0b1a 0x1be41774cb989fa))) (q (q (w 0x3a34ec69d0d0e 0x13fc2ba46f999d2 0x22de1e188b69acf 0x1d4c26486951311) (w 0x35a64cf83049313 0x2e605f841f0171 0x35ca20fc2a1161d 0x28b45154d6b8ea6)) (q (w 0x139c21088ae945b 0x1acc2338c8d096e 0x16e421384b089cf 0x14fc2b64d6f8d66) (w 0x35ce3ab8d088a7f 0xf7202bc0571939 0x2e629185110172 0x20fa28ac5150b01))))) (q (q (q (q (w 0x37f437845818b0e 0x1274803840b109a 0x19b4160893501d6 0x35e617082e70cce) (w 0x197a6bfcfdb0ae1 0xcec4cf4d939bf6 0x2fce5f983029b43 0x36a61cd8c910ead)) (q (w 0x2ce634985871671 0x87a6d6c555115d 0xebc424421f8052 0x33c60848cf09093) (w 0xb9a6d7c3531b75 0x21526d9c239046e 0x33a40b5848b0052 0x30ca42ac51919e2))) (q (q (w 0x3c844ea4c338e7a 0x1c7c13e863301ae 0x1c9a06bc4270d4e 0x18345e249d59606) (w 0xf7429084869607 0xa041194db9915e 0xecc4de83169b7b 0x26f62d685ab039e)) (q (w 0x30b67398c2d194d 0x144a653c4c712ed 0x37062558b45162a 0x360a646cc0f1919) (w 0x95c6de4dc58986 0x36f619486610cbe 0x2a626e3c4251f0d 0x70c2c9859707f6)))) (q (q (q (w 0x34462ed8d109533 0x267a4e6c73b1399 0x15744e74dcb8586 0x374e1498f449b9f) (w 0x375e1b2836717f5 0x2f226d6c55b1b59 0x1aa45204bc98d56 0x2ca41518b0e9bb3)) (q (w 0x217a6f0ca4d1bbf 0x371220fcb25083e 0xcd44ff485f8ea6 0x27fe6ef839e866b) (w 0x334a6e7c6af1b9d 0x382669c2a3069a 0x2a8c1ee42d385a6 0x12d4276868e9547))) (q (q (w 0x1a3a069c0cf01a6 0x123427484e701b2 0x1a7c23380d30916 0x22da069c5870d66) (w 0x2c06940d98d66 0x52c35b84ba89cf 0x30f402d83ca89d3 0x13b63588c7680b7)) (q (w 0x22de336845f1ad1 0x12c261ec73f1a8d 0x31de35484bf08ce 0xf725efcbdf195d) (w 0x1d2c6694caf8ab6 0x35a6357863499a7 0x284639b86af1421 0x12ea6b4c7371ad1)))))))) (q (q (q (q (q (q (q (w 0x30b26f2c68d0616 0x173c06c4c2d979e 0x185e30b871681b3 0x11e20d5cb0f0355) (w 0x354a38bc0ed15e2 0x5141894d538792 0x24da0a2c6b705a2 0x245c6bb49378226)) (q (w 0x1d5428a49179b12 0x27f628889fc9aef 0x2ea6f5c69f1885 0x2c3c53e4ded8136) (w 0x327a53ec2a11722 0xebc6214c9f8dc2 0xa044f94df38d3e 0x37e636d87291c22))) (q (q (w 0x12fc6988917190d 0x5246cd491788ce 0x1294254872e9a63 0x366e14086328953) (w 0xff601783fd0761 0x37ee45481071101 0xc3a6b0c0eb1ac1 0x9241394e018d0e)) (q (w 0x332425b42738652 0x544bf4cc99aea 0x3382567cacf01d6 0x66a1b9cb9106e6) (w 0x10846474ce19252 0xa0418b44218796 0x2c7635a81f5163a 0xca6164832905dd)))) (q (q (q (w 0x35419480db16e1 0x33c5b840d58d42 0x1a3c1958331183e 0xb242c386b501aa) (w 0x3fc17940d58d42 0x8cc0e3859304ae 0x1a84164858703ea 0x33c18940db81aa)) (q (w 0x36e35a80db0592 0x71c2c9825705e5 0x50458e43298d42 0x35406d83290466) (w 0x37a06ac2c90b0e 0x36e35081cb0066 0x1ad40fc8b13107d 0x35400782c90b0e))) (q (q (w 0x36e164858701b6 0x3a06fc6a119ed 0xb244bc432b95b6 0xcc606d858715ae) (w 0xcae00781cb0655 0x3542c385bb03f2 0x165a4bcc6b501b6 0x1a3c0e383290906)) (q (w 0xc5c58a87231376 0x7e441f8059163a 0x1a8416485870656 0x25e435a80db01aa) (w 0xf2440940d58662 0x11b451940db8d6a 0x72c1d68598862f 0xb2469443298d42))))) (q (q (q (q (w 0x2a3a06ac0d50b66 0x307c54e834502da 0x35435082c90d6a 0x1b941ed86328657) (w 0x1a840e386008663 0x280c5478a8488db 0x170c14084838d42 0x3542c386b503f2)) (q (w 0xf722d9c2c9172e 0x5b2300c629176a 0x29b41a28a8f069e 0x16cc48a80cf001e) (w 0x1a8416486b50656 0xff42cc40cf81aa 0x220c057888481ab 0x1a840e38d4282db))) (q (q (w 0xd3e1bd83968657 0x234a2d9c8af0b21 0x1a7c2d9472399be 0x238405788ec8b67) (w 0x1ad41e38d5e9027 0x363c59c483f83f2 0x17442c388af0b66 0x2c5411886e491db)) (q (w 0x90e18d8242922b 0x25e61e08c130495 0x15861eb83d90ac1 0x17c43758e8b15a5) (w 0x228609a88a09377 0x1a840e58a7705dd 0x92c1824a3385d6 0x1c5c23f424b8606)))) (q (q (q (w 0x24641368b268e2f 0x29de0bb81a094db 0x2252542c73f18c9 0x1aac66848958ba6) (w 0xc863a38320953b 0x1c724c6c6a31319 0xddc4dc471d8a96 0x2c4e3518c4a9373)) (q (w 0x289240cc6a11031 0x52c4db4a258d56 0x120e1bb8482936f 0xdc2127c699049d) (w 0x1ac42fd43718e96 0x2c762af8cb68bf7 0x35ba424c1131091 0x9cc6de4b718786))) (q (q (w 0x116022897884e7 0x33021a4c74b0691 0x172c58f4979826e 0x1c863538720976b) (w 0x212a609c0e51a2d 0x1adc4de4c1f8b92 0x223c07788b4937b 0x11e40f2847a916b)) (q (w 0x3da46568c7283cb 0x116c1e884f918d2 0x16ec13889c29897 0x1b84499465b8cb6) (w 0x167c59349338e7a 0x291413885ba8b3f 0x195a138c6ad0d06 0x171430e89331dda)))))) (q (q (q (q (q (w 0xa41114c658e7a 0x6f433084490762 0x2a5415585f5058e 0xb1e39e85c518ca) (w 0x154439e83750e55 0x31960118473058e 0x8c23982c706e9 0x5fc28684f098e7)) (q (w 0x188c1ee86250466 0x31cc5cf867f18ca 0x8c2a88473058e 0x1cf437a417f8e7a) (w 0x5fc28e855102fe 0xb1e3a0857c82ff 0x5fc35c86190e45 0x2ec417e417f8046))) (q (q (w 0xaf445486a10382 0xbf635c87230576 0x201c415816f1081 0xd94410881b0f32) (w 0x3acc17e83010cde 0x167422d81cf03d6 0x124c44988b90d9e 0x161c2e286b90e46)) (q (w 0x8c05788d518d6 0x1436793866e89e3 0x1a8413181c113c9 0xaf417e88a9045a) (w 0x13c443185370a1a 0x171424988931172 0x31ac2ce85870e46 0x404c3678fcd0d72)))) (q (q (q (w 0x116c01180af11aa 0x98c0e08a7085fb 0x203a278c5870d42 0xaec15e88b9028e) (w 0x14dc27888a90a1a 0xbf400481f110c6 0x16743678fcd2026 0x1c8c63588d511ae)) (q (w 0x116c35c80af08e6 0x235217ec0230b8a 0x17ac45446f5815e 0xaf42f5c17f05fa) (w 0x218c29b87998a1a 0x1b3c7e6859d0b8a 0x2bc46a845b2026 0x3c42f5480f8046))) (q (q (w 0x1b3c7e6803917de 0x2bc46a845b2026 0x17ae40781cf1d66 0x17ac23d84f90f31) (w 0x404c3678fcd0b3a 0x17ae22d80af11aa 0x22e43ccc0cf1151 0x22e41bc8b96901f)) (q (w 0x11ec27c850d0576 0x404c3678fcd0b3a 0x206e22d80af11aa 0x216c30b853707a9) (w 0x203c40d8e0b1057 0x1b3c7e690130bd6 0x5fc17e863708b6 0x2bc46a80390b3a))))) (q (q (q (q (w 0x37da2f5c17f11ae 0x202c79287610192 0x2b5c11a89308193 0x3ddc45c85ed026e) (w 0x211407982db1a72 0x1e2429589b30cd6 0x3014514850d0f86 0x1b3c8098fcd1056)) (q (w 0x116c46b8c4b1102 0xbf431b80230b8a 0x142c3859d02fe 0x1d547e040058002) (w 0x1b3c2958fcd03ca 0xedc46b8c4b1236 0x140a781211bee 0x116c35c84730926))) (q (q (w 0x160bf82fd0c6e 0x13cc29587550af5 0x404c7e681e5180a 0x116c46b8c4b0d9e) (w 0x16740bf82fd0c6e 0x124c239814f09aa 0x67400740f38d72 0x13cc29580c90022)) (q (w 0x3f340f28c050a1a 0x312c44086cf2026 0x116c00280f311ae 0x16740bf82fd0c6e) (w 0x415c41540058bd6 0x2bc00288d48193 0x124c0a786d8800b 0x167c29584f308e6)))) (q (q (q (w 0x1b3c7e681e5119e 0xbf431b8c4b2026 0x1ae422d817f11ae 0x8c00280af11aa) (w 0xbf41b58a9481e7 0xb6e011800502fe 0xaf43ba8f0b05c5 0x3a1b5c45b2026)) (q (w 0x7043c78129043e 0x22e41b588a91bf6 0x3cc440819d05b6 0x167c1ea84f30a56) (w 0x404c4678c4b03ca 0x235c46a86cf1f9a 0xbf431b8005152a 0x2bc22d85c502fe))) (q (q (w 0x90450540058046 0x28c2079c33d1eee 0x1f0c41286c70a06 0x235c51b88cc8253) (w 0x7963a88a5082ff 0x87e36884db0de5 0xc0a16dcc27041d 0x2d4a17ec31d0636)) (q (w 0x1a643a585f1174e 0x1d4c79586c4863b 0xdae4548697099e 0x196a1dbc1011b69) (w 0x1acc0e581c119fa 0x173c37586590b0e 0x2bfc46744d58d42 0x2aec0e781d70766))))))) (q (q (q (q (q (q (w 0x48c15e845b060a 0x75c5a088ce89b7 0x318c4698123060a 0x53c249847311a6) (w 0x48c18281d7119e 0x14142b788d68bd7 0x8c46685c50e46 0x233c2f586b9000a)) (q (w 0xc140e7820103ae 0x16843a745eb8246 0xcdc6fb80ed01ce 0xcde09183050046) (w 0x2aec24d85310089 0x116466845b0246 0x14cc22b8d1511ad 0x2aec24d85a10a56))) (q (q (w 0x114466889708b6 0x48c18183050bd6 0x1143a9870a808b 0x17ac44b833711a6) (w 0x116091830306c6 0x234c23987531581 0x11415e88a9000a 0x1a4076815a808b)) (q (w 0x2bc0e488dc866f 0x168669385b488af 0x2c9a2f5c40b2021 0x165a204c409080e) (w 0x1a7c0e183af0d12 0x12543a5843c8cb7 0x2a5415985c50be2 0xa841cb443d98d6)))) (q (q (q (w 0xf5224ac9230543 0x9b42d846c58fbe 0x155c67546d984ca 0x15162a28d1c8aaf) (w 0x2312385c62b1489 0xf2c13e471d8e3a 0x16a62d489708e47 0x2aa2210c4211601)) (q (w 0x1644f3474f85a2 0x108c53982810796 0x245594775962a 0x161c13e8c9d07ae) (w 0x32723c7c7750f13 0x1d4459447c38796 0x1e3e39d878e8fbf 0x203e09185331f39))) (q (q (w 0xae240dc08d0465 0xe6c12489d51c46 0x3a124c37b073e 0x6cc3b5407980f2) (w 0x20ae0a784d2904b 0x7dc22a80550509 0x15840d140558b9e 0x5a42a582548ac3)) (q (w 0x9c0074255898a 0x37fc3c9812a9083 0x19b422e845f07aa 0x5644ad815e908b) (w 0xf545d78d6690c7 0x224e7d185310a5a 0x1922498c53314d9 0x28c217dc56d05f6))))) (q (q (q (q (w 0x74c2d6495b89e6 0xeac24449b38c16 0xf5c1ed852893ab 0x1c842558e048a53) (w 0x3da2390c70905ee 0x213e42783d50bda 0x1b3c51882430de5 0x196634f86588487)) (q (w 0x28824f2c699155d 0x1cba510c233148a 0x1c1251bc4bb0b6e 0xf9437747058cf2) (w 0x92538c4ff0ada 0x107c12440258e96 0x18663a086190493 0x19a41828c930b5d))) (q (q (w 0x3d822d7c66d08b2 0x2a1402d4aa980be 0x93e127898280b7 0x15f2557c6e113d1) (w 0x15363aa84430a9a 0x3062560c3db193d 0x2b5e32086490476 0x3d0a5d3c0fd02cd)) (q (w 0xb6a60cc1231e7a 0xd2437f42db83a2 0x2c8e59188a88693 0x22a2613ca8f1151) (w 0xf9c534435386a6 0x318e0e488d494d3 0xdf44a68a8f19e9 0x319662480f6951f)))) (q (q (q (w 0x37e2c385cf01bd 0x31ce35686e10e51 0x1a8c5ad848505d5 0x1e0e41d8782890b) (w 0x1ebe5878a7d0f5d 0x2c3a571c51115c5 0x2ea0c3c187199e 0x253453b40bb9b46)) (q (w 0x354a53bcb91055a 0xb146e54c8f827a 0x14cc8098c049927 0x27fe3a889fe980b) (w 0x27fa64fca4111a1 0x2ca4763842f04e6 0x1a9435d88d70a66 0x23544688751193e))) (q (q (w 0x1ae44a989b5015e 0x2dac4684273929e 0x154c560427384e6 0x253e3a88a4c8d77) (w 0x253a4a9c0ef1d09 0x23444a7c7511bbe 0x7fe13c81fe936b 0x9e61bd85fb0a35)) (q (w 0x301c4bf81530421 0x3cd41b2811b023e 0x37fa28dc1d713e2 0x1b3c079891914e2) (w 0x77452b826e93ff 0x295e1b382670c26 0x9ba560cacf1755 0x184c0ee826f946a)))))) (q (q (q (q (q (w 0xdb25b5c36704ce 0x27dc3f480eb1e7e 0x11841da8a71100e 0x126c387849f0cca) (w 0x48c18281dd1e36 0xcec6054807857a 0xbf41328b889817 0x32aa64fc3050606)) (q (w 0x387c37b8cad87d2 0x2a2c33280f108f2 0x32de15e84fd1fce 0x32aa451c8a30e5d) (w 0x25fc537847f003e 0x6fc18f8e169983 0x311c53c41bf85d6 0x29a4655431f8d46))) (q (q (w 0x1bbc52a847f0366 0x13f433686651c3e 0x10a40cd4a5588a6 0xb047a84429833e) (w 0x315662a89b6988f 0x32ae026804b0619 0x2af23bfc77f11a1 0x19f47a74ccf8bd6)) (q (w 0x2f2c45446718ce2 0x20f4419800e8cfb 0x171454a83431a66 0x11cc46584d10046) (w 0x26dc5c983968687 0xd0c0bf833906f2 0x28f439f8cc511aa 0x1da4157839682ff)))) (q (q (q (w 0x31b41a1c379026e 0x28f439f88d709fa 0x5fc4668cc511aa 0x5fe4da88d10efe) (w 0x1da2419c3550685 0x2344419c833026e 0x31b663c88a89727 0x8dc5354cd19192)) (q (w 0x17c0e782130422 0x13dc09b8163061a 0x3ddc44b89dd09fe 0x233c54a86cf1f26) (w 0x2e4c66288d511ae 0x8de3bf88cd11a2 0x28f439f83910212 0x23440bf88c90672))) (q (q (w 0x19543298670952b 0xb5c1cb82af165e 0x2e4c6688a951686 0x194e1bc817f11a2) (w 0x4241bc8a27046d 0xb3c648817f1192 0xe7a0bfc8d10ca6 0x32440bf837b0e7e)) (q (w 0x5fe4688653059e 0xe5c09b89b9161d 0x23440bf83790566 0x8de1ac8c7a82ff) (w 0x194e3a581a710d2 0x232426c80ef1ef1 0x52c5e588a910ce 0x14ac29988cb0d6e))))) (q (q (q (q (w 0x22041bc86530ae2 0x1ac45f64653919a 0x194e3a5865311ae 0x194e32984f3089d) (w 0x248c2448deb09ad 0xe740c982b7055e 0x13f446484f301c6 0x23341bc865311aa)) (q (w 0x31ec5c78868855f 0xde44c78897055e 0x57a157c8cd1102 0x299c4dc465598be) (w 0x69c5878655112e 0x195644088cd10d2 0x2c1c01480350431 0x2ccc245848f09ae))) (q (q (w 0xa8c4be89b91426 0x2ef454383248ce3 0x69c1d7815d05ee 0x232427984931bd6) (w 0x3ac071886909fa 0x225c62f888101ca 0x5e420183dc864b 0x3e940c683d50752)) (q (w 0x135c244815d1246 0x225c62f83251196 0x195407180eb0ce2 0x22041bc8869034e) (w 0x232427b84ff09e6 0xabc587835509fa 0xc96466865311aa 0x19560f9809f15ed)))) (q (q (q (w 0xedc234800f115e 0x11a61d7869f0916 0x189e22386271541 0x2760f9809d0509) (w 0x29aa0bec2d102f9 0x268c3678f771f26 0x189415d88cf11ae 0x7cc04e8ddb0c42)) (q (w 0x189c457817d001e 0x11a426b8481160e 0x13fc2798379075e 0xce427e88c909ee) (w 0x225c1578b0f0546 0x194c46a8325005a 0x23344da88d102fe 0x310c26b417d8efe))) (q (q (w 0x1a7c279817d0912 0x235446684fd1192 0x23443bf817f0ca6 0xe44fc417d936a) (w 0xb0415f81b30362 0x44c17182e7001e 0x225c0be80e30202 0xce4587825d005a)) (q (w 0x235427e88c9055e 0x26d4468817f0ca6 0x3e52016c77f119a 0x3ddc17185ed057e) (w 0x1f045648c5682fb 0x1b3c0be833b130a 0x14d430a8b2682fb 0xc9612082e6855f))))))))) (q (q (q (q (q (q (q (q (w 0x225a234c33d1eee 0xadc1598869171e 0x12041bc8a268903 0x1dfc466817f1102) (w 0xabc535461591a2 0x18547bb846902fa 0x235c27b84ff05ee 0x194c46a802d0e7e)) (q (w 0x1dfc46689b511a2 0x79c142417d82fe 0x2c9c58780a10c0a 0x69c2b3839710d2) (w 0x135c583896a855f 0x196c15d800f076e 0x90434f85dd05c2 0x23242798f7714d6))) (q (q (w 0x1dac01c80e309fa 0xacc1578c4507aa 0x1cfc46b86cf06f2 0x233427f84f7005a) (w 0x23443bf865311aa 0x5f407280eb136a 0x1dda157c17f1102 0x13cc1bc82af0672)) (q (w 0x3a157c17d01c6 0x13bc4658a871be6 0x31141ea876b0072 0x11341ee45dd912e) (w 0x2c3c15289fd18b6 0xa9615b82890116 0x2c3c0bb881b0325 0x51c04d809d0336)))) (q (q (q (w 0xadc30282a5001e 0x159c4348b27150e 0x39415785dd034e 0x1b3c0be80e301d6) (w 0x2324016873f11ae 0x13cc27f84fd09ee 0x234432988d506f2 0x22043bf88cd136a)) (q (w 0x2345f5402d82fe 0x9744988233177a 0x1bcc19d833d0f92 0x305c0bb88d70d9e) (w 0x2763b38193031e 0xa1431289dd11ad 0xce458781f3014e 0x225c1bc82f7013a))) (q (q (w 0x2c3c5a7409d8072 0x68a0bec2a31922 0x135c2ad80ab0296 0x5dc119848907ba) (w 0x2b8c048802f0126 0x13b2017c193031e 0x27742b888d70a56 0x69c017833906aa)) (q (w 0x27400782a510d2 0x3bc07288c9150e 0x2354466888106f2 0xf72048c17d0ca6) (w 0x23404782330caa 0x2e3c0178869001e 0x5e40ba8a551192 0x3e140c9818f02ee))))) (q (q (q (q (w 0x23541bc817d0122 0x23344da88d10ca6 0xb40bf88810efe 0x32bc26b402f912e) (w 0x1224046808f16da 0x23245c783a310d2 0x3c0a38a550042 0x63c043817902ea)) (q (w 0x1a40d98f850326 0x2354017801101d6 0x23344da88d10ca6 0xb40bf88810efe) (w 0x14ac05d4021912e 0x51c0cd81a30302 0x44c434800f0136 0x23242408b8f150e))) (q (q (w 0x23541bc80e314aa 0x23344da88d10ca6 0xb40bf88810efe 0x51c214402f912e) (w 0x2f463e81890102 0x20622380a318b6 0x21a4571852307ba 0x29542408b8f1192)) (q (w 0x21e44b888111a2 0x10e42b8852f14d5 0x2464408869034e 0x100c04882b70101) (w 0x2324571852307ba 0xcf4518808701de 0xde436786f30672 0x26d4468865311aa)))) (q (q (q (w 0x5fc440877f119a 0x2060178021005a 0x2324043c0ef14a9 0x1ac44e789450a46) (w 0x194c46a808111ae 0x1dfc46689b511a2 0x8444b817f1102 0x1b3c52f4021805e)) (q (w 0x8415989d111ae 0x194c46a8379005a 0x1dfc4da88d102fe 0x232c11f8e4e8043) (w 0x19441cc402d9796 0x235c358873f04f2 0xd444648645005a 0xb24466837918f2))) (q (q (w 0x194c46a80211152 0x23444da817f1102 0x205c2f640218efe 0x22a2016c3e50882) (w 0x2eb44ee402f99b2 0x115c47440819232 0x1d4439d86328123 0x164c1d48602813b)) (q (w 0x17442c386931672 0x10ac51f40bb839a 0x5e61168ca50c66 0x1cec0bfce4b118d) (w 0x164c12b82588303 0x15c6a94189923a 0x1d4c45f40578792 0x3043a38a508337)))))) (q (q (q (q (q (w 0x133425f88bd047f 0x95e59b85d10d4e 0xf7411882d5062d 0x2464e8ad5162a) (w 0x2c342c388650016 0x18cc1168f4e8017 0x161c00583d70bfa 0x2c4dd824e8017)) (q (w 0x1d1c5178a510b7a 0x33ec2b186930d4e 0x2c3426385d10b0e 0x2c32005cb3704ae) (w 0x2c45f84c90986 0x1a4c57e400b966e 0x72c7a7424f917e 0x27ec30183b10b26))) (q (q (w 0x8b40fb83cb07ae 0x161c4e185bb0b72 0x95e02c81a283ef 0x2c546cd8f5d0506) (w 0x1ce42bb87890846 0x1a9c12781f71b22 0x130c00585d10d26 0x93e59b88bf0992)) (q (w 0x93c353819b145d 0x93e3a8890a8337 0x20c212cc5d109e1 0x3394790847f098e) (w 0x27413e823103d6 0xe8c27e86a70e76 0x33ec12c83b107ae 0x242c54c88c50336)))) (q (q (q (w 0x2c45d824f166e 0x93e2e885870d26 0x93c4638a1f1a01 0x22ec27e890b0e76) (w 0x93e0cd800b118a 0x23143538181145d 0x66c67d86050016 0x12fc45e85d10b0e)) (q (w 0x3e3a0c0cb37049e 0x161c5aa424f81d6 0x231c0cd82798ba2 0xa0e00588c510fa) (w 0xfc404e86610c65 0xd411683b107ae 0x1a4c3b185f71e9e 0x13f408b8a1d006b))) (q (q (w 0xa0c45e84bf1176 0x1a4c43e88c70d9e 0x33ec00588c5166e 0x6042e885870336) (w 0x2c546cd8d3c8507 0x1e2456a84a50956 0x1a9c5288e4d0ea2 0x33ec2b1800b0d26)) (q (w 0xa0c2e885870336 0x60459b84c7097e 0x22f4726817e8303 0x33ec30282830302) (w 0x2c462819b0b0e 0x24ec682400b8ba2 0x394784417f83f2 0x144066418185c6))))) (q (q (q (q (w 0x297447683dc80a3 0x1a9c51183310dc2 0x8bc11685870d26 0x3d3a066c0cf0176) (w 0x1c846e0419b8c06 0x7bc4d38e0500a2 0x1462e885870d26 0x2a141cccb1b81)) (q (w 0x33400742a596f6 0x2c541eb8d051412 0x1d1c2e88587013a 0xf2a066cd910e76) (w 0x18b41408aff02fe 0x2cdc25f80cd03ea 0x2f242388a24819b 0x66c11783310d1e))) (q (q (w 0x2dbc04e83d707b6 0x33439d80cf0d4e 0x1d1c2c38cfb00a2 0x5fe34985d11b22) (w 0x7341eb80090e45 0x340459c89fb04a6 0x17442c386930d4e 0xc2c18481a28503)) (q (w 0x2c54213842b0b7e 0xeb40cd822d013a 0x33ec06786930d4e 0x1cec3a385d10b0e) (w 0x18ca0cdc0511b22 0x2acc41e83d7168a 0x33c26982810336 0x33439d8b370ac6)))) (q (q (q (w 0x1d1c2c38cfb00a2 0x5fc34985d11b22 0x9f42138de4819b 0x5fc06682830b7e) (w 0x2cdc6c8873b00a2 0x161c3538cfb054a 0x3642005c00b0ba2 0x150c6394051974a)) (q (w 0x3c168899a819b 0x2bc47340cf907a 0x2e005805082ff 0x1461448749001d) (w 0x26120cdc73b0dd1 0x1dac44942819156 0xa962928c868507 0xabe1e1855b0975))) (q (q (w 0x1e2124c73b0491 0x59c0b58ce90262 0x5961bc816480f3 0xc2646a80c11195) (w 0x2352185c9ad1a5d 0x9f218bc0af157e 0x2a6455983d70eea 0xeb63a989388663)) (q (w 0xfc635385d503c9 0x109e0578e4f11a9 0x2aca220c4eb0315 0xeb2223c3b11882) (w 0xa41ca444d8986 0x294427882631b7e 0xe562e885870d4e 0x1e4222bc1091121))))))) (q (q (q (q (q (q (w 0x1d4c22844718a5a 0x12063a88d8088a3 0x1a5423384bf090d 0x13b608a8c9689d7) (w 0x36ec24244f19152 0x161c2c98b390752 0x26b44ea45438d2e 0x28340d545bd87ba)) (q (w 0x6ae0cd873b0cea 0x2a6412c45d591ae 0x96635e85d90b0e 0x235a07ac32f01e9) (w 0x704242427984f2 0x193437d8dba865f 0x70419783a90b26 0x17642c38d0f04c6))) (q (q (w 0x25dc26488870dd2 0x9e2131c8830d2a 0x176419988850356 0x1a544bb84c9110e) (w 0x98c060888f1106 0x220c2ec8333110a 0x98e2ae8c8c8183 0x343a060cadd0181)) (q (w 0x1a9c34985870662 0xcb47d542798bb2 0xd1c3a88278865f 0x17646be88db0356) (w 0x3ce2198c3871106 0x19d4787800f1bde 0x17642638ca71a66 0x1a9c06088830662)))) (q (q (q (w 0x158c13c40c18bb2 0x6ac31b8473070e 0x23d213cc9b50182 0x17643538d7d1482) (w 0xcc4520888a8663 0x1d4c51743318d4e 0x12163538887068f 0xf5c13e87751595)) (q (w 0x1a4c2c38a991566 0xcc431b84851afa 0x30423983870d4e 0x6ae0d585d904f2) (w 0xc0c18080411775 0x129469e4279857a 0x9f404e8d9b0956 0x2a640cd8ab307ae))) (q (q (w 0x1a4c2c38a2f1a1e 0x221c23985d90d4e 0x2cdc1c380c1089a 0x39043538a410356) (w 0x130c443409d8356 0x7da060cb37098e 0x17445208d910f1e 0xbdc35386930b0e)) (q (w 0x11cc373809d0016 0x220a060cb410182 0x6ae3a98d7d12be 0x6ac4438add11b5) (w 0x1a9c06081ab8ba2 0xc840bf88da8183 0x5b20bfcb6512da 0x221c0d584731b8a))))) (q (q (q (q (w 0x30446a894902fe 0x324c18340c18d4e 0xfcc414416d8606 0x18a46a6417f899e) (w 0x7de18f88a88357 0xb8418fc33d1b41 0xfce09c8c088663 0xd4475e8b4d0df1)) (q (w 0x2352226c9d7020e 0x1e3c6c844858c7a 0x161c2e88d0f1482 0x158c17b86a70d26) (w 0x3042668e410dce 0x2ba204ec00b013a 0x1212060caef1c8e 0x23b204ecb37013a))) (q (q (w 0x8fa252c60107b2 0x1cec6c1423f8d4e 0xf0c2ad8c768bbb 0x180611680ba8bdb) (w 0x180e07480f1063d 0x17da04ec09d1101 0x296c59c424d849a 0x18563988df88bef)) (q (w 0x686050838d0341 0x6840c5808d0fe9 0x1b9411889c28c4b 0xb341ec8d2b122a) (w 0x1e242c3800f1566 0x1a9c00582f70d2e 0x17442c385f68c4f 0x18a42ac89f28bef)))) (q (q (q (w 0x16ec4f089c28c8b 0x19343ba8c368c9b 0x48c24982f717ca 0xfc43538e4d06a2) (w 0x1a2c15d800b013a 0x1a5c08a835105de 0x16ea328c5d11152 0x272329c5bf0eea)) (q (w 0x124c3288b371056 0x164c6dd82ea8ca3 0x189c0e580330bee 0x12863c484a10792) (w 0x17441ca87470e76 0x239c25f8c210b0e 0xbdc353859d0ca2 0xfc459b86970016))) (q (q (w 0x134a313cb411152 0x2c17b86a70942 0x2cdc34b809d029e 0x161c1f886270ac6) (w 0x36443a385d11c9a 0x1cd432643f19152 0x3654123868b0596 0x1a9c1a884ed072e)) (q (w 0x962250c00b05ee 0x294459b81c10a86 0x9662ec86a71152 0xc0c0b685e90ee1) (w 0x235c72688a882db 0x298464c44ed8ba2 0x2cdc45486bf112e 0x12822a1c09d0c4e)))))) (q (q (q (q (q (w 0x2740a784d3022a 0x189c2b18b371152 0x13b478f83630a86 0x27409184930c4e) (w 0x183436344a18016 0x18dc12c84a089a7 0x232a250c9b50dce 0x18dc12c44ed897e)) (q (w 0xfc212cc9b50dce 0x2cdc250825909da 0x128627688c884b3 0x22a41ca847307e1) (w 0x1d6438b439588e6 0x2bc1ca88ca87e3 0x8fa1cac25911aa 0x48c46a83870a86))) (q (q (w 0x53c00583950942 0x8fe12c8b37013a 0x1f0a12cc3d71be1 0xe1e2c38009112a) (w 0xcc615e83310609 0x12021cac4bf0bb9 0xc2a1ebc695097e 0x119c25f86950bda)) (q (w 0x18cc4bb86008617 0x343c1eb8b71072a 0x119c18585870ba2 0x8fc16b8695097e) (w 0x9341ce43958c7a 0xf5e5d58676849b 0x34e06989ab076d 0xe04587824d1489)))) (q (q (q (w 0xb5c39d862b1512 0x17442c38693047e 0xb5c01a8592849b 0x17442c38693047e) (w 0x13f468788d7143e 0x66e0cd824c806b 0x2acc4a68259072d 0x1b3c08b8a99037a)) (q (w 0x1a4c31e88d7006a 0x18dc68785d10b0e 0x2740778a8b0672 0x232427e823f136a) (w 0xe543498d0f0336 0x28e42fb4035890a 0x28bc3a88a991566 0x18f400582bd0d4e))) (q (q (w 0x27411f80ef08e6 0x45e2e885870d26 0x32741e18c9b07b9 0x17dc1fe84470012) (w 0x6bc19c80331672 0xbdc3538a7f124a 0x11cc31e82d70016 0x161c349823f013a)) (q (w 0x3a08bc1170ba2 0x25dc02b8b7101a6 0x236c25f84670616 0x1a4c2c385d110be) (w 0x45c00582f70d4e 0xeb201ac8cb006a 0x37a446440578992 0x274005823f00ae))))) (q (q (q (q (w 0x108c2524057806a 0x8b43498aff0132 0x2405d822f05aa 0x3411f82d70c7a) (w 0xd424985d115d6 0x2c17b86a70b0e 0x11444668d0f140e 0xaf410084db1192)) (q (w 0x27401a8123047e 0x1752006c6370016 0x225c02b88cd0ade 0x27401a85d1001a) (w 0x18fc109400b8016 0x7ac215840e80af 0x9f41b180d702f2 0x28bc15886530eea))) (q (q (w 0x343c43487091e3e 0x1a9c2b181a70baa 0x176401a8493013a 0xd1c46640358b0e) (w 0x2c31b86a7006a 0x18f446a800d112e 0xcf43f986f08017 0x2a344df87c4801b)) (q (w 0x26d201ac2bd1346 0xf8c4d0400b8016 0x232a04ec6430c96 0x11445c40bb815e) (w 0x232c464875308ee 0x158c35c89550986 0xeda022cd6b0992 0x4dc67f40d38a32)))) (q (q (q (w 0x45e1a888a881af 0x34520bcc5191d01 0x1e1a0cdc73b0a56 0x5241b9422f86a2) (w 0x14ac5ac423f8136 0x9666d68916849b 0x59a13ec3af14f1 0x1b3450e42d58272)) (q (w 0x2ada185c7250cba 0xd1e1c0855d0286 0x22a21cac1131be5 0xd4619c8351124a) (w 0x3121d6cc4d1151 0x324460b43b78b4e 0x103e2af881487c7 0x10ae33986850919))) (q (q (w 0x15b2223c6731cf5 0x252228c4090a6a 0xf6457189fd06aa 0x14e41b3812887b3) (w 0x2c9c5ce8b7f1f8e 0x2ae2094c6cf15ea 0x454454447781de 0x148c1d48488822b)) (q (w 0x41e08388a88903 0x1bda242ca431151 0xb34454448d8bce 0x65e0cb805c859b) (w 0xf52250c4f70ae1 0x304432444a59f8e 0xafc0c044ed8c1e 0x150e367832d0676)))))))) (q (q (q (q (q (q (q (w 0x22a22b7c24115c9 0x714454435b86b6 0x6e60dc88a8838b 0x22a2176c2ed1151) (w 0xd1445442ef85de 0x43e08788a8868b 0x22a2179c2f31151 0x1a8445442eb85d6)) (q (w 0x44608888a88ba3 0x22a207fc0ff1151 0x42c45440fb81f6 0x175635188a88217) (w 0x22a2164c2c91151 0xd2c45442cb8596 0x7060e088a88697 0x22a20e3c1c71151))) (q (q (w 0xb5c0e641cb8396 0x37616b80dc839b 0x22a22eccb5b1151 0xbd445445dd976e) (w 0x17b662788a885eb 0x22a22fbcb3b1151 0x328445446019932 0x18f66ca88a88c4f)) (q (w 0x22a2326cdb11151 0x346445446519296 0x195669b88a88ca7 0x22a232dca511151) (w 0x3db4454465d9caa 0x19c641388a88cc3 0x22a234bc2d7124d 0x186c45446a18fea)))) (q (q (q (w 0x12e625c88a88c37 0x22a2178c2f11151 0xd7c45446a39316 0x1a9e58988a886bf) (w 0x22a235ec8191151 0x227c454458d8b1a 0x1ba66d788a88dcb 0x22a234ec69d1151)) (q (w 0x120c45446f9931a 0x1bee16b88b48907 0x22a2194c3291151 0x2ec4454446d88da) (w 0x1c8e51988a88e43 0x22a2195c32b1151 0x6fc45444d589aa 0x7960f288a8837f))) (q (q (w 0xc2239aca8f1151 0x37c45442d785ae 0xc2622688a881bf 0x22a2060c0c11151) (w 0x2f8c454444d8c4a 0x1ce650c88a88c4b 0x2a7a117c22f1151 0x543b1c47d0cda)) (q (w 0x2c46e4775802e 0xa4c10a477791c2 0x47c81642158b9a 0x1d3434c893c8f0f) (w 0x378228fc3590a3e 0x10442da474d8eaa 0x1e2636787151232 0x56a3c7c8570359))))) (q (q (q (q (w 0x30541cf47919756 0x226c4c988ea873f 0xc144ce8f8a8f87 0xd9460347f3857a) (w 0x205e0758cec8feb 0x6c44f883650fe5 0x39cc64047f38366 0x206e5bf8cb09033)) (q (w 0x3e7c18d8c111f5d 0x2e747bb8f0d0c86 0x209e3678fc7164e 0x20a63bb80af11d1) (w 0x1a3e37182cb0d1d 0x20ae165834505e5 0x20c64d081b31281 0x12f4233869f1225))) (q (q (w 0x2156265885490af 0x3f5242fc6af18e1 0x68461348658a66 0x13fc24641a1889a) (w 0x123660c8efa889b 0x1c92094ce4b0251 0x154e35786e10aa6 0xcf4107823b1eed)) (q (w 0x3d2c179423b8362 0x2d4c18e83f90d0e 0x17441a9874b1306 0x1d8476d880a863b) (w 0x23ba392c0eb02a2 0x1c7647188f90e3a 0x235443ec51f1199 0x11fc5348cc09123)))) (q (q (q (w 0x330244ac6cf09fa 0x25ea44dca6f1786 0x19b422f830517be 0x12dc2bb84ba88bf) (w 0x15de09c84ba896f 0xd3244fc2a31b3d 0x1bf437f8c750c5e 0x1d44688434d8db6)) (q (w 0x117e334845e8dfb 0x27c2124c6ab0491 0x1924134c26904da 0xe7a136c5cd0516) (w 0xb2c580439f8232 0x22a616682ee8dff 0x1bc2455c4d119d1 0xa2c05848b58cce))) (q (q (w 0x23b64bf88c48163 0x27b2485c1a710d9 0x16a410e491380b2 0x14cc0918f43148e) (w 0x75c24645a981d6 0x2df2246c1230b96 0x224c431c86309de 0xed456f8498922b)) (q (w 0xa0a48bc5310c12 0x14cc4b84283914e 0x14cc3038970923b 0x24e639e8d4e924f) (w 0x1fac24d812306d1 0x32642880c908c2 0x7161ad81c505e5 0x35ea3f5c1c705e5)))))) (q (q (q (q (q (w 0x9a438a493b8d3e 0x25262918ca29283 0x18524a5c53915f1 0x4440c946158d4a) (w 0x183428649558116 0x3bc71c8a1a92bf 0xe8c0d7876292d7 0x1d8e07785910b26)) (q (w 0x25b61a9869905dd 0x3f4a13cc0ef04f1 0x25c630384ed1da2 0xbf418381db17f5) (w 0x76c4f842fd823e 0x10433b41db86ce 0x199c70f404193e2 0xff41fc844092ef))) (q (q (w 0x25346d48d9e87f3 0x30b2220c2cb038e 0x10745ff497d8c0e 0x25061b389409317) (w 0x10243088539082d 0x263678e8896882f 0x225a4c7cad10de5 0x13cc185461b8c36)) (q (w 0x264e52282fa8617 0x1d5a4d3c4fd14dd 0xd1c1ce819f0a96 0x47c3ad49ab82ea) (w 0xf412549b58236 0x1ed44da8a491e62 0x1d12125c7c70f52 0x22ea3a2c36701e6)))) (q (q (q (w 0x2bc47849b9992a 0x2d742df49c391ca 0xfe40c949cf8b76 0x92e15e824a87f3) (w 0x225a4e8c42919c1 0x4f46f141c18382 0x88c44b49d58982 0x275e0e582ea8447)) (q (w 0x275a4f0c10b022e 0x45c175410b8216 0x27b62e882ee93af 0x3c4f9c0fb059a) (w 0xbba4f0c11713c2 0x23324fcc6750d16 0x232c4f0813d04aa 0x275e08389d684ab))) (q (q (w 0x21124f0c0211171 0x2a9c4ab445188a2 0x3ec166896c908b 0x13044ea81f692af) (w 0x35412d410f821e 0x31d46b840d58bb2 0x1240d1855b17d2 0x1cd47b082f50d3a)) (q (w 0x255c007813d020e 0x7de465810b0ba2 0xe841cd82cb135d 0x1d5c017c9d7005e) (w 0x3ec454425b8ac6 0x71c2fa80d481f7 0x43c5948393129a 0x32441cb40d58ba2))))) (q (q (q (q (w 0x35408382ef0596 0x95446581f704b6 0xc2206ac1170ba2 0x35646580d5098e) (w 0x1a340b1804f1a7d 0x3aac357810705de 0x42c2e880fb001e 0x35608b80d51196)) (q (w 0x1bd2087c01b0419 0x11cc26841f792e6 0x95667480d50926 0x13cc0c989230dc9) (w 0x14ac12a88e10ada 0x240c3ab843b0e5e 0xa841518bb904ee 0x41c11988f7072e))) (q (q (w 0x96e44f875684ab 0xbc12d837504a9 0x42c07d800f0dce 0x1a3434384b90466) (w 0x3a017c5d105de 0x250c4508e170df2 0x124c1af881281f7 0x1104353425581aa)) (q (w 0x385c12a856305d6 0x35424988f71286 0x124c32e81be84ab 0x72445541bf81aa) (w 0xb2c6488757001e 0x1cd41778d9f0736 0x35424985d1038e 0x96e08589f305d6)))) (q (q (q (w 0x95612d810b04a9 0x124c07d8a81005d 0xe5c12381bf01aa 0xe041cd873711aa) (w 0x42c17582551646 0x19cc34382ee805f 0x355439d802e81f7 0x27b416582eb0ce2)) (q (w 0x8cc5af8398805f 0x1cfc0e3825b86ea 0xb2c17580fb0972 0x22bc24742a393da) (w 0x3c67484d1135a 0x1cbc562855f0216 0x12e406a84930702 0x19e435c867101f6))) (q (q (w 0xbc4f682cd0d1a 0x346c1238ce285eb 0x19c40df8381072e 0x27b416586b905d6) (w 0xbe17a82a3005e 0x12e456e84cd0b19 0x225a0dfc6a70d1a 0x2b34674424793be)) (q (w 0x3c1198135014e 0xb3408581c70e6a 0xbac4f682cb1aaa 0x33a4420816a814f) (w 0x1cd42b08ab28547 0x3c09a81630092 0x6fc15186bf0216 0x355405382550e8e))))))) (q (q (q (q (q (w 0x27b433c82cb059a 0xbac4fc80d50926 0x1f7c12a4049805e 0x27b2017c049005e) (w 0xbc3aa8d550596 0x8a017c2eb0092 0x45c01740498b9a 0x29e2e58022805f)) (q (w 0x225a06ac5c70045 0x41c017410b80ee 0x41e00588ce805f 0xe7a0dfc95119a9) (w 0x38c796830506c6 0x22e415e81d708f6 0x18dc39d802f0492 0x13f467388970b92))) (q (q (w 0x9cc083845b037e 0xaf474c8896837f 0x95667388968493 0x23342678b991171) (w 0x233c72488d68547 0xbd60df800b04e6 0xbd446642a38546 0xa8e15187530613)) (q (w 0x23320dfc1bf11ad 0x2f12022c2f5008a 0xcb43798b21076a 0xd8c1b2839b0672) (w 0x225c3678eff1e5a 0x1d4c01782a3008a 0x233c0df82730612 0x1cec58d40458016)))) (q (q (q (w 0x232c35484c711ae 0x3dfc00741bf808a 0x4e42858cdd166a 0x131c00588cf0c0e) (w 0x11446581bf04e6 0x1d4c39d88fa808b 0x14742248f00837f 0x232c19088d48547)) (q (w 0x3752022c0450dea 0x1aa4263800b0272 0x133457042f588ce 0x232446a8b650cfe) (w 0x1144644309808a 0x4344e4800e808b 0xc8602284cd01fa 0xc8402284cd0c9d))) (q (q (w 0x1df46558a7a8643 0xdd626688bf1736 0x14241ee89430169 0x2bec696817f172a) (w 0xd8c29583750ea6 0x13341848dab16b2 0xbd402240b5808a 0x19fc4c78a8c82ff)) (q (w 0x1d4c57d839b0672 0x2d47968363119a 0x1142668695005e 0xc8444b83090d9e) (w 0x5fc72588ca816b 0x233c1848607016a 0x5e455140b58016 0x1d4c57d867f0a8a))))) (q (q (q (q (w 0x2c37e88fc82f3 0x9220bfc0b5008a 0x4d4461800f1d0e 0x42408c8137025e) (w 0x114266802f1bc6 0x11437e817f016a 0x4d60848854816b 0x3a0bfc5df112d)) (q (w 0x1d3c5d942f59956 0x231c5eb81370efa 0x11434a84cd1396 0x3e0c5b44309816a) (w 0x17c07e8213001e 0x18dc0b48b3502ce 0xc240eb82730b92 0x272c00580b51202))) (q (q (w 0x225c0228695099a 0x9cc08c824884e7 0x2d4017800b1202 0x11434a84cd1396) (w 0x4344a140b58612 0x114266816b02d2 0x3c4a18ba68493 0x2d4124807700fa)) (q (w 0xf72022c045099a 0x1de06c85cf1562 0x15643fb86831879 0x18742a98076816b) (w 0x1de02d8cc70e7e 0x16ec1d981cf1e99 0x3162124c1230b72 0x179c5fc42738636)))) (q (q (w 0xc8600d89908613 0x3fc0c743758082 0x72458640ff82ea 0x87c2504399917a) (w 0x38c1fe83f8843f 0xe7e549847f0672 0x20a21d0c55b1b0d 0x1a046f243f98122)) (w 0x110635786ba87fb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,123703179010133),(3,220453289377796),(5,2040039),(6,563017027187785773),(16,12281913456),(17,66527433515093),(18,1139543209628106938),(21,120958896783493),(22,4132561609405778722832),(23,1253428),(24,563017029805056045),(25,9003056067342853505173),(26,309503145848709327832360493081),(27,623994323909180582197724250245),(32,34088551882759),(34,2039961),(36,544997683157966889),(40,990909028627521670),(42,72846562322396472862433415),(43,34156176262740237086933000),(45,140203907670230),(48,144128933447737351),(51,15089828479207433445385),(54,3837138962656239214599),(55,2292152472784079615701248995540996),(59,17114734823),(60,972878135094837393),(64,792703361794949212),(65,92369178460297),(66,131956429430928),(67,37783064370525569305354265),(68,69827377356839),(72,1139537163924217958),(76,628947897750361596845895303334),(78,2292179711696996158189207577559084),(83,544992185599828009),(86,65591236260552650184065161),(87,16979255381),(88,4169432591649823121449),(90,9408924972660920344783),(92,8154420244067006906504),(93,16980295765),(96,140754602303540),(98,563003834994483255),(99,1139531663682142356),(100,1416249785052182629973454309323359543273832473),(102,9445881510652964200638),(103,9408695262136654413956),(104,16980385975),(105,1099002018633785491),(106,544997684231725141),(107,100615582785669),(108,132506655056079),(109,8560329705974398378119),(110,100067571884085),(111,132506654711860),(121,572025875844210733),(122,48854727042712331440346837525182193668),(123,3099287203109908037636),(125,138001326964788),(127,120958896726068),(129,72543814246061062355009672),(131,2039910),(133,84121834545192),(135,1771072099552969424901),(136,10000310324),(138,14295408692),(139,1548340),(148,314474553079809160783900344375),(149,84023517582450822507331602),(154,134155519828121),(162,118209782268051),(178,12282282119),(182,309519165370229344977742381060),(185,633901773564598946642567602352),(188,1121530462735106261),(190,132505916547220),(191,16712015912),(192,18135842874295424141959174),(195,855787843116736653),(196,9003056067340236177556),(200,5963285945831363350983996258435077),(203,67404920101851525834408071),(205,17114800223),(206,122060555886739),(208,9408839361381476212788),(210,120960776315013),(213,9445881510652964102334),(220,95119098552372),(223,141303955308640),(224,11073388584),(226,9002812843821622140980),(227,11611185204),(228,139102516093015),(229,11074052148),(230,774711505958502453),(237,571987392802971655),(242,1121531563320606772),(251,53332153114692),(255,1035932929870848134),(266,4464620995138008784904),(270,314467601055266492132563820548),(271,563003285842657312),(273,1044931881580167208),(277,220455974060076),(279,16778747956),(283,1153060609002553489),(285,38388006927186405009727526),(287,118209379442823),(289,4686035995257410584622),(291,136905708208168),(292,609138438975003871652071530521),(293,30830744594392693826854916),(294,1004372544281518183),(295,27203708975707365537128454),(296,100617327526020),(298,17114800168),(299,999908531435061383),(300,1121517267924459717),(301,77380661420849018443350188),(303,77380329109207827856375983),(305,1148544913069760644),(307,30239925592079),(308,61026586763311),(310,36574175367821401210085417),(311,38387453335714109019439118),(312,77078282337941882249027756),(313,69826370838587),(316,3173222820734921252885),(318,9002984003701568602245),(319,1040455223477985427),(320,2576168111188970573994360398364716),(321,2535581004224998302188050009178118),(324,990909028627521669),(326,119687825367244666030006296),(327,1010193228048634083570570797104),(332,122106193763040056035655730),(336,104466222538897),(337,9445818456958974927001),(338,1139547609352544404),(343,9076838533990616522902),(355,1148541614937571536),(356,12282388532),(357,12550823988),(358,12013690932),(361,7748474768760792842387),(362,118761685459092),(363,1040449171868319797),(364,2662693),(365,3837170492802037260324),(372,1148555359906676919),(373,103365100077108),(374,1098981675118133300),(375,1098981675118002228),(376,1112516665537757236),(377,9002857882567748780084),(378,855784544313352324),(381,42374213577169033840686215347518963760),(382,18740600954530314533937159),(388,38388006967746843095203917),(389,42540468488705584999568908849211900029),(390,104465886920854),(394,382835107532316694),(395,436896998315434009),(398,1139543211104305204),(399,309503447969474753250602401796),(400,3099219650765100589062),(401,30829748429675369062522886),(402,490925348289355796),(404,1062973770631782452),(405,1139534963693428788),(406,563017031214342189),(407,2535603291982183741980529763196974),(408,309501634506904309066553769988),(409,136904768676053),(410,628949711360505988119847649435),(411,382828509992763397),(417,1085494516407263385),(418,12685107252),(419,17114521747),(420,633901773896676373714496520399),(421,139100906020916),(422,9445881522749001597164),(423,140200350507184),(424,103909553528857),(425,16980090932),(427,1148557009711145149),(429,12684992564),(430,9445872513900344991932),(431,16980287540),(437,136904298405940),(439,414377897445457925),(440,1139544862318362798),(441,97316846575758),(442,207992666979528472166138044437),(450,140202632241302),(451,609136625549304393228386484357),(455,4686035998007800537120),(458,120960709206149),(460,1139528365683712054),(463,5111721881338157816941535864463428),(464,118761685901447),(466,32989308690452),(470,959382182504931380),(475,37782732261570551944241191),(490,224306412503116),(491,14646994047942407692292),(492,986405426315788420),(496,5152341178370925285346085134778534),(497,140203907317946),(502,4021822604766240997454),(503,1216014784571498502),(504,227806659780211144266874929156),(505,972895730905170073),(507,17114554581),(508,1139537163924963430),(510,8191322751510859112615),(512,139103322169497),(516,69827377635407),(519,1148531717184864401),(523,4686036001306335371334),(525,38387859393796452441759781),(527,17181368465),(528,347129557624270270462335984005355933057158),(531,53332153114644),(532,113812205420694),(533,1130522268021588116),(537,436900846203306001),(540,563003284902903825),(542,1139537163857109097),(543,30830818381368988665061396),(544,9445881515601102069975),(547,1130524467044843668),(549,123709689569425),(550,563012082338471996),(551,16980517084),(552,172884213550892417266390405701732030316568),(553,563003285440184340),(554,1071984270166769830),(555,1144031413340717080),(559,2109625640422907954463209425141764),(562,14351972260597132320786),(564,572025875709927444),(566,1017926228882333748),(568,53332421566486),(571,27808430148951557575802905),(576,118761551667348),(577,12819292212),(578,1121500773102043188),(580,990910679573102740),(582,38387859348748908074704921),(584,9261364524272049627284),(586,7268872952336602202253),(592,563003286044237856),(593,977399330800853158),(594,1010196855490247782702537982030),(596,77078245444445487419154622),(601,999917878962077846),(603,77682560721752317327098006),(617,314474553079813667132507897902),(618,596759038729724015453832396852),(621,75258842387315700040802329),(623,117107988775046),(624,14757823148216879308818),(625,1139531663681945745),(627,8523382169133892935827),(628,999917328870719671),(629,1121517267924459716),(630,4686022496006152257583),(631,391835709717291015),(632,14295531572),(642,140203907670182),(643,391842306787057683),(645,118761685459080),(646,36876001039406278252265522),(649,8781695141205171814550),(650,9445818456959042101453),(651,1130522268155822230),(653,38387232159432809629687833),(655,2072801),(660,1135030266232471759),(670,572024230469156911),(671,866596112242166784197556568142),(673,314474553079579449162203340806),(674,1153045214363582677),(678,1148550411231920335),(681,1153061708313092311),(683,140202430939286),(695,38387859393793699971702821),(699,9076798001593970114713),(704,1044962120432017574),(706,26106183779),(708,131956831232041),(711,463922444504342535),(714,129757942939812),(717,1153061709118423223),(719,38388006931717495716503634),(720,29017724939481407440912404),(721,1139548159443656878),(722,4501505510174120886311),(724,314466089639593440526574231573),(727,609133602643964089856338354214),(729,8707908162163903733966),(730,3542202753600629358668),(734,8043753310768690528389),(736,68725181653069),(744,2007092),(746,16443416628),(748,124807187562548),(750,14429610036),(752,896276805966422054),(757,69827377619015),(758,990910129817288756),(763,17181057076),(765,1148550411701772471),(768,17180295184),(769,309510701745762383706624155669),(778,9408979025203170099420),(779,110621398517234025747955790),(780,1148553161017663671),(781,103366374359080),(786,9003002018649834405940),(787,140202162446388),(791,1148555360443424943),(792,1080995317645107374),(794,1153061709319946447),(798,1121499673254854708),(802,77380661434359820211380431),(806,120956615032884),(808,1139548161390116916),(809,11946467380),(810,990909030103826484),(811,9445818464106941382829),(812,1085497268072259748),(813,1153058410315186228),(816,135802303840308),(827,34088551882774),(830,14429904948),(836,1022438075987951764),(839,77078097897519442973646900),(843,8264825944947502260245),(848,140199410892852),(849,134153036259380),(862,1062973771168653364),(866,174278633439308),(867,37783101318059662709833774),(868,140754200363224),(869,4649007398023202455628),(876,468430990793498671),(879,9445872510601608790204),(884,1080994216388567092),(885,1099010816069132484),(890,8322211925),(893,9297843628468399939605),(895,631419243840446817494164095028),(897,1153060608667254972),(898,9335178530961013309619),(899,382838957635182617),(901,1148555909729673388),(903,51682885181459),(907,27808430148951558582378502),(909,215426956565512051909910904836),(910,9297717512285738139702),(912,10000318516),(913,103364026220596),(914,16118796218247631296296920847959080966),(917,1153061708313116862),(918,283758665985802284),(921,418881500093194260),(924,134152365383732),(929,102266125279367),(930,14905541237433698803765),(932,120960574783635),(934,1974497),(940,342311506039324676),(941,213856219611140),(942,216055242866692),(943,5192923329947298441580963664027742),(944,218254266122244),(945,73753182904654534634020889),(946,213858904293420),(947,222652312633348),(948,127005875339414),(949,224851335888900),(950,18135842856281025699545094),(952,68726725247027),(953,391858251249393671),(954,3136185197056112009221),(955,116556286443604),(956,9408695262138332397718),(957,3186959),(958,118759537975432),(959,15100993648),(960,3318031),(961,232759024621528839717696741380),(962,3252501),(963,247720521171632135),(964,38388006891177951707627582),(966,3252503),(967,713087618620138287054299865113),(968,14646962506250126950404),(969,3350807),(972,15503646772),(973,140754468700334),(975,508963937866588197),(977,74357830281905344559308966),(978,3318049),(979,1783487578738401321),(981,3219749),(982,3252517),(983,990895831602266248),(985,3350821),(986,3186983),(988,3252519),(989,3285287),(991,140754468946125),(992,216057927548972),(993,1013427571419430952),(994,217707194990636),(995,88254721026087579625398276),(996,222105241501740),(997,224854020571180),(1000,4058752127208035393543),(1001,572019281593229374),(1003,1787976884513071108),(1008,55313890842610679671480414),(1013,9002857882568352759860),(1014,1076464776828543126),(1015,123710025187532),(1016,3219781),(1017,38385424153325907137044505),(1018,314455812589526081664652034054),(1019,9408884439714182652111),(1021,3187015),(1023,3252551),(1024,3285319),(1025,3318087),(1027,2555893126203350765299276764848153),(1028,14942268070955837972498),(1029,217709342736460),(1030,14647120165776485146642),(1031,38387195238940656766623769),(1032,15052948535398095282194),(1034,999912929481638033),(1035,238718270792998917),(1036,122408425217936016747962400),(1037,21103725753174213833784206204711616516),(1038,27381252195),(1039,26374619235),(1040,27112816739),(1041,1764713253186938012756388855562244),(1042,15089675365617135403014),(1043,4686036006805437251688),(1045,1098981124422664244),(1046,8214690355266556165292223898001429),(1048,1260133678297417662621697375581541731127304210),(1049,132506654793881),(1050,3318111),(1051,1040435979809554582),(1053,423386197420032007),(1054,100615582834820),(1055,9408879933364500881543),(1057,2089084),(1058,131951059804241),(1059,88253540411943916274876420),(1060,959356890315292805),(1061,38387564205356124442271766),(1062,563000534983155748),(1063,123315045791160495952724012),(1064,33854018585810625662386222),(1067,8302025744948517314766),(1068,508960090381033489),(1070,17181958359),(1071,9408839394920943370390),(1072,3136266277794537988117),(1073,15089828494601804316697),(1074,38387564205356127261220902),(1075,16980517077),(1079,69825095983126),(1081,140750240481454),(1085,15101305038),(1086,2072672),(1096,1015904),(1097,15053106176229332672544),(1098,2576175538527085489306150692552724),(1100,25389656068923175989297158),(1101,309518863138878024112683712532),(1102,51682885427219),(1105,631423777755140872551546732710),(1106,12282282137),(1107,17593863946245),(1110,1148557008301646014),(1111,119861063303365),(1112,4685981960860659482665),(1113,17181409334),(1114,68726724984883),(1115,210474894029341685010047090692),(1142,9297978736455073431572),(1156,4132561606655657492524),(1157,7895855035226115022873),(1159,463924093772251215),(1160,8855473083358559150134),(1161,9076694405056833142919),(1162,309519165554809374606010613785),(1163,4169432591650964299855),(1164,69827377741886),(1165,51682885672982),(1166,572017632325853206),(1167,563009333223923780),(1168,110621398472192531379150926),(1169,108313439240333),(1170,382838957366747161),(1171,4685981958111478079510),(1172,113260906021007),(1173,1071984270166614182),(1174,391843406298685460),(1175,1153060609002791125),(1176,572025878663061551),(1177,1148550411634614491),(1178,51682885394454),(1179,14295408774),(1180,1148550411231813822),(1181,972894631594926228),(1182,1153060609204125884),(1183,9408839395470833500310),(1184,572024226576769071),(1185,10268893316),(1186,17114587340),(1187,15053106167432971141196),(1188,959379433189441681),(1189,4686022496006085206095),(1190,1564844),(1191,2040049),(1193,4612122914324513988633),(1194,990895281846394932),(1196,141303955308668),(1197,121504558719084),(1198,51682885673030),(1199,2576168111189597817342659524132914),(1200,77380661375804228358357142),(1201,4464621033075656753200),(1202,119307280056406),(1203,140200014823574),(1204,140200014921878),(1205,4612176957519572533273),(1207,1108009217821393049),(1208,4685981958661636489263),(1210,414377898989232148),(1211,563017579560869933),(1212,1040434880297771153),(1213,3172948079714691497988),(1214,2576145825548512420449066393706528),(1215,30240126828564),(1216,136905774579798),(1217,1153060609002799292),(1218,3320765255823988736044),(1219,16711950551),(1220,136904298897591),(1221,9076843046387410673871),(1222,130857387352104),(1225,347128891874316298711202260550556442034224),(1226,9445881522748867059900),(1227,17181958320),(1228,17181409452),(1229,1148522370866495638),(1230,571987392802971689),(1231,17531453724441157293981700),(1232,34156250045217882449068076),(1233,562979093835259945),(1234,116004785676310),(1235,563009333559468052),(1236,10402971780),(1237,5111781310923188628067797985050771),(1238,14832804046),(1240,16980517069),(1241,4169432591651031081001),(1242,1751930493294796804),(1243,14429905074),(1244,9298113876332685008950),(1245,9335151512112766623956),(1246,4381532846036382140717100620898402),(1247,982941922646356913473246666773),(1248,69825498669118),(1249,1144053407936053374),(1250,1315075283132653589),(1251,15089860038491833032708),(1254,17114800353),(1255,631423777533779945867128914054),(1256,855775748757307536),(1257,990895282383364229),(1260,17181941936),(1261,121504424476732),(1262,69827377725500),(1264,8121090102),(1265,118757524570245),(1266,1139548159443697837),(1267,76775054650753708889129102),(1268,140204511600855),(1269,238713322386694149),(1271,105007051849766),(1272,34088551882790),(1274,104463134875671),(1275,31133160660864922755940356),(1276,124807187431476),(1277,76171329727821077353693380),(1279,314474552489441285133971152949),(1280,98530332310453589293457414),(1281,12819292332),(1282,1148555359436914863),(1285,32989040255012),(1287,572010484829167686),(1288,1148557009979424983),(1290,16980336855),(1291,1139538264241840292),(1293,414377898519330841),(1296,631423173033954123608812273836),(1300,405366852517666820),(1301,1107986125593870486),(1302,1107986125325435030),(1304,69827377856604),(1306,69822679752751),(1307,42374213577181429352227435052864430230),(1309,140204713083100),(1310,17181843639),(1312,16712122609),(1314,140204578291884),(1315,4685909891719534927897),(1316,30240126844950),(1317,1564861),(1318,2097328),(1319,508960090515308561),(1321,140750106255527),(1323,4685941425712012869679),(1324,77380439978843247753199768),(1328,436871705521209361),(1329,860244157368016937),(1330,8892402627796626964589),(1333,4132561614353581309996),(1334,69827377741871),(1335,563009333223923732),(1336,563017030140936269),(1337,9076838540038198648975),(1338,572010485164728352),(1339,122057670140046),(1340,9002984003701568995476),(1341,117108257235078),(1342,120958158512268),(1343,382836208453320729),(1345,127004800630824),(1346,17114734799),(1347,14295687315),(1348,140204511797463),(1349,563000534983155732),(1350,32989040254996),(1352,68725651431484),(1353,563003285440069692),(1355,9003056067342383816868),(1357,382843355278901268),(1358,139104932790455),(1359,382835108740366361),(1362,8707709976289488437393),(1364,118207768854537),(1365,140204511772897),(1366,572010484829118496),(1367,140202833830103),(1370,391843407506776071),(1372,27808430148951556166459412),(1373,391858252256043033),(1374,33854018585804027250196524),(1375,4612122915425703338009),(1376,14646962521644095184919),(1377,563003286044188704),(1379,247720521641435143),(1383,247727118711201797),(1385,139104396042404),(1387,279807698175818431620207411216),(1388,3800421130838347161625),(1389,1044959372659425413),(1393,120410818969748),(1395,4058752127208035762198),(1398,140204713025727),(1400,3136320334185749331972),(1401,1315075283132653581),(1404,572024230469492830),(1409,2576175538829833489089161882615852),(1410,999917878962077875),(1411,118209782145156),(1412,1080995317645164711),(1413,79167588868105),(1414,1139528367697477686),(1415,1548462),(1416,4464575966839121977352),(1418,1144046262788087982),(1419,4575283464424686731308),(1420,572019281995980887),(1421,140754200477912),(1422,1148536116372553878),(1423,4058752127206894788649),(1426,17181368496),(1427,69827377872990),(1429,9445818456959042117839),(1430,1153045214363582679),(1432,73753072152125359902728340),(1434,118757524684933),(1438,3579060193706555678737),(1439,27204041026120535947534340),(1443,31131979875570177766735876),(1444,9408965508355497320620),(1445,140200014921894),(1448,126451958226985),(1451,4685981958111276490793),(1452,572025879736934494),(1456,631424986976148929156377723030),(1457,17180385341),(1459,3837386691973973352455),(1461,572013781216280623),(1463,1108016912255041711),(1465,12752126126),(1466,127008694263961),(1467,76171182140351086490263674),(1468,122058073038998),(1470,1842001386330562566),(1471,69826370822199),(1472,34154294447124747430969348),(1473,140203907670055),(1474,792725353370058887),(1475,131951059410985),(1476,558479892791279653),(1477,9003002018649968648388),(1478,1139534415213011092),(1479,436871705521192977),(1480,12483698833),(1483,1040435979809603719),(1486,69827377872958),(1487,77380661402831873436532908),(1488,37783101318059662709923844),(1489,131949516365865),(1492,558480992504234021),(1493,1787959290313760772),(1494,11811676221),(1495,1837530776884428881),(1498,4464607518426269147177),(1503,2287643990609495269397),(1504,4575283472122610548780),(1507,34088551653395),(1510,53332421550148),(1511,572010485097603104),(1512,2292179711696996144672912345350188),(1513,1153061709319692478),(1514,17114833111),(1515,12818825270),(1516,1148540514956067020),(1517,999917327528108167),(1518,4685972947613352853567),(1519,3837386691972967055367),(1520,3837386691973973729321),(1523,567488191758958631),(1524,14967038156),(1527,37782068160772245918105604),(1528,140754602655920),(1529,4648854256392002174998),(1530,2555799030065094259274660068925462),(1531,508960090381459488),(1533,274751466596843564),(1534,4612172457768168833068),(1536,567488191557648428),(1537,567488191758975020),(1538,314474552673922236670552981580),(1541,68725651234869),(1542,9408965508355497582782),(1543,14429642884),(1544,69827176046639),(1545,29139474259987),(1547,140203907317936),(1548,4685972942113311342617),(1549,4132331908230449299472),(1550,3542180230654153293840),(1551,4685981958108659130390),(1553,3837386676580274069545),(1554,140754468946133),(1556,68725651152941),(1557,382828510462550021),(1559,1135029716073300092),(1560,117661570228367),(1561,77077913376038260135559344),(1562,140202699579596),(1564,2515249074903823188992562502352900),(1565,96114288681857373186736174),(1567,8523251549349388402833),(1569,9003002018100078477460),(1570,572024229395554336),(1571,549493036447866899),(1572,468396903785209861),(1573,563011532180086869),(1576,468400752277233669),(1577,972895723387936791),(1578,9076798002144061350038),(1579,572024229395554366),(1582,1085494518219399313),(1584,1153054008510218413),(1585,117106310848599),(1586,257516917532217056534332588038),(1587,76473450268042321884119185),(1588,68725584339004),(1589,131956831363177),(1590,14295687220),(1591,140204713058492),(1593,9445881510652762874046),(1594,16980353230),(1598,936845489248256133),(1599,1153060609002537147),(1600,1824027674583752780),(1601,1783495277937418316),(1602,1004420928631717972),(1604,14967038078),(1605,140202162446514),(1606,1040453574210543748),(1607,8523368657784918974599),(1608,16174760113),(1615,4575067280097163911190),(1617,990904630581035153),(1620,200665972908036),(1622,504463086280081412),(1624,2089231806845254059076751080964100),(1625,42374132388109497791028127430919815206),(1626,131407076188294),(1627,37783064370525569775231029),(1628,9372080965826292457557),(1629,1130507972356915350),(1630,1787975784867209222),(1631,50583239294995),(1633,4169459613796068098093),(1636,74357424381469331744276617),(1638,252566971723193293342576549927),(1639,2576175538527602074710204653879340),(1641,16980517041),(1643,50583239565331),(1645,609136020532996765652402487430),(1653,122060489080982),(1655,140204712976573),(1656,123709353918617),(1657,1153045214564909269),(1660,9076838540037728886919),(1663,84122707042437),(1665,9076770979996407218326),(1667,124807321936022),(1668,2097297),(1669,17114833109),(1670,9113790571682171748500),(1673,572019281391935567),(1674,17181958366),(1677,104466222629009),(1679,14942295096402295554124),(1680,999903582089298055),(1681,1153061699789250623),(1682,563003285842878496),(1683,52232909922324),(1688,9076798001593970188423),(1690,118209782366374),(1693,999917327058567313),(1696,990910679573217428),(1698,139103053717710),(1699,9445881521099398504670),(1700,441397847553171511),(1701,563017031214661709),(1704,139102718173331),(1705,8523368657784918950023),(1707,4169450606599229218833),(1708,67625804152854),(1709,4686036006805034360880),(1710,77380587606836832323993745),(1712,1769943792292634630),(1713,119860794851527),(1714,1153061708313141438),(1716,140204712845519),(1718,1787953244006555652),(1720,9335178535359059959996),(1721,9372081032906099392657),(1722,9076770979996205965462),(1723,1085491219751674061),(1724,309516142871203859368608210966),(1727,123314012683421475182051360),(1730,9076798002144061571207),(1732,1121518367436087431),(1733,5152341178370962201361577613508743),(1734,9076838537839242788999),(1737,5192893617573409778599405383106694),(1739,81917643235378),(1740,508960090515251217),(1742,139102651064473),(1743,12617908396),(1746,999912929481638023),(1747,1130525566757953671),(1749,572025879736934462),(1750,122609976647877),(1753,29140346839060),(1755,138554573168781),(1756,76473561083636745879830734),(1761,1085480221950484616),(1763,15436669071),(1764,103913848496181),(1766,1837535725022232626),(1767,17114734807),(1768,1108005919353659542),(1769,4169432557562143907857),(1771,4685756755037546512428),(1772,16712081623),(1773,7932955736241568268438),(1774,752176461297090601),(1776,2097393),(1777,118761551241366),(1779,3837386660635610390535),(1781,990910129817288852),(1782,936845489248239751),(1783,10268876934),(1784,1144046262788145329),(1785,990910129816895621),(1786,1040435979809603750),(1790,1837528577726980174),(1791,38386715538020300621275180),(1792,1130538759152394406),(1795,17114603735),(1797,1842018980395655174),(1803,74961665921338909469622420),(1807,563000534513369133),(1810,391858251249369095),(1822,468412297619251205),(1823,12752224305),(1828,4686036006804967399511),(1829,572025879535558743),(1849,508960089911697440),(1862,7305658333200229924999),(1864,17114300592),(1865,1085491219885859022),(1870,47833453633555),(1872,33539064520742),(1873,391843405828882440),(1877,118207768879236),(1881,47832447107091),(1882,563017029335531597),(1887,1013427024415490181),(1893,9408852905719624155286),(1894,1153054010859307213),(1895,53332421533776),(1896,508963937866604583),(1898,307043285955930541509908742220),(1903,30829305680793252013326340),(1907,885524789128048197636),(1911,572017632325853246),(1916,495453140528029734),(1918,4058752127205888040982),(1919,572013781216305199),(1922,968389931113570457),(1925,314474552341826793549437788213),(1929,1783478785128718412),(1933,391847256133115929),(1935,572025878663061566),(1936,117661570228361),(1942,463904850171043881),(1946,463901001746030614),(1947,3800421122591875735577),(1953,423386197419933721),(1961,1787996129121157170),(1968,118207768854664),(1969,118210252169382),(1971,13826097307),(1972,68726725238869),(1973,968378385771577497),(1975,463904850170945558),(1977,126457663250599),(1979,69827377856572),(1982,14429905062),(1988,2089231806845364757556692634509333),(1990,563003286044237904),(1992,68723436593188),(1993,572024229798355023),(1996,3837206520499544596488),(2002,1842020078028251140),(2003,1148555359906676951),(2004,68726724976693),(2009,55313042229327946379411543),(2014,391843405828792327),(2019,4612235519711716900941),(2020,1010196855158192875277879296077),(2022,563017029469773901),(2023,990900232534524037),(2025,554003234286264358),(2026,4685981958661636603942),(2027,558479892791279660),(2031,2140029502325107499012),(2032,468430991934283783),(2033,468430992672546863),(2035,563017030140862524),(2037,4169432579004164341805),(2038,105014568083509),(2040,391835709247488007),(2051,123616465476733266517180420),(2055,441403896880578610),(2073,88255421988844984502124548),(2093,17282053177007426723718187985863229444),(2095,17181409463),(2096,3136315798696392441860),(2100,69825297080375),(2105,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f21c7c38f0de9 0x175431244b98226 0x13363568644898f 0x1852267c5d10e71) (w 0x3f3437a451d8d22 0x163634c89ba8ac3 0x319a2dec6db1421 0x17244d9436186c2)) (q (w 0x15631080548bbf 0x1bd2058c5c90161 0x22c05c46159896 0x61e52581868173) (w 0x273a269c60f09a5 0x1ab451b46258d5a 0xd263a583488c8b 0x208a20bc3b5082d))) (q (q (w 0x3b43ba464f8366 0x19763738b7681db 0x225a153c2a7112d 0xaac44b42a98552) (w 0x6ee0dd88968557 0x225a0dcc1b9112d 0xac444b429b8536 0xace15988968563)) (q (w 0x225a2e9c5d3112d 0xad444b45d78bae 0xa7e14f8896856b 0x225a14ec29d112d) (w 0x1fc44b4217842e 0x1f603e889680ff 0x225a03dc07b112d 0x79c44b407580ea)))) (q (q (q (w 0x7a60f4889683cf 0x225a0f5c1eb112d 0x7bc44b41f183e2 0x6f60de889683df) (w 0x225a0e1c1c3112d 0x86c44b41ed83da 0x86610c88968437 0x7ea110c221112d)) (q (w 0x8040fe41fb8402 0x73610081cc83fb 0xae2041c2010105 0x8042f142b98402) (w 0x178e0a189aa8403 0x1dc2094c0230251 0x94c0e646718bca 0x8820e6c5970b22))) (q (q (w 0x7bc2df42538566 0x1cfc15989968b23 0x164635a85908b7f 0xc341cb81e7161d) (w 0x2c9a0f3c14b06f2 0x33ca33fc6050ace 0x1a7625e87550a96 0x1794353c69f0b31)) (q (w 0xacc60b46bb835e 0x1b96234872c8d7f 0x29c4834840d0191 0x3c7c4988e4b148e) (w 0xb92206c6cf0a66 0x1be6075815b002a 0x9e0138145001d 0xbca37ec9b5193d))))) (q (q (q (q (w 0x1a1c32247358baa 0x1ce6782896712d2 0x7123a7c4d90965 0x71634386730222) (w 0xd7636e835906b9 0x14d42b284ed1309 0x8ca36ec6cf09fe 0x15da155c2ab053e)) (q (w 0x2d840d186851b8e 0x15de09c86af0aba 0x22e23bac1ef1695 0xac405f477f8efe) (w 0xf2c02c88368fbf 0x7f21e5c5911406 0x29f46f648138136 0x1cac38587289047))) (q (q (w 0x2aec2d38a488e17 0x13c22d3c6690246 0x1f475f48298382 0xbd617a877c9083) (w 0x378c0b580291079 0xa62658cf10212 0x2322344c6890d4d 0x70c10d477d8392)) (q (w 0x6ee0dd821890ab 0x225e0f6814d0619 0xfe01f804302b5 0x15da0bdc17b05a5) (w 0x5fc19942d394c6 0x19ac4f78c0c8667 0x75c58f8be10c0a 0x4ec0f68966913f)))) (q (q (q (w 0x228666d8d028277 0x174c2c381c315b5 0x9361268d888387 0x68a454c55b1029) (w 0x240e25988ab9b8e 0xa961528d5109bd 0x1b0a26fc4671141 0x1d0c00746c382fe)) (q (w 0x68c0ba81770e87 0x7bc45248a1833e 0x7bc2eb822092a3 0xa9c03e81ba92af) (w 0x1a341688a21001e 0x4ec0f786790d16 0x744bf41bb8eea 0x37bc0b1496d803e))) (q (q (w 0x73c0f88a490232 0x2a3419d864e92e7 0x26b4028464f92fe 0xe9619d83a4931f) (w 0x264624e840b0935 0x179c7c8882507a9 0x1a2c21048258d8e 0x7bc11682310d0e)) (q (w 0x1ab40dd87750276 0x174c2c0413b86f6 0x14cc2c7442183de 0x16f44ca8bd88b03) (w 0x133667784cd0d32 0x306a4cbc2b313b1 0xd5a031c21100c6 0x1d3a108cc6f0d5e)))))) (q (q (q (q (q (w 0x88a1abc3cd10be 0x7a402682330372 0x1304755893e8e9f 0x5cc2c6898290bf) (w 0x5ce66985cf0be2 0x16362eb81eb0f45 0x1874619865704e1 0x195e153823284e3)) (q (w 0x18ac11981bd152d 0x1cac33986e307ba 0x1b8e2c3872918e6 0x3360d580cd07b9) (w 0x1ab43ba86871555 0x1d3e3a7821a8f47 0xf722bfc4cb0afd 0x14542bd84430a12))) (q (q (w 0x204a284c4cb0afe 0x15143f745158142 0x2cb415183dc8a8b 0x1546c942a39656) (w 0x161c2eb862103d6 0x6f42fa865880ab 0xacc02a88728aff 0x17fc0de859280ab)) (q (w 0x1f400741bd8d32 0xe2c5b045f58216 0xd5a32cc6b10aba 0x12cc34684231226) (w 0x15741c584b505d2 0x8c45e42e98d62 0x8e47f543579176 0x1fbe0e082188847)))) (q (q (q (w 0x1a146d38cb50961 0x12c635787290e56 0x204e58e855707b9 0xe7e27e83a3073d) (w 0x16aa439c4dd201d 0x27c1ee43b98772 0x27e6f680bd011e 0x68c3428dc71d95)) (q (w 0x524357854916c2 0x244e3438c0c8b57 0x110c311830b0a99 0x1cf47668aaf07ba) (w 0x264a185c6af0a92 0xe5c14382a70536 0x15361c085768887 0xba22bbcbd5111d))) (q (q (w 0x22e44db814b0d0e 0xba635c854d09b2 0x12cc311c3811155 0x4645ea8709185e) (w 0x2f5447c493f993e 0x249449f8a7e9307 0xa6c350493f857a 0x45c1c08397054e)) (q (w 0x26ae5ea88d49327 0xba42bb893f1325 0x15de35c854d09b2 0x25b43348bdf0eb1) (w 0x32fc23f847b0bce 0x220427e80ef14de 0x264c15e88cd11a2 0x92c4b6847e927f))))) (q (q (q (q (w 0xd4474849af81de 0x13f442c88710562 0x24fc47988fd1112 0x31ac2a6857705d2) (w 0x157425843518b7e 0x381c1a844b18702 0x15de03d800e86a3 0x13dc27f86ed17a1)) (q (w 0xd461a888c890e3 0xd4463580231195 0x226a1a8c8c90b7e 0x56244dc2bd1c3e) (w 0xb640da493f9582 0x103c1ee42d9874e 0x2c1417945578aae 0x13f454884529367))) (q (q (w 0x26be27e89ae9377 0x1a64220899507b9 0xd5a220c7371ad2 0x35447343579222) (w 0x18241dc491191e6 0x179c5d086630eb2 0x2a4c63486f70de6 0xac41cb43b989fa)) (q (w 0x198e00288ca8c13 0x57a220c3530881 0x3f7a033c15900ce 0x2a344bf83a5067a) (w 0x6a414680b2932b 0x10dc1f5807104ce 0x255a038c7c91ce6 0x4c41c185f50556)))) (q (q (q (w 0x7bc49585131bea 0x3a4a098c61d0bae 0x351c34182710fee 0x6a6499873d0a92) (w 0x9c61bd81ef1ec5 0x1cbc25484af02d1 0xe5c1538217148a 0x16ec2dc81eb161e)) (q (w 0x9c445c42178d5a 0x174c1a8427186a2 0xe0e39b84cc851b 0x1c7c11981390709) (w 0x2c3c1cb839b054e 0x161c1c082170c56 0x2a7c1b7824a87d7 0x110c304884486df))) (q (q (w 0x1ab410b862b161e 0x85e1c085d30b0e 0xdbe44080ef06dd 0x13f415e859d042e) (w 0xfac1b7421791a2 0x26ac27e82170b8a 0x9c415e83510b3a 0x1a2c2c84217919a)) (q (w 0x16431242718eea 0x7bc1bd830d04e2 0x22e42e987750d16 0x17d2138c21706a2) (w 0x4be0b3816b025e 0x1344465842701c6 0x22120b5c8cd0d72 0x1dbc038436f935e))))))) (q (q (q (q (q (q (w 0x1d6c3b38759018a 0x25b4074881d0f42 0x109c4458e0b197a 0x116c55f8e2503ee) (w 0xaf427e8e1f06de 0x1a5c21f88e680e3 0x9c40b58071110e 0xd442ce82171086)) (q (w 0x154c05a83dc80e3 0x269a05ac61d0e7e 0x1dc03840c581de 0xe04371407186a2) (w 0x1d042a485870fee 0xd4403886630d5a 0x20ac1194071851a 0x7042e8858d0066))) (q (q (w 0x1de2eb858701be 0x2fa074c2cb05d9 0x8820b5c08d0552 0x85e2eb829f03d6) (w 0xcc1fd86e905d5 0x7042e885930b2e 0x1c4138c5870ba6 0x524746428d86a2)) (q (w 0xa7e1e481f100ea 0xd4414686ad00ed 0x3dac09d407180e2 0x232203bc37b03de) (w 0xc45f3407180e2 0x57433285670de6 0x3b7c7de87731076 0x3ac0728a4904ca)))) (q (q (q (w 0x28414e82848277 0xa3631581eb071a 0x8b41c487ed1691 0x303431883fc853b) (w 0xaa614e830d1336 0xdbe0578bd51195 0x20c2154c6870551 0xe262f3866908ba)) (q (w 0x68c65d85151251 0xe360a58659163a 0x365c5c88339069d 0x25a470b82bb059e) (w 0xa4c21d82fa87d7 0x25a41f5868710da 0x1c42e686b9026e 0xe22149c37b0d62))) (q (q (w 0xe942298cbf067a 0x3bc4a980c51436 0x235427e8293110a 0x17341b782e906ae) (w 0xe32149c0710092 0x23a4174c37b0aba 0x1c402482931182 0x1a141d9889e8527)) (q (w 0x136435784b50966 0x173438486b91912 0x3cd408c82d300e2 0x1d62169c29300e2) (w 0x11fc65f82fb8bce 0x3bc06288170f0e 0x23fc27e854d1112 0xaf4038836f05a6))))) (q (q (q (q (w 0x6cc22f42d38526 0xd5e0eb897f08a6 0xee402186d91805 0x1241ab80f112f6) (w 0x3cd479682bd1346 0x3c62e684fd19ae 0x205c08f82fb08fd 0x335c07880ef018a)) (q (w 0x235447484fd1e6a 0x12414982bd05a6 0x23441b780710e12 0x24441748070818b) (w 0xefa078c0c511ea 0x2c436c8805080a 0x46c08f8c030ed6 0x15344438925102e))) (q (q (w 0x3cb479a89831346 0x244407888bf057a 0x23cc47a85cb01aa 0x3160388709018a) (w 0x31206ac38b0719 0x9ec0fe40f19c0e 0x314078866284f7 0x1ce2078c383018b)) (q (w 0x22e42ae813f06f6 0x8144bf4293818a 0x3c607888d485a7 0xba619d86d31fcd) (w 0x30044bd828b00d9 0xba44cf89f11492 0x3c44d184fd19ae 0x53c2e684930e12)))) (q (q (q (w 0x1c41499073057a 0x1d8460587c480db 0x1b446640f199ae 0x259c346864480db) (w 0x1cbc2db8d348527 0x12cc25a86850d1a 0x1ae426c88b90296 0x1c245eb855d0d5a)) (q (w 0x346a062c06d018a 0x21dc08c8381070a 0x24945c78c9f0672 0x223c37d8c2f11da) (w 0xbdc15e870917aa 0x1b6038806d018a 0xec773815508ed 0x84c21884370876))) (q (q (w 0x2924600828b04da 0x268c66b899f13e2 0x1c2403684fd05d2 0x31483982bd0b9a) (w 0x1b646888cd00e2 0x322c0a586870525 0x232c703806c818b 0x1b646880710092)) (q (w 0xba149c68f0465 0x32a45e642fb80da 0x10c41228bc10bde 0x11021abc9630c86) (w 0xb14830436f80da 0x1940aa8157060a 0xe260eb8b1100d2 0x23541c1836f11a9)))))) (q (q (q (q (q (w 0xe0e313887e86df 0x3da40ec806500ad 0x30ac07386cb17de 0x124c38483831572) (w 0x15c42ba84370862 0x230202bc4fd0b9a 0x3b9a02bc0570c4e 0x2c44061804302a6)) (q (w 0x18e431f8efd163e 0x11e46248a291ed2 0x17340eb85af08a6 0x76621d843709fa) (w 0x30ac56380e707e1 0x10dc0ec88891572 0x15c2b88575080e 0x2ff202bc4fd0d5e))) (q (q (w 0xa2c1488efd0c76 0x16bc229838902a2 0x19f445c438383ae 0x10c40ec438980da) (w 0x3a842118bfa83b3 0x76405883811966 0x1734357888903ae 0x17341c141d989fa)) (q (w 0x76435788cf09fa 0xdbc17d80570712 0x15e2ae807100da 0x22e20ecc2fb1101) (w 0x2ae40738bef158e 0x15d421884371856 0x1c403681d90f32 0x39e02b836f09fa)))) (q (q (q (w 0x14a40d083ff1ecd 0x72c4aa81110b32 0x21a41cf8263022e 0x161c37386b909b2) (w 0xbec1b7806d0ba2 0x76407381a700ae 0x1faa02bc8cd0aba 0x1c2a073c5d106b6)) (q (w 0x176401941d98702 0x3c0e286a08067 0x2fc42d5872b04ee 0x45c2ee89e90702) (w 0x15c2a4806d0e82 0xbee390872284c7 0x3c1e481491d95 0x17744f48685038a))) (q (q (w 0x1524357874103b2 0x15e036805704c6 0xd4c0e385ff1549 0x15e02b88d0838b) (w 0x155a0ecc11705f5 0x15c46542638232 0x1fe217dc0710092 0xe9c2988991138e)) (q (w 0x27ec00e83df1452 0x185423c83a3084e 0x17442c387991186 0x17142e584fd11fa) (w 0x1bd422d80af11ea 0xbec47580050046 0x15e038806d00ae 0x2322036c4ff17ed))))) (q (q (q (q (w 0x1ea4819405780ae 0xbee62489b502a6 0xa745c88b0f069d 0xa764b48687059e) (w 0x3b9a17acb3505e9 0x159c6a5435b8366 0x1a414189f70cce 0x2b647a18eb3060a)) (q (w 0x11c40eb8fe11622 0x3002141c5cd0246 0xb0e18383050586 0x220a13dc05304f5) (w 0x3144751436f805e 0x14c0fe438380d2 0x232c10888d48713 0x15a108c0570dea))) (q (q (w 0x18dc4f0438b9b9e 0x226a1cfc057071b 0x41cc01d897b01de 0xb7c44d43b999ae) (w 0x29241dc820d196e 0xba466b89a3133e 0xee627e9073057a 0x6dc3d687d9067d)) (q (w 0xb140618304836f 0x1f8c3f883a68187 0x2a4c37b83e906da 0xf3c2e0853e858b) (w 0x1fa43f88835074e 0x3da448f836d0fc6 0x74656433f848a 0x13f44dd8a930dee)))) (q (q (q (w 0x269c656847e87d7 0x54c4bd43f189fa 0x32b43b841538076 0x54c45b830508f2) (w 0x6dc10683f10186 0xc6c1dc84fd17ce 0x5c106415387d6 0x4c0874017803e)) (q (w 0x2fec0e8801708fe 0x13f41f5831b02a6 0x1c2416240138772 0x13f4384833f09fa) (w 0x5e11282270926 0x7e4dd801d1525 0x9144d3801d123d 0x124c0098017003e))) (q (q (w 0x1c402b86370e12 0x4e10884fd073e 0x15b4295838507c5 0xc143ac81190b82) (w 0xce47598771156a 0x1c241f58be7195a 0x7427e80570c6e 0x5e038842703ee)) (q (w 0x15841e086671569 0x1f5c1d38991093a 0x1f9c3f287f11002 0x89c112836d0fc6) (w 0x7dc2e5801d002e 0x232c011845b084e 0x1c438482110026 0x15f2009c8cd073e)))))))) (q (q (q (q (q (q (q (w 0x7e22486f309e6 0x1b3400f833918c1 0x24e439486e107ba 0x232c2a486af173e) (w 0x235402b873d000a 0x4c00288cb115a 0x6a45a8401386c6 0x232c2e2805700e2)) (q (w 0x8c1c588ca803f 0x54e15e89a2821f 0x6a637982450ddd 0x1c42e580211181) (w 0x22e20dbc0570c6e 0x6dc02b85c50bf6 0x2d4408741b7821e 0x2e0c4f8420d80e2))) (q (q (w 0x15c10681b70026 0x13542f980b4844f 0x2d62e280570c3a 0x73c37586710601) (w 0x13f41d185050ba2 0x2d446586f503ee 0xbdc466820d044e 0x43c0098057036e)) (q (w 0x43c002801e8027 0x1dc418040138026 0x7dc00b801d195a 0x1f1200bc8cb084e) (w 0x984601401d8f22 0x2d400b401f93e2 0xbdc61483eb003e 0x1c2410884fd036e)))) (q (q (q (w 0x82410680570c6e 0x23340388013021e 0x4c143830a802f 0x5c00288cb0422) (w 0x15da009c8c900ae 0x26a40c6401780ea 0x148c047807500f6 0x10aa00fc2b51b86)) (q (w 0x1f44f14071875e 0xf3205ac4c110be 0x2d2087cdc704ae 0x2d6440801308ce) (w 0xf347b9804f0fdd 0x6de27085a4809f 0x1661e680590c45 0x5240fbc395001d))) (q (q (w 0x16425d89ad0286 0x166357801308ce 0x1d846058e1f0f89 0x26546f980e509e6) (w 0x19dc524826503be 0x3c08c80110226 0xd1c1c08d31163a 0x233c45c88d5057a)) (q (w 0x119c35780591ad2 0xc4202cc0b50026 0x52c05ac6af0552 0x1664c9805906f6) (w 0x29241b181cf1145 0xf0c25d81190cee 0x4c23386af0c52 0x44c1d584468413))))) (q (q (q (q (w 0x2c3a106c347001e 0x24c1068193140a 0xd1c1ee800f0226 0x8246c689ad07ee) (w 0x24e23386af1172 0x942104c01300b2 0x2c1c25d87790792 0xdec0e181ef0d5e)) (q (w 0x4c104805908ce 0x7c41e486fe8413 0x19540dc82ef13f2 0x13c408b8115135a) (w 0x3e9a0dcc5d508ce 0x4540dc80fb0c52 0x82402c8013022e 0x2eac52440599b9e))) (q (q (w 0xd8c45584ba8373 0x1abc79a8f2d0232 0x233c02c801308ce 0x1a7c13e41f19172) (w 0x4a086c10d0413 0x352049c1f10126 0x164049837b018a 0x16f446a40599b9e)) (q (w 0xbcc20e89128127 0x22ba062c1cb18fa 0x13dc2f686cb0806 0x124c2ba857309e6) (w 0x3a06ac0130e12 0x2e440a4819518fa 0x6844a481771026 0xfdc06a842f108a)))) (q (q (q (w 0x4c08b81150bba 0xa4a06ac38100da 0x22bc1ee858708da 0x68c58e8dc70142) (w 0x175423386af0976 0x35606a88d083e3 0x5245c880c5001d 0x7c40bb819507ba)) (q (w 0xfdc0d083811292 0x21a408b81150bba 0xbc44080d5034e 0x24c00980590baa) (w 0x33ca02cc8cd1b9e 0x4c02c84bd0e82 0x22bc6f540598aba 0x7b425184ba8127))) (q (q (w 0x2532062c6b7078a 0x5ea06ac81502d6 0x8cc237813301f2 0x274c052808d001e) (w 0xd6404f80bd017e 0x285446a409f8562 0x35ca052c57509fa 0x1642b186b9142a)) (q (w 0x2961ee80a5108a 0x68c02e8fed1171 0x3c1e280a9018a 0x17d40b48f61020a) (w 0x13cc2958139033a 0x35202ec5750ae6 0x2a603f852b0272 0x13cc27e809f11a9)))))) (q (q (q (q (q (w 0x211403f80a90ae2 0x2941ed805d085e 0x315202ec8c91102 0x320c5d588b90d6e) (w 0x1ae40a784d90a56 0x46402c88d70ac6 0x293c0378572813f 0x57c076803b013e)) (q (w 0x3bc18a8e73179e 0x16446488d711a2 0x225a02ec05d0077 0x23c3ef406f86f2) (w 0x27e217884500fe 0x3a845bf860703c5 0x2a3421183410452 0x37bc01c806f1172))) (q (q (w 0x6742fa8f6101c6 0x14ac2ba84f309fa 0x32043ee8c830f72 0x27c02c88d707be) (w 0x27c2b9406f91a2 0x232401d888100de 0x1d2c4cb403b80ba 0x1be09f816280bb)) (q (w 0x27e4bf8b891519 0x2352052c74b046d 0x15d4054c4fd00ba 0x302c4a08984817f) (w 0x22e436780f30b82 0xacc02e81e711aa 0x2f3c29a80bf0aca 0x15c205fc05911ae)))) (q (q (q (w 0xec46480bf0152 0x3c082806e8077 0x225c18882d10bea 0x5d42fa406f8d6e) (w 0x1922054cf61031e 0xde403740bf9c7e 0xd9c134871880df 0x28b206ac09f018b)) (q (w 0x3e6153829b0296 0x1be440813f00dd 0x27c1ac80e30151 0x13f483480c511aa) (w 0x16446b84f30ace 0xd8c38880be8153 0x11fc4b6875c817f 0x10409582790f16))) (q (q (w 0x2352095ccd7057a 0x2fc32083590d8e 0x60c1cb41338e22 0x17d446882ab1ec2) (w 0x67c0ba813302ee 0x4ac1b1836706ca 0x15a429a852f0272 0x16446b84930a56)) (q (w 0x3d82099c8810152 0xac405e809b1bde 0x2f6217884500fe 0xacc02e808111a9) (w 0x2a4099856d017a 0x235c440806f1172 0x352037c03b00b2 0x2062b384fd20d2))))) (q (q (q (q (w 0x3a845bf86071dbd 0xaf464f809f023e 0xd844a680a48153 0x296468889511aa) (w 0x250405289950151 0x11ec23f866512da 0x8f40d7808119ae 0x79c45c892514fe)) (q (w 0x3bc46b88690562 0xec02c806f034e 0x9c10d403b9192 0x161c159825301b6) (w 0x1be0f78f7c804f 0xacc0f340a598d6 0x29601d88b9014a 0x2742054c05911ad))) (q (q (w 0x26411980bd82ee 0x367c4a682b10536 0x3562c38359037a 0x13f44ee8b630255) (w 0x4e406a88d50eae 0x1ae44408c6b0d66 0x17142b180590926 0x27745d6812a81ab)) (q (w 0xacc02e88d509fa 0xec24980a901aa 0x25047eb405d814a 0x159c27e866520d2) (w 0x25b4567847f08fa 0xaf454f823d01de 0x167412540d5924a 0x225437e412b98d6)))) (q (q (q (w 0x8f407787c70f52 0x18dc49282bd153e 0x17446b80d50256 0x2324052803b00b2) (w 0x1762ad8d3a8077 0xe4c0468b8503f9 0x341c515831306ee 0x38c54d40a58d16)) (q (w 0x149c50b8ca3035e 0x1a640e683a30762 0x4fc20f8cff014a 0xf72052c6b706b2) (w 0x17f42ff8a1500ba 0x2e1c422864880bb 0x160c3b140d591a2 0x52c1bc89bd00ba))) (q (q (w 0x354052888109b2 0x22e446888cf0c0e 0xec10085630d32 0x29646a80a90d72) (w 0x27743ab83391165 0x2a405286e709fa 0x29602c85630d72 0x30fa095c2731fad)) (q (w 0x4ce0a5837906b2 0x168c10981851551 0x8b434381cf13a2 0x1da44db830d170e) (w 0x4fc1ac837912f2 0x2e3c099886882d7 0xec0b5888101de 0x277419c905e8267))))))) (q (q (q (q (q (q (w 0x4cc3ab88d509fa 0x158c02c86b91172 0xd02052c0a9014a 0x4ce17182e50362) (w 0x1432052c38d0149 0x3114796804115e2 0x27c04086d706ca 0x13d427e9073057a)) (q (w 0x68a040c99d09f6 0x4e465183dd0ab6 0x5ae50a84e30142 0x4e40b588a918e9) (w 0xf742958cea82d7 0x1c34303895e82f7 0x11d4440816b01aa 0xd9404f80e301de))) (q (q (w 0xd6427a82bd06c6 0x13ec46884fd11aa 0x9e402c88d7133a 0x16446b84930102) (w 0x13cc27e88d5089e 0xfa43f984508103 0x27c23489a7063e 0x2a344bf847f08f6)) (q (w 0x27e8398cd7133a 0x60e4228bdd01a9 0x3d4a0b5c35902d5 0x1b3c2288c811faa) (w 0x1d1430187c50bce 0x23544ee80f31462 0x3bc440818302d6 0xd8c1b2809f01c6)))) (q (q (q (w 0x20446882bd0926 0x5ae02c88d7133a 0x25fc23f8203051d 0x9e44e087d30ed6) (w 0x23440b5804113e2 0x235c0408cd70926 0x10a20b5d07300b2 0x26c401283dd02ee)) (q (w 0x3c2012c359142a 0xee430182df00c6 0x9446a89dd01e6 0x27c07788810272) (w 0x2674249836306ca 0x235c040816b0c6e 0x2352031d07300b2 0x25fc44d81af15a6))) (q (q (w 0x18c7968279119e 0x124c040816b0c6e 0xb92031c03b014a 0x2322040c2e31752) (w 0x1efc61a409f80c6 0x29628e87310db6 0x13aa078c6870e09 0x1b0a0b5c4f304b2)) (q (w 0x6bc56941838d26 0xaf43f982e4830b 0x1fcc54f419583ae 0x22fc0cec2bd03ae) (w 0x2be413a89f48343 0x1b341ce886b14c2 0x1e6c380837d1aba 0x13cc3bb88df06b2))))) (q (q (q (q (w 0x230a0f8c7470d22 0x2be20cac8fd032a 0x355c43442038ace 0x1c0c1be85e51aba) (w 0x171427983590f36 0x1aa43a386910d82 0x3bc54e800b032a 0x68c255842c832b)) (q (w 0x9d413b80850ab6 0x17f41ce8d5d07ba 0xd743cd870306fa 0x1d1c34884f306b2) (w 0x1c045298e00810b 0xd64106c79b06ee 0x89e1bb825e8423 0x5ac0f880850329))) (q (q (w 0x1a4435486c31bb2 0xa4445840858e8e 0x100c3618f2d1bfe 0x17f411383dd10fe) (w 0xd7400588890f36 0x179434887010d0e 0x13ec3a383590e06 0x214441888b09ea)) (q (w 0x37640b586a909e6 0x1d1c3488210810b 0x1d1c348820c832b 0x684354819483e3) (w 0x221c00588f311b6 0x5ac3a380850d86 0x21635484f30d22 0x65647f84fd11b9)))) (q (q (q (w 0xc345bc83890345 0x8361bc81a18296 0x86c111807503fd 0x29fc19c81af0c12) (w 0x232203ac2b1124a 0x5ac46688d509fa 0x29446b4085810a 0x32e447240a589e6)) (q (w 0x2d2a108cdcf03ff 0x5343438b6f03fa 0x2c05a859b0e56 0x2d61bd873b0d52) (w 0xc343438b090e4d 0x129c58d414d9336 0xdec05a8559029a 0x2d639d86a90016))) (q (q (w 0x4640a6c38112c1 0xaf40ff8c85060a 0x53210dc19503ae 0x13f41828119185e) (w 0x75c15e81ff0436 0x1cec05a89b9032a 0x2c0b581ff0422 0x5ae6178d14829b)) (q (w 0xccc0ff873b0305 0x21405286a9029a 0x1aa452080b4814b 0x1a1408784ba816b) (w 0x2a242ae8381163a 0xaf40eb83050232 0x23cc35480b5117e 0x23ec0df81830016)))))) (q (q (q (q (q (w 0x234c3548085014a 0x2961be839c810b 0x24dc0078fcf1885 0x1d24525819e816b) (w 0x3a087c14302ea 0x1acc6c6814d8386 0x1ec3d7419588ce 0x63203dc2890116)) (q (w 0x4040ba8749030e 0x4063598d8c8117 0x61e2a0854710ad 0xf0c0078df110a9) (w 0x164406d81450b76 0x174c35b858703de 0x5163078b0281b7 0x15ea0cfc7530305))) (q (q (w 0x234c27987530986 0x216042854b010a 0xb54085c10b1bdd 0x1d5415141bf8a16) (w 0x1144694211898a 0x3b441374085810a 0x79a10dc36704ce 0x15c207cc6b701f2)) (q (w 0x22c00741e79032 0xf74288807b181e 0x88e15983968117 0x89e3e48c810ae1) (w 0x8de19d833d0f89 0x29f2122c3f501e1 0xdcc05b80a3135a 0x1a3413d8dda816f)))) (q (q (q (w 0x36e2125cdc709d2 0x9462338d751ba2 0x17d2125c24b0345 0x2c3c4cc40fd81fa) (w 0x94e526829b054e 0x42c0b342578eae 0x1d1c0c1410b82d2 0x23020c1c8d30d52)) (q (w 0x1d4434425981f2 0xcf43e481e7034e 0x22e45468eff0676 0x2354077817f01f2) (w 0x12fc4648881119e 0xcf411340758016 0x79e5468eff0676 0x234c042807511a1))) (q (q (w 0x234c26188cd0306 0x1d1c684407591ae 0x89e05889848307 0x3bc5c7818310d1) (w 0x60e25f88c91102 0xc2429a852f044d 0x83445c422796b2 0x3bc56181e70a56)) (q (w 0x15a45ac41e7919e 0xcf4113843703ce 0x23540f3c9530676 0x162444088cf0306) (w 0x234425f88c90016 0x1d446b84c3119a 0xd3203ac8d3010a 0x1a443548bd315da))))) (q (q (q (q (w 0x1cec42e41838e62 0x91a03ac8d300ea 0x83603a88d30d52 0x1aa4152814904a1) (w 0x44c10442278d22 0x91e1d0800e8227 0x946005873b0961 0x89e4698075044d)) (q (w 0x232454e819d1171 0x233c4408075044e 0x676469800b041a 0x234c0ce818311ad) (w 0x50c104800e8307 0x1aa412684df126e 0x2354468800b119e 0x79c464414391ae))) (q (q (w 0x162446788d70286 0x235446888810016 0x214106818304a2 0x233203ac07511a6) (w 0x1d64698075130e 0x2162a583631205 0x1d6469804500e9 0xc220a1c11f077d)) (q (w 0x60e2978c81175e 0x192c32184371341 0x6bc0d885950bca 0x376403a419d8b92) (w 0x37419a407591a6 0x8b431683ca81bb 0x1ad40f780990b76 0x208204cc5870ba6)))) (q (q (q (w 0x13fc14041e7905a 0x826367853309ee 0x272106c6cf065d 0x83411482250516) (w 0x6cc3b0409d8b92 0x1bb417182e70582 0x202c0778ff1013a 0x2c9a04ec50109f2)) (q (w 0x1db2106c60d0a72 0x29b439642259fe2 0x2fd2113c5371232 0x332116c123057a) (w 0x19cc24840cd8702 0x9466238cb0849b 0xe5a030c1a700c1 0x1094618425f856e))) (q (q (w 0x1a0c539426193ce 0x248a133c6ad140a 0x1d24247818d06aa 0x58a0c6c17508d6) (w 0x158c12b426f8bea 0xebc686838684eb 0xf6445742778d3e 0x161c34f8277039a)) (q (w 0x9e64a688a084ef 0xe5c15b80bd1921 0x2f61bc8137061a 0x305c54289ad02f9) (w 0x4dc543826e84f7 0x114441427d8212 0x1d4c0bf86c88503 0x1d1c12942898992))))))))) (q (q (q (q (q (q (q (q (w 0xa4e00588ff051f 0xd6429287470ebd 0x232c46688d50a66 0x256412942a38d2a) (w 0x1d446982930546 0xa4c14788e28527 0x1d446988cb0dea 0xa4e3a3893c851f)) (q (w 0x2c47f83590a4a 0x22e2151c8d30d2a 0x7c446688d7101e 0x1d1c6128d0b0cf6) (w 0x232c46a83590a4a 0xa8c469828f00ea 0x7c646980451102 0x203c2998fb31619))) (q (q (w 0xa8e00583f90b92 0x1a9451d863518e9 0x1a443a382a31386 0x7c447188db0502) (w 0x234c46586f5051e 0x23520f8c8d100ea 0x7c60f882818a3e 0x2de45b982a71459)) (q (w 0x1d4465428f86f2 0x3c0f6816480eb 0x13dc60541ed950e 0x1ec00b80b88547) (w 0x41c469407b8562 0x1be423889f68173 0x1c3c15e8123148e 0x1ec0f642a58a66)))) (q (q (q (w 0x3924466407b950e 0xaa60f880750172 0x234c154825511ad 0x3cdc45c425591a2) (w 0x14cc0cd88d68553 0xaae0a8849e8337 0x1134250850713ed 0x342443442b593d6)) (q (w 0x235c39d82b5034e 0x113459f42b596b2 0x29847c6891713d6 0x107c4348845034e) (w 0x1cec15a8ad91172 0x2c2c48b5911ae 0x82453a419b8336 0xed443183d48413))) (q (q (w 0x7f215ac06d1a4a 0xb3c05b830f028e 0xde468d83970462 0xaa40fec00b0d56) (w 0xce415a81a710d2 0x211405842318336 0x1cec036841f130a 0x349448b820911ae)) (q (w 0x2c2c48ad91172 0x69c0fe886880db 0x8c456c88b900da 0x66c19c833b067a) (w 0x1d40f888d30172 0x1b646888cd04aa 0x234c022c0451101 0x1d4c129406d80da))))) (q (q (q (q (w 0x234c144806c8163 0x1d479b80b88337 0x262445c40b98336 0x11405c88d300da) (w 0xc5c47d406d91a6 0xc5c46440b991ca 0x1140368075119a 0x1c3c4fb419b91a6)) (q (w 0x11ea0fec4ff0ace 0x116c367894b013a 0x66c05888d2813b 0x1b603688c88163) (w 0x2c403a84db1171 0x235a104c8d300da 0x8243558619013a 0x234c0778075020e))) (q (q (w 0x2c4036819b03e2 0x253c46888d3008a 0x424097406d91a6 0x2762d4843e80eb) (w 0x1d240498cf903ed 0x174c0de8525018e 0x2c63598ae30b0e 0x148c04a82b10739)) (q (w 0x6240c7818b129a 0x1acc058875701ba 0x174c03686b908ce 0x25634f85870386) (w 0x3763e283230371 0x41e15e82690435 0x19dc0b88bab0f29 0x41a41b283270a5e)))) (q (q (q (w 0x394505801b0dae 0x106a0b8c2bd05c6 0x6c0728cb10482 0x1b415e8a0b05c6) (w 0x62e11c8cc28313 0x11920c1c18316b1 0x1ea42c2866f1d9e 0x14d4389419b836a)) (q (w 0x36c04c41b98c1a 0x73c2f083fc8133 0x52c3f0830d0a56 0x6f63038379136e) (w 0x2e5a01ac1710069 0x18c46f41f18d1a 0x19fc142420980da 0x2c3c4ee80a103ea))) (q (q (w 0x2861bc839d0672 0x13441182451a69 0x26c1ee8103011e 0x2dc12580b50ab6) (w 0x149434d835906f2 0x136543814b142a 0x1741bc80f1172d 0x176292835900a2)) (q (w 0x14f2026c59d0099 0x23fa047c28b1f32 0x72446540918122 0x40e036805901e3) (w 0x122424381f1126d 0x24dc33c8b9683e3 0x23ba0f8c48903e2 0xf5a0fac0591a16)))))) (q (q (q (q (q (w 0x302c70f87c51802 0x7d402b421b857a 0x26b445781f080af 0x9fc2a5819483e3) (w 0x8c628f88ee83eb 0x323200ec3a50039 0x12f428c81a5030e 0x91628f88e28473)) (q (w 0x1b46d9856f05cd 0x4ac3b6424b8316 0x92e303824a84ab 0x8c61188b8d0489) (w 0x1d82122c6b10c31 0x195a0c8c7b90322 0xc3c1cb82cf0536 0x1b64396426986f2))) (q (q (w 0x9fe1d28dab08d2 0x21bc11381210a85 0x3592144c6cf065a 0xb8a154c7410702) (w 0x40400742b5916a 0xb160c2897e856f 0xb3e480805911d1 0x239447d806311e1)) (q (w 0x231a16ac06d0026 0x9a177c8bd00b2 0x7d2013c1ef0bae 0x16447741ef897a) (w 0x18c46e41f5921a 0x18c47142f380da 0x15ac0cd430980da 0x282c4ee80eb01ca)))) (q (q (q (w 0x3cc15e86cf151a 0x13841e989208617 0x43c007430d901a 0x214c6418616821f) (w 0x96612c88e8861f 0x7346d68101021d 0x173c34f89ad072a 0x43e23380d90b0e)) (q (w 0x1b3c60880890425 0x3ea41f68c0a8113 0x300c19183008623 0x17ec01388f08627) (w 0xcec0b843158bae 0xc8e15e8f88863f 0xad2193c3991189 0x25fa192c33d064a))) (q (q (w 0xdc211eca8d047a 0x17c42c685b30a1e 0x1acc2eb80d90b0e 0xcbe3a581730d36) (w 0xc0a02ac75500a9 0xaf41b28f9106ea 0xcce308884e8607 0x2a320c2c1851415)) (q (w 0x3f5c19aca0b138a 0x2ebc4e0872d067f 0x32046cc82950c96 0x1f3c3e587c9162e) (w 0xd1e3e287ad0f82 0x1c643208dfd10b1 0x263445c434d95ae 0xd341b0c60506bb))))) (q (q (q (q (w 0x3f5c19a872d04b2 0x1eb41a383cf086e 0x352219ac7cb0f8a 0x159c40f847f1012) (w 0x25b407587b70f7a 0x10476f81e3159e 0x5c42978bc713e2 0x11a0b8d06906ca)) (q (w 0x21cc2b8815702a2 0x25c64081e1077a 0x1ed43fd8585175e 0x1ecc21d84370ef6) (w 0x6d40cd87a90f62 0xb8c0c0801b01ca 0x6e415f870705c2 0xd8412c40478dae))) (q (q (w 0xcd40b880470256 0x1f143d6833e808f 0x261436a8c3a812f 0x19043218295086a) (w 0x1f043f187cf162e 0xda429d871882e3 0x23fc06888f28337 0x66a0f0c8b9131a)) (q (w 0x18140b883cf07a2 0x20e43f1809703c2 0x25e02387cb0f82 0x19bc29d845d09c1) (w 0x1ef43dd881f106a 0x27c402081e30f6e 0xd945bf8411178e 0x5c636b82bf20d2)))) (q (q (q (w 0x1c7407182311199 0x1814139870705c6 0x25c15f817103c2 0x10dc5e04047808e) (w 0x41c36a85350c86 0x183c4a080c5146a 0x2c5421088b8812f 0x18dc04b825906ba)) (q (w 0x11e023825d0e12 0x224204bc12d0df1 0x10476f4047808e 0x18ec05940c593e2) (w 0x15c46b41078c72 0x11e31b806d008e 0x61202bc003012d 0x3ac06283651fae))) (q (q (w 0x234446782c501ca 0xd040c24097808e 0x8a40ed80070fb6 0xb1407580e5012e) (w 0x1e02388cf11a2 0x22f2013c0271171 0x234400380270042 0x235402388cf00da)) (q (w 0x232c19781f4800f 0x1b44688007059e 0xf246c54007808e 0x14943a480b5032a) (w 0xec34d858706b2 0x18dc35980590b8a 0x2352023c8d500da 0x199c0404097865e))))))) (q (q (q (q (q (q (w 0x11c04b88d08103 0x232c44888cf000e 0x11e16b8090800f 0x1e03680070926) (w 0x3bc46483590161 0x262048c23d01c6 0x1b402c88b9004e 0x235400388cf0122)) (q (w 0xa62003c06d008e 0x1dac4e090691022 0xbfc7eb82550ece 0x814468815b0236) (w 0xb8c0d787f315a6 0x147c466897f0f0e 0x24615e8817133a 0x1d2405a8dad0201))) (q (q (w 0x38c1ac85251886 0x11cc233869b0122 0x1b402c88d70926 0x29fc10387f28123) (w 0x233404888c900c6 0x235c00388cf0a3e 0x31a031c06d00b2 0x25346218193092a)) (q (w 0xce4464869b0a4a 0x8f407180ef1416 0x18c00381b1046a 0x2e3c02e886880c7) (w 0x24645c80d1119a 0xf240fc81970201 0x17405a818f0106 0x1a6c233814b150e)))) (q (q (q (w 0x244071852506b2 0x18c45c88cf000e 0x8446685cd013e 0x22e4036800701a2) (w 0x6e4362400780c6 0x235202ec4f50682 0xf9c02e4007800e 0x2a6c1738667057e)) (q (w 0x17607782e51436 0x48c52482d31d45 0x1b4003804680c7 0x6240c5812a800f) (w 0xaf452b860716fe 0x11c43388d0808f 0x11e036859d087a 0x11c45c81bd0041))) (q (q (w 0xec02c843d11ae 0x1c036859d1196 0x20e07c88ba808f 0x1b402386f50ef9) (w 0x172c28d88d6808f 0x158c026409180da 0x18dc45c80d50c6e 0x40c04885cb0c0e)) (q (w 0x27840368007008e 0x1c02381030122 0x232c08188d700da 0x4ca026c06d0392) (w 0x3bc49287d50636 0x146c40b88e5136a 0x172c15e8f2d1e6a 0x1b2048c06d0026))))) (q (q (q (q (w 0xd5c1714097813e 0x39cc0af866b0416 0x181c03685cb12fa 0xd5a04fc1b301de) (w 0x4ac1458971086e 0x80a058c6070b96 0x2c417189750cce 0x92c02e81b3013e)) (q (w 0x1b42e588d901de 0x2be40e9808080bb 0x2c64777870f0e4a 0x16044328927122e) (w 0x1b42e5805d0a66 0x172c04b405d8c0e 0x1b40038047009a 0x270c02e80208103))) (q (q (w 0x4c0488081064e 0x1c0368047009a 0x36b4698800e800f 0x11e23388af1be6) (w 0x13646586f51191 0x21f202ec77d1195 0x3f4c3894007800e 0x2352040c61303a6)) (q (w 0x24dc04a4007800e 0xec38485630c6e 0x24619c806f00da 0x2444688c5d131d) (w 0x24fc0d38869053e 0x2a3411b83390076 0x1b3c03788b91282 0x1be46588cf00da)))) (q (q (q (w 0x745d5803d1491 0x2a3411b83a501ba 0x134c36e8a308123 0x2565ce89191382) (w 0x1a041c08311b1 0xce4185406f80de 0x1ae431b8757073a 0x1b438485630dce)) (q (w 0x7c62e808a813f 0xac40ae809f11a2 0xd8c5248869007a 0xe4020811f00c2) (w 0x232c467803b01ba 0x1b3c4a0831f01e6 0x3bc071800700da 0x22e200fc06f01d6))) (q (q (w 0x7c01ec8cb01f2 0x1be1d286e4803f 0x1cb44058d6d1f21 0x29c419681b90512) (w 0x246403780eb0d9e 0x2ab2045c9310a66 0x27e29985eb0556 0x27c42882a30191)) (q (w 0x2464538806f0116 0x27429989311c96 0x7e00386cf003e 0x1b4045c0a91195) (w 0x4ea054c01f013b 0xaf421f8f1b0246 0x1a1c3178b0e8163 0x1dd41fb84b904d2)))))) (q (q (q (q (q (w 0x2a0c45c81ed0d5a 0x233c26b88c911ae 0x19c0308b7c816b 0xc5c05880b480cf) (w 0x1b435c85630926 0x7e003801f0152 0x60a054c01311c9 0x27c2058c06d0b8e)) (q (w 0x2e7448c8bc7036e 0x2c4468822306c6 0x1f242398a8d0672 0xec191822b0f96) (w 0xaf45b586cf1196 0x22c036831f01e6 0x1c00f803d00da 0x8dc27b89dc8163))) (q (q (w 0x3ac5be876107aa 0x246453882a500de 0x3e4c49885330e1e 0x24b205ac6cf0b02) (w 0x14c42b384ff049e 0x1be423888070436 0x29240ee81df057a 0x19a062c0b50246)) (q (w 0x69c14788930232 0x1ac425c88690abe 0x22e40f6807b07ee 0x158c35c84d711ae) (w 0xc5c05a80a90926 0x7c05880c500da 0x13fc4a34067800e 0x1394387816e80f7)))) (q (q (q (w 0x31629684610da2 0x21c47688ef905c5 0x1b41d285c70ad6 0x19a45b340c78c16) (w 0x2df4803815d0776 0x1b42e388931f4a 0x127a064c0e501d6 0x346238856703fa)) (q (w 0x2b9c5be8fc913ed 0x39407585c70fa2 0x1b4064815108e2 0xad419c86be8193) (w 0x35646888d714d6 0xce407cc6bf11ad 0x13dc48780d48207 0xb8c545866d09fe))) (q (q (w 0x2d419280f90672 0x3e9403040d591a2 0x35fa030c0eb16fa 0x18621c806100f6) (w 0x19b46bc800d0369 0x1ecc8038fa51ab2 0x46e27f807b13ee 0x213437b82410059)) (q (w 0xce410f811b0aea 0x234405a806101f2 0xb606a80e501d6 0x199400681030301) (w 0x14c4487858f0cda 0x3646880b5005a 0xb746ac83bb0301 0x3e419c8d790de6))))) (q (q (q (q (w 0xb44bb8030805b 0x3ac006815101a2 0x19c46880b501aa 0x3600f80b1000e) (w 0xc9436789410121 0xf2016c03d003f 0x22c003802d159e 0x41c518402d80da)) (q (w 0xf4c26e8b2707de 0x6b44f8880d09c2 0x1e943dc81e30cde 0x5400c881d0f02) (w 0x1f1411580030002 0x250400f87cb0f92 0xc9436782bd12fe 0x11cc01e8031874a))) (q (q (w 0x34016806d0116 0x178c0074061800e 0x1ae446588cf0202 0x191c2958363050e) (w 0x11642048d1313e2 0x1ee40f181450dda 0x423f847d1e16 0xc419c87c50022)) (q (w 0x2a344a0801f12da 0xe9419286cf0dce 0xc631b806d0116 0x191c0598af312d5) (w 0x9ac693853b0812 0x183c29e81ad164e 0x1f0441c87a11822 0x1e2c3c9878d0f56)))) (q (q (q (w 0x4076815b025a 0xe9419286cf0006 0x974319835c80cf 0x2c9c2da806f0806) (w 0x13e40a28501173a 0x22c1d283250e12 0x24631b825900da 0x286c23f85e705b1)) (q (w 0x20c03380911462 0x1c19280610062 0xb4036800d0116 0x232c01388ce8063) (w 0x1863e188e6804f 0x2cc2098415164d 0xc3444d8f0b0812 0x1f3433781ad052e))) (q (q (w 0x6442d881d0f4a 0x1d941158003002a 0x7c3e587c90f8a 0xaf4546897f1282) (w 0x22c1d283250d9e 0xc4468802700da 0xe0068007005a 0x233446581ef1191)) (q (w 0xc077800d119e 0x16c42f583be8007 0x437c880305fe 0xaf45b589950e8a) (w 0x1e4c02b81b48003 0x1ff440282e50f56 0xfc7f183bf0cd6 0x413f806f0bd6)))))))) (q (q (q (q (q (q (w 0x171c3038dab064a 0x6036808b00da 0x233400ac69d1191 0xacc3aa839c8033) (w 0x14043c48363119a 0x249444d833909f2 0x446880610032 0x6036808b007a)) (q (w 0xf415e8eff1035 0x3ac3678607065a 0x1c006800101ca 0x64030401f8006) (w 0x3bc045801f11a2 0x1c03680030002 0x26445c4001801a 0xe3848637119e))) (q (q (w 0x1e8c45c4019887e 0x7e46688cf11ae 0x233200cc43f0032 0x10fc00c80278efe) (w 0x233c3a4814c8033 0x28c47bb84f30672 0x37429c80390d8e 0xd94464821d10de)) (q (w 0xcb478d81231282 0x3ac07780030d9e 0x1c00680010032 0x179c68f87b08007) (w 0x8b450586f1036a 0x389426e8665065a 0x29241328edf0436 0x7c15e8f1b0246)))) (q (q (q (w 0x39407580ef0006 0x1c00680010032 0x233402a88ce8007 0x23440138f1b06c6) (w 0xe000800d0006 0x3cc1b286f904a1 0x3c6c09185a71dfe 0x211a00cc6cf057a)) (q (w 0x3f8c24b866b0df2 0x1eb45be87cb04fe 0x1f4440583d50a86 0x181c5ac832d1f8e) (w 0x1b3c2e38dab1632 0x7e00c806d082e 0x6600f8019004d 0x7e192822d1519))) (q (q (w 0xdb428183cf0621 0x35845be87e3105e 0x86c439801f01de 0x1be452481df03ba) (w 0xaf478d81230b4e 0x235c12288b8803f 0x6400f8637119a 0xc00c801f004e)) (q (w 0x600680070002 0x1292001c0151195 0x4841e0400d96fa 0x14dc230886f0932) (w 0x2fc5ac401587a6 0x1db446783391b56 0xe46c284ed0d66 0xcb400780e3085e))))) (q (q (q (q (w 0x61c069848b0af2 0x23445d1869f034a 0x12f423380030a32 0x1b400084731196) (w 0x8da001c0070d9e 0x8143f94019937e 0x183429d401d803a 0x24645ce88351a4e)) (q (w 0x168200fc72d0f92 0x183c6ad8b271f8e 0x9c2e6801f0516 0x1b41d283250d9e) (w 0x267400e8a7e803f 0x7c077832520e6 0x158c00188c901de 0x1432001c0070002))) (q (q (w 0xefc16080cb04fe 0x15a43ff876102b2 0x2c9c7e3852f1906 0x183c276806900ca) (w 0xc9404a872d0112 0x1b3c0dc85cd074a 0x1cb404a401f80da 0x6bc2f28688805b)) (q (w 0x302c7c88fa909e6 0xd418f80188063 0x267400e897e8033 0x7615e881701e6) (w 0x26b404980e300dd 0x156c2aa89190102 0x233c5a881a10a56 0xde403688d1021e)))) (q (q (q (w 0xe40fb40359172 0x3ea427984f7104a 0xcb42e6802d1816 0xe603686cf0372) (w 0x2c3c58580b70739 0x39401c825d011e 0x18dc2e6801f0eae 0x52c1bc8a87006a)) (q (w 0x1c2437386b91172 0x1b446688cb0d9e 0x3cc00c801c803f 0x17340434019933a) (w 0x6400f80971192 0x1b400188cb119a 0x642001c001000e 0x2074623876700d2))) (q (q (w 0x1f243e587c51b56 0x3fc41d285cd00de 0x7603686cf065a 0x14e40358fc71839) (w 0x29b4047860f09da 0x17341d28227003a 0x76367806d065a 0x179c58c81e710e5)) (q (w 0xafc6058fa90622 0x1b410680050ac6 0xd63a688d0803f 0x762b180630039) (w 0x3ddc27782df0f1d 0x1f14363879d0ec2 0x1b3c19685cd0eca 0x394075806d041a)))))) (q (q (q (q (q (w 0x183c032800c8073 0x7c1138039011e 0x834367832d0b9a 0xcc2006c56300da) (w 0x3c6c55a81230fea 0x3ac072800d057a 0x40018035003a 0x1ffc00a400d800e)) (q (w 0x27c538830f10a2 0x24c47258533016a 0x2e4405040158d9e 0x36643ab831910d2) (w 0x17341968915005a 0x22e403780150c6e 0x2d400c8919119e 0x3446689310a66))) (q (q (w 0x1ae438486cf0006 0x400386e700da 0x268c333832c8007 0x56001809c801b) (w 0x6617386bb0569 0x112c3028b870c91 0xfdc16382a9085e 0x1405485510a32)) (q (w 0xd42e68637002a 0xc46b800100da 0x1b400980b8803b 0x234439f8de0803f) (w 0x24d2016c00311ae 0xb8442681510ace 0x18ec37b403585ce 0x8940a880c901a2)))) (q (q (q (w 0xd40d9800d0516 0x31c1124039922a 0xf648a800d1516 0x173401c8b470425) (w 0x245401a81b3001a 0x314363403980da 0x8ac03d87970dde 0x199c33585df0f96)) (q (w 0x1b42e68917001a 0x2d1c3d38212807f 0x17340ad811d0ec2 0x83a02ac06d1fe2) (w 0x1b42e68c131702 0x2a1c5cb800e80af 0x6445c82bb075e 0x662c3806305c6))) (q (q (w 0x1cbc36689db0499 0x12044a283dd0c52 0xfdc356801901c6 0x34460580388033) (w 0xf4072815102ae 0xd40d98019119e 0x3a00cc381122a 0x20fc397893700e2)) (q (w 0x161c0f886290abe 0xd654386b107ee 0x3c4578147081d 0x6bc4248471033a) (w 0xb9402f81550416 0x205c54383f700aa 0x2d1c6f380568073 0x205c01c80e505be))))) (q (w 0xd44678201007e 0x6419d822d1172 0x24540d388690702 0x3446b88cd09ae) (w 0x7c01686370b9a 0xc00a8493003a 0x1b435c80070002 0x19102))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(2,123703179010133),(5,2040039),(6,563012079385419817),(9,17114497145),(11,80274080735272),(16,12281913456),(17,66527433515093),(18,1139543211305844886),(19,7516979254),(20,123709353812121),(21,120958896783493),(23,1253428),(24,7859195762299483152437),(25,73753035240609066991657012),(27,623994323909180582197724250245),(29,7933054781343073214504),(32,34088551882759),(34,2039832),(35,609132998292234707023437136018),(36,544997683157966889),(38,14363033724),(39,8486430124842850615336),(40,990909028627521670),(44,17114521721),(45,140203907670230),(46,139102583201876),(54,983093),(58,118761551241256),(59,1148544910854660136),(60,972878135094837393),(61,1837537373954220110),(62,84121834528808),(63,84122371432488),(66,8486515702584237539391),(69,8456708182),(73,8117549295362765340820),(75,968390475097317429),(82,140750106263727),(83,544992185599828009),(84,116556689252436),(86,65591236260552650184065161),(87,16979255381),(93,16980295765),(94,132503769112729),(96,140754602303540),(97,30239120072723),(102,1153061707843379404),(103,9408695262136654413956),(107,100615582785669),(108,132506655056079),(109,9372026980363044053032),(111,132506654711860),(115,97868145918004),(116,1098981675722113076),(120,139102583955577),(121,572025875844210733),(122,48854727042712331440346837525182193668),(123,3099287203109908037636),(125,138001326964788),(126,959350843269783592),(127,120958896726068),(128,1040453574143393927),(133,118757524684840),(134,972895731307454597),(136,10000310324),(137,118761685950597),(138,14295408692),(139,1548340),(148,314474553374970580061811040311),(151,118757524668456),(152,9408924972107942797352),(154,134155519828121),(161,98530627489892763070308375),(169,562980193548214313),(178,12282282119),(181,9445881522197164441724),(182,309519165370229344977742381060),(185,1153060609002889428),(188,1121530462735106261),(189,927853686176268383),(190,132505916547220),(191,16712015912),(198,9003002016996204372112),(207,136905708281896),(212,68727664771117),(213,9445881510652964102334),(221,9408879909722786045992),(223,118761685458984),(224,11073388584),(225,127007888285736),(226,1139507474359001140),(227,11611185204),(228,139102516093015),(229,11074052148),(230,73753035303663857673084969),(236,1097780),(242,1121531563320606772),(244,96218475716648),(245,127005338427432),(253,819750800901324841),(255,9372081013107238641757),(256,1117024664621465641),(260,72543482231654146223382581),(262,572025879736803407),(264,132506252402841),(266,4464620995138008784904),(267,1085494515534463016),(268,792724804889280552),(272,1044931881714384936),(279,16778747956),(283,1783494176009527342),(284,127008694264021),(285,38388006927186405009727526),(287,118209379442823),(289,4686035995257410584622),(291,972895730904744068),(292,609138438975003871652071530521),(297,2097192),(299,9372081032906099392552),(301,77380661420849018443350188),(303,132503903371409),(304,9371954913422083604630),(305,1148530067917381655),(307,9408879931165947322511),(310,36574175367821401210085417),(311,689133216293077032),(312,1080990918389432360),(314,9372081032906098352168),(315,315820422423669199062924141925476197638185),(316,122057334636676),(317,1148550410426351764),(318,117110270533672),(320,1843324),(321,20771641885506934663654495469762322457),(326,1148544910317723688),(329,1139547611298758844),(333,11879702568),(334,1148539963052310673),(336,104466222538897),(339,11879686184),(343,9076838533990616522902),(345,16174686248),(347,8523395679382683140228),(348,8855234388183684874281),(353,4648827229846032924694),(356,12282388532),(357,12550823988),(358,12013690932),(362,8265096177419094245429),(365,3837170492802037260324),(372,563003285439995957),(373,103365100077108),(374,1098981675118133300),(375,819724409534857270),(376,1112516665537757236),(377,69521167682613175105888309),(378,7969849224387309518994),(381,257508152820024850473084444693),(382,18740600954530314533937159),(385,314474552009668293987433381909),(388,76170259690504630817267765),(393,20937409890438213715186062860912754694),(394,8892371075655696826408),(398,1139543211104305204),(400,3099219650765100589062),(404,1062973770631782452),(405,1139534963693428788),(409,8275537592842924453146164743209004),(411,382828509992763397),(417,1085494516407263385),(418,12685107252),(420,76473782561672966144917711),(421,139100906020916),(423,140200350507184),(424,1148544363044741160),(425,16980090932),(429,131234037019068516830590083078),(431,16980287540),(437,136904298405940),(439,116553870114840),(441,97316846575758),(449,31435281291173554540453893),(455,572010484829167648),(458,120960709206149),(466,68723436593172),(470,959382182504931380),(475,37782732261570551944241191),(492,986405426315788420),(496,5152341178370925285346085134778534),(505,972895730905170073),(512,139103322169497),(518,314474553042879639991171342361),(523,572025879065714767),(527,17181368465),(531,53332153114644),(537,436900846203306001),(551,16980517084),(554,1071984270166769830),(555,1144031413340717080),(568,53332421566486),(576,118761551667348),(577,12819292212),(578,1121500773102043188),(582,38387859348748908074704921),(603,77682560721752317327098006),(611,990910679573217332),(615,11946795060),(627,8523382169133892935827),(632,14295531572),(644,9445818456959444754585),(646,36876001039406278252265522),(651,1130522268155822230),(674,9445746398265492545740),(703,1085494518084902952),(708,131956831232041),(719,38388006931717495716503634),(720,29017724939481407440912404),(729,8707908162163903733966),(730,3542202753600629358668),(735,17114734632),(744,2007092),(745,15638257704),(747,132506789404712),(748,124807187562548),(750,14429610036),(757,69827377619015),(758,990910129817288756),(762,84122438541352),(763,17181057076),(768,17180295184),(769,309510701745762383706624155669),(772,104466222293032),(778,61578758774869),(781,103366374359080),(798,1121499673254854708),(806,120956615032884),(807,309511305987302251089151295506),(808,1139548161390116916),(809,11946467380),(813,1153058410315186228),(814,8855504629448483774586),(816,135802303840308),(817,123709420413013),(827,34088551882774),(830,14429904948),(846,132506252402901),(849,134153036259380),(851,1062973771169169572),(862,1062973771168653364),(879,9445872510601608790204),(890,8322211925),(897,1153060608667254972),(903,51682885181459),(907,27808430148951558582378502),(909,215426956565512051909910904836),(912,10000318516),(921,418881500093194260),(922,7859159749997756579892),(929,837764098489966724),(934,1974497),(935,70124560519167615516966952),(942,216055242866692),(944,218254266122244),(961,232759024621528839717696741380),(962,3252501),(972,15503646772),(975,508963937866588197),(988,3252519),(992,216057927548972),(994,217707194990636),(997,224854020571180),(1003,1787976884513071108),(1023,3252551),(1029,217709342736460),(1031,38387195238940656766623769),(1043,4686036006805437251688),(1044,14294614056),(1049,132506654793881),(1051,1040435979809554582),(1054,100615582834820),(1056,1013427024415465512),(1061,38387564205356124442271766),(1068,508960090381033489),(1072,3136266277794537988117),(1079,69825095983126),(1085,15101305038),(1100,25389656068923175989297158),(1101,37783064348007571302817812),(1102,51682885427219),(1106,12282282137),(1107,17593863946245),(1108,968387732090044561),(1111,119861063303365),(1115,210474894029341685010047090692),(1153,8486502191785355755670),(1156,4132561606655657492524),(1157,7895855035226115022873),(1164,69827377741886),(1165,51682885672982),(1166,572017632325853206),(1174,391843406298685460),(1175,1153060609002791125),(1176,572025878663061551),(1181,972894631594926228),(1184,572024226576769071),(1185,10268893316),(1186,17114587340),(1188,959379433189441681),(1190,1564844),(1192,127005875183656),(1194,990895281846394932),(1196,141303955308668),(1197,121504558719084),(1198,51682885673030),(1202,119307280056406),(1204,140200014921878),(1207,1108009217821393049),(1209,69821627984390967299317800),(1216,136905774579798),(1219,16711950551),(1221,9076843046387410673871),(1224,47834259382294),(1230,571987392802971689),(1234,116004785676310),(1238,14832804046),(1241,4949457653958377543242946385707060),(1243,14429905074),(1248,69825498669118),(1254,17114800353),(1262,69827377725500),(1266,1139548159443697837),(1272,34088551882790),(1279,314474552489441285133971152949),(1280,98530332310453589293457414),(1285,32989040255012),(1287,572010484829167686),(1290,16980336855),(1296,631423173033954123608812273836),(1304,69827377856604),(1310,17181843639),(1315,4685909891719534927897),(1316,30240126844950),(1324,77380439978843247753199768),(1328,436871705521209361),(1330,8892402627796626964589),(1333,4132561614353581309996),(1336,563017030140936269),(1337,9076838540038198648975),(1339,122057670140046),(1340,9002984003701568995476),(1341,117108257235078),(1370,391843407506776071),(1374,33854018585804027250196524),(1379,247720521641435143),(1393,120410818969748),(1413,79167588868105),(1415,1548462),(1423,4058752127206894788649),(1426,17181368496),(1427,69827377872990),(1432,73753072152125359902728340),(1438,3579060193706555678737),(1448,126451958226985),(1451,4685981958111276490793),(1466,127008694263961),(1475,131951059410985),(1477,9003002018649968648388),(1479,436871705521192977),(1486,69827377872958),(1489,131949516365865),(1493,1787959290313760772),(1498,4464607518426269147177),(1503,2287643990609495269397),(1507,34088551653395),(1515,12818825270),(1517,999917327528108167),(1524,14967038156),(1529,4648854256392002174998),(1536,567488191557648428),(1538,314474552673922236670552981580),(1541,68725651234869),(1548,4685972942113311342617),(1551,4685981958108659130390),(1553,3837386676580274069545),(1557,382828510462550021),(1564,2515249074903823188992562502352900),(1567,8523251549349388402833),(1570,572024229395554336),(1572,468396903785209861),(1576,468400752277233669),(1577,972895723387936791),(1579,572024229395554366),(1585,117106310848599),(1586,257516917532217056534332588038),(1589,131956831363177),(1590,14295687220),(1594,16980353230),(1598,936845489248256133),(1599,1153060609002537147),(1601,1783495277937418316),(1606,1040453574210543748),(1607,8523368657784918974599),(1627,37783064370525569775231029),(1636,74357424381469331744276617),(1638,252566971723193293342576549927),(1639,2576175538527602074710204653879340),(1641,16980517041),(1663,84122707042437),(1677,104466222629009),(1680,999903582089298055),(1681,1153061699789250623),(1683,52232909922324),(1688,9076798001593970188423),(1696,990910679573217428),(1698,139103053717710),(1705,8523368657784918950023),(1713,119860794851527),(1720,9335178535359059959996),(1722,9076770979996205965462),(1723,1085491219751674061),(1742,139102651064473),(1746,999912929481638023),(1749,572025879736934462),(1750,122609976647877),(1755,138554573168781),(1764,103913848496181),(1766,1837535725022232626),(1768,1108005919353659542),(1769,4169432557562143907857),(1771,4685756755037546512428),(1774,752176461297090601),(1807,563000534513369133),(1822,468412297619251205),(1829,572025879535558743),(1870,47833453633555),(1873,391843405828882440),(1881,47832447107091),(1882,563017029335531597),(1898,307043285955930541509908742220),(1918,4058752127205888040982),(1922,968389931113570457),(1929,1783478785128718412),(1935,572025878663061566),(1936,117661570228361),(1942,463904850171043881),(1946,463901001746030614),(1953,423386197419933721),(1971,13826097307),(1975,463904850170945558),(1979,69827377856572),(1993,572024229798355023),(2009,55313042229327946379411543),(2032,468430991934283783),(2035,563017030140862524),(2093,17282053177007426723718187985863229444),(2100,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613087 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2d5c79a8c53163d 0x1a7c09a80008007 0x560df8000800f 0x446584c5037d) (w 0x15142844019919a 0x235a00ec7551aee 0x5a200fc0010262 0xb6000816701fa)) (q (w 0xb2003c0071199 0x1c46440359286 0x1b400c88cd000a 0x132c42080348033) (w 0xe613e8000806b 0x53c170832105c5 0x130400a403d8002 0xfe00088cb002b))) (q (q (w 0x3d202ac06d18c6 0xf202bc7850f72 0x1e0a030c2bd024e 0xb8400d8001029e) (w 0x302a031c2bd05c6 0x18c789836d09fe 0x18433b8a4904ca 0xb8c00d80570fca)) (q (w 0xaf4000814f05c2 0x5d4056401b8032 0xe040b186090bea 0xc4c12e88d70212) (w 0x2fcc08c8127005a 0xcec19e8339057a 0x1674239803f0036 0x231a00dc00100aa)))) (q (q (q (w 0x22e200fc01f0b7e 0xe6c14d87570376 0x1b435c8bd7072e 0x7c00080190ac6) (w 0xb603681c90036 0x26b40cc818d04dd 0xa3405582670cea 0x1ab4000810914e6)) (q (w 0xa6c0f5837f050a 0x2c9201fc4930c56 0xa6c01f88c70eae 0x1ae400f802d161e) (w 0x72400d80190ac6 0x36c478401f80da 0x7c1778077062a 0x6e000806d0036))) (q (q (w 0xe5c1cd82b30ead 0x246403183630672 0x14cc38485630d72 0x15fc4a6401f80da) (w 0x197a016c2b3072e 0x109420c82850722 0x18840f584551e42 0x124c0168b0f042e)) (q (w 0x1ae412b82b30bae 0x1b40e487090ac6 0x2992016c0190036 0x26b4518861f1316) (w 0x19e4345818d09e6 0x11ac0ba80e10d02 0x1f42fa807f1286 0x42415985d70036))))) (q (q (q (q (w 0x25cc110403f8002 0xacc2eb8001007e 0x158c03686b904ae 0x1b9c00d87090032) (w 0x250c0ba826e8037 0xd640e1818f0002 0x6c01688ef0a4a 0x400a80010212)) (q (w 0x6c4a888bc8037 0x400a8001005a 0x41a4667895c8037 0x642998e4b003e) (w 0x1b3c4a080f30dce 0x4bc0828942805b 0x1ae426880010216 0x6c00c856300da))) (q (q (w 0x1b400d80190076 0x109c430891a8037 0x233a01fca0f0a66 0x5dc05640558036) (w 0xa6c15381630466 0x2fcc1cb86090232 0xedc60040578672 0x29242318265093a)) (q (w 0x15c03088990cee 0x11cc0a7838100ea 0x31ac7f08109057a 0x6c00088d70b7e) (w 0x1e7a02ac05500da 0xcf40318a0b0aca 0x31ac46880551c3e 0x11cc00d88d70b7e)))) (q (q (q (w 0x72446a806d057a 0xd4466405580da 0x232c0008055006b 0x22e202ac0391172) (w 0x11cc01a801f803e 0x403681c900aa 0xe403681c911aa 0x167c01640359196)) (q (w 0x8c63588b90c6e 0x1b4299801f08b6 0x13400c86e70036 0x6c01a835111ae) (w 0xd4446b401f80da 0x6e036801b006a 0xbdc01a803f1191 0x232200dc01b003e))) (q (q (w 0x6c4668005006a 0xea00dc8cb00da 0x1b4000801b002a 0x354c5a840158032) (w 0x4f400a806d08ce 0xc00a40198002 0x372436f40038c0e 0x6e34d874b0916)) (q (w 0x19ec4a685f90691 0x156c6ba8d631206 0x6c2908d4507e6 0x23543a5869b125e) (w 0x6e000813908ce 0x23fc47c80851e59 0x409c80150612 0x3cb41b18024803f)))))) (q (q (q (q (q (w 0x7c0008139004b 0x23ca016c0150036 0x7c200802d05e6 0x23e200dc0010036) (w 0x426084c50612 0x5401282f2803f 0x23ca016c0010272 0x130400f802d004a)) (q (w 0x409c801b098a 0xf7c484401b802a 0x155403d83dd1462 0xd9448187cb0ab6) (w 0x54c7968f9306c6 0x4e43678015133a 0x96467801f8002 0x1a7c243890912b5))) (q (q (w 0x15545f488af07be 0xd8c1b289030ab6 0x544ce81531e5a 0xb623380010272) (w 0x94016869d11e5 0x7c17940258c6e 0x236c1ef8332806b 0x14ac2a58be9164e)) (q (w 0xd8c1b289030f96 0x544ce81531e5a 0x23ca01cc0010272 0x9401a80390422) (w 0x2592012c6370002 0x942608035812e 0x6e00d84930002 0x22bc34f845714f1)))) (q (q (q (w 0x152c2ad855505aa 0x164249814f1206 0xb52012c00100da 0xd8c01284c50982) (w 0x240479a8f2d0232 0x124c000801b004b 0x6e036801500b2 0x82429083a91715)) (q (w 0x156c2aa88f507ba 0x241448186990802 0x54796800306c6 0xbca01dc0010272) (w 0x23fc20088f31b3a 0x6e00d80010076 0xc00f802d0071 0xd2001c01b119e))) (q (q (w 0xc00084c10926 0x1642498001004a 0xe45c806d002a 0x37446ba893b07b9) (w 0x119c6478a7b0272 0xc35980010982 0xc5ba88cd012e 0x130404b40038002)) (q (w 0x4fc4db82d105ea 0x233400183790002 0x1adc1bc8f0512de 0x16ca001c0010006) (w 0x1d2c2f88173125e 0x22ba00dc0d90b0e 0x1a7c00781cd09ce 0x42608019021a))))) (q (q (q (q (w 0x2e8c06c85870b8a 0x54036800316a2 0xf7c0bd8a708033 0x25044f8890906c6) (w 0x28c444d81390c06 0x32dc27e82e901e6 0x3642e68211119a 0x2d4400d88d50d9e)) (q (w 0x22c00085c51746 0xc00c88c90926 0xd0a00fc06d002a 0x22e40138fe70672) (w 0x1b3c00c88c9003e 0x2d44045801b11aa 0xc2e285cd1746 0x1b400a80010926))) (q (q (w 0xc07888d48007 0x132c00e401980da 0x53c18183a48037 0xc465401d8002) (w 0x2fcc4a48262803f 0xf2012c2bd0672 0x9e15e86770082 0x11c424f85eb13fd)) (q (w 0x193c3b08c4905fe 0x14cc00e889d0f8a 0x2ad40a9899d1e3e 0x182016c015057a) (w 0x42413d8f350672 0xc00a805b119e 0xb446b800108e6 0xd64688473003e)))) (q (q (q (w 0x235c5c383810049 0x49432780e318a2 0xaf411b8bf30fae 0x5401a863702a6) (w 0x96239801f005a 0x1b4c60584ff0a19 0x11c460084630a62 0x9c44c80631e6a)) (q (w 0x40a7802500c2 0x5415e8ab502a6 0x96239801f005a 0x84c21d8eb306b5) (w 0xa2c13681d105b6 0xaf455a8001029e 0xd4012806d002a 0x22e400c8007003e))) (q (q (w 0x7c01188c8800f 0x1e03680070047 0x96571894907b9 0x105c11d84f714d5) (w 0x233c0e78f7713ba 0x2f441988a50672 0x235c367853314e2 0x1c4688a3d0e7e)) (q (w 0x64000801f002a 0x26945104019919a 0x30fc15082ad0232 0x1c1bd801f069e) (w 0xb609b829c804f 0x4dc4528ddd02c5 0x42400a8007170e 0x33a01ac6370002))))))) (q (q (q (q (q (q (w 0x40b18cff00e6 0xc40d7905a8073 0xebc01b83bb08c6 0x58424f849b0022) (w 0x80401c8119107a 0x1c0a786b90b3a 0x446a80150212 0x46036801f0392)) (q (w 0xd5441b80d71079 0x444678587004e 0x107c3ab837b0d3e 0x7c0e486b90002) (w 0xb2008c00700da 0x343ab80110a56 0x1ae446a841f00f2 0x7c0e48015000e))) (q (q (w 0x18dc000810900da 0x1a006c019006a 0x1e000800d0052 0x1b2006c00300b9) (w 0x1b2003c0070046 0x9da006c473001a 0x28c420184f3004a 0x18c4848abd0672)) (q (w 0xc45c8153003a 0x11cc2e585cd0b8a 0x29c44988e4b16a2 0x7c08486cf0a66) (w 0x54003800d11aa 0x16e2008c00100da 0x4435a813704c2 0x392c48c860506c6)))) (q (q (q (w 0x171400187090a66 0x3446a801f0ac6 0x1b40008b510b0e 0x235a006c007002a) (w 0x2e8c5a8800d00b6 0x5403680070006 0x1c00d8ba2801b 0x34466801500da)) (q (w 0x301446640018002 0x1430a86cf1d6a 0x232c46488d708b6 0x1c2e585cd009a) (w 0x1b40008013002a 0xe01780018006 0xf82003c0011051 0x3c0528c7d03f6))) (q (q (w 0x28c2ee810114ee 0xe72006c1170ab6 0x428c811702fa 0x564a480cc8023) (w 0x66000835f11a9 0xada00dc0031101 0x7623383af1b5a 0x1acc157401f8bba)) (q (w 0x41a58c7e8047 0x8bc3a181a2804f 0x1cd433d894d0396 0x46415d84bb01ce) (w 0xc1c180852b0766 0x6423389191846 0x75c2ee8117022a 0x12b46d240298002))))) (q (q (q (q (w 0x35040498dad001e 0x13cc2f68395008e 0x641b183670486 0x45457185dd08ce) (w 0x454008402d8002 0x92008c0010eaa 0x52012c001022e 0x43a08115022e)) (q (w 0x3a744c88a00802b 0x1ffc3b084631d66 0xb4014402f8246 0x29aa014c001022e) (w 0xa4467403187ca 0x17b201acb510053 0x446589ad003e 0x22c01a80d9003f))) (q (q (w 0x4201ac8d11196 0x17340144011929a 0x1ff40a14029806a 0x17ac33587c1060a) (w 0x209c2d885ad0bd2 0x36ac303836506ce 0xa42e688e903ae 0xa60458019006a)) (q (w 0x4641d688a702d9 0x7c016801d0046 0xd423381170bba 0x7600080190052) (w 0x1d5c434800d003d 0x6c17b8563034e 0x1b9c38484670b0e 0x3600086b30032)))) (q (q (q (w 0x7400682391199 0xa401a86371196 0x36045801b000e 0x234216862d0465) (w 0x11140518177078e 0x193402881930a9e 0x45408b8519004a 0x44466401d8002)) (q (w 0x2344467840d01be 0x46000848d0032 0x14cc60c8a711999 0x1b3c091891d148e) (w 0x1c6c388870e803f 0x7541c18ea301ee 0x7460c8b871616 0x11cc46788cd0252))) (q (q (w 0x83400f85cd0c6e 0x1234091886f0022 0x3400380010032 0x348c7a140118036) (w 0x233c0eb8f6f1dfa 0x235c02d873f16a2 0x76091849311a2 0x1a143438b310e69)) (q (w 0x7200fc2490e5e 0x6c00680070022 0xa0c14882c2803b 0x48c0eb8efd0c16) (w 0x18a400f40238b9a 0x12040128381128a 0x235c26b88690d5a 0x53c2e88115022e)))))) (q (q (q (q (q (w 0x8c46785870926 0x6c0068007167a 0x4400e85630032 0x4632401f8002) (w 0x6b401787a08047 0x8c496815b00d2 0x75c7f08eb31ba6 0x22ba011c5cd0246)) (q (w 0xf641c086a70356 0x36dc10a86bd035e 0x45c0c988691616 0x1d0408a8519002a) (w 0x233c2c388cd11ae 0x6437384730046 0x3400f80010c6e 0x1c00e80110036))) (q (q (w 0x463688b911a6 0x177412389ac801b 0x44c0008467098e 0x96a008c00d097e) (w 0x71c31e80fb0596 0x1cec08a84f1022e 0x232a00ac001001a 0x11400640118022)) (q (w 0x235c35280148033 0x4400c800d101e 0x3400588cf000e 0x23342648178800f) (w 0x4003800d0ba2 0x1e0008c6d1172 0x2d5c29a85651da9 0x30c3ae400d8c0e)))) (q (q (q (w 0xefc23d87fd1892 0x16b429a80430cd2 0x75c5ab8c1f163e 0x2322008c5cd0c0e) (w 0x14bc0184015800e 0x6662285710aea 0x9c0e380a50465 0xd4c18e8cd30e96)) (q (w 0x30e46418432803b 0x2b1c5308b8f1756 0x8e27e88d4803f 0x9600a84f3089e) (w 0x3ad423f866d177d 0x270462b8a6b07d2 0x6a45188dd70032 0x18dc46a86cf1fce))) (q (q (w 0x4012801b002a 0x660008007003a 0x64003801311ad 0x35c41ee40199172) (w 0x253426c88a90a2e 0x5241e48373038a 0x26c00385d1142a 0xd4c07f8955001e)) (q (w 0x6413a401d8002 0x7a012c0070026 0x38f43b0401f9856 0x179c31d880b0e2e) (w 0x315c17e88d10b9a 0x375c5e389c1173a 0x1b3c4ee8a310352 0x6400a802311aa))))) (q (q (q (q (w 0x8e00080250036 0x7fc42c85f710f1 0x158c3ab8023120e 0x1c00d80130032) (w 0x242c0af40238002 0x17c00b804b1992 0x7a42e9821909b2 0x1c0a785630e9e)) (q (w 0xa6c39080010382 0xb2c4f280178466 0x38c343868d059a 0xd6417582ed0cc2) (w 0x70405785d109e6 0xcac00b40258002 0xb34165847f0746 0x19842ec80e30d1a))) (q (q (w 0x941a982eb05da 0x40e080af0ba2 0x13d40d3801e802f 0x74434401f89f6) (w 0x7c465801d919e 0x34057814f0ac6 0x13d437384fb0b9a 0x26ca006c8d109e6)) (q (w 0x32341e181cb0222 0x31d42ad84d9119e 0x158c2e88011003a 0x21641a980af029e) (w 0x6400b800d11a2 0x8c00d8007002a 0x5401180bb0002 0x5401180af0116)))) (q (q (q (w 0x114006c8d31172 0x41a280e88023 0x6601982ea802f 0x7943a886a914b1) (w 0x158c00385db0002 0x6e008814f001a 0x2534007823f072d 0x174435181c70396)) (q (w 0x234200ec001022e 0x174400c401b8036 0x7040bf8001000e 0x406040198002) (w 0x8e37a88ca803f 0x6600081170031 0x32012c001022d 0x42ee40198032))) (q (q (w 0x13cc08b8292804f 0x42e888d50002 0x23543a386008053 0xa601488590002) (w 0x45c00e80171a35 0x1c541b188cb10d2 0xa427e86cf10b2 0x542e8880f0c0e)) (q (w 0x5e00588cf0002 0xbb200ec16b1219 0x194438186870b16 0x25644c0865b003a) (w 0x13cc27e86f50046 0x7600081170ba2 0x1cec00f885910d1 0x5c00a801d11ae)))))))) (q (q (q (q (q (w 0x4400d800d0032 0x1c1b7400d9172 0x417640118002 0x6600085d0802f) (w 0x121200dc0010591 0x4329401d8002 0x8e0008660803f 0x120a014c00105e1)) (q (w 0x4194402d8002 0xc60008798805f 0x90a019c00106d5 0x426740358002) (w 0xe6000867c806f 0x255201dc0010e41 0x40e0403d8002 0x106000861a807f))) (q (q (w 0x13a021c00104e1 0x40ec40458002 0x600082fa808f 0x2332025c73308f5) (w 0x23443a6804d801a 0x19a402585b4809f 0x2ed42d68d270816 0x42e6860716ae)) (q (w 0x132025c1d7183e 0xa9c13c40518502 0x11c1cb80090292 0xe4c0224009804a) (w 0x5240048d31096e 0x8c023854b04a6 0x6401280170d1a 0x1c021804d007e)))) (q (q (q (w 0x234a004c04f0c6e 0x12a00bc8810066 0x18342d040198b9a 0x233a011cb9d1232) (w 0x1c46488810032 0x240018493001a 0xbc7b34019809e 0xec007802b0cba)) (q (w 0x161c1e483c310f6 0x3ad4011402b804e 0xc04183866d0002 0xaa000c5cd0d9e) (w 0x73c2e18023804a 0x345ce86050002 0x1acc2c386cf0926 0x1c46480031102))) (q (q (w 0x13400c800900a2 0x3732000c04f0c6e 0x209c2f487cb116e 0xbe42e183370c0a) (w 0x173436781cf05fe 0xae1b383650b3a 0x21a401e8bdb001d 0x9c011802b1ba6)) (q (w 0x1b3c01a84f3004a 0x22042a586b30b0e 0x173400388c90006 0x13400c800900a2) (w 0xd9c1b1804f0c6e 0x1344c388d30002 0x13433180148003 0x5646980098002))))) (q (q (q (q (w 0x540bf8029033d 0x560268007007e 0x48c46785891095 0x232c46980170016) (w 0x13c31b80150012 0x2382000c001009a 0x404540098152 0x1447d400b91a6)) (q (w 0x3400588d30026 0x1600380010012 0x1344e6800111ad 0x102000c8b9000a) (w 0x2002c001004a 0x26000801d005a 0xc444480a71119 0x3a005c0050002))) (q (q (w 0x360a38141003e 0x2a004c01b0012 0x232a001c0110006 0x4001800b8072) (w 0x2e00580008007 0x3482007c0210001 0xb40238165028e 0x3c7d9852b0002)) (q (w 0x401888dd0b96 0x1c00988d7000a 0x124010400f8016 0x2c0028001001e) (w 0x21d4012825e801f 0x1d3447b838f034e 0x4016800b0006 0xe003800f11c2)))) (q (w 0x7cc02983730571 0x11c1cb8165028e 0xdc0168005004a 0xe00080030036) (w 0xc46b800d12d1 0x400480010036 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h96 h100 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,(R u101 Z1941 101),(R u114 Z2798 114)⟩,⟨⟨(R Z191 u100 100),(R (R Z3928 u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1170 85),Z2145,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z492 78),Z4153,(R u78 Z492 78),(R u78 Z492 78)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2346,Z3207⟩,⟨(R u78 Z702 78),(R u96 (R u79 Z1589 79) 96),(R Z2487 u80 80),Z3388⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3704,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z1040 u92 92),(R u101 Z1995 101),Z2839⟩,⟨⟨(R u79 Z334 79),Z4030,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u96 Z1216 96),Z2198,(R u121 (R u114 Z2981 114) 121)⟩,⟨Z521,(R u21 Z1458 21),Z2372,Z3246⟩,⟨(R (R u79 Z774 79) u80 80),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2604,Z3471⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),(R Z2034 u36 36),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z406,Z4058,Z406,Z406⟩,(R u57 Z1245 57),Z2253,Z3099⟩,⟨(R u79 Z550 79),(R (R Z1524 u14 14) u32 32),Z2409,(R u96 Z3300 96)⟩,⟨(R u114 Z924 114),(R (R Z1788 u33 33) u36 36),Z2645,Z3517⟩⟩,⟨⟨⟨Z146,Z3868,Z146,Z146⟩,(R u21 Z1131 21),(R u57 Z2076 57),Z2911⟩,⟨⟨Z455,Z4121,Z455,Z455⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨Z600,(R u78 Z1546 78),Z2429,Z3321⟩,⟨(R Z958 u17 17),(R u37 Z1906 37),Z2691,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,Z996,(R u37 Z1961 37),Z2812⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3933,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1188,Z2165,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z498 78),Z4165,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1378,Z2356,Z3211⟩,⟨(R u78 Z706 78),Z1597,(R u114 Z2579 114),Z3420⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R u101 Z1999 101),Z2849⟩,⟨⟨(R u79 Z344 79),(R (R Z4038 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1220,Z2204,(R u121 Z3028 121)⟩,⟨(R Z533 u15 15),(R u85 Z1475 85),Z2376,Z3260⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u114 Z1755 114),Z2613,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),Z2051,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),(R (R Z4103 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1265 121),Z2261,(R Z3103 u92 92)⟩,⟨(R u79 Z556 79),(R u96 Z1530 96),Z2414,Z3304⟩,⟨(R u114 Z928 114),Z1811,Z2654,Z3524⟩⟩,⟨⟨⟨Z155,(R (R Z3906 u36 36) u100 100),Z155,Z155⟩,(R u21 Z1142 21),(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨Z469,Z4126,Z469,Z469⟩,Z1319,(R u101 Z2310 101),Z3166⟩,⟨(R (R Z616 u80 80) u92 92),(R (R Z1574 u15 15) u32 32),Z2444,Z3326⟩,⟨Z968,(R u37 Z1911 37),Z2768,Z3611⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1972 37),Z2823⟩,⟨⟨(R u78 Z290 78),Z3939,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1195,Z2169,(R u121 Z2973 121)⟩,⟨(R u78 Z502 78),(R Z1390 u92 92),(R u78 Z2362 78),Z3231⟩,⟨(R (R u78 Z721 78) u80 80),(R u96 Z1636 96),(R u114 Z2588 114),Z3428⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),Z2019,(R Z2855 u117 117)⟩,⟨⟨(R Z375 u136 136),Z4043,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u96 Z1225 96),Z2217,(R u121 Z3038 121)⟩,⟨Z541,(R u85 Z1488 85),Z2387,Z3291⟩,⟨Z894,(R (R Z1760 u97 97) u100 100),(R (R Z2619 u59 59) u179 179),Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),(R Z2058 u100 100),Z2892⟩,⟨⟨(R u65 Z437 65),(R (R Z4110 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1277 121),(R Z2270 u100 100),(R u57 Z3111 57)⟩,⟨Z566,(R u96 (R u78 Z1538 78) 96),(R u79 Z2418 79),(R u96 Z3308 96)⟩,⟨Z941,(R u37 Z1875 37),(R u114 Z2675 114),Z3547⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3911,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1156 85),(R Z2112 u97 97),(R u121 Z2930 121)⟩,⟨⟨Z479,Z4132,Z479,Z479⟩,(R Z1338 u92 92),Z2325,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 Z1580 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3352⟩,⟨Z972,(R u101 Z1932 101),(R u114 Z2790 114),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1036 u92 92),(R u101 Z1985 101),(R Z2830 u53 53)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4023,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1206 u32 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 (R u114 Z2977 114) 121)⟩,⟨Z512,Z1447,(R u78 Z2368 78),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z768 79),(R u96 (R Z1654 u92 92) 96),(R u114 Z2592 114),Z3447⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,(R u21 Z1078 21),Z2026,Z2862⟩,⟨⟨(R Z400 u80 80),(R (R Z4053 u36 36) u100 100),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1231,Z2221,Z3052⟩,⟨(R u79 Z545 79),Z1500,Z2399,Z3296⟩,⟨Z920,Z1784,Z2641,Z3501⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3824,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),Z2064,Z2907⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1293,(R Z2275 u100 100),(R Z3129 u53 53)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u96 (R u78 Z1542 78) 96),Z2425,Z3317⟩,⟨Z946,(R u101 Z1891 101),Z2682,Z3601⟩⟩,⟨⟨⟨Z178,Z3917,Z178,Z178⟩,(R u85 Z1166 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨⟨(R u78 Z486 78),Z4139,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1352,Z2335,Z3188⟩,⟨(R u79 (R u78 Z648 78) 79),(R u96 (R u79 Z1585 79) 96),(R Z2483 u80 80),Z3380⟩,⟨Z982,(R u101 Z1936 101),Z2794,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,Z990,Z1958,(R Z2803 u117 117)⟩,⟨⟨(R Z192 u100 100),Z3929,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1171 85),Z2152,(R u121 Z2939 121)⟩,⟨⟨Z495,Z4162,Z495,Z495⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2351 u14 14),Z3208⟩,⟨(R u78 Z703 78),Z1592,Z2488,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3706,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1041 u92 92),(R u101 Z1996 101),Z2840⟩,⟨⟨(R u79 Z335 79),Z4032,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u96 Z1217 96),Z2200,(R u121 Z2982 121)⟩,⟨Z522,(R u21 Z1461 21),(R u78 Z2373 78),Z3252⟩,⟨(R (R u79 Z775 79) u80 80),Z1712,Z2606,Z3472⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1084 21),Z2045,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4061,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1248 57),Z2255,(R Z3100 u92 92)⟩,⟨(R u79 Z551 79),(R (R Z1526 u14 14) u32 32),Z2411,Z3301⟩,⟨(R u114 Z925 114),Z1808,Z2646,Z3519⟩⟩,⟨⟨⟨Z147,Z3872,Z147,Z147⟩,(R u21 Z1133 21),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨(R (R Z612 u80 80) u92 92),Z1553,Z2435,Z3322⟩,⟨(R Z959 u17 17),(R u37 Z1907 37),(R Z2698 u100 100),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,(R u37 Z1969 37),Z2813⟩,⟨⟨(R u78 Z284 78),Z3936,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1189,Z2166,(R u121 Z2943 121)⟩,⟨⟨Z499,Z4166,Z499,Z499⟩,Z1381,Z2358,Z3225⟩,⟨(R (R u78 Z718 78) u80 80),(R u79 Z1598 79),(R u114 Z2580 114),Z3424⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2000 101),Z2850⟩,⟨⟨(R u79 Z346 79),Z4039,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1221,Z2205,(R u121 Z3029 121)⟩,⟨(R Z534 u15 15),(R u85 Z1482 85),Z2382,Z3261⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z1756,(R (R Z2615 u59 59) u179 179),Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),Z2052,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u1 Z421 1),(R (R Z4104 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1268 121),Z2262,(R Z3104 u92 92)⟩,⟨(R u79 Z557 79),Z1533,(R u79 Z2415 79),(R u96 Z3305 96)⟩,⟨(R u114 Z929 114),(R (R Z1813 u97 97) u100 100),Z2656,Z3525⟩⟩,⟨⟨⟨Z158,Z3907,Z158,Z158⟩,(R u21 Z1143 21),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨Z473,Z4129,Z473,Z473⟩,(R Z1335 u92 92),(R u101 Z2311 101),Z3168⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z1576 u15 15) u32 32),Z2450,Z3327⟩,⟨Z969,(R u37 Z1912 37),Z2769,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1973 37),Z2824⟩,⟨⟨(R u78 Z291 78),Z4017,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1201,Z2170,(R u121 (R u114 Z2974 114) 121)⟩,⟨(R u78 Z503 78),(R Z1391 u92 92),(R u78 Z2365 78),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z723 78) u80 80),(R u96 Z1641 96),(R u114 Z2589 114),Z3430⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2020,(R Z2856 u117 117)⟩,⟨⟨(R Z376 u136 136),Z4046,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u96 Z1226 96),Z2218,(R u121 Z3039 121)⟩,⟨Z542,(R u85 Z1490 85),Z2388,Z3292⟩,⟨Z897,Z1765,Z2630,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R Z2060 u100 100),Z2900⟩,⟨⟨(R u65 Z440 65),(R (R Z4111 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),(R Z2271 u100 100),(R u57 Z3112 57)⟩,⟨Z567,(R u96 Z1539 96),Z2420,(R u96 Z3309 96)⟩,⟨Z943,(R u37 Z1879 37),(R u114 Z2677 114),Z3559⟩⟩,⟨⟨⟨Z172,Z3914,Z172,Z172⟩,(R u85 Z1157 85),Z2117,(R u121 Z2931 121)⟩,⟨⟨(R Z480 u14 14),Z4134,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1339,Z2329,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R u79 Z1582 79) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3359⟩,⟨Z979,(R u101 Z1933 101),(R u114 Z2791 114),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3697,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1037 u92 92),(R u101 Z1986 101),(R Z2832 u53 53)⟩,⟨⟨(R u79 Z331 79),Z4024,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u96 Z1213 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨Z515,(R u21 Z1449 21),Z2369,(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R u79 Z771 79) u80 80),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u114 Z2593 114),Z3449⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),Z2031,Z2863⟩,⟨⟨(R Z403 u80 80),Z4054,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1235,Z2222,Z3086⟩,⟨Z546,Z1507,(R Z2404 u15 15),(R u96 Z3297 96)⟩,⟨Z921,Z1785,Z2642,Z3503⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u57 Z2067 57),Z2908⟩,⟨⟨(R u65 Z447 65),Z4115,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1294,(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1543 78),(R u79 Z2426 79),Z3318⟩,⟨Z953,(R u101 Z1895 101),(R u114 Z2684 114),Z3602⟩⟩,⟨⟨⟨Z179,Z3922,Z179,Z179⟩,(R u85 Z1167 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z488,Z4140,Z488,Z488⟩,Z1353,Z2340,Z3199⟩,⟨(R u78 Z650 78),(R u96 Z1586 96),(R Z2484 u80 80),Z3382⟩,⟨(R Z983 u81 81),(R u101 Z1937 101),Z2795,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,Z992,(R u37 Z1959 37),Z2806⟩,⟨⟨(R Z193 u100 100),Z3930,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1180,Z2158,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z496 78),Z4163,(R u78 Z496 78),(R u78 Z496 78)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2353 u14 14),Z3209⟩,⟨(R u78 Z704 78),(R u79 Z1595 79),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3415⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1044 21),(R u101 Z1997 101),Z2841⟩,⟨⟨Z336,Z4033,Z336,Z336⟩,Z1218,Z2201,(R u121 Z3026 121)⟩,⟨Z528,(R u21 Z1462 21),(R u78 Z2374 78),Z3258⟩,⟨(R u79 Z776 79),Z1730,Z2607,Z3473⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),Z2046,(R Z2882 u184 184)⟩,⟨⟨(R u1 Z414 1),Z4063,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1251 57),Z2256,(R Z3101 u92 92)⟩,⟨Z554,(R u96 Z1527 96),(R u79 Z2412 79),Z3302⟩,⟨Z926,Z1809,Z2647,Z3521⟩⟩,⟨⟨⟨Z149,Z3901,Z149,Z149⟩,(R u21 Z1140 21),(R Z2086 u33 33),(R u57 Z2924 57)⟩,⟨⟨Z462,Z4123,Z462,Z462⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2299 u173 173),(R Z3155 u117 117)⟩,⟨(R Z613 u80 80),Z1566,Z2437,Z3323⟩,⟨(R Z962 u17 17),(R u37 Z1908 37),Z2753,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1970 37),Z2814⟩,⟨⟨(R u78 Z287 78),Z3937,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1192,Z2167,(R u121 Z2944 121)⟩,⟨⟨Z500,Z4167,Z500,Z500⟩,(R Z1388 u92 92),(R u78 Z2359 78),Z3226⟩,⟨(R (R u78 Z719 78) u80 80),(R u79 Z1599 79),(R u114 Z2583 114),Z3425⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3747,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),Z2009,Z2851⟩,⟨⟨(R Z349 u69 69),Z4040,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1222 96),Z2206,(R u121 Z3036 121)⟩,⟨(R Z538 u15 15),(R u85 Z1484 85),Z2383,Z3262⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u114 Z1757 114),(R (R Z2616 u59 59) u179 179),Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),Z2053,Z2887⟩,⟨⟨(R Z429 u137 137),(R (R Z4105 u36 36) u100 100),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1271 121),Z2265,Z3105⟩,⟨Z558,(R u78 Z1536 78),Z2416,(R u96 Z3306 96)⟩,⟨(R Z930 u81 81),(R (R Z1814 u97 97) u100 100),Z2665,Z3545⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3908,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1144 21),(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨Z474,Z4130,Z474,Z474⟩,(R Z1336 u92 92),(R u101 Z2316 101),Z3178⟩,⟨Z618,(R (R Z1577 u15 15) u32 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3328⟩,⟨Z970,(R u37 Z1913 37),(R (R Z2776 u50 50) u53 53),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1974 37),Z2826⟩,⟨⟨(R Z296 u69 69),Z4018,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1203 u32 32),Z2183,(R u121 Z2975 121)⟩,⟨(R u78 Z504 78),(R Z1392 u92 92),Z2366,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z761 79),(R u96 Z1647 96),(R u114 Z2590 114),Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3755,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z2021,(R Z2858 u117 117)⟩,⟨⟨(R Z377 u136 136),Z4048,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1227,Z2219,(R u121 Z3040 121)⟩,⟨(R u79 Z543 79),(R u85 Z1493 85),Z2390,Z3293⟩,⟨(R (R Z906 u17 17) u50 50),Z1782,Z2636,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3822,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R Z2062 u100 100),Z2903⟩,⟨⟨(R u65 Z441 65),(R (R Z4112 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1282 u81 81),(R Z2273 u100 100),(R u57 Z3117 57)⟩,⟨Z570,(R u96 (R u78 Z1540 78) 96),(R u79 Z2421 79),(R u96 Z3310 96)⟩,⟨Z944,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2678,Z3598⟩⟩,⟨⟨⟨Z173,Z3915,Z173,Z173⟩,(R u85 Z1158 85),Z2124,(R u121 Z2932 121)⟩,⟨⟨(R Z481 u14 14),Z4137,(R Z481 u14 14),(R Z481 u14 14)⟩,(R Z1340 u92 92),Z2330,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 Z1583 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3372⟩,⟨Z980,(R u101 Z1934 101),(R u114 Z2792 114),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3701,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u101 Z1987 101),Z2837⟩,⟨⟨Z332,Z4025,Z332,Z332⟩,Z1214,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2979 121)⟩,⟨Z516,(R u21 Z1452 21),(R u78 Z2370 78),Z3241⟩,⟨(R (R u79 Z772 79) u80 80),(R u96 (R Z1656 u80 80) 96),Z2594,Z3469⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),(R Z2032 u36 36),Z2869⟩,⟨⟨(R Z404 u80 80),Z4055,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1239 57),Z2250,Z3090⟩,⟨Z547,Z1518,(R Z2406 u15 15),Z3298⟩,⟨(R u114 Z922 114),(R (R Z1786 u33 33) u36 36),Z2643,Z3505⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,Z1129,(R u57 Z2070 57),Z2909⟩,⟨⟨(R u65 Z449 65),Z4117,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1296,(R u37 Z2281 37),(R u121 Z3137 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1544,(R u79 Z2427 79),Z3319⟩,⟨Z954,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u114 Z2686 114),Z3603⟩⟩,⟨⟨⟨Z181,Z3923,Z181,Z181⟩,(R u85 Z1168 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨Z489,Z4150,Z489,Z489⟩,Z1355,Z2341,Z3205⟩,⟨(R u78 Z651 78),(R u96 (R u79 Z1587 79) 96),(R Z2485 u80 80),Z3384⟩,⟨(R Z985 u81 81),(R u101 Z1938 101),(R u114 Z2796 114),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3661,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z993,(R u37 Z1960 37),Z2811⟩,⟨⟨Z247,Z3931,Z247,Z247⟩,Z1182,Z2164,(R u121 Z2941 121)⟩,⟨⟨(R u78 Z497 78),Z4164,(R u78 Z497 78),(R u78 Z497 78)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2354 u14 14),Z3210⟩,⟨(R u78 Z705 78),(R u79 Z1596 79),(R u121 (R u114 Z2516 114) 121),Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3743,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),(R u101 Z1998 101),Z2842⟩,⟨⟨(R u79 Z343 79),Z4034,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 Z1219 96),Z2203,(R u121 Z3027 121)⟩,⟨Z532,(R Z1470 u157 157),(R u78 Z2375 78),Z3259⟩,⟨Z795,(R (R (R Z1735 u33 33) u36 36) u50 50),Z2610,Z3475⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3811,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1103 85),Z2047,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u1 Z417 1),Z4064,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1256 u17 17),Z2259,(R Z3102 u92 92)⟩,⟨(R u79 Z555 79),(R u96 (R u78 Z1529 78) 96),Z2413,(R u96 Z3303 96)⟩,⟨(R u114 Z927 114),Z1810,Z2652,Z3522⟩⟩,⟨⟨⟨Z152,Z3902,Z152,Z152⟩,(R u21 Z1141 21),(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨Z463,Z4124,Z463,Z463⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3158⟩,⟨(R (R Z614 u80 80) u92 92),Z1571,Z2439,Z3325⟩,⟨Z967,(R u37 Z1910 37),Z2767,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3668,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1971 37),Z2815⟩,⟨⟨(R u78 Z288 78),Z3938,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1194,Z2168,(R u121 Z2945 121)⟩,⟨Z501,(R Z1389 u92 92),Z2361,Z3227⟩,⟨(R (R u78 Z720 78) u80 80),(R u96 Z1634 96),(R u114 Z2586 114),Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),Z2011,Z2852⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,(R u96 Z1223 96),Z2214,(R u121 Z3037 121)⟩,⟨(R u79 Z539 79),(R u85 Z1487 85),Z2385,Z3263⟩,⟨Z883,(R u114 Z1758 114),(R (R Z2618 u59 59) u179 179),Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),Z2057,Z2889⟩,⟨⟨(R u65 Z434 65),(R (R Z4107 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),Z2268,(R u57 Z3106 57)⟩,⟨Z565,(R u96 Z1537 96),(R u79 Z2417 79),Z3307⟩,⟨Z936,(R u37 Z1873 37),(R u114 Z2674 114),Z3546⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3909,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1154 u151 151),(R u121 Z2106 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z475,Z4131,Z475,Z475⟩,(R Z1337 u92 92),(R u101 Z2317 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z1578 u15 15) u32 32),(R (R Z2457 u44 44) u176 176),Z3351⟩,⟨Z971,(R u37 Z1914 37),(R (R Z2778 u50 50) u53 53),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3694,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,(R Z1983 u167 167),(R Z2829 u53 53)⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R (R Z4022 u36 36) u100 100),(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R Z1204 u32 32),Z2188,(R u121 Z2976 121)⟩,⟨Z505,Z1393,Z2367,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z765 79),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u114 Z2591 114),Z3446⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,(R u21 Z1077 21),Z2025,Z2859⟩,⟨⟨Z382,Z4049,Z382,Z382⟩,(R u96 Z1228 96),Z2220,(R u121 Z3041 121)⟩,⟨(R u79 Z544 79),Z1496,Z2394,(R u96 Z3294 96)⟩,⟨(R (R Z908 u17 17) u50 50),Z1783,Z2639,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R Z2063 u100 100),Z2906⟩,⟨⟨(R u65 Z443 65),(R (R Z4113 u36 36) u100 100),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R Z2274 u100 100),(R u57 Z3118 57)⟩,⟨Z576,(R u96 Z1541 96),(R u79 Z2424 79),Z3311⟩,⟨Z945,(R u101 Z1889 101),Z2680,Z3599⟩⟩,⟨⟨⟨Z175,Z3916,Z175,Z175⟩,(R u85 Z1159 85),Z2135,(R u121 Z2933 121)⟩,⟨⟨(R Z484 u14 14),Z4138,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1341,Z2332,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 Z1584 96),Z2467,Z3375⟩,⟨Z981,(R u101 Z1935 101),Z2793,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3703,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u92 92),(R u101 Z1988 101),Z2838⟩,⟨⟨Z333,Z4027,Z333,Z333⟩,Z1215,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 (R u114 Z2980 114) 121)⟩,⟨Z520,(R u21 Z1456 21),(R u78 Z2371 78),Z3245⟩,⟨(R (R u79 Z773 79) u80 80),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2600,Z3470⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1082 21),(R Z2033 u36 36),Z2875⟩,⟨⟨(R Z405 u80 80),Z4056,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u57 Z1242 57),Z2252,Z3095⟩,⟨Z548,(R (R Z1521 u14 14) u32 32),(R Z2408 u15 15),(R u96 Z3299 96)⟩,⟨Z923,(R (R Z1787 u33 33) u36 36),Z2644,Z3506⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,(R u21 Z1130 21),(R u57 Z2074 57),Z2910⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1305,(R u37 Z2284 37),(R u121 Z3138 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1545 78),(R u79 Z2428 79),Z3320⟩,⟨Z956,Z1905,(R u114 Z2688 114),Z3604⟩⟩,⟨⟨⟨Z184,Z3924,Z184,Z184⟩,(R u85 Z1169 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨(R u78 Z491 78),Z4152,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1358,Z2343,Z3206⟩,⟨(R u79 Z660 79),(R u96 Z1588 96),(R Z2486 u80 80),Z3385⟩,⟨(R Z988 u81 81),(R u101 Z1939 101),(R u114 Z2797 114),Z3645⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

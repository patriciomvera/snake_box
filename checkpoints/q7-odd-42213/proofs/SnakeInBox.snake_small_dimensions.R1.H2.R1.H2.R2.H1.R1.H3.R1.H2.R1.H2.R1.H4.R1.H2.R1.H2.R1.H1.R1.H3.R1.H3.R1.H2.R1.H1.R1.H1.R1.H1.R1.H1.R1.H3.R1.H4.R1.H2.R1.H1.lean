import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2573559 : Store4 := (node (node (node (node (node (lf 57349) (lf 6936804533563976614036) (lf 8255168603) (lf 3309867)) (node (lf 10403111059) (lf 69823350956091) (lf 140202699579599) (lf 2080894)) (node (lf 123156108116112) (lf 1035941177416278150) (lf 15906480301) (lf 123156108116112)) (node (lf 15906218149) (lf 53331750412305) (lf 8255135803) (lf 15906218149))) (node (node (lf 11074117765) (lf 1531963) (lf 53332555702301) (lf 3342663)) (node (lf 117110136283269) (lf 105565935583406) (lf 1013431976446263456) (lf 126455112319016)) (node (lf 56628003282983) (lf 128107668906181) (lf 131407143362735) (lf 56628003282983)) (node (lf 12819226791) (lf 14027399313) (lf 139104127525053) (lf 12819226791))) (node (node (lf 11208417415) (lf 68723570860085) (lf 139103322218701) (lf 3195235)) (node (lf 119859250946194) (lf 46734412161093) (lf 56631493189671) (lf 116561655005256)) (node (lf 26940786663433) (lf 6241755205) (lf 679987) (lf 26940786663433)) (node (lf 11215908654132681342992) (lf 51132995510293) (lf 1148555360443678910) (lf 11215908654132681342992))) (node (node (lf 95118293082253) (lf 139100906021045) (lf 69825498701903) (lf 3277179)) (node (lf 6375563287) (lf 56630151028807) (lf 1908967) (lf 138553498501216)) (node (lf 163831125229612) (lf 7449731143) (lf 9224480056518695862450) (lf 163831125229612)) (node (lf 3959857203) (lf 51682885550102) (lf 3178773) (lf 3959857203)))) (node (node (node (lf 1106053) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 3178813)) (node (lf 46732801122323) (lf 4362592303) (lf 53332555735073) (lf 109961632350236)) (node (lf 29140078338053) (lf 40136939708425) (lf 1957999) (lf 29140078338053)) (node (lf 3288719399) (lf 12396576851988690042896) (lf 16980598971) (lf 3288719399))) (node (node (lf 13221798021) (lf 4228341787) (lf 68725718556701) (lf 3260747)) (node (lf 1237015) (lf 35738221944865) (lf 1892579) (lf 109963242962996)) (node (lf 6912598055) (lf 8560262142083443753096) (lf 16040927441) (lf 6912598055)) (node (lf 16040583343) (lf 6107603027) (lf 1139548160517701820) (lf 16040583343))) (node (node (lf 40134925950983) (lf 68723839311925) (lf 121510330736797) (lf 3211625)) (node (lf 51129505521685) (lf 1459212463857246212) (lf 468430992672604198) (lf 138551887888456)) (node (lf 468396903785332744) (lf 14027432133) (lf 2007267) (lf 468396903785332744)) (node (lf 12953460911) (lf 50583239688212) (lf 9408965512754617893054) (lf 12953460911))) (node (node (lf 95667176464518) (lf 139101174472885) (lf 6376087639) (lf 117657408552976)) (node (lf 4362346525) (lf 56630687948871) (lf 15638257833) (lf 139654889193596)) (node (lf 1417261) (lf 4058707078566841466894) (lf 2007253) (lf 1417261)) (node (lf 12550840499) (lf 9076798002144061472918) (lf 3178789) (lf 12550840499)))) (node (node (node (lf 1409359877) (lf 4161159190) (lf 53332555816989) (lf 3350935)) (node (lf 46732801122309) (lf 8523341883) (lf 53332622835744) (lf 126454307012636)) (node (lf 11611218085) (lf 468418346611163204) (lf 17114718439) (lf 11611218085)) (node (lf 3154436111) (lf 15101206735) (lf 2072701) (lf 3154436111))) (node (node (lf 2617434119) (lf 16845873339) (lf 139103322218715) (lf 3293521)) (node (lf 5838659591) (lf 35738154827808) (lf 1062977070576468132) (lf 139650057355316)) (node (lf 127005338443943) (lf 181425459019852) (lf 130857723101360) (lf 127005338443943)) (node (lf 35737416622121) (lf 12470404365078758055954) (lf 69827243532351) (lf 35737416622121))) (node (node (lf 9740205138888510980100) (lf 68723570810925) (lf 9298167940976811278492) (lf 3342701)) (node (lf 103914654638229) (lf 117111478853765) (lf 8781695141208057757862) (lf 126458065109076)) (node (lf 101716705222823) (lf 15906480325) (lf 2023651) (lf 101716705222823)) (node (lf 106114751766673) (lf 9002984002601856041108) (lf 3227907) (lf 106114751766673))) (node (node (lf 6493974569610265067656) (lf 103915996946589) (lf 8523604055) (lf 1474612)) (node (lf 6510092321) (lf 118211393167559) (lf 15638012073) (lf 6510092321)) (node (lf 4094009381) (lf 14966972615) (lf 17114783959) (lf 4094009381)) (node (lf 33538661720085) (lf 123709622509769) (lf 3309861) (lf 33538661720085)))) (node (node (node (lf 4630814725) (lf 105565532881064) (lf 53332555767885) (lf 3293509)) (node (lf 117108525670547) (lf 1040447) (lf 1013431976714764496) (lf 109962437656616)) (node (lf 12148056197) (lf 114912455614661) (lf 17114718383) (lf 12148056197)) (node (lf 4058562945784431820814) (lf 15101206733) (lf 68727664902204) (lf 4058562945784431820814))) (node (node (lf 11208302727) (lf 1548349) (lf 139103053766813) (lf 3277149)) (node (lf 1946378259) (lf 869299194305052832) (lf 1892455) (lf 123158187999296)) (node (lf 126455515504774) (lf 1679437) (lf 1007699) (lf 126455515504774)) (node (lf 26941055115281) (lf 14698602707) (lf 69827176415294) (lf 26941055115281))) (node (node (lf 110512261177481) (lf 106115557187765) (lf 6510338139) (lf 3342703)) (node (lf 4228128795) (lf 14295801989) (lf 7047274569) (lf 126458199326806)) (node (lf 8560118009301034123428) (lf 5436465223) (lf 2056403) (lf 8560118009301034123428)) (node (lf 11879653521) (lf 52232641470487) (lf 3326211) (lf 11879653521))) (node (node (lf 3422724115) (lf 7084401006900703232156) (lf 123710025162959) (lf 1753174)) (node (lf 106113677893777) (lf 127007083520135) (lf 1941709) (lf 106113677893777)) (node (lf 12685025453) (lf 16040714383) (lf 8389615707) (lf 12685025453)) (node (lf 32988905898004) (lf 123159866671304) (lf 3162411) (lf 32988905898004))))) (node (node (node (node (lf 155653) (lf 9002857885867424759972) (lf 4501428942933745877018) (lf 3326251)) (node (lf 1220629) (lf 4362592303) (lf 1008928926708973774) (lf 92369446043676)) (node (lf 1351717) (lf 1035945575462789254) (lf 16980484301) (lf 1351717)) (node (lf 15906349229) (lf 53331750395977) (lf 13946306041455445753914) (lf 15906349229))) (node (node (lf 13221601413) (lf 4228358203) (lf 68725987057693) (lf 3162443)) (node (lf 810733704834072708) (lf 139650796044462) (lf 1013430876934635680) (lf 138549740404776)) (node (lf 2751782919) (lf 8560262142083443769540) (lf 1144045712428351662) (lf 2751782919)) (node (lf 11745419407) (lf 15101206673) (lf 1139548161054703836) (lf 11745419407))) (node (node (lf 13355901063) (lf 68723570860061) (lf 123709890863261) (lf 3228003)) (node (lf 1286173) (lf 42336097181701) (lf 61029808136231) (lf 117661166649416)) (node (lf 57727649128487) (lf 7315497029) (lf 67076786634802) (lf 57727649128487)) (node (lf 106114751783081) (lf 50583239802948) (lf 1148555360443547838) (lf 106114751783081))) (node (node (lf 112710479126669) (lf 139100906021021) (lf 6510338127) (lf 3309947)) (node (lf 6375858199) (lf 56630687899719) (lf 15638257865) (lf 139653010145376)) (node (lf 1433773) (lf 5302181903) (lf 2072821) (lf 1433773)) (node (lf 3557187603) (lf 9076798002144061571270) (lf 3227925) (lf 3557187603)))) (node (node (node (lf 1204357) (lf 9002857885867424645268) (lf 1810525) (lf 3244349)) (node (lf 29139004465157) (lf 69823350956079) (lf 53332622934096) (lf 116558702215196)) (node (lf 1315075283132653572) (lf 57729796874311) (lf 69826438291535) (lf 1315075283132653572)) (node (lf 4228259887) (lf 12396644407632502292496) (lf 17114816731) (lf 4228259887))) (node (node (lf 1543577607) (lf 8254906427) (lf 105180088500219139439820828) (lf 3293515)) (node (lf 188435) (lf 35738289143856) (lf 15906414757) (lf 123157382692916)) (node (lf 6912532487) (lf 647245) (lf 130857723298000) (lf 6912532487)) (node (lf 16040452239) (lf 5704933395) (lf 9335178535360133824700) (lf 16040452239))) (node (node (lf 40134925950981) (lf 68723839311917) (lf 139103053717661) (lf 3342697)) (node (lf 51131384602653) (lf 117111747322053) (lf 495453140528185382) (lf 139651399532616)) (node (lf 468400752277372936) (lf 14832771277) (lf 2007251) (lf 468400752277372936)) (node (lf 11879702673) (lf 9003002018649834406084) (lf 3162371) (lf 11879702673))) (node (node (lf 113261375774854) (lf 106115557073053) (lf 8523604059) (lf 139647641436176)) (node (lf 6509830173) (lf 56630687883271) (lf 1908937) (lf 6509830173)) (node (lf 3288703013) (lf 14027448519) (lf 2007221) (lf 3288703013)) (node (lf 12148170899) (lf 9076798001593970114710) (lf 3195173) (lf 12148170899)))) (node (node (node (lf 4630585349) (lf 3355754518) (lf 68725718605909) (lf 3178821)) (node (lf 10182836931262867980292) (lf 8523341883) (lf 53332488618016) (lf 138548935098396)) (node (lf 12148088997) (lf 468414498119122952) (lf 16040911055) (lf 12148088997)) (node (lf 7449468967) (lf 14027448465) (lf 68727731888189) (lf 7449468967))) (node (node (lf 4764917767) (lf 12819325107) (lf 123709890977949) (lf 3227987)) (node (lf 712727) (lf 106115288670369) (lf 1099005867595432100) (lf 109964048269376)) (node (lf 127004935774343) (lf 1695949) (lf 130857454665904) (lf 127004935774343)) (node (lf 26941189333009) (lf 14430150867) (lf 69826438225983) (lf 26941189333009))) (node (node (lf 92918464454791) (lf 68723570810909) (lf 1826911) (lf 3211631)) (node (lf 6936696433977169445004) (lf 13490495621) (lf 9076843046387410583718) (lf 138552693194836)) (node (lf 97318121808009) (lf 13758931085) (lf 2023635) (lf 97318121808009)) (node (lf 12953460909) (lf 9003002017000365523092) (lf 3252619) (lf 12953460909))) (node (node (lf 7674638256168252850316) (lf 139100905971885) (lf 8523604047) (lf 1572928)) (node (lf 35736342732817) (lf 127007486189767) (lf 1941613) (lf 35736342732817)) (node (lf 7315234853) (lf 16040714439) (lf 16577781975) (lf 7315234853)) (node (lf 32988906012708) (lf 123709622493385) (lf 3326245) (lf 32988906012708)))) (node (node (node (lf 10000343173) (lf 12886417588) (lf 68725987057749) (lf 3342661)) (node (lf 117110136283283) (lf 8523341871) (lf 8302034753247350751392) (lf 116559507521576)) (node (lf 810742502202318980) (lf 119311039013063) (lf 16040714415) (lf 810742502202318980)) (node (lf 11879702695) (lf 14027432081) (lf 68727664771132) (lf 11879702695))) (node (node (lf 13355786375) (lf 35738222026805) (lf 123709890928845) (lf 3342685)) (node (lf 3959660571) (lf 869299194036617376) (lf 61029942616135) (lf 126456722931776)) (node (lf 1384489) (lf 5436448837) (lf 1007667) (lf 1384489)) (node (lf 35737416605713) (lf 14430134419) (lf 69826371108926) (lf 35737416605713))) (node (node (lf 756683911430455428) (lf 106115557187741) (lf 53332690001999) (lf 3252619)) (node (lf 4228128791) (lf 954875284611965060) (lf 7047274537) (lf 138552827412566)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 2056371) (lf 8560081976655523119240)) (node (lf 12953460881) (lf 51682885648454) (lf 3350935) (lf 12953460881))) (node (node (lf 5570207763) (lf 1564735) (lf 140202833862871) (lf 1835104)) (node (lf 123705863938193) (lf 127008023109831) (lf 1941677) (lf 123705863938193)) (node (lf 15906250925) (lf 8781650092566125265038) (lf 8389615675) (lf 15906250925)) (node (lf 103915996995749) (lf 6376104027) (lf 3195179) (lf 103915996995749))))) (node (node (node (node (lf 155655) (lf 9002857885867424759956) (lf 14967087323) (lf 3178801)) (node (lf 29139004465171) (lf 532543) (lf 1843297) (lf 98966515908636)) (node (lf 29140078370853) (lf 1035945575865442438) (lf 16980484269) (lf 29140078370853)) (node (lf 8707709976289488437388) (lf 53331750395921) (lf 17114833147) (lf 8707709976289488437388))) (node (node (lf 11074183301) (lf 4094124083) (lf 68725718556749) (lf 3195211)) (node (lf 954848892909928580) (lf 1581121) (lf 1859683) (lf 139649252048936)) (node (lf 6912548903) (lf 8560226109437932765320) (lf 16040960209) (lf 6912548903)) (node (lf 16040452263) (lf 1728595) (lf 1139548161054703804) (lf 16040452263))) (node (node (lf 13356032135) (lf 35738221977645) (lf 139103322218653) (lf 3309923)) (node (lf 51131384569883) (lf 46734143692805) (lf 495453140528414790) (lf 123158724870216)) (node (lf 216195324652584968) (lf 5167947789) (lf 2023669) (lf 216195324652584968)) (node (lf 11879702697) (lf 50583239802900) (lf 1148555359906676926) (lf 11879702697))) (node (node (lf 112711552966797) (lf 106115557138605) (lf 8523620447) (lf 3342715)) (node (lf 6375858191) (lf 47833655336967) (lf 15638257833) (lf 138553901154406)) (node (lf 1532077) (lf 7449862223) (lf 16980549845) (lf 1532077)) (node (lf 483379) (lf 8191327264458147414166) (lf 3277077) (lf 483379)))) (node (node (node (lf 1204359) (lf 3422871575) (lf 53332555817045) (lf 3277117)) (node (lf 46731190509573) (lf 8523358271) (lf 436900847076114464) (lf 117658213859356)) (node (lf 1315079681447600132) (lf 57729796874309) (lf 69826438291503) (lf 1315079681447600132)) (node (lf 7449485359) (lf 123709085573321) (lf 17114816699) (lf 7449485359))) (node (node (lf 2617319431) (lf 4501284810151336230938) (lf 105181121531399715726917660) (lf 3342667)) (node (lf 5838659603) (lf 35738289143840) (lf 1099008067021586628) (lf 126455917625396)) (node (lf 10847144907794660253702) (lf 745549) (lf 130857723297968) (lf 10847144907794660253702)) (node (lf 8781505959783715618958) (lf 6107619411) (lf 1139544861982818492) (lf 8781505959783715618958))) (node (node (lf 40134926016521) (lf 68723839311901) (lf 139103053652125) (lf 3178861)) (node (lf 51131384569877) (lf 13758963909) (lf 9076870068535266394310) (lf 117661971955796)) (node (lf 468400752277356552) (lf 15906513101) (lf 2007219) (lf 468400752277356552)) (node (lf 106114751766697) (lf 8117540287063797563540) (lf 3187075) (lf 106114751766697))) (node (node (lf 26940249612297) (lf 139101174472877) (lf 69825364418639) (lf 1277980)) (node (lf 4362346513) (lf 12027736546106405347334) (lf 1908905) (lf 4362346513)) (node (lf 4094042157) (lf 14966989007) (lf 16443416757) (lf 4094042157)) (node (lf 12550824083) (lf 123709622509781) (lf 3227941) (lf 12550824083)))) (node (node (node (lf 2483200005) (lf 4161060886) (lf 51133398294557) (lf 3227973)) (node (lf 10182981046450943836164) (lf 516143) (lf 123709890961617) (lf 139648446742556)) (node (lf 11342749829) (lf 468418346611163144) (lf 16040911023) (lf 11342749829)) (node (lf 4228243471) (lf 123709085556937) (lf 68726792364093) (lf 4228243471))) (node (node (lf 4765048839) (lf 12819325083) (lf 139103053766869) (lf 3277139)) (node (lf 5838659591) (lf 869299194305118384) (lf 1099008066618687652) (lf 116561118134336)) (node (lf 127005338427527) (lf 1794255) (lf 129757943038128) (lf 127005338427527)) (node (lf 35737416622097) (lf 14698586323) (lf 69827176546398) (lf 35737416622097))) (node (node (lf 110512261111943) (lf 95507501207548606221221916) (lf 53332690034775) (lf 3285391)) (node (lf 8117414155484147122316) (lf 14295867589) (lf 9076870068535266164902) (lf 139652204838996)) (node (lf 128105521160329) (lf 8707854109071898083468) (lf 2023603) (lf 128105521160329)) (node (lf 11879686289) (lf 9003002018649834291348) (lf 3260675) (lf 11879686289))) (node (node (lf 7674638256168252833928) (lf 139100905971869) (lf 123710025195735) (lf 1638472)) (node (lf 53328528777233) (lf 113812943986823) (lf 200118431744044) (lf 53328528777233)) (node (lf 7315365933) (lf 13893165199) (lf 2056315) (lf 7315365933)) (node (lf 32988906012692) (lf 119311374647496) (lf 3211559) (lf 32988906012692)))) (node (node (node (lf 11074084997) (lf 12416614568) (lf 53332555767837) (lf 3211591)) (node (lf 117108525670533) (lf 140200686117051) (lf 1013431976714764448) (lf 117659019165736)) (node (lf 1368103) (lf 119311039013061) (lf 140203773452495) (lf 1368103)) (node (lf 12819243183) (lf 15101206729) (lf 68726725247036) (lf 12819243183))) (node (node (lf 11208351879) (lf 68723839311931) (lf 139103322218709) (lf 3318163)) (node (lf 120407060603027) (lf 869298094524989600) (lf 57731273252903) (lf 138551351017536)) (node (lf 26940786663461) (lf 6241787981) (lf 811091) (lf 26940786663461)) (node (lf 35737416572945) (lf 14698569875) (lf 140204578824383) (lf 35737416572945))) (node (node (lf 900799099506311300) (lf 139101174472891) (lf 69825498701911) (lf 3187075)) (node (lf 6375612439) (lf 1630279) (lf 7047028777) (lf 139652339056726)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 1859795) (lf 8560118009301034107016)) (node (lf 1466419) (lf 51682885648406) (lf 3178761) (lf 1466419))) (node (node (lf 3025491222364862709779) (lf 4362592315) (lf 140202833862863) (lf 1884262)) (node (lf 123708011454621) (lf 127008023044231) (lf 16980484301) (lf 123708011454621)) (node (lf 12684992677) (lf 1712209) (lf 8523833435) (lf 12684992677)) (node (lf 103916265447589) (lf 8255152219) (lf 3244331) (lf 103916265447589))))) (node (node (node (node (lf 141838207991812) (lf 9002839869819446395028) (lf 14832853147) (lf 3244337)) (node (lf 46731190509587) (lf 8523358271) (lf 53332690051105) (lf 105563585773596)) (node (lf 29139809902597) (lf 1646665) (lf 15906480301) (lf 29139809902597)) (node (lf 1433647) (lf 53331750363153) (lf 16980599003) (lf 1433647))) (node (node (lf 13221666949) (lf 8254890043) (lf 51132995575837) (lf 3244363)) (node (lf 954862087049461892) (lf 35738356260913) (lf 23757373539) (lf 105565196386356)) (node (lf 56627600613383) (lf 8560262142083443769480) (lf 16040960177) (lf 56627600613383)) (node (lf 12819226767) (lf 5839167571) (lf 1139548161054572732) (lf 12819226767))) (node (node (lf 1122313) (lf 35738221977629) (lf 139103053717709) (lf 3342691)) (node (lf 33537319477269) (lf 1459208065542299652) (lf 495453140528414758) (lf 126457259802696)) (node (lf 468400752277372964) (lf 7315628109) (lf 2056437) (lf 468400752277372964)) (node (lf 106114751783057) (lf 46734747664404) (lf 1148553160883421374) (lf 106114751783057))) (node (node (lf 918828891648401540) (lf 106115557138589) (lf 69825364451415) (lf 1179664)) (node (lf 1318945) (lf 56629748359175) (lf 15638257865) (lf 139653412798566)) (node (lf 12483674284) (lf 7449731087) (lf 16980549813) (lf 12483674284)) (node (lf 417811) (lf 9076798002144061571222) (lf 3326229) (lf 417811)))) (node (node (node (lf 9798992004) (lf 4161159206) (lf 68725987057755) (lf 3326269)) (node (lf 46732801187861) (lf 516155) (lf 53332622934048) (lf 123155772080156)) (node (lf 99517413531813) (lf 44535120437257) (lf 1648378493358686254) (lf 99517413531813)) (node (lf 4228243495) (lf 14027448521) (lf 16846119099) (lf 4228243495))) (node (node (lf 4764803079) (lf 12819341499) (lf 123709890978005) (lf 3178833)) (node (lf 188423) (lf 35738289045536) (lf 1099008067021586596) (lf 138550545711156)) (node (lf 96218610196615) (lf 745551) (lf 1071986469257216176) (lf 96218610196615)) (node (lf 1450033) (lf 5839151123) (lf 2089087) (lf 1450033))) (node (node (lf 9740061023700435124228) (lf 33538661785629) (lf 8265136760400524181660) (lf 3309933)) (node (lf 3394471143134332141580) (lf 14295834821) (lf 9076870068535266394278) (lf 123159530176596)) (node (lf 97318121824421) (lf 14832738501) (lf 2056439) (lf 97318121824421)) (node (lf 11879686313) (lf 9003002018649834406036) (lf 3195139) (lf 11879686313))) (node (node (lf 2951695242168969052172) (lf 139101174472861) (lf 6376054863) (lf 1376296)) (node (lf 6509830161) (lf 12027736550504854511622) (lf 15638012073) (lf 6509830161)) (node (lf 7315267629) (lf 16040730831) (lf 17114783975) (lf 7315267629)) (node (lf 1482805) (lf 119311441764553) (lf 3260709) (lf 1482805)))) (node (node (node (lf 4630683653) (lf 106115288703145) (lf 68725718605853) (lf 3260741)) (node (lf 99516339626131) (lf 8523341871) (lf 123709890961569) (lf 105564391079976)) (node (lf 12148121765) (lf 468418346611146760) (lf 17114718415) (lf 12148121765)) (node (lf 7449600047) (lf 14027432137) (lf 68727664902236) (lf 7449600047))) (node (node (lf 9597689991) (lf 16845856923) (lf 121510733455517) (lf 3178845)) (node (lf 10134634630) (lf 869299194305118368) (lf 1099008067021340836) (lf 117660629778496)) (node (lf 95668787273862) (lf 14631420108) (lf 1007715) (lf 95668787273862)) (node (lf 35737416605737) (lf 14295916691) (lf 69827176546366) (lf 35737416605737))) (node (node (lf 110512261111941) (lf 95509714830349899919622172) (lf 69825498701915) (lf 3309935)) (node (lf 8117414157133615890572) (lf 117111747289221) (lf 1908841) (lf 123159664394326)) (node (lf 6789194545579406164104) (lf 1695823) (lf 2056419) (lf 6789194545579406164104)) (node (lf 12953460905) (lf 1761367) (lf 3293443) (lf 12953460905))) (node (node (lf 1543675923) (lf 139100905906333) (lf 140202833862875) (lf 1736788)) (node (lf 53330676293661) (lf 127008023060679) (lf 2072813) (lf 53330676293661)) (node (lf 11879686309) (lf 16040845519) (lf 8523849851) (lf 11879686309)) (node (lf 29140413874196) (lf 123159866687688) (lf 3309863) (lf 29140413874196)))) (node (node (node (lf 13221568645) (lf 12886417576) (lf 68725987057741) (lf 3227975)) (node (lf 117110136348821) (lf 140200686117039) (lf 1013431976714698912) (lf 123156577386536)) (node (lf 3154452519) (lf 114912455598217) (lf 140203773452463) (lf 3154452519)) (node (lf 16040468655) (lf 123709085524113) (lf 139105067180253) (lf 16040468655))) (node (node (lf 13355835527) (lf 33539064504349) (lf 123709890928797) (lf 3162467)) (node (lf 120409073885339) (lf 1613893) (lf 61029808365607) (lf 139650862661696)) (node (lf 22542605918217) (lf 7315529805) (lf 811059) (lf 22542605918217)) (node (lf 11215841098488869093392) (lf 1744981) (lf 1148555360443678942) (lf 11215841098488869093392))) (node (node (lf 900812293645844612) (lf 103916399665309) (lf 6510338135) (lf 3219847)) (node (lf 6375858209) (lf 47834058006599) (lf 1621353597059530792) (lf 126458870415456)) (node (lf 483373) (lf 6375989319) (lf 1859763) (lf 483373)) (node (lf 434227) (lf 47834259308566) (lf 3326217) (lf 434227))) (node (node (lf 10134659219) (lf 4362592315) (lf 140202699612375) (lf 2064508)) (node (lf 123708011454609) (lf 963883583378350214) (lf 16980484269) (lf 123708011454609)) (node (lf 11611185293) (lf 53331750412361) (lf 8523833403) (lf 11611185293)) (node (lf 103915996881045) (lf 6376087635) (lf 3260715) (lf 103915996881045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3a4375c2850559 0x1bbe17183da8ddb 0x1bc6174845b07b5 0x806100854d0415) (w 0xa64105c5770b71 0x1bd61d383dc8de7 0x1bde2cb85390785 0xa7614e829f02cd)) (q (w 0x16a237cc5390b71 0xf8a2d4c5ad0a8e 0x84a2d6c5710902 0xf8237dc4c90a7e) (w 0x119437946fd85c6 0x12c42a484b68dff 0xa5c08f820e8963 0x17a42fe810b02c2))) (q (q (w 0x172c2e885cd0ba6 0x157c26744b7800e 0x15642df47018aaa 0x14ec10847038aa6) (w 0x15041ee47058b72 0xf542a583cc8e0f 0xf560ef8210879b 0x16142d147098166)) (q (w 0xe9c1e2470b8aca 0x1c3e2b883e68e1b 0xf72388c5770b35 0x1c4e1d380b308e2) (w 0xf961f2855307d1 0xb4605082d107a1 0x1aba1f4c1a10271 0x16142d3471589ee)))) (q (q (q (w 0x1c6627b870a8e2f 0x1c6e35a86bd0d7e 0x1a6c35287190d45 0x1a8e32f86248d37) (w 0x1c6613485670e2d 0x16d238ec3a707b5 0x1c861ed871f8a72 0x1c8e33782170ce5)) (q (w 0x1692392c2cb0795 0xa1c2dc47278b0a 0x1cae2aa82048e53 0x83a396c1cd02cd) (w 0xf320c8c1950322 0x77c0fb41958596 0x1cbe27b85a88597 0xcc4300863d0c55))) (q (q (w 0x14640b3473182c2 0x1cd60f582048e67 0xd9c39047378136 0x1464296436386c6) (w 0x9a42d3436789ee 0x176c30147218ace 0xecc1e7460382c2 0x9d42b385a68e73)) (q (w 0x1cf62c481668e77 0x113439fc4fd0b51 0x1d0e20d867e8e83 0x16e23a2c3a7078d) (w 0x161c204457d8afa 0x1d2622084988e8f 0x5823a5c541078d 0x111439d46018c02))))) (q (q (q (q (w 0xef405e84088e9b 0x1d3e37c83dc817b 0x6523a8c4230b35 0xb3c1e841958892) (w 0xd241a684ac8ea7 0xdf427c852e8eab 0x1d66143820e8eaf 0x15823adc2cf0965)) (q (w 0xe5c194458f8b1e 0x1d7e2a081f48ebb 0x194a3b0c0f1091d 0x143c351c3310d46) (w 0x1d9614682ae8ec7 0x199a3b3c5850b7d 0x196c2e84769809a 0x12b23b5c0070bfa))) (q (q (w 0x4ec09b476d857e 0x98413981668edf 0x1dce146820a8ee3 0x7ca3bac0190291) (w 0x11741ed477783be 0x1dee28184ac8ef3 0x59a3bec1df041d 0x176213bc26304ee)) (q (w 0x11409b45d98bb6 0x1dfe07882ae8bb7 0xb1a3b6c76d0785 0x188c3c0c5cd0c26) (w 0x25c39a47838662 0x1cd62bb8596812f 0xf123c2c2870ef9 0x1e2620e8787811e)))) (q (q (q (w 0x1e2e0ef8299041d 0x14b41b58501066d 0x5ec295478d8a66 0x54409b478f8a66) (w 0x16340b347918336 0x1e561b585328f27 0x165a3cbc37d0925 0x1744003479989e6)) (q (w 0x66c15a45d18ba6 0x15041e245d38342 0x66c15c41f783ee 0x2a410a479b8342) (w 0x1e7e1dc858e8f3b 0x165a3d0c6030cb1 0x193427a47a38686 0x1e9619886230b9a))) (q (q (w 0x59a3d3c0830791 0x1dac0b047a98262 0x17f62fe81608ed7 0x165a3d5c53f041d) (w 0xcc23d6c3c50a72 0x9640b346278c4e 0x9c412f81668f5f 0x1ec629c859a84bf)) (q (w 0x13dc25747b38786 0x1ede28284ae8f6b 0x1a3dcc53b0b71 0x172a2e6c5cd0b96) (w 0x123a2e5c0070f02 0xa1410a4781883a 0x1ef62c285c08f77 0x65c28782810f41)))))) (q (q (q (q (q (w 0x84a3d0c5b50b72 0xa3415647bf83be 0x1f0e22f86dc8f83 0x1ca3e2c2d90965) (w 0x117c24847c780c2 0x7d429d859a8f93 0x1f360ea80728f97 0xca23e7c2d90799)) (q (w 0xb3c1e547d1859e 0x1a7422e86a48fa7 0x1f56142877c8d3b 0xf9a3ebc08f03e9) (w 0x94c34347d98766 0x1ebe13287ae8fb7 0x166a3eec4710e51 0x14b23efc2530852))) (q (q (w 0x13121a6c533069a 0x1eba3f0c3df0a7a 0x71e15d82b7038e 0xa723f1c4290e19) (w 0x74615b82bd03a2 0xf8a3f2c4290789 0x11d41f147e788f2 0x9ac0b347e98772)) (q (w 0x1434398425b84b6 0x14f426447eb8a16 0x1fbe23886f28fdb 0x12823f8c1c90575) (w 0xf7a3f9c39108f2 0x13ac29947f58fda 0xfb43ec47f7873a 0x6c00e82008fb3)))) (q (q (q (w 0x137426d86c68ff3 0x1fee27984b48d8f 0x134a3fec4f70b49 0x157c10147ff8076) (w 0x157c10348018a92 0x176400348038a92 0x201602683168bb3 0x1702403c4eb0a69)) (q (w 0x2405248098f26 0x10f41e740a5801a 0x9b412e81669017 0x203e04787e4901b) (w 0x16da408c4a90999 0x14643c948138aee 0x170a40ac5c70b86 0x14ec2ba821104f6))) (q (q (w 0x9940e982bc902f 0x206e2ab84b49033 0x153c2e3481d8b46 0x15a43ad45c58b8a) (w 0x1d6e2b187b68b8f 0x1eea3dbc5690f89 0x158c40e47bb8166 0xd8e23683628f8b)) (q (w 0x1a2ebc5d7000d 0x175400345cf8b9e 0x17562fc8160800f 0x5822fcc5fb02c1) (w 0x188c19841618bfe 0x17fe31283308bf7 0xcc2311c6290661 0x18b419846258c56))))) (q (q (q (q (w 0x18a631983b08663 0x129a1d8c6350761 0x191c253462b8c86 0x18ce32084a68c5b) (w 0x129a31ac645094d 0x19842c144a78c7e 0x190633285828c7f 0x17522c1c6630b05)) (q (w 0x19742fd45d58cba 0x129e32e84a68bf7 0x173a2f5c65f0bd5 0x197c2fc45cf8cbe) (w 0x17fe32f85fe8bf3 0x178a319c65f0c65 0x196c2f645e38cb6 0x185632d86148bdb))) (q (q (w 0x18a230fc65b0c3d 0x196c31546298cb6 0x17be32a85ee8c57 0x1a30bc6550c2d) (w 0x19540b040078caa 0x188e32a862282c3 0x18c230cc63d0c31 0x18f42eb46318c7a)) (q (w 0x189631e86248baf 0x177a2f9c6110be5 0x18442f345df8c22 0x183e308860e8bcf) (w 0x1a4a308c2850e11 0x1daa31ec2470492 0x1f42321c1e303c2 0x842322c39d09d6)))) (q (q (q (w 0x9e2323c2850166 0x168c29a8589039e 0x13b42b184f70b52 0x13e41cc852a84f3) (w 0x196e14c87088cab 0x1f0232ec1df03e9 0xb8c356465f848e 0x144429646618d52)) (q (w 0xa82332c4e90cc7 0x16143b385c30352 0x11bc23486248ed7 0x20761c884988fa3) (w 0x1e4a40fc24d0dd9 0x170426784fb0262 0x12a42b785110cca 0x1d2c0fa482189da))) (q (q (w 0x169c0bd873c8e97 0x16142e1473d8b52 0x15f622b857c9047 0xf22412c459091d) (w 0x79c10848278686 0x20ae22b848e9053 0x15c4411482d881a 0x20c62068824905f)) (q (w 0x169a419c5410421 0x104441548358b12 0x20de09284c89057 0x20e614c84650b75) (w 0x84a41dc4470e49 0x102c1e2483d8246 0x210614985b8907f 0x150a12ac60904a9))))))) (q (q (q (q (q (q (w 0x15ec2cd460983ca 0x1722121c2431087 0x15b416848458ae2 0x62c0c685b685a3) (w 0x62c0c685ba908f 0x212e08181489093 0x7060e085d50c09 0xf8a302c5fb0c5d)) (q (w 0xf9a426c57305ee 0x1dc2427c3b307de 0x14fc2644851834a 0x62c0c4821490a7) (w 0x215e0c5820e90ab 0x210a42cc16d0b39 0x1444372485b847a 0x217e13d820e90bb))) (q (q (w 0x189a430c5110a65 0x156c2d3486386fe 0x15fc2dc48658412 0x2192434c28110cf) (w 0x14442e248658ace 0x139c17b84cc90d7 0xecc1e9486d8a22 0x21c614082ac90df)) (q (w 0x21ce11e827f0559 0x216243ac0150291 0x1194105485982de 0xecc04f83d290ef) (w 0x21ee2bf85b690f3 0x1bda43ec5170ecd 0x143a43fc33b067e 0x8f443846598cb2)))) (q (q (q (w 0x6c40db860090e3 0x220e2ab85c89103 0xf0a434c8690e61 0xa7440a48858752) (w 0x72414e8808910f 0x195c287480983a6 0xfbc1d9884c9113 0x222e2c485a4909b)) (q (w 0x223623084570c49 0x123a447c3730b91 0x7240b348918846 0xb741f5489383a6) (w 0x28400748958152 0x22660ed82bc912f 0x225a44dc2f1066d 0x26c1e848978136))) (q (q (w 0x1e763ce83e4913b 0x35a44fc5770b69 0x14642e048a180c6 0x13f4223870a9147) (w 0xb1c30c864e8e17 0x5d400b88a589ea 0x4e40ad48a7878a 0xa0c094820e9153)) (q (w 0x22b623184909157 0x21b2457c47f07c5 0x1424263486d8ae2 0x166c2ba85370b92) (w 0x22ce12485989163 0x1e0245ac0810181 0xe3425048b781ee 0x22ee1b883049173))))) (q (q (q (q (w 0x20262b785111011 0x1ffa45ec4f30961 0x13e429a47ff8072 0x9a427b8726917f) (w 0xa7415b48c18ace 0x1bd2462c8191187 0x136435048c78166 0x154425948c98d32)) (q (w 0xdd403548cb8a8a 0x233e22f848a919b 0x1c423f6c7ed0ddd 0x45c25748d18472) (w 0x12ac1e948d389f6 0x235607887c88957 0x14c246bc4a9095d 0x112c38b48d986fa))) (q (q (w 0xd8c1b448db84de 0xda61d983ca86c7 0x1ce23e9c3f30fa5 0xe7429a473987da) (w 0x92c42c82b091bb 0xfec1ff83c491bf 0x238e254856091c3 0x23961e58027079d)) (q (w 0x123a45bc45d116d 0x23a622f88e781d6 0x23ae1ce83f10931 0x1332476c3a3093d) (w 0x15bc28e88ef85e6 0x15bc28885be91e3 0x13dc2b185a291e7 0x171247bc58511eb)))) (q (q (q (w 0x23ee28b88f988fa 0x46a47ec45f091d 0x9bc2d448ff8302 0x802481c4f71203) (w 0x1692482c113042e 0x14142b1858504da 0x24262f6810a920f 0x1d32485c25303e9)) (q (w 0x110439f474d8b0a 0xf3c1a783d08e7f 0x243e12482ac921b 0x8de11b82350b85) (w 0x150a488c1bd055d 0x3f424f491383be 0xf8c02183e6922b 0x1dfe142877e8087))) (q (q (w 0x1d4a48bc2db0965 0x159441d47538ad2 0xca241dc3b307de 0x15640214919871e) (w 0x91c32e491b8a9e 0x242e0ef890a923b 0x126a48fc4530de5 0x20c3a24921872a)) (q (w 0x24960cf852a9247 0x222a493c3b7079d 0x674298488b89ee 0x24ae1db87529253) (w 0x1d1a496c4a90965 0x158c3fe474788ea 0x24be14382aa8ffb 0x102246dc56511b5)))))) (q (q (q (q (q (w 0x1712498c4770b16 0xc8a1b6c36d06de 0x15642d14933859e 0x24de092878a926b) (w 0x7ca49cc3b90085 0x16143fe493b8492 0x24fe0318074927b 0x1ff24a0c2750e5d)) (q (w 0x14ca4a1c58504ea 0xdbc2964945871e 0x20c32e49478a6a 0xe3c27589329293) (w 0x146c29642f185e2 0x252e28b85329267 0x14c24a6c30107c5 0x3c4156494f86da))) (q (q (w 0xda6167836892a3 0x12b24a9c3b907cd 0x23fc25649558aba 0x23fe2a5855d0966) (w 0x255e21e85650795 0x21f232fc0e90cbd 0x5fc08d487d88fa 0x21b6254886c82ff)) (q (w 0x80a4acc7070425 0x1cb24adc11303d2 0x71429641c38386 0x1cb62d482770a2a) (w 0xc124aec3a707bd 0xc8c19483730076 0x25862b784cc92bf 0x133c268857305fd)))) (q (q (q (w 0xa4414b873092c7 0x259e014811a92cb 0x25a604480910bb1 0x1d1a4b5c41b0f65) (w 0x59a3a3c4310772 0x169c2d18183045e 0x190e32181f48307 0x22ba1b4c56906d1)) (q (w 0x1d42457c5710772 0x12423a8c57704a6 0x12d24b6c38701de 0x10ec392496f8a0e) (w 0x2d441e810a8e4b 0x18042fe85d70bda 0x7cc0b9859c92e3 0xd41ef497384a2))) (q (q (w 0xbb24bac0b50426 0x3a4156435986b2 0x117c37a4977849a 0x25e611c87c08deb) (w 0x1c9a38fc71f07b9 0x11ec411497b89fa 0x153c3fe497d8ae2 0x260608b875a92ff)) (q (w 0x260e1d983ef0ea5 0x14444c2c56f0f79 0x177e2ef8050930f 0x17124c4c3430621) (w 0xb6a4c5c50908a6 0x15641f5498d86a2 0x1c322e4c5c9131f 0x13d42cc49918836))))) (q (q (q (q (w 0x26562b785c29327 0x258e268836b12c5 0x85c2b5825912b5 0x1ebc14e87f084b3) (w 0xf4a3f8c8c51032 0x2512462c2cf0ad2 0x15641e949458a2e 0x265e28c880c92b7)) (q (w 0x14d24ccc02905b5 0x202a4cdc4fd0732 0x202e1d9856507da 0x170a4cec26f0e81) (w 0xfbc1b4499f8aea 0x19161f9864486d3 0x1f4a43cc56d10f1 0x158c44547d38ad2))) (q (q (w 0xbc61f782f09117 0x1352396c4e90e59 0x21fa268c4d10aa2 0x106419844d5884a) (w 0x11144a0487f881a 0x21942ac84aa9283 0x9d422585a70b52 0x1b1c46444ab813e)) (q (w 0x1da63b4867490cb 0x1cea464c1250425 0x193a39dc5870872 0xd442d449a18c62) (w 0x268e1a7899886a3 0x127424f839d07e9 0x88c112820e934b 0x1eae3d584c6934f)))) (q (q (q (w 0x13124d4c18d0316 0x9cc2d449ab85c6 0xb8c1ef427389fe 0x15c41dc83ea935b) (w 0x26c60f38212935f 0x1e8c1e149b3815a 0x178404947a3884a 0xd6c18a49b58b9a)) (q (w 0x43238ec2df0e3a 0x6e41c549b782d6 0x1f0e23287c29373 0x2cc23882990e9d) (w 0x2b405a89b49377 0x15c423d83ea937b 0xe64221849e937f 0xec61ff83b09383))) (q (q (w 0x1fa21ffc24b0b35 0xbb23f4c57305ee 0x11b439849c38c42 0x15741e949c588ce) (w 0xcf424745498a92 0xdfc39849c78922 0x175c2fb812c9393 0x272e14689508bef)) (q (w 0x17724e6c9690661 0x175c2f849cf8b9a 0xe5c29549d18216 0x176419849d389fa) (w 0x1fe40f5800e93ab 0x14fc26349d78406 0x1c224ecc1250426 0x13b429649db84f6)))))))) (q (q (q (q (q (q (q (w 0x4a414b877c93bb 0xd461a7835093bf 0x16942d48587089d 0x265e4cb87bc93c3) (w 0x15362af854d0ff5 0x10ae2fd86370855 0x7cc0fa801513a1 0xdac28883008ff7)) (q (w 0xb944b4862c93c7 0x1dc4da49e585c6 0x116c22a862693cf 0x27ae0c6850e93d3) (w 0x27b6214808f0f95 0x27523ebc2470fad 0x47426749ef8582 0x27ce20d83c493e3))) (q (q (w 0x133a4fac0830595 0x11426649f789c2 0x187c17649f9899e 0x18ac31349fb8c4e) (w 0x27fe22988c693fb 0x83a25fc4bf041d 0x4940a54a01824a 0x28060ef8a009407)) (q (w 0x2a41ea4a0584f6 0x82c23587ea940f 0x15bc2e04a098b6e 0x270e2ec89c29417) (w 0x12b2506c02705b5 0xf724b3c4af12ce 0x3a43b24a0f815a 0x1ee63dc820e9423)))) (q (q (q (w 0x10f42b283b311c9 0x1fb617187ec9427 0x1fd2028c9cf00a1 0x165a3fac2eb016a) (w 0x83a4e7c5790826 0xc02429c12510a6 0x15dc2cc4a15808a 0x286614385ba942f)) (q (w 0x1faa50dc2490eed 0x40c0fc4a1d881e 0x288601f8300943f 0x7ca511c0250235) (w 0x142c2da4a2583c2 0x104c4424a2788c2 0x28ae2ea864c9453 0x21ea1c5c6050715))) (q (q (w 0x7bc10e46058502 0x126e1cf849a90f7 0x28b62fe81230ba1 0x28be2bd82410b31) (w 0x5b43984a318e62 0x28d620c84929467 0x17d251bc0350bb1 0x180251cc12d0bf2)) (q (w 0x1e8a51dc28b0502 0x11144804a3d874e 0x1f3e04e87ce947f 0x131a520c3a30a61) (w 0xd743984a438a6e 0x291e09289b2948b 0x191a524c1231369 0x1c1e22f80b30e0e))))) (q (q (q (q (w 0x1fd237ac0b30de9 0x4f40f94a4b8256 0x1e0209ec2ab0efa 0x106c2cd4a4d81d6) (w 0x294604885d0949f 0xbb401780350295 0x52c015895c94a7 0x150a175c12705d6)) (q (w 0xd8444f4a5587fa 0x296623683db14af 0x188e31186390859 0xf6a52dc32f0859) (w 0x15e42cd435986b2 0xd40a44a5d8826 0x298631b842c94bf 0x298e2d585750b69))) (q (q (w 0x264a532c9410dc5 0x1cc44c9c64d0af6 0x1662533c4130bf6 0x299c5304a698af6) (w 0x161434a4a618bf6 0x29ae39788f504ea 0x5222c1c5830a85 0x17c40928a03136e)) (q (w 0x1a52536c5d71386 0x52a532c6e914ca 0x172a537c149136e 0x1832538c0130612) (w 0xcc2306c25702c2 0x119c2368577147a 0xfd41c6833694e7 0x127c24e85030b0e)))) (q (q (q (w 0x28fc13785630b4e 0x19fa1c6c0fd088a 0x19ec340866d0e9a 0xe74191474d8ce2) (w 0x13dc4034a3f89ce 0xcc405685d8900f 0x29de23b833694eb 0x29e635788f70d61)) (q (w 0x104c398823d14c1 0x29a611e8a6894c3 0xb8c09287750b95 0xb7c4ea477594e2) (w 0x89c2a14a7b858a 0x19fc460868094fb 0x109c4ea48c18ce2 0x21d253fc08d082a))) (q (q (w 0x540a648758022 0xb041984a818022 0x6ce0d985fc9507 0x2102542c245125d) (w 0x5bc0a648418afe 0x2a2608382ca950f 0x142545c4f70a61 0x41425b406f80de)) (q (w 0x88c2dc44b783be 0x12a44b04a8d8afe 0xb1a547c4e10a22 0x18e42fd861705be) (w 0x185e1a0842d0c6e 0x18e616f82e313f9 0x1e0c30982e9094d 0x164c2a18639058e)))))) (q (q (q (q (q (w 0x160a253c3410c2e 0x160e16f86390c4a 0x27f621284130c4d 0x1c5a0d9c1b90365) (w 0x13ac25841b98ac6 0x9045124a9189ee 0x9fc14485fc944b 0x296e1958a5a84ff)) (q (w 0x2952037c06f0295 0xf1c1a08a7b0c6a 0xb8c1d381df078a 0x1df409f831694ab) (w 0xf1c1a085ca9527 0x89c3204a95878a 0x20340dc4a9787fa 0x24454441b98cfe))) (q (q (w 0xcf41158a929513 0xf041fe842d0c82 0x52a115c08f0c76 0x25c408f877d0316) (w 0xc2416083310b02 0xe9c082822b0786 0x532115c2df03be 0x95c1e1816d0612)) (q (w 0x8ac0f98227152e 0x89e04781df074e 0x27f42bc8a830785 0x77c4f28543044e) (w 0x89e16f860b074e 0x269c1078229019d 0x14403681b303ca 0xd144e18a6d024a)))) (q (q (q (w 0x17441e085cb0656 0x1b629d859680a3 0x7d2067c8f70d79 0x29ec0f1858314fa) (w 0x78e17283a70c72 0x1cbc11c8a1f0f89 0xb9453d422989ee 0x8bc399422b8582)) (q (w 0x5f42a888150ece 0x158c2758a91095a 0xb7e2c287fd09ee 0xcc41ef80b112d1) (w 0x2241d382c10456 0x297a195c46f08d2 0x2c605883df005e 0x5fa1c6c38d0cd9))) (q (q (w 0x93c0fc40218042 0xe3433d417f820a 0xf7c05685cc871b 0xd0421686170c6e) (w 0x1f6056807c87fb 0x150c1b284cb0c69 0x18fc52a8331023e 0x2a542ec84b712e2)) (q (w 0x31403e80070bae 0x23844ba8a89047e 0xf1c1a081df03ea 0xb2c08283a7078a) (w 0x78c05683de800f 0x11744f487830ba2 0xd0400383fd08b6 0x2a241e283c711c2))))) (q (q (q (q (w 0x1e1d381df12ea 0x84c0f1c1251385 0x2cc237832b07be 0xcae04481df074e) (w 0xf7c109822703c5 0x25a40ef83a70166 0x296c23880890ba2 0x23c308832b0786)) (q (w 0x231c00389690c76 0xe9c0ef89751512 0x78e2888a0a800f 0x1e463845f000d) (w 0xb1c265813f0629 0x27da113c61b0c5a 0xff62b784a90a22 0x10b621281b114cd))) (q (q (w 0x160615580df0561 0x1764113442d885a 0x29d4056835b06ca 0x164c253854307be) (w 0x23840fa841b084a 0x203c1e283c70596 0xe9c0ef89751512 0x129e09284ca844f)) (q (w 0x2242e8846f13f9 0xe9c0ef8975044e 0xcac1e1460b9512 0x1c46382270c16) (w 0xe9c0ef89751512 0x89e4d2867a800f 0x17c205cc0b900f9 0xc5453782c70c32)))) (q (q (q (w 0xd6c1ef802b0062 0xf7a195c00106be 0xb940248a6f0062 0xcac31287830be2) (w 0x11bc4ea82e58002 0x155c256432b88d2 0x182e0438a7e8be3 0x4940f38a7b13f5)) (q (w 0x11bc3dd864707be 0x2e230bc3a70166 0x150a05cc32b03ce 0x48c30b45b18b62) (w 0xf1c1a088e10f76 0xbb230bc3a7078a 0x187400182c50eea 0xb9431185ff0172))) (q (q (w 0x2384059846f07be 0xe9c1e283c70682 0x2e627084ac8007 0x16c42ffc0ad1051) (w 0x8341ef45b183ce 0xb14009814905da 0x16c42a185d90032 0x83623683a70c6a)) (q (w 0x176400c80130291 0xff435645b19366 0x8ac4e146378d62 0x23dc5324639802e) (w 0x18e41e1840b0c16 0x47409181250c6e 0xf7c14287bb0bfe 0x19ca305c3a70166))))))) (q (q (q (q (q (q (w 0x11a430586379182 0x182e001847108de 0x47409283fd0dc9 0x182e305867e8c77) (w 0x48c31fc02f14dd 0x48c31f83de8e67 0x18fe2f585cf016a 0x33606680c90559)) (q (w 0x182a414c11d07f9 0x2e24b8c8c7000e 0x5ac0e040b98952 0x7942f688550366) (w 0x25d4058873314a6 0x18fc30e86390456 0x25c20d9c017074e 0x21d4049463f8b22))) (q (q (w 0x117c31f47339366 0xcec249463f918e 0x26d42ec80f70662 0xff435d4855802e) (w 0x205c2b7867c934b 0x1e42a188178d02 0x1f4419586351387 0x1c238801708a6)) (q (w 0x27561d380b3118e 0x187440b86330a85 0x6cc002807905da 0x11a4237847108a6) (w 0xf7c46389d50582 0x1600383a70166 0xc5a0d9c57b0c11 0xbb60088a811372)))) (q (q (q (w 0x180417689c30125 0x48c08f89fb0366 0x178c315862f0e66 0x10944fe87d10bf6) (w 0x11bc30583df0852 0x114c00380b308e2 0x141e183fb0dea 0x26da002c8c7074e)) (q (w 0x179405882eb0bde 0x1c1d38093136a 0x394028806e8163 0xf7c19d834501be) (w 0x2cc1958215135a 0x21d44da88c7074e 0x4944d987f5000e 0x21d44da84290786))) (q (q (w 0xe9c09289b30fea 0x1bd43058005000e 0x2692002c007118e 0xcc42d8811d024a) (w 0x109417286bf08de 0xf1c31f86bd078a 0x231c003800511c2 0x4941064051874e)) (q (w 0x27f431285b10c3e 0x144236857714e6 0xf1c470842505ca 0x231c1d386bd078a) (w 0x146002863f000e 0xb94115877513f5 0x1be00388c7074e 0x19ec33680fd044d))))) (q (q (q (q (w 0x231c22983d7077e 0x102c3f1899100a2 0x14600283a7078a 0x231c028845f0005) (w 0x2c2001c005000e 0x48c42a4005948e 0x1602028c5ff042a 0x18d2058c42d036e)) (q (w 0x4342a181470982 0x8f412585931102 0x27f431285ed0162 0x279c03c83df06be) (w 0xc00383a7136a 0x2c621288c707f6 0x6c40db846f14c1 0x207c00140e59502))) (q (q (w 0x1eec2ff8a48841b 0xe9c1e18017050a 0x8ae1068003000e 0xc05881230f75) (w 0x1094072822b041a 0xc463820d0456 0xc46386170dea 0x21c17288548163)) (q (w 0x124c1e283c30676 0x1c1d380f7083a 0x25c4463845508b6 0x160a072c0030162) (w 0x11743c1806f00f2 0x26f4028827d07be 0xf141e180e5002e 0x231c22a845b074e)))) (q (q (q (w 0xc058800712e2 0x138c28889608007 0x12a400182c10d92 0x141ef86e505ba) (w 0xf141e18017137a 0x11743748007074e 0x2c431f88c712e2 0x18ec374400381ca)) (q (w 0xf1c17285b0800b 0x21fc2f380050e66 0x115407280030832 0x2c44b8845b08ba) (w 0x1c46383a70c7e 0x162ea82548007 0x19ba003c28f0e61 0x10cc19b40518006))) (q (q (w 0x19ec11389c10a2e 0x2c60ef897480df 0x99414e40e592d2 0x81c2a6859c841b) (w 0x2414089856b0472 0xe9c1e182bf042e 0x1c3433f808300a2 0x95627d829c8457)) (q (w 0x75c27685c50a5a 0x19b433d80fd00de 0xf5c1df8671011e 0x1a0422f805108a6) (w 0x1fea037c70d0456 0x13ec258422b92e6 0x19ca172c4ed0222 0x23c460406f80de)))))) (q (q (q (q (q (w 0xf142c883bf071a 0x114c1d383d708be 0x111438b406f80de 0x1be037867285d7) (w 0x392176c5450e55 0x237c30040e5874e 0x2240ef822a8657 0xcaa115c2490162)) (q (w 0x62c156432b90b6 0x7ca195c32b0562 0x1c7416343458a76 0x177419580f3009e) (w 0x17642e685d70c36 0x13e4de80b5049a 0xd42ea82830429 0xd604989b50bc2))) (q (q (w 0xa0c26086030c59 0x1e42ff89b30a86 0x17fc51b83de80f3 0xcc414280b30f76) (w 0x28f429d86468127 0xf7c03b804e8657 0x5c037800306be 0x13e38683a70786)) (q (w 0x26f41ef80790069 0x100452e83ff049a 0x5c0f7804f0126 0x216c38683a70786) (w 0xd6037832b00de 0x19fa027c4e51259 0x8ac1e24035806a 0xd40018671074e)))) (q (q (q (w 0x5ac155407980de 0x4b2049c1f30ff6 0x914300412d8982 0x1844357422b8476) (w 0xd6037803500f2 0x1e627684f70961 0x1e2195c503066d 0xe9c08983c3057e)) (q (w 0x1bb201ac051006a 0x23c33840518472 0x1c24338438d8cda 0xd60378035050a) (w 0x1cc2037c5090b89 0xab40da81bb047a 0x19cc3338285055e 0x89c07380fd01f6))) (q (q (w 0x114c1eb83bf0cf6 0xfec212846f0816 0x6ee33f866d006a 0xd40dd84290cfd) (w 0x164422f874c8377 0x19cc0288716844f 0x6ec2b38719044e 0x14622f80350816)) (q (w 0x13e2b58113009d 0x19c20ddc0ed0ccd 0x944003405180a2 0x394384865d052a) (w 0xfec02884250662 0x59a003c46f006a 0x56c113c1c5039e 0x117c33d43ff89e2))))) (q (q (q (q (w 0x17d409685428803 0x22407285cf0c82 0xa3c1a083c70122 0x188c10983df052a) (w 0x1c23780b30e12 0x121401a83fb0006 0x77c1d380b10802 0x1f44e8400780a2)) (q (w 0xf1c00c80c5049e 0x1c04782cb03ea 0xe9c02880b103be 0x231c34080350006) (w 0x1e1b985be8007 0x1dc201ac439066d 0x169429a8051833e 0x159c27e839713a6))) (q (q (w 0x3160be85a880fb 0x14ca096c5790805 0x1a52200c39d09e2 0x257c2004403883a) (w 0x2772216c1d709e2 0xb144f744558e2a 0xe4dd800288b7 0x204a234c17303e5)) (q (w 0x27ac155446f9476 0xe4424f44c18b6e 0x13dc2b185f08a9b 0xc422c0c8f509da) (w 0x4443ad433d867a 0x164e28a84ce8b07 0x7142d8c51b0a61 0xc422e7c7710b42)))) (q (q (q (w 0x13b425745dd867e 0x14140b345e389ee 0x12bc013898c8bcb 0x110c19b40278966) (w 0x17be0c985b68bcf 0x60a2fac1a904ed 0x173a0c1c7670352 0x7143fb45cf8722)) (q (w 0xb3425846098a32 0x146422a460b89f2 0x16441318277044e 0x10c4220833688ab) (w 0x187628484d08c2f 0x1d82311c0190e95 0xb4264462d88be 0x104c398402d8626))) (q (q (w 0x28ac27a462f884a 0x9fe484827e8c6b 0x128a1acc3590915 0xe5c29a463f8732) (w 0x11c16e83248c83 0x1c26214866c8d5f 0xc4230ec2dd0c39 0x155c2f1470d86fa)) (q (w 0x24ca38ac56311ea 0x98e1318277044e 0x98c4458227128d 0xcda38cc4ed09ee) (w 0x1cae1c8871d8732 0x9e647a82790b0e 0x1832399c1df0fad 0x23c34a474b82e2))))))))) (q (q (q (q (q (q (q (q (w 0xd622680348e9b 0x1cf225bc107096d 0xe1c402473d833a 0x1dd6483829c8ec3) (w 0xddc41147d18b86 0xa723f1c5850b82 0x144c29547f589fe 0x205e0cd84d0900b)) (q (w 0x215616981190965 0x2034202832b0e4d 0x26143f1851f0372 0x158c483829d1046) (w 0x19f438986810ade 0x25a431041b98b22 0xd661d383c506b2 0xb3419b838f0a69))) (q (q (w 0x188625685871126 0x1ed2411c88b1125 0x155c31047b58ac6 0x13dc2b187fd1116) (w 0x203428f89848c43 0x147c26748c18eea 0x18e61b0863891c3 0x231e1eb87c3118d)) (q (w 0xc26b86210ce9 0x20340e18366920b 0x1c4c12e866f0d02 0xc26d84d7120a) (w 0x155c3b643678372 0x13dc39787fd0816 0x1364001476d8ac6 0x21ea0dcc1b906ce)))) (q (q (q (w 0x13ac31043678276 0x201e1ce88068c43 0x8a2482c6210d95 0x145440649078816) (w 0x144c19b49098a5a 0x1ff42968587125b 0x12b40be817706a2 0x13dc25484af12ce)) (q (w 0x4ec26d86bb0ac6 0x98c01a494789ae 0x98c3c3868684c7 0x33c27b87fd0816) (w 0x1a9c26b8591074e 0x1afc2c289470d2e 0x98e0dc80030e26 0x15bc0b387a911c1))) (q (q (w 0x1dee166877a8f0f 0xcdc28a838f0a55 0x1ff4445858702ce 0xc6440b48e189ee) (w 0x1dc428a852b0a5a 0x260425682cd11c2 0x136c35986bb0952 0x13dc2b384d709ba)) (q (w 0x214418f83fe902f 0x714359852d0a6a 0x1aec3b8826109b2 0x12bc2ab84a90ffa) (w 0x205c34b811300f2 0x6e400184d709ee 0xf0a0dcc2630ace 0x2fc20442638816))))) (q (q (q (q (w 0x23ba05fc54b0a8e 0x66c296431f8a26 0x102628d852a87ff 0x12ba0d2c1a507fd) (w 0x16aa1ffc96702ee 0x1872428c5870872 0xa043f5461d823a 0x235a470c5b90b6a)) (q (w 0x175c11548d789c2 0x17962c485e48457 0x1136281844d0b45 0x140e2d1855712cd) (w 0x16a2477c4b703e5 0x9dc2d3c5a70bca 0x1414062875a8bcb 0x141622285e4818b))) (q (q (w 0xbaa2f2c10503e5 0xfc43f442eb8ac6 0x1fa623f89ae8eb7 0x182a4afc3ed1425) (w 0x15ac255460b89d6 0x178e2b185e28957 0xc7a42ac56b10a9 0x158c226431f89ce)) (q (w 0x25c626d8a02889b 0x26a2282c5630a09 0x205c4a349858252 0x251e0178a70902f) (w 0x11524c6c25313d9 0x17c42d5445584ea 0x1dc22f8c40b057e 0xe641a8852b0a2a)))) (q (q (q (w 0x235c256811905b6 0x13dc2b384e10952 0x146028852a934b 0x172a4d4c7130d01) (w 0x6841fe45cb8676 0x17124d9c987135f 0x14b4227819d080a 0x23d427b84eb00fa)) (q (w 0x1ff43b885191286 0x1d34358407d8b0a 0x1d142f883c4889f 0x17c600184d7074e) (w 0x1d3634f84db0dbd 0x19bc4a1c4db0cf9 0x1a9426d86e6936f 0x106420689fa9373))) (q (q (w 0xe9c1ee803306b2 0x1ee430e85ba86b3 0x1d12206c45d0ef2 0x1dec19b8851089e) (w 0x1a9426e86cb063e 0x259c0be84ad057e 0x235c254800309ae 0x1e82227c56309ee)) (q (w 0x11743bc8a6306c2 0x16ac2ba81b9074e 0xc7c3bd83368f43 0xcda3bdc4a90ac6) (w 0xc7e2a78587063e 0x13dc2b182630b55 0xc641a482da937b 0x4d43c8852f0633)))))) (q (q (q (q (q (w 0x59c28a8593099a 0x7f44de854f0b12 0xafc01482191302 0xefc25488d7095a) (w 0x6e415284d7074e 0x7f627b85630006 0xe743b885190a55 0x13dc2c2807d0ffa)) (q (w 0x26f431c85f080fb 0x9d42be85bb0aea 0x1a441438729015a 0xcc45b84f70ac6) (w 0x6e422e83dd0ef2 0x12ec50c4639874e 0x11743bc86398c72 0x22de0dc8003074e))) (q (q (w 0xe7440380510ed9 0x1f44dc88b70e9a 0x13dc0fe88650432 0xa9426b83a7077e) (w 0x1032028c0030372 0x198c22741fd850e 0x158c00184d707fe 0x26f210cc4a909ee)) (q (w 0x259c10c817d0a9e 0x12b415f88d7074e 0x135c27b85630952 0x153c2c942198006) (w 0x1dc420581a511ea 0x12b415f876d0786 0x69627b85630952 0x8621ffc4dd0d89)))) (q (q (q (w 0xc26b83a7034a 0x1dc01985ca881b 0x114c1ee83db0916 0xf0c00b82bf05be) (w 0xc1c47b840b078a 0x1034432874d1372 0xffa03bc003074e 0x153c2c3869f0ef6)) (q (w 0x5a40be89bd0f42 0xf0c20588d70972 0x158c25484ad057e 0xe9c00184d709ee) (w 0x135c0fe42df80ee 0x7f60dc83a70006 0x9d442882ed0ef5 0x7f414380cd0d1e))) (q (q (w 0x1d1404183c300a2 0x259c03b84ad057e 0x13dc2b184a905be 0xe9c00184d70372) (w 0x7f41ff869e80a3 0x14603b800300a2 0xd8425d83590d59 0xc1c50c80cd8006)) (q (w 0x1d3422e877910ca 0x6e403b800300a2 0x11743bc8639074e 0xe9c03b80510e9a) (w 0xcda028c1b90006 0x14ac21884410a2e 0x21944dc839d11ee 0x24b203bc4f709ae))))) (q (q (q (q (w 0xc7c29585a30862 0x12b44d282cd073a 0xefc03b84a90432 0x13dc2b1800309ae) (w 0x5f44b3407780a2 0x24ba0bec4a911ae 0x5f44328807035e 0x8e427b856309ae)) (q (w 0xe74492880683fb 0x7f40d2877110ca 0x13dc02880770eda 0xc0dc84d7074e) (w 0x89c3c6878680a3 0x137c072864a80ef 0x102c47b88c681cb 0x19920d2c3a70786))) (q (q (w 0x158c46b83fd029e 0x69437141fd89ee 0x13dc25484ad057e 0x7f400184d70ac6) (w 0x1cb20fec71300a2 0x201210cc4f7088a 0x110416d8337073a 0x7f410c82790862)) (q (w 0x12a446b84ad022a 0xa9400184d7077e 0x13dc2b180510372 0x178c08181f283fb) (w 0x9d630881b88433 0xac40d787970a69 0x8e434280f704f3 0x1aac39384550816)))) (q (q (q (w 0x164413a86b114f2 0x158c00184d70372 0x33213ac05109ee 0xa3446a85bb0616) (w 0xc1d3845d0ef2 0x40c03c40cd8372 0xf1c11c82bf03f2 0x158c02883a70be2)) (q (w 0x12ec1ed42df89ee 0xa3423885bb05db 0xc1d380cd0dbe 0x33613a81fd0372) (w 0x86419b855110f9 0x77c21884410472 0x158c37388f70e4e 0x1ccc34a421989ee))) (q (q (w 0x1b2c40381c50a0a 0x3340dc821909b2 0x7f6001805103fa 0x11141c6883f11ed) (w 0x3341d381fd11ee 0x77c0588092819b 0x2243b68239050e 0x6e41d380cd05be)) (q (w 0x14409d800309ae 0x69433d40cd8ce2 0x3340898079057e 0x20d40b3407980a2) (w 0xcda0d2c5670ee2 0x11042ab87fd0b9e 0x44c38a85e30862 0x14602880cd00f2))))))) (q (q (q (q (q (q (w 0x1c5a03cc44b1201 0x941e640cd9182 0xcda0dcc2d90f6e 0x171a0fec435088e) (w 0xaf210cc4a909c6 0x59a13ac2b70e7a 0x187438f42df833a 0x7e40b582b08617)) (q (w 0x1f8c0fe431f848a 0x23b2066c9db019a 0xb5419b435981f6 0x9bc07e827487ff) (w 0x2f605e833684eb 0x2562e685e10129 0x1a021d7c3af141d 0x218a206c6710cb6))) (q (q (w 0x113e4e384911056 0x1df222ac54103e5 0x1cc225dc297023e 0x159406644218842) (w 0x3362b780510cee 0x77c06686470ce5 0x10362068671019b 0x196205ac0b51079)) (q (w 0x158c46b45cb8c06 0x13ac4aa87528b9b 0x173e2b284f7059e 0x159421a83b50795) (w 0x178e3ba87e28bc3 0x117c2f8c0b307c1 0x18e609289588c3b 0x10d42d0894f066d)))) (q (q (q (w 0x154c32e8083079e 0x203414e8519132e 0x75c49e823904da 0x19ba325c70b0aca) (w 0x117c059864b0c72 0x77c46446398cfa 0x1c9c3fa82b48c97 0x18e631c86728cb3)) (q (w 0x102c2d088d90919 0x16844a78482891b 0x23dc241c5c5086a 0x33431c465b8a32) (w 0x13dc270817c819b 0x19ac1c985308cc7 0x1a164a483d28cd7 0x120c2998553063a))) (q (q (w 0x203414e8519132e 0x8e4242856507ae 0xf5c32d431d84da 0x70c14e880d090a) (w 0x16143fe826d04ba 0x154c19086848387 0x14644cb831d0906 0x974406829d1126)) (q (w 0x15941eb823904da 0x76c080431d890a 0xa7410e8659056e 0x159418e872709fe) (w 0xf5c1fb88db03de 0x196a0e1c1c3090a 0x974406829d1126 0x1ff41eb848504da))))) (q (q (q (q (w 0x1bf4482421d8b0a 0x59a15bc2690166 0x14b44c0831d8a2a 0x12a427088231116) (w 0x9a415b86e709ee 0x1bf435942b78d62 0x2cc1b6852b09d6 0x10d419b84f70a32)) (q (w 0x67424643218e16 0x117c2c880cf0642 0x1464255868701d6 0x1aea067c6a70ee2) (w 0x1a9c3b880cf1366 0x265a067c5850ffa 0x24f40cec26d053a 0xdb62ab87fc8643))) (q (q (w 0x23d42c0858707fd 0xf4c041822887ef 0xddc29842298aca 0x12361c8854d0907) (w 0x12d625a8a2307a5 0x97440688930b61 0x160623b88f284bb 0x16c621e88f70d01)) (q (w 0x59a2d3c80d0b4d 0x16242c182271266 0xfdc27684f70aae 0x1f821fbc43d11ea) (w 0x1fc05145839316 0xcac49a89568cb3 0x196e21e856507fe 0x2cc32385411359)))) (q (q (q (w 0x69613981a48c8f 0xada139c6251101 0x33a15bc3d70f86 0x1d3a067c1ef043a) (w 0x1a92342c2990166 0x1c3234fc697043a 0x1a64352c25d05c6 0xafc16783ff09ae)) (q (w 0x198c25a85030d42 0x15642c3826d04d2 0x159447a872f0aae 0x102c473469989ee) (w 0x1a0c34f845d0d32 0x1a0e27b869700f2 0xb3c1ff86a50d95 0x12d437389b9057e))) (q (q (w 0x161c13682690cc6 0x23d439785570ab2 0x1442c8871b11ee 0x23f234bc4f70aca) (w 0x19ca34cc6970816 0x198c31c81c38386 0x18e627b85650e4e 0x18e434fc0eb0d29)) (q (w 0x18e634c86970896 0x18e4353821d0d61 0x33c15b86be843b 0x23ba067c21d03de) (w 0x77c05a83af0522 0x16e43978239043b 0x33c22e88f50aea 0x1aa4330870c856f)))))) (q (q (q (q (q (w 0x224c27582bf0a62 0x9b43318503096a 0x1cbc27b856504d2 0x23d42c485590aae) (w 0x16d428482b70ce6 0x33c22e88f50aea 0x2d443384b6856f 0x77c1d7821d03e6)) (q (w 0x14c205ac45d0472 0x15d42da85091046 0x13dc05a821d8ffa 0xcda05ac67308ba) (w 0x10d427b821d04ba 0x122c1be8673088e 0x33c22e82b70816 0x9b41348966843b))) (q (q (w 0x13dc47a872f0aae 0x122c1be80b484bb 0x1ab205ac40b08ba 0x5f627b826902fa) (w 0x219419b85130a59 0x2d40be86211046 0x205c12e8435088e 0x33c10e84d709b6)) (q (w 0x2d627b85650d06 0xf5c34d869d0e51 0x4fc22a40cf8aea 0xc4c3e187ed0dde) (w 0xf5c37386cb05c6 0xb3c43280cf1396 0x7bc3318229057e 0x23dc2b280510b22)))) (q (q (q (w 0x1cbc11c88f50ab2 0x1f140ff83d2819f 0x6f4335413f8aca 0xffc28d82b1035e) (w 0x69453580f7027e 0x13dc2c8869b0d62 0x23d42c3855911ee 0x1f7207bc72f0472)) (q (w 0x33c07b88f50aea 0x102c31640cf80a2 0x2d633d80b5019e 0x59a067ca050dbd) (w 0x117434240f78396 0x19b407a8666827f 0x5f62ba872881eb 0x6962da81970a1d))) (q (q (w 0x27ea0e5c5390df2 0xce1ed83dd0066 0x32e06580c90cb9 0xc5418880130591) (w 0x87600a810a83ff 0x164431b81c30199 0x1a02066c7070b5e 0xc92066c0cd027e)) (q (w 0x171a09fc4ef059e 0x103433e41c389de 0x102c11c82788453 0x161427b88f70ffa) (w 0x1ab426c86a884bb 0x19f426c867484db 0x2d44dd85b084f3 0xca401d8322816b))))) (q (q (q (q (w 0xc5641989ac856f 0xf4e1c78397066d 0x19ea1edc0fb0935 0x2d605a83f7019a) (w 0x1ffc380819f02b5 0x7a400787a902ce 0xf8a066c55503d6 0x13120cfc47b07e2)) (q (w 0xfb41f143dd89b6 0x144c40843f78766 0x111e2a583e2881b 0xf1222ac3ff0795) (w 0x3c4375449b8ebe 0x12de08f8a2c896b 0x252262c4f31165 0x174431389fd082e))) (q (q (w 0x2ee05d822c812b 0x133220bc34309e9 0x23d2277c4cf0bb6 0xc02281c5870862) (w 0xdcc298450f8086 0xfc423c88b88a27 0x16462b887668aab 0x111a2d8c36b066d)) (q (w 0x15c40cf44478a8a 0x2de00480b6833f 0x176e28e82fb12c1 0x18b6125823d1389) (w 0x454259801f02b5 0x2a3c02283fc8c6f 0x179612885e48c73 0x198608c88030f6d)))) (q (q (q (w 0x198e2b58897079d 0x1ce2335c40f0661 0x1ada341c56d013e 0x119c37746858006) (w 0x13142584697875a 0x7e40fa81030a76 0x2d436744c58492 0x1c0c0cf469980a2)) (q (w 0x114c3f6469b88f6 0x1a7626585090b8a 0xcf22e6c4f70b99 0xd1c215433d8682) (w 0x10ae23d85908683 0x6fa350c4431241 0x22452841bf8c0e 0x4ac17384ca8c0f))) (q (q (w 0x1a961d583c48997 0x37c24946a78112 0xdac18040df8916 0x1aae3d883c48d53) (w 0x1a0a356c4630915 0x15b41e54683887e 0x163403b89608d8b 0x144427485570b16)) (q (w 0x14e41ef407791e6 0xe0c20f849287bf 0x103617d840c89d3 0x1b9e3a982cf11fd) (w 0xdce1b9837707c9 0xdde2b982fb0fcd 0x18fa375c56d1139 0x5bc158463f8876)))))))) (q (q (q (q (q (q (q (w 0x204069470182ea 0x101c060408180fe 0xedc37540c181ae 0x1c364b185328dd7) (w 0x124c247835b0711 0xf1415f89068e2b 0xbdc51f4717878e 0x1c6e21b83ce85ef)) (q (w 0x1c7e20d84d50925 0x1142320c5010c81 0xcda393c333066a 0x6ac0354729885e) (w 0x1cb600480a28357 0x1caa39cc0f91131 0x1cf624e84a308ea 0x10062008509113d))) (q (q (w 0x1cf43f9863f0e51 0x96c15c463f87da 0x1d360f284b68e7b 0x133426780450f21) (w 0x13ac1cb88be8e9f 0x72440688228ebf 0xbc439287288ecf 0xfb41d9856906d2)) (q (w 0x10362b9840c86d3 0xc02392c4f90171 0x2862394c8af1272 0xde40d5476d88ca) (w 0x70e08a81c28357 0xde6547863905fd 0x15041d584b70425 0xdac38185ac8eeb)))) (q (q (q (w 0x22f42ce45ad86de 0x1e1e30a81fe8ef7 0x239a2f1c5710bc5 0x15c43e8478d88ca) (w 0x145c24085908f23 0xb1400a83c68b23 0x1384206410d821a 0x6960d285b8881b)) (q (w 0x16d41b0c3610621 0x122a3cbc46106fe 0x23a2230c46106fe 0x15c444347a18846) (w 0x1f0e04c88c48f53 0x4fe02a82f5027d 0x1cb23e2c4590e61 0x5b4157472d801a))) (q (q (w 0x15a416c886e8fa3 0x16140c185c285b3 0x1f761bf88ac8307 0xb7a3f0c5650305) (w 0xd4c16d47e3846a 0x163411340238046 0xb7a113c5330b7e 0x223a0bcc22f02f2)) (q (w 0x163a16fc2ff06e2 0x15ac46942ff877a 0x15ac08b896e86a7 0xef6028867886e3) (w 0x1f6c35e458f8cee 0x12b231ec1f30c7a 0xd523edc56907fe 0x10dc39640218042))))) (q (q (q (q (w 0xd561da83d10796 0x4b61d484130259 0x6341b283fb0ec5 0xd1c15585b90b6e) (w 0x92438885771166 0x10bc21d833687a3 0x62c19f87308b73 0x216c15882ad0b3a)) (q (w 0x268c2e6418b91be 0x1d623b1c4f70172 0xd1c35147598a76 0x15dc38885990982) (w 0xd942bb859b07f6 0x238a260c8130416 0x103c4e446a38ad2 0x1f9e4e3848f0922))) (q (q (w 0x175c39a82c30bb9 0x14343f58601067a 0xaac0b785988587 0x12fc0d9416f8496) (w 0x119c16183d903ca 0xb8c10585ff062a 0xeb416141b39496 0xa442d983af0dde)) (q (w 0x6ce1718a4b0366 0xcf439a833f1311 0xc560cb889e8587 0x68c09b43ad8416) (w 0x4de268837b007a 0x19820d1c56d0e6d 0xfc417b43af8142 0xf6624085ac85ef)))) (q (q (q (w 0x1f213ac44504e9 0xe74430407d89d6 0x12fe028867e88cf 0x1d3a2d6c08f0cb9) (w 0x1a0428888610ade 0xafc49182068b67 0x82411c8a168bbb 0x16cc33f87450106)) (q (w 0xafc06684f30bba 0x13c1a9885511ae 0x135c028856b0226 0x13e254839d0006) (w 0x19fc33885771225 0x18cc066c3a700a2 0x12e409d84df0c92 0x16ce0018307009e))) (q (q (w 0x1a0403b88f114ed 0x135c254860b0b66 0x33434040778006 0x21840a783fc819b) (w 0xe7426b8077019a 0x4ec26f86490c66 0x13c25c83070006 0x1de27d88dc809f)) (q (w 0x8627c80210c15 0x2212066c2cd0e49 0x104c52e89cf114e 0x4da196c3a7065a) (w 0x24b419b82f313fe 0x13c1ce800309ae 0x133c0cd84ee826f 0x203c34a44df8a5e)))))) (q (q (q (q (q (w 0x137c28886e90d62 0x15142b580210886 0x4dc16684f9019a 0xc26b83a700a2) (w 0x1c4c02784a9073a 0x13e2c585808043 0x8638980210d02 0x245209bc9bb0d01)) (q (w 0x96433845818866 0x14d427d880f02ce 0x136c337860903ae 0x135c2c0867d0cda) (w 0x257212cc477073a 0xc05987bb097a 0x4dc12c86730cfa 0x19fc00183a70042))) (q (q (w 0x18b44c9413780a2 0x11bc28685fb0fd6 0xbb444f42598c4a 0x19c450d867285db) (w 0x182c089810303ae 0x1a044a2833688df 0xc26b875f08ef 0x3b415744bd826e)) (q (w 0x145c23e85c504f6 0x1a0419b86730cce 0x6bc0eb81d908de 0x19bc25f8137097a) (w 0x75c2388400826f 0xa1c0b782588803 0x19bc20086730ee6 0xcb451e8a590cfa)))) (q (q (q (w 0xc1c1d381370aee 0xc4a184bf0042 0x66c26740218042 0x4de2b785570f26) (w 0x1444027872b0f1d 0x7c454425989ae 0x14d41cc82db0012 0x73c27d82e50222)) (q (w 0x135c0b1825910ca 0x17144d7879284b3 0xdea200c51111e6 0x53c48b446f8722) (w 0x53e295853309f2 0x44c338838d0595 0x24c425984330206 0x53c1cc833705b6))) (q (q (w 0x16fc2a2855108de 0x24022803d046a 0x68409c81670f26 0xf62e28703077e) (w 0x77c02884330c79 0x19fc49d8672808b 0x40c089826d03be 0x162c2df88cb029f)) (q (w 0xe441cc833705b6 0x100443284d700a2 0x9644ff85c5053a 0x241df80030042) (w 0xb6c0a784b288df 0x89c27c85450aa2 0x144004846f0a56 0xa74200886509ae))))) (q (q (q (q (w 0x8412c89ff0b8a 0x1a20a7c3bf0006 0xdec29981a703b2 0x14431e40698722) (w 0x11405e41a783be 0x454136800f034e 0xcdc43281030226 0x24c205ec0030042)) (q (w 0xb6c31b87e304c6 0x154405e84b3057e 0xcdc2c585bf0a8a 0x53c181865500d2) (w 0x1714381829d007a 0x219426b83a707ae 0xefc12c89ff0802 0x1a4201ec0030042))) (q (q (w 0x1af2034c68909b2 0xc0348611101e 0x3520a7c3a700a2 0x157401384b30046) (w 0x8d421980bf1262 0x20fc49841a7845e 0x82404180270aba 0x69c0a7826d0ad6)) (q (w 0x145c19b84d7074e 0x8d414e89ff0802 0x14640b38233045e 0x841df8259007a) (w 0x29c06a41a78006 0x53c022835900ce 0x45405e826d001a 0x8bc0d381030226)))) (q (q (q (w 0x59c432829d046a 0x145c19b85190f26 0x9644ff8401007a 0x360018021077e) (w 0x101c022c3f50931 0x19e01083bf07ae 0x10cc165808f00d1 0x12b429280671262)) (q (w 0x44c08a826d05b6 0xcdc43284d70206 0x1514200803d0a2e 0x3440a85530aa2) (w 0x844ff83bf04b2 0x2445440678006 0x12bc16d801f0a4e 0x15142a880671196))) (q (q (w 0x219426b800d102a 0xefc12c89ff0802 0xf428c80210006 0xe641eb8044801b) (w 0x841df89ff001a 0x9b404782ca803f 0x1a425881030226 0x13e400f8443069e)) (q (w 0x27fc2008865001a 0xc26b83bf04b2 0x1fbc340800d8042 0x3438986e8803f) (w 0x1dda006c051003e 0x7e1288a1702e6 0x10343ad82cd066d 0xfec2cd403d85ee))))))) (q (q (q (q (q (q (w 0xe0c51a40458af2 0x1ad400686b680cf 0x29e42b814680d3 0x1fac0cb835d0b95) (w 0x2f6105889f0916 0x53e27182d30965 0x69e11282230421 0x158c27b881b0ff9)) (q (w 0x15c423d8042844b 0x8ce04c8926844f 0x464089831909bd 0x235c2548573099a) (w 0x9662b584e10172 0x2072079c0f31221 0xe54180426388f2 0xccc24c891b07c6))) (q (q (w 0x295a136c5590a9e 0x32438842d386be 0xd6c44f40c7818e 0x3b415640c986ba) (w 0x143c22342f78492 0xc0e21f849c8603 0x1bea189c45b0625 0x226a18cc4db024a)) (q (w 0x10bc3e943338d42 0x9544104359876a 0x1b8212ac1d70cca 0x6b21afc00d0dea) (w 0x138409a84d1007e 0x4d627084ee807f 0xf141d483ab08b5 0xa6438241ad8792)))) (q (q (q (w 0x104c212838a86f7 0xeb622e83ac872b 0xc0207bc1d501ed 0x742e341d58a96) (w 0xf0a00ec55d11fe 0x273a180c41b074e 0xfd6328833109ea 0x1f32200c56911ad)) (q (w 0x141c3ed440780c2 0x11be0118184887f 0x6240c68a430b2d 0x1cc414482af09ea) (w 0x1894327887311be 0x62e0c584928513 0x107c245833f0b2d 0x84c44a84c888e3))) (q (q (w 0x12762a083a50a7a 0x12f600980190299 0xcca26fc0390271 0xdd4510433387e2) (w 0x93c1ae896486eb 0xcec32e86f90b6a 0x1e241e485390752 0xcee20e848b011e)) (q (w 0x138e36b8a4d0d19 0x271c248816d1489 0x1db4424857d1082 0xa3407882af0f82) (w 0x29e08f80a689df 0x14c2283c767100d 0x145c1c885c502f2 0x10c4220833708fa))))) (q (q (q (q (w 0x161447a84f70ffa 0x149e23e854c8a1f 0x15bc28884a90269 0x14ae3d78670826b) (w 0x9a42a6c43d0e5d 0x15e64c386d88aa7 0x19c2216c39d0859 0x1d642db426984d2)) (q (w 0xd4a2d9c287024a 0x8b21a9c4a909c2 0x8b62bf81e50522 0x1b4a2bfc1e70e99) (w 0xf222dac6db06be 0x26140cc45dd882e 0xa5c0c8850d0252 0x64623d87908253))) (q (q (w 0x210a0ccc2410cb9 0x3f418145ff8482 0x18261a188a48607 0x2441e189730b3a) (w 0x106c52787cb0a72 0x64452462d83be 0x18ce16587ad0792 0x18de2b8847f12a5)) (q (w 0x285a17ac2f50645 0x74c320463d84a6 0x19dc01086788c83 0xbce1798a3e8043) (w 0x192625084050945 0x1986346800d0d15 0x199636c800d0da1 0x11c405e80d90259)))) (q (q (q (w 0x11941058a8d091e 0x106c39a81750aee 0x30606080d2817b 0x1e9451840d384d6) (w 0xe244d084f481b3 0x108c345412d867e 0x76c333433f8836 0xe2607380ef0572)) (q (w 0x287234cc6990dad 0xbfc19b46a1883e 0x162c21f833685ff 0x92c301443f8f26) (w 0x19242f384a28d63 0x35e12f80d68947 0x97e028899106bd 0x8221afc2490cb9))) (q (q (w 0x85204dc1eb0136 0x23e22bfc2110afe 0x77c09e451d8a3a 0x71a2f3c249027b) (w 0x1c6a0e3c1d1041a 0xa1c2f341d1876a 0x1a8c0fd85aa841b 0x7ee2c38435076a)) (q (w 0x14635a80510d6d 0xbfa11dc23b1471 0xa1448742ff83da 0x179e12985988b57) (w 0x11a612884690b31 0x151c223800703a9 0x7561338670800f 0x14e404289750ff5)))))) (q (q (q (q (q (w 0x94c4b9859b0cba 0x1ea2133c42303be 0x15d43cc444789f6 0x24fa324c5bf0a62) (w 0xb62369c0f903b6 0x3741ea42d9813a 0x151c4ad40dd81be 0x106c05e87108db3)) (q (w 0x1b6e3918670817b 0x1f1c038803b0d51 0x13ba038c37500c2 0x139c233437588ca) (w 0x13be341867088cf 0x1d22341c09f0ce1 0x24a42e046a98732 0x9243e546f98a32))) (q (q (w 0xcd423f87288e0b 0x7ae0f58670866b 0x35a389c54108d1 0x3ac345409f813e) (w 0x22cc0b5834481af 0xd1612287010562 0x19c2138c2710ce1 0x80c338410f821e)) (q (w 0x81e10386708407 0x19c2102c2050ce1 0x824338426584ca 0x80610086708413) (w 0x19c2051c1ef0145 0x284338456b8ad6 0x159e2b386708143 0x19c22b6c56d0ce1)))) (q (q (q (w 0x7a43384217842e 0x986130867083d3 0x19c2089c1130ce1 0x4643384117822e) (w 0x86e0f7821a8233 0x19c208dc1ef0235 0x1fe4338468b9032 0x1c6e3b886708e03)) (q (w 0x19c2391c8010ce1 0xb44338472590f2 0x1ca63f8867085a3 0x23fa390c7210ce1) (w 0x2504338472b83de 0x1cee39d86708e6f 0x19c2255c4ab0ce1 0x275c3384745912e))) (q (q (w 0xe360f7838c8e93 0x19c204bc0970ce1 0x1f4338474d90aa 0x8a60f7822880fb) (w 0x19c21d7c3af0ce1 0x7bc32c46638cc6 0x1b1636286708cb3 0x19c2375c6eb0ce1)) (q (w 0xdc433841a38346 0xd560f7835486e3 0x19c2396c1ef0e59 0x7bc00e425984b2) (w 0x26e04d8670803b 0x19c20f7c1ef0dcd 0xd4c33845538aa6 0x71e0e3867086a7))))) (q (q (q (q (w 0x19c20fdc1fb0ce1 0x12a40a7409f813e 0xa3c14a8600829f 0x188c0fc46718bae) (w 0xd2425841f98122 0x15821a4c4f90a6a 0x11522b0c58d03d2 0x11561f683b30ad2)) (q (w 0x282211ec23d0d61 0xc2c1f046238aee 0x11fc2df430b92b2 0x822358c5710b16) (w 0x8941a7855b141a 0x9a439787fd0c42 0x130c3ce434f8ad6 0x209c31944c385ba))) (q (q (w 0x1bc25346338f5a 0x34a037c85304f6 0x2bc10940d382ca 0x41454346e78246) (w 0x13e427584ac8e9f 0xd1c27a4759859a 0x7260e482b48eb7 0xf4e27583d30651)) (q (w 0x2444a8827f0eed 0x1ef40bc852c8edb 0x64c0cb877c82f3 0x65e074868c8327) (w 0x28ba334c0ed0cd1 0x11423adc15f0eb6 0x108c3e547718696 0x1044210478984a6)))) (q (q (q (w 0x19ec07a84928823 0xdf41ce83a101eb 0x102c27582cf0646 0xed44fa87528647) (w 0x864066810308a2 0xf5c05a8727060a 0x86624283230ad2 0xcda182c0830f11)) (q (w 0xbc4167883b0bc2 0x19b4182867f05e3 0x86610c86791306 0x19ea182c43d0d31) (w 0x6c02d44218432 0x128400e80ff0ea6 0x13ac16788bb085a 0x1d4a02dc645073a))) (q (q (w 0xb3c02b801b003a 0x16c2628672803b 0xcdc33f808305e6 0x10ec00e800f1256) (w 0xc14210864506b2 0x86419184eb059e 0x15dc27985e680af 0x1c3c2a886e3095a)) (q (w 0xecc1678569109e 0x54c08d405b86d2 0x1144305875f02ee 0x7432c805b080a) (w 0xbc4370898309d6 0x86402b83690d1e 0x260c03f805a82a7 0x1ac431e86e280b7)))))))))) (q (q (q (q (q (w 0x9425884f30a4a 0x1dc4202805b001e 0x1b8434781530652 0x15c4c1836905e2) (w 0x9627582cf0432 0x1543ac864508a1 0x1d4c2e781ef0aba 0x94004872d06aa)) (q (w 0x2627582cf0ad2 0x15741db81b90145 0x15a400483cb079a 0xcda004c4eb059e) (w 0x3c3ac80551232 0x8cc2ae83b50e56 0xb3c2b483cb0f9e 0x4fa012c00909d6))) (q (q (w 0xcdc395800f071e 0x15e27582cf076e 0x16e19b838f05e9 0x15c3a98099001d) (w 0x94224843700b6 0x26616784eb0012 0x10dc04c801d07a5 0x13ac1678009004a)) (q (w 0x16c3a6800e8013 0x6543a981d10aba 0x1bac27585690d06 0x3a00ec2cf0012) (w 0x9616780090dd6 0x16e02d8397056d 0x2663a6855d05a1 0x264167805b0049)))) (q (q (q (w 0x3d2012c4eb0012 0x102c1ac801d06fa 0x26400782b70742 0x2436286eb09d6) (w 0x2601283b5059e 0x761d080ef0ccd 0xdf400e87c90cf1 0xcda00ec00907de)) (q (w 0x7433d4025886a 0x1f0a00ec00907e6 0x1d6419b405b886e 0x19ea04cc5570b16) (w 0x19e2051c00907e6 0x26ec07ac00907de 0x52435784c8827f 0x19bc33e89b7024a))) (q (q (w 0x54e00e84eb059e 0x107c20789a71465 0x29c2cb8599028e 0x26dc33f81250de2) (w 0x12b4279866f0cfa 0x14fc29b853d094a 0x13ac167856902a6 0x14ca0a9c0b50146)) (q (w 0xc94023814b035e 0x20dc26382dd0a12 0x19bc33e89b7024a 0x54c08185c7094a) (w 0x11e00e84eb059e 0x4d41fe819b10c1 0x7427580470d02 0x15444414047827e))))) (q (q (q (w 0xfbc023867882a7 0x286c08940098012 0x1c1c33940478206 0x155c2a885c082ef) (w 0xa740bb41958a2e 0xb3c00482e502ef 0x6560ca80a301ea 0x2741928055001d)) (q (w 0x16c1f0854905ba 0x19fc3d0866d086e 0x2400e84eb059e 0x3d422f855d016a) (w 0x65419b80b30146 0x123a00ec0f50c16 0x1c1c22f86730712 0x152420581f30472))) (w 0x44c0ef82cb0106 0x28c0bb801d0206 0x3d400482cf05ca 0xec13f0d02))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6980034645),(2,19345063877848428137775132),(3,631423778013390785985061249224),(4,14295834792),(6,15100207189),(14,15235457225),(15,69827377405997),(16,123709421158601),(17,116561655931021),(18,1139532216055480524),(19,73753035303672658330419349),(22,31435871780652443064893447),(25,252568181091784311385539313736),(26,139103053660317),(30,127008694264009),(31,8781690615065086386311),(33,9076798002144061571207),(34,68725852823612),(35,92919806533697),(39,140203236532443),(40,1139528367697559616),(43,65894316432344375341645877),(51,436895898267099168),(52,1013427578131185728),(54,68726725247027),(55,9408839333890665005097),(56,569512871704852527901645709457),(59,1044958822098403501),(60,1139540462392582301),(62,1148557007429115956),(64,6936696433976968110220),(73,160950945671151469604966121478),(74,309513120224685469469543284740),(75,9002857885865813893172),(76,1148555910065012937),(77,9002970478055991173172),(79,66498779175494311507755060),(80,117107988668468),(81,14295834720),(82,116558702747783),(83,468401852191678500),(88,47834259169287),(90,16980287575),(91,10134634629),(92,134156258173124),(93,4501284810151336230941),(94,69827377766485),(95,9039904516195933970589),(96,56826376431345253139759244),(98,1139538264241963181),(99,572025874367619093),(100,69827377635407),(101,51130847731741),(102,134155922415817),(103,8486511185232728072233),(105,58337054090517623159799948),(107,954848889419759649),(108,37782252628212985362759724),(110,3579096242847157231649),(111,53332488618047),(114,259998239068446345152535265301),(121,292768063391244305),(122,14295834710),(123,12483698833),(134,88254721147695765486141477),(135,95119098552372),(137,11342749748),(139,11611185204),(140,11074052148),(141,774711505958502453),(148,572014334193319983),(150,4021755042524284944400),(154,140203236114600),(155,77078282337941882249027756),(158,292768064666509353),(159,14295834751),(167,1099005316161634437),(169,1148548762098712766),(176,220455974060076),(183,563017027993190445),(188,77078356160950272977076413),(190,137997232881729),(191,238715522013962260),(193,9408979023553902657756),(197,309514329667076999896604573728),(200,9408979025751650787521),(201,7449518127),(203,963856087936147489),(204,68723436593172),(206,1148557009710751933),(207,9408852905719624179910),(209,959370087072161844),(210,13503588686185123004494),(211,4094124054),(213,16040190086),(214,3394583758416736583686),(217,314474553005995162341542010924),(221,9664208929),(223,14610042008051426590736),(224,2361444477154332344336),(225,1017930627264356485),(227,9408708773485762191412),(228,869299194305118383),(229,13503588675189469765710),(234,106115556941876),(241,140204511649982),(244,12550823988),(245,12013690932),(251,414377898519330836),(252,46733271146501),(253,5132058769976383924501000251285556),(254,139103053717710),(255,97926828689898649003040838),(256,846777896022474804),(257,9002857885867223318580),(258,9002857885867223187508),(259,9002839868169239298100),(260,9002857882567748780084),(261,69827377741886),(262,572025876515299369),(267,106115288604724),(269,12886417461),(270,1315075283132653589),(274,139101375791268),(275,9408852906269715611783),(276,139095066730549),(277,19647295310230786880356356),(278,69823015378970),(283,1148553159809392795),(285,2068966730215651793863039443591174),(286,1842040971433844782),(289,68725651234845),(298,140203236270249),(300,8781713155605829156916),(301,106115557081245),(302,9408979015847454973984),(303,53332153114644),(304,139100906020916),(305,1013430876934693071),(306,106115557072948),(307,4612122915423555747869),(308,139101174472756),(310,621515421257923492424256774349),(312,103915459944500),(313,27203708975713964821717033),(314,9335151503314123161757),(315,139100905914525),(316,15436677225),(319,2398360480550706520068),(324,2535558723117864623443701752406048),(334,140200686117036),(353,4686036001855420047430),(357,3557064724),(361,69827377619015),(364,990910129816969349),(367,631424986976031819071848169606),(373,1148557008301424797),(374,38388006931717495716503634),(379,562985691710398481),(383,74357940935334443680751763),(384,563003285574426692),(385,8302034751048126046365),(389,8560329651540451844118),(393,2109593453679396780227621541707782),(394,572025878461538351),(396,56629546786838),(398,131407143190700),(399,292763115857379348),(400,140204713099457),(405,139104127500494),(406,562999987039543368),(408,224306412503116),(409,557140121105158536195325821085),(410,77078097834465200302645448),(413,4685909895568832241693),(414,468425493705203782),(415,954848891298914397),(416,32946770778245046251143196),(418,562985691106353184),(420,127557107581092),(422,130857454641328),(423,1139527266910634036),(424,139101979844796),(425,15503564852),(431,68723839246356),(432,4095645602710534299716),(433,38387453479846891496267846),(435,12415574057),(436,123709488275657),(438,16980402364),(440,1017926228882333748),(441,1076479072627450006),(442,8523620417),(443,8523409190731657134287),(444,1148544912935469256),(445,8523595798),(453,3542180230654153293840),(454,85767611654165),(458,37782474056700813969571856),(470,572025878663061551),(471,1044952223887433780),(472,14757823148216879308818),(478,16980295765),(488,4686036000755103023157),(490,4161183766),(492,1148536666665394383),(493,68010268698602296885616785),(494,495452590436827177),(495,67625804152854),(498,999917878962077846),(500,126456656355462),(506,15053106160834894725164),(507,9076811516241478590662),(510,17114652838),(511,119861063303365),(512,129757875970212),(513,9371648620262064889941),(515,7674624745370176069774),(516,1062977069368598703),(518,15503909071),(520,29319882571365127322697757),(523,200118431686700),(533,1148557009174143191),(543,77078282310916984742199470),(547,1148548212007297217),(550,139104999809181),(551,119688342051743856322674717),(554,8302025744948517314766),(557,27203967239142594794635270),(560,572010485164662857),(563,1148544913673625776),(564,563017027187785773),(567,584371778990724007074964283556),(568,563017030140936269),(571,8560271147083675074686),(577,1062972121566273712),(582,8707876633667238756512),(589,414377898989232148),(590,74357129228999522687541286),(593,8302007725051845279901),(595,495453140528185385),(597,139102516387892),(600,129757942939812),(602,6510092348),(603,2140020493476518051844),(605,69822545518633),(606,468412297619251205),(607,8322211925),(608,4686036000755103023164),(609,67103352950386711415283774),(613,495453140528209927),(616,1071984270166769830),(618,68725181653069),(623,126455515504777),(625,8265105201110352314453),(628,563003284903239712),(631,1013428127953821748),(641,16980386011),(642,139103321833629),(643,139103322054849),(647,17114833121),(649,1062963875161890992),(654,1148544913673674942),(659,1148541614803247264),(661,106115557081140),(678,139103322153148),(681,1139534415078629428),(682,1013428127551529120),(688,77078097897519442973646900),(691,16980549684),(693,2007092),(694,16443416628),(700,9408979005958091751510),(702,69825498669118),(703,279247368904425476),(704,8302034752697057943709),(705,631406847849362325410199158806),(711,16980295892),(712,140204712845519),(713,9076843046387410395302),(723,1139544860908855470),(724,139104060407996),(725,68723839246368),(726,46733271146525),(728,119860794851527),(729,572017632728326185),(730,138552828133500),(732,123709890928846),(738,140203706269886),(739,1044959372659728548),(740,631423777755100336306609701014),(741,4095636594410358423596),(742,16980435108),(744,218254266122244),(745,869298094524981415),(746,213858904293420),(747,222652312633348),(748,224851335888900),(749,9408884439714182652111),(750,13429720628603176452116),(751,15089760920264280948740),(753,1148557007630491841),(754,562979093835259945),(757,3219749),(758,3252517),(759,572024227046481959),(760,6308945990),(761,3350821),(762,1139542110183596189),(763,30829305680793252013326340),(764,216057927548972),(765,213861052039244),(766,217707194990636),(767,68725651234869),(768,222105241501740),(769,224854020571180),(770,69826370871355),(771,1787975784867209222),(772,490931946432856068),(774,37479061866046405432672284),(775,3350845),(776,5839003701),(778,3252549),(779,139103322218702),(780,3318085),(782,6510272582),(783,3252551),(784,139101711376572),(785,38388006922695450907066412),(786,222657145061452),(787,217709342736460),(788,14647120165776485146642),(789,26643054691),(790,4612122914325319352373),(791,37782363340203724858834988),(792,3318097),(793,37782326446712278569287700),(794,490934144717930540),(795,1148538315999994006),(796,17114652807),(797,1148556451766411303),(798,572025879400980509),(799,123709488275616),(800,1044947826982265005),(801,18135842856281024290144260),(803,56630687899713),(804,631423777755100332456842076252),(805,56628405936150),(810,130857454805197),(812,702644564997996597),(813,9335065931074456166606),(814,4026966036),(815,69823350874141),(816,1013427578130890780),(817,8117540287063797055540),(818,1035951623716372582),(820,963849490866380833),(821,15053106167432971141196),(824,283750966988161028),(833,117108525670452),(834,963875880353570880),(837,869295894763405364),(843,572013783632502857),(844,139103255052384),(845,9408911458012673679558),(846,631406847849362321011213123622),(847,1144000075715584033),(848,314474553005990655443782287404),(849,9224480049370997866674),(850,50583239294995),(851,50583239565331),(852,1139534415682797773),(853,563000536660934676),(854,53332488618063),(856,140203706245335),(867,126457259827241),(873,7674768878700193783944),(876,1130524467044843668),(877,101709120962600),(883,3355779079),(886,4362567709),(887,463922444504809545),(888,463924093772251215),(889,8523849822),(890,6510272597),(891,563009333223923780),(892,9408965512754483560623),(893,468430990793293846),(894,463922444504735766),(895,8523849825),(896,846777894210412596),(897,140203706269907),(898,563000535318700052),(899,6510272577),(900,85770296336469),(901,140204712829133),(902,589329584920792344876689965190),(904,69827377725500),(905,563017029201076269),(906,101553347930352102320373776),(907,1139457440472277012),(908,139102113833117),(909,139100905914420),(910,123709689569486),(911,563003285440143392),(912,1139548159443738676),(913,1022420481855488052),(914,8117535783463230349364),(916,1148524020200898612),(919,16980345020),(920,3320765255823988736044),(921,46733606690845),(922,69827377856604),(923,139103321694260),(924,869298094524833937),(925,139102919041076),(926,7121298993149788815517),(927,139103322087612),(928,139101979771037),(929,138544975421525),(930,117107988676660),(931,1139534415481462938),(932,73751411801016595033145396),(933,37479061866046405432614940),(935,4021858611570007154696),(936,572025878662783005),(938,1099005867595538637),(939,1071984268421759057),(940,134155586871497),(941,1639378990081204277),(942,8560262140434176311432),(943,13758963888),(944,3837359656632179826705),(945,9335151506614537322696),(946,69823350833184),(947,16980123825),(948,109960826789897),(949,9408979023552426016954),(950,240186059693377558900287799317),(951,95668719894569),(953,69827377741889),(954,25692736087560076143017988),(955,4026966052),(956,572010484829143110),(957,8560172045896539406396),(958,4161183782),(959,6510092336),(960,436900846605959197),(961,3320765255824928448516),(962,69823350874150),(963,119989724897865631441428550),(965,8523259942),(966,69825498677277),(967,130857454665901),(969,140204578291884),(970,1071984268556165296),(971,38387896246746154290192452),(973,869298093920936096),(975,74357940935341591244529842),(977,563017029335531597),(978,490941842641748012),(979,81919790981188),(980,1148539965200146604),(981,495453140528119846),(982,563009333223923732),(984,68725651431484),(985,563000536661000252),(986,139103792021668),(987,1044959372659425413),(988,69825297104934),(991,3557081110),(992,69823350931488),(994,29319956358351318570876972),(995,62870636653085369849487502),(1000,292768064733552672),(1002,4362510374),(1003,382841706011574301),(1004,9076811516241478590614),(1005,8707908162163903733966),(1006,53331616145440),(1007,563017029335293981),(1008,9408979023552426246357),(1010,562996688168656916),(1011,309514329740787404001386004512),(1012,1148538315932745878),(1015,8523849815),(1017,1013428677844263072),(1019,130856984846512),(1022,16980590780),(1027,139103322054832),(1028,140203236270257),(1029,1139534415213011092),(1033,69827377872958),(1034,1148553159809417388),(1039,8389140509),(1042,53332488708128),(1044,17114652711),(1046,572010485097603104),(1047,1148557008100319422),(1048,53332421550112),(1051,468430992672604201),(1052,8523726945),(1056,8523595835),(1058,9408965508355497582782),(1059,69827176046639),(1060,69825296998447),(1061,743151115872550920),(1062,1040453574143418569),(1064,9335151509363181977757),(1065,468430990793490473),(1068,68725651152941),(1069,68725651284027),(1070,1148556459484610662),(1071,12818202662),(1072,1148545463832150192),(1076,314465183056012789434441646124),(1077,140203236507838),(1078,140203236450505),(1080,572025876515348512),(1081,68723839295520),(1082,468396903785209861),(1083,69827377766462),(1085,12416516149),(1086,1148557009711014095),(1087,1837521980522930254),(1088,1819489987478298665),(1091,1148553159809441964),(1092,1819515279198765102),(1093,16980082875),(1094,1824027674583752780),(1096,563003286043754525),(1101,981902929958609095),(1103,69827377872990),(1104,66498484090639526938181777),(1105,1148555360443285679),(1109,56629211316271),(1112,42374132388109497791028127430919815206),(1113,563017030878896181),(1114,119859250946199),(1121,9408708775686396280992),(1122,990909030104375444),(1126,109413085077638),(1127,53332488675408),(1128,103912372674652),(1134,1062977070509400240),(1135,563000535318634528),(1136,314473646016437503046470606892),(1138,9003002018649834406021),(1141,1013431976714756297),(1144,9408884439714182586569),(1145,140204511650014),(1146,16980590812),(1147,17114833116),(1149,140202833731774),(1153,139102986444957),(1156,76473265998790206305050800),(1157,68723033743380),(1158,9002984002601856114836),(1159,562985691710398496),(1165,1130525566757953671),(1166,35737684910100),(1167,14966317181),(1175,69823350931504),(1176,9408852908469007302810),(1179,69825901010985),(1182,17114833084),(1185,15435898921),(1186,1148545462221480112),(1187,342312608973602825),(1189,1148545462288638128),(1190,4990042282019735149658621567631494),(1198,47834460635158),(1199,1139534415213011077),(1202,4685878361574743728172),(1204,1842018980395655174),(1205,563003285440069692),(1206,53332622778385),(1208,56628070391816),(1209,563000534513369133),(1211,68723839320093),(1212,103912372183072),(1213,1148557009576632508),(1214,1148557008301646014),(1215,16980566204),(1218,57181517258799),(1219,140204712976574),(1222,68725181423645),(1223,9261373532570748764310),(1226,1148555359436914878),(1228,954875284611965093),(1229,1139538264174731440),(1230,139101979811997),(1231,1148553159809417339),(1235,4094124070),(1236,17046364245),(1237,4058752127208774099017),(1240,2550317075),(1242,1918587496001439842308),(1245,1040471),(1247,9408852905719624155286),(1248,1013431975707672733),(1253,69825498456124),(1254,27203967239144242988359686),(1255,68726725238869),(1260,495453140527947798),(1261,12818505781),(1263,69825901010991),(1264,626471413061271037147977580700),(1265,9408915952815201378438),(1267,1918587497101152796676),(1272,9076870068535266394151),(1273,563003285440184340),(1274,9999654948),(1276,9076870068535266394247),(1280,56629010014249),(1283,10133946421),(1288,69823350833181),(1290,1035941177416278183),(1291,69827377856572),(1293,68723839246372),(1298,68723436593188),(1299,572024229798355023),(1300,68725584339012),(1303,68726724976693),(1308,30829748429675369062522886),(1309,1819524072808636460),(1312,1071986468787191953),(1313,554003234286264358),(1317,57181517570055),(1318,53332622876701),(1319,563017030140862524),(1324,572025877991931983),(1326,68725584339004),(1332,68726725025851),(1344,468400752277233669),(1346,571992890361118765),(1348,46732801286149),(1349,139104194527408),(1351,17114652870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573559,get4 s2573559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11da02bc3b500ad 0x20c0eb88c5086e 0x99c16586730cda 0x44c02b867f008e) (w 0x171c3ac81c30206 0x4ec07a80b5003a 0x13ac2b4813f0012 0x15d42cb40098146)) (q (w 0x11e204871a803b 0x15f202bc02f0bb1 0x1e942ea888d062a 0x13d4230864d0c9e) (w 0x1194420405b8b2a 0x16e0ba805a813b 0x1e32051c4491141 0x88c02d40f58816))) (q (q (w 0x293c20d873508e2 0x1dda02dc5770416 0x13cc12c413f82d6 0x6563e882ac82ef) (w 0x23c3eb85410e2d 0x126413685b08337 0x18120dcc55907c6 0x70e3d2863506ca)) (q (w 0x74623584730661 0x7be42381891485 0xf5210cc0f10511 0x1db2018c77d0062) (w 0x92438281df12e6 0x116423182188467 0x9b630381ac84cf 0x9da144c7a70411)))) (q (q (q (w 0xe5c27e87410df2 0xb3e0418208856f 0x10ac4be85f50b51 0xc2442542d1888a) (w 0x4945008853069e 0x158c27b80b90cfa 0xafc33a829909ba 0xb96283866f077e)) (q (w 0xf92005c00b016d 0x12641e7836b0cb2 0x257c1d983ed0606 0x159405a867908f2) (w 0xb941e340b7887a 0x152c1d28275071a 0x15cc17d83ea84eb 0x2a413a8a010cfa))) (q (q (w 0x11e433b829907aa 0x21ec33780b70b1e 0x9d42f1868084eb 0x163a13ac0b70b1e) (w 0x1cc2172c0b70bc6 0x40d68415084e 0x93c2ea85e90216 0xe342d682cb047e)) (q (w 0x4a438c823f8cda 0x9d409d835703be 0x2dc33b82e50d02 0x8fa094c5070cea) (w 0x474282820f0536 0x139426684d30a42 0x4ec1ab81df0952 0x4a433e857305f6))))) (q (q (q (q (w 0x19d413a82e50d02 0x2dc2c786770a0e 0x1364206867c8253 0x141c33a858f0252) (w 0x16140c840b7816e 0xfb4281865a8253 0x8fe1c686768323 0x26742d482390cba)) (q (w 0xcda13ac44109fa 0x9d605b82750a06 0x9d405a81910cf1 0x19dc2a980b7816e) (w 0x11e41bb81b88323 0x16a419585590a9e 0x140c05b82690e42 0x140c23c83368373))) (q (q (w 0xf8a13ac1b90882 0x1ff42a7859f0a26 0x159c13482050566 0xf9a102c1eb0776) (w 0xeec102807f12fe 0x1fcc1c880b704d2 0x6e42208275066e 0x246c3fe407f8a06)) (q (w 0x2dc134807f001e 0x1d9c545407f84ea 0xe4403f800b06e6 0x6e42208503066e) (w 0x14c40d482a28017 0x1d9c15c84f71116 0x178c0058495092e 0x10c419b80b704d2)))) (q (q (q (w 0x2dc134872f0882 0x2c1de81908017 0x1fe0ef80928017 0x24e14b85ef0ef9) (w 0x1e1a05bc1c311c1 0xd8a0c8c6270716 0x326064850b08da 0x19d20d4c0bd0ced)) (q (w 0x25dc33641b98012 0x81620586488387 0x1ac0d5852708fa 0x1843e38075006e) (w 0x6bc33d86670746 0xaac07380f101da 0x3b64bb866d055a 0x9d63f387dd0f89))) (q (q (w 0xc5c188801100ad 0x4401789b480af 0x1eb2017c3170622 0x1fbc33f42a38836) (w 0x44c33742298452 0x1b740be88f48227 0x5f600586b70a1e 0x5f40cbc445032d)) (q (w 0x5f6229800b0d6e 0x1ada159c1af0ec9 0x143c36e800b0f82 0x5f424f42e58472) (w 0x19a20bec2e50732 0x5f419b848d01ee 0x1adc47a85870b12 0x65c17284f70016)))))) (q (q (q (q (q (w 0x3de00586b705ca 0x1adc07b80e712f1 0x3de28786dd0016 0xacc29885090b6d) (w 0x1a341c880e9051a 0x1ff422286170aea 0x13dc36e80f70e5e 0x3a600586b70a1e)) (q (w 0x80207bc15d0cdd 0x1364429415d83aa 0x65e0f5820682fb 0x7ae360841d0d11) (w 0x512159c4230f19 0xc0425f42e5802a 0xbce22f86ce85e3 0x14441bc88090f29))) (q (q (w 0xcda17ac4e1151e 0x103417dc4e1069a 0x176c2ab88f28603 0x1ac418043038902) (w 0x4d2180c8090a22 0x26209ac29f04aa 0xc0427082f511e2 0x4d42e085570a8e)) (q (w 0x61209ac5110ade 0xd942e5425583a6 0x18404080c0860b 0x19ea040c16504e2) (w 0x8e416740c181e2 0x9c620d896b0792 0x26a167c4f10cdd 0x15c419a409b8ada)))) (q (q (q (w 0xc561cd86d28613 0x228a0e4c29f0391 0x2403e4317853e 0xc8e2b1876280fb) (w 0x12fa01fc515007d 0x15140034325865a 0x6360c681ee800f 0x7ea0f7c41b0729)) (q (w 0x168402341fb8ace 0x32617480c8808f 0x19ba0d9c4d90365 0x73c33741cd839a) (w 0x43e087866e839f 0x19ba0ebc1d70cdd 0x139433742e989da 0x85e10b866e8653))) (q (q (w 0x19ba0ecc1d90cdd 0x54433741c5838a 0x16602c866e82a3 0x19ba029c0530cdd) (w 0x554337405580aa 0x4be097866e82ab 0x19ba098c1310cdd 0x44433741338266)) (q (w 0x45608a866e8223 0x19ba0acc1590cdd 0x56c337415782ae 0x46e09d811a82b7) (w 0x17a10fc13b043d 0xa543f3405f8276 0x4ee06d828f01c6 0xcb6128874f142d))))) (q (q (q (q (w 0x1b219ac40f1049 0x44c259435589e6 0x99c24743598ad6 0x12b40c0811a84cf) (w 0x6843b743638966 0xd6617483588343 0x124c1ad80450315 0x4440ad418b891e)) (q (w 0x15b4104415b839e 0xdce35285d68413 0x59a1c4c2170569 0x1ca1c5c1cf038a) (w 0x57201bc075006e 0x6c02f40758d06 0x8260ee820882bb 0xe3633f80b50ced))) (q (q (w 0x784512821d03e9 0x7d62f585f90482 0x2112048c0910bed 0x20dc284853f10be) (w 0x134210ec125094e 0x1eda099c2f90266 0x45619484a9022a 0x1d7217cc8e50cb1)) (q (w 0x8aa166c2cd09d6 0xa1c260438f8156 0xe5e1a38634872b 0xe66145850d1025) (w 0x1b8c35c83010dbd 0xe8e23f83368603 0x1f6a1d2c44d0d1d 0xc8c270840d03f6)))) (q (q (q (w 0x1734254872f0c42 0x7ee2b9826909ee 0xfaa1dac36b0a25 0xe4e1da83930906) (w 0x1be20cec5710339 0x25ec2d1871b0696 0xd2e2b3858509fa 0x1dac417822f1115)) (q (w 0x16441a5833708fe 0x8be37086990ae2 0x11fc41788f3019d 0x1b3a067c5850d32) (w 0x33c19b870b0336 0xcdc1d286990b22 0x161435c822f019e 0x33e37086990b22))) (q (q (w 0x10e43b580bf0305 0x60a05fc57108fe 0x159438581fd0746 0x9da117c5710b22) (w 0xba40bc868f0a32 0x1ae427b893d0336 0x8bc36780cf0ae2 0x1ac20bcc6e10d32)) (q (w 0xd2c38d83370a32 0x126a0cdc5910ae2 0x10d4117c6b5011e 0xd434382390816) (w 0x66c0ce859111ee 0x1c2c11743a5927a 0x8e420583a5066e 0x164447b80350d0e))))))) (q (q (q (q (q (q (w 0xd649e819b033a 0x66e31b831b0fd1 0x111a0cec10f0539 0x4ca117c33708fe) (w 0x1872099c2cf0a22 0x1ac419b431b85c6 0x21ac24082fa874b 0x16d428886b11012)) (q (w 0xf6429942fb877e 0x43c10143b58a2e 0x1ea4003855b04ca 0x15c428b84810b7e) (w 0x6741004007842e 0xc8a1dbc2170712 0x13dc484872f0c42 0x9bc2d686948777))) (q (q (w 0x13841dd43bd8472 0xd4411243bb8ece 0x7dc11c810313c2 0x23c27b85630936) (w 0x1ed20fbc3bf083a 0x4c42c942258aae 0x9a42d243518652 0x4943d543cb8ace)) (q (w 0x164430b88f6879b 0x1ed44cd899887a7 0x8c42ab838b095a 0x158c27b872f11ea) (w 0x130c1e6423185d2 0x1ed21ecc29910a6 0xba4089804706da 0x314014811a808f)))) (q (q (q (w 0x13ec0e785348053 0x44c25840c585d2 0x89c4a6411b85d2 0x1a6a1b6c57108f6) (w 0x10cc19b889b0a2e 0xf8623d88eb0886 0xf8e1ff84f90235 0x13842068655066d)) (q (w 0xfce270865487df 0x2184202c78f026d 0x6c02e44098a22 0x71e07f81c68037) (w 0x56a20ac0fd1381 0x1fa44f185290076 0xee23d85810d62 0x23ec2e1858b066d))) (q (q (w 0x26fa0adc57108f6 0xb7428480a90e06 0x49403783cd042a 0x3f439e442188f6) (w 0x176097805c884f 0x1c32097c349066d 0xca428a8131007e 0x13ec200403f8952)) (q (w 0xfc21344018222 0x1904117403f83ae 0x251446e847b0f52 0x1da117c2cf03ae) (w 0x1a1435a407789d6 0x2241e08056885b 0xa3c14a860c80af 0x8ce20d82328863))))) (q (q (q (q (w 0x62a06ec0dd0925 0x9720c5c2490836 0xafc08d425d85d2 0x3c412e411b89e6) (w 0x3040c5867e84bb 0x46c4e7418b84ba 0x106c33e82191452 0x124c247835b0e3e)) (q (w 0x62c33f80c10836 0xc34096411b84ba 0x83c0ee806d04e2 0xa0c15781b50312) (w 0x124c1ad83f50c06 0x216c247871f11be 0x9e408d412d8836 0x243c1a2827e8237))) (q (q (w 0xd7c50d80150317 0x46e08d8676802b 0x122a0dac37f0d59 0x46c33940dd81ba) (w 0x62e0c58a1a8237 0x1f54142812b00fd 0x46e08d867a80ff 0x185a03fc08900fd)) (q (w 0xcaa044c18310fa 0x19b443e82d1017e 0x15c408d87330cfe 0x77607485b48307) (w 0x60e08d800d0306 0x164427f86170b51 0x59c11a87468433 0x1cfc10c8519066e)))) (q (q (q (w 0x8664be842b0b22 0x5ac30382f7037d 0x9ec0dfc2ab0062 0x62c07389c102b6) (w 0x1ddc33e866d1156 0x9240fc81df0cba 0x60c4c6811b08f6 0x286c12481be8317)) (q (w 0x77c32e88ab050a 0x60c0c586650492 0x185c11841838236 0x62e08d867f0b22) (w 0xcdc28080650309 0x20542e1810f0b16 0x6162b8847b11f6 0x24c428c82370541))) (q (q (w 0x11ec1dc84330d62 0xe444a541bf8ae2 0xba40898349066e 0x6140dfc1bf03f3) (w 0x19b40d781be830b 0x205413d86ed0556 0x3b20dfc57108f6 0x6fc2b88163050a)) (q (w 0x7640dd82ae81db 0x19b41428185035e 0x3b40c2c239049a 0x3b60c581830236) (w 0xe4428b82050a4d 0x3b433c4183866e 0x222076c11b001a 0x19da044c57108f6)))))) (q (q (q (q (q (w 0x230a076c67301da 0x4ac37d411b839a 0x1a42095c2e7015e 0xd4349418b949a) (w 0x73601a867e8377 0xce41fa41d9854a 0x6b41da8969066e 0x25cc0da812b05d2)) (q (w 0x19f426c841b03be 0xfe40ec830903ae 0x44c09741b581da 0xc240eb800705d2) (w 0x19d407683f9036a 0x46c15e40078cf6 0x46e10b80fd03aa 0x9942cd829d133d))) (q (q (w 0xec0c1412f8472 0xf543be80a9023a 0x3f420a842704f6 0x15c433f898d0cda) (w 0x11ec3d4816303ae 0xee07680070252 0x2941f4801b02ad 0x43c0e382b5076e)) (q (w 0x75c10b811b04ca 0x11ec3d4803b01da 0x2112003c0ed000e 0x1c33b401b8a12) (w 0x19e413c8002800f 0xbcc2f8403b800e 0x1b4436686c105c6 0x19da01dc0070076)))) (q (q (q (w 0x1c01d8679001a 0x2fc15b8336800f 0xee2b885850b22 0x2960ef89730c65) (w 0x19b4119803b0cfd 0x19ec00386730e66 0x2fe2c886168077 0x1a4a076c0e70b55)) (q (w 0x2fc39980ed07c2 0x11ec1ce88eb0942 0x19cc003803b07e2 0x24f42da403b8cee) (w 0x1db205fc2390492 0xac432e877702d6 0xec33d80bf01e2 0x1fe03f865c817f))) (q (q (w 0x91c2da82eb0cc1 0x199403f82390492 0x233a03fc03b017e 0x1bc400b878309aa) (w 0xc1c19282f104be 0x1ae42da841b074e 0x1aec03480510d6e 0x1fe01d800700fe)) (q (w 0x1fc35a86110d99 0x1f433f403b8076 0x106c38f826680ff 0x19ec03f867d0182) (w 0x1fe339803b000e 0x3ec19384330665 0xfc41cf805907b6 0xafc2af8288817f))))) (q (q (q (q (w 0x13cc2b584b1095e 0xec03e800681db 0x3140c281be81f7 0xec07d839d0cfe) (w 0x1fc07dc673000e 0x4b203fc0030cf2 0x19ec089856b0182 0x1c03e867f00fe)) (q (w 0x27ca01dc6730076 0xea03ec41b0f62 0xafc3bd407f81f6 0x8401d40fb8f66) (w 0xee33b800700fe 0x3b203fc00d0cf1 0x281c0cd40ed8472 0x1ea42e180c504f6))) (q (q (w 0x1d7c19b847f0b16 0x15c416781d7128a 0x19ea08dc03b000e 0x46e08d86790dea) (w 0x3dc0ac80550271 0x4a60eb82cf0392 0x1c08d822f00fd 0x4a208dc6770076)) (q (w 0x85c0eb8389033a 0x1fdc1d081008253 0x1ca429585190a66 0x75c10b812903aa) (w 0x1c01d811b059e 0xc40ca823a800f 0xa143bf84b50312 0x23da01dc7d501e2)))) (q (q (q (w 0x4743ea411b8646 0x83a094c00707fa 0x106c4b987bf0276 0x46c08e86bd03be) (w 0x1ae4359800707fa 0x4b6003886d0252 0x4e6003811b0b69 0x2b44b985d907e9)) (q (w 0xf0c4ae82c50582 0xb741ab81df0162 0xe9c3598a8f06f2 0x39405240b18d6e) (w 0x1af420d80b1060e 0x1ae421680510d6e 0x1c25c812d0252 0x10242ed871c80a3))) (q (q (w 0x13c23d88f30aae 0x2c409480688163 0x146003832900a2 0x1a606d80e3091d) (w 0x14443588303066d 0x14409a800681b7 0x13cc15f86f680a3 0x38e2b584af0966)) (q (w 0xe92072c4a90226 0x81a094c5910696 0xd44013816703d2 0x12a41a981130ad6) (w 0xca4072412d8652 0x106c028800701cb 0x39620d80e48277 0x15bc28881290cfd)))))))) (q (q (q (q (q (q (q (w 0x19ec003805101ca 0x6bc39d847681cb 0x114c07882af09c6 0x4e41a588f304f6) (w 0x16d435b8585130e 0x1442b785af097e 0x396003832901ca 0x23c40b382ff001d)) (q (w 0x15ac066814f06a2 0x15bc25483530226 0x392099c1330652 0x36a072c67b0276) (w 0x75c2888329069a 0x1c09a80e48273 0x4cc0a8812c81cb 0x13c2b783fd03f2))) (q (q (w 0x19dc0728051000e 0xb744c785c2800f 0x192c037827b0152 0x872028c5711402) (w 0xf9c1f2855905ba 0x181c32140e58ae2 0x9042bd8a4e8267 0x17442ff85fc8277)) (q (w 0xe3c09e414f8d4e 0x1f54142811f07aa 0x6a0a8c1df0dce 0x49410a89d904f6) (w 0x60e2b081668037 0x26c20c2c9e713e5 0x17f20cdc9b513ce 0x6762bf828f052a)))) (q (q (q (w 0x6c16e8559033d 0x394054847b0632 0x7a43cf401b88f6 0x2ac177831281cb) (w 0x269c0d386e70282 0x189c398861f03ca 0x1f740d881b700ce 0x1dfc0788831096a)) (q (w 0x136c1f8801a8283 0x67e27482748037 0x20c403387dd0c49 0x6d62bc85b4834f) (w 0x137436389870d91 0xd437241bf800e 0x1c26d81bf10da 0x15d40bb8596806b))) (q (q (w 0xd2c1d14177932a 0x6fe2b8882f0b22 0x106c4b584170b39 0x1b9c09985fc838f) (w 0x2a240ef8295051e 0x10741b94133800e 0x1b9c2188601011e 0x88c0ef8a89052a)) (q (w 0x4ce14280070266 0x1c0dd87410c75 0x11fc0478239066e 0xb2c3bb81470902) (w 0x4cc0b48105102a 0x19e401a8571000e 0xd613d8285097e 0xd4047c1bf0cfd))))) (q (q (q (q (w 0xd613d84bf0cf2 0x1a9c544802b0ce1 0x292099c1df0bca 0x51426e862d03e2) (w 0x12dc3df81330296 0x77c09d86a70bca 0x29a052c41b1512 0x18242ea85f3021a)) (q (w 0x14ec2bd864d0ca2 0x71c2ce87b11502 0x106c355859b12d6 0xf0c0d382c6814f) (w 0x1dd426a861301d6 0x37c2ea8601000a 0x88c20d829500d2 0x106c2ee82a2821b))) (q (q (w 0x29e08680a68267 0x43625e8a810791 0x106c08680a5014d 0x186c1c085de814f) (w 0x37c18782c70f06 0x53409181a78836 0x16741a18173028e 0x106c086896b14ba)) (q (w 0x37c26a81a682e7 0x273c37b81230836 0x5c40ba8147029a 0x29c20d810d02e6) (w 0x167400b8608814f 0x5e20d807d12d6 0x3ac1e1871f058d 0x67400287750c2a)))) (q (q (q (w 0x88c20d829500d2 0x29c26e8017014a 0x1934046813280fb 0x512002c5d5000a) (w 0xb92009c0190026 0x47c00983c90022 0x5c111807d000a 0x29c26e80a50836)) (q (w 0x461fe867c800b 0x4e0348213023a 0x136c20d859b0a76 0x106c0094017800e) (w 0x5d4036800709b6 0x29c002841b002e 0x1601a8285000e 0x6fc2b8832102f1))) (q (q (w 0x4e25f86e10dae 0x1012002c0050cf5 0x14440f1846709ce 0x10543364017873a) (w 0x8c12a40198ce6 0xd608b82028047 0x662cd84290031 0x1aec10f80510069)) (q (w 0xdc408b8022806b 0xd9c011c7590a02 0x8e401a81d3056a 0x155c2a380070032) (w 0x171428885750ab6 0x23ec2e1858b066e 0x19e423d8571102a 0x25f433f8019801a)))))) (q (q (q (q (q (w 0x1400682850cf2 0x151c04c403584f6 0x11ec05885c30d8e 0x135c47d80070ae2) (w 0x199400b86c280fb 0x1c26d84dd00fa 0x140068035002f 0x12740c2400584f6)) (q (w 0x4344b881250056 0x2a42e4402b8836 0x214c10a850905ba 0xd62b88125079a) (w 0x1f600280c1055d 0x20bc01a885d0b89 0x1aec4ce818a811b 0xbec35e40998dca))) (q (q (w 0x1c5008099130e 0x11fc240833708a6 0x1c009808d011e 0x4ec35384b68027) (w 0xcda047c41b0efa 0x151c2ab858b0046 0x4bc2e285c30a2e 0x8e2b886bb0f52)) (q (w 0x23c011851102ed 0xd4180841b021a 0x1f400980070b5e 0x23c1804035800a) (w 0x1eb204cca891402 0x175c4da864f0bba 0x123c05580af01d6 0x15fc052c4530836)))) (q (q (q (w 0x1c002841b021a 0x4c01a80990cf6 0x1400385af00fa 0xff431c81a08027) (w 0x1f63bf867a806b 0x14ec3d189470785 0x83c24e87e5010e 0x25c409288530056)) (q (w 0xd433e402b8836 0x7342b8802b010f 0x15fc0528007000a 0x73420d8099021a) (w 0x1c00980050b5e 0xc33c867b00fa 0x92c49e867e8027 0x4c00282ab0472))) (q (q (w 0xc0e686788057 0x2660ef85e480fb 0x2962cd81750b2d 0x8e33c89950045) (w 0x83c08e81250021 0x1f420d80a50a76 0x1c0158013000a 0x13c1f740118cf6)) (q (w 0x108437280138a22 0x1c15582390432 0x1a42015c011000a 0x17140ad85111382) (w 0xac126808708f6 0xaac15780e70842 0x19e400280070022 0x64046402b8006))))) (q (q (q (q (w 0x1c001867908f6 0x140038421010e 0x44001802b0cf2 0x21b408d86c88023) (w 0x1b43d186348057 0x1c4a1801080db 0x14414877c810f 0x13e406d408d810e)) (q (w 0x29e26b851104b2 0x47405c8355041d 0x106c15f83fd0ad6 0x29c33c84bf05e2) (w 0x1433d8087011a 0x250c00340058022 0x5c01a8086811b 0x1c0088005001a))) (q (q (w 0x1c541bf83f4800b 0x71c154871f0926 0x175430186310c9a 0x4620d885b0c02) (w 0x1c00bca8902a1 0x4a428c871a810f 0x21c33f8571127a 0x21c0018678810f)) (q (w 0x1a43df408780fa 0x1a9c04784b700d3 0x106c42c8a890276 0x6f40d88010811f) (w 0x14008c41b10b2 0xe041fa40af800e 0x37c0e08603070a 0x36e20d8859051e)))) (q (q (q (w 0x14ec2a081e500d9 0x1b406d820e80db 0x106c42c8125130a 0x1c00280af0cfa) (w 0x19e2036c0870cf6 0x23403640878dea 0x1c0a0802a80db 0x236001806d0972)) (q (w 0x234057c0350369 0x1c001806d0972 0x4d4067407d80fa 0x1f6036800700fa) (w 0x11fc2458757066d 0x74011408d88a6 0xd412c808d09e6 0x12e40d784e1081a))) (q (q (w 0x19e420d806d0a22 0x1403e808f0022 0x4633d8003000e 0x12fc01584b9015d) (w 0x1c00884dd00da 0x8e034877c803b 0x106c01180a7010d 0x440a1806d003a)) (q (w 0x4633d8007000a 0x340ee867f07a6 0x18bc458401d8022 0x9ec13e82a705c2) (w 0x19f4092842100de 0x11ec2b881b70362 0x440028007003a 0x19f400d86748047))))))) (q (q (q (q (q (q (w 0x4c00380110046 0x2c433e401b8022 0x4400d84d709b6 0x6e008807f000e) (w 0x19f4210827b0031 0x6c33c8007003a 0x1ea200cc011001a 0x4c33c401d80ee)) (q (w 0x1aea009c011001a 0x6426d86c7003a 0x6c33c847b0026 0x140d78011001a) (w 0x92c1584005800e 0x6c40cf4007836e 0x3c43bf8873000e 0x461f98336800f))) (q (q (w 0x42002c0050ced 0x1712008c511009e 0x1c92009c511006a 0x943f0401987fe) (w 0x6e2b8870b0b22 0x67a00ac0c10029 0x1dfc4398195130a 0xf8c19b401d850a)) (q (w 0x6c00e867e8047 0x19f413c80c1000a 0x76339867b0cea 0xae50a804107d5) (w 0x444257817b02b1 0x3c35181ed02ce 0xbf428f85bd0436 0x2a408e83eb099e)))) (q (q (q (w 0xecc2b883d50efa 0x12a40028569022a 0xb5c36c404184f6 0x14004801c809f) (w 0x7fc1be80c4803b 0x1f7419a86270c2a 0x1a600283bf09d2 0x39c07780710ccd)) (q (w 0x1b60eb82dd00d2 0x95406a810313e9 0x22d4224850100ca 0x17142c58517066e) (w 0x2a41ea827b0b86 0x19fc33a806d07d6 0x1400d83b304d6 0x1962b8888702ca))) (q (q (w 0x1a633680eb00d1 0x19b4075828f04e9 0x162c28b83370672 0x9ec0c785c30b8a) (w 0xfac05483d50f7e 0x19fc33a806905ba 0x1400d83b300ca 0x242b8888702d2)) (q (w 0x196002801d0cf6 0x4e425c803b0ce5 0x55a01dc0650cf6 0x16fc02985170056) (w 0x404050855b001e 0x68c1db80750406 0x85c132810f0d16 0x15c400e81d7110e))))) (q (q (q (q (w 0xec004856d0766 0xd443c9401d800a 0xae288899502a6 0x1e4c0b381e90d45) (w 0x9ec156823d030e 0xae1d985710056 0x6240878209041d 0x1a0c19882750056)) (q (w 0xcd427481950472 0x12d4439866d0fba 0x207c07882850efe 0x213409c86730cea) (w 0x7400d867f000a 0x7633d80050076 0x74002800904f1 0x1400d867e8057))) (q (q (w 0x4c421f89948037 0xff4254840d0082 0xac09c801d09ae 0x4c40c1401d800a) (w 0x15b41fe84a906a6 0xecc2b8802b003a 0x1e94517401d800a 0xba41da402b82be)) (q (w 0x145c2df858d0716 0xfb41b483b306da 0xca4058403b8ae2 0x76002801d0076) (w 0x137402880130cf9 0x2433a8013803a 0x13a4139403b800a 0x1f7419a88730562)))) (q (q (q (w 0x19ca020c2490182 0x1e00e801b000e 0xb7407c808107d5 0xafc3b083110cce) (w 0x15c4249840b0e4a 0x1a0c00e84dd0766 0xdc4664051800a 0x204030840707d6)) (q (w 0xdf41c3866701f2 0x141d9868300a2 0x15c444381d302c6 0x14441e6867c80a3) (w 0xdf414a86490a12 0x108c121849304ea 0x137427480510cda 0x15c444381d302d2))) (q (q (w 0x6041c94051803a 0x28c21b809b066e 0x1a0c04f80d30102 0x3ac333866d00c2) (w 0xecc02880e701de 0x9940e98163000a 0xec0038571110e 0x1400486750036)) (q (w 0x1bc33e40078cf6 0x2434217833706ee 0x4c2b68745079e 0xecc113801d09ba) (w 0x1c1fb82dd07da 0xda433a80050ae2 0x19fa003c005000e 0x11fc19b80050e16)))))) (q (q (q (q (q (w 0x19ca009c0070902 0x1c23d8013002a 0xa7c0aa82ba802b 0x1cc0d5806b0a66) (w 0x18c18a80f9006e 0x75c4b686670736 0x123c211866c8037 0x3ac336401d88a6)) (q (w 0x11fc19b801b003a 0x4c00384530902 0x11ec33d4015802a 0x8a00ac015000e) (w 0x54003848108fe 0x7540514015800a 0x6e333866d0d06 0x19cc12488810561))) (q (q (w 0x17ec312864d0eb6 0x120423f83370672 0x123c207849106fe 0x4c0038453002a) (w 0x5740278316803b 0x1cc01b806b00be 0xc5407c80630047 0x74336866703b6)) (q (w 0x22441be83870816 0x15c40028491091e 0x120423f833708a6 0x4c00a8307000e) (w 0x7606086728027 0xc5403184490045 0x199c336839b03b6 0x39c00e896d01d6)))) (q (q (q (w 0x11ec22985710026 0x11fc19b8015060e 0x4e00280070902 0x102c21180190cd9) (w 0x4c33f8453091e 0x120423f83370e16 0x19ca00ac005000e 0x30407780eb0036)) (q (w 0x14009801501ce 0x120423f833708f6 0x1c23d867b000e 0x1b52003c0050372) (w 0x7ac3c640138806 0x1c34040158d12 0xaba00dc4650033 0x18944348a3b1092))) (q (q (w 0x694173802c803b 0x5ac0f9853b0a7e 0xc7c15889690782 0xcc4247801d048a) (w 0x12441bf86250cae 0x197200ec067105a 0x19fa011c2cb0e96 0x74016c6731206)) (q (w 0xe1c1bf840b03de 0x6400d8491091e 0x19b200ec6750cee 0x19dc00e801b0f02) (w 0x95a00ec0f10037 0x15c32e82cb02e2 0x64c2dd40378c1e 0x244011403b852e))))) (q (q (q (q (w 0x142c3dc80310156 0x20e414c837b0326 0x210401b887f1082 0x15f401889cc806f) (w 0x13e05e82990046 0x210401d80518706 0xda029c4650916 0x30c24484870836)) (q (w 0x15c230805280af 0x30c00d8019003a 0x1a7a029c6770cea 0x14c2328057800e) (w 0xcfc01b405f8036 0x7ac0658489090e 0x6c0298057003a 0x1a241bf8050806f))) (q (q (w 0xcec420803b0916 0x7402b803700be 0x14c06b801b00a6 0x27c43dc401b8036) (w 0x119441c82990a12 0x9e42b984d70952 0x1b2a00dc01b0032 0x14dc1ee4015802a)) (q (w 0x76513850b05c2 0xde02481270291 0x1a544c681f70dd1 0x5c00d403b890a) (w 0xf041bf83608093 0x20e404e8023009e 0x1cba011c4190836 0x13e37486bf077a)))) (q (q (q (w 0x13c011c4bb0045 0x1c205841b0092 0x372024c0c30036 0x13e230809d00a2) (w 0x5c06180190976 0x1aca00cc01b0092 0x106c36480171206 0xc411540498816)) (q (w 0x14625d8287027a 0x175c500835d1111 0x1b9c41c829901ba 0x12435384bb03be) (w 0x2a2400380190d96 0x5c01140198036 0x6c0038013083a 0x1e3402740138032))) (q (q (w 0x2a2435380510976 0x6c00380130076 0x1c00c80150032 0x186416487968027) (w 0x289432781070f4a 0x15dc0af8a2f0eb6 0xcda00ac40f083e 0x14b42ab851b0eaa)) (q (w 0x11bc25840178a6a 0x660e784fb0222 0xcda011c1030b99 0xee27b80cd10a2) (w 0x18fa024c1250f09 0x13e405854d01a2 0x1aa42818263066d 0x14e17c83ce80a3))))))))) (q (q (q (q (q (q (q (w 0x5e47a84f7002d 0x5a02bc7430ced 0x11e422a40178b0e 0x1c2433b405f88ea) (w 0x112421b833680c3 0x90412885fc80c7 0xea416087a480cb 0x19e1e283c90b2e)) (q (w 0x142034c26f0c41 0x1461f6843d00be 0x13e222804f0461 0x1ae090818d0295) (w 0x1b611f891d0cd9 0x1be0ac84df01ed 0x23d2038c22511e9 0x6e433b4017802e))) (q (q (w 0x4e009867680e7 0x1de17185830df9 0x1da005c00b0cfd 0x3a203bc9db0166) (w 0xc8c118407d80a2 0x21e23a83368103 0x72a03ec07d0101 0x23631483b1065e)) (q (w 0x23e51783410bfd 0xdbc0fe80170a45 0xba427b852d0a6a 0xa6c40940178aca) (w 0x11cc04740918a1a 0x1161208841008a 0x1e2a047c0fd0c7d 0x17b408580011472)))) (q (q (q (w 0x6642bb809300ca 0x40c2e6865d0cfe 0x1c340867d0596 0x5c416540018cf2) (w 0x173433f40658cba 0x4165801f0206 0x19e400386810cfa 0x26e1ba86808003)) (q (w 0x10d42d3409f800e 0x12a427b83510fb6 0x15942b98329081a 0x1ec04640a18776) (w 0x17f40b0862b0a86 0xefc20081670442 0x82c110830480f7 0x6413d81671026))) (q (q (w 0x8fc33d825b007e 0x7d4329807b0036 0x419483070126 0x15cc254835103be) (w 0x19f4050867f0aee 0x19cc33c80070d02 0x28400f867e8033 0x1a0433e86730032)) (q (w 0x19ea00cc679000e 0x1c340880b06ea 0x6400080830cf2 0x6c040867a8003) (w 0x4fc49740018002 0x433e403f848a 0x22ca000c3070cf2 0xf441458281072e))))) (q (q (q (q (w 0x19fc2bb82490e22 0x1c34080190002 0x1f433f40018cf2 0xa344e583d10cf6) (w 0x1a0400c8001048a 0x19f41838679000e 0x19ca00cc2290003 0xc1c33e83d705ea)) (q (w 0x64340407b8002 0x6000861100f6 0x75c00084b9002d 0xc1c33d80130cfe) (w 0x19cc005800109b2 0x1a0200bc679000e 0x6633c80070dfe 0xc4285862f04d9))) (q (q (w 0xae433b827b1026 0x19b411c808f01fa 0x664485865d0bfa 0xc6003868113be) (w 0x22c042812b0bad 0x1ee26c808f0cda 0x132c161850b07e9 0x1ec33b860705ce)) (q (w 0x277c30085fd0c06 0x1ee26c80070d02 0x90411680e10421 0xc403d82911082) (w 0x1c34080190cf6 0x5c33981d70cf2 0x19e200cc00103be 0x14433d8019013e)))) (q (q (q (w 0x13c33640318cf2 0x19dc00d87d70cf6 0x19e418381df0062 0x21c200dc67f0032) (w 0x103c4348731090e 0x188a018c577144e 0xefc146865f008a 0x22cc1248711068e)) (q (w 0x11600386810aee 0x11433b8a5d016d 0x1c4445983470062 0xe642bb82490063) (w 0x1a0400080190036 0x5a00cc679000e 0x19e40038681003e 0xfc00c40178032))) (q (q (w 0x19e40038681002e 0x6cc4b28812802f 0x1a5c17182c30192 0x5c001838d09b2) (w 0x5a00cc00109b2 0x1a0400084d900ee 0xd9437740198032 0x14dc29c80951356)) (q (w 0x25cc2348109067a 0x292c0328777015a 0x94426c82e303be 0x15dc38987788037) (w 0x6c1ef8468803f 0xe3400c82e303be 0x426c80170006 0x5e01187768003)))))) (q (q (q (q (q (w 0x2e439782d50049 0x8e42b2840d09ee 0x2c33d8013002e 0x426e83070ce6) (w 0x185c01440198cfe 0x173427b85630172 0x420684a909c2 0x8e04f867a8037)) (q (w 0x6633f80190036 0x227c15f87970b95 0x21dc23283630536 0x15a403182d9013a) (w 0x15dc20684a909c2 0x1d4433683070026 0x426e867d0032 0x1f62012c0070d02))) (q (q (w 0x15a42dc805300be 0xa61d983ed011e 0xfec239842501b1 0x2a2437386f3029e) (w 0xfe00081df0976 0x1a0420680290cee 0x19f400c8573000e 0xe52012c0250cf6)) (q (w 0x6401286730492 0x6600386810cfa 0x61c04e84110f19 0x19b42b280f50b4e) (w 0xc1c00984f700f2 0x1c3408019003a 0x19ec00084dd0cf2 0x6200ec67f0016)))) (q (q (q (w 0x400386810092 0x7633c801d0ce6 0x5626e80150bfd 0x11c435086350e69) (w 0x540488465113e 0x742bb80190002 0x9633c80070d02 0x18d40f082930175)) (q (w 0x18f40488711068e 0x19ec047866d04a6 0x15dc00c83bf004a 0x19e40038681003a) (w 0xfc34040258ce6 0x19e40128677000e 0xe640184025803a 0x15dc00c80250492))) (q (q (w 0x19e40038681003a 0x1da41b387388033 0x5b4127814d0cda 0x27c33980170472) (w 0x1374183801b0cf6 0x400c81050cf2 0x3ac22740178cfe 0x22c04285d108ca)) (q (w 0x64082803702fe 0x426e80070d02 0x112c016401b8cf2 0x19ec009801b0cda) (w 0x19e418386730016 0x19f433f800109ba 0x6dc5424013802e 0x6433c80070d02))))) (q (q (q (q (w 0x6404c80130002 0x1fbc1c640138002 0x426e80130006 0xf5c18382f4802f) (w 0x5c34040198026 0x5e33e86730032 0xe3400b84850081 0x4c00084dd0006)) (q (w 0xde401a851c8033 0xc1c00c867b0037 0x4c000867d07ae 0x6410686808033) (w 0x4c001838d002e 0x180200bc00109ba 0x137400183ad002a 0x1340358730802b))) (q (q (w 0x137416181910056 0x3241618625002a 0xb8c26e80030d2e 0x66171869c802b) (w 0x137400989db024a 0x64200ec0170002 0x54196801f009a 0xc34b80c90586)) (q (w 0x1a0200ac2e309ba 0xe3400b8015003a 0x426e80130006 0x158c206803a8003) (w 0x5620f866a8027 0x19dc2bb87df0cd9 0xb3423c8086802f 0xfc41678059017e)))) (q (q (q (w 0x7417b8666803b 0x19d41b48017051a 0x7600386810002 0x19cc07e85550945) (w 0x1c3408017003a 0x19d41ce83f106d2 0x40dc40178002 0x5c33d801d8352)) (q (w 0x5e33c80070d02 0x1c340892f0ce5 0x98c39f8336803f 0x96281844504ee) (w 0x943368247003d 0x201c33981af038a 0x433a800b07e2 0x107424d401f8cfe))) (q (q (w 0x1a02012c677047e 0x7c33d80071396 0x1ca014c679002e 0x1194000866d149a) (w 0x19cc03480070d02 0x19fc00086750052 0x19e400b801f0cf6 0xae31086728053)) (q (w 0x8e4015801f0045 0x19d400b867f0052 0x19b200bc6790002 0x24010401f804a) (w 0xf5c00086750cf6 0x2cc1854023802e 0x19d4167802308ba 0x12012c0170002))))))) (q (q (q (q (q (q (w 0x94014c6810372 0xe9c17640258002 0x117403984bf0006 0x8c012867d0002) (w 0x5e0008029002e 0x19f2011c4bf0719 0x433a803d126e 0x19ec0038681002e)) (q (w 0x940dc8020804b 0x8633d80010cea 0x19e40038681003a 0x19f411c8012803b) (w 0x1b41438049027a 0x5c00086750012 0x7a009c0070d02 0x19cc310823904de))) (q (q (w 0x2400e867f0026 0x8400086750cf2 0x29643d180328027 0xe9c22e857709b6) (w 0x19dc34083250006 0x4c01181b9000a 0x601080170002 0xe4423e840911e5)) (q (w 0x407240038022 0xd641ff81670023 0x12a41a9840d06a2 0x4e000856b0ae6) (w 0x19b200bc197001d 0x9a4255872f01ea 0x1c34083750ce6 0x19ea00ec67f0002)))) (q (q (q (w 0x19e433f801d00a2 0x1c200ec67f016a 0x7e000811305d2 0x8600082611115) (w 0x7433d84ef0385 0xa1c1ba80010cf2 0xacc00e40238ce6 0x3dc07f805c804b)) (q (w 0x18fc1d7815900de 0x44c00982e903ae 0x19ec00082170012 0x85c03a866d004a) (w 0x408986790046 0x9ec42940099376 0x7437f867a8027 0x10c2dc86628047))) (q (q (w 0xf6433e8573081a 0x8c1f686f308a6 0xecc00e81b909ba 0x244dd80010cf2) (w 0xe43a280168013 0x75c1d7815901ee 0x4089856b05d2 0x165c11e8014802f)) (q (w 0x61c29784f30b32 0xb7c3b78575026e 0x15bc288835706d6 0x2a3c1fe8639006a) (w 0x4270835306f2 0x19e4383867a802b 0x8e0048681000e 0x5e33986db002d))))) (q (q (q (q (w 0x19f2011c0010046 0x6e417480030c8e 0x5c34080070cf2 0x5e00080090046) (w 0x19f417a80150ce5 0x1a0400386790636 0x7433d81b9060e 0x6200ac0170012)) (q (w 0x19f409282e30026 0x137418386790036 0x1c00b80150372 0x1cd2003c0090d02) (w 0x26a004c0fb01da 0x40044013800a 0x561d5802e8013 0x19ca009c0070025))) (q (q (w 0xe43a44017869e 0x1c4407b81590472 0x19fc02b867303ae 0x1b6c17481130ad6) (w 0x1c00b8001000e 0x1434080010226 0x6a433f4017800e 0x6600380050d02)) (q (w 0x6433982690c41 0x31c00a40198002 0x1c7c16083830f46 0x29422b80670f4a) (w 0x137402d84610e6a 0x15dc33b80570cea 0x5600080070cfe 0x5240d6804b0335)))) (q (q (q (w 0x1e340008125006e 0x19f42ba840b144e 0x7ec08183cb0e5e 0x19cc26e8269069e) (w 0x5427b86770cea 0x1c00286810032 0x4c33c8001002e 0x19dc00289a88027)) (q (w 0x3a009c013000e 0x40ea80970e02 0x3c02a8026801f 0x85c100872301ee) (w 0x1c2b581d503ae 0x3e00082e90226 0x19da00ac00101c5 0xe440234017800e))) (q (q (w 0x4c33d801f0c2e 0x42b540198002 0x7600081188037 0x1cda00fc0010db5) (w 0x412c40238002 0x9e0008352804b 0x44a014c00103a9 0x4096402b8002)) (q (w 0x6600c867e8003 0x19fc00980230cf5 0x199c0d78a408047 0x16cc28480f31422) (w 0x19b40058673050e 0x4c27b80230cf6 0x1a02005c0190cfe 0x6c33d858f0112)))))) (q (q (q (q (w 0x2c33f8013000e 0x18bc3d28a688017 0x5bc00484250826 0x15dc409850d0a16) (w 0xa1c00380050d02 0xba400286810056 0x2600b800b000e 0x1bc03088d10ba5)) (q (w 0x7c0eb800f02b2 0x1434080090ce6 0xba401584b9000e 0x247c1ec40098016) (w 0x1c002868109b6 0x176443a83c6801f 0x1e8c23581d108b6 0xb4c173854103ce))) (q (q (w 0x4940be820b041e 0x19d414c84db0aee 0x14340800f07e2 0x19ec00b800b000e) (w 0x19ec03f80090026 0x59a002c0170026 0x19ea004c011030e 0xc74012400b8026)) (q (w 0x8433e8007004e 0x19fc25f84f701d2 0x10940048730801f 0x1cd44e78a69066e) (w 0x1dcc27984f906ca 0x204c284802502de 0x12a4003801b050e 0x15cc2068577004e)))) (q (q (q (w 0x1c00f80008013 0x27e43cd876e8003 0x270419b4013899e 0x227c0b384530022) (w 0xa400985090a2a 0x18d2008c57301fa 0x142419c8813052e 0x7405c802505b6)) (q (w 0x1cd400a80a509e6 0x4433680610486 0x15cc00486730002 0x19e42bb803d081a) (w 0x1384001800d0d02 0x3c33e84a9004e 0x1400b80070036 0x16))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h60 h64 h76 h91 h114 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2573559 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1335,(R u37 Z2290 37),Z3524⟩,⟨(R u65 Z443 65),Z1557,Z2425,(R (R Z3939 u12 12) u76 76)⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1814 u97 97),(R u120 Z2795 120),(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1109 85),Z2020,(R u57 Z3124 57),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1447,Z2344,Z3651⟩,⟨Z505,(R (R Z1600 u79 79) u91 91),(R Z2486 u128 128),Z4027⟩,⟨Z943,Z1858,Z2851,Z943⟩,⟨(R u85 Z1166 85),(R u120 Z2056 120),Z3204,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1507,Z2369,Z3767⟩,⟨(R (R Z670 u69 69) u79 79),Z1723,Z2610,Z4103⟩,⟨Z995,(R u37 Z1910 37),(R u57 Z2928 57),Z995⟩,⟨(R Z1206 u56 56),Z2135,(R Z3259 u128 128),(R Z1206 u56 56)⟩⟩,⟨⟨Z287,Z1533,Z2390,Z3870⟩,⟨(R u15 Z737 15),Z1771,(R u120 (R u114 Z2674 114) 120),Z4139⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1970 37),(R u121 Z2945 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3412,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1339,Z2325,Z3598⟩,⟨Z469,(R u15 Z1561 15),Z2450,Z3949⟩,⟨Z900,Z1822,Z2806,Z900⟩,⟨(R u21 Z1130 21),(R Z2034 u56 56),(R u121 Z3138 121),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1461 21),Z2348,Z3666⟩,⟨Z512,Z1620,(R u121 (R u114 Z2516 114) 121),Z4038⟩,⟨(R u27 Z954 27),Z1870,(R u120 Z2891 120),(R u27 Z954 27)⟩,⟨(R u85 Z1170 85),(R u57 Z2070 57),(R Z3208 u128 128),(R u85 Z1170 85)⟩⟩,⟨⟨Z151,Z1513,Z2373,Z3794⟩,⟨Z684,(R (R Z1737 u33 33) u50 50),(R (R Z2618 u59 59) u179 179),Z4112⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1932 101),(R u121 Z2932 121),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1217 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3263,(R u120 Z1217 120)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1539,(R u15 Z2395 15),Z3908⟩,⟨(R u15 Z780 15),Z1782,(R u120 Z2680 120),Z4167⟩,⟨Z1076,(R Z1983 u167 167),(R u121 (R u114 Z2980 114) 121),Z1076⟩,⟨(R u121 Z1268 121),Z2221,Z3488,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2333,Z3613⟩,⟨Z479,(R u27 Z1566 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3954⟩,⟨(R u114 Z922 114),(R (R Z1839 u44 44) u164 164),(R u120 Z2837 120),(R u114 Z922 114)⟩,⟨(R u21 Z1141 21),(R u120 Z2045 120),Z3158,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1482 85),Z2358,Z3694⟩,⟨(R u15 Z530 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u114 Z2590 114),Z4049⟩,⟨Z969,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u120 Z2909 120) u128 128),Z969⟩,⟨Z1187,(R Z2086 u33 33),Z3227,Z1187⟩⟩,⟨⟨(R Z163 u12 12),Z1518,Z2379,Z3817⟩,⟨Z709,Z1753,Z2643,Z4117⟩,⟨Z1020,(R u101 Z1937 101),(R u121 Z2936 121),Z1020⟩,⟨Z1222,Z2167,Z3321,Z1222⟩⟩,⟨⟨Z400,Z1543,(R u15 Z2401 15),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u15 Z787 15),Z1796,(R u120 Z2692 120),(R u15 Z787 15)⟩,⟨(R u21 Z1081 21),(R u101 Z1995 101),(R u121 Z3037 121),(R u21 Z1081 21)⟩,⟨Z1305,Z2254,Z3495,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1442 u91 91) u124 124),Z2340,Z3639⟩,⟨Z492,(R u27 (R u15 Z1572 15) 27),(R Z2482 u128 128),Z4022⟩,⟨(R u114 Z929 114),Z1845,(R u120 Z2841 120),(R u114 Z929 114)⟩,⟨(R Z1154 u151 151),(R u120 Z2051 120),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,Z2365,Z3746⟩,⟨(R u15 Z619 15),(R Z1656 u128 128),Z2594,Z4070⟩,⟨(R (R Z988 u81 81) u91 91),Z1905,(R u57 Z2924 57),(R (R Z988 u81 81) u91 91)⟩,⟨Z1194,(R u121 Z2102 121),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1194⟩⟩,⟨⟨Z186,Z1527,(R u15 Z2386 15),Z3825⟩,⟨(R u15 Z727 15),(R u114 Z1758 114),(R u60 Z2655 60),Z4126⟩,⟨Z1037,(R u37 Z1959 37),(R u121 Z2940 121),Z1037⟩,⟨(R u120 Z1227 120),Z2183,Z3327,(R u120 Z1227 120)⟩⟩,⟨⟨(R u1 Z414 1),Z1547,Z2413,(R (R Z3930 u12 12) u76 76)⟩,⟨Z817,Z1801,(R u120 (R u114 Z2791 114) 120),Z817⟩,⟨(R u85 Z1104 85),(R u101 Z2000 101),(R u57 Z3111 57),(R u85 Z1104 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2275 u76 76) u124 124),Z3517,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1336,(R Z2299 u173 173),Z3525⟩,⟨Z459,(R u27 Z1558 27),(R Z2430 u79 79),Z3943⟩,⟨Z883,(R Z1815 u97 97),(R u114 Z2796 114),Z883⟩,⟨(R u85 Z1111 85),Z2022,(R Z3129 u53 53),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1449 21),Z2345,Z3661⟩,⟨(R Z506 u76 76),(R (R Z1605 u79 79) u91 91),(R Z2487 u128 128),Z4032⟩,⟨(R u27 Z944 27),Z1865,(R Z2858 u117 117),(R u27 Z944 27)⟩,⟨(R u85 Z1167 85),(R u120 Z2057 120),(R Z3205 u128 128),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1510,Z2370,Z3769⟩,⟨Z671,Z1725,Z2613,Z4104⟩,⟨Z996,(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z996⟩,⟨Z1213,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3260 u128 128),Z1213⟩⟩,⟨⟨Z288,Z1536,(R u15 Z2391 15),Z3871⟩,⟨(R u15 Z743 15),Z1773,(R u114 Z2676 114),Z4140⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),(R u121 (R u114 Z2977 114) 121),(R u85 Z1060 85)⟩,⟨(R u57 Z1245 57),Z2217,Z3415,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1340,Z2329,Z3601⟩,⟨Z476,Z1562,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3950⟩,⟨(R (R Z906 u17 17) u50 50),Z1824,Z2823,(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1131 21),(R Z2035 u56 56),(R u121 Z3143 121),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1462 21),Z2351,Z3668⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u114 Z2586 114),Z4041⟩,⟨(R u27 Z956 27),(R u37 Z1873 37),(R (R u120 Z2906 120) u128 128),(R u27 Z956 27)⟩,⟨(R u85 Z1171 85),(R u57 Z2074 57),Z3209,(R u85 Z1171 85)⟩⟩,⟨⟨Z157,Z1515,Z2374,Z3800⟩,⟨Z687,Z1749,(R (R Z2619 u59 59) u179 179),Z4113⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1933 101),(R u121 Z2933 121),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1218 120),Z2164,Z3317,(R u120 Z1218 120)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1540,(R u15 Z2398 15),Z3917⟩,⟨(R u15 Z781 15),Z1785,(R u120 (R u114 Z2685 114) 120),(R u15 Z781 15)⟩,⟨(R u21 Z1077 21),(R u101 Z1985 101),(R u121 (R u114 Z2981 114) 121),(R u21 Z1077 21)⟩,⟨(R u121 Z1271 121),Z2222,Z3489,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2335,Z3632⟩,⟨(R Z480 u12 12),(R u15 Z1569 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3959⟩,⟨(R u114 Z924 114),(R (R Z1842 u44 44) u164 164),(R u120 Z2838 120),(R u114 Z924 114)⟩,⟨(R u21 Z1142 21),(R u120 Z2047 120),Z3168,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1484 85),Z2359,Z3701⟩,⟨(R u27 (R u15 Z531 15) 27),Z1649,(R u114 Z2591 114),Z4067⟩,⟨Z972,(R u101 Z1889 101),(R (R u120 Z2910 120) u128 128),Z972⟩,⟨Z1188,(R u121 Z2093 121),Z3231,Z1188⟩⟩,⟨⟨Z173,Z1519,Z2382,Z3820⟩,⟨Z718,(R u114 Z1754 114),Z2644,Z4122⟩,⟨Z1027,(R u101 Z1938 101),(R u121 Z2937 121),Z1027⟩,⟨(R u120 Z1223 120),Z2168,Z3322,(R u120 Z1223 120)⟩⟩,⟨⟨Z403,Z1544,(R u15 Z2402 15),(R (R Z3925 u12 12) u76 76)⟩,⟨Z791,Z1797,Z2753,Z791⟩,⟨(R u21 Z1083 21),(R u101 Z1996 101),(R u121 Z3039 121),(R u21 Z1083 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2260,Z3496,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1443 u76 76) u91 91) u124 124),Z2341,Z3641⟩,⟨Z495,(R u15 Z1573 15),Z2483,Z4023⟩,⟨(R Z930 u81 81),Z1849,(R u120 Z2842 120),(R Z930 u81 81)⟩,⟨(R u85 Z1156 85),(R u120 Z2053 120),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1501,Z2366,Z3749⟩,⟨(R u15 Z621 15),(R Z1657 u128 128),Z2600,Z4072⟩,⟨Z989,(R u37 Z1906 37),(R u57 Z2925 57),Z989⟩,⟨Z1196,(R u121 Z2106 121),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1196⟩⟩,⟨⟨(R Z188 u76 76),Z1529,Z2387,Z3854⟩,⟨(R u15 Z730 15),(R Z1760 u97 97),(R u60 Z2656 60),Z4131⟩,⟨Z1038,(R u37 Z1960 37),(R u121 Z2941 121),Z1038⟩,⟨(R u120 Z1228 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328,(R u120 Z1228 120)⟩⟩,⟨⟨(R u1 Z415 1),Z1553,Z2414,(R (R Z3931 u12 12) u76 76)⟩,⟨Z818,Z1808,(R u120 (R u114 Z2792 114) 120),Z818⟩,⟨(R u85 Z1106 85),Z2009,(R u57 Z3112 57),(R u85 Z1106 85)⟩,⟨Z1319,(R u37 Z2278 37),Z3519,Z1319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1337,(R u101 Z2304 101),Z3545⟩,⟨Z465,(R u27 (R u15 Z1559 15) 27),Z2435,Z3944⟩,⟨Z894,(R Z1817 u97 97),(R u114 Z2797 114),Z894⟩,⟨Z1128,Z2026,(R u121 Z3132 121),Z1128⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1452 21),Z2346,Z3663⟩,⟨(R Z507 u76 76),Z1606,Z2488,Z4033⟩,⟨(R u27 Z945 27),Z1867,(R u120 Z2888 120),(R u27 Z945 27)⟩,⟨(R u85 Z1168 85),Z2064,(R Z3206 u128 128),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1511,Z2371,Z3773⟩,⟨Z681,Z1727,(R (R Z2615 u59 59) u179 179),Z4105⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1912 37),(R u121 Z2930 121),(R (R Z1010 u28 28) u148 148)⟩,⟨(R u120 Z1215 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3261 u128 128),(R u120 Z1215 120)⟩⟩,⟨⟨Z293,Z1537,(R u15 Z2392 15),Z3872⟩,⟨(R u15 Z744 15),Z1774,(R u114 Z2677 114),Z4152⟩,⟨(R u85 Z1062 85),(R u37 Z1972 37),(R u121 Z2978 121),(R u85 Z1062 85)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2218,Z3417,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u27 Z1355 27),Z2330,Z3602⟩,⟨Z477,(R u15 Z1563 15),(R (R Z2457 u44 44) u176 176),Z3951⟩,⟨(R (R Z908 u17 17) u50 50),Z1830,Z2824,(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1133 21),Z2042,(R u121 Z3144 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1470 u157 157),Z2353,Z3670⟩,⟨(R u27 Z528 27),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u114 Z2588 114),Z4043⟩,⟨(R Z959 u17 17),(R u37 Z1875 37),(R (R u120 Z2907 120) u128 128),(R Z959 u17 17)⟩,⟨Z1180,(R u57 Z2076 57),(R Z3210 u128 128),Z1180⟩⟩,⟨⟨Z160,Z1516,Z2375,Z3810⟩,⟨Z690,(R u114 Z1750 114),Z2641,Z4114⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1934 101),(R u121 Z2934 121),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1219,Z2165,Z3318,Z1219⟩⟩,⟨⟨Z370,Z1541,Z2399,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u15 Z785 15),(R Z1788 u33 33),(R u120 (R u114 Z2686 114) 120),(R u15 Z785 15)⟩,⟨(R u21 Z1078 21),(R u101 Z1986 101),(R u121 Z2982 121),(R u21 Z1078 21)⟩,⟨(R u121 Z1280 121),Z2250,Z3491,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2336,Z3635⟩,⟨(R Z481 u12 12),(R u27 (R u15 Z1570 15) 27),Z2472,Z3960⟩,⟨(R u114 Z925 114),(R (R Z1843 u44 44) u164 164),(R u120 Z2839 120),(R u114 Z925 114)⟩,⟨(R u21 Z1143 21),Z2048,Z3178,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1487 85),Z2361,Z3703⟩,⟨(R u27 Z532 27),(R Z1654 u128 128),(R u114 Z2592 114),Z4068⟩,⟨Z981,(R u101 Z1895 101),(R (R u120 Z2911 120) u128 128),Z981⟩,⟨Z1190,(R u121 Z2096 121),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1190⟩⟩,⟨⟨Z177,Z1521,Z2383,Z3823⟩,⟨Z722,(R u114 Z1755 114),Z2645,Z4123⟩,⟨Z1035,Z1957,(R u121 Z2938 121),Z1035⟩,⟨(R u120 Z1224 120),Z2169,Z3323,(R u120 Z1224 120)⟩⟩,⟨⟨Z405,Z1545,Z2409,(R (R Z3928 u12 12) u76 76)⟩,⟨Z792,Z1798,(R (R (R Z2776 u50 50) u53 53) u56 56),Z792⟩,⟨(R u21 Z1085 21),(R u101 Z1997 101),Z3105,(R u21 Z1085 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2273 u76 76) u124 124),Z3500,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2342,Z3644⟩,⟨Z503,Z1583,(R Z2484 u128 128),Z4024⟩,⟨Z936,Z1855,Z2849,Z936⟩,⟨(R u85 Z1157 85),(R u120 Z2054 120),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1504,Z2367,Z3756⟩,⟨Z651,(R Z1658 u128 128),Z2604,Z4077⟩,⟨Z990,(R u37 Z1907 37),(R u57 Z2926 57),Z990⟩,⟨Z1199,(R u121 Z2109 121),Z3252,Z1199⟩⟩,⟨⟨(R Z189 u76 76),Z1530,Z2388,Z3866⟩,⟨(R u15 Z731 15),Z1765,(R u60 Z2667 60),Z4132⟩,⟨Z1041,(R u37 Z1961 37),(R u121 Z2942 121),Z1041⟩,⟨Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3351,Z1235⟩⟩,⟨⟨(R Z429 u137 137),(R u27 Z1554 27),Z2416,(R (R Z3933 u12 12) u76 76)⟩,⟨Z819,Z1811,(R u120 Z2793 120),Z819⟩,⟨(R u85 Z1107 85),Z2011,(R u57 Z3117 57),(R u85 Z1107 85)⟩,⟨Z1325,(R u37 Z2284 37),Z3521,Z1325⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1338,(R u101 Z2311 101),Z3547⟩,⟨Z466,(R u27 Z1560 27),Z2439,Z3946⟩,⟨Z897,Z1818,(R u114 Z2798 114),Z897⟩,⟨Z1129,Z2029,(R u121 Z3137 121),Z1129⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1456 21),Z2347,Z3665⟩,⟨(R Z509 u76 76),Z1608,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4035⟩,⟨Z946,Z1869,(R u120 Z2889 120),Z946⟩,⟨(R u85 Z1169 85),(R u57 Z2067 57),(R Z3207 u128 128),(R u85 Z1169 85)⟩⟩,⟨⟨Z141,Z1512,Z2372,Z3774⟩,⟨Z683,(R (R Z1735 u33 33) u50 50),(R (R Z2616 u59 59) u179 179),Z4107⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1913 37),(R u121 Z2931 121),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1216,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3262 u128 128),Z1216⟩⟩,⟨⟨(R Z296 u69 69),Z1538,Z2394,(R (R Z3895 u12 12) u76 76)⟩,⟨Z777,Z1775,(R u120 Z2679 120),Z4153⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1974 37),(R u121 Z2979 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2219,Z3420,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2332,Z3604⟩,⟨Z478,(R u27 (R u15 Z1565 15) 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3952⟩,⟨Z920,Z1831,(R (R Z2829 u53 53) u56 56),Z920⟩,⟨(R u21 Z1140 21),(R u120 Z2043 120),(R u121 Z3150 121),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1475 85),Z2356,Z3689⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u114 Z2589 114),Z4048⟩,⟨Z968,(R u37 Z1879 37),(R u120 Z2908 120),Z968⟩,⟨Z1182,(R u57 Z2080 57),Z3211,Z1182⟩⟩,⟨⟨(R Z162 u12 12),Z1517,Z2377,Z3816⟩,⟨(R Z695 u142 142),(R u114 Z1752 114),Z2642,Z4115⟩,⟨Z1016,(R u101 Z1936 101),(R u121 Z2935 121),Z1016⟩,⟨(R u120 Z1221 120),Z2166,Z3319,(R u120 Z1221 120)⟩⟩,⟨⟨(R Z377 u136 136),Z1542,(R u15 Z2400 15),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u15 Z786 15),(R Z1791 u33 33),(R u114 Z2689 114),(R u15 Z786 15)⟩,⟨(R u21 Z1080 21),(R u101 Z1987 101),(R u121 Z3036 121),(R u21 Z1080 21)⟩,⟨Z1288,Z2251,Z3493,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1431,Z2339,Z3637⟩,⟨Z491,(R u27 Z1571 27),Z2474,Z4019⟩,⟨(R u114 Z927 114),(R (R Z1844 u44 44) u164 164),(R u120 Z2840 120),(R u114 Z927 114)⟩,⟨(R u21 Z1144 21),(R u120 Z2049 120),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1493 85),Z2362,Z3742⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R Z1655 u128 128),(R u114 Z2593 114),Z4069⟩,⟨(R (R Z983 u81 81) u91 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57),(R (R Z983 u81 81) u91 91)⟩,⟨Z1193,(R u121 Z2100 121),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1193⟩⟩,⟨⟨Z183,Z1524,Z2385,Z3824⟩,⟨Z723,Z1756,Z2647,Z4124⟩,⟨Z1036,Z1958,(R u121 Z2939 121),Z1036⟩,⟨(R u120 Z1226 120),Z2170,Z3325,(R u120 Z1226 120)⟩⟩,⟨⟨(R u1 Z408 1),Z1546,Z2411,(R (R Z3929 u12 12) u76 76)⟩,⟨Z793,Z1799,(R u120 (R u114 Z2790 114) 120),Z793⟩,⟨(R u85 Z1103 85),(R u101 Z1998 101),(R u57 Z3106 57),(R u85 Z1103 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2274 u76 76) u124 124),Z3505,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2343,Z3645⟩,⟨Z504,Z1588,(R Z2485 u128 128),Z4025⟩,⟨(R u27 Z941 27),Z1857,Z2850,(R u27 Z941 27)⟩,⟨(R u85 Z1159 85),Z2055,Z3192,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1506,Z2368,Z3765⟩,⟨Z654,Z1712,Z2607,Z4078⟩,⟨Z992,(R u37 Z1908 37),(R u57 Z2927 57),Z992⟩,⟨(R Z1205 u56 56),Z2117,(R Z3258 u128 128),(R Z1205 u56 56)⟩⟩,⟨⟨(R Z191 u76 76),Z1532,(R u15 Z2389 15),Z3868⟩,⟨(R u15 Z734 15),Z1770,(R (R Z2670 u50 50) u56 56),Z4134⟩,⟨(R u21 Z1046 21),(R u37 Z1969 37),(R u121 Z2943 121),(R u21 Z1046 21)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3359,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z434 65),(R u15 Z1556 15),Z2420,(R (R Z3938 u12 12) u76 76)⟩,⟨Z823,(R Z1813 u97 97),(R u120 Z2794 120),Z823⟩,⟨(R u85 Z1108 85),Z2016,(R u57 Z3118 57),(R u85 Z1108 85)⟩,⟨Z1331,(R u37 Z2287 37),Z3522,Z1331⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2504948 : Store4 := (node (node (node (node (node (lf 57349) (lf 630853) (lf 3178785) (lf 57349)) (node (lf 10268876947) (lf 132506252353741) (lf 139650191573046) (lf 10268876947)) (node (lf 11611218085) (lf 17114587355) (lf 11611218085) (lf 11611218085)) (node (lf 1450033) (lf 140203907735727) (lf 1450033) (lf 1450033))) (node (node (lf 1105927) (lf 5436399685) (lf 3244331) (lf 1105927)) (node (lf 14429659287) (lf 51682885648406) (lf 14429659287) (lf 14429659287)) (node (lf 127005875314855) (lf 61029808365639) (lf 127005875314855) (lf 127005875314855)) (node (lf 3959873587) (lf 811091) (lf 3959873587) (lf 3959873587))) (node (node (lf 1677795333) (lf 6241787981) (lf 3211601) (lf 1677795333)) (node (lf 17593863929864) (lf 4501428942933745877018) (lf 17593863929864) (lf 17593863929864)) (node (lf 483375) (lf 860263) (lf 483375) (lf 483375)) (node (lf 855785096552431766) (lf 7248511036) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 13892722831) (lf 16040714439) (lf 3219847) (lf 13892722831)) (node (lf 999903581619568790) (lf 53332690001999) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1433647) (lf 15906480301) (lf 1433647) (lf 1433647)) (node (lf 1564735) (lf 3162371) (lf 1564735) (lf 1564735)))) (node (node (node (lf 9798992004) (lf 1630279) (lf 3326241) (lf 9798992004)) (node (lf 47830433718291) (lf 679955) (lf 1966192) (lf 47830433718291)) (node (lf 25841275035655) (lf 53332689952801) (lf 25841275035655) (lf 25841275035655)) (node (lf 26941055115281) (lf 1974385) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 2617434119) (lf 5436383241) (lf 3178801) (lf 2617434119)) (node (lf 14429642899) (lf 122060287959190) (lf 14429642899) (lf 14429642899)) (node (lf 1035927981531652230) (lf 495453140528414790) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4093943829) (lf 1040507) (lf 4093943829) (lf 4093943829))) (node (node (lf 92918464454791) (lf 7315628109) (lf 3342687) (lf 92918464454791)) (node (lf 7969822190145161576584) (lf 6510321755) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12483674284) (lf 860201) (lf 12483674284) (lf 12483674284)) (node (lf 101717107875993) (lf 69827176546398) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 7674638256168252850312) (lf 7583965263) (lf 117657945423896) (lf 7674638256168252850312)) (node (lf 158331889188880) (lf 69825364418639) (lf 158331889188880) (lf 158331889188880)) (node (lf 4228243495) (lf 62129856897103) (lf 4228243495) (lf 4228243495)) (node (lf 1432213954964701238) (lf 3227907) (lf 1432213954964701238) (lf 1432213954964701238)))) (node (node (node (lf 4630585349) (lf 5839052807) (lf 3309861) (lf 4630585349)) (node (lf 47832446984211) (lf 6174687300) (lf 139652339056726) (lf 47832446984211)) (node (lf 56627600613383) (lf 53332488618016) (lf 56627600613383) (lf 56627600613383)) (node (lf 11216124826914795126800) (lf 508966138500743216) (lf 11216124826914795126800) (lf 11216124826914795126800))) (node (node (lf 13355786375) (lf 57179973926920) (lf 3350935) (lf 13355786375)) (node (lf 14429905047) (lf 14564376728) (lf 14429905047) (lf 14429905047)) (node (lf 468400752277372964) (lf 130857454854342) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 4026826772) (lf 8523833403) (lf 4026826772) (lf 4026826772))) (node (node (lf 92919001391241) (lf 8707854109071898083468) (lf 3178861) (lf 92919001391241)) (node (lf 1532059) (lf 6510321741) (lf 1532059) (lf 1532059)) (node (lf 7315267629) (lf 16175145129) (lf 7315267629) (lf 7315267629)) (node (lf 4094124083) (lf 141304358887615) (lf 4094124083) (lf 4094124083))) (node (node (lf 1220629) (lf 5436448785) (lf 100066832859176) (lf 1220629)) (node (lf 1843361) (lf 140202833862875) (lf 1843361) (lf 1843361)) (node (lf 7449600047) (lf 69826438291535) (lf 7449600047) (lf 7449600047)) (node (lf 12819325111) (lf 3326211) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 10000343173) (lf 12027736550504854511622) (lf 3309863) (lf 10000343173)) (node (lf 10256777044238822162438) (lf 1761367) (lf 139653412798566) (lf 10256777044238822162438)) (node (lf 10847144907794660253702) (lf 9445746397716005126304) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 132503030800529) (lf 9445818463007429755056) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1140924423) (lf 745551) (lf 3195211) (lf 1140924423)) (node (lf 18143619768329) (lf 6241869907) (lf 18143619768329) (lf 18143619768329)) (node (lf 128105521160359) (lf 130857387475110) (lf 128105521160359) (lf 128105521160359)) (node (lf 34088551858198) (lf 8188166236) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 112711552868493) (lf 7449731143) (lf 3285391) (lf 112711552868493)) (node (lf 990879889287708812) (lf 123160135155916) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 15906250925) (lf 7584194605) (lf 15906250925) (lf 15906250925)) (node (lf 1548349) (lf 140203706269886) (lf 1548349) (lf 1548349))) (node (node (lf 1677893637) (lf 7583965201) (lf 131952670539816) (lf 1677893637)) (node (lf 1351717) (lf 140202833862863) (lf 1351717) (lf 1351717)) (node (lf 11745419407) (lf 140203907735783) (lf 11745419407) (lf 11745419407)) (node (lf 140200551833775) (lf 3227927) (lf 140200551833775) (lf 140200551833775))))) (node (node (node (node (lf 155653) (lf 5167947781) (lf 3211553) (lf 155653)) (node (lf 10268876933) (lf 132505178579089) (lf 1753174) (lf 10268876933)) (node (lf 11342749829) (lf 17114587351) (lf 11342749829) (lf 11342749829)) (node (lf 26941189333009) (lf 140203773452495) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 1543577607) (lf 7047012421) (lf 3260715) (lf 1543577607)) (node (lf 100615582834823) (lf 47834259308566) (lf 100615582834823) (lf 100615582834823)) (node (lf 127004935774343) (lf 61029808365607) (lf 127004935774343) (lf 127004935774343)) (node (lf 3691405331) (lf 811059) (lf 3691405331) (lf 3691405331))) (node (node (lf 1677860873) (lf 7315529805) (lf 3211615) (lf 1677860873)) (node (lf 6789122479188201341064) (lf 14832853147) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 163831125229612) (lf 925801) (lf 163831125229612) (lf 163831125229612)) (node (lf 104465954168982) (lf 2089087) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 927837190414786694) (lf 16040714383) (lf 1179664) (lf 927837190414786694)) (node (lf 999903581619536014) (lf 69825498701911) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 3288719399) (lf 131957301805228) (lf 3288719399) (lf 3288719399)) (node (lf 69823216705591) (lf 3187075) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 1089541) (lf 5839118407) (lf 3178789) (lf 1089541)) (node (lf 30238247673863) (lf 6107619411) (lf 2080894) (lf 30238247673863)) (node (lf 56628003282983) (lf 53332555735073) (lf 56628003282983) (lf 56628003282983)) (node (lf 62125695672361) (lf 508967238281003088) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 4764917767) (lf 57179973926980) (lf 3211583) (lf 4764917767)) (node (lf 118209782145171) (lf 118761685827734) (lf 118209782145171) (lf 118209782145171)) (node (lf 1384489) (lf 495453140528414758) (lf 1384489) (lf 1384489)) (node (lf 4026941476) (lf 1007707) (lf 4026941476) (lf 4026941476))) (node (node (lf 92919001325703) (lf 14832738501) (lf 3228003) (lf 92919001325703)) (node (lf 155035032051730) (lf 761947) (lf 155035032051730) (lf 155035032051730)) (node (lf 1417261) (lf 16175145191) (lf 1417261) (lf 1417261)) (node (lf 12416630952) (lf 69827176546366) (lf 12416630952) (lf 12416630952))) (node (node (lf 7674638256168252833928) (lf 62128917192783) (lf 123155503644696) (lf 7674638256168252833928)) (node (lf 158336117121040) (lf 12913153249393756520526) (lf 158336117121040) (lf 158336117121040)) (node (lf 3154436111) (lf 62129856897071) (lf 3154436111) (lf 3154436111)) (node (lf 1432213954964701230) (lf 3252619) (lf 1432213954964701230) (lf 1432213954964701230)))) (node (node (node (lf 2483200005) (lf 6912794631) (lf 3162407) (lf 2483200005)) (node (lf 47832446984199) (lf 6174687252) (lf 131956428636256) (lf 47832446984199)) (node (lf 56628540203047) (lf 141302345441441) (lf 56628540203047) (lf 56628540203047)) (node (lf 132503030849681) (lf 9445818464107210014928) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 13356032135) (lf 57179973910536) (lf 3227975) (lf 13356032135)) (node (lf 1253401) (lf 15034163352) (lf 1253401) (lf 1253401)) (node (lf 468396903785332744) (lf 130857454854310) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 1499191) (lf 8255283261) (lf 1499191) (lf 1499191))) (node (node (lf 9731940485) (lf 1695823) (lf 3309933) (lf 9731940485)) (node (lf 1794203) (lf 761933) (lf 1794203) (lf 1794203)) (node (lf 4094009381) (lf 131957033582760) (lf 4094009381) (lf 4094009381)) (node (lf 4501284810151336230938) (lf 140754603065566) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 1677893651) (lf 62128917192781) (lf 1376296) (lf 1677893651)) (node (lf 15100813465) (lf 15101321435) (lf 15100813465) (lf 15100813465)) (node (lf 4058562945784431820814) (lf 69826438291503) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 140200551866551) (lf 3350935) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 13221568645) (lf 127008023109831) (lf 3326247) (lf 13221568645)) (node (lf 10268893331) (lf 52232641470487) (lf 139654083887216) (lf 10268893331)) (node (lf 10847144912193109417990) (lf 23757373539) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 450611) (lf 1007715) (lf 450611) (lf 450611))) (node (node (lf 1677795335) (lf 181425459019852) (lf 3244363) (lf 1677795335)) (node (lf 17593863946260) (lf 8255152219) (lf 17593863946260) (lf 17593863946260)) (node (lf 8560081976655523119240) (lf 1908841) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 30239925518358) (lf 8188166204) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 918828891648401540) (lf 7449862223) (lf 3342703) (lf 918828891648401540)) (node (lf 990895282853200020) (lf 1826911) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12684992653) (lf 1639371844329504812) (lf 12684992653) (lf 12684992653)) (node (lf 499771) (lf 141304358904033) (lf 499771) (lf 499771))) (node (node (lf 1677893637) (lf 101553901350691461298487312) (lf 139649252048936) (lf 1677893637)) (node (lf 3020234789) (lf 17114603743) (lf 3020234789) (lf 3020234789)) (node (lf 12819226767) (lf 132507192058063) (lf 12819226767) (lf 12819226767)) (node (lf 17114325175) (lf 3277079) (lf 17114325175) (lf 17114325175))))) (node (node (node (node (lf 141838207991812) (lf 565253) (lf 3244321) (lf 141838207991812)) (node (lf 1237015) (lf 712787) (lf 1835104) (lf 1237015)) (node (lf 1368103) (lf 1843297) (lf 1368103) (lf 1368103)) (node (lf 62125695688745) (lf 1080995317645164718) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 2617319431) (lf 4765294601) (lf 3309867) (lf 2617319431)) (node (lf 118207768879239) (lf 51682885550102) (lf 118207768879239) (lf 118207768879239)) (node (lf 127005875364007) (lf 56631493189671) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094058517) (lf 679987) (lf 4094058517) (lf 4094058517))) (node (node (lf 2751602697) (lf 6241755205) (lf 3293535) (lf 2751602697)) (node (lf 7969714099905612644488) (lf 122060556427418) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1433773) (lf 7584161833) (lf 1433773) (lf 1433773)) (node (lf 101167352037526) (lf 69827243532351) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1187857) (lf 1712209) (lf 100065759117336) (lf 1187857)) (node (lf 1318945) (lf 69825498701903) (lf 1318945) (lf 1318945)) (node (lf 4228259887) (lf 1957999) (lf 4228259887) (lf 4228259887)) (node (lf 69823216672815) (lf 3195139) (lf 69823216672815) (lf 69823216672815)))) (node (node (node (lf 1409359877) (lf 6912860231) (lf 3195173) (lf 1409359877)) (node (lf 47830433718279) (lf 5839151123) (lf 123159664394326) (lf 47830433718279)) (node (lf 30239321546759) (lf 53332622934096) (lf 30239321546759) (lf 30239321546759)) (node (lf 62125695639569) (lf 508967238281003056) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 4765048839) (lf 43985163288584) (lf 3277119) (lf 4765048839)) (node (lf 12282159239) (lf 122060220711062) (lf 12282159239) (lf 12282159239)) (node (lf 22542605918217) (lf 468430992672604198) (lf 22542605918217) (lf 22542605918217)) (node (lf 4026941460) (lf 1007675) (lf 4026941460) (lf 4026941460))) (node (node (lf 92918464454789) (lf 13758931085) (lf 3309923) (lf 92918464454789)) (node (lf 155037179535378) (lf 6510321741) (lf 155037179535378) (lf 155037179535378)) (node (lf 3288703013) (lf 15638257833) (lf 3288703013) (lf 3288703013)) (node (lf 12416516248) (lf 69827176415294) (lf 12416516248) (lf 12416516248))) (node (node (lf 3422740499) (lf 6510223437) (lf 131951596797976) (lf 3422740499)) (node (lf 1319065) (lf 12913288357932669026382) (lf 1319065) (lf 1319065)) (node (lf 7449468967) (lf 69826572574799) (lf 7449468967) (lf 7449468967)) (node (lf 1432213954964668462) (lf 3260675) (lf 1432213954964668462) (lf 1432213954964668462)))) (node (node (node (lf 4630683653) (lf 56630687948871) (lf 3211559) (lf 4630683653)) (node (lf 10256632912558071889926) (lf 5503483924) (lf 139653010145376) (lf 10256632912558071889926)) (node (lf 56628003266567) (lf 8302034753247350751392) (lf 56628003266567) (lf 56628003266567)) (node (lf 97318390276241) (lf 8892402629997261095088) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 1122313) (lf 647245) (lf 3293511) (lf 1122313)) (node (lf 18143619768341) (lf 1794139) (lf 18143619768341) (lf 18143619768341)) (node (lf 468400752277372936) (lf 1071984270166769830) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 34638307680279) (lf 8255152189) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 11611021453) (lf 6376005711) (lf 3342701) (lf 11611021453)) (node (lf 12550627475) (lf 15101305051) (lf 12550627475) (lf 12550627475)) (node (lf 7315234853) (lf 1941613) (lf 7315234853) (lf 7315234853)) (node (lf 12819341499) (lf 140754602934462) (lf 12819341499) (lf 12819341499))) (node (node (lf 1677893651) (lf 7584096337) (lf 123156577386536) (lf 1677893651)) (node (lf 10805780625) (lf 140202833862871) (lf 10805780625) (lf 10805780625)) (node (lf 16040468655) (lf 13503521126143398363182) (lf 16040468655) (lf 16040468655)) (node (lf 17114325179) (lf 3162391) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 13221601413) (lf 127008023044231) (lf 3162411) (lf 13221601413)) (node (lf 118207768879251) (lf 52232641372183) (lf 118207768879251) (lf 118207768879251)) (node (lf 127005338443943) (lf 129757942939812) (lf 127005338443943) (lf 127005338443943)) (node (lf 483379) (lf 1007699) (lf 483379) (lf 483379))) (node (node (lf 2751537159) (lf 14631420108) (lf 3293515) (lf 2751537159)) (node (lf 13745371906056) (lf 6376087635) (lf 13745371906056) (lf 13745371906056)) (node (lf 8560118009301034107016) (lf 7584161895) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 34088551759894) (lf 8188035132) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 9731956871) (lf 6375989263) (lf 3252619) (lf 9731956871)) (node (lf 990895282853150860) (lf 53332690034775) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 15906218125) (lf 16175177933) (lf 15906218125) (lf 15906218125)) (node (lf 499757) (lf 17249059056) (lf 499757) (lf 499757))) (node (node (lf 204821) (lf 132506252353743) (lf 1490998) (lf 204821)) (node (lf 2751766533) (lf 140202699612375) (lf 2751766533) (lf 2751766533)) (node (lf 16040583343) (lf 132507192058031) (lf 16040583343) (lf 16040583343)) (node (lf 17114325167) (lf 3244315) (lf 17114325167) (lf 17114325167))))) (node (node (node (node (lf 1106053) (lf 13691822212) (lf 3293473) (lf 1106053)) (node (lf 30238247673875) (lf 745555) (lf 1884262) (lf 30238247673875)) (node (lf 30239724216359) (lf 53332690051105) (lf 30239724216359) (lf 30239724216359)) (node (lf 62125695688721) (lf 1144046262788145326) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 4764803079) (lf 5436399625) (lf 3326251) (lf 4764803079)) (node (lf 118209782161559) (lf 999917878962077846) (lf 118209782161559) (lf 118209782161559)) (node (lf 819750800968704134) (lf 61029808136231) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 3422855189) (lf 67076786634802) (lf 3422855189) (lf 3422855189))) (node (node (lf 2751668233) (lf 7315497029) (lf 3318163) (lf 2751668233)) (node (lf 7969822190145161576596) (lf 1810525) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1532079) (lf 7584161833) (lf 1532079) (lf 1532079)) (node (lf 104465886920854) (lf 69826438225983) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 26940249612297) (lf 6510223439) (lf 1245208) (lf 26940249612297)) (node (lf 53328528744465) (lf 69825364451415) (lf 53328528744465) (lf 53328528744465)) (node (lf 7449485359) (lf 69826572574823) (lf 7449485359) (lf 7449485359)) (node (lf 1432179320012849198) (lf 3219847) (lf 1432179320012849198) (lf 1432179320012849198)))) (node (node (node (lf 2483101701) (lf 6912925767) (lf 3227941) (lf 2483101701)) (node (lf 47832447000599) (lf 6241689621) (lf 131955757547606) (lf 47832447000599)) (node (lf 56628540153895) (lf 53332622835744) (lf 56628540153895) (lf 56628540153895)) (node (lf 11215841098488869093392) (lf 508967238012370992) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 10134560903) (lf 57179302821896) (lf 3326271) (lf 10134560903)) (node (lf 14429642887) (lf 123709622509721) (lf 14429642887) (lf 14429642887)) (node (lf 26940786647049) (lf 495453140528185382) (lf 26940786647049) (lf 26940786647049)) (node (lf 3355738132) (lf 8523833435) (lf 3355738132) (lf 3355738132))) (node (node (lf 92919001325701) (lf 15906480269) (lf 3342691) (lf 92919001325701)) (node (lf 1269907) (lf 794717) (lf 1269907) (lf 1269907)) (node (lf 4094042157) (lf 132506789404841) (lf 4094042157) (lf 4094042157)) (node (lf 4228358203) (lf 69826371108926) (lf 4228358203) (lf 4228358203))) (node (node (lf 84672462880915) (lf 7583965261) (lf 139648178307096) (lf 84672462880915)) (node (lf 1319057) (lf 12913288357382577635406) (lf 1319057) (lf 1319057)) (node (lf 4228243471) (lf 69826572574767) (lf 4228243471) (lf 4228243471)) (node (lf 11732696719070832541742) (lf 3293443) (lf 11732696719070832541742) (lf 11732696719070832541742)))) (node (node (node (lf 4630814725) (lf 56630687883271) (lf 3227943) (lf 4630814725)) (node (lf 10256777027746147745798) (lf 6174572564) (lf 131956831289446) (lf 10256777027746147745798)) (node (lf 56628540137479) (lf 9445746397716005191840) (lf 56628540137479) (lf 56628540137479)) (node (lf 132503030833321) (lf 9445818464106941382832) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 22541129293831) (lf 745549) (lf 3162443) (lf 22541129293831)) (node (lf 13745439023113) (lf 6376104027) (lf 13745439023113) (lf 13745439023113)) (node (lf 468400752277356552) (lf 127558852591782) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 34088551858214) (lf 7315628093) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 13758505101) (lf 6375989319) (lf 3244399) (lf 13758505101)) (node (lf 846764701211852940) (lf 15101305037) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 7315365933) (lf 7584194637) (lf 7315365933) (lf 7315365933)) (node (lf 104466222637210) (lf 1153061708313116862) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 172051) (lf 6510223377) (lf 126455112319016) (lf 172051)) (node (lf 15100813465) (lf 15101321431) (lf 15100813465) (lf 15100813465)) (node (lf 12819226791) (lf 13503584177088541343790) (lf 12819226791) (lf 12819226791)) (node (lf 12819292335) (lf 3211543) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 7231862348606289805445) (lf 117661570228358) (lf 3195179) (lf 7231862348606289805445)) (node (lf 12282175639) (lf 51682885648454) (lf 12282175639) (lf 12282175639)) (node (lf 100616656707719) (lf 1892455) (lf 100616656707719) (lf 100616656707719)) (node (lf 417811) (lf 1007667) (lf 417811) (lf 417811))) (node (node (lf 1140924421) (lf 5436448837) (lf 3342667) (lf 1140924421)) (node (lf 17593863946248) (lf 8255168603) (lf 17593863946248) (lf 17593863946248)) (node (lf 483373) (lf 7584161895) (lf 483373) (lf 483373)) (node (lf 105015777091751) (lf 67077457805372) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 11745239183) (lf 16040730831) (lf 3187075) (lf 11745239183)) (node (lf 999887088542466190) (lf 69825498701915) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8707709976289488437388) (lf 16175177901) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12685099180) (lf 17248944352) (lf 12685099180) (lf 12685099180))) (node (node (lf 172037) (lf 132505178595473) (lf 131953610063926) (lf 172037)) (node (lf 1315075283132653572) (lf 14967070935) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 16040452239) (lf 140203907735759) (lf 16040452239) (lf 16040452239)) (node (lf 1613893) (lf 3293467) (lf 1613893) (lf 1613893))))))
set_option maxRecDepth 65536 in
private def p2504948 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3224ec20f053d 0xa14150449f8752 0xee41ce82908943 0x12961ce83cc8947) (w 0x66c253c07d0359 0x79408381b68953 0x102c21080ff0286 0xf841f483e307d6)) (q (w 0xd9c1e544ab800a 0x12be1d282a0895b 0xa4a258c19b0371 0x6fc09444b3850a) (w 0x3cc064412982ee 0x12d62308438837f 0x52225bc285053d 0x3cc24241fd83fa))) (q (q (w 0x12ee0fd81c08973 0x11f225ec1fb0385 0x119c25fc4730392 0x130e17b82a88983) (w 0x252262c39d0791 0xfdc04b44c787ee 0x5bc0b581b68993 0x5be07680de82d7)) (q (w 0x10f2265c19b035d 0x50c11d8425088e 0x50c1f98426899b 0x47e08f81c0884f) (w 0xa521fcc45d07f1 0x7cc0a444cf850a 0x13461d783cc83e7 0x50a269c3a50529)))) (q (q (q (w 0xb1c1de4425884a 0x135e1d483bc89ab 0xd76132835d0729 0x20c1cac0810011) (w 0x136e171829e89b3 0x6da26ec1e1036d 0x11741f444df8336 0x138e002842109c3)) (q (w 0x10ea272c2090455 0x138611d800509c2 0x141f283e7098d 0x131e0cd81aa87cf) (w 0xfc2273c28509b5 0xea41dc43f187e6 0x13a61d0829487e7 0xe4a275c2750621))) (q (q (w 0x8c20acc39702b2 0x11c1c9c34704ea 0x13b604782a4872f 0x13b2277c19b0375) (w 0xd1c09a44ed85c6 0xfac1f48004868f 0x6bc1d2829287d3 0x13c606880e087d7)) (q (w 0xd6a279c2470771 0x8ec21b83e308a2 0x13d608e8148886f 0x50a27bc07d0995) (w 0x11c11844e389c6 0xfae03e83ea89f3 0x50a27dc19b0359 0xe8c0db44218842))))) (q (q (q (q (w 0xa4c1ce83b889fb 0x140607280c089ff 0xef221dc43b0475 0x6ba281c291073a) (w 0x1f40d7450589a6 0x14261cf83cc8a0f 0xf861f183e10009 0xa921f1c08f0545)) (q (w 0x1f4259450b810a 0xa141f1450d859e 0x10ae21581e687c7 0xef2287c0790181) (w 0xf62288c1ad073e 0x484239451383ea 0x30a28bc47d0a2b 0x7741dd4519813e))) (q (q (w 0xd4061451b86b2 0x12d4221451d810a 0x13aa177c2ef0476 0xb3c18844b5859e) (w 0xd1e02383468a3f 0x8c2290c2790721 0x17c034452384f2 0xaae05582aa80bf)) (q (w 0x1332292c261070d 0xcb2293c37106e6 0x43c19745298742 0x14b61d483c88a57) (w 0x660648019018d 0xa8a064c2790465 0x3440eb45298a52 0x14be1b3852c83af)))) (q (q (q (w 0x121a9c33906a5 0x83c15143f187e2 0x7ce0fc81f28a63 0xe320fcc2f50551) (w 0x5e4071453386ce 0xf2a0bcc1f70382 0x7f41ea45358752 0xf52289c3790a26)) (q (w 0x136229bc14903ea 0xfbc00244d9800e 0xf961f2800487df 0x50a002c3ed0009) (w 0x107c0a143ed883a 0x50e2118142883b 0x8ea20fc4390475 0x10fc11d4423887a))) (q (q (w 0x10e6225831a8477 0xc6a21ec44f0635 0x117c1fa431b889a 0x104e22f841287eb) (w 0x10321f6c45f07d9 0x11841f2440d88c2 0x1076230841c87cb 0x103a20fc461083d)) (q (w 0x117420b440f88ba 0x10ce22e8432882f 0x1221cc45d0871 0x11640a1400588b2) (w 0xffe22383fe8287 0x10d2203c447080d 0x111c2224435888e 0xfbe22383ee887f)))))) (q (q (q (q (q (w 0x10ba211c4470845 0x10c420d442f8862 0x102621884088837 0x3f40cf819d09c5) (w 0xcda218c1b1035a 0x7cc0e144458242 0xa3410883e8888f 0x1482225c2a1054a)) (q (w 0xa1c270444d8686 0x9d4119444f8512 0x117626981ac88b3 0x446085811109c5) (w 0x134222fc08707d1 0x9cc11d446185be 0x141fd426b84d6 0x6e2268c09904e7))) (q (q (w 0x5040f644d38346 0xe940dc414183d2 0x7b608681ba83d3 0xe2a271c3550715) (w 0x22c22f452184b6 0x14e61b3838a88bf 0x7ae0f581430859 0xef229dc1a1074d)) (q (w 0xfbc208453d875a 0x2a405780088a7f 0x5940b383ca8153 0x5940b383ce8a83) (w 0x15161f684288a87 0x53c1e041918322 0x1526181848a8a8f 0xca22a5c02b0659)))) (q (q (q (w 0xa42a5454d84b6 0x153e1d883cc8a97 0x151a2a8c0470181 0xde41ef454782a2) (w 0xdd22a9c3d507b2 0xec41e5445788ae 0x155e0ab84368aab 0xef21bac45b06e9)) (q (w 0x10b40f745598756 0x7c60f8814883df 0x10b60428209054d 0x156e17282df0845) (w 0x157617282df0875 0xab22afc0b10979 0x97c1c345618412 0xe1e106854c84bf))) (q (q (w 0x117c2a6c1170375 0x158e212842107de 0x1ac02e80530011 0xd94195405380d2) (w 0x1761de839b07b2 0x38406f817b00c5 0xabc05084c280c7 0x130e05382a881bf)) (q (w 0x15961b4820d0651 0x11e223bc34108ed 0x1f414944798686 0x15a61b683c88acf) (w 0x226044808d07e1 0x15ae21d823b0896 0x148a2b6c40f0875 0xaf414945238086))))) (q (q (q (q (w 0xde41e942bd856e 0xdfc17c83d68adf 0x15c620780fe85f3 0x14d2057c0af0559) (w 0x5741b1457386ce 0xb1616a82c482bb 0x15e141805700d5 0xaa2141c2cf0521)) (q (w 0x7ec0e342ff85fe 0x15d605381be86c7 0xa8a2bbc4af0375 0x7942664579850a) (w 0xcfc2b2457b83c6 0x1dc03f83f0867f 0x140e16785028acb 0x125e1a08343092d))) (q (q (w 0x12be04784af0371 0xef22bec1d50291 0x5c1f3457f83ba 0x6b40d8819b033e) (w 0xd342224581851e 0x16160aa83c08b07 0x5fe0bf82630709 0x98e0ee85850355)) (q (w 0x24c0dd802d0545 0x16160ff831c870b 0xcca2c3c3ab074d 0x13141504589824a) (w 0x162e123822a898b 0x16361d482e30791 0x87a2c7c2cf0965 0x986222833304c2)))) (q (q (q (w 0x572222c3af074d 0x3bc029415d849e 0xb24166823a80a7 0x11de1a48476849f) (w 0xe9a2c8c0b108f9 0x6d41f88593887a 0x127c108820f0122 0xa14102829f0542)) (q (w 0x2f20dac2850522 0xc5a2cac08f008e 0x7440db42b18562 0x13f419541d1839e) (w 0x2f218bc16702ca 0xe8414944fd811e 0x107c22182ec8b2f 0x2440d181ba8b33))) (q (q (w 0xb4c27982908347 0x1676167830c8b37 0xc622cfc2f50559 0xe3a2d0c28105ae) (w 0x15a22d1c16302da 0x56c2be4569873a 0x5bc06c80db02f6 0xa404b40d981c2)) (q (w 0xa9a04bc1b9036e 0x129a017c02f0062 0x106408c4031833a 0xd3419940db87de) (w 0x14fc07f415b8242 0x5ee13a838e82df 0x6ac0d6801302dd 0xf2412a838a854f))))))) (q (q (q (q (q (q (w 0xdcc197441986da 0x159421c8211022a 0x456266823b0876 0x129e174820b053d) (w 0x83c10885650879 0x50e0a181ee8a7f 0x7be091821d066d 0x6e22bec20109c1)) (q (w 0x127a2d2c19b011e 0xd2c19945a785c6 0x16ae21c843a8b53 0x712057c21d015d) (w 0xc8c0db421d814e 0x16b608781b68647 0x6d61d482e30369 0x2f22d6c19b0b59))) (q (q (w 0x16c604285af80fa 0x13ba1acc3590999 0x76c21245b3821e 0x16de04785768b6b) (w 0x142a2c2c0f90b09 0xe9a285c1c70412 0x20c06145b98872 0x16f604882a08b77)) (q (w 0x16fe20a81530839 0x14a2264c3e50991 0xee210bc2170126 0x4da294c3ab0596) (w 0x1dc1f345c1808e 0x17161b584cc8b87 0x158a2e3c3a90775 0x6aa2e4c07900e6)))) (q (q (q (w 0xfb422845cb833a 0x173e0cf84d08b9b 0x9b411982450621 0x174e20380ea8ba3) (w 0x4d22eac1db0061 0x4341f445d782d2 0xadc1dc45d98842 0x76c1dd45db8756)) (q (w 0x53c26643bb875a 0xe3c0a8838a8bbb 0x178616683108bbf 0xe2a2f1c41d0829) (w 0x17961ab83b90482 0x179e12a82570455 0x166a2f1c5e30231 0xe6c19545e9850a))) (q (q (w 0x16ee02785ba8bd7 0x85a2b8c5710841 0x5c41954217822e 0x9cc04b45ed82d2) (w 0x17be16783bc84e7 0x132a2f8c1570721 0x1fc1f445f381fe 0x96c12a838e8beb)) (q (w 0x17e600b81368bef 0xe9a2fdc2570545 0x96429642bb8576 0x156616585588bfb) (w 0x46a2ffc3cd0915 0x46e099813702c6 0xb5616a82d70479 0x8ea16bc02d0265))))) (q (q (q (q (w 0xa7404484f904aa 0x180e100823a8c03 0x181615182250179 0xa7c10582cb0ad5) (w 0xa141498295048a 0xe7c0f085fe8ad7 0x11f428381c10976 0x4400b8133020a)) (q (w 0x21414282950ad6 0x73403e84a1011e 0x180430241c18166 0xa4c14a8245057a) (w 0x8ea0e0c1c1050a 0xb9c17483a90bd2 0x70603e81c08977 0xa1403d82050529))) (q (q (w 0xca408d41c18382 0x133420e825b082a 0xca6099813702c6 0x11ca2b5c2cf0525) (w 0xf6c15841c18382 0x81410584e08563 0x85408584cc89c3 0x17e600885f8842b)) (q (w 0xa1414f802b07cd 0x60c21045ff8942 0x170e03f85c28c03 0x4da302c1c108cd) (w 0x7dc0f8460782a2 0x11120e1c1c303e3 0xa1410084e10a7e 0x83c08d444580ee)))) (q (q (q (w 0x78c2a74609844a 0x66c07d84aa8a9f 0x1dc03f85fe8957 0x85420b811a8bff) (w 0xf3208dc1330842 0xcc210ac3b1039e 0x138220bc34b06f2 0xa4c14a82450596)) (q (w 0x1284142829f0056 0x82c10785aa8c17 0x9141da860d874e 0xa14308c2cb0c1f) (w 0xa54305819f035a 0x182e142829f0526 0x62e0c581850841 0x184e16982cb0875))) (q (q (w 0x18020f9c1f3038d 0x76c2e541898312 0x182c0e085fe8b97 0x138418d82ba8bff) (w 0x66c1498295048a 0x4c2300c20f050a 0x4c20e8c1d10316 0x3f4265460b820e)) (q (w 0xfbc300461580fe 0x180c14846018c2a 0x14fc1d386130756 0xfc410582850336) (w 0x24c300861507d2 0x91c1e043ab8122 0x12841d5829e8c03 0x8c21d5c2850bfe)))))) (q (q (q (q (q (w 0x84427045ff8046 0x9c16b46178402 0xa4011813285af 0xe4216bc2d70546) (w 0x1866135823b048e 0xdda30dc3e70545 0x43c2d6832f02e2 0xafc1d3853f0636)) (q (w 0x116c142819b0472 0xdde1e285928473 0x186a22dc5f706b5 0x1386142819f09c2) (w 0x42c1768527065d 0x107c26684390886 0x4b411844438876 0x5ca2c9c43d065e))) (q (q (w 0x504118812f025a 0xba42c9842f084e 0x110c12a825d04b6 0x76c1da860f074e) (w 0x13840d781ad01f6 0xaf414982d3059e 0x9ea096c285052a 0x8c409a81850306)) (q (w 0x84401e84410212 0xa8a084c41f099a 0x95c0a0c2550bfe 0x3ec0ce81090307) (w 0x504084425d85ae 0x9740d681db0c1e 0xb3c09682d701f6 0xa5415e829305a6)))) (q (q (q (w 0x46c1944109850a 0xe8c0ce81dd02c6 0x6bc0d88133026e 0x42400080fd0022) (w 0xa4c14a82bd05a6 0x18241514001850a 0xb5c1f2841507ce 0x1dc03f8285034e)) (q (w 0x184c1f385fa8213 0x1fc14282d707d2 0x69c084829100ee 0xe9a084c001050a) (w 0xa8c30b853f057e 0xa1403b807f07ce 0x4b61bc85a88237 0x42600081090235))) (q (q (w 0x180414281830b31 0xb5c0d484d70ab2 0x4142828f0212 0xd6a08dc1c10756) (w 0x84401e84530726 0xb741e082470846 0x3ec0d4811b05c2 0x4147810905ae)) (q (w 0x42614281c10756 0xfec12b80950545 0xa142b280050476 0x8ba002c07700fe) (w 0xb4c0028211007a 0x40848291056e 0x614283ab0382 0x95412d83f10b25))))) (q (q (q (q (w 0xe9c15184430122 0x3ec0ed83b50c1e 0xaf40d682cf05a6 0x185414982950996) (w 0x256142819b070a 0xfa414785e70c25 0x66c1c2809500ee 0x742084c615050a)) (q (w 0x10f42ac810f0352 0xfbc15f8239074e 0x12ec30a807707d2 0x66c1c280950aca) (w 0x182c212411b850a 0x3a40d481db0312 0x91c18882630782 0x66c11d82ed047e))) (q (q (w 0x116c1e041418892 0x66c0d580fb025e 0x594098412f846a 0x774212810709be) (w 0xe9c1d6812f0352 0x96c118852b087a 0x46c0a0825704aa 0x12ec20081090522)) (q (w 0xf841f783e908aa 0x70404a80770aca 0x66c1c286150756 0x134a000c001050a) (w 0x13741eb40958122 0x14ac19683650746 0x4ac0004109821e 0x24c10882a28003)))) (q (q (q (w 0x4be16985988237 0x14c20a0c3ad0a75 0x4d20b2c0c3010a 0x5a429a41838046) (w 0x15ec2cc418982da 0x7462b38466834f 0x8e62cc82550a41 0x3a401cc0390461)) (q (w 0x186420485650c2e 0x61c074423f80ee 0x8ec266840901d3 0xf042a383ad048e) (w 0xa44275823f077a 0xd7c18e4187850a 0x74212ec3510202 0x27c223427b850a))) (q (q (w 0x46c2b2860285af 0xa1416b847d0653 0xb5c19484c085af 0x12f216bc0b3050a) (w 0x3a42104329813e 0x130419440e9880a 0x3a41f4811b08fa 0xc2411f818703b6)) (q (w 0x52c12e848909d6 0x7fc00a807705ae 0xa1417082dd0506 0x3a6059800108e6) (w 0x38406b81d503bd 0x214004805b019e 0x14c402780510096 0x1684289848702ca)))))))) (q (q (q (q (q (q (q (w 0x1c416d828501da 0x7fc12e848507b6 0xafc1c3859880b7 0x5541df40e18736) (w 0x14da0a5c1ab054e 0x76c0ee842102c2 0x144c24380e10296 0x66c08d83e90402)) (q (w 0x97402d84c100ee 0xa1414881ff002a 0x2cc000847305b6 0x3a4242848907b6) (w 0xcba02dc48b04f6 0x14fc18d811306d6 0xafc1d9823881c3 0x1084070c0e1074e))) (q (q (w 0xfa41f782a703b6 0x11f40cd811b04c6 0x1dc00a82010652 0x402d82850522) (w 0x52e13d848b01d2 0x38411a823705d9 0x1dc00a83ef0336 0xa1408d85650892)) (q (w 0xfa415381db0842 0x13040cd811b04c6 0xa4400a80770296 0x414280e900b6) (w 0x12cc13d80b30916 0x3861cf81aa80b7 0x11aa074c3250231 0x3841de414b80fa)))) (q (q (q (w 0x5960e4832881c3 0x61e151851d0461 0x16c15b82cf025d 0x1212097c3e304ae) (w 0x47a0eac05b059e 0x159414a40a38146 0x166417682450892 0x4e418e411f856e)) (q (w 0x6c407c84bd06c6 0x12241c58355076e 0xadc2cc825b04aa 0x7fc07882b1060a) (w 0xa64233807d052a 0x75416382db050a 0x11f402d82d30c0a 0x95c14282a3010a))) (q (q (w 0x16c15b82d30b32 0x3fa09cc1d5060a 0x59423941df8816 0x160c243416588fa) (w 0x8e6104820f046b 0x4e609c800102c9 0x8cc1158027023d 0x7740ef411f8bce)) (q (w 0x8142c084cb07c2 0x166412a811f051e 0xa8c04882d3056e 0xadc000859904ae) (w 0xb4c142811b060a 0x75402d8139025e 0x3a607483a680b7 0x36202dc05b0915))))) (q (q (q (q (w 0x184414f40cf819e 0x3660d68293052a 0x170a08fc07d08cd 0xa7a097c02b00fa) (w 0x11f423981398472 0x59602d8001050a 0xa4430b853f0b0d 0xfa414f820b0c26)) (q (w 0xa140b2819b0236 0x75603f807700b6 0xa140b2819b01b1 0x46202dc1d500b6) (w 0xb2c30640d982d2 0x22604484ba82cb 0x6ec1e281e501d1 0x26c06740e98372))) (q (q (w 0xa54006822e8137 0x8142be40cf840a 0x1d403d83f083ab 0x77e1b783ca80eb) (w 0x8441518023045d 0xa141d481648417 0x160c292815a82cb 0x8cc01a8518847f)) (q (w 0x1c400280ed0482 0xb9c142820b052a 0x95605981c900b6 0x47e142811f0529) (w 0xa4408f825508f9 0x12fc061411f850a 0x141208233006a 0xa5414880710416)))) (q (q (q (w 0x11c423a809f01e6 0xa1408f81c10c0a 0x16c17382e30002 0x7c42788148800b) (w 0x7060bc825d023f 0x242b981e10145 0x56c26c8081090e 0xc64132825f030e)) (q (w 0x70424483dd0472 0x7fc02d83c3050a 0x3cc04f8179058e 0x27e16d80050392) (w 0x76c1d385e90229 0x135c25981a503ba 0x27c02d82850752 0x121402d82e705d2))) (q (q (w 0x59204fc05b05c6 0x11f2051c617033e 0x224233409f813e 0xb9c10280a30546) (w 0x27c14283a90bd2 0x27c0e8805b000a 0x160008473050a 0x1fc044c3e90c25)) (q (w 0x27e14a829100ee 0x1600282850271 0x11f208ac41d0855 0xb2c0514005800a) (w 0x129c1d485e9013e 0x14239409f850a 0x54c07f40058002 0x6e420d83768147)))))) (q (q (q (q (q (w 0xa1414e820f01d2 0x90411540e98336 0xfc40ea823b0273 0x3a415180cf0122) (w 0x14142811b0002 0x602d82e905ce 0x46c25b809f00b5 0x60008005050a)) (q (w 0x16c17382e903a9 0xa4c03b811b0522 0x27e00282850002 0xa4c04f8445096d) (w 0x46c0cd80010522 0x6002805b050a 0x1618e815d003d 0x8aa00fc37d0665))) (q (q (w 0xb3c0da405b8486 0x33e1ab8358813f 0x2f2074c26509c9 0xd9419a415d8076) (w 0x38c0bf83d882cb 0x5e600b845c81c7 0x5fe16982cb0999 0x16720c3c5cd06b5)) (q (w 0x7d427841b584ea 0x8fc0fb81c68383 0x8240b241d18242 0x7c60f881c682cb) (w 0x12aa08cc5bf0231 0x11c2d741f781fa 0x13dc05184a88417 0x9561a084868473)))) (q (q (q (w 0x122212fc3490001 0x64c02f427b8686 0x64e0fa81fc80bf 0x6aa0fac3690b89) (w 0x7fc22e41fd81f6 0xa3e19e85328507 0x155214ec113062d 0x20404d42a383c6)) (q (w 0x10e02180c08137 0x6ba158c1570719 0xd2423c42b781fa 0x136c1048336857f) (w 0xb760be823e85af 0x6ba170c34308fd 0x5341c842ed833e 0x484130431782aa))) (q (q (w 0xd94285833484c3 0xe7425283c903c2 0x56a16bc2e305ae 0xebc16042dd85ba) (w 0x6b2160c2e70516 0xd9419c4325833a 0xca615284c50412 0x73c0b4803b0231)) (q (w 0x6e40dd84fd09f6 0x466047819b0996 0xa840f2828d01b5 0xcd604784af0aee) (w 0x115a19cc02d0549 0xa94262844b04b2 0xa840b884a484b3 0xcd212cc259098a))))) (q (q (q (q (w 0xa9604785770672 0xa8201cc2790071 0x16f2150c2e70516 0x41c26f428d851a) (w 0x24c0f6433583ca 0x7b6140823c8127 0x15ba19cc42706e9 0x78c212433d85e2)) (q (w 0xd8e1a4847286b3 0x11f213fc27f0479 0x4c07f4235846a 0xdd61a1849a86d7) (w 0x14c21bbc3410931 0x53414741e983d2 0xdf6020822e851f 0xb620bac1750275))) (q (q (w 0xdec19842c38586 0xdee03c83e885b3 0xd6a1c2c1070bb1 0x117c0dd4247848e) (w 0x66c0398079070a 0x1040cd85ce870f 0x2ec06081ad0046 0x8241b283528727)) (q (w 0xb941b683ce86a7 0xe0c10d8330873b 0x14b40b2829e8663 0x105c019812c82cb) (w 0x7f60ee81fc8067 0xa4c0118011089d 0xe0e05d80c1052e 0x4e21d5c0010905)))) (q (q (q (w 0x1fc1394139848a 0x17d2139c19b00ee 0x84c19743af80ee 0xa2414943b3822e) (w 0x15140c743bf80ee 0x8041ab84a2878b 0xe7c1da81ac8793 0xb4e16983c8876b)) (q (w 0xb621e4c26d0bc1 0xa405f42d98436 0x1cc1bd40bf8076 0xf3e0ed838486f7) (w 0x26a1ebc3490b81 0x5340d8409b81da 0x2a4154414d829e 0x7b613e81ec87bb))) (q (q (w 0xf8e020803b07d1 0x87e20b8033043d 0xb621f3c54b0a99 0x9c10c42d98696) (w 0xc3210cc22b0466 0x7ba1fdc2e504ce 0xf8c21d41ef869a 0x7412682068813)) (q (w 0x1e400784ca803b 0x5f40e3424d8a1e 0xc62092c1250b12 0x5f613282290a02) (w 0x6ea18cc3a50235 0x16a06cc1b901b2 0x4e41f783f30406 0x16e1b98527084a))))))) (q (q (q (q (q (q (w 0xa6c0d083230281 0x2540f482e700b6 0x25610b820f093e 0xa3424e828b00b5) (w 0x85c04a81e3078e 0x90c2c5405b841e 0x14b204ac13907e6 0x1cc176413982e2)) (q (w 0x6861ed833c8283 0xde40d081ed02b1 0xf520acc3db0676 0xbc409d813d0252) (w 0x81c003823d0036 0x4041cc827d0502 0x11dc0cb835f04ba 0x64c1ed833b02b2))) (q (q (w 0xf6c17d83d50002 0x1e00083430912 0x108c30980cb0581 0x78c18d843907fe) (w 0x68c0cd81b7074e 0xea418f8285020a 0xafc14c826105c2 0x6e00084970676)) (q (w 0x66c065c5ab074d 0xb8400d816505ce 0xafc19d829904c2 0xea42f48497063e) (w 0x6e1428001094e 0x66c17080ad03a1 0x48c0b282e70196 0xea42f484a70036)))) (q (q (q (w 0xafc24b8375063e 0x6e000833b050a 0x8ec0ea8565099d 0x5942f484a705ce) (w 0xe7c000833b050a 0x2b60918021033e 0x129c0b282e70845 0xea42f483a70636)) (q (w 0xcec142848b015a 0x1c091831f0002 0x2b41b18000815b 0xfcc2bf835a815b) (w 0x1dc2b2808908aa 0x75203bc3a900fe 0xb2c2bc80cb00da 0xa1426782930446))) (q (q (w 0x12fa036c0010bd2 0x22623280010692 0x240d284d50135 0x48e03880c3009e) (w 0xb1c2dd809b0011 0x3cc04481230526 0xcec14c826108ca 0x15e404280ad0002)) (q (w 0xa7c17380cb05b6 0xc7c1d485e9094e 0x2260008363050a 0x22423d82610901) (w 0xa641a482110236 0x1c000833b050a 0x8442bc4089815a 0x1b2044c089011a))))) (q (q (q (q (w 0x1b614284a70752 0x1b2046c0070915 0x129c18f838900ee 0x2341d485e9050a) (w 0x1e003801b0112 0x1e00382550001 0x7742e38155098d 0x1de003848280db)) (q (w 0xcba044c2570bf9 0xb12046c16902e2 0xc9c262409b81a6 0x32e18083d4815b) (w 0xa4c143828903a9 0x2740fc40d3852e 0xd6c29440f3855e 0x13e2091c4550476))) (q (q (w 0x740af41298692 0x58c0b3832e8277 0xc3412183b882b3 0xb7c067415f85a2) (w 0x5960208232819f 0xf120aec08b02b9 0x5461c5838f02a2 0xa52062c0a10189)) (q (w 0x91427941a1889e 0x24e18c80928347 0x15ea0d2c1a30999 0x71a0e8c4a50ad2) (w 0x7a60f780090156 0x4ca0f6c247052d 0x22c0fb84cb016e 0x137c2d981e3010e)))) (q (q (q (w 0xbcc04d40b7821e 0x44c14e81728137 0x44e0f2816b06e6 0x14f20b5c24d08bd) (w 0x16bc237417383b6 0x80e1aa858483df 0x7742e381550361 0x84608a849e840f)) (q (w 0x85e0d68073054d 0x9ca06bc2c301ad 0x66c0dc81b70052 0x5240ba83328447) (w 0x294004417589ea 0x7741e7423b8552 0xaa2122c1ab0487 0x6ea11dc23b013a))) (q (q (w 0x1652122c19b048a 0x6ec0838421070e 0x66c0fe819b011e 0xe4412081f4820f) (w 0x104411c41bb871a 0x1e405e424187de 0x150c1c742578082 0x155c1f9425d86de)) (q (w 0xea416780950bde 0xe3a04ac2e505be 0x85a130c36f0a82 0xe942834217833a) (w 0x46008800f052a 0x4de1a2818d026d 0x6c2139c45f0179 0xc720bcc07f02f2)))))) (q (q (q (q (q (w 0xe3c118810506a6 0x4d40ff80f906aa 0x32409b844d04f2 0xd0c1c4818d008a) (w 0x3ec0d840458256 0x4de0f181f681f3 0x17720c6c079056d 0xe342ed81cf0a82)) (q (w 0x14b429a85c70832 0x16820fbc3a90bca 0x214156427d81e2 0xa0623982f70416) (w 0x1641b082d504a1 0x16404d823c80b3 0x73410580850386 0x7fc132827908c6))) (q (q (w 0xa04104822f0252 0xd0c0598473008e 0xd42d840598912 0x51c0818175024a) (w 0xb7411f81e9028a 0xf0c02c8121069a 0x82c11a847280b3 0x16410d82ad010a)) (q (w 0x1660d982f7063e 0x73402c855f0915 0x1022090c12b0166 0x8ac165828904d2) (w 0x49614b8295045e 0x7fc0be84e30639 0x40416982d5024a 0xd940e381f307a2)))) (q (q (q (w 0x82403e834302b6 0xd3417b8331055a 0x2c409084730a2e 0x12240d980590916) (w 0x113c0ea837c80b3 0xa1c144826904de 0x8ac10282408243 0x362090c2890242)) (q (w 0x102c20983e1010e 0xa54102819b0472 0xd0c0ae831f0242 0xfa420280ea8243) (w 0x8bc13c8087040a 0x11c09480c1017a 0x1f41a1815d0242 0xc14244820908fa))) (q (q (w 0x49607d86068243 0x33a0a2c24906b5 0x5c426f40cf84c2 0x5141dd414782da) (w 0x2b4152413f827e 0xb8c04785b709da 0x15b407f40ad80f2 0x56e1ed82f8828b)) (q (w 0xfb42ad813908c1 0xfec2288453086e 0xf2a09cc3b706b6 0x55c09c416d828e) (w 0xb3c1f9815f039e 0x4e61d4849f0bde 0x130a0afc2690715 0x1f41114171855e))))) (q (q (q (q (w 0x9842d185ea82eb 0xfbc2da417d86ce 0x166c1198289001a 0x34c21b820104da) (w 0x2541f9821302ae 0xb7c17282cf0bde 0x13ba0abc3a90682 0x58c2f541c38056)) (q (w 0x2ac15641c78a82 0xa1c100856c8157 0xa4c14b801701fe 0x12c20e6c07d07d6) (w 0x35a0f4c4df0052 0x34a06bc01d0496 0x7940b641f3875e 0x86e16784fe82db))) (q (q (w 0x22e043808b07c1 0x13bc2d7802501b1 0x8e420584130116 0x7940368358804b) (w 0x35e06b80dc8117 0x36618a81ff01d1 0x11ca012c19b0049 0xd1400040dd827a)) (q (w 0x4f61bb800081d3 0x1552025c04b08e5 0x96c19c41cf839e 0x8e61ab8538846b) (w 0x82a11fc2bd05d5 0xcfc0e680d30a96 0xfac288859702a6 0x2f2120c34300fa)))) (q (q (q (w 0x10ec06983e30a96 0xaf419f82890402 0xd0c2cb8293052e 0x88c0f480d28493) (w 0x92e114830e8447 0x16a0e3c167038d 0x1ec008405b8682 0x1ee0ca84728023)) (q (w 0x11ca0cac19708e5 0xd34239419786a2 0x96e1a7847284a3 0x11ca0ccc19908e5) (w 0x13c239405180a2 0x1360268472809f 0x11ca024c04908e5 0x47423941c98392))) (q (q (w 0x4060808472823b 0x49a081c10308e5 0x4ac0e541278256 0x77409285c68257) (w 0x49e0bb8126824b 0xb4107825701b5 0x2f400781ae82ef 0x72410e41cb80f2)) (q (w 0x28418180e2841f 0xda40af421d81da 0xca404281c482bf 0xdac0d641c58a2a) (w 0x10740ed819d0b96 0xac05e419d881a 0x3540374027804e 0x5c00a84ca8057))))))))) (q (q (q (q (q (q (q (q (w 0x5e0ed8324802b 0x7a037c20502dd 0x167a00fc25b023a 0x6f410480d5810a) (w 0x42617a810f0212 0x12e025804f0011 0x13e18181fb01c5 0xf52087c4970755)) (q (w 0x11f41ef830303f6 0x17c20b7c10f023b 0x165c19f41bd829e 0x8740f081750446) (w 0x2cc2438489059e 0x43c242829902de 0x119c1678240821f 0x121408784870912))) (q (q (w 0x76403880d6821f 0x7fc00e8503052e 0xae415d401d859e 0x374080844681af) (w 0x2cc23e84c1014e 0xee41cd83e681bb 0xd0421d843703e6 0x8f20b7c19b04c6)) (q (w 0x5bc15a806180c2 0x37407a805700d2 0x9dc231819900a2 0xf24188826504ce) (w 0x3760cb82cf0712 0xd7c080801d0639 0xe041ec401d832e 0x2840c981c10292)))) (q (q (q (w 0x39400e83c30a92 0xd041d5810f01ba 0x80c14b40dd890e 0x1f407ac3eb0436) (w 0x3742338197059e 0x15d206ec485021e 0x3120b7c2af0392 0x12c15784fb00e2)) (q (w 0x64e15781f8818b 0x108420583af0be5 0x5a408b800b07da 0x29427784b10012) (w 0x7740ed8193010a 0x5bc23e80f7018a 0x1dc24380f30096 0xcfc0a240a581ba))) (q (q (w 0x6c41cf83a30a36 0xb4c0bc8559035a 0x57c1db8596818b 0x13a41954117867e) (w 0xe2c0b181590442 0xedc0bf81f50376 0x77408b81cd0596 0x1f41698017018a)) (q (w 0x294243848908ce 0xbd407140a5892e 0x56c065823c818b 0xdfc1e940cb87b6) (w 0xf6c13e809b047a 0x29404dc07705ea 0x5414b40a581ba 0x32206ec07d004a))))) (q (q (q (q (w 0x34265403f807e 0x3600a8459001e 0x3d2007c16b0175 0xb3c06e40bb859e) (w 0x5c0ee85708193 0x168c06ec4fb0996 0xf540f0817509be 0xc0c13a800d07be)) (q (w 0x9ec244847d0532 0xd0c1d5400d890a 0x3600680e38912 0x119c07ac515041d) (w 0xaa208bc0a5001a 0x2cc15985490b22 0x340d983c3022e 0x364002400d81c6))) (q (q (w 0x41404182d5066e 0x7e404284ef01ee 0xabc11d804b0206 0x12241a182f501e6) (w 0x72a002c2510662 0x119c090802501aa 0x11f40cd831f000a 0x32002c00d014a)) (q (w 0x119a002c00500ee 0xbd40b8805980b2 0x1dc0528005001a 0x15241ec4005801a) (w 0x145c0cd81b703c2 0xde41e1812d020a 0x48a006c0a5000a 0x804048826307e2)))) (q (q (q (w 0x46c1488579040a 0x82428b82530336 0xe2420b812d043e 0x12141678483050a) (w 0x3600280a5001a 0x1dc1ed82f50add 0x160528005001a 0x11b2006c0c908d1)) (q (w 0x1ec03540918686 0xf5202ac0ef00aa 0x13a035c5ad03c2 0x43c23e80f10162) (w 0xaa418980c4809f 0x16cc03581e1010a 0x43c17a804f0b5a 0x1c2418487000a))) (q (q (w 0xeb42f7404f821e 0x6140c1406b83b6 0x137c27781eb0992 0xb3c1df806b070a) (w 0xd1414c83c303fa 0x47430a819b0166 0x5cc210407b800a 0x1212042c3bf07d2)) (q (w 0x10b4105407b80f6 0x141598467072e 0x90a03dc30300f6 0x21e1058347010e) (w 0x1ee244807b0909 0x16423e40c581be 0x31403d804f00b3 0x21c22f818a809f)))))) (q (q (q (q (q (w 0x63400b807b8416 0x66c233807d0952 0x122400280c5009e 0x140748483009f) (w 0x21c12f848e810f 0x1412027c005009e 0x21e07e807f0bf2 0xe6c07d85ed0285)) (q (w 0x15aa062c3bd01c2 0x17b409883a10352 0x3140ee81430222 0xb3c1df808700d6) (w 0xf0c2a48552818b 0xf0c0f080c5090e 0x3160028349000a 0x314064c25f0905))) (q (q (w 0xf02062c485000a 0x3561678503048e 0x185401180470991 0xd2409a4023877e) (w 0x7f41c284ef0046 0x18540cd806b077e 0x7b410d4023859e 0xd2400240d9859e)) (q (w 0x1414c802281d3 0x154c2434023818a 0x1401180c8818b 0x9f40654023890a) (w 0x13c1ed81e105f6 0xbd41ea40238046 0x89419640c987b6 0x6a414982970742)))) (q (q (q (w 0x444098813500ba 0xb3c1df808700d6 0xc0c24280c5000a 0x1ac1df838480bb) (w 0x185424282cf09be 0x3160fd847c810f 0x17201ec03d03a9 0xcc093405d818a)) (q (w 0x8c0434033825a 0x4241805d000a 0xb3c0ee80e080bb 0x174242800501f6) (w 0x120c064804e80bb 0x31402e80878002 0x121c0d98032818b 0x3140028109010e))) (q (q (w 0xf6c00084830046 0xca011c04f00ba 0x3a4011403383f6 0x44401b81328047) (w 0x1fc0d483af090e 0x64422880d901aa 0x13c1c4842107da 0x5cc0118547077e)) (q (w 0x121a01bc2cf000a 0x17616783bd0bd6 0xa440d482250265 0xcac0ac83a10ad6) (w 0x121c0b38163059e 0xdc0b1816700ba 0xd2424280050046 0xd7411e4037800a))))) (q (q (q (q (w 0x154c16d82fd061a 0xde4167834b05b2 0x13c0118181006e 0x400284830066) (w 0x8e242804f006e 0x8a019c2730841 0x13c04d80050692 0x8e0738042800b)) (q (w 0x122201bc45f09dd 0x15fc21b4043896a 0x824055404f87e6 0x12e01a804b0462) (w 0x52404e80810055 0xf8c05181408057 0x46008855d081e 0xc3c13382290341))) (q (q (w 0x72405380c280bb 0x14c02f802a80ff 0x118c028819900aa 0x9dc132802b81da) (w 0x10c233851f00a3 0x14e03080688087 0x92a02ac2670a3d 0x113c164829505de)) (q (w 0x1f414c80550706 0x15601d80410792 0xf2414c80110725 0x15402e807d0182) (w 0xf2406080410076 0x15c029401180fa 0x44021405381de 0xb941d4804e8023)))) (q (q (q (w 0x9fc029404385be 0x122a027c19900ae 0x840044053800a 0x1c4040808301a6) (w 0x2410482aa8043 0xd4024804d0462 0x12c03f4009809e 0x39416d830908fa)) (q (w 0x9d40158488806b 0xd4186826504ee 0x8602983fb0042 0x15ec033820108b1) (w 0x7942ef838f02a2 0x88c1e3848903c6 0xfec14c830905be 0xc3413a84888057))) (q (q (w 0xae02980210056 0x55c10084350431 0x7941fd80430116 0xfec14c83090446) (w 0x14418640358712 0x84029802b006a 0x862338011059e 0xfdc14b801507c9)) (q (w 0x66c0f4809702ea 0x854018402b877e 0x6f428481ac806b 0x93c21784cd03ce) (w 0xd416682c900fa 0x9740a8836d04ba 0x242444035806a 0x122c1858307006a))))))) (q (q (q (q (q (q (w 0x39c231800501ca 0x262c8847d05fe 0xfac28881530399 0x122c03e800907f6) (w 0x2cc1598011000a 0xa5a004c021060a 0x4616783bf00de 0x12a427b815d02a6)) (q (w 0x26010807d0012 0x2423e80f504a9 0xcec05d402188ce 0x86010807d0012) (w 0x740f081d70291 0x135c076802b03b2 0xd0c244801f059e 0xc1414c846704aa))) (q (q (w 0x26004802100a6 0x54c03e815d0021 0x24254819b0a0e 0x33c0da40098042) (w 0xfec24483a904ea 0xb3c008c06b07e6 0x8c2010c053003b 0xfec2b0822b007a)) (q (w 0x10a015c2df05b6 0x841c4802b04da 0xefc23e80a700a6 0xe2409c8009059e) (w 0xaa2015c0530042 0xacc09c82db0162 0xc14029847d0056 0x14a010c0210712)))) (q (q (q (w 0x90c0e140118022 0x1b409c8095010a 0xcd41df861509ae 0xb3c008838900a6) (w 0xc72008c0210012 0x6541af81010276 0xae0ee80f88043 0x108201ac20502c9)) (q (w 0x10da01ec1db03ba 0xa5c1dc82870402 0x71c09a40438526 0x9ac11c40498216) (w 0x12b2025c2df0ab6 0x7c2026c3a9022a 0x7240e2404f8a2a 0x156286849480a3))) (q (q (w 0x46202bc2830639 0x178c01b405d815a 0x17400640378842 0x154248400d8012) (w 0x742006c009001a 0xa5413782db050e 0x2c00a803507ba 0x141c2468153004a)) (q (w 0x52c1a1801b0952 0x66c0068493092a 0x44234400d8566 0x34048846b0002) (w 0x33422f83fc801b 0x78c0e982df0962 0x131c00983b10a9e 0x6e0cd81ad00e6))))) (q (q (q (q (w 0x5ea02ac00901c5 0x17e1a08147053a 0x1cc2b18155051d 0x66c26381ad0026) (w 0x7dc1db82488027 0xd9c15180130a5e 0xdec0cd83410226 0xecc0cd81130842)) (q (w 0x1861b382a30682 0x4c030814f0561 0x12541b381130546 0xd040cd80550926) (w 0x12c2974013801a 0x177c1518425084e 0x11bc13a836700be 0xd04009846d08d6))) (q (q (w 0x9c04c400d801a 0xf8c17180bd0462 0x9d40d6819f0a12 0x63c30c401387f2) (w 0xf8c2e8845901ce 0xe74211801300e6 0xfb408a842908c2 0x4e2108425084e)) (q (w 0xea413040318062 0x146a018c2750062 0xc418b81ab073e 0x9c118403184ea) (w 0x69410c40278076 0x45421984610b4e 0xdb41d481db007a 0x9d401881bd06de)))) (q (q (q (w 0x14d41308114807b 0x6f401e81cf0752 0x3424482750062 0x8c2018c48b04f6) (w 0x4a01ec2130076 0xd9c2ef817d042e 0x4e1a08275007a 0x177c00981cf0099)) (q (w 0xd0413a836702fa 0x34018848b0912 0x72006c467090a 0x1214245800d0692) (w 0x6142eb81de801b 0x107420180ea8027 0x146c03e8017003b 0xd2402383a90026))) (q (q (w 0xf603e85508063 0x95a006c0050019 0x121a001c0030132 0xfc075404b80b2) (w 0x109401b8407002a 0x1b41a1801702ba 0x174a01bc3a902da 0x36c045802d0072)) (q (w 0x1cc05a84ef0372 0xea40b6803700f2 0x12a016c19b0686 0x1f40608041004a) (w 0x5fc0424037801a 0xd413080270112 0x146c1a182790a46 0x9e03e80170752)))))) (q (q (q (q (q (w 0xc1401b802d0095 0xb6241848b001a 0x4da019c0170065 0x13bc0dc8245021a) (w 0x6340198073016a 0x9c01840358336 0xd4025800c804f 0xd0c1d480130a36)) (q (w 0x1ec2544013808e 0xc603e80170c2a 0x113c1da819f0b71 0x9a406984d10c26) (w 0xd1c07e85a30052 0x11400e818507ae 0x5c01582d30686 0x4c0f7803100fa))) (q (q (w 0x11c0068305007a 0x9c01e4013805a 0xb40098491003b 0x232009c00d060a) (w 0x18408a817d044e 0x15cc1a180170182 0x9e03e83a90a36 0x10341fa800301fd)) (q (w 0x3ac0d784030802 0x23413c83a30426 0x18408a817d0bda 0x9c1d4851b0ae6) (w 0x122c03e80170686 0xe009800d060a 0xc14001801d0915 0x2001c005001a)))) (q (q (q (w 0xe24480030686 0x45424f82350a69 0x3ac138822c801b 0x115409f40138346) (w 0x24c083807502e6 0xc233401d8b2a 0x9e12b82588007 0xb3c10383fb0085)) (q (w 0x12141d4838900fa 0x62409a40298006 0x32016c3a90a82 0xb4092800d8baa) (w 0xc61c48349008e 0x19406880af00c5 0x8405480eb0292 0x764005824d003e))) (q (q (w 0xbdc254802505b2 0xc140ce840301e2 0x96c1d4816d00da 0x120c0018029090e) (w 0x76402b400b88fa 0x13c010810106be 0x1f412d81b30b22 0x2c0018483090e)) (q (w 0x63403e80328017 0x4941c4800d0336 0x11c1a48003005a 0xec009400b8016) (w 0x5dc17481a7080e 0x9c04583ef017e 0x1e403982a109de 0x1b404785a502da))))) (q (q (q (q (w 0x11f41d4805d0232 0x3600580030712 0x121428b825b05ad 0xc00581b3090e) (w 0x360058007001a 0x341c4801d0061 0x2e02980030016 0x1722006c1db0035)) (q (w 0x95c06e40138336 0xd04089806d0026 0x61c1f9401b8336 0x54119826d0616) (w 0x3c00d845f0172 0xd0408984210026 0x36006806d0336 0xfcc296832101ad))) (q (q (w 0x9c421181870bb6 0x541178233041a 0x3c22f80b901d6 0x1094210801b080e) (w 0x66c1a08113002e 0x36006807d00da 0x8fa007c0090905 0x14d424f843f06e2)) (q (w 0x6b2009c115084a 0x842f681d90746 0x5841b9811f0a6a 0xbdc07881970026) (w 0x11f424183410b22 0x81c00b8389001a 0xc03e800f090a 0x2006c0530016)))) (q (q (q (w 0x36005800d0682 0x45409a83270a69 0x2dc00b802b0322 0x8c1a080470092) (w 0x3ec0a685c0801f 0xc2400b82108027 0x4c2a8800f0252 0xd040238049016e)) (q (w 0x6b41d1854a801f 0x61c2ed40158862 0x10fc1b882eb046e 0x109408a83cd0796) (w 0x3c00a81db0752 0x11c05e80b70092 0xe2402983410026 0x1f4006800b0006))) (q (q (w 0x119c00583410002 0x121424180df0003 0xc00384848007 0x1404f848a800f) (w 0x1c00480070906 0x4028847c800b 0x14c00382e3000a 0x4bc25040058906)) (q (w 0x2e27382e30b1e 0x1600380090009 0x121c23e806d00b5 0x29409e80070b1a) (w 0x29409e4007800a 0x6cc0054005800a 0x1212002c005000e 0x16241800500ee)))))))) (q (w 0x1414c80030012 0x1600884848007 0x31c00c802f0729 0x28415782f7037e) (w 0x1c0b8812a800f 0x1418284b905ee 0xc1a480030002 0x183490756))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2504948 : (runProg 5 (evenMask 217) (s2504948,get4 s2504948 0) p2504948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h78 h79 h96 h100 h114 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u26 := (R (R (R Z4035 u32 32) u90 90) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u42 := (R (R (R Z4068 u32 32) u96 96) u106 106)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u60 := (R (R (R Z4076 u32 32) u96 96) u124 124)
  have u62 := (R (R (R Z4077 u32 32) u96 96) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2504948 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u42 (R u36 Z1723 36) 42),Z3469,(R u1 Z3 1)⟩,⟨(R u78 Z486 78),Z2051,Z4064,(R u78 Z486 78)⟩,⟨(R u114 Z922 114),(R u79 Z2424 79),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1182,Z2841,Z1182,Z1182⟩⟩,⟨⟨Z88,(R u36 Z1819 36),Z3521,Z88⟩,⟨(R u79 Z545 79),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z971,Z2606,Z971,Z971⟩,⟨(R u57 Z1248 57),(R u57 Z2926 57),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u36 Z156 36),(R u37 Z1907 37),Z3690,(R u36 Z156 36)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z2299 u173 173),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1050 21),(R u60 (R u36 Z2655 36) 60),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1388 u89 89),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1996 101),Z3868,(R u79 Z335 79)⟩,⟨(R u79 Z773 79),Z2387,(R u79 Z773 79),(R u79 Z773 79)⟩,⟨Z1129,(R u114 Z2798 114),Z1129,Z1129⟩,⟨Z1553,Z3317,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1765,Z3475,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z516,(R u57 (R u42 Z2074 42) 57),(R (R Z4075 u32 32) u96 96),Z516⟩,⟨Z942,Z2444,Z942,Z942⟩,⟨Z1194,Z2859,Z1194,Z1194⟩⟩,⟨⟨(R u1 Z102 1),(R u36 Z1831 36),Z3545,(R u1 Z102 1)⟩,⟨(R u79 Z551 79),(R (R Z2219 u105 105) u123 123),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z988 u81 81),(R (R Z2615 u59 59) u179 179),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u26 Z1305 26),(R u62 (R u57 Z3106 57) 62),(R u26 Z1305 26),(R u26 Z1305 26)⟩⟩,⟨⟨Z173,(R u37 Z1913 37),Z3757,Z173⟩,⟨Z616,(R u42 Z2330 42),Z616,Z616⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u60 (R u36 Z2667 36) 60),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1428,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1428,Z1428⟩⟩,⟨⟨Z404,(R u36 Z2017 36),Z3930,Z404⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z2399,(R (R (R Z798 u14 14) u15 15) u32 32),(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1140 21),Z2812,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R Z1576 u15 15) u32 32),Z3321,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u36 Z1774 36),Z3495,(R u1 Z39 1)⟩,⟨Z528,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z4132,Z528⟩,⟨Z946,(R (R (R Z2461 u44 44) u64 64) u176 176),Z946,Z946⟩,⟨(R Z1206 u32 32),(R (R Z2885 u64 64) u184 184),(R Z1206 u32 32),(R Z1206 u32 32)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u36 Z1843 36) u44 44) u164 164),Z3613,(R u65 Z118 65)⟩,⟨(R u79 Z557 79),(R (R (R Z2273 u100 100) u106 106) u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2641 u113 113) u123 123),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u57 Z3118 57),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z184,Z1957,Z3810,Z184⟩,⟨(R u79 (R u78 Z647 78) 79),(R u62 Z2343 62),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u21 Z1080 21),(R u114 Z2686 114),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u21 Z1452 21),Z3246,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨Z459,(R u36 Z2024 36),Z4018,Z459⟩,⟨(R u79 (R u78 Z807 78) 79),Z2411,(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1144 21),Z2823,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u79 Z1591 79),Z3327,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1791 u33 33),Z3505,(R u65 Z63 65)⟩,⟨(R Z538 u15 15),Z2170,Z4153,(R Z538 u15 15)⟩,⟨(R Z959 u17 17),Z2485,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1227,Z2911,Z1227,Z1227⟩⟩,⟨⟨(R u36 Z148 36),(R u37 Z1879 37),Z3663,(R u36 Z148 36)⟩,⟨Z570,(R u37 Z2281 37),Z570,Z570⟩,⟨Z1024,(R (R Z2646 u113 113) u123 123),Z1024,Z1024⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z289,(R u37 Z1970 37),Z3823,Z289⟩,⟨(R u78 Z719 78),(R (R Z2376 u106 106) u126 126),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u85 Z1106 85),(R u62 Z2768 62),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1500,(R (R Z3263 u123 123) u125 125),Z1500,Z1500⟩⟩,⟨⟨(R u26 Z473 26),(R u36 Z2030 36),Z4030,(R u26 Z473 26)⟩,⟨Z883,Z2416,Z883,Z883⟩,⟨(R u85 Z1167 85),Z2837,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1597,Z3425,Z1597,Z1597⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u36 Z1725 36),Z3470,(R u1 Z5 1)⟩,⟨(R u78 Z496 78),Z2053,(R (R Z4069 u32 32) u96 96),(R u78 Z496 78)⟩,⟨(R u114 Z925 114),(R u79 Z2427 79),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨Z1188,Z2849,Z1188,Z1188⟩⟩,⟨⟨(R u1 Z90 1),(R u36 Z1821 36),Z3522,(R u1 Z90 1)⟩,⟨Z546,(R (R (R Z2194 u44 44) u59 59) u171 171),Z546,Z546⟩,⟨Z972,Z2607,Z972,Z972⟩,⟨(R u57 Z1251 57),(R u57 Z2927 57),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u36 Z159 36),(R u37 Z1908 37),Z3752,(R u36 Z159 36)⟩,⟨Z612,(R u101 Z2311 101),Z612,Z612⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u60 (R u36 Z2664 36) 60),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1390 u89 89) u123 123),Z3211,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z2000 101),(R (R Z3903 u32 32) u96 96),(R Z349 u69 69)⟩,⟨(R u79 Z775 79),Z2388,(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u21 Z1130 21),(R (R Z2803 u117 117) u126 126),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1566,Z3318,Z1566,Z1566⟩⟩⟩,⟨⟨⟨Z35,(R u36 Z1770 36),Z3488,Z35⟩,⟨Z520,(R u57 Z2076 57),(R (R Z4078 u32 32) u96 96),Z520⟩,⟨Z943,Z2450,Z943,Z943⟩,⟨Z1195,(R (R Z2880 u64 64) u184 184),Z1195,Z1195⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R u36 Z1839 36) u44 44) u164 164),Z3608,(R u1 Z103 1)⟩,⟨Z554,(R (R Z2220 u105 105) u123 123),Z554,Z554⟩,⟨Z989,(R (R Z2616 u59 59) u179 179),Z989,Z989⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u62 (R u57 Z3111 57) 62),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z175,(R u101 Z1936 101),Z3769,Z175⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u62 (R u42 Z2335 42) 62),(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z1076,(R u114 Z2674 114),Z1076,Z1076⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩⟩,⟨⟨Z405,Z2019,Z3931,Z405⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R Z2404 u15 15),(R (R (R Z801 u14 14) u15 15) u32 32),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1141 21),Z2813,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R (R Z1577 u15 15) u32 32),Z3322,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u36 Z1775 36),Z3498,(R u1 Z43 1)⟩,⟨Z532,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z4137,Z532⟩,⟨Z954,Z2480,Z954,Z954⟩,⟨Z1218,Z2906,Z1218,Z1218⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u36 Z1844 36) u44 44) u164 164),Z3645,(R u65 Z130 65)⟩,⟨Z565,(R (R (R Z2275 u100 100) u106 106) u124 124),Z565,Z565⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2642 u113 113) u123 123),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1341,(R u62 Z3167 62),Z1341,Z1341⟩⟩,⟨⟨(R u78 Z284 78),Z1958,Z3816,(R u78 Z284 78)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u62 (R u42 Z2346 42) 62),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 Z1081 21),(R (R Z2698 u100 100) u124 124),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R Z1470 u157 157),(R (R Z3258 u123 123) u125 125),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u26 Z462 26),Z2025,(R (R Z4019 u32 32) u96 96),(R u26 Z462 26)⟩,⟨(R u79 Z810 79),(R u79 Z2412 79),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R Z1154 u151 151),Z2824,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1592,Z3328,Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1808,Z3506,(R u65 Z65 65)⟩,⟨(R u79 Z539 79),Z2183,Z4164,(R u79 Z539 79)⟩,⟨(R Z962 u17 17),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u57 Z2923 57),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u36 Z150 36),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3665,(R u36 Z150 36)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z2284 37),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1038,Z2647,Z1038,Z1038⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1972 37),Z3825,(R Z296 u69 69)⟩,⟨(R u78 Z720 78),Z2382,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u85 Z1110 85),(R (R Z2776 u50 50) u53 53),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u62 (R u26 Z1507 26) 62),Z3298,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩⟩,⟨⟨(R u42 Z474 42),Z2035,Z4033,(R u42 Z474 42)⟩,⟨(R u26 Z894 26),(R u79 Z2418 79),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u85 Z1169 85),Z2838,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u79 Z1598 79),Z3427,(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u42 (R u36 Z1727 36) 42),Z3471,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z512,(R u57 (R u42 Z2067 42) 57),(R (R Z4070 u32 32) u96 96),Z512⟩,⟨Z936,Z2435,Z936,Z936⟩,⟨Z1189,(R Z2855 u117 117),Z1189,Z1189⟩⟩,⟨⟨(R u1 Z91 1),(R u36 Z1822 36),Z3524,(R u1 Z91 1)⟩,⟨Z547,(R (R (R Z2195 u44 44) u59 59) u171 171),Z547,Z547⟩,⟨Z980,Z2610,Z980,Z980⟩,⟨(R u26 Z1294 26),(R u57 Z2928 57),(R u26 Z1294 26),(R u26 Z1294 26)⟩⟩,⟨⟨(R u36 Z160 36),(R u37 Z1910 37),Z3755,(R u36 Z160 36)⟩,⟨Z613,(R (R Z2325 u105 105) u125 125),Z613,Z613⟩,⟨(R u85 Z1060 85),(R u60 Z2665 60),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1391 u89 89) u123 123),Z3227,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z353,Z2011,Z3924,Z353⟩,⟨Z777,Z2390,Z777,Z777⟩,⟨(R u21 Z1131 21),Z2806,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1571,Z3319,Z1571,Z1571⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u36 Z1771 36),Z3489,(R u1 Z37 1)⟩,⟨Z521,(R u57 Z2080 57),Z4124,Z521⟩,⟨Z944,(R (R (R Z2456 u44 44) u64 64) u176 176),Z944,Z944⟩,⟨Z1201,(R (R Z2881 u64 64) u184 184),Z1201,Z1201⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u36 Z1840 36) u44 44) u164 164),Z3610,(R u1 Z104 1)⟩,⟨(R u79 Z555 79),(R (R Z2222 u105 105) u123 123),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z992,(R (R Z2618 u59 59) u179 179),Z992,Z992⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u62 (R u57 Z3112 57) 62),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z179,(R u101 Z1938 101),Z3773,Z179⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u42 Z2340 42),(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1077 21),(R u114 Z2677 114),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z420 1),(R u36 Z2022 36),Z3936,(R u1 Z420 1)⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z2406 u15 15),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1142 21),Z2814,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R Z1578 u15 15) u32 32),Z3323,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1782,Z3500,(R u1 Z44 1)⟩,⟨(R Z533 u15 15),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z4140,(R Z533 u15 15)⟩,⟨Z955,Z2483,Z955,Z955⟩,⟨Z1220,Z2908,Z1220,Z1220⟩⟩,⟨⟨Z141,(R u37 Z1873 37),Z3649,Z141⟩,⟨Z566,Z2276,Z566,Z566⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2643 u113 113),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1353,(R u62 Z3168 62),Z1353,Z1353⟩⟩,⟨⟨(R u78 Z287 78),(R u37 Z1960 37),Z3817,(R u78 Z287 78)⟩,⟨(R u78 Z650 78),(R u78 Z2359 78),(R u78 Z650 78),(R u78 Z650 78)⟩,⟨(R u21 Z1083 21),Z2753,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u85 Z1475 85),(R (R Z3260 u123 123) u125 125),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u42 Z463 42),(R u36 Z2028 36),Z4025,(R u42 Z463 42)⟩,⟨(R u78 Z814 78),Z2414,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u85 Z1159 85),(R Z2829 u53 53),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u79 Z1595 79),Z3422,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1811,Z3517,(R u65 Z68 65)⟩,⟨Z542,Z2188,Z542,Z542⟩,⟨Z969,(R u114 (R Z2590 u113 113) 114),Z969,Z969⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u57 Z2924 57),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u36 Z151 36),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3668,(R u36 Z151 36)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z2287 37),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z1041,(R u60 Z2652 60),Z1041,Z1041⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1973 37),Z3854,(R u79 Z331 79)⟩,⟨(R u78 Z723 78),Z2383,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u85 Z1112 85),(R u114 Z2791 114),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u62 (R u26 Z1518 26) 62),(R (R (R Z3312 u96 96) u124 124) u126 126),(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z2045,(R (R Z4050 u32 32) u96 96),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u26 Z897 26),Z2420,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u85 Z1170 85),Z2839,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u79 Z1599 79),Z3445,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1760 u97 97) u100 100) u106 106),Z3473,(R u65 Z19 65)⟩,⟨Z515,(R u57 (R u42 Z2070 42) 57),(R (R Z4072 u32 32) u96 96),Z515⟩,⟨Z941,Z2439,Z941,Z941⟩,⟨Z1192,(R Z2856 u117 117),Z1192,Z1192⟩⟩,⟨⟨(R u1 Z92 1),(R u36 Z1825 36),Z3525,(R u1 Z92 1)⟩,⟨Z548,(R Z2218 u105 105),Z548,Z548⟩,⟨(R Z983 u81 81),Z2613,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u26 Z1296 26),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u26 Z1296 26),(R u26 Z1296 26)⟩⟩,⟨⟨(R u36 Z161 36),(R u37 Z1911 37),Z3756,(R u36 Z161 36)⟩,⟨Z614,Z2329,Z614,Z614⟩,⟨(R u85 Z1066 85),(R u36 Z2666 36),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3231,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z370,(R u36 Z2016 36),(R (R Z3925 u32 32) u96 96),Z370⟩,⟨Z795,Z2394,Z795,Z795⟩,⟨(R u21 Z1133 21),Z2811,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R Z1574 u15 15) u32 32),Z3320,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u36 Z1773 36),Z3491,(R u1 Z38 1)⟩,⟨Z522,(R u42 Z2135 42),Z4129,Z522⟩,⟨Z945,(R (R (R Z2460 u44 44) u64 64) u176 176),Z945,Z945⟩,⟨(R Z1203 u32 32),(R (R Z2884 u64 64) u184 184),(R Z1203 u32 32),(R Z1203 u32 32)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3612,(R u65 Z116 65)⟩,⟨(R u79 Z556 79),Z2256,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1001,(R (R Z2619 u59 59) u179 179),Z1001,Z1001⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z3117 57),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z181,(R u101 Z1941 101),Z3774,Z181⟩,⟨(R u79 (R u78 Z645 78) 79),(R u62 (R u42 Z2341 42) 62),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1078 21),Z2680,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u36 Z2023 36),Z3939,(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z2408 u15 15),(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1143 21),Z2815,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R Z1579 u15 15),Z3325,(R Z1579 u15 15),(R Z1579 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1785,Z3501,(R u1 Z45 1)⟩,⟨(R Z534 u15 15),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z4150,(R Z534 u15 15)⟩,⟨Z956,Z2484,Z956,Z956⟩,⟨Z1221,Z2910,Z1221,Z1221⟩⟩,⟨⟨Z147,(R u37 Z1875 37),Z3661,Z147⟩,⟨Z567,(R u37 Z2278 37),Z567,Z567⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2644 u113 113) u123 123),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u62 Z3178 62),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1969 37),Z3821,(R u78 Z288 78)⟩,⟨(R u78 Z718 78),(R u78 Z2370 78),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u21 Z1085 21),(R u62 Z2767 62),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z3261 u125 125),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u42 (R u26 Z469 26) 42),(R u36 Z2029 36),Z4027,(R u42 (R u26 Z469 26) 42)⟩,⟨(R u78 Z816 78),(R u79 Z2415 79),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u85 Z1166 85),(R Z2830 u53 53),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u79 Z1596 79),Z3424,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z1813 u97 97) u100 100),Z3519,Z87⟩,⟨(R u79 Z544 79),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z970,Z2594,Z970,Z970⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u57 Z2925 57),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u36 Z154 36),(R u37 Z1906 37),Z3670,(R u36 Z154 36)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z2290 37),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1046 21),(R u36 Z2653 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1372,(R (R u62 (R Z3183 u58 58) 62) u190 190),Z1372,Z1372⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1987 101),Z3866,(R u79 Z334 79)⟩,⟨(R u79 Z772 79),Z2385,(R u79 Z772 79),(R u79 Z772 79)⟩,⟨Z1128,(R u114 Z2792 114),Z1128,Z1128⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩⟩,⟨⟨(R u42 (R u26 Z479 26) 42),Z2047,Z4061,(R u42 (R u26 Z479 26) 42)⟩,⟨(R (R Z906 u17 17) u50 50),(R u79 Z2421 79),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1171 85),Z2840,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1712,Z3447,Z1712,Z1712⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2504948 ok2504948)

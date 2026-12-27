import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2717448 : Store4 := (node (node (node (node (node (lf 155653) (lf 55530505183301) (lf 1108016365720846534) (lf 139647641436176)) (node (lf 10182836931262867980292) (lf 100344827939109294114897932) (lf 17114800375) (lf 123159530176596)) (node (lf 1581201) (lf 9076798002144061571270) (lf 17248821441) (lf 1581201)) (node (lf 1450129) (lf 9298154428528259072156) (lf 3424597) (lf 1450129))) (node (node (lf 1543626759) (lf 47834058006599) (lf 16980484325) (lf 109961766567966)) (node (lf 1252017190627065862) (lf 14966972615) (lf 8523833403) (lf 136354743648356)) (node (lf 11745419399) (lf 136904298930389) (lf 3211543) (lf 11745419399)) (node (lf 12685107355) (lf 123710025195735) (lf 3440993) (lf 12685107355))) (node (node (lf 13490004103) (lf 963883583378350214) (lf 17114718415) (lf 126455917625396)) (node (lf 118757323341960) (lf 15101206729) (lf 1153060609606779068) (lf 118757323341960)) (node (lf 3288702989) (lf 1810525) (lf 3260715) (lf 3288702989)) (node (lf 106115557138605) (lf 193520556818524) (lf 3482023) (lf 106115557138605))) (node (node (lf 1204243) (lf 7969930299079227113608) (lf 1007699) (lf 117660629778496)) (node (lf 14832607389) (lf 1531274456545771540) (lf 17249067261) (lf 14832607389)) (node (lf 11879702671) (lf 105181121531399715726917660) (lf 3227973) (lf 11879702671)) (node (lf 106115691405471) (lf 13134550210374361710628) (lf 3539325) (lf 106115691405471)))) (node (node (node (lf 1204359) (lf 11953940561512800755716) (lf 1108016365720617126) (lf 105563585773596)) (node (lf 117110136283283) (lf 14832738501) (lf 17114783959) (lf 138552693194836)) (node (lf 1351717) (lf 9076798002144061472918) (lf 3227907) (lf 1351717)) (node (lf 1482805) (lf 69825498701915) (lf 3359063) (lf 1482805))) (node (node (lf 4764917767) (lf 56630687883271) (lf 16980484269) (lf 125354929586206)) (node (lf 10671546503) (lf 53331750412305) (lf 17114816731) (lf 139653412798566)) (node (lf 11879637157) (lf 16711885013) (lf 3277083) (lf 11879637157)) (node (lf 35738221977645) (lf 140202833862863) (lf 3375461) (lf 35738221977645))) (node (node (lf 13490004101) (lf 44535120453701) (lf 140203773452463) (lf 1572928)) (node (lf 102815008792731) (lf 5839167571) (lf 69827243663423) (lf 102815008792731)) (node (lf 7315365933) (lf 68725718605909) (lf 3375413) (lf 7315365933)) (node (lf 139101174472861) (lf 15101305041) (lf 3408249) (lf 139101174472861))) (node (node (lf 3422740499) (lf 972891882211803272) (lf 1666398938913718322) (lf 136352327729216)) (node (lf 10551960982613777399822) (lf 121510330671253) (lf 141304358969569) (lf 10551960982613777399822)) (node (lf 16040452263) (lf 139103053766869) (lf 3490121) (lf 16040452263)) (node (lf 140200551866527) (lf 129757741859012) (lf 3441023) (lf 140200551866527)))) (node (node (node (lf 4630683653) (lf 117111478853765) (lf 66527500738633) (lf 123155772080156)) (node (lf 14295408773) (lf 1695823) (lf 17181909238) (lf 136353804124246)) (node (lf 15369347237) (lf 14564384981) (lf 3350935) (lf 15369347237)) (node (lf 103366241173668) (lf 53332690001951) (lf 3490135) (lf 103366241173668))) (node (node (lf 11208351879) (lf 113812943986823) (lf 1957999) (lf 139648580960286)) (node (lf 1237141) (lf 12396576851988690042896) (lf 1711436586065690716) (lf 1237141)) (node (lf 11141415048) (lf 16711885001) (lf 3522847) (lf 11141415048)) (node (lf 68723839311901) (lf 140202699579599) (lf 3457383) (lf 68723839311901))) (node (node (lf 1646729) (lf 12101424440460528091144) (lf 17248690353) (lf 1835104)) (node (lf 981886983952629915) (lf 14698586323) (lf 14093884496544365527102) (lf 981886983952629915)) (node (lf 15906218149) (lf 68725987057749) (lf 3506485) (lf 15906218149)) (node (lf 139100905906333) (lf 1859683) (lf 3539321) (lf 139100905906333))) (node (node (lf 1220629) (lf 1794255) (lf 2023603) (lf 117661166649416)) (node (lf 1302685) (lf 990909030104334484) (lf 141304358772929) (lf 1302685)) (node (lf 1369121227842879504) (lf 139103322218701) (lf 3260747) (lf 1369121227842879504)) (node (lf 1581121) (lf 129757741613220) (lf 86871082516496) (lf 1581121)))) (node (node (node (lf 13221666949) (lf 954875284611965060) (lf 68726792429645) (lf 138548935098396)) (node (lf 117110136283269) (lf 7449731087) (lf 2056315) (lf 136354475212896)) (node (lf 125906229502117) (lf 136903762043081) (lf 3383707) (lf 125906229502117)) (node (lf 103366241058964) (lf 52232909938719) (lf 3277149) (lf 103366241058964))) (node (node (lf 7305658333200028598407) (lf 127008023109831) (lf 1648386740299874350) (lf 116560312827956)) (node (lf 1220745) (lf 123709085556937) (lf 141304224522429) (lf 1220745)) (node (lf 1433773) (lf 16846135515) (lf 3326247) (lf 1433773)) (node (lf 139101174472891) (lf 9371954918371161129118) (lf 3244399) (lf 139101174472891))) (node (node (lf 9961593105863934074886) (lf 119310502125765) (lf 1153052362329948336) (lf 2064508)) (node (lf 10478164998020038557708) (lf 14698569875) (lf 9445881521099733975230) (lf 10478164998020038557708)) (node (lf 7449468967) (lf 68725987057693) (lf 3506497) (lf 7449468967)) (node (lf 69823350956079) (lf 1876069) (lf 3391869) (lf 69823350956079))) (node (node (lf 29139004465157) (lf 7315529805) (lf 1859795) (lf 136352864600136)) (node (lf 1581215) (lf 1540282755446358038) (lf 17249050817) (lf 1581215)) (node (lf 12953460909) (lf 139103053717661) (lf 3178833) (lf 12953460909)) (node (lf 17248559281) (lf 13208364209916567371846) (lf 116557896908816) (lf 17248559281))))) (node (node (node (node (lf 141838207991812) (lf 55531042054213) (lf 1108016365720846502) (lf 86871887822876)) (node (lf 12147925139) (lf 14027432133) (lf 16712130791) (lf 125358553464916)) (node (lf 1843345) (lf 8191327264458147414166) (lf 3162371) (lf 1843345)) (node (lf 12550840499) (lf 9298167940976408625308) (lf 3473749) (lf 12550840499))) (node (node (lf 2617368583) (lf 56630687899719) (lf 15906676941) (lf 116558836432926)) (node (lf 1252047976952643590) (lf 16040714439) (lf 17114833147) (lf 138553766936676)) (node (lf 15503581351) (lf 15101272277) (lf 3227927) (lf 15503581351)) (node (lf 9224227824150620029082) (lf 140202833862875) (lf 3490145) (lf 9224227824150620029082))) (node (node (lf 13490004103) (lf 1035941177416278150) (lf 17114718383) (lf 136351522422836)) (node (lf 32437673631771) (lf 14027399313) (lf 1139548160517701820) (lf 32437673631771)) (node (lf 7315267629) (lf 53332555817045) (lf 3309867) (lf 7315267629)) (node (lf 106115557138589) (lf 1585320401457348688) (lf 3391859) (lf 106115557138589))) (node (node (lf 1543675923) (lf 936859236700815496) (lf 1007667) (lf 123158187999296)) (node (lf 1302559) (lf 1531270608053633044) (lf 141304359002337) (lf 1302559)) (node (lf 16040468655) (lf 105181121517887267174711324) (lf 3227975) (lf 16040468655)) (node (lf 140200686117051) (lf 13134568224772871192612) (lf 3359103) (lf 140200686117051)))) (node (node (node (lf 9798992004) (lf 117111747322053) (lf 66527500755045) (lf 109961632350236)) (node (lf 12147990677) (lf 15906480325) (lf 16577781975) (lf 139652204838996)) (node (lf 1315079681447600132) (lf 9076798001593970114710) (lf 3252619) (lf 1315079681447600132)) (node (lf 4094074901) (lf 53332690034719) (lf 3408215) (lf 4094074901))) (node (node (lf 10134560903) (lf 12027736546106405347334) (lf 15906480301) (lf 126454441230366)) (node (lf 14429708439) (lf 53331750395977) (lf 17114816699) (lf 138555109113976)) (node (lf 11208532105) (lf 136904298930377) (lf 3326235) (lf 11208532105)) (node (lf 68723839311925) (lf 123710025097375) (lf 3391845) (lf 68723839311925))) (node (node (lf 13490004101) (lf 57729796874311) (lf 17248936173) (lf 1638472)) (node (lf 120407060603027) (lf 6107603027) (lf 1720444884832075870) (lf 120407060603027)) (node (lf 12685025453) (lf 51133398294557) (lf 3391797) (lf 12685025453)) (node (lf 103915996946589) (lf 17248821469) (lf 3424633) (lf 103915996946589))) (node (node (lf 10403094675) (lf 181425459019852) (lf 2056439) (lf 138551351017536)) (node (lf 10551960982613777367054) (lf 990910679573217476) (lf 141304358969537) (lf 10551960982613777367054)) (node (lf 16040583343) (lf 121510733455517) (lf 3162443) (lf 16040583343)) (node (lf 140200551768223) (lf 129757741858980) (lf 3506559) (lf 140200551768223)))) (node (node (node (lf 10000343173) (lf 125907571875973) (lf 1621361843598311524) (lf 125354795368476)) (node (lf 14295670933) (lf 5436465223) (lf 140754200477912) (lf 139652339056726)) (node (lf 12148056197) (lf 123709622509769) (lf 3416479) (lf 12148056197)) (node (lf 103366241173652) (lf 69825498701903) (lf 3539287) (lf 103366241173652))) (node (node (lf 11208417415) (lf 127008023060679) (lf 69826438291535) (lf 1474612)) (node (lf 1237129) (lf 14027448521) (lf 1711436586065690684) (lf 1237129)) (node (lf 11812520072) (lf 9150593986187843240136) (lf 3309861) (lf 11812520072)) (node (lf 68723570810925) (lf 122609976598687) (lf 3260777) (lf 68723570810925))) (node (node (lf 24740957921293) (lf 12101532526851584983048) (lf 140753462198480) (lf 1867876)) (node (lf 1286173) (lf 14295916691) (lf 140203773386943) (lf 1286173)) (node (lf 15906349229) (lf 53332555767837) (lf 3350935) (lf 15906349229)) (node (lf 9298023808194401632412) (lf 6913040483) (lf 3187075) (lf 9298023808194401632412))) (node (node (lf 29139004465171) (lf 14631420108) (lf 2056419) (lf 123158724870216)) (node (lf 10671595665) (lf 990910679573102740) (lf 17249050873) (lf 10671595665)) (node (lf 12953460911) (lf 139103322218653) (lf 3293515) (lf 12953460911)) (node (lf 1441187619047702576) (lf 1892455) (lf 1179664) (lf 1441187619047702576)))) (node (node (node (lf 13221798021) (lf 1026932878649892996) (lf 68726792429613) (lf 98966650126366)) (node (lf 1237015) (lf 14027448519) (lf 8523849851) (lf 138553498501216)) (node (lf 1026919682631049348) (lf 14564384969) (lf 3244303) (lf 1026919682631049348)) (node (lf 8120705077) (lf 69825364418639) (lf 3318163) (lf 8120705077))) (node (node (lf 1122313) (lf 118211393151111) (lf 17114718439) (lf 117659824472116)) (node (lf 1777813) (lf 14027432137) (lf 139104127525053) (lf 1777813)) (node (lf 1532079) (lf 14832853147) (lf 3162411) (lf 1532079)) (node (lf 103916399665309) (lf 9371950412022486253726) (lf 3260783) (lf 103916399665309))) (node (node (lf 927837191354310790) (lf 110514274869385) (lf 140753461969072) (lf 2080894)) (node (lf 10537361557) (lf 1744981) (lf 9445881521099197104318) (lf 10537361557)) (node (lf 7449600047) (lf 68725718556749) (lf 3522881) (lf 7449600047)) (node (lf 69823350956063) (lf 59930430971973) (lf 3416479) (lf 69823350956063))) (node (node (lf 46731190509573) (lf 6241755205) (lf 1859763) (lf 138551887888456)) (node (lf 1843359) (lf 1540278906820018198) (lf 17249018081) (lf 1843359)) (node (lf 1450157) (lf 8265136760400524181660) (lf 3211601) (lf 1450157)) (node (lf 1153027620231151792) (lf 13208364209916567371814) (lf 117657408552976) (lf 1153027620231151792))))) (node (node (node (node (lf 1106053) (lf 46734143692805) (lf 1071983720075411622) (lf 98966515908636)) (node (lf 14295408787) (lf 14832771277) (lf 16712130775) (lf 126458065109076)) (node (lf 1843393) (lf 9076798002144061571222) (lf 3187075) (lf 1843393)) (node (lf 12148170899) (lf 1826911) (lf 3490133) (lf 12148170899))) (node (node (lf 4764852231) (lf 47833655336967) (lf 15906676909) (lf 117658348077086)) (node (lf 10671546515) (lf 1712209) (lf 16980599003) (lf 139653278580836)) (node (lf 15503515783) (lf 136903762026697) (lf 3326231) (lf 15503515783)) (node (lf 1548349) (lf 123710025162959) (lf 3514795) (lf 1548349))) (node (node (lf 9731907717) (lf 1035945575865442438) (lf 16040714415) (lf 138550545711156)) (node (lf 50029859676187) (lf 8265082710607389065360) (lf 1153060608667254972) (lf 50029859676187)) (node (lf 4094009381) (lf 68725987057755) (lf 3326251) (lf 4094009381)) (node (lf 139101174472885) (lf 193520556818512) (lf 3252619) (lf 139101174472885))) (node (node (lf 1812111379) (lf 972888033719779464) (lf 811091) (lf 125357211287616)) (node (lf 34636696870935) (lf 1531274456545656852) (lf 141304359002305) (lf 34636696870935)) (node (lf 12819226791) (lf 123709890978005) (lf 3342663) (lf 12819226791)) (node (lf 106115691307167) (lf 13134568226422339960868) (lf 3383707) (lf 106115691307167)))) (node (node (node (lf 1409359877) (lf 125907840344261) (lf 57731273498697) (lf 116558702215196)) (node (lf 14295474325) (lf 13758931085) (lf 2039929) (lf 123159664394326)) (node (lf 12148121765) (lf 123709622509781) (lf 3293443) (lf 12148121765)) (node (lf 11363464594523139899412) (lf 53332690001999) (lf 3424599) (lf 11363464594523139899412))) (node (node (lf 11208302727) (lf 118211393167559) (lf 139104127590573) (lf 136350046027806)) (node (lf 14429642887) (lf 53331750395921) (lf 16846119099) (lf 139654620758136)) (node (lf 96768164659336) (lf 15101272265) (lf 3522845) (lf 96768164659336)) (node (lf 35738221912093) (lf 140202699612375) (lf 3457381) (lf 35738221912093))) (node (node (lf 1187977) (lf 57729796874309) (lf 16040960209) (lf 1736788)) (node (lf 120409073901723) (lf 6107619411) (lf 1720444884831944766) (lf 120409073901723)) (node (lf 15906250925) (lf 68725718605853) (lf 3424565) (lf 15906250925)) (node (lf 139100905971885) (lf 17248821457) (lf 3449251) (lf 139100905971885))) (node (node (lf 10403111059) (lf 1695949) (lf 2023651) (lf 139650862661696)) (node (lf 10671579287) (lf 990910679573217428) (lf 17249067233) (lf 10671579287)) (node (lf 1450033) (lf 123709890928845) (lf 3195211) (lf 1450033)) (node (lf 864796144299262110) (lf 125909249589412) (lf 3539327) (lf 864796144299262110)))) (node (node (node (lf 11074084997) (lf 125908377247941) (lf 1621361843598295112) (lf 126454307012636)) (node (lf 117108525670533) (lf 7449747535) (lf 16712122584) (lf 125359358771296)) (node (lf 15369412773) (lf 136904298930391) (lf 3449251) (lf 15369412773)) (node (lf 99517749035156) (lf 53332689936415) (lf 3391835) (lf 99517749035156))) (node (node (lf 13355901063) (lf 118210990497927) (lf 69826438291503) (lf 105565196386356)) (node (lf 1777815) (lf 15101206735) (lf 1711436586065559612) (lf 1777815)) (node (lf 11812503688) (lf 1794139) (lf 3227943) (lf 11812503688)) (node (lf 68723570810909) (lf 140202699579551) (lf 3178861) (lf 68723570810909))) (node (node (lf 42333143965709) (lf 12101532530700077023240) (lf 140753462198448) (lf 1884262)) (node (lf 51129237069845) (lf 14698602707) (lf 9445881521099734106334) (lf 51129237069845)) (node (lf 1433647) (lf 68725987057741) (lf 3375425) (lf 1433647)) (node (lf 1564735) (lf 15504023779) (lf 3219847) (lf 1564735))) (node (node (lf 46731190509587) (lf 5436448837) (lf 2056403) (lf 125357748158536)) (node (lf 12953313437) (lf 1761367) (lf 141304224751809) (lf 12953313437)) (node (lf 1450159) (lf 139103053717709) (lf 3342667) (lf 1450159)) (node (lf 12953559217) (lf 61029942616135) (lf 105562780467216) (lf 12953559217)))) (node (node (node (lf 7231862348606289805445) (lf 1026937276964839556) (lf 1639370194458083372) (lf 1294366)) (node (lf 47830836371475) (lf 14966989007) (lf 8389615707) (lf 139653010145376)) (node (lf 1368103) (lf 16711885015) (lf 3178773) (lf 1368103)) (node (lf 4228358203) (lf 52232641437727) (lf 3375457) (lf 4228358203))) (node (node (lf 110510650499207) (lf 127008023044231) (lf 16040911055) (lf 123157382692916)) (node (lf 14563844233) (lf 114912724066449) (lf 1153060609606910172) (lf 14563844233)) (node (lf 12483674284) (lf 14967070875) (lf 3195179) (lf 12483674284)) (node (lf 139100906021045) (lf 1843297) (lf 3285391) (lf 139100906021045))) (node (node (lf 44533509398543) (lf 119310502109321) (lf 140753327751344) (lf 109964048269376)) (node (lf 12684861595) (lf 51132995510293) (lf 9445881518900173848766) (lf 12684861595)) (node (lf 11879702695) (lf 51132995575837) (lf 3547567) (lf 11879702695)) (node (lf 69823216705567) (lf 13134568226422340206660) (lf 3441021) (lf 69823216705567))) (node (node (lf 46732801187861) (lf 7315497029) (lf 1728691) (lf 139651399532616)) (node (lf 1581213) (lf 1540282755446259734) (lf 17249018049) (lf 1581213)) (node (lf 12953460909) (lf 9298167940976811344028) (lf 3375445) (lf 12953460909)) (node (lf 1613893) (lf 13208337187768711561254) (lf 125353990062096) (lf 1613893))))) (node (node (node (node (lf 1204357) (lf 55531042086981) (lf 1108012517094375590) (lf 1277980)) (node (lf 117108525670547) (lf 15906513101) (lf 17114783975) (lf 136353669906516)) (node (lf 1008911880251736208) (lf 9076770979996205891734) (lf 3195139) (lf 1008911880251736208)) (node (lf 12550824083) (lf 53332690034775) (lf 3539285) (lf 12550824083))) (node (node (lf 2617434119) (lf 56630687948871) (lf 16980484301) (lf 123155906297886)) (node (lf 14429642899) (lf 53331750412361) (lf 16980598971) (lf 138553901154406)) (node (lf 126455515504774) (lf 14564368585) (lf 3244315) (lf 126455515504774)) (node (lf 68723570860085) (lf 140202833862871) (lf 3539297) (lf 68723570860085))) (node (node (lf 1122437) (lf 1646665) (lf 140203773452495) (lf 139650057355316)) (node (lf 10404369013426366930962) (lf 1728595) (lf 2089087) (lf 10404369013426366930962)) (node (lf 7315234853) (lf 53332555816989) (lf 3211569) (lf 7315234853)) (node (lf 139101174472877) (lf 193520556802128) (lf 3375481) (lf 139101174472877))) (node (node (lf 1812127763) (lf 972891882211819656) (lf 679987) (lf 126456722931776)) (node (lf 10551960982613777399830) (lf 121510599237829) (lf 17249067257) (lf 10551960982613777399830)) (node (lf 11745419407) (lf 139103322218715) (lf 3424585) (lf 11745419407)) (node (lf 140200686117039) (lf 130307497435301) (lf 3408255) (lf 140200686117039)))) (node (node (node (lf 2483200005) (lf 125908377215173) (lf 66527500755017) (lf 117658213859356)) (node (lf 12147925125) (lf 15906611405) (lf 25233924200) (lf 125358687682646)) (node (lf 11611185285) (lf 119311441764553) (lf 3326211) (lf 11611185285)) (node (lf 103915996881045) (lf 69825498701911) (lf 3473751) (lf 103915996881045))) (node (node (lf 13355786375) (lf 127007486189767) (lf 1135037413527748780) (lf 138549069316126)) (node (lf 963857191810515078) (lf 53331750363153) (lf 2072701) (lf 139654889193596)) (node (lf 11812520100) (lf 16711950553) (lf 3359007) (lf 11812520100)) (node (lf 68723839311917) (lf 122610245099679) (lf 3359079) (lf 68723839311917))) (node (node (lf 13490069641) (lf 12101532530700077023300) (lf 17248919729) (lf 1753174)) (node (lf 837756402579759250) (lf 14430150867) (lf 1720444884026638398) (lf 837756402579759250)) (node (lf 12684992677) (lf 53332555767885) (lf 3473717) (lf 12684992677)) (node (lf 139100905971869) (lf 9445746397716005191888) (lf 3506553) (lf 139100905971869))) (node (node (lf 7748434236364146507923) (lf 1794253) (lf 2023635) (lf 116561655005256)) (node (lf 8191210140077751713934) (lf 972894631594852500) (lf 17249067201) (lf 8191210140077751713934)) (node (lf 35737416605713) (lf 139103322218709) (lf 3244363) (lf 35737416605713)) (node (lf 1144019321196232862) (lf 1062975421309026468) (lf 85771570872336) (lf 1144019321196232862)))) (node (node (node (lf 13221568645) (lf 125908377182341) (lf 1941613) (lf 136349911810076)) (node (lf 117110136348821) (lf 7449731143) (lf 17181909208) (lf 126458870415456)) (node (lf 15369281669) (lf 15101272279) (lf 3514795) (lf 15369281669)) (node (lf 846776247694688404) (lf 69825498701855) (lf 3178845) (lf 846776247694688404))) (node (node (lf 13356032135) (lf 127007083520135) (lf 1648378493358686254) (lf 109963242962996)) (node (lf 14563860617) (lf 14027448465) (lf 1711436585126035516) (lf 14563860617)) (node (lf 163831125229612) (lf 104576584825608357357961242) (lf 3309863) (lf 163831125229612)) (node (lf 106115557187765) (lf 9371954918371161194702) (lf 3211631) (lf 106115557187765))) (node (node (lf 918828892453732493) (lf 12101532530700077006856) (lf 130857723101360) (lf 2031736)) (node (lf 10478164998020038606868) (lf 14430134419) (lf 9445881521099734106302) (lf 10478164998020038606868)) (node (lf 7449485359) (lf 53332555702301) (lf 3408193) (lf 7449485359)) (node (lf 69823350956091) (lf 15436906723) (lf 3375485) (lf 69823350956091))) (node (node (lf 46732801122323) (lf 6241787981) (lf 2056371) (lf 126457259802696)) (node (lf 1302673) (lf 1540282755446358086) (lf 17249050849) (lf 1302673)) (node (lf 12953460911) (lf 121510330736797) (lf 3391821) (lf 12953460911)) (node (lf 17248559293) (lf 61029942616103) (lf 109960827043856) (lf 17248559293)))) (node (node (node (lf 1543577607) (lf 1630279) (lf 1639378441399271468) (lf 105563719991326)) (node (lf 47830836371463) (lf 16040730831) (lf 8523833435) (lf 126459138850916)) (node (lf 161631296610310) (lf 123709622493385) (lf 3227925) (lf 161631296610310)) (node (lf 12819341499) (lf 69825364418591) (lf 3408225) (lf 12819341499))) (node (node (lf 1122439) (lf 1035945575865450695) (lf 16040911023) (lf 125356405981236)) (node (lf 1777801) (lf 15101206733) (lf 1153060609606910140) (lf 1777801)) (node (lf 3288703013) (lf 9224371956933029675162) (lf 3244331) (lf 3288703013)) (node (lf 139100906021021) (lf 1585320401457348688) (lf 3342703) (lf 139100906021021))) (node (node (lf 7674638247921714299016) (lf 972891882211819716) (lf 1007715) (lf 116561118134336)) (node (lf 121508719730843) (lf 1531274456545771588) (lf 9408965512754617893054) (lf 121508719730843)) (node (lf 12819243183) (lf 68725718556701) (lf 3178821) (lf 12819243183)) (node (lf 69823216607263) (lf 13134568226422340206628) (lf 3506557) (lf 69823216607263))) (node (node (lf 46732801122309) (lf 7315628109) (lf 1126035161941164210) (lf 117661971955796)) (node (lf 1843357) (lf 122609976533143) (lf 141303956119745) (lf 1843357)) (node (lf 1581233) (lf 9298167940976811278492) (lf 3391829) (lf 1581233)) (node (lf 46734412161093) (lf 127008828350631) (lf 136349106503696) (lf 46734412161093))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbda358c22305ed 0x1332113c227071a 0xb2417c46b38936 0x78c0f3813c8d6b) (w 0x1ade23084cc83cf 0xc0235cc5db0b55 0x162235dc4890762 0x176c2ec46bd8bca)) (q (w 0x12c4360c59f0d7f 0x10641aa86c38782 0x11bc23a84d48d8b 0x108400c821a8d8f) (w 0x129425e82eb05da 0x1ac06746c985a2 0x11d4176406b81b6 0x128c25e40db897a))) (q (q (w 0x1b3616482e08d97 0x2ac367c4890609 0x20c047800a8da3 0x1b562f285e28da7) (w 0xe7c25a84cd0bae 0x11bc18446d78936 0xe9411683038606 0x1b6610882ee8613)) (q (w 0x108431f46db8132 0x11ac25e46458c8a 0x7840f2813c8dbb 0xca4198866e83c3) (w 0x19e4193868683cb 0xcbc33941e583ca 0xcb433c46df8662 0x171a36fc6df0d32)))) (q (q (q (w 0x1302370c5e30bca 0xbb2371c4a309ca 0x17942be46e58126 0x17542b646e78b12) (w 0x41407c86268dd3 0x1bb625184c08dd7 0x1672371c1c50dc5 0xb8a2f1c5e30bca)) (q (w 0x167c1e146ef8dce 0x139c24b46f18a26 0x1bd623283e08de7 0x167c37bc5db0afd) (w 0x1974193865e8df3 0x1bf611984068df7 0x15fa37fc5a50b45 0x8cc18346f18de2))) (q (q (w 0x1c0e24d84ca8e03 0xb92382c5cd0b01 0x82c17546f18de2 0x1c2625184be8e0f) (w 0x1932385c2350605 0x1bb2386c64b064e 0x3f4301470f89c6 0x1c4e29080a08e23)) (q (w 0x181630280930c19 0xbca38ac4710325 0x24c31b47178416 0x24c32647198cde) (w 0x117c1f0471b8c66 0x1c7e21084c48e3b 0x9ac2a1859b0ae5 0x6140c94721826e))))) (q (q (q (q (w 0x7ea392c0890e47 0x8d4005472782fe 0x1cae0e284c08e53 0x151609b85110a89) (w 0x4c2396c2cf05d9 0x79c0fd472f806e 0x1302398c1c5021a 0xed43684733839e)) (q (w 0x148e2e285228da3 0x1814045808d0c71 0x1cd61bc82ec8c0b 0xa0e132828304cd) (w 0x152a292c5110a49 0x109c262454b8bb6 0xc6c19886908e6f 0x19e418e86708e73))) (q (q (w 0x17042c146718e72 0x160e1f082e30b5a 0x82c1bb808705e5 0xcf619e83b88e73) (w 0x18d239dc5a50b09 0x4d231ac63d020a 0x3f4331473d82fe 0x3c4313473f81fe)) (q (w 0x17342e5462781fe 0x1d0e37b85c88e83 0x16ba385c3a10e15 0x127c26645af8bca) (w 0x1d1e252833e8e8b 0x11523a4c371079d 0x150c09b474b8842 0x1d3624084928a87)))) (q (q (q (w 0x1cca3a7c1250265 0x32c19f437386e6 0x1d0c24740cb85b2 0x5e408681348ea3) (w 0x10a40bd845c82f3 0x1d560bf81328ea7 0x12d23abc5cd0bb9 0xce423f475986b2)) (q (w 0x1d6e24184948673 0x1a4a3aec3770e2d 0x1d7e25a849b09ce 0x197a10bc21705dd) (w 0x139c345476189fa 0x1d96256847e8ec7 0x120c192c3250929 0x9ac37485b68ecf))) (q (q (w 0x17342c646e9886e 0x159e2e685668ed3 0x128c26a476b8b42 0x14fc2e285088edb) (w 0x73409e476f8006 0x176425a4771837a 0x1b0425a47738a26 0x15ba3bbc3c70eeb)) (q (w 0xe3c17b47798b8a 0x6fc0e8813c8ef7 0x7462f184cc837f 0x1ba287c5110a1d) (w 0x113c09a4511830a 0x1df608a844f87d6 0x16ac16f846507b9 0x175a2d5c5130afe)))))) (q (q (q (q (q (w 0x16942c8477f8d7a 0x14642ce83c08b23 0x1e0617b85198b12 0x11fa3c1c3510592) (w 0x1f41704785894a 0x120c248478786a6 0x1e2e24d84b48f13 0x1e3633282030cb9)) (q (w 0x9ca3c7c6f90781 0x116c22a829b0856 0x1dd63ba83c08f23 0x10bc22d814d08a5) (w 0x12ac09e445388a6 0x15a62d285688f27 0x17723cac20305bd 0x12c417287978e0a))) (q (q (w 0xfac1f6841703fa 0x12d423082e08f33 0x145428b85dd0b0a 0xa28bc54d0aa2) (w 0xb82284c50b0a12 0x1dea285c5150b02 0x145616482e10dce 0x15360b2815d03f5)) (q (w 0x115422d8287085d 0x18dc101863e8b03 0x16fe2a285be8b0b 0x1e6e32982030c95) (w 0x2a3cec27d0961 0x48c09e479f830a 0x1dbe3b781368f43 0x5c3d1c28b0431)))) (q (q (q (w 0x4543be83eb07da 0x1e9e3b583c68f4b 0xb8229fc53f026d 0x117c1ee47a98f2e) (w 0x15be2b7826a8f57 0x4f23d6c1b70279 0x1e7a0e5c1cb0376 0x1e7e0cc81930226)) (q (w 0xb7c3d7c4610969 0x144e289857f0bb2 0x64a3d8c4e70c8d 0x13cc24847b3829e) (w 0xfaa3dbc4830f6b 0x118c26647b9885a 0x141428180028f77 0x141627e84908a07))) (q (q (w 0x1e0a3dec3530781 0x17643af4783871e 0x1d7e27e86608bb3 0x14661c785190ef5) (w 0x1dea3dfc4a309ad 0xd4c30347c18592 0x10dc0eb85be8f87 0x1f1626584cd02b6)) (q (w 0x1dd42d281af0bd6 0xe3c24d83c10b46 0x137e0f484de8b47 0x169603e83530a29) (w 0x12523e3c3290929 0x1f2e24187c9863a 0x12523e6c4f308b5 0x1edc32c47cf8662))))) (q (q (q (q (w 0x1f4619884968f6f 0x1dd23e9c4fd0cd9 0xc7432747d5836a 0x120c1c787d7892a) (w 0x16fe2df84368fb3 0x5240d3829502b6 0x12d41df84cb0d66 0x175c2ce85e90962)) (q (w 0x16242c685e50b9a 0x16361a8849b0f82 0x120c1f987d90fae 0x19322e6c7b7043e) (w 0x17362e684830f8e 0x16323ebc4830f8d 0x173432d458d871e 0x137e25584de8b9b))) (q (q (w 0x17323ecc09b05f5 0x1e0c3d845cd89ce 0x1f1c31c87b7043e 0x17343e5863b0906) (w 0xb2428c87d28b9b 0x1eb231cc351043e 0x18e43af463b8382 0x74a31cc7b70f96)) (q (w 0x139c31c414f829e 0x18e624187c70ec2 0x18341ac85a30ec5 0x1edc1f981230396) (w 0x18e401b82410522 0xcc43e387cb0cfe 0x168e24185cd092a 0xabc31280f70bf5)))) (q (q (q (w 0x167c1e083c7072e 0x1a4c33885d90bb6 0x139c1a88495091a 0xabc07b86008bb3) (w 0x15fc2ed859f078e 0x80c1c882df0c62 0x1e0c33e86a50f02 0xcc427385d90592)) (q (w 0x168c3d28351092a 0x1254198879f034a 0x1f2c3e385cd0da6 0xffc01b821f0906) (w 0x12521ffc7890f6e 0x120c34e857f865e 0x1e5c16f45a387fe 0x139c2d145cd896e))) (q (q (w 0xb3c17745a38f12 0x17ee2f285a88bb3 0x18e61cf81db0999 0xd7c36687970969) (w 0x11523afc1b500fa 0x16a3b0c45b050e 0x117c268405b82ce 0xd7c366416787f2)) (q (w 0x1d8e1af82e089a3 0x30e06180c50e41 0x12d23cbc4830afd 0x1e961af879f8f52) (w 0x10d439047a98936 0x105c25f47ad8866 0x16c62e085b08f63 0x16b2373c6e705bd))))))) (q (q (q (q (q (q (w 0x13ec24b45ad8b82 0x64c0cf814e8b83 0x22c0cc414f832a 0x1f4e23b81928f6f) (w 0xb8c1a080710982 0x1ec41f247db85be 0x6640c9810908ee 0x12d43ab85ca8f63)) (q (w 0x1d5e24d85cb891e 0x123a3eec6bd0b8d 0x1f7417c46e18dc2 0x1f8616487df891e) (w 0x1aca064c0c90345 0x1d0c17041a38dc2 0x108425f4743891e 0xf842fd85888fc7))) (q (q (w 0xf4c111820305f6 0x17ee3ee848e8b13 0x6423f2c09305dd 0x121c20347e788f6) (w 0x1fae23d81948fd3 0x135a3f6c2cf0fc9 0xb0422d416382c6 0x143e28780028fdf)) (q (w 0x35c06c80530185 0x30e1d0830280a7 0x12da06bc1db0dad 0xf4c1fd46d786be) (w 0x1fc63a8876287f7 0x1ecc0ca47f38592 0x1b3e1d386ce8f67 0x2ba3fac5c9091d)))) (q (q (q (w 0x35a3fbc007000a 0x156a3fcc1b106be 0xf4c1fe455b8aba 0x1e4c26b47fb8446) (w 0x1ffe16082668ffb 0x4f2400c36f05d9 0x1d8a401c1c70372 0x1574298480580fa)) (q (w 0xcae19584968a63 0x181a403c49b0c71 0x1e4a404c6590362 0x202e26e84d90886) (w 0x82413587790ac1 0x4f40f484d88ac3 0x11ac26e47798f26 0x61405744db89b6))) (q (q (w 0x16e018805a815f 0x1fb2184c3130611 0x13ec19544dd8622 0x10e021874e8657) (w 0x1f523f6c40d0ff5 0x143400147d586b2 0xe28380028a1b 0x4da283c53b026d)) (q (w 0x150409b453b8a7a 0x14f62b5826a826f 0x9aa2a0c56d04d5 0x15cc135456b8ae2) (w 0x9ae2ba826a8adb 0xcda140c5770501 0x170c23443378b2a 0x14be2f2852e88d3))))) (q (q (q (q (w 0xcda140c5db0501 0x176c23443378bb6 0x14b62ae852c88d3 0x14f2283c5d30a0d) (w 0x1754001453d8ba6 0x14ee2ea853a8007 0x147a2a0c5d50a81 0x171429a451f8b8a)) (q (w 0x15762e285628a6b 0x16ca2b1c5bd0b75 0x16f409b45718b7a 0x15ae2de856a826f) (w 0x15b2286c59b0a19 0x154c295456d8b36 0x14e62a985388a57 0x16222a9c26f0d91))) (q (q (w 0x11041394573881a 0x105c1f745758d8e 0xea413943ef896e 0xb4421385750aef) (w 0x36e1b782ed01b6 0xbcc16982110015 0x9a22bac36f05da 0x74a2c4c2c10426)) (q (w 0x6541f58183084a 0x165608a87eb0332 0x64a2bbc3a30aed 0x11dc25587b303a6) (w 0x4540c281948b37 0x16ee0cd86328b67 0x1db426c816b03d9 0x80c33e41ed8946)))) (q (q (q (w 0x76c32d45bd8d4a 0x171608981948b87 0x174e33e84110d49 0x175631484110c41) (w 0x176e32984110c95 0xea42f2c2b5079d 0x1e9e3d382568d93 0x11940cc810907c1)) (q (w 0x1ae417282df00e2 0x128c26c47b38dee 0x1d161c487448ff7 0xf02406c4770985) (w 0x60c064438b8716 0x203e2f183c08193 0x20461a183890e8a 0xf02409c34305bd))) (q (q (w 0x12243fd48158712 0x20661a1838a902f 0x1bdc36a86b705c1 0x206e1e0859f0b3a) (w 0x130240ec3ad04e5 0xd1c40a481f894e 0xa3e14784c0902b 0x1c1a410c22d0d75)) (q (w 0x774266482386ea 0xece1d98302904b 0x107a413c4e50e11 0x50c20fc53d0b6a) (w 0xac429e85789053 0x122c11983008af3 0xb3c18783049057 0x20be270876c905b)))))) (q (q (q (q (q (w 0x12c2418c4e1102d 0x9d620c82750f56 0x9e013802907f9 0x19223d5c43b08b5) (w 0x20a2419c65909f2 0x1284266427f84fe 0x8cc200482983ae 0xf4c01348358876)) (q (w 0x20e600d800a906f 0x20ee177828906fd 0x1c2241ec4410ed9 0x1bb241fc1cd0852) (w 0x105c22e46ed89c2 0x210e0d7876e9083 0x95a422c4e1107d 0x202a3b5c3c50ed6))) (q (q (w 0x1ff2405c4ef03ce 0x13bc0be817703ce 0xc3c167882a8ffb 0x211e0ea81fa9057) (w 0x9ca424c23304cd 0x86a425c2b30576 0x213617682ef0512 0x12fa003c0070112)) (q (w 0x203c359484f894e 0x1db40b58778901f 0x102240bc83f102e 0x10a425f4851887e) (w 0x94a429c13d0ee2 0x126c3ba425383fa 0x9ca42bc39710ab 0x216617682ef0512)))) (q (q (q (w 0x10ec26a84730805 0x11cc200485b89ce 0x216c21d83ff09aa 0xe242b6485b89ce) (w 0xb2c40943898726 0x21761a883c09027 0x4f242fc3590781 0x17e2430c17d02ee)) (q (w 0x20fc0f34863855e 0x21961a88658907f 0x219e3d981a50a25 0x2a434c22d04e5) (w 0xb3c36d486b8112 0xa0c10e82648db7 0xf4161826690db 0x99c00b825e807b))) (q (q (w 0x21c610e825e90df 0xf04439c6f905c1 0x21de21883fa90eb 0xd041a987330c0d) (w 0xf042f184ca8e67 0x109c1ba86ca8bc7 0x110c0f584d68d97 0x25c0e5819290f3)) (q (w 0x80420c83dc90f7 0x5ec0ba813c8403 0x10ec22b84df07bb 0x10e62db84388833) (w 0x4ca1cac3950789 0xeb4180487d823a 0x20d6244883490ff 0x123a2e5c4610b95))))) (q (q (q (q (w 0x22062d087418e82 0x168c20148838782 0x168e24084c70802 0x124a442c2a30485) (w 0xdf2443c485063a 0x173a1bec38304de 0x125a1c1c3c10dfe 0x1184358488989fa)) (q (w 0x223604581929117 0x1d0a447c2a10489 0x13dc25e47438592 0x123a449c4211123) (w 0xdbc1794895881e 0x226621084bc912f 0x1fd610188670fe9 0x125a44dc4fb0925))) (q (q (w 0x1ff244ec32f09fe 0x17023fec4870876 0x13ac3a645c1865e 0x167435e82f88e9b) (w 0x1f5624d87d4913f 0xf021e1c6c10785 0xd6444146c1913e 0x22861cb87d4913f)) (q (w 0x1acc24d87730bcd 0x1dd23b9c359036a 0x1bdc40281b508c2 0x20161a883c10b3e) (w 0x124a451c4e50f7d 0x104005449389e6 0x229e44087bc914b 0xf1a391c0830e45)))) (q (q (q (w 0x118436048a99102 0xabc1e348ab8eea 0x22be3f583ec915b 0x826281855f0411) (w 0x157e10186e70d61 0x466212811907d5 0x100a373c4810921 0x123a458c40107fe)) (q (w 0xd0444148b38b8e 0x22de1ea83ea916b 0x12423fac4110fe9 0xf541f448b989ce) (w 0x22f616783069177 0x22fe20b82a508b1 0x13ae24084eb0921 0xf02460c4811171))) (q (q (w 0xf5445848c383a2 0x51c20f48c58906 0x108436e87b4883f 0xc6618c84948dbb) (w 0x1172463c2030b05 0x80c17248c98582 0x233624285049197 0x20e23e4c4850f91)) (q (w 0x233e0cc8193030a 0xd4c28c48d185e2 0x23561c787bc91a7 0x1b9246bc44309b5) (w 0x84417948d98646 0x8bc2004095812a 0x66246dc487088e 0x10ec26a48dd822a)))))))) (q (q (q (q (q (q (q (w 0xc4436848df890e 0x121c20c48e1859e 0x1e9e15787a68833 0x302471c48b060d) (w 0x122c38048e580a2 0x239e10782ee8e03 0x12fa438c86f10e1 0x10b621684a3038e)) (q (w 0xc1a474c329092d 0xee2475c3050542 0xee618283070542 0x23b6176828905dd) (w 0x1aea41dc83b05d9 0xd418248ef8472 0x8ec18148f18602 0x121418a889a8477))) (q (q (w 0x23ce21083ea9137 0x4ca47ac033060d 0x23439a48f7807e 0x23e616783110e6b) (w 0x23ee10e82b304d1 0x8dc1ea81250fd1 0x11ac23a88f08fd3 0xae4106826091fb)) (q (w 0x24060bf845c91ff 0x20c0c282d700dd 0x1c2c139406f814e 0xe9c1e7470b8612) (w 0x213e210884e9207 0x8ea482c15f08b1 0x241e1d2823b815a 0x1c2a2c4c0490b11)))) (q (q (q (w 0x104056823511fe 0x239e16988e68e17 0x1d1a47fc3d507d9 0x12a419f47478742) (w 0xa7c26d49098746 0x8cc204429d853a 0xb54478490b8916 0x1c0616b8700921b)) (q (w 0xcc4487c4f3092d 0x244e27e87d09223 0x205a48ac2b308b5 0x111422a481789c2) (w 0x24661178266922f 0x85a48dc1210265 0xe441e042178122 0x247e1218300923b))) (q (q (w 0x4c2490c3910f01 0x1d4416f4923824a 0x1cb2493c351124b 0x123a396c0930622) (w 0xb5418249298822 0x24b604185b29257 0x239a497c2c104d1 0x17ec17d48e7810a)) (q (w 0x24c602882688bf7 0x5e00b80190181 0x32241ec3a91079 0x60c0c840c983d2) (w 0x5d409941e9822a 0xba410e49338246 0x1e3c3c349358032 0x121c200478f86a6))))) (q (q (q (q (w 0x10ec24384088803 0xd4424d86c2926f 0x4d40ae81308d87 0xff40ac811e9273) (w 0x126c2f1493b87f2 0x1fc287493d86a2 0xd44289493f80ee 0xb4c04485109283)) (q (w 0xd9c16a87468a23 0x54c0cf813c8e8f 0x21fa4a1c4c1097a 0x1d6243fc48905aa) (w 0x12d23acc49b036a 0xabc1e249458366 0x1c1e1b68706928f 0x15ca4a4c2930455))) (q (q (w 0x6c43ba45738592 0xe5c1e0494b86b2 0x171604c85c4929b 0x16e236dc30f0db5) (w 0x108445b494f8aba 0x6524a8c115116f 0x121c3df495388fa 0x23c0cc47bf8876)) (q (w 0x126c1c784ca92ab 0x1b361a886cc8997 0x1602428c12310a1 0x7a24abc4ef0876) (w 0x110448a4959836e 0x49411b8406922b 0x168e21d85a2880f 0xd8a4adc4431005)))) (q (q (q (w 0x29c380436384ee 0x257600d82188e03 0x257e21382bf08b9 0x10b249ac2891269) (w 0x13843df442d89ca 0x239e19388e68f7f 0x1c0245cc4871171 0x13b436447018636)) (q (w 0x20de20588368d93 0x22c242dc48710b5 0x13cc36e48b18906 0x162619685888dbb) (w 0x15d22a9c3690aa5 0x128c2cd4575863e 0x1c2e18d870a8b37 0x36a398c4e50e61))) (q (q (w 0x13bc41f40db89da 0x10142368408907f 0x1e1698006880b 0x205a13ac27704e9) (w 0x6443644098912 0xd3c135481784ca 0x22c38a49618686 0x258e0e784f30922)) (q (w 0x25724b2c28b0989 0xfa41f5895d8512 0x19944b3c4210dba 0x1dec2c586f70f2a) (w 0x197411183530592 0x199c33686630cbe 0x120419783290662 0x125c330846d0906)))))) (q (q (q (q (q (w 0x258c30488870922 0xfc005488789e6 0xf4c11183f892c7 0x10a40e684c487f3) (w 0xb0418f83ce839b 0xc14150833c92d3 0xfc48d433d860e 0x21ae04c886a92d7)) (q (w 0x21ac178825905d9 0x122416a830a84b3 0xd6c3ce82de92db 0x210a3cec6bf0dee) (w 0xb8416f84b50022 0x202421c6bf0dee 0x4d2281c5030a3a 0x664023851d83ea))) (q (q (w 0x22a24b7c0930226 0xbc24b8c359055e 0xe4434949738436 0xe3c3184693872e) (w 0x1472312c6930c4a 0x24b408a800b007e 0x48431d451d92de 0x2c01f81f5025a)) (q (w 0x2a349c195030a 0x218431d896b92d6 0x25ca4bac1b712de 0x1444068826f0676) (w 0x24c07c897505a6 0x70c0db832712de 0x25aa05ac51d016a 0x60c09e818512de)))) (q (q (q (w 0x664086817f0326 0x2d605a833b8126 0x14764b788f70015 0x4cc28e8051000d) (w 0x7d605a81f5022a 0x147609e81690b01 0x25bc04986930331 0x6dc0fb851c8d27)) (q (w 0x4a40868115038a 0x137405741298d26 0xcc0948193119e 0x24c09580c101f2) (w 0xcea057c693016a 0x2be34980af03ea 0x2d6015802f0605 0xbc2094c5650455))) (q (q (w 0x9dc1e041f588f2 0x1214249433b878a 0x1b74347451d8cae 0x7f41f1851d0d22) (w 0x1a421f1c45f05d6 0xf8c23782cf0926 0xca4188869087c7 0x124c1f186588927)) (q (w 0x1f3432c43e38682 0x93443e83fc8a3b 0x17fc171804d0492 0x1ac41f1851d0d0e) (w 0x5bc09f82b1086e 0x9fc390857b0b6e 0xcec15282950a82 0x117c21883c1078a))))) (q (q (q (q (w 0x195213fc15702da 0x159624a83e38906 0x7ca347c4f30cb1 0x1cec37f855704fe) (w 0x152c35e85af0b5a 0x1adc2a4854f0aa2 0x12843a286b3099e 0x9fe0ed8397099a)) (q (w 0x1e1c2a4c31d0cfd 0x1dec0338493018e 0x1bdc35e80eb01d2 0x169c2cf859d0a62) (w 0xaa414b8299078a 0x133c35b8565086e 0xe5c26684a10e8a 0x794358867e80cf))) (q (q (w 0x153e4b0881a8a97 0x152e194831d0a95 0x152c2a8c68f092d 0xcec2ce86bd0a9e) (w 0x5c403384330f5a 0x66c3a286b30d6e 0x14ec2db85470a8a 0x133c0ab81370a52)) (q (w 0x76c1cb84cd0942 0x66c13f818d027e 0x19e0ed83970f76 0x4fe2a883290c99) (w 0x5c60ed83970d66 0x196436e83310f35 0x1bdc1e082e30682 0x7cc2ac86ff0aae)))) (q (q (q (w 0x5c435986b70aa2 0x195c0ed839700ce 0x102c32a40678336 0x8428741718ca6) (w 0x35403980e701d2 0x84074407380f2 0x24fc063802181ce 0x1cc1b1807700f3)) (q (w 0x9ac29e852b0b2e 0xf041e2833b052a 0x156437f85550a5e 0x3560cd865680e7) (w 0x9fe2868537023d 0x9fa1b1c063004e 0x39c07580650046 0x1e2011c3f706c6))) (q (q (w 0x39a032c26b0a56 0x149c29080c70146 0x19203cc5090006 0x16741e2833b052a) (w 0x1f42c986bd0a62 0x14242dc406580ee 0x1dec14b8225086e 0xa544b040a38d62)) (q (w 0x14bc2ce83c1078a 0x1dc03e893f00f2 0x80c209407980fe 0x14a412a82510ae2) (w 0x8407580c7003e 0x169c2d085310ace 0xa6414a8433078a 0x167a00fc397052e))))))) (q (q (q (q (q (q (w 0xcec15581ff0502 0x15ac4b081430282 0x39e294852b026e 0x16741e282a50a39) (w 0x39c06380210a5e 0x1adc0518079003e 0x55c0b6848d0862 0x19403f807700fa)) (q (w 0x1c8200fc397099e 0xf1419d857902de 0xff401280ea8147 0x8c1038415004e) (w 0x15ac4b0843705be 0x14a429585630ae2 0x1bdc2d78021018e 0x169c2cf859d0a62))) (q (q (w 0x1592010c1570146 0x1e433880210866 0x1dc03e848d08be 0x1d1426684a100fe) (w 0x76c1cb86b7099e 0x5bc02c80e88043 0x149c29f8531018e 0x28c28485a70a36)) (q (w 0x1dec17c82970052 0x1acc35b801f0042 0x1fc03b807d02ae 0x1d1426684a100ca) (w 0x7e0ed8397099e 0x8624684930a91 0x1cc0f9801f027d 0x12843a286b3099e)))) (q (q (q (w 0x19c0ed8397099a 0x244005401f81aa 0x9602881348047 0x17cc02cc04d0269) (w 0xe5c012864b128e 0x234303406582da 0x1544237877305da 0x1302033c3290f8e)) (q (w 0x13cc0b4846b037e 0x196430387cd0f6a 0x19c326835106a6 0x251c2f9804d0266) (w 0x19e1528341072e 0x193424287c10c9d 0x4e408d820f0f9e 0x87c1ff8037024e))) (q (q (w 0x9a413381330036 0x19c325833100a2 0x6241e083c5054a 0x17a43b48065072e) (w 0x7cc0b685eb0dfe 0x76c00f85ed0ab6 0x196a00fc19b0cae 0x231a032c4910902)) (q (w 0x120c354406787a6 0x143c13540738902 0x356144896480f3 0x12fc26284a506f5) (w 0x3ae4ad88a281cf 0xbda09bc7a10809 0x1c4a0a0c39b0442 0x18c28140038006))))) (q (q (q (q (w 0xe341c3856e8287 0x5b60ff807882af 0x844048832705e5 0x9460178240837f) (w 0x8ae2b7855d0455 0x4a212ac48709ad 0x21406041298a1e 0x5241ef427f814e)) (q (w 0x13c1334145828a 0x2ac181404f8636 0xa5623881908503 0x49c14cc03711e9) (w 0xdee24d84b285e7 0xefa1fbc3450f59 0xd443fa43ff871e 0x105628385b48827))) (q (q (w 0x2392219c0910181 0x80c37a44858636 0x140e01481428927 0xe6c17b82970e05) (w 0x15ac2cc83608737 0xa4c1a1856e86c3 0xf1417b833b0782 0x106c25945078592)) (q (w 0x1964371865a8967 0x6be0d784b28a13 0x12ce19682c104bd 0x146e102822100f1) (w 0x158429280010141 0x61a1827b12c2 0x1ec1a5835d00f1 0x181c271837280f3)))) (q (q (q (w 0x9aa1aec4a30ca2 0x1284412437383fe 0x127c14b83608943 0x10021b0c4cd099e) (w 0x15ba28ec43b07aa 0xfc21adc35b0692 0x12cc2c245218842 0xb7a259c1fd0c7a)) (q (w 0x44281437386e6 0x1bdc35e82df05ee 0x123c3f085c90b8e 0x89428d45038592) (w 0x3ec30141ff83fe 0x95621d8254844b 0x121c1ea843b0805 0x14a623983e88a4f))) (q (q (w 0x4a203cc07500f1 0x95a094c01103fe 0xa12bc277001a 0x414308427780c6) (w 0x1e4171452f81fa 0x14ee16083ce8a6f 0x14fe196853d89c6 0x18aa2a2c1cf0dd9)) (q (w 0x255c08e858110ee 0x1884028875502f2 0x16bc277817f01f2 0xf6424784130b8e) (w 0x5e407c862e82f3 0x151e038874282f3 0x1c420bcc1790dd5 0x3e42a4c61b00fa)))))) (q (q (q (q (q (w 0x5e63a181790a97 0x153e30f80fb0cc5 0x19b20bcc1790c91 0x5e60bc863101f2) (w 0xe442aac1050ca1 0x41434e417982f2 0x1566028892e8aaf 0x1ffc060821f0fb1)) (q (w 0x19222aec32d00a2 0x454457417982f2 0x704238880a8ac3 0x158e08a88dd032a) (w 0x18a449381fd0ac1 0x159616483910c5e 0x158e08285630d29 0xe142b180f90ac9))) (q (q (w 0xe442a4456380e2 0x1f4297454981f2 0x5e42b185490c6a 0x1fac0d283ee82f3) (w 0x196a1f7c11511ba 0x5e6324874302f2 0x14be30380f50c39 0x64c398818310c1)) (q (w 0x1c42a581c50332 0x1c9a0bcc39102f2 0x5e43a14549907e 0x714272854882f3) (w 0x5e60bc855489cb 0x155c17a80f90c49 0x21e43bc417982f2 0x152e0f588d68a93)))) (q (q (q (w 0x152423881930ee2 0x19222a4c4a3108a 0x60c0f6417982f2 0x105c20c455788e2) (w 0x20dc0d88655096e 0xbec03182770102 0x1e6c0288263043e 0xb2430e86590ca6)) (q (w 0x1c42b0801103fa 0x4628f818903fa 0x42013c0271275 0x1af435f88a9054a) (w 0x1bdc16f85c70b5e 0x1d0c164848f0b92 0x5e41c8838502ae 0x19641f786528023))) (q (q (w 0x1c400882070103 0xb7c0fe86bf0e86 0xb2424785c90dee 0x4632d81790b76) (w 0x1e6a0abc19b0c8d 0x194404083d90aba 0x1af435f874300e2 0x1bdc16f81fd0b8e)) (q (w 0x206164848f0b92 0x460bc85bb0022 0xbee19680510ffd 0x1c430e84e10a91) (w 0x441c2865b0e86 0x87c2fd43ef8722 0x3041e4809b04c2 0x1e6c19680510a7a))))) (q (q (q (q (w 0x7f416486510cb6 0x441c280710793 0x156220cc3d907de 0x10643a1451f865a) (w 0x19541e983e08833 0x7b40ca84870212 0x1ec42a481bd0aae 0xb2420c89248a7b)) (q (w 0x155c0f587fa8833 0x23740ca877108e2 0x138c2a381eb822a 0x7c432d86510ca6) (w 0x5e41c283ef0832 0x89430840118022 0x16ec0bc42258c4e 0x3c430c40118022))) (q (q (w 0x151430341798c5e 0xd441c8834102f2 0x18720bcc01106a6 0x106632883ef81f6) (w 0x5e4328454982f2 0x157607f86068ab3 0x1564008856386be 0x15cc29f864a8acb)) (q (w 0x7ac0ca86530212 0x57c14e453f89c6 0x484143812d04e6 0x1ac00583cf1212) (w 0x23c05c80bb031e 0x1e42c1406b8106 0xf24084809f07a6 0x7ac0ca853f0ca6)))) (q (q (q (w 0x155c1ae839d0592 0x6f40f684870caa 0x38c00883410e1e 0x11bc03584e3070a) (w 0x12f40de877103da 0x142425184e30e1e 0x441a083850cb2 0x15642a480e302f2)) (q (w 0xcb4060406b8aca 0x1ac319409f80a2 0x38e0cd873e80d7 0x14bc0bcc19b0c91) (w 0x1ac008839106a6 0x41432440118ca2 0x1ac0cd801103d7 0x1fc13b40118cb6))) (q (q (w 0x9de07e860680d7 0x220c1a9835d8c92 0x110c22c43c98022 0xa140de877107ba) (w 0x128c21384bd097e 0x181c2a286328a13 0xd4c1a883410cb2 0xf240cd80111106)) (q (w 0xf240f586508793 0xcde24e83368a7f 0xf6425984af0101 0x9f424e851b0412) (w 0x1ec0d884b7096a 0xb8416f80630a06 0x87c2e486bf0dee 0x171c35e82f70052))))))))) (q (q (q (q (q (q (q (q (w 0x2063f082c9091e 0x11c2fe892d0015 0x1942104c03f009a 0x1e6a040c0810ac6) (w 0xb7c13ec1fd0ac2 0xb2424785c90dee 0x20f41d182728967 0x142432a848711be)) (q (w 0x196432584a30446 0x26c04f84b28a07 0x87c17d85028967 0x1f842a384b28a07) (w 0x18cc00883c90ca2 0x1ae42bb853c8967 0x142444c858b0ca6 0xb2413e850305ee))) (q (q (w 0x27c32c84e30946 0x1f8404d834103e2 0x14fc04084b30ca2 0xbda13ec0110792) (w 0xe410f848f0fba 0xfc090812d02c2 0x1c3c0c787710016 0x9f4041808f0cb2)) (q (w 0xd0416487e10136 0x14fc04084b30ca2 0x14da008c0110792 0xd2c164822103fe) (w 0x4600886328073 0x196c008819b0a7d 0x20620b83de8023 0x5860e287d30e55)))) (q (q (q (w 0xe3c0c7c39f0dd5 0x143c1b941ff8022 0x218409a407980f2 0x1e2110c11512b2) (w 0xf9203ac07b00ea 0x7fc2a74079882e 0x7fe008839f071e 0x194407e87c31105)) (q (w 0x4b20ffc1ff020a 0x192213ec121007e 0x8140b641ff83fe 0xe7c1c7841882db) (w 0x1fcc30342058022 0x196408a85208697 0xb8c0fe82470f36 0x172437b82c900e2))) (q (q (w 0xd6c4214373891e 0x68c05081d90a46 0x20a42e488070936 0xb2417b80290daa) (w 0x1f8424785c70d7a 0x1ec112435b8022 0x18c17b80290006 0x171c35e82c90fc2)) (q (w 0xd82001c205091e 0x1d416f814304ae 0x18e40ed849f02da 0x1b542e486f70006) (w 0xbdc01485cf0ad2 0x5043f0806306b6 0x123c2e386bd0592 0xe0ff82050022))))) (q (q (q (q (w 0xabc31c871d0411 0x34007876b0142 0x50c16e85250182 0x235444189610666) (w 0xb6c0318003077a 0x172435c848d05ea 0x26c2e786ff0daa 0x8143f082f70052)) (q (w 0x1af41648141048e 0x440ff848f0b8e 0x27401c83608007 0x19441f7880703b6) (w 0x9ec12483c50052 0x1bdc001874305c6 0x173c37f86d50b92 0x171c35e82c905ee))) (q (q (w 0x7fc10287e1091e 0xd2c1b940038022 0x181a006c0710116 0x34001403991aa) (w 0x194404f864a8007 0x1f84001800d8136 0x23743294075840a 0x17404ec1f3034a)) (q (w 0xac422f80e907c2 0x15ec31c81db018e 0x25842a080a10a56 0xf1428382930a46) (w 0xd0c0a182dd001e 0x1d446a8883069e 0x1744298855b00c6 0x173c37f85c90d72)))) (q (q (q (w 0xbdc01486d51052 0x123c2e386bd0592 0x440ff82050fc2 0x5140f9405d8006) (w 0x133c21a87ad0146 0x47c1fd407587a6 0x11a403a81d90992 0x284000806907a6)) (q (w 0x61a1827b0d72 0x1d421a80a30139 0x8ac00081db099e 0x141c14985230a6a) (w 0x9ec0068343078a 0x156c02e874305c6 0x172435c86f70ba2 0x20a42e786ff0b5e))) (q (q (w 0xb2417b80290daa 0x1f8424785c70d7a 0xc00881ff040a 0x40c17d85f68003) (w 0x7cc0b78651043e 0xa5c11587ad035a 0x76c24f84cf06c2 0x156c20c88070c72)) (q (w 0xa436a88290ba2 0x171c35e82c905ee 0x9ec00887e1091e 0x22c3a182e30072) (w 0x1bdc001800100e2 0x8142e786ff0b92 0x440ff848f0592 0xe0cd80018c66)))))) (q (q (q (q (q (w 0x1922006c0e30c21 0x1084294401181fa 0x3f430540399132 0xc0f5405d8cba) (w 0x19441a9827680d3 0xe00180690c92 0x32008c19b0021 0x43a1888300fa)) (q (w 0x1d0c03e860701fe 0x60008003040a 0xb2446a835310e5 0x126c0d887a48007) (w 0x117c1e88798801b 0x4443dc406987fa 0x27607d862c80eb 0x32204fc43f0805))) (q (q (w 0x246a050c13d0f26 0x111422c40a382ea 0x1dc425d8175018f 0x38e07c862c8193) (w 0x4f2074c1cf0f6d 0x432b41038f72 0x14439782fa823f 0xa8413783ba8283)) (q (w 0xbec16083cf043a 0x8720a1c4f70a3e 0x50e28f814306e2 0x8720b6c237102d) (w 0x5be271851f0a12 0x1dc40f487e70205 0x40e098813502ba 0x47a0d6c11500a2)))) (q (q (q (w 0xe3c1e041d98b82 0x139c03241e986a2 0x167c0f481f38cb6 0x1e6c328835110ce) (w 0x7641ec811f0cb2 0x7fe07c865c83d3 0x1e22102c04712c5 0x105c2e6420989fa)) (q (w 0xfb41f5835103fa 0x3fc3f581a50ca2 0xb24329811511ba 0x74a112c1e90116) (w 0x60c0a9849109fa 0x1fac0ca83eb08e2 0x1a2124c11511ba 0x4c432a811d0446))) (q (q (w 0x15f401f85af1246 0x1c404787630016 0x454496835f0492 0xb2432586530c0e) (w 0x1a60f4811f044a 0x89604581cb0331 0x15fc24b846d0ef9 0xf443be4257865e)) (q (w 0x12042d7849107fa 0x145417086af0afa 0x88c12b869b06a6 0x23c00589230d4e) (w 0x89430c824900e2 0x4d4098811d02ba 0x1a8c08a892d040a 0xb240f480690cf6))))) (q (q (q (q (w 0x9b447d4069823e 0x4cc01b8245023b 0x72c089817510da 0x144045888d032a) (w 0x92601b812683d3 0x4c40ca815d102e 0x11c41988051004a 0x1952012c7cf0906)) (q (w 0x9a40fe858307a6 0x120c19882c9079a 0x1cc1a8851884af 0x7f42c183d30d2e) (w 0xb2412b845104d2 0x1a9212bc4830662 0x95c3098665001a 0x360fc84810592))) (q (q (w 0x160c1e681fd04d1 0x1a9c00183d30d36 0x3430c86a30d5e 0xd409988e500e2) (w 0x87c08e8245006e 0x94084811310da 0x120c24b877d03d2 0xcc423684710902)) (q (w 0xb6c03487cf00a2 0x3608f82c905ea 0x960ca84710f69 0x125c05e89390ee1) (w 0x943da829509e6 0x47c3da800c804b 0x1a637c8794806b 0x16a42d783630fd9)))) (q (q (q (w 0x19c2b983e100f6 0xb2432a860707a6 0x47c24181090406 0x1c543b88155039e) (w 0x9401a864b001a 0x19ca01ac11f001a 0x2f633e860b0006 0x1cc30a80030d2d)) (q (w 0x2f424182c900ce 0x22c2e087b50902 0x94084803500e2 0x1a52012c11f001a) (w 0xd630985c111a6 0x1a941648715039e 0x120c34f82230902 0x19c045803480cf))) (q (q (w 0x120c352869f0446 0x9433a87b50902 0x96006811f0592 0x24b410281150205) (w 0x24440068025006b 0x1e8a006c11f001a 0x661f683eb0032 0x962368471032a)) (q (w 0x6640c1810d0279 0x1ce0e580678326 0x322006c00d0c65 0x1fdc00b40bd856a) (w 0x108c10683f08193 0x71405d87148207 0x47648787b5110e 0x7a61b3837104e5))))))) (q (q (q (q (q (q (w 0x3424d875f0ab9 0x196408f84e90cb6 0x2a4052800a83f3 0x1e2c3bf86b4814b) (w 0x142a054c351071e 0x1e2c01485dd00d6 0x6ac1648783003e 0x6ac32d80a906a2)) (q (w 0x7e4328800d00d7 0x157a054c11f09ce 0x2a432c41f98592 0x80c37786b08153) (w 0x57409342458592 0x19a212bc1350262 0x9ee00086990a02 0x198a149c4ff0c91))) (q (q (w 0x2a413d829309fa 0x3f4402861684f7 0x13bc35586ad071e 0x2a4334800d04f6) (w 0x105420e427b8002 0x13f405486488527 0xad412840a984f6 0xefc21888be84f7)) (q (w 0x126c1c784cb0962 0xac615d845c852b 0x2a432886e700d5 0x19240ec800d023e) (w 0x22e432d406b8cb2 0x1f4432541d98caa 0xb8e2e0865085bb 0x1afc2ce85eb0529)))) (q (q (q (w 0xa562c586bd0b22 0xe3c16486b10ca9 0xd443c4829505ba 0x19408f429582fe) (w 0x2a417182950152 0x1a5214ac11f00d6 0x3f430c432f913a 0x1e2435382230b4a)) (q (w 0x1f4433d85c10d36 0x47c03580a9001a 0x1b9c357406b852a 0xa54054811f00d6) (w 0x224c23988f280d7 0x1ac279811e8153 0x6a43d68166852b 0x76c40c84a10676))) (q (q (w 0xe3c1714167803e 0xb8c08f41a9823e 0xd0e3c486548667 0x181c1a5c0f10c39) (w 0x16c42ce85eb02ce 0x1ac42c786bd0b22 0x1e2416486550446 0x3403e8295023e)) (q (w 0x47a0b3c3330352 0x59e0b3829505ba 0x145432983411131 0x19542358223048a) (w 0xa541c787890922 0xccc035811f02ce 0x1ae08f829505ba 0x1ae03581f3023d))))) (q (q (q (q (w 0x195411185a506b9 0xa5417180650f12 0x19614a82dd001a 0x59e33280fd0c25) (w 0x192a034c069077d 0x10b40f341a98662 0x91621e840483e7 0x79a10ec21d04c5)) (q (w 0x10a40f042638852 0xb7214ac4bf03f6 0x13d403283e3081a 0x1f444b343338f6a) (w 0x120c23682db0d3e 0x169431f434f89ea 0x1a940b38223023a 0x125c19884810cea))) (q (q (w 0xd3c24b833112ce 0x13d43da846d05b6 0x91c4b3411d8666 0x47419784970dbe) (w 0x11b424682db0666 0x197208ec4f50f6a 0x259a0b3c40d1222 0xb6c0b386651222)) (q (w 0x120c333846d00ca 0x116a032c7b5023a 0x19408f411d887a 0x1efc131845482cf) (w 0x195a131c7fd0876 0x35410c406580ca 0x9cc159845c81ab 0xfa42528861041a)))) (q (q (q (w 0xcbe3c786068433 0x41432882c9071e 0x2184099433381fa 0x213c2398218869f) (w 0x196a10cc4210fc6 0xe443c7435b84c6 0xd86224840286bb 0x414315835d0d2d)) (q (w 0xd6c07e80f90c2a 0x4a2199c2c90666 0x133c40887db052e 0xa403186f70daa) (w 0x146443a859f0b3a 0xb241c786c10782 0x2e40b6800a80c7 0x17404780830176))) (q (q (w 0x18c1a0835302c2 0x20c0c9412985b6 0x7bc08981830016 0x1440218933026a) (w 0x41407c81290ce6 0xccc31981fb03aa 0x18cc4a8817f098e 0x1441a741298666)) (q (w 0x6e40e287a10c6e 0x4a61998129038e 0xd4c0bf884700c5 0x71430a81050d2e) (w 0xccc094864101fa 0x1aa427286408253 0x4a6199812906b6 0x108408b80d507d1)))))) (q (q (q (q (q (w 0x1a5206ac3d511e6 0x1754082839f065e 0xb6c06a80f901fa 0xd4c031416d8592) (w 0x7ec34a861303aa 0x35431f810501fa 0x18e0b682db02fe 0x18c13180d50ba5)) (q (w 0xa7c162406385b6 0x11540828101050a 0x5fc210871f08ba 0x91c20880630d3e) (w 0xa6c47b824080c7 0x200c21f845b026e 0x6e40e387a102fe 0x18c32a82f501ab))) (q (q (w 0x1940b38129048e 0x84c08b88fe80c7 0x18e27c8062822f 0x1c7c073828508b9) (w 0x3f408286530842 0x102c27c82db02fe 0x39e03180650002 0x4a61a7816908a9)) (q (w 0x218402888030842 0x7240dc805d0c26 0x1154210869482cf 0x1441a781690fde) (w 0x1084329416d8c96 0x7261a7816908aa 0x188406c805500a5 0x72402680510bee)))) (q (q (q (w 0x15f429686bd044e 0xb241a987870b0e 0x55403e80010816 0x102c43080f902da) (w 0x6e40d288030002 0x420580e702ce 0x4a202ac06300ca 0x1914028880310c2)) (q (w 0x6e425780550c6e 0x420580e7038a 0x15627c806300ca 0x19406cc40f0001) (w 0x200a02ac06300aa 0x2182031c455087e 0x1543244065909e 0x39e117824480ab))) (q (q (w 0x121c09e87a106c1 0x476159811c8253 0x25b20aac4290279 0x13dc4af4167875a) (w 0x6e6188827e82db 0x2820e4c3b50811 0x13bc13140a18396 0x2f627b80bc844f)) (q (w 0x28a0a1c32d0285 0xbb4145821b04ba 0x140a88183027a 0x11f417883e711a2) (w 0xde40c984770986 0x28e0e780970332 0x259a122c40d07f1 0x55212ec7b508da))))) (q (q (q (q (w 0x55626084c5094e 0xb72131c44508b5 0x974329427f89e6 0x1034279834284bb) (w 0x91c16d825c8517 0x9fc02a806b0516 0x104133425d8cae 0x25244a7843684ff)) (q (w 0xa3e14787088517 0x5be0b780c90a3d 0x32628f80c90285 0x181a0a1c1ad02dd) (w 0x1dc4033416f80fa 0x3260a180c880cf 0x4a61ee87910251 0x152066c0cd067d))) (q (q (w 0xbda02ac25d0b76 0x22c039414387ea 0x1ccc43a42f19266 0x237c1c282c90ca2) (w 0x196c02a84a309c2 0x1441508250865f 0xbd4033893310a2 0x138446f807100aa)) (q (w 0xcbc32d84870946 0xa8612e800102e2 0x176c303805105e1 0x15432880010006) (w 0x176a001c25d0542 0x4033893300a2 0xa86038825d00aa 0xbc6028893300cd)))) (q (q (q (w 0x40b882a10005 0xe02a803504ba 0xa863b8881f0279 0xcbe208840b0ced) (w 0xcbc33a840f0d3d 0x9cc11782fa865f 0xcce1b383710bb6 0x4dc22d87ef04f5)) (q (w 0x4ec0ba843f1266 0xbd419981cd0542 0x402a800309ee 0x3ec064413784ba) (w 0x4dc19740c9865a 0x416d82f50192 0x326001805504ba 0x11cc3f180bd04e5))) (q (q (w 0x2a4479836706e2 0xc27b80c9022a 0x87c129400380aa 0x2a61ba827280ab) (w 0x57c09e40bd86d2 0x4de0cd865e8193 0x109c41184751121 0x85610a827282bf)) (q (w 0x195c129c10502f1 0x16ec31a425d8ca2 0x9763eb825d0c86 0x97413dc0030c99) (w 0xda416882ea84bb 0xcce3a5817085d7 0x1d5219fc36904e5 0x714319434380a2)))))))) (q (q (q (q (q (q (q (w 0x1c7c17383e8869f 0x6421adc42107aa 0xa540f08477021a 0x7860e2817f0e4e) (w 0x3ae0e381e701d5 0x226401c84a50429 0x85425288988073 0x231445d843d05ce)) (q (w 0x237a0e3c90f0842 0x200c0aa42158746 0xa56159826682ab 0x1d41ee89170279) (w 0x1d62108473094e 0xf3a173c6cb04e5 0xb9c13983bb057e 0xdbc19180fb0aa6))) (q (q (w 0x82c2bb865a85cf 0xbd417389690a3e 0x50400542e786de 0x46c16882ed010a) (w 0xc7c07d81bf0776 0x1b240ab866c86bb 0x86a0abc36f0646 0x24c44b847d0b8a)) (q (w 0x86e1b7832311b2 0xad4150817504c5 0x55e1b78157039a 0x1ac201cc0750071) (w 0x7341504263858e 0xaac1ab83c6839b 0xaae05e81548543 0x74213fc32704fd)))) (q (q (q (w 0x7460fd83c103aa 0xbdc17c80290455 0x119401382fc83ab 0x8ae32a86b10446) (w 0x24c217cc4f91201 0xbe432e86fb041e 0xc9c49842f98842 0x4042f94357841e)) (q (w 0xf1432482af06c3 0xd8e24785cf0dfe 0x19c29c89330455 0x18cc38d826b009a) (w 0x16bc35e80030be6 0xa9c19d83630336 0x8ae45983c5055e 0xd1c31980a30c0d))) (q (q (w 0xf041b1819b0456 0x46c49c40a39102 0x4e43258051037e 0x192a115c4f902aa) (w 0x2bc115433b86ae 0x1bfc32483c10682 0xcec051848f0b9e 0x173c37f83c5054a)) (q (w 0x192a115c0a3091e 0x26c3ef40a38146 0x24c37280c1058e 0x28c19380510b76) (w 0x10e2051c8b50456 0x9143f6854102b2 0x187407c864882b3 0x8ae0cd80a30722))))) (q (q (q (q (w 0x152c319871b00cd 0x8ac00184e10c3a 0x196c05183850722 0x782033c0a3071e) (w 0x5a412440a389f2 0x83c028875504ca 0x5c4325870d0666 0x5fc27c840f07e6)) (q (w 0x9ca0b4c0670006 0x83c15982bb05d6 0x1bec332865d05f2 0x103c205800302d2) (w 0x1d4054416980ce 0xd6c3f1871f0aa6 0x13e412385db01aa 0x47449982aa80eb))) (q (q (w 0x195403a864b00a2 0x19c17a817f09f2 0x1044332407582d2 0x16ec03a86488153) (w 0x102c01a865280eb 0xbc206ac07500ce 0x195401a85db0126 0x19e06a807500ce)) (q (w 0x1d6333840b0cc9 0x35633284110cb9 0x476333840f0cb9 0xb4413f82310775) (w 0x236407d857501b6 0x25a4160831f0126 0x222a06dc4f706de 0x1b5435e8639073e)))) (q (q (q (w 0xc7c1b7815e82d3 0x9a4017825e82bf 0x8ae033865083c3 0x8a62a182290a19) (w 0xb9a0f5c1eb0455 0xbea0abc4f702ae 0x1872122c969111e 0x86c31b424983b6)) (q (w 0x224410f842705f6 0x1adc0cd849905ee 0xdbc1cf81690c72 0x18742e386d50d7a) (w 0x92424780fb03d6 0xd720b4c0fb03d6 0x9143a9823101b6 0xdbc160896905f6))) (q (q (w 0x5a40ab40db89ee 0x55e11581eb03e2 0x57c4b4857701b5 0xdbc0ab832f09ee) (w 0x224a06dc2f50456 0xe627b836f0072 0x36e32a80db0456 0x19e06d806704b9)) (q (w 0x55e23c846f080d 0x86a09dc13b0399 0x57e1b78891084e 0xdbc0af847511b1) (w 0x15d20afc0670456 0x24c18f880102ae 0x8ac06d806702be 0x10ca01cc22b0072)))))) (q (q (q (q (q (w 0x21bc00540678092 0x55e27981c681b7 0x1b40d080dd019d 0x57e26080ed81da) (w 0x14ea0b4c2c10aa5 0x37426041c786ce 0xc0c004824281bb 0x13040d080ed019e)) (q (w 0x19743c6824e81db 0x123c2e785690b76 0x87c067813b0bb6 0x122c495830100da) (w 0xa9416a874701da 0x224c07f810501f6 0xd9c2528271079e 0x1b6001864f038e))) (q (q (w 0xd9c25280dd0e8d 0x122c0af892a819f 0xd9c252827101da 0x33e067874701f6) (w 0xc06784970d21 0xd9c1e782c100da 0xf3c0b4864c80db 0x1b61d0806d06ce)) (q (w 0x33e22382390801 0x37628e80370a4d 0xc02076c34504d5 0x193a09dc47108fa) (w 0x4330415f84f6 0x7e0d5801e82d3 0x71e00180390d01 0x1c0418d829901b5)))) (q (q (q (w 0x1f8a06dc2330916 0xb820e6c4a309c2 0x1b8438141eb8b96 0xd7c2e587f08437) (w 0x12ac09484008457 0x237c21d84730952 0x244177412989da 0x29c10b800a8123)) (q (w 0x11b4188830511e2 0x24c0c9421788f2 0x9161af87f48473 0x1e7a124c22f10e1) (w 0x145c0c6846308ce 0x1ae424982de831b 0xebc495424f8dee 0x9ae27e88e884bb))) (q (q (w 0x9ca13dc7a70c01 0x24213fc37706d6 0xdac17640918422 0xb4c04482ec8533) (w 0xb1e27687aa8557 0xc1a158c42b0561 0xe3c42a42e7814e 0xd6430282ec85d7)) (q (w 0x2a178c2db0682 0x5ac09e42f9814e 0xad415f827285f7 0x116c0a982fa860b) (w 0x1dd217dc19f08ba 0xb2443a4333870a 0x200c032433b86a2 0x108c45d406582ee))))) (q (q (q (q (w 0x21fc486824282ef 0x147406e8240868f 0x8e042802281bb 0x1aea1adc4ef11bd) (w 0xa7e14f829b0d8e 0x220a0f5c75103d5 0x13e4032435d870a 0xd8e02488a480cb)) (q (w 0x11041d88489105d 0xe4c15383be86cf 0xdde440894686e7 0x238a1bcc4891015) (w 0x1384365423d847a 0x250c0b5876c8727 0xe520b5c4a309b2 0x13840b54395854e))) (q (q (w 0x67c0a580c882d7 0xbdc23280268193 0x9e2d786bd05fa 0x1d920a5c2d90671) (w 0xb543c242d985b2 0xce61c8889e85fb 0xe7e34380030d21 0xb2e1658349066d)) (q (w 0x9a2033c32700cd 0xeee10583498576 0x108445d895d116d 0x100c09181ca8793) (w 0x6401288dd0b2a 0xc1a1e6c3d5022a 0x56c38143078486 0xc7c38343d18d66)))) (q (q (q (w 0xb9e16b82e687b3 0x86214fc3b1053d 0x13e40aa421989f2 0x32606482fa82ab) (w 0x93a124c26d0491 0x1fe42ae42038406 0xea41d5861d0cb6 0x1652127c0030cb2)) (q (w 0x21441ea82250032 0x45420780250caa 0xbee31985db0c96 0xea631981150bb5) (w 0x90412881250262 0x162a11fc2fb047e 0x87c0fe82f70a26 0x9cc15c828304d2))) (q (q (w 0x187406b865b0746 0x2024303835f01f6 0x144196865901fe 0xc16d82f5047e) (w 0x7c40cd80010592 0x165206bc24f070a 0xf3400c843f00e6 0xea4207865507aa)) (q (w 0xb6c31985db0c96 0x2a039c1f10336 0x49a08bc7e9022e 0x4d40ae81170282) (w 0x14449681150262 0x45c0948170822f 0x181c30e87f90cb6 0x196431980ff01f6))))))) (q (q (q (q (q (q (w 0xc03980d70336 0x102c31440738002 0x1cc32440d78c56 0x192c207865480e7) (w 0x1ce0828072822f 0x8520a0c20d02ed 0x1c0a0aec4ed0952 0x1ff416341438286)) (q (w 0x856208874082ef 0x8fe27781e70e4d 0x1bf2120c21307d9 0x23c2127c48b07aa) (w 0x1eaa128c489074e 0x8cc02742b989de 0xb441b288d8809f 0x29c16b86ce858f))) (q (q (w 0x5141bd42f7862e 0x51635f86b90836 0x114a17dc38f07a1 0xe5c461437b8546) (w 0x6bc3e241db83b6 0xa9e15383c4835f 0xd541df82790961 0xe8e31d863284f3)) (q (w 0x4620bbc2c102ed 0xd4c34443ab87aa 0xf3627b8748877f 0x8f21f0c3b11039) (w 0x166c319423d815a 0x7561cd81d487c7 0x6d43c384610eed 0xd441e3859f0dee)))) (q (q (q (w 0xf960d48888878f 0xcea1f3c35105c1 0xa43b743ef871e 0x230c0d981a702b6) (w 0x24f4360807700fe 0xfbc28c849b05d6 0x1de1a882c9071e 0x12a41d680cb0e51)) (q (w 0x12241d6892a80ff 0x24c1b687168197 0x8c412f41a7865a 0xcb646785d88367) (w 0xfc604180a70909 0xac21fcc0510441 0x1cc306417d82fa 0x6d40f542b18c1e))) (q (q (w 0xfee1cb86b283d7 0x18321fec8530c65 0x2a203c35106b2 0x71c34644098026) (w 0xfde1aa83f6838f 0x57a20ac4cb0c9d 0x55e3ad8157063a 0x1944190831502bd)) (q (w 0x19420abc75b02ae 0x179c20a43158f2e 0x18cc0d589410f96 0xfa41f581fd022a) (w 0x196c27e844b0c92 0x10c40ab86590b46 0x1e241ea83151162 0x55e3ad83290c9a))))) (q (q (q (q (w 0x193a0d5c2d904e5 0x1f1c18e864d00d6 0x71442b865880d7 0xe3c03441c5834a) (w 0x92c3c140698592 0x1254327806b00d2 0x1f1c32683510f92 0x1a4104864880d3)) (q (w 0xc5424183f303b2 0x181a034c1570ca6 0x21e043806b9296 0x1a40ecc7670c95) (w 0x120c18c864e8413 0x193216cc0690c96 0x8bc3c182730416 0x8be1348267043e))) (q (q (w 0x1b542ef839b035d 0xb7c2be873b0d7a 0xe3c24d83510592 0x6bc192864c835f) (w 0x120c1f9825f03fa 0x196c42581570ca6 0xf9432482d910b6 0x97e18a80690c96)) (q (w 0xc6617782d306c5 0xc6400980870015 0xbc12d87830c9a 0x1924117825f043e) (w 0x196c1c7849b07ca 0x212c18a82d910b6 0x752009c0690c96 0xffc2ce86bd0daa)))) (q (q (q (w 0x87c1038871054a 0xd441648783035e 0xe3c32586530c9a 0xcd413781d9005f) (w 0x216c32d81a90026 0xf94324815707e6 0x4e16c831500d2 0x55c3798249076d)) (q (w 0x212c1988315077a 0xb6417a80690c96 0x6a2009c2090026 0xbc32d408780d2) (w 0xcd413780870de6 0x192416c82090026 0x55c1f9806907ca 0x1ed432c4013862a))) (q (q (w 0x1962009c4830026 0x10ba017c0030d9a 0xcb4319406982a6 0x54e05583b2810f) (w 0x18ca0abc2d10531 0x6944a041938326 0x6aa0d4c3510f66 0x3fc1c04187830e)) (q (w 0x6ae138826d079e 0x50a0d7c3e50c91 0x19520a1c6bd0daa 0xd4416f41d58026) (w 0x134432c41d98592 0xebc06642078006 0x70c31940cd85aa 0x82623085e28387)))))) (q (q (q (q (q (w 0x54a046c08d0eb9 0xb2c3904153845a 0x9e1118026845f 0xf3204bc0970c65) (w 0x241426b4249857e 0xe34153425b8886 0x22e045863284bf 0x9be13883ad068d)) (q (w 0x1dd20c2c1850c65 0x71a138c49d068a 0x251a0e3c2f5020a 0x40431185f90722) (w 0x173c37f803901f2 0x71e000848f038e 0x18ca086c10d0c65 0x65431941918322))) (q (q (w 0x6de0db8632832b 0x18ca0e0c1c10c65 0x65c31940938126 0x6660cc8632832f) (w 0x18ca041c0830c65 0x23c31940898112 0x26604c8632811f 0x18ca089c1130c65)) (q (w 0x6ec31941838306 0x6f60de86328377 0x46a08ac1150c65 0x73c319411b8312) (w 0x73e37286328313 0x18ca0e5c1cb0c65 0x137431942998fca 0x53e0a786328597)))) (q (q (q (w 0x18ca16cc7710c65 0x1fac31942df8fce 0xc663d98632862b 0x18ca18ec5b30c65) (w 0x1c31941c98392 0xc8643d8632800f 0x18ca192c8dd0c65 0x1cac319432d919e)) (q (w 0x1be0378632866b 0x18ca1a3c6d30c65 0x1b6c31943818a22 0xece3968632875f) (w 0x18ca1dbc92d0c65 0x96431943cd8e2a 0x2be057863284b3 0x18ca1e7c7f50c65))) (q (q (w 0x104c319441590d6 0x10662ab86328827 0x18ca110c2210c65 0x58431940a18142) (w 0x106e272863282c3 0x18ca112c2250c65 0x3a43194025804a 0xd601a863281d3)) (q (w 0x18ca0d6c1ad0c65 0x28c31942398472 0xaae15586328147 0x18ca20ec7250c65) (w 0xb1c31941198232 0x108e4a98632858f 0x18ca214c9550c65 0x1c8c3194245848a))))) (q (q (q (q (w 0xfc61f886328857 0x18ca1fcc3f90c65 0x71431941a7834e 0xeae1d58632838b) (w 0x1a120d4c1a90c65 0x9ba216c6870026 0xf54120442f862e 0x7ae1af81ea8483)) (q (w 0x10ce255818308fd 0x65a21ac3131091 0xa020cbc1830376 0xf0c3ac41bb876a) (w 0xc3c410428186b2 0x11844a543b5859e 0xf6616783d88787 0xc4c18480c304e5))) (q (q (w 0x21400580ad046a 0xc4c17683d9037e 0x29c1844085859e 0x2141b6836504e6) (w 0x98405a84088187 0x1b6400540b585d2 0x8ec11682cf016a 0x30c0428313074a)) (q (w 0xd941b682730582 0xeb426a4085810a 0x1a2a05ac4890952 0x57a061c6871182) (w 0x196417a823b8072 0xc26001865885d3 0x9ca09dc13b0329 0x185a14ac869052a)))) (q (q (q (w 0x2ec0ca42b18562 0xdb6169884c86cb 0x64a0c6c1090319 0x19621ecc1890116) (w 0xdfa204c607036a 0xa6c1394437850a 0x83c1f48265050e 0xd8c1688479064e)) (q (w 0x9a2143c35711ce 0x1441324357914a 0x244473800a87d3 0x4ca21cc327050e) (w 0x2441ab87d108a2 0x99401b828711ce 0x195c10783270082 0xd0c0bc43578872))) (q (q (w 0x99401b82870532 0xd5c10783270082 0xc9c14380910016 0xacc0d9404191ce) (w 0xaec0f041b384e6 0xb4413941b38366 0x226044819483c3 0xc22107c3970941)) (q (w 0xdc439b42658ff2 0xa661d08272850f 0x61415dc34f0325 0xd5e089819885a3) (w 0x6141b8c1130015 0xe861a381930332 0x10a203cc0790985 0xe9c09444298226)))))))))) (q (q (q (w 0x10e6432864c8253 0xefe20383bf0c31 0x193a21ec7c30c99 0x111e326843f80e6) (w 0x82443a44498ca2 0x112e23d81928413 0x114604181850329 0x114e08088631151)) (q (w 0x184c31483531299 0x2534310445d8d4a 0xb4604182d088c3 0x884089872910d9) (w 0xfc418d80510e7a 0xd74499832e87e3 0x8fc1bc84070746 0x1964086811501fa))) (q (q (w 0x1cf405783f10836 0x95211fc5550c9e 0x34412181e30956 0x2fc17380cb11d6) (w 0x29c16b806f01fa 0x122411f803f0016 0x2bc1f884ef01f2 0x11c39e40d18c9e)) (q (w 0x19f2068c0d10226 0xf3c22e41e388c2 0x1bfc07c81e30c9a 0x454203848f0b9e) (w 0x193c05783f10e7a 0xf1c55501a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(3,8412688192242478899252),(6,57180443811892),(8,10537082933),(9,2040039),(11,118760477474949),(12,8449626715836416032917),(15,4686035998006323879967),(16,136903760986196),(17,14295408774),(18,9113723013288842002484),(19,124832438029156795909070921),(23,1531277205459083284),(26,16980418612),(28,139102516093015),(30,972888033719361671),(32,15369674953),(33,127007083331719),(39,1040449725382860945),(41,47189460025189667374672626098035130385),(42,12101960436988187844616),(44,11812503697),(45,113260906135695),(46,109955995140124),(49,77380587570814082820317360),(50,139103590424753),(51,117111478468741),(52,1135037413527748797),(53,5755947168027521040449),(54,9445872500154771898583),(55,118207835955252),(57,123703179010133),(58,8486529200182671515712),(59,4686035998007800537141),(60,7221164292125854213384987365376036),(63,631415919036265033522105000068),(64,13135149190774271000612),(65,10000425012),(66,123709488275657),(67,65289927318511755197464628),(68,959364588171845684),(69,10537312308),(70,972894631259349149),(71,10000310324),(72,972894631594893445),(73,14295408692),(74,8117540287063193264261),(75,117108525670452),(76,117107988668468),(78,136354542321694),(79,1108012517094187174),(80,9408623198495705374772),(81,139101174226996),(82,10671546500),(84,8412580055267511181376),(87,14295769140),(90,1153061708313092311),(94,139103053717710),(97,116556689244244),(99,9445795929614452129967),(100,140751448563901),(101,1148538315999994006),(102,9224362949183750496415),(103,1148544913740849359),(104,1148524015972433972),(106,8412616123098266935360),(107,8486529181490973843486),(108,544992185599828041),(109,8523364151436378710183),(110,9408879935014238273736),(113,136352394838046),(115,127007486189734),(116,139099228053556),(117,1148557009710751933),(118,15053106167432971141196),(129,125907840344228),(134,11611185204),(137,11074052148),(138,15369281588),(139,126457259958377),(140,125909249400884),(141,1026915284114505781),(142,8486403099393105141824),(143,136346421878869),(148,140203236532439),(155,954868682239672373),(157,67103352950434544265363508),(159,16711123028),(160,127008962617545),(161,1022576860456655824562393112658),(162,126035202730826948493983789),(165,9076816019291618295955),(167,76169411045731338307141684),(169,972895730905194655),(170,139102986444974),(171,986407079945412756),(172,7261414630130764430353781572075593),(174,140203236532443),(175,16980295892),(176,9445872497404247441460),(177,77380661420849018577494191),(179,1148538315932745878),(180,7896071221203576725568),(181,1148557009710989532),(182,139103322087600),(183,85767611654165),(184,126459139006569),(187,1148544913673625793),(188,12885893173),(190,1153034218039156909),(193,12550823988),(194,12013690932),(195,9076816011044274528403),(196,139100905775156),(198,49872802159499779833765908),(199,869264553514098775),(200,103366039732276),(201,103366039601204),(202,97867541938228),(203,842263300809064500),(204,103365100077108),(209,4686036011203080994878),(211,1013427027905683508),(212,1032479775533247790653549084724),(213,633901470742785173434417152207),(214,139103590490164),(215,16710697024),(217,981903479513055367),(219,106115557187636),(220,118211795378312),(221,1148536666665304223),(222,139100906020916),(223,120960574890117),(224,106115557072948),(225,106115556941876),(226,58337644237676205054525471),(227,9334921762552549138505),(228,1148557007630098484),(229,103915527053364),(230,140204712960188),(231,990910679573217332),(232,5192774760215999133142353760206940),(234,2039910),(236,12544348973408069525572),(237,4686022487209253806111),(240,117112150016204),(241,477892008289199161178728349748),(242,119305065365576),(243,140200686117036),(244,139103322218702),(245,37783396443444093468778516),(246,633902378470275642222282490014),(249,1148557008569901247),(250,1022438075987951764),(252,31133566520768538924982345),(255,109961833676864),(256,107599010100150317097787465),(257,126034354072506568654004260),(258,1196169),(259,1531271707766267924),(260,38387453493361539474432020),(263,1720444883153936415),(266,231455318646857),(267,1031449124137525461),(268,1139536613296578748),(269,4686036011203483730014),(270,564564738657337360201624387716),(272,125907034505268),(274,95668518756404),(275,140204712976577),(276,255041944849063847350633644036),(277,37783396443444093938540564),(279,69288544814247616271266619933816356890),(284,117110606282804),(285,139102583201879),(286,1040450275608510599),(288,1040457421494190213),(290,37783396429933295929032733),(292,1139534415682797773),(295,1040457422434017446),(296,9408852906269715611783),(297,15100485685),(298,1153061709118496958),(299,126454844162182),(300,66498779337646440899985460),(301,77380661420849021664755887),(302,9076784491345179041942),(303,1585320400987480137),(305,12618523262569866256457),(306,4685864854623413854237),(309,16711852225),(311,77078097834465200302645448),(312,563003286044237884),(314,114861087508177387602452557),(315,1581084),(316,114860939934234693262360653),(317,5152088604143839154729669653725192),(318,96768768639111),(319,121510330744989),(320,38388006895683749955411997),(321,972890232944377992),(323,1153060607928934588),(325,274853519318478454370626551814),(327,9445881522749269713084),(329,4021840609816753848364),(330,8043753311868068372616),(332,1013432526134952140),(334,1153061706366836926),(335,9445881502405955821775),(336,1585320400316342301),(339,1585320401457242185),(341,990910679572701236),(344,9150598488138068492316),(348,1148544912532709552),(349,1139516820543406132),(355,123709756710964),(357,118211795779636),(360,139101174128692),(364,139100905914420),(366,17181909064),(367,124807187562548),(369,2039904),(372,8322490455),(373,4686035998008136097852),(376,65289853517990023437983796),(377,74357424381469331744473255),(379,140202833797267),(380,118207634522244),(381,14093884498192760496175),(382,9335160511064878801074),(385,999917878962077846),(386,15101280465),(387,4990042280206309504228332823298182),(388,8322211925),(394,124805576818740),(396,1032498816114906718314271637556),(398,125904014696500),(400,959364588843016244),(402,125906699059252),(405,16711950537),(406,887312490618208308),(407,1035953272043544681),(409,8227810873904600940604),(410,9445872513898734166068),(411,126035128804232467466305562),(412,37783396443450692820262941),(413,4612122919274128515092),(414,5152341173534668555026307715653782),(415,1139532216055480524),(417,13490462886),(419,10000318516),(420,972890232944361608),(421,1286174),(423,139101174472756),(427,103364026212404),(429,1148555359436914881),(432,1581072),(433,13490077833),(434,119308958335028),(435,140204712845519),(438,68916741670850387210559620),(440,90719508283444),(441,12987079838376689000521),(443,4464580493531580801041),(444,1148539965200146604),(445,77380550641284494938177735),(446,1135030266232471708),(448,959351393092788276),(449,207264452165724),(452,1824027674583752780),(453,1585320401323122719),(457,140204712829133),(458,1585320400450560031),(461,115465033918169381509677135),(463,1139547059529613432),(464,12617564212),(465,106115557081140),(468,900810643304423476),(469,127008962355252),(471,968391031362986036),(473,120960709206068),(474,1148536116775346377),(475,15369134132),(476,5152341173534742346508954449985686),(477,972894631259349128),(479,1135023664799686749),(481,4612122919273859915805),(483,4612122914325856165917),(484,9335092958719869878472),(486,135802303709236),(488,1720444885033271343),(492,139100167577652),(494,1523889),(496,140202699579596),(497,9408969986661927780404),(498,16711688264),(499,12544348973407935283220),(500,118760746303684),(503,4686035998007800537108),(504,968390481607663668),(507,314474553005990655443782287404),(508,125907571843124),(509,14093884498192760291359),(510,9445872513896452309044),(511,12987079838376689066064),(512,1148548762367180998),(514,130857387475110),(515,954848891298914397),(516,138548934582325),(521,37783396429939893804277812),(522,117107988676660),(524,633902378470167539337678536756),(526,117110606028852),(527,4575283472122610548773),(529,116009483796532),(532,12617556020),(533,12617670708),(534,116556286443604),(535,77078097834468499038855368),(537,9408947487359112798260),(538,8523409190181431484552),(539,9298167940976811319452),(540,138552692973661),(542,116558702321757),(543,123709420413013),(547,123709421158521),(548,117661972242528),(549,124807187431476),(551,1157551013483544712),(552,11007057972),(553,524944911792378135946354917449),(613,14093884498193632993367),(621,1153061708313116862),(623,9408947493956987871391),(629,17114800321),(642,16712122561),(650,38386973855493776128655380),(652,4685909894469455069254),(654,140203236565190),(659,140203236565158),(662,3547421),(663,12952256540),(668,3350823),(678,1153027620096827559),(680,16711876732),(682,1581152),(692,3514697),(694,222657145061452),(704,9445868003702573760684),(708,125909182521477),(710,314474552673922235021151223861),(712,3514711),(725,126034501659974905484714052),(727,3383655),(734,9371972920119111884869),(735,4095636594410358423596),(736,2040033),(737,139642339319839),(745,9371972920119112179817),(746,8412616104406569263134),(749,125357748330601),(753,4686022494356415168604),(754,9445746397716005191887),(770,81919253839900),(786,1144031963700273247),(839,17249017980),(856,12618036868861838114889),(858,1540282755446382614),(860,3416421),(862,3383639),(863,3416445),(864,3579091739247999860758),(865,4686036004055785652309),(866,4612235513113774637133),(872,1148536666665402527),(874,3383679),(875,14020088505352013185053),(884,4095636601008770613294),(888,29319919527918515213860884),(889,17114800344),(891,3416405),(895,3514721),(896,127008023060627),(898,3449173),(901,1031448024156020871),(902,14563311688),(908,900801844728102964),(909,9999908916),(911,1153060608197492924),(916,968384434159108228),(922,1139529467276443805),(924,7969952819276588228755),(925,3514709),(926,12953354376),(933,1153060608801546416),(934,140204444418241),(935,127005405282439),(939,4686036011203080978492),(940,14020097521897922011165),(944,140753461944496),(953,38388006895683748747452445),(960,3579091739247999860806),(961,4686035998007800537158),(965,1711437685778513980),(966,8412616123095850721344),(973,125357748035653),(974,15385147574503101579341),(980,38388006841633956014825492),(983,1711436584052219964),(990,1585320401457291293),(995,16712122581),(996,2040023),(1000,17181909193),(1002,4686035998008270037021),(1022,140203236270257),(1027,14093884498192089227295),(1028,138548934615101),(1029,1148553159809441964),(1030,1139540462862303411),(1031,4686035998008270356542),(1033,1531277205727518788),(1034,1585336894333083677),(1035,68916741666347340694462600),(1038,1148540514956067020),(1043,1148557009039663292),(1045,1040453574143418569),(1046,9076798001594171465878),(1048,1148557008100319422),(1049,17247993920),(1050,1148544913740849353),(1052,108312969494662),(1053,623989487689483388551901184148),(1056,140751448440941),(1061,14631444681),(1062,68916741670855888258367620),(1067,4686035998008135876639),(1068,8043753310768959438996),(1070,1585335794821480533),(1071,1585335794821480477),(1072,12953534641),(1076,981902929958609095),(1078,68916741666347340694356100),(1087,1148538315999994054),(1089,544992736026804316),(1090,1076486768202145926),(1092,16711876801),(1098,206716307038281),(1101,16711950551),(1103,4612231011163414708253),(1104,4686035998005518393373),(1107,4464580493531580899357),(1108,544992736026787920),(1109,37782510954696409709248534),(1110,1585320401322975249),(1118,9076770979996407218326),(1120,2089209),(1121,4686022487209388245054),(1124,1153051262080065712),(1125,12544240884268099248148),(1126,16711868609),(1133,1148544913740783817),(1136,140202162692255),(1138,118760745910420),(1140,17181909205),(1141,9076770979996205965462),(1142,972894631594926228),(1143,9408879927867479834831),(1144,9076798002144061571207),(1145,139103590695076),(1148,139102651064477),(1150,1130525566757953671),(1153,77380661308244735987212496),(1155,1013428677844263047),(1157,1071983719337238694),(1161,16711753921),(1162,1153061706232570032),(1164,8523368653936427344008),(1166,1585320401323089951),(1167,4990042282019735149658621567631494),(1168,3579082729299630407711),(1172,206716307021897),(1175,1013428676904648840),(1177,15503581320),(1178,125359158239381),(1179,140203236311206),(1182,4686036005155297280085),(1186,14020088513049064284205),(1187,1585320401457192977),(1189,4612235510914549817373),(1195,77078319199902630703136940),(1208,37783396443450691880722449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2717448,get4 s2717448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2717448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5fc0f183a90269 0x3f4057864f07e2 0xabc10185f883c7 0x104449488a90b92) (w 0x229c3a7832e847f 0x2c3148243872e 0xb9e34186130d4a 0x17431082430015)) (q (w 0xb9c11f866f0cfa 0x3f416883f103e2 0x2bc01a80a302fe 0x44c08486590202) (w 0x11d425283b880bb 0xcd405d80b108d6 0x60c1fe416182c2 0x4b40c8816508ee))) (q (q (w 0x7ec0b0834100ba 0x19641a784f90146 0x15541de864f03c6 0x2a02ec17f01a2) (w 0xe5c0e8416585a2 0x25c42f841c5838a 0x7142ea86210c06 0x16f413d41c58936)) (q (w 0x714345867d0ba6 0x74618e800a838b 0x2c16b833d00dd 0x7440e281f7079a) (w 0x2cc05f81650cb2 0x5fc07e80f90172 0xec1de80af07e2 0x193c0268047007e)))) (q (q (q (w 0x17602e80d10aaa 0x1be27c80a302c1 0xd0403780fd077d 0xef4057864f00ba) (w 0x4d202ec0d10aaa 0x1be1db8115040a 0x17432788cd0cad 0x124211830680bb)) (q (w 0x23c00280c1002a 0x1260ec8308802b 0x8ba051c17304f9 0x774072829702b6) (w 0x1b14316859f0292 0x178c360878105d6 0x3e442e86c31186 0xe3c24d82c906a2))) (q (q (w 0x8a42df40b38d5a 0x5240ce829702b6 0x230c2f1878105d6 0x126c16483510d86) (w 0x64a03dc07b071e 0x58c0fd40b988ee 0x13bc08681e7027a 0x60c0cc80b9079a)) (q (w 0x176c00040bf8326 0x2cc35040d18c9a 0x342059c6990d0e 0x195c02e8325015e) (w 0x203a068c3cd0a0a 0x1ec29740e586a2 0x35c021800b00c2 0x1741f7862d023e))))) (q (q (q (q (w 0xa5c1fa85be8087 0x2cc4418149033a 0xbac28c804303be 0xd4407286c3127a) (w 0x5fc057864d0592 0xbd4312832506ae 0x244c07c865100ba 0x2fc32d80bf01a2)) (q (w 0x7bc2a683428087 0x5fc15d81fb0306 0x3e4021865909f2 0x10e08280bf01a2) (w 0x1d8422d829d0589 0xe8c08088610886 0x10c0db81c103ce 0xfe42c04061820a))) (q (q (w 0x7041a783a30886 0x10c0db806110c2 0x1ee057864c80c3 0x69417580af080d) (w 0x1741a786590386 0x41403086510cb6 0x10e02181f70086 0x18612383e50cad)) (q (w 0x1ec03081710019 0x1861fc83f300ba 0x1d32057c35908a5 0x101c28a40b38176) (w 0x63c35840bf8612 0x1844103857d0d7a 0x24c0458071017e 0x41403d82c90086)))) (q (q (q (w 0x2fe02e83e50446 0x41402180b30d39 0x2ec3a686248167 0x10c02e82f501f2) (w 0xbc2be86bd0d62 0x10c03880bf0166 0xf9402e807b0592 0xcbc01f82208167)) (q (w 0x17433c800b0002 0xfcc0218083011e 0x186059807b00c2 0x1034350817f00dd) (w 0x1be03080b3081e 0xe44037800101c5 0xbc2be86bd0d62 0x1ec164804300e2))) (q (q (w 0x1be03080b300ba 0x18403780d90d31 0x174082807b0166 0x454092869e80c3) (w 0x1840bf873d0266 0x23c208800b007e 0x1952037c0430106 0x4941a1407b80c2)) (q (w 0x1bc325807b0167 0x10c041808f0016 0x3602e800d0cae 0x196408280af0d01) (w 0x181438c806f038e 0x24c030805d085a 0x1a14059800d0086 0x10c049800d068e)))))) (q (q (q (q (q (w 0x3603081d500c2 0x12c44a282fb0525 0x1afc3ce85eb041e 0x3d42c585910c3a) (w 0xb2432a81f90d62 0x196c1c7849b06a2 0xb8c2758013001a 0x10e48986070c96)) (q (w 0x1f40da82c90f51 0x13ac32d800d0086 0x176466864e8087 0xc2402e40438086) (w 0x17609f80438086 0x1a04306838f0fa9 0x22242e0802101fa 0x10c02e800d0186))) (q (q (w 0x1043254021891a 0x9ac01040438ca6 0x25c41c986588043 0x194430385f30c96) (w 0x9cc3948657022e 0x122406588bd11d6 0x17600580ad0042 0x18608b83770c95)) (q (w 0x5541b489350365 0xab4296805280df 0xd640ef85e10552 0x10243b987590502) (w 0x14e1cb86070cb2 0x3409c811b0145 0x184020805300de 0x194430e85f3072e)))) (q (q (q (w 0x1c402e865b0cae 0x3f408080c1020a 0x84006800b015a 0x2c11e80f90372) (w 0x17618d80538372 0x116a030c7010015 0x10ec06e87fd0536 0xd6a037c4ef0a3a)) (q (w 0x1ee1d880cf08e6 0xa3a051c4f7050d 0x8ec32740af8946 0x2ee27689028167) (w 0x33205fc31b02a5 0x1e0c18440c3895a 0x33e244826e819b 0xc22048c3270121))) (q (q (w 0x217418440d18b1a 0x36619d830881af 0xc2206ec489085d 0xd141c5407780ee) (w 0x39608a83ec81c7 0xf7a07ac31b07d1 0xb0421a411b88ca 0x1ae408d82e0823f)) (q (w 0x144133411b8dee 0x54e1d282988293 0x2520aac03f00a5 0xdac03f409584fe) (w 0x1fe1da809510fe 0x56e11b81250809 0x9a402d828d00bd 0xaf413681810266))))) (q (q (q (q (w 0x60409a405b820e 0x4ce21b826080bf 0x55600282cf02a9 0x1ca20b0c20d0691) (w 0xc74003416385ae 0x5960bd8134800f 0x17a0b9c18306c9 0x12240754045808a)) (q (w 0xb64142825a81d7 0x128c21380af097a 0x5ee0e683d6815f 0x63e21380eb104d) (w 0x12c1bc810f0259 0xcbc03a804b82fe 0xac212821c821f 0x9cc1d6816706f2))) (q (q (w 0x113400480050e52 0x2621d815a800b 0xb409e810d0269 0xa7c22d402b8242) (w 0x8641e4402d8882 0x19421080630e3e 0x196091809e80c7 0x116204fc3a50bc9)) (q (w 0xad40d5412187ba 0xe9c128891e825b 0x1c2c005415b8912 0x20e412b41678b12) (w 0x5240288235125e 0x64e17b82c10626 0x9ca015c02b025d 0x5fc15c8761056a)))) (q (q (q (w 0x4ba0aec43b02ba 0x5f40a88005024e 0x23240bb83a706f2 0x5fc22d8443122a) (w 0x11c00540058582 0x5340a88134824f 0x5360b4865e825f 0x54632680010c9d)) (q (w 0xc020b4c10d0449 0x136c23a88fd110a 0x5ea0bbc48909b2 0x10640f6847f037a) (w 0x2bc13983ad05aa 0x128c1b384e10392 0x60402c417b8912 0xabc32985f3022a))) (q (q (w 0x19641a884131152 0x66c000864f02f6 0x4d202cc1170c96 0x65c0ba802b024e) (w 0x454228808b044a 0x192402c864c824f 0x5ec32c40598ca2 0x2024115417b8336)) (q (w 0x39419784af0c0e 0x53c05d80710512 0x9cc23e8479057e 0x3fc0bb812d02b6) (w 0x66c276831701ba 0x5ec2578059074e 0x193402c80730c9e 0x2860b480a080b3))))))) (q (q (q (q (q (q (w 0x7aa02cc0590c91 0x232c329407d80fa 0x7ec32c816f03e6 0x2ee27780fd001a) (w 0x10f405d80eb0cb1 0x2ee02c817f01fa 0x1cec2e788950ca9 0x2ee328864b0176)) (q (w 0x34207807d0c0d 0x16432a864b01fa 0x193402c81050176 0x193c08b800080b3) (w 0xba02cc64d00b2 0xdc412b407d8316 0x59205dc0ad014e 0x540b140dd821a))) (q (q (w 0x2fc05581bb0da2 0xa5200ac31b0912 0x304065808b00b6 0x14418d80bb002a) (w 0x193c00ac17900b2 0x1b5c303405b8002 0x64c02c40bb9012 0x4327805b0197)) (q (w 0x1afc3d783e680b7 0x52072c3510dee 0x3bc30e40158196 0x68406c83850722) (w 0x6540c88071033e 0xc41ee80330306 0x193c098813504ae 0x5c408a80510ca2)))) (q (q (q (w 0x5402d817900b2 0x563268015088e 0xc6098803704ad 0x44413983ad1015) (w 0x13bc0bf891502c2 0x210408d40338912 0x123c45485c9054a 0x42401981710ca6)) (q (w 0xc6c09a816f087a 0x164328805101fa 0xce00a84ef02fe 0x4d40b784090319) (w 0x194421c805101fa 0x193c1848003006f 0x540bf80590066 0xcc002843e8067))) (q (q (w 0x193400a84ef00b2 0x182002c015001a 0x49411980f50426 0x21fc4254015849e) (w 0x10ec485831b01b6 0xce41a84790466 0x13bc05a807b04e5 0x1bc2ed40598876)) (q (w 0x19643278001006e 0x13bc113876100b2 0x5e4002817f0876 0xdc278815c806f) (w 0x194a01bc00502f2 0x2d4139405b8826 0x1861b384e1015e 0x6409e81830329))))) (q (q (q (q (w 0xf541d5811500ca 0x1944325805b00f7 0x10ec03086590066 0xce0028037090e) (w 0x100409181cb0895 0x193a02dc43b126e 0x32e01980b58612 0x121c03d85db02a1)) (q (w 0x2a06cc005006e 0x19446d813d030e 0xeac08a81410482 0x196004848707aa) (w 0x28410f89210c39 0xf6c03880bb00b6 0x1bdc35f8049005e 0xbe1648351095e))) (q (q (w 0x2841c2885f0c0d 0xd4448e861d09be 0x16c017859e80b7 0x14406e8933027a) (w 0x194329843b090e 0x1406c81510c9e 0xbe0658033006e 0x16e32e807b0151)) (q (w 0xe141c884df0c3d 0x12dc0d283a08143 0x1bdc35f804907b6 0x126332800906a2) (w 0x284024859f01ad 0x14406e8933027a 0x16c032843b090e 0x32c0178661029a)))) (q (q (q (w 0xcc01b8005090e 0x1d8402c402f8ca2 0xce0bf84ef0876 0xbe01b800d005d) (w 0x1cc00281290c9d 0x4f2017c64d005e 0x3432440378866 0xd9c057881c8093)) (q (w 0x16624484e11062 0x5aa027c2c3009d 0x12241c98367067e 0xdfc070808680b7) (w 0x24c06788f10512 0x122418882cb0766 0x16c0cd8065859e 0x21a2039c649005e))) (q (q (w 0x25403f87290e72 0xd8203fc3b5061e 0x1964325860712e2 0x21e017805b01fa) (w 0xbcc02580a70e51 0x21c187882d0602 0x5e440586510272 0x12e01782cf0912)) (q (w 0x12c043c03302f1 0x6140a5883a8097 0x1ca420a807f04b2 0xebc478830107ae) (w 0xb3c244830f0082 0x12c02d806500b6 0x114083405b805e 0x9cc005883902ae)))))) (q (q (q (q (q (w 0x24c47788ed000e 0xb3c188823d0596 0x16c017882b0066 0x238401740078096) (w 0x1040b84007800e 0x116017800700e6 0x1094088821707d5 0x1224405802f065e)) (q (w 0xbcc08782f88097 0xc3c020882d11e2 0x7c440581390096 0xbc1678489008a) (w 0x12e0438045800e 0xf541d58123006d 0x20ac02585db0a4e 0xb3c2448007008a))) (q (q (w 0xf740164007805e 0x56c22084d50956 0x12241868085059e 0xbc003812909da) (w 0x19240c78658800f 0xec41d682730336 0xdd41d9402d800e 0x1c1d883ad04e6)) (q (w 0xb60168659005e 0xe1407e889f0c0d 0x45c00383a70ca2 0x5e4019802d048e) (w 0xc4404988ec805b 0x9cc0168033859e 0xbc00383b1075a 0x23e4046867a805b)))) (q (q (q (w 0x11602883ba806f 0x19c0df82ff0265 0x82c028805d0097 0xc4401b83930cf6) (w 0x9cc1d3802f059e 0xb400383b1075a 0xb6016864a806f 0x1440dc804b0015)) (q (w 0x55407e802d0416 0x9cc1d3802f0622 0x12bc00383b1075a 0xbc0198179006e) (w 0x1c1d883ad04e6 0x1872016c65b000f 0xb41cb817901f2 0x17bc0808608806f))) (q (q (w 0xf143de819b055e 0x123c2e786ff006e 0x3e409b40378022 0x1c34583970c46) (w 0x66c080865e8097 0x12c1e282af0bf2 0xdc24785cf0dfe 0x18840cd81fe806f)) (q (w 0x19f430588a7072e 0x1c00880370cde 0x19644198062806f 0x9341e3404b8c92) (w 0x1d642ee870505ca 0x181c0b7843d0096 0xb432585db022e 0x193401b80110336))))) (q (q (q (q (w 0x5ac1c983e08023 0x27c13940378912 0x12e27b824900da 0x197c33183510cd5) (w 0xd9c05e803680b7 0x17612e8272806f 0xc6c159822d0291 0x19618b890680c7)) (q (w 0x19e30e801f0cb1 0x1152039c7c90cad 0x5fc21d8957025e 0xf0c3c0407f89de) (w 0x31419b408786b2 0xdbc1cf40958732 0x2861c38270813f 0x195a054c1d50cad))) (q (q (w 0x8432440bb8d1e 0x3c430340218cae 0x88c1c78087018b 0x195c474864f0176) (w 0x193432d80a900e6 0x13cc32d80670042 0x195c010864d11d2 0x2a010c6571182)) (q (w 0xe340ac406786da 0x6bc32b4087870e 0x193c1c7865a8177 0x154432b40cb80e6) (w 0x18744a580c4819f 0x33c32d801f0936 0x840f280bb0196 0x840f286570de6)))) (q (q (q (w 0x196a00fc65705c6 0x193c0548223019a 0x195c4608073003e 0x7a010c65705c6) (w 0x1944039864f00ee 0x8416e401f8cb6 0x170432b801f09ce 0x860cd801f8cae)) (q (w 0x193a039c48b0ca9 0x1540fa402d805a 0x196202ac403080a 0xa9c2b640778166) (w 0x2a615088150712 0x3b2059c02f0d15 0x94c00f40bb86aa 0x14408f40c58ca2))) (q (q (w 0x1fe03f865a8197 0x3f4066c0210c91 0xa942ed88a8819f 0x5fc32d82b900de) (w 0xd6400f80c505ea 0x31406680cf0c0e 0x14403f864880df 0xe4010806f0082)) (q (w 0x7c01c8659003e 0x181a037c01f005a 0x1bc1c787d5019e 0x7c01c8659018a) (w 0x228413b407f8c9e 0x1bc06280f90c3a 0x4d2037c0210c92 0x29c0bf82051072)))))))) (q (q (q (q (q (q (q (w 0xbbc17680bd11d6 0x55403980230cb2 0x1bc03f8311059e 0x86010864907e6) (w 0x15f4037c07d0969 0xbc32d407d8bae 0x193203fc01f0042 0x1afc03740cf8042)) (q (w 0x192a037c3510dee 0x1bc2cf83ff0496 0x34432c849b06a2 0x41f980c500fe) (w 0x33c001801f019e 0xe6c014828a8007 0x1ad41ff84cb07a2 0x1bc2c5859f0bce))) (q (q (w 0xe3c32c849b0872 0x57c32680d10592 0xfcc0628003048e 0xe327807f0042) (w 0xc6c05580bf00b9 0x10f40b786f08053 0x18741cb80cd01fa 0x99c0fe82a50052)) (q (w 0x193401680f50506 0x4418d80510466 0x8400182f500e6 0xe00f83f3018a) (w 0x181c30e83591239 0x173c37f80fd01f2 0x45c2aa801f091e 0x1dc066801f0006)))) (q (q (q (w 0xce43284021803e 0x18743038105003e 0xc020801f02e2 0x33401080fd01f2) (w 0x86327801f00ee 0xc01080050cb5 0xc32a4005803e 0xb240a1807c8053)) (q (w 0xa432681510872 0x12bc010801f071e 0x7c22480050936 0x193c00f80770042) (w 0xb3c0488052800b 0x18741cb88a70c9a 0x14407e80f90c0e 0x1c32d80cd0636))) (q (q (w 0xe0a010c01f000a 0xbb424783970682 0x55407c80230c3a 0x840088311059e) (w 0x14003865b019a 0x10c43a54011803e 0x228410486591066 0x181c21e861d072e)) (q (w 0x193407e80f902de 0x103c0b8804302fe 0x3340f880110816 0x7c00280070cb6) (w 0xe06280030caa 0xc08a831511e5 0x1632c80030126 0xc093811903a5))))) (q (q (q (q (w 0xc540cc81950306 0x12bc049800d022a 0x252002c003000a 0x222003c2cd069a) (w 0x9a008c003030a 0xd1429c86e9081e 0xf0412f82fb0176 0x1afc1c784cb04f2)) (q (w 0x1bfc2e386d50b92 0xaa00fc49b0b9e 0xc01a402182ea 0xf7406181068047) (w 0x4d412b8273007a 0x5402881030062 0xc093811500c6 0xccc18540158636))) (q (q (w 0x6540d2801908f2 0xc41ee81830322 0x101c01f80ad026a 0x5408a802500f6) (w 0xef40f8812706fa 0x66001849b000a 0x9e005804704ad 0x9c00c802d0d59)) (q (w 0xdf400a802500f6 0x454002812708a2 0x196400183bd03e2 0x39200cc64f0046) (w 0x22b40ca859f00e2 0x6041ee85ff0306 0x1ec013803f026a 0x185c00a81b10cf2)))) (q (q (q (w 0xd44093845106fa 0x6401784890d0e 0xef400280230cb2 0xc327811503e2) (w 0x49c1be80148033 0x560018005001a 0xef400a80030359 0xfc02f85f4802b)) (q (w 0x474304802712e2 0x3409384510cba 0x1408a802500f6 0x9a014c6590006) (w 0x114416c81bd0042 0x1ec01488f305be 0x4540028015004a 0x5600c864f0006))) (q (q (w 0x6400a800d0cd1 0x126c03540158006 0x196432d8019871e 0x1401781270046) (w 0x12432b8003002a 0x14422740158006 0x12542368003022a 0x8600a87d10662)) (q (w 0xfc09a817307b9 0x11440128027092a 0x540098005022a 0x652009c0210006) (w 0xc0cc40158006 0x9e00180968043 0x23a014c0030105 0xc04c402b8006)))))) (q (q (q (q (q (w 0xf6001810a806b 0x6f2020c0030305 0xc0c440438006 0x17600181ce80a7) (w 0x72a02fc0030e35 0xc165406b8006 0x1c600182d880df 0xf8a039c0030631)) (q (w 0xc0e4407d8006 0x20e001832080ff 0xe02044c0030659 0xc1d9408f8006) (w 0x25600183cc8123 0x104a04bc00304b1 0xc20c40998006 0x2fe00182248177))) (q (q (w 0x3a2012c0030049 0xc11c40c38006 0x33600182aa818b 0x1072067c00305e1) (w 0xc04940d18006 0x35e00182448127 0xb1a06cc003034d 0xc0d440db8006)) (q (w 0x22e001808a81cb 0xf62074c0030275 0xc08a40eb8006 0x36001800c81db) (w 0x2e2077c0030855 0xc08940b98006 0x3e6001845081eb 0x2ba07ec003024d)))) (q (q (q (w 0xc21440af8006 0x37600180dc8203 0x18202cc00300b1 0xc02440618006) (w 0x1ee001807a8093 0x1ea001c0030065 0x942484033800a 0xcac076800509f6)) (q (w 0xcc08b875680f7 0x20240b3835f004a 0x3f432c80f90c0e 0x1432680ed0046) (w 0x4c328889b0cae 0x1ec32b40238092 0x140118449004b 0x92011c0130ca2))) (q (q (w 0x1944011865b005e 0x4f2002c013000a 0x2cc34340138082 0x111415b81208047) (w 0x10c25c84bb020e 0x18c426810100e2 0x24405e8093059e 0x3840804025800a)) (q (w 0x24c1678063109a 0x14048827f0622 0x10e404878a8067 0x18e26385c307f5) (w 0x10c2eb86d50c3a 0xcc02480910682 0x1cd401240338cb2 0x193c16783110066))))) (q (q (q (q (w 0x2132012c64d0ca2 0xc44055801711ca 0x14167809300de 0x84400e40178c9a) (w 0x3dc052805701ea 0x11406080dd01e2 0x76049832700a2 0x5e01280170c9d)) (q (w 0x5601a80f50029 0x14c08480811019 0xd0421e80c301d6 0x13341e0865908be) (w 0x131c2e1839700c6 0x1b542e486b90ca6 0x123c2e786ff0b8e 0x1ca440b4025800a))) (q (q (w 0x14406080290056 0x107a019c0050636 0x16ac10183730542 0x394078843d0c0e) (w 0xcc3cd864b1026 0x1bfc012861d0156 0x123c2e485cf0dee 0x96002865305b6)) (q (w 0x2ac07a80bf020d 0x144019886d1266 0x176c02782330636 0x5c16d802502e2) (w 0xd0403c4025800a 0x30c03980b90212 0xd635c808b00a6 0x9632b80250ca1)))) (q (q (q (w 0x69432c805b10ad 0x2c07a81010186 0x30430f80ad014e 0x198c18d805101e2) (w 0xd432c40438116 0x1e3424780990b92 0xb6c02180d50cba 0x19a400286650cc6)) (q (w 0x41a01ac025002e 0x1d4019804f0156 0xac3944043800a 0x2ac06083030052) (w 0x229c1c283970c3e 0xb6c18d80510086 0x14ca014c6090cc6 0x3c0a3803d0152))) (q (q (w 0x80c2d586ff1196 0x123c2e485cf0dee 0xa406a865d0f1a 0x198c30483530cca) (w 0x943348035000a 0x82007c64f002e 0x344049800b01ea 0x8607a800a802f)) (q (w 0x193c3e4800d001d 0x784118800a801f 0x6fc0a4805d019a 0x9ca012c327008a) (w 0x4c041402986f6 0x195a009c93301ba 0xd6007802b85d2 0x51437f83f70781))))))) (q (q (q (q (q (q (w 0x86c2e485cf03ae 0x102c1e9848f0346 0xf60028653071e 0x176c325801f091d) (w 0x1432a801300a2 0x126c1c7894b0c0e 0x10e40ed834a803f 0x6600c849b095e)) (q (w 0x195c324803d003e 0x4fa00fc00f006a 0x3c00f82f5016a 0x69406782ea806b) (w 0x24c3e3809508de 0xd400f800f0652 0x3c00c8648803f 0x2132007c035003e))) (q (q (w 0x34007401988fa 0x29c010400f8ca2 0x14401982350062 0xc5c04282c10292) (w 0x860028652803f 0x3bc13980650015 0x13dc03680a30202 0x32c00f4031862e)) (q (w 0x12ec15a80c6803f 0xce03884f703d2 0xcc025816d02a5 0xc5c018807102ea) (w 0x3a405883028063 0xd607f800e8067 0x482018c031001d 0x1a402083cb0546)))) (q (q (q (w 0xe9408080150066 0x2164426801b056a 0x36c048806f0006 0x35c02f864d059e) (w 0xc5c00f86070c96 0x3c32b80050cb2 0xe0188021006a 0x193a00ac2150bd1)) (q (w 0x226c32740038006 0x1da001c00f0006 0x6e17a861d100e 0x19640128039013d) (w 0x52200fc2c105ea 0xb0406d80d90052 0x92014c005063e 0x12bc01482c10796))) (q (q (w 0x99404e401f803e 0x3fc15884490d0e 0x3c17a83bd003e 0x6c00a864a8053) (w 0x3ec32b80030042 0x17040018029001e 0xb4001c049001e 0x193c01b86ac801f)) (q (w 0xac001802d0006 0x40400c40158cb2 0xb200cc005018a 0xc00a80230612) (w 0x9cc05d82fc8037 0x13841b380af09a6 0x7c4244806100b2 0x1435683f307ae))))) (q (q (q (q (w 0x6c356807f0006 0x196400a8023016a 0x3c32b40158006 0x38411880888037) (w 0xacc012814904d2 0x234028815704e6 0x17ca012c027064e 0x187404380f3128e)) (q (w 0xe540ac40278006 0x804013800301c6 0x16bc37f80250c96 0x17242e385cf0d72) (w 0xf4c07f8651091e 0x102c0008023002a 0x96001801b0042 0x9d400e81590c95))) (q (q (w 0x1ae435f85af0c3a 0x17242e38391071a 0x123c05088a91106 0x9e001840b06b2) (w 0xa441ce826310b1 0x1af42d7820102b2 0x17242e386b9000e 0x187400f864b1252)) (q (w 0x194419180db01f6 0x943038809004e 0x5425783d300be 0x8420580010046) (w 0x632b80030036 0x25a001c0030cb5 0x4ac49b80e704fe 0x241b182d30022)))) (q (q (q (w 0x1872003c02f0026 0xd644558391003a 0x1c3402880c10136 0x2616d805f048e) (w 0x36c13982c11231 0x2024004865101b2 0x1c3402880070c0e 0xb6c00082470caa)) (q (w 0xbc00780390cb2 0x175402a40078006 0x48c07880df0c42 0x2c03580b7011e) (w 0x11c01f801700ce 0x24c21d80130076 0x260028487005e 0x251c2f9804d0025))) (q (q (w 0x24a42e786ff0722 0x15a400480050ca6 0x24a407f85cf0ca2 0x194c32a864b0c0e) (w 0xc017800f0002 0x115a004c005000e 0xa9420b843b0302 0x25c445484b70be6)) (q (w 0x952005c1b106b2 0x6427683050192 0x2c328832301b6 0x17c2e4807d0d7e) (w 0x19542ed864b1252 0x1c00480d30ca6 0x7c400780390cb2 0xc01782db0002)))))) (w 0xa000c657000a 0x3432480011182 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h44 h58 h59 h64 h76 h80 h91 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u84 := (R (R (R Z4018 u20 20) u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2717448 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1724,(R Z2641 u116 116),Z3917⟩,⟨(R Z480 u12 12),Z1931,(R u121 Z3026 121),Z4115⟩,⟨(R u80 (R u76 Z820 76) 80),Z2217,(R u120 Z3310 120),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2380,Z3710,(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u1 Z99 1),Z1770,(R u120 Z2790 120),Z3969⟩,⟨(R (R Z533 u12 12) u27 27),(R u101 Z1995 101),(R u57 Z3118 57),Z4145⟩,⟨(R u84 Z968 84),Z2261,Z3424,(R u84 Z968 84)⟩,⟨(R u85 Z1481 85),Z2409,Z3760,(R u85 Z1481 85)⟩⟩,⟨⟨(R u76 Z176 76),(R Z1813 u97 97),(R u120 Z2840 120),Z4043⟩,⟨(R (R u76 Z615 76) u92 92),(R u120 Z2054 120),(R Z3207 u122 122),(R (R u76 Z615 76) u92 92)⟩,⟨(R u21 Z1079 21),Z2329,Z3522,(R u21 Z1079 21)⟩,⟨Z1537,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3830,Z1537⟩⟩,⟨⟨Z406,Z1866,(R u57 Z2924 57),Z4069⟩,⟨(R u80 Z713 80),(R (R Z2140 u44 44) u58 58),(R u120 Z3292 120),(R u80 Z713 80)⟩,⟨(R u85 Z1158 85),Z2353,Z3635,(R u85 Z1158 85)⟩,⟨Z1582,(R Z2565 u58 58),Z3879,Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1735 u33 33),(R Z2645 u116 116),Z3946⟩,⟨Z495,(R u101 Z1936 101),(R u121 Z3037 121),Z4122⟩,⟨Z883,Z2221,Z3321,Z883⟩,⟨Z1288,Z2385,Z3716,Z1288⟩⟩,⟨⟨(R u1 Z103 1),Z1785,(R u120 Z2794 120),Z3973⟩,⟨(R u76 Z543 76),Z2020,(R u121 Z3143 121),Z4153⟩,⟨(R u84 Z1016 84),(R u76 Z2265 76),Z3446,(R u84 Z1016 84)⟩,⟨Z1511,Z2416,Z3775,Z1511⟩⟩,⟨⟨(R u76 Z182 76),Z1819,Z2850,(R (R Z4050 u27 27) u91 91)⟩,⟨Z647,(R u57 Z2067 57),Z3226,Z647⟩,⟨(R u21 Z1085 21),Z2335,Z3563,(R u21 Z1085 21)⟩,⟨Z1542,(R u80 Z2476 80),Z3859,Z1542⟩⟩,⟨⟨(R u1 Z420 1),(R Z1870 u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4076⟩,⟨(R Z748 u16 16),Z2161,Z3296,(R Z748 u16 16)⟩,⟨(R u85 Z1168 85),Z2361,Z3658,(R u85 Z1168 85)⟩,⟨Z1595,(R (R Z2588 u116 116) u122 122),Z3883,Z1595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1753,Z2661,Z3952⟩,⟨(R u76 Z500 76),Z1958,(R (R (R Z3100 u92 92) u116 116) u122 122),Z4130⟩,⟨(R u84 Z922 84),(R u76 Z2253 76),Z3328,(R u84 Z922 84)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2389,Z3722,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z126 65),Z1798,Z2806,Z3980⟩,⟨(R u80 (R u76 Z592 76) 80),(R Z2034 u56 56),(R (R Z3179 u58 58) u64 64),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u76 Z2269 76),Z3467,(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨Z1516,Z2425,Z3789,Z1516⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z1840 u44 44),(R u120 Z2905 120),(R (R Z4056 u27 27) u91 91)⟩,⟨(R Z668 u69 69),(R u121 Z2096 121),(R Z3237 u59 59),(R Z668 u69 69)⟩,⟨(R u85 Z1109 85),Z2341,Z3569,(R u85 Z1109 85)⟩,⟨Z1546,Z2488,Z3864,Z1546⟩⟩,⟨⟨Z459,(R u101 Z1895 101),(R u121 Z2938 121),Z4104⟩,⟨(R u80 (R u76 Z804 76) 80),(R Z2168 u122 122),Z3300,(R u80 (R u76 Z804 76) 80)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2369,Z3666,(R (R Z1205 u20 20) u56 56)⟩,⟨Z1606,(R (R Z2593 u116 116) u122 122),Z3897,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1760 u97 97),Z2770,Z3959⟩,⟨Z505,(R u37 Z1974 37),Z3105,Z4138⟩,⟨Z927,Z2257,Z3341,Z927⟩,⟨(R (R Z1340 u92 92) u122 122),Z2395,Z3746,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z139,Z1808,(R (R Z2830 u53 53) u56 56),Z4039⟩,⟨(R u80 (R u76 Z602 76) 80),Z2048,Z3200,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u85 Z1060 85),(R u101 Z2310 101),Z3506,(R u85 Z1060 85)⟩,⟨Z1530,Z2432,Z3821,Z1530⟩⟩,⟨⟨(R Z323 u5 5),Z1846,(R u120 Z2909 120),(R (R Z4063 u27 27) u91 91)⟩,⟨(R Z697 u16 16),(R u121 Z2109 121),Z3260,(R Z697 u16 16)⟩,⟨(R u21 Z1142 21),Z2345,Z3618,(R u21 Z1142 21)⟩,⟨Z1562,Z2541,Z3874,Z1562⟩⟩,⟨⟨Z476,(R u37 Z1908 37),(R u121 Z2942 121),Z4111⟩,⟨(R u80 (R u76 Z809 76) 80),(R (R Z2193 u44 44) u59 59),(R u120 Z3305 120),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u84 Z1219 84),Z2374,Z3689,(R u84 Z1219 84)⟩,⟨(R u80 Z1652 80),(R Z2615 u59 59),Z3907,(R u80 Z1652 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1726,(R Z2642 u116 116),Z3940⟩,⟨(R u76 Z488 76),(R u101 Z1932 101),(R u121 Z3027 121),Z4116⟩,⟨(R u80 (R u76 Z821 76) 80),Z2218,Z3317,(R u80 (R u76 Z821 76) 80)⟩,⟨(R u121 Z1268 121),Z2381,Z3712,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z100 1),Z1773,(R u120 Z2791 120),Z3970⟩,⟨(R (R Z536 u12 12) u27 27),(R u101 Z1996 101),(R u121 Z3132 121),Z4146⟩,⟨(R u84 Z969 84),(R u76 Z2262 76),Z3425,(R u84 Z969 84)⟩,⟨Z1496,Z2411,Z3762,Z1496⟩⟩,⟨⟨(R u84 Z177 84),(R Z1814 u97 97),(R u120 Z2841 120),Z4047⟩,⟨Z621,(R u120 Z2056 120),(R Z3209 u122 122),Z621⟩,⟨(R u21 Z1080 21),Z2330,Z3524,(R u21 Z1080 21)⟩,⟨Z1538,(R (R Z2459 u16 16) u64 64),Z3835,Z1538⟩⟩,⟨⟨(R u1 Z408 1),(R Z1867 u116 116),(R u57 Z2925 57),Z4070⟩,⟨Z724,(R (R Z2141 u44 44) u58 58),Z3293,Z724⟩,⟨(R u85 Z1159 85),Z2354,Z3645,(R u85 Z1159 85)⟩,⟨Z1583,(R Z2566 u58 58),Z3880,Z1583⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1749,Z2649,Z3949⟩,⟨(R u76 Z497 76),(R u101 Z1937 101),(R u121 Z3039 121),Z4123⟩,⟨(R (R Z904 u17 17) u20 20),Z2222,Z3322,(R (R Z904 u17 17) u20 20)⟩,⟨(R u28 Z1300 28),Z2386,Z3718,(R u28 Z1300 28)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1788 u33 33),(R u120 Z2795 120),Z3974⟩,⟨(R u76 Z545 76),Z2022,(R u121 Z3144 121),Z4165⟩,⟨(R u84 Z1018 84),Z2266,Z3449,(R u84 Z1018 84)⟩,⟨Z1513,Z2417,Z3776,Z1513⟩⟩,⟨⟨(R u84 Z183 84),Z1824,(R u120 Z2887 120),(R (R Z4053 u27 27) u91 91)⟩,⟨Z651,(R u57 Z2070 57),(R (R Z3232 u59 59) u64 64),Z651⟩,⟨(R u85 Z1104 85),Z2336,Z3564,(R u85 Z1104 85)⟩,⟨Z1543,(R u80 Z2477 80),Z3860,Z1543⟩⟩,⟨⟨(R u65 Z437 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2935 121),Z4077⟩,⟨(R Z749 u16 16),(R Z2164 u122 122),Z3297,(R Z749 u16 16)⟩,⟨(R u85 Z1170 85),Z2362,Z3661,(R u85 Z1170 85)⟩,⟨Z1599,(R (R Z2589 u116 116) u122 122),Z3885,Z1599⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1754,(R (R Z2669 u20 20) u56 56),Z3953⟩,⟨(R u76 Z501 76),(R u37 Z1959 37),(R (R Z3101 u92 92) u122 122),Z4132⟩,⟨(R u84 Z923 84),Z2254,Z3331,(R u84 Z923 84)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2390,Z3724,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z128 65),Z1799,Z2823,(R (R Z4034 u27 27) u91 91)⟩,⟨(R u80 (R u76 Z596 76) 80),(R u120 Z2043 120),(R (R Z3180 u58 58) u64 64),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z2270,Z3495,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨Z1518,Z2426,Z3797,Z1518⟩⟩,⟨⟨Z261,(R Z1842 u44 44),(R u120 (R Z2906 u116 116) 120),(R (R Z4057 u27 27) u91 91)⟩,⟨Z671,(R u121 Z2100 121),Z3257,Z671⟩,⟨(R u85 Z1111 85),Z2342,Z3613,(R u85 Z1111 85)⟩,⟨Z1550,(R u57 Z2490 57),Z3866,Z1550⟩⟩,⟨⟨Z465,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2939 121),Z4105⟩,⟨(R u80 Z805 80),(R Z2169 u122 122),(R u120 Z3301 120),(R u80 Z805 80)⟩,⟨(R u84 Z1213 84),Z2371,Z3668,(R u84 Z1213 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z2594,(R (R Z3902 u27 27) u91 91),(R (R Z1630 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1761 u97 97),Z2771,Z3964⟩,⟨Z512,(R u101 Z1985 101),(R u57 Z3106 57),Z4139⟩,⟨(R Z934 u81 81),(R u76 Z2258 76),Z3385,(R Z934 u81 81)⟩,⟨(R u28 Z1407 28),Z2399,Z3756,(R u28 Z1407 28)⟩⟩,⟨⟨Z141,Z1809,(R u120 Z2837 120),Z4040⟩,⟨(R u80 (R u76 Z604 76) 80),(R u120 Z2049 120),Z3204,(R u80 (R u76 Z604 76) 80)⟩,⟨(R u85 Z1066 85),(R u101 Z2311 101),Z3517,(R u85 Z1066 85)⟩,⟨Z1532,Z2434,Z3822,Z1532⟩⟩,⟨⟨(R Z352 u69 69),Z1848,(R u120 (R Z2910 u116 116) 120),(R (R Z4064 u27 27) u91 91)⟩,⟨(R u80 Z698 80),Z2117,Z3261,(R u80 Z698 80)⟩,⟨(R u21 Z1144 21),Z2346,Z3619,(R u21 Z1144 21)⟩,⟨Z1563,Z2553,Z3875,Z1563⟩⟩,⟨⟨Z477,(R u37 Z1910 37),(R u121 Z2943 121),Z4112⟩,⟨(R u80 (R u76 Z810 76) 80),(R (R Z2194 u44 44) u59 59),(R u120 Z3307 120),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2377,Z3690,(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z1654 u92 92),(R Z2616 u59 59),Z3908,(R Z1654 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1727,(R Z2643 u116 116),Z3944⟩,⟨(R u76 Z489 76),(R u101 Z1933 101),(R u121 Z3028 121),Z4117⟩,⟨(R u80 (R u76 Z822 76) 80),Z2219,Z3318,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u121 Z1271 121),Z2382,Z3713,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z101 1),Z1774,(R u120 Z2792 120),Z3971⟩,⟨(R u76 Z539 76),Z2011,(R u121 Z3137 121),Z4147⟩,⟨(R u84 Z972 84),Z2263,Z3430,(R u84 Z972 84)⟩,⟨Z1500,Z2413,Z3763,Z1500⟩⟩,⟨⟨(R u84 Z179 84),(R Z1817 u97 97),(R u120 Z2842 120),Z4048⟩,⟨Z622,Z2059,(R Z3210 u122 122),Z622⟩,⟨(R u21 Z1081 21),Z2332,Z3525,(R u21 Z1081 21)⟩,⟨Z1539,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3854,Z1539⟩⟩,⟨⟨(R u1 Z411 1),(R Z1868 u116 116),(R u57 Z2926 57),Z4071⟩,⟨Z736,(R (R Z2143 u44 44) u58 58),Z3294,Z736⟩,⟨(R u85 Z1166 85),Z2356,Z3651,(R u85 Z1166 85)⟩,⟨Z1587,(R Z2567 u58 58),Z3881,Z1587⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1750,Z2650,Z3950⟩,⟨(R u76 Z498 76),(R u101 Z1938 101),Z3052,Z4124⟩,⟨(R u84 Z920 84),Z2250,Z3325,(R u84 Z920 84)⟩,⟨(R Z1313 u58 58),Z2387,Z3719,(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z117 65),Z1796,Z2797,Z3978⟩,⟨(R u76 Z547 76),Z2026,(R u121 Z3150 121),Z4166⟩,⟨(R (R u84 Z1036 84) u92 92),(R u76 Z2267 76),Z3458,(R (R u84 Z1036 84) u92 92)⟩,⟨Z1514,Z2420,Z3780,Z1514⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z1830,(R u120 Z2888 120),(R (R Z4054 u27 27) u91 91)⟩,⟨Z660,(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64),Z660⟩,⟨(R u85 Z1106 85),Z2339,Z3566,(R u85 Z1106 85)⟩,⟨Z1544,(R u80 Z2481 80),Z3861,Z1544⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1889 101),(R u121 Z2936 121),Z4078⟩,⟨(R u80 Z751 80),(R Z2166 u122 122),(R u120 Z3298 120),(R u80 Z751 80)⟩,⟨Z1182,Z2366,Z3663,Z1182⟩,⟨(R Z1600 u91 91),(R (R Z2591 u116 116) u122 122),Z3886,(R Z1600 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1755,(R (R Z2673 u20 20) u56 56),Z3954⟩,⟨Z503,(R u37 Z1961 37),(R (R (R Z3102 u92 92) u116 116) u122 122),Z4133⟩,⟨(R u84 Z924 84),Z2255,Z3333,(R u84 Z924 84)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2391,Z3735,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z129 65),Z1800,Z2824,Z4035⟩,⟨(R u80 (R u76 Z598 76) 80),(R u120 Z2045 120),(R (R Z3181 u58 58) u64 64),(R u80 (R u76 Z598 76) 80)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z2276,Z3501,(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨Z1519,Z2427,Z3810,Z1519⟩⟩,⟨⟨Z262,(R Z1843 u44 44),(R u120 (R Z2907 u116 116) 120),(R (R Z4058 u27 27) u91 91)⟩,⟨Z678,(R u121 Z2102 121),Z3258,Z678⟩,⟨Z1129,Z2343,Z3614,Z1129⟩,⟨Z1553,(R u121 Z2516 121),Z3868,Z1553⟩⟩,⟨⟨Z466,(R u37 Z1906 37),(R u121 Z2940 121),Z4106⟩,⟨(R u80 Z806 80),Z2170,Z3303,(R u80 Z806 80)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2372,Z3670,(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u80 Z1646 80),Z2600,Z3903,(R u80 Z1646 80)⟩⟩⟩,⟨⟨⟨Z87,(R Z1763 u97 97),(R (R Z2776 u53 53) u56 56),(R (R Z3965 u27 27) u91 91)⟩,⟨Z525,(R u101 Z1986 101),(R u57 Z3111 57),Z4140⟩,⟨Z936,(R u76 Z2259 76),Z3412,Z936⟩,⟨(R u21 Z1449 21),Z2400,Z3758,(R u21 Z1449 21)⟩⟩,⟨⟨Z174,Z1811,(R u120 Z2838 120),Z4041⟩,⟨(R u76 Z606 76),Z2050,(R Z3205 u122 122),(R u76 Z606 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2317 101),Z3519,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1533,Z2435,Z3823,Z1533⟩⟩,⟨⟨Z363,Z1859,(R u120 (R Z2911 u116 116) 120),Z4067⟩,⟨(R u80 Z700 80),Z2135,Z3262,(R u80 Z700 80)⟩,⟨(R u85 Z1156 85),Z2347,Z3620,(R u85 Z1156 85)⟩,⟨Z1569,(R Z2562 u58 58),Z3876,Z1569⟩⟩,⟨⟨Z478,(R u37 Z1911 37),(R u121 Z2944 121),Z4113⟩,⟨(R u80 (R u76 Z815 76) 80),(R (R Z2195 u44 44) u59 59),(R u120 Z3308 120),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u120 Z1223 120),Z2378,Z3707,(R u120 Z1223 120)⟩,⟨Z1712,(R Z2618 u59 59),Z3910,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1729,(R Z2644 u116 116),(R (R Z3945 u27 27) u91 91)⟩,⟨Z492,(R u101 Z1934 101),(R u121 Z3036 121),Z4121⟩,⟨(R u80 Z827 80),Z2220,Z3319,(R u80 Z827 80)⟩,⟨(R u121 Z1280 121),Z2383,Z3715,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z102 1),Z1782,(R u120 Z2793 120),Z3972⟩,⟨(R u76 Z542 76),Z2016,(R u121 Z3138 121),Z4152⟩,⟨(R (R Z988 u81 81) u91 91),(R u76 Z2264 76),Z3445,(R (R Z988 u81 81) u91 91)⟩,⟨Z1507,Z2414,Z3764,Z1507⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z1818,Z2849,Z4049⟩,⟨(R Z643 u5 5),Z2064,Z3211,(R Z643 u5 5)⟩,⟨(R u21 Z1083 21),Z2333,Z3546,(R u21 Z1083 21)⟩,⟨Z1541,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3858,Z1541⟩⟩,⟨⟨(R u1 Z417 1),(R Z1869 u116 116),(R u57 Z2928 57),Z4072⟩,⟨(R Z747 u16 16),Z2154,(R u120 Z3295 120),(R Z747 u16 16)⟩,⟨(R u85 Z1167 85),Z2358,Z3654,(R u85 Z1167 85)⟩,⟨Z1588,Z2586,Z3882,Z1588⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1752,Z2655,Z3951⟩,⟨(R u76 Z499 76),(R u101 Z1939 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4125⟩,⟨(R u84 Z921 84),Z2251,Z3327,(R u84 Z921 84)⟩,⟨Z1331,Z2388,Z3721,Z1331⟩⟩,⟨⟨(R u65 Z118 65),Z1797,(R Z2804 u117 117),Z3979⟩,⟨(R Z564 u91 91),Z2029,Z3158,Z4167⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u76 Z2268 76),Z3460,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1515,Z2421,Z3784,Z1515⟩⟩,⟨⟨(R u76 Z185 76),(R Z1839 u44 44),(R u120 Z2900 120),(R (R Z4055 u27 27) u91 91)⟩,⟨(R Z665 u69 69),(R u121 Z2093 121),(R (R Z3236 u59 59) u64 64),(R Z665 u69 69)⟩,⟨(R u85 Z1107 85),Z2340,Z3568,(R u85 Z1107 85)⟩,⟨Z1545,Z2482,Z3863,Z1545⟩⟩,⟨⟨Z455,(R u101 Z1891 101),(R u121 Z2937 121),Z4103⟩,⟨Z776,(R Z2167 u122 122),(R u120 Z3299 120),Z776⟩,⟨Z1196,Z2367,Z3665,Z1196⟩,⟨(R Z1605 u91 91),(R Z2592 u122 122),Z3896,(R Z1605 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1758,Z2753,Z3958⟩,⟨Z504,(R u37 Z1970 37),(R (R (R Z3104 u92 92) u116 116) u122 122),Z4134⟩,⟨(R u84 Z925 84),(R u76 Z2256 76),Z3337,(R u84 Z925 84)⟩,⟨(R Z1339 u122 122),Z2392,Z3742,(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z130 65),Z1801,(R (R Z2829 u53 53) u56 56),Z4038⟩,⟨(R u76 Z600 76),(R u120 Z2047 120),(R (R Z3184 u58 58) u64 64),(R u76 Z600 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2299,Z3505,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1527,Z2429,Z3820,Z1527⟩⟩,⟨⟨(R Z297 u69 69),(R Z1844 u44 44),(R u120 (R Z2908 u116 116) 120),(R (R Z4062 u27 27) u91 91)⟩,⟨(R Z694 u16 16),(R u121 Z2106 121),Z3259,(R Z694 u16 16)⟩,⟨(R u21 Z1133 21),Z2344,Z3615,(R u21 Z1133 21)⟩,⟨Z1557,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3873,Z1557⟩⟩,⟨⟨Z469,(R u37 Z1907 37),(R u121 Z2941 121),Z4107⟩,⟨(R u80 (R u76 Z808 76) 80),(R (R Z2191 u44 44) u59 59),(R u120 Z3304 120),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u120 Z1217 120),Z2373,Z3672,(R u120 Z1217 120)⟩,⟨(R u80 Z1648 80),Z2601,Z3906,(R u80 Z1648 80)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1765,(R (R Z2777 u53 53) u56 56),Z3966⟩,⟨Z530,(R u101 Z1987 101),(R u57 Z3117 57),Z4141⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),Z2260,Z3415,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u85 Z1475 85),Z2401,Z3759,(R u85 Z1475 85)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R Z1812 u97 97),(R u120 Z2839 120),Z4042⟩,⟨(R u80 (R u76 Z609 76) 80),(R u120 Z2051 120),(R Z3206 u122 122),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u21 Z1077 21),Z2325,Z3521,(R u21 Z1077 21)⟩,⟨Z1536,(R (R Z2456 u44 44) u64 64),Z3825,Z1536⟩⟩,⟨⟨Z402,(R Z1865 u116 116),(R u57 Z2923 57),Z4068⟩,⟨Z707,(R (R Z2138 u44 44) u58 58),Z3263,Z707⟩,⟨(R u85 Z1157 85),Z2348,Z3632,(R u85 Z1157 85)⟩,⟨Z1573,(R Z2563 u58 58),Z3878,Z1573⟩⟩,⟨⟨Z479,(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122),Z4114⟩,⟨(R u80 (R u76 Z816 76) 80),Z2214,Z3309,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2379,Z3708,(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1723,Z2636,Z3915,Z1723⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

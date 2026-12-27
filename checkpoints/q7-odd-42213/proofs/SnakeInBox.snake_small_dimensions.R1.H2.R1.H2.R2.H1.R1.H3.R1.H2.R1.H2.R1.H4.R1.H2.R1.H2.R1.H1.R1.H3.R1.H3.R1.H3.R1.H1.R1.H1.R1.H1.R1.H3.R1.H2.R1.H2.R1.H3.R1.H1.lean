import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2710617 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (lf 8265006124671624773776) (lf 14430052551) (lf 59930430971941)) (node (node (lf 110512261243017) (lf 86871887822876) (lf 110512261243017) (lf 110512261243017)) (lf 15906218125) (lf 6375989263) (lf 139104127590573)) (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (lf 103366241058964) (lf 990910679573217428) (lf 1153060609606779068)) (node (node (lf 6936696433977169445004) (lf 15033262176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953575599) (lf 123709890928797) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 114912455614661) (lf 15637995687)) (node (node (lf 918828892453707908) (lf 138548935098396) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 53331750412305) (lf 1974385)) (node (node (lf 6641530511650192507012) (lf 15772155968) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16845889723) (lf 123709622509769) (lf 17249050817)) (node (node (lf 999887088878043278) (lf 16107110512) (lf 999887088878043278) (lf 999887088878043278)) (lf 11806208974138999439392) (lf 53332690001999) (lf 3211583))) (node (node (node (lf 4764803079) (lf 85771570872336) (lf 4764803079) (lf 4764803079)) (lf 128104984289445) (lf 1679555) (lf 16175145161)) (node (node (lf 82209907429036952849072140) (lf 1376291) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751766697) (lf 123709085556937) (lf 9445818464106941382832)) (node (node (lf 10330428900450345598984) (lf 1925315) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115557187741) (lf 14967087323) (lf 3318163)) (node (lf 35736342732825) (lf 1630403) (lf 14967070935) (lf 3457353))) (node (node (node (lf 9740205138888510980100) (lf 86871619387416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1925307) (lf 14832771277) (lf 68727060930661)) (node (node (lf 12013756563) (lf 1597608) (lf 12013756563) (lf 12013756563)) (lf 1532083) (lf 14698602707) (lf 2056379)) (node (node (lf 120409073885339) (lf 117661971955796) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401697964) (lf 68725987057741) (lf 3277079)) (node (lf 106113677910161) (lf 117111478853765) (lf 123710025212065) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 118211393151111) (lf 1603338648727093284)) (node (node (lf 15944059559941) (lf 105563585773596) (lf 15944059559941) (lf 15944059559941)) (lf 3288719375) (lf 14027448463) (lf 9298240007368015970476)) (node (node (lf 117108525670547) (lf 15772057652) (lf 117108525670547) (lf 117108525670547)) (lf 1556646) (lf 1761367) (lf 17248936127)) (node (node (lf 8117414155484147122316) (lf 138553498501216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12819325087) (lf 139103053717709) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (lf 1026919682631049348) (lf 128107668971721) (lf 130857454813350)) (node (node (lf 96217938927759) (lf 10603749406) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446959) (lf 53331750395921) (lf 13577312605488510992432)) (node (node (lf 17044108140563) (lf 13422362691) (lf 17044108140563) (lf 17044108140563)) (lf 1548349) (lf 123709622493337) (lf 141304224686305)) (node (lf 999903581552459918) (lf 141300197728433) (lf 52232641437727) (lf 3440961))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (lf 8560081976655523119240) (lf 1794255) (lf 132506789388457)) (node (node (lf 6493974569610265067656) (lf 13422362659) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607917) (lf 123709085556881) (lf 2056371)) (node (node (lf 87971199090824) (lf 1597560) (lf 87971199090824) (lf 87971199090824)) (lf 139100906021021) (lf 14967070875) (lf 3449251)) (node (lf 53330676293661) (lf 55530505183301) (lf 122609976598687) (lf 3195211))) (node (node (node (lf 92919001325703) (lf 105563317338136) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 15906480325) (lf 68727060930605)) (node (node (lf 15944596496403) (lf 15033761888) (lf 15944596496403) (lf 15944596496403)) (lf 33538930286613) (lf 1744981) (lf 208915598770268)) (node (node (lf 981886983818403986) (lf 15772319828) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808193998979228) (lf 68725718556701) (lf 3424537)) (node (lf 106113677893785) (lf 125907840311429) (lf 123709890961617) (lf 3293533)))) (node (node (node (node (lf 106662426886276) (lf 3408241) (lf 106662426886276) (lf 106662426886276)) (lf 10773348923200854310916) (lf 1646665) (lf 130307497435301)) (node (node (lf 95117487743109) (lf 116558702215196) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 16040845519) (lf 1974511)) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (lf 66524279119897) (lf 999917878962176198) (lf 16040845503)) (node (node (lf 34636696870935) (lf 15301804132) (lf 34636696870935) (lf 34636696870935)) (lf 12819226783) (lf 9298167940976811344076) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (lf 1384615) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 113810124955783) (lf 117658348077086) (lf 113810124955783) (lf 113810124955783)) (lf 11215908654132681342992) (lf 62128917192721) (lf 141303419363565)) (node (node (lf 47830433718279) (lf 14362001475) (lf 47830433718279) (lf 47830433718279)) (lf 35738221977645) (lf 1008925627905638552) (lf 1157563658807279808)) (node (lf 53328528793629) (lf 1153027620231151776) (lf 15101321435) (lf 3547567))) (node (node (node (lf 891803995215036551) (lf 116557896908816) (lf 891803995215036551) (lf 891803995215036551)) (lf 483373) (lf 1679437) (lf 1925227)) (node (node (lf 7674638256168252850312) (lf 15301640227) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 132505178546321) (lf 137454121795762)) (node (node (lf 118757994471560) (lf 117661166649416) (lf 118757994471560) (lf 118757994471560)) (lf 106115557073053) (lf 1810525) (lf 3178761)) (node (lf 53330676293649) (lf 55531042021381) (lf 1843297) (lf 3342667))) (node (node (node (lf 92918464454789) (lf 116558433779736) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 8707854109071898083468) (lf 110016824881924623630434348)) (node (node (lf 29139004497941) (lf 16107503728) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674337476628) (lf 186922681532436) (lf 141304224768221)) (node (node (lf 85837127663781805736230924) (lf 123159664394326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1432179320012783646) (lf 123709890978005) (lf 3440925)) (node (lf 123708011454621) (lf 8412670172895966150788) (lf 8302034753247350751392) (lf 3375457)))) (node (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (lf 99517145063557) (lf 12101532530700077023300) (lf 1062975421309026468)) (node (node (lf 112710479093893) (lf 10469859356) (lf 112710479093893) (lf 112710479093893)) (lf 11745419407) (lf 1712209) (lf 16175194287)) (node (node (lf 99516339626117) (lf 117660629778496) (lf 99516339626117) (lf 99516339626117)) (lf 4228341787) (lf 122060220809414) (lf 140753462083774)) (node (node (lf 86441664369572614550765582) (lf 983147) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 11806208975238779568176) (lf 9298167940976408625308) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 647245) (lf 66528037642313)) (node (node (lf 1187857) (lf 15771877406) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 114912858284177) (lf 9445818464107210014928)) (node (node (lf 18143619768341) (lf 15301640259) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311901) (lf 1794139) (lf 3227907)) (node (lf 35736342749201) (lf 1597507) (lf 123710025162911) (lf 3293511))) (node (node (node (lf 13745036271621) (lf 15771762704) (lf 13745036271621) (lf 13745036271621)) (lf 1532077) (lf 6241755205) (lf 1958123)) (node (node (lf 1812127763) (lf 16912449571) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497320592) (lf 8855446076609906966672) (lf 2072827)) (node (node (lf 102815008792731) (lf 15772221512) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971885) (lf 68725718605909) (lf 3244301)) (node (lf 123705863954589) (lf 117111747322053) (lf 1585320401457348640) (lf 3424597))) (node (node (node (lf 110512261111941) (lf 15771828248) (lf 110512261111941) (lf 110512261111941)) (lf 11611185293) (lf 5436465167) (lf 139104396091597)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (lf 103366241173668) (lf 117112149942421) (lf 141304224653501)) (node (node (lf 121506572230805) (lf 131955757547606) (lf 121506572230805) (lf 121506572230805)) (lf 12953575599) (lf 121510733455517) (lf 3522847)) (node (lf 123708011454609) (lf 12027664488512300269574) (lf 9445746396616225063072) (lf 3490145))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624741008) (lf 118210990497927) (lf 59930162274341)) (node (node (lf 6198790635083801870468) (lf 10469269532) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488437388) (lf 14027448519) (lf 130307497500845)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 12752142502) (lf 972894631594852500) (lf 1139548160517701820)) (node (node (lf 8117288054694580748428) (lf 15772418144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953575583) (lf 139103322218701) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (lf 125906229436549) (lf 119310502125765) (lf 16040878279)) (node (node (lf 9961593105863934074886) (lf 11275583518) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8781505959783715618958) (lf 53331750395977) (lf 62129722695761)) (node (node (lf 7822122132367603810436) (lf 131954281152576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824091) (lf 123709622509721) (lf 17248952545)) (node (node (lf 999903581619609754) (lf 138554572243056) (lf 999903581619609754) (lf 999903581619609754)) (lf 106115691421873) (lf 53332690001951) (lf 3277119))) (node (node (node (lf 4764917767) (lf 86871082516496) (lf 4764917767) (lf 4764917767)) (lf 128104984289417) (lf 1794253) (lf 16175145129)) (node (node (lf 82209907429036952849055752) (lf 12080021539) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318390276241) (lf 132505178579145) (lf 9445818463007429755056)) (node (node (lf 10330428900450345582600) (lf 16107044931) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 139101174472891) (lf 16846135515) (lf 3326211)) (node (lf 53328528777241) (lf 1728707) (lf 122610245099679) (lf 3490121))) (node (node (node (lf 84122371432583) (lf 10200834072) (lf 84122371432583) (lf 84122371432583)) (lf 128655344124076) (lf 15906513101) (lf 62129722662989)) (node (node (lf 14161240211) (lf 13423149128) (lf 14161240211) (lf 14161240211)) (lf 1466515) (lf 14430134419) (lf 16846119099)) (node (node (lf 102815008776339) (lf 123159530176596) (lf 102815008776339) (lf 102815008776339)) (lf 9298023808194401697948) (lf 53332555702301) (lf 3293463)) (node (lf 123705863954577) (lf 125907571875973) (lf 141302345490649) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 13893165191) (lf 13134568226422339960868)) (node (node (lf 42333143965709) (lf 10469531676) (lf 42333143965709) (lf 42333143965709)) (lf 7449485359) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 117110136283283) (lf 131953475846196) (lf 117110136283283) (lf 117110136283283)) (lf 12752142502) (lf 1540282755446259734) (lf 17248805055)) (node (node (lf 8117414157133615890572) (lf 15301697636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12819226783) (lf 121510330736797) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (lf 11745435815) (lf 128107668906121) (lf 127558517047462)) (node (node (lf 113810124972175) (lf 13087522846) (lf 113810124972175) (lf 113810124972175)) (lf 35737416605713) (lf 62128917192777) (lf 13577312605488510795824)) (node (node (lf 47830433718291) (lf 13423370312) (lf 47830433718291) (lf 47830433718291)) (lf 35738222026805) (lf 119311307448473) (lf 141304224686273)) (node (lf 1318945) (lf 141300197630113) (lf 12913153249393756520526) (lf 3473729))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (lf 1044928033423917192) (lf 1925327) (lf 128108474212521)) (node (node (lf 7674566190327676371080) (lf 14227767331) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833297) (lf 132505178579089) (lf 1859795)) (node (node (lf 972865490711117960) (lf 16912449603) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557138605) (lf 14698569883) (lf 3514795)) (node (lf 35736342700049) (lf 55531042054213) (lf 14967038111) (lf 3244363))) (node (node (node (lf 110511187370119) (lf 10201096216) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 15906611405) (lf 68726792429645)) (node (node (lf 29138736029715) (lf 15302197348) (lf 29138736029715) (lf 29138736029715)) (lf 31339638464533) (lf 51132995510293) (lf 208915598770236)) (node (node (lf 981886983952621714) (lf 131955623329876) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564735) (lf 105180088500219139439820828) (lf 3473689)) (node (lf 123705863938201) (lf 125908377182341) (lf 141302345441489) (lf 3342685)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 40136939708425) (lf 1062977070778040516)) (node (node (lf 112709673787525) (lf 117658213859356) (lf 112709673787525) (lf 112709673787525)) (lf 11879702671) (lf 14966972559) (lf 16175194319)) (node (node (lf 99516071190661) (lf 13087801408) (lf 99516071190661) (lf 99516071190661)) (lf 66524816023577) (lf 122060287959250) (lf 140754267521246)) (node (node (lf 52231030431767) (lf 138553766936676) (lf 52231030431767) (lf 52231030431767)) (lf 1581121) (lf 8265136760400524181660) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 11342766215) (lf 8560262138234951729288) (lf 66528037642341)) (node (node (lf 927837190414786694) (lf 123155906297886) (lf 927837190414786694) (lf 927837190414786694)) (lf 11216124826914795126800) (lf 101553901283135817486237712) (lf 132507192107217)) (node (node (lf 47830836371463) (lf 14362894422) (lf 47830836371463) (lf 47830836371463)) (lf 35738221977629) (lf 977398781112287384) (lf 3162371)) (node (lf 18144022437905) (lf 9445602264933595480224) (lf 123710025195679) (lf 3178821))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (lf 876591) (lf 6241787981) (lf 893035)) (node (node (lf 7674638256168252833928) (lf 1925155) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 132506252353681) (lf 991319)) (node (node (lf 972865490711117960) (lf 123158724870216) (lf 972865490711117960) (lf 972865490711117960)) (lf 139101174472877) (lf 53332555817045) (lf 3211529)) (node (lf 88521357631641) (lf 97926090784102505085681668) (lf 53332690051153) (lf 3178833))) (node (node (node (lf 110510650499205) (lf 117657945423896) (lf 110510650499205) (lf 110510650499205)) (lf 11879686285) (lf 1695823) (lf 139104396091621)) (node (node (lf 46731190542357) (lf 1376376) (lf 46731190542357) (lf 46731190542357)) (lf 1387139475112755220) (lf 1531274456545656852) (lf 139105067180253)) (node (node (lf 88521223397525) (lf 125358687682646) (lf 88521223397525) (lf 88521223397525)) (lf 12953575611) (lf 139103322218715) (lf 3490077)) (node (lf 106113677861009) (lf 1630279) (lf 9445746397716005191840) (lf 3408225)))) (node (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (lf 125906229469349) (lf 12101532526851584983048) (lf 1062977070777794724)) (node (node (lf 112711552966797) (lf 15771861020) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 53331750412361) (lf 1958095)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (lf 12819341499) (lf 123709622509781) (lf 137454927200446)) (node (node (lf 105014166282395) (lf 1925240) (lf 105014166282395) (lf 105014166282395)) (lf 11806208975238779568160) (lf 1826911) (lf 3473717))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (lf 97318121824393) (lf 745551) (lf 16175145189)) (node (node (lf 44532435656713) (lf 131951999451166) (lf 44532435656713) (lf 44532435656713)) (lf 106114751783057) (lf 132506252353743) (lf 9445818464107210014896)) (node (node (lf 10330320810210796666888) (lf 15302418532) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570810925) (lf 6376104027) (lf 3252619)) (node (lf 53328528793617) (lf 565315) (lf 15101321423) (lf 3342663))) (node (node (node (lf 40133852209157) (lf 131951059927056) (lf 40133852209157) (lf 40133852209157)) (lf 1925293) (lf 7315497029) (lf 1925347)) (node (node (lf 10403094675) (lf 12080971828) (lf 10403094675) (lf 10403094675)) (lf 1482931) (lf 14430150867) (lf 16980599003)) (node (node (lf 120407194837147) (lf 131954818023496) (lf 120407194837147) (lf 120407194837147)) (lf 139100905971869) (lf 53332555767885) (lf 3326223)) (node (lf 88521357598865) (lf 125907840344261) (lf 12986944728738600452128) (lf 3473749))) (node (node (node (lf 92919001391241) (lf 131951596797976) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 6375989319) (lf 139104396091565)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 103366241173652) (lf 121510599237781) (lf 139104127525053)) (node (node (lf 121506572230797) (lf 14362280022) (lf 121506572230797) (lf 121506572230797)) (lf 12953575583) (lf 139103053766813) (lf 3178789)) (node (lf 7084274890716363292816) (lf 118211393167559) (lf 1876195) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (lf 303139) (lf 13490512007) (lf 1603340847951945796)) (node (node (lf 7379454317793297612932) (lf 11275567132) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1433647) (lf 14966989007) (lf 139104127393965)) (node (node (lf 117108257235091) (lf 125356405981236) (lf 117108257235091) (lf 117108257235091)) (lf 1556658) (lf 990909030104334484) (lf 1153060608667254972)) (node (node (lf 8117414157133615939732) (lf 131956428636256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325087) (lf 123709890863261) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (lf 810742502202318980) (lf 119311039013063) (lf 16040648871)) (node (node (lf 87420906365063) (lf 98966650126366) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 62127843418185) (lf 62129454063665)) (node (node (lf 7822230218758660702340) (lf 12885884992) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16845856923) (lf 119311441666201) (lf 17248952513)) (node (node (lf 8191210140627843104910) (lf 16912449656) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691421857) (lf 53332689936415) (lf 3350935))) (node (node (node (lf 9597689991) (lf 9663963152) (lf 9597689991) (lf 9597689991)) (lf 792726454291169416) (lf 1925325) (lf 15638012073)) (node (node (lf 97316510998665) (lf 12885426211) (lf 97316510998665) (lf 97316510998665)) (lf 132503030833321) (lf 114912724066449) (lf 2056419)) (node (node (lf 119307817394325) (lf 16107724912) (lf 119307817394325) (lf 119307817394325)) (lf 103916399665309) (lf 14832853147) (lf 3350935)) (node (lf 35736342732817) (lf 1859779) (lf 14967070879) (lf 3539273))) (node (node (node (lf 92918464454791) (lf 11275534360) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 14027432077) (lf 62129722662957)) (node (node (lf 945853788618653843) (lf 14228455508) (lf 945853788618653843) (lf 945853788618653843)) (lf 12550824083) (lf 14698569875) (lf 2072701)) (node (node (lf 837756402579759250) (lf 125358553464916) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298023808194401632412) (lf 68725987057693) (lf 3375385)) (node (lf 123708011454623) (lf 125908377247941) (lf 123710025179297) (lf 3244381)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 55528894275589) (lf 14430036103) (lf 130307497681093)) (node (node (lf 9887797121271134789636) (lf 13087506460) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449600047) (lf 16040714439) (lf 1957999)) (node (node (lf 86321931657349) (lf 12080578612) (lf 86321931657349) (lf 86321931657349)) (lf 35737953542169) (lf 122610110881991) (lf 16846282975)) (node (node (lf 1302559) (lf 15772450916) (lf 1302559) (lf 1302559)) (lf 1564847) (lf 139103053717661) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (lf 11745435815) (lf 8560262142083443769540) (lf 130857454583974)) (node (node (lf 113811198713999) (lf 109961766567966) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446957) (lf 53331750363153) (lf 13577312605488242360368)) (node (node (lf 17044108140551) (lf 14227767363) (lf 17044108140551) (lf 17044108140551)) (lf 68723839311931) (lf 123709622395033) (lf 141304224555201)) (node (lf 18144022470681) (lf 869299194305052832) (lf 12913148743045081579550) (lf 3506497))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 1044931881915957384) (lf 1794243) (lf 132506789159081)) (node (node (lf 7674638247921714299016) (lf 14362001443) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 132506252353737) (lf 1859763)) (node (node (lf 118757994471572) (lf 16913031292) (lf 118757994471572) (lf 118757994471572)) (lf 106115557138589) (lf 16846119067) (lf 3547567)) (node (lf 53328528744465) (lf 46734143692805) (lf 14966972575) (lf 3260747))) (node (node (node (lf 110512261111943) (lf 13087473688) (lf 110512261111943) (lf 110512261111943)) (lf 7315234853) (lf 14832738445) (lf 68726792429613)) (node (node (lf 46730922074131) (lf 1376363) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 186923151433796) (lf 208915598639164)) (node (node (lf 1286173) (lf 14228062292) (lf 1286173) (lf 1286173)) (lf 35738356244511) (lf 105181121531399715726917660) (lf 3490073)) (node (lf 106113677893777) (lf 7822338331541218279556) (lf 141302345441441) (lf 3211615)))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (lf 95119098552453) (lf 44535120453641) (lf 1062977070778040484)) (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 16040714383) (lf 16175194287)) (node (node (lf 117108257235077) (lf 109964048269376) (lf 117108257235077) (lf 117108257235077)) (lf 1531963) (lf 118761685926086) (lf 140754267521214)) (node (node (lf 86441664234464075638292494) (lf 16107044971) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 35738221944865) (lf 9298167940976811344028) (lf 3326257))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (lf 1433767) (lf 8560262142083443769480) (lf 62129454227529)) (node (node (lf 927837191354318991) (lf 125354929586206) (lf 927837191354318991) (lf 927837191354318991)) (lf 106114751783081) (lf 123709085573321) (lf 132507192107185)) (node (node (lf 10256777031044682629126) (lf 15033172035) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723839311925) (lf 1008925627905540248) (lf 3187075)) (node (lf 35736342749209) (lf 1153027620231053472) (lf 123710025162959) (lf 3162439))) (node (node (node (lf 13745036271623) (lf 123154966773776) (lf 13745036271623) (lf 13745036271623)) (lf 10994736881380318609442) (lf 7315529805) (lf 909419)) (node (node (lf 1204243) (lf 16107044899) (lf 1204243) (lf 1204243)) (lf 8855301943827497320616) (lf 8855446076609906966728) (lf 25099698262)) (node (node (lf 1269787) (lf 125357748158536) (lf 1269787) (lf 1269787)) (lf 139101174472861) (lf 68725987057755) (lf 3293449)) (node (lf 88521357631633) (lf 97926681079912863791333380) (lf 1585320401457348688) (lf 3375445))) (node (node (node (lf 92919001325701) (lf 123155503644696) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 5436465223) (lf 132507057823949)) (node (node (lf 29138736029701) (lf 16912810108) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136010772) (lf 1531274456545656852) (lf 139105067180221)) (node (node (lf 103914654638235) (lf 14362173526) (lf 103914654638235) (lf 103914654638235)) (lf 106115691405471) (lf 123709890977949) (lf 3522845)) (node (lf 123705863905425) (lf 47834058006599) (lf 9445746397716005126304) (lf 3440993)))) (node (node (node (node (lf 1409392645) (lf 3228023) (lf 1409392645) (lf 1409392645)) (lf 125905424130181) (lf 12101532530700077023240) (lf 16040927431)) (node (node (lf 918820095555379332) (lf 131951865233436) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226767) (lf 62127843434569) (lf 1958063)) (node (node (lf 117110136348821) (lf 125357211287616) (lf 117110136348821) (lf 117110136348821)) (lf 12685107379) (lf 119311441764553) (lf 17249050865)) (node (node (lf 122608365609119) (lf 16912449643) (lf 122608365609119) (lf 122608365609119)) (lf 11806208975238779502624) (lf 53332690034775) (lf 3506485))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (lf 128104984289447) (lf 12175328519692063703106) (lf 15638241481)) (node (node (lf 44533509398537) (lf 10604183582) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607919) (lf 123709085573265) (lf 8892402629997261095088)) (node (node (lf 10330428900450345598996) (lf 1925187) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723570810909) (lf 6241869851) (lf 3260675)) (node (lf 53330676293663) (lf 581699) (lf 123710025097375) (lf 3408201))) (node (node (node (lf 40133852274697) (lf 9664659472) (lf 40133852274697) (lf 40133852274697)) (lf 1532079) (lf 7315628109) (lf 2056427)) (node (node (lf 12013707411) (lf 12886278208) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 14698586323) (lf 16980598971)) (node (node (lf 102814874558611) (lf 13422755912) (lf 102814874558611) (lf 102814874558611)) (lf 139100905906333) (lf 68725987057749) (lf 3522833)) (node (lf 106113677910169) (lf 112713432342661) (lf 1585320401457250336) (lf 3490133))) (node (node (node (lf 110511187435657) (lf 10201530392) (lf 110511187435657) (lf 110511187435657)) (lf 12684992653) (lf 7449731143) (lf 132507057627309)) (node (node (lf 46732801187861) (lf 109963242962996) (lf 46732801187861) (lf 46732801187861)) (lf 99517749035156) (lf 121510330671253) (lf 1153060609606910172)) (node (node (lf 103914654638229) (lf 138552827412566) (lf 103914654638229) (lf 103914654638229)) (lf 1581247) (lf 123709890928845) (lf 3195173)) (node (lf 8264866511433774596240) (lf 13893181639) (lf 1876069) (lf 3539297))))) (node (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 14430101703) (lf 1603340847951945764)) (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 16040730831) (lf 8855504637150434525356)) (node (node (lf 99516339626131) (lf 12080472116) (lf 99516339626131) (lf 99516339626131)) (lf 1458342) (lf 990910679573102740) (lf 17248936159)) (node (node (lf 8117414157133615939724) (lf 15033368672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1564859) (lf 139103322218653) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (lf 1026915284316102788) (lf 119310502109321) (lf 130857454813382)) (node (node (lf 113809185431687) (lf 105563719991326) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622097) (lf 62128917192781) (lf 13577312605488510992464)) (node (node (lf 7822230220957683957892) (lf 138551351017536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9224227824150620029082) (lf 123709622493385) (lf 17248821441)) (node (lf 999903581619609742) (lf 106115557105825) (lf 52232909938719) (lf 3408193))) (node (node (node (lf 11208302727) (lf 11275468816) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957412) (lf 1695939) (lf 132506789388489)) (node (node (lf 114910844559497) (lf 1597475) (lf 114910844559497) (lf 114910844559497)) (lf 106114751766673) (lf 132506252353741) (lf 2056403)) (node (node (lf 119307280490633) (lf 983107) (lf 119307280490633) (lf 119307280490633)) (lf 139100906021045) (lf 16846151899) (lf 3416479)) (node (lf 53328528777233) (lf 1613893) (lf 14967038159) (lf 3162443))) (node (node (node (lf 110510650499207) (lf 98966247473176) (lf 110510650499207) (lf 110510650499207)) (lf 3288703013) (lf 14832738501) (lf 68727060930637)) (node (node (lf 1220629) (lf 14362673238) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 8043744303020015894674) (lf 68726792364093)) (node (node (lf 981886983952629915) (lf 14227955796) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298010295745849426076) (lf 68725718556749) (lf 3408153)) (node (lf 88521223381137) (lf 117111747289221) (lf 123710025113761) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 10773132750418740527108) (lf 7896134315035445444742) (lf 130307766132933)) (node (node (lf 86321394720901) (lf 109961632350236) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 13893165199) (lf 1648378493627121710)) (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (lf 66524816023605) (lf 122609976631495) (lf 16846282943)) (node (node (lf 52231030448159) (lf 131956697071716) (lf 52231030448159) (lf 52231030448159)) (lf 1564831) (lf 139103053652125) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (lf 11342766215) (lf 7969930299079227113608) (lf 130857051930790)) (node (node (lf 96217938911367) (lf 116558836432926) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446929) (lf 62127843385361) (lf 13577312604388730732592)) (node (node (lf 47830836387863) (lf 14228676692) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860085) (lf 1008925627905638600) (lf 141303419248833)) (node (lf 35736342749213) (lf 1153027620231151792) (lf 123710025195735) (lf 3522881))) (node (node (node (lf 13356032135) (lf 109960827043856) (lf 13356032135) (lf 13356032135)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 1080992018976014504)) (node (node (lf 7674638256168252850316) (lf 15033172003) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607913) (lf 123709085524113) (lf 1728691)) (node (node (lf 118757524668552) (lf 116561655005256) (lf 118757524668552) (lf 118757524668552)) (lf 139101174472885) (lf 9224371956933029675162) (lf 3383707)) (node (lf 53330676293657) (lf 55530236715013) (lf 8265145767599913156766) (lf 3293515))) (node (node (node (lf 84122371432581) (lf 109961363914776) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 46732801122323) (lf 1925288) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674337476644) (lf 186923151433748) (lf 1711436585126035516)) (node (node (lf 85837127663781805736280084) (lf 138552693194836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356146207) (lf 105181121517887267174711324) (lf 3522841)) (node (lf 123705863938193) (lf 8412634141899923931268) (lf 9445746397716005191888) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 125905692598437) (lf 57729259986953) (lf 1044961022799544484)) (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 8781650092566125265038) (lf 16175194319)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (lf 4228358203) (lf 122060287959238) (lf 140754267390142)) (node (node (lf 86441664369572614550798358) (lf 16108052592) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35737953509409) (lf 9298167940976811278492) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (lf 1368199) (lf 8560262142083443753096) (lf 66527500738633)) (node (node (lf 927837191354310790) (lf 10604077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 97318524493969) (lf 132505178595529) (lf 141303419347153)) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (lf 68723839311917) (lf 1008925627771322520) (lf 3195139)) (node (lf 53328528793625) (lf 1153027620096835744) (lf 15101321431) (lf 3211591))) (node (node (node (lf 40133852209159) (lf 125353990062096) (lf 40133852209159) (lf 40133852209159)) (lf 1433773) (lf 5436448781) (lf 1941739)) (node (node (lf 1812111379) (lf 983075) (lf 1812111379) (lf 1812111379)) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 206716307046456)) (node (node (lf 87421711769747) (lf 13422649416) (lf 87421711769747) (lf 87421711769747)) (lf 103915996946589) (lf 53332555816989) (lf 3326217)) (node (lf 106113677910173) (lf 97926681115943859833552900) (lf 12986944728738600452128) (lf 3391829))) (node (node (node (lf 110511187370117) (lf 125354526933016) (lf 110511187370117) (lf 110511187370117)) (lf 12684992677) (lf 6376005711) (lf 132507057823917)) (node (node (lf 46730922074117) (lf 105565196386356) (lf 46730922074117) (lf 46730922074117)) (lf 11363464596172608667668) (lf 121510330785989) (lf 141304224653533)) (node (node (lf 103914386186389) (lf 15772336214) (lf 103914386186389) (lf 103914386186389)) (lf 12953575611) (lf 139103053766869) (lf 3359007)) (node (lf 123708011454617) (lf 47833655336967) (lf 9445746397715736690848) (lf 3473761)))) (node (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (lf 99517413499013) (lf 12101532530700077006856) (lf 16040927399)) (node (node (lf 918828891648401540) (lf 10469965852) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 62128917192783) (lf 16040714415)) (node (node (lf 117110136283269) (lf 12885778496) (lf 117110136283269) (lf 117110136283269)) (lf 12685107355) (lf 119311441764505) (lf 17249050849)) (node (node (lf 122608365592719) (lf 16913358972) (lf 122608365592719) (lf 122608365592719)) (lf 11806208975238511067168) (lf 53332690034719) (lf 3522869))) (node (node (node (lf 1543577607) (lf 83572547584016) (lf 1543577607) (lf 1543577607)) (lf 97318121808009) (lf 1695949) (lf 15638241449)) (node (node (lf 82209907356971112272592904) (lf 138549069316126) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 132503030849681) (lf 132505178595473) (lf 9445818464107209818288)) (node (node (lf 10330428896601853558792) (lf 1597547) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115557187765) (lf 6376087579) (lf 3293443)) (node (lf 18143888220177) (lf 1614019) (lf 15101321375) (lf 3424585))) (node (node (node (lf 9739988966106397196292) (lf 85772107743256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1925295) (lf 14027432133) (lf 1941613)) (node (node (lf 14161191059) (lf 1376323) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 14295916691) (lf 2056411)) (node (node (lf 120407060603027) (lf 138551887888456) (lf 120407060603027) (lf 120407060603027)) (lf 7084401006900703232156) (lf 53332555767837) (lf 3211543)) (node (lf 123705863954585) (lf 125908377215173) (lf 1585320401323032608) (lf 3539285))) (node (node (node (lf 110512261177481) (lf 138548666662936) (lf 110512261177481) (lf 110512261177481)) (lf 15906349229) (lf 7449862223) (lf 139104127590605)) (node (node (lf 46732801122309) (lf 116560312827956) (lf 46732801122309) (lf 46732801122309)) (lf 846776247694688404) (lf 990910679573217476) (lf 1153060609606910140)) (node (node (lf 121506572181645) (lf 125359358771296) (lf 121506572181645) (lf 121506572181645)) (lf 106115691307167) (lf 139103322218709) (lf 3227941)) (node (lf 8265006124671624773784) (lf 113812943986823) (lf 59930430971973) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x227a214c42909a9 0xca419987030b1a 0x1da441287f4934f 0x26ae16d83049353) (w 0x26b63a488350dd1 0xdde1bb838104c5 0x142a3ffc8330ffd 0x5043b2874f0fc2)) (q (w 0x26be2d1850a8e9f 0x14424d8c0f905e1 0x20f43f049b38b8e 0x26de4198830936b) (w 0x26ee37489b98fe6 0x1dec10849bd8bb2 0x26fe00187330e6a 0x18a24e0c2a10165))) (q (q (w 0x1b1c38949c38d9a 0x19cc01a83ee938b 0x1b6c37e84ff0a02 0x36c0b249c789ba) (w 0xc7c0b5417382e6 0x14024e4c1830316 0x273637e89cb8d8e 0x145a4e7c6d90df9)) (q (w 0x140a4e8c5b507f6 0x275608f89d387c2 0xccc4ebc0f105e1 0xb8c170816893b3) (w 0x26be09789ae82d3 0x98a4edc1df02a1 0x5421bac37506fe 0x14ac4b6437f83ba)))) (q (q (q (w 0x25724eec87d12ba 0x21f44efc9870a5a 0x1b64390870093c3 0x22f40f2892493c7) (w 0x20943b849e5930e 0x20cc3d347718f32 0x27a641787c893cf 0x278a4f5c6d90e01)) (q (w 0x20f43f849ed869e 0x1e6641287988fe3 0x27be3a387f30bb5 0x23fc26d85cb0a25) (w 0x17724f8c901114a 0x1eb44f9c74b0ff2 0x27de390892493eb 0xe3c18449f9934a))) (q (q (w 0xc124fec23113f7 0x20cc3eb49ff871e 0x184a501c7f31403 0x1fc43f04a058c96) (w 0x1d1c3f985de8fc3 0x8c431547f18fae 0x18aa504c401140f 0x28244324a0b8802)) (q (w 0x1fe2506c87310de 0x283e3d687f98ff6 0x1e5a508c9f50739 0x27bc3eb4a1393ce) (w 0x21943228a0c93df 0x100428a4a0d90de 0x285e41287d8942b 0x13fa50cc8330fe5))))) (q (q (q (q (w 0x1b6437f4a1b87b2 0x287e2018516943b 0x1c7c4f54a218b6e 0x14fc29e85da9447) (w 0x221c08b88908a7f 0x289e1608262944b 0x682514c3d90a0d 0x197c3814a2b83a6)) (q (w 0x236a517c551145b 0x145a518c8e5022e 0x19cc3824a338b96 0x1d063a08762946b) (w 0x1dca3b1c117029d 0x1fbc3e7474b8e96 0x1dce12a843d0f1a 0x196451bc69904c5))) (q (q (w 0x28ee11783069473 0xc0251ec4030021 0xd3c3804a3f8426 0x290e1c183b49483) (w 0x1d143c74a4583ba 0x20cc410478f84aa 0xdf41824a478f2e 0xdec11783089493)) (q (w 0x293617183049497 0x23fa527c35b0e01 0x2896512810f0222 0x228a528c58d0a01) (w 0xb6c17d4a5383a6 0x10cc22f843494ab 0x2966137826294af 0x4252dc8330f2d)))) (q (q (q (w 0x19e438249499292 0x1fec3ce4a5d8b1e 0x1f6a530c7dd14bf 0x13c4531c803102e) (w 0x100c28a4a658c12 0x162c084850694cf 0x18cc43b4a6987b2 0xb8c0084a6b90f6)) (q (w 0x29be118862c94db 0xc22538c35b05f5 0xe1c1314a738456 0x1d1c3eb84f094eb) (w 0x29e63f884f494ef 0x28f23eec7fb0fb9 0x7dc48c4a3d8782 0x20944114a7b92e2))) (q (q (w 0xc1a53ec7a91047 0x1b6c2a74a7f8d9e 0x1e363c682549503 0x932541c57f1445) (w 0x2a1e3228a858466 0xb62544c587149d 0x29b418342d984de 0xb62536c231080a)) (q (w 0xc24126824b071a 0x153a545c23105b3 0xed20afc4e502be 0x22ac0084a8d859e) (w 0x2a3e2b281709157 0xeda538c2db14e1 0x20d2548c1e906aa 0x2a4e17887998f32)))))) (q (q (q (q (q (w 0x159419e8a958dda 0x1e643764a9781e2 0x1bba54dc2f71533 0x15943764a9d8cc2) (w 0x2a862c58a28953f 0x52a551ca1305e1 0x279c4184aa580fa 0xbba554c39b154f)) (q (w 0x4340a94aab8f32 0x2a8e55183a0955b 0x1b42557c3df0c2d 0x6f44304ab18dc6) (w 0x2ad61e384189567 0x1fd455bc8250f7d 0x177455dc41d1573 0x2afe36c8712957b))) (q (q (w 0x184c30b827b0d11 0x9d413d824e9583 0xd641314ac38d12 0x2b1e17d8ac5868e) (w 0x2b263a388310dd9 0x177c565c9b90dd9 0x1d1c41886ea959b 0x2b3e16d82fc9063)) (q (w 0x2b463eb88330f79 0x2b4e2ef8a0309d9 0x2b560ad857b0a9d 0x185256bc67f0c25) (w 0xd741314ad98cfe 0x1d143a14adb8692 0x1d1616f80e48e87 0x2b763a387d709d9)))) (q (q (q (w 0x1b8c56fc2e10da1 0x41c53846e389c2 0x2b8e170826295c3 0x1b42572c11914e1) (w 0x3f42774ae78db6 0x28643cb4ae98abe 0x2bae10382f29433 0xec2576c9b90bbd)) (q (w 0xf2c48a4aef86e6 0x280c2ec4af1923a 0x286650c82f09407 0xe6a554caa90dd9) (w 0x2bd61788af39426 0x177a57bc0f909dd 0x19f42274af98956 0xf0436086bb0906))) (q (q (w 0x2b2e56585d895f7 0x9d435c4afd866a 0x1ae43458aff8d82 0x2c0637082628d17) (w 0xe84581caa70dd5 0x1fec3e14b05866a 0x1dbe3a6876e8f87 0x342583c4b10bb9)) (q (w 0xf2c2764b09816e 0x2c3607988869617 0x1d263a488350dd9 0x2c3e19a8a991361) (w 0x2c4641c87dd09dd 0x157419a8b138dda 0x1ce40014b1581f2 0x5640d147398e76))))) (q (q (q (q (w 0x2554330895a8e77 0x2ac62708ab0962f 0x1ba258cc3351529 0x2b8c182445b88b6) (w 0x295446d4b1b846a 0x2c7e16d82f8963b 0x2c62590c2db1211 0x236c591c0f9061a)) (q (w 0x2c9e1168262964b 0x1e7a594c159030d 0x88458f474d8e9a 0x2cb655c85de9657) (w 0x185a597c4ab11e1 0x2c9446e4b31878e 0x1d1c3eb84ee964b 0x106259ac7f31667))) (q (q (w 0x1e2412a4b378956 0x2ce61b5871a8f13 0x1ba24d6c9ad0fb1 0x1f2c21e4b119622) (w 0x2cee19f82628f97 0x2cf61ab834504c5 0x2052553caa70ddd 0x2cfe3fb8815902e)) (q (w 0x10625a0c5df0d5e 0xf2c31a85df1572 0x18d420c4b438956 0x56c2a74b458796) (w 0x13c25a3c6df0b8a 0x1a0c30a4b498796 0x1e5c41987669697 0x2d3601982fa9067)))) (q (q (q (w 0xbea5a7c0290109 0x3e41794b5184ee 0x1f0640b87c096a7 0x3e45864b558ed6) (w 0x2d5e5aa8142961b 0x2d6625584b1109d 0x211a5adc4d501a5 0x26a42ef4b5d80ba)) (q (w 0x1a0430a4b5f8286 0x2d8e1e384f096c3 0x2d960e781c31111 0x13c45b3ca010ecd) (w 0x1cd4399800296d3 0x1cd60ab81a28e67 0x13ba5b5c7a70741 0x157c2ec4b6d8abe))) (q (q (w 0x2dc60e185d896df 0x2c025b9c37d0e29 0x2d9c09e4b018cba 0x2d9c2774b7589de) (w 0x2dde1028b5296cf 0x23723a4c7490fb1 0x20943b447d98462 0x4f45bcc7a90ed3)) (q (w 0xc9a5bec39f16f7 0x1b6438a4b7f85c2 0x26c41b58af29703 0x157c5018ae89707) (w 0x1f5e4f387d6970b 0xbc24f3c4db0a25 0x2b1a3a3c7470f2e 0xfac30b479785b6))))))) (q (q (q (q (q (q (w 0x2e1e2558acc958f 0x50a5c4c38f0e35 0xcd43754b8b81ea 0x2e3e0ab8184971b) (w 0xbc25c8c095019d 0x4f452fc76d14be 0x142c3f085dc9727 0x2e5e075813c972b)) (q (w 0x141a596c5651659 0x39c2824b9987d6 0x137c17186d09737 0x4240ab80e4973b) (w 0x2e863ce82f0973f 0x324068809709a9 0x283c2ef4ba383ce 0x32423284d4974b))) (q (q (w 0x1fc45744ba781a2 0x2a525d4c55f0fe3 0x68254ac33d01fa 0x14c20e4bab81b6) (w 0x2ebe0de8aca975b 0x39c2774bb1866a 0x2ed628988e69767 0xbd2579caf305dd)) (q (w 0x6c45654a999532 0xc8c3684bb7867a 0xcec3754323864a 0x168c5d843258cd2) (w 0x10f44f487ec8677 0xc7c1b045ad8b5a 0x1b841c3871a86c3 0x2ec614c80b293d3)))) (q (q (q (w 0xe725dcc08102a5 0xd2c59d4bbb855e 0x2cee13b83648697 0xd8e1b1825906d1) (w 0x3e419a8a930dd5 0x16e42f843698cc2 0x2efe19a83a0977b 0x140a5e0cb7b0741)) (q (w 0x7041d04bc389b6 0x15a454a4bc58672 0xf2c4d684ec952b 0x198437549ad8cc2) (w 0x20944008604978f 0xbca5e4c6eb106a 0x2c4a3cfc7b10f3e 0xcf45e5c0fd0ad2))) (q (q (w 0x1b0423186ba979b 0x2f4614c80b6979f 0x3cc5e9c56909dd 0xedc163837697ab) (w 0x12bc20e4bd78762 0x2f6e05480d097b3 0x98a5eec5fb0c55 0x9c416b4bdf8d3a)) (q (w 0x2f861da83b1052a 0x2c7a568cad1083d 0x16bc2884b4d969a 0x138c28a4be389c2) (w 0xdf42db871697cb 0xd3c4cf834a97cf 0xd041a8826297d3 0x2fb62df871697d7))))) (q (q (q (q (w 0x13c25f7cb670275 0x13c1834bf195e2 0x2fd613c818a97e7 0x204a5fbc5fb0c51) (w 0xa417e4813904a 0x2faa5fcc11302a6 0x2fee1da83b706f2 0xaf41318beb15dd)) (q (w 0x17e25fecbfb0592 0x30062c18bff8982 0x1812400c8251001 0x16d42fb482594c6) (w 0x1dc5564a638976 0x1c5430f83029807 0x18841834c0586fa 0x205c4014c078a2a))) (q (q (w 0x544013814c9007 0xbec18d8b3a902f 0x204c3df4b3b85fa 0x204e14783b48f7f) (w 0xc9a604c2350605 0xdf41814c0b82b2 0x279e28d89e6981b 0x1bfa5f3c72717cd)) (q (w 0xa4452c4c0f8ce6 0x3046024862a94b3 0x140a609c0af034d 0x1b3417c4c15822e) (w 0x3066257841e982f 0x1c5260dc4db1829 0x30761bb83b5052a 0xa60fc4630bf1)))) (q (q (q (w 0x16dc28b47438e86 0xde440983029843 0x308e36989769027 0x69a612c237060d) (w 0x2940684c278152 0x30ae34887149853 0xbf253ac38d14e9 0xa6c1814c2d8446)) (q (w 0x1b641c68715185f 0x26ac14b83069863 0x101421a4c3385b6 0x2d465a882fc986b) (w 0x1c6a61bc5b70a25 0x1f5c1ce4c398d1a 0x1ebe3d887ae8faf 0x1aba61dc28f0611))) (q (q (w 0x29d44d54c3d895e 0x31061be89aa987f 0x2b12621c0ab092d 0x1c52618c2db1862) (w 0x15fc2804c459602 0x312614a8b00988f 0x312e1a9834304c5 0xd9a626c0fd17a5)) (q (w 0x2e02627c25704ba 0x1c52628cc4b052a 0x17ec3134c538d92 0xde461d83b498ab) (w 0x315e13a86149877 0x31663308aa70739 0xe7a3bcc7b10ef1 0x1a645804c5b94fa)))))) (q (q (q (q (q (w 0x27fa62ec7190e2e 0xe2438b4c5f85b6 0x89a630cb0104c6 0x2702631c02f04f2) (w 0x12c5e849c1892a 0x2ec60258bb097a3 0x139a207c3c1081d 0xefc1f844e78786)) (q (w 0xfb61df83ec87e3 0x27421f7c3bf07dd 0x195c34349d18a42 0x1a2632b86888d0f) (w 0x19c260dc51f1835 0x194c33746718ca6 0xf5e1dd83d68cdf 0xfe21eac3bb07a9))) (q (q (w 0x81410743f9877a 0xf4e1dd83d2841f 0x842347c6550d1d 0x14845104211840a) (w 0x2a1e0368a869443 0x2b0a57dc25b15f5 0x11344e34ac38cae 0x29b61e08a6c938f)) (q (w 0x31425dbc565176d 0x8144df43a98752 0x1cfe39f8002937f 0xa39bc7370005) (w 0x1e1412a40038e7a 0x1e163c382548e7b 0x10f212ac78b04a9 0x1f2421e47878f8e)))) (q (q (q (w 0x1f1e3e6843c8f17 0x10f23e4c7cf0879 0x207436a443d8fa2 0x1dde41e87768dab) (w 0x1dd23b6c7fb0ed9 0x1ec43ae47758f62 0x1ec641687b48ebb 0x1e1a39ec82d0e79)) (q (w 0x20bc3be4787905a 0x1cde41787368efb 0x1e2a3c2c82f0f09 0x207c3bf478b905e) (w 0x1b5640f86d48eff 0x952001c80d0005 0x20343e34255901a 0x1d563f787548f6b))) (q (q (w 0x1fa23dcc7ef0f71 0x1fbc39f47c78fde 0x1f263f787c88e7f 0x1e0a3adc7a50eb5) (w 0x1e943ab47838f4a 0x1e563d287948eaf 0x423d2c9410021 0xf0c0084447888e)) (q (w 0xefe1df80108787 0x423e6c8c70021 0xee400847cf927e 0xf061e080108773) (w 0x421e2c3c50021 0x113400844418882 0x1f464708010889b 0x423f4c93b0021))))) (q (q (q (q (w 0x24bc00847ef9256 0x203648980108ff7 0x4240ec94d0021 0x24cc008481f928a) (w 0x20be4368010905b 0x4241ec9370021 0x2134008486d91f6 0x464468010909b)) (q (w 0x113a007c00f089d 0x3422740098012 0x113e58d8308801b 0xea2446c443138d) (w 0xf841e143a38746 0x15fc280850709be 0xccc19a88a08753 0x191c1ef8436918f))) (q (q (w 0x3c4a448e1899a 0x23ee4cd8009001a 0x244e33a84c70d71 0x24ae2d885bb0019) (w 0x1a1c497c27f0e01 0x24de23486c71267 0x15fc4e685010a0e 0x92c13782289277)) (q (w 0x24fe1198645150e 0x1b845a8836505f5 0xb7c17e43658d92 0x29d418249418436) (w 0x253653e839a928b 0x271e08281150fa1 0x2a1e15786611879 0x2c6e32186910d75)))) (q (q (q (w 0x241210cc21905f9 0x255261ec90b0c66 0x253a628c6330c72 0x268a632c9650c6e) (w 0x25aa633c9930c66 0x221a634c9650c66 0x1bf2443c3350672 0x13fc23489339266)) (q (w 0x15fc4e786d918d7 0x23f431b890498db 0x264c31b895e98df 0xc0c1c38a5898e3) (w 0x190c4e1824d0496 0x270a639c2310d22 0x2f1a63ac6910c86 0x31e64088c77936e))) (q (q (w 0x18a433b822d1601 0x17ec3488b1b0e2a 0x8c43144c7b8c92 0x17ec63fc69118fb) (w 0x9c46244c818c92 0xe041da4c498e32 0x269a1c0cc4b0746 0xe041d843a38cbe)) (q (w 0x320e0e78af88703 0x181a1e9c7b307a5 0x3cc27a4c858ffe 0x3226255841e990f) (w 0x18225abcb57083d 0x166c28c4c8b840e 0x323e36c8716991b 0xbec019827b044d)))))))) (q (q (q (q (q (q (q (w 0x1c1438086c905f2 0xb1c15d82629923 0x127c253843c9927 0x325e33186a6992b) (w 0x1aba64cc6c70a29 0x1762517c5df145e 0x138456a4c9b8b3e 0x39256ac6db0b86)) (q (w 0x55c16f8c9d89c6 0x324c42e4c9f820e 0x3cc2774ca19336 0xc3b04ca38abe) (w 0xdec1824003826a 0x154c276476185b6 0x329e2a98c9a994b 0x32a607681290279))) (q (q (w 0x23ea59acb350bb1 0xe0c6474cab8b82 0x10ba656c7210b96 0xfec4d94caf87fe) (w 0x286e2c48a1a9963 0x24006800f1019 0x23c03980d2901b 0x32d63908c8e9967)) (q (w 0x177a614c0671851 0x181c4684cb7894e 0x19843024cb9840a 0xeec49c894b1977) (w 0x32fe2ae85de997b 0x3212660c37d0759 0xdf438d4c858cc2 0x32cc61489489987)))) (q (q (q (w 0x331e1dd84ec998b 0x323a664c7211439 0x201c3384ccb871e 0x1f4a338c6530f0e) (w 0x144a259c4b30f0e 0x2afa3e9c4db0a3a 0x1c7464748078e3a 0x333e32986e8999b)) (q (w 0x1bb2668c2690ddd 0x19ac3744cd3865a 0x335e2e588a699ab 0x20aa66cc803104d) (w 0x172c45f4cdb8ede 0x337e34886c099bb 0x2c7a670c34f1439 0xdf41d74ce3869e))) (q (q (w 0x3b4074856e99cb 0x1f2c3da87390fce 0xbfc364870081d3 0xa1c144819899cf) (w 0x33a622e86048513 0x1c62675ccdb0dad 0x10043134ced8d22 0x33c6348864119df)) (q (w 0x1baa679c4db0a09 0xefa336c66d04d2 0xdb41cd4cf5806e 0x12b420f4cf7865a) (w 0x33ee07684ee99f3 0x24007800d0fd1 0x33461358cd08fd3 0x1c5c38d86910e61))))) (q (q (q (q (w 0x136c28e8a1499fb 0x34063b6813c99ff 0x20a2681c11f1039 0x1a443164d058f86) (w 0x136c08e85049a0f 0x342e53e86d69a13 0x24844064d0d8742 0x343e103860a901b)) (q (w 0xe7a688c6cf0a25 0xe7c4884d1386de 0x140c23385969a2b 0x346634b8abe9a2f) (w 0x346e1ac867b1439 0x12fe05584bf019d 0xf0268ec71d13d5 0xb241d94d1f801e))) (q (q (w 0x1c941c181d718ba 0x1f24405866e9a43 0x348e24c84349017 0x349634a82350c51) (w 0x3c004800d1059 0x2dc0664d2792ee 0x177455c841e9a53 0x33160ea8cc49573)) (q (w 0x189a3d1c7a306e1 0x100434885190d96 0x1b1438d4d2b8c82 0x34be26d85149a5b) (w 0x29d438b4d318806 0x34ce36c871d1a36 0x177a69ac4db0a31 0x1ea41cd4abb9576)))) (q (q (q (w 0x2de40a14d378ed2 0x163c2bd88fa96f3 0x34ee36e87029a73 0x34f6392837718b9) (w 0x34fe3b587c1083d 0x350613582670c0d 0xb2415e83771889 0xf3c20d4c458e4a)) (q (w 0x350e4e28510879f 0x351625b84c311f5 0x26dc27685ff0dd1 0xa7c63045ff9402) (w 0x346e68d8c8f157e 0xfba6a3c5651595 0xce45544d498012 0x2c0c1cd4aa98aca))) (q (q (w 0x339e1ad8ce69a97 0x1aba6a6c5cb1159 0x123438d4d4f8cc2 0x354e2ae85d89aa3) (w 0x1762254c4a90bbd 0xaf41314d558aca 0x12b455c42bd8592 0x196432e87129aaf)) (q (w 0x356e1f985189ab3 0x35760a189a90bb9 0x357e28c86cb0c55 0x2b726b0c40d0a29) (w 0x47c0084d638aba 0x100c68f4d65823a 0x3440f4d1f87f6 0xf026b3c997001e)))))) (q (q (q (q (q (w 0x136c4ea4d698216 0x19a455383a09ad7 0x19c21a4aa7866e 0x35be3fe85de9adb) (w 0x10b26b2c10b1ac9 0x140a6b8c4350056 0x138c1e14d738216 0x1a2e34b868a9aeb)) (q (w 0x35de33c8589139d 0x35e615f80a9019d 0x35ee34c83910e29 0x3226becc331589) (w 0x17467c4d7f814a 0x106423d85dc99f3 0xa9c6894d818936 0xf2433586049b07))) (q (q (w 0x3616663892c8cd7 0x33521f7c46907dd 0x940674cd5936e 0xaac1d04d8781a2) (w 0x362e2d285dc9b13 0x341a6c6c22b0605 0x363e32684010462 0x83a6c8c5c10a21)) (q (w 0x190c63f426d84da 0x208c2ff86d698ff 0x16522ffc7f30fea 0x20a22cac5990886) (w 0x12b42ee45998ff2 0x7245b74d93839a 0x11b40bf80a09b2b 0x32c0688273005a)))) (q (q (q (w 0x5fe03587d0805b 0x2fe40a681510206 0xc3c236c8db05b6 0x544080817e97f3) (w 0x23720bfcc03029a 0x11b26cbc30f06fa 0x23cc6cb846d8a5a 0x366636988e69b2f)) (q (w 0x98c18e88ef1289 0xec41da8c4f04e2 0x1c9c0bf86e511de 0x11b4173830f11ba) (w 0x5fe6cb88f30a5a 0x2fe446e872d0701 0x23bc6cb817f11ea 0x23ca0bfc8f30a5a))) (q (q (w 0x28846cc446d8da6 0x2d4408181130fa2 0x236c16d88ef128a 0x1ca437e4a2191e6) (w 0x23cc1878a2097f3 0x5fe0bf81f711ba 0x1c7c4a2827b1439 0x28864778b1f05b6)) (q (w 0x23bc510871f1861 0x30c602387d09443 0xe026cbc6730df9 0x7dc396838186fa) (w 0x236c479830f11ba 0x2512510c8ef1442 0x2f4c0738d9b96a2 0xb6c2b488ef0e92))))) (q (q (q (q (w 0xb6c59d89aa8e93 0xc3c3a488da9677 0x7dc46e833911e6 0x288447a81eb110a) (w 0x236c5188b3a9b3b 0x7ac0fb88dd061e 0x36764798d9d1442 0x2cec46d87491461)) (q (w 0x28c62918d988e93 0x43c17d8c331679 0x2cee46d82db11de 0x2cec44283390e91) (w 0x1d2647a830f11b6 0x288647983931442 0x542412c82509e1 0x28c64798a311b3a))) (q (q (w 0x31126cfc67706ed 0x288446e8c458d22 0x36644794da191de 0x36961e5841a9b47) (w 0xc1418482e31861 0x197c30d4c31902e 0x30460238c109b4f 0xed26d4c6750d85)) (q (w 0x121c6a14dab86fa 0x368406384d70906 0x17dc2f984611b56 0x11b447385230b6e) (w 0x23746ce817f0e4e 0x23ca063ca311442 0xdf40bfc8dd061e 0x271c0a880470612)))) (q (q (q (w 0xcd45e34a21829a 0x166c2d18bb49463 0x350e26d8d98976b 0x36762b2833d1595) (w 0x23c26d0c5990bb9 0x33226d5c8eb0c66 0x1a6462583af0d6a 0x189418446b59702)) (q (w 0x1b4c47385151702 0x2ed40d58d9d11ea 0x77445181e9110a 0xc3c46e837d1a86) (w 0x31c4748a2111e6 0x23d40d58d9c9993 0x350c6648bb50e42 0x7a40ee88851146))) (q (q (w 0x2884479830f11ba 0x2212510c0c711d2 0x3132664c1e9189a 0x15742ec87f31402) (w 0x30c661881509a87 0x17643f98a011992 0x39c0a64dad8aba 0x33262ae8cc909de)) (q (w 0x228c2d18d2b11cd 0x23c4618859b03ba 0x177c25684b111c6 0x36b46648a010fe6) (w 0x239406388e90aba 0x1c841c04cc99442 0x36b62cd8cb48703 0x2ba26d7c7211701))))))) (q (q (q (q (q (q (w 0x22126d8c7f31402 0x23a46d681e9170a 0x31c66488f51862 0x30c2510ca2111ca) (w 0x2886510884703e6 0xdf451081ab1861 0x2e1653f85149443 0x1aba0bfca2102fd)) (q (w 0x30745f54a218962 0x1ac1e14c1d86a2 0xabc2588b409863 0xf2c2568ad29683) (w 0x23bc16d8d9a95a7 0x2cee0bf8b3a9993 0x168c5da84e311cd 0x36b603787d0976b))) (q (q (w 0x23d46d9c3391595 0x23bc0818bb50f2e 0x1bc0a747978392 0x2ed640b81130402) (w 0x157c3e88c330f2d 0x1e5c16d8c248f2f 0x22141c988a3176a 0x5fc46d8c5f11d2)) (q (w 0x1e5e59d80c711ca 0x177c65387831929 0x2372107c3d1041e 0x5fc46d87971882) (w 0x1e0c08b8cc88f07 0x2b2a0bfc17f11b6 0x1ecc1ea47978652 0x2bb437743d58e66)))) (q (q (q (w 0x27064e0871a95db 0x221259dc09501a5 0x1a043814bb586aa 0x5fc2928da298bf) (w 0x7a439083b09993 0x368a6dac37d06aa 0x18946d74db78a3e 0x17526dcc59b0a32)) (q (w 0x236c3678db91b62 0x14bc4d58309060a 0x23942af837d0956 0x221447488e31b6e) (w 0x31c664817f1b6a 0xcf44d588da9b6b 0x36de3f989b70dda 0x110c13e806f16b5))) (q (q (w 0xb8c0b483ad0fa2 0x2ac2278305058e 0x69c0d183090096 0x71c0d888471146) (w 0x17542ef859b0356 0x5b42b2837d1b6e 0x238c25586a111de 0x23a46da88f51992)) (q (w 0x1b244e04169818e 0x2fac66083051926 0x68c025829902b2 0x12e18488ef034e) (w 0x1c6c14cc6250a31 0x239c18286c90d9e 0x166c02588a30b46 0x2392025c30911d2))))) (q (q (q (q (w 0x236c174851f09de 0x1b4c4d586ed11ce 0x17543f98a01136e 0x23a4255817f0096) (w 0x5a444281e9018e 0x238c4798db511ea 0x147c6cc404b9992 0x12c2ae88e502d3)) (q (w 0x23d406388e902fe 0x12e1be88f31b6a 0x1e5a4e0c2e30fa1 0x15741da83af0356) (w 0x1ad417088f5057a 0x23bc1be8725060a 0x23c46d1851f11ca 0x31c474817f0096))) (q (q (w 0x1c5c3648304818f 0x166c1be817f8e4a 0x12e02588f1018e 0x31e33b82210c29) (w 0x2cd215ec63911e1 0xc3c58e46b58aa2 0xb6c61287d08f2f 0x1e5c46d81030226)) (q (w 0x12c46e88f3061e 0x2c760e48ba88f2f 0x2d6e080810d0fa1 0x13c45d4c2eb0c11) (w 0x1772664ca010ffe 0x1c5a6dac1bd0b46 0x35f446d4db78722 0x23bc3cb88f3061e)))) (q (q (q (w 0x18523cbc04b11ba 0x1d244794d7d8bf6 0x12e02588dd0f2e 0x1d26086806f0291) (w 0x1f423cbc29f185d 0x73c59a4c2f820e 0x321e1e58c869b73 0x30326ddc1ed108d)) (q (w 0x36f611a869d18a6 0x23cc1888c4111b5 0x26ee33089ba9b7f 0x37061aa858d13c5) (w 0x370e6d7829b0611 0x1f2a6e2c275075d 0x136c27f4dc78efe 0x237418988f29b93))) (q (q (w 0x21946df804b10ca 0xf7c27f404b8096 0x17460c4dbf8a4e 0x372e2bf87049833) (w 0x30ba6e6c4cd0d85 0x26e43774c2f8232 0x26e62b0866715f2 0x334619b8cd10741)) (q (w 0x1b426e7c53b09dd 0x34043ce4dd18bf6 0x13fc01a85009a03 0x2ab603a8aac9ba7) (w 0x331a6eac1c30bbd 0x3c409e4cc78aba 0x376653082f09baf 0x2c1a6edc6990e31)))))) (q (q (q (q (q (w 0x1b4c4984ddd8376 0x133429085ee9bbf 0x46c1f085069bc3 0xef431c8b369bc7) (w 0x134c2fa4de58776 0x189a6f4c7291bcf 0x37b634d8deb87fa 0x27226f7c6910e25)) (q (w 0x20446f4df18132 0x37d62dd87189be7 0x241dc4df78d2e 0x2b744104df9801e) (w 0x37f607e82f09bf7 0x8926f9cdf31251 0xd543824dff84f6 0x380e0ee814c9c03))) (q (q (w 0x3612702c081029d 0x7a449a888b0abe 0x18ba703c92d03ee 0x341436b4e098d36) (w 0x382e1ef85029a0b 0x1c0a706ca151251 0xd4c37f4e0f8b1a 0x2aba708c6810db2)) (q (w 0x940a54e138bf6 0x1452012c10d0316 0x5ba70ac5130916 0x5223b8c2f10ee2) (w 0x38660ed8e1780f6 0x386e28084670a05 0x2f3a68bcd170a01 0x6f42ec4e1d858a)))) (q (q (q (w 0x38862be85069c3f 0x1a1a711c1e30bed 0x102428b4e2588d2 0x389e119862a8813) (w 0x13c2714c1d90be5 0x502715c3bb01f2 0x39c1784e2d80ba 0x38c619982f09c5f)) (q (w 0x38ce6f286391a09 0x38d626d851d1435 0x2942583c1cd160d 0x38de26d851f0222) (w 0x1c0271cc4b7086d 0x10142194e3b8d8e 0x10142fd8e269c7b 0x38fe32f8e0e9c4f))) (q (q (w 0x1c12720ce2b1259 0x7dc2f94c1f983e 0x7041cd4e438e5a 0x391e1ef85069c8b) (w 0x17ba724c64911bd 0x137c2804e4b8b6e 0x24f40068df89c9b 0x393e14886be9bf3)) (q (w 0x382a728c2810d11 0x17ec30b4e5389be 0x395e2dd8df89cab 0x1c6272cc72d1481) (w 0x1bf272dc485090e 0x10043164e5d8d8e 0x388e2df8e229cbf 0x398615784af0d59))))) (q (q (q (q (w 0xee2731c27f0d11 0xcd41774e65820a 0x39a62718a149ccf 0x34a732c1151cc9) (w 0x1b02265c4cb012e 0x1c7468d4e6b896e 0x39b6103861a9a37 0xe6a737c3fd0869)) (q (w 0x1d41dc4e718392 0x168c2ec4e7380d2 0x39de119824a9ceb 0x144a6e4c3df1b91) (w 0xb8452c4e7989c2 0x92c12683070612 0x39ee49e88df0462 0x39f627085c10a25))) (q (q (w 0x2f9a73fc6cb0c25 0x19d43094e818db2 0x3a1616d83069d07 0xc3c1188e8791f2) (w 0x12b420c47838f06 0x1f6c0f987c11096 0x39c3c184f11222 0xeec1de8151029e)) (q (w 0x39cc46f4e89925a 0x237a745c30505c6 0x40c4a04e8d842e 0xc3c46f88f91ce6) (w 0xef4682841a9d1f 0xb8c1834d058776 0x237c1188e731d23 0x184a73dce7b1d27)))) (q (q (q (w 0x37fe36586171bfe 0x92a74ac4cd086d 0x4147294e978462 0x3a6e03581509d33) (w 0x39ec74ec63f11bd 0x24f453a844e9d3f 0x1a0c56188de9d43 0x3a3430d8b610cee)) (q (w 0x3a7474985fb1d42 0x3a4e11888de9d1b 0x6ac703836b1a29 0x345627481490612) (w 0x1b64339871d0df9 0x3a8636989469d3b 0x3a84498851f1785 0x244457e894a9787))) (q (q (w 0x15046fc837d0b12 0x54427f81ab0aa2 0x399402780490612 0x23e42cd848b1786) (w 0x136c60d85130a2a 0x2f0e75089310a3e 0x8c46fcc37d0611 0x1b5c18789111d47)) (q (w 0x383631b8e0c9d4b 0x24a41be8e8b1d11 0x1b5c3c184011222 0x37ca3c1ca011042) (w 0x381c488830f1a0a 0x29c40a6805311f2 0x39c4a5888b029e 0x36142788cc70abe))))))))) (q (q (q (q (q (q (q (q (w 0xeec28a8e0d0f06 0x3a4c53f4783925a 0x34523c1c783198f 0x39c1038245054a) (w 0x1ffc66484f10c12 0x20ac41087af1402 0xb8c47c8e731d4a 0x3a4c46f830705b6)) (q (w 0x345631b892d0776 0x2f0c3c185251252 0x3a3449c8ea11262 0x331c61b4bc3928e) (w 0x2f0c49a86d31262 0x148c6ef4cc7928e 0x331c4a38bc3126a 0x331e2bf84fe9787))) (q (q (w 0x36162bf871f139d 0xbf26f9c231060d 0x45c6cd42fd822e 0x381e16d893d1b37) (w 0x39ce0158035029d 0x3a2602380491709 0xe82745c639128d 0xc3c75282af14fa)) (q (w 0x7ac47c884b110e 0x29f60d58e0703ea 0xc3c747876311f1 0x14c53e81508ec7) (w 0x1d8c7198d05126a 0xf7c4948e8b11be 0x377a3b1c9471786 0x251c3b18a7d8a3e)))) (q (q (q (w 0x39947448dde8ec7 0x3792682c14d02a2 0x24d444584ab165a 0x34140d581f703d2) (w 0x24445e183df1252 0x251a3b1c9470ec6 0x1d8c596c51f1bbe 0x24a46f289348ec7)) (q (w 0x136c50a87c3186e 0x1b4c65e8931100a 0x251c59689390c66 0xe623b1c7630dca) (w 0xc24123836b054a 0x1ffc30482070462 0x1b5c41588210f5e 0x1b341834b2d8776))) (q (q (w 0x24a41f08a6d140e 0x190c59686371d26 0x250c5e188df128e 0xc3c4a34b2d8ec6) (w 0xb6c6cd4b2d965a 0x24445968d0591f2 0x1a47324b2d927a 0x14a40fb814d02a2)) (q (w 0x222c5db88a89b37 0x399408888f91496 0x355c4254bb7822e 0x20403d81ab1252) (w 0x2edc0a7814d00a6 0x136c2898e0d0b36 0x24d436989310a3e 0x237c1dd89471b36))))) (q (q (q (q (w 0x2952596cb2d1097 0xcd419c88f9144a 0x2442512c32909d2 0x212e5968a251096) (w 0x250c4258e491271 0x39ea3b1ce7b0ec6 0x16c472b484b8c62 0x1c7c4e7871708d2)) (q (w 0x9fc53a857f0db2 0x15fc38f8a23139e 0x1d8c4a58bc3127a 0x2cb61188308944b) (w 0x181449c4bb791be 0xca4381865f0d02 0xe3c45481bd0736 0x24f45db836b14ea))) (q (q (w 0x1ffc41587af0776 0x1b5c51289351042 0x355e3b1894b0db2 0x17642cd85131bbd) (w 0x13dc2c6888b0392 0x1fe45e18d570aa2 0x1b5c51289351052 0x13de3b1894b14fa)) (q (w 0x24f427b830f1a09 0x222e6e28a1c89ef 0xb8414d8c4b04c6 0x36bc39083050612) (w 0x24f427b891106fa 0x212c4a387631296 0x3a7c49c8d150537 0x308449a44f7928e)))) (q (q (q (w 0x24a429284010f06 0xa6c369893109ee 0xa6e74f8939128e 0x346227bc5b70e25) (w 0x9e411247638b76 0x212e1c7830a8f07 0x2eda512c21b159d 0x28047204a7d86fa)) (q (w 0x1b5c49a88210a36 0x1b4c49886391c66 0x21ac53e89110626 0x18cc36b4bb78536) (w 0x17ec50089391042 0x1914496862b1c56 0x2edc494851d0802 0x244418986d31262))) (q (q (w 0x8c414d886b14fa 0x191403c824a976f 0x8c45db8e869787 0x363c46f4bb791be) (w 0xb6c6f988de9843 0x345619a839a9a0b 0x22a43d7894b036a 0x212c415836b0e3a)) (q (w 0x143436b871b0e26 0x24e4362862d0c6e 0x31d46408c7f0c86 0x1b4c49888df0462) (w 0x21ac53e89110626 0x2edc4a186910536 0x24a2454cd0511f2 0x2edc4a188a91842)))))) (q (q (q (q (q (w 0x10ba454c6d31262 0x12ec34548f980e6 0x1fea345c723087e 0x25a40068009001e) (w 0x144c2068d749273 0x4343fd4a7d8a2e 0xb7417c4bb78202 0xad451342dd8436)) (q (w 0xd427e83f085f3 0x2ba40d88a0287e3 0x14ec21e4a278abe 0x293c47b4c2188ba) (w 0x293e07980f91112 0x281a682c0370449 0x12e46214d198bf6 0x2ace0e78ab29887))) (q (q (w 0x34ee1318adb1a75 0x355e07780ff0e85 0x18e46bac30f0dad 0x34007882e9b37) (w 0x1d126e2c8790012 0x2fb23a2c4df0216 0x326efc6c70e3e 0x2e026f2c4b50982)) (q (w 0xc6c1314e0794ea 0x1c0437e827f1c1b 0x265c0048d669c83 0x375e0d68dd69acf) (w 0x2a7a6c8c4e11b21 0x6ec2ee4e49867a 0xb0c1244e57895a 0x145a732c071042a)))) (q (q (q (w 0x1a0c30c4e7b8a46 0x346631f8d189d0f 0x3074409c6c91025 0xdf439383b117d6) (w 0x399e1028e66983b 0x36ca744c0811181 0xfcc2854db38aca 0x44e0898c2c9d17)) (q (w 0x2aea69bcd370279 0xde46c64abb8956 0x3a361e3861a9b1b 0xb6c18382311181) (w 0x86608f82189d1f 0x23026b5c51d1ad5 0xf2c3044e938c8a 0x18fc4684e9f840a))) (q (q (w 0x3a9636b88d69d43 0x37ca753c68d1c0d 0x6bc1cd4ea985b6 0x2fde11a8bf69d57) (w 0x1f32756c5fb19e1 0x24757c00d001e 0x136c28e8e0a9d63 0x3ad63488b809d67)) (q (w 0x197c75bc3290e05 0x177c3578d0d0aa2 0x3ae615784b103a2 0x3aee36886230a31) (w 0xfb275ec5fb19dd 0x1b1c28c4ebf88d2 0x15742774ec18e36 0x1d403487cc9d87))))) (q (q (q (q (w 0x3b1e248800c9d8b 0x32e2764c4ad0bbd 0xb72765c8d10cc2 0x15942ea433f867e) (w 0xbd419e88829d9b 0x230c10280e70222 0xdf45464ecf9d1e 0x18a4246840e951b)) (q (w 0x3b4e03481489da3 0xc1c03a82e30f99 0x23041188ed30292 0x162c2bc8eb09dab) (w 0xf7c2824ed791a6 0x23443198eca9db3 0x3b6e7688a069d97 0x31ee63d8d9f1635))) (q (q (w 0x399a6cfc1b71ce9 0x399e74788c3061e 0x31ea735c6971cd5 0x23444628c450e4a) (w 0x18dc73388c111aa 0x93a63dc8d30c72 0x1f341318075042a 0xb84117822b05f2)) (q (w 0x234c182830905c6 0x118c21b4e7586fa 0x17ec0408ac10c26 0x2324468852b07be) (w 0x234c31886390c66 0xb841814edd91aa 0x3f42b48a989dbf 0x3a3c4618205067a)))) (q (q (q (w 0x2bbe57782f89533 0xd544698a9103d2 0x230c18788c1118a 0xa043434ee19d1e) (w 0x14b45dc4ee388de 0x524040852e9773 0x156c65b4ee5829a 0x220c2c387009dcf)) (q (w 0xbcc17780fd0652 0x3ba674788c3040a 0x1c02775c6c70a09 0x1a646254eed8b1a) (w 0x3bc615b8bda9ddf 0x14a42bf8e3b188d 0x3bce24285f89c77 0x231400681f71c86))) (q (q (w 0x220c663833308d2 0x41436386db0f9a 0x372c38081150222 0x230c46983291c76) (w 0x38ee2bf85291d1e 0x390e08a81050f99 0x32e646886331971 0xbe277ac2e11815)) (q (w 0x1b4c46b4ef785c2 0x16bc0128eae9df3 0x2334469858703d6 0x234c75840259df2) (w 0x235c31b8e9e9d5f 0x28262fd8a089d3f 0x3ac61f180770865 0x145c52b84e11d8d))))))) (q (q (q (q (q (q (w 0x39a43e68c11142a 0x17ec20086271d62 0x1f3677c88cd11a6 0x145c27084851d5d) (w 0x3a2421a8a57142a 0x3a2677c88cd0802 0x235c758c6390dad 0x18e44158ea49d8f)) (q (w 0x307c0124ea591ae 0x144c2c381eb0b6a 0x3ba407e86c71106 0x3be44668e3b1196) (w 0x814177832905e6 0x2eb2012ce8f1186 0x6ac28b814b07e6 0x15442ea85df0b36))) (q (q (w 0x1f0c3fc86d90e02 0x233c2558ec71052 0xbbc0738329004a 0x814752874d05e6) (w 0x3a3c4618ef9119a 0x2312012c8d70c72 0xc3c5d6c8c11cea 0x235474488c9004a)) (q (w 0x307e74788c311ae 0x171c72084611d5d 0x1c4c2e08aff071a 0x1b643488eb51c0e) (w 0x38ee77c88cd11a6 0x3b844414c1f983e 0x1f744108ae91d8e 0x3a3c46188050ffe)))) (q (q (q (w 0x366c5d64e8991ae 0x2eb646b8e8f1186 0x197c3408ea70d4d 0x3b841778329143a) (w 0x280440a8ae91106 0x20ac41088270e9a 0x3a2474f88d1175a 0x38ec46a86390956)) (q (w 0x230c46b820511a6 0x232c29188cf1d1e 0x307c29288c90a3e 0x232a5d6cef9119a) (w 0xbbc5bb83291dda 0x230c46b8311040a 0x1a447034c1f9d1e 0x197c65c88d50cf6))) (q (q (w 0x2fda744c8d711a6 0x3a2456d8ea78d3a 0x1634744c6fd0e02 0x307c3cd880311a6) (w 0x3abe5d688630db2 0x13bc2a888d31d11 0x232c74788c301f2 0x200c3ce87dd1d5e)) (q (w 0x218c36c8c1f0f36 0x363c4604c1f975a 0x18cc31b88d51192 0x3a2646b8ef9119a) (w 0x3912757c67b0e09 0xdac5f388c50666 0x296c3d385b7191e 0x307c44180f105e6))))) (q (q (q (q (w 0x235c5d688630622 0x23341028e8f1186 0x2342722c6d91df2 0x38ec46a4ee19902) (w 0xbcc52d88211d8e 0x220c0788311040a 0x218c74788c3183e 0x1b5a71dc8d7175a)) (q (w 0x235c74788c30622 0x2ba467f88ca9dd3 0x39144678e3b1192 0x3c4179879d0fba) (w 0x218c1888c1f1106 0x3be44668205175a 0x2eb674788c311ae 0xbcc52d88211dd1))) (q (q (w 0x230c46b82050622 0x3a4c4644c1f9d1e 0xbcc3a68bad1d4a 0x38ee74788c3040a) (w 0x1bfc13d8ec50489 0xb8c625826305f2 0xc1c1bc83730d92 0x230446282310612)) (q (w 0x307c4318e3b061e 0x235c74788c311a6 0x231260fcbad0c62 0x235c18788c11d46) (w 0x3a7a71dce8f1186 0x147c4658ec719b2 0x18fc46488d1004a 0x38ec77c88cd0c8a)))) (q (q (q (w 0x149450a4025975a 0x235401288c0942b 0x23043048ea0804b 0xf1c77488210ffe) (w 0x220c465858d19e6 0x9443180f101f2 0x23341028c1f01ce 0x18c474788c31df2)) (q (w 0x2ba2012c8d5175a 0x3f4179879d0fba 0x307e74788c3040a 0x945d686431181) (w 0x3204460402591b2 0x1b5c7448bad91a2 0x235c74788c3061e 0x33667338a5b1042))) (q (q (w 0x1b5a71dc02511ae 0x31fc4604a47948e 0x23141be8c2b0d8a 0x390c0a74c2b9c76) (w 0x136c460808114ce 0x218c77c88cd0a3e 0x3a3c46188d70622 0x220c3fc8ecc9c77)) (q (w 0x9476781110f3a 0x6ac0298abc9c87 0x12ac721814d029e 0xfcc2cd8e3b1192) (w 0x3b7428f85150a26 0x30ac46a86e509b6 0xc4443188c1004a 0x233474788c311ae)))))) (q (q (q (q (q (w 0x2fac5774e3b9df2 0x220c0f48c3b17f6 0x218c71d88cb1532 0xc3c18888c1118a) (w 0x9474788c311a6 0x28244604aef91ae 0x38ee31888c91877 0x208476586d71d8e)) (q (w 0x23343cd8a5b1006 0x9461588d51df2 0xc0a721c8d715de 0x230411883af1dee) (w 0xbbc462832906fa 0x8144698e431cce 0x2bbc0128e8f1186 0x18e455a4aef91ae))) (q (q (w 0x3b5c4648cf30956 0x34641f984070802 0x2ad646b8ef9119a 0x390e77c8c371199) (w 0x366c31887cd1191 0x200c4108ecb0dae 0xc3c733879b14b6 0x30ac46a8e8f1186)) (q (w 0x2f9a3e6c8d7004a 0x1f344628e430d8e 0x2bbc4678ef9119a 0x144431283028f9b) (w 0xdf436386c90e32 0x3be446685b717ce 0x38ea721caef119e 0x208476586d71b36)))) (q (q (q (w 0x399c3cd8a5b1006 0x218c1888e43118a 0x230c77c88cd0f9a 0x9461588d51d1e) (w 0x18e4523402591ae 0x232c464831116ee 0x148c28d852110c6 0x235457788cf004a)) (q (w 0x235c77c88cd1856 0x2352012ce8f1186 0x1b5c31c86371dc2 0x1c7446c479b91ae) (w 0x18e446a802518f6 0x2eb446a47cd91ae 0x291e46b86390c6e 0x1c744628e6711b1))) (q (q (w 0x1e6c415874d0e4a 0x2bbe01288d71182 0x1ffc46c8ab51d95 0x232c41487c31042) (w 0x3c444180e716ee 0x1e6c415874d05e6 0x230c10288d71182 0x2ad646a88cf1d1e)) (q (w 0x14c3078611049d 0x28bc20f8cb9054a 0x383c0e783c70cbe 0x163436c88c519e6) (w 0x20843ff8ab50e42 0x205441487f90f86 0x39c1778329104e 0x3be44668b771196))))) (q (q (q (q (w 0x1d3417980f11106 0x94460879b1056 0x3a3c461820511ae 0x2bbc46788d50956) (w 0x2ddc465851b148e 0x23043cd882b0e9a 0x3a3c4618ef9119a 0x291e39080248c1f)) (q (w 0x3ae442281e71c2d 0x291c46286d91182 0x1fe440a82f301ce 0x20a441388830e9a) (w 0x18e47638c1f1056 0x230c46b820511aa 0x1c7446788631d1e 0x147c46580250a46))) (q (q (w 0x3be4466860f10c6 0xbcc0738ed4908b 0x1d341028e8f1186 0x218c46b86d71056) (w 0x20843cd42058356 0x8143e688c114b6 0x1c9466c88c4840b 0x8142ef84ab11aa)) (q (w 0x2364467855d11ae 0x1e6c4604205804a 0x211410287f51046 0x218c28f85231196) (w 0x81677c88cd0c1e 0x18c47448c3b11a1 0x2ddc52d88210dae 0x149428e88631196)))) (q (q (q (w 0x3be446682051192 0x81674788c311ae 0x8141878a471189 0x183e74788c311ae) (w 0x8ac11e8beb0759 0x234c73a837d0612 0x2a6444181e91182 0x147c465860f11b2)) (q (w 0xc3c4628ef9119a 0x235c102831110c6 0x29fa102ce8f1186 0x1c2c596460f8462) (w 0x3be4466860f0a26 0x964608205004a 0x3942102c29b10d5 0x119c1f8429b88de))) (q (q (w 0x1e6e715820487e3 0x3ad23e6c7211c21 0x14746e448458e3a 0x21ae2958e9890c7) (w 0x2382441c5251cd1 0x194c61048c18a4e 0x231631f8a089187 0xea2446c5771119)) (q (w 0x18d454343a98a4e 0xd9636c83649193 0x360a465c56719a9 0x112c34548cd8372) (w 0x233e002893e8d17 0x2aa2468c71f18d9 0x147469848d38392 0x235e0f48c1c91ab)))))))) (q (q (q (q (q (q (q (w 0x233a46cc2ad154d 0xe346de48cf80da 0x23cc03f885c91c3 0x23cc0368948927f) (w 0x291e1098ce29413 0x2a1e2a9855b0879 0x1c1454ccee30315 0x2aa610682f2954f)) (q (w 0x2ad61e58ad109d9 0x2afa1eac02507a9 0x1c8c6f34ad18e3e 0x2dde234870495df) (w 0x2a1a5d6c4cf0bf1 0x9458584f11aae 0x17d42668532983b 0x19845764c1f8be6))) (q (q (w 0x26343f44c218956 0x30ae36c86d08fd3 0x30ee26685270bdd 0x49a636c0691ced) (w 0x35a2093c00b000a 0x108c2804c7b823e 0x335663d85051973 0x13b266cc4e10a31)) (q (w 0x116c2764d318ab2 0x116e4db8a010ace 0x35a629481f702a5 0x256a10cc2db0431) (w 0x360e628898f0c6e 0x1c6a6dec69d0c59 0x1f842854dc98d3a 0x379e36989868fc3)))) (q (q (q (w 0x25f2708c6d312e1 0x22026a3c8931a8e 0x21020e3c843038e 0x71e0e381b10376) (w 0x18bc5efc65917bd 0x12c4256895a9c57 0x390e77985f29c77 0x1462722c5870e05)) (q (w 0x16142fa4e518b6e 0xdec1844e67898e 0x39d61c18bec9cd3 0x3622606c2311819) (w 0x9f47064d898396 0x28ac0c18185053a 0x12428b427d8346 0x38362008be2853b))) (q (q (w 0x2247cc3e111f1 0x332a73bc4c9097a 0x1a0437e4e898e3e 0x1b2c2824e8f9266) (w 0x4bc0da81409d27 0x177422985d89d33 0x1cce01287329d3f 0x1d0a39bc0250e6d)) (q (w 0x9439c4743804a 0x1cfe012873e8e73 0x1e3a3c6c0250f19 0x943c4478f804a) (w 0x1cf6012873c8f13 0x9523c2c0250f09 0x940014255804a 0x1dce01287728007))))) (q (q (q (q (w 0x355a074c02501d1 0x126c3b94025804a 0x3a8608487d09aaf 0x3a9643e851f12f5) (w 0x2522542c0691509 0x1f9a75ac101021a 0x284c1774ec58f6a 0x254470989729427)) (q (w 0x3af631e8ebc9c27 0xaae25982ab0ee5 0x2bd2763c9c3060d 0x18a2765c30d01f2) (w 0x3b362fd82310c7e 0x2682767c0db0a9d 0x3b5e4ae8ed58956 0x3b7613d826f0d79))) (q (q (w 0x3b8603087330ea1 0x542774c4ab0d59 0x3bb6556894900d2 0x3c004800d1079) (w 0xfd420c4ef39306 0x7246aa4ef78936 0x3be60f683b29aab 0x2dda77dc4e30a25)) (q (w 0x3bbc6d7446788ce 0x934014824696ef 0x3bf636486fc9ddf 0x3bfe0d981bf1101) (w 0x3c06140827f0315 0x15aa781c6cf0609 0x26fa2b5c7870fc6 0x26fe17782f10042)))) (q (q (q (w 0x3c1612b825d06bd 0x3c1e119840d0c55 0x1f2a552c5251549 0x2b8a784c5a10b3a) (w 0x2b8e18483050456 0x37f2785ca750e35 0x157470f4dfd8666 0x3c3e08f85049e1b)) (q (w 0x308a3cfc79f1055 0x1242074f1199de 0x196c32c8c7c9e27 0x3c5e31d86289e2b) (w 0x3c66314804f0c4d 0x1e9278dc23d11dd 0x2d3417d86d101be 0x21e278ec65b0cba))) (q (q (w 0x8c44774f1f821e 0x195c32e86fe9e43 0x19a633487729e47 0x3c8a6b4c1151ad1) (w 0x97c4cf8be90e42 0x197426d86d097d3 0x3c9616d8f238cb6 0x2dca590cb210605)) (q (w 0x2c825b9c65d0cb2 0x2c8647782310622 0x3c9e4cf8e0f1135 0x3c4632c865b1e21) (w 0xdf4790cf210611 0x185468286129e53 0x3cae08681489a0b 0x189a796ca4d0f49)))))) (q (q (q (q (q (w 0x196c32c862f1e36 0x190432282d49e37 0x3cbe794825f04b6 0xf02798c105029d) (w 0x17d2799c03501b6 0x4440a44f358b02 0x216444d887900f6 0x6ac0e881c9039e)) (q (w 0x3cde4778f291242 0x316e1878c5b1ae9 0x266c79182db1212 0x8c44bb86290c62) (w 0xdac1c788b90b46 0x196c32c865d0e36 0x23bc7948921054a 0x23ba791c9831e6e))) (q (q (w 0x31f632d865918fa 0x20a46cd8ea91211 0x38ac1f984190f86 0x26344cb83cb0956) (w 0x190c11e89591336 0x31f43188f2f0c7e 0x98412d8f2312d2 0x23bc79489210cb6)) (q (w 0xb6c17e4c7d9306 0xc4c484896910f2 0x2adc1cf8d9b168a 0x1ff43fa87af1046) (w 0xe3c45c81bd0bba 0x12ac7948921054a 0x1c6c71583f306d6 0x98432c865d04b6)))) (q (q (q (w 0x8f41208c7d0cb6 0x265c4cd863f131a 0x3cbc4ac88ef0c86 0x3c7c44d423d9306) (w 0x23bc11e8f148483 0x267c722889a847b 0x374a130c3350666 0x144a17ec57f09b6)) (q (w 0xca4130498d94fe 0x366c07c88210e8e 0x24244b48879061e 0x263416d851b0a46) (w 0x248432b865d1be6 0x2564118823d1e52 0x190c4cb899b1e5e 0x266c61188ef1e2a))) (q (q (w 0x986369899a847b 0x3c7e2068c7d92ee 0x21e472281cf1305 0xccc0a8899f1136) (w 0xe640d58329066a 0x366c41587af073e 0xb6c1b58909061e 0x266c4cb8c070612)) (q (w 0x8c478a82430c86 0x3c7c207850d0a1e 0xa9432b844b0cba 0x8f44778f291242) (w 0x3cbc78a423d92b2 0x8f64778f1b047a 0xca419983351e4d 0x1c6a287c6570cba))))) (q (q (q (q (w 0x16dc38d4c078b96 0xc0a722c6590cba 0x197427b4f1b85b6 0xcc43c744f78cb2) (w 0xcdc3b94f1f8656 0x3c8e0e7839e866f 0x1ba2120c1c90481 0x16fc38d45598ab2)) (q (w 0x3cbe1c78bec9e4f 0x203a79bc04f0a29 0x73c120480f8f1e 0x3ce66b187f28483) (w 0x175279dc20705ed 0x1d1a79cc3cb1e72 0x3cfe1868f3d81f2 0x1dca7a0c1110299))) (q (q (w 0xe82332c6650cc6 0x3e45a44b7996f2 0x3d1619482f09e87 0x9b6304826d0c09) (w 0x265c47786431e29 0x137c1718b9e9e8f 0xf2467485de973f 0x1cdc3c94ce98946)) (q (w 0x3d26159805b00ae 0xa5dec5211779 0x133c2f84cfb99f6 0x226c1aa8e0e9e97) (w 0x19740e781c31242 0xe3c7934f4d8cae 0x1b4c60389769e4f 0x19746a981b71172)))) (q (q (q (w 0x1d0a603c99b0cb2 0x1baa7a7c12b0262 0x180c1774f51865e 0x3c563188f149ea7) (w 0x23ba7aac36b1c89 0x1c7c27b4f579e2a 0x267c4c1826112ee 0x196432e8f269eb3)) (q (w 0x25dc7aa89829e4f 0x28ec78e4f5584c2 0xcd44848f5b85b6 0x20ac3d7839b0652) (w 0x22e418981b50dae 0x19745f38f271242 0x3d644c188ef10f2 0x3d5c13089771336))) (q (q (w 0x19147884f559eaa 0x3d7615683989e23 0x196c32c863119dd 0x1ab413586a68cb7) (w 0x12ac788895899df 0x36bc49081cf0bba 0x196436b88290ff2 0x266c7aa8f4711de)) (q (w 0x2c847ab836b10f2 0xdac4cf88791336 0x2dce3908b729643 0x17641cd85511d6d) (w 0x3d5432b865d039e 0x1ebc590899f10f2 0x195e41487f91056 0x195c4908b73133d))))))) (q (q (q (q (q (q (w 0x248232bc99b0dae 0x195c1898b2196e6 0x21e44cd899f1eae 0x7b45338b088caf) (w 0x256442c851d00fe 0x126425584b11136 0x2c260db85dd1b3a 0x136c79288b91212)) (q (w 0x25a43988c7d0b96 0xdac603871b0e2a 0x112c12f86590cba 0x174447786a1047a) (w 0x20a43fc86570dca 0x266c7aa88790dae 0xdf44904b739e8e 0x301e6a98c07039e))) (q (q (w 0x22e268ac1cf1a29 0xdf438d85cb1612 0x3c944848d151242 0x31f4603896909b6) (w 0x97c32c865d16e6 0x195c477823d0896 0x20a43fc882b0f5e 0x266c7aa88790dae)) (q (w 0x196c611425f9e8e 0x2dc2225c63912b2 0xca478e465b8aca 0x6dc2ae8acb1613) (w 0x3c9451d88b912d2 0xb6c13089770ec2 0xc4c18889211212 0x3d5432b8f5704be)))) (q (q (q (w 0x97e47788791336 0x226a32bc45d0d4d 0x23bc7ad835b1946 0x156c2ef4b7190f2) (w 0xcac154877296e7 0xe7c2d28c078662 0x373c1b588b90736 0x242407c871b071e)) (q (w 0x194432c865d16e2 0x1ebc12f859b127a 0x3b9c4108a011056 0x1b5c41487f9039e) (w 0x2c847a3899b10f2 0x25da5b8c99f1eb2 0x2dc44b482611e4a 0x143c59c839a9847))) (q (q (w 0x97c2cd86590cba 0x1b5c41587af1642 0x242443c8f4d1336 0x3d645b889691846) (w 0x2fa44844b21933e 0x266c18983111242 0x112c5904b3990f2 0x112e7a3899b1672)) (q (w 0x2c860da8f271171 0x2f9a59cc98310f2 0x11ec20c4b718cba 0x2ce45b8892097d3) (w 0x2fa259cc98318fa 0x2c241cd4b7188ee 0x28ec36b882b0f5e 0x2ce44cd88ef05b6))))) (q (q (q (q (w 0x1c9c4908e4506d6 0x28ee4c18c7d09ee 0xe6a584cd0b1335 0x248419a8b091642) (w 0x13dc722872706d6 0x260c63e8a3b1212 0x1cc227bc44b10f2 0x1974389871b06fa)) (q (w 0x97c2cd86a10cb2 0x112c27b85d10dca 0x1974661444b9e8e 0x3c5422544f78cb2) (w 0x13dc490444b91de 0x266c43c844b0626 0x69a12fc25f0b36 0x161c700444b9762))) (q (q (w 0x46c5cc44f78e5a 0x16dc307851290f3 0x25dc12f852311de 0xbba307c98304c2) (w 0x12b442c498384ce 0x193435d4a3b8bba 0x2c8603a8f2a9613 0x2a1a254c5610951)) (q (w 0x19442ec85dd093e 0x1e9259cc60f127a 0x2164023806f193e 0x9040a488b91136) (w 0x6ac0de81c903a2 0x1b5a120c60f04be 0x37cc025494d929a 0xc1c1b58241129a)))) (q (q (q (w 0x25dc4cd82db1356 0xdac790424184c2 0x2ec608a814e9733 0x22e442c8e2f1c31) (w 0x20ac0de81d10e9a 0xc3c3078d75129a 0x23bc5f4c25f1336 0x248412089091732)) (q (w 0x2e6601583ec8483 0x902611c5251c09 0x2162120c8ef1d46 0x97c0d581d1154a) (w 0x3aa44774aa58c1e 0x912651c90918fb 0x1a411e822f15d6 0x4043d28aeb84be))) (q (q (w 0x330e12f80e7021a 0x1d34199889b061e 0x24844cd8d751056 0x233425087729b9f) (w 0x154c45c88591c03 0x177474f81d303ce 0x204552814b0bb2 0x97c49e86510a4a)) (q (w 0xb8c6f9414b8c1e 0x265a3d2c7a50ca3 0x6ac59c82290c92 0x8bc5428025048a) (w 0xec0348ed315d6 0x8f449e825b0f4a 0x266c490830f05ce 0x79c51d402584be)))))) (q (q (q (q (q (w 0x8f6307825f0356 0x97c01280750291 0x373c0a58959047a 0xcc4187826112ee) (w 0x1ebc199889b0656 0x20a43fc882b0e9a 0x90428789691aea 0x23bc490899b1946)) (q (w 0x7a47a040259e52 0x196432e871a8297 0x177a11ec0250b36 0x62c0e884ad0aa2) (w 0x1d403d809f10b2 0x97c222825b0292 0xabc4cb42418c1e 0xdac4cf839f0e3a))) (q (q (w 0x35642ef823d0aba 0x6ac0f38859095a 0x183c012859b04be 0xdac7698f2c847b) (w 0x90403a832917d2 0x308c4ac823d0292 0x9844bb825f1986 0x1d343d7830f11de)) (q (w 0x35d441487f91056 0x248463e89091336 0x9063a68dfc847b 0x24241878d751056) (w 0x248411e889b18fa 0x8f64778ea31336 0x96e26d851f0a25 0x25dc12f823d12d2)))) (q (q (q (w 0x3c54012859b04c2 0x3fc39c402591de 0x11fc23b86ac847b 0x9862df8e8884bf) (w 0x2202222c71f191d 0x161c673450f9096 0x1f9c2b6460f8e52 0x10ec2b646598f6a)) (q (w 0x19763ab80608adb 0x2a1a3abc5bf15dd 0x1cb464847a59e9e 0x307c55347b5869e) (w 0x1f9e0f8872d0b0e 0x1f4242cc6a71329 0xd543f3489b8446 0x34841a88c5c8fcf))) (q (q (w 0x133c004809e9173 0x19fc36d8533096a 0x17d40c585f30502 0x161c27b83550e02) (w 0xa0601281f10e5a 0x3d3c1ea83f50879 0xef61de81310256 0x82e198820b05ed)) (q (w 0x30fa1eac2611159 0x133421648ef804a 0x43c53849098c82 0xcb619686ea821f) (w 0xc12490c2370c55 0x341a49ec02506ee 0x11f435349598c82 0x294028496988ea))))) (q (q (q (q (w 0x18ec3488c5492ef 0x266e0128a74932f 0x267e4a98587111d 0x28ee33986470c35) (w 0x1e2253ac32f05dd 0x15b2552c36d06de 0xca479d456d8872 0x2afc18d8a3695d7)) (q (w 0x303c51d827718ba 0x62a51bc0250db2 0xbc3c14a3b8136 0x2ce61be8cb48f07) (w 0x1c7c48d4be9923a 0x1a4478b4c0f8e42 0xdf438b4c1f8bf6 0x30fe36286129847))) (q (q (w 0x184a63ec69d15a1 0x1a041124c918c76 0x32462fd8c909947 0x98a1bbc02506ed) (w 0x941ba4263804a 0x113e012844e86eb 0x2cf256dc02515b5 0x945604b3d804a)) (q (w 0xd2e012834a9583 0x2fea5f5c02517d5 0x9452c4bfb804a 0x312e0128c4a94b3) (w 0x3182562c0251589 0x944a24c61804a 0x31ce0128c72928b 0x2f5a004c0250011)))) (q (q (q (w 0x946494bd7804a 0x36012800c9927 0x24aa007c025001d 0x94699492b804a) (w 0x330e0128d1a996b 0x3522673c0251a79 0x946224d1b804a 0xe060128380988b)) (q (w 0x347a5fec02517f9 0x9446b4d1f804a 0x34860128e4091af 0xbe2699c0251c0d) (w 0x946f242f9804a 0x34ee0128d3a9a7b 0x9f26a4c0251ced 0x94571427d804a))) (q (q (w 0x35660128f0a95c7 0x2dda593c025164d 0x244364025804a 0x11bc780868696ef) (w 0x1b640c58d1d0e06 0xb6c6064dcf86b6 0x381603f842e9bcb 0x341a703c6450859)) (q (w 0xfc42f74e198c86 0xfc632684cd1d2a 0xb0417c8b011de9 0x75c1c18cc1056a) (w 0x3c0068b769c5f 0xedc160837696ef 0x19dc30a43b78762 0x19dc30d4e41842e)))))))))) (q (q (q (q (q (q (w 0x1c5a722c649042e 0x39de1c789ff0d92 0x1f4262ec99b18b9 0xed2744c009001e) (w 0xd0c74ac37705f2 0x1c8475bc3b706a6 0x3182785c1f71da7 0xe446ed4d7b9af6)) (q (w 0x3c464cd87169bb7 0x395278ac3350ddd 0xcc43c64e558c7e 0xce44424f178656) (w 0xfc629683f09e3b 0x219a51bc71d146d 0x2c36586885f01fa 0x1c626e4c3911b91))) (q (q (w 0x76c4204f218d1a 0x79c421484183a6 0x1c12420c8411102 0x294c4424f2595b6) (w 0x3c9e117830294a7 0x86c343899b0882 0x347458f87030426 0xb6c1ad8ae115ca)) (q (w 0xe446094ae18db2 0x86c72a4ae584c6 0x266c59e8a3e9827 0x14b40a74a3f871a) (w 0xd4474a4f298102 0x1c9c74ac3b70682 0x3d0605480c89e5b 0x3d1e38f8adb13d5)))) (q (q (q (w 0x5027a6c3cd09e1 0xe346904f4f80aa 0x3d5e36c87171eab 0x43441e4f598e3e) (w 0xb14131483d8202 0x5641314f5b8572 0x2b6c0c58185012a 0x3d861b787729ebf)) (q (w 0x2222796c1f11e59 0x98a7b1c1f703d6 0x3ca21c2c38b070a 0x2b8a1c5c08107e2) (w 0xfc61be83af0582 0x323c5c084910b9d 0x2b8e4cd8ae28b9f 0x3c927b2c67b139d))) (q (q (w 0x3d92792c6b30d32 0x84c58f4f658e3a 0x3c00680109ecf 0x191421b4f698012) (w 0x9f60ab827c9ed7 0x1b027b6c4630861 0x3d1a360c4cd0c9a 0xb041da4f6f98fa)) (q (w 0x2b6a7b8c72706fa 0x17ec511862b045a 0x273a7b9c5870c7e 0x3dd638f85871e02) (w 0x190c34882c50d75 0x3dbe2c38f6e9eef 0x281a744c00d1d11 0x3dee6f98f798d9a))))) (q (q (q (q (w 0xf3420d4f7d8c8a 0x3dfe3228a06879b 0xcfc32582f9049d 0x3dc3a1433f8436) (w 0x3dfc3f74f8181da 0x18fc1254f7f878a 0x12ec2fa4f838466 0x2ff63978bfc8977)) (q (w 0x3e161c2873b04c5 0x30fa7bdc6431ef5 0x30fe6cb86490ce6 0x3bbe7778229048d) (w 0x1062536ca6d1ef9 0xa043f3445388a6 0x1f9e0f48e948503 0x5327bacf7515c5))) (q (q (w 0x3b443154f7d83be 0x227c079887c9da3 0x3e265f9862a9f0f 0x266a7c5cb3f0d59) (w 0x36341a54f8d84e2 0xb6c5a888ee9f1f 0x3e3e16d8f8e96a3 0x24327c8cf130499)) (q (w 0x2d827c9c6d31d52 0x1a543144f95842e 0x3e662ba88fa9f2f 0x3e6e25e84c911f5) (w 0x23ea764c1d11d91 0x171447d4f9d8b7a 0x3e863948d969f3f 0x31625b0cb6104c5)))) (q (q (q (w 0x305c5b04c59855e 0x93c1478ac505ba 0x20432582dd8496 0x7b41d64b618436) (w 0x3e0e6088f82982f 0x3c227d1cb3d0601 0x1ebc40d4fa58e72 0xb7610d82dc9f4f)) (q (w 0x185c30a80351d7d 0x3ea601d873e9d7f 0x3a62334c6670cd1 0x6c2784fab8ede) (w 0x3ebe34b88fa9f5b 0x23ec2e6869f0e35 0x50234fc6cf168e 0xfb45604d3f9a7e))) (q (q (w 0x3ece14f8ada9f63 0x2b4274ac1f11d29 0x1a6c47d4fb58d36 0x3e662c28f989f6f) (w 0x3ee633a83db0c35 0x3eee2d885bb11f5 0x3e427cfc5cd1f3d 0xb844e1848d1eb6)) (q (w 0x3dee1188df31ef6 0x277c04081eb02a1 0x3c524efc95d0ba2 0x31342b487dd1072) (w 0x3e418682f09f23 0x18141e589df10fa 0x20ec41a874d1002 0x198419a86d3178e)))))) (q (q (w 0x19847c98f91113e 0x1c8c400c6d31342 0x277e36989a51322 0x369e5c683c71b4d) (w 0xc227c8c1cb10b9 0x3ef61188ecd0e12 0x315c12449df93be 0x6d45c94c57842e)) (q (w 0x168c7864fbf825e 0x1fcc11889fb117a 0x31ca7e0c3cb1ac6 0x3f044ae8fc38102) (w 0x21f41c987311322 0x261c7c989a5162a 0x1cc464086d313be 0x4efc9df0726)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25994340227052891329839108),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(18,1139543209829449917),(22,66800826099900788803485832),(37,1376313),(99,8892375604550803300525),(116,168797668150216573936684183442075429158916),(135,139100368904345),(137,1031423832416788613),(147,954862087519248519),(165,972894630453682329),(175,9224371956933029240979),(180,977398228403298425),(185,837758051981418645),(191,132506050896062),(227,711654512695975969),(258,548888),(261,93091014645394101443600404),(263,263407994123715282749315435502526718220154641978753055),(264,1315106069726666756),(268,117110136447109),(286,119989023840511190087385094),(288,15975263209538684624925),(298,1806001728584532012),(301,122060220833945),(303,13577312602189103489072),(304,16980385951),(305,12483674284),(310,107605171312670934074556420),(318,549711874266461908909560070291),(320,5132006769844830188327060477509780),(324,86441664311034065799340054),(332,1076482371162357927),(333,138554573168781),(334,999917878961578119),(341,1248986025796747394734326425294449235749904430),(350,1080956277666685001),(364,72544109330912000043253896),(366,9335097462316812542088),(380,106115355779241),(382,9335065929974877429893),(401,124258908332187),(402,1711436585461260333),(406,1711436585125814331),(411,20771337592410081520240230993746149422),(413,37782510945686460198985759),(415,8449514115399096279176),(421,106115557138606),(432,9298023808193998979227),(433,1135012671898681500),(434,1130509071734243476),(436,309519165702374326594508857369),(442,106115691282591),(443,12953575596),(447,972883633055670408),(448,16980123808),(450,12819202207),(453,633898146307475211743122497689),(465,626473225600981800705675730997),(468,9335065928324669931654),(475,1153027620096778400),(476,80273342496835),(478,17614299407966004495187798652459606020),(479,108311694327940),(480,109411205955716),(481,116008275722372),(482,124804368744580),(486,99135754514013029111234565),(487,99135754586070623149162501),(489,14315051745353585434628),(490,1139534414205222942),(491,11953940565911115702276),(502,954875284611965060),(503,1067478469435760772),(504,140750441906345),(508,1468220762757849094),(516,999917878962151559),(519,963883583378350214),(532,72544146368541726703468748),(542,15053020595190753755202),(544,112709740839044),(546,139103322226878),(547,113809252466820),(549,67102983902946036691493008),(550,120406322233476),(551,1556652),(553,99135754550044025355288644),(557,229256563695693),(563,1153060606586691772),(566,1376343),(596,12987070831176427241489),(601,2271892346101135253292025345753104),(605,77380144799411771899764896),(607,72845418376549429549342860),(613,72845344589573134576918664),(627,981902380739747986),(635,1139540463197888669),(647,801732003606282268),(671,12986944727088527310875),(684,1711436585126027349),(693,2150173130585465956269840052797468),(694,12839492374438441771036),(714,1135030266232471708),(716,3088737),(726,262472003637517751443241058334),(743,77380587516763741875585182),(767,106692315812000538479468600),(775,76473450434678256271859860),(808,1384595),(811,111225344864159682288812109),(812,2515281263158786803703400460992540),(813,12987070831177568067609),(814,15089760920264280948740),(818,2292182188181463838263381710028846),(820,2535581007852476998544656895000622),(821,13134644787616005333065),(822,1711436584655921197),(823,13429734148748914294828),(824,307042983687519092713074475052),(835,1080994217999302828),(836,1135039063399170220),(837,9298244508218461790415),(839,201218077605934),(847,5071147156192430542642417214136440),(858,8153897781426227773460),(864,77380144857960215047700649),(874,26643202134),(881,124259512541371),(921,1751936540138848260),(922,8191210140627843129491),(923,1769950938648330244),(924,1787965337157812228),(925,8191210155471317229725),(926,1751958533056086060),(927,1823994134176776196),(928,3318039),(929,1842008532686258180),(930,117110136324243),(931,1878034033720860692),(932,720662262310903941),(933,3514653),(934,3547445),(935,232759024105024499357919133704),(938,3318025),(939,8892344074401180016785),(941,3350799),(942,3547409),(944,12953493663),(945,1153060609002840271),(948,3449113),(950,3514649),(951,3547417),(952,227799103182078234648912281620),(953,262470492037476332793191841836),(954,3547421),(955,3383583),(956,3547423),(958,3219749),(959,3252517),(961,98967322140813),(962,1769972931565568044),(963,14352044320389790793794),(964,1783483730447679532),(965,14499618272979467206722),(966,1819512527466643500),(967,1842030525603495980),(970,3350833),(971,16040476847),(972,3121461),(973,186922681524277),(975,1697887849401319444),(977,1801474489457164318),(978,17614238568164834107961725334996574212),(983,3547457),(984,3187015),(986,76472970819353782246613160),(988,3318087),(991,3023177),(992,3481929),(993,3514697),(995,3318109),(996,14942340130748496445506),(997,14610298737421724516418),(998,139103590424749),(999,80273342496875),(1000,92368775725188),(1001,122060220833993),(1003,12580972226334580670496),(1004,12886270016),(1006,3514709),(1008,1589822351347335190),(1011,1153027618821611673),(1012,1026940575633997924),(1015,900800198816596040),(1016,29319845709414272392757277),(1020,3514721),(1021,954843394345042004),(1023,3416421),(1024,4868335428975807356037447356686401),(1025,3481957),(1027,139104396099806),(1029,2271899778577775274351287710793772),(1030,981897982156210240),(1031,1652879341253935148),(1033,1153059506269577376),(1034,3481969),(1035,118757994471557),(1038,1134987379439861884),(1039,1080944183911415920),(1041,3449209),(1042,3984965149813551693844),(1046,963850593599782998),(1047,684627416702812184),(1048,229256563884092),(1049,2531609),(1054,8264848494286016135264),(1056,725163654659670032),(1058,16980517054),(1061,11946737823),(1062,657604719426961424),(1068,111230030337156604477898832),(1073,1031445275377049801),(1077,1031441426146336915),(1078,810728206269186100),(1084,8449599696438547423365),(1089,118210990121107),(1091,810733703222796349),(1093,9445872482560639467693),(1094,77380587593325485431103688),(1101,8449424029661579591814),(1108,14563614787),(1109,711649014467035166),(1116,77380144785885028085391517),(1120,8892362091552025682056),(1121,15053034108739421585474),(1122,125908511432873),(1123,1134992872366907445),(1124,111225787599526599590420497),(1125,1878069770868924493),(1126,11806208971939372064785),(1127,1026931228040044679),(1128,76473413554725100480798930),(1129,4612122903329531953181),(1130,118211795820679),(1131,123708011421849),(1132,37783101241484723672686624),(1136,17181450415),(1143,1482924),(1148,65289853509024612403519621),(1149,119860593524856),(1156,8892344072204908544196),(1161,77380144857964065217847501),(1168,127558517047431),(1173,123710025072775),(1175,9445872513899875238061),(1177,77380587633869427754893516),(1179,633901773527709959895014596805),(1180,981901280825409620),(1181,633901773527669425848832401556),(1182,12953469100),(1183,110510113488912),(1184,1031423831812767891),(1186,1458348),(1188,80273342496888),(1190,36573843258877928788131872),(1196,132504641650854),(1204,13577312604388730724423),(1211,7305658338148032249991),(1217,11363464596172608774189),(1222,122060287959206),(1227,16175112390),(1229,1564844),(1231,9335047906772287815708),(1235,626473226449950868908974514229),(1236,2892057),(1237,1556661),(1238,4612194980716792684617),(1239,12618009843414641926169),(1240,11363577188362517651481),(1241,972895731106570438),(1242,3383639),(1243,3416445),(1244,37783101264009320020279328),(1245,1589839395522650204),(1246,4612172460519766851616),(1247,6247229765882061451791678893604870),(1248,98417566072964),(1249,130857454428326),(1250,140753462083795),(1251,959359089875525766),(1252,544759509646406076895413289100),(1253,1130524467246309524),(1254,77380587570808037050065044),(1255,140754468831452),(1256,123709488226505),(1257,7969952822025367224453),(1258,7969952822025367494789),(1259,11363464596172608610329),(1260,11363487114170745462809),(1261,1013428674085724296),(1262,977347095474798616),(1263,77682781830418591558312001),(1264,977347096280104984),(1265,139102986444988),(1266,725145517147291678),(1267,123709958054101),(1268,15973728443),(1269,140754468700348),(1270,139102986444981),(1271,12581116359116990316576),(1272,7969804135060090552350),(1273,1932097572764778528),(1274,1445708813008764960),(1275,141304223694912),(1276,141295566651456),(1277,1360031),(1278,1384607),(1279,1458335),(1280,3416405),(1281,1535780805556273184),(1282,8707894651363880632489),(1283,127558517047465),(1284,905303798645293176),(1285,1044959372793946278),(1286,1017897084441395224),(1287,2892097),(1288,240188780329896536974230421536),(1289,1445688469493293092),(1290,118211594494105),(1291,3449173),(1292,1589803657569148948),(1293,9335025395928628043977),(1294,140754468831420),(1295,999917878962102407),(1296,111225344855152483302244369),(1297,139103322210492),(1298,125906229469332),(1299,3579091735397427044381),(1300,8117540287063462060180),(1301,8191070527389791625358),(1302,1139548159443697773),(1303,500954135271504611083693451522241779335200),(1304,14020088508101866037301),(1305,118761685827743),(1306,9445872508951536042172),(1307,9335137994716210602180),(1308,132507191689388),(1309,66498484090646673965162644),(1310,968384434159108228),(1311,860287045972762772),(1312,9445872513898734166197),(1313,1153027619291398303),(1314,1153027619291390105),(1315,1139516820744937641),(1316,1581234),(1317,106114214781063),(1318,1556627),(1319,5192923331760687188994212902412309),(1320,9335025395928627650708),(1321,756693258352181276),(1322,12617949332),(1323,8560262140434176327816),(1324,105015844151461),(1325,3416373),(1326,9445872508949925167261),(1327,1265544484398473236),(1328,2793781),(1329,77380144799408473029337248),(1330,3837377677627759034388),(1331,972895731106521223),(1332,7969952819276588228755),(1333,8855464059666629992472),(1334,13490266244),(1335,130857454583977),(1336,139100368904340),(1337,12752117929),(1338,11363757331797856657444),(1339,229253879201812),(1340,29319845709414273399390228),(1341,7895931627206777421888),(1342,122060287959172),(1343,1728678),(1344,9335052421375286984858),(1345,139103322153148),(1346,1044931881915850887),(1347,123314344747336099095494722),(1348,9445872513899069612189),(1349,8855482096058593575048),(1350,1153054008711389344),(1351,703187724824897537175839735820),(1352,9445872482559699689625),(1353,1715904447135522836),(1354,562996686424023069),(1355,4612122898381125427225),(1356,594282856124500891624589729940),(1357,37782326334113491791937556),(1358,14020088508101866258492),(1359,1711436584387575837),(1360,7969952819276588228756),(1361,19647258430257288647540756),(1362,14610298723676822274079),(1363,5192923328738667914020240177209492),(1364,11363649243757330726917),(1365,1715904447135522852),(1366,7969754636151019479173),(1367,8560320698775009566884),(1368,1017933926738911410),(1369,711652310518341665),(1370,31435797966661148203360264),(1371,3449161),(1372,257520848090832965900827885576),(1373,279805884528888644087987830792),(1374,257520848090832965900962103304),(1375,140754468847838),(1376,76171182117838041390874820),(1377,76171182140357687318487176),(1378,139100905971886),(1379,8560320698775009263749),(1380,229256563753020),(1381,4612122919274463854624),(1382,4612122918174146920480),(1383,12148048020),(1384,139104194666718),(1385,30528956027997586175819793),(1386,1139531116677685405),(1387,9335097462319832735940),(1388,9335097462319832735908),(1389,139100905914525),(1390,229254349103172),(1391,137454121795771),(1392,1139531664151879837),(1393,1409193),(1394,8191192132826470539399),(1395,1139534965237235890),(1396,1531277205324603421),(1397,11364045620448124641300),(1398,37782916796576829731733536),(1399,8892344075504718184593),(1400,8412616123095850721344),(1401,19647332235249631598247968),(1402,19647332235249631598215188),(1403,1531274456545533977),(1404,12987016787981905764384),(1405,633898146676441616215547707565),(1406,37782510954696408232796192),(1407,9445818464106941382829),(1408,16845750444),(1409,176480005750844),(1410,37782916652441848634540064),(1411,12987016787982039588881),(1412,77380144857966262361653417),(1413,1531279404817883209),(1414,810733705034899477),(1415,37782326446708430479990809),(1416,563009333223923732),(1417,563000536660934676),(1418,4612122914324849532953),(1419,8855464086055177527368),(1420,4612100385330992422932),(1421,1153054011597127849),(1422,3579051200252807127069),(1423,12617949348),(1424,761196308493181061),(1425,4612100396326712680473),(1426,58035080926042198874169369),(1427,102266125492391),(1428,66497856896837421320347788),(1429,125906699329709),(1430,1556649),(1431,1080956276055875657),(1432,1044961022799282245),(1433,229254349103124),(1434,3579091739247865233428),(1435,99136086640987943144570948),(1436,16980361409),(1437,62870636653085369849487496),(1438,103915996954781),(1439,3023201),(1440,279807093712985204192258031633),(1441,279804977834523939713378205728),(1442,99136086627470547662479430),(1443,990912328638914717),(1444,1531279404348022804),(1445,8560320698774472466596),(1446,103366241173637),(1447,7379454324941129851014),(1448,1482900),(1449,11363577186163292930073),(1450,2695449),(1451,2109568691251464602314677927706632),(1452,900799097895395409),(1453,756691059329900678),(1454,756683907134595081),(1455,240188175866946180767973277704),(1456,9335083936124767641753),(1457,186930197864468),(1458,864776896871931929),(1459,154487558414356),(1460,154487088513044),(1461,15347983836291233349664),(1462,1531277205324406804),(1463,12986944728738130296861),(1464,12101532538946816909380),(1465,12986944723789992796192),(1466,27808430049848174638710804),(1467,981897982156111924),(1468,160950341060645181805954236424),(1469,11843061914494528831508),(1470,160950945523554989120541605908),(1471,1126004373065261210),(1472,140754468847806),(1473,472918787079029052231194509337),(1474,118761685827750),(1475,37783101264017566357487648),(1476,137454927200415),(1477,84626873647068671813681157),(1478,1711436585125814325),(1479,66497856775239681491239059),(1480,62870636653085369849487502),(1481,18135953568264067204956180),(1482,29319919505397767626555414),(1483,84626873647068671813795859),(1484,954875284611965065),(1485,990909030104334357),(1486,137454121820307),(1487,117108659953811),(1488,1927573629621936148),(1489,39881383643390443131807643919503704200),(1490,1445708812874547232),(1491,4868332964281059952614886513688712),(1492,107598235323370277720989717),(1493,8191075032088595030158),(1494,77379554481080115246923921),(1495,37782510954696408232853535),(1496,972894627769155717),(1497,186926976696405),(1498,1139516821281767452),(1499,7822126636516986896468),(1500,8301940149613870915732),(1501,96718234826099057001496593),(1502,68010194889103605864071327),(1503,96718677547953527026221088),(1504,160950341060645181805954252820),(1505,905316444975431813),(1506,96718677547953526690521113),(1507,1711436585461653564),(1508,4612172464368527114300),(1509,562996686692458525),(1510,68725181423645),(1511,9445818464106941358256),(1512,113260906135695),(1513,1531292598487195668),(1514,1531292598487195673),(1515,1153027620096704657),(1516,99136086640974748803276808),(1517,62870636662092569238446216),(1518,127558718374054),(1519,16040542380),(1520,633897844481704544924962390160),(1521,1013430327178879174),(1522,118761685827731),(1523,137454054727873),(1524,1139536064949289024),(1525,106115557081245),(1526,1153058958661370015),(1527,27808429941757935089778696),(1528,102767107283366575700705300),(1529,13356122247),(1530,66497856833789775383339156),(1531,130857454837935),(1532,9335178533710866424028),(1533,1153027619291398301),(1534,1085491218207735965),(1535,77379554481080115515695264),(1536,77380587521266241387438240),(1537,7969898751339095335045),(1538,1153058959198265522),(1539,18777495598732707710884520403325591601),(1540,12752142511),(1541,75564874335441879278280861),(1542,12953469097),(1543,141304223498304),(1544,127558516547719),(1545,125907236200617),(1546,7969952822025031950489),(1547,7121298999746992775313),(1548,99136086640974748669124625),(1549,968391031027835033),(1550,462801633332184016474497205829285567700998),(1551,16175112358),(1552,309519165702428384634585186336),(1553,140754267390145),(1554,1458311),(1555,8191210148874247463057),(1556,62871559003799854343397511),(1557,139103389237426),(1558,1031423832416747653),(1559,815243902068105350),(1560,7785431306752970793092),(1561,1482927),(1562,8560262142083443261575),(1563,123709555400914),(1564,137453853196399),(1565,77380144799411771899814089),(1566,8855464075059792781364),(1567,77380587593330983257538729),(1568,1581237),(1569,71939277553794800009076881),(1570,16174817457),(1571,9335065929974743187604),(1572,9445863491304303337649),(1573,139101174472878),(1574,1531292598487392285),(1575,1135011022027219100),(1576,1026930674324349033),(1577,140753461821619),(1578,130857454837958),(1579,70126147164342885991891080),(1580,2535581005434108737882547497992209),(1581,36573843258877928318304288),(1582,140753663410348),(1583,9335178527112722612397),(1584,1153043562075881631),(1585,125355601207437),(1586,8412670170691841892436),(1587,9298240002412830990441),(1588,8855464092651978825812),(1589,42540427933789595742189732397735125202),(1590,1044928033289609351),(1591,8412616116501197168692),(1592,9298185943824139755625),(1593,16174620808),(1594,132503165018278),(1595,1878069771674361916),(1596,1661896989560578108),(1597,959376134184804486),(1598,139103322226863),(1599,16175087785),(1600,16175112361),(1601,106389641527147772022104089),(1602,15385147569556574478372),(1603,102762421323924269040902169),(1604,99136086640987943144554504),(1605,1603372184033337412),(1606,118211594469471),(1607,140754468716734),(1608,132506990715076),(1609,106115355779217),(1610,123314603042287727034376258),(1611,111225344864159682825683021),(1612,138003206561990),(1613,12986944727639021322271),(1614,968371786755506323),(1615,968373436358566035),(1616,869296994543140880),(1617,76473302878739515617616004),(1618,1531277205727518788),(1619,12986944727088862855199),(1620,84627943571735746252578835),(1621,1004420928229703800),(1622,139102650900639),(1623,65289669037080275546341511),(1624,972895731106570441),(1625,62871559003799854209179781),(1626,139104395968693),(1627,12987016787981905797152),(1628,66498779337646440900501652),(1629,13134644792564009181252),(1630,13135216812939207835715),(1631,12987070831176964505632),(1632,106115489988768),(1633,1139543211775533215),(1634,515043811359123902082040602744),(1635,9335065929974743187652),(1636,126034354072502719222325301),(1637,140754468716703),(1638,139104395968702),(1639,208915598762076),(1640,940931148534558564588303261728),(1641,1711436584052072507),(1642,66498779337646440900370566),(1643,1004420927289032734),(1644,122060489285830),(1645,3088665),(1646,1135029716073283614),(1647,1153054011328954544),(1648,1153060608667033781),(1649,139101174407332),(1650,140750441906352),(1651,132506050896044),(1652,881519697280694527320983674912),(1653,154489504727096),(1654,140753663410366),(1655,13577312605488242360365),(1656,132506319511753),(1657,990910129817288852),(1658,108312969494662),(1659,96718677547955176494858271),(1660,99135754568056224505602065),(1661,56494056015493839417948360825565659140),(1662,9298285036216658690238),(1663,14430150857),(1664,11400340056725499592724),(1665,76170185763930494244798588),(1666,71335183677961894102401192),(1667,132506722025638),(1668,8117535783463230546077),(1669,176479737282616),(1670,36573843258876829008003104),(1671,13134824933800324931652),(1672,122060287959219),(1673,96716463898127886784397343),(1674,792319407653467451461200158745),(1675,623989487689483388551901184148),(1676,15369552041),(1677,8412697195593711812805),(1678,139104395952316),(1679,8043748802220925706372),(1680,9445872513898734149806),(1681,8560262138234951237713),(1682,132506722255023),(1683,981902380337037398),(1684,4219251282054889266484086431613062),(1685,132506051076297),(1686,130857119236286),(1687,118761685950662),(1688,1531292598890307652),(1689,140754468847788),(1690,122060220833990),(1691,160950945671164970507236982804),(1692,1139532215585316984),(1693,9335115471767049961629),(1694,1013429776953188487),(1695,2109568691251464602314677927723016),(1696,1603338648726937645),(1697,37782510954692559136620573),(1698,1085487370991116408),(1699,623986463087002093054058790944),(1700,1013429776952729733),(1701,37782916652445147639250976),(1702,1004420927825969182),(1703,111225787599528250737033264),(1704,1126021966526472382),(1705,12987070831177568526368),(1706,12987070831177568362525),(1707,17614238560735380151456110419145769004),(1708,137454927200428),(1709,122060220809287),(1710,240188780329855988082560630792),(1711,1044957173770666150),(1712,118761685926023),(1713,1878069770600489028),(1714,959366236432547868),(1715,1080983771162443888),(1716,8301994206003068993669),(1717,968391031363379333),(1718,70125667467947571359654023),(1719,1945608371512672288),(1720,8560262142083443769477),(1721,7969952822025031950483),(1722,1693419987324641333),(1723,1153060609002741965),(1724,72845455265533977341075596),(1725,9445858998152183775391),(1726,129757943210148),(1727,53198639737299335484866695),(1728,871608923411475773052359835680),(1729,1080989268317249641),(1730,139104060448981),(1731,7674638256168252850309),(1732,96716463916146683206115345),(1733,12986944721041146249247),(1734,106114818891945),(1735,132505581199529),(1736,120411020517574),(1737,12986944728737324933137),(1738,12986944728738130567197),(1739,9445872513900143747292),(1740,14362673273),(1741,13872496541111801094197),(1742,4612122919271846379549),(1743,12986944727638752878617),(1744,1697910392141512736),(1745,1753256),(1746,99135754586077220420763656),(1747,940904556003774102237438550069),(1748,77380144830940816776732848),(1749,1080989266169765993),(1750,6198795139783477764230),(1751,139104194404542),(1752,1589824000480419869),(1753,4612122919272651685917),(1754,12986944724889504325663),(1755,1153058958459920543),(1756,29319919527918514206875668),(1757,869287097865052176),(1758,127556637810854),(1759,8449622216635707965641),(1760,139102516682909),(1761,139101174481071),(1762,981897982155882520),(1763,10810269458237556883522),(1764,137453853073567),(1765,9445872506202488479932),(1766,77380144848956865694474416),(1767,76472970796814341418229908),(1768,137454323122354),(1769,990910679573217413),(1770,12986944727638283100185),(1771,84626873647068122326442006),(1772,1535760462040702996),(1773,1153054010657595551),(1774,12987016787982039638033),(1775,1139534414944387231),(1776,77380144799411771899830473),(1777,8117540287063193264261),(1778,12953493673),(1779,15033172055),(1780,76473450434700800018350225),(1781,1071984269831299273),(1782,127558517121225),(1783,140754267545822),(1784,4462669916623847844076646281920645),(1785,1458345),(1786,1153052361591742654),(1787,1153054010859184318),(1788,1581222),(1789,207264116547652),(1790,11363577191111296720925),(1791,70126147096801536703266948),(1792,29231214818158094310440266906184670021275999264785),(1793,972883633055670420),(1794,65289669010057028514947217),(1795,7969930299079227113641),(1796,124258707095718),(1797,8449581680390569533588),(1798,1013430327178879177),(1799,9335178530960543547549),(1800,123159664599136),(1801,70125593703468927116034120),(1802,118761685926095),(1803,761196308224704657),(1804,132504440086694),(1805,972894631594926228),(1806,77380144857964063606808745),(1807,12986944728738600329247),(1808,8302007727800557535380),(1809,9445746394416664535185),(1810,1080994217999245484),(1811,1044961021121601671),(1812,77379554490089514531545245),(1813,1017922379920539814),(1814,84627500849877976820662289),(1815,869298093518217373),(1816,11363487114170745462804),(1817,4464621025926817800248),(1818,1139528917520589001),(1819,1139528917520195737),(1820,72846340893922941463986312),(1821,1080973868241920017),(1822,8560262138234817020039),(1823,9335178518314481852525),(1824,8892375604550803234985),(1825,9445746396616225054880),(1826,1085493417432424617),(1827,8449599696438547783828),(1828,1711436584387518493),(1829,9445746396616225120464),(1830,990910679572709523),(1831,77380144857966262831538351),(1832,123709488251078),(1833,8449581680389965119635),(1834,125907236102308),(1835,12986944728737324982289),(1836,9335178524913699397813),(1837,140751515803838),(1838,1153060608667254995),(1839,1071984269093052582),(1840,111225344864159680946511889),(1841,1135039063399170237),(1842,8560068465856640852101),(1843,77380144799411770892746909),(1844,12953370783),(1845,9445818460806728720560),(1846,1062977070777794597),(1847,8560262142083846447240),(1848,96717644530288698296041501),(1849,118760477499525),(1850,1153058958661394591),(1851,17181687967),(1852,122060489294039),(1853,1013431976379072665),(1854,14698610903),(1855,1062977070777917636),(1856,139103322169537),(1857,8892375604550803497156),(1858,1482918),(1859,8449626711987856973988),(1860,119860593524904),(1861,1540340480276619286),(1862,1062977070777532485),(1863,77380587633869427217891501),(1864,1360019),(1865,1022438075987951764),(1866,1153045212618367133),(1867,127554691563656),(1868,84628017399257631876653064),(1869,972888031169290375),(1870,139104396026076),(1871,1585320401457225760),(1872,7859069666459330330756),(1873,1581225),(1874,977398225181523992),(1875,15571132591),(1876,1482921),(1877,96716463925156082222358557),(1878,132506520838345),(1879,9445872508950931800237),(1880,1693419987928686648),(1881,1031442526463664276),(1882,707149264137011320),(1883,1153060605781156000),(1884,500954135271504590834185972977202096439313),(1885,9224448519225938165938),(1886,130857253396681),(1887,70126147164364328548991125),(1888,1071978771534889150),(1889,1531292599292960788),(1890,12876304794493026664514),(1891,15973810342),(1892,12986944727637813633041),(1893,25692072022796618007052313),(1894,15973785769),(1895,75566055071195379098886291),(1896,8560307181378184986758),(1897,139101174309024),(1898,1080929887776809033),(1899,1080973869785555025),(1900,8449599694789079015572),(1901,70126036429850091613110406),(1902,8892402627796626940069),(1903,12752216230),(1904,21763099804354644795244548),(1905,131957302001805),(1906,67707742059738821945401492),(1907,12987016787981436035104),(1908,111225344864159682557190192),(1909,1130524467044843668),(1910,65288229979349151573491832),(1911,70126110063690805182537894),(1912,62870599741582824055120008),(1913,1008926177124515936),(1914,9224227824150619873437),(1915,99135754568063921825587268),(1916,77378373754336014173970577),(1917,122060287959187),(1918,1153060608667254963),(1919,711654505246302225),(1920,8744747577974843482260),(1921,1728702),(1922,864795044384989340),(1923,1044959372793684103),(1924,119687567288493311217205314),(1925,1139534413736255641),(1926,106390084249006641368277023),(1927,8117526774614708363397),(1928,140754267390124),(1929,963883583378350217),(1930,14020088505352482988085),(1931,14905446628856040955950),(1932,130857454813319),(1933,12752167078),(1934,756690507694350397),(1935,15089914069593136472110),(1936,140752388079727),(1937,96717644530288698027540505),(1938,77380587593336480815784093),(1939,104465551401095),(1940,1013420428419604628),(1941,720662262310830213),(1942,123708011520157),(1943,140754267414687),(1944,972894627769245832),(1945,896324638145159302),(1946,77379554490085665703985309),(1947,972895731106242695),(1948,309515538777382077359308013641),(1949,11363937476332707291156),(1950,15384967396431199903769),(1951,15384967399180247408665),(1952,53199193144132843315757192),(1953,12544240880419003080729),(1954,1387212592837468180),(1955,1139534415548235933),(1956,18610672720312785016853349397329739785),(1957,68010268698602296885641361),(1958,1531270607449260037),(1959,84626873552489231146950663),(1960,1711436585125765173),(1961,93091309955436014677196853),(1962,1153060609606779071),(1963,140754468716764),(1964,139103322226908),(1965,132503634845865),(1966,96718234826099057001693229),(1967,626464157218668824716580651153),(1968,17614096554156082120668585983861948447),(1969,1013398437112578076),(1970,139104395952301),(1971,103366241132713),(1972,981897982155915292),(1973,7969930299079092674696),(1974,71637415024765417651994760),(1975,139103322226845),(1976,1013416030641660064),(1977,9335083949320048025757),(1978,9335065904132662730900),(1979,1153054011597103273),(1980,127556637843625),(1981,1085495067908047017),(1982,1013428674085724308),(1983,7305671841799350550600),(1984,15089819494548301324294),(1985,8560320698772056473735),(1986,8191138089630942093469),(1987,702645112807268373),(1988,1044959370310631559),(1989,13023910283276955811888),(1990,12819341489),(1991,106115557138601),(1992,648584321401364505),(1993,11342110772),(1994,9335097462319832473769),(1995,1085495068713148582),(1996,1013431426018943096),(1997,1013429776952729720),(1998,8302039255746660786296),(1999,122609238007928),(2000,9335178533710396661980),(2001,815247201072816276),(2002,2150175607069896720337864199553028),(2003,3023169),(2004,1824032070549258244),(2005,130869429999517197809164296),(2006,1531270603892400133),(2007,1085498916467212408),(2008,5111761501465225093730987721425028),(2009,1139542110183596189),(2010,139103322226895),(2011,131406270922872),(2012,8892375604549394178212),(2013,123710025072760),(2014,17248854185),(2015,215421214094086425119954247700),(2017,132504641413273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710617,get4 s2710617 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710617 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37cc18487091385 0x168c70f4fc18462 0x2fce5f983c09c3f 0x3a5a530ca611bf9) (w 0x38bc44f4fc58c7e 0x38be4d28329067a 0x1bb2175c2eb0c0d 0x13bc3ee88391c5e)) (q (w 0x24940ee8ee501ce 0x13a428485d110fa 0x2492717c9a50aba 0x277e4ef86d31d46) (w 0x3f1e0e684b10bbd 0x2ba42af81c31405 0x3f2e2df8e769f93 0x1a47e6c6511291))) (q (q (w 0x1b4c6398fcf80ea 0x3f3c10b8fc498e7 0x1b4c57188011322 0x261c49289a518e6) (w 0x2006369887d0da6 0x2a9239dc3890e75 0x157419d4fc58e72 0xcec4fe88bc8677)) (q (w 0x1b4c4d289251002 0xabc5bc433b9f26 0x2174400c1cb00ba 0x23ec26384c91342) (w 0x17e42f98e430b66 0x2de609b84110a66 0x3cf609e8f3d0ecd 0x3efa5bcc1d916f1)))) (q (q (q (w 0x1b7c7974fbf861a 0x257425a84c111f6 0x16fc0ec8b790bea 0x15a444f8fbf117a) (w 0x13a44c38b230aa2 0x269419a89df0a12 0x249419d830d01f2 0xcec58a8f930da6)) (q (w 0x1b4c4d28f93124a 0x2de63f3889e8677 0x217457484ad13dd 0x6ac0f481f3113e) (w 0x227c1948bca93df 0x2f2e4d28e95076e 0x3a5643e898703ee 0x22f42d18a2716f1))) (q (q (w 0x3a5443e83931c5e 0xcec36989df1f26 0x38be26385f896f3 0x33b61c185bf19d9) (w 0x21742b4805d17dd 0x6ac0f881f9113e 0x33b445e812f151a 0x290a546c0f90da6)) (q (w 0xef420e4ced859e 0x22429f813b156a 0x1742568cf90116 0x217419e817102de) (w 0x6ac0eb81e1113e 0x1f7c3ba876f19da 0x28043f987db0f82 0x261c2ae80f909de))))) (q (q (q (q (w 0x2263698f93151a 0x26bc5f784150bad 0x22f409785a3036e 0x28044da87f30112) (w 0x261c2ae84ef0faa 0x3e4c07c86d3151a 0xb3c34886c08113 0xef626186c28117)) (q (w 0x2b8c0d4827f1f3e 0x5541d78c4f0166 0x227c19e816f1496 0x33b40d581d703c2) (w 0x1f7c3ba82e70706 0x157407c84ef1cd6 0xb3c4d2808b130e 0x14c69141558c9a))) (q (q (w 0x26bc5f785d707e6 0x22f409785a3036e 0x28044da87f302aa 0x14c42ae84ef0faa) (w 0x2574326808b130e 0x277c28484e90112 0x4dc19d86d3134a 0x2267c98b7901f2)) (q (w 0x277c7c981e51795 0x23ea045c6d30676 0x81c74b41558b62 0x257417a81a98c8a) (w 0x2fbc3a6805300ba 0x31342b4833d0fbe 0x7c40fc889f10ba 0x22f40978bcb0356)))) (q (q (q (w 0x1b4c4d289df0116 0x3e4c5bc80f90676 0xb340f08a428117 0x367c7e388bd10ba) (w 0x15742778a010fe6 0x2244d0808b130e 0x3e4c19d8b7901f2 0x22636989a513be)) (q (w 0x4f2045c2e11819 0x4bc5c941e5836a 0x105652d8dfc8677 0x60a29fc5bf1c51) (w 0x2c847e646c182b6 0x22438f89868fb7 0xfdc60e49df8da6 0x280455b8ef7168a))) (q (q (w 0x12ac6da87f30fea 0x22f44fc871d1342 0x2243728f9313fa 0x1b4c4ae83cb128e) (w 0x3ef44c849df93be 0x1ab24efc6d313be 0x19147e04a438962 0x2a36157839e9497)) (q (w 0x192c7134ab583a2 0x277e52589de96f3 0x842525c7bf0d4d 0x2f2e17882f30662) (w 0x2fbe16182b704c5 0x12c40e889f51569 0x2aa47738fa4983b 0x1f7c500874d0fe6)))))) (q (q (q (q (q (w 0x13bc1e887a4989b 0xaa435743d189e2 0x33b615683a0989f 0x1fcc55487a50bb1) (w 0xf443ef8a010e9a 0x1e960e7830d01f2 0xfcc24c8e0712b9 0x142c2ee83c70796)) (q (w 0x28044da87fd09e2 0x4f43b387650ede 0x4dc28485d10a62 0x313c3c6453189d2) (w 0x13c439f832b0c06 0x82c55482f116a6 0x1fdc3a68a01102a 0x127c2ee87fd0fe6))) (q (q (w 0x73c18680f90f4a 0x3a2a3d2c1310256 0x4f43b28d19136a 0x313e07c830d039e) (w 0x227c2c3859b1eb1 0x261c0448f9301fa 0x190c7bd4d238da6 0xe2c714c5091c4f)) (q (w 0x227a1c5c59b0bfa 0x3f2c45e81af1ede 0x166c4ef86d30112 0x13bc2a88d209d2b) (w 0x3bde647838d0db2 0x5427bdc2310489 0x9ec06987050bd2 0x1ec7bd827704f2)))) (q (q (q (w 0xa94157885d03ea 0x3bdc3ef87af073a 0x266c7b7889f0666 0x268474a8c8f06d6) (w 0x277c0448f930716 0x1b4c4c3859b10fa 0x160c47d438b9a46 0x1a6c7ab85e98ae6)) (q (w 0x2492691cad10da6 0x261c1c5887d1e16 0x22f21c5c6d30112 0xe2c74ac5a31996) (w 0x1b4c4ef80890b36 0x227c0f58f748717 0x2247c980e701fa 0x3bde369898710fa))) (q (q (w 0x261c04489df1a45 0x3bf46f94d238da6 0x20961e588250cbe 0x3daa0d4c1a914c9) (w 0x20426081a9078e 0x160c412895d13c2 0x348c2dd85b111f6 0x261c77b89df0112)) (q (w 0x23ea0d4c6d310fa 0x2d044d048258d0a 0x3bb2532c5510cbe 0x1f6c08088cf0a5e) (w 0x14242748ee50a5f 0x17442fe82e70da6 0x28861578a209683 0x1bfc63a8a651a41))))) (q (q (q (q (w 0x37cc184825706ba 0x79c42e823115c6 0x1b4c7c98b410356 0x1bfe04486d913be) (w 0x2ba42af81c91405 0x3e4c36986ff113e 0x30341f98f788dff 0x26d44ae850b0c8a)) (q (w 0x2ba42af87d513de 0x24943f38ed3113e 0x277c0448f930dfe 0x6a41c586d310fa) (w 0x17440738ee48a17 0x257237fc4e90a12 0x23ec56986971612 0xb1452e85510af6))) (q (q (w 0x1f561ae8f650cf6 0xabc25882e91421 0x227c3ea89a1183a 0x2b8c1328aa501fa) (w 0x217445e81330e72 0x1bfc0d581e703a6 0x3bc07e80ff113e 0x1b4c4a380891f26)) (q (w 0x19ec7bb413393be 0x289c297889e8dff 0x13a477289fd117a 0x1b4c7c982e70a12) (w 0x2b8a297c5d10bfa 0x277c04486ff8dfe 0x154432f89ce8fab 0x280440a84ef0d5e)))) (q (q (q (w 0x12c42ee87f30fee 0x227c0f3885d055e 0x26844fe88bd144e 0x4cc3ea852f0356) (w 0x277c0448f930da6 0x12c437f89a08267 0x217450087f30bae 0x6ac0f98ae90abe)) (q (w 0x1b4c3f38eb7113e 0x6a42858133124a 0x277c0448f930716 0x3d1a099c6d310fa) (w 0x1a6c76641a98b0e 0x15cc2c188fb0717 0x1b6457186810dfa 0x4cc4c886d3130e))) (q (q (w 0x142e369808913be 0x1b643808db715b5 0x175e2cd8e948a5f 0x142c36989df0112) (w 0x27be1ae8ae28fab 0x1a042bd899b0b9d 0x1b644f78a1d0e02 0x289c44f45cf93fa)) (q (w 0x14244fe88bd0b9e 0x26444ef80891f26 0x142c2e886d30266 0x19fc7cf41338faa) (w 0x142e36c852f0dfa 0x1b4c4c382610111 0xbc41948a228a5f 0x6d409e876714b6))))))) (q (q (q (q (q (q (w 0x14bc45e85cf825e 0xc3407c80890b0e 0x1b4c4c38f930266 0x4bc52f8dd68fab) (w 0x227c199852f117a 0xc3407c86d30faa 0x14c2297cf930266 0x1e944d047d5839e)) (q (w 0x163c3ea89cf0cf2 0x224665859b1f3e 0xc3407c89df128e 0x1b4c2978f930266) (w 0x332c2cd8fc88f4b 0x277c04487a5113e 0x4cc369852f1f26 0x4bc2d185308f4b))) (q (q (w 0x14bc0e787a5117a 0x3e4c099830d01f2 0x166c66547a58da6 0x1ad428589908fab) (w 0x142e0e780f90faa 0x1ad609785a3189d 0x1f542858fc9113d 0x264429786b5117a)) (q (w 0x277c04486d30f4a 0x312a099cf930266 0xdf41f887150d3a 0x4cc492850b8db2) (w 0x22604486d313be 0x1072297c377075d 0x129432c47a5895a 0x79609781e48cb3)))) (q (q (q (w 0x17723eacadb0e01 0xdda4efc6a7167e 0x27be38b87cd8f9a 0x323a501c35513c5) (w 0x299636c87150922 0x28741d8827506ed 0x1a4c3164a919522 0x211433d899a95a7)) (q (w 0x89613b822495d3 0x23ea057c0af04c5 0x1dc7954b098a82 0x184c6518616967f) (w 0x264431a89a09683 0xf8c1118616981b 0x313e17c824c983b 0x328e4c2863312fd))) (q (q (w 0x3952691c69d0c51 0x2fda6dbc3e3043a 0xfc44794295852a 0x3bb609788bc9da7) (w 0x312c1a983771b85 0x27de4fb8ed31b87 0x1fba769ca4706ed 0x3bde0078009001a)) (q (w 0x3bba4fbc6d313ed 0x1d3479d4eef8456 0x20ce41982f69e17 0x2032569c3fd15a5) (w 0x348a795c5730b06 0x2b5a593c263164e 0x1b4c4924ad787b6 0x98a4fbc9f71a47))))) (q (q (q (q (w 0x9c435d4f3b8cf6 0x3d1e3488d330cf6 0x37aa5edc2bf17b5 0x3bd41314deb8d26) (w 0x36e607c8db89deb 0x2b6c1ae86991a65 0x1a5c58487169ed7 0x19ec33c8d331336)) (q (w 0x1c7436c8a1d0e02 0x2c267cf8cca8cf7 0x332e68282770c29 0x2b6a7bac1c11129) (w 0x34ca7bbcd330d3a 0xd747bb4d338d3a 0x1a041c28ef49ef3 0x163c37e4ef58e06))) (q (q (w 0x118c4994f7b8cfe 0x3e4e18d835e9267 0x1c12499c9330df9 0x3e9656d82630d0a) (w 0x103a7dec2a91e2d 0x584193492b9256 0x98c4cd88fb05c2 0x2b6c38186810cfe)) (q (w 0x2e227dfc6d91d4e 0x23ec7cf8fc18d36 0x3f2e36c857b0b1e 0x10ba7e6c261130d) (w 0x23ec26084370c3a 0x323c5328b810b62 0x161c5d64fcf8e3e 0x6e44f0889f10ba)))) (q (q (q (w 0x25740d581b5035e 0x27d41d049e1930e 0x3c2c3ef49f583a2 0x154437b84ef0c2a) (w 0x1c5c5328154975b 0x1bf4782867f1a42 0x55638f86d91446 0xc9c071854b09cd)) (q (w 0x2eda071c2e115be 0x148470643278222 0x288e2e08cd88a97 0xbf2089c2db0225) (w 0x191c7dc42fd8a36 0x2b4e3208ad2976f 0x39d23b1c71f0ec5 0x147c7984e0d8e4e))) (q (q (w 0x1d5e0f187569ceb 0x330a6f5c6411bd5 0x7c45fe4cc38b96 0x3c1638e8f6a97fb) (w 0x3c9268ac30d1a29 0x194c3344f0b8e3a 0x199632986648cd3 0xfc245cc3831171)) (q (w 0x1b2434f43f18e42 0x9f6080827c8d3f 0x1a7a45cc7251171 0x2b6c77a469f8722) (w 0x323c63e8d209deb 0x1c1436e8f3a9e4b 0x98a798cadb0e02 0x3bd436286dd1f2a)))))) (q (q (q (q (q (w 0x72c02e81429e77 0x1c747a3867a9ed7 0x27dc4cc81330c62 0x1c0413f8f768cf7) (w 0x154444f8f478dfa 0x27dc2eb8db91f92 0x31341e84f778db2 0xf462d0812b0262)) (q (w 0x37b45a38825164d 0x3f2c36686cf05c2 0x3f2c412c7031096 0x8c409986d90c62) (w 0xccc44f83291332 0x14c44c84c4d93ee 0xc3435a812f0b46 0x313445e4531839e))) (q (q (w 0x227a626c9f70a62 0x36e47e48551104a 0x22f436c81330c62 0x27dc4cc82310a62) (w 0xc341e88f3c904b 0x1b3459343d1839e 0x227c1a4835d1096 0x18c41e88fc9104a)) (q (w 0x14c445e89470266 0xf464fb89990462 0x2c747df82e30a1d 0x1a941fe83c1175a) (w 0x34646db8b790bf6 0x8c41e889911546 0x4cc7bb81cf0c62 0x27dc2988999061a)))) (q (q (q (w 0x261c33d89a1189a 0x15442e743d190fa 0x22f44f0812f16ea 0x27dc186871f1f9a) (w 0x23cc1e885d10822 0xc2a1e8c90d10fa 0x16cc7ce450f8d92 0x227c7e58f3a8a63)) (q (w 0x12ac4c88b1d1d4e 0x18c442289a10c6a 0x27dc099890d071e 0x257447989871332) (w 0x5522e7c26107a2 0x1ad475389870352 0x28042a88b491322 0x7940da876716ea))) (q (q (w 0xe4c2e788bd025e 0x23cc0998631061a 0xf444ae899913ee 0x23ca0aac90d10fa) (w 0x376c79843d193fa 0x23cc7e181548b9f 0x19ee47985091c4e 0x227c3ed81e705b1)) (q (w 0x289c46782310102 0x19ec4d0863512ba 0x18c40aa890d0726 0x26644fb88f30266) (w 0xf4445e89870b46 0x1a6c7df42d98bfa 0x2cd444f85511d9a 0x6f416c8991144e))))) (q (q (q (q (w 0x22f448689870b46 0x23cc099863107a2 0x389a16cc99913ee 0xdc7e743d19f86) (w 0x934137899b0452 0x18c42fe82311d2e 0x2b8c10b8e968cf7 0x204296867b1322)) (q (w 0x3e54571467b8c62 0x257431a89910bf6 0x18c41e889a10cf6 0x23cc0aa813305b2) (w 0x4ce4fb89990a12 0x5561c28c271f09 0xb6626084b50011 0x304c16e8ad91731))) (q (q (w 0x310a16ec5fb0436 0x4f21e8c5cd0d36 0x2b147b3467b8382 0x8c4181838d1336) (w 0x23cc09986b585b6 0x1a3e407868e8267 0x18c431a82dd1321 0x56c0d142dd8822)) (q (w 0x203e07988848fb7 0x20960e481cf10bd 0x38c467cc0904c5 0x2ad2071c99b0bf6) (w 0x27860e884b1174a 0x21f2407c80f10c9 0x23cc09980f91f86 0x2a2a4fec90d12ba)))) (q (q (q (w 0x13a42848ee503ce 0x18c44fb839301ce 0x3f444f89990112 0x4cc07c887d0102) (w 0x25744fe890d11e6 0xab4154878e93ef 0x23cc35a89f693fb 0x23cc2088e288d6b)) (q (w 0xb8407149f78d6a 0x227c36c8b270692 0x13a4284890d01fa 0x26442fd8f950266) (w 0x1ad44fb89a10c6a 0x266447980890c62 0x1ad44fb89a105ba 0x2664479808909d2))) (q (q (w 0x7ac5dc8e2681c7 0x38c07e889f0a12 0x3e443e80e711e6 0x16ec49543498266) (w 0x1c7c7b78f731ef6 0x268431a89910db2 0x7ac5dc895d0692 0x3f407c889f10fa)) (q (w 0x4cc0738509121a 0x38c4cc88f30112 0x4cc0738a708693 0x31cc47946b58692) (w 0x24ae09986b51f0e 0x268416e8f2912b9 0xd2435a8f871256 0x39c274808901c6)))))))) (q (q (q (q (q (q (q (w 0x2264cc88f30266 0x38e471863711d5 0xfb2099c2bd11c5 0x22215ec42108be) (w 0x1b3418240898da6 0xd2638e86fe85bb 0xfb67ad8afb164d 0x4f2210c31310cd)) (q (w 0x241e246b599b6 0x1c0237fc00d001e 0xb84593492b8d8a 0x266c18189f78d9a) (w 0xc3c2104a718462 0x94419589be8843 0x4ac68082f2937f 0x15dc2c48e889517))) (q (q (w 0x2de67c585dc9547 0x2e6608484df14a1 0x8dc202806712ed 0x2eb61be8a64974b) (w 0x278a5dcc9a90279 0xcc28349e39b86 0x17ca604c3eb158e 0x279445e8c010a62)) (q (w 0x279649289870e5a 0x17e40d984cf10b9 0x1cb42bf852713ca 0x27960d58925130e) (w 0x30060f289a91b3d 0x273a609cceb0285 0x98a497c6d9125e 0x3ef41cf4c27846a)))) (q (q (q (w 0x46c0c54c438736 0x2ac0d34c4d811e 0x2aba2dec5bd18e7 0x186266dc5fb0c7a) (w 0x1402675c67f07ca 0x2e74680cdd30242 0x25b26dbc6db09ba 0x38c444f4db98112)) (q (w 0x3eda6e1c58d124a 0x1a147cf871b168e 0x2644675869e9c53 0xa1478b873f041a) (w 0xccc44f8e2904c6 0x1c0c17982f1040e 0x143c36686cf05c2 0x24944a389990616))) (q (q (w 0x4ac09888bd071e 0x3a2a34fc231025e 0x98c6e48e2b0b36 0x1b3c366850f1c52) (w 0x3b5a675c30b05c2 0xfcc50386430c8a 0x33ac45e8db5135e 0x1c0c1788333113e)) (q (w 0x8c4185850f0d9a 0x1dbc3fe8765136a 0x26be49281cf027a 0x65c3c7853d1929) (w 0xaa42d18c011b6a 0xd241c789a1117a 0x34dc79183310656 0x1ddc4a3899906d6))))) (q (q (q (q (w 0x1ff43b687ad0eca 0x65e0e7813d0ede 0x26ba12ac2550f45 0x370c492869f032e) (w 0x23ea0cbc46d1b72 0x65a34fc5770b12 0x75477841979e8a 0x3bf413f826306be)) (q (w 0xdac42e830b05c2 0xca41d0839b017a 0x14c2a8849913d6 0x50c2ec85dd117a) (w 0x175c49281cf03ca 0x166c7e045d78462 0x1544378869f0bb2 0x2c9c73289488de3))) (q (q (w 0x21744ae8645174a 0xb8417184b10956 0xd2442589a10d9a 0x14d23d1c2310bba) (w 0x23ec1248db70c8a 0x38a4342827b04ea 0x14d468049af8462 0x9c413b82490c8a)) (q (w 0x1a6c4d7870306ba 0x1b3c17082e304c6 0x212c6e4871b0d9a 0x1e8c2cd86d9071e) (w 0x50c45e80530de2 0x175c49281cf03ca 0x296c3b687f90f4e 0x8c428481970f3a)))) (q (q (q (w 0x24344c3846d1b72 0x2494186890c832f 0x98445e4197832e 0x2e4a378c12f0baf) (w 0x8c476d47a3861a 0x224541896c935f 0x26d419487a2936b 0x249437885d7036a)) (q (w 0x39a20cbc197121a 0x17ec4d745d78462 0x313c777807f00ca 0xd0c62583a703fa) (w 0x3adc1f8835506a6 0x27e428485d70462 0x9120fec3930dca 0x104c42e82cd1916))) (q (q (w 0x1ffc09d805300ba 0x2e543fe87f30ede 0x25744c884ab0bba 0x190c322863f1342) (w 0x4bc0db81fd0c62 0x261c2eb88bd0b46 0x15fc4f141fd8462 0x2244b681fd0687)) (q (w 0x9220cbc46d032e 0x2b1a0fec27b04ea 0x22421d3c5fb043a 0x281a1f8c57f0b0e) (w 0x34ca209c3c50782 0x1c7c2ebc1a9125e 0x6c30446f18afe 0x286c3638bf8935f)))))) (q (q (q (q (q (w 0x16fc79249b58cf2 0x65a4f1c6d90e3e 0x266c76f41978da6 0x281e369887c93d7) (w 0x133c21b4197832e 0x3006084886c97f3 0x25225c7c109171d 0x12f449c4c8b8212)) (q (w 0xbdc13383a099d7 0x16343ea42678662 0x34062938e468fab 0x294428389371399) (w 0x78c6f449378b1a 0x3400783be939b 0x14126dbc3eb07ca 0x2468d800f0786))) (q (q (w 0xc344924d1b801a 0x73c4a64db98622 0x15c1fb874e9b87 0x37ac31e8aa687ef) (w 0x122c24885330c4e 0x152423789391c86 0xa0449581850316 0xd541f881f109ee)) (q (w 0x12ac6d041859122 0x1b4c48642819d62 0xfde09883f689ef 0x36da2a4c6d3113d) (w 0x2944283893709ba 0x14d4497899b14ca 0x163420885090de2 0x36861568aa4926f)))) (q (q (q (w 0x379a6f4cadb1c7d 0x39c2a489370e3e 0x24e249bc19701e2 0x390c2fc85b10992) (w 0x17442881ef1ede 0x22bc3b789171d32 0xfc429f882b030a 0x14cc1888eb10e3e)) (q (w 0x25b4448896312d6 0x2242848411126e 0x6160cb80f101ce 0x15fc2938d011275) (w 0x2254447871f0a7f 0x24bc69987d4926f 0x3a3eac6d90b1a 0x1bc46f34d3382be))) (q (q (w 0x39c0788185126e 0x1b4c4b64185832e 0x6160448185126f 0x1d8c33c85b11ed1) (w 0x225436c8d851bde 0xea468d4e298e3a 0x3a7433c85b1001a 0x1b646c28def0ec6)) (q (w 0x39c714858d1bce 0x61438e819701e2 0xea67828a5c830b 0x6160448185126d) (w 0x18122a4c0f10a91 0x18bc4c8869d1bd2 0x105c47982311a32 0xfcc3b787ff0282))))) (q (q (q (q (w 0x36d45ca87fd0fe6 0x27fc45e812f0b46 0x268449284ab039e 0x37046dc86d90da6) (w 0xf1c52886cb0d9e 0x142420885350a0e 0x15242c680e70ba2 0x1a1a0c2c197030a)) (q (w 0x36f456d8e0f03fa 0x294476c842307b2 0x19142c686d90a0a 0x16342828a51084e) (w 0x105e1ec850483fb 0x1b2c31487090615 0x8c432281fd0d9e 0x257407388f30faa))) (q (q (w 0x65c2a486d3030a 0x302c3428262830b 0x2240c2893683fb 0x227c38e87d4830b) (w 0x6140cb80f10da6 0x278a0c2c089126e 0x166464141978afe 0x16245bb44239d62)) (q (w 0x15260c284f6884f 0x3d7a213c577084d 0x1524503476383aa 0x24de15788468a93) (w 0x102c317849500a1 0x281e05280ca93c7 0x294622f84870019 0xc2a227c377089d)))) (q (q (q (w 0x39fc7054c0b85c6 0x36f633983df0c8e 0x84207dc0fb1551 0x3c45c9401f803e) (w 0x217402e895c9bd3 0xd4c1bb80249c53 0xf0c0908504804b 0x36dc0078009001a)) (q (w 0xe446904e3f8cfe 0x20cc0a14e438db2 0x391e36384fe9067 0x3bca73fc5b11bdd) (w 0x331a745c5770b12 0x15fc6db8e3f1cba 0x3dec00683c29c7f 0x331c5cc88790d8e))) (q (q (w 0x331e2bf8db71c7e 0x177a71fc5bb1f69 0x397625185638ac6 0x1b141a9834f1a09) (w 0x28d63398d97146a 0x10ba15fc2bf04c5 0x7cc1da407d80fa 0xf7c29584fe9d33)) (q (w 0x3b6e11b83029daf 0x382a723ce470e01 0xa044714ee58a56 0x158e25385629ddf) (w 0x7546598c290fa1 0x32ce762856e9853 0x383a762c0630291 0x3a2254cc58d1532))))))) (q (q (q (q (q (q (w 0x1862778c4c50972 0x192c21b4efd8d96 0x3c961ef852b0102 0x2166329865510b1) (w 0x107420c801b07ad 0x16662cc86d687af 0x39ba043c0870315 0xccc4a64e6f8972)) (q (w 0x3d407587429e53 0x173e38e85ce9e63 0x10c632583df0861 0x8365c5820d135d) (w 0x182a4d7c64b155d 0x184a79dc0190036 0x245222fc46308be 0xf0a79ec91d0c6e))) (q (q (w 0x36c0904f458012 0x313c1b98ede81b7 0x149c2bf89b486e7 0x1c7c7218dde936b) (w 0x377e26e8b46989f 0x390e21b80490859 0x22755c3331d55 0x3ca276fc4b70986)) (q (w 0xf3a794c3130382 0x7bc7a543cf80b6 0x3d7e1188f1a9e97 0x186237cc6f91995) (w 0x143a665c22307d6 0x1c5c38c86c70532 0x3d9e1e58d628533 0x26544ab8d8f12e9)))) (q (q (q (w 0x363e369863311da 0x3dce2db85210a21 0x34943138afb04c5 0x1c5436286df0dc2) (w 0xdf43928691188a 0x255c462898a95f7 0x265447686390c66 0x231464088ec918b)) (q (w 0x262c31b8d8e918b 0x37e448f48c5918a 0x262e025830f0462 0x262c4838ea90095) (w 0x363e75488ec9317 0x3dde20086450c55 0x2602596cb2d11d9 0x22644ce84ab0352))) (q (q (w 0x20547558b8d10b2 0x208441387af136e 0x31d44ca8d9b1056 0x12ac42c41a98ca6) (w 0x6a46f94859932a 0x8c46fc891f1316 0x22dc1c6836b11da 0x18b20d4cb2d071e)) (q (w 0x191444ccd5f0e22 0x2cb40d489570802 0x363c48388ed0462 0x6a64cc8975118a) (w 0x2ec245bc5b70fa5 0x8c402548c580ee 0x2e3448f49818612 0x1a4c62a4907920e))))) (q (q (q (q (w 0x63c0c9813c9317 0x26566b883be831f 0x17724cec0f90279 0x159461041d183a2) (w 0x112444684d6965b 0x36fc499488d8886 0x15cc36d888d099a 0x30864b6888d89ba)) (q (w 0x2fb2355cfa70d55 0x1b6c2b985f30336 0x66c627854e8337 0x7ea0cdc5730db6) (w 0x66c2f986db1e8e 0xe4c2b985ef099e 0x315618d8c8e989f 0x31541af8b6111cd))) (q (q (w 0x39e438089331d1e 0x110c1c98c4f03d6 0x133404485f30db6 0x323a499c5730bde) (w 0x1b6c38043a5874a 0x15cc2f98919074a 0xe964998e790112 0x17cc0fa8def09ad)) (q (w 0x15cc36d84490bde 0x2afa499c3a50886 0x66c2f981fb1e16 0x15cc2f784d31266) (w 0x22473c887296c3 0xf2c5ab4c4f9266 0xc444a8805d0c6e 0x39e442989731202)))) (q (q (q (w 0x29040f88b0d189e 0x1b6c7d084d316c2 0x17bc24c85f30356 0xe9449980890ae6) (w 0x3ca41338aa49483 0x3a3c4774b0d8626 0x15c39c8b0d1202 0x1d340a18ca900b6)) (q (w 0x3cc41587af0ede 0x224c18986391d62 0x24c44ba897912a2 0x22448c88b110e6) (w 0x135c0fc81ef1cf2 0x11241d289331482 0x6ac2f786db0886 0xe960cd85730be6))) (q (q (w 0xe940448e7912f5 0x24ce3698960874b 0x17cc0fa8a41911a 0x39e41d285730bde) (w 0x2d5e3698918961b 0x24042a7834702e5 0x1b6c36984dd188e 0xdac6474b618ae6)) (q (w 0xc4c31c8c4f929a 0x2d84438894f12d6 0x134c36d87010652 0x2c3452081f916ae) (w 0x17cc2f781ab0336 0x2d861d28e790ae6 0x311c6e980db0a9d 0x2d84173893309ba)))))) (q (q (q (q (q (w 0x1b6c5868a4103de 0xe942b985f30bde 0xc7c0b940db9cf2 0x1b6c26e8c470a9e) (w 0x36c380896d0ae6 0x66c2b985f30db6 0x133c61040db874a 0x1b4c77d896082e7)) (q (w 0xc7c0ba816502e6 0x22340cd85f30a9e 0x17bc06d83a5099e 0x5ce36d85730e02) (w 0x13844b086d31841 0x36c267888d02e6 0x36e1d285730bde 0x20a43e18d5b0839))) (q (q (w 0x18e46cb896a82e7 0x239a0cdc94f18ca 0x9fc131837914e6 0xe96380831f0dfa) (w 0x18dc4bc8fa112e5 0xe941af488d8c72 0x1bf42a7831f04fe 0x1b6c4b084dd0e02)) (q (w 0xc7e3698f6f0ae6 0x110c2248ddb09ad 0xa8a1d2c0db0a4e 0xa9434688e70456) (w 0x1ebc40a83a10d4e 0x2534415882706d6 0x273405489791d62 0xca42fa8499074a)))) (q (q (q (w 0x70437e865f0e02 0x149c4a8888d0626 0x8ae36d857301b6 0xe841578ddb12f1) (w 0x214c36b882b0f5e 0x2b14194822b03c6 0x223418981c10e02 0x15cc06d852712a2)) (q (w 0x1834615422b8db6 0x42c070850507de 0x153c1158165000e 0x224c439852709ba) (w 0x1bf41a386d312c2 0xc7c72c8b570e02 0x3dbc06d85730db6 0xc4c0cd8c4e81c3))) (q (q (w 0x594194870082cb 0x5945f3891682cb 0x22bc706891682cb 0x22440b281ad0382) (w 0x384290851b10e2 0x36c2b986db1ede 0x14a4291893281c3 0xc2a070c0db01c2)) (q (w 0xddc4674165809e 0x21cc188897a8337 0xc7e2d88c228457 0x23ca1d2c72d0db6) (w 0x135e369872d1d6e 0x391a2f2c5e51671 0x338c1a78dcb0c22 0x331a306c57f0e5a))))) (q (q (q (q (w 0xe94396860d175a 0x1b7417c83ae874b 0x39643da834f1da6 0x15fc2f283a50a92) (w 0x24f21a7c4d70e5a 0xd3c47282db148e 0xfec288434f8a92 0xd0c7408960874b)) (q (w 0x1cb42854343869e 0x135e04488e6869f 0xe921a1c34f0686 0xf0a1a7c5b50a42) (w 0xd3c50f8efb1ae2 0x16d429084b507f6 0xd0e7408342869f 0xe962fd8c270c5d))) (q (q (w 0x359c1df8d1f1211 0x1484006800f0012 0xd0c0fb83808a17 0x135e26b88e48687) (w 0x179669380891271 0x13d2306c5af01b5 0x1dbc07b81430036 0x6e3f98a010ffa)) (q (w 0x186a27ac5791bbd 0x189a308c3df0c96 0xf02396c69b080e 0x16dc100810d081a) (w 0x2e140a7898d033a 0x2fbc12182e302a2 0xc1c170830905f2 0x67c24980b4833b)))) (q (q (q (w 0x144286819c816b 0x2d452c806918da 0xa4418382e117de 0x1d474b40b58612) (w 0xb8c28683c1033a 0xc1c170830914b2 0x16dc22240b5816a 0x67e36c8702833b)) (q (w 0x13e4cb804f183d 0x12ca121c6cf1c35 0x36aa148c2a70552 0x382153c13307b6) (w 0x129c64b40e18b66 0x2c0418e8c0485f3 0xed41d8827104c6 0x2af2222c37d11c2))) (q (q (w 0x85412247b5895a 0x233e0158ac2911b 0x104a470c33505e1 0x8c41258c6d00ea) (w 0x17045bb46518ca2 0x3cdc4ca49398b8e 0x10044418525085a 0x265e3698900932b)) (q (w 0x114a1ccc3350731 0x6f44a6445388b2 0x29062db8ad0939b 0x1862523c64d0fa1) (w 0x12547604ac38cfe 0x8f2247c1a7091e 0x3bc277423d81de 0x2c363cc8e4895a3))))))))) (q (q (q (q (q (q (q (q (w 0x17525b0c57d17fd 0xc4c6e14be78b4a 0x1cc436c871a97df 0x15445854bff8e32) (w 0x12ac2ae8f389617 0x308633386e8980b 0x1ba2623c6d31291 0x197c3754c4f8aaa)) (q (w 0x1ad635a86d698ab 0x279a632c5810a0d 0xdac1854c6d8b6e 0xabc0e583a0991f) (w 0xf0c1e08e50992f 0xf042e58518998f 0x3bcc0de88ab0786 0x1104223844d198e))) (q (q (w 0x356e646828099c7 0x1dcc1958ae110d9 0x127c2a885531ed2 0x166c2ee85d916de) (w 0x20a43fc8ee70a32 0xee43e789490dae 0xab41cd83c30782 0x338c1cf87d10552)) (q (w 0x11042238cc71de6 0x356c3f743b9889a 0xf041df84ff0a3a 0x147470247cf8786) (w 0x320c2ef8ef70932 0xf041df87cf0aa2 0x1b5c41487f919c6 0x11042238cc71de6)))) (q (q (q (w 0xccc43647cf889a 0x4671b8c1b0022 0x4441787cf11f5 0xe6c1df83b90ff6) (w 0x338c3e88ab5109a 0x11042238cc71de6 0x18e47bf4011889a 0x1f4400888fb0782)) (q (w 0x462268441088e 0x3ac41dccf7f0fa1 0x208c1e089490f9f 0x1fba008c0110f52) (w 0x166c28e8ae18502 0xf0c1e085190a2a 0x3ddc11c84329ab7 0x1f443f4851d155e))) (q (q (w 0x3ac431886331dee 0xefc22683c50dae 0x359e22084470782 0x14642c9870b1a41) (w 0x30cc08789ab1836 0xc4c1878dc510da 0x113436c80111292 0x110422383c1077e)) (q (w 0x21b2008ccc70786 0x43e025830f1d52 0x14542cd852515c1 0x164e1e183c10a32) (w 0x1fa436b86311581 0x15743fa89bb1046 0x356c2cd87fb1aa6 0xf041df83c50a32))))) (q (q (q (q (w 0x43c3508ce30786 0x111c6638ef3103a 0x23ec008844d0882 0x46220844d088e) (w 0x441b58f5f0fa1 0xf0c1e085148023 0x338c14083b8821f 0x11042238cc71de6)) (q (w 0x44436830d089a 0xf0c1e085190b36 0x1134220844711f6 0x252418785928773) (w 0x111c6638ef319c6 0x44436844d0882 0x441dc882e8023 0xee62b38c208023))) (q (q (w 0x3b607680f70e7d 0x26022b3c51b09fd 0x15742ea459386fa 0x442c9880c9303) (w 0x164e2268441088e 0x3bdc426852500f9 0x113424c84ab0962 0x110422383c1077e)) (q (w 0x1c843f387d080fb 0x15742af881d1ed2 0x203441487f90baa 0x3bcc03e859b0022) (w 0x113422084470b6e 0x25242c983c10f9e 0x141c1938f688f9f 0x17542ee85510362)))) (q (q (q (w 0xefc6b388290ff2 0x172c455859b0b26 0x16dc779807d1292 0x147c2268441088e) (w 0x356a03ec7cf0ff6 0x164c2e588ab036e 0x3bcc4a4807d105e 0x1104223844d0b6e)) (q (w 0x1f4468c87e8864f 0x164c1e086d70c66 0x25242268441088e 0x15445018f688b27) (w 0x354c2ec8b6f103a 0x1fec2c988290ff2 0x1f441781b7064e 0x16dc2e58ef31156))) (q (q (w 0x111c008880d0b36 0xf0428c8441089a 0x1b4c693407d8786 0x186413b8bf4864f) (w 0x8c432745939e02 0x3192327c62f0c4e 0x311c69347cf8a52 0x1134223844100fa)) (q (w 0x1fa62da85128fcf 0x1b7c37083ed0c4d 0x37bc34886430d8a 0x137c19143ed8e46) (w 0x1c7c06d43238e8a 0x1fee08a850281b7 0x366c0258ea91201 0x281a40ec6390dae)))))) (q (q (q (q (q (w 0x3e419d482f80ce 0xdc61438370909b 0x22ae25185610bbd 0x37fa4c5c4071315) (w 0x122406449bb87be 0xaec5f5448981a6 0x26ee4dd8e0a95c3 0x2fd62d0849b1729)) (q (w 0x306e330883b1e29 0x308649e82e104c5 0xc2a623c57d1581 0x2e7411882630642) (w 0x36da632cd2505c6 0x29f428a85410916 0x15e40044cc789b6 0xcf417b4ce38b16))) (q (q (w 0x137c6b94d5b81e2 0x4c47a782b29acf 0x1e343c2873f0f26 0x1e4e1d0839b050e) (w 0x9f26b9c5270be1 0xd840c5427d83a6 0x7141d043618306 0x127432c41c58672)) (q (w 0x363e2d78e788cb3 0x24226cbc0eb0e7d 0xf843fd4dc58802 0x372e2bc85008ff7) (w 0x35ca3e7c1110f9d 0x9043fe4d738b02 0xcc06e83c08483 0x376e3918cde8067)))) (q (q (q (w 0x221dec67d0779 0x2dda68fcd1f07f6 0x377e2a0848508c2 0x37c26f9c3e51c41) (w 0x2da6f8c4430b0a 0x2f8438a42a18542 0x381604088da97c3 0x1f4c2e18d1f0a29)) (q (w 0x482710c4db1c6a 0x6cc69f4e47800a 0x15744d641b3895e 0x185c23488ce9c93) (w 0x34ba467c21d0c2a 0x396c2fb4e59881a 0x39e624f85ac9cb7 0x2b865fd8ae117ad))) (q (q (w 0x3925ebc4c31b51 0x151c3684bfb85ca 0x140a2a3c0dd0a26 0x136c2a38501198e) (w 0x19d464845478bf6 0x2ddc6d4cdb7198f 0xe9c43685471316 0x17ec46d890b1e0e)) (q (w 0x151e31888fd0c72 0x1f4c2008ddf0859 0x18c42a383df10c6 0x381c1ec89388a8f) (w 0x24e26efc4010fa6 0x236c3e98ddf0986 0x151e2a38c6f187a 0xe9c4368e4118c9))))) (q (q (q (q (w 0x18c42fd890b1e0e 0x31bc47e863911b6 0x21b21d3c5470a3a 0x125415045479ac2) (w 0x125602b87388543 0x16642ef493980b6 0x30f60eb81a28b33 0x144a632c65f0c25)) (q (w 0x1c946f74c6f8a4a 0x27164e289b29bbf 0x16405f801d0285 0x9341378a70803b) (w 0x3f1c5078c96817f 0x1f363e68a64941f 0x1f324f7c72113dd 0x1dc61847cd8e42))) (q (q (w 0x2996200851680ef 0x201a538c2d31df1 0x262a618c6970b8e 0x18c503498b8c76) (w 0x107c02083f880c7 0x7540aa4a078832 0x17ec31f8f0682ab 0x1b41ff84309c0f)) (q (w 0x137c08485049c83 0x136c61b4e8187be 0x381447e4e8f8a3e 0x6f44438aca9c0b) (w 0x243c524858b11ee 0x166c2a0842716ee 0x96c1718be5080e 0x12a213c51f0aa2)))) (q (q (q (w 0x1b5c72b884900f6 0x1f0c3e088290fee 0x144c1f9859b0836 0x109c28383c70a2a) (w 0x147c26d886d020a 0x109e70283a700a6 0x147c26d80490a29 0xfcc2cd8abc8f83)) (q (w 0x12b40dd85150a26 0x1f04213806f1092 0x14c28f84db1c0a 0x3a3c481406f874e) (w 0x13a428489f100de 0x1dca037c90d0a3e 0x4542a343a78b3e 0x147c26d8e75029e))) (q (q (w 0x46c600406f80de 0x58e0b18c9c884f 0x153a2a3c00b1c8d 0x1b023e0c4ff1e66) (w 0x12543e546c18af2 0x9a6134839e892b 0x2ca2443c1cd1c59 0x243e15d8c9317d6)) (q (w 0x57a4f8c3eb19e5 0xb8c0cd4abd8dbe 0x66e4e4834106a2 0xcda23cc4790ee5) (w 0x33dc79183a106de 0x1c746bb4337839e 0x2dde0f785f09653 0x3d5a600c49b1b15))))))) (q (q (q (q (q (q (w 0x28e46ac4c9d8e3a 0x35de6748cb29473 0x1402702c50d0e35 0x4346f84e2d9d4a) (w 0x2b3a6f8c1eb000e 0x40e47781030442 0x23be2fd863f1f29 0x1c6a567ca011691)) (q (w 0x13144174e478a1e 0x3a3e4e1830a905f 0x224a74bc6430462 0x36ca75bc87301e2) (w 0x122c6a84db38392 0x24c2384d51881e 0x4b47e2409387ce 0x4b439c4ec18252))) (q (q (w 0xdb439e4ed38252 0x1b4c4be4ef986de 0x3c2e20289209e0f 0x37c4d5831b14a9) (w 0x1b4419089aa81bf 0x37e16d85fb01be 0x88430a827f163d 0x37c2fd823504c6)) (q (w 0x9fc17f40df9d0a 0x30b218dc2210c2a 0x29561118c1d1d7e 0xd475f8f0b077d) (w 0x17ec110831b0c2e 0x3e22742c0df05b6 0x3cce16d85fb046e 0x3ccc79cc4130fa1)))) (q (q (q (w 0xb6c2fd8a5501be 0x36dc741800c94ab 0xc2c19086d109ba 0x98c16d8625081e) (w 0x29542fd8d25018e 0x2b1c1df40c78d26 0x34643e843218c2e 0x8dc19082231a4b)) (q (w 0x17ec06f80c70c56 0x88c19040c794aa 0x18a431382370782 0x3a0e52a80df0bf6) (w 0x88c799c7e7103d 0x13e430b4f478642 0x266c36882210636 0x3d1c11b830b0e1e))) (q (q (w 0x295406f82db0bf6 0x307479c431b9d06 0x3a0c18d80c71e16 0x226a063c0df0bf6) (w 0x17ec06f83210436 0xc8620689208637 0x241a386930d11 0x33d41f482ff0c2a)) (q (w 0xd1e2fd83bf006a 0x2ac41a3889b0c2d 0x189c11a8e8504c6 0x37c16d862b1a32) (w 0x17ec06383210636 0x3e5c37a8688868f 0x138413186d1046a 0xfa417f80091562))))) (q (q (q (q (w 0x88c30b86151d7e 0x37c16d8e850782 0x10042fd83210636 0x31e0638347080e) (w 0x31c31d863f11e1 0x8d62708ae681bf 0x88c00483e91585 0x1f42718c2a8637)) (q (w 0xb6c2fd82350636 0xd1e06f8407081a 0x13e606386211e35 0x13e627c86831335) (w 0xfa611183e90c31 0x13e41f48e9100f9 0x103406386210bf6 0x398c30c43e981be))) (q (q (w 0x88c6168b4d006a 0xb6c2fd8e9117e6 0xfa406386210c76 0x18fc4794035868e) (w 0xd4063863f1b32 0x162c2e58166806b 0x153426d83e50a0a 0xd1c2e3800e868f)) (q (w 0x1d1419185190a9a 0xb6c26d86d1006a 0x1f440f43238bf6 0x1bcc2358e6280fb) (w 0x27c41118ccb05fe 0x1464386862e868f 0x47c1a343e9846e 0x1f40858322868f)))) (q (q (q (w 0x136c36883e9068e 0x31c31d82db0bf6 0xd6417f407d806a 0x1e5c1d243238442) (w 0xd1e01a82db04c6 0x36621d2cd231231 0x23cc03e80c70c7e 0x95203ec0c70c7e)) (q (w 0x3a1a1f4c2a9055a 0xd2c59544f98442 0xd2e4d58c3306ee 0x138c5f28e510a6d) (w 0x44c6128f328a0b 0x44e063863b05b6 0xd161a28357068d 0x31c31e81030a09))) (q (q (w 0x1cc21abc07d006a 0x187c4f487150b6e 0xd1c4cd86e10616 0xd2c063863b05b6) (w 0x22144078bd28697 0xd16063863f068a 0xd1417f82210695 0xd5c08988f505b6)) (q (w 0x31c369863f11ce 0xe846d0839a8443 0x280411042ff9272 0x18f44718eb11042) (w 0x31c31f804b01be 0x31c31f807d11ca 0x3a245b184f88443 0x18bc511834b0d36)))))) (q (q (q (q (q (w 0x2f4c4428c2f046e 0x3ac447388211402 0x239447188f50da6 0x1f401a863d0bf6) (w 0x31c31f804b01be 0x3cca110c22101ce 0x44a083c1070232 0x88447941038206)) (q (w 0x13e2089c0c70c7e 0xd1c007835908ce 0x14dc36e85e30b6a 0x138c5f286d10a32) (w 0x1f408184d7046a 0x31c31e863f006a 0x8862fd82db0226 0x8dc31787110615))) (q (q (w 0x8d42e3831b1e66 0x18fc01a807d09ae 0xb6c08980c70c76 0xc8a1a2c2210bf6) (w 0x2a244cd831b0246 0x14dc0ce8e3f0e3e 0x88436c83450a2e 0x44c08184d7046a)) (q (w 0x18f431f803500fa 0xd62fd82db018e 0x1f6368870f0615 0x184a063c9eb04c5) (w 0x85c06341039b6e 0x31e31f8e551d4e 0x368a089c13311e5 0x2244bd4123881a)))) (q (q (q (w 0x48c799422192da 0x13fc2c585468247 0x31a11ac6cf0486 0x85c59343239b6e) (w 0x1f423482e10c2a 0x3b3431f85fb018e 0x1034091832309ce 0x1f6799800d046e)) (q (w 0x31e11b840b1c11 0x140c27f85790a8d 0x37ec36b412389ba 0xb8452c42378796) (w 0x194404080be8647 0x14ac46240bf8c8a 0x3ccc3208432868b 0x10da1a3c3c1077e))) (q (q (w 0x2fa1a5c3d90986 0x11543b940bf8462 0xe841cd86ef050e 0x23721abccd119a6) (w 0x102e48d892307da 0x355a22ac1ef15dd 0x3a7c2ec85dd0aaa 0x1e040768b4888cf)) (q (w 0x15f447d40ed80ae 0x5640d244698ae2 0x13e648780d289cf 0x3a2a282c7211759) (w 0x16e44f3454d8afe 0x36e2d880da8bc7 0x58a213c11d084d 0xde4539416385ca))))) (q (q (q (q (w 0xde60f185bc85cb 0x2f5a18fc6df063d 0x14846e245bd8c8e 0x1a262c78fa48c43) (w 0x123a349c6371b49 0xdec61e448f8b9a 0x1b762e389c48da3 0x2fd2379c72b1469)) (q (w 0x7b448743f587ea 0x1c360758a8a8deb 0x6ca129c2530521 0x94c15541b380ba) (w 0xa4618689d884a7 0xd5a155c0f914ed 0x4245144357999e 0x32c14980b68e8b))) (q (q (w 0x13ac564429381a6 0x9dc0c54781866a 0xd823cbc78306c2 0x241a40fc29b1e02) (w 0xf6c66346538ca6 0x1c8c36f8e7e9137 0x2c041478628918b 0x18e44d1428f8d8a)) (q (w 0x24799490792be 0x24860ad8157121f 0x142a4e2c03511b5 0x18844c5854b07b6) (w 0x14ec376450b8d42 0x28d62db8f588c43 0x275a52ac4a316e5 0xf8c30b49d7867a)))) (q (q (q (w 0x18f45054a598c7a 0x25c4174a0b8bf6 0x29ce38f85f2905f 0x2a262b8857d1ded) (w 0x1e22545c1091c99 0x1c7c2fa4ab19272 0x12f42da85f09587 0xfac749861695cf)) (q (w 0x2b6c7074aef843a 0x2cae1878a94964f 0xb5612c825d05a9 0x145c5c486251095) (w 0x31bc29286c70d9e 0x16046f14b738b96 0x56c2ba854e975b 0x13742b88dbe97a7))) (q (q (w 0x2fd636989a497af 0x9c45f0881305ad 0xb5e1be83b50762 0x204e36f85c50e2d) (w 0x314649815d0301 0x30ae3928cde97c3 0x184a616c1b70d69 0x3b12617c3db1eda)) (q (w 0x149474d4c3383b6 0x148c2718c36987b 0x222e1a9888a986f 0x38121b9c23106e5) (w 0x6ec2ef46258c4a 0x331e3918c3a98df 0xf4a0e2c2af0389 0x10146b643d38f0e)))))))) (q (q (q (q (q (q (q (w 0x32fe0e78cbe9997 0xafa667c3e70a0d 0x118c30d42bf8596 0x10fc22485908597) (w 0x37fc0148aae8b23 0xce45964cdf8d96 0x1f8470f4b2d8392 0x13dc48047e18b46)) (q (w 0x240610a8bc289ef 0x2f0e20385b51cf5 0x348e31f82170ca1 0x8541378a8510d9) (w 0x1c4428c46518ca2 0x13dc2068a858c9e 0x348c05f821510da 0x1c0c2a88b429aaf))) (q (q (w 0x6e429187311206 0x2d4424898d0e26 0x914161827104ea 0x1874206886d00ea) (w 0x1bc47f8a8507e6 0x242c4fd88a50d92 0x2fc47e8df911ee 0x355c3288d23120a)) (q (w 0xc1c36682e318ea 0x2b8c118830914fe 0x2232037c90d132e 0x2a14206886d00e2) (w 0xa94157884909ee 0x3ac441587af073e 0x1b3453f8ae311fa 0x242c184836b05c6)))) (q (q (q (w 0x1bc43381b50842 0x27ec4528df911ee 0x8c41838c75121a 0x8c44808a6c80df) (w 0x85c7c1886c816b 0x1bc31f88ef119e 0x1b341718c75016a 0x1be118830715c6)) (q (w 0x375205ac4011131 0x2c0456f40bf8aca 0x12743c3442184c6 0x236a27bc5590d4e) (w 0x4b47c0406f80de 0x1f2c49c81430282 0x29546008ca9087a 0xfcc3f04651994e))) (q (q (w 0x219e2e587d29093 0xce4436c3570bbd 0x35c0ca488d8aca 0x1b2431240a38146) (w 0x37e428c851301af 0x18961be8f031492 0x1c9c7968ae105ad 0x229659d82629133)) (q (w 0x30aa328c1b70ca1 0x67a467c2cf0c86 0x7646b948db8d0a 0x3e3435f48f78b7e) (w 0x12ea47ec6790e0a 0x18cc4b944bb8b76 0x179c2f088fc91ff 0x1a4471f8def1a4e))))) (q (q (q (q (w 0x178636c8845118a 0x179e2d885bb1a4d 0x3247ec10b1a05 0xf4a480cd8f0fd2) (w 0x1b7c38b43d38046 0x30c19480869207 0x1ebc3ae80e7192e 0x72c02e882b1826)) (q (w 0x21e15783131d62 0x30e5f586f51e81 0x6961c285cd0349 0x324c163837509cd) (w 0xdd63698950858f 0x33237ac8a9128d 0x171c65548a9811e 0x242e6b08f32920b))) (q (q (w 0xc221b2c36500dd 0x15743f8461f8c3e 0x24365fa897c8fe3 0x265e08d81091e65) (w 0x356a4e9c11b13a5 0x16cc5e94a6d961a 0x17040af8a3c8b67 0x1b4c4bc4adf8dbe)) (q (w 0x28a62be8a28961b 0x345a59dc3ff0859 0x31040374bd39cfa 0x31d61718f329857) (w 0x3b0a655cea311e1 0x340e4108a0101f2 0xc1268bc51d1a5d 0x14747104c7598ea)))) (q (q (q (w 0x1cc04780c29a47 0xdce32283729aaf 0x35c26adc5b718b9 0x133429086410802) (w 0xb2616483bc9adb 0x21ca6b9c07906e5 0x35cc6cc4da58da6 0xff44844d6d9ada)) (q (w 0x1e7e07c879e9213 0x224a6b6cd6d1955 0x37dc1934d738da6 0xc9e397837d063e) (w 0x32aa023c0470611 0xefc2164327864e 0x363c68f800d001e 0x347a1a7c521069e))) (q (q (w 0xefe2908be51b1e 0x14846c789d10019 0xd3c1df8a4693a3 0x32ac19389d1099a) (w 0xb246ad43279ada 0x28a21a7c72f0c82 0xb2457149d18a4e 0xd3c6cc872f0c9a)) (q (w 0xdd4164ccab064e 0x3bec6e987ee864f 0x24045448ef70b5e 0x146c3f484db0a36) (w 0x15f4725434f89b6 0xc9c28d834f098e 0xb261648cab0e5e 0x10f2193c44515f5)))))) (q (q (q (q (q (w 0xc4454b434f8b3e 0x111662283ae86eb 0x3a222d7cd1f0a31 0x1aac1d0472f8af6) (w 0x1fa619589b08d57 0x1fbe4d18b1512d5 0x21ea480c48709a9 0x17143ed47ef8fde)) (q (w 0xc345bd8f228b8b 0x28a631a8aba8fb7 0x291e6268b8f0fcd 0x1f9a232c4651201) (w 0x50a3f3cde31516 0x16744de4a8996d2 0x1f7441c86ea952f 0x28c2375c6611692))) (q (q (w 0x7c444c4a319526 0x222e1be888a9133 0x2a4e4af854912a1 0xb6c5a88c251ac9) (w 0x3e419a86ea9577 0x2236310888c96d3 0x333a5bdcb47114d 0x27d2667c00919c6)) (q (w 0x172c53e49f5855e 0x359625687f09ab7 0x225a6b6c69b1be9 0x17926e2c9651bfa) (w 0x24006800f0022 0x372a008c5830afe 0xff41e845e589ba 0x18e0ed806287a3)))) (q (q (q (w 0x1ba0edcc111869 0xf2c47242fb85f6 0x14ec6594c3591c6 0x16344494dcb8bba) (w 0xb6616c8d709bab 0x130425a8d3d1e89 0x101460884329beb 0x381678e88f49bf7)) (q (w 0x9cc0504e0991ba 0x243a050c0d10196 0x2dda139c00f001a 0x171c55f490f8992) (w 0x38ec42d4b778d36 0x38860068f449c1f 0x24644bc8b2d12e5 0x9ca71dc97d1126))) (q (q (w 0x163c1394e4b8a82 0xcac57a4e4d8af6 0x15dc2c482729ca3 0x39ee58a89609cab) (w 0x24e2260c4c104e5 0x50273fc14101d6 0x16c41394e839272 0x7e42fc85f30992)) (q (w 0x17e62c08a8a83f3 0x36fc21b84df1be9 0x1d22742c3df17ae 0x1f042804e8783aa) (w 0x237236dc6db0aee 0x6dc0da88e90686 0x211c5ae87a48f83 0x1c0655187008f4b))))) (q (q (q (q (w 0x3a221a6c34d00dd 0x2ed43824b5d8b82 0x177a5dac5510abe 0x123455f4bb99772) (w 0xeca4d9c5c71366 0x1a9c15284b11b76 0x12b46374abf8d52 0x36ee0888aa098df)) (q (w 0x1d162c5851d0e89 0x1cd61c185cb0e69 0xf9c6794e8b83ae 0x15744728e9b8236) (w 0x3f1c4234ebf8aa2 0x3bde15080c89d8b 0x3a240268ebf0fa1 0x13d428c848f034e))) (q (q (w 0x1594442837d0e6a 0x23d42ae88e509b6 0x3b4c5cb47359672 0x169421e87cb0e86) (w 0x22140eb8734972f 0x1cd659c88f50aca 0x3afe3188afb0225 0x166c236862511cd)) (q (w 0x4440b4814c9e07 0xe0447a855d11ca 0x6dc0d88865110a 0x1afa0b4c8f30356) (w 0xca45f5869918aa 0x1c942b2888514e2 0x943804c5585a6 0x315447a86d90a0a)))) (q (q (q (w 0x3a64432865111ca 0x23c424c872505a6 0x211c0b482810bba 0xdf447688df1cae) (w 0x26dc415876f1e06 0x1b5c41487f91042 0x23cc471804b1d7e 0x23cc6568d9882d3)) (q (w 0x239c2e5873485a7 0x5a60b488a308da 0x1c0433c8b5d09ad 0x1b6439080250e0a) (w 0x209c40a8abe804b 0x19fc1aa8dab0dae 0x157c5da88850cbe 0x17047448e3511ca))) (q (q (w 0x23c439088f30096 0x36bc34680251b32 0xdf447985051672 0x39f468f47018aa2) (w 0x378c3e88be50e8a 0x1cd626d851d14ce 0x2214472846d11ce 0x1c0447a85650aba)) (q (w 0x3b6a0b4c55102d2 0x2cd2380c37d0d9e 0x219445180f9036e 0x1464292859b0b96) (w 0x1bc201870114ce 0x39b45a947019882 0x2bec3a68dab054e 0x1b5c3188ec30fbe))))))) (q (q (q (q (q (w 0xa9e07c88f30096 0x1f443a2c2e31491 0x1f7e39a88e50e02 0x2afe0db80f916e9) (w 0x1fcc21e8ee711e1 0x28042d2859f15f6 0x1d0c3188ec3166a 0x340c09681290dae)) (q (w 0x237c07c8abf036e 0x2afe47988ed0096 0x149459ac10d0299 0x2ed643281e916eb) (w 0x20a426287f91d89 0xa9c1ee809908e2 0x22e424788f11242 0x197c0eb85cb0da2))) (q (q (w 0x3e455f8b111146 0x140098c2b176a 0xdf439a88e50fbe 0x1cc423409982d2) (w 0x1fe41038fc70072 0x11ac15388290f3e 0x1bc49087d107ba 0x1c040bc817b11e2)) (q (w 0x3a2c472859110ca 0x172c36888b90ec2 0x1744025886716e6 0x2bec478417b8dca) (w 0x1b5c2ef86310d46 0x3e4681801b1622 0x6dc479804b157e 0x292461e89c0854f)))) (q (q (q (w 0xf764328bb503d2 0x3a22153c2a71855 0x14742c585791962 0xf7415388e509b6) (w 0x5a404c817b1146 0x211c1a88a708133 0x12b42cd872518ba 0x2be42cc85d911e2)) (q (w 0x20a43fc837d036e 0x5ee479804b0dae 0x211c478872515c1 0x166c2ea8e570956) (w 0x5ec43281e90c4a 0x1b5c41487f902d2 0x264471804b1d7e 0x172c312409991e6))) (q (q (w 0x26604c817b9146 0x1fe41ee87c10bb1 0x1b5c11b882911c6 0x29747bd88eb1b56) (w 0x170445188e51d12 0xb4c6e083550b36 0x1c8436c85051672 0x23cc025809911ea)) (q (w 0x289c037409982d2 0x162423588e519c2 0xa9e16988a30e42 0x289c4728e351ddd) (w 0x27b4012806f11e2 0x228c74481b1054e 0x2ce4169859b0b82 0x96479804b0a0a))))) (q (q (w 0x292479b89c70485 0x90e26d851f1bf2 0x21941ba89ab00dd 0x90e1be88f30486) (w 0x1bc2ff803511d5 0x90c4728a9516de 0x9447a804b0b36 0x96442862511e6)) (q (w 0x221401281b102f5 0x17042e38e88804b 0x5a404c80250c4a 0x2665a6806e804b) (w 0x12c0251b31 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,25994340227052891329839108),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,76472860120873842840051777),(13,106691098164737344025075717),(14,5679748152584421537332547559735301),(15,1315106069726666765),(18,106114147360865),(22,66800826099900788803485832),(25,896314743211597958),(26,1876149),(35,12751806599),(37,1376313),(39,16175112327),(49,7674561691126296838279),(55,1474612),(59,950370032562618505),(62,72543998767561491277299844),(67,299475070634979469584038736476118171459601),(68,16979255381),(69,12953542825),(73,71334740884036637108084869),(76,103366039478324),(80,515044717463179285298995593348),(81,3189374083966164815102150659086668480976650246),(87,837764099362381959),(90,1044953324540387494),(95,12987070831176628543513),(97,4462608014786180301107984052879496),(99,15168299143),(107,8006855311323989172391),(109,139103322202328),(111,15369412720),(112,77380587521267887567216724),(113,1026930677478531177),(116,168797668150216573936684183442075429158916),(118,841887784256970507512711421961),(125,11363649243757330800645),(129,71335183677961896652873934),(131,1080963426908545158),(135,972895726811005060),(137,131954818482281),(145,66196658576715274691739783),(147,954862087519248519),(153,1080973873006977129),(165,972894630453682329),(170,999893685947834513),(175,9224371956933029240979),(177,968376734893375635),(178,109414159106183),(185,933473892937211103989964808200),(191,132506050896062),(194,9334863232798682423321),(199,84628312538155611974737940),(203,139103322153119),(205,4462669912998140305396783526346892),(206,139103322169534),(207,139104060407996),(210,7637726753623263887502),(212,876630),(217,2292169798806215334382848591446033),(226,96718677764131257143500817),(227,711654512695975969),(232,12986944728737795022865),(237,8560307182478233772167),(242,84628017399257631876653076),(252,633897843965317322347235516561),(254,42041906555944420478323907749364359325),(258,548888),(261,93091014645394101443600404),(262,7221231096757792288393131177746437),(263,263407994123715282749315435502526718220154641978753055),(264,1315106069726666756),(268,117110136447109),(272,139102583947384),(274,851279296895164548),(277,963853888912826421),(282,534854479835226632475915780231),(283,36573843421024009725747256),(286,14647097636781151133702),(288,13023784157745156366365),(297,152464114477142015958780081212701322723377),(298,3910993502291873857566),(301,122060220833945),(303,13577312602189103489072),(304,16980385951),(305,12483674284),(307,792374714829082662683344633876),(308,96716463925156631978287136),(310,107605171312670934074556420),(313,131956026753228),(318,8191345248066774179987),(320,36574175444404036694376480),(324,86441664311034065799340054),(327,1130534363924406444),(328,1387144422915022873),(329,515045321926098099812703469702),(330,127558718202031),(332,140752388284606),(333,138554573168781),(334,999917878961578119),(336,131402243891334),(341,1878047778421514265),(350,954878033323925636),(351,132503634845841),(355,549703714644373313368162967694),(356,8301994206000921313352),(357,8560320689428623818916),(362,1080969476235993256),(363,9445813935764007026832),(364,70125999554385140944257157),(366,1859774),(370,12953444521),(373,107598382910851808221372437),(380,111225344864159682825822285),(381,103366039601204),(382,1139534415213011077),(383,29231292883013629463020623470289966920219263909897),(397,76473007717344430653874309),(399,140752589643969),(400,127558517186695),(401,105015374389413),(402,1711436585461260333),(403,140753663172768),(406,1711436585125814331),(411,29231426687488808817556849196952186265974580961305),(413,215419702789224431900055248916),(415,8449514115399096279176),(417,16980385985),(418,117111478493317),(419,7969898743641104498820),(420,16980517033),(421,72846340893926240267346056),(422,106115556941876),(423,1010191112170186327141122588703),(427,4237577169921530836801556756306684348327198752),(432,5111711971772587458231506138464396),(433,1135012671898681500),(434,1130509070056456244),(436,309519165702374326594508857369),(440,1432179320012808222),(441,110513871986824),(442,4612231007312170688537),(443,12953575596),(444,1013423728363823249),(447,972883633055670408),(448,16980123808),(450,12819202207),(453,15369625769),(460,96718677547956825762471984),(465,626473225600981800705675730997),(466,14362869824),(467,17614238573113873849913672600012554271),(468,1153060609002676381),(475,1153027620096778400),(476,1711436585461522509),(478,77380144830927622167199917),(479,1013428127350202515),(480,109411205955716),(481,116008275722372),(482,124804368744580),(486,99135754514013029111234565),(487,99135754586070623149301765),(488,113812943659153),(489,2150158272584468679683760567369749),(490,1139534414205222942),(491,6653432566578965862614287772098630),(500,34156065406625514898464798),(502,132506252460201),(503,1067478469435760772),(504,1139534415614607388),(506,3579060206902842753046),(507,28412966823206172338888711),(508,1468220762757849094),(516,999917878962151559),(517,999904677909495872),(519,963883583378350214),(521,1044928032081494148),(522,15384967399179978973213),(523,8117526774615312507028),(528,124258908225708),(529,299615645240548861401681559577),(531,959353042293014580),(532,72544146368541726703468748),(536,69218862422772157221511304),(542,15053020595190753755202),(544,112709740839044),(546,1153054008711561404),(547,113809252466820),(549,67102983902946036691493008),(550,120406322233476),(551,1581228),(553,12101532537847171063878),(554,8892344075504718160017),(557,229256563695693),(559,1044961022799651021),(562,8855513638850856026253),(563,479138343962291102634094280808997119688736),(564,1013431426489106552),(566,1376343),(572,2150158271677700482952799449350159),(580,7637744768020833730696),(583,968387732090126495),(586,17614096554156082378927485722017472516),(596,12987070831176427241489),(601,2271892346101135253292025345753104),(605,9445818456959310487712),(607,72845418376549429549342860),(608,8855450585157538005193),(613,72845344589573134576918664),(619,139102583947432),(627,67102393593621030745907342),(634,120410818732189),(635,35536996200111713604464201476677827555177620119618),(636,4462645154196284682130860201312392),(645,1085493419378925769),(647,16845881510),(663,1153027620096835756),(664,1013432525396369528),(671,77380587588825184137191572),(675,810733705035423879),(676,139100301754455),(677,123709756727497),(678,1139532216055480416),(684,1711436585126027349),(689,12987016787980898795549),(691,8302025743299115630788),(693,2150173130585465956269840052797468),(694,12839492374438441771036),(713,567044850418962585529831628948),(714,1135030266232471708),(716,36573843403009610880581664),(726,262472003637517751443241058334),(727,8191336271657402204361),(729,9224385467181551575197),(734,9445818459157327061168),(738,986392782737498269),(743,9335137990867785343133),(747,1153060607929057437),(752,77380587593328783831343190),(753,123709488275615),(754,986407079945412756),(755,1013432526067826774),(756,1139534415615606904),(764,1013428677709635731),(767,106692315812000538479468600),(774,9445872500154771898583),(775,76473450434678256271859860),(776,8707894644217054830756),(783,16040927422),(784,1711436584253612092),(786,14899929281),(807,8855509137451392762054),(808,58491711151697928791387780509860093977),(809,1711473423597674603),(811,111225344864159682288812109),(812,20605326109423714648438051064108302364),(813,12987070831177568067609),(814,15089760920264280948740),(818,279807395833728110513388732462),(820,309519165997544756919495245870),(821,13134644787616005333065),(822,1711436584655921197),(823,13429734148748914294828),(824,307042983687519092713074475052),(829,84627205701971148200394772),(835,1080994217999302828),(836,9445872489157440684189),(837,9298244508218461790415),(839,4095654608808867905580),(841,99136381775375726545518600),(847,1139532216055480440),(853,2292184664665230442980263334379552),(858,36573843218329037118291988),(864,66196547657539709675143308),(874,26643202134),(877,626464763342037829934531534982),(878,9445804941212290506950),(881,124259512541371),(885,37783101282028116576272404),(888,139103322153117),(889,76473450466229845700911272),(890,1777731),(892,636377653311096785366848798888),(895,124809201172684),(902,26296202850665013627265043),(918,127558517186767),(919,9335047910078071242909),(921,1751936540138848260),(922,8117535783463565983901),(923,1769950938648330244),(924,1787965337157812228),(925,999901932352168093),(926,1751958533056086060),(927,1823994134176776196),(928,3318039),(929,1842008532686258180),(930,1581203),(931,1878034033720860692),(932,720662262310903941),(933,3514653),(934,3547445),(935,232759024105024499357919133704),(938,3318025),(939,1085491220019667089),(941,3350799),(942,3547409),(945,76472675441731484377055377),(948,3449113),(950,3514649),(951,3547417),(952,227799103182078234648912281620),(953,262470492037476332793191841836),(954,3547421),(955,3383583),(956,3547423),(958,3219749),(959,3252517),(960,126035128763687424691183637),(961,98967322140813),(962,1769972931565568044),(963,14352044320389790793794),(964,1783483730447679532),(965,14499618272979467206722),(966,1819512527466643500),(967,1842030525603495980),(969,1961803823414759016182111563419314598217376360053566750724),(970,3350833),(971,5111711971772587440219856609452180),(972,3121461),(973,186922681524277),(977,19647258416734943349751828),(978,812139445968763995679974015001),(983,3547457),(984,3187015),(986,257520848090801439051752808456),(988,3318087),(991,3023177),(993,3514697),(995,3318109),(996,14942340130748496445506),(997,14610298737421724516418),(998,139103590539457),(999,1013427027301343385),(1000,92368775725188),(1001,122060220833993),(1002,140754468642973),(1003,12580972226334580670496),(1004,12886270016),(1005,1967554682499624905647561659039764),(1006,3514709),(1008,29319845718415974894657558),(1011,66498890031621679220834417),(1012,93090424349585392206782489),(1015,623994323171112632275012427829),(1016,37782510914157413711216669),(1020,3514721),(1021,7969952822025367265413),(1023,3416421),(1024,279796514173050885457527865361),(1025,3481957),(1027,139104396099806),(1029,2271899778577775274351287710793772),(1030,981897982156210240),(1031,756690509506453525),(1033,140752186753183),(1034,3481969),(1035,118757994471557),(1038,113646922795236373201231937),(1039,5111761502976050173715964948095124),(1041,3449209),(1042,702645111263600673),(1046,963850593599782998),(1047,61964864567030738534408327),(1048,229256563884092),(1049,148569731631237256790002532360),(1054,8264848494286016135264),(1056,725163654659670032),(1058,16980517054),(1060,60147638608557099930869782),(1061,11946737823),(1062,215427258723184498265894936601),(1068,13577884560991651110985),(1073,1031445275377049801),(1075,118211795820703),(1077,1031441426146336915),(1078,34714589253346086510867337332210799097867137384480),(1084,8449599696438547423365),(1089,118210990121107),(1091,84628386370167902683971601),(1093,140754468479149),(1094,34714589253346086510874761345226326171511303700509),(1100,131956496408733),(1101,132506520756425),(1106,515039277887367902867051651208),(1108,62870636581019528467644549),(1109,12987070831176427577376),(1115,123709488275657),(1120,8892362091552025682056),(1121,15053034108739421585474),(1122,16175079643),(1123,1134992872366907445),(1124,111225787599526599590420497),(1125,1878069770868924493),(1126,11806208971939372064785),(1127,132505111371945),(1128,76473413554725100480798930),(1129,4612122903329531953181),(1130,118211795820679),(1131,123708011421849),(1132,37783101241484723672686624),(1133,1139531665762648237),(1136,11363757335096391540756),(1143,139103590260905),(1147,8301994214252627615901),(1148,65289853509024612403519621),(1149,119860593524856),(1150,9298118379386046562428),(1151,8412679134459850465366),(1152,8855513638850856059080),(1153,140752388317374),(1154,122609976574072),(1155,9298239987019668201577),(1156,8892344072205311221956),(1157,8855410051111690846340),(1158,16913186940),(1159,68010268698602297154052241),(1161,77380144857964065217847501),(1168,72543150154257864512987270),(1173,1153060608063275196),(1175,140754468700333),(1177,117661972242516),(1179,756683909819277361),(1180,14647043593583743614985),(1181,633901773527669425848832401556),(1182,12953469100),(1183,110510113488912),(1184,1031423831812767891),(1186,1458348),(1188,80273342496888),(1190,36573843258877928788131872),(1196,132504641650854),(1204,13577312604388730724423),(1211,7305658338148032249991),(1216,12987070831177568526416),(1217,11363464596172608774189),(1221,132506520838351),(1222,122060287959206),(1226,70125630583470471687495833),(1227,1080981019094589574),(1229,1564844),(1230,84627943571747291191779350),(1231,9335047906772287815708),(1235,626473226449950868908974514229),(1236,2892057),(1238,4612194980716792684617),(1239,8449626716386238996644),(1240,11363577188362517651481),(1241,9445872495206701088975),(1242,9335137992516583399625),(1243,3416445),(1244,37783101264009320020279328),(1245,4706086069875033720009534223843460),(1246,4612172460519766851616),(1247,6247229765882245932744864742653958),(1249,130857454428326),(1250,15369306164),(1252,544759509646406076895413289100),(1253,1130524467246309524),(1254,299612925157333125248449970207),(1255,140754468831452),(1256,1013427027905683604),(1257,7969952822025367298181),(1258,7969952822025367494789),(1259,11363757330148387692569),(1260,11363487114170745462809),(1261,1013428674085724296),(1262,977347095474798616),(1263,279807698323500492044639010848),(1264,34155733486830477845659665),(1265,1017927326380392583),(1266,626462042594428500469887541273),(1267,123709958054101),(1268,15973728443),(1269,12550766758),(1271,1139548160047956161),(1272,8449599695888791535749),(1273,1932097572764778528),(1274,279803768797969806450428936209),(1275,127555362717865),(1276,141295566651456),(1277,1360031),(1278,15089945617330784911409),(1279,1458335),(1280,3416405),(1281,139102986444957),(1282,8707894651363880632489),(1283,812187197062818173496804843588),(1284,905303798645293176),(1285,125908511432870),(1286,1017897084441395224),(1287,279803768724115273412132413457),(1288,240188780329896536974230421536),(1289,1445688469493293092),(1290,118211594494105),(1291,3449173),(1292,1589803657569148948),(1293,9335025395928628043977),(1294,140754468831420),(1295,999917878962102407),(1296,111225344855152483302383633),(1297,14698602694),(1298,125906229469332),(1300,279804977834523933116106801160),(1301,8191070527389791625358),(1302,1139548159443697773),(1303,500954135271504611083693451522241779335200),(1304,309519165702284251853182378004),(1305,118761685827743),(1306,139103322210519),(1307,9335137994716210602180),(1308,1126032412893462700),(1309,66498484090646673965162644),(1310,968384434159108228),(1311,860287045972762772),(1312,139104194666711),(1313,111225344864159682556985361),(1314,1153027619291390105),(1315,4462657532085520261415322724122737),(1316,1581234),(1317,12138466567739165966416),(1318,1556627),(1319,5192923331760687188994212902412309),(1320,1076480171736342663),(1321,756693258352181276),(1322,12986944723789791436832),(1323,8560262140434176327816),(1324,1031448572972007557),(1325,3416373),(1326,9445872508949925167261),(1327,1265544484398473236),(1328,12581062299976127127581),(1329,77380144799408473029337248),(1330,122060287959241),(1331,972895731106521223),(1332,7969952819276588228755),(1333,8855464059666629992472),(1334,37782510783538179969622041),(1335,130857454583977),(1337,9335065933273747882144),(1338,11363757331797856657444),(1339,229253879201812),(1340,29319845709414273399390228),(1341,7895931627206777421888),(1342,122060287959172),(1343,1728678),(1344,9335052421375286984858),(1345,139103322153148),(1346,594280135967597276513284178111),(1347,123314344747336099095494722),(1348,25692182676224067458203656),(1349,990910679572783251),(1350,96718234826099056733061137),(1351,703187724824897537175839735820),(1352,77380587377135657128534169),(1353,7896107282439410253896),(1354,562996686424023069),(1355,37782916796576830470152224),(1356,5132068672287477158941551637012628),(1357,37782326334113491791937556),(1358,14020088508101866258492),(1359,1711436584387575837),(1360,7969952819276588228756),(1361,1139532216055480488),(1362,14610298723676822274079),(1363,5192923328738667914020240177209492),(1364,11363649243757330726917),(1365,1715904447135522852),(1366,7969754636151019479173),(1367,8560320698775009566884),(1368,2150116177182228783602249391816713),(1369,711652310518341665),(1370,96718234970215894479208465),(1371,3449161),(1372,257520848090832965900827885576),(1373,14295670812),(1374,999920078253432979),(1376,76171182117838041390874820),(1377,9335065933273747816608),(1378,139100905971886),(1379,8560320698775009263749),(1380,229256563753020),(1381,4612122919274463854624),(1382,4612122918174146920480),(1383,1878056575655550996),(1384,1531274456545533971),(1385,132505044328614),(1386,1139531116677685405),(1387,9335097462319832735945),(1388,9335097462319832735908),(1389,139100905914525),(1390,229254349103172),(1391,66499000721093323551645828),(1393,1409193),(1394,8191192132826470539399),(1395,68010194893611054184792209),(1396,16980517101),(1397,11364045620448124641300),(1398,37782916796576829731733536),(1399,70126147137343278460076165),(1400,8412616123095850721344),(1401,19647332235249631598247968),(1402,19647332235249631598215188),(1403,1531274456545533977),(1404,12987016787981905764384),(1405,16175136961),(1406,37782510954696408232796192),(1407,9445818464106941382829),(1408,16845750444),(1409,176480005750844),(1410,37782916652441848634540064),(1411,12987016787982039588881),(1412,1153060606519271544),(1413,1531345376119529545),(1414,131955757621360),(1415,37782326446708430479990809),(1417,563000536660934676),(1418,4612122914324849532953),(1419,8855464086055177527368),(1420,4612100385330992422932),(1421,1153054011597127849),(1422,3579051200252807127069),(1423,12617949348),(1424,761196308493181061),(1425,4612100396326712680473),(1426,58035080926042198874169369),(1427,9335178530960543432861),(1428,139104395894989),(1429,4612231000715906424861),(1430,37783101282034713646080029),(1431,1080956276055875657),(1432,1044961022799282245),(1433,229254349103124),(1434,972865490979594373),(1435,99136086640987943144570948),(1437,70125667467950870096281735),(1438,103915996954781),(1439,905311496569036933),(1440,626467786025566774630070681732),(1441,279804977834523939713378205728),(1442,99136086627470547662479430),(1443,990912328638914717),(1444,1531279404348022804),(1445,8560320698774472466596),(1447,7379454324941129851014),(1448,1482900),(1449,11363577186163292930073),(1450,2695449),(1451,117660630065216),(1452,900799097895395409),(1453,756691059329900678),(1454,1004420928229703848),(1455,240188175866946180767973277704),(1456,77379554463064067738771616),(1457,186930197864468),(1458,864776896871931929),(1459,154487558414356),(1460,309519165702374330993159348249),(1461,15347983836291233349664),(1462,1531277205324406804),(1464,12101532538946816909380),(1466,7933005263191676231813),(1467,140754468659407),(1468,279807698175895012607363776544),(1469,66499000698570374793134110),(1470,160950945523554989120541605908),(1471,1126004373065261210),(1472,140754468847806),(1473,472918787079029052231194509337),(1474,118761685827750),(1475,37783101264017566357487648),(1476,137454927200415),(1477,84626873647068671813681157),(1478,1711436585125814325),(1479,66498779238544706425299091),(1480,62870636653085369849487502),(1481,18135953568264067204956180),(1482,29319919505397767626555414),(1483,209530558257821023969035115146014697411003874652766212),(1484,1139529467276009619),(1485,990909030104334357),(1486,137454121820307),(1487,117108659953811),(1488,1927573629621936148),(1489,39881383643390443131807643919503704200),(1490,110511590088839),(1491,4868332964281059952614886513688712),(1492,107598235323370277720989717),(1493,8191075032088595030158),(1494,8302007727800288780421),(1495,37782510954696408232853535),(1496,972894627769155717),(1497,186926976696405),(1499,1085493418036633764),(1500,240188175866946180767973294100),(1501,96718234826099057001496593),(1502,68010194889103605864071327),(1503,96718677547953527026221088),(1504,160950341060645181805954252820),(1505,123709488226457),(1506,96718677547953526690521113),(1507,1711436585461653564),(1508,4612172464368527114300),(1509,762659319474267696775185989636),(1510,68725181423645),(1511,9445818464106941358256),(1512,113260906135695),(1513,623989487615691908657435607188),(1514,1531292598487195673),(1515,1031448024424554697),(1516,99136086640974748803276808),(1517,72845455265533977341075592),(1518,127558718374054),(1519,16040542380),(1520,3914970572460414878002624829989001),(1521,1013430327178879174),(1522,118761685827731),(1523,12986944727638283509791),(1524,1139536064949289024),(1525,106115557081245),(1526,1153058958661370015),(1527,36573843402994766265679897),(1528,102767107283366575700705300),(1529,109413353537668),(1530,16912449623),(1531,130857454837935),(1532,70125999545369695016329352),(1533,945858736420978835),(1534,132506252222621),(1535,8855509135252101005502),(1536,12986944720490987782175),(1537,7969898751339095335045),(1538,37783101282034715055530057),(1539,18777495598732707710884520403325591601),(1540,70126147164368727669645445),(1541,12752044179),(1542,1080989262948409417),(1543,141304223498304),(1544,127558516547719),(1545,36573843218329037118275592),(1546,7969952822025031950489),(1547,7121298999746992775313),(1548,99136086640974748669124625),(1549,130568600713360667660787765),(1550,8560320698774204096645),(1551,16175112358),(1552,12953436332),(1553,140754267390145),(1554,1458311),(1555,12483657895),(1556,515043811359164435578936770705),(1557,1581108),(1558,299612925157292575807024316436),(1559,70126147164360480325681288),(1560,139104395911375),(1561,716156463324733575),(1562,954873083440439365),(1563,123709487784083),(1564,137453853196399),(1565,77380144799411771899814089),(1566,968384431541919879),(1567,77380587593330983257538729),(1569,8194885795656482901275589967519776),(1570,16174817457),(1571,5111761501465225093738135687962820),(1572,9445863491304303337649),(1573,139101174472878),(1574,66498779238544706290983045),(1575,1711436585126076507),(1576,1026930674324349033),(1577,140753461821619),(1579,70126147164342885991891080),(1580,2535581005434108737882547497992209),(1581,36573843258877928318304288),(1582,140753663410348),(1583,9335178527112722612397),(1584,1153043562075881631),(1585,125355601207437),(1586,1044961022799544429),(1587,9298240002412830990441),(1588,8855464092651978825812),(1589,42540427933789595742189732397735125202),(1590,15101255893),(1591,12986944727637813354513),(1592,9298185943824139755625),(1593,8191286718314249969809),(1594,131954147115140),(1595,1878069771674361916),(1596,1661896989560578108),(1597,959376134184804486),(1598,139103322226863),(1599,16175087785),(1600,16175112361),(1601,106389641527147772022104089),(1602,15385147569556574478372),(1603,102762421323924269040902169),(1604,99136086640987943144554504),(1605,7859020122464376094840),(1606,118211594469471),(1607,11946737727),(1608,132506990715076),(1609,106115355779217),(1610,123314603042287727034376258),(1611,96718234826097957221376017),(1612,138003206561990),(1613,12986944727639021322271),(1614,139104395968732),(1615,968373436358566035),(1616,869296994543140880),(1617,8855464099249048592480),(1618,1531277205727518788),(1619,12986944727088862855199),(1620,84627943571735746252578835),(1621,16107708528),(1623,65289669037080275546341511),(1624,972895731106570441),(1625,2515281262251981731506388558430236),(1626,139104395968693),(1627,12987016787981905797152),(1628,66498779337646440900501652),(1629,13134644792564009181252),(1630,13135216812939207835715),(1631,106390084249001693230407705),(1632,106115489988768),(1633,1139543211305771167),(1634,515043811359123902082040602744),(1635,8892344075504718618825),(1636,126034354072502719222325301),(1637,8560262142083443335303),(1638,139104395968702),(1639,65894427121817113412665477),(1640,940931148534558564588303261728),(1641,1711436584052072507),(1642,66498779337646440900370566),(1643,1004420927289032734),(1644,122060489285830),(1645,125908377215140),(1646,1135029716073283614),(1647,4706086068968265568331064403099785),(1649,995412629462950021),(1650,140750441906352),(1651,132506050896044),(1652,881519697280694527320983674912),(1653,68010121088617062100770900),(1654,96718234826097957221539872),(1655,13577312605488242360365),(1656,132506319511753),(1657,990910129817288852),(1658,108312969494662),(1659,96718677547955176494858271),(1660,99135754568056224505602065),(1661,56494056015493839417948360825565659140),(1662,9298285036216658690238),(1663,14430150857),(1664,8449622216635707891860),(1666,71335183677961894102401192),(1667,132506722025638),(1668,8117535783463230546077),(1669,176479737282616),(1670,36573843258876829008003104),(1671,13134824933800324931652),(1672,122060287959219),(1673,96716463898127886784397343),(1674,96718677692073663508422681),(1675,118211795820742),(1676,15369552041),(1677,564567156877952006079993413780),(1678,139104395952316),(1679,981902929958609095),(1680,9445872513898734149806),(1681,1139528917520556191),(1682,1031433176117985412),(1683,981902380337037398),(1684,4219251282054889266484086431613062),(1685,132506051076297),(1686,130857119236286),(1687,118761685950662),(1688,1531292598890307652),(1689,75566055071188231870718099),(1690,122060220833990),(1691,160950945671164970507236982804),(1692,1139532215585316984),(1693,9335115471767049961629),(1694,1013429776953188487),(1695,2109568691251464602314677927723016),(1696,1603338648726937645),(1697,37782510954692559136620573),(1698,1085487370991116408),(1699,623986463087002093054058790944),(1700,1013429776952729733),(1701,37782916652445147639250976),(1702,1004420927825969182),(1703,111225787599528250737033264),(1704,9224335917139552092294),(1705,12987070831177568526368),(1706,12987070831177568362525),(1707,4462627823036804602467986711912581),(1708,137454927200428),(1709,118761685508228),(1710,240188780329855988082560630792),(1711,1044957173770666150),(1712,118761685926023),(1713,1878069770600489028),(1714,309514329408746007924895358993),(1715,972894630655205523),(1716,8301994206003068993669),(1717,968391031363379333),(1718,140752589545662),(1719,1945608371512672288),(1720,8560262142083443769477),(1721,117658214146076),(1722,1693419987324641333),(1723,2182537059191931829334084356843591552592367510482770460700),(1724,72845455265533977341075596),(1725,9445858998152183775391),(1726,129757943210148),(1727,53198639737299335484866695),(1728,871608923411475773052359835680),(1729,1080989268317249641),(1730,139104060448981),(1731,7674638256168252850309),(1732,96716463916146683206115345),(1733,12986944721041146249247),(1734,106114818891945),(1735,123709756735703),(1736,120411020517574),(1737,12986944728737324933137),(1738,12986944728738130567197),(1739,122406174444903459155132420),(1740,14362673273),(1741,13872496541111801094197),(1742,4612122919271846379549),(1743,12986944727638752878617),(1744,119687825583426245512011807),(1745,1753256),(1746,117657945710616),(1747,940904556003774102237438550069),(1748,8892362087703735025869),(1749,1080989266169765993),(1750,6198795139783477764230),(1752,1589824000480419869),(1753,563003286044024861),(1754,12986944724889504325663),(1755,1031444175731146949),(1756,105556941905945),(1757,7969952819276588228761),(1758,76473450452711899523522708),(1759,8449622216635707965641),(1760,139102516682909),(1761,299612925157333125248449970201),(1762,762639980793634386975482380341),(1763,10810269458237556883522),(1764,137453853073567),(1765,3925099952609621026552091478920976908415139868),(1766,77380144848956865694474416),(1767,76472970796814341418229908),(1768,137454323122354),(1769,990910679573217413),(1770,9335047914476721061916),(1771,84626873647068122326442006),(1772,1535760462040702996),(1773,1085495068646310064),(1774,12987016787982039638033),(1775,137455128527041),(1776,77380144799411771899830473),(1777,8117540287063193264261),(1778,12953493673),(1779,15033172055),(1780,18135953568264067473416214),(1781,132506319446217),(1782,127558517121225),(1783,140754267545822),(1784,8301958157964865118341),(1785,8449622214436684669076),(1786,8302016733900569125010),(1787,1153054010859184318),(1788,1581222),(1789,8560307182477763969159),(1790,11363577191111296720925),(1791,70126147096801536703266948),(1792,29231214818158094310440266906184670021275999264785),(1793,972883633055670420),(1794,1134999475543613501),(1795,125908511170695),(1796,1135012670489198653),(1797,8449581680390569533588),(1798,137454054547615),(1799,8855337954478413062225),(1800,123159664599136),(1801,70125593703468927116034120),(1802,118761685926095),(1803,761196308224704657),(1804,132504440086694),(1805,972894631594926228),(1806,77380144857964063606808745),(1807,12986944727638753157151),(1808,981900731069595794),(1809,9445746394416664535185),(1810,1080994217999245484),(1811,132505514082473),(1812,900799098364567561),(1813,1017922379920539814),(1814,66498779337617298539855896),(1815,77380144799410672119685280),(1816,11363487114170745462804),(1817,4464621025926817800248),(1818,1139528917520589001),(1819,1139528917520195737),(1820,72846340893922941463986312),(1821,5111761500255745718640966422413385),(1822,8560262138234817020039),(1823,16980385999),(1824,69218862422775455957721223),(1825,8560262142083443753095),(1826,1085493417432424617),(1827,130856783429798),(1828,4612194980717128228937),(1829,1080986520948162764),(1830,1139542661952815261),(1831,77380144857966262831538351),(1832,19647332230746031970844692),(1833,8449581680389965119635),(1834,1139542661952872654),(1836,118761685950599),(1837,77379554490087314904563872),(1838,12986944719391476154397),(1839,1071984269093052582),(1840,111225344864159680946511889),(1841,1135039063399170237),(1842,8560068465856640852101),(1843,77380144799411770892746909),(1844,12953370783),(1845,9445818460806728720560),(1847,8560262141533687521416),(1848,96717644530288698296041501),(1849,118760477499525),(1850,968391028141875336),(1851,17181687967),(1852,18777495616069006712212121279420448798),(1853,529902414494705247877689942041),(1854,14698610903),(1855,65968618546274667738533336743011336213),(1856,8449599694788474675347),(1857,8052809881137044401664887366008850),(1858,574473397533615128922316939400),(1859,716158662683533445),(1860,119860593524904),(1861,968380033428332691),(1862,1062977070777532485),(1863,130857454518438),(1864,1360019),(1865,1022438075987951764),(1866,77380587507702658698567767),(1867,132507124613289),(1869,8117535783463834329221),(1870,139104396026076),(1871,1585320401457225760),(1872,7859069666459330330756),(1873,1581225),(1874,977398225181523992),(1875,15571132591),(1876,1482921),(1877,96716463925153882997776413),(1878,132506520838345),(1879,9445872508950931800237),(1880,1693419987928686648),(1881,1031442526463664276),(1882,707149264137011320),(1883,7895909108658213396501),(1884,500954135271504590834185972977202096439313),(1885,9224448519225938165938),(1886,130857253396681),(1888,2150098845719631791801134525636612),(1891,15973810342),(1892,12986944727637813633041),(1893,25692072022796618007052313),(1894,15973785769),(1895,75566055071195379098886291),(1896,8560307181378184986758),(1897,14647012049144898576388),(1898,1080929887776809033),(1899,8449599694789079015577),(1900,8449599694789079015572),(1901,12752142471),(1902,8892402627796626940069),(1903,1085487370991116421),(1904,21763099804354644795244548),(1905,131957302001805),(1906,8449568167941815607444),(1907,12987016787981436035104),(1908,111225344864159682557190192),(1909,1130524467044843668),(1910,711634717660880919),(1912,981899631222128785),(1913,1008926177124515936),(1914,76473782494107422701117597),(1915,591788537418144567137638875270),(1916,14352044306644888551455),(1917,122060287959187),(1918,1062975420302393508),(1919,711654505246302225),(1920,8744747577974843482260),(1922,139104395698333),(1923,138552827412601),(1924,119687567288493311217205314),(1925,127558517072007),(1926,106390084249006641368277023),(1927,8117526774614708363397),(1928,140754267390124),(1929,963883583378350217),(1930,14020088505352482988085),(1931,14905446628856040955950),(1932,130857454813319),(1935,15089914069593136472110),(1936,140752388079727),(1937,96717644530288698027540505),(1938,8449568166842304110745),(1939,104465551401095),(1940,36573843258877928318148633),(1941,9335065932723052347456),(1942,123708011520157),(1943,140754267414687),(1944,15089733919008555704326),(1945,131951194325124),(1946,77379554490085665703985309),(1947,972895731106242695),(1948,127553147814020),(1949,13134568226422339477509),(1950,8412616123098266935360),(1951,15384967399180247408665),(1952,53199193144132843315757192),(1953,12544240880419003080729),(1956,18610672720312785016853349397329739785),(1957,68010268698602296885616785),(1958,1531270607449260037),(1960,1711436585125765173),(1961,93091309955436014677196853),(1962,1153060609606779071),(1963,140754468716764),(1965,132503634845865),(1966,96718234826099057001693229),(1967,12752167081),(1968,17614096554156082120668585983861948447),(1969,1013398437112578076),(1970,139104395952301),(1971,15385147562959034818633),(1973,84627500890423567606513681),(1975,139103322226845),(1976,1013416030641660064),(1977,1013428127752855750),(1978,8264843959344669401113),(1979,1017931726775984294),(1980,140754468446365),(1981,9445872513899338244253),(1982,1013428674085724308),(1990,12819341489),(1991,106115557138601),(1992,648584321401364505),(1993,7084410015749225414812),(1996,1013431426018943096),(1997,1013429776952729720),(2001,815247201072816276),(2004,1824032070549258244),(2005,130869429999517197809164296),(2006,1531270603892400133),(2007,1085498916467212408),(2008,5111761501465225093730987721425028),(2009,1139542110183596189),(2013,123710025072760),(2019,12987016787981905371153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2710617 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a670d84170a69 0x23ca0bdc5cd18e5 0x3d409f4025804a 0xdf414c413f80b6) (w 0x23a4121c5b70e4e 0x23cc36988e7004a 0x22144078b6c804b 0xb4e3208e5e854f)) (q (w 0x1f421eec51d1b31 0x38a20bc5af09c6 0x361c04245059316 0x1574074459181a2) (w 0x126c25184ed1692 0x1a4c652841900ae 0x1f422d7c3cb079e 0x28a2e6cc4d171e))) (q (q (w 0x24e4769813d0512 0x23d2051c05b00ae 0x14e42aa8e891652 0x34245cb806e8d47) (w 0x10741e783c700ae 0x1dbc2e983d70832 0x1f0c22985511056 0x3b4a1e7c4e91052)) (q (w 0x106c0a181410046 0x1d6c3d983cf0146 0x10f43c387cb066e 0x1dbc3d781cf1966) (w 0x1f0c229882b0ef2 0x8e0b684e91052 0x14ec351828111e1 0x23b446f8c010046)))) (q (q (q (w 0x1e9405c87f9039e 0x237436b88290f86 0x8e1f9804b004a 0x10f43ca89830565) (w 0x2cf447a806f0aaa 0x126c2c880a915b6 0x237c14085dd0932 0x2e420888ed0096)) (q (w 0xa9419488a303aa 0x2e6c17840a3850e 0x10641e38d0900de 0x34346e180a30ba6) (w 0x228c0ea85cd0652 0x1d340e781370046 0x15443d287f91056 0x20a43e183f308a6))) (q (q (w 0x23cc01288dd0dae 0x136c20684070096 0x31ec718806e8047 0x327459740a381ce) (w 0x14041e3850d0832 0x20ac3a680a319e6 0x20a43e183f30aa2 0x23cc01288dd0dae)) (q (w 0x23d426d840d0096 0x8e01188850aca 0x2b5464f831b0fa1 0x1864575819e8147) (w 0x3e45b1867f0bf6 0x17ec74480a300de 0x23ac44288f515aa 0x16bc2af855d1146))))) (q (q (q (q (w 0x103401188e50ca2 0x1dbc47688df080e 0x2084500882b0e9a 0x1f0c1f985510ff2) (w 0x12c47986d71052 0x346a011c8f31b32 0x28e4f883e70d82 0x1f44671808f1e1e)) (q (w 0x101c2068c9f09b6 0x239408e86d311ce 0x1f0c3d281d50822 0x12c47986d71052) (w 0x3e8a18dc06f07e6 0x23c11181191af2 0x14dc47388eb14fa 0xc6c27486d30b5e))) (q (q (w 0x174447688df00de 0x20845008411026e 0x177c24c842311e2 0x73c01185d90b36) (w 0x1f0c3d281d50ff2 0x9446e86d71052 0x4661f9804b11e6 0x338c04780a319e5)) (q (w 0xafc45240a383aa 0x1f44042816317b6 0x18841ab408583aa 0x1034051808482c7) (w 0x3a82042c499080e 0x1034042831b8236 0x46457b88e51b32 0x20845008411026e)))) (q (q (q (w 0x23c41f987c30f4a 0x73c01185df0846 0x237436b88290ff2 0x21602588f3004a) (w 0x237c4468cc311e9 0x26dc41587af039e 0x1b5c41487f91042 0x381208cc04b11e6)) (q (w 0x21421188f11986 0x2374479804b0046 0x27640378119004a 0x108c47885d90e9a) (w 0x126c4518085110a 0x20a43fc80230bbe 0x23cc02586d71056 0x366401288dd039e))) (q (q (w 0x318c066408591e6 0x2dc1808035169e 0xcd4142806f084e 0x1dcc15283291c0a) (w 0x334c668833706ae 0x1034348880711ea 0x167c47388e5080e 0x2140c68d9f0ca2)) (q (w 0x126424d84a30b36 0x108c2ef85d911e2 0x1f0c3fc87a50046 0x20a43d7876f136e) (w 0x23cc36b882b1042 0x4dc476804b11be 0x9446e81cf07e6 0x2ca45ae40238822)))))) (q (q (q (q (q (w 0x1972042cc31193a 0x1ba08ccc950962 0x160c717411d823a 0x1c52142ca631d12) (w 0x9b21e7c6991c9e 0x24e45c543d79b8e 0x3c2400a8738884f 0x196c54781310256)) (q (w 0x1fcc3a5813d0286 0x3c43a38ba10ece 0x129c3338aec802b 0x128e2e48e888263) (w 0x2b2a16fc2df00dd 0x3c413344a78aaa 0x132467545918382 0x16bc070896c8b5f))) (q (q (w 0x78c56140e18bd6 0x16fc070816d07e2 0x3842df8a7281c3 0x3860b681e307e2) (w 0x9522e4c64b11e5 0x19ec15483190322 0x1ebc46c8bc50736 0x7043ba816f0ede)) (q (w 0x87c03741918672 0x84e109806e843f 0x1ba08bc11700dd 0xb9c09043018602) (w 0x49617381248243 0x1ba085c10b00dd 0xb6c037411f823e 0xd9e173836685b7)))) (q (q (q (w 0x1ba1afc2e706bd 0x88c037421b8436 0x8a617382288447 0x1ba1b1c2e706c5) (w 0xd64037435b86b6 0x173658f806e86b3 0x1ba2e9c2e71649 0x2b14037465b982a)) (q (w 0x199e4a0806e8cbb 0x1ba351ccb500dd 0xb9c6ff46c193aa 0x1c066b5806e8da3) (w 0x1ba3adca2500dd 0x31ec037476199aa 0x49e17381268f0f 0x1ba10cc21900dd))) (q (q (w 0x3e3c037460f8c1e 0xcfe19f806e8f2b 0x1ba3cfcde500dd 0x373c03747a59d52) (w 0x1f0651f806e8f67 0x2d023efc2e71a09 0x3074037480785ce 0x6161738184901f)) (q (w 0x1ba446c2e71f25 0xb9c37c48a59ebe 0x152617385488df3 0x8921b0c2e706c1) (w 0x359c037422585ce 0x1e0e17387829173 0x1e5a06fc0df00dd 0xb9c329479785ce))))) (q (q (q (q (w 0x8d617382348ca7 0x48a4a0cb5100dd 0x41c037412385ce 0x151e1738546820f) (w 0x207a01ac03500dd 0xb9c66f481f85ce 0x26ae55d806e9307 0x26ea037c8fd00dd)) (q (w 0xb9c54948fd85ce 0x27dc732841285cf 0x2f82209c23105c6 0x296215dc2bb17d6) (w 0x2a5461549bb8bf6 0xd0c48681f11ae6 0x8ac3cf49c192c2 0x27060fb89c10096))) (q (q (w 0xd9a4e3c79f0095 0x235c7b883b70116 0xd0c4e3822b0e4e 0x239a045c04b1382) (w 0x3cb46b9422b8f3e 0x2584473822b152a 0x22e0458343121a 0x8ae2088e2711cd)) (q (w 0xb264bc808b0592 0xede2bc858b04e5 0x16ec1be87271cb5 0x7e457182d68f3f) (w 0xc7c13882730afa 0x1c9c3cf83b1076a 0xb24350852906fa 0x25c41c98a7b0116)))) (q (q (q (w 0x1914737408b92f6 0x1b2c28c41f980fe 0xb5e20385c70e5a 0xec626f85710a01) (w 0x290434d85e91469 0x269438f853f0442 0x19c47c89488a7f 0x1e7e2e48ac08bd3)) (q (w 0x1b941ef8e0b0d96 0x235e4e885270a7e 0x23e6186836b1149 0x7e442e81c518b2) (w 0x1bbc41d87af11e6 0x149c2f8855108d2 0xce44d089910cc2 0x2706492889f0382))) (q (q (w 0xc3434683651711 0x1e9c40881c50d52 0x227c19c866118ee 0x23ea1b2c925055e) (w 0xff420283470762 0x18c421b843507c2 0x149c42e81fb06ca 0x3aaa0fdc9d11f76)) (q (w 0x13743b08db9191e 0x10d466582310826 0x7e4322846911f6 0x149c63b87a711e6) (w 0x249419c899113a2 0xd1e3468d5883f3 0x7ec0f181f91179 0x3eec4d0887d1382))))))) (q (q (q (q (q (q (w 0x227c46b899113a2 0x2e449f41f98a7e 0x71447c839c83f7 0x2c0c15781c10672) (w 0x19840fd885d11e6 0x249444f83391322 0x23ec26e850086cb 0xd940fc84b508d2)) (q (w 0x235c4e8852710fa 0x3c9a0fcc53f1342 0x1e9c479839d06d6 0x14043f386cf18ee) (w 0x3d2c42e82af0396 0x27447dd85270b02 0x1b3c17d4365924a 0xd9419483350a02))) (q (q (w 0x21f449281f90b02 0x268446b89910a4e 0xc7c47d41f98a7e 0x35b218fc72713a2) (w 0x7e4393831f06fa 0xc7e25a84c083f3 0x3dca1b2c7c11149 0xec67bb84010d96)) (q (w 0x72c1f0c2af1609 0x59e2a281668827 0x140c21ac29b1df9 0x2524111811f0072) (w 0x36e40f240399172 0x1584098411f924a 0x150423088fa83cb 0x12d66f18c8a8447)))) (q (q (q (w 0x130626d851d1961 0xf02281c69b17fd 0x37d42168547004e 0xf7c7428d0109be) (w 0x399a29fcbd71b7e 0x1704389476183b2 0x3a7c3e547c18dbe 0x4e607a81390e72)) (q (w 0x262445f85e312f9 0x2245fa45e392de 0x293c4778bf08113 0x303c71f8f2b1e22) (w 0x32ea452c5d10db2 0x13da46bc91d15e2 0xbc4277877b0dce 0x3e4192868d0422))) (q (q (w 0x17f401a8ecd16a6 0x2294493845b11ae 0x20ac3a6891f1222 0x20844db87ff1402) (w 0x18e436b8827102a 0x249448a85d10816 0x39c1748364864b 0x22245f88eb1178e)) (q (w 0x15a43ee8821106e 0x26b440287ff1006 0x245431c891d11ae 0x148c4c64365924a) (w 0x1f64188886908b7 0x13de49280350b6e 0x148c53e8f631559 0x1b9e44485b710d2))))) (q (q (q (q (w 0x1b9c07c8f4d0649 0x2a5436b88211402 0x249c1b2803509ee 0x17442db840b0c72) (w 0x24943ec83b1122a 0x31f47958d20864b 0x1b640ce8c0f1c7e 0xc962e885b7064a)) (q (w 0x16dc19289e7122d 0x1914537432591ba 0x1fb42d543658802 0x3a8c47943b18f16) (w 0x13de5e680888817 0x2522205c6d30815 0x8bc6fc45ab8e8a 0x23ca117c5ab11e6))) (q (q (w 0xb9447945ab9642 0x3b543f846e79842 0x26941be83b50e4a 0x9c60d8835304e2) (w 0x33044d28d651941 0x1b9c12c82710702 0x261c2d5889f0362 0x8be11788170a46)) (q (w 0x2692138c7211115 0x227c0d582710fe2 0x7cc42e84ad03d2 0x8bc37381f7130e) (w 0x184a0f9c40b12f6 0x8be1ed86750c8e 0xd4e167872519c9 0x25f204fc02f013d)))) (q (q (q (w 0xe0619a83331baa 0x1bb45c6845d0cdd 0x86c30d440b866a 0x3b7c21b45ab8c96) (w 0x31e4464466f8c8e 0x110c26a82928ceb 0x3a1c04789c90892 0x79c0038005021a)) (q (w 0x2e047c686ba8dcf 0x2c643c08d628d77 0xca46a3477b8aba 0x166c0d581e9075e) (w 0x5fc1938c45108a 0x25e41be808b0e4a 0xdd4449417f9232 0xc9e6258beb12fa))) (q (q (w 0xc9c34c8c531b19 0x25c447383530f2a 0x246439282c906fa 0x25ec0bf887312f2) (w 0xb260888ee482ff 0xc9e26d8f251b45 0x165a1a9c3811231 0xcf43a3478188c2)) (q (w 0x118c2418e208f2b 0xf7c3258a050866 0x1dc26e86cb0a56 0x368a03bc32710d6) (w 0x9ca03bc07709b6 0x2f5c2be8d3d195e 0x3ccc0358ed707be 0x14ac03b87fb10d6)))))) (q (q (q (q (q (w 0x120e25c8cae864f 0x1f66035863d1c79 0x14ac3fd886b1e66 0xf023f6c3df00ee) (w 0x1ae21b842d00d6 0x1f661ef852b0fb1 0x10cc2cb8081100d 0x1f641e0844d078a)) (q (w 0x191c0358461099a 0xb2476b87fb0fda 0x21ac29580770cb6 0x19cc081406b87be) (w 0x21ca03bc5970dfe 0xb26449897d06ea 0x196e35986b70e25 0x196c3088239060d))) (q (q (w 0x9c090808301ba 0x13742a085431c16 0x133426884b700ee 0xf7c219842d08c2) (w 0x374206ec64700d6 0x13742a18e0b0066 0x336c44d85970067 0xb243398c908a87)) (q (w 0x1ac1ef86d30802 0x15fc70842c981ba 0x196c2a180dc8cb7 0x242469342c98592) (w 0x15f43698bd707be 0x260c70542c98592 0x150e1ef8079004e 0xb26164840101b9)))) (q (q (q (w 0x196e0258e451289 0xff4234803300ed 0xb2406e889b0c8e 0x23042cb403399b6) (w 0x23f4365806d045e 0x151c0918e0b1b7a 0x1ac1ef8033000a 0x302409040338c8e)) (q (w 0x13fc28386cb09be 0x191c03583df0066 0x1b471c800c8067 0x137436883c3045e) (w 0x13fc43c8a8b0d96 0x376019864707be 0x1b441e184b71c81 0x191c1ef84df1c42))) (q (q (w 0x3425b8b3a8247 0x20c11c862c8593 0x2abc30984d10d66 0xf041e28433085a) (w 0x1ac0918e0b0212 0x3742c585790592 0x20e1ef86470066 0x15e404185430cdd)) (q (w 0x191c1ef803301ba 0xb2440784468067 0x382c2f286cb1c42 0x22e4323811d1542) (w 0x1da041c3df0066 0xf0c21684ff099a 0x191c1e08441088e 0x20c1ef80331172))))) (q (q (q (q (w 0xb242618e4281bb 0x203c36586c08593 0xf7c16480dc878b 0x3763238033078a) (w 0x191c1e286cd17e5 0xb261ef80331172 0x68477f81c710a9 0x35bc47441a18356)) (q (w 0x21940d081430ede 0x1b4022804b0932 0x1ac164843300a6 0x382c0738bd70106) (w 0x13fc2a285410aa2 0x113472184d109ba 0xcc45c83c501ba 0x10ca041c3df0c8e))) (q (q (w 0x86c6d18403053a 0x13fc2a08083155e 0xf1406e84dd089a 0x191c1ef80331172) (w 0x20345bd88888067 0x16342bb80768107 0x137c26e8e2080ef 0xb3c39285bc81bb)) (q (w 0x35ec358871a8343 0x1ae42488076853b 0x2ca451b871d1d3a 0x149c32383df0ce6) (w 0x137409140778066 0x28e41b18b7e8247 0x15e42a0854519ce 0xca164c99b0dbe)))) (q (q (q (w 0xcfa1b1cc8107ba 0x252219fc8f300da 0x8663ad82190216 0x23ca1e2c99b0e29) (w 0xd8c1eeccdb0436 0x1a7c25b807687fb 0x166c14e407786c6 0x367c2ec836b117a)) (q (w 0x20e43d787f91a2a 0x197c0e78f151076 0x1c542a08fae853b 0x24941bb872519ce) (w 0x186c3628677053a 0x191c1ef8bb7155e 0x261c274841113ba 0x154428e897b0a4e))) (q (q (w 0xcc1b18077134a 0x88c611429d87fa 0x184c3618e6b0d8a 0x1c941ef867704de) (w 0x9be3238363053a 0x6862cb81a111e5 0x23ec73582cf11e5 0x9bc16481a10b16)) (q (w 0xff429386470e4a 0x686019836300ee 0x16742ef8aab06ad 0x2b2c3d387f30b42) (w 0x36e419a81cf1592 0xa7410381a1124a 0x27742a88077134a 0x261c4a384e90822)))))))) (q (q (q (q (q (q (q (w 0x14741b1897b0a4e 0x94a03bc3fd0066 0x1d3442e8a750952 0xd5c5cf883b198a) (w 0x168c1d085df117a 0x1e9c3f985a10b3a 0x251c2088ac91596 0xe820d0c3351332)) (q (w 0xcd40e78d1506e2 0xa7652d82ee84df 0xcd44ee8db91425 0xd8c274892507fa) (w 0x29d2164c4110066 0x9bc405832d0f32 0x331442e82c91b12 0x1e2c45e87a1173e))) (q (q (w 0x251c2fe85a10b46 0x15842aa83351332 0x27746dc81cf0342 0xff420884e9124a) (w 0x261c350851d12f6 0xb26019852706c6 0x177419684a11015 0x1e743a687f91076)) (q (w 0xe82128c25114ea 0x1fe43d385dd04a6 0xcd4177879d14b6 0x3d43c9432d839e) (w 0x1dbc3a68d8905ee 0x12842ee87fd0f5e 0x1c3419a8251065a 0x8bc06e4251839e)))) (q (q (q (w 0x1dc1ef8ed91d26 0x2e4c6628eec845f 0x8ba196c0e70212 0x21741968e931bd6) (w 0x15542b082c904a2 0x1a841ef85fd0342 0x14744bd8999128e 0x27740e78db900ee)) (q (w 0xff419a8527130e 0xcc1b184e9124a 0x12a478441a18822 0x1643fc87390bba) (w 0xbdc419879d00aa 0x12dc42e822f01ce 0x26644a3849909a2 0x73c6dc870d066a))) (q (q (w 0x13a420889dd124a 0xd8c4bd8527130e 0x1561fe80330a3a 0x227a02cc29d07f9) (w 0xa940d0822f94da 0x15402c87a70742 0x73c1fe8db9066a 0x13a420889dd124a)) (q (w 0xcc2938363130e 0x15474e89a480ab 0x156103807706c6 0x166379872b187d) (w 0xebc1da817d045d 0xc7432d41a186ee 0xebc1da817d06ce 0x48c76c81a106ee))))) (q (q (q (q (w 0x13a420889dd0b7a 0x26941038527130e 0xd8c323807700b2 0xf7c72283fd0066) (w 0x1c9402a82cf043a 0x336c1b188f300aa 0x2f5c18f88f68067 0x6d44c3889f117a)) (q (w 0xcc49281cf0382 0x390a02ac06b10fa 0x2eb42fc89490b92 0x2f5c18f852707be) (w 0x252202cc033130e 0x1de0358121067e 0x137c03b863d1811 0xf7c27f85070d96))) (q (q (w 0x16402a89870a4e 0x382c3c1843480ef 0xe401680cb059a 0xf7c00280731b0e) (w 0x1541c989e50356 0xcc5eb831f0a4e 0x261c03b84690156 0x6b445e81bf10ba)) (q (w 0x1ac43e8059113e 0x3ccc5d58e52805b 0x2ac01680a100ce 0x1dc2be84690a62) (w 0x6b40df88bd10ba 0x2f5c18f8059113e 0x21f401989870a4e 0x394a016c1ab00d6)))) (q (q (q (w 0x19c24140398212 0x122c2f4842e80b3 0x12e40558cc5058e 0x1f9c41780dc80ef) (w 0xe403b83b709fe 0x6ac01989a107be 0x22f40e6885d00aa 0xb40e1889f036e)) (q (w 0x23ca03bc06b10fa 0x3745a340a18862 0x6ac019882f04e6 0x6dc45e81cd10ba) (w 0x21f401681c3113e 0x355c523412180d6 0xffc05041239e66 0x48c03381210972))) (q (q (w 0x1540d580331342 0x6dc45e81cd10ba 0x21f401681c3113e 0x314050406780d6) (w 0xd040ac848b0302 0x2ac6628c93058e 0x19c1db84fb0972 0x217402a81ab0066)) (q (w 0x227c0db88bd039a 0x1ac43e802d0386 0x122c050406780ee 0x1540d580d1058e) (w 0x3a041db80ab0972 0xcc0e1889f00ce 0x6dc45e81cd10ba 0x1de035887d005a)))))) (q (q (q (q (q (w 0x1dc15d8b910349 0x3a041db84b90156 0x227c033810902ae 0x6dc0e1885d117a) (w 0x6ac02a802d039a 0xb6035887d0066 0x1561ef85fb0f3d 0x2822033c0330b1a)) (q (w 0x10fc03340778236 0x28474080768143 0x164c04f8aae818b 0x141c74989c90856) (w 0xf7c0508e81018a 0x27e224843f03f6 0x2822050c10900ed 0x23ca005c00b000a))) (q (q (w 0x2e7c4a440c580f2 0x2e04f800b018a 0x62c03682250699 0x184c014846f1292) (w 0x3a4c21580dd155e 0x3a041ef85071db2 0x1dc019800b076e 0xcc00583b71d02)) (q (w 0xcd4507893e8017 0x24942a8858d134a 0x3a4a04fc87d1b72 0x261c04f8e8100ee) (w 0x268403583df0a4e 0x274c50440778066 0x1de36580770072 0xf7c2c5858d0f3d)))) (q (q (q (w 0x282204fc0770066 0xe601c809f10f2 0x3a042c5858d1581 0x10ac55780291412) (w 0xcc1ef80770072 0x16ac73182fa8073 0x1de479803307be 0x3a0416f858b0b1a)) (q (w 0x1da04fc039023a 0x162c2c68ac10d9a 0xe408e803307be 0x203c50440c58856) (w 0x10ac04f80c51d26 0x27e01c811d07be 0x2a842c686cf00ed 0x47404f85071c16))) (q (q (w 0x19a01cc3df0072 0x1e44a48e810b16 0x1dbc0a0804b00da 0x4bc2d185dd0ffa) (w 0x1ac43e8eb312f6 0x12c445e8053005a 0x7b442e80331342 0x2c0eb81f1130e)) (q (w 0x2692005c0a10072 0x50c3b38795030a 0x227c0788053005a 0xe6035887d0016) (w 0xe4479806d0431 0x1f4c70a8e4a8073 0x218c019861108d6 0x3a42033c51d09b6))))) (q (q (q (q (w 0x23cc50480670472 0xe44bd8eb3004e 0x15601980548073 0x1bec37b823f0a5d) (w 0x22e427f8db90096 0xa413d8a0909be 0xf7c2e48aaf0c26 0x19e01c806b10fa)) (q (w 0x8e411d86810505 0xb94183893d1896 0x36e4025807f013a 0x382c0138a091172) (w 0x15403386cd0d96 0x2c035887d07be 0x85c61040278072 0x11ac325861b05ca))) (q (q (w 0x22e427f8db90096 0x1ac43e83df09be 0x1de03c804a80cf 0xe401380671412) (w 0x8e416e89ae804f 0x2c1a033ce6906f6 0x4bc2d1813b1352 0x12c49f8067117a)) (q (w 0x1ac43e8db901e2 0x2c44f8053005a 0x261c28e897b0072 0xcc4d080270a4e) (w 0x42c33388f28017 0xe403b8a090016 0x9e2e484328017 0x2f5c18f85c9086d)))) (q (q (q (w 0xcc1ef89870a4e 0x36443c040398016 0x4c400a4067885e 0x14742008066802b) (w 0x26841ef801512f6 0x1ac43e89470066 0xf74005802d1332 0x15444d280390ba2)) (q (w 0xdcc025406782da 0x1ac43e80671b72 0x152033c3dd0016 0x19c02ac89f0b16) (w 0x19c19e805480cf 0x5202ac3dd134a 0x227c166833d0096 0x251c0f084f901a6))) (q (q (w 0x318200ac99910fa 0x543988bff0d3a 0x20e43fc8fc710ba 0x168c45e83850dd2) (w 0x26842e889bd0b36 0x23ca00ac87d134a 0x3a04799811b15de 0x101400a8565113e)) (q (w 0x30bc23784630cbe 0x336c560861304f6 0xb41ef85fb0c7a 0xf744d280330016) (w 0xe402a886312f6 0x6141ee401580d6 0xb600a806b10fa 0x147434f83fb004d))))))) (q (q (q (q (q (q (w 0x5400583df10c6 0x2c016897a8017 0x1b643858f548017 0x14146d48e88802b) (w 0x78c2f8402781c6 0xe63918df6805b 0x1d0a02acc6d1b31 0x12b40e840678082)) (q (w 0x1d2461987d080ef 0x23a204ec15703a6 0x237419a8055153e 0x3004471409f804a) (w 0x15842aa87730e6a 0x2e34376826b0aa2 0x33dc1d0839b050e 0x237c02588ed037a))) (q (q (w 0x1b4c473805511d2 0x221401288dd066a 0x2863f987a7013e 0x219c013c0270265) (w 0x28445184f50dae 0x1b4c473804b1042 0x23aa050c09f110a 0x81c300865f1afa)) (q (w 0x1b5c31882ef171a 0x9446e83350096 0x3a22050c0a114b6 0x144c2e385c11c36) (w 0x239c26d851f0222 0x9ac5c640c58da6 0x230a06ec3350742 0x2e34376826f1802)))) (q (q (q (w 0x1e143d081cf066a 0x237c47684670f1e 0x345419a83a1050e 0x237447481cf01ba) (w 0xc22085c04b004a 0x27fc28c851301ae 0x12c67b88a30b96 0x239a06bc36b11ba)) (q (w 0xaca08ec6d30fa6 0x3a7c64a82530942 0x4742cd84a70bba 0x1e3c085879111c6) (w 0xa1c06e80d70e7a 0x21940e78d150742 0x20a43d787f9018a 0x27c44280a11056))) (q (q (w 0x23b401288dd066a 0x15447488df0096 0x27e36988e709b6 0x26aa050c5c30945) (w 0x239a04fc09f02da 0x2a7a013c6d3004e 0x9404f88851c12 0x27e372805511d2)) (q (w 0x33f43e986df004d 0x234c6d9836b0b36 0x12c36b802511ba 0x1b4c473805511d2) (w 0x27c41a88230dca 0x338c5f287d0818b 0x147439a8a670802 0x27c43e840d789b6))))) (q (q (q (q (w 0x1b7c2e0815f0636 0x4cc013804f0af2 0x18c416b80d701c6 0x208c06288850dae) (w 0x239c025809f106a 0x8c64640278da6 0x23c409981cf0502 0x12c6e0808511ba)) (q (w 0x15447488e309b6 0x23d471b88650b1a 0x13e36988e7004e 0x2160428c311545) (w 0xa04011859b1a69 0x12c04288f10266 0x9c47a86d311ce 0x13c44281c311c6))) (q (q (w 0x96a04fc05511d2 0x21447882810b36 0x23d436988e70096 0x27c43288e3004e) (w 0x221402a88e90392 0x9446e404f809e 0x1b6a027c04f00ab 0x345c2018d1f0b82)) (q (w 0x147401388f51436 0x1b4c47384db009e 0xc7c2f7402791e6 0x21619582f0809f) (w 0x18e0318dad01a5 0x23c04a8ae50fa1 0x9f439d82bf00c6 0x26c41ad40638b96)))) (q (q (q (w 0x28d426b409f8652 0x12bc04340c5804e 0x35e07c8f6a810f 0x26c2085c3351e7d) (w 0x476415874d066a 0x12c47281219d62 0xd401288dd004e 0x23c406288f511e6)) (q (w 0x1c0a091c8e310ca 0x145c050867f1932 0x22142ae88f506aa 0x70c2ea88a311ba) (w 0x12ac3288023039e 0x48c47485370502 0x20ac414876f0ff2 0x23c40898eb11b32))) (q (q (w 0x238c46f804b11da 0x219401388e511e6 0xd2098ce9d0047 0x9c472855d1646) (w 0x3a220c0c05502fb 0x1a4446287231226 0x1b4c473898b0c76 0x604474818591e6)) (q (w 0x2194011813111ea 0x1fcc3bd89c48047 0x2394471804b00ee 0x12640314131804e) (w 0x1b4c0f388a311ce 0x1fcc4428f0d0baa 0x211c06f877b152a 0x23d4474855d0262)))))) (q (q (q (q (q (w 0x9474e818511ba 0x2394479804b0d42 0x2602031c023004e 0x16dc48740df8956) (w 0x2a546c788851d12 0x9c472804b006a 0x23a40fa852315ce 0x3ac441487f901be)) (q (w 0x239447188f10096 0x23cc0318d990046 0x112c1844131804e 0xdac0dc88a30b72) (w 0x2f0c19a83990742 0x71444281eb006a 0x8c0988847126e 0x23a441587af1b32))) (q (q (w 0x3ac441487f901be 0x23cc03188f10096 0x15401388e511c6 0x31606288f48047) (w 0x172c0aa40df8046 0x552098c19f06ba 0x4c4340867f0142 0x6f442388851146)) (q (w 0x23a414080771b2a 0x20a43fc88dd01be 0x239447188f11d62 0x366401188f50096) (w 0x9401388f300c6 0x1f441ed83be8047 0xc7c16c81db085a 0x17ec2a585210a16)))) (q (q (q (w 0x1362031c4010c7a 0x121c76f80290596 0xf8c6b884331de2 0x37ec52881da8053) (w 0x17ec5f280290fa2 0x18c2008ebd0c7a 0x2b5c3968e888053 0x21940be88f50143)) (q (w 0x23742fd80290a4a 0x946d1806311d2 0x100451180230c7a 0x3362011c0231b46) (w 0x28206fc4010b36 0x8c06f863d0bf6 0x4c62e980348143 0x28447a855d004a))) (q (q (w 0x37c014852510ca 0x2394011806311d2 0x1a4409940a1804e 0xd43bd88210dae) (w 0x9c47288f30096 0x3a3427640df91ea 0x20d41318a170cee 0x79c37689e90f2e)) (q (w 0x3b2436b88470266 0x1fcc410888501ce 0x2a5419a8b1910ca 0xd45fb8b150ef6) (w 0x238c011859b0096 0x239447a855d11e6 0x28446e80df004e 0x1be432e40df804a))))) (q (q (q (q (w 0x2054353865f033e 0x44c75884ab104e 0x1a4434e8f5711e2 0x8c2cd804b0d1a) (w 0x23cc05088e30bf6 0x1be40cf413381be 0xa5c13180350d02 0x3a747ab89e917fe)) (q (w 0x18a4011859b004a 0x174406f81330bf6 0x98c3718e8881bf 0x4ce2fd86810cfe) (w 0xec423f849d0d4d 0x4cc47a85590772 0x209c4db881517ee 0x23c40898eb11042))) (q (q (w 0x8c46f804b11da 0x23cc05088e30a12 0x101c06f802711ca 0x61432f85fb0c4e) (w 0x2082089c0df11d2 0x23c475880f914ee 0x1f7c2918edd10ca 0x33d415e80351df6)) (q (w 0x184c30a83c7006e 0x8c2cd804b0226 0x239447980a111c6 0x189c06f88e9004e) (w 0x144a01bc5fb1e32 0x1e5c30a41138a46 0x7ac53e810d103e 0x9434881230a46)))) (q (q (q (w 0x23a42fd80230b36 0x2214372803701be 0x2394050804b152a 0x37c47480c5004e) (w 0x35242f84037806a 0x148c0fa8a7d17c6 0x284011859b0246 0x2ffa062c0370c76)) (q (w 0x174455a80df86d6 0x10345ad814c8267 0x48c062852303ea 0x31601b863b0142) (w 0x1cc44e68e771145 0x23cc02586e5066a 0x3bd2091c8e911ba 0x301c1cf417d9b92))) (q (q (w 0x16940de89cd14aa 0x1fe441587af0b3e 0x228a0c0c6d71052 0x23d40c086d902fa) (w 0x237c02588ed0246 0x8c2cd802711ca 0xd446e88f111e6 0x187c5ff412391d2)) (q (w 0x166c062812306d6 0x18c405088e30046 0x31601280370c76 0x9c472804b1bf9) (w 0x48c06288848247 0x1d3401288dd006a 0xdc31886d71056 0x37c2062c8f30096))))))))) (q (q (q (q (q (q (q (q (w 0x39f471086c71712 0x30dc0898bc314fa 0x1a3409988e90a46 0x211c06b8e6110ca) (w 0xd40918885018a 0x8c2cd802511ba 0x1dbc3d7863b11e2 0x209c40a882b0e9a)) (q (w 0x12c01b86310dae 0x9c47280a111c6 0x9a44a6402391e6 0x9c15388e4806f) (w 0x23cc0118d988143 0x221419c8b128047 0x8c2a8802711ca 0x39c4a040c580aa))) (q (q (w 0x22140258a95018a 0x3a22062c02711ca 0x8c2c185731c7e 0x262062c0c511ea) (w 0x30dc4d987d10d9e 0x16d429184090e3e 0x11b45e188e68133 0x3142c285751d12)) (q (w 0x4c443241238046 0xe4c2a8858711ea 0x48c011802711ca 0x2cc2062c055018a) (w 0x1b5c27682070c62 0x1d344118a1705de 0x1bb441d88350bf6 0x23cc01388e5066a)))) (q (q (q (w 0x237402580230aa2 0x3332091c035004a 0x39c4478813186d6 0x177c3d3859b0956) (w 0xccc1208b330bb2 0x239402581c901fa 0x5f601288dd004e 0x2ac51581790139)) (q (w 0x211c0de88651146 0x154476485df1906 0x12ac2e3802511ba 0x208c75888f2813b) (w 0x30c4478809d0fea 0x22142bd858f1d12 0x1544025803502fa 0x238c06288e90046))) (q (q (w 0x48c04488e711ea 0xa204ec02711ca 0x135c04e85251cfa 0xa601380230b2a) (w 0x22140258a610141 0xa401a802711ca 0x2bf401a40298ba2 0x228c2c781bd11ea)) (q (w 0x15042e385cb1d12 0xa401185510b36 0x23d42e98864818b 0x1cb45328e4d0a4a) (w 0xd42fd863d1d5a 0x8c2a8802711ca 0xcd40b14023813a 0x314011412388ee))))) (q (q (q (q (w 0x23cc6cc80290726 0x18c473402380aa 0x27401188e908da 0x300c61b87d08047) (w 0x7ac61e81eb0a4a 0x236478a820e8053 0x19842ae8d63190a 0x2992031c1bd136e)) (q (w 0x27629285d90b36 0x220c5ba8c3d0fa1 0x1bfc2618994818b 0x256467885c70d96) (w 0x10042928d2b1b22 0xcd456441638c82 0xf3c56d41798aba 0x5f6261867914ba))) (q (q (w 0x169433241819d12 0x23346ee8a2106da 0x1ebc3fc8815156a 0x20ac41488270aa6) (w 0x36ac25886d70b32 0x23ac46f804b11e2 0x58c01388e50046 0x294c46e884711e6)) (q (w 0x3140d581e903ce 0xa601488e902da 0x30c438e86d90301 0x6062cd8d2a818b) (w 0x23ac2ae85ff1aa6 0x237447981cf0046 0x12c01388e5004a 0x1a647b28262830b)))) (q (q (q (w 0x17043e08a8102c2 0x1c74062857b09c2 0xa4432818511ea 0x347c34b86dc818b) (w 0x16142ba8e8902c3 0x13342db87230bde 0x31606288e90a42 0x6162db852114c9)) (q (w 0x97c14683170cc9 0x3c8c68686af0d5a 0x209c40a882b0f5e 0x1b5c41487f90bba) (w 0x10046c841a1839e 0x154c0d089371de2 0x237c0258dab0b32 0x314478802311d6))) (q (q (w 0x23a401288dd039e 0x219401388e5030a 0x3bc20d2c4990052 0x154c0d089371446) (w 0x36ac0d28599084a 0x23ac46f804b11e6 0x73c06288f10046 0x614474802511ba)) (q (w 0xa4432802711ca 0x87c20b41a58932 0xc5408382630602 0x329c21e87731e3e) (w 0x2b405382a91146 0x253479188470156 0xdac0998497006e 0x237c47685030d36)))))) (q (q (q (q (q (w 0x3b9c41587af034a 0x36ac36b88290ff2 0x2394479804b0046 0x73c06288f1004e) (w 0x9446e818511d2 0x112421f802910ca 0x1d3404f83fb08e6 0x8c6d586d71056)) (q (w 0x9c47288f30096 0xde0148865018a 0x1b5c415874d013d 0x30a406a8ee0813f) (w 0xa9449b82af1146 0x4642ee81a1172e 0x304c277803f0aa6 0x23b407c899d041a))) (q (q (w 0x104401188eb11be 0x1ffc500882b0ede 0x20a43fc8ee71042 0x9c472804b0dae) (w 0x11fc3c540ad839e 0x4643a985dd0d4e 0xfc79d855300c2 0x280435a8c1309de)) (q (w 0x209c40a88210ffe 0x1b5c41487f91dce 0x97416a8d2881ab 0x14039844302d6) (w 0x7541138687000e 0xc043d9818904f6 0x197c77180d501ce 0x27c75c8703108e)))) (q (q (q (w 0x23b436c80371c9a 0x73c20888eb11be 0x209c40a88290ff2 0x9c472804b0dae) (w 0x23cc0118dab015a 0x23740c288e9034a 0x219406288f1004a 0x313c73c40378052)) (q (w 0x198465f8d5300c6 0x1fe47738821136e 0x18e0e786d71052 0x39c2758d0f0601) (w 0x3934381865f01aa 0x166c2e38eb90bb2 0x23d436c809f006e 0x1fe440a80ad00c6))) (q (q (w 0x208441488270ffe 0x6944798dab0dae 0x23740c288e9039e 0x237c02588ed004a) (w 0x9c472802311d6 0xa443284110a12 0x23ca014c0c511e2 0x196201bc0231b56)) (q (w 0x2c2c38140638956 0x238c01388e506b6 0x1ce500802311d6 0x1d4c5b8807700bd) (w 0x3bc11e87370f96 0x18d46528acf01f2 0x1c1203bc6631402 0x1c7c520819d1f66))))) (q (q (q (q (w 0x10403b409f8b0e 0x1de31a84ab0832 0x1dc056c0ff1551 0x1cc04f88e91912) (w 0x197c33088f50db2 0x1d3461a88df11da 0x1fe43e188211056 0x9c47286d71052)) (q (w 0xa447186350096 0x9446e802311d6 0x1b5c41087ff0c0a 0x18d40138c350096) (w 0x8c475802911c6 0x2974397407391e6 0x30c438e8f051a3a 0x23d2062c07311e2))) (q (q (w 0x1b5c41080c51ac6 0x30d402588f301c6 0x2394014802311d6 0x183414240c5804e) (w 0x35643281eb0a46 0x38e01180e311e5 0x1b5c47a88cb1041 0x12c34888f31482)) (q (w 0x8c475802711ca 0x314474807311e2 0x1a4a077c02901c6 0x54a07fc41f08ea) (w 0x3b443281eb0a46 0x30d43ff88df04da 0x39c06288e90042 0x280401188eb1692)))) (q (q (q (w 0x38c02586d71042 0xa4471802711ca 0xf5a076c8f300a6 0x23d469880ed01fe) (w 0x23b410380210c1e 0x1cc4788c3511be 0x1ffc07780c511d2 0x2d2407388290f86)) (q (w 0x2084500802311d6 0x38c02588f30dae 0xa4471802711ca 0x2ec05e83a081db) (w 0x30d407686088177 0x1ffc01188eb004e 0x12c47986d71042 0x17ca05ec02901c6))) (q (q (w 0x7ac29185b70e46 0x3cfc56e88650aa2 0x9c61a88e5066a 0x1cc478802311d6) (w 0x1b5c41080c511d2 0xa4071804b11e6 0xaac06a40ed817a 0x2f407688f50e52)) (q (w 0x12c47986d71042 0x23ac0138c3511ca 0x23a403988f10046 0x15401480e3018a) (w 0x16dc69540299b46 0x1a8a039c46d11ce 0x15a456e40bd8b6e 0x237420a80bd11ea))))))) (q (q (q (q (q (q (w 0x239c0148885004a 0x8c4758c3508da 0x9c47286d71042 0x1cc07188f30096) (w 0x1ce0798b48804b 0x12c47180e3046d 0x23cc2af802311d6 0xa4442802711ca)) (q (w 0x239c0b180a0817b 0x23a405e802908da 0x6046ca40a1804a 0x239c01488850fe6) (w 0x2f401388e508da 0x2f450080a0817b 0x9602a802511d2 0x1fe4471809d054d))) (q (q (w 0x208441484ab1402 0x157c0e486d70b32 0x221401388e50096 0x23cc23688e70052) (w 0x276012803711e2 0x23ac47a8e051539 0x9447880290046 0x11b453288e68143)) (q (w 0x27447485210b6e 0x13a05ec46d11ce 0x14842db871f01b6 0x23d42b480a0809f) (w 0xa4442802711ca 0x197404c80108143 0x1c7c06d829f1eae 0x23c42db8a41033a)))) (q (q (q (w 0x219429189b70142 0x2084500841500e6 0x9401b88f30dae 0xa444280bd11c6) (w 0x9c472802311d6 0x239c04e88e90096 0x15cc008402388da 0x8e01180548023)) (q (w 0x19fc1394025856a 0xa608d80a2804f 0x26144d181cf177d 0x1e9201bc92310f6) (w 0x12e434804b061e 0x8a02ac2170045 0x1e9401140738c92 0x21dc31b886e8133))) (q (q (w 0x28619a8c76813b 0x21a443b88210132 0xdf402586d706fa 0x2a545c8885e8147) (w 0xfcc029841d0932 0x85c70382490542 0x8c431f8ecd1a32 0xe641528023141a)) (q (w 0x6e43d787c3107e 0x253441588290356 0x218436988730dae 0x2f601a83350bf6) (w 0x3b3443a871113cd 0xdac1cd80231566 0xd419a838f0096 0x21c4685837d10d2))))) (q (q (q (q (w 0x12c1c7899b017a 0x28c1b5837d10d2 0xe2c7898c56806b 0x18fc68c8217135e) (w 0x21c401a80230462 0xdac05185fb017a 0xe3c1be88690096 0x14847a540359336)) (q (w 0x17ec3698a0c8147 0x1a8401a8a6b0c72 0x2f66408022806b 0x386443784011b49) (w 0x21dc43286370462 0x2f601a887b017a 0x3162338c01074d 0x91a06ac2310045))) (q (q (w 0x190c7ad80db8426 0x266c1c380d50046 0x8a071c03510f6 0x3be2db80ed87da) (w 0x1b4c43989cd10ea 0x21ec05e80e3066a 0x12c1c78861006a 0xd61be886906d6)) (q (w 0x107c20c801700cd 0x26942ae896c802f 0x2f6085882080cf 0x1f7441d8da709e1) (w 0x3e4178879d0e9a 0x8a071c335061e 0x197c4ef407b80f6 0x3fe30186a681e7)))) (q (q (q (w 0x609a800100c1 0x8a083c6430045 0x1ebc43641198c9a 0x1fe441089b71056) (w 0x93c01141339052 0x606109802282c7 0x544034c0690045 0x68611980228313)) (q (w 0x383a0d2c21b0045 0x7740a441bf96b2 0xf2c2568a7883a3 0x7ee122802283b7) (w 0x8a107c22d0045 0x31ac37e4217940a 0xcf42b286ee8433 0x43c79b8df88437))) (q (q (w 0x92c011410f9cea 0x896292810e843f 0x171c39686c51bbd 0x190c2318ef3044f) (w 0x1f046228b1b119e 0x8b601186910e4a 0x8b4117cde712e1 0x1c2c70e899a845b)) (q (w 0x1a442e08e971de6 0x1732119c64305ae 0x84e19483350426 0x225442a883d1c2d) (w 0x6d40d781b910ea 0x36c187894d0356 0x22cc162836b0426 0x8cc5c48d591a5a)))))) (q (q (q (q (q (w 0xd9420689530c6e 0x1a443218a6f0462 0x31fc3628c8112fe 0x8b448d83491312) (w 0x8c4c38e11130e 0x38d436d8d1e81b7 0x25c20dcc40309b6 0x6d40e788b11e5e)) (q (w 0x8b62938bac8427 0x2acc45981b510e9 0x7240de88808463 0x20947ba88748467) (w 0x8f616d8c248477 0x8fe45e81b510f9 0x70644f81c110f9 0x9ca0c0c1810b99))) (q (q (w 0x362a120c5c10b8e 0xcc478f8773192a 0x9240114245837a 0x92631084a6848f) (w 0xc7a125c3cb0555 0x16dc2f3424f899a 0x94e5ea808884a3 0x12ea111c4850445)) (q (w 0x46c667425f8e46 0x9ae21f8da884d3 0x2992136c52716c1 0x1b644f7426f8b8e) (w 0xa1632a868e84fb 0x8da14bc30f1c61 0xeec1e942378c6e 0xa7e38f85e0853b)))) (q (q (q (w 0x2a5a153c3350e8d 0x18e404342ab8aaa 0x30e0f080c2810f 0x1aea0f0c4b113e9) (w 0x73c3ed42b58e3a 0x3de07b8fac8577 0x104a15ec5270a7d 0xb0401142bf861a)) (q (w 0xb0e16180228583 0x8a162c2c50045 0xb340114215842a 0xb2631f8022858f) (w 0x8a165c64b0045 0xb4401142cd8c8a 0xae615c8022859f 0x8a15bc2b70045))) (q (q (w 0x204011407f80fe 0x1d603a80228103 0x8a038c0710045 0x1b4011406580ca) (w 0x87610e802280db 0x8a03cc0790045 0x93401142398472 0x9362aa8c9a8047)) (q (w 0x34920d2c1a50c2d 0x4a449c42d18782 0xb6606a862a85ab 0xb7679981071e71) (w 0x343216fc0d50611 0xbca172c313039e 0x41c12342f78032 0x10144ac42fb81aa))))) (q (q (q (q (w 0x307c638430181aa 0x1d474882dc8627 0xc4e1898906862b 0xc5e1898a0b1219) (w 0xb4a18dc081043d 0xc5c633890d0d22 0x2d418542d38626 0xdda05ac62b0d9a)) (q (w 0xc0e10f8303042a 0xf32189c77d1795 0x1f0c4108a0101ee 0x1c406943179052) (w 0xb72048c0910586 0x354169431d8342 0xa5c52d88210dae 0x27ea14bc0f10622))) (q (q (w 0x244059431f81aa 0x17ac20683c1034e 0x144c28c85ed091a 0x33f45f6871b0842) (w 0x1b3436782e31b92 0x3541c7830b0a1e 0xe4434e8bfe8167 0xb1415c8262865b)) (q (w 0xe5c1ca82f08573 0xfe46c0847d1dd2 0x10402f87510f62 0x2e1202fc4ab083e) (w 0x53c75a84030342 0x11e219cc0810a4a 0x329c5be85dd0512 0x1c741d441998332)))) (q (q (q (w 0x66424f8f608513 0x329c3b287770bba 0x6dc09e876f0ffa 0x34e474d896c8333) (w 0x136c2b3433f887e 0x21747148bd88683 0xb240d2434992ba 0x21721a6c5fb061a)) (q (w 0x12402680cd07c2 0x17ec21f82d9081e 0x10821abc2c91342 0xd5c14a835b94fe) (w 0xa6c34189a501aa 0x117c0d2865f0cfe 0x149c21f82c90206 0x9ac2be83410bf6))) (q (q (w 0x14a443e834d0886 0x11406741a587ca 0x1a0c227404581a6 0x69449282c90206) (w 0x6962fd8443087e 0x13449280cb1f21 0xb64227840f0092 0x117c33f829b0d06)) (q (w 0x9ac21f82c90206 0x6940d585fb0886 0x15f41f2834110fa 0x35a2024c5270a52) (w 0x11c16e404d80ea 0x84108404782a2 0x46c08482dc8197 0x9ae10a81fa834b)))))))) (q (q (q (q (q (q (w 0x2462087c069021d 0x3d72045c30f0116 0x1ec0a842958662 0x2b6402a8d3a8537) (w 0x41416e43418cfe 0xd5e07582f2869b 0x2b7a1b1cce31bc5 0x13041b18d910af2)) (q (w 0x5760ae8bfa86cb 0x1c121b3c0d5060d 0xa94123437188c2 0x53403d820086e7) (w 0x1d45d84377829e 0xe5e0d08df88717 0xb242fd821d158d 0x136c002810e8733))) (q (q (w 0x98c1708302821f 0x87c16080250452 0x8a616680d50046 0xc0e50a80d514fd) (w 0x8a18ac0d50629 0xc8e18483070646 0x266c1708c270611 0x6844a443a7928a)) (q (w 0xea64ff89fb05c6 0x55c0ac80af1291 0x9aa057c1a3034e 0x108416e82c100ea) (w 0x35436686cf05c6 0x35420acca49072e 0x1b347158629059a 0x95c12e869d0d92)))) (q (q (q (w 0x564524839701aa 0xb245ee415986fa 0x35fa135c0d504bb 0xebe161809500ca) (w 0x7545cf81551292 0x87e191821e8763 0xdc21dac3351099 0x3bcc33c86b9056a)) (q (w 0x1b646f786910b82 0xdf4222437196ee 0xdc608383708773 0xeee2e0857b1ead) (w 0xdc64c483711c21 0x7ea1dfc215048d 0x9c4e743c1840e 0x1f3413e8e550b82))) (q (q (w 0x9c613883a6804f 0x24006800f05b9 0x3e2c185730013 0x3d5a13ec343122d) (w 0x3e2db8b77001e 0xf3600280711ded 0x4960af8125154d 0x1b0a0afceaf18b9)) (q (w 0x1ce0398677058a 0xa3a1e7c1190d15 0xa3e3488ddb15fe 0x1b8434e82c104c5) (w 0xece38b87190766 0x1a7413180551695 0x240c38c86e104e6 0x11a1e9c5fb0e2e))))) (q (q (q (q (w 0x14a40fb804d0e8a 0xdf416f404786fa 0x131c33e86be87af 0x17cc2b8824e87b7) (w 0x221eec5270bee 0x9b41ee85bb0b62 0x1a0402a861484db 0x1a403a82dc87bb)) (q (w 0x9d413d816287c3 0x12245e880c887cb 0xb0c0b1802304f2 0xb8c1f0402380f6) (w 0x68403281fa8193 0x3b0439f8c4282c7 0xfe61f9845287db 0x255a025c3110095))) (q (q (w 0xd640c043fb90b2 0x172c1c782988303 0xd664fe843c8533 0x1dfc4044337866e) (w 0x171400442118422 0xf1c6b143fd891e 0x100e24d8be687ff 0xdc64c4871d06e1)) (q (w 0x7ac1b588c71299 0x1b3c0a883050356 0x148c2db830f0226 0x942089cc3707c2) (w 0x1b6438f8f6f1ef6 0x25c0538272860b 0x9ca053c04501a2 0x101605384c9097a)))) (q (q (q (w 0x1026156805b1d81 0x22108c2110815 0xe639180391026 0x16ca055c0ab0011) (w 0x1942205c6df09c2 0x1fe4415876f0622 0x2c0461c44139052 0xa9416080251dd2)) (q (w 0x5f40044025875a 0x1b6438e8c310776 0x105e3468cee82fb 0xe8220fc49f1b15) (w 0xdbc1b6824506b2 0x3b9c20f87c91886 0x28043cd882b0f5e 0x20a43fc8ca71042))) (q (q (w 0x10961578a42848b 0x3b4c77088cd0f11 0x3dc215cca9025a 0x17042bd815e885b) (w 0x30c41448f050012 0x1e6c216415f8e3a 0xa2607c82670fd2 0x652216c24f1779)) (q (w 0x6f412241958a7a 0x10c61438254848b 0xc2459f81010639 0x74c040838f0292) (w 0x7ac0408150863b 0x6044a244338a5a 0x584004418185b6 0x378429085850aea)))))) (q (q (w 0x4ca0b0c5b70e46 0x9246a087730ac2 0x26dc3ff81cf05ca 0x21fa099c6d71042) (w 0x305a21ac8bf036e 0xb041d34437858e 0xa0c23184d4887f 0xa0e04a80d30912)) (w 0xc8406a8315043d 0x220c2c90bf6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5639163528150468646624258305368070),(1,25994340227052891329839108),(4,14631420108),(5,125908377215096),(6,119860593524871),(7,140754468741335),(8,9335065932723051700289),(10,139103187992767),(11,8296317647994327530687072294838290),(13,106691098164737344025075717),(14,5679748152584421537332547559735301),(15,1315106069726666765),(17,8560068460908301721745),(18,61148990978940426901694131844099612745),(19,77380587588827383294763201),(20,532378599793567362925697572997),(22,68010268698602297355395217),(25,132506520821961),(26,860271100101074968),(27,53174231592895680924214401328138854448),(28,1085491218946179231),(34,7674638256168252833927),(35,123709353894041),(36,8449622214986440482936),(37,864774699459485749),(38,1013427027099984005),(39,9335133488917425873097),(42,15369347237),(44,7969925795479465107591),(47,151404097602902437672549927054706846439029883865778328373821571076),(49,2515298597341651348065471051612188),(50,9731907719),(51,1135023662383767645),(52,10268778631),(53,125908377215129),(54,13490004103),(55,9298118361792853803060),(56,9731907717),(57,1153054011127627949),(58,10268778629),(59,20942569388420568237319833868713322500815064796835905299095556),(60,13490004101),(61,10268844169),(62,72543998767561491277299844),(63,13490069641),(64,13490135177),(65,544757093492074487237017059356),(66,11363487115820214427668),(67,4462526301070741855843290250944529),(68,8322211925),(69,64683176598057553211367477),(72,936843840987472005),(73,71334740884036637108084869),(76,52),(78,8412616101108034379800),(79,1139540463198068893),(80,15385147569556372856885),(81,68010268698601747129802897),(83,4868318109604165922084120947654791),(85,981896879624298639),(86,11363649259700450926597),(87,549702807765541161659186315384),(89,1135029166318026911),(90,1044953324540444838),(93,96717054234477239810007049),(94,13909408028264029921305),(95,12987070831176628543513),(97,544751954929949145337651363976),(98,3925101313739088668212658934113614508121653279),(99,15168299143),(100,12013740169),(101,1315106069726666773),(106,167),(107,693272114366997164340728242193),(109,16175071328),(110,940931148534436962450360606752),(111,8855509135252101005375),(112,76472860080309007312625748),(113,4706086054155751077722178166628377),(116,168797668150216573936684183442075429158916),(118,16175079646),(119,16175079639),(121,586817734834426487486341054496),(123,1531270604227944453),(125,11363649243757330800645),(127,911158025127196121707995242533),(129,71335183677961896652873934),(131,1974505),(133,15385147554160794050585),(135,7969961830873352577159),(137,623989789809974050405764046901),(139,117108257234996),(140,16175145161),(142,113945870567538933316886553),(143,693304454866764876140907798548),(144,2535600816101256544424247492517913),(145,517282369375194297971451101774061398040608),(146,1569464773761402969892950731481271852497811459318341468213),(147,954848892909838389),(152,139104395968575),(153,93547158577391171488587915217296272766999340672991257),(156,32154218092820564943392167222132992806042644660230),(159,84627500849889521692753925),(165,972894630453682329),(170,999893685947834513),(172,14362878105),(174,945858736622305427),(175,139104395911325),(176,1085491219684466845),(177,96768030285959),(178,109414159106183),(179,995397782834741403),(180,554663636416095013490213978260),(185,933473892937211103989964808200),(188,15385147560759206092853),(189,932349587209052305),(190,1139543211305935005),(191,117655261069376),(192,2072628),(194,15101255881),(196,118757994471559),(199,84628312538155611974737940),(200,71947000852865516886930954671024709652),(202,708130115659502703898238566414),(203,139103322153119),(204,692767311949644913792713245431690262156911163588374347796),(205,4462669912998140305396783526346892),(206,139103322169534),(207,139104060407996),(208,1368199),(210,117108525670534),(212,876630),(217,2292169798806215334382848591446033),(220,76472749417889753648931015),(223,1080973871396167761),(224,702645112807104545),(226,96718677764131257143500817),(227,711654512695975969),(232,869282149525782664),(237,250093207781356225952315768849),(240,34155733495837676966182929),(242,4612194978516762591264),(249,58336316040571102230388767),(252,72543851171088151530864760),(253,96768164659336),(254,42041906555944420478323907749364359325),(258,548888),(261,93091014645394101443600404),(262,7221231096757792288393131177746437),(263,1433767),(264,7707625168251068696956154862149636),(265,77380476791190725576630297),(266,11611185285),(267,1062975421309067460),(268,5192923331761425220960975106777298),(269,14020088505352818434077),(270,15369281669),(271,15570616456),(272,139102583947384),(273,122610379268216),(274,532378599941145837806430519428),(275,1085495067975213249),(276,1026931228912189493),(277,132505513148489),(278,1013427027636887685),(279,15034138720),(280,1008893188150665249),(281,711654509541597217),(282,534854479835226631924347887669),(283,4464566979983315640376),(284,11208532105),(285,1008892088639037473),(286,1105972),(287,711652312061845537),(288,131956362371276),(289,15101255873),(290,7646748227065671516749919932555295),(291,1044931881714614408),(292,14020088499305101885472),(293,15385039467770274029593),(294,12987070831177366765599),(295,123709689569481),(296,123710025072726),(297,1531271707766267929),(298,3910993502291873857566),(301,122060220833945),(302,15369552038),(303,1085491220020060320),(304,16980385951),(305,12483674284),(307,792374714829082662683344633876),(308,8043753310768690602117),(309,1876166),(310,1153045213960806560),(311,118761685901513),(312,2072769),(313,131956026753228),(318,1139534415010627648),(320,36574175444404036694376480),(321,326708294684930341953505692676495208751240),(322,499942443484299308),(324,2084433416142897909742993993735724590442824603023100272649),(327,9445863501752482668752),(328,1387144422915022873),(329,515045321926098099812703469702),(330,96718234826099056733233197),(331,76166901973223210572029977),(332,17181630623),(333,118757994471569),(334,262470492258846274375459053589),(335,9335137992516650147926),(336,131402243891334),(339,15385147543165073793044),(341,4612172460519565484064),(346,9335137999664952705213),(347,11879702673),(348,16174760113),(349,240180014953567493364711079956),(350,4706086072595375122614221395918901),(351,37783101313542317509124113),(352,12953460909),(353,11879686289),(354,16174686381),(355,12953460881),(356,1908965),(357,15638241481),(358,1908937),(359,16174686353),(360,125903880372356),(361,1134998373884960873),(362,119988581118641326698717193),(363,15571017935),(364,15571108038),(365,1466420),(366,9798992004),(367,190),(370,36573843402994766131363865),(371,7896107267044367990837),(373,107598382910851808221372437),(379,11363446580122616930309),(380,111225344864159682825822285),(381,132502963650696),(382,1139534415213011077),(383,29231292883013629463020623470289966920219263909897),(384,16174882951),(385,14430052505),(386,1139536614906896470),(393,973113961856060802024735932420),(394,10268778630),(395,113945095804292236501524485),(397,1044945625609961625),(398,110511590187161),(399,159),(400,127558517186695),(401,127554490245256),(402,123709488103488),(403,8855468603404606578841),(406,8855446083755792785567),(411,239463847501973181356809933583319722791502836756897817),(412,968384431340593272),(413,215419702789224431900055248916),(415,76472491113901234607554644),(416,626467786025566787825887985821),(417,16980385985),(418,117111478493317),(419,137453853048943),(420,812149117375392979105582989337),(421,72846340893926240267346056),(422,959350843269759108),(423,1010191112170186327141122588703),(425,66801047699544089108652085),(427,11363446580123690803219),(428,2292174755704676234238833057022001),(429,124256492290214),(431,7084401006900166230069),(432,5111711971772292256281481385705525),(433,7969952819826344042629),(434,8080646800016091455645),(435,178),(436,309519165702374326594508857369),(440,1085490663821090912),(441,1044926384022028337),(442,4612231007312170688537),(443,67707815756637076653809812),(444,1013423728363823249),(447,972883633055670408),(448,66801047699485813583093813),(450,12819202207),(453,118761551241349),(459,1581191),(460,15369674885),(465,626473225600981800705675730997),(466,14362869824),(467,172),(468,10671390840),(471,6383294112865595826311),(472,67103242017745981611737208),(473,9445732870972190982304),(474,2535516627715366454932409401204761),(475,1080985420899664029),(476,140753663172796),(477,1153060607526363293),(478,77380144830927622167199917),(479,8560081978854546145413),(480,96768164429861),(481,116008275722372),(482,140754267521196),(486,72239811696550850480668805),(487,9298244506019237060809),(488,113812943659153),(489,77380107937452670297161918),(490,1139534414205222942),(491,193),(493,77380144857960215316136109),(494,1139538264443338925),(496,10268852361),(498,130307698565256),(500,34156065406625514898464798),(502,1961678858630251515809424201296312384884481858495271976964),(503,1067478469435760772),(504,1139534415614607388),(506,3579060206902842753046),(507,28412966823206172338888711),(508,12101960385860158988361),(509,13577884612119143186529),(510,7933018790483434135709),(511,1878109354898235477),(513,12986944727638216351775),(514,4868335443787030466444542472159367),(516,153825243599987664419887988331581316194313),(517,1013430327111311517),(519,963883583378350214),(521,62642323735398810278614769960080367641),(522,15384967399179978973213),(523,13577880060690558484525),(527,12987016787981033013279),(528,124258908225708),(529,299615645240548861401681559577),(530,111225344864159682557124625),(531,65968618546274667738533336743011303429),(532,72544146368541726703468748),(533,16071096916922054442528738363708919710036817871275534399381508),(534,68010194902618253036880031),(536,3910993502292075184158),(537,123708548292761),(538,9297870665461944557601),(539,869299194304897169),(542,15053020595190753755202),(543,1581233),(544,15369691289),(553,12101532537847171063878),(554,8892344075504718160017),(557,1013431976378810521),(562,8855513638850856026253),(564,1013431426489106552),(580,7637744768020833730696),(586,17614096554156082378927485722017472516),(595,4612122919274396745760),(601,2271892346101135253292025345753104),(602,544758907139044796178082349176),(607,72845418376549429549342860),(608,118211795869897),(613,72845344589573134576918664),(627,67102393593621030745907342),(634,120410818732189),(635,47834460495901),(641,8855446083756799557822),(647,16845881510),(664,1013432525396369528),(676,139098422173749),(678,1139532216055480416),(689,12987016787980898795549),(693,2150173130585465956269840052797468),(694,12839492374438441771036),(712,792374714829082662683344609305),(713,567044850418962585529831628948),(716,36573843403009610880581664),(726,262472003637517751443241058334),(727,8302016734450324480084),(743,9335137990867785343133),(747,1153060607929057437),(753,9297717512285738139678),(786,14899929281),(807,8855509137451392762054),(809,1711473419906539573),(811,111225344864159682288812109),(820,309519165997544756919495245870),(821,13134644787616005333065),(822,1711436584655921197),(824,307042983687519092713074475052),(826,37783101282021518969634833),(829,84627205701971148200394772),(835,1080994217999302828),(836,9445872489157440684189),(837,9298244508218461790415),(847,1139532216055480440),(853,2292184664665230442980263334379552),(858,36573843218329037118291988),(874,26643202134),(881,124259512541371),(883,4868332968512300235693847414374533),(885,37783101282028116576272404),(888,139103322153117),(890,1777731),(896,968391031362986036),(918,127558517186767),(921,1751936540138848260),(923,1769950938648330244),(924,1787965337157812228),(925,999901932352168093),(926,1751958533056086060),(927,1823994134176776196),(928,3318039),(929,1842008532686258180),(931,1878034033720860692),(933,3514653),(934,3547445),(935,232759024105024499357919133704),(938,3318025),(939,1085491220019667089),(942,3547409),(944,77380144799411770892738717),(945,76472675441731484377055377),(948,3449113),(950,3514649),(951,3547417),(952,227799103182078234648912281620),(953,262470492037476332793191841836),(954,3547421),(956,3547423),(957,126035128817739416312676405),(959,3252517),(963,959376132037197876),(964,1783483730447679532),(966,1819512527466643500),(967,1842030525603495980),(970,15385147538217069944852),(973,186922681524277),(977,19647258416734943349751828),(983,3547457),(986,257520848090801439051752808456),(988,3318087),(991,3023177),(992,140753462059223),(993,3514697),(995,3318109),(996,14942340130748496445506),(997,14610298737421724516418),(999,1013427027301343385),(1001,122060220833993),(1002,140754468642973),(1003,12580972226334580670496),(1006,3514709),(1008,29319845718415974894657558),(1012,93090424349585392206782489),(1015,623994323171112632275012427829),(1020,3514721),(1023,3416421),(1024,279796514173050885457527865361),(1034,3481969),(1038,113646922795236373201231937),(1039,5111761502976050173704969630416949),(1046,963850593599782998),(1048,229256563884092),(1056,725163654659670032),(1058,16980517054),(1060,60147638608557099930869782),(1061,11946737823),(1091,84628386370167902683971601),(1094,7084410015748688412725),(1100,131956496408733),(1108,62870636581019528467644549),(1109,12987070831176427577376),(1115,123709488275657),(1116,972894630654926900),(1122,16175079643),(1124,111225787599526599590420497),(1128,76473413554725100480798930),(1130,118211795820679),(1132,37783101241484723672686624),(1133,1139531665762648237),(1136,11363757335096391540756),(1149,119860593524856),(1151,8412679134459850465366),(1152,8855513638850856059080),(1153,140752388317374),(1154,122609976574072),(1155,9298239987019668201577),(1157,8855410051111690846340),(1158,16913186940),(1168,72543150154257864512987270),(1173,1153060608063275196),(1175,140754468700333),(1177,117661972242516),(1180,14647043593583743614985),(1181,633901773527669425848832401556),(1183,110510113488912),(1184,1212468),(1186,1458348),(1188,80273342496888),(1190,36573843258877928788131872),(1196,132504641650854),(1204,13577312604388730724423),(1211,7305658338148032249991),(1227,1080981019094589574),(1229,1564844),(1230,84627943571747291191779350),(1231,9335047906772287815708),(1235,626473226449950868908974514229),(1241,9445872495206701088975),(1242,9335137992516583399625),(1243,3416445),(1244,37783101264009320020279328),(1245,125907571605637),(1247,6247229765882245932744864742653958),(1249,130857454428326),(1252,544759509646406076895413289100),(1253,1130524467246309524),(1254,299612925157333125248449970207),(1256,1013427027905683604),(1259,11363757330148387692569),(1261,1013428674085724296),(1263,279807698323500492044639010848),(1264,34155733486830477845659665),(1265,1017927326380392583),(1269,12550766758),(1272,8449599695888791535749),(1273,1932097572764778528),(1276,141295566651456),(1277,1360031),(1280,3416405),(1281,139102986444957),(1283,812187197062818173496804843588),(1284,905303798645293176),(1285,125908511432870),(1288,240188780329896536974230421536),(1292,1589803657569148948),(1294,140754468831420),(1295,999917878962102407),(1296,111225344855152483302383633),(1297,14698602694),(1300,279804977834523933116106801160),(1302,1139548159443697773),(1303,500954135271504611083693451522241779335200),(1304,309519165702284251853182378004),(1305,118761685827743),(1306,139103322210519),(1309,66498484090646673965162644),(1310,968384434159108228),(1312,139104194666711),(1314,1153027619291390105),(1316,1581234),(1317,12138466567739165966416),(1318,1556627),(1322,12986944723789791436832),(1323,8560262140434176327816),(1325,3416373),(1326,9445872508949925167261),(1327,1265544484398473236),(1332,7969952819276588228755),(1333,8855464059666629992472),(1338,11363757331797856657444),(1340,29319845709414273399390228),(1342,122060287959172),(1343,1728678),(1344,9335052421375286984858),(1345,139103322153148),(1346,594280135967597276513284178111),(1347,123314344747336099095494722),(1348,25692182676224067458203656),(1349,990910679572783251),(1350,96718234826099056733061137),(1351,703187724824897537175839735820),(1352,77380587377135657128534169),(1356,5132068672287477158941551637012628),(1357,37782326334113491791937556),(1360,7969952819276588228756),(1362,14610298723676822274079),(1368,2150116177182228783602249391816713),(1369,711652310518341665),(1370,96718234970215894479208465),(1371,3449161),(1372,257520848090832965900827885576),(1374,999920078253432979),(1381,4612122919274463854624),(1382,4612122918174146920480),(1383,1878056575655550996),(1384,1531274456545533971),(1385,132505044328614),(1386,1139531116677685405),(1387,9335097462319832735945),(1389,139100905914525),(1396,16980517101),(1398,37782916796576829731733536),(1400,8412616123095850721344),(1401,19647332235249631598247968),(1402,19647332235249631598215188),(1403,1531274456545533977),(1404,12987016787981905764384),(1405,16175136961),(1409,176480005750844),(1410,37782916652441848634540064),(1412,1153060606519271544),(1414,131955757621360),(1415,37782326446708430479990809),(1418,4612122914324849532953),(1419,8855464086055177527368),(1422,3579051200252807127069),(1425,4612100396326712680473),(1427,9335178530960543432861),(1428,139104395894989),(1429,4612231000715906424861),(1430,37783101282034713646080029),(1434,972865490979594373),(1435,99136086640987943144570948),(1441,279804977834523939713378205728),(1442,99136086627470547662479430),(1443,990912328638914717),(1444,1531279404348022804),(1450,2695449),(1451,117660630065216),(1455,240188175866946180767973277704),(1458,864776896871931929),(1459,154487558414356),(1460,309519165702374330993159348249),(1461,15347983836291233349664),(1464,12101532538946816909380),(1468,279807698175895012607363776544),(1473,472918787079029052231194509337),(1475,37783101264017566357487648),(1476,137454927200415),(1478,1711436585125814325),(1481,18135953568264067204956180),(1482,29319919505397767626555414),(1484,1139529467276009619),(1486,137454121820307),(1487,117108659953811),(1488,1927573629621936148),(1489,39881383643390443131807643919503704200),(1490,110511590088839),(1491,4868332964281059952614886513688712),(1492,107598235323370277720989717),(1495,37782510954696408232853535),(1497,186926976696405),(1500,240188175866946180767973294100),(1501,96718234826099057001496593),(1504,160950341060645181805954252820),(1506,96718677547953526690521113),(1507,1711436585461653564),(1508,4612172464368527114300),(1510,68725181423645),(1511,9445818464106941358256),(1512,113260906135695),(1513,623989487615691908657435607188),(1518,127558718374054),(1519,16040542380),(1524,1139536064949289024),(1525,106115557081245),(1527,36573843402994766265679897),(1532,70125999545369695016329352),(1534,132506252222621),(1535,8855509135252101005502),(1536,12986944720490987782175),(1538,37783101282034715055530057),(1541,12752044179),(1542,1080989262948409417),(1544,127558516547719),(1545,36573843218329037118275592),(1548,99136086640974748669124625),(1549,130568600713360667660787765),(1551,16175112358),(1553,140754267390145),(1558,299612925157292575807024316436),(1560,139104395911375),(1563,123709487784083),(1564,137453853196399),(1565,77380144799411771899814089),(1569,8194885795656482901275589967519776),(1570,16174817457),(1571,5111761501465225093738135687962820),(1572,9445863491304303337649),(1573,139101174472878),(1574,66498779238544706290983045),(1576,1026930674324349033),(1580,2535581005434108737882547497992209),(1581,36573843258877928318304288),(1582,140753663410348),(1583,9335178527112722612397),(1586,1044961022799544429),(1588,8855464092651978825812),(1590,15101255893),(1591,12986944727637813354513),(1594,131954147115140),(1595,1878069771674361916),(1598,139103322226863),(1601,106389641527147772022104089),(1603,102762421323924269040902169),(1604,99136086640987943144554504),(1610,123314603042287727034376258),(1611,96718234826097957221376017),(1614,139104395968732),(1617,8855464099249048592480),(1618,1531277205727518788),(1619,12986944727088862855199),(1620,84627943571735746252578835),(1621,16107708528),(1624,972895731106570441),(1625,2515281262251981731506388558430236),(1627,12987016787981905797152),(1628,66498779337646440900501652),(1630,13135216812939207835715),(1634,515043811359123902082040602744),(1635,8892344075504718618825),(1636,126034354072502719222325301),(1640,940931148534558564588303261728),(1643,1004420927289032734),(1646,1135029716073283614),(1652,881519697280694527320983674912),(1654,96718234826097957221539872),(1657,990910129817288852),(1658,108312969494662),(1659,96718677547955176494858271),(1660,99135754568056224505602065),(1661,56494056015493839417948360825565659140),(1663,14430150857),(1667,132506722025638),(1670,36573843258876829008003104),(1672,122060287959219),(1673,96716463898127886784397343),(1674,96718677692073663508422681),(1678,139104395952316),(1679,981902929958609095),(1681,1139528917520556191),(1684,4219251282054889266484086431613062),(1686,130857119236286),(1687,118761685950662),(1689,75566055071188231870718099),(1690,122060220833990),(1691,160950945671164970507236982804),(1695,2109568691251464602314677927723016),(1697,37782510954692559136620573),(1698,1085487370991116408),(1701,37782916652445147639250976),(1702,1004420927825969182),(1703,111225787599528250737033264),(1704,9224335917139552092294),(1706,12987070831177568362525),(1708,137454927200428),(1709,118761685508228),(1710,240188780329855988082560630792),(1711,1044957173770666150),(1712,118761685926023),(1721,117658214146076),(1722,1693419987324641333),(1723,2182537059191931829334084356843591552592367510482770460700),(1728,871608923411475773052359835680),(1729,1080989268317249641),(1730,139104060448981),(1736,120411020517574),(1737,12986944728737324933137),(1739,122406174444903459155132420),(1741,13872496541111801094197),(1742,4612122919271846379549),(1744,119687825583426245512011807),(1746,117657945710616),(1752,1589824000480419869),(1754,12986944724889504325663),(1755,1031444175731146949),(1756,105556941905945),(1757,7969952819276588228761),(1762,762639980793634386975482380341),(1764,137453853073567),(1765,3925099952609621026552091478920976908415139868),(1766,77380144848956865694474416),(1769,990910679573217413),(1771,84626873647068122326442006),(1772,1535760462040702996),(1777,8117540287063193264261),(1780,18135953568264067473416214),(1782,127558517121225),(1783,140754267545822),(1785,8449622214436684669076),(1788,1581222),(1790,11363577191111296720925),(1792,29231214818158094310440266906184670021275999264785),(1793,972883633055670420),(1798,137454054547615),(1800,123159664599136),(1801,70125593703468927116034120),(1802,118761685926095),(1805,972894631594926228),(1807,12986944727638753157151),(1809,9445746394416664535185),(1810,1080994217999245484),(1812,900799098364567561),(1813,1017922379920539814),(1814,66498779337617298539855896),(1817,4464621025926817800248),(1818,1139528917520589001),(1819,1139528917520195737),(1821,5111761500255745718640966422413385),(1823,16980385999),(1827,130856783429798),(1828,4612194980717128228937),(1830,1139542661952815261),(1832,19647332230746031970844692),(1834,1139542661952872654),(1836,118761685950599),(1838,12986944719391476154397),(1840,111225344864159680946511889),(1847,8560262141533687521416),(1848,96717644530288698296041501),(1849,118760477499525),(1850,968391028141875336),(1851,17181687967),(1853,529902414494705247877689942041),(1854,14698610903),(1855,65968618546274667738533336743011336213),(1856,8449599694788474675347),(1857,8052809881137044401664887366008850),(1861,968380033428332691),(1863,130857454518438),(1864,1360019),(1865,1022438075987951764),(1866,77380587507702658698567767),(1869,8117535783463834329221),(1871,1585320401457225760),(1874,977398225181523992),(1875,15571132591),(1877,96716463925153882997776413),(1880,1693419987928686648),(1882,707149264137011320),(1883,7895909108658213396501),(1884,500954135271504590834185972977202096439313),(1885,9224448519225938165938),(1888,2150098845719631791801134525636612),(1891,15973810342),(1892,12986944727637813633041),(1893,25692072022796618007052313),(1895,75566055071195379098886291),(1896,8560307181378184986758),(1897,14647012049144898576388),(1901,12752142471),(1902,8892402627796626940069),(1904,21763099804354644795244548),(1907,12987016787981436035104),(1908,111225344864159682557190192),(1909,1130524467044843668),(1914,76473782494107422701117597),(1916,14352044306644888551455),(1917,122060287959187),(1920,8744747577974843482260),(1923,138552827412601),(1925,127558517072007),(1931,14905446628856040955950),(1935,15089914069593136472110),(1936,140752388079727),(1937,96717644530288698027540505),(1940,36573843258877928318148633),(1944,15089733919008555704326),(1945,131951194325124),(1946,77379554490085665703985309),(1950,8412616123098266935360),(1952,53199193144132843315757192),(1953,12544240880419003080729),(1956,18610672720312785016853349397329739785),(1960,1711436585125765173),(1961,93091309955436014677196853),(1963,140754468716764),(1971,15385147562959034818633),(1973,84627500890423567606513681),(1980,140754468446365),(1982,1013428674085724308),(1996,1013431426018943096),(1997,1013429776952729720),(2004,1824032070549258244),(2005,130869429999517197809164296),(2008,5111761501465225093730987721425028),(2013,123710025072760),(2019,12987016787981905371153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2710617 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b647268ef510c1 0x37f442f887f048a 0x20ac410874d0ef6 0x21bc43d8d9b10f6) (w 0xb24753872d0882 0xc3c28481a90bf6 0x2d14073805e888b 0x2b41e584ab0292)) (q (w 0x2ad445a88ad1082 0x1fe43e187af048a 0x37f441388151052 0x182a02fc82b0e9a) (w 0x316c33882a50782 0x6f46528c0114aa 0x263c45d81790796 0xdac132805f12b6))) (q (q (w 0x3a4418483a707c2 0x81428481a913f6 0x1fe441087ff1402 0xc3c6c186d71052) (w 0x21841f98a3280bf 0x21dc2558245168a 0x17c437853710f6 0x360c36b88290f86)) (q (w 0x14240d480d5088a 0x1b9c42a405f861e 0x2d1472682dd095e 0x254c1f98407081a) (w 0x2a1406a8e91130a 0x1f0c7558989112a 0xdac45980a10f5e 0x20ac410882907c2)))) (q (q (q (w 0xc244fd86cd12fe 0x11046cd8a7f1d22 0x254c43a8985060e 0x17e06a830f00be) (w 0x1f0c4148cc91d61 0x2a141f98b450f7a 0x29fc3668af1123a 0x18e418384410612)) (q (w 0x248c48d88690956 0x17e06a805f122a 0xd5c774820706e5 0x914212813500c2) (w 0x205401f80530352 0x208450080f7104e 0xd02030c82b0e9a 0x1843f7889d1c9a))) (q (q (w 0x9cc18987530ebe 0x280473e829101ee 0x1ad441588210e9a 0x4dc2848d751826) (w 0x3a9c2fe80f90622 0xb24314868d05ae 0x1860e785fb01aa 0x3a9c2fd83dd06b5)) (q (w 0x18209ac0d50592 0x18609a8b15120e 0x254c4c281211311 0x14dc188813500c2) (w 0xb0c1414061826e 0x371445a815503aa 0x3dac5a4859b10ae 0x2084500876f0502))))) (q (q (q (q (w 0xca40e78c1300a6 0x1b5c415874d05e2 0x48618880f91b06 0x5e61c78d110615) (w 0x81c09088ad1a9a 0x354122800306ae 0x4dc29b85090352 0x208450080f70f36)) (q (w 0xfc36b882b0e9a 0x3e40e78c130d6a 0x48618880611b06 0x4844ad8f43131d) (w 0x360c36b88211402 0x25fa090c31100c2 0x280409089531692 0x1846c186d71042))) (q (q (w 0x229a030c0f90622 0x3ac42098cd702f2 0x244448a89231236 0x4dc188853700c2) (w 0x35428481a900be 0x3b44608821e80bf 0x18606a85fb0592 0x25e412289fb1161)) (q (w 0x360c36986d712ea 0xc3c06a822f00c2 0x3a02fc05f16ae 0x284450400f8e3e) (w 0x1a240044121912e 0x92c4c741798712 0xb442f580908507 0x1b3c17184210a26)))) (q (q (q (w 0x3a9c2db80d50616 0x7bc2fd82c90642 0x209c40a8e61107e 0x366c31c885f07a6) (w 0x21bc43d8b2b006a 0x4d422085b710fe 0xb24314868d05ae 0xfb2168c5fb01aa)) (q (w 0x304c35a826700ae 0x3e418781b51952 0x1d343b787af0c72 0x22fa16bcd9b1056) (w 0x252c059c2d70166 0x366c31c80bd062e 0xb744cd8c0a817b 0x268c071821d00aa))) (q (q (w 0xfcc2fd8321017a 0x2f606a82c917ba 0x13c45c683c718c9 0x1e743a687dd1076) (w 0x2f44af833505e2 0xb2409a82d101f2 0x16dc36981a90bf6 0x44a05ec30f00be)) (q (w 0x18c353400f801e 0x2432f8539046e 0x1a3442f8689013e 0x38fc63e8415070e) (w 0x21fc38f819d1482 0x1b4c0d4800f10ee 0x1e6c41388150b6e 0xc3c36b88211402)))))) (q (q (q (q (q (w 0x148c1f08150801f 0x21dc031c1eb186e 0x2cac19a8c770242 0x1b5c410800f0dca) (w 0x116c437887b061e 0x3e6c180d50b6e 0xb0c00483cd0249 0x3de434481ef012a)) (q (w 0x266c125889710ae 0x38fc63e8011070e 0x1b640ce8a4104c2 0x3542db845b0e3e) (w 0x264c05680b281c7 0x38c470879b061e 0x208450086d30352 0x3e47b5874d0522))) (q (q (w 0x1b5c415876f001e 0x16dc18780bd1b06 0x1b5c410828300be 0x2f4007830f1b06) (w 0x10ac35a40b380be 0xf540da80e39826 0x474056820b12be 0x3e43f480b312aa)) (q (w 0x1d34500879b001e 0x20ac41087af0ede 0xc3c05e8d830dae 0xc9402f86d30352) (w 0x442eb400f80be 0x105438f8d731c7e 0x1844b980a1121a 0x25e4187881d1042)))) (q (q (q (w 0x1b4c00783a512a2 0x8744dd400f80be 0x9bc52b827280bf 0xb3404085251b22) (w 0x1c240fe40b38802 0x18b4366892b0e06 0x2f656d86d90c56 0xb3405ac0d50169)) (q (w 0x48600781138802 0x49604083230635 0x36920fec0d5059a 0x8de00781fd0242) (w 0x24272805f0785 0x24341ee8ad70842 0x37b43698971162a 0xb342fd8ea71e16))) (q (q (w 0x17e11b8121001e 0x91c42982c30841 0x270c1038eb90d3a 0xc2c1ab86cd0d9e) (w 0xe3c029803f0006 0x83460986b50db2 0x1fe440a890d1162 0x73c3b7874d0ffe)) (q (w 0x20a4413811d048a 0x25e44b9882b1042 0x1b5c4b8893112ea 0x3e406a830f0da6) (w 0x22447f8978848b 0x17c1228ca3162a 0x48400782cd046e 0x3a02fc12116ae))))) (q (q (q (q (w 0x9447ab412183fa 0x8de38f801115ae 0x2e341e3865f042d 0x1d343ee883b09e2) (w 0x243419a82f10f3a 0x1b4c2fd8ded046e 0x3e418782cd030a 0x84c07188b0842f)) (q (w 0x1ebc4ba893104c2 0x1b4c36b882b0ede 0x82c05686d90e3e 0x4743a6890d0fd2) (w 0x25cc31986d71056 0x48443980f9042e 0x6144bc8411061e 0xe9402f86d3001e))) (q (q (w 0x3e007805f030a 0x41c34880d51d8d 0x2872007c00f00bf 0x1a4438e8ae9056a) (w 0x1cb4263800881c7 0x16dc6f786c5051e 0xf6a08ec8c50e46 0x1c4c1e28251058a)) (q (w 0x1a4406a86290d8a 0x3a090c723020e 0x30e4353420b87ae 0x1f0411380088427) (w 0x26210bc6910e4a 0x1e416e420b8416 0xb0c069406d80da 0x85a113c1d5012a)))) (q (q (q (w 0x1c943488107179e 0x1944bb4217988a 0x25ba11bc40d0342 0x2242122c20b026a) (w 0x3aac16180b71746 0xe344288407081a 0x3ae454288af06d6 0x27ec18483a707c2)) (q (w 0xc1c74886cd0d9e 0x1ebc36c896b12c6 0x205441487f91056 0x82c63486d7104e) (w 0xd5a123c0d5061e 0x1a9c49c82518c06 0x11ec23f87e5083a 0x33a4659856f16e2))) (q (q (w 0x108c14882810a76 0x259c1238871039e 0x1d344b2896f125a 0x1f0c41087ff1056) (w 0x209c40a88290ff2 0x12ac1878c690dae 0x82c4b1896b129e 0x44c1058917048a)) (q (w 0x16942b083588227 0x1664686836d0a76 0x12ac31c89cd0502 0x1fe420f4245837a) (w 0xdb41b788290266 0x25946348bef0dae 0x253c0598a0b10e2 0xa6445781bd048a))))))) (q (q (q (q (q (q (w 0x25ac496896701aa 0x1b9419a87310416 0x245c18789630226 0xf5c10589330416) (w 0x16dc22d411380be 0x82c08989330267 0x127421e424781aa 0x1a9c29c878f094a)) (q (w 0xe7c32f82730552 0x1ebc40a809f0d12 0x20ac41388910656 0x3ac4794894d04ca) (w 0xe1c4cd868d18d2 0x253c0da8c7d06d6 0x16dc0ce8a41026a 0x9844b0804f115e))) (q (q (w 0x9f43698e3f0022 0x44c49689670e3e 0x91c438831112d6 0x2f1c06540118416) (w 0x2a943bf82ef05e2 0xcd40da80dd129a 0x20ac3a687af0c72 0xc447588821136e)) (q (w 0xb742d78090813f 0x8dc0aa840b05c6 0x27c457838f0616 0xa44428889103de) (w 0x20ac3d7874d192e 0xc944a783351d62 0x259c2db8243030a 0xc4406a896b0226)))) (q (q (q (w 0x444b7824710e2 0x4610589330416 0x38345228c490765 0x32e39385bf0706) (w 0x44083811d1265 0x4604c820b0226 0xe4405482b70545 0x1a9a054c69d041e)) (q (w 0x1b6432f8681068e 0xa6431287308227 0x22ac062411d8b96 0x8de2b08cb68417) (w 0x1c6a123c32f0dd9 0x1a3432b4261882e 0xdac0c7871b01d2 0x166c29d86d90dca))) (q (q (w 0x14641fc87ca81d3 0xfcc69a418f9da6 0x17602e8f4884df 0x9f603280711e65) (w 0x38d412081b90a21 0xcda0dcc51d09b6 0x4f2120ccf7049a 0x3a40c78c431b2e)) (q (w 0x14ec0b9805700b6 0x38cc1408af90956 0x1dbc3d7801109b6 0x209c40a87c31056) (w 0x20a43fc81cf083e 0x2a9462140e98dae 0x1abc49c873f055a 0x32cc09e845d01d6))))) (q (q (q (q (w 0x107c04f818f052e 0x1dbc3d785090352 0x209c40a87c31056 0x2be4140853b1c66) (w 0x16c02b88290ff2 0x1b5c0e784ab02e6 0xa3e67b83368507 0x24a46a6824112bd)) (q (w 0x177474f8281093e 0xfb2120c1cf0b36 0x99c35a82d18252 0x1b5c415874d0f5e) (w 0xdac1308aa485af 0x3ac49c873f1886 0x5cc02b805b05ae 0x20ac3d7801109b6))) (q (q (w 0x98636b8827102a 0x50c096805b05ad 0x1b5c415876f0d6a 0x145473a8a3c8627) (w 0x147426d8081068a 0x32742bb8008862f 0xb7218dcb291862 0x194038818302ae)) (q (w 0xb3c265858b012e 0x60e1078e4680cb 0x3ac24a432397d6 0x93420f8141046e) (w 0x20a43fc81b7185a 0x1b5c415876f027e 0x16c0c7413f8622 0x4fc1268af902e6)))) (q (q (q (w 0x1f0c00884db036e 0xc4436b88290ff2 0x2f1c4df413f8956 0x9cc33f8102846f) (w 0xf1c0848cf28207 0xfcc2068b3705ba 0x35da084c4db0a32 0x107c14085990a76)) (q (w 0x42401488611566 0x14240d484e902da 0x20843ff84ab040a 0x4d443b8e550f86) (w 0x1fe436c8eb9107e 0x209c40a887f1052 0x1f4c437887b1aea 0xb72014c01104b6))) (q (q (w 0x1464185840d05c6 0xa845d3432581aa 0x3d4c5b841ff83fe 0x1c40ff818d0b5a) (w 0x1a343538325000a 0x34341b582a517fe 0x16641998e710a76 0x8ec42f85630502)) (q (w 0x3ae443b883f0052 0x136c43f86d9026a 0x81402585090352 0x1d343d7887b0956) (w 0x20a43fc87c31056 0x21bc6ba8827102a 0x96c43488750fa6 0xa6443040298022)))))) (q (q (q (q (q (w 0x1b9419a8731048a 0x81402585090352 0x7fe43a886910f6 0xa411dc4070a31) (w 0x1f4c26d886f03fe 0x9ca014c01104b6 0xfbc3428cf31d9e 0x2fbc16e8329033e)) (q (w 0x14641b5899b081a 0x1b643e984db064a 0xa860088e55026a 0x320c6c08d771169) (w 0x1ffc00884e901d2 0x20a43fc87c31042 0x34a219bc1cf0dae 0x67c71282570586))) (q (q (w 0x213c0bac29302ea 0x14e427a854f066e 0xc4015827309aa 0x46c67983c707ce) (w 0x4d428481a90fa6 0x3ae4415874d0522 0x209c40a88290ff2 0x96c02586d90dae)) (q (w 0xa846e986f5000a 0x4472a84db0052 0x1a9c1288732833f 0x16b434687e316e2) (w 0x14ec02b8b890ade 0xa040b9888119d2 0x223c25580e91906 0x374c37a819f112e)))) (q (q (q (w 0x73c14882a10026 0x6a43e984db09d2 0x20ac3a680290a12 0x1fe43e188210ffe) (w 0x1b5c41388151052 0x4d436c825b0096 0x63a074c0111caa 0x2be46eb841f0aae)) (q (w 0x22245b288a701f6 0x136c1928109071e 0x245448885090352 0x35dc57c40fb8fa6) (w 0x20c29c81b7083e 0x46c67983e704e6 0x395426d84e902da 0x107c0c740839222))) (q (q (w 0x3fc1ab410995f2 0x4242d6800308fe 0x15c28c83f30832 0xa040b9813d0aae) (w 0x2d94078856315f2 0x3ec00980831112 0x244448a8be90956 0x6a43e984db01d2)) (q (w 0x1d343b780290a12 0x1f0c41087ff1056 0x209c40a88290ff2 0x4d412d804b0dae) (w 0x34ca041c0111caa 0x103459382dd0d0a 0xc9428c838d1336 0x3a672a86d909b6))))) (q (q (q (q (w 0x9bc3e589390835 0x984075849d094a 0x13d445982310626 0xf1c1f382730a72) (w 0x2254074811b19e6 0x254c49a891b0522 0x1f4c36c8e550106 0x1d3401485090352)) (q (w 0x1b5c41487c31056 0x20e008825b0096 0x257c14c8283117d 0x20c3988989124e) (w 0x12c3e984db09d2 0x20e014801104b6 0x216c27a81750a9d 0xac67c827309aa))) (q (q (w 0x33cc1e383e70062 0x395444e80050236 0xa4415086d9026a 0x2614491895b1346) (w 0x1d343e984db0106 0x1b5c41487c31056 0x4412d804b0052 0x2c5c12288b48063)) (q (w 0xe645c68bc7197a 0x345419a836b064a 0x14240d487d309b6 0x26dc3ff882b0f5e) (w 0x12c01486d71042 0x1cc414c801104b6 0x107c09f40838dca 0x244448a88a7036e)))) (q (q (q (w 0x14240d487d30106 0xa436b88290ff2 0xa64008825b0096 0x82a041c6e50e62) (w 0x34541438cf701ba 0x256c01b88bb039e 0x1f4c04189431246 0x20ac3d785090352)) (q (w 0x20a43fc8821136e 0x96c02580290dae 0x1b9439882990022 0x246c04f88b2806f) (w 0xa6401b898512a6 0x6a43e986e50e62 0xa600880290a12 0x20a43fc8dcb0b31))) (q (q (w 0x8ec01840378dae 0x37e400884db0052 0xa60088c6d01aa 0xb7438782e31d75) (w 0x17ec19283210c52 0xa43188d830732 0x443e984db01aa 0x29a468f40298132)) (q (w 0x14741b18365147a 0x46c4f840318982 0x14c17681428107 0x3b7432f82fb0c0e) (w 0x33a401b84990d7a 0x1dbc3ff87f91802 0x35d441588211052 0x264c49389cd052e)))))))) (q (q (q (q (q (q (q (w 0x22fc4af887f086a 0x12c08389891296 0x39fc35a40e9858a 0x83460087cb1da6) (w 0x247433581b7049a 0x345448a8911114e 0x1ebc3b787ff0ff2 0x36c41588211052)) (q (w 0xdac07480350dae 0x1b14696884b1ab2 0x12c60f86291386 0x41c10b87d301aa) (w 0xa418d84e90d22 0x14240d4801104b6 0x843008210806b 0x26dc5798af51a96))) (q (q (w 0x36c1328d150f4e 0xcd46ac836b0462 0x2743628d2d1096 0x18a44e182d31e7a) (w 0x1f4c06a804b183e 0xd43188691042e 0x96c014831b0d42 0x1bc4a040358022)) (q (w 0x1e1c28c406f847a 0xd411e84db1282 0xa601480ef0022 0x86201ac1ff10dd) (w 0x2ca42c48721004e 0xb72013c4db0db2 0x39d40a9809d822a 0x162400a82de81b7)))) (q (q (q (w 0x171c2e0800901d3 0x249a07dc0110052 0xc3c07d80ff87ae 0x38ac383892e8213) (w 0xc2c36682e10c9e 0x162400a8b290a1a 0x4562e385c10012 0x6f4140805f1345)) (q (w 0x16dc4c4859b19ba 0x42608480fb0052 0xb7209fcdb719e5 0x3fa0a9c2691516) (w 0x1ba07dc0fb0212 0x1be00880fb0302 0x36a07dc51f0295 0x147c0d581c700f6))) (q (q (w 0xe2c748890a81b7 0x136c01a851f01aa 0xd601485b70022 0x3fe04b819b086d) (w 0x104403783d70069 0x1fe406e80c48213 0xdbc1b687af136e 0x273441588211052)) (q (w 0x1082062c3351aea 0x17ec6db861700aa 0x443188d831d4e 0x250c06289228297) (w 0x31618881b70502 0x31466b82411175 0x20ac41487af0ff2 0x166c26d814b0dae))))) (q (q (q (q (w 0x170400484510b96 0x1bc37284110b8e 0x42418885090352 0x3a42062c0110052) (w 0x7b406789c917a2 0x216c24c82c7012e 0x20a43fc8d930bba 0x265c09f8d830dae)) (q (w 0x166c140889d076e 0x171c2e080090b96 0xe5c00880290822 0xedc4cb80fe819f) (w 0x7340db88811086 0xe5c1be80cf0356 0x172c0088375018a 0xa42e385c10012))) (q (q (w 0x316084831100de 0x33ca067ca4d05b9 0x225207fc3b7132e 0x33c1f380ff13ae) (w 0x20ac1cb837d0e9a 0x261404f8eb11236 0x42418880c51166 0x242e585b70022)) (q (w 0x1bc01485c70b82 0x1be02f85090352 0x2f3a062c6310641 0x1c4438583870572) (w 0x18c406286cd0616 0xa42e385c10012 0x4b409c40c58342 0x6dc0a1814101d6)))) (q (q (q (w 0x147c08b8e1a81ff 0x1bc04c410989b6 0x45e118886880df 0xc3c02583171229) (w 0x21ba025c06f0022 0xd3209cc87f1c6a 0x147c6b08e1b1ba6 0xaca09fc4db0272)) (q (w 0x3be43c78791192a 0x3804686894d06de 0x1ebc19a8cf701ba 0x93441089b71056) (w 0x37636b88290ff2 0x2454434851d1b75 0x367432980dd1112 0x17642ee8551027e))) (q (q (w 0x208441489b70ff2 0x11442cd80110dae 0xa42e385c10012 0x12e025820500de) (w 0x2400880e912bd 0x1bc01485c70b82 0x2400881390166 0x1bc01485c70b82)) (q (w 0x3545ee4035806a 0xd4059840114d6 0x218201ac04b0c62 0x4401a8d4d062e) (w 0x17c03780290b96 0x2041a28224806b 0x4e428f802712be 0x1704004801109b6)))))) (q (q (q (q (q (w 0x9e03780290b8e 0x3ec447859b1b39 0x12e03780110052 0x20473a834505b9) (w 0x4428f810f0096 0x12c67f886e8097 0x440378035004e 0x22240d888a6804f)) (q (w 0x6f448a40358466 0x36ec08b404b9a9a 0xd601a804b0a3a 0x147c08780fb01b5) (w 0x1314018842e8097 0x20fc42f80e980fe 0x6ec0d8851d07b2 0x24025886110de))) (q (q (w 0x16dc0088027006a 0x171c2e080090b96 0x34ba013c06f0052 0x1c041ec88b9147a) (w 0x9c084886f0a3a 0x171c2e080090022 0x452013c06f0052 0x3744af813501aa)) (q (w 0x1b5c41487f90bba 0x170400484510b36 0x9c18880110b8e 0x255c49480291a9a) (w 0x136c0a5403580de 0xa400885c10b8e 0x3ee06a8d068097 0x143401a86310096)))) (q (q (q (w 0x302c48540358052 0x2ca400a8dd301aa 0x17742a880dd12be 0x1b5c41487f90bb2) (w 0x24228859b09b6 0xc4400885c70b82 0x24a40148d4d004e 0x37601a806f12ae)) (q (w 0x314447858b02a5 0x12c594895f06ea 0x2448a803501ba 0xa403785c70b82) (w 0x4201ac0270022 0xa4a01ac03519fe 0x7b404b8053008a 0xdd4126888f01fe))) (q (q (w 0x107c163827112be 0x242e58cab037e 0xd418885c70b82 0x1bc4ab89291a9a) (w 0x177424c882b0ede 0x166c01388290ff2 0xc4436b82170052 0x85c0258035004e)) (q (w 0xd60088cff006a 0x210c28e83d901d1 0x7340db8d4d1102 0x170400485cb0386) (w 0xd404c40458b8e 0x1bc0088027008a 0x33fc4a940278052 0xa42db806f004e))))) (q (q (q (q (w 0x2ac06840278022 0xa616781d50996 0xc241d6820f1895 0x7a41d6403586f6) (w 0x12e10e861a808b 0x4040b584430851 0x61c0a880d30912 0x25403d80230316)) (q (w 0xa94157885d03ce 0x2044517402384b2 0x2b3a037c4ab0fe6 0x8c03787ff1752) (w 0x21f41e588bd037a 0x317c16f8991071e 0x174436c83a706ba 0x26944d0830d0aa2))) (q (q (w 0x1dc35740998aba 0x2adc40a87f91912 0x1ea43d587ad015a 0x1bc1cf83cb14b6) (w 0x317c43e80231322 0x1b642e883a706ba 0x6f40c682050956 0xb7c1c7836b117a)) (q (w 0x357416a81988047 0xaa41ac87890b4a 0x73c255855b0aa6 0x1dc125806e80ef) (w 0x9941ae8c5f1322 0x394436c8551074e 0x1be4a380f9039e 0xb7a03bc31f1179)))) (q (q (q (w 0x1dc03780ab86d6 0x6a44d085510046 0x13a403380990a12 0x100406a80bc8047) (w 0x5541fe8257059a 0x19e1c785cb03aa 0x1d3450082891339 0x1ff43f987af0ede)) (q (w 0x73c07c85dd1aba 0x1da407b814280df 0x1e9c3d48ed31402 0x1f2c1ac8c430576) (w 0x3e40e78e510f92 0x169424f806e8133 0x14240d480770132 0x1b543ac4077928e))) (q (q (w 0x99c060801d011a 0x1ebc3b7874d0eba 0x2de440d85ad0902 0x1a3415784b1084a) (w 0x172c033871b10ba 0x14240d4816d117a 0x3e44ae86d9128e 0x7603b836b039e)) (q (w 0x3b4c52d820905e9 0x3c7c1d08bc10f4e 0x32543e583590ee6 0x19e0e780f9093e) (w 0x2a1c1ac8f1f1781 0x19c03785a50326 0x1dc00e836d06de 0x156c2a980f9039e))))))) (q (q (q (q (q (q (w 0x8c4a385090352 0xce443e8db90aa2 0x2684011839312ba 0x2541c280ae803b) (w 0x1d341334023811e 0x1b24381406f8f5e 0x760af801c80ef 0x297456d86950569)) (q (w 0x30c41dd88fb0cf2 0x23600e86310e3a 0x351449f802910b9 0x37241a088fa8053) (w 0x1cb436c85cb15aa 0x1b8c13940958bf6 0xf74753834104c6 0x1544056c5fb0e5a))) (q (q (w 0x744ae8c0d0c62 0x100405a408d811a 0x76046801d0c62 0x23664e8b291209) (w 0x2d600e896d0aa2 0xdbc77c8f1f19d9 0x107c3fe87af1886 0xd243df8e60817b)) (q (w 0x1a341f983b110ba 0x1b6426d8b890a32 0x9cc19f85cb12ba 0x1f1c05e88bd09ea) (w 0x26840dc87e30fd6 0x38dc43e81cf061a 0x306239896d1332 0x30431880951819)))) (q (q (q (w 0x1fac3e380bd117a 0x1544659856f0fc6 0x251c4cc816d0dca 0x25744d0830d039e) (w 0x38dc43e80b50372 0x114a04ac01d12da 0x44c4d340bd84de 0x1f0c3d788190736)) (q (w 0x21f418680bd0f8a 0x257436c89a11c6e 0x30622889050372 0x1f0c1b588190425) (w 0x1b644d080bd0182 0x241422e81b912ba 0x1fe467440bd88a2 0x3063d387ad0ffe))) (q (q (w 0xa143e1881905f1 0x1ee419582a9140e 0x310c1cd839f052a 0x80a062c4390956) (w 0x248400280b71152 0x2a04343802b04ea 0x2b6c5938cf31532 0x1a74002811b04e6)) (q (w 0x1c6c192869b1202 0x264406080c506d6 0xe4c2a88509017a 0xc3426d89990ba2) (w 0x114422c89050db2 0x26844ae84ab012a 0x21f40e780b50372 0x25600e896d1c6e))))) (q (q (q (q (w 0x25431880ad1819 0x25b40dc895d0aa2 0x3ca04ac0b5003a 0xcac4d382a9050a) (w 0x1b641cd839f052a 0x2b62ee87fd0f5e 0xb8c317850d1215 0xc94383830b0d9a)) (q (w 0x140c13940b781aa 0x1f5405b833f120a 0x17441c980ad06d6 0x21f418681cf09b6) (w 0x6e44ae84ab1c6e 0x40a056c9a112da 0x18c460685fb0e5a 0x10ec29c853b015a))) (q (q (w 0x25b40dc895d012a 0x4f200ec0b5003a 0x1dbc0378eab1d82 0x22f43fe805b0f5e) (w 0x166c2e585dd1aba 0x3c40e489471332 0x64c4f94095861a 0x2bd41788b930f3a)) (q (w 0xc3407881c90666 0x2d63a68290815b 0xd62056c4ab0159 0xb0c1df40bd86da) (w 0x1874311842100e2 0x2e2406a80a9016e 0x217436c8519071e 0xc3419980f11002)))) (q (q (q (w 0x268425580951eae 0x2b445e889f12ba 0x136c44f85091d4a 0x2344d081b912ba) (w 0x4146b08948815b 0x136c2808dd3016f 0x21f404a85128183 0x257425580ad0182)) (q (w 0x268426d889f0372 0x2da046c96d011a 0x157c046409589b6 0x7600e8551113e) (w 0x142443e81111c59 0x25b426d889f011b 0xc3473f8d36815b 0x4a42138ed2816f))) (q (q (w 0x1fe460087cb016e 0x34543d487ad0ed2 0x2de18681cf066a 0xd9425a8aa111f5) (w 0x136c28e88d51962 0xdac06a8e8e8183 0x25744a38999016e 0x212a062c691020e)) (q (w 0x31445e80d51386 0x2b406081070d22 0x25b42aa85610aa2 0x26942b2889f0aba) (w 0x136c04640ad803a 0x166c79086aa811b 0x107c2ee866906b2 0x840758fa8818b)))))) (q (q (q (q (q (w 0xbbc1788e9b05ba 0x251c482830b05c6 0xc9474d88fa8043 0x11cc06a80211206) (w 0xe8415683590f1a 0x3143fe87af0e9a 0x2dc1b5836f06da 0x136c19a89471332)) (q (w 0xc340e789a10956 0x864b6895d011a 0x8601082991179 0x8428e80311a5d) (w 0x25b444f80ad0e62 0x15742b285610aaa 0x17441c98551134a 0x172c196401d803a))) (q (q (w 0xdbc1b680668043 0x22018c49f0132 0x25b2033c4bd0992 0x744c3809998da) (w 0x35c5aa8c18815b 0x23c4a440c5861a 0x9f40f78489080a 0x34c04b800881a3)) (q (w 0x9f40f78f9b01a2 0x1c8c3b08008812f 0x5e2068c1d904be 0x67438f8e3f18fa) (w 0x1f2069c40b0b6e 0x55416c82e30122 0xb2439680d51096 0x200442e8f9b0bf6)))) (q (q (q (w 0x264419a80f9061a 0x764216895d16d2 0x34406989a51342 0x154443e85b70816) (w 0x1f600e8987015a 0x1d9c0af810b1349 0x11544ae885d01ae 0x16dc43e830d02c2)) (q (w 0x15b424c8a068123 0x1cdc3f285f50f6e 0x16c02b893903de 0x3145448ca910ba) (w 0x92c1e587670f7a 0x1c7c4ae8991181a 0x1424372804f060a 0x3e4186816d128e))) (q (q (w 0x2444d085b710fa 0x2b403e88bd047e 0x13e2a8801d130e 0xe8409e84090285) (w 0xa9c3d387670736 0x251c4cc895d018b 0xcd443e80f9061a 0xb2c1f1804a81a3)) (q (w 0xda415f89910cbe 0x287c77d885d1292 0x269406885210146 0x8fc04889a1009e) (w 0x2b42db807d117a 0x261c2a8887d061a 0x744c38063003a 0x6745c1896c8097))))) (q (q (q (q (w 0x13e186833318da 0x2694031c5690131 0x261c43e81c1009e 0x1f6025889f003a) (w 0x25b2048c1f50535 0x28d44d2856904b6 0x12c44f807d0b6e 0x762a8801d130e)) (q (w 0x2492025c2b71e81 0x227a03ec01d04e2 0x30a051c55f1406 0x75c626808f00e2) (w 0x217471487b480e3 0x14746f140ad92ba 0x303452583488187 0x16b44ae847f08f6))) (q (q (w 0x14240c687d300e2 0x20c4d089471332 0x205410940d18b36 0x221c1e3876b1dd6) (w 0xf340c140d38366 0xb1c626808f17d6 0x34c42e808f83da 0x198408d887d06fa)) (q (w 0x34e45e80831322 0x1dbc3ff82eb0275 0x7ea06bc81b1022 0x33cc1d58cf50056) (w 0x292406a86c91846 0x1608d8005000e 0x1a9c012868d0645 0x38a400280d706fa)))) (q (q (q (w 0x104404189910cc2 0x3034069837d011e 0x1604189a110fa 0x1a341e38eeb0e35) (w 0x38a40e689df1572 0xe0c03880d110ba 0x2684255811b0b96 0x20c061895d181a)) (q (w 0x1f2c7698004800f 0x251c4cc859b0b4a 0x30c4ae84ab0026 0x21f445e81b71342) (w 0xac405c80ac800b 0x1cf43b9879112d2 0x3d446a7828b0cda 0x1fcc3fb89b7102a))) (q (q (w 0x6dc00289df0bba 0x744928007117a 0x158443e89471332 0x12ac4c886610aaa) (w 0x30c4ae8c0d1342 0x25b42b2889f0106 0x261c03e89a50aba 0xdf406740058aa2)) (q (w 0x744928005072e 0x1c941a883b8800b 0x26942b2889f074e 0x2494002898700fa) (w 0x18c44f4005803a 0x744928343134a 0x744928899000a 0x374c53e4007800a))))))))) (q (q (q (q (q (q (q (w 0x15a44b6851b09b6 0xd0c4d28551113e 0x2ff400e8925000a 0x7449280050b6e) (w 0x43c1a64005800e 0x136c7528e2d1ba6 0x1e09b850912da 0x261c2a889a50146)) (q (w 0x4e002801d124a 0x26941aa89f91521 0x12012c92503d2 0x4440f4802b829a) (w 0x15944b6889f1d4a 0x14244c380130aba 0x744928005026e 0x43c026834c8027))) (q (q (w 0x62475a404d8a46 0x1344b68569113e 0x26940fb85230056 0x249400280130686) (w 0x15e40044005803a 0x12b45af40138b16 0x764ae885d1c52 0x13041b2858b0011)) (q (w 0x2ac2015c51d0182 0x50c143831901b2 0x16440b783a11772 0x73c19980f11ce2) (w 0xec419f8730809b 0x172c0ea829907fa 0x22f2031c4e9071e 0xfc02d806305a2)))) (q (q (q (w 0x745dc806f0286 0x1dd4026889f039e 0x1ff43d7876f0e9a 0x25744d084ab1906) (w 0x251c4c389251b72 0x2522038c0051332 0x28a45cf89910732 0x5040968043117a)) (q (w 0x2172021c03b00ae 0x6340018063110e 0x15e4c389470a12 0xdbc5528f1719d9) (w 0x1ce46218057117a 0x3d407580430e7e 0x13444f81cf00e2 0x1ebc3b7874d0eea))) (q (q (w 0x26842558c830ffa 0x261c4928db912ba 0x10e0028999128e 0x28040218af712d9) (w 0x144ae8c830fe6 0x10e4c389251342 0x6e44d281911835 0x2664002800b1322)) (q (w 0x13643e80f11342 0x1344b68dd915ed 0x21f4002833301e2 0x6c5008cfa809b) (w 0x89c0aa401b8fe6 0x177c42e849900af 0xfc029801b1f8e 0x172c5b3899d0286))))) (q (q (q (q (w 0x251c0028509031a 0x329c018401b81f2 0xc60e78ee70bbe 0x28044ce82890285) (w 0x1fcc3d7876f0e9a 0x6c45e80310ffa 0x227c67f896d01f2 0x26840218411009a)) (q (w 0x36e44a38999000a 0x21f41eb8925039e 0x3643b8401b930e 0x166c18d40318006) (w 0x1e543fe89a50bb2 0x10e00287670ede 0x251c00285090061 0x3974201834e8063))) (q (q (w 0x3b04738404d8bb2 0x1343fe87af00de 0x16c01881290e86 0x10c33d8143007e) (w 0x73c4a38999000a 0x36e449280f10666 0x3b2c2cd81308063 0x36c40e780050bb2)) (q (w 0x25b458a89a50666 0xf5c492889f0062 0x257400d898710fa 0x176409185de8063) (w 0x1dbc4db87ad0ffa 0x12fa026c7670eda 0x75403280090046 0x22f2011c2cf09ea)))) (q (q (q (w 0x64c2cd849900ae 0x14c68a85d90bbe 0x4f40a187a70fe6 0x13419a801d0e8e) (w 0x760028947039e 0x14764802310b9 0x334421840238b96 0x26dc68a83a1048e)) (q (w 0x8c3fe87f30f5e 0x73c4cc8005031a 0x8e0af89a5066a 0x2dc3e581931d05) (w 0x17644558403049a 0x50202dc1cf009a 0x33441b7805d1d82 0x1ebc4db8d150742))) (q (q (w 0x22f402d87fd0fe6 0x39c07a80eb0046 0x269419a804d003a 0x251c4cc800502be) (w 0x261c49281cf1b72 0x269200ec95d0d42 0x744b68b1502be 0x6c0188987124a)) (q (w 0x241200ec87d07ae 0x50c02987d30696 0x73c6dc851d0086 0x13ba011c0f1124a) (w 0x14011896d1bb2 0x3c449283331b72 0xac44f40238232 0x5f44d2402b8046)))))) (q (q (q (q (q (w 0x2494015896d162a 0x6c00e8023113e 0x6e1eb898710fa 0x6a00ec9250486) (w 0x13c00d402381de 0x7444f887d0382 0x1dfc00f8a9a8057 0xe6c15483190f12)) (q (w 0x1e9c0b78171178a 0x2e843a388d90e96 0x142fe802b134a 0x7044d0830d1332) (w 0x227c199887d01e2 0x26400d401f803a 0xac6ec8c868057 0x3c44ae830d000a))) (q (q (w 0x7444f833310fa 0x28d200fc01f1322 0x7e00f801b0b0e 0x31b41868b0f12d9) (w 0x6c002801f134a 0x614011887d003a 0x27e44d9401b8036 0x1c26d8ea51caa)) (q (w 0x249409b850912da 0xd2003c01b0dca 0x7cc45e81dd087e 0x24944ae80070036) (w 0x7608283e0800f 0x2f4a00fc37f1c06 0x3a9426d8399012a 0x144a011c509026e)))) (q (q (q (w 0x20e43fc85db0b36 0x8c4c886610436 0x3a94087801f01b6 0x4dc002850909b6) (w 0x2574255889f0036 0x7e4d08987134a 0x7c4b68bcd1349 0x2cc003889f124a)) (q (w 0x2cc00d40078036 0x25b4752838a803f 0xfcc2068b4305ba 0x18ba011c1370a12) (w 0x1b3401185190e22 0x3a44184830714fe 0x1422080d51322 0x227c0e489a10036))) (q (q (w 0x1e4ae8987000e 0x8e1f280550c35 0x4ca003c01f000d 0x1c00fc01b01aa) (w 0x4041f0400780be 0x7a4015c151029a 0xc6492801b000e 0x11201ac339000d)) (q (w 0x4340bb80af0582 0x3a2c0d183e103a2 0x1c0f485cb0706 0x39244c840438036) (w 0x6842068d5f0592 0x13e12e8990808b 0x684022859b180a 0x3c0430d4045881a))))) (q (q (q (q (w 0xb24107823904c6 0x2fac51d826280b7 0x17ec02d86290d3a 0x2f7c314405b8592) (w 0x11ac30d823900aa 0x17ec1648fb100b6 0x1fcc7b383ff1322 0x138c0ae885d18de)) (q (w 0x5241f0807500f6 0x10c45e80451d6a 0x25b449281e9000a 0x9437280310a3e) (w 0x261c00d800712ba 0x11044c840259342 0x393446d800c8063 0x1cec0588adb04c6))) (q (q (w 0x103451180210b96 0x29e41e5804e801b 0x14400688bd037a 0x3ad40a2840d0342) (w 0x268425580e7028e 0x147c4b689870726 0xba40ed8030801b 0x147c4b689e11776)) (q (w 0x1c00d81e710ba 0x6ac2ef87fd0f5e 0x8605580050956 0x6c003800d0291) (w 0x261c4d080250042 0xc52006c00512ba 0x6c006802180d2 0x2b32018c11d001b)))) (q (q (q (w 0xcd401888bd037a 0x12ac002800d134a 0x261c012895d1342 0x74c59a8d5a801b) (w 0x2ecc010814e8063 0x142ef87f31402 0x232002c1bd0036 0x25b426d8e15076e)) (q (w 0x14003801b026e 0x6c0068031117a 0x25744d084ab000e 0x7c02f8987004a) (w 0x2fe2002c01b006a 0x361e3800780fe 0x18642c9802f06c1 0x265c799881f07d6))) (q (q (w 0x7e298802c8037 0x144bd85491349 0x1c6434e8bea804b 0xb639381f10766) (w 0x37ca017c3d71249 0x8d442540318092 0xb8c0368228806b 0x1a0c23840439492)) (q (w 0x265c0b440458136 0x272c76d89968093 0x22f41c787170d92 0x2e4a027c59b0b46) (w 0xfdc1fa843d1e62 0xab411b825480a3 0x26dc68a83a1050e 0x4bc09587af0e9a))))))) (q (q (q (q (q (q (w 0x177402887fd0fe6 0x159444f804f07ee 0x26644a385510aaa 0x25b4002897b061a) (w 0x26844dc84ab162a 0x14d45c381cf066a 0x1cc40e789a112ba 0x269419a85d10726)) (q (w 0xbc002897b0a92 0x3c2c024404f90fa 0x1a6c36286c711f6 0xe3c27a8bff0e2e) (w 0x25ec2cd85a3117a 0x131404940498ba2 0x75447d8f33103e 0x13d45cf83d1174a))) (q (q (w 0x20c43d3828e80ab 0x277a02dc661039e 0x16c24f8b9508fa 0x3eaa02dc661039e) (w 0x17745ca87fd0082 0x1a945824041839e 0xaac21e8f310082 0xcd40e7830d1726)) (q (w 0x1ff47708faa80bb 0x17424f841f0082 0x3ac02a88bd00b6 0x251c5c980e701ea) (w 0x198415584111332 0x2c544b6800b1322 0xcd40f0885d039e 0x25ec1868393134a)))) (q (q (q (w 0x152020c9a1000a 0x4bc45e8ba5132e 0x1240f0885d0082 0x15442b08565113e) (w 0x17441c98731061a 0x2c544b682cd066a 0x25ec2a489a510fa 0x13c4d0802f000a)) (q (w 0x22f45cf8cc48083 0xe8444f8e1f054a 0x21743d780b50ff2 0x1264258883b1072) (w 0x19840208aed0dde 0x25b4027800b1322 0x15244d28335162a 0x144bd830d1342))) (q (q (w 0x10643e802f039e 0x73c18683331bd1 0x142a4897a8093 0x6c06388fa809f) (w 0x6e2c085fb0062 0xa94157809710b9 0x198458280319342 0x76427a801b1322)) (q (w 0x39c078889f173e 0xb0c0aa40558f46 0x2e7c27a885d012e 0xbc43e81c10396) (w 0x16e02089870b7e 0x21f418689a100aa 0xcd402089870726 0x156017804f134a))))) (q (q (q (q (w 0x17619a830d1bd1 0x18e19a830d0189 0x1bbc49c8fab1075 0xbfa032c56b0f96) (w 0xf244188d3f0f4e 0x30343308065094a 0x18c07580611322 0x10418685a70b52)) (q (w 0x266411f805d09d2 0x257402a88bd128e 0xbc02789a5066a 0x144bd887d1342) (w 0x2c146d08d4a80bb 0x1ce403089910cc2 0x2e4c1fb80f501d6 0x15445e823f00ba))) (q (q (w 0x26844bd8999128e 0xcd4002887d061a 0x2574017804f134a 0x176207826a80ab) (w 0x78c1bc81a7014a 0xc344d0880110ba 0x269419a800510fa 0xe3c4ae802f009e)) (q (w 0x18e02089870b7e 0x2e7c0ec84f50035 0x18c07380f1113e 0x261c017839310fa) (w 0x28c200dc04f0082 0x2daa031c335061a 0x227c27a88310062 0xc2c171806301e2)))) (q (q (q (w 0x6c4c8866101aa 0x4bc45e838f00b6 0xc344d0897b00aa 0x1044c3800510fa) (w 0xbc02789a5066a 0xf6400f88bc8037 0x133c003811f08d2 0x217449f87671cde)) (q (w 0x198415f82a7059a 0x7e4293899101ce 0x26844bd801b0016 0xbc1c9887d061a) (w 0x26940208987000a 0x3b6c02e4007809e 0x25745b48991071e 0x6e002897b0112))) (q (q (w 0x6a00fc38f0345 0x3e6c25e8b470d9e 0x14cc40085f110ba 0x3e418689a112ba) (w 0x7642df8551066a 0x21f45918569113e 0x1c4b68089005e 0x1044c3800512f6)) (q (w 0x23ec1f180448037 0x3c2c6f682631e66 0xc631e85fb1d4e 0x1b415f805710b9) (w 0x93c01889910cc2 0x7c39d815702b6 0x26842df81d90036 0x227c2a88041130e)))))) (q (q (q (q (q (w 0xbc43e8b230ad2 0x25ec003896d0112 0x8fc1da401b800a 0x25b4044801b117a) (w 0x25ec017830d000e 0x2bea003c87d000a 0x6e4928007020e 0x3c40d6833d1725)) (q (w 0x2ca4584401f825e 0x34b4314402f8e3a 0x41c2cd80d5071e 0x3542018c0070d22) (w 0x18a44e181650d8a 0x1a4406a838f1a0e 0x1060028007020e 0x3542b088491a0d))) (q (q (w 0x4bc2d184a700a2 0x269419a8041117a 0x26644a38549020e 0x2574186800712f6) (w 0x6c4c381cf000a 0x1340a1404190fa 0x73c18680f10aca 0x1d9c52d89d6808b)) (q (w 0xe3c3b08038809b 0x3cd429940398e46 0x104076800680a3 0x14602885f680ab) (w 0x50a02ac59b00a9 0x227c0e080f1009a 0x6c012887d061a 0xc3452f8142809b)))) (q (q (q (w 0x16fc01c405b866a 0x13402080070073 0xfcc08380fa809b 0x22f411f812f0e9e) (w 0xc34003897b009a 0x15400d887d000a 0x5ec2348532809b 0x78c3ab8e23071e)) (q (w 0x25ec44f801f117a 0x6c0128005061a 0x21f40268e2909a6 0x15602080070e46) (w 0x7bc2658fbb00a1 0x134c167872300aa 0x10402680531c52 0x106003887d000a))) (q (q (w 0x8842bf87291875 0x1c7474a8986809b 0x1c002897b009a 0x12ca028c59b0082) (w 0x2a3c05f80bb08ae 0x1d1c3a587f90f4e 0x16742d080451742 0x1160788333061a)) (q (w 0xcc66383cf08d1 0x1d9c500825312da 0x1c002897b0286 0x3c4020801b061a) (w 0xf946e6405590fa 0x1c8c62e8119058a 0x10402a805300bb 0x1144c38053800e))))) (q (q (q (q (w 0x227c0e08051134a 0x144bd8999128e 0x21f400d80070d42 0x1162cd80410822) (w 0x261c2d185cf1179 0x2694110804d0b1a 0x22f2028c59b12f6 0x144bd85a30062)) (q (w 0x23ec55e8a088063 0x1a2c1de80791f32 0x46402e8073058a 0x166c3918c5d099a) (w 0x10402280510dca 0xc44c38005000e 0x1162c08cc68063 0x22f4003802f0441))) (q (q (w 0x6c44f8049025e 0xbe43e800512f6 0xbc4d28a191aa9 0x6c1998031061a) (w 0xbe43e889f01e2 0x88402689b51f75 0x261c0208007000a 0x16fc0294049805e)) (q (w 0x144bd801f117a 0x70444f887d061a 0x269401789870036 0x73c02d401f8092) (w 0x1e9c05d85dc805f 0xbc43ce8a5b0ff2 0x1040038029005e 0x7c58a896d09ea)))) (q (q (w 0xc345c9812f117a 0x9419a8031039e 0x21f4002897b0036 0x8b45cf82dc8053) (w 0x22f411f833a805f 0x1c002897b0072 0xcd400f887d061a 0xa44c3801b004a)) (w 0x4b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5639163528150468646624258305368070),(1,25994340227052891329839108),(2,14429388853),(3,131951596863541),(4,14631420108),(5,125908377215096),(6,8560302678878136180805),(7,954868682239680565),(8,1736825),(9,121510330744989),(10,139103187992767),(11,8296317647994327530687072294838290),(13,83570937298997),(14,117108257235081),(15,85772108496949),(16,1253513),(17,1044961020786090120),(18,83570937208852),(19,1761401),(21,118757994504345),(22,1013431974902612125),(23,8301994210401518329990),(24,83570937552949),(25,132506520821961),(26,4381527898810176510181312172187701),(27,11327987028696014224803462441531673358065889181724),(32,109961364308021),(33,125357816029237),(34,8892344075504248758429),(35,123709353894041),(37,6457081089159628685448),(39,139098422444085),(43,8191291204871245668488),(44,7969925795479465107591),(47,241),(48,15369683144),(51,123709689569425),(53,125908377215129),(59,1139540462862303411),(61,10268844169),(64,13490135177),(66,11363487115820214427668),(67,4462526301070741855843290250944529),(68,8322211925),(69,64683176598057553211367477),(72,123709554892945),(78,959350843269857414),(79,2535600816102031307675343092178969),(80,15385147569556372856885),(83,4868318109604165922084120947654791),(84,11745353873),(85,63),(90,1950094376336334873),(94,18777495598732707710884520403459776543),(100,12013740169),(101,1013416029769162905),(106,167),(111,8855509135252101005375),(112,76472860080309007312625748),(113,16980517096),(125,16175136966),(131,1974505),(140,16175145161),(144,16175079510),(146,127556839063705),(147,954848892909838389),(172,14362878105),(177,96768030285959),(179,995397782834741403),(180,554663636416095013490213978260),(191,117655261069376),(202,708130115659502703898238566414),(203,139103322153119),(208,1368199),(210,117108525670534),(212,876630),(226,96718677764131257143500817),(242,4612194978516762591264),(249,58336316040571102230388767),(253,96768164659336),(254,1646745),(258,548888),(266,11611185285),(269,14020088505352818434077),(271,15570616456),(272,139102583947384),(273,122610379268216),(277,132505513148489),(279,15034138720),(290,170161290326080236404376879884821498101791),(292,14020088499305101885472),(298,3910993502291873857566),(305,12483674284),(308,8043753310768690602117),(310,1153045213960806560),(312,2072769),(318,131951194415241),(320,36574175444404036694376480),(322,499942443484299308),(328,1387144422915022873),(334,262470492258846274375459053589),(335,9335137992516650147926),(339,15385147543165073793044),(347,11879702673),(350,4706086072595375122614221395918901),(351,37783101313542317509124113),(353,11879686289),(357,15638241481),(358,1908937),(363,90553272473318811044626093697861214507300923329527812),(365,1466420),(366,9798992004),(367,190),(370,36573843402994766131363865),(371,7896107267044367990837),(379,11363446580122616930309),(380,111225344864159682825822285),(382,1139534415213011077),(384,16174882951),(385,14430052505),(393,11053866268715675318325304529186331938216548179988),(394,10268778630),(398,110511590187161),(399,159),(403,8855468603404606578841),(417,16980385985),(418,117111478493317),(425,66801047699544089108652085),(431,7084401006900166230069),(435,178),(440,1085490663821090912),(442,4612231007312170688537),(443,67707815756637076653809812),(448,66801047699485813583093813),(450,12819202207),(460,15369674885),(465,626473225600981800705675730997),(467,172),(468,10671390840),(471,6383294112865595826311),(475,1080985420899664029),(491,193),(496,10268852361),(500,34156065406625514898464798),(504,1139534415614607388),(509,13577884612119143186529),(527,12987016787981033013279),(529,299615645240548861401681559577),(537,123708548292761),(544,15369691289),(562,8855513638850856026253),(627,67102393593621030745907342),(634,120410818732189),(635,47834460495901),(647,16845881510),(676,139098422173749),(678,1139532216055480416),(726,262472003637517751443241058334),(753,9297717512285738139678),(826,37783101282021518969634833),(847,1139532216055480440),(885,37783101282028116576272404),(888,139103322153117),(927,1823994134176776196),(928,3318039),(934,3547445),(938,3318025),(945,76472675441731484377055377),(951,3547417),(956,3547423),(964,1783483730447679532),(966,1819512527466643500),(983,3547457),(993,3514697),(996,14942340130748496445506),(999,1013427027301343385),(1001,122060220833993),(1003,12580972226334580670496),(1008,29319845718415974894657558),(1020,3514721),(1023,3416421),(1034,3481969),(1046,963850593599782998),(1058,16980517054),(1094,7084410015748688412725),(1109,12987070831176427577376),(1115,123709488275657),(1124,111225787599526599590420497),(1128,76473413554725100480798930),(1149,119860593524856),(1157,8855410051111690846340),(1175,140754468700333),(1181,633901773527669425848832401556),(1186,1458348),(1188,80273342496888),(1196,132504641650854),(1227,1080981019094589574),(1229,1564844),(1231,9335047906772287815708),(1243,3416445),(1256,1013427027905683604),(1261,1013428674085724296),(1265,1017927326380392583),(1269,12550766758),(1277,1360031),(1280,3416405),(1283,812187197062818173496804843588),(1288,240188780329896536974230421536),(1296,111225344855152483302383633),(1302,1139548159443697773),(1338,11363757331797856657444),(1345,139103322153148),(1349,990910679572783251),(1350,96718234826099056733061137),(1370,96718234970215894479208465),(1381,4612122919274463854624),(1384,1531274456545533971),(1385,132505044328614),(1404,12987016787981905764384),(1409,176480005750844),(1414,131955757621360),(1418,4612122914324849532953),(1422,3579051200252807127069),(1430,37783101282034713646080029),(1464,12101532538946816909380),(1484,1139529467276009619),(1486,137454121820307),(1487,117108659953811),(1490,110511590088839),(1495,37782510954696408232853535),(1501,96718234826099057001496593),(1507,1711436585461653564),(1508,4612172464368527114300),(1527,36573843402994766265679897),(1536,12986944720490987782175),(1542,1080989262948409417),(1545,36573843218329037118275592),(1571,5111761501465225093738135687962820),(1576,1026930674324349033),(1580,2535581005434108737882547497992209),(1594,131954147115140),(1625,2515281262251981731506388558430236),(1628,66498779337646440900501652),(1652,881519697280694527320983674912),(1670,36573843258876829008003104),(1673,96716463898127886784397343),(1678,139104395952316),(1681,1139528917520556191),(1697,37782510954692559136620573),(1722,1693419987324641333),(1729,1080989268317249641),(1730,139104060448981),(1746,117657945710616),(1754,12986944724889504325663),(1782,127558517121225),(1800,123159664599136),(1801,70125593703468927116034120),(1817,4464621025926817800248),(1821,5111761500255745718640966422413385),(1828,4612194980717128228937),(1836,118761685950599),(1840,111225344864159680946511889),(1849,118760477499525),(1851,17181687967),(1853,529902414494705247877689942041),(1856,8449599694788474675347),(1865,1022438075987951764),(1877,96716463925153882997776413),(1880,1693419987928686648),(1883,7895909108658213396501),(1884,500954135271504590834185972977202096439313),(1897,14647012049144898576388),(1901,12752142471),(1923,138552827412601),(1925,127558517072007),(1937,96717644530288698027540505),(1982,1013428674085724308),(2013,123710025072760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2710617 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x18a447d86cb02d1 0x1a4406a855115a6 0x39c08c85d11596 0x10400281cf0062) (w 0x13c4d28335000e 0x3e44b684f50036 0xa600f887d004a 0x18a43658cb91d25)) (q (w 0x46434880d512b2 0xe61f980fa8063 0xe43f085510061 0x3e44b680e70232) (w 0x4bc0038041004a 0x6c43e8029117a 0x11200dc00512f6 0x6c4c389d11f76))) (q (q (w 0x9407380f912da 0x21f40038041003e 0x24940028158800f 0xf840a4401b800e) (w 0xc1c064821e803f 0x272012c10701aa 0x2e7c00f4029820a 0x1d8a00fc11103a6)) (q (w 0x4440a740398b1a 0x25740308c0c8083 0x2eec34680de808b 0x7ea024c3931cc2) (w 0xb0c03d821501aa 0x278c34f8076809b 0xb8c13d82771292 0x13418381fb0d9a)))) (q (q (q (w 0x1ec16f899b0586 0x25b4199804910ba 0x20543fe87af163a 0x2cb44d280d50fee) (w 0x36d402280611322 0xc7c45e81c90956 0x25ec00d895d000e 0x1364d085d1000a)) (q (w 0x1ec066827903f5 0x88c152885d0926 0x545088bbb0d3e 0x13416f836b1336) (w 0x1844c88b2d134a 0x25b43fe87af01aa 0x26842558b1d1b6a 0x168c19981c912ba))) (q (q (w 0x25ec00d831f117a 0x13602f8007000a 0x174402483a31441 0x1411089a10036) (w 0x1ec0a440498db2 0x54184404f83ce 0x354027885d0092 0x1ff43fb87af102a)) (q (w 0x7c45e81bd1b6a 0x6c110858d0222 0x12ac026889f12f6 0x1c022895d1342) (w 0x4440274015800a 0x3924464896d10ba 0x1fdc40a80611322 0x269418f88bd1b6a))))) (q (q (q (q (w 0x25ec00d8007002a 0x12ac026889f000a 0x5602f895d1342 0x1c022c3450751) (w 0x25ec2d188bd002a 0x1cc473b4049800a 0x168c45e80490442 0x6c1c985d10b36)) (q (w 0x1da024c00512f6 0x58c183827b04ee 0xe9c01482c30342 0x136040852b029e) (w 0x14ac01484fd00b1 0x14ac026869f029e 0x104100404d8102 0x14ac0a88045009a))) (q (q (w 0x81c0b1404d8102 0x39c01482c305ea 0x80419a8377074e 0x2042958151008a) (w 0x227c10d883b0e9a 0xe4c02689a50cc2 0x264400385d10036 0x1044d080150016)) (q (w 0x54003852b0102 0x1060e48d428017 0x22419a855d175d 0x11418e88bc808b) (w 0x25b40448041113e 0x6c00380490016 0x17c00a800512f6 0x560fb80ca8017)))) (q (q (q (w 0x77c7be801d02a1 0x3544f5401b8a52 0x1c7c541892f06be 0x1c4b680470afe) (w 0x18200ec00b130e 0x19d44c84041800a 0x217400e89a50082 0x25744d0815103ea)) (q (w 0x249444f83330a52 0x261c003896d008e 0x59c280401d8016 0xb8c07283a704b2) (w 0x741f0810509be 0x261c4b6801b0a52 0xaa00dc0070016 0x25b4294801b03d6))) (q (q (w 0x6e003800b130e 0x261c0f980151179 0x6c4ae80070016 0x25ec27b801a802b) (w 0x1bac4c8401d800a 0x25740a480e700c2 0xcd4010897b0112 0x7ac002897b0112)) (q (w 0x227c003800b130e 0x6c00a8925003a 0x24bc4a240159342 0x15fc468871f0d9e) (w 0xe7200dc3270a5a 0x684184836b1606 0x5440d5814f0052 0x269433082af0102)))))) (q (q (q (q (q (w 0x7d4199885d0036 0x11c0a88991124a 0x20429689a1064e 0x261c00a8433113e) (w 0x1a00dc0070016 0x1f5a00ec00502b2 0x39cc63a84f306d6 0xb2c0114021878e)) (q (w 0x26440558c588047 0x49c15780210046 0xe9c048814f10ba 0xcf42b480fd1342) (w 0x276c45e81af0112 0x10cc44f852d0102 0x1c0058987002a 0x74492800512f6))) (q (q (w 0x1602f801b12da 0x12c05384650545 0xe142738263056e 0x7541d780a503aa) (w 0x2e73d8970800f 0x2a400389970071 0x5c3dd400789ea 0x3ac01b8459140e)) (q (w 0x1c4588313083e 0x214c2cd8a8b04fa 0x3ae414085511126 0x24640e784230522) (w 0x1b6436980d504e2 0x12ac71984e9004e 0x1fe43e1882b0e9a 0x209c40a83fb1052)))) (q (q (q (w 0x18e420883111d62 0x12003c0050022 0x1c4be80158da6 0x1420880270a6a) (w 0xf1c01a882c800f 0x11cc5b882690012 0x16b406a8b9f09ea 0x63400280271126)) (q (w 0x9c29a80110da6 0x20541fd87c31c66 0xdd431c8411104e 0x2be42aa82811156) (w 0xc4475888290ff2 0x2462004c007000a 0x22c400bc09f07ae 0x209c40a83fb004e))) (q (q (w 0x18e420883111d62 0x1c00486d3000a 0xf5c4534007800a 0x1c0e781b7063e) (w 0x1e0028027161a 0x1c00280271c21 0x1e00280271b4a 0x224445780e110a1)) (q (w 0x25f41a189188013 0xc4c3788eb68037 0x6c0cb88b1036a 0x25d4188863912fa) (w 0x6e00280271262 0x246200ec3830059 0x9c18883d7054e 0xc447588821000a))))) (q (q (q (q (w 0x1c00280110036 0x762df801c8043 0x19c5cf827d00ad 0x7448c808710a6) (w 0x16040ec85bf004e 0x3adc002801109ea 0x1c00280270042 0x9c4ba8016803b)) (q (w 0x1401388b1000a 0x44003801b003a 0x1e00286d3000a 0x136c17e8b991215) (w 0x9c00240178a36 0x140038b0d0037 0x140138da4800f 0x25f2003c007003b))) (q (q (w 0x9c4584021804e 0xae01389188047 0x8aa016c02712e1 0x1b4c0038005004e) (w 0x242f14007800a 0xd61b880048013 0x21201bc0271261 0x304a020c005061e)) (q (w 0x20ac3b7813d007e 0x9c4010403f8dae 0xac0024045800a 0xfc0004045808a) (w 0x20ac3b7813d1826 0x5c4a940018dae 0x18b200bc88f129e 0x5c166840101aa)))) (q (q (q (w 0x214c5d2802e8093 0x2544458889312e2 0x178c0248961005f 0x2600489628093) (w 0x2401787d3002d 0x2a43b1402f8bc6 0x12e75c858d10a6 0x2026c19712e1)) (q (w 0x20ac3d78255156a 0x1e343a087550dae 0x9c4b9404f839e 0x14e17b82d680a3) (w 0x73c609803f009e 0x1b5c415874d0082 0x2027c0050622 0x20ac3d78255151a))) (q (q (w 0x1e343a087550dae 0x104609803f00a6 0xc4436b882b0e9a 0x143c5164001800a) (w 0xbc419483950d52 0x209c40a882b0e9a 0x10600283110dae 0x10200bcd23002d)) (q (w 0x1a3438884910a9a 0x1a84024802f0012 0x20ac06a80b50042 0x6d40e583110dae) (w 0x13a4007402f800a 0x13c000802f001f 0xe2000c0050726 0x3a0416e402f8152))))))) (q (q (q (q (q (q (w 0x6542ec40398732 0x25cc17c87c90b3e 0xec0a0803d0072 0x1e24142873f1da6) (w 0x2fba01dc41f0f1a 0x8c01d832b06da 0x73c75c8853005e 0x224c2c686f112e2)) (q (w 0x4401386d912a2 0x407380f501d6 0x1de43b78021016a 0x205441487f91056) (w 0x1418886d7104e 0x4401383808003 0x354287865f0e06 0xdac14683290d52))) (q (q (w 0x20ac3d78f2305ca 0xc4436b8827102a 0x25c2017c2a9000a 0x2b4431583f10802) (w 0x15444cf8003059a 0x197c17987030032 0x143c18586a90d9a 0xe7c194836b051a)) (q (w 0x4f4609803f0742 0x28043a6876f0f5e 0xaa441388151042 0x1b5c41580d5016a) (w 0x132001c0050622 0x72c0078009002e 0xe4c35080230006 0x20ac05a8021005e)))) (q (q (q (w 0xe00283110dae 0x25c2004c1b51a25 0x1b640cb88930096 0x39c0788011004e) (w 0x8400480230006 0x205402280010552 0x20a441387af0ff2 0xc4400386d71056)) (q (w 0x9c0bf4001800a 0x25e2001c001000a 0xd4c68e4009804e 0x21141b58bef0652) (w 0x141c9801b0022 0x4414f826c801f 0xd438e801b12a2 0xc0108009001e))) (q (q (w 0x6a40008007000a 0xe01b80048003 0x3e2fd8f0b0071 0xe647858b9d05b9) (w 0x25e431980510bf6 0x4436c863101c6 0x6c4a8897d002f 0x1c00280030002)) (q (w 0x3c6f683b68003 0xe16680330bf6 0xc0400981a50061 0x2007c0d515a6) (w 0x384a000c0050da6 0x1bc44494013840e 0xb944158971016a 0x1400883110dae))))) (q (q (q (q (w 0x24644bc8331055a 0x5c4cd8271108a 0xb9c00082650a92 0x3c1c002801b000e) (w 0xaf2000c0050036 0x9c4a840178c7a 0x8601388928033 0xcbc53a8bc70025)) (q (w 0x20844db882b0e9a 0x4400180428027 0x8400380190056 0xbe002800106ea) (w 0xb945f7801307d1 0x25e402886331aea 0x6c005800f0006 0xdd401085d10622))) (q (q (w 0xb340178001066a 0x1400381a90032 0x92420f829c8027 0x20a44db82a70ff2) (w 0x18cc6ba8bc91042 0x25e402881e50cc2 0x9c005800f0006 0xcd40e78b150026)) (q (w 0x6a400c8021005e 0xdd42e88311000e 0x1436980050002 0x141eb802a8017) (w 0x214a007c0050da6 0x18cc15f8bc9001a 0x22dc19a80050cc2 0xf7c623400d8a4e)))) (q (q (q (w 0x3402885fb002e 0x3c00086e5059a 0x2c01688b712f2 0x5400280070032) (w 0x2c00a802d0242 0x14008816d000a 0xc00680508027 0x140908979059a)) (q (w 0x4c0108011116e 0x3c00a8019005a 0x400280070016 0x17c6c14001803a) (w 0x3540928003800a 0x25e2003c0010c62 0x1c0008441004a 0x31441818972800f))) (q (q (w 0x2e00286330002 0x8bc4a883270021 0x2c00080050882 0x1400386a10c72) (w 0x8bc0908978800f 0x714429400b8036 0xf1c3e780911126 0x28419a87a71792)) (q (w 0x3600085290cc2 0x444014888d1db5 0x2a0c49d86cf04fe 0x25f46c2871f11a2) (w 0x22c3508393001a 0x14008852912e6 0x2462006c001045e 0x8bc008800d008e)))))) (q (q (q (w 0x2c0038001000a 0x182003c005004e 0x4002801100d6 0x1b4c0028027000e) (w 0x7f40004007800a 0x3618a814e8017 0x38ec122801f0045 0x4dc10286e5066a)) (q (w 0x2418783930002 0x2f46864013800a 0x33a465983331d56 0x30042ee85df0b3e) (w 0x4c4fd88b1037a 0x40288137040a 0x17c00484ab01aa 0x1ffc41587af09d2))) (q (q (w 0x1b5c41487f91042 0x32004c005061e 0x2428f8e590052 0x1400580190006) (w 0x182001c1a90002 0xc03580010882 0x1436980070002 0xb6c0028011001e)) (w 0x6ce 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h59 h64 h75 h81 h91 h92 h115 h122 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2710617 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,Z827,(R u115 Z1799 115),Z2554⟩,⟨⟨Z187,Z3940,Z187,Z187⟩,(R u85 Z1112 85),(R u37 Z1973 37),Z2797⟩,⟨⟨Z486,Z4040,Z486,Z486⟩,(R (R Z1340 u92 92) u122 122),(R Z2166 u122 122),(R Z3207 u122 122)⟩,⟨⟨Z718,Z4135,Z718,Z718⟩,(R u127 Z1588 127),Z2368,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,Z927,Z1845,(R u115 Z2630 115)⟩,⟨⟨(R Z298 u69 69),Z3959,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),Z2020,Z2859⟩,⟨⟨Z506,Z4074,Z506,Z506⟩,(R u85 Z1488 85),Z2254,(R u127 Z3294 127)⟩,⟨⟨(R Z772 u75 75),(R Z4162 u124 124),(R Z772 u75 75),(R Z772 u75 75)⟩,(R Z1632 u64 64),Z2387,Z3608⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3896,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1028,(R u101 Z1890 101),(R u115 Z2679 115)⟩,⟨⟨Z377,(R Z3981 u20 20),Z377,Z377⟩,Z1219,Z2048,Z2910⟩,⟨⟨(R Z590 u44 44),Z4094,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1529,(R u101 Z2304 101),Z3326⟩,⟨Z789,(R u101 (R u65 Z1698 65) 101),(R u127 Z2420 127),Z3656⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3919,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1073 85),(R u101 Z1933 101),Z2764⟩,⟨⟨(R u65 Z449 65),(R Z4021 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2102 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z654,Z4114,Z654,Z654⟩,Z1548,Z2343,Z3427⟩,⟨Z811,Z1753,Z2465,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,Z900,Z1809,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z258,Z3946,Z258,Z258⟩,(R u21 Z1132 21),(R u101 Z1988 101),Z2803⟩,⟨⟨Z492,Z4045,Z492,Z492⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2170,(R u127 Z3246 127)⟩,⟨⟨Z722,Z4139,Z722,Z722⟩,(R u127 Z1595 127),Z2372,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z934 u81 81),Z1861,(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,Z1191,Z2026,(R Z2881 u64 64)⟩,⟨⟨Z513,Z4079,Z513,Z513⟩,Z1500,Z2262,Z3304⟩,⟨(R Z776 u75 75),Z1647,Z2400,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,(R u101 Z1895 101),Z2686⟩,⟨⟨Z400,Z3993,Z400,Z400⟩,Z1223,Z2052,(R u121 Z2941 121)⟩,⟨⟨(R (R Z612 u75 75) u92 92),(R Z4098 u124 124),(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,Z1536,(R u101 Z2317 101),Z3333⟩,⟨Z793,Z1724,Z2426,Z3663⟩⟩,⟨⟨⟨Z175,Z3925,Z175,Z175⟩,(R u21 Z1078 21),(R u101 Z1937 101),Z2768⟩,⟨⟨Z460,(R Z4025 u20 20),Z460,Z460⟩,Z1300,Z2117,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4119,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1552,Z2348,Z3434⟩,⟨Z815,Z1757,Z2472,Z3747⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3827,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z906 u20 20),Z1818,Z2586⟩,⟨⟨Z285,Z3950,Z285,Z285⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z498,Z4065,Z498,Z498⟩,Z1410,(R Z2217 u123 123),(R u127 Z3257 127)⟩,⟨⟨Z736,(R Z4145 u124 124),Z736,Z736⟩,(R u127 Z1599 127),Z2376,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u115 (R u91 Z971 91) 115),Z1867,Z2647⟩,⟨⟨Z344,Z3971,Z344,Z344⟩,(R Z1203 u20 20),Z2031,Z2887⟩,⟨⟨Z521,Z4083,Z521,Z521⟩,Z1511,(R Z2272 u124 124),(R Z3316 u124 124)⟩,⟨Z781,(R Z1655 u92 92),(R u127 Z2411 127),Z3620⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3907,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1046 21),Z1905,Z2700⟩,⟨⟨Z404,Z4001,Z404,Z404⟩,Z1227,Z2056,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4104,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,Z1540,Z2329,Z3351⟩,⟨Z797,Z1732,Z2435,Z3670⟩⟩,⟨⟨⟨Z179,Z3929,Z179,Z179⟩,(R u85 Z1104 85),Z1957,Z2777⟩,⟨⟨Z471,(R Z4030 u20 20),Z471,Z471⟩,(R (R Z1311 u25 25) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3187⟩,⟨⟨Z697,Z4124,Z697,Z697⟩,(R (R Z1579 u27 27) u63 63),Z2356,Z3454⟩,⟨Z819,Z1763,Z2483,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,Z923,(R Z1839 u44 44),(R Z2592 u122 122)⟩,⟨⟨Z291,Z3955,Z291,Z291⟩,(R u85 Z1167 85),Z2011,(R u127 Z2841 127)⟩,⟨⟨Z502,Z4069,Z502,Z502⟩,(R u21 Z1461 21),(R (R Z2222 u75 75) u123 123),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z749,(R Z4156 u124 124),Z749,Z749⟩,(R Z1628 u64 64),Z2381,Z3566⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,Z1018,(R u37 Z1873 37),Z2664⟩,⟨⟨Z353,Z3976,Z353,Z353⟩,Z1215,Z2044,Z2906⟩,⟨⟨Z566,Z4087,Z566,Z566⟩,Z1516,Z2276,Z3321⟩,⟨Z785,Z1659,Z2415,Z3649⟩⟩,⟨⟨⟨Z152,Z3913,Z152,Z152⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z417 1),Z4013,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1232,Z2061,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z647,Z4109,Z647,Z647⟩,Z1544,Z2335,Z3375⟩,⟨Z807,Z1749,(R (R Z2458 u44 44) u64 64),Z3710⟩⟩,⟨⟨⟨Z183,Z3935,Z183,Z183⟩,(R u85 Z1108 85),(R u37 Z1962 37),Z2793⟩,⟨⟨Z475,Z4036,Z475,Z475⟩,(R (R Z1336 u92 92) u122 122),Z2152,Z3199⟩,⟨⟨Z704,Z4129,Z704,Z704⟩,(R u91 Z1584 91),Z2362,Z3467⟩,⟨Z823,(R Z1791 u51 51),Z2487,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z828,Z1800,Z2560⟩,⟨⟨Z188,Z3941,Z188,Z188⟩,Z1128,(R u101 Z1985 101),Z2798⟩,⟨⟨Z488,Z4041,Z488,Z488⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2167 u122 122),(R Z3209 u122 122)⟩,⟨⟨Z719,Z4136,Z719,Z719⟩,(R u127 Z1589 127),Z2369,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,Z929,Z1846,(R u115 Z2632 115)⟩,⟨⟨(R Z323 u5 5),(R Z3963 u20 20),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1180,Z2022,Z2871⟩,⟨⟨Z507,Z4075,Z507,Z507⟩,(R u85 Z1490 85),Z2256,(R u127 Z3298 127)⟩,⟨⟨(R Z773 u75 75),Z4163,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1634,Z2389,Z3610⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3897,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1034,(R u101 Z1891 101),(R u115 Z2680 115)⟩,⟨⟨Z379,Z3983,Z379,Z379⟩,Z1220,Z2049,Z2911⟩,⟨⟨(R Z591 u44 44),Z4095,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1530,(R u101 Z2310 101),Z3327⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),Z2421,Z3658⟩⟩,⟨⟨⟨Z172,Z3920,Z172,Z172⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1934 101),Z2765⟩,⟨⟨(R u65 Z450 65),(R Z4022 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨Z656,Z4115,Z656,Z656⟩,Z1549,Z2344,Z3428⟩,⟨Z812,Z1754,Z2467,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,(R u115 Z1810 115),(R Z2567 u58 58)⟩,⟨⟨Z262,Z3947,Z262,Z262⟩,(R u21 Z1133 21),(R u101 Z1995 101),Z2804⟩,⟨⟨Z495,Z4046,Z495,Z495⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z2192 u41 41) u44 44),(R u127 Z3247 127)⟩,⟨⟨Z723,Z4142,Z723,Z723⟩,(R u91 Z1596 91),Z2373,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z967 91),Z1864,(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z335,Z3968,Z335,Z335⟩,Z1196,Z2028,(R Z2883 u64 64)⟩,⟨⟨Z516,Z4080,Z516,Z516⟩,Z1501,Z2264,Z3305⟩,⟨Z777,Z1652,(R Z2403 u63 63),Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3904,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u92 92),(R u101 Z1896 101),Z2689⟩,⟨⟨Z401,Z3995,Z401,Z401⟩,Z1224,Z2053,(R u121 Z2942 121)⟩,⟨⟨(R Z613 u75 75),Z4099,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1537,(R u101 Z2320 101),Z3337⟩,⟨Z794,Z1726,(R u127 Z2427 127),Z3665⟩⟩,⟨⟨⟨Z176,Z3926,Z176,Z176⟩,(R u21 Z1080 21),(R u101 Z1939 101),Z2770⟩,⟨⟨Z462,(R Z4026 u20 20),Z462,Z462⟩,Z1302,Z2135,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4120,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1553,Z2351,Z3436⟩,⟨Z816,Z1758,Z2478,Z3749⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,Z920,Z1822,(R Z2588 u122 122)⟩,⟨⟨Z286,Z3951,Z286,Z286⟩,(R u85 Z1158 85),(R u101 Z1999 101),(R u115 Z2838 115)⟩,⟨⟨Z499,Z4066,Z499,Z499⟩,Z1413,(R (R Z2219 u75 75) u123 123),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z743,Z4146,Z743,Z743⟩,Z1606,Z2377,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u115 Z972 115),Z1868,Z2658⟩,⟨⟨(R Z349 u69 69),Z3972,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1205 u20 20),Z2034,Z2888⟩,⟨⟨Z530,Z4084,Z530,Z530⟩,Z1512,(R Z2273 u124 124),Z3317⟩,⟨Z782,Z1656,Z2412,Z3632⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u21 Z1052 21),(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z405,Z4006,Z405,Z405⟩,Z1228,Z2057,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R Z617 u92 92),Z4105,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1541,Z2330,Z3352⟩,⟨Z804,Z1734,Z2437,Z3689⟩⟩,⟨⟨⟨Z180,Z3930,Z180,Z180⟩,(R u85 Z1105 85),Z1958,Z2790⟩,⟨⟨Z472,(R (R Z4031 u20 20) u124 124),Z472,Z472⟩,(R (R Z1312 u25 25) u58 58),(R (R Z2142 u41 41) u58 58),Z3192⟩,⟨⟨Z698,Z4125,Z698,Z698⟩,(R u91 Z1580 91),Z2358,Z3456⟩,⟨Z820,Z1765,Z2484,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,(R Z1842 u44 44),(R Z2593 u122 122)⟩,⟨⟨Z293,Z3956,Z293,Z293⟩,(R u85 Z1168 85),Z2016,(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z503,Z4070,Z503,Z503⟩,(R u85 Z1475 85),Z2250,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z753,(R Z4157 u124 124),Z753,Z753⟩,(R Z1629 u64 64),Z2382,Z3568⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,Z1021,(R u37 Z1879 37),(R u115 Z2674 115)⟩,⟨⟨Z371,Z3977,Z371,Z371⟩,Z1216,Z2045,Z2907⟩,⟨⟨(R Z587 u44 44),Z4088,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1518,(R u37 Z2278 37),Z3322⟩,⟨Z786,(R u37 (R u1 Z1666 1) 37),(R u127 Z2416 127),Z3651⟩⟩,⟨⟨⟨Z156,Z3914,Z156,Z156⟩,(R u85 Z1064 85),(R u37 Z1911 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z437 65),(R Z4017 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨⟨Z648,Z4110,Z648,Z648⟩,Z1545,Z2340,Z3390⟩,⟨Z808,Z1750,(R Z2459 u64 64),Z3712⟩⟩,⟨⟨⟨Z184,Z3936,Z184,Z184⟩,(R u85 Z1109 85),(R u37 Z1969 37),Z2794⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,(R (R Z1337 u92 92) u122 122),Z2156,Z3204⟩,⟨⟨Z706,(R Z4130 u124 124),Z706,Z706⟩,(R u91 Z1585 91),Z2365,Z3488⟩,⟨Z824,Z1796,(R u121 (R u115 Z2516 115) 121),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),(R u115 Z1801 115),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z191,(R Z3943 u20 20),Z191,Z191⟩,Z1129,(R u101 Z1986 101),Z2799⟩,⟨⟨Z489,Z4042,Z489,Z489⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R Z2168 u122 122),(R Z3210 u122 122)⟩,⟨⟨Z720,Z4137,Z720,Z720⟩,(R u91 Z1591 91),Z2370,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z930 u81 81),Z1849,(R u115 Z2639 115)⟩,⟨⟨Z331,Z3964,Z331,Z331⟩,Z1182,Z2023,Z2878⟩,⟨⟨Z509,(R Z4076 u124 124),Z509,Z509⟩,(R u85 Z1493 85),Z2258,(R u127 Z3299 127)⟩,⟨⟨Z774,(R Z4165 u124 124),Z774,Z774⟩,Z1635,Z2391,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3898,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1036 u92 92),(R u101 Z1892 101),(R u115 Z2683 115)⟩,⟨⟨Z391,Z3987,Z391,Z391⟩,Z1221,Z2050,(R u121 Z2939 121)⟩,⟨⟨Z604,Z4096,Z604,Z604⟩,Z1532,(R u101 Z2311 101),Z3328⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),(R u127 Z2424 127),Z3660⟩⟩,⟨⟨⟨Z173,(R Z3922 u20 20),Z173,Z173⟩,Z1076,(R u101 Z1935 101),Z2766⟩,⟨⟨(R Z455 u75 75),(R Z4023 u20 20),(R Z455 u75 75),(R Z455 u75 75)⟩,(R u121 Z1280 121),(R u121 Z2109 121),Z3158⟩,⟨⟨(R Z665 u69 69),Z4116,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1550,Z2345,Z3432⟩,⟨Z813,Z1755,Z2468,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,Z903,(R u115 Z1811 115),Z2573⟩,⟨⟨(R Z272 u5 5),Z3948,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1144 21),(R u101 Z1996 101),Z2806⟩,⟨⟨Z496,(R Z4047 u124 124),Z496,Z496⟩,Z1406,Z2201,(R u127 Z3251 127)⟩,⟨⟨Z724,Z4143,Z724,Z724⟩,(R u127 (R u91 Z1597 91) 127),Z2374,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u115 Z969 115),Z1865,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z336,Z3969,Z336,Z336⟩,Z1197,Z2029,(R Z2884 u64 64)⟩,⟨⟨Z517,Z4081,Z517,Z517⟩,Z1504,Z2267,Z3306⟩,⟨Z778,(R Z1653 u92 92),(R Z2408 u63 63),Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1040 u92 92),(R u101 Z1898 101),Z2692⟩,⟨⟨Z402,Z3997,Z402,Z402⟩,Z1225,Z2054,(R u121 Z2943 121)⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4100,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,Z1538,(R u101 Z2322 101),Z3339⟩,⟨Z795,Z1727,(R u127 Z2428 127),Z3666⟩⟩,⟨⟨⟨Z177,Z3927,Z177,Z177⟩,(R u21 Z1083 21),(R u101 Z1940 101),Z2771⟩,⟨⟨Z463,(R Z4028 u20 20),Z463,Z463⟩,Z1305,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z671,(R Z4121 u124 124),Z671,Z671⟩,Z1556,Z2353,Z3437⟩,⟨Z817,Z1760,Z2480,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,Z921,Z1825,(R Z2589 u122 122)⟩,⟨⟨Z287,Z3952,Z287,Z287⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R u115 Z2839 115)⟩,⟨⟨Z500,Z4067,Z500,Z500⟩,Z1447,(R (R Z2220 u75 75) u123 123),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z746,Z4154,Z746,Z746⟩,Z1620,Z2378,Z3551⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u115 (R u91 Z980 91) 115),Z1869,Z2659⟩,⟨⟨(R Z350 u69 69),Z3973,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1213,Z2042,Z2889⟩,⟨⟨(R Z538 u27 27),Z4085,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1513,(R Z2274 u124 124),Z3318⟩,⟨Z783,(R Z1657 u92 92),Z2413,Z3642⟩⟩,⟨⟨⟨Z146,Z3909,Z146,Z146⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z406,Z4009,Z406,Z406⟩,Z1230,Z2058,(R (R u59 (R (R Z3024 u27 27) u51 51) 59) u63 63)⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,Z1542,Z2332,Z3357⟩,⟨Z805,Z1735,(R (R Z2456 u44 44) u64 64),Z3707⟩⟩,⟨⟨⟨Z181,Z3931,Z181,Z181⟩,(R u85 Z1106 85),(R u37 Z1959 37),Z2791⟩,⟨⟨Z473,(R Z4032 u20 20),Z473,Z473⟩,(R (R Z1313 u25 25) u58 58),(R (R Z2143 u44 44) u58 58),Z3193⟩,⟨⟨Z700,Z4127,Z700,Z700⟩,Z1582,Z2359,Z3458⟩,⟨Z821,Z1770,Z2485,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3853,(R u1 Z40 1),(R u1 Z40 1)⟩,Z925,(R Z1843 u44 44),(R u115 Z2626 115)⟩,⟨⟨(R Z295 u69 69),Z3957,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1169 85),Z2017,(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z504,Z4071,Z504,Z504⟩,(R u85 Z1478 85),Z2251,(R u127 Z3292 127)⟩,⟨⟨Z760,Z4158,Z760,Z760⟩,(R Z1630 u64 64),Z2383,Z3569⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1022,(R u37 (R Z1888 u5 5) 37),(R u115 Z2676 115)⟩,⟨⟨Z372,(R Z3978 u124 124),Z372,Z372⟩,Z1217,Z2046,Z2908⟩,⟨⟨(R Z588 u44 44),Z4092,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1519,(R u37 Z2285 37),Z3323⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),Z2417,Z3653⟩⟩,⟨⟨⟨Z159,(R Z3915 u124 124),Z159,Z159⟩,(R u85 Z1066 85),(R u37 Z1913 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z440 65),(R Z4019 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1268 121),(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨⟨Z650,(R Z4111 u124 124),Z650,Z650⟩,Z1546,Z2341,Z3399⟩,⟨Z809,Z1751,(R (R Z2460 u44 44) u64 64),Z3713⟩⟩,⟨⟨⟨Z185,(R Z3937 u124 124),Z185,Z185⟩,(R u85 Z1110 85),(R u37 Z1970 37),Z2795⟩,⟨⟨Z478,Z4038,Z478,Z478⟩,(R (R Z1338 u92 92) u122 122),Z2161,(R Z3205 u122 122)⟩,⟨⟨Z709,Z4131,Z709,Z709⟩,(R u127 (R u91 Z1586 91) 127),Z2366,Z3489⟩,⟨Z825,(R u115 Z1797 115),Z2541,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R u115 Z1808 115),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z247,Z3944,Z247,Z247⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z2802⟩,⟨⟨Z491,Z4044,Z491,Z491⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R Z2169 u122 122),(R u127 Z3245 127)⟩,⟨⟨Z721,(R Z4138 u124 124),Z721,Z721⟩,(R u127 (R u91 Z1592 91) 127),Z2371,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z932 u81 81),Z1859,(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z333,Z3966,Z333,Z333⟩,Z1190,Z2025,(R Z2880 u64 64)⟩,⟨⟨Z510,Z4077,Z510,Z510⟩,Z1496,Z2260,(R u127 Z3300 127)⟩,⟨(R Z775 u75 75),Z1646,Z2395,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3900 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1037 u92 92),(R u101 Z1894 101),Z2685⟩,⟨⟨Z398,Z3990,Z398,Z398⟩,Z1222,Z2051,(R u121 Z2940 121)⟩,⟨⟨Z606,(R Z4097 u124 124),Z606,Z606⟩,Z1533,(R u101 Z2316 101),Z3331⟩,⟨Z792,Z1712,(R u127 Z2425 127),Z3661⟩⟩,⟨⟨⟨Z174,Z3923,Z174,Z174⟩,(R u21 Z1077 21),(R u101 Z1936 101),Z2767⟩,⟨⟨Z459,(R Z4024 u20 20),Z459,Z459⟩,Z1288,Z2112,Z3178⟩,⟨⟨(R Z668 u69 69),Z4118,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1551,Z2346,Z3433⟩,⟨Z814,Z1756,Z2470,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z904 u20 20),Z1813,Z2579⟩,⟨⟨Z284,Z3949,Z284,Z284⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R (R Z2832 u51 51) u63 63)⟩,⟨⟨Z497,Z4048,Z497,Z497⟩,Z1407,Z2207,(R u127 Z3252 127)⟩,⟨⟨Z734,Z4144,Z734,Z734⟩,(R u127 (R u91 Z1598 91) 127),Z2375,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z970 91),Z1866,(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z343,Z3970,Z343,Z343⟩,Z1202,Z2030,(R Z2885 u64 64)⟩,⟨⟨Z519,Z4082,Z519,Z519⟩,Z1507,(R Z2270 u124 124),Z3310⟩,⟨Z780,(R Z1654 u92 92),Z2409,Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),(R Z2699 u124 124)⟩,⟨⟨Z403,Z3999,Z403,Z403⟩,Z1226,Z2055,(R u121 Z2944 121)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4103,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1539,Z2325,Z3341⟩,⟨Z796,Z1728,Z2430,Z3668⟩⟩,⟨⟨⟨Z178,Z3928,Z178,Z178⟩,(R u85 Z1103 85),(R u101 Z1941 101),Z2776⟩,⟨⟨Z469,(R Z4029 u20 20),Z469,Z469⟩,(R (R Z1310 u25 25) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z694,Z4122,Z694,Z694⟩,Z1561,Z2354,Z3439⟩,⟨Z818,Z1761,Z2482,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,Z1828,(R Z2591 u122 122)⟩,⟨⟨Z288,Z3953,Z288,Z288⟩,(R u85 Z1166 85),Z2009,(R u127 Z2840 127)⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,(R u21 Z1449 21),(R (R Z2221 u75 75) u123 123),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z747,Z4155,Z747,Z747⟩,Z1623,Z2379,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u115 (R u91 Z982 91) 115),Z1870,Z2661⟩,⟨⟨(R Z352 u69 69),Z3975,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1214,Z2043,Z2899⟩,⟨⟨Z565,Z4086,Z565,Z565⟩,Z1515,(R Z2275 u124 124),Z3319⟩,⟨Z784,(R Z1658 u92 92),(R u127 Z2414 127),Z3644⟩⟩,⟨⟨⟨Z150,Z3910,Z150,Z150⟩,(R u85 Z1060 85),(R u37 Z1909 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z411 1),(R Z4011 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1231,Z2060,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z645,Z4108,Z645,Z645⟩,Z1543,Z2333,Z3359⟩,⟨Z806,Z1737,(R Z2457 u44 44),Z3708⟩⟩,⟨⟨⟨Z182,Z3932,Z182,Z182⟩,(R u85 Z1107 85),(R u37 Z1960 37),Z2792⟩,⟨⟨Z474,Z4035,Z474,Z474⟩,(R Z1314 u58 58),Z2148,Z3198⟩,⟨⟨Z703,Z4128,Z703,Z703⟩,(R u127 Z1583 127),Z2361,Z3460⟩,⟨Z822,Z1774,Z2486,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,Z926,(R Z1844 u44 44),(R u115 Z2627 115)⟩,⟨⟨(R Z296 u69 69),(R Z3958 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),Z2019,(R u127 Z2852 127)⟩,⟨⟨Z505,Z4073,Z505,Z505⟩,(R u85 Z1481 85),Z2253,(R u127 Z3293 127)⟩,⟨⟨Z770,Z4159,Z770,Z770⟩,(R Z1631 u64 64),Z2386,Z3570⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3895,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,(R u101 Z1889 101),(R u115 Z2677 115)⟩,⟨⟨Z375,Z3979,Z375,Z375⟩,Z1218,Z2047,Z2909⟩,⟨⟨(R Z589 u44 44),Z4093,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1527,(R u37 Z2291 37),Z3325⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),(R u127 Z2418 127),Z3654⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3918,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1068 85),(R u101 Z1932 101),Z2753⟩,⟨⟨(R u65 Z441 65),(R Z4020 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,Z1547,Z2342,Z3424⟩,⟨Z810,Z1752,(R (R Z2461 u44 44) u64 64),Z3715⟩⟩,⟨⟨⟨Z186,Z3938,Z186,Z186⟩,(R u85 Z1111 85),(R u37 Z1972 37),Z2796⟩,⟨⟨Z479,Z4039,Z479,Z479⟩,(R Z1339 u122 122),(R Z2164 u122 122),(R Z3206 u122 122)⟩,⟨⟨Z715,Z4133,Z715,Z715⟩,Z1587,Z2367,Z3491⟩,⟨Z826,Z1798,Z2553,Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2756143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961766567966) (lf 57349) (lf 57349)) (lf 123705863938193) (lf 7822338331541218279556) (lf 15906676941)) (node (node (lf 92919001391241) (lf 14228676692) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 7449747535) (lf 3350935)) (node (lf 117108525703317) (lf 169328817643540) (lf 136903762043033) (lf 3244351)) (node (lf 120407060603027) (lf 35738356146207) (lf 1695903) (lf 3539321))) (node (node (node (lf 10000343173) (lf 14362001443) (lf 10000343173) (lf 10000343173)) (lf 55528894308389) (lf 44535120453641) (lf 130857723297968)) (node (node (lf 25840603766799) (lf 117661166649416) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 123709085573321) (lf 3227927)) (node (lf 47830433718279) (lf 1531963) (lf 1810651) (lf 3457353)) (node (lf 8117288054694580748428) (lf 12819325087) (lf 1876069) (lf 13087408144))) (node (node (node (lf 10134560903) (lf 11275165736) (lf 10134560903) (lf 10134560903)) (lf 1026919682631049348) (lf 745549) (lf 16712007896)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 14698586323) (lf 3522847)) (node (lf 7895918115861830975622) (lf 35738221977645) (lf 68725718556749) (lf 3539285)) (node (lf 1318945) (lf 869299194305052832) (lf 66527500755045) (lf 13087473688))) (node (node (node (lf 40133852209157) (lf 138550545711156) (lf 40133852209157) (lf 40133852209157)) (lf 128104447402149) (lf 6241755205) (lf 139105000063164)) (node (node (lf 29139004497941) (lf 136354743648356) (lf 29139004497941) (lf 29139004497941)) (lf 11879686313) (lf 990909030104334484) (lf 3309867)) (node (lf 119307817394325) (lf 106115557138605) (lf 139103053652125) (lf 3539301)) (node (lf 35736342700049) (lf 55531042054213) (lf 16712016073) (lf 10469531676)))) (node (node (node (node (lf 1204357) (lf 125354929586206) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 47834058006599) (lf 15906480301)) (node (node (lf 7379382255801213173892) (lf 15033983072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 14027448463) (lf 3547567)) (node (lf 99516339626117) (lf 103915996881045) (lf 136903762026697) (lf 3440961)) (node (lf 51131384569883) (lf 1432179320012783646) (lf 193520556802128) (lf 3416479))) (node (node (node (lf 13221601413) (lf 16643981347) (lf 13221601413) (lf 13221601413)) (lf 88255274414894044026257412) (lf 12101532530700077023300) (lf 2056419)) (node (node (lf 113809185431687) (lf 13422649416) (lf 113809185431687) (lf 113809185431687)) (lf 3288719399) (lf 123709085556937) (lf 3424537)) (node (lf 10671562903) (lf 12819341499) (lf 16846119067) (lf 3195211)) (node (lf 1302559) (lf 12819226783) (lf 1603338648727093284) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 105565196386356) (lf 11208351879) (lf 11208351879)) (lf 10847144907794593103878) (lf 1695949) (lf 16712007896)) (node (node (lf 10134659219) (lf 15772336214) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 14698569875) (lf 3211559)) (node (lf 10330320810210796666888) (lf 68723839311917) (lf 123709890977949) (lf 3277149)) (node (lf 18144022437905) (lf 106115624206496) (lf 66527500754985) (lf 123155503644696))) (node (node (node (lf 40134926082057) (lf 116561118134336) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915957384) (lf 7315496973) (lf 2056383)) (node (node (lf 46732801155093) (lf 16643981414) (lf 46732801155093) (lf 46732801155093)) (lf 12953460905) (lf 14564384979) (lf 3244337)) (node (lf 972865490711134356) (lf 139101174472877) (lf 1843419) (lf 3244397)) (node (lf 88521357631641) (lf 55531042021381) (lf 1117020815994978472) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 138549069316126) (lf 1597587) (lf 1597587)) (lf 8265006124671624773784) (lf 56629748359175) (lf 1958095)) (node (node (lf 9887797121271134789636) (lf 1597542) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315234829) (lf 1695887) (lf 3293453)) (node (lf 6641530511650192507012) (lf 846776247694688404) (lf 123709622395033) (lf 3547567)) (node (lf 85837127537679366701088780) (lf 12953575599) (lf 193520556703776) (lf 3539325))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 99517145063557) (lf 8560262142083443769540) (lf 1859763)) (node (node (lf 82209907356971112272592904) (lf 117661971955796) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879702695) (lf 123709085556881) (lf 3244315)) (node (lf 14429659287) (lf 12819325083) (lf 53332555816989) (lf 3342667)) (node (lf 10551816850933027127318) (lf 1441187619047702576) (lf 130307497435301) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 95668787273862) (lf 1794255) (lf 2056379)) (node (node (lf 14161207443) (lf 15033221216) (lf 14161207443) (lf 14161207443)) (lf 11215908654132681342992) (lf 186923151433748) (lf 3424553)) (node (lf 1261025489527668744) (lf 68723570810909) (lf 123709890928845) (lf 3440993)) (node (lf 53328528793617) (lf 581699) (lf 57731139051561) (lf 15771828248))) (node (node (node (lf 92919001325703) (lf 12885737536) (lf 92919001325703) (lf 92919001325703)) (lf 876589) (lf 14832738501) (lf 3187075)) (node (node (lf 86321931657363) (lf 16912449643) (lf 86321931657363) (lf 86321931657363)) (lf 1482931) (lf 123709622509781) (lf 3424565)) (node (lf 17044376608787) (lf 139100905971869) (lf 15101190303) (lf 3482023)) (node (lf 88521357598865) (lf 125907840344261) (lf 1925347) (lf 10469859356)))) (node (node (node (node (lf 4630618117) (lf 548899) (lf 4630618117) (lf 4630618117)) (lf 1351717) (lf 118210990497927) (lf 16040960177)) (node (node (lf 112710479126669) (lf 16644595832) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 53331750395977) (lf 3522833)) (node (lf 17044108140563) (lf 12752142486) (lf 8265118743802991411352) (lf 3342661)) (node (lf 103914386186381) (lf 12953575599) (lf 15101206689) (lf 86871082516496))) (node (node (node (lf 2617434119) (lf 117659019165736) (lf 2617434119) (lf 2617434119)) (lf 125906229436549) (lf 8560262142083443769480) (lf 991319)) (node (node (lf 7674638247921714299016) (lf 14227955796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226791) (lf 14027399313) (lf 3440925)) (node (lf 10671546503) (lf 1548349) (lf 53332555767837) (lf 3391829)) (node (lf 10805829783) (lf 1441187618913386528) (lf 1062975421309026468) (lf 92369177608216))) (node (node (node (lf 22541666164743) (lf 12080431156) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929636) (lf 1053962173398220994) (lf 208915598770236)) (node (node (lf 29138736029715) (lf 138553498501216) (lf 29138736029715) (lf 29138736029715)) (lf 12953460911) (lf 121510599237781) (lf 3162411)) (node (lf 88520954929289) (lf 139101174472891) (lf 139103322218653) (lf 3391845)) (node (lf 53328528777241) (lf 1859779) (lf 15638241449) (lf 10469269532))) (node (node (node (lf 92918464454789) (lf 138551351017536) (lf 92918464454789) (lf 92918464454789)) (lf 1433773) (lf 14832738445) (lf 3260675)) (node (lf 117108525670547) (lf 1466515) (lf 136904298930391) (lf 3178813)) (node (lf 10404369013426366930962) (lf 9298023808194401632412) (lf 1794207) (lf 3424633)) (node (lf 88521223381137) (lf 125907571875973) (lf 68726792429613) (lf 98966650126366))))) (node (node (node (node (node (lf 155653) (lf 116558836432926) (lf 155653) (lf 155653)) (lf 123708011454621) (lf 8412634141899923931268) (lf 15906676909)) (node (node (lf 110511187435657) (lf 14362001475) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 5436465167) (lf 3416479)) (node (lf 99516071190661) (lf 169328347742228) (lf 123709622493385) (lf 3277119)) (node (lf 120409073885339) (lf 1432179870104240174) (lf 1008926177661403294) (lf 3187075))) (node (node (node (lf 11074084997) (lf 15301640227) (lf 11074084997) (lf 11074084997)) (lf 55528088969221) (lf 57729796874309) (lf 130857723101360)) (node (node (lf 9961593105863934074886) (lf 123158724870216) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218125) (lf 14027448521) (lf 3277079)) (node (lf 10256777031044682629126) (lf 4228358203) (lf 14832853147) (lf 3490121)) (node (lf 8117414157133615939724) (lf 12819226783) (lf 59930430971973) (lf 109960827043856))) (node (node (node (lf 11208302727) (lf 15771959336) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 745551) (lf 2040040)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14295916691) (lf 3178789)) (node (lf 1253401) (lf 35738221977629) (lf 68725718556701) (lf 3359063)) (node (lf 18144022470681) (lf 106115624304816) (lf 57731273498697) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (lf 792726454291169416) (lf 7315497029) (lf 139104999932092)) (node (node (lf 46731190542357) (lf 138553766936676) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766673) (lf 990910679573102740) (lf 3326251)) (node (lf 119307280490633) (lf 106115557138589) (lf 8265136760400524181660) (lf 3408231)) (node (lf 53328528744465) (lf 46734143692805) (lf 16712016041) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 10604036126) (lf 1597573) (lf 1597573)) (lf 123708011454609) (lf 56630151028807) (lf 139104127590605)) (node (node (lf 7379454317793297612932) (lf 15301640259) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094009381) (lf 1695943) (lf 3383707)) (node (lf 117108525670533) (lf 103366241173668) (lf 119311307448473) (lf 3473729)) (node (lf 51131384569877) (lf 12953575611) (lf 1585320401323032608) (lf 3441021))) (node (node (node (lf 11074183301) (lf 16912449571) (lf 11074183301) (lf 11074183301)) (lf 99517413531813) (lf 12101532526851584983048) (lf 2056403)) (node (node (lf 96217938927759) (lf 15772221512) (lf 96217938927759) (lf 96217938927759)) (lf 4228259887) (lf 14027432137) (lf 3473689)) (node (lf 118208171548823) (lf 12685107379) (lf 1810525) (lf 3244363)) (node (lf 34636696870935) (lf 1581121) (lf 13134568226422339960868) (lf 125353990062096))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (lf 11745435815) (lf 1679555) (lf 2072827)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 26941055115281) (lf 1744981) (lf 3260711)) (node (lf 1261025489527685140) (lf 68723839311901) (lf 139103053766869) (lf 3293533)) (node (lf 35736342749209) (lf 106115489988768) (lf 57731273269289) (lf 125354526933016))) (node (node (node (lf 84122371432583) (lf 117660629778496) (lf 84122371432583) (lf 84122371432583)) (lf 1044931881915941000) (lf 14027432133) (lf 1958079)) (node (node (lf 46732801187861) (lf 16912449638) (lf 46732801187861) (lf 46732801187861)) (lf 11879653521) (lf 14564384919) (lf 3260721)) (node (lf 972861642219094152) (lf 139101174472861) (lf 15101255887) (lf 3309933)) (node (lf 88521357631633) (lf 97926090784102505085681668) (lf 893035) (lf 123155772080156)))) (node (node (node (node (lf 106662426886276) (lf 11274616867) (lf 106662426886276) (lf 106662426886276)) (lf 8265006124671624773776) (lf 98531217821735768159698950) (lf 1958063)) (node (node (lf 86321394720901) (lf 876611) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 16040714383) (lf 3162383)) (node (lf 7822122132367603810436) (lf 103366241058964) (lf 136904298930329) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 12953575583) (lf 1585320401323032608) (lf 3383707))) (node (node (node (lf 1543577607) (lf 13087604776) (lf 1543577607) (lf 1543577607)) (lf 125906229469349) (lf 7969930299079227113608) (lf 1728691)) (node (node (lf 82209907429036952849072136) (lf 123159530176596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819243183) (lf 14027432081) (lf 3277083)) (node (lf 10671546515) (lf 16845889723) (lf 68725718605909) (lf 3178833)) (node (lf 10551816850933027127310) (lf 1441187619047702560) (lf 1062977070778040516) (lf 85772107743256))) (node (node (node (lf 7305658333200028598407) (lf 117659824472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384489) (lf 1925327) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 15033262176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 186922681532436) (lf 3457321)) (node (lf 88520954929301) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3490145)) (node (lf 53330676293663) (lf 1614019) (lf 66527500509225) (lf 136349643374616))) (node (node (node (lf 110511187370119) (lf 12885778496) (lf 110511187370119) (lf 110511187370119)) (lf 483375) (lf 15906480325) (lf 3195139)) (node (node (lf 99516071190675) (lf 16913358972) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 119311441764553) (lf 3473717)) (node (lf 32437673631771) (lf 139100905906333) (lf 1843359) (lf 3252619)) (node (lf 106113677910169) (lf 112713432342661) (lf 2056427) (lf 136349911810076)))) (node (node (node (node (lf 2483200005) (lf 1597475) (lf 2483200005) (lf 2483200005)) (lf 29140078370853) (lf 927851487757353094) (lf 16040927441)) (node (node (lf 112711552868493) (lf 16912449603) (lf 112711552868493) (lf 112711552868493)) (lf 11611185293) (lf 53331750363153) (lf 3178773)) (node (lf 47830433718291) (lf 11946737814) (lf 9150562459341049888920) (lf 3342663)) (node (lf 103914654638229) (lf 12953575583) (lf 123709890961569) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 123156577386536) (lf 4764917767) (lf 4764917767)) (lf 810742502202318980) (lf 8560262142083443753096) (lf 843863)) (node (node (lf 7674638256168252850316) (lf 15772319828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 15101206673) (lf 3490077)) (node (lf 118208171532423) (lf 35738222026805) (lf 68725987057741) (lf 3424597)) (node (lf 10671579287) (lf 106115691421873) (lf 1062977070777794724) (lf 98966247473176))) (node (node (node (lf 40133852209159) (lf 12080472116) (lf 40133852209159) (lf 40133852209159)) (lf 10920940888539839889416) (lf 1679437) (lf 208915598639164)) (node (node (lf 46730922074131) (lf 15301656676) (lf 46730922074131) (lf 46730922074131)) (lf 11879702673) (lf 990910679573217476) (lf 3195179)) (node (lf 119307817394327) (lf 103916399665309) (lf 139103053717709) (lf 3424613)) (node (lf 35736342732817) (lf 1613893) (lf 136904835899593) (lf 92369446043676))) (node (node (node (lf 110510650499205) (lf 13422362691) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 15906480269) (lf 3285391)) (node (lf 117110136283283) (lf 1482805) (lf 123709622509721) (lf 3277117)) (node (lf 87421711769747) (lf 9298010295745849426076) (lf 1761487) (lf 3449251)) (node (lf 106113677893785) (lf 125908377247941) (lf 13429720636300764741676) (lf 105563719991326))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117658348077086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 8412670172895966150788) (lf 16980484301)) (node (node (lf 110512261177481) (lf 14362894422) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 14027448519) (lf 3449251)) (node (lf 117108257235077) (lf 1387141674136010772) (lf 136904298930389) (lf 3350935)) (node (lf 981886983952621714) (lf 1432179870104240158) (lf 1843297) (lf 3219847))) (node (node (node (lf 13221568645) (lf 835619) (lf 13221568645) (lf 13221568645)) (lf 55528894275589) (lf 44535120437257) (lf 130857454665904)) (node (node (lf 87420906365063) (lf 125357748158536) (lf 87420906365063) (lf 87420906365063)) (lf 8707709976289488437388) (lf 123709085573265) (lf 3375385)) (node (lf 10268893331) (lf 4094124059) (lf 2056411) (lf 3539273)) (node (lf 8117414155484147122316) (lf 1564847) (lf 1603340847951945796) (lf 116557896908816))) (node (node (node (lf 13355786375) (lf 136350717116456) (lf 13355786375) (lf 13355786375)) (lf 56628003282983) (lf 876623) (lf 2040024)) (node (node (lf 1812111379) (lf 14362132566) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 14698602707) (lf 3227941)) (node (lf 18143619768341) (lf 68723839311925) (lf 105181121517887267174711324) (lf 3391835)) (node (lf 35736342749213) (lf 106115624304800) (lf 57731273498665) (lf 116558433779736))) (node (node (node (lf 40133852274697) (lf 13087801408) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881915957412) (lf 5167947789) (lf 139104060407996)) (node (node (lf 29138736029701) (lf 876646) (lf 29138736029701) (lf 29138736029701)) (lf 12953460909) (lf 1761367) (lf 3178801)) (node (lf 720660063086346376) (lf 139101174472885) (lf 9298167940976811278492) (lf 3178861)) (node (lf 53330676293657) (lf 55530236715013) (lf 15638012073) (lf 109961632350236)))) (node (node (node (node (lf 1204359) (lf 10604077086) (lf 1204359) (lf 1204359)) (lf 7084274890716363292816) (lf 56630687899719) (lf 139104127590573)) (node (node (lf 1155085) (lf 15302418532) (lf 1155085) (lf 1155085)) (lf 7315234853) (lf 13893165199) (lf 3178765)) (node (lf 117110136348821) (lf 103366241173652) (lf 136903762026649) (lf 3506497)) (node (lf 51131384569869) (lf 106115691405471) (lf 193520556802080) (lf 3473789))) (node (node (node (lf 13221666949) (lf 98967321215016) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 12101532530700077023240) (lf 2056371)) (node (node (lf 113811198713999) (lf 136352864600136) (lf 113811198713999) (lf 113811198713999)) (lf 3288719375) (lf 114912724066449) (lf 3490073)) (node (lf 10268893319) (lf 12685107355) (lf 53332555817045) (lf 3260747)) (node (lf 86440483642843358226989070) (lf 35738356260913) (lf 130307766132933) (lf 9664512016))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 11342766215) (lf 1794253) (lf 16980599003)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 35737416572945) (lf 51132995510293) (lf 3326247)) (node (lf 1261021641035644936) (lf 33538661785629) (lf 121510733455517) (lf 3318163)) (node (lf 53328528793625) (lf 1597507) (lf 66527500738633) (lf 10201382936))) (node (node (node (lf 92918464454791) (lf 123158187999296) (lf 92918464454791) (lf 92918464454791)) (lf 385069) (lf 14832771277) (lf 16779165886)) (node (node (lf 46732801122309) (lf 16643981419) (lf 46732801122309) (lf 46732801122309)) (lf 12953460881) (lf 14430036119) (lf 3326257)) (node (lf 972865490711134344) (lf 103915996946589) (lf 1843415) (lf 3342701)) (node (lf 106113677910173) (lf 97926681079912863791333380) (lf 1941739) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (lf 303139) (lf 118211393167559) (lf 16040714415)) (node (node (lf 112709673787525) (lf 1597547) (lf 112709673787525) (lf 112709673787525)) (lf 12685025453) (lf 1712209) (lf 3244303)) (node (lf 7822230220957683957892) (lf 12819161239) (lf 136903761928345) (lf 3195205)) (node (lf 85837127663781805736230924) (lf 1581247) (lf 15101304993) (lf 83572547584016))) (node (node (node (lf 2617319431) (lf 109962437656616) (lf 2617319431) (lf 2617319431)) (lf 99517413499013) (lf 8560226109437932765320) (lf 137454121795762)) (node (node (lf 6493974569610265067656) (lf 125358553464916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702671) (lf 15101206729) (lf 3293467)) (node (lf 118208171532435) (lf 16845856923) (lf 53332555767885) (lf 3211601)) (node (lf 10551816850933027094542) (lf 11806208975238779502624) (lf 1062977070778040484) (lf 86871619387416))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 1794243) (lf 68726792364093)) (node (node (lf 1220629) (lf 15772418144) (lf 1220629) (lf 1220629)) (lf 11879702697) (lf 1531274456545656852) (lf 3506473)) (node (lf 84122774184073) (lf 106115557187765) (lf 123709890928797) (lf 3514795)) (node (lf 18143888220177) (lf 1630403) (lf 16712016101) (lf 138548666662936))) (node (node (node (lf 110512261111943) (lf 15772155968) (lf 110512261111943) (lf 110512261111943)) (lf 876591) (lf 13758931085) (lf 3227907)) (node (node (lf 117108257235091) (lf 138555109113976) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 136903762043093) (lf 3506485)) (node (lf 50029859676187) (lf 7084401006900703232156) (lf 1794263) (lf 3375481)) (node (lf 106113677910161) (lf 125908377215173) (lf 1941613) (lf 138548935098396)))) (node (node (node (node (lf 4630683653) (lf 13422362659) (lf 4630683653) (lf 4630683653)) (lf 55528357437477) (lf 963883583311200390) (lf 16040927409)) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (lf 15906218149) (lf 12396576851988690042896) (lf 3277077)) (node (lf 17044108140551) (lf 12752044182) (lf 9150593986187843141784) (lf 3408201)) (node (lf 121508719763613) (lf 12819325087) (lf 1013430876934635680) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 125355600674856) (lf 4765048839) (lf 4765048839)) (lf 1026915284316102788) (lf 647245) (lf 2039929)) (node (node (lf 7674638256168252850312) (lf 136353669906516) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 8265082710607389065360) (lf 3522845)) (node (lf 14429708439) (lf 68723839311931) (lf 53332555702301) (lf 3473749)) (node (lf 10671546511) (lf 106115691421857) (lf 13208364209916567142438) (lf 105563317338136))) (node (node (node (lf 40134925950983) (lf 15772057652) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331929608) (lf 5436448837) (lf 1711436585126035516)) (node (node (lf 46732801122323) (lf 15301697636) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 990910679573217428) (lf 3244331)) (node (lf 119307280507017) (lf 139100906021045) (lf 121510330736797) (lf 3457381)) (node (lf 53328528777233) (lf 46734412161093) (lf 136904835899561) (lf 98966515908636))) (node (node (node (lf 110511187370117) (lf 13423370312) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 8707854109071898083468) (lf 3293443)) (node (lf 86321931657349) (lf 33538661720085) (lf 136903762043081) (lf 3309885)) (node (lf 102815008792731) (lf 1564735) (lf 14430101663) (lf 3473785)) (node (lf 123705863938201) (lf 117111747289221) (lf 13429788191944845393964) (lf 10603749406))))) (node (node (node (node (node (lf 1106053) (lf 123155906297886) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 1630279) (lf 16980484269)) (node (node (lf 110512261243017) (lf 15033172035) (lf 110512261243017) (lf 110512261243017)) (lf 3288702989) (lf 1712335) (lf 3514795)) (node (lf 117110136316053) (lf 1387141674136010772) (lf 123709622493337) (lf 3408193)) (node (lf 1286173) (lf 1432179870104141854) (lf 53332555735073) (lf 3391869))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 88253503491431971867082756) (lf 57729796874249) (lf 129757943038128)) (node (node (lf 96216999387271) (lf 13422608456) (lf 96216999387271) (lf 96216999387271)) (lf 1433647) (lf 14027448465) (lf 3408153)) (node (lf 118207768879251) (lf 4228341787) (lf 1794203) (lf 3162443)) (node (lf 8117414157133615890572) (lf 1564831) (lf 1603340847951945764) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 138549740404776) (lf 10134610055) (lf 10134610055)) (lf 56627600613383) (lf 12175328519692063703106) (lf 16712007896)) (node (node (lf 1812127763) (lf 14362173526) (lf 1812127763) (lf 1812127763)) (lf 26941189333009) (lf 14430134419) (lf 3162407)) (node (lf 10330320810210796666888) (lf 35738221912093) (lf 123709890978005) (lf 3244381)) (node (lf 53328528793629) (lf 869299194305052832) (lf 66527500755017) (lf 117657945423896))) (node (node (node (lf 40134926016521) (lf 109964048269376) (lf 40134926016521) (lf 40134926016521)) (lf 1044928033423917192) (lf 7315628109) (lf 2056431)) (node (node (lf 46730922074117) (lf 1925222) (lf 46730922074117) (lf 46730922074117)) (lf 11879686289) (lf 188022327394326) (lf 3211569)) (node (lf 7969714099905612644488) (lf 106115557073053) (lf 15101288663) (lf 3195245)) (node (lf 53330676293649) (lf 55531042086981) (lf 136904835670185) (lf 116558702215196)))) (node (node (node (node (lf 1597575) (lf 136350046027806) (lf 1597575) (lf 1597575)) (lf 8264866511433774596240) (lf 47833655336967) (lf 9298226494919463764140)) (node (node (lf 9887797121270329483268) (lf 835651) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315365933) (lf 1958095) (lf 3260685)) (node (lf 117110136283269) (lf 99517749035156) (lf 136904298930377) (lf 3522881)) (node (lf 85835946946058649289785356) (lf 12953575611) (lf 1585320401323032608) (lf 3506557))) (node (node (node (lf 13221798021) (lf 105564391079976) (lf 13221798021) (lf 13221798021)) (lf 125905692598437) (lf 12101532530700077006856) (lf 1859795)) (node (node (lf 927837191354310790) (lf 138551887888456) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243495) (lf 15101206733) (lf 3522841)) (node (lf 118207768879239) (lf 16845873339) (lf 68725987057755) (lf 3293515)) (node (lf 10551681742394114621454) (lf 35738221944865) (lf 128108474179749) (lf 136349106503696))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (lf 11745419399) (lf 1695939) (lf 16980598971)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (lf 11215841098488869093392) (lf 186923151433796) (lf 3408169)) (node (lf 1261025489527685128) (lf 68723570810925) (lf 139103053766813) (lf 3408225)) (node (lf 35736342749201) (lf 565315) (lf 66527500738601) (lf 10201423896))) (node (node (node (lf 110510650499207) (lf 125357211287616) (lf 110510650499207) (lf 110510650499207)) (lf 483373) (lf 15906513101) (lf 3162371)) (node (node (lf 83418980840616371454885892) (lf 16644923512) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7084346957107568115856) (lf 972895731106496662) (lf 3391797)) (node (lf 972865490711117960) (lf 139100905971885) (lf 1843407) (lf 3285391)) (node (lf 123705863954589) (lf 117111747322053) (lf 1958123) (lf 10469818396)))) (node (node (node (node (lf 1409359877) (lf 12885426211) (lf 1409359877) (lf 1409359877)) (lf 319523) (lf 113812943986823) (lf 16040960233)) (node (node (lf 95118293082253) (lf 16643981379) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 53331750412361) (lf 3260687)) (node (lf 1237015) (lf 12752142502) (lf 9150593986187843240136) (lf 3227973)) (node (lf 103914654638235) (lf 106115691307167) (lf 15101272225) (lf 85771570872336))) (node (node (node (lf 1543626759) (lf 116559507521576) (lf 1543626759) (lf 1543626759)) (lf 125906229502117) (lf 8560262138234951729288) (lf 991335)) (node (node (lf 7674566190327676371080) (lf 14227914836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040468655) (lf 123709085524113) (lf 3391773)) (node (lf 14429642899) (lf 9224227824150620029082) (lf 68725987057749) (lf 3260753)) (node (lf 88521357615255) (lf 1441187619047604256) (lf 1044961022799544484) (lf 10200834072))) (node (node (node (lf 22541129293831) (lf 125356405981236) (lf 22541129293831) (lf 22541129293831)) (lf 26940786647049) (lf 1925339) (lf 208915598770268)) (node (node (lf 15944596496403) (lf 136354475212896) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783057) (lf 1531274456545656852) (lf 3522857)) (node (lf 119307280507029) (lf 106115557187741) (lf 123709890863261) (lf 3539297)) (node (lf 35736342732825) (lf 1728707) (lf 15638241481) (lf 86871887822876))) (node (node (node (lf 84122371432581) (lf 136352327729216) (lf 84122371432581) (lf 84122371432581)) (lf 10994736881380318609442) (lf 15906611405) (lf 3252619)) (node (lf 99516339626131) (lf 1532083) (lf 119311441764505) (lf 3522869)) (node (lf 10404224882845128286226) (lf 9298023808194401697964) (lf 14698602655) (lf 3408249)) (node (lf 123708011454623) (lf 117111478853765) (lf 68726792429645) (lf 10603487262)))) (node (node (node (node (lf 9463472261) (lf 14227767331) (lf 9463472261) (lf 9463472261)) (lf 29139809902597) (lf 1646665) (lf 130857723298000)) (node (node (lf 17043571204103) (lf 116561655005256) (lf 17043571204103) (lf 17043571204103)) (lf 12684992653) (lf 12396644407632502292496) (lf 3293461)) (node (lf 47830836387863) (lf 104465551376534) (lf 190221686366234) (lf 3424585)) (node (lf 6936696433977169445004) (lf 1564859) (lf 128658163130562) (lf 105562780467216))) (node (node (node (lf 9597689991) (lf 11275124776) (lf 9597689991) (lf 9597689991)) (lf 1026919682362613892) (lf 630851) (lf 25233924200)) (node (node (lf 7674638256168252833928) (lf 138552693194836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 14430150867) (lf 3359007)) (node (lf 14429642887) (lf 68723570860085) (lf 68725987057693) (lf 3490133)) (node (lf 12819095695) (lf 106115557105825) (lf 1908841) (lf 10201096216))) (node (node (node (lf 22541666164741) (lf 136351522422836) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331913224) (lf 6241787981) (lf 139105000063196)) (node (node (lf 15944596496389) (lf 15772450916) (lf 15944596496389) (lf 15944596496389)) (lf 97318390276241) (lf 972894631594852500) (lf 3260715)) (node (lf 88520954912905) (lf 139100906021021) (lf 139103053717661) (lf 3506533)) (node (lf 53330676293661) (lf 55530505183301) (lf 128108474212521) (lf 105563585773596))) (node (node (node (lf 110512261111941) (lf 14227767363) (lf 110512261111941) (lf 110512261111941)) (lf 128655344124076) (lf 5436465223) (lf 3326211)) (node (lf 99516339658901) (lf 169328817643556) (lf 119311441666201) (lf 3211583)) (node (lf 120407194837147) (lf 35738356244511) (lf 1761439) (lf 3506553)) (node (lf 106113677893777) (lf 125908377182341) (lf 16980484325) (lf 13087522846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23de354877b0ea1 0xdb418948f98b1a 0xc6211ac109046a 0x8c418948fb85e2) (w 0xe6413f48fd8212 0x1e243ac438f871e 0x1a2c3a184e68eb3 0xc02345c14f0d4a)) (q (w 0x1e4c3a148ff81d2 0x24063c487868e87 0x163432b89038e9e 0x69c1968184920b) (w 0x1d0c35249078342 0x197c31584dc9213 0x2436325865e9217 0x243e08783f709bd))) (q (q (w 0x139a488c0e10601 0x1dbc36544e7823e 0xe341cb827e8d97 0x143428a889e871b) (w 0x22b428588bc872f 0x14243e24397872e 0xe5e1cb87d30f86 0x244e28a85131145)) (q (w 0x244c46b85111159 0x1f0c28787c89227 0x1ada489c9130fa6 0x192c33146b78f12) (w 0x203c0fb8876922b 0x1dec35c491791ae 0x1e2438346b98de2 0x246e1b289149233)))) (q (q (q (w 0x2476451850b1165 0x24742888507113d 0x14463bd86f08a0f 0x1922029c41900a5) (w 0xe9c18c45e78bce 0x24763c487388de3 0x17fc2d9491f8e9e 0x248e2ef85b29243)) (q (w 0x1c343a9c7550ea5 0x249e48c86ee924b 0x1cea494c6ef0605 0xfbc26d492b8ef6) (w 0x24be3258660925b 0x233a33dc67b0d2d 0x178432446978b82 0x24ce115827e9263))) (q (q (w 0x24d63ee81070fcd 0x138a49bc2dd04fd 0x17fc332493987de 0x1a1e34386ba9277) (w 0x111c370874d0e5d 0x191445646bb84ee 0x24fe126831a927b 0x250607d82f50619)) (q (w 0x4a4a1c2e90785 0x8ac18949458832 0x25261b28662928f 0x7cc4a5c39b0791) (w 0x14ac19c866283e7 0x1b8a0c7c191031e 0x198a0c8c2770d02 0x193c13f46e386e2))))) (q (q (q (q (w 0x1a863b986a0929b 0x24d407f810110a1 0x253e2af84dc926b 0x10e24a8c2f10619) (w 0x9fa4a9c43708d6 0x1e2437749558526 0x226644c801292af 0x25662b086050cc9)) (q (w 0x1cfc4adc7550de9 0x257e269830312bb 0x258627f85151195 0x258445685011141) (w 0x258e48f859292c3 0xfbc2ae80f909c5 0x259e32586e292cb 0xc724b4c3710619))) (q (q (w 0xe7c13f496b8496 0x25be49383b892db 0x1cfa4b1c96309ad 0x14dc3ea49718eaa) (w 0x25161ea894492e7 0x1de24bac2e904d5 0x25de38487798ef6 0x9da4bcc6330635)) (q (w 0x1ffc00946e18dc2 0x25ee29f81948fff 0xf2a4b4c2f112d1 0x1e2a4bec1fb06d6) (w 0x196c18085118a22 0x38429f835112ff 0x260e288865a9303 0x14fc32d4985860e)))) (q (q (q (w 0x26262ae8938930f 0xee24c5c08302cd 0xf024c6c2c30382 0x1e1a4c7c2b90562) (w 0x26461d989199232 0x5ba4c9c51105fd 0x1dec384499581fa 0xfd42db49978da2)) (q (w 0x266e255843a9333 0x260c17f499d87de 0x1ed24cfc3510a7e 0x1dec38f49a183a6) (w 0x10b44d1c7510e3f 0x1e524d3c591134b 0x1dcc33a49a980ce 0x9fa4d5c0050dba))) (q (q (w 0x1dec36849ad86de 0xd761ae89ac8da3 0x1e1e34187870cb5 0x164c481c9030cb5) (w 0x24ce499830e935b 0x2da4d7c2f1061d 0xdcc13f49b18132 0x8842d4435f86be)) (q (w 0x19fe340867e9367 0x111c34687830e4d 0x1a0c39c84ce8d03 0x26d617b86348d1b) (w 0x9624dbc0f712d1 0xbdc13f49b98442 0x25a608489689377 0x13424dec64d0c69)))))) (q (q (q (q (q (w 0x133a4dfc53901d6 0x1e2c342c6850e76 0x17442d4473b8cb6 0xe2c1e249c18442) (w 0x163449283b29387 0x247e48f858c938b 0x196a4e3c6010b65 0x249c1d949919322)) (q (w 0x240c2c649c98602 0x273627a86409397 0x1a2a4e7c65104fd 0x1d5439149d1823e) (w 0x1abe34486ae8e47 0xd9c1c649d382a2 0x27560f683cb0792 0x1f724ebc3e1099d))) (q (q (w 0x25c426849d981c6 0x196c3c7c78f13b7 0x3a429b834513bb 0x19dc33a800493bf) (w 0x19de1a2897e8ceb 0xc0c4edc9db0de9 0xae415883c293c3 0x279647c815093c7)) (q (w 0x1884312846f0c1d 0x1a42e8842a93cf 0x213c1f0885693d3 0x27b629b84ce93d7) (w 0xc2a4f7c4630cad 0x1a2436b49f185e2 0x27ce0be81a28daf 0x1bda4fac0e90605)))) (q (q (q (w 0xf8c45246898d12 0x26ac13b43e387d2 0x27de11b89f09357 0x24a24fcc9a30b25) (w 0x1b7413b49fb81d2 0x1e3e3c786568dbb 0x111a4fec0690855 0xd5413f472b8e56)) (q (w 0xdb41ad827e93ff 0x280e43a87df1403 0x17cc316832f1265 0x164c4d184289267) (w 0x281e32789b4940b 0x16d2504c05502a1 0x1e243534a0b8bfe 0x1b3a507c6ef141b))) (q (q (w 0xac1864a118eb2 0x285614c830c9427 0x2762390c7710e41 0x25c15249d981d2) (w 0x1a4032879c942f 0x286630685b48f3b 0x286e0f281d90fbd 0x1250ec91d0d4d)) (q (w 0x24a2337c6710cde 0x19c61108151141a 0x1ce6341873909a1 0x1aac369c7710da5) (w 0x283629c858c9253 0x273a50fc1d90b19 0x28740a549cf8be6 0x28742684a2189a2))))) (q (q (q (q (w 0x289610a89f49447 0x2742513c7870e0d 0x1dec35449d1839a 0x19b2514c7090d53) (w 0x1a0c4fd4a2b8c96 0x28b61ff85b693f7 0x542517c069029d 0x174412d4a3181ca)) (q (w 0x25c05d4a338442 0x1a0c3778300946b 0x1bbe4ad83008d07 0x3640a5495b8d5a) (w 0x28e617380ba946f 0x28ca51dc3ff09c5 0xbe431a4a3d80d2 0x5ec0694a3f8986))) (q (q (w 0x1bd41804a4181f2 0x291649285929487 0x25fa523c50d0c8d 0x191a524c35101d6) (w 0x1bbc39f4a4b8a02 0x1bbe1a889bf01d6 0xdda39fc2bb0169 0xb341dc432d865a)) (q (w 0x27fe1b089fe86ef 0x137a526c29906f1 0x150c5244a4f897e 0x1c4437b83029493) (w 0x27762a189dc8def 0x2946312846f0c41 0x1342529c2bb015d 0x17543214a558a86)))) (q (q (q (w 0x296627c864494af 0x198431682930615 0x24240a44a5b852e 0x242616c83c88293) (w 0x1aea52ec4b70865 0x191252fc17302ea 0x1c0a04a618a0a 0xa644a84a638012)) (q (w 0x2996531823f047a 0xbc4509ca1313e1 0x29a61f084d294cf 0x134535c1371131) (w 0x1a403187a294db 0xd9447989fe94df 0xd5c1b3827e91e7 0x29ce172827e94e3))) (q (q (w 0x1c5253ac6f10ff5 0x47c53a47158f0a 0x8f41854a75822e 0xc6a53bc27b05e6) (w 0x226253cc04f00a2 0xc344f880c90056 0x143c4984a7b85e2 0x29fe021816c94fb)) (q (w 0x40c0b78023061d 0xc161a883049503 0xf241e5839114e1 0x9fc53889c29507) (w 0x270e54182e505b2 0x1672542c2d913fd 0x1dec3ad44a98952 0x1dee2f088aa8eb7))))))) (q (q (q (q (q (q (w 0x23a543c7550ebd 0xb941c640198032 0x227a544c3c50796 0x4b41284a8b8bc2) (w 0x2a3618b83190562 0xc6a4cac07d1329 0x1d72547c243022e 0x840b4475d8ee2)) (q (w 0xca4526477182da 0xf22526c30f061a 0xe445394a918562 0x29ce1e283cb0716) (w 0xcda549c38b04fd 0xe5418b417d82fa 0x174c2e488a6952b 0x2a662ff8660952f))) (q (q (w 0x255254dc4fb02d9 0xc4c17989558566 0x137a54ec3cb061a 0x19fc0024a9f820e) (w 0x2a86033842e8cff 0x2a461c88a91062d 0xf2c1e4839113fd 0x2a9605280bc9547)) (q (w 0x19b418b861304a1 0x25b61d2896c954f 0xc3a554c27d06f1 0xaf418b4aab8472) (w 0x2ab632583a50cda 0xbc447d82b90635 0x2abe327827f0573 0x1c3a50aca15061d)))) (q (q (q (w 0x2ac61da870f8e22 0x23ea559c2b10639 0xe5447d4ab592da 0xbc4556835c956f) (w 0x2aee4e7866c9573 0x2d2543ca870d59 0x18d255ec0430092 0x13418b4abf819a)) (q (w 0x2b0e2a984dc9583 0xd6413f83911211 0xd6413f490986d2 0x3ac52a4ac586d2) (w 0x9e413e837a94ab 0x2b1e316866c86f7 0x2ace1c88ab30791 0x137a0d5c1ab0325))) (q (q (w 0x1c443604025804a 0x2b264bb83b68d83 0x2b2e475834b0fdd 0xbc4566c1290de1) (w 0x2a8c5428a72959f 0x2a8e31485b8950b 0x17b43304ad18cbe 0xf141868a9d0c5a)) (q (w 0xa6c11e4a9d86ca 0x1245294ad3804e 0x10761ea841c94a7 0x167a20dc3d50835) (w 0xf4c202459f87b2 0x10061e98400880b 0x183a201c3d30805 0x17ac2fe460f8bda))))) (q (q (q (q (w 0x17ee2f585fa8bfb 0xfb2124c2170491 0xf4420943ed879e 0x89e10a82268827) (w 0x8a21f5c3cf07d5 0xdbc52d4229842a 0x19f633e800494b7 0x12339c6730009)) (q (w 0x1b6413b40058cf2 0x1b6636d82768cf3 0x111a13bc6df04ed 0x1ca422346db8e4e) (w 0x1c9e39684468dbf 0x111a394c72f088d 0x1d1428f44478e62 0x1afe3c986be8a3f))) (q (q (w 0x1ab228fc7890a3d 0x1c4435e46ad8eaa 0x1a6638886988d7b 0x1b1a349c7830d25) (w 0x1e0c33c46c78f06 0x1b6e3c186da8cf3 0x19ca388c7850ecd 0x1e1436c46738f0a)) (q (w 0x1b7e3c286de8db3 0x1c5a362c7730d89 0x1dbc34747178ee6 0x1bae3b786ea8d1f) (w 0x12396c76f0e6d 0x1dbc13b40058ede 0x1c9e3b7872684ef 0x1a7a348c74d0d21)))) (q (q (q (w 0x1d3435a469f8e9a 0x1cbe3a6874a8d6b 0x1ca233ec74d0cf9 0x1c1436647298e9a) (w 0x1bb638286ec8d9b 0x4a227c44f0025 0xf4c00943d787ae 0x1c1640d801287a7)) (q (w 0x4a398c8950025 0xf5400943cd879a 0xf661ec801287ab 0x4a225c44b0025) (w 0x20cc009445588aa 0x1d1644680128e6f 0x4a3a5c87d0025 0x2194009474d9102))) (q (q (w 0x1d9e44e80128eab 0x4a3b7c8850025 0x1f0400947739122 0x1e1644480128f07) (w 0x4a3c4c84d0025 0x1f8c00947938f42 0x4600884588027 0x1162005c00b08b1)) (q (w 0x884181400f801e 0x4b4092875488b3 0x1f0611082fe8f43 0x1f8e1a183450fe9) (w 0x206e2e985cf1149 0x20ce2eb83f50875 0x8c11e484d896a 0x1f02432c30f142a)))))) (q (q (q (q (q (w 0x4444c487d92ae 0x2206477800b001e 0x221609681251131 0x194450a83790619) (w 0x25b418c46518c5a 0x22364bb83b29113 0x22461788231061d 0x2256379875d0b4d)) (q (w 0xf2244ec55f0cc9 0x25bc17f4ad58732 0xb5c1718a9292df 0x2b52549c3cb078a) (w 0x2a4e5498ac505ae 0xf1256bc3db09c1 0x2af418d49099212 0xc2a56dc13f15b3))) (q (q (w 0x29de53b82f30056 0xf1452d82b304fe 0x69a52dca9d0796 0x135a54ec31315a6) (w 0x287426b4add81c6 0x14e40718a1d82a2 0x27e64fc842e95bf 0x2532570ca2302a1)) (q (w 0x25363328663052e 0x26aa571c4f50c89 0x296a122c245048e 0xa7411e4a5b86ca) (w 0x18b4185830d0056 0x962572c6650cc6 0x27c418b82190486 0x29dc1864ae785e2)))) (q (q (q (w 0xb5c13f4a7785e6 0x37c0a842e385c6 0x2bae179817c95d3 0x2bb61e382e30c9e) (w 0x2bbe10b821504b1 0xbd4263813501a5 0x1eba09ac0f702f6 0x1a8a0bdc8ef05c6)) (q (w 0xc62351c123000a 0xbc4578c13d0726 0x1df257ac80f15e7 0x2bde31f877d8da6) (w 0x2a3e12c8a8f0295 0xe161c28273070d 0x52a1c3c52d0b19 0x2bee06d8af98232))) (q (q (w 0x163457ec7390e9d 0x2c062ba888095ff 0xc42581ca2b091e 0xbc4582c0d50432) (w 0xd4c13b86fa960f 0x2c2e05283d29613 0xf4a586c0050d39 0xfaa587c41901f6)) (q (w 0x2c462d285a70446 0xc3410c80d5151d 0x100a547c2f113e2 0x13cc2398311005e) (w 0x199426e84e10c5a 0x12fc2af810d0cc6 0x2c5608787549627 0x198a58bc10d09b9))))) (q (q (q (q (w 0x192c4978b0308ee 0x24b62ad892c9633 0x220258dc10f09b9 0x19f258ec57d0aee) (w 0x443aa4b1f81ae 0x10ba590c00b001e 0x2fa591c06907c2 0x2a92592c09300f6)) (q (w 0xe6c1e34aa580de 0x2c9e5798a1a8737 0x26dc5698adb0ffd 0x1e6417889f112d2) (w 0x2bcc43749b78fae 0x16408e814e95b7 0x8542d388229653 0x2cb609e87fa9657))) (q (q (w 0x7640e68b270fad 0x17ac32c88f0964f 0x2cc631b88ea965f 0x138423a80290805) (w 0x1372599c10d034e 0x2cde0868b3589e6 0x2ce625f87df10ce 0x97c2d5805f07d5)) (q (w 0x2c9455288989677 0x15342ae8880967b 0x12fc27984dd0af6 0x4fc5354b3f821a) (w 0x2d061e784ce94d7 0x1d9a1cdc39b136d 0x4d425c8b25154a 0x26de3fa88110f62)))) (q (q (q (w 0xb42552c607125d 0x542138c27104ea 0xbc4188427581aa 0x53c01c825a9687) (w 0x2d1636b86af00b2 0x7640e681e3136d 0x2bcc40849b78382 0x2d2608b8ab6968f)) (q (w 0xb442fe87110dcd 0x1b6c3b285fc9697 0x2d3e02f825a969b 0xe6a5a6c5eb1699) (w 0xe341e3439b86ca 0x86412d4b518c0e 0x2d5633c86e496a7 0x1b6c3994b5785a2))) (q (q (w 0x2d6614485fc8e67 0x741f5867f0e31 0x740a84b5b879e 0xf441e789e8803b) (w 0x17bc15e835c96bb 0x4fc09b876696bf 0x1bb6376844696c3 0x2d8e1ca83630781)) (q (w 0x96a5b2c5eb0cad 0x197210bc217042a 0xf843464b67850a 0x2dae19e865a96d3) (w 0x3ba5b6c5f70cad 0x15fc3fd4b0d961a 0x7045938b6316df 0xb0c5b1c1cd03ca)))))))) (q (q (q (q (q (q (q (w 0x1d4c5b1858c96e3 0x2dce161863f0efe 0x5425bacaf31015 0x725bbc05f01ce) (w 0x30c33f401d80be 0x95c1118151029e 0xd941b187f496f3 0x2df61b2895096f7)) (q (w 0x20425bfc6af0f01 0x5e40d94b818afe 0x19bc5bc8b4e9707 0x27c25a7c7650eda) (w 0x2ca45bc4b8586ca 0x6d424180a296f3 0x1ba4168826f0706 0xe0a34ac7010d2a))) (q (q (w 0x1b9438182d104de 0x120c05186930cf6 0x19d406281b1035e 0x53c0a5805f0d2a) (w 0x110424e40a39652 0xbc418d44418886 0x9dc38183828cf7 0x1a4e0da81af064e)) (q (w 0x16aa34ac3950785 0x15125c3c46108ce 0x1d245c4c0db01ae 0x1c9e39587270cea) (w 0x2cd23a4c2891695 0x13342d24b4b897e 0x181c1c64b8b9622 0x2d465a88664971b)))) (q (q (q (w 0xc445c7c62d0cc5 0x1db60c8876c9723 0x2e4e296853101dd 0x2e56478891b10e5) (w 0x21a25adc4cd16b5 0x2dd45b74b399672 0x192c55c866296eb 0x2adc43c8875172f)) (q (w 0xaac15681b49733 0x2dfe5bf863e836b 0x2e645cdc117029e 0x25425cec2570a56) (w 0x14c45cfcb3916f6 0x2e7a5d0c52b0a5a 0x2e8439385350a7a 0x1a402f805901aa))) (q (q (w 0x2e7e295814f0296 0x18c04f824904b5 0x1d9434987490d8e 0x2dd41448b59036a) (w 0x1b4c5c386370b4e 0x1a9435587590d7e 0x27e2958b950d4e 0x1a4e5b78b7d168d)) (q (w 0x35c38b87470a89 0x13362668b5b07d6 0x9bc1c181790361 0x1c0435886e905a2) (w 0x6d429c80db0cea 0x22bc5a588be8363 0x21a45a58866836b 0x1b040d881b516fa))))) (q (q (q (q (w 0x1a4c26685a90ec2 0x18c06a843d0886 0x2e7c034805f00b2 0x2e5404f814f0296) (w 0xe5418c409f8a56 0x10f655b8b388363 0x14ac04f81171731 0x27e5b98b71173a)) (q (w 0x1a4e415891b102d 0x27c44d891b10c5 0x27e5b9852b0d26 0x2e2a349c3a71021) (w 0x1cd438a871116b2 0x12fc27046a5893a 0xc7c5af8a2a8d63 0x1afe19c83b306fa))) (q (q (w 0x2e04363c2f11722 0x1b1c47846e9822e 0x1434e8b93088e 0xbec3748b2916f2) (w 0x88c10c870f0a56 0x54406180d5022e 0x1e043578257029e 0x6ca363c1e50c7e)) (q (w 0x1b741bf83b3064a 0x1ba4192cb290cea 0x164436384450906 0xb241628b730a56) (w 0x1dfc3a986c10e1e 0x30c06a82230432 0x1abc12b814f02a2 0x27c0f2863f0f02)))) (q (q (q (w 0x1ba622f85908d8f 0x1d4c0f28b730d8e 0x1b1e04f863f0efe 0x1dfc3a986a50b21) (w 0x52c3bb8759170e 0x1e04357814f00d2 0x1cbc5c446a58c7e 0x16ac5ac876b169e)) (q (w 0x9543528443099a 0x53c0a5806900be 0x1e045a286d70d5e 0x18fc3bb8759170e) (w 0x1c445ac85a684ab 0x110e5c3849d0e6a 0x1b2424ec6370491 0x96c0a880c30ce6))) (q (q (w 0x110e2218590899b 0x198a352c3250d45 0xbc45c0864b0d7e 0x164424186a50232) (w 0x13340348443088a 0x1abc38782c90a56 0x1dfc3a986c10dae 0x1ddc3ac8781168a)) (q (w 0xb1412a81170c7e 0x16a212ac1e5059a 0x1b1c12a8443803a 0x1e0435781e516e6) (w 0x27c31f87770eb2 0x192c2fa865e813f 0x11164158b2b04ab 0xf3c44d82550b49)))))) (q (q (q (q (q (w 0x1ddc3ac8445013e 0x27e5b9852b0c7e 0xb441f585f90b55 0x169a12ac6e50e26) (w 0xa1432c42d18bd6 0x12fc59b42858bf2 0x21fc3f0887b07d7 0x43456b444596ba)) (q (w 0x1f642d484cd897e 0x10f22d5c215103e 0x10f2058c0b10936 0x125c216443d8a56) (w 0x2c413886db087a 0xdc34786eb0122 0x2c3434d869d0076 0x54408b80c301de))) (q (q (w 0x14ec17d8b71029e 0x1e0434c86af0a5e 0x11143bb87590b56 0x14fc31f877f0e46) (w 0x95c141852b0a6e 0x2d2c40140378446 0x14ac29b857f1002 0x1b6c35888b88123)) (q (w 0x10b44f4849707b6 0x1a6c08e803b0122 0x35406180ef161a 0xdc0f2814f02a2) (w 0x14ec17d82570446 0x16ac3c086af0a5e 0x1c8c22287770eb2 0x14dc29f863f0efe)))) (q (q (q (w 0x30c58640378a56 0x2c624185908123 0x19fc3518447064a 0xfac3eb425783ca) (w 0x15fc138c8011006 0x14ec12b8119087b 0x1b04357870f0a5e 0x1dfc39184450ea6)) (q (w 0x14ac29b853f0b56 0x2d143bb875905a2 0x17e631f878103ca 0x17e4347c06902a1) (w 0x1abc17d84430122 0x16ac3bf8723088a 0x14dc29f87770eb2 0x1e040f28b450a56))) (q (q (w 0x14fc21e45f98c7e 0xeca34dc52b0a6e 0x6ba34ec33d06fe 0x1a7435d85910906) (w 0x17c58680c50d36 0x17e40a7814b00d2 0x1c3c297853b05f6 0x11143a986c10d5e)) (q (w 0x14fc2d5877f0e46 0x1d64168852b0a6e 0x1e040f28b450eee 0xdc16282c90c7e) (w 0x9c20d7cb73013e 0xab45c1448395e6 0x1acc12a82730556 0x120c08c80050cde))))) (q (q (q (q (w 0x2440a880691672 0x1622185ab05f6 0x54406184431619 0x16ac17d800500c6) (w 0x18c0518590800b 0xab40d640a3829e 0x120c06280a30556 0x1a402f8b39161a)) (q (w 0x2d14002814f0296 0x1abc16182fb16c6 0xdc0d785ab0d82 0x1d643918753088a) (w 0x18fc3c087770efe 0x14dc29d852f0a7e 0x165b9852b013e 0x100c23985e90c4d))) (q (q (w 0x54401d8091002a 0x10ac24a8587029e 0xf6c4528069085e 0x1abc39186b109e6) (w 0x1dfc25f810d09ba 0x18fc45a87ed0f02 0x94c17d85370a7e 0x1444588230586)) (q (w 0xdc458940158a56 0x106407d8744806f 0x13cc277890f09ba 0x37c12b409f897e) (w 0x229403481510186 0x208c46e8117013e 0x2cd445240a39116 0x53c0a5806901aa)))) (q (q (q (w 0x125c36d40c5897e 0x2294114842d0d86 0x402c803b168a 0x31408b80a3013e) (w 0xdc3f685310a7a 0x1abc36087230ea6 0x18fc3c0877f0e1e 0x237417d82c50592)) (q (w 0x8f2000c52b1116 0xac01bc6650c0e 0x28e1b28b8516fa 0x14ac129800110de) (w 0x2f405287448003 0x202402a81eb164a 0x30406d811902a2 0x2d1458281508183))) (q (q (w 0x3020d6c6af00b2 0x54403488a50972 0x208c46e825701b6 0x2022060cb771116) (w 0x2e40f5809d064a 0xc4425c8ad3017e 0x1a406a80db114a 0x3040a7814b00aa)) (q (w 0x1b043a98b77035a 0x1e043bf870f0d5e 0xb14164863f0f56 0x23741618253059a) (w 0x14b429a888b1046 0x238c29c87ed06e2 0x25a401b409d85e2 0x94c04e886f170a))))))) (q (q (q (q (q (q (w 0x14e43f683710a56 0x238c00088b511c6 0x19945c68aec8003 0x21bc40487ab06e2) (w 0x7940e681e30fda 0x238c00081c103b2 0x1446f852b002a 0x5600d825a8003)) (q (w 0x163200dc0db09a1 0xde31f877f0ea6 0x2b6c404409d83ca 0xa245b340c1839a) (w 0x2740608036835f 0x2c42000c0050002 0x19e43898591092e 0x1d4c3bb87590d76))) (q (q (w 0xc8c36b8aef0efe 0x1e0438783b9076e 0x1a421e40058c7e 0x141c082af04ba) (w 0x1e0438783b70dae 0x1c3c1dc83490c7e 0x1692002c63f0f02 0x1445c87f1099a)) (q (w 0x14ec297853f0caa 0xee43bb87590a56 0x1631f87810e1e 0x87412c8b450939) (w 0x1bfc38186d90d96 0xc8c1c486d715de 0x1e0438783b70772 0x1b3438c40c18c7e)))) (q (q (q (w 0x97a114cb3b0492 0x1212ac22300be 0x1c8c295853f088a 0x2be2002c63f0efe) (w 0x1be433e835301ae 0x8a206bc6790dc2 0x97c5c3863700d2 0x35c10e828f04b2)) (q (w 0x1d6435780c11652 0xedc1918aef0eee 0x1b5c12a870f0772 0x22a2060c63f0f02) (w 0x2d0c27980d50d1e 0x12fc10c83db09b6 0x17ac45c82d10b4a 0x876220859081af))) (q (q (w 0x1cbc10e86e90a89 0xd4c37d86fd0e5a 0x2e04325818e843b 0x8740c6818b0312) (w 0xabc12e806900c6 0x1b5c17d826d0702 0xc8c3bf87530d7a 0x1e0438783b9076e)) (q (w 0x1db42fe41898c7e 0x10fc22285a5068e 0x35c0c480c1079e 0x1abc29582fb000a) (w 0x1dfc39187770eb2 0xc8c19c86d715de 0x1e0438783b9076e 0x245447540058c7e))))) (q (q (q (q (w 0xee419c852b0c6e 0x14dc31f87810e1e 0x242002c001000a 0x9740a781510072) (w 0x864187409195de 0x90c0a5825901aa 0xbc447d8317022e 0x2440348b39072a)) (q (w 0x1b5c3918255088a 0x18fc3c0877f0d5e 0x30629582fb0a7e 0x13ba06bc6ad0295) (w 0x243c26e84db161e 0x21a443384bf09e6 0x219c1fb86b08313 0x4dc5be875510d2))) (q (q (w 0x21a20c5c1b5027e 0x2dfc0a5418d962a 0x45c0c580d5031f 0x62a0dac06911f6) (w 0x62409f8137031a 0x90c57b825c8313 0x62e5cd82f1063e 0x1e0435786d7151d)) (q (w 0x8765bd818d8c7e 0x1df412f42299672 0x4345a182190c7e 0x21e443487df06e2) (w 0x544494825e84af 0x27c406a821904db 0x95c5bd827392a2 0x1dfa114c22900d2)))) (q (q (q (w 0x18fc21782578e46 0x1c9c358849707b6 0x53c0a8803901aa 0x95412e8b7f0a56) (w 0x1a4439881710c6 0x14ac434818915ee 0x23cc0c641898182 0x9ca0c6c1b50722)) (q (w 0x6340c5839111e6 0x14f4060852b0312 0x406082290a62 0x2cca060c0050a56) (w 0x137427987a303fe 0x1d320c4c363097e 0x6220c5c135014a 0x259c43c4189821a))) (q (q (w 0x544583825e831b 0x14ac0c687de836b 0x410e85390a6e 0x30429c8537000a) (w 0x3060f68184800b 0x10ba0c6c2d904fd 0x2ce44348069099a 0x8760f281d91436)) (q (w 0xbb4592818b0179 0x6243d2889f0972 0x2f407d8b0a8313 0x12fc48784dd09b6) (w 0x1f9c27984b905da 0x9c40c487e50f2e 0x13820c4c05500d2 0x27c20c5c4bf021a)))))) (q (q (q (q (q (w 0x97c10c8b2706c6 0x1dfc391821d0312 0x7640e681e30b0e 0x1e0436b852b0382) (w 0x62600280010c7e 0x14c05e82b11299 0x29409d806f0972 0xdc454e81090eaa)) (q (w 0x1e7c43c8867026a 0x70450d88750ff6 0x14e0f181cd03ca 0x1e8c40082ed16a1) (w 0x26da09dc8af1156 0x8760f187b105da 0x181c327818d0735 0x2dec33286e30bda))) (q (q (w 0x87459381c104a6 0x78c0ec8b7b0276 0x2c8c02981c1039a 0x1dfc39181890a6e) (w 0x14ac00285870c7e 0x18fa002c03704a6 0x242029c3b912ee 0x4f418f413b84aa)) (q (w 0x1abc36b81b48313 0x87643a8b20836b 0x1dda114c45d0d19 0x9c61f0863f0d1a) (w 0x48a139c2e70c45 0x2dac15786dd0d42 0x2d94577870f076e 0x30c36b825d0072)))) (q (q (q (w 0x48e357814f02a2 0xa3e26f84710ac9 0x2dba156c36f1549 0xb4600281e5039a) (w 0x2c9c1ca836315cd 0x1431f87810dae 0x27a002c00105a2 0x163204fc0c5022e)) (q (w 0xc8e3a982d18a6e 0x794192c63f0efe 0x1abc04f88b50713 0x2454471863f0f02) (w 0x27e0f280530672 0xe6e08b8243063d 0x163221ec01107a9 0x229404f843f8a56))) (q (q (w 0x14c19c81b500d2 0x18fc3c0877f0ea6 0x14437800103ca 0x22d45a480c48003) (w 0x1abc48d88e305a2 0x18fc3bf87530f02 0x18fc3bf8753087e 0x1ca43b585fa813f)) (q (w 0x20241d58ada818b 0x14000809f039a 0x2ca457d89aa8003 0x1c3c357869d16ee) (w 0x1632002c2c9058a 0x1629b80050eae 0x2bec1c083491355 0xee434e8b771652))))) (q (q (q (q (w 0x1d5c38786af076e 0x53a04fc5370b1a 0x45c2c681b591ee 0x173c2e488da8883) (w 0x2312000c001088b 0x184c1ae445d8c6e 0xb1416486e08907 0x6000845c893b)) (q (w 0x13361b1810d12a1 0x44005800f0edd 0xe441e145459192 0x2c3410c84428b0f) (w 0x1d6417d81ad1686 0x53c0a880c30e3a 0x2e20d6c7250d5e 0x614006808b015e))) (q (q (w 0x112422687af03d6 0x126c13c827b0526 0x69411e8403092a 0x6b4569802f085e) (w 0x94c0a18a9d1686 0xbc447088971052 0x22b4034818b07b6 0x43425f84dd09e6)) (q (w 0x232c295853f0fe6 0x6b60008537117a 0x16ae2c889a3085d 0x53c5bc839b04b5) (w 0x1a7438486a90da2 0x17e62bf880e8737 0x20a416486bb0736 0x23b422383a5054e)))) (q (q (q (w 0x1b4409d42a7912e 0x4ee1dc87090d52 0x21dc15384970b55 0xf6c297853b05e2) (w 0x13cc45680690316 0x1fcc08684bf09ba 0x22f4465852b0a7e 0xce4500813b0a6e)) (q (w 0x13cc4568069035a 0x1fcc25f810d09ba 0x14ac29b853f117a 0x238444b88ef05f6) (w 0x4ee00088771196 0x203c09a81eb1679 0x12e459f88bd000a 0xb0c44b88ed1052))) (q (q (w 0x3ba09ac2cd0f5e 0x53c0a8801d0186 0x22b40348b2313f2 0x1abc17d8187026a) (w 0x1a7c3a8871f0eae 0x1d3c4808b6b093a 0x7641488ed0b26 0x6b65b589190d39)) (q (w 0x147a153ca270771 0x110a0bbc0c302ee 0x5dc00280ef0446 0x53c0a887290186) (w 0x22b45b68069092e 0xd2c3f98135003a 0x127434f86b51396 0x225c476882905f6))))))))) (q (q (q (q (q (q (q (q (w 0x1d643ab86af1196 0x16343a7890116d6 0x17e2002c00111c2 0x20a459f88bd013e) (w 0x1fcc465889711da 0x1d5c38783b90696 0x27c048401d8b1a 0x7445680690246)) (q (w 0xee412a834b0692 0x1abc36b8901000a 0x16343ab874f0e1e 0x225c476882905f6) (w 0x21dc09d800111c2 0xfac3f940058002 0x14ac29b853f117a 0x4d41a587f2803b))) (q (q (w 0x1fca048c01d1396 0x27c1a588bd167e 0x15fc40780910772 0x1c3c44b88ed1052) (w 0x21dc00e858d0eae 0x1447085d1115a 0x13ba002c0011196 0x10ca00ec419027e)) (q (w 0x10444084ab07de 0x12fc2bd84ef0aea 0x26942c940918832 0x28ac2418b18813f) (w 0x23d447782ad12da 0x1abc13a86b081df 0x16442d5875707b6 0x1407788ca8247)))) (q (q (q (w 0x1c241d940058002 0x28a40a840ef8d52 0xefc2f48a50826b 0x2a9c440866714f6) (w 0x2a1409f85750af6 0x23bc1788395156e 0x400288cb04a6 0x1aac390842e8277)) (q (w 0xa2414185a682ef 0xe3c55d42558eb2 0x96a13ac2e505b2 0x21921cdc5a91422) (w 0xfcc25584330042 0x13ac2768a6d1102 0x2adc54a85750af6 0x4465825305e2))) (q (q (w 0x133a002c13b000a 0x247448086570b46 0xfae00680ae8277 0x110e25184ab1101) (w 0x7940e68af510ed 0x600088cb000a 0x137426f84710805 0x1982002c00901f6)) (q (w 0x192c31a44838c9e 0xecc34687068a3f 0x16ae54381508b47 0x199e4f88a670479) (w 0x2ca457d8b770ce9 0x1b4c5a989ae8d37 0x23ec33486348d3f 0x191427484eb0b3e))))) (q (q (q (q (w 0x13a431a46a185e2 0x1a8432285f30be2 0x2c20144e985e2 0x137426f84710d43) (w 0x14fc1a589908d4b 0x12fc27a84dc8d67 0x1b0e2bf88008d7f 0x1ff2363c9250b19)) (q (w 0x4f437846cd8afe 0x1ba6494814e8db3 0x14dc57f46eb84ba 0x1bf629f858c8df7) (w 0x632380c5371395 0x13a4000418d85ca 0x54447b85908e2b 0x43408780128e2f))) (q (q (w 0x1cb617683ca8e4f 0x10f620a84190879 0x10ea397c4bf121d 0x10da1f9c4ad07e6) (w 0x1c9a202c953080a 0x1ec1f9472781f6 0x167e2f8859e87e7 0x10ca2f8c0fb09bd)) (q (w 0xbc436c47478082 0x1db604c81a68e93 0x23bec6130cd9 0x156c48647e18c86) (w 0xd2c4e547f18c0a 0x299444447fd8a7e 0x219617889af142a 0x219408687fd0fd1)))) (q (q (q (w 0x1ff6466886b1192 0x1dbc355810f0d3d 0x4e40998243029e 0xe9c3788317022e) (w 0xbc432285190ffa 0x79412985850286 0x21ac45085d100d2 0x1a7e00087151186)) (q (w 0x1ff616d80ab0175 0xea630983a90cd9 0x199e1568ab90ccd 0x1c5446482530d3e) (w 0x434500830c8d3f 0x23ce2f0864290cb 0x2ada34fc0010d3e 0x232454281c10882))) (q (q (w 0x146426687e90a7e 0x1a42c281430c8a 0x1a7c3f085e11142 0x1462220c7150002) (w 0x190c32284d90bc2 0x23341b28ae516fa 0x94c2c281430882 0x6000869f0e2a)) (q (w 0xb3a209c71b0825 0x125c2c844418dda 0xf7c2fb85a48d3f 0x17de239840287bf) (w 0x2ea376cb55059d 0xc5a38ac0bd003e 0xa34113471b8496 0x1de409d863e844f)))))) (q (q (q (q (q (w 0x135a09dc74f0ea2 0x19623f0c3e901ce 0x140432248f7868a 0x246e3a9877e9233) (w 0x16424a9c5091261 0x28324b3c1e30936 0x3fc186496983be 0x124402380ae92ef)) (q (w 0x1246245841c808f 0x268e03e810302dd 0x138a4d2c5130c89 0x17fc32f49ab8aa6) (w 0x24261ca8908936f 0x135239dc3e10e75 0x4c40b444d592e2 0x2836022841a93f3))) (q (q (w 0x272a508c6010c4d 0x24ba514c53f06a2 0x184c56283c30c32 0x181c33246199456) (w 0x295648e8a5494a3 0x299629b858d0e9e 0x13ba536c07702dd 0x23a4bcc13112f2)) (q (w 0x1cc1eb408f8d02 0x29ee245841a8d03 0x2a3e2638a8789de 0x19be337871307d9) (w 0xc3c389ca150479 0x1cf43ae85a8953b 0x3f403b8164954b 0x2ac15880b49577)))) (q (q (q (w 0x2b5e25f84ee8157 0x2b061788ac111f5 0x11c0a080410171 0x2b6e0dc84eb041e) (w 0x94256ec3e115b9 0xa345a64ae5809a 0xa5e14b83c295cf 0x136a362c6c50e55)) (q (w 0xb641e14aed897e 0x140c1fa84da95df 0x2bd61c5895495e7 0x27c2158c2b104a1) (w 0x154c3324af595ea 0x2be625a862695ef 0x2b5a549c20b1525 0xf8426b4aff827e))) (q (q (w 0x6e40dd81a0960b 0x2c1e0d783b88377 0x35c37a4b0b8692 0x1372587c30101af) (w 0x2b7a588c4db005a 0x7940a54adf83b2 0x2c5628a89309627 0x138a26ac4d51485)) (q (w 0x264258cc10b07ee 0x3ac18049918a86 0xf442e9842a9643 0xa7411d43d1879e) (w 0x2c9e1b58664964b 0x18fa594c36b0cc5 0x1a42e983d104ae 0xf461fa84de84af))))) (q (q (q (q (w 0x1982595c637111d 0x192c1d44b3386d2 0x2cd634487608753 0x64a59bc48b09dd) (w 0x137a35cc3010d72 0x137259cc4dd08e2 0x1e4432d428f851e 0x2cf60e9858c9677)) (q (w 0x2cfe11085c50b51 0x19025a1c5d50c81 0x1342774b4589f2 0x2d26257859c968f) (w 0x2d3e1e780e909a5 0x242c4d585ad0c81 0x242e032814e8b5b 0x24b625f84f31259))) (q (q (w 0x12fc27b8101129d 0x2d46251843a9357 0x2d4e08383f509c5 0x3cc17a84c701a5) (w 0x130c26e4b55824e 0x120e2ff848296b7 0xf425aec2b30c45 0x18ac32f4b5f8986)) (q (w 0x11ac23784db16c7 0x2d9e27e864496cb 0x12cc5b6c099017d 0x192c1b88a9896e3) (w 0x2dd6251862496e7 0x1bb644988190dd9 0x128c2eb83f50861 0x18543104819882a)))) (q (q (q (w 0x2dde12985e89127 0x2d4a5bcc1df0765 0xfd45764b538a16 0x2dee31785b295db) (w 0x2c962db8b250b65 0x3d45af4b838c5e 0x2e1e039816c96bf 0x26da5c4c63b111d)) (q (w 0x14343224b8b8c96 0x2e4e1ca831c971b 0x220c5958919112d 0x154c26d4b2b9712) (w 0x2e562a9890c9713 0x25e25ccc107061d 0x291a5cdc043008a 0xa5c4974b9d8bc6))) (q (q (w 0x14542ed8646852f 0x13240c080d2973f 0x13261d3831e8303 0x1efa5d0c233135d) (w 0xeca12bcb2b04ae 0x1ec2194ba3868a 0x230c31d88da974b 0x2c008874c974f)) (q (w 0x2baa5d4c8bb001e 0x2640d043a18742 0x17545254aeb8aae 0x24de16989369757) (w 0x14e44df81c7123d 0x2eb62828640923f 0x2ebe178810d061d 0x2ec60f381d30f31))))))) (q (q (q (q (q (q (w 0x1a324d0c1e51341 0x443c14bb38a6e 0x2ed63e8800b001e 0x9fa5dbc96d1455) (w 0x198c32f82a10652 0xac01082629773 0x261e1a889869777 0x2ef624d81d10b21)) (q (w 0x299c18680c90e09 0x2b0418b824b06ba 0x2efe178882711f6 0x199a5e0c63b1049) (w 0xd74185896d0456 0x2f0e1788827074a 0x1c142cf8333157d 0x209c115824d04fe))) (q (q (w 0x295c5e1433385e2 0x209c52b8666957f 0x208255fcabf177e 0x3bc0a54bbf8c76) (w 0x2eee14a8bba81df 0x85a5e1cbc11041 0x10344e842179252 0x13ac32249d180d2)) (q (w 0x2f16412863b1042 0x190a5e3c3910e35 0x26444154bc98bc6 0x1f640eb833906fa) (w 0x205c55f88fb1402 0x2f1415c882713fe 0x26464e68bbe9057 0x85e034821702a1)))) (q (q (q (w 0x16fc5dfc5e1103a 0x20ac40f88251322 0x75c06a8bc91026 0x280440b87d9149a) (w 0xae455f882713fe 0x20ae5e288fb05e2 0x207210bc0d5042d 0x85e2df82170bc2)) (q (w 0x2554382829b1579 0x1e6c1ce80f704fe 0x75c0f087f70fb2 0xa6e41381c10396) (w 0x85e13082171025 0x190a130c2330665 0xc2c18d829b042e 0xbc4415830d14ce))) (q (q (w 0x85e5e288fb0572 0xf2c2df81c1177d 0x85c40b8af50c86 0xc2c06a82611026) (w 0xc6c4158a67061a 0x209c5e288fb0572 0x24645e1421785e2 0x13ba10bc2170f6e)) (q (w 0x18dc41242618262 0x85e10b829b9052 0x16a2199c4f30e5d 0x85610a870587c2) (w 0x1cbe12680cf0281 0xc5a3cdc50b121d 0x81c05e47d9874a 0x18c0a840bd8976))))) (q (q (q (q (w 0x1fde5cd816c840f 0xc3a40bc605125d 0x14dc26848258c66 0x20a624d8592904f) (w 0xf1a415c61116e9 0x143c320499183fe 0x2dd631584e0957f 0x5f25dfc4870b39)) (q (w 0x174410a417d85ee 0x2be44c6859c842b 0x1ede48c87b6931b 0x191a40fcae3103d) (w 0x289440a4af98bc6 0x1d8434487b7042e 0x1784411881d042a 0x2f0441086430baa))) (q (q (w 0x208440f8bc91026 0x14dc4bf42159782 0x1ede1c8831c842f 0x100210ac2150535) (w 0xdac4ac429b805e 0x204e3098a2a8803 0x11a3dfcb2b0f7d 0x2d3c3df4047837a)) (q (w 0x20562798aec837b 0x213240ec50b16bd 0x11b45b2481f8a06 0x208e1008aea9043) (w 0x194240cc4f31031 0x3454746518c96 0x28962e88b22909b 0x242359c1df0d65)))) (q (q (q (w 0x165c56d409189e6 0x162618004951f 0x2a3a114c45f0451 0xb42024a8f82b6) (w 0x8ac5c24405886e 0x14b429a844695b7 0x85406f8b1e8a5b 0x29bc4d487c281bf)) (q (w 0x89611283029353 0x2bae123805904b5 0xc1a337c2150cdd 0x14ac19c84d112ba) (w 0x612576c65f0cc2 0x6940d3800903de 0x1b8a0f7cad3047a 0x18d2569c64d0a9e))) (q (q (w 0x11cc3324b1f8b3e 0x12de25b859c9647 0xc0c595cb350b51 0x2d7e31d88e8969f) (w 0x14cc2674b658c72 0x15044f784ce9783 0x29b2267c901123a 0x3cc0b449ef8206)) (q (w 0x1c4c5cc4a6d824e 0x18ec3f74713820e 0x2f1631d88ea9787 0x18ec4734bcb919a) (w 0x2f3e31c88c0979b 0x7763cc81dd0fad 0x7740e381d10f2d 0x2f462788b8883bb)))))) (q (q (q (q (q (w 0x13825d2c3f71749 0x72c0a74bd38c5e 0x117c2c64bd5823e 0x85452f445f8b22) (w 0x91610a824494bf 0x19fa339c2150ce5 0x85433a467f842a 0x19f610a867c8ceb)) (q (w 0x642370c2150dc1 0x85436e4191842a 0x19e610a86788dbb 0x1a8a13bc21504ed) (w 0x85435d46a3842a 0x127610a849c8d77 0x2c225abc21516ad 0x85434d4b09842a))) (q (q (w 0x85610a8b0c8d37 0x1aea586c4950c4d 0x18dc41f4bd7892e 0x1f4c27b88ca97b3) (w 0x13d428687c697b7 0x14043e24bdb97b6 0x3f444c4bdd9162 0x19f43704bdf81e2)) (q (w 0x18f45ed8bdc97c3 0x230c110883897bb 0x2c007878497c7 0x187a5f2c8d50022) (w 0x111a5f3c6050956 0x153c5da4be98cfe 0x77c37e4beb8ac2 0x2fb62b78bb48dfb)))) (q (q (q (w 0x2c8a5f7c5ff0c4d 0x8c1324b2388e2 0x18b432f4bf184d2 0x3a407087e697e7) (w 0x82427d859c97eb 0x18cc098831897ef 0x9e413e837497f3 0x262e27f898a84fb)) (q (w 0xc74444824b1375 0x2fee0818aaa9377 0x2cf2590c3431641 0x142c2714bfd8a6e) (w 0x10ca5ffc3f7020a 0x30061fb84e30042 0x97a37bc6f70f01 0x4c418d4c038442))) (q (q (w 0x5b4064816e980b 0x302631b88e6980f 0xc1a605c63711dd 0x2b9418c4c0d8442) (w 0x17cc3364ae5862e 0x29fa607c3950bde 0x3d40b54a7f809a 0x4c40b64c11824e)) (q (w 0x3f407883d49827 0x18fa60ac1f902ce 0xbc43894ac99592 0x2f4625f8bd08e27) (w 0x305e2a984bf1621 0x3066604864311dd 0x64260dc63b1191 0x10e260ec33b0682))))) (q (q (q (q (w 0x8844b744398106 0x30861a486ba983f 0x26ca21cc4ff0871 0x24642c149b387c2) (w 0x19b422b8453074e 0x308e2c285ef0be6 0x160c11084e910b9 0x1c2436883a704be)) (q (w 0x1614161845708a6 0x7941db806911be 0xdf460788750586 0x114c61187d088a7) (w 0x17bc2f985d50cda 0xeda229cc190b7e 0x114c605445783ca 0x1dec605445391ce))) (q (q (w 0x114e60c88e708a6 0x210c60485e311dd 0x306a229cc1908a6 0x239c22988d50ada) (w 0x17ce098831c88a7 0x1dee2778a0d02cd 0x2d1a3bcc7790c7d 0x14420d487580a2)) (q (w 0x283617e83b891df 0xc025a3c219060d 0x246460d49db93b6 0x21743ac89b29813) (w 0x125451280010e3a 0x22ec2f186231086 0x23245b384f51156 0x191460487d10c76)))) (q (q (q (w 0x16fc22985ed0bde 0x114e47385a11832 0x235452c8bcd1191 0x175446f445388a6) (w 0x1a0a229cc1908a6 0x1b1c1dc45ed81d2 0xee44cb825e8bdf 0x210e025841a8fa3)) (q (w 0x169242ec0e914d1 0x2fa2113c5a9044e 0x114c60548ab81b2 0xa161428be088a7) (w 0x1d9245dc3e11781 0x12741dc48c98cf2 0x1cce399849e91ab 0x130c17c81331481))) (q (q (w 0x114e22988e691bf 0x126421784610b25 0x16c33986e688c3 0x10ba373c2cf00c2) (w 0x48433f48e780d2 0xcfc32c49978236 0x29060f28ba29367 0x164a50fc53f143d)) (q (w 0x15645934ba38a6a 0x28ee0858a3a9783 0x2702446c88d0c7d 0x176412049c187c2) (w 0x2f861ca83c0979b 0x26fa5f4c6891641 0x3b433a4c09923a 0x97c15482489817)))))))) (q (q (q (q (q (q (q (w 0x80c4034c0f84b6 0x23dc4394c1983da 0xd0c18348738bd6 0x10242234c1b8442) (w 0x309656788069847 0x2aba55ac4531569 0xe3c18c4aaf88a6 0x5c00a4c2788a6)) (q (w 0x5e3648c0e802b 0x2022364c2c70db9 0x2eda607c8cf0ae6 0x114c4b64bb788a6) (w 0x1504299872a92db 0xb2e16586c89853 0x1b72364c33f05fd 0x2b42615c37f0702))) (q (q (w 0x17fc49d8339168e 0x86c1a6830695a3 0x2d1e23185fa869b 0x1742154c2d8cba) (w 0x30943e44c2f881e 0x30c631485b2984b 0x30ce3de8acf0ff5 0xe3a61ac60d0475)) (q (w 0x114c13f438f88a6 0xe36229838c84ff 0x279a4eac45313a9 0x114c1af49e788a6) (w 0x28062298a0086bf 0x29c24ffc45313fd 0x114c5414a7188a6 0x2a262298a889507)))) (q (q (q (w 0x2552542c4531509 0x114c539495588a6 0x2b162298ac494e7 0x2ae21aec45306b9) (w 0x114c4444ab988a6 0x2e229800a9113 0x253252dc45314b5 0x114c171494d88a6)) (q (w 0x3e229800e85c7 0x9d2008c4530021 0x114c352427588a6 0x1a8622986a08d4b) (w 0x1862432c45310c9 0x114c0c6461988a6 0x199e2298666831b 0x24225cbc453172d))) (q (q (w 0x114c4e1490988a6 0x10f6229843c9387 0x2bd2549c4531525 0x114c5dc4af588a6) (w 0x24de22989369773 0x2152229c4531375 0x2c3c449bb984a 0x309656787d68f13)) (q (w 0x2c008800f0ee5 0x1fac0fb87d6986f 0x3c3c44c199832 0xd6449b47898022) (w 0x2c00887369873 0xf141c589368e6f 0x24dc56a438b8796 0x30ee1c58359158a))))) (q (q (q (q (w 0xcdc18b81b70e5d 0x6de229827f05ee 0x1b82229c3450cb9 0x2152397c33b0682) (w 0xd7261ec7c901d2 0x3ac3dd4c3f8c26 0x1e5a620c9d90f66 0x1e620f8c1e903e2)) (q (w 0x7c60f887d703f2 0xdb4501896d0e35 0x28044a3471b85e2 0x1e124a3c3a512da) (w 0x9fa501c0f101fa 0x27c2621c2d505c2 0xe7413f4c458466 0x30e44a5439d8746))) (q (q (w 0xb4c16e81b69297 0x160a0dbc3950786 0x243216eca2b091e 0xadc1ae4c398c0e) (w 0x12ac5f386610c4e 0x8ac4f842b78c0a 0x44007801297cf 0xa643324c478016)) (q (w 0x3dc08487829893 0xbc449f4c4b8f66 0x15e42c08be4927f 0x313e0208262989b) (w 0x29d608b81b114e9 0xe2a39bc00f0e6d 0x9a20fbc1f71296 0x19fa4a5c263179a)))) (q (q (q (w 0xf125e6c0db01ce 0x17fc6184c51958a 0x992618c9b70bb2 0x270a120cbf10482) (w 0xb4c5384bf18406 0x21621c5c38b1506 0x38c3e94c538c76 0x18ec3b94c558fe6)) (q (w 0x92c500895098af 0x25461788947062e 0x1f66500824b0fb1 0x98c62cc29512d9) (w 0x221455a4c5b862e 0x18d406883d698bb 0x25b456080d18b3e 0x28541188651156a))) (q (q (w 0xbc45d08951135e 0x317e62983ab01aa 0x1c6e0c383630e35 0x2ad407187a10f79) (w 0x2f1c4ff47a18fbe 0x2854118871b0f42 0x35417889af061a 0x1c6c5e4885e8e37)) (q (w 0x2f9a38dc63918be 0xe8e1d1839d1402 0x1e8617887d912ed 0xe8c1598c4f0281) (w 0xbc4500824b062e 0x273a1d1c0f70612 0xf5c18b86350496 0x4e609c839d07b2)))))) (q (q (q (q (q (w 0x5043ecc96d1581 0xe8c4f8822b0272 0x42407b82f109ca 0x27c41158ab48273) (w 0x4e415c8a010747 0x34209cc7a112a2 0xe72068c24b1266 0xc5a3d0c3151776)) (q (w 0x3441788a1512da 0x8c4178830d1742 0xbc450a87d9135e 0xbc40aa8c5a81a3) (w 0x1e840a041558612 0x55606481550226 0x5544f8822b12d9 0x1fba0aac2f1062e))) (q (q (w 0x2f1419c863b13ba 0x554125830986ba 0x139409c871b01a2 0x299c62b41558996) (w 0x55606880c902aa 0x324003812d0225 0x4e426580d102aa 0xe8c15c830881a3)) (q (w 0x34638d813901a2 0x314a089c63b10e1 0x8bc50c40d181a2 0x9fc4e783a08273) (w 0xc260f3882882ab 0x188a1d0c4bb0b39 0x17642da43a38c2a 0x144c57c471b8bfe)))) (q (q (q (w 0x3fc50083128f43 0x24ce5e684468fb3 0xe2a0bbc177029d 0xfc42dd438b8406) (w 0x15bc44049518c02 0x14842b149778ad2 0x279a4eec4770ac7 0x279e53883670c26)) (q (w 0x2c82533ca7907a9 0x17743234ba192ba 0x232646485fa9777 0x1a9a5e3c6751855) (w 0x313e0a58be78bda 0x28862a181c31441 0x313a09ac1350765 0x1f32627c11f0396))) (q (q (w 0x72c0a54c5b8c76 0x318631d88a698bf 0x6824e9c9d30e81 0xd1439d417f82fe) (w 0x17762ee864298c7 0x31960fd8a710795 0x2342586c5f51619 0x30641e24c678c76)) (q (w 0x31a6303827e9833 0xf0a635c96d05b9 0xba43038c6d871e 0x30ec32581b698df) (w 0x317e08f8c5e836f 0x2532638c35f0cc5 0xf844af42b38566 0x8844f0495f8442))))) (q (q (q (q (w 0x31ce24d8aa093c3 0x9d263ac5d511b5 0x158c48a42758c3a 0xe3c30c4c77902e) (w 0x31d43214c7986d2 0x192c247866c98f7 0xd7c4b6881298fb 0x78c103481386e6)) (q (w 0x29be5498a6e98ff 0x1cb41e4835905c5 0x20fa640c39303ea 0x278c5724c838c76) (w 0x17d444a4c85862e 0x2bb61108aed060e 0x44c643c3950c31 0x176e2ed8abe9913))) (q (q (w 0x532645c60712d9 0xa6411d414d941e 0x323e2908880991b 0x16da648c5390fe5) (w 0x226261ac5b3186a 0x8e42db4c9380e6 0x277449743f987f2 0x32564ab845893bb)) (q (w 0x325e3a086af18fd 0xe3a64cc38f062d 0x1040444adb95b6 0x2c007874a8113) (w 0x92c1204c9b8022 0x327650783068483 0xf0c241c4830319 0x2eda64fc237071e)))) (q (q (q (w 0x153c3314ca18c0e 0x3286650892e9947 0x9fa649c07d1925 0x192c1d383a902fa) (w 0x192c331854f18d6 0x27740bec92f0c0e 0x1394265864b0cc6 0x185c5db49dd8b0a)) (q (w 0x329649786178c0e 0x1a2462f8459181d 0x14ac26887410d5e 0x244c074864b0cc6) (w 0x32944ee8c890c82 0x143c0be85629227 0x192c32088170cc6 0x132c489884f0bc2))) (q (q (w 0x3ac576417d89ca 0x229432588130fca 0xce432185bf0bc2 0x169e2e285a69227) (w 0x5f6629891302f9 0x18145db8611191d 0x192c49786630c0e 0x5f60be8b649227)) (q (w 0x5f24eec1d70fd5 0x20d20becb6514ae 0x5f60be884511e6 0x2bb6272895f174d) (w 0x2f0a5d3cca50c85 0x2bb40758ba71026 0x274a0bec17d18a6 0xa6a4e9c4d103ae))))))) (q (q (q (q (q (q (w 0x18a42d985b51646 0xa6e2ea85ff1532 0x20f20beca5702f9 0x5f464145b594ae) (w 0x4a40b6417d96ca 0x18c0f0826c8253 0x2bb638383b084db 0x2e9e30585610cbd)) (q (w 0xdd2607c059029d 0x312450c4c5f8652 0x86c17f4a198c1a 0x149e29381849893) (w 0x2fea12ec05d04b9 0x13c460b4bfb85e2 0x25462eb8950982f 0x2bd2608c4f71821))) (q (q (w 0xf3c33743bb8776 0x55650081548cdf 0x279a57ac5731899 0x183449749e786d6) (w 0x2b943338ab912da 0x2f240be82f1155a 0x19943278c6882fb 0x8cc38d4aad8cc6)) (q (w 0x78403281508e37 0x5f60be8b64989b 0x2112634c5d71241 0x30fc5db4c898d1e) (w 0x52a61fc2ad1226 0x7943d94c8f83ae 0x21f43674ca783be 0x175c15b85629953)))) (q (q (q (w 0xade3258b73136e 0xbc45fd8a1518b9 0x2dce03b81668ac7 0x2e44327829d03dd) (w 0x1f6a0f7cad30cca 0x1fba569c7b901c6 0x7bc3714b9181d6 0x1fba0f7c3710ab2)) (q (w 0x20d21b8c7cd01c6 0x18e40be46e39036 0x1b8c2e6883c82fb 0x184c30f46e39036) (w 0xadc54c84b506ba 0xc6215bc5ff0c96 0x1a5c46846318c62 0x31762e087ec8d2f))) (q (q (w 0x32ae2e685c1114d 0x32ac45285c711b5 0x32be00887fe995b 0xf625f6c56917d9) (w 0x32c600780110016 0x19c2659cc950d4d 0x10842c84cb580d2 0x46c06b83028843)) (q (w 0xd601a824881af 0x46e07c84c3129d 0x2152124c39518f9 0x2c9a181c85114c2) (w 0x7fc5414cb78abe 0x32ee01584e29973 0x12da516c3ff145a 0x47c28187af122e))))) (q (q (q (q (w 0x5440a588ad00c6 0x154c46b88451912 0x12de46b817d117a 0x174c5bfcb7f02a1) (w 0xcec24e4c8980d2 0x32fe24e83b6997b 0x3306049810b034d 0xace1e282b30795)) (q (w 0x330e2a5855b1101 0x311a662c6af1461 0x157c623c54b0ab6 0x6660cc80b4998f) (w 0x442664c46b0805 0x138c31584c31652 0xfd4281855315e6 0x332e07c889895e7))) (q (q (w 0xd0418382830771 0x33361ac818c8507 0x97a638c55f18e1 0x441e94ccf859a) (w 0x33461ff83fb001e 0x1a8400883d709c1 0x2232350c00f0016 0x103c3454cd383ca)) (q (w 0x80c159440f80b6 0x5e33980168567 0x103a339c121181d 0x161460c41218242) (w 0xace1b582b2881f 0x242a506ca0d04bd 0x204c4ac490b83c2 0x1c3c36b8a0c981f)))) (q (q (q (w 0x11242268582941b 0x160e31c885e889b 0x1e1260cc6390fa5 0x2da66ac0f5020a) (w 0xce443e4cd7814a 0x175c5bd83d099b3 0x136a5bdc5ff07ea 0x188a66dc54b0982)) (q (w 0xa546618611090e 0x192c4b68bb90c0e 0x21c2489c3a51226 0x3845874cdd8c6e) (w 0x33864ad815099bf 0x229a66fc11f19bd 0x147a671c7ad0936 0x30e42cf83750656))) (q (q (w 0x33962a584c11716 0x339e3d780651159 0x1ffa672cce505b9 0x3c5da81df19be) (w 0x311c10e80110016 0x9f46728bb90a96 0x2e342c284e51026 0x87619c864b0fe2)) (q (w 0x17da195c32b0c69 0x152c6354c478012 0x87449786630c0e 0x876325858509ca) (w 0x31ae30382950c45 0xca4635881306e9 0x874308848718fa 0x198c6388ce48653)))))) (q (q (q (q (q (w 0xb74515854b0c26 0x121c63542dd8c96 0x9fc1eb832a86eb 0x167c008800b001e) (w 0xea432585810af2 0x192c5c58c390cc6 0x18ec61b432b8fe2 0xcac2a587f10b02)) (q (w 0xf5c08884e08657 0x3344008800b001e 0x32740a843a98c16 0x32761a180e118e3) (w 0x2c4a594c55f1651 0x2c4e1a180e112b6 0x26dc618864d19a1 0x337e31584da9863))) (q (q (w 0xe8a59acb35060d 0xd661ac8ac5031a 0x1fc457a896d05b9 0x2eda1d1c4e51872) (w 0x2f521bac61106ea 0x284c11e4af580d2 0x2ede1b282f1170a 0x16a25eac1070619)) (q (w 0x88e2e8822307ca 0x9fa1f2cac51559 0x193c09c8c431126 0x4e62ec85ff0c52) (w 0x179453180891295 0xe3c120824b12d6 0x9e417481f71526 0x4e609c8c308113)))) (q (q (q (w 0x6920fbc0c90221 0x2e5c1d140c18182 0x75c1108c9c8483 0x185e30b8b948747) (w 0x16b628285530b59 0x33441d48b631711 0x3c1eb43a98aa6 0x46c51d862b174e)) (q (w 0x154c66883a91712 0xea610489088237 0x1272449c3391941 0x125c394494b8e52) (w 0x1fbc0ec87cc955b 0x126429e859296c7 0x2e260338cce8a7b 0xf2216dc2db04fd))) (q (q (w 0x142c26d4b95840a 0x337c3314c3187ea 0x310e28583d08cc7 0x2ba213bc2770e05) (w 0x17c5184ae980be 0xd1c16483b89943 0x333e298858c868f 0x10d248dc91b0c7d)) (q (w 0x250a21ac5df07ea 0x21ba66fc36515b6 0x219a672c8710b82 0x1f0a674c8710b8e) (w 0x27f2675c7cd0b8e 0x4145c149fd881a 0x10ec022843099db 0x33c6087878299df))))) (q (q (q (q (w 0x33ce25184ab0015 0x4e62a98139136d 0x17a267aca4716c9 0x20ba67accf5171a) (w 0x27443fd4cf7990e 0x33d464387bd0656 0x321c43649d199ee 0x2744643887099ef)) (q (w 0x321c43349d199ee 0x322c49749d193a2 0x1394195832905ba 0x14ac44989c485bb) (w 0x31f4308891506fa 0xcac10e83291342 0x33d44e883ab16ca 0x1fac2af8240843b))) (q (q (w 0x20ec3e480690746 0xeac67a821d119e 0xeac16e421d93a2 0x8744518639115a) (w 0x23a210ecc5313a2 0x18e4120c63b14c2 0x1f0210ec667043a 0xe541e442dd924e)) (q (w 0xcae29b878e8653 0x23bc18e461181d2 0x224e0878aaa8f1f 0x2372477c63711c9) (w 0x2f24420895f14ae 0x3a432284fd1152 0x23c2454cae31172 0x23762958537172e)))) (q (q (q (w 0x237646e85eb1209 0x24163218ab91949 0x22e448288dd11e1 0x20340e6864509ea) (w 0x234c454885b0e92 0x231c47788ed14b2 0x246447648a98f9e 0x231c47288a90c6e)) (q (w 0x2376074814a9153 0x23be2718ced09b5 0x1642493c131063d 0x15f420d49d183ce) (w 0xd540c6441b89de 0x322e32288ca972f 0x111c08c811d0cfd 0x7840e587988cff))) (q (q (w 0x146028831e99db 0xf1a528c36914a1 0x5f442943c7871e 0x2f9c0a84cf590a2) (w 0x296e61d8a5a97cf 0xf92181c3030b05 0x2262a98cdf0112 0xd9457b85b10cc5)) (q (w 0x30022c1c553170a 0x154c57984a10916 0x194206868a8917 0x46c474848b115a) (w 0x29843e985690b06 0x32cc25b448b8c72 0xc0c0708089108a 0x238410187f309ca)))))))))) (q (q (q (q (q (q (w 0x245c08f85970916 0x1ebc3e985850756 0x18e448481c10416 0x24dc1e1430394c2) (w 0x28c1b28adb0c9e 0x165c24583031292 0x245c3e987af023e 0x161431c855314c2)) (q (w 0x242410581c10756 0xc0e31d88b68417 0xd9464f420b8416 0x1654051448b970a) (w 0x6c2250c48b14b6 0xf9225bc2f9026e 0x96c08b82430f6e 0x325435386cf028e))) (q (q (w 0x160e2e780e103aa 0x18c15988cb0fd2 0x230c5f1855314c2 0x22c43e388390f4e) (w 0x128410584b710a6 0x15b445844b79526 0x2b0a2d8c20b0b2b 0x12fc2788c170222)) (q (w 0x2f8c03185828cc7 0x1e9c46188cb0fd2 0x198c42987c71072 0x16c42a98a610566) (w 0x12841058a93096e 0x28cc154825e8567 0x46a154c22100d2 0x232c08dc4f10ad6)))) (q (q (q (w 0x15a408d8a6108ba 0x82c25082b30b62 0x46a09cc1390237 0x42044c1390112) (w 0xc642b583bd1646 0x30ec33182f9026e 0x2245e88cdf0716 0x82c2ca811b0ad2)) (q (w 0xef44b58ac48113 0x4e61f085a48237 0x2c3a0dbc56d036d 0xce408d820b822e) (w 0x38c66f8853036e 0xe2c61d87e90382 0x2240be856d0f8e 0x27640ea8ce08237))) (q (q (w 0xdac1b287e910a6 0x2e3a0dbc17d0672 0x278c1e283170b36 0x166c4a642b38722) (w 0xace15983c318a2 0x199464a860d1185 0xef62cd89088717 0xe2c30680a310a5)) (q (w 0x1a9c1de88390cca 0x6dc159838f02a2 0x29f45378a930f4e 0x191408d87c71072) (w 0x214a051c08902fa 0x5f406a80e916fa 0x2edc14e892e8567 0x46c5c283650916))))) (q (q (q (q (w 0xef644a84588717 0xacc051845d1195 0x28e044817d0f8e 0x1fa40e185731009) (w 0x2240be87c71782 0x17fc46141c38146 0x2f8c1de448b8b9e 0x9242a2860b1186)) (q (w 0x46c41c85690916 0xe2c42987c70566 0x70c2fa808902fa 0x20141c9840e8387) (w 0x1e9c0e481d5036e 0x232c53e8a9314de 0x1f1c41c80a30386 0x22608d808902fa))) (q (q (w 0x222051c0e912bd 0x2ea2044c3a90ada 0x2fda08dc54502fa 0x1a40da41b7895e) (w 0x70e1a88910836b 0x79416483490fa1 0x7561b4838c8393 0x2ce2124c34f1891)) (q (w 0x4dc06942b38c66 0xc32069c4c705f2 0xbec19c834b126a 0xe360fd89c28717) (w 0xf241d4c2f70319 0x246445843bd95ca 0x29c41e2440f8606 0x128606481408917)))) (q (q (q (w 0x1e22257c5e312e9 0x2c9225bc57b0aea 0x74c44645538baa 0x16561a5888c8b07) (w 0x13dc25f8131150d 0x16c620584288b37 0x302a306c64b1531 0x374268466381ba)) (q (w 0x144628889868ccb 0x2262254c5510951 0x784103468b8c6e 0x147e178851e840f) (w 0x18d23c4c4f509bd 0x93413147b785e2 0x225608284de8fa3 0xbc455b804d1529))) (q (q (w 0x3cc081876e809b 0x24de096893e9223 0x24fe092812d0edd 0xdda4a4c06f19ad) (w 0x73c1dc437783ce 0x14ec2c9494d859a 0x17545d6496b8932 0x261e0eb8c9c92eb)) (q (w 0x32ea4ecc3450f0d 0xfd45c149e3805e 0x7941a28c7094b7 0x2fc24480b494df) (w 0x271e2ea89c68913 0xf42543c2d714e1 0x29141bb4a5b94b6 0x33cc21d4a458936)))))) (q (q (q (w 0xbc01587889527 0xbdc13f402b897e 0xe40a74789984e 0x1ba45194ac380b6) (w 0x153400546e980d2 0x151c0054a338aba 0x2d222a3c9e30aa2 0x33c0cf4adb8aa2)) (q (w 0x38418240c98192 0x148e2918184860b 0x12722f8c4c30be1 0xcb40d340df81be) (w 0x29dc0c6432d8342 0x2bde1108b4e95e7 0x137244ac3f71129 0x40426e4b238a9a))) (q (q (w 0x2d265f48756964b 0x16403484650cdd 0x5440ca84d70036 0x1ab4343897115d2) (w 0xb1422b401b81c6 0x2c2c34d86dd1856 0x1c3c35789010d3a 0xb443fc87570e9e)) (w 0x79442d884b0afe 0x4658a6e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,8412688192242479177875),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,10920940888539839766533),(11,49183545467200383874201322732220628996),(12,9887797135016103903245),(13,8701401335782853755795872046882841),(14,972895731106521223),(18,7969952822021810364549),(21,1121514519010779269),(26,1324114368627269641),(27,544992736026787872),(35,11678179471),(38,12953493639),(40,896320791397974151),(41,4464580475937112850464),(68,16980385985),(71,2150158270771006118234128973406212),(72,9150553451591300604024),(78,4464580493531446517785),(79,257520848017045989606123896840),(81,3726625148993387438105),(85,52896666541324006669254792),(88,1585320400450224143),(94,8301827550826086908040),(96,36558191927280464109599749622318907532),(98,269902968788186869195566759980),(100,6936696433976968110220),(104,92914571714612),(105,118207835963539),(107,26296092093637178211598355),(111,17613609744133712665672854680073576454),(119,19647332235236435579551764),(137,12885614656),(141,9335034403677772824780),(144,391853301903335431),(145,36558131129543863999906498686470004744),(148,972865491113812104),(154,19647332235236435579535368),(156,13134568226422340100169),(157,13023964332519596982357),(164,12654610563498200170504),(166,1391626030229389320),(170,815247201609703581),(187,257515709381282286892631638024),(189,9150454357554480742416),(190,16979255381),(191,66499000473372251483439244),(192,8080475631340185878675),(196,968378385436033183),(197,8117535783463230546077),(198,12953534641),(199,4464580457792821968916),(200,1842030525603495980),(204,467994533489602041545992814728),(213,5760432127447098322723087904333844),(214,4612100385331193577503),(215,1711436584051941421),(216,12953469078),(218,13023730101353877544982),(219,8302025743298578620569),(221,8117283551094752051340),(222,186922681524277),(225,1387177408263856153),(228,2535558721303479567159450793091080),(234,1139516821416157343),(238,711654512695975969),(247,76472970819332340091953300),(248,725163654659670032),(249,106114684543129),(251,6641530511650326749316),(259,10330469437794794242065),(261,5571186955377132642324),(266,207993875794555023565875363844),(267,4612122914324513988628),(270,9335079439123485098071),(273,1603336997580382213),(274,1387164214124249093),(275,881501563393400291938766487556),(276,229253879308365),(282,99517413433477),(288,123709353295959),(290,2150190453584585897409895756611588),(292,1387177408263987241),(298,1878058225996537901),(299,66525352976425),(302,89464347903039054343880711),(304,972895731106496665),(310,257511174986999933356833144849),(312,4464580495730469937225),(313,1071986467646316689),(314,15637946545),(315,1436706559140151340),(318,864795044384989340),(319,12483674284),(321,96725429056282854917668884),(322,517249969057446105599272303691146228449284),(327,623989487689483388551901184148),(331,1139516821349040301),(333,9335174023512558469308),(339,4612100385331260817440),(340,732891939054826197901163962393),(342,16980025517),(344,97318054715526),(345,972894631259168916),(347,9335097462318893179061),(348,12148138134),(357,14610298719827592028177),(360,1585335794821406752),(365,102266461061265),(366,1445711009750097961),(369,106115355779217),(385,14227791956),(386,11363757328497979400217),(388,12986944727637813633041),(401,1932112966128934944),(402,4612231011163414634528),(404,12953452704),(405,563009333559468052),(406,5111711971772587458231506138464396),(409,968391031363379333),(419,11806208965891655467037),(422,11363433064927097757716),(428,9335115465172194959549),(430,139100905971886),(431,139100905914525),(440,702645111599308821),(442,16980238525),(443,11806353092076122742801),(445,1135011022027219100),(450,174826644299806),(451,1585320401255964704),(452,37783396443450692686323737),(453,54710461067571678857928765),(454,12953297049),(455,12953575596),(459,977347095474798616),(461,31435797858550565071781896),(462,12819202207),(464,1013430876934242449),(465,30527775260712291088408584),(468,12953477297),(477,106115691356337),(478,869299193365463200),(483,869298093988085920),(486,80273342496835),(488,8449581680390569533588),(489,108311694327940),(490,109411205955716),(491,116008275722372),(492,124804368744580),(495,13134644787616005333065),(497,1026930671908069381),(498,139102986444974),(501,927837191354343567),(502,11953940561512800755716),(505,8560262140434175893637),(508,8560320698774204096645),(512,139101979811997),(513,1026932878649892996),(514,574473094970082794893888102536),(519,136903425990740),(521,15053002578593220976646),(525,65289927305007554123448454),(526,117661570228358),(528,12986944717192318681097),(538,69218862422772157221511304),(540,70125630574459423940616337),(542,8043748802220925706372),(543,193528878342176),(544,17614096554156082120596519043035627536),(545,1117012568382709880),(546,125352446599209),(547,15053020595190753755202),(549,112709740839044),(550,123159665287326),(551,113809252466820),(553,14020088505352482988085),(554,120406322233476),(555,11806353092076257017881),(556,1387164214124421140),(558,14362288214),(559,193520556679200),(560,871608923411475771952847912968),(562,4361163760981762792196790018187289),(577,1139536612759666865),(580,7637744768020833730696),(581,869299193365397661),(584,14362927238),(590,14905446628855839596585),(592,7895918115861831000198),(596,8302007727800557576352),(599,1121502421430075528),(603,118211191668788),(612,97867676246166),(614,117110941851805),(615,229256563695693),(618,3394583752918306299924),(627,1540278906014392345),(628,136904500240565),(643,977365238222061640),(648,1391681010844213277),(655,139103389237429),(657,995397782834733202),(659,102265185853586),(662,123314344747336099095494722),(670,12986944719391476154397),(674,981902380337037398),(675,8302007727800624390277),(681,75264081897717705106325636),(689,9150616484390676627576),(705,36573843402994766265679903),(707,106115489988783),(714,37783396443433098956505117),(717,968391031296041094),(719,1868003),(721,27808430103909514592354336),(723,13134568225872583925796),(725,1607802660835196936),(726,9335174023513430990996),(728,99135754595081671299113028),(730,136900472766504),(749,136904567431369),(750,16711983273),(755,136903694819497),(758,1878047777884643353),(759,3579082717203525926944),(760,972894630655205523),(761,118210252030105),(763,1067478469435760772),(764,136353871233054),(765,1639370194458083372),(766,1639378441399271468),(774,16980418748),(775,1135037413527748780),(776,4612172460519162552345),(779,139103859122389),(780,16980123838),(792,15235268758),(808,1130509071734243476),(817,14647097636781151133702),(818,1531274456545533971),(819,139103523217576),(824,30527332484806378459922440),(825,10330568516987066195975),(826,1787965337157812228),(827,563000535318700052),(828,1751958533056086060),(829,12148064406),(830,1823994134176776196),(831,2150158270771006118226982751887364),(832,7785431306752970793092),(833,229252201357332),(834,231453372358724),(835,3514653),(836,3547445),(837,1116972980930379879),(838,229254349103172),(839,10330505466592283009044),(840,3318029),(841,138551283908638),(842,12953551024),(843,1026943868463816800),(844,3547409),(845,983009019136208714960300400665),(846,11806479192865621934111),(847,1585320400450560032),(848,564567156877952006079993413780),(849,25994340227052891329839108),(850,564566552341255224669725327508),(852,3449113),(854,3514649),(855,3547417),(856,990910129817288852),(857,563003284097843229),(858,3318043),(859,3416349),(860,27807507699133690547486740),(861,262470492037476332793191841836),(862,3547421),(863,1121517267924459668),(864,3547423),(865,118210922348574),(866,10810269458237556883522),(867,176478126571552),(868,1387177408666705956),(869,3285287),(870,14428954654),(872,3449129),(873,3481897),(875,3547433),(876,14429864095),(877,14352044320389790793794),(878,1783483730447679532),(879,14499618272979467206722),(880,1819512527466643500),(881,1026930677478531177),(883,12130544221903226470881691335905116169),(884,250085952787394322802864758806),(885,257506036793998641153001570312),(886,20251647521559262446026768),(887,563003285439946781),(888,11946680470),(891,207261498900500),(893,563003285439774740),(894,1585335794821242909),(896,563003285440004128),(898,13134550210373489336356),(903,3547457),(904,3219821),(905,8412674663849263308932),(906,7674638256168252850309),(907,3579028655863706583048),(909,1139536614974202025),(911,3449161),(912,3481929),(913,3514697),(915,959366236432547868),(916,14942340130748496445506),(917,14610298737421724516418),(918,106115489857681),(919,14905446628856040955950),(920,80273342496875),(921,262472305868950137102397882384),(923,981897982156013608),(924,229254349103124),(925,4612140932572992053308),(927,53199193175658590463164552),(929,3383639),(930,1026900988382969956),(931,65289669010057028514799751),(932,14429888671),(933,900800198816596040),(934,954843394345042004),(937,3514721),(938,864771401797632064),(940,3416421),(941,3449189),(942,3481957),(947,1134987379439861884),(950,66498484090639526938181777),(951,963850593599782998),(952,972865490711134341),(953,80273342496870),(956,28253823080),(957,4381532852081860014225109581742228),(958,16778772655),(961,684627416702812184),(962,1008886589873487968),(963,229256563753020),(964,106114550431894),(967,927851487757320342),(969,657604719426961424),(973,7859258841835083341957),(974,756683907134595081),(976,136904298537113),(987,137454121795765),(991,548888),(992,1387164214594281513),(1000,792726454156722311),(1004,815247201072816281),(1008,12544240884268098854917),(1009,1134992872366907445),(1016,16980287693),(1019,7969961801733610061959),(1022,7674633752569565028492),(1023,711649014467035166),(1033,16980091037),(1034,1031445275377049801),(1035,16980222140),(1036,1031442526463713481),(1037,1026930674324283433),(1038,1031441426146336915),(1039,1031448024021803144),(1040,1139529467276435661),(1041,8301958157414907936913),(1042,116010624778388),(1043,1531292599292960788),(1044,12986944727637813362705),(1045,127557242003632),(1049,8449581680390435315848),(1057,113263121064079),(1062,972895730435014803),(1070,12544240880419003080729),(1074,959366238379032733),(1081,1711473419906539573),(1082,972895731106242695),(1086,1878056573977665577),(1088,1117012568181407864),(1090,1116976830361927800),(1092,11946786966),(1094,4464580475937247166496),(1096,99517144924293),(1097,1031441424804364421),(1098,7969952822025367265413),(1100,1116972980930379896),(1102,1139540462392541341),(1108,876630),(1109,17614096554156082120614521895129235460),(1117,12544348975607361216585),(1124,32947139744644019507281964),(1130,1000352269719158943043914375200),(1134,10330559516384881221654),(1135,117108659953811),(1139,99135754491495030840434713),(1143,4706086071084070274140598082797721),(1145,2040009),(1147,1711436585125814325),(1148,154487894016032),(1149,12752167062),(1150,846776247090651269),(1151,1387155418501259289),(1152,3416445),(1153,194072191664188),(1154,16980582581),(1155,544759509646406076895413289100),(1156,16980123808),(1157,10330505479785952755729),(1158,16980476124),(1159,7969952822025367494789),(1160,7896021699202881994838),(1161,1139547059462332536),(1162,16980345020),(1163,9150310206077084893214),(1164,16711868569),(1165,23690420328),(1166,3416405),(1167,436895896656142365),(1168,1139538264443338948),(1169,8707894651363880632489),(1170,2892097),(1171,968378385436033177),(1172,2433305),(1173,3449173),(1174,1139528917520589001),(1175,16980476092),(1176,16711876809),(1177,2150158272886700134584116373004294),(1178,689132662241525788),(1179,99517144965255),(1180,8117540287063462060180),(1181,139103590645948),(1182,118760678555720),(1183,963854443031330902),(1184,117110606307475),(1185,106115624304809),(1186,968384434159108228),(1187,860287045972762772),(1188,62871558931741709610090631),(1189,2150158270771006118245676664365097),(1190,11806208974137992667153),(1191,9335025395928627650708),(1192,125907840344228),(1193,16711852233),(1194,105015844151461),(1195,3416373),(1196,139101979771037),(1197,154485410668564),(1198,2793781),(1199,3726625148993387438100),(1200,977365239832690760),(1201,29319845709414273399390228),(1202,7969952819276588228755),(1203,1585320400047513617),(1204,1585320400853147677),(1205,12987070831176427577376),(1206,1564844),(1207,2398346974700163596320),(1208,3514709),(1209,9297843613625530097688),(1210,136904567431381),(1211,136354543009912),(1212,972895730300928153),(1213,703187724824897537175839735820),(1214,1139516820409262233),(1215,563000534983155732),(1216,563003283292266521),(1217,169882935853116),(1218,4612100382582011887636),(1219,2398315440155648008200),(1220,7969952819276588228756),(1221,64987179116064012466552977),(1222,53173907054535285133682388721201586236),(1223,869298093920936096),(1224,7121298999746992775313),(1225,209460992057380),(1226,7969898751339095335045),(1227,15089828501747556081668),(1228,8560320698775009566884),(1229,8560262140434176311432),(1230,8560262144832491298952),(1231,563003283292323869),(1232,711652310518341665),(1233,7969898762884168753285),(1234,16711950489),(1235,31435650338658765257310216),(1236,900803498021822473),(1237,1139528917520195737),(1238,4612122918174146920480),(1239,12148048020),(1240,62871706505693199774892168),(1241,1711436585125765173),(1242,137454121795771),(1243,139105000005852),(1244,89464348029142593159110694),(1245,1008859096579031064),(1246,1139534965237235890),(1247,1531277205324603421),(1248,13134536690777708732457),(1249,12953321629),(1250,3579082717203660242976),(1251,1121522216464916676),(1252,2398355985748044546068),(1253,563003285909766176),(1254,136904768676053),(1255,16845750444),(1256,1585320400517603345),(1257,27808430090378922017587208),(1258,106114684543133),(1259,1531279404817883209),(1260,1878069770264780853),(1261,414377898989232148),(1262,8264843959344669401113),(1263,4612122914324849532953),(1264,3726656680787848798228),(1265,990910679572848773),(1266,3579082699059235029000),(1267,8560316177031829520541),(1268,99135643779503741924089881),(1269,8412616116498780954676),(1270,1531292599292960836),(1271,7969808679346279424133),(1272,12617949348),(1273,66497856896837421320347788),(1274,1387155418031357977),(1275,125906699329709),(1276,972895727750684820),(1277,1878047777414742041),(1278,812120101642940573180854870041),(1279,106115557138606),(1280,103915996954781),(1281,8264848494286016135264),(1282,257520848017045989606124191776),(1283,139103389237435),(1284,1261083214357930004),(1285,1139538264443338916),(1286,8782540869556344792471200375939080),(1287,2531609),(1288,1044961021591658672),(1289,103366241173637),(1290,99517749108884),(1291,71333560125763489279221905),(1292,9335097462319832858797),(1293,864776896871931929),(1294,27808430103891370167140360),(1295,1585335794820947993),(1296,37782067949077225378332692),(1297,154487558414356),(1298,99135643833552435346219033),(1299,176480005619772),(1300,563003283292291101),(1301,16980492478),(1302,70126147164368727669645445),(1303,10330505466592283009046),(1304,10330415389651463372805),(1305,995412629462950021),(1306,62870636653085369849487502),(1307,10330415389651463487507),(1308,7674624745369370738828),(1309,8449599696438547423365),(1310,89464237222577360865640473),(1311,137454121820307),(1312,96718677692073663508422681),(1313,235299515310100),(1314,240188175608732311526922518545),(1315,136904768659609),(1316,68725181423645),(1317,136904768675993),(1318,76169411045732989051043988),(1319,972895731307806868),(1320,139102986444973),(1321,113260906135695),(1322,1878069769794920477),(1323,2040037),(1324,16711950551),(1325,4706086069875033720009534223843460),(1326,68010047252095123510665352),(1327,2150128559605231334346751075393563),(1328,16711950549),(1329,963857191877664901),(1330,4612122914324044054557),(1331,109413353537668),(1332,1531279404348022804),(1333,1117010915222388856),(1334,7969961813278951940243),(1335,309514328670786163637647212552),(1336,106115557081245),(1337,12953551008),(1338,801688566722928663),(1339,1026924081684324520),(1340,13356122247),(1341,13423403142),(1342,16711950537),(1343,972869339471618183),(1344,7969808689242353901701),(1345,106114684551325),(1346,12953493664),(1347,869298643810885777),(1348,106115489857695),(1349,1121524414547656776),(1350,855781797614911641),(1351,4401797920247911455337558224027788),(1352,106114818891936),(1353,70125741290952663082532997),(1354,12953469094),(1355,109959283810345),(1356,139105000005820),(1357,8302003195060381991048),(1358,8412530547011919970436),(1359,7969952822025031950489),(1360,99135754491495030840434705),(1361,1130533264211607716),(1362,1535784654316535844),(1363,1126004372394016902),(1364,9298023808193663434908),(1365,1031423832416747653),(1366,1002763471934451529142858489922),(1367,1139548706582134934),(1368,15975173135897138167840),(1369,106114617442454),(1370,12148113558),(1371,12953493654),(1372,16980091061),(1373,5903665252851260727429),(1374,6494006103054195196039),(1375,136904768757961),(1376,12752167047),(1377,10330505465492771381255),(1378,139101174472878),(1379,15973466291),(1380,4464580475937247068192),(1381,1134992874849968189),(1382,11946680473),(1383,12148007065),(1384,93096623194273017586163732),(1385,6198808653876867432469),(1386,106114684674208),(1387,972895731307823254),(1388,53803692947423357519888519),(1389,1013428677710028960),(1390,102762421323924269040902169),(1391,3579051193653321211912),(1392,3394583733124747919368),(1393,16711868629),(1394,104465551442088),(1395,37480722203628425615786021),(1397,89464348038143194538647559),(1398,1873533183275270192),(1399,106115624304815),(1400,118210453455007),(1401,8412584595705879208104),(1402,84628017435291377369079833),(1403,3837377668280903606292),(1404,16711876777),(1405,10330559504839942021139),(1406,194069977014292),(1407,972895731307823239),(1408,1117010918913966200),(1409,9335169512215812751480),(1410,12544240884268099248148),(1411,940931148534558564588571697184),(1412,307041168527758110209454997532),(1413,114859759342597481028755488),(1414,127555160875089),(1415,2213847997219260776468),(1416,990910679573217413),(1417,3578961113414436593686),(1418,16711753881),(1419,8117540287063797440669),(1420,8117540287063193264261),(1421,8117540287063797440645),(1422,1117010918779379832),(1423,137454256013490),(1424,1387155418836803613),(1425,8080646798916378140820),(1426,8117540287063797244057),(1427,1139540462862344349),(1428,1139548158973976733),(1429,1391669466240679972),(1430,968379483134885918),(1431,208924121587772),(1432,16912449657),(1433,1139548160517480621),(1434,1607818055877165076),(1435,972895731106570390),(1436,972894631594926228),(1437,237502900961340),(1438,1585320401322909727),(1439,13134545706772720951337),(1440,186923151433795),(1441,16711983320),(1442,136904768757975),(1443,1639370194458026028),(1444,1589817402068475933),(1445,990910129817329812),(1446,37480722203628425615786028),(1447,3837377668280903565332),(1448,8560262141533687939208),(1449,8449599694788474871961),(1450,968373436022988947),(1451,32038895664264827462058000),(1452,1639378441399271473),(1453,990910679572709523),(1454,1071986467646464175),(1455,16643981399),(1456,1135025313731870844),(1457,702645111599407137),(1458,2031703),(1459,16711868617),(1460,1878056576125411401),(1461,1711436584052072507),(1462,62871706577752443885592712),(1463,118210385412126),(1464,7563957791726800871560),(1465,65287897906426778783719557),(1466,1130524467044843668),(1467,1117020815994978345),(1468,11806353092076257116189),(1469,9335083944373252595860),(1470,139101174407316),(1471,4464580457792821952520),(1472,138552894521374),(1473,70126147096801536703266948),(1475,7969898751338826875015),(1476,89464347903048400192700433),(1477,16980418780),(1478,16711852185),(1480,702617622667501589),(1481,12953370774),(1482,869299193499558033),(1483,106115557138609),(1484,959366238378950809),(1485,972895727280791687),(1486,136903493230745),(1487,136904567234713),(1488,1535774206540029981),(1489,12986944723789992796192),(1490,65289853509024612403519621),(1491,1139548160047816861),(1493,136904567349401),(1494,136904768757973),(1495,117110136406173),(1496,711647912471830561),(1497,1878069770600489028),(1498,981897982155882520),(1500,1139548159443722414),(1501,136904567357609),(1502,1585320400047562769),(1503,1013430876934627488),(1505,10469695516),(1506,16912449623),(1507,2150098845719631791801134055735300),(1508,2039977),(1509,16913186940),(1510,15089819494548301324294),(1511,123159664599136),(1512,1139534415213011140),(1513,1022438075987951764),(1514,959370086871089305),(1515,17614238560735380151456110419145769004),(1516,11275280424),(1517,977398225181523992),(1518,1121515609998917656),(1519,9150292209824074612856),(1520,106115489988768),(1521,8412679160296561352741),(1522,1008926177124515936),(1523,25691887514808089223266312),(1525,9335047910074916995096),(1526,123708749578264),(1527,1139538264443191472),(1528,15101075613),(1529,139104060407987),(1530,954848886466486293),(1532,118211661512857),(1533,125906229338245),(1534,12987070831176964382751),(1535,990909029500002437),(1537,89464348029142593159110664),(1538,118209446723737),(1539,972865490711109768),(1540,1878054376632131613),(1542,11363649245956354154516),(1543,16980222109),(1544,968391028141875336),(1545,972895727750684808),(1546,534850246823776878918754173062),(1548,136349643104280),(1549,93091014645392451370721300),(1550,15089914069593136472110),(1551,30527775292244086824968224),(1552,20771337592410081520240230993746149422),(1553,1010191111911895880212456988738),(1554,815237304728928284),(1555,106114818867350),(1556,119688268305299409180672066),(1557,14610298723676822274079),(1558,940944446718610369150523506732),(1559,99135754523020228232028167),(1560,8449599694789079015577),(1561,864790638552662040),(1562,626467786025566774630070681732),(1563,119860593524838),(1564,16980345005),(1566,8264952076524132671509),(1567,139104865394808),(1568,810733705034899477),(1569,8449568167941815607444),(1570,125906699329705),(1571,1067478469435760787),(1573,6678405983748827086872),(1574,10330505479785952739345),(1575,215427258907669953401432776724),(1577,12080308276),(1578,9150287705672744869909),(1579,80273342496855),(1580,12819341489),(1581,10201260056),(1582,8412417925680926089244),(1583,7084410015749225414812),(1584,13422485576),(1585,37782658519637950900740149),(1586,869291496783978649),(1587,15033172055),(1588,1139536614974365892),(1589,1139541561568633005),(1590,106115489988780),(1591,1139541010806177961),(1592,18135842811238431282331656),(1593,99135754568056224505733137),(1594,136904834859108),(1595,1139533865255665820),(1596,16980123837),(1597,16710942820),(1598,16980238526),(1599,10330613552982870097937),(1600,139101174227089),(1601,11275001896),(1602,869299194305069224),(1603,2072769),(1604,4464440851152645595156),(1605,118761618079830),(1606,851279296895164548),(1607,10330469431197724491796),(1608,9150287688079015387221),(1609,9150490368207477612664),(1610,1878056573507805204),(1611,12581116329975435395089),(1612,106114818867366),(1613,981897982156275784),(1616,10330415394599735599109),(1617,1139548159376588957),(1618,16980451516),(1619,702645111263600673),(1620,1337624618693206057),(1621,109959283810405),(1622,125357748330601),(1623,65894058146376852752597022),(1624,124809201172684),(1625,1265567024185417748),(1626,30528070408617470642561044),(1627,1139540462392582301),(1628,106114684526737),(1630,122105418783588687511167017),(1631,1000352269719158944143426002976),(1632,66498779238544706290983045),(1633,9335169515514951745656),(1634,15975119076206586167301),(1635,1139532216055480348),(1636,1026935627428962436),(1637,74961259836229473207877752),(1638,139101174472881),(1639,1585320401255530525),(1640,1031444175731146949),(1641,36573843402994766265679897),(1642,8265100695865148883040),(1643,62870046294216368882516103),(1644,1878104955240751145),(1645,1139531116745236676),(1646,12885893184),(1648,2213847997219260760072),(1649,900799097157197905),(1650,1026926276277772352),(1651,9150485859658302169097),(1652,900825486711398464),(1653,900803496478842904),(1654,711647910324084761),(1655,8560262142083443753095),(1656,64381978300462753186365464),(1657,119860794826885),(1658,1139528367697461300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756143,get4 s2756143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1592337cc2b076d 0x2a42dc44908a2 0x164221ec43d082a 0xafc05741b5836a) (w 0x2ba62ea89cc857f 0x2b8c5c2cc5310a5 0x2ea60348ade971f 0x21845c7856d19e9)) (q (w 0x2f062b084b6976f 0x2ea65d489190f75 0x2f0442789eb0fba 0x21443258bb916ce) (w 0x295c4308b8f19ea 0x2f244168bb710aa 0x31e440b4bb7874a 0x21845c78cf5096e))) (q (q (w 0x4e457387049773 0x64c2c58175092e 0x247435e875d0e9e 0x14e456e87410e7a) (w 0x184c1af87dd1882 0x190c42787bb0b7e 0x215c4258b671232 0x116c515885114ae)) (q (w 0x74c25b88170672 0x15fc3fc8bb91092 0x33d45db856d10aa 0x4421afc861171e) (w 0x86438244b7800e 0x2e2257c4af0eba 0xc741288a530086 0x123c30d829f151e)))) (q (q (q (w 0x19b4322864304fe 0x2b9431682f705f2 0xf241e1837b03ea 0x7d61ca82ed1972) (w 0x309c31d84eb10a5 0x184c33686450c5a 0xe5442c8a7106ce 0x14dc4818588891f)) (q (w 0x18b42478c848c37 0xea41e1448f872a 0x184c5388ae50753 0x94c1ca848f0cda) (w 0x279c34a448f90be 0xba42ee85e30ff3 0x123e42f848f105a 0x212e0fd8ad518c9))) (q (q (w 0x12ba2f3c4fd0bcd 0x2b7456f873d00aa 0x216428085c30f76 0x215c42789eb15f2) (w 0x215429f85dd0bce 0x214424787dd0ada 0x12be42f835f15c6 0x1f7452b89eb1751)) (q (w 0x107c257882d091e 0x15b442a8ae310a2 0x2d9c427448f90be 0x123e5c2885f091e) (w 0x7b454482d914e1 0x2a1c39644af93aa 0xce44e545dd9506 0x1cb631b88588bcf))))) (q (q (q (q (w 0x120a3eec4ab1421 0x18d2241c2d9158a 0xafa065c0cb0a4a 0x16c33a42bf8926) (w 0x1f4340405b80c2 0x18d617689908927 0x1a0617c81370635 0x10d603a84170869)) (q (w 0x13ba012c1050049 0x269a022c4bf008a 0x12da082c4ef080e 0x15340bf4407801a) (w 0x29605280ba82ff 0xb5c1718a7113e5 0x12de1ff86b085af 0x3082427c009120d))) (q (q (w 0x1a7422b83b90702 0x16c395485783ca 0x240e604874e90b3 0x25224eacbdb09b9) (w 0x174c31f4949895a 0x1f1c07087e893cf 0xff404a847c93d7 0x46408e8bc688fb)) (q (w 0x46408e867493e7 0xe041bf86789423 0x131626289bc9507 0x26f61c789ff13ed) (w 0x27de1788a151111 0x2a1e3e2817d0f8d 0x2a3e41b817d1071 0x2b163d481cf100d)))) (q (q (q (w 0x232a56accd10b65 0x101a56ec8bd02fa 0x18cc15984db0aba 0x136c2a684068567) (w 0x255256fc4c109be 0x3ec6784ae785ee 0x16442978bd695f3 0x24fa5c7c45f0b1a)) (q (w 0x41c57c493f8262 0x1f762eb87dc95f3 0x27f24dec3911379 0x4b43fb49fd8b96) (w 0xade2eb82b68fef 0xb5a57bc5c515ed 0xb3413642d783fe 0x35e06c80d684db))) (q (q (w 0x29123bdcb370ef5 0x3e449c4a4583ce 0x2dc15a80ae9753 0x171c47540b7817e) (w 0x170440442b5915e 0x17044714bb79016 0x3a44304bb991d6 0xbe40c048618faa)) (q (w 0x1f942e387ee8303 0x2aa613c8aa89783 0x9861ea83d704c1 0x22a5d1c4991745) (w 0x25225e3c009001a 0x3e45ad49498132 0x2f5e2ea8b4496b7 0x30da5f4c3630789)))))) (q (q (q (q (q (w 0x14142ac8bbf0ad2 0x5f445b863911d2 0x14144108599118a 0x5f445b863911d2) (w 0x66c48a4599918a 0x14142ac85990b3a 0x5f445b863911d2 0x178c5d6419b918a)) (q (w 0x66c2d68953043a 0x5f431c88b711d2 0x2d120cdc56d118a 0x25c453445598bc2) (w 0x16b64fd86a68b33 0x2a52410c5d11805 0x27ee0968a9104a2 0xc4a5dfc0a311c5))) (q (q (w 0x2fa41e58a7712aa 0x191427c8bca92ab 0x2adc0ad89fa94ef 0x2d24fdc64505e2) (w 0x12417380970086 0x943198a8097d3 0x2fde6798432804b 0xbc408180f314cd)) (q (w 0x4bc27f8b869803 0x2f1448c88cc970f 0x62a601cb3111ea 0xda414b4c098abe) (w 0x75c542886a852f 0x16643af43698382 0x150c1b48a1c8b33 0xe94560876e86d3)))) (q (q (q (w 0x1fa4500810901ee 0x241406a88cd06d2 0x8641f089af13e2 0x16842f4822110a6) (w 0x190c129841f00d2 0x50c28d85d10b52 0x16641f0841f0996 0x14cc2a0873286d3)) (q (w 0x80c1b189548a37 0x168412980011182 0x1fa4074885301aa 0xe6a2ccc86b01c6) (w 0x298c1ce83170486 0x27dc54e8a150432 0x168412982f1135e 0x1a40a183e10ba2))) (q (q (w 0xe6e06a80a310a6 0x155c2a485710a89 0x1e9c3f488050742 0x81c0e081d70396) (w 0x1a41cd836902a2 0x28c42980011182 0x2302103c6af0b42 0x214c3f4800103de)) (q (w 0x94c06a80e901c6 0x22446040e38b42 0x233405188530002 0x1d0453441ef8b42) (w 0x7bc4358369840e 0x2a12071c8cd01c6 0x1d0435781510382 0x1a41b4886b14d2))))) (q (q (q (q (w 0x275a0f7c0a310a6 0x11fc01d86751852 0x1c943a08a2513d2 0x36c0738599040e) (w 0x38c1f088c71106 0x10441ef89328077 0x39e5e6841281b7 0x127c0f082cd0dd5)) (q (w 0xf41ef86df0e6a 0x22ec23f80db01ce 0x1d043b08a2513d2 0xec10380010e4a) (w 0x214c07181ef0b32 0x231c44180690146 0xee1f085d10b42 0x279206dc1e505a1))) (q (q (w 0x1d3c16840e380d2 0xa8c23d860e81cf 0x196c3bc878a83c3 0x81e34d866e83df) (w 0xb6a151c3fd09c5 0x15b442942db85ce 0x20c60a436998a6 0x8c4cc439b8832)) (q (w 0x2e121d0c62f1706 0x269a1efc6450a02 0x2812204c4970812 0x1632209c4970816) (w 0x1194424447b8e9e 0xda442a863d091e 0xd7c32284f510a2 0xf7c3dd8bc9105a)))) (q (q (q (w 0x28e21afcc5310a6 0x4745e64369812e 0x1cac02d8151029e 0x217a1efcafb088e) (w 0xf7a1afc35f0e5a 0xf7e1c38ba30d3e 0xf7a07ec0fd16e5 0x26405d43df839a)) (q (w 0x1236246884288cb 0x123e1e28b970791 0xba41b2848315e5 0x2fec49f88fa8907) (w 0x15c62b78544893f 0xd7a2ccca8506bd 0xd941af45e993fe 0x15c62b485708cdf))) (q (q (w 0x85236fc03b1161 0x14e445f46eb802a 0xcbe197827e8e4b 0xd7a396c57b1601) (w 0x56401246518ca2 0xbc45cc402582ba 0x14dc481859282b3 0x1cce5e489fa82bb)) (q (w 0x18f428a8c6112c1 0x441a45158c8a 0x14642728bc914ae 0x85a39ac7c31146) (w 0x325c413421781d2 0x1de65a384d68ec3 0x24241bd83950779 0xbec4e18a731792))))))) (q (q (q (q (q (q (w 0x318445043bd8b32 0x292444f47bb95c6 0x3254452482d8f76 0x1e8c63f8a570d4e) (w 0x1f9410181ff1146 0x1eec44f80e9105a 0x80e1de8bc9106a 0x1eee0748cb311b9)) (q (w 0xa04121838f0639 0x1da45ac85fd1372 0x1b4c3ae86750b4e 0x2d3c37983e307ce) (w 0x45c08c811d13ea 0xf8e11080e90f76 0xf9e571821d1141 0x32043d185ad18fd))) (q (q (w 0x227c07483e31002 0x16fc453822107ce 0x295c32188a3114a 0x20d410188af0112) (w 0xef40e0887b1792 0xf8e0748a228407 0x1f0a101c8f30405 0x80e28a820311e6)) (q (w 0x298c0a080fb1539 0xf9e1788ab7009a 0x13a22d6c8f318c1 0x2b8c39a476994ae) (w 0x18f4450893d14b2 0x80c1af85ad11e6 0x144418242038a2a 0x14562a889388a23)))) (q (q (q (w 0x209a20bc4170861 0x16b63bb891d01d2 0x321239ac91d104d 0x18dc3f743a98752) (w 0x1eee31b87cc8f47 0x1f1a416c63908b9 0x3a437b48438c72 0x212631c87e88def)) (q (w 0x214602180410639 0x112a429c6370ee5 0x140c28a4855826e 0x217e31c88c48a2b) (w 0x229a46ec56d1059 0x250c1d449338c6e 0x1336266835e9273 0xcd42708c470181))) (q (q (w 0x3060d2862b0a52 0x69612780a70581 0x1f9a160cc030fa9 0x2f3a19ac5370a7e) (w 0x250c15845298262 0x4dc3c2493d8786 0x183c05c844d00f6 0x189431185d703c2)) (q (w 0x14a410749438972 0xefc30982bb1286 0x24f41b1836113fe 0x2adc0268a950372) (w 0xefe1788395150a 0x56c14783351395 0x14a60e08c0302a6 0x2e4226807b10a9))))) (q (q (q (q (w 0x188c2eb81e10c1e 0x14a410784b90c4a 0x2a9c0dc862b0a4a 0xce41788a85156e) (w 0x6341b0838f06c6 0xaec127824b06aa 0x2a541df89ff057a 0x24f454a407b85e2)) (q (w 0x1ec1ca804d06ab 0xd7c178893311ba 0xd94241869480f7 0x22aa03dc35f00f6) (w 0xcec47f436581ca 0x113620787c4877f 0x261a241ca7711b1 0x12c42ce452580d2))) (q (q (w 0x6461a481908a53 0x16763f3817d0fd1 0x2a1c45880a31141 0x219a307ca8f1186) (w 0x1a5643788690146 0x30bc4f48bcd1845 0xb241628b8e90ab 0x22ae0e9869d0772)) (q (w 0x1bd44b8853713ad 0x250e1a2887c91ff 0x25563f280a30fd9 0x1a408281170369) (w 0xa5e1ca8296820b 0x67a000c00106bd 0x1a543de45238a46 0xc0e18188b08d2b)))) (q (q (q (w 0x23dc29585f51319 0x1a2438387910cb6 0x17d61a284b512ae 0x1e461a2887d0d4d) (w 0x24c6c9570d91 0x23fc17f499993be 0x3f403583d685ff 0x13d426d40fd82ce)) (q (w 0x127422b48ff897e 0x2c51982a293af 0x24043868b068547 0x27a61a486a70d5a) (w 0x200a4fac49b02b9 0x1c724fdc17d043a 0x130459149ff96d2 0xc36186835e940b))) (q (q (w 0x289641a83e1106d 0x29ce450895f1161 0x209253bc00b07ad 0x278e58d810f13c6) (w 0x2a16435834b0fd1 0x14a236fc6df1185 0x13e443545298402 0x3c53b44f990da)) (q (w 0x2f2c27e88ae94ef 0x28c45078224950f 0x22c2112c0e500c2 0x36402d4a0f93be) (w 0x155c2944aa7829e 0x1c5616d87148a53 0x2872579c63b1071 0x20ec29b80e90f3a)))))) (q (q (q (q (q (w 0x20dc512835f03ea 0x20e4571876914b2 0xf2442381c11906 0x80c2f08395190e) (w 0x7d613a85d5107a 0x1cda1b1c36306bd 0x7d432147698aea 0x13520fac9190f72)) (q (w 0x20e226ac0eb06a2 0x7d60fa879d9906 0xc2a50eccd109b5 0x1cda185c23706c2) (w 0x15842a78b078af6 0x2c6e08089888ac3 0x2c8e0ff82ed16d9 0x2d1e2ae84f31751))) (q (q (w 0x211251bca11146d 0x2d660fa8b4f97b2 0x2c1a5b4c2f90361 0x284c1af4b078aea) (w 0x2db62b688389427 0xf125b9c8450c72 0x1a825c2c3c9199a 0x1ac425b83fd02fe)) (q (w 0x5fe0f58a330126 0x1a862bd87f10ed1 0x1da628583f511dd 0x19b2086c10d06bd) (w 0x317a477c61316ba 0x2d76325866d18d6 0x20bc4ef89190f71 0x89a5cbc83703ea)))) (q (q (q (w 0x22ec3f082278d8a 0x104c073891d0eb2 0x21044188a250b86 0x79441a8537107e) (w 0x2d9c5cb89190f72 0x7d4417845b106e 0x2bcc4238ae30b6a 0x16c51845b5907e)) (q (w 0x1ee61a2895a8d8b 0xd7a3f0c53713b1 0x2c1c41c40ff81fe 0xd7a2dac5b51906) (w 0x3f43bd484191f6 0xbd41af40fd909a 0x191c2d78a9c85eb 0x18cc27189e3104a))) (q (q (w 0x14bc4e544dd89ba 0x2cec35e81948b5f 0xdb41af46338a86 0x8ae115835e86db) (w 0xd7a187c30f06bd 0xd841af4235846a 0x41e083835e86c3 0xd7a188c31106bd)) (q (w 0x23f41af43138626 0x44617d8110904b 0x452084c10906bd 0x3dc1af411585f6) (w 0x3ce079835e81ef 0xd7a07dc0fb06bd 0x43c1af41038206 0x8c6118835e821f))))) (q (q (q (q (w 0xd7a178c2f106bd 0xd6c1af42f385e6 0x8ce119835e86b7 0xd7a11bc23706bd) (w 0xbec11d42398472 0x8fe17d823e8477 0xd7a1b7c36f06bd 0x28041af484d93e2)) (q (w 0x23f64d7835e91f7 0xd7a4adcab706bd 0x2a7c1af49af959e 0x27c650a835e93b3) (w 0xd7a500ca4d06bd 0x2ae41af435d86ba 0x28c655a835e942b 0xd7a526ca8106bd))) (q (q (w 0xbec1bd4a819556 0x2a765be835e86f7 0xd7a156c2ad06bd 0x141af418b8316) (w 0x13a6274835e800b 0xd7a487c90f06bd 0x1c9c1af486590ca 0x2a7e560835e8e4f)) (q (w 0xd7a333c66706bd 0x1d241af49a39346 0x2aae5a9835e8e93 0xd7a1ddc3bb06bd) (w 0x2e641af4ab596aa 0x2ae617d8b82956f 0xd7a199c33306bd 0x2ebc1af479b8f36)))) (q (q (q (w 0x29b6536835e9583 0xd7a4f7c9ef06bd 0xae41af47138e26 0x2b3e5fd835e8573) (w 0xd7a13ec2fb04f9 0x19ec1af4aaf955e 0x2c1e619835e8cf7 0x31025a9c2fb1879)) (q (w 0x312c1af4b5585f6 0x5560aa835e96fb 0xd7a5c1cc4506bd 0x30941af4947928e) (w 0x1f663ec835e972f 0x30d25cccc3f06bd 0x158c1af4ba985f6 0xfe61fc835e8ac7))) (q (q (w 0xd7a38dc71b06bd 0xe2c1af42b7856e 0x2416482835e8717 0x7da2a9c2fb0aa5) (w 0x2f541af41f785f6 0xcb617d832c975f 0x32323dbc7b706bd 0x24dc1af4bcd85f6)) (q (w 0x17c62f8835e926f 0xd7a4a0c94106bd 0x147c1af404d809a 0x26f64de835e8a3f) (w 0xaca430c2fb10c1 0x27dc1af42b385f6 0x2b7e17d8ade93ef 0x101a57ccaf906bd)))))))) (q (q (q (q (q (q (q (w 0x224c1af440785f6 0x2f3e604835e9127 0xd7a1d0c2fb0741 0x30041af48919122) (w 0x127e24f835e97ab 0xd7a0acc15906bd 0x24441af448f891e 0x96012835e9223)) (q (w 0xd7a52dc2fb14b5 0xf9c1af47338e66 0x278e4f1835e87cf 0xd7a58bcb1706bd) (w 0xbec3b4430b8616 0xbee17d8b5c8ed3 0x24421afc4dd06bd 0x13760b4816d00e6))) (q (q (w 0x232a245cab30915 0x2c6574ab3934a 0xd6c1884b5d801e 0x12fc50e435b85e6) (w 0x1a3c4564a1d89e2 0x64619e81908d1f 0xcf6290846d1101 0x112a5fdcb191995)) (q (w 0x2b5a600cb1901f2 0x117c39547478e8e 0x51607281450cea 0xc3a22fc17d1789) (w 0x21243f94c0981aa 0x302e36b80169093 0x30560988b691131 0x126c0e08afd0b15)))) (q (q (q (w 0x14e407582050f5e 0x82446b81fb0fe6 0x5940218b9295fb 0x342658187022a) (w 0x1fcc1ca848a822b 0x4c460a8afd022a 0x148e29181a6822b 0x122a57ec27b06ce)) (q (w 0x59400f8afd071e 0x1c00481a917be 0x263c484837a803f 0x122e1c78789063a) (w 0x5ea14ac2950651 0x24245f088f513ea 0x71c245827b052a 0x13ec46b801f0fe6))) (q (q (w 0x7e08a81310ee2 0x70414b815d11e9 0x1ebc24d81fb0fe6 0x45610488d7040a) (w 0x309c18e82bd158d 0x7c08a838f0f12 0x7e5b288cb0262 0xfc430085d70b65)) (q (w 0x57623385fa822b 0x5ee1a2865b11ee 0x2a2214ac5d71525 0x232a0eacb8503aa) (w 0x258449842979792 0x1e9a15ec8cb1142 0x1fa439181f918e6 0x29cc4e080eb0ebe))))) (q (q (q (q (w 0x295c46183e1120a 0x50c6458bdd17b6 0x172c20f8ab31182 0xa5c41c88cd057a) (w 0x2a8215ec8cb118a 0x119e24d83e113fe 0x295c10188c30b96 0x1e9c4588335118a)) (q (w 0x23040fd8205171a 0x232c14b88391566 0x56c4f88888840b 0x56e32282f102c2) (w 0x56c1a2887d08f5 0x295c45888c30a6e 0x232c102886b171a 0xa5c41c8ab31182))) (q (q (w 0x32920adc2bd0382 0x257c07587e91026 0x25843218a571186 0x232c0a1864517ba) (w 0x18820b0c2971072 0x2282102ca2b18b2 0x2e3458a88b105fe 0x2f8c4658ab31182)) (q (w 0x58446683451186 0x11c41964161852e 0x180404c82e70b76 0x295c0b042bd96e2) (w 0x86460441619196 0x233452b866685ff 0x122e4658161052e 0x24d44588bdd06bd)))) (q (q (q (w 0x50c295853f0a6e 0x232c14b8ab31182 0x232c5c688b086bf 0x1d743c6865a89f7) (w 0xc3410c83390b52 0x230c1f082f1061e 0x20e42e5835f14ae 0x13ec46588c5052e)) (q (w 0x16a60b080ff0916 0x1c122fdc16105e1 0x1c4a17fcb0505fe 0xbfc4588bdd149a) (w 0x196c3c5892b0eb6 0xd7c0ad81431186 0xa5c41c85cb02c2 0x1e9a17fc8cb118a))) (q (q (w 0x2ac416182cd016a 0x2cec3198049011a 0x3540b1891117ba 0xdf450086470636) (w 0x2b3c24f85d5127e 0xa5c41c814305fe 0xd7c32988cb02b6 0x122c1d58a8502c2)) (q (w 0x23042d487e903be 0x24fa046c5fb1566 0x22844b084dd1346 0x2360b0815b011a) (w 0x56c1e283bb0795 0x123a0b0c08d10d6 0x5842f4815b0722 0x23320b0c08d10d6)))))) (q (q (q (q (q (w 0x58427d86ef1212 0x21ac0ad8ab31182 0xe34435415b811a 0x2360ad87e9011a) (w 0x8840ae415b88ba 0x1a2413786c91366 0x5763bb89010f02 0x17a453889eb1969)) (q (w 0x58641c87c70c26 0x45c0dc86e907cd 0x18b454a83190486 0xf240e081610cda) (w 0x9d446183950786 0x2f2441c86df0c86 0x232c10187c714ae 0x21ac0b0c15b08ba))) (q (q (w 0x9be0808c4282c7 0x2074249850b1065 0xbfe2368564852f 0x29da1afc5d70ed1) (w 0xa5c1c8c46d0946 0x1a0a1ddc81d0982 0xeec1af43c586a2 0x11bc2428a7686bf)) (q (w 0xfd42ef8923086e 0x124c260862f0a16 0xd7e1af8297103a 0xa5c1af83911555) (w 0xf5214bc81d0982 0xd7e21d843100e6 0xf6421b80870aa5 0x276440e83d51132)))) (q (q (q (w 0x142c14b889507ea 0x2d9404643918bae 0x1cc21b8419173e 0xfd428585d70722) (w 0x10dc20c882c8723 0x142c1c885d700e6 0x21c5d4439187ea 0x11541ec84370aca)) (q (w 0x11b425a839107aa 0x30c444a85d706be 0x142c14b89d904de 0x2b52137c3f5103a) (w 0xa5e2b28cb10bfe 0x11b425a84a30a42 0xd7e2eb83f50862 0x1eea1c8c85b0839))) (q (q (w 0xf2e13783bb9302 0xfd44968cdb052d 0x2cc41f3c8190bae 0x20b42c287a30796) (w 0x841d083d08797 0x23421d0c3f500fe 0x10de2b6841d8c6e 0x14421e5c3cb105a)) (q (w 0x14842b289510432 0x1fcc46b856d07ce 0xf9c49887d311ea 0xf2e1e5826f0ada) (w 0xd7e1e5849106bd 0x1d408a881f0ac9 0xf445bd8a5b0c5e 0xd7c003840715be))))) (q (q (q (q (w 0xd7e2eb826f07ea 0x18bc2618a2d0221 0xfd41af84db09c6 0x3a1afc5d704de) (w 0xf5c08a807516a2 0x2d6c31784c11572 0x175c1fa84db1476 0x128c21a411586be)) (q (w 0x130c53b8ab907ae 0x105a1e5c5d707ea 0x22621f3c00f0946 0x3e44a9841790a6) (w 0x15341f383cb07a2 0x175c1af81150aba 0xe8414a43cb87ea 0xd7c08a854d0796))) (q (q (w 0x113a08ac5d707ea 0x18bc53b83e707f2 0x4344c483d1140a 0xfd408a85f10bae) (w 0x136c25a8296852b 0x112c22783d70862 0x4542f885d707aa 0x33ba14ac29507ea)) (q (w 0x243a1afc3e70956 0xa521d0c3f90c5e 0x4541d083f506be 0x148426d41158bae) (w 0x4561fa81150982 0xa5608a84f31059 0xa5e2af854b052d 0xd7e26184c114ed)))) (q (q (q (w 0x16ea027c04f00a1 0x58a028c603046e 0x2d9446543a18c72 0x142427982950797) (w 0x25b43364115822a 0xf4611b8310852b 0x23da1eac49b13a1 0xa261a283b90512)) (q (w 0x20ea1f3c55d0ed9 0x1a842da83f58ada 0xfe63ce8bd9108a 0x254c32085d50439) (w 0x15d43058736843b 0x16d4547890d0af6 0x10d61fc8637108a 0x20ec5eb86371089))) (q (q (w 0x10d641f8af3086a 0x1ae035812f02c9 0xf761ee84990851 0xc42237ca5716e5) (w 0x16d45a744858472 0x122e237883b0ca6 0x17fc1ae86130409 0x81632585d51532)) (q (w 0x123e5a7848b108e 0x20dc0ef8b490b19 0x124e5ac882f07f2 0x123c24985610fb5) (w 0x11bc41d84350a56 0x122c22f8839108e 0x2d3a21ac3f9106e 0x153c39b446f96ce))))))) (q (q (q (q (q (q (w 0x15ec409891512b2 0x211a247c5b50917 0x18fc3bb848b1766 0x289424788450dc6) (w 0x20dc2378435107a 0x170c41f448b87f2 0x123e41a8435107a 0x135a1fac48b07e9)) (q (w 0xfd43ce448b8caa 0x124e6418b6c87eb 0xfe441b891915a5 0x128e641883907ea) (w 0x1c1414683871699 0x12643ae874f0272 0x2c144b1873d123a 0x77c32984130946))) (q (q (w 0x124c41d85b50a72 0x20c441a8a25091e 0xfd43ed83f9106e 0x20f441f81f5105e) (w 0x320c41c8b67086a 0x20d4247827083eb 0x211429c8435107a 0x1f6c1fc883703ea)) (q (w 0x11bc41c41f587ea 0x124c41d81f51906 0x9762e9825c83eb 0x9c65fa8b550f89) (w 0x2c141f085c31549 0x5fe085817e851b 0xfd61788947062d 0x67a1fccb8303e9)))) (q (q (q (w 0x61401086230542 0xfc5e3808b057e 0x12ec04b8a35017e 0x7143e487b30ad2) (w 0xb6c0d481c11342 0x4e62e18138830b 0x67e19a87250fe9 0x178445086170dbd)) (q (w 0x2f240fa86430baa 0xa8631e808d0f8e 0x230c1d188130fd1 0x42f088a100d2) (w 0x18f404687c70baa 0x157c48a82a11182 0x1a430783a30fd2 0x412985e11142))) (q (q (w 0x175446182a11182 0xafe31e808d0f8e 0xcd6072805f18e1 0x7d215fc2bf0c85) (w 0xafe15f84139792 0xf9416c8a5118d9 0x31c216cc2bf10d6 0x2f240fa8be300d2)) (q (w 0xdac4f587e903b2 0x295c16c83390cde 0x230415f886b0406 0x18f404687c70542) (w 0x295c65a88c285b3 0x18f404687c713d6 0x2a7221ac20303ea 0x10d4322851909b2))))) (q (q (q (q (w 0x80c20f87e903b2 0xa8446082bf10d6 0xb6431e808d0f8e 0x295c36f42a19792) (w 0x7d4150855f086b 0x21ac10182d91792 0x18f404687c7057e 0xafe01e842a8543)) (q (w 0x7d2135c26b03e9 0x8cc0fa42d985d2 0xba620f807a8467 0x2102215c13112b5) (w 0x14e43f2446f937a 0x29b444c448f913e 0x26b2249c4ff170e 0x27bc3d744a38936))) (q (q (w 0x49c0978898896b 0x119e2e88466824f 0x582179c2f3066d 0x27b422f41618856) (w 0x10ae316830c866f 0x582261cbbb03e9 0x22f20b0c73316ca 0x1c40fa44d7889a)) (q (w 0x13662f181f480e3 0x7d226eca4902c1 0xe345e144fb8f42 0x155c0db44dd89ba) (w 0x142648c808c836f 0x142226ec63d09ba 0x103c31e84dd08be 0x21d45c944dd971a)))) (q (q (q (w 0x4be6088261025e 0x28c2133c26703e9 0x18145f245098262 0xa9617282a48a23) (w 0xea2172c6071665 0xea65288c6f071e 0x79440285731181 0x11dc2a245618396)) (q (w 0x281c13f44778a42 0x1814309859f06be 0xc5c12588fa8a43 0x26bc405454585e2) (w 0x1dc05a45658f9a 0x49415d87ff0126 0x15145468317025a 0x27c44fb88fb12da))) (q (q (w 0x2e5c3cc80ff061a 0x2aa186c2f1135e 0x1e0c0aa80930046 0x2df409988fd13e2) (w 0xbc454f8841062e 0x28cc0dd4023874e 0x8c65340ab8b02 0x79c18689a10f2a)) (q (w 0x8e0e081df03a6 0x4ce01185730f91 0x2ed40aac4b108c9 0x94415d85690ade) (w 0x6ee178831f0562 0x6ec1d282510635 0x2b620ddc7b305e2 0xdb404b884d0526)))))) (q (q (q (q (q (w 0x3a149c2f112da 0x60c2b784bb1362 0x2fa44e7827f05e6 0x10c024824f11f6) (w 0xbc40dd8293063e 0xe7c0c241838f66 0x1f4c54f8a7d12da 0x60c09f87c70c72)) (q (w 0x1ed40e281cf0f2a 0x70401187c90266 0x25c0648522830b 0x1f4a064c27b06da) (w 0x15b453141bb9086 0x33c4118bec849f 0x6145be824f0f06 0x8c3e481c10306))) (q (q (w 0x73c3ca81c50f66 0xbca0c1c1330f6a 0x10ac13f8783019e 0x151412580c9104a) (w 0x2df44a383f51082 0x8ac3e840cf8f66 0x1b418b896d05be 0x1e540c180cf049a)) (q (w 0x4cc3da81c5039e 0x2a6a067c1c105e2 0x3443f481338262 0x20120c1c7e70fd6) (w 0x201c40180d10266 0x2adc3ec8183038a 0x70417882790456 0x18ec40240d18102)))) (q (q (q (w 0xbac52980bc8267 0x2f60408785089e 0x2f40c1c1031121 0x25b45188317024a) (w 0x26bc01182f101a2 0x1ffa05ec0cf126e 0x27da068c793039e 0x3440c2c12501e6)) (q (w 0x2f449b89af0306 0x18e440740bd819e 0x15b4289880501a3 0xae433d825114fe) (w 0x144c0684183935e 0x49440287ff13de 0x1e640c18131025a 0x7040ed81c5100e))) (q (q (w 0x2f406789af0046 0x60c098813281a3 0x60e4d788070aca 0x1dba0e2c4b51131) (w 0x71431c87a713de 0x49409681310c8a 0x33c098815a838b 0x2d7c098882c83b7)) (q (w 0x73c0e2851303b6 0x70401180bd0306 0x1cfc57241c5819e 0x1dc4b68a8d062e) (w 0x1e1407f80930192 0x4940e287eb0f52 0x73c4d782f1025a 0x33c05e80d10306))))) (q (q (q (q (w 0x212203bc1c10046 0x3fc3f5856d0a26 0x9440218a7f02ca 0x34403b82b90cf6) (w 0x70401180cf017a 0x72c2b987d680ef 0x2d7205ec07703ae 0xaec2b4856f02aa)) (q (w 0xc6c2b982510562 0x2f42b98ced0382 0x32603b81cb05e2 0x3c25280a91471) (w 0x2a604b85490aae 0x25c05485270345 0x15cc4b6839f06da 0x33b40648841001a))) (q (q (w 0x2f403b81c10ae6 0x8d407b87fe8153 0xc6c5188947049a 0x2f405488410de2) (w 0x2a603b81cb05e2 0x2a440383a71081 0x2a603b81cb03ca 0x4f405ecc671181)) (q (w 0xec45040c9900e 0x2a42b980c88077 0x33e03b81e50396 0x33c2b681331015) (w 0x7940e580a90192 0x72c3e4407780ee 0x4f4054c9a1100e 0x74c3eb40c98262)))) (q (q (q (w 0x27743e440cf83be 0x2ec456240d1994e 0x4f604c8cd68267 0x44028a59100d) (w 0x2f2452b81f513f6 0x18dc405415591e6 0x5564088155101e 0x24544978c7d08ed)) (q (w 0x4288418392da 0x1834497856d0aea 0x21ea0d1c4e50af6 0x1a6c36e41c584ae) (w 0x75e0848484839f 0x9820edc5d91241 0x18ec3b7423589ee 0x95e62b876e849f))) (q (q (w 0x31fa13dc0e11969 0x148449742939966 0xe3c63c8a2b0c1a 0x1d9c227864b05ca) (w 0xb9600081f48563 0x22045ce850d0439 0x113c11a876f0c72 0x8763b3844b08aa)) (q (w 0x8d626d855f0221 0x17542f182e509be 0x326a172c9cd09ea 0x7940008c8918d2) (w 0xdc2e08c3685e7 0xbcc0fa871b0e8a 0x293c26d80d50a56 0x112c22a844f07b2))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c172889903ca 0x2f443c283d7043a 0x1d9c1e982b10eaa 0x89a01bcc570ede) (w 0x16442988497084a 0x1d643a9853d0b1a 0x2dfc3bb877f00c2 0x1c6c3a285cd0c7e)) (q (w 0xf6439882f303ea 0x112c22a844f079a 0x1e0c172889903ca 0x2f443c283d7043a) (w 0x2f3c00982b10eaa 0x13cc3a5876707a6 0x4e62b876f006e 0x1e14172809d1131))) (q (q (w 0x1e0c158875517a2 0x14ac62b876f043a 0x1d9c00980d509c2 0x1d1204ec3d307ae) (w 0x2742df85cd052e 0x1d2c00980d509c2 0x112c227803709e6 0x2f443c282e51132)) (q (w 0x8743c18c570ede 0x4e1e9876707ae 0x17fc2dc8bcd0c19 0xde1e983d903b6) (w 0x3540708cc709c1 0xd0c6638914813b 0x1e0434483010672 0xdc3a285cd0c7e)))) (q (q (q (w 0x2f443c282e51132 0xac43aa8c570ede 0x8743c18013013a 0xf4c3b383d7089e) (w 0x13cc11a8a4e806f 0x1dbc00980371936 0x1d9c1e9821d18ae 0x112c22a844f07ae)) (q (w 0x46c5b384168027 0x113c22584550026 0x17940fa40378ece 0x113c01b8c9a813b) (w 0x98201bc4550896 0x46c42988810a02 0x112c3b384550026 0x28c209411b889e))) (q (q (w 0x112c22a88531102 0x4c3a68037089e 0x154a009c11b0f06 0x4c3a2403783b6) (w 0xf644298881006e 0x112c3b3845507a6 0x43c24013889e 0x46e2958914806f)) (q (w 0xcf20edc56d0ae1 0x7e455d421d890e 0x8d60f58948844f 0x12a2130c10b0545) (w 0x12cc59142978a06 0xac61cc8aee8547 0x117a172c3990ef9 0x45415b42f385a2))))) (q (q (q (q (w 0xaa62e882a8856f 0x3262186c1ff0bb9 0x17ac464433d85e2 0xe2e1a2838a8733) (w 0x312065c0cd0195 0x13fc1cd40c58bd6 0x2ae08580aa819b 0x69a1cdc5370a35)) (q (w 0xcbc21540c18182 0x7d20d3c62d13e2 0xb840fa42df85be 0x8b611681f485c3) (w 0x7d2115c22b03e9 0x17640fa42d385a6 0xf362ef81f4865f 0x7d2175c2eb03e9))) (q (q (w 0x2040fa42d585aa 0x21604281f48103 0x7d2043c08703e9 0x1b40fa407980f2) (w 0x1d603a81f480db 0x7d2118c23103e9 0x8bc0fa424b8496 0x1fe03f81f4845f)) (q (w 0x7d2126c24d03e9 0x98c0fa426584ca 0x7d613481f484c7 0x8f2128c25304a1) (w 0x94c11d423d84a6 0x8fe129823e8477 0x22a134c25305dd 0xf6428f408b84a6)))) (q (q (q (w 0x4e3b3801307ae 0x105a129c52f0b19 0x190c44c42ef8baa 0x8ea177c2ef10a6) (w 0xa762d985b7053a 0x9aa1ebc2d903e9 0xe5449c415f82be 0x1096563831687eb)) (q (w 0x93a215c2f1175d 0x214c44c87730a02 0x93e42988990c8a 0x1d544ef85f50f09) (w 0x4c10185e109fa 0x1a2c3a5824f0f06 0x1e0c07480a308b2 0x175414e444b849e))) (q (q (w 0xf4c22587450d16 0x17b214ec77307b2 0x3a41f081390916 0x10ba1e9c759123a) (w 0x1d7402a8139161a 0x1c7410c873d04d6 0xf841e9828d160a 0x1d5416c82030b86)) (q (w 0x3a400989df0a6e 0x1dcc26c824f0f06 0x4c5a287848027 0xa7426c82ef0e8a) (w 0x1d32009c8531132 0xa12009c01315c6 0xaa441086c90072 0xe60348221147a)))))) (q (q (q (q (q (w 0x149209cc013082d 0x4e412b42858442 0x5060dc81408273 0xda12bc4131131) (w 0x93c3c1876f14b2 0xbbc12b8c570272 0x93e42980379132 0x297212bc1e500a5)) (q (w 0x934127429d8a06 0x19341b58ca285df 0x1f3426e887087b3 0xb8416a827e882f) (w 0x17415f825a85ab 0x114a15fc71d0d9e 0x9344bc442f8a6e 0x4c40b58bdf0832))) (q (q (w 0x2fea225c08709fe 0x157c279894f003a 0x42c270444f897e 0x16ea229c4bf07fa) (w 0x29222ac60107f6 0xfc05d40a585ae 0x8404540bf817e 0x5b4096824e8043)) (q (w 0x1c412742d7980e 0x3c412742d785ae 0x11964fc87710fee 0x4ba23bc13103f6) (w 0x4fc18e448580e2 0x2cdc3c7448b849a 0x93a252c4bf15ae 0x28cc58c44a981ea)))) (q (q (q (w 0xc641d282508963 0x93c17c84b58d02 0x5ac03e808700e6 0x15ec46040738262) (w 0x1f42ba8be480fb 0x12fc59c407d9182 0x1f24460807d0202 0x1364324407d9166)) (q (w 0x33444678af70977 0x35408684db07b6 0x15ec5f28b390aba 0x137625f857511a2) (w 0x235a26fcb43119d 0xfec27144dd89ba 0x4c425244e18aba 0x5a40408212894b))) (q (q (w 0x12cc05c416982d6 0xb7e10982df0136 0x122c025816d12da 0x2f940b48cd500e2) (w 0x4c42ba857b15ae 0x11d405c41698756 0xbac0fa843b14a6 0x84c2568449013a)) (q (w 0x112653d8ad682db 0x4ba1ffc3ff149d 0x4be25f80071736 0x121600384bf0909) (w 0x30140fa82f705a9 0xfc42eb899a8a1b 0x88459a89c087e3 0x40c11883128a23))))) (q (q (q (q (w 0x299c57f80368a37 0x43c01588fc8a3f 0x4f6259813c8057 0x148625f80450835) (w 0x12d2022c0410089 0xda225ac2f9026e 0x228a0dfc39d037e 0x1364523439d822a)) (q (w 0xc6c57381f48a47 0x92c13f41f5863a 0x22244b682f7063a 0x14c611988fc8a4b) (w 0x2da20b2c08102c9 0x7d41334125824a 0xc5c62c82648a7b 0x5360a683068a8b))) (q (q (w 0x234434b85c70739 0x152616c897c873b 0xe54178804d06a9 0x17a4125833c86ab) (w 0x11b4477433d86c2 0x181440b865f06ba 0x31e466e43618c96 0x18dc46d45538c1a)) (q (w 0x15961ca86348aaf 0xf5a245c3950915 0x1d603a809d049a 0xf5e2ba84eb051d) (w 0x6c431682e504a1 0x6c61ca85f30262 0x1096309824b0849 0x15c65dc81150569)))) (q (q (q (w 0x302158c37b0561 0x2ddc16a40298052 0x8ea060c61f0c46 0xb84313437b805e) (w 0x16ea2d4c32f0c06 0x3344300832f0466 0x22fc5df87d48b6b 0x3c005824e8b6f)) (q (w 0x159c56d800b8022 0x2a007c4f10ad6 0x462b58567036e 0xa5c2b4856f0015) (w 0x7d411682ee836f 0x8b6115884c83eb 0x4c415c8a3106ba 0xbc452682d6852f))) (q (q (w 0x19ec08182ee8573 0xc3a16bc18513ee 0x217446d42ef8462 0x18dc45388b70f9a) (w 0x1f341ef880a89e3 0x15a644788a7116e 0x220c45083df1161 0x93409f867a8bb3)) (q (w 0x8b61b7822c8bbb 0xdbe18c843f17e5 0xdf444683390cc1 0x4c4292860706de) (w 0x192c31f877f0ea6 0xd14380436f905a 0xdbe1b785df9662 0xab414b8a150305))))))) (q (q (q (q (q (q (w 0x60c1688c028307 0x18fc3bf875306de 0x153c5ae42978c72 0x14940678c0f1872) (w 0x74c2bd81310afe 0x20140408128855b 0x18f415685170f4e 0x4a60e981e70382)) (q (w 0x2e02156c5370f0d 0x18fc41687770fc2 0xa5c0e981290046 0x25a2011c1430c72) (w 0x204c14bcbc11692 0x32b40be81830c1a 0x55c0a982b88307 0x54e29882d7030a))) (q (q (w 0x229c3c584230d09 0xd1431b865b135a 0x54c0c182b50a6e 0x5f40944157995a) (w 0x1eb409881648253 0x19dc31b882d01aa 0x79c09482b50a6e 0x32b40a981570382)) (q (w 0x160400540238046 0x55e43988f08253 0x18dc2788ba70fdd 0x192c2bd85750016) (w 0x59631f8777123a 0x303c094c5790251 0x17642ce8183900a 0x18e445481650f8e)))) (q (q (q (w 0x1dfc3a987810d5e 0x1e043448b210c7e 0x2a0b2c0230c7e 0xae62bd857506c2) (w 0x2a20b2c165105a 0x8c41685df0afe 0x18dc2b442d782ca 0x22a43c086af0e92)) (q (w 0x18fc3bf87530c72 0x108e1ed8bb286df 0xdbc3e380db1795 0x1dfc3a9816505ae) (w 0x36e01186390c7e 0x15ec0058ba7052d 0x1eea0b2ccad0c96 0x15d40b2429793be))) (q (q (w 0x23142e388a082cb 0xa5c15a845f02ca 0xaac193839882cb 0xee40c9828708d2) (w 0x1c3c35e897b0766 0x23ec59d832b1782 0x14c419c824b01aa 0x1dc17883f90a8a)) (q (w 0x32b41198cab0b7e 0x59415c82b50a6e 0x8e01180db105a 0x8c06dc637116d) (w 0xe0a011c41d19ba 0x1814005416584ee 0x20b42b6802284ef 0xa1e2bf88068047))))) (q (q (q (q (w 0xad631b8c8711d5 0x7d413542d78046 0x71c53243278a4a 0x7cc0b0880b0fde) (w 0x8c31b82d91096 0x1f520f9c41d05ae 0x109453842d7990e 0x1ecc1b7c39507ea)) (q (w 0xfd419c82168707 0xd521d9c6370f9a 0x7cc15a83b3067a 0xe0a011c41d0046) (w 0x8a0f9c2d71492 0x8e41680db0ada 0x3c421e86d902d9 0x8bc0fa840505f2))) (q (q (w 0x15d404e82e102be 0x4c460980730a4a 0x3c601184ff010e 0x15ec0afc5750015) (w 0x23ac3f7816d981e 0x18dc15acb2103eb 0x18dc4df81f485af 0x277c16b86f512e2)) (q (w 0x3c420e8cdd0f76 0x3c641680db0ada 0xb5e00582f10989 0x15ec15b83610b3e) (w 0x1cc5ea840486ab 0x54e04384ff02a6 0xd5403b832511d5 0x3c4011863711a2)))) (q (q (q (w 0xc962b6882d19ba 0xfe42a2824b11f5 0xece17883cd0466 0x1eea192c3251059) (w 0x8c19285bf02a6 0x4ec5fe415381e2 0x2ee429b863711b6 0x1d241d98bb70d2e)) (q (w 0x8c078832506aa 0x2de40d58c8e8277 0x2cec38786af0d7a 0x2b2c1b8880b0a6e) (w 0x2cc431b88d10fde 0x50c09d80d10e92 0x8c078815306aa 0x286c06a86fa81a3))) (q (q (w 0x21e467283b30a62 0x54c1aa80d110da 0x15b419280f10046 0xadc2e088c281a3) (w 0x20b2078c17d10be 0x77c66740d181a2 0xc5462c82628277 0x34606880da82a7)) (q (w 0xb6441587dd02bd 0x4c4193417d813a 0x7cc092c087024a 0xeac1d082d9013a) (w 0x189a0d5c0d10046 0x12e404280b903c2 0x15fc0be80af041e 0x20b404e82d91056)))))) (q (q (q (q (q (w 0x31e453881ab0286 0x1d41fa84250792 0x34416c8023072a 0x34417480db11ba) (w 0x32f444640238046 0x91c12e40759592 0x6a40548206810b 0x5f60fc876c81a3)) (q (w 0x1d20d5c6630601 0x19d433e82831856 0x47402f870f0d12 0x63c5bf87810232) (w 0x1ef202fc1cd0c7e 0x2da0f0cb6f039a 0xdb41e841f38116 0x283402c8674840f))) (q (q (w 0x115c02f8c2b01b2 0x1abc0f28ca10e1e 0x95c1a0863f0f02 0xb8c55e813880b3) (w 0x17e0b08099044e 0x1ca2113c3951729 0x91e1c38ba30d3e 0x134c22c853507d9)) (q (w 0x1a2400180dd0cca 0xe3bb891d0f02 0x23aa12eca970045 0x98e31b8b9102da) (w 0x7d2171c4450045 0x7d646888c5123e 0xd4a174c45f0c6e 0x74c3a9805312d2)))) (q (q (q (w 0xc5631f841d0efe 0x3c612e835501e1 0x1be417482c1062a 0xdfc22f88a91506) (w 0x10740e9805285d3 0x23440e9896e862b 0xd0410d83150b92 0xce408d43158046)) (q (w 0x74c3a980530b1a 0x3c431f841d0efe 0x3c617483150582 0x1643bb891d0379) (w 0x166011841d0c7e 0x22a402c85c903e9 0x2d0202cc02308be 0x34458488870a72))) (q (q (w 0x1ddc48e86af0286 0x72c3c0870f0772 0xc7c0eb8b608237 0x18345e587f505e2) (w 0x23040d188d883af 0x96412181d70002 0xce408d83470516 0x1e0438786d70772)) (q (w 0x8c22f88a90c7e 0x23aa08dc0590396 0x97417181a3856e 0x3c402c811b0b92) (w 0xdf4011837f0702 0x15fc0b687d680b3 0x60c3f440f19702 0x14a078c0f11796))))) (q (q (q (q (w 0x46e1a1841d03be 0x23140c1c57f1015 0x75e22f80230b92 0x117c0eb811b01e1) (w 0xce463b411b80b2 0x14e40ef81870bde 0x117c4dd80f10582 0xce43068b3083eb)) (q (w 0x8c22f800104ae 0xa2e14388c084af 0x95c2e481a304b9 0x46c0fa828b0002) (w 0x16622f802300b2 0x46e598861919b9 0x1724171855311d5 0x5b43f641a38046))) (q (q (w 0xdf402c811a83eb 0x280c4c588a280b3 0x30aa042c031010a 0x21446841ab8356) (w 0x1fac09882490356 0x7040e980a90266 0x1a2448e83b9037a 0x1e043bb870f0dae)) (q (w 0xd140118a490c7e 0x139445481a900b2 0x74c29b82a6810b 0x172446841ab868a) (w 0x16401181ab010a 0x21602c81ab017a 0x6ae1a2853703dd 0x20020f7c345054d)))) (q (q (q (w 0x1ed40e081331316 0x6ac2e980c90afe 0x25fc06a89df010a 0x8c29b81ef068a) (w 0x8644c940c980b2 0x20c09482bd0cb6 0x1fa440288a11186 0xeac32987a70f8e)) (q (w 0x18e44ef8537068a 0x6ac2df85d30b9e 0x7bc0e081e70192 0x292429b897f01aa) (w 0x21402c83450046 0x2f404282870193 0x1d4c5fe40858192 0x1112064c63f0efe))) (q (q (w 0x13942e487cd093e 0x1d5c5fe41338046 0xd24615869b0d5e 0x1724099888f054e) (w 0x8c1be81d30192 0x6ae27288a90a6e 0x1d4c0f7c0770b19 0x21429b863f0efe)) (q (w 0x17240c1425780b2 0x8c0d582570307 0x23120d5c059010a 0x32631c80c90b92) (w 0xe2440289af0f8d 0x32601180c90c72 0x32401185c910bd 0x107404280590356)))))))) (q (q (q (q (q (q (q (w 0x1f341c687ee810b 0xab43bb40c990e2 0x96417e88268357 0xd3c19f8165055e) (w 0x24743c086d70356 0x1bea0b2c63f0eee 0x172406480e9039a 0x22a40118a4902ca)) (q (w 0x7042f3416589ca 0x95e0e682d08357 0x2a5449e81ab0b31 0x21020d5c2f1009a) (w 0x6ac3de82598262 0x18fc3bf875304ae 0x1ec43842578a6e 0x59412b85c90ba6))) (q (q (w 0xd20b2c37d0046 0x8844dc825f055e 0x3a41a78778806b 0xd406482170c22) (w 0x1ddc36b891d0c6e 0x1c4429b863f0f02 0xe1438186cb0dfe 0x8c524808502ca)) (q (w 0x594011818300b2 0x337201ac059010a 0xdf401a81658356 0xe8402c8537010a) (w 0xe6201ac41d010a 0x30b45d9405988c6 0xcaa042c5371202 0xd20c1c5370ef2)))) (q (q (q (w 0xd631c845d0ada 0x217a12ec56d02c5 0x97e01185c90ada 0x77c143c1d301e1) (w 0x1da145c41d076e 0xec414582a7868a 0x1e04387828b876e 0xab631c80350c7e)) (q (w 0x18fc31b85ad0191 0xab466e42af9492 0xaf631b80c8856f 0x107429b82af0355) (w 0xab6156811b056e 0x1a4c2bf816d019d 0x1c3c1db841d03a6 0xab401a863f0f02))) (q (q (w 0xade1ca8cdc855f 0xec2157c2ad055e 0x1e0438783b7054e 0x9cc3cf42a78c7e) (w 0x2dbc4b681d10c12 0x15d42bd800b0cd6 0x16242c68495072a 0x107429b891b04e7)) (q (w 0xab401a82af054e 0x1c3c1458162854f 0xd4153863f0f02 0xadc08d428b8c72) (w 0xa9e2b6828a8237 0x56c3e385611591 0x97431c8035054e 0x2bb20adc28b0c72))))) (q (q (q (q (w 0x272212ec7e1068a 0x98c0e9860d0672 0xd412e81d711d6 0x56c2e488d1088a) (w 0xc8c38641d78046 0xae403b845711d6 0x234401a81d70266 0x4ce011815b0b92)) (q (w 0x23aa0ebc25d0569 0x75c1aa80510846 0x74c1db870712ae 0x111454b88d11016) (w 0x56c2e485bf006a 0x4cc1d3896d0046 0x1d843d64035905a 0x3a410b83390c6a))) (q (q (w 0x68c52487ef0192 0x2344438839500f6 0x14601185d30b92 0x56a01ac15b006a) (w 0x2e2a01ac03504be 0x91c3704133887e 0x33c099415b86fe 0x1d2099c16d0afe)) (q (w 0x1d4c31c88a9048e 0x1ddc48e81bd0efe 0x10e203ac0230c7e 0x2cc2066c131019a) (w 0x1dfc3a9841d0266 0x2dac02c41338c7e 0x240429b842f1766 0xb2416285a1083a)))) (q (q (q (w 0xd4099863f0eee 0x2c40d940598046 0x1dfc3a987810d82 0x16415c8b308163) (w 0x2141d7858c8267 0x14dc5b586790eca 0x1a740e741a39202 0x1f242bf88070367)) (q (w 0x1c3c31c849f039f 0x68c44387810d5e 0x18fc3bb877f0ea6 0x8c2d082c50592) (w 0x285a0ebc077006a 0x180c11b87eb0672 0xdf44b68595111a 0x68c3d4807703ae))) (q (q (w 0x1dfc3a980590266 0xb14164863f0eee 0xd41618023059a 0x1662d086391152) (w 0x96a099c33f0cb5 0x198c064824500ae 0x21407480ed05fa 0x19e45ab87650306)) (q (w 0x1e0436b8a490dba 0x6bc48e8665037a 0x1ddc4808133006a 0x15e29b80230c7e) (w 0x21c2042c5370cb5 0x18dc3d687ef1322 0x15c16380850672 0x18e445480350586)))))) (q (q (q (q (q (w 0x18fc3bb89011492 0x59402bc2b70046 0x16408d85370b42 0x18fc3bf875304e6) (w 0x107402c811b0a6e 0x2160fa88e280b3 0x1ca429682290b25 0x1ddc1c381790162)) (q (w 0x3c435a877f0ea6 0x2c8414380750006 0xcec1d6891d037a 0x1f0460e87190e5e) (w 0x18fc3bb87810d12 0x22a401a8023058a 0x1a2459080850c72 0xb5a001c63f0f02))) (q (q (w 0x4160857b06c2 0x18e4011841d0006 0x7ba001c0590b3e 0x1d4c3bb85370fc2) (w 0x233a03ac63f0efe 0x9640e740b19286 0x1abc38782c9058a 0x8c443863f0f02)) (q (w 0x942064c077006a 0x3fc0fc867b00d6 0x1fac0d987c90262 0xe9c1d28595100e) (w 0x2c403b80c906fa 0xc03a88870f52 0x1e043bb870f0d5e 0xb3416282c90c7e)))) (q (q (q (w 0x18e445480350046 0x1bdc15e400380b2 0x292402b863f0442 0x6ac58340578046) (w 0x1d4c139853704ae 0x15c000863f0efe 0x107431c80230a6e 0x20b402c80030236)) (q (w 0xa5c06687ee8007 0xe6432b40579492 0x16648084cf16d6 0x162035c07701cd) (w 0x15c03540598a6e 0x2fbc4758059105a 0xb1416487ad0972 0x2a5c02888d1059a))) (q (q (w 0x16fc2e485cf088a 0xd416180230006 0x14a40ed40038ada 0x36c001882c8047) (w 0xd61bf8b8e8007 0x28bc34f896b0cfd 0x73412987810d5e 0x1a4662877f0ea6)) (q (w 0x72028c1cd0f02 0x15e1ca81b117f2 0x129202cc0650dcd 0x1c9c4fb406589ee) (w 0x1d62a5800a80d7 0x3263bf87530df9 0x10f2066c3fd16e9 0x12c42ba894512ca))))) (q (q (q (q (w 0x1fba06dc57b09e6 0x39e06d898118ba 0x63c12780d505dd 0x17741788117026e) (w 0x46e03c80b881e3 0x5963de80c90f65 0x6420bcc3bb0f45 0x127402983b70702)) (q (w 0x1a7434f84470e52 0x1e0438785d304a6 0x279c3bf875312d6 0x6463f880028307) (w 0x2a0bec10102f9 0x6462bd85750322 0x2cc20d1ccd10d61 0x1fc400541918322))) (q (q (w 0x6be0fc8b708357 0x24043a98289171d 0x1dfc1c0837f0e1e 0x18fc2c187810eee) (w 0x13dc59241b1868a 0x2c2ae84bf0f76 0x6ce001857b0aea 0x1ef467580a90361)) (q (w 0x28a43ef41bd8b36 0x1c428641cf8362 0x75e12685bf19d6 0x70427b80711825) (w 0x75c31f81cf02ca 0x22a40c8841f0006 0x6f40d987bf09ca 0x107c2bf856d0006)))) (q (q (q (w 0x1efc27288a90322 0x75c067888c80e3 0x1942cd837d0366 0x1c45b787b5068a) (w 0x64420f857f0006 0xa241c086ec80cb 0x6c42c180530d3a 0x24043c0870f068a)) (q (w 0x1102038c63f0eee 0x16442d782ab092e 0x2a466980530512 0x15b43668b6f068a) (w 0x15d4005845b0afe 0x139445481910af6 0x24043c0870f0286 0x1dfc3a989670eee))) (q (q (w 0x5120b2c0650c7e 0x5440a780d9023a 0x28dc02d4145839a 0x218c395814500c2) (w 0x259c34f825300e2 0x1e043bf86af0ea6 0x5ea038c1cd0c7e 0x1ab4480870d0512)) (q (w 0x1b6c0a287650d4e 0x17342c8869f084e 0x5160e683450b5e 0xa2447b83810731) (w 0x1c3c4808a410d3a 0x5140e687570e9e 0x171c4478ce90b9a 0x107c005845b00e2))))))) (q (q (q (q (q (w 0x5942e3880a80e3 0x15d42bf806500e2 0x139445481910af6 0x13dc03e816880cb) (w 0xc26584e50f92 0x2842038c57f0ada 0xb3c626890b01ca 0xa246158a830dca)) (q (w 0x1c3c35789010772 0x22343c087770702 0xe740e583450c7e 0x221c403886d00e2) (w 0x15fc2b6800300ca 0x19627288a90322 0x1e8a038ca290705 0x70453880711302))) (q (q (w 0xca41e18437084a 0x122c1ca82d90b36 0x64420f800300ca 0x13dc0838b3880cb) (w 0x43c1274071897e 0x21042128137034e 0x17742cf87b70cd2 0x15d400584bf0b6a)) (q (w 0x19600180650af6 0x2ce203ec1e503c1 0x256c02684eb15f2 0x15ec2ba800b097e) (w 0x4341b183e6828b 0x21ba0b2c7950f66 0x5f40d1833910fa 0x60c0e7879f0202)))) (q (q (q (w 0x163429585910936 0x24040ab877f0ea6 0x1942e9863f0eee 0x15ec2ba800b0fe2) (w 0x127402941698006 0x5a43de417d868a 0x1d940ae817d0ff6 0x15fc0ab86db0e52)) (q (w 0x15d400587f108b6 0x24043df80030af6 0x14bc2c884970eee 0x18fc3bf87530b1a) (w 0x55e0c880650ba6 0x89a0aec1011671 0x5743cb816985da 0x2c00184bf09ee))) (q (q (w 0x126c514857b0aea 0x18fc3bf87530b22 0xb920bec0650ba6 0x2bc0458021019a) (w 0x264066c0bb017e 0x1e5417682a303fe 0x14ac0ab817d0f66 0x163451484950936)) (q (w 0x2c2bf80030b22 0x1d4c20f857b0aea 0x1942e9863f0efe 0xfac1b441578322) (w 0x404196890704f2 0x1f7c25980990aba 0x2ef40e381d30f3e 0x20220bec1c10016))))) (q (w 0x21f42ae81010346 0x5f45b78345019e 0x2a43de417d8016 0x5a40ee417d82fa) (w 0xc25f84f702ba 0x15ec2ba800b0afe 0x2d3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(1,1736825),(2,8412688192242478899252),(5,14631420108),(7,123709488275616),(8,1013428126611644569),(9,9187446902900583858229),(10,10920940888539839766533),(11,49183545467200383874201322732220628996),(12,9887797135016103903245),(13,8701401335782853755795872046882841),(14,972895731106521223),(15,614076595801589187452196003871),(16,7379382258549992243241),(17,1013428673951440982),(18,7859002109165579575348),(20,2799066147986894791331911963036175998576132229),(21,1121514519010517044),(26,3925101313739088660782903041346037108388921375),(27,80273342496888),(28,284377895766299539827196684444626906325016880376594436),(29,64684910501922991736430617),(34,972895731307323527),(35,11678179471),(38,12953116724),(39,109414159106183),(40,62642404865037224442543075635033792537),(41,4464580475937112850464),(43,7969961824276282810409),(44,1480779323962796200058800211902473),(45,14647043593583743614985),(47,34065382357606147186347503620960960657),(50,118205620756520),(53,959349192995012636),(54,79723788034088),(56,968391031631585332),(57,972895730502148244),(58,1139532216055480524),(59,4362502177),(60,79723788017704),(61,106110992842804),(62,7932964726392955871257),(63,110510113595432),(64,84122371432488),(66,1026938920862777372),(67,110511187370024),(68,16980385985),(69,7379382251952721133609),(70,117658012811350),(71,2150158270771006118234128973406212),(72,9150553451591300604024),(78,15638011944),(79,257520848017045989606123896840),(81,3726625148993387438105),(82,4462645154196284682130860201312391),(84,1008893188150665249),(85,7859029134062818263173),(88,1032510909800429530885048934441),(91,515045321926098099812703469702),(94,15034138720),(95,7674638256168252833927),(96,74962182529260964923637946),(98,32946918338680239438708780),(100,1697925785505505309),(101,124259512000659),(102,1348755480486361495425955085781889491092503350130703933481),(103,711654509541597217),(104,29233155155864110894540176063082547909818365239321),(105,118207835963539),(107,3209972179399069605907),(109,968391031363526813),(111,17613609744133712665672854680073576454),(113,29319845655349634978226196),(115,310373245954933555914952211803306226786329),(119,19647332235236435579551764),(120,532359858306984439246913536025),(121,84122639949876),(123,86321663205428),(125,117107988783156),(126,4381532849057848171075122897256593),(127,86321931657268),(129,84122639835188),(130,35893517124223765827742313507539124249),(131,117108257234996),(132,86321663090740),(134,117108525670452),(135,117107988668468),(136,5756068780064155664437),(137,12885614656),(138,15369674953),(141,62870636526974683537514536),(144,391853301903335431),(145,36558131129543863999906498686470004744),(146,70125630542929827026116648),(147,9150553418602596302968),(148,1671327),(151,7969961830873352577159),(153,1711436584052023349),(154,19647332235236435579535368),(156,80273342496821),(157,1585320401255800861),(158,61963351929511994406797447),(160,7895931626660713087110),(162,968391030825451544),(164,12654610563498200170504),(166,18135842811234582790307848),(169,7047507506656709771304),(170,711636914335367193),(171,64984227353241455438331928),(172,117108995465268),(173,3925075450783577785286405647814001984174030879),(174,7969952822025635733657),(175,14430093516),(176,12953264180),(177,14362001472),(178,4320660859330487245298650442825744),(180,7932969230543950192673),(182,16980304029),(187,257515709381282286892631638024),(188,5756068766868338122805),(189,114861382656080365515874348),(190,171561527964145720595642103380918725164508306421745715684890124312),(191,532378599793567362925697572997),(192,986374640124461203),(193,20771641868173959839391464044267569183),(194,10268860468),(196,968378385436033183),(197,8117535783463230349364),(198,12953534641),(199,4464580457792821968916),(200,14429421689),(204,467994533489602041545992814728),(205,139103321694310),(207,1135023664799686749),(209,69219120722232883017269396),(210,8781505959783715446919),(213,139102852391118),(214,4612100385331193577503),(215,7563957790077264994440),(218,29319402933491865948987414),(219,123709353959584),(221,136353804386328),(223,7674705810163603054737),(225,1387177408263856153),(226,109959283499049),(228,2535558721303479567159450793091080),(234,139101174235295),(238,711654512695975969),(248,725163654659670032),(249,283149160955990372486338690967632228679721),(251,5756068781163868618805),(257,16711688264),(258,139104932896820),(259,8449410521610939695156),(261,5571186955377132642324),(266,207993875794555023565875363844),(267,4612122914324513988633),(270,136354274615416),(273,1603336997580382213),(274,3726571094801333297157),(276,229253879308365),(277,95118829191208),(278,139099831173160),(279,125905692565544),(280,90718635196456),(281,125905154768936),(282,7564070381167729320071),(283,125905692565556),(284,125905155432500),(285,774709854475821097),(286,1026915284114505769),(287,1026911433608568873),(288,123709353295959),(290,2150190453584585897409895756611588),(291,1002837821204430749560088313888),(292,1387177408263987241),(293,11745419304),(294,11208286248),(295,9798992004),(296,95668719894569),(297,1585335794821455904),(298,1878058225996537901),(300,118210251923508),(304,8043753310768690602117),(306,1044931881714614312),(307,1044926384022028328),(308,7084346957107567919145),(309,1044931881580167208),(310,31434469571377318393446417),(311,125908377215129),(312,954848893110493205),(314,15637946545),(315,139104127500494),(317,30528070408617470642593817),(318,864795044049289269),(319,12483674284),(321,96725429056282854917668884),(322,30528070462667263844786201),(326,31133566511757490439618580),(327,623989487689483388551901184148),(329,30528955852333008231235601),(330,16779165868),(333,9335174023512558469308),(334,68009936571630681253355656),(336,139104932773974),(337,923344037020311688),(338,8707732500884695056524),(340,89464237222577361268318233),(344,1135013220714774581),(345,534854479835226631924347887669),(348,16980303924),(351,125732122491488924701327367),(352,16912449560),(357,14610298719827592028177),(361,106114751782952),(362,12483698728),(364,12953460776),(365,12483698833),(366,1445711009750097961),(367,37222542251367660101591111394470723624),(368,11879686184),(370,16778797231),(373,11879456808),(376,1466420),(377,1585320400987529248),(378,12013690932),(381,76473339677658669340917813),(383,9298167940976811319452),(385,14363033684),(386,11363757328497979400217),(388,12986944727637813633041),(389,1031430429486719028),(390,12953297041),(391,97867541938228),(392,846774597487591476),(393,103365100077108),(404,12953452704),(406,5111711971772292256281481385705525),(407,15638241320),(409,968391031362986036),(410,18135842833758628912242693),(411,1531277205459083332),(414,106115556081704),(419,11806208965891655467037),(422,11363433064927097757716),(428,9335115465172194959549),(429,842263300809064500),(430,139100905914420),(431,117112150016204),(434,2150158270771006118239077379776518),(439,12953296936),(442,16980238525),(443,11806353092076122742801),(445,887303695665373225),(453,6567730009708702474301),(454,12953297049),(455,12953575596),(456,76170591772479838634606726),(459,977347095474798616),(460,4021840609816753848364),(461,309517049787042104611669819408),(464,14362288192),(465,30527775260712291088408584),(468,1139541012618158268),(478,16711688352),(479,11363577191111498047513),(482,1878069767647240212),(483,869298093988085920),(485,16644751480),(489,1032479775496354295908254785561),(490,1585320400047841297),(491,623989487578789411657870401684),(492,139102919336093),(494,99135754568062822179741766),(495,7140101458947501073167453675315225),(497,1265562078530674713),(498,139102986444974),(504,1031443075682607240),(505,8560262140434175893637),(506,1581244),(508,125906698272808),(511,8449581681490282053765),(512,139101979811997),(513,1026932878649892996),(515,702645114753835061),(516,31435650370187261385113608),(519,136903425990740),(521,2039848),(523,136896043286552),(525,65289927305007554123448454),(526,15033376864),(528,12986944717192318681097),(533,117110606078004),(538,75263528432284618715373593),(542,981902929958609095),(545,1117012568382709880),(546,125352446599209),(547,15053020595190753755202),(548,7969961830873822314630),(549,74961333821368550971867176),(550,136903425425432),(551,76473708644076886600949880),(553,8117535783463834329221),(554,1044961021927202980),(555,11806353092076257017881),(559,8322211925),(560,871608923411475771952847912968),(562,7969961801733878522006),(563,30528956027997586175893521),(567,125907034619956),(571,972895729965310105),(573,228704928890912),(574,71334740884036637108084869),(577,138555176222816),(578,65289927318514504312086568),(580,7637744768020833730696),(581,118210453102632),(582,13423403151),(583,7822320292946741272648),(584,14362927238),(585,614083246664664680361223979060),(590,14905446628855839596585),(592,7895918115861831000198),(593,37782510945678763281874961),(596,959350843269759108),(599,12953313437),(600,7969952819826344042629),(602,118207366086697),(603,8449599695888791535749),(605,16711876648),(609,136904567357480),(612,97867676246166),(614,117110941655092),(618,4612100396326914007069),(619,116556286296088),(620,16712015912),(622,67707815860250104719933536),(623,1121519467013898336),(624,8449581680390233628820),(627,1540278906014392345),(628,136904500240436),(636,9187455935386055524416),(637,136904298405928),(643,977365238222061640),(644,118209043963956),(646,8560257615390850482216),(648,30528513220557678989090836),(650,1013427027905683604),(653,846760851511083048),(655,65289927318506257505091704),(656,65289927318518353005559945),(657,136903493099560),(658,11543953448),(659,102265185853586),(664,125904013918248),(670,1044926383082504232),(674,8560140528398481260584),(675,8302007727800624390277),(676,1139516819134160936),(683,15301812324),(684,136904298913993),(689,9150616468997178064948),(690,106115489833105),(696,1135024212408213609),(707,106115489988783),(716,12953321524),(717,968391031296041094),(719,1868003),(721,27808430103909514592354336),(723,13134568225872583925796),(724,125908041441320),(725,1607802660835196936),(727,563003285842657312),(728,99135754595081671299113028),(730,69219046912733641701752872),(731,623990696393653794982947364905),(749,136904567431369),(750,118206560108584),(755,851249055560073248),(756,106115557081140),(759,3579082717203525926944),(760,972894630654926900),(761,118210252030105),(762,765117070277910379577909714997),(763,1067478469435760772),(764,136353871233054),(766,1639378441399271468),(774,16980418748),(781,563003285440167996),(792,15235268758),(794,869299194304897169),(808,1130509070056456244),(824,30527332484806378459922440),(825,10330568516987066195975),(826,1787965337157812228),(827,563000535318700052),(828,1751958533056086060),(829,11141300276),(830,1823994134176776196),(833,229252201357332),(835,3514653),(836,3547445),(838,229254349103172),(839,693321382779867144933582512148),(840,3318029),(842,564564738362135384879714967593),(844,3547409),(845,983009019136208714960300400665),(846,11806479192865621934111),(847,1585320400450560032),(849,25994340227052891329839108),(850,564566552341255224669725327508),(852,3449113),(854,3514649),(855,3547417),(856,990910129817288852),(857,563003284097843229),(859,3416349),(860,27807507699133690547486740),(861,262470492037476332793191841836),(862,3547421),(863,1121517267924459668),(865,118210922348574),(866,8052809881137044388154088483864581),(867,176478126571552),(868,1387177408666705956),(872,3449129),(873,3481897),(875,3547433),(878,1783483730447679532),(880,1819512527466643500),(885,402911604102222175156457729655256865980422),(888,11946680470),(893,563003285439774740),(903,3547457),(906,7674683292164526555269),(907,3579028655863706583048),(911,3449161),(912,3481929),(913,3514697),(916,14942340130748496445506),(917,14610298737421724516418),(918,136353871921272),(922,1878069770600488980),(924,229254349103124),(925,4612140932572992053308),(929,3383639),(931,534855084593338399711531925639),(932,14429708340),(937,3514721),(940,3416421),(942,3481957),(951,963850593599782998),(957,534855084482621883929247006868),(963,229256563753020),(968,10367633174907889033257),(973,7859258841833204129844),(977,10469974044),(988,1265580219130355732),(989,10201538584),(991,548888),(992,1387164214594281513),(1006,125907840344240),(1009,1134992872366907445),(1016,16980287693),(1020,1044960470828974237),(1022,7674633752569565028492),(1033,16980091037),(1034,1031445275377049801),(1035,16980222140),(1037,1026930674324283433),(1040,89464237222577361335427080),(1044,12986944727637813362705),(1060,136353804419100),(1062,12617809972),(1063,544759509646406076895413239941),(1064,12751806599),(1066,245448422574926069058695310666755232196014489836134421),(1067,3568289390562598732611920067987327424508715033),(1068,2150158270771006149771421596925961),(1072,9297843628468399939605),(1074,959364588843016244),(1086,1878056573977665577),(1088,1117012568181407864),(1090,1116976830361927800),(1092,11946786966),(1094,4464580475937247166496),(1097,1031441424602669108),(1100,1116972980930379896),(1102,1139540462392541341),(1108,876630),(1109,479170744280076426255279550720858522984479),(1117,12544348975607361216585),(1130,1000352269719158943043914375200),(1134,1843321),(1135,117108659953811),(1139,99135754491495030840434713),(1143,137454792868015),(1145,2040009),(1148,154487894016032),(1149,103915527053364),(1151,1121517267924459716),(1152,3416445),(1153,1589824000480419869),(1154,16980582452),(1158,16980476124),(1161,1139547059462332536),(1162,16980345020),(1163,9150310206077084893214),(1164,16711868569),(1166,3416405),(1170,2892097),(1171,968378385436033177),(1172,2433305),(1174,1139528917520589001),(1176,16711876809),(1177,13422764104),(1181,139103590645948),(1184,117110606028852),(1186,968384434159108228),(1189,2150158270771006118245676664365097),(1190,11806208974137992667153),(1192,125907840344228),(1193,16711852233),(1194,564561109960881122918252380185),(1195,3416373),(1197,12953239604),(1198,2793781),(1199,3726625148993387438100),(1200,977365239832690760),(1203,1585320400047513617),(1206,1564844),(1207,2398346974700163596320),(1209,9297843613625530097688),(1210,136904567431381),(1211,136354543009912),(1217,169882935853116),(1218,4612100382582011887636),(1219,2398315440155648008200),(1220,7969952819276588228756),(1222,1878069768050090020),(1226,7969898751339095335045),(1227,15089828501747556081668),(1228,564538440425052069116923682841),(1230,8560262144832491298952),(1231,563003283292323869),(1234,16711950489),(1235,31435650338658765257310216),(1236,900803498021822473),(1237,1139528917520195737),(1239,10671562804),(1242,137454121795771),(1243,139105000005852),(1244,89464348029142593159110694),(1246,125907034955828),(1249,12953321629),(1250,3579082717203660242976),(1251,1121522216464916676),(1252,2398355985748044546068),(1253,563003285909766176),(1254,136904768676053),(1257,27808430090378922017587208),(1258,66498779337617298539855896),(1259,8194885793540530675556662273974297),(1261,414377898989232148),(1263,4612122914324849532953),(1264,3726656680787848798228),(1265,990910679572586548),(1266,3579082699059235029000),(1267,206716306792489),(1268,10367633169960086642720),(1272,97868145918004),(1273,2150098845719631791801134525636612),(1275,10067542068),(1278,99135717629532080812924953),(1280,76169411045731338307141684),(1284,1261083214357930004),(1285,1139538264443338916),(1286,8782540869556344792471200375939080),(1287,529902414494705247877689942041),(1288,14647012049144898576388),(1289,103366039478324),(1290,16980090932),(1292,9335097462319832858797),(1293,864776896871931929),(1294,69219305198682468769243342),(1295,1585335794820947993),(1296,37782067949077225378332692),(1297,154487558414356),(1299,176480005619772),(1300,563003283292291101),(1301,16980492478),(1303,10330505466592283009046),(1310,89464237222577360865640473),(1311,137454121820307),(1312,96718677692073663508422681),(1313,235299515310100),(1314,29319845655362830996938769),(1316,68725181423645),(1317,136904768675993),(1318,7969795168547397214260),(1320,139102986444973),(1321,113260906135695),(1322,1878069769794920477),(1323,2040037),(1324,16711950551),(1327,2150128559605231334346751075393563),(1328,16711950549),(1329,963857191877664901),(1330,4612122914324044054557),(1332,1531279404348022804),(1333,1117010915222388856),(1335,309514328670786163637647212552),(1336,106115557081245),(1338,801688566722928663),(1340,13356122247),(1342,16711950537),(1344,1031422181135917108),(1347,1135044009858662472),(1349,1121524414547656776),(1352,106114818891936),(1354,12953469094),(1355,109959283810345),(1359,12751790132),(1361,1130533264211607716),(1363,8052809881137044388154088483897365),(1364,1135012671898640540),(1366,1002763471934451529142858489922),(1367,1139548705977974836),(1370,968358592548855860),(1375,136904768757961),(1376,117108995498036),(1377,10330505465492771381255),(1381,1134992874849968189),(1382,11946680473),(1383,125904350126132),(1384,93096623194273017586163732),(1387,972895731307823254),(1390,1139547059529613432),(1392,3394583733124747919368),(1393,16711868629),(1396,136904567349461),(1397,89464348038143194538647559),(1400,118210453455007),(1402,84628017435291377369079833),(1403,3800484180133484503060),(1404,959348643239198744),(1405,10330559504839942021139),(1408,1117010918913966200),(1409,9335169512215812751480),(1410,12544240884268099248148),(1413,114859759342597481028755488),(1415,2213847997219260776468),(1416,990910679573217413),(1417,3578961113414436593686),(1418,16711753881),(1419,8117540287063797243956),(1421,7969952819276588228761),(1422,1117010918779379832),(1423,137454256013490),(1424,1387155418836803613),(1427,1139540462862344349),(1428,1139548158973976733),(1429,1391669466240679972),(1430,968379483134885918),(1431,208924121587772),(1432,16912449657),(1434,1607818055877165076),(1435,972895731106570390),(1436,972894631594926228),(1438,1585320401322909727),(1439,13134545706772720951337),(1441,16711983320),(1442,136904768757975),(1443,7933059331129169125523),(1445,990910129817329812),(1446,37480722203628425615786028),(1449,8264825944947502260245),(1450,702645110458195989),(1451,32038895664264827462058000),(1453,990910679572783251),(1455,16643981399),(1457,702645111599407137),(1458,2031703),(1459,16711868617),(1464,7563957791726800871560),(1467,1117020815994978345),(1468,11806353092076257116189),(1471,4464580457792821952520),(1476,89464347903048400192700433),(1477,16980418780),(1478,16711852185),(1479,58488567378209362339718681320772436000),(1480,702617622667501589),(1484,139104864895028),(1488,1535774206540029981),(1490,65289853509024612403519621),(1493,136904567349401),(1494,136904768757973),(1497,1878069770600489028),(1502,1585320400047562769),(1506,16912449623),(1509,16913186940),(1513,1022438075987951764),(1517,977398225181523992),(1518,1121515609998917656),(1523,25691887514808089223266312),(1525,9335047910074916995096),(1528,15101075613),(1530,954848886466486293),(1531,65894427067769522454855813),(1533,5030582340612753309935096401281144),(1534,12987070831176964382751),(1535,990909029500002437),(1536,544758907139062834766384636038),(1541,71946574895017068197679018639521529860),(1542,11363649245956354154516),(1545,972895727750684808),(1548,136349643104280),(1549,93091014645392451370721300),(1551,30527775292244086824968224),(1555,106114818867350),(1557,14610298723676822274079),(1564,16980345005),(1574,10330505479785952739345),(1575,215427258907669953401432776724),(1578,9150287705672744869909),(1580,12819341489),(1581,10201260056),(1584,13422485576),(1585,37782658519637950900740149),(1587,15033172055),(1590,106115489988780),(1592,18135842811238431282331656),(1594,136904834859108),(1596,16980123837),(1597,16710942820),(1598,16980238526),(1599,10330613552982870097937),(1603,2072769),(1604,4464440851152645595156),(1607,10330469431197724491796),(1608,9150287688079015387221),(1609,9150490368207477612664),(1610,1878056573507805204),(1616,10330415394599735599109),(1620,1337624618693206057),(1622,125357748330601),(1625,1265567024185417748),(1626,30528070408617470642561044),(1627,1139540462392582301),(1631,1000352269719158944143426002976),(1632,66498779238544706290983045),(1633,9335169515514951745656),(1636,1026935627428962436),(1640,1031444175731146949),(1644,1878104955240751145),(1648,2213847997219260760072),(1649,900799097157197905),(1651,9150485859658302169097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8c04c855d0199 0x1e543d984b305da 0x5a43da8bbd038e 0x6440ab81c102fa) (w 0x18fc3bb877f0ea6 0x174c20f857f0ada 0x15d400587f100ca 0x1ef2066c0030af6)) (q (w 0x5143e787bf0306 0x15fc03887b500ca 0x2c3f880cd0582 0x516001857b0aea) (w 0x7440e381650f79 0x1ed40a281c10152 0x15b400180cd00e2 0x15ec2ba800b0afe))) (q (q (w 0xe601c8808819b 0xe2028c8a900a1 0x68c0c88051101a 0x163406a80d90a56) (w 0x13946448a2f1942 0x15fc2ba857b0006 0x1b5c357841f038a 0x1ddc48087810d12)) (q (w 0x33431f877f0ea6 0x213a01cc0650ba6 0x157405f81f30042 0x12cc17682a30132) (w 0x73403e87990fae 0x50c00581c103b2 0x14ac0d180008043 0x32242c6803901aa)))) (q (q (q (w 0x1dfc3a989670042 0xc27280cd0c7e 0x107c2bf85750af6 0x1faa010c0650ba6) (w 0xd141a188d91356 0x15b4010841c8073 0x274043899c8043 0x15d400584f71266)) (q (w 0x1eec01080030af6 0x1963f888ae80a3 0xf6c1108b2b0f81 0x40427084e3114a) (w 0x267a066c3450aba 0x28a43f241458442 0x15d400580cd02af 0xc27b80210af6))) (q (q (w 0x6440108867152e 0x1e8c0a28556819b 0x13dc0668b1b04de 0xc2bd85750016) (w 0x33602887bb0322 0x1440108057115d 0x2c06684f70fe2 0x516001857b0aea)) (q (w 0x2c25f815d02ad 0x13dc010857b0aea 0x1440a280570006 0x1eec00180cd09ee) (w 0x1f7c0e387fa80a3 0x5743f240cd819e 0x8425f86c3038e 0x15ec2ba800b09ee))))) (q (q (q (q (w 0x3d409c40cf8006 0x13b405b8167012a 0x20c25684330832 0x33c1f78b1b03ba) (w 0x2c2bf800309ee 0x2de0e0857b0aea 0x2b5c21980410271 0x12b406d8b4704c2)) (q (w 0x13cc1f787950f66 0x1ed43e181d1038e 0x15fc0018051016e 0x842bd85750016) (w 0x251417f874680a3 0x17c426d810d15f2 0xccc49683ef1672 0x14403887c309e6))) (q (q (w 0x2c2b68003097e 0x146010857b0aea 0x10ea038c0211265 0x3545bf8055013a) (w 0x1644295849509c6 0x18fc3bf87530b1a 0x2c1f784f300a2 0x2de001857b0aea)) (q (w 0x4542b880e70861 0xfbc05b85bf0956 0xc03884f3125a 0x1442bd85750016) (w 0x36c0bc8b30816f 0x3540c7811709de 0x1d4c2c6852b09c6 0x50c25f863f0efe)))) (q (q (q (w 0xfbc49684f300a2 0x39e08a8444819f 0x15d400580cf00e1 0x1c407380030af6) (w 0x1d1a038c003016e 0x36c4c48c01095a 0x1e6427983ef0aba 0x78c0e686c30fae)) (q (w 0x15d4005857f03b2 0x32403540b78af6 0x219c31f85dd01e2 0x14405b8071115e) (w 0x15d400587f10042 0x1c403d80030af6 0x840018051016e 0x2c2da8cac80d7))) (q (q (w 0x2dc038857b0aea 0x1ac010800300a2 0x1f9450f806480d7 0x1d4c2c6852b0316) (w 0x3344005863f0efe 0x1c4272806b0002 0x15d40108051016e 0x1ac54b857b0006)) (q (w 0x25143a3824e80cb 0x136c2f8810d05fe 0xccc49683ef1672 0x2dc038806509e6) (w 0x15b400184bf00a2 0x842bd85750016 0x18d2010c56d083a 0x28c3d5405186d6)))))) (q (q (q (q (q (w 0x1d4c1ef40658f2a 0x1ae384870d0d52 0x3a4035828302b5 0x1a9c4ab838103ca) (w 0xa0a035c6af0eae 0x1cb2038c70f0d12 0x126c091407b8fe2 0x2de45687af19ce)) (q (w 0x1fcc29c807b1179 0x15d413b40cf82da 0x33a06dc57b121a 0x167c06540cf8826) (w 0x24b440a80cb8016 0x101c0888449166e 0x2752073c4bf03ee 0x1394078c7d30202))) (q (q (w 0x3d645e84bf0fe6 0x3061cf866b0181 0x2c3a091c2f90631 0x290209cc9c913e6) (w 0x30ac34f8145924a 0x4e406c86750e56 0xbdc13f82250502 0x93405c831f014e)) (q (w 0x48c01b803100da 0x170c05b82eb0182 0x11cc235847511c2 0x225c47686b10346) (w 0x23a40f288f5068a 0x15ec2ba872d115a 0x54434f885880db 0x1bd408c86ad0ea6)))) (q (q (q (w 0x1b406a8301161e 0x23b439684eb08a6 0x79447a8345112e 0x3ba036c80f115a) (w 0x1b1450840a7954e 0x1a7c39580a70232 0x1c2438686a90ea6 0x29e0f283451482)) (q (w 0x22f4297853b00d9 0x14dc29f80f50fe6 0x1b629580cf11ea 0x2e447085c3016d) (w 0xb5423a83fb08d6 0x11402782f70566 0x29ac56b8449091a 0x50c396857b04c2))) (q (q (w 0xdf42ba88ad11d2 0x15fc407806d014e 0x14ec44b88ed115a 0x79445e87f30a5e) (w 0x23d429b853f01ea 0x2202027c52b019e 0x15ec2ba8bfb1312 0x13c036c4f30122)) (q (w 0x1fcc29b88bd0a56 0x104c06788f50a7e 0x16c205872a809f 0x1c7457d81510852) (w 0x32844f9405b8d4e 0x1d5c24b86af036a 0xe040f280350d76 0x25ba048c0a706fe))))) (q (q (q (q (w 0xd1404882c90436 0x29e0f2889711da 0x17e205bc21b0391 0x12dc47040a7814e) (w 0xc45618037147a 0x54406a80d90d46 0x1b443548ca1145e 0x306034889709ca)) (q (w 0x139407880a71159 0x22f43f9806d097e 0x2445a1888a814f 0x1a4537821b0442) (w 0x88459a8b3e819f 0x15ec66888a501df 0x22a406788a70aea 0xf6c27a834509ca))) (q (q (w 0x3c63dc8150819f 0x354067880100d2 0x33e0f288ff0d7e 0x172c03480b70121) (w 0x22e443f889f1006 0x29c2bf80cf116e 0x14dc29f853b0a5e 0x29c5b3852b009e)) (q (w 0x14dc29f853b0a5e 0x1f32067c52b009e 0x1fb207ac7ef0202 0x3bc5a187cb0202) (w 0x1afc1ed80d501ea 0x135c07ac34511fe 0x14bc05380cf17ba 0x139429b853f0a76)))) (q (q (q (w 0x23d2053c04f0a56 0x3ba067c0a700f6 0x5b43f9411987b6 0x23d406788bd0a72) (w 0x5b447a40cf814e 0x4e628084648247 0x16ca0abc52b01b5 0x26dc3148a0b06f6)) (q (w 0x55c475415b8bfe 0x4c409c415d814e 0x22fa0b2c1e90273 0x2bdc042416781b6) (w 0x27341ed80d50baa 0x61c0b388ff0d7e 0x33c0ae852b010b 0x39a0b3c04f014e))) (q (q (w 0x13d435f80e79622 0x286413f4169897e 0x26dc13e86290c9e 0x5a445a829b0baa) (w 0x7dc224417996ce 0x1afc5888115080e 0x22fc47184bf09ea 0x5e61d5891902f2)) (q (w 0x1f143f38285091d 0x5a62958b6702d2 0x1f5447f80e10231 0x5a445f87f50fc6) (w 0x59c48c852b02f2 0x57406780a7009e 0x56e2ea815a8233 0x794123806b13ad))))))) (q (q (q (q (q (q (w 0x1abc3ab86ad0e1a 0x20443538957077e 0x1a40a8857f00d7 0x17540f28641150e) (w 0x23c443088e30faa 0x19c20b3c1571136 0x2bdc1ed843b00aa 0x2a1c3d885e10972)) (q (w 0x16dc0f2826d115e 0x17140ab88610faa 0x132c0b385a10442 0x33c0ae81191232) (w 0x212027c04f014e 0x66c46840858ca6 0x27345a288b2814f 0x29c04280cf89b2))) (q (q (w 0x137a042c04f0a56 0x1eb208cc4f50ada 0x229c2df82011712 0x15645a2800f0da6) (w 0x3bc18388d10de6 0xf6c06a81190442 0x4661a288ff0d7e 0x4640aec56d1165)) (q (w 0x14ac0428483019e 0x28c4674085809e 0x6fc0c440cf82b6 0x1ff4128824f05f2) (w 0x2c04c83f3046a 0x15dc25c857d03d6 0x282421d41198bc2 0x178425c86ad0152)))) (q (q (q (w 0x228c3d486f50232 0x1444136830707b6 0x137c11085c501de 0x2d4c4688483068a) (w 0x3425a41198f92 0x15fc0548ce0801b 0x46427e88a300d2 0x1f245a98483068a)) (q (w 0x14f412185bc8233 0x11fc02a81170902 0x5440a58c4d0736 0xf84353876300b6) (w 0x13f445183d30b86 0x2a452b8649119e 0x46426c857f100e 0x234c24185410a66))) (q (q (w 0x1f245a988d1110e 0x16e027808502ae 0x25343838bab0161 0x4e40fc87a9068a) (w 0x292a042c165100e 0x120c02d808509b2 0x16e2b6804f02ae 0x2cdc40a83ef0195)) (q (w 0x101c0fb81110892 0x23fc27a86bf1622 0x2c60ae8085897e 0x197c2ea86291431) (w 0x33c0518607119e 0x120c2098b671146 0x14ac3f587c90a86 0x33e2fa8c0c8197))))) (q (q (q (q (w 0x14ac058856d0195 0x233a058c05b009e 0xe446880ef15d2 0x1afc06a852307b6) (w 0xe62b688b311fe 0x228c2ea895f119d 0x3ac2808b670c82 0x15b428087eb0976)) (q (w 0x14ac02d80b10072 0x15b446b4039809e 0x41201cc04f0072 0x13e3e587ab0936) (w 0x2bdc20b8ce30209 0x21e2027c41f009e 0x16e434886d0a6e 0x2c60a883d30d4d))) (q (q (w 0x32e4758537116d 0x16aa082c9730f89 0x219c2098b3f00d2 0x3344005886f07de) (w 0x15d42bd83db01aa 0x16c47f86bf00fa 0x13a02dc52b10e2 0x29c415283c70382)) (q (w 0xa8c13a86230c26 0x17dc2018cc908ea 0x8fc4e689530b7e 0x23fc1ed8b430406) (w 0x2d6c5888013008a 0x14ac35f80d5010a 0x2222009c4bf09ea 0xb94316864509d6)))) (q (q (q (w 0x67c1fa8a7106ce 0x102c2088364809f 0x4e009804e80fb 0x136416c8a570ff1) (w 0x4c571819f009f 0x2b8c082401380b6 0x4e01c81570026 0x16e27a84dd0109)) (q (w 0x70445180b1119d 0x270c47989a914ae 0x1f2407488d1061a 0x22cc2a187eb009e) (w 0x21b406d848300b6 0x4e01c852b0026 0x14ac43b836b1275 0x2ddc2438624809f))) (q (q (w 0x10040c688810c2a 0x2ca432783d907ca 0x21dc295804f089e 0x121c1ac404f8072) (w 0x26dc568864d19a2 0x255c295893b0bfe 0x22b403481510d4e 0x16e01c8877022a)) (q (w 0x2d2a042ccb51159 0x214058c4f301ce 0x764070805b11c2 0x235c295804f0fe6) (w 0x13e00984bf0fa6 0x161a02dc4bf0161 0xdac1d4408585a6 0xe443b852b196e)))))) (q (q (q (q (q (w 0xce4105831c8163 0x7641c780850496 0x2c43f980e111ae 0xf9452887d3009e) (w 0xe400988770a56 0xdac16c8c6c809f 0xa4c3d7408594a2 0x2384042838f00a2)) (q (w 0x3a42958a511276 0x14e43f9836b0fa6 0x21dc46b804f117a 0x292027c0390026) (w 0x1460f684b30132 0x24c1ab85270341 0x42c00481ff1982 0x2160c0843c8013))) (q (q (w 0x1cb2049c36707e9 0x22f429f87f308a6 0x235c02788f50a6e 0x1492052c0130a56) (w 0x29404980b194d6 0x13c47a853f0fe6 0x4c01c887711ae 0x68c06a87168127)) (q (w 0x22f403688ad00d2 0x203c0e6852b0a6e 0x29629f87f30afe 0x1d5c08e807d1815) (w 0x1a42c881b5134e 0x1c5c06c80e5039a 0x23b405288e10442 0x1a4297853b112e)))) (q (q (q (w 0x14dc45e806d115a 0x15fc40781cd0a56 0x22a03ec53f0fe6 0xa8c04c80bb007e) (w 0x1ebc0ff82ed0012 0x15ec03e84950936 0x21dc2bf872d0aea 0x24c03688ad0072)) (q (w 0x22f429f87f30fa6 0x235c02788f50a6e 0x23a2004c0130a56 0x1b445680090b96) (w 0x14fc45e87f30126 0x235c02788f50a6e 0x2872004c52b0026 0x22009c5670ad6))) (q (q (w 0x121425440098ada 0x12fc5ed89d51622 0x32440a184e5117a 0x2cda01fc52b0a92) (w 0x2c4426d8cd1024e 0x1fcc29c88bd17b6 0x26dc1b5862b0c9a 0x50c29584e51276)) (q (w 0x2bdc474404f90ee 0x275426d80d507b6 0x139445e84bf17b6 0x1f600481430a56) (w 0x1f429c838d0fe5 0x23d401f804f11c2 0x235c01c88770012 0x1fcc5ed8476807f))))) (q (q (q (q (w 0xfc29b853f117a 0x240a184e511ae 0x22f201fc03910ee 0x23d41048543001e) (w 0xe443b80090112 0x443f9400f807e 0xe443b803f001e 0x2600489190012)) (q (w 0xdc25980af0235 0xbe414f872d0af6 0x2e2007c3190a4a 0x1cb402384b3012a) (w 0x83c0078a6b00f2 0xfd424583950562 0x321c16c857f0652 0x15742a6800a801f))) (q (q (w 0xcfc1a786dc8023 0x15d42ae800a8073 0x2fda01fc06d0af6 0x1fc1fb8451082a) (w 0xdbc00740478962 0x1a8c06386b8801f 0x1b600488f8809f 0x225c00484e5009d)) (q (w 0x1c44f98b78809f 0x13c2c687570e1e 0x323c0a8803300c2 0x225c476800900da) (w 0x21dc070834303ca 0x235c3e9800f0fe6 0x1a0c23d4033915a 0x24027c1e5068a)))) (q (q (q (w 0x1c60f2858c80c3 0xe0402c89f3029d 0x240452083b91616 0x1c43ab874f0e1e) (w 0x39406c857f101e 0x23d41a288f900c2 0x225c476800902da 0x22b446b887703ca)) (q (w 0x1864ef812280b3 0x1640194079917a 0x1cb2019c7d3001e 0x1b40a88055133a) (w 0x38443b81e509e6 0x1644ed88bc80b3 0x38443b83430012 0x21203ec09d00b3))) (q (q (w 0x93c27780f9168e 0x13cc023801d14d6 0x1e403e87f3097e 0xcc03e87f310ee) (w 0x3e00788d70fa6 0x22b4034806d02a1 0x38446b81d9001e 0x32cc470401d8fa6)) (q (w 0x2cdc6614033822a 0x13cc25f811700b6 0x2cdc5d28a6a808f 0x16c2a58cc3087a) (w 0x51c03187af0972 0x12fc00780470066 0x1f4c07088d703b2 0x1fcc00e892d09e6)))))))) (q (q (q (q (q (q (q (w 0xd444c183048067 0x2384110803311ea 0x243f9801d022a 0x14200ec00f0fa6) (w 0x5fc01b8b1d0aba 0xce3d788df0afa 0x734071403783c6 0x24456857f101e)) (q (w 0xfc00788d70fa6 0x157458e4047803a 0x242c987510182 0x14646f81a9115a) (w 0x22b4028849b0065 0xce43b803710ee 0x1ac459480290805 0x157c1b5893b164e))) (q (q (w 0xe43c340298802 0x284416580b30142 0x1a644808a2f0266 0x164c3ab874f0d5e) (w 0x73403480e50936 0x1ebc2f38634806f 0xa447a8395006e 0x22b4019880f039a)) (q (w 0x35444b88ed0012 0xa646b803f10ee 0x19f4019c69d11a9 0x28bc3ab811d0e1e) (w 0x23d447c834500e2 0x22b42bf880f00f6 0x79444b88ed0012 0x39406c8029007e)))) (q (q (q (w 0x235c3e9801d008e 0x288c347401d801e 0x11ea014c1d901d2 0x31e430688e1192a) (w 0x764074800910ee 0x1f4c46b8a4911ea 0xde00e88bd001e 0x2384268895d1835)) (q (w 0xdc1d580590bae 0x235c00780090052 0x1f4c00e88bd01d2 0x15f42bb800a8053) (w 0x31fc2b287ae806f 0x85c19c83e301d2 0x2443b816d11ea 0x7445e88d7001e))) (q (q (w 0x18401487f30fa6 0x7445e80290fe6 0x23a007c8d70fa6 0x64c0ca821f02ea) (w 0x255c1a686b718e2 0x7607081510d4e 0x126c33a803d0859 0x28f412a8b570dba)) (q (w 0x1c8436482a91042 0x1a9c35589570da6 0xa62e8822100d2 0x1b5401cc7530b15) (w 0x1bd201ec49b1042 0xf416586c90072 0x8840e680690936 0x3a01cc0e51422))))) (q (q (q (q (w 0xb9c05c400f8ada 0x2f6c097859a807b 0x17e201fc14309ca 0xfc45e800f003e) (w 0xfe43b800f115a 0x149200fc01f101d 0x11e0988c1305be 0x163c1a3849714bd)) (q (w 0x1d4c38383810326 0x290c1e286b30d0e 0xa3a028c1df0686 0x116c023805101aa) (w 0x15fc2ba872d101e 0x114025807b11ea 0x12fc5ed859b15ae 0x225c476800909ca))) (q (q (w 0xeac45687f30286 0x235c0078131007e 0x11b404084bc808b 0x2e2c2d4822f04d6) (w 0x16c2025c2e1065e 0x11a45a68059892e 0x64c0ca85a502ea 0x1cf435e87210eba)) (q (w 0x2c141f085c30e82 0x15fc407804b11c2 0x22b444b86530af6 0x4c4292828111ae) (w 0x12c53288f48097 0x3ac0ef88e90686 0xfc46b8045117a 0x12e004800f0fe6)))) (q (q (q (w 0x8ec05c861d0b75 0x9443d780070086 0x162c493849b14a6 0x87417b847108f2) (w 0x25b414a827f1606 0x15ec325800f0012 0x1e5c585ff0afe 0x16e417d866b0c61)) (q (w 0xa64580847108da 0x2e2c306827d000e 0x77c1d5857b0bfe 0x2384481800f0262) (w 0x235c456804b0a22 0x22f4075803f0686 0x23d2003c7f3008a 0x11445e80071492))) (q (q (w 0x492003c56d0fe6 0x3c003809d05b2 0x13fc43b805710ee 0x220201fc00f000e) (w 0x15ec2ba8a53008e 0x274043857f0a1a 0xeac007800709fe 0x272c47a4045807e)) (q (w 0x77c1a1800900f6 0xa6413440478fe6 0x254430687dd0106 0xb144dc404b87e2) (w 0x5c43b282450cf2 0x65414885fd02e6 0x1d7434385a70326 0x1bcc37a83e90da6)))))) (q (q (q (q (q (w 0x8842e28c1b01de 0x1814477804b11c2 0x23b444b86530c96 0x3ac22d83430756) (w 0x65434880188097 0x1a1c4a683470dc2 0x290c383837f0702 0x23d426a8a550d66)) (q (w 0x11c45e80eb0096 0x203c221888108b6 0x1142bf857b0aea 0x23a401f834303be) (w 0x13fc3f988ed0012 0x15b446b800f000e 0xce424d861a800f 0x63402f83c10f5e))) (q (q (w 0x17cc17b82f9163a 0x75447a839315e2 0x21dc0fd88ad0256 0x3c27b88bd000e) (w 0x22b427b88bd003e 0x1c23b800f10ee 0x1ce200cc877001e 0xc243ab874f141a)) (q (w 0x172c03382cd03ce 0xd140e984a2803f 0x15d42448880807f 0x2040fc809716e2) (w 0x1494170803f0f5e 0x15fc40781230262 0x6445680070012 0x1c1c019403f801e)))) (q (q (q (w 0xce1a281d30f0e 0xf7404f85af1559 0x1d44208805d0e3e 0x3b401982470cfa) (w 0x48c1a2867701ba 0x172c2bf880f03a6 0x2427b88bd007e 0x1c00788ed112e)) (q (w 0xce00c88ad11d2 0x1ebc47082cd183d 0x1dec39681f909c2 0x203c1a281d30262) (w 0x40425f857f11ea 0x1c00788bd00f6 0x11601f80330032 0x1ebc09881f901f9))) (q (q (w 0x48c33b801f01aa 0x64019803f008a 0x1c0078009115a 0x21da00cc8d711d2) (w 0x6427f800708ee 0x112c007401f801e 0xb0c0d74033800e 0x1c1c1bb83b90f5e)) (q (w 0xd141f888e110fa 0x1ebc513894c807f 0x1c004803f0106 0x74c1a2800f09fe) (w 0x23d42bf880f0e5a 0x6400f803302da 0x1e2b6800711ae 0x15ac00985510015))))) (q (q (q (q (w 0x4e07489d2801f 0x1fba00cc413000d 0x22da00fcb6304f6 0x2d52019c8db0146) (w 0x119c1468065061a 0x233c05188b2807f 0x148409e8036808b 0x1fec596879f0836)) (q (w 0x7040e681e31436 0x6aa01bc4f5097e 0x73465a40478af6 0x15e57180068097) (w 0x15ec63c881702bd 0x22d4025880280b7 0x1a9c0e681508097 0x12c05187391012))) (q (q (w 0xe4517405d80d2 0xa418681cd0f4a 0x36443f88b51006 0x17407480e517ea) (w 0x295c2db88a90afe 0xa602d820309ca 0x295c3e58221007d 0x15c01487cd0f8a)) (q (w 0x1c10180190012 0x1f2457180448053 0x80c0148a570ada 0x2b82014c019000e) (w 0x21a43fd80e9039a 0x2d0c27a84f90afe 0x219c3de806909ca 0x35401b8cb48073)))) (q (q (q (w 0x15ec2b686a510da 0x1a5425f84f50aea 0x219c3de803910de 0x1c00480190052) (w 0x227c4ef88ae8033 0x29c1d187ee8053 0xd144c2403791b6 0x38c45288af0442)) (q (w 0x233c65a88a28073 0x1a9405480d50072 0x11c2bf857b0ada 0x27345a1857509b2) (w 0x23aa01cc4bf09ea 0x7201fc8b713be 0xf6c47380590932 0x1c843ab85bb1052))) (q (q (w 0x31c435586af0432 0x1f9c03485cb02a2 0x227c45b887f1006 0x1bd4590401d83ca) (w 0x54403487e50036 0x9c400e87390d4e 0xa6c2ff816d0672 0x17542d0803903ca)) (q (w 0x139420988a90afe 0x283434e849c8037 0x4743ab867d0e1e 0x39406c8a2f00e2) (w 0x22fc401804f11f2 0x7603481e510fe 0x277c0a8889b00d5 0x1a42e5801d01d2))))))) (q (q (q (q (q (q (w 0x22a400d8029007e 0xe40f284e50afe 0x12c44f401b8826 0x1a44f088a48097) (w 0x9c402589550026 0x104c01c857f02da 0x2400380190036 0x15fc45c801c8027)) (q (w 0xfc2db85cb1332 0x104c00d80130052 0x1c00c803909ca 0x11445140138012) (w 0x4c52b84130ada 0x1c00c80090072 0x1ecc2ae80f48027 0x1f2406a845b00a2))) (q (q (w 0x1ed42b686a50016 0x11c2bf857b0faa 0x27345a1857509b2 0x1f3c3df84bf09ea) (w 0x2e84582401b8f86 0x36c5f582710f66 0x1f5200ec7c50af6 0x295c3e5801d18c6)) (q (w 0x4c00d87c50f86 0x2d9c00380090032 0x1e0038919000e 0x4840a78929002d) (w 0x1c1e5400980d2 0x6640989148027 0x794070853f13c9 0x1a9c4ab81c28037)))) (q (q (q (w 0x794078401d82a2 0x662af80188053 0xdda01cc51512ed 0x9fa01fc3d5124a) (w 0x2e2c61c859f136a 0x28ac661835f0c26 0x1163f8864b18fa 0x92432c82c50731)) (q (w 0x240434e83b90f82 0x1d5c3a7870f0d12 0x9240bd4047868a 0x255c480876b0f82) (w 0x22ac34f87070e52 0x16bc4e5853b008e 0x244c0224047868a 0x2ffc1c88ba48097))) (q (q (w 0x2082027c4b90a16 0x2e3420740519952 0x384034801c80af 0x87c19a401d83b2) (w 0x16e04687c680b3 0x230202ec2a11199 0x104c009405f941e 0x18e003816280c3)) (q (w 0x271a014c0690051 0x16040058cd117a6 0x32a457540658af2 0x8843c88a2f0d46) (w 0x24440280651186 0x164295853b0a5e 0x36406a81e5068a 0x2dc44188c70052))))) (q (q (q (q (w 0x254c45085cb00d2 0x18403188c51162 0x196003801300ba 0x1dbc23e86090659) (w 0x4401884b30132 0x16040f586a30016 0x220c0d4857911be 0x19e00380130542)) (q (w 0x201403889f30289 0x291451787a700ce 0x36405b806511f2 0x743f4802901aa) (w 0x22842e5806900b2 0x231c44181e512a6 0xeac03088b1118a 0x4c02e8063068a))) (q (q (w 0x8c3d3401d800e 0x1741a28051059a 0x8e00380130a0a 0x1a401189870fd1) (w 0x2eb42ea88c30442 0x22c400e88c100c6 0x7603080070026 0x22c400e89531141)) (q (w 0x80a00ec0070026 0x1c009886b086a 0x8e030801d0996 0x15cc40281cb17cd) (w 0xd1403080e900d2 0x74265802300be 0xa6003801300ba 0x143c2ed80cf1185)))) (q (q (q (w 0x17c01488a10bc2 0x3a40308023068a 0x1c02e801d0996 0x313c405401d8026) (w 0x33444e3402381d2 0x12bc00f40298016 0x740a1811f1016 0x4c52b88db00c2)) (q (w 0x22741b9815a803f 0x1462ff80130abe 0xca02fc4b30015 0xce030801314ae) (w 0x70407280d90011 0x9d411083c9029a 0x190c46d83390b7e 0xe5452b801f07ea))) (q (q (w 0x1a4009801d10e2 0x2600e863b00c2 0x1c741fa8cd91115 0x223c43189fd14ae) (w 0x4c030801d079e 0x18ec53088d0803f 0xc0c00f800900c7 0x26009801d000e)) (q (w 0x80c433895310d1 0xca004c0130012 0x2400e84cb0c76 0x2410181128013) (w 0x2f4a004c01d0026 0x29bc3f780d50022 0x115447582190036 0x2c0148cd10fe2)))))) (q (q (q (q (q (w 0x31d400485810af2 0x23aa005c01311b6 0x2c4c3f78051008e 0x236c005880b023e) (w 0x7940308069003a 0x2e472888f0012 0x19f4367898d0939 0xb7433980170772)) (q (w 0x23ac1a2879100b2 0xe8c06b87ef0032 0x22dc00582210ba2 0x1a400e888f11ca) (w 0x18ec00481e500c2 0x1a9c57a400b803a 0xd142b9880b10fa 0x25d401b88db0906))) (q (q (w 0x4c00e88b711a2 0x2c03080690012 0x8a005c01d0c76 0x277c1a288d10ae6) (w 0x24005801d08be 0x229a005c01d0c76 0x18ec00dc8b712a6 0x7e00e80130016)) (q (w 0x2e00e800b18c1 0x2c2f08abf18cd 0x2400e845f13be 0x16a004c013003e) (w 0x1c004800b8c76 0x16c31d8416803b 0x7e0098009000e 0x4c00480570f99)))) (q (q (q (w 0x1c004805b0c76 0x1c62d805a8047 0x31ec00940298012 0x117c29b83450e76) (w 0x7c003800900b6 0x2402d863b0046 0x13ec62d4033800e 0x2401980bd00b6)) (q (w 0x5a01bc013000e 0x7f4367816f00aa 0x3b45c8887d057e 0xf8411080d501ba) (w 0x19242df8c7512be 0x7c1a280370f7e 0x144c02d802308be 0xcc05e80130052))) (q (q (w 0x16c31d80070012 0x229a003c0070012 0xa40098007162a 0x92c18b4007803a) (w 0x4e31c80068013 0x1c00bc0211189 0x8443540138026 0x7e01088c0803b)) (q (w 0x139c0e68421029d 0x18dc0094023823e 0x843e34007800e 0x4dc17c8c268027) (w 0xce2ad80748053 0xd7a00bc637002d 0xdd401940378ade 0xce5988b8b0c1a))))) (q (q (q (q (w 0xbc4015800d0a3d 0xcc47a84f50986 0x43c1ff400d800e 0x1c15c800c8057) (w 0xcc02588f4801b 0x345e2805c8067 0x1c102400d8066 0xc3a006c00d0066)) (q (w 0xaa019c2f501f6 0x1c019402b800e 0x3e2b3800e8067 0x60a023c0070dd5) (w 0x3164428404b83a6 0xcbc126826504ce 0x5e31c801680a3 0x1c00b81070ac5))) (q (q (w 0x226202ac0170fa6 0xfe4019889300a2 0x1c00b82f10466 0x129c05687148067) (w 0x43425b8011033a 0x65c0cc4011800e 0x22c18f80d30576 0x6940088a6b1132)) (q (w 0x184c01f87af05b6 0xd6c188827f0672 0x235c0198143115a 0x25b408a8055001e) (w 0x5c08682f1040e 0x252c42b4011800e 0x1184129869f0d3a 0x1b4c39187530e16)))) (q (q (q (w 0xc7c121825b0daa 0x4410c823914d6 0x172c034889711da 0x15447488ad0066) (w 0x3c46b8077022a 0xbc4103896d001a 0x17e40038017021a 0x37c2f74011802e)) (q (w 0xeac1bc832101c6 0xc6003803100ee 0x2fc25384b31601 0x23b401882e7053e) (w 0x29143d787f3112e 0xfe3ab8b8e8063 0xbc418f837d1389 0xaa028c00700ee))) (q (q (w 0x9440288a6b09d6 0x14fc3298aa90062 0x22b400687f30696 0x84408a88d70066) (w 0x5c00780110352 0xae1d580550286 0x27a41c0837f007d 0xd2c0a881350d5e)) (q (w 0xac18840318a7e 0x1fcc01880d505e2 0x3c46b80770022 0x22b402a803300d2) (w 0x5c4768897022a 0x312015c007001a 0x197423082530d3e 0x1b5448087230ea6))))))))) (q (q (q (q (q (q (q (w 0xc7c121825b0d9e 0x8e40e4896d14d6 0x16840158219046e 0x172c03482f1112e) (w 0x15447488ad0066 0x14fc1a58077022a 0x235c00680110fe6 0x203c0038017001e)) (q (w 0x3600b88cb0afe 0xc2c613889314d5 0xbc4465800d10ee 0x365b28007002e) (w 0x3e0038555162d 0x172006ca570019 0x1c187401188be 0xc600383108057))) (q (q (w 0x432019c0070625 0x1c079403f800e 0x15600380fa80a3 0x43a02bc0070205) (w 0x1c1784059800e 0x186003823680bb 0x2132032c0070471 0x1c47d4067800e)) (q (w 0x1b600385e880d7 0x26ba038c00712b5 0x1c2cc4075800e 0x1ee00389f080f3) (w 0xd7203ec0071401 0x1c50a407f800e 0x20e0038a4c8103 0x1942042c0071501)))) (q (q (q (w 0x1c0024089800e 0x22e00384e8800b 0x2046c0070429 0x1c4324001800e) (w 0x2460038a9e811f 0x1d22049c0071425 0x1c55a4095800e 0x2660038332812f)) (q (w 0x2b0204ec0070f35 0x1c567409f800e 0x28e0038aae8143 0x2e62052c0070cf5) (w 0x1c2b140a7800e 0x2b600389048153 0x132057c0071281 0x1c4de404d800e))) (q (q (w 0x2de00389f68167 0x9205dc00702b1 0x1c2664025800e 0x2fe00380f6817b) (w 0x3fa060c0070615 0x1c08340c5800e 0x33e00389e2818f 0x8ca069c0070211)) (q (w 0x1c0b040d7800e 0x36e003846e81b3 0x124a06ec00702a9 0x1c11840df800e) (w 0x1de003807681c3 0x8aa071c0070a11 0x1c1fc40e5800e 0x3a6003853081cf))))) (q (q (q (q (w 0x146a075c0070855 0x1c0c240ed800e 0x3c6003822c81df 0xcf2079c0070bb9) (w 0x1c15c40f5800e 0x1e003825881ef 0x2b72069c0d3049d 0x22f207ccbcb0022)) (q (w 0x7c46b40fb8006 0x3fe00188ca81fb 0x1f4a080cc6701f9 0x7443b41038006) (w 0x212462a8a20803b 0x151207cc0f90286 0x23d403f824b065e 0x295c07380d700ba))) (q (q (w 0x295c45e4105802e 0x235a083c00d002e 0x1dc07480d50df6 0x295c00b8105020e) (w 0x295c1e540e98ada 0x992074c0e9002e 0x1b616c806d0496 0x1b4006800310ed)) (q (w 0x3a406b80e7065e 0x3dc47a406d94ae 0x129c02f40d7802e 0x1cd4383405f8172) (w 0x17c3d782cd076a 0x19c1a58c59053e 0x15d402480430fe6 0x93c06a80c500c2)))) (q (q (q (w 0x3bc05480e3014a 0x1b40508885000e 0x5c46b810700ee 0x23e434d404381ae) (w 0xb2416285370dba 0x1b42fc8537035a 0x41c27288a900ee 0x12600b889701ae)) (q (w 0x1f4c02486c708ad 0x235c29b80770086 0x10e08380d7002e 0x1c3e9804911ad) (w 0x12600b804306fa 0xee41a488f901a1 0x17e429b86c70a6e 0xdf400387d30092))) (q (q (w 0x1dc03688d70086 0x41c06b84e51152 0x295c2b68017112e 0x1265b280fe8087) (w 0x10e52b8043001a 0x2a8a02fcaa904a1 0x944172872d0c02 0x194059831700da)) (q (w 0x4fc1278085005a 0x174060802901b6 0x10c07f801d002e 0x3652b8b65001a) (w 0x760578093049d 0xa602a8059049d 0xb602c80e10055 0x5ac0288057049d)))))) (q (q (q (q (q (w 0x3cc09884ff010e 0xcc4072827e8087 0x93c02880970066 0x384019405581da) (w 0x166057824f00b2 0x33a030c0bf01a5 0x8f2032c995033a 0x3540a4406d80f6)) (q (w 0x4dc0518b1e810b 0x3c4049824f098e 0x21e006805d01e6 0xae006806d0055) (w 0x1b643b80d90fa5 0x24418b805f0039 0x3d402c401d80ba 0x17e3f8812880b3))) (q (q (w 0xfc0078515006d 0x22451f400f8a06 0xe940044037849e 0xa401b400980ba) (w 0x3940a98066806f 0xc6c18b804112da 0xb40478037049a 0x21a016c00900ba)) (q (w 0xf842d1403780fe 0x40445683390a6e 0x15b4021805506fa 0x238403b87d3000e) (w 0xeac2cf802d01f6 0x2401b88f501e6 0x2c2020c00d0c6e 0xca021c0e501c2)))) (q (q (q (w 0x2ff2019c06100d6 0x3f202ac7350e9e 0x25440780550ada 0xcc020814318aa) (w 0xdc47a80f30086 0xb407d800901fe 0x341d5859f0c6e 0xb400140098c76)) (q (w 0x23a41d5800d0b3e 0x162004c4130012 0x3ec2cf802d009a 0x3d41fa402d801a) (w 0xb4265800310ee 0x227a004c4130012 0xb607d87c5162a 0x2fda009c0130fa5))) (q (q (w 0x142c04e84c10922 0x4b409880251142 0x2ec05b802b005e 0x4c004805d018e) (w 0xbe28580648027 0x20c017804f0425 0xb431c8012805f 0x22b4022802e8067)) (q (w 0x4b44b68033072e 0x3ac05b802b00f6 0x17406c80c700ea 0x24016801309ca) (w 0x4e01680131832 0x4c31e83970c89 0xac2b785468027 0x141c063805d0176))))) (q (q (q (q (w 0xbe00480130b0a 0x15b428189310375 0xb4009802f0f86 0xb631c80008027) (w 0x4a017c95311ad 0x10740068009005a 0x44a98b64805b 0xce00680090026)) (q (w 0x6e4015809914c5 0x1c402680790052 0x2402e895310ee 0xb4019802e806f) (w 0x2017c933005b 0x6c45180130c76 0x24016802f115a 0x2ac531401b801a))) (q (q (w 0xfc01580b7004e 0xb6004805d013e 0xe2017c8dd0035 0xfbc4bb403394c2) (w 0xe453c829c8073 0xbc019802900de 0x6dc0078573041a 0x298402e80130286)) (q (w 0xda007c3ab0036 0x50c2b6800f0742 0x22b2007c01b0026 0x6c0078a611266) (w 0x3ec5458642801f 0x7c405a400f801e 0x12c16182bb0f32 0x9c5978053062e)))) (q (q (q (w 0xe2c5c4896d004a 0xa6405b802b011e 0x2ec03a80eb0432 0x107c40d807700ba) (w 0x1ddc48087810dae 0x2401f818713ce 0x6416087bb001a 0x4e31e81010f7e)) (q (w 0x2cbc06480350fad 0xb2416280810582 0x3ac19c8053111a 0x206c03b87bf00ea) (w 0x1d4c3bb8901083e 0x2400689e70efe 0x18f408080130f76 0x38c5af805a8027))) (q (q (w 0x2ec0758b8d0532 0x191431d8bdc8033 0x643e987cd0037 0x232009c00f0026) (w 0x8c33988090446 0x1d6420f81c50002 0x1d4c3ba87430eee 0x1abc0a780c30efe)) (q (w 0x322403489e70f02 0x340048077001e 0x7c57a88068033 0x244f387810d5e) (w 0x3740648018803f 0x1abc00f80010046 0x1d4c3ba87430f02 0x4c00789e70efe))))))) (q (q (q (q (q (w 0x111a00cc009001a 0x19cc4cb80470276 0x714000840908c2 0x30c3bf87530e46) (w 0x5403486af029e 0x32244f387810dae 0x34004841f1036 0xc419c8b2f083a)) (q (w 0x1324121825b0432 0x53c08b801900be 0x35435786d71202 0x279c64487810eee) (w 0x3c034841f1036 0x2403b805d0026 0x18ec5654015801a 0x1a40008077026a))) (q (q (w 0x1f406a8009001a 0xeac016801d06fa 0x4272805d0286 0x29a00cc00d0012) (w 0x18ec460401f815a 0x6446b88d115c6 0x3c0098015003e 0x5601083a08027)) (q (w 0x6c20b40198026 0x66009801900da 0x1c4026802907ad 0x21da00dc4bf017a) (w 0x6e00f801b15c6 0x13403c80050281 0x6c43b851d00e2 0x2142734005801a)))) (q (q (q (w 0x74066840d00fa 0x1a402e87fb10e2 0xa401540218012 0x84038804d14c6) (w 0x2402e8a750286 0x740dc83bc8043 0x2402e83a70de2 0x740108062803b)) (q (w 0x6c0b18005005a 0x640a18015003e 0x16007841f0026 0x113418184e50001) (w 0x3400280fb1166 0x90446540058012 0x1453080170ada 0x3ec52c8302801f))) (q (q (w 0x3f2002c005001e 0x24000c00d0002 0x4e2658004801f 0x84c04d84ad0079) (w 0x14452980df1926 0x1cb42bd80c500ae 0x4c40718073014a 0x3c3e9896100ea)) (q (w 0x4c00188ad1196 0x1a7465f401596ca 0x1c1c3a782470012 0x29c47a85370d1a) (w 0xf8403b889711da 0x1d440788d711c2 0x3c3e9800706fa 0x4c00280031196))))) (q (q (q (q (w 0xc00a8877001a 0x1d3c17940078026 0x1dc0038337123a 0x5447083e110ee) (w 0x4c002800311ae 0x3e2003c56d001a 0x4c00280ff023e 0x4c0038048801f)) (q (w 0x29a445d8854800f 0x1aac114891d0e42 0x1a00ac1770d4e 0x1a00bc00d0116) (w 0x18f4005401991e6 0x1912005c007002e 0x2c0a1801b8a32 0x4c00c8007002e))) (q (q (w 0x1d3c59e880a8017 0xf8428c8bb3159a 0x236c065805d0c8a 0x6400588d1114e) (w 0x1c00b80110ca6 0x2e0068013000a 0x5c00cc11310d5 0x29f401d400b8016)) (q (w 0x5c31e805b1186 0x14004800b000e 0x7e31d801d801a 0x202c08f801515e9) (w 0x229c1f080690ae6 0x1f343218a7d0b7e 0x239446d89a500ee 0x4400e801f111e)))) (q (q (q (w 0x140058007002e 0x5c00c800d0012 0x12003c3ab000b 0x1284015400b81b2) (w 0x2a4427581b914c6 0x1343228a9504a2 0x24081805d00e2 0x4600980050016)) (q (w 0xc5af80090002 0x262b680018026 0x2fc403c800f122d 0x2400085850006) (w 0x4c0028011000e 0x4006808a8003 0x6a001c00702c6 0x4005800309ca))) (q (w 0xe00088f30026 0x1432285970779 0x10006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h91 h92 h111 h115 h120 h122 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2756143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3969,(R u1 Z3 1),(R u1 Z3 1)⟩,Z818,Z1760,(R u120 Z2791 120)⟩,⟨⟨Z184,Z4082,Z184,Z184⟩,Z1076,(R u37 Z1961 37),Z3328⟩,⟨Z498,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2259,Z3609⟩,⟨Z651,Z1561,(R u127 (R u111 Z2428 111) 127),Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3997,(R u65 Z63 65),(R u65 Z63 65)⟩,Z898,Z1825,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z308,Z4104,Z308,Z308⟩,(R u85 Z1111 85),Z2042,Z3425⟩,⟨Z521,Z1447,(R u111 (R u101 Z2304 101) 111),Z3656⟩,⟨Z719,(R u127 Z1595 127),Z2541,Z3905⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z934 u81 81),(R u37 Z1875 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,Z1180,(R u121 Z2096 121),Z3467⟩,⟨Z560,Z1511,Z2346,Z3715⟩,⟨Z777,(R Z1653 u92 92),Z2649,Z3927⟩⟩,⟨⟨⟨Z156,Z4048,Z156,Z156⟩,Z1019,(R u37 Z1910 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z471,Z4145,Z471,Z471⟩,(R u120 Z1221 120),(R Z2168 u122 122),Z3524⟩,⟨Z604,Z1537,Z2375,Z3783⟩,⟨Z794,Z1726,(R u120 Z2690 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3973,(R u65 Z21 65),(R u65 Z21 65)⟩,Z822,Z1770,(R u120 Z2795 120)⟩,⟨⟨Z189,Z4086,Z189,Z189⟩,(R u21 Z1080 21),(R u101 Z1988 101),Z3339⟩,⟨Z502,Z1331,Z2263,Z3616⟩,⟨Z681,(R (R Z1579 u27 27) u63 63),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,Z908,(R Z1839 u44 44),(R u121 Z2939 121)⟩,⟨⟨Z333,Z4108,Z333,Z333⟩,(R u21 Z1130 21),Z2048,Z3434⟩,⟨(R u91 Z544 91),(R u85 Z1475 85),(R u101 Z2322 101),Z3663⟩,⟨Z724,(R u127 Z1599 127),(R (R Z2565 u49 49) u58 58),Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4035,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z962 u27 27),(R u101 Z1889 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,(R u121 Z2109 121),Z3500⟩,⟨(R Z587 u44 44),Z1515,Z2359,Z3746⟩,⟨Z782,(R (R Z1657 u92 92) u128 128),Z2656,Z3931⟩⟩,⟨⟨⟨Z161,Z4068,Z161,Z161⟩,(R Z1040 u92 92),(R u37 Z1915 37),(R u127 (R u111 Z3253 111) 127)⟩,⟨⟨Z475,(R Z4151 u115 115),Z475,Z475⟩,(R u120 Z1226 120),(R u111 Z2197 111),Z3547⟩,⟨(R Z614 u92 92),Z1541,(R u127 (R u111 Z2411 111) 127),Z3813⟩,⟨Z804,Z1732,(R Z2697 u115 115),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3979,(R u65 Z32 65),(R u65 Z32 65)⟩,Z826,Z1775,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R Z272 u5 5),(R Z4090 u115 115),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1086 21),(R u111 (R u101 Z1999 101) 111),Z3378⟩,⟨Z506,(R Z1339 u122 122),Z2267,Z3620⟩,⟨Z693,(R u91 Z1584 91),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3879⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,Z923,Z1865,(R u121 Z2943 121)⟩,⟨⟨Z375,Z4114,Z375,Z375⟩,(R u85 Z1156 85),Z2052,Z3445⟩,⟨(R u91 Z548 91),(R u85 Z1487 85),Z2333,Z3670⟩,⟨(R Z747 u47 47),(R (R Z1628 u28 28) u64 64),Z2586,Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z985 u81 81) u115 115),(R u101 Z1895 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u65 Z447 65),(R Z4134 u115 115),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1206 u56 56),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3510⟩,⟨(R (R Z591 u28 28) u44 44),Z1519,Z2366,Z3760⟩,⟨Z786,(R u37 (R u1 Z1672 1) 37),Z2663,Z3935⟩⟩,⟨⟨⟨Z175,(R Z4072 u115 115),Z175,Z175⟩,(R u21 Z1048 21),(R u101 Z1936 101),Z3318⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,(R u121 (R u91 Z1265 91) 121),Z2250,Z3566⟩,⟨Z619,Z1545,(R u111 Z2417 111),Z3830⟩,⟨Z808,Z1750,(R u101 (R u85 Z2745 85) 101),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3989,(R u1 Z42 1),(R u1 Z42 1)⟩,Z883,Z1800,(R u120 Z2889 120)⟩,⟨⟨Z288,Z4098,Z288,Z288⟩,(R u85 Z1107 85),Z2022,Z3399⟩,⟨Z513,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2271,Z3641⟩,⟨Z705,(R u127 Z1588 127),(R u111 Z2470 111),Z3897⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,Z929,Z1869,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z402,Z4118,Z402,Z402⟩,(R u85 Z1166 85),(R u120 Z2056 120),Z3454⟩,⟨(R u91 Z555 91),Z1500,Z2342,Z3708⟩,⟨(R u111 Z757 111),(R (R Z1632 u28 28) u64 64),(R Z2592 u122 122),Z3922⟩⟩,⟨⟨⟨Z149,(R Z4043 u115 115),Z149,Z149⟩,(R Z1011 u28 28),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z462,Z4139,Z462,Z462⟩,(R u120 Z1217 120),Z2156,Z3517⟩,⟨Z596,Z1530,Z2371,Z3776⟩,⟨Z790,(R u101 (R u65 Z1704 65) 101),(R u120 Z2686 120),Z3941⟩⟩,⟨⟨⟨Z179,Z4077,Z179,Z179⟩,(R u85 Z1060 85),(R u101 Z1940 101),Z3323⟩,⟨Z492,(R u121 (R u91 Z1277 91) 121),Z2255,Z3598⟩,⟨(R Z643 u5 5),Z1550,(R u127 (R u111 Z2424 111) 127),Z3860⟩,⟨Z814,Z1754,Z2771,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3970,(R u1 Z5 1),(R u1 Z5 1)⟩,Z819,Z1761,(R u120 Z2792 120)⟩,⟨⟨Z185,Z4083,Z185,Z185⟩,(R u21 Z1077 21),(R u37 Z1962 37),Z3331⟩,⟨Z499,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2260,Z3610⟩,⟨Z654,(R (R Z1575 u27 27) u63 63),(R u111 Z2430 111),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,Z899,Z1830,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z323 u5 5),Z4105,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1112 85),(R u120 Z2043 120),Z3427⟩,⟨(R Z538 u27 27),(R u21 Z1449 21),(R u101 Z2311 101),Z3658⟩,⟨Z721,(R u91 Z1596 91),Z2553,Z3906⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4029,(R u65 Z117 65),(R u65 Z117 65)⟩,Z936,(R u37 Z1879 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4125,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u121 Z2100 121),Z3488⟩,⟨Z565,Z1512,Z2348,Z3716⟩,⟨Z778,(R (R Z1654 u92 92) u128 128),Z2650,Z3928⟩⟩,⟨⟨⟨Z158,Z4065,Z158,Z158⟩,(R Z1036 u92 92),(R u37 Z1911 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z472,Z4146,Z472,Z472⟩,Z1222,(R Z2169 u122 122),Z3525⟩,⟨Z606,Z1538,Z2377,Z3786⟩,⟨Z795,Z1727,(R u120 Z2691 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,Z823,Z1771,Z2796⟩,⟨⟨Z191,Z4087,Z191,Z191⟩,(R u21 Z1081 21),(R u111 (R u101 Z1995 101) 111),Z3341⟩,⟨Z503,(R (R Z1336 u92 92) u122 122),Z2264,Z3617⟩,⟨Z690,(R u91 Z1580 91),(R (R Z2457 u44 44) u47 47),Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4013,(R u65 Z69 65),(R u65 Z69 65)⟩,Z920,(R Z1842 u44 44),(R u121 Z2940 121)⟩,⟨⟨Z334,Z4109,Z334,Z334⟩,(R u21 Z1131 21),(R u120 Z2049 120),Z3436⟩,⟨Z545,(R u85 Z1478 85),Z2329,Z3665⟩,⟨Z736,Z1606,(R Z2567 u58 58),Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z967 91),(R u101 Z1890 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1194,Z2117,Z3503⟩,⟨(R (R Z588 u28 28) u44 44),Z1516,Z2361,Z3747⟩,⟨Z783,(R (R Z1658 u92 92) u128 128),Z2657,Z3932⟩⟩,⟨⟨⟨Z172,Z4069,Z172,Z172⟩,(R Z1041 u92 92),(R u101 Z1932 101),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z478,(R Z4152 u115 115),Z478,Z478⟩,(R u120 Z1227 120),(R u111 Z2203 111),Z3548⟩,⟨(R Z615 u92 92),Z1542,(R u111 Z2413 111),Z3816⟩,⟨Z805,Z1734,(R u37 (R u21 Z2710 21) 37),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3981,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z827,Z1791,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z284,Z4091,Z284,Z284⟩,(R u85 Z1103 85),(R u101 Z2000 101),Z3382⟩,⟨Z507,(R (R Z1340 u92 92) u122 122),Z2268,Z3632⟩,⟨Z694,(R u91 Z1585 91),(R (R Z2461 u44 44) u64 64),Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4021,(R u1 Z90 1),(R u1 Z90 1)⟩,Z924,Z1866,(R u121 Z2944 121)⟩,⟨⟨Z378,Z4115,Z378,Z378⟩,(R u85 Z1157 85),(R u120 Z2053 120),Z3446⟩,⟨(R u91 Z550 91),(R u85 Z1488 85),Z2335,Z3689⟩,⟨(R Z748 u47 47),(R (R Z1629 u28 28) u64 64),(R Z2588 u122 122),Z3918⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,Z989,(R u101 Z1896 101),Z3158⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,Z1213,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3512⟩,⟨Z592,Z1525,Z2367,Z3762⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z2667,Z3937⟩⟩,⟨⟨⟨Z176,Z4073,Z176,Z176⟩,(R u21 Z1050 21),(R u101 Z1937 101),Z3319⟩,⟨⟨Z488,Z4159,Z488,Z488⟩,(R u121 Z1268 121),Z2251,Z3568⟩,⟨Z621,Z1546,(R u127 (R u111 Z2418 111) 127),Z3854⟩,⟨Z809,Z1751,(R u101 (R u85 Z2746 85) 101),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3990,(R u1 Z43 1),(R u1 Z43 1)⟩,Z894,(R Z1814 u115 115),(R u120 Z2891 120)⟩,⟨⟨Z289,Z4099,Z289,Z289⟩,(R u85 Z1108 85),Z2029,Z3412⟩,⟨Z516,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2273,Z3651⟩,⟨Z709,(R u127 Z1589 127),Z2474,Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4025,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z930 u81 81),Z1870,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z403,Z4119,Z403,Z403⟩,(R u85 Z1167 85),(R u120 Z2057 120),Z3456⟩,⟨Z556,Z1501,Z2343,Z3710⟩,⟨(R u111 Z763 111),Z1634,(R Z2593 u122 122),Z3923⟩⟩,⟨⟨⟨Z150,Z4044,Z150,Z150⟩,(R Z1013 u28 28),Z1905,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z463,(R Z4141 u115 115),Z463,Z463⟩,(R u120 Z1218 120),(R Z2164 u122 122),Z3519⟩,⟨Z598,Z1532,Z2372,Z3778⟩,⟨Z791,Z1712,Z2687,Z3943⟩⟩,⟨⟨⟨Z180,Z4079,Z180,Z180⟩,(R u85 Z1062 85),(R u101 Z1941 101),Z3324⟩,⟨Z495,Z1288,Z2256,Z3602⟩,⟨Z645,Z1551,(R u127 (R u111 Z2425 111) 127),Z3861⟩,⟨Z815,Z1755,(R Z2776 u56 56),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z820,Z1763,(R u120 Z2793 120)⟩,⟨⟨Z186,Z4084,Z186,Z186⟩,(R u21 Z1078 21),(R u101 Z1985 101),Z3333⟩,⟨Z500,(R (R Z1313 u25 25) u58 58),Z2261,Z3613⟩,⟨(R Z670 u69 69),(R (R Z1576 u27 27) u63 63),Z2435,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4003 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,Z1831,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z331,Z4106,Z331,Z331⟩,Z1128,Z2046,Z3432⟩,⟨(R u91 Z541 91),(R u21 Z1455 21),(R u111 (R u101 Z2316 101) 111),Z3660⟩,⟨Z722,(R u127 (R u91 Z1597 91) 127),(R (R Z2562 u49 49) u58 58),Z3907⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4031,(R u65 Z118 65),(R u65 Z118 65)⟩,Z943,(R u37 Z1880 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z411 1),(R Z4126 u115 115),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1187,(R u121 Z2102 121),Z3491⟩,⟨Z566,Z1513,Z2354,Z3735⟩,⟨Z780,(R (R Z1655 u92 92) u128 128),Z2651,Z3929⟩⟩,⟨⟨⟨Z159,Z4066,Z159,Z159⟩,(R Z1037 u92 92),(R u37 Z1912 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z473,(R Z4148 u115 115),Z473,Z473⟩,(R u120 Z1223 120),Z2170,Z3545⟩,⟨(R Z612 u92 92),Z1539,Z2379,Z3810⟩,⟨Z796,Z1728,(R u120 Z2692 120),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,Z824,Z1773,Z2797⟩,⟨⟨Z247,Z4088,Z247,Z247⟩,(R u21 Z1083 21),(R u101 Z1997 101),Z3372⟩,⟨Z504,(R (R Z1337 u92 92) u122 122),Z2265,Z3618⟩,⟨Z691,Z1582,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4017,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,(R Z1843 u44 44),(R u121 Z2941 121)⟩,⟨⟨Z336,Z4111,Z336,Z336⟩,(R u21 Z1132 21),Z2050,Z3437⟩,⟨(R u91 Z546 91),(R u85 Z1481 85),Z2330,Z3666⟩,⟨Z745,Z1608,Z2579,(R Z3911 u115 115)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z970 91),(R u101 Z1891 101),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z441 65),Z4131,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1199,Z2135,Z3506⟩,⟨(R (R Z589 u28 28) u44 44),Z1517,Z2362,Z3756⟩,⟨Z784,Z1659,Z2661,(R Z3933 u115 115)⟩⟩,⟨⟨⟨Z173,Z4070,Z173,Z173⟩,(R u21 Z1044 21),(R u101 Z1933 101),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z479,Z4156,Z479,Z479⟩,(R u120 Z1228 120),(R u111 Z2214 111),Z3551⟩,⟨(R Z616 u92 92),Z1543,(R u127 (R u111 Z2414 111) 127),Z3817⟩,⟨Z806,Z1735,(R u101 (R u85 Z2736 85) 101),Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,(R u21 (R u1 Z836 1) 21),Z1796,(R u120 Z2842 120)⟩,⟨⟨Z286,Z4093,Z286,Z286⟩,(R u85 Z1104 85),Z2011,Z3385⟩,⟨Z510,(R u91 Z1384 91),Z2269,Z3633⟩,⟨Z697,(R u127 (R u91 Z1586 91) 127),(R u111 Z2465 111),Z3895⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4022,(R u1 Z91 1),(R u1 Z91 1)⟩,Z926,Z1867,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z400,Z4116,Z400,Z400⟩,(R u85 Z1158 85),(R u120 Z2054 120),Z3447⟩,⟨Z551,(R u85 Z1493 85),Z2340,Z3690⟩,⟨(R Z749 u47 47),(R Z1630 u64 64),(R Z2589 u122 122),Z3919⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,Z995,(R u101 Z1898 101),Z3178⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,(R u120 Z1215 120),(R (R Z2142 u41 41) u58 58),Z3514⟩,⟨Z593,Z1527,Z2368,Z3763⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R u120 Z2684 120),Z3938⟩⟩,⟨⟨⟨Z177,Z4074,Z177,Z177⟩,(R u21 Z1052 21),(R u101 Z1938 101),Z3321⟩,⟨⟨Z489,Z4165,Z489,Z489⟩,(R u121 Z1271 121),Z2252,Z3569⟩,⟨Z622,Z1547,(R u127 (R u111 Z2420 111) 127),Z3858⟩,⟨Z811,Z1752,Z2753,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3993,(R u1 Z44 1),(R u1 Z44 1)⟩,Z896,(R Z1817 u115 115),(R u120 Z2892 120)⟩,⟨⟨Z300,Z4100,Z300,Z300⟩,(R u85 Z1109 85),(R Z2034 u56 56),Z3417⟩,⟨Z517,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2274,Z3653⟩,⟨Z713,(R u91 Z1591 91),(R Z2487 u128 128),Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z932 u81 81),(R u37 Z1873 37),Z3052⟩,⟨⟨Z404,Z4121,Z404,Z404⟩,(R u85 Z1168 85),Z2059,Z3458⟩,⟨(R u91 Z557 91),Z1504,Z2344,Z3712⟩,⟨(R u111 Z768 111),Z1635,(R Z2617 u49 49),Z3925⟩⟩,⟨⟨⟨Z151,Z4045,Z151,Z151⟩,(R Z1014 u28 28),(R u37 Z1906 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z469,Z4142,Z469,Z469⟩,Z1219,(R Z2166 u122 122),Z3521⟩,⟨Z600,Z1533,Z2373,Z3780⟩,⟨Z792,Z1723,Z2688,Z3944⟩⟩,⟨⟨⟨Z182,Z4080,Z182,Z182⟩,(R u85 Z1066 85),Z1957,Z3325⟩,⟨Z496,Z1305,Z2257,Z3603⟩,⟨Z647,Z1553,(R u111 Z2426 111),Z3862⟩,⟨Z816,Z1756,(R Z2777 u56 56),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3972,(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,Z1765,(R u120 Z2794 120)⟩,⟨⟨Z187,Z4085,Z187,Z187⟩,(R u21 Z1079 21),(R u111 (R u101 Z1986 101) 111),Z3337⟩,⟨Z501,(R (R Z1314 u28 28) u58 58),Z2262,Z3615⟩,⟨Z671,(R (R Z1578 u27 27) u63 63),Z2450,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,Z904,Z1837,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z332,(R Z4107 u115 115),Z332,Z332⟩,Z1129,(R u120 Z2047 120),Z3433⟩,⟨Z542,(R u21 Z1461 21),(R u111 (R u101 Z2317 101) 111),Z3661⟩,⟨Z723,(R u127 (R u91 Z1598 91) 127),(R (R Z2563 u49 49) u58 58),Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4032,(R u65 Z125 65),(R u65 Z125 65)⟩,Z946,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1188,(R u121 Z2106 121),Z3498⟩,⟨(R Z586 u28 28),Z1514,Z2356,Z3745⟩,⟨Z781,(R Z1656 u128 128),Z2655,Z3930⟩⟩,⟨⟨⟨Z160,Z4067,Z160,Z160⟩,(R Z1039 u92 92),(R u37 Z1913 37),(R u127 (R u111 Z3251 111) 127)⟩,⟨⟨Z474,(R Z4149 u115 115),Z474,Z474⟩,(R u120 Z1224 120),(R (R (R Z2192 u41 41) u44 44) u47 47),Z3546⟩,⟨Z613,Z1540,(R u111 Z2409 111),Z3811⟩,⟨Z797,Z1729,Z2693,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3978,(R u65 Z27 65),(R u65 Z27 65)⟩,Z825,Z1774,Z2804⟩,⟨⟨(R Z270 u5 5),(R Z4089 u115 115),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1085 21),(R u111 (R u101 Z1998 101) 111),Z3376⟩,⟨Z505,(R (R Z1338 u92 92) u122 122),Z2266,Z3619⟩,⟨Z692,(R u127 Z1583 127),(R (R Z2459 u47 47) u64 64),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4019,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,(R Z1844 u44 44),(R u121 Z2942 121)⟩,⟨⟨(R Z352 u69 69),Z4112,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1140 21),(R u120 Z2051 120),Z3439⟩,⟨Z547,(R u85 Z1482 85),Z2332,Z3668⟩,⟨(R Z746 u47 47),Z1620,Z2583,Z3915⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z979 91),(R u101 Z1894 101),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z443 65),Z4133,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1205 u56 56),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3509⟩,⟨(R (R Z590 u28 28) u44 44),Z1518,Z2365,Z3759⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),Z2662,Z3934⟩⟩,⟨⟨⟨Z174,Z4071,Z174,Z174⟩,(R u21 Z1046 21),(R u101 Z1934 101),Z3317⟩,⟨⟨Z484,Z4157,Z484,Z484⟩,Z1229,(R Z2220 u123 123),Z3564⟩,⟨(R Z617 u92 92),Z1544,(R u127 (R u111 Z2416 111) 127),Z3823⟩,⟨Z807,Z1749,(R u101 (R u85 Z2742 85) 101),(R Z3954 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3987,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z842 1) 21),Z1798,(R u120 Z2886 120)⟩,⟨⟨Z287,Z4097,Z287,Z287⟩,(R u85 Z1106 85),Z2016,Z3386⟩,⟨Z512,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2270,Z3635⟩,⟨Z700,Z1587,(R u111 Z2468 111),Z3896⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,Z927,Z1868,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z401,(R Z4117 u115 115),Z401,Z401⟩,(R u85 Z1159 85),Z2055,Z3452⟩,⟨(R u91 Z554 91),Z1496,Z2341,Z3692⟩,⟨Z751,(R (R Z1631 u28 28) u64 64),(R Z2591 u122 122),Z3920⟩⟩,⟨⟨⟨Z147,Z4042,Z147,Z147⟩,Z1001,(R u101 Z1901 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z460,Z4138,Z460,Z460⟩,Z1216,(R (R Z2143 u44 44) u58 58),Z3515⟩,⟨Z595,Z1529,Z2370,Z3764⟩,⟨Z789,(R u101 (R u65 Z1703 65) 101),(R u120 Z2685 120),Z3940⟩⟩,⟨⟨⟨Z178,Z4076,Z178,Z178⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z3322⟩,⟨Z491,(R u121 (R u91 Z1274 91) 121),Z2253,Z3570⟩,⟨(R Z639 u5 5),Z1548,(R u111 Z2421 111),Z3859⟩,⟨Z813,Z1753,Z2770,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3995,(R u65 Z62 65),(R u65 Z62 65)⟩,Z897,Z1818,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z305,Z4103,Z305,Z305⟩,(R u85 Z1110 85),(R Z2035 u56 56),Z3418⟩,⟨Z519,(R (R u91 Z1393 91) u123 123),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3654⟩,⟨Z718,(R u127 (R u91 Z1592 91) 127),(R (R Z2537 u81 81) u115 115),Z3903⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4027 u115 115),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z933 u81 81),(R u37 Z1874 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z405,Z4122,Z405,Z405⟩,(R u85 Z1171 85),(R u121 Z2093 121),Z3460⟩,⟨(R u91 Z558 91),Z1507,Z2345,Z3713⟩,⟨(R u111 Z770 111),Z1646,Z2647,Z3926⟩⟩,⟨⟨⟨Z155,Z4047,Z155,Z155⟩,(R Z1015 u28 28),(R u37 Z1907 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z470,Z4143,Z470,Z470⟩,Z1220,(R Z2167 u122 122),Z3522⟩,⟨Z602,Z1536,Z2374,Z3782⟩,⟨Z793,Z1724,Z2689,Z3946⟩⟩,⟨⟨⟨Z183,Z4081,Z183,Z183⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1959 37),Z3327⟩,⟨Z497,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2258,Z3608⟩,⟨Z648,Z1556,(R u127 (R u111 Z2427 111) 127),Z3863⟩,⟨Z817,Z1758,(R u120 Z2790 120),Z3968⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2610326 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17046986878) (lf 286725) (lf 286725)) (lf 101716168319113) (lf 15906480325) (lf 139104127525053)) (node (node (lf 110512261243017) (lf 15772221512) (lf 110512261243017) (lf 110512261243017)) (lf 797232803100295312) (lf 122060220711062) (lf 3211559)) (node (lf 47832446984199) (lf 4094009373) (lf 123710025097375) (lf 3375457)) (node (lf 123705863954589) (lf 7822338331541218279556) (lf 16980484301) (lf 15771828248))) (node (node (node (lf 2483134469) (lf 12080144436) (lf 2483134469) (lf 2483134469)) (lf 1532067) (lf 14966972615) (lf 1153061709118554302)) (node (node (lf 113810124955783) (lf 136353804124246) (lf 113810124955783) (lf 113810124955783)) (lf 846777897163571364) (lf 53332555767885) (lf 3424565)) (node (lf 118209782145159) (lf 8523341883) (lf 193520556818512) (lf 3342703)) (node (lf 1351717) (lf 127007083520135) (lf 140203773452463) (lf 15771861020))) (node (node (node (lf 10134560903) (lf 117659958689846) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 123709085573265) (lf 3187075)) (node (node (lf 1466515) (lf 16912449643) (lf 1466515) (lf 1466515)) (lf 855784546461073558) (lf 123709890863261) (lf 3178821)) (node (lf 102815008792731) (lf 140200551833759) (lf 61029942616103) (lf 3441023)) (node (lf 56628540203047) (lf 12101532530700077023240) (lf 140753327751344) (lf 10604077086))) (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 14698569875) (lf 3277079)) (node (lf 14295474309) (lf 4094124059) (lf 69825498701911) (lf 3178833)) (node (lf 12684894365) (lf 1728707) (lf 57731273269289) (lf 139647641436176)) (node (lf 8486322024707295297670) (lf 1925325) (lf 2097401) (lf 14227767331)))) (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 828755251310133384) (lf 15906480269) (lf 1139548160517701820)) (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 12282388627) (lf 14967087323) (lf 3424553)) (node (lf 87421443301511) (lf 103916399665309) (lf 140202699612319) (lf 3514795)) (node (lf 88521223381137) (lf 56630687899719) (lf 69826438291535) (lf 86871887822876))) (node (node (node (lf 11074084997) (lf 117659824472116) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 16040714383) (lf 141304359002361)) (node (node (lf 10035389090457605750792) (lf 15033262176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 170428463505446) (lf 53332555702301) (lf 3424567)) (node (lf 153933305790472) (lf 4228243487) (lf 9445746397716005126304) (lf 3424633)) (node (lf 99517413531813) (lf 8486466157489772093634) (lf 16040960209) (lf 10603487262))) (node (node (node (lf 13355835527) (lf 15772074038) (lf 13355835527) (lf 13355835527)) (lf 3288719375) (lf 114912724066449) (lf 3260675)) (node (node (lf 12147957907) (lf 138555109113976) (lf 12147957907) (lf 12147957907)) (lf 101717107875993) (lf 139103053717661) (lf 3293511)) (node (lf 981886983952621714) (lf 1144019321196232862) (lf 1612349146718330918) (lf 85771570872336)) (node (lf 100617059377319) (lf 114912455614601) (lf 1859795) (lf 139648580960286))) (node (node (node (lf 84122371432583) (lf 1925315) (lf 84122371432583) (lf 84122371432583)) (lf 3288719401) (lf 14832804037) (lf 3473689)) (node (lf 954848893111255172) (lf 16845873339) (lf 69825498701855) (lf 3424597)) (node (lf 10551960982613777399822) (lf 42336097181701) (lf 1941739) (lf 10939990040)) (node (lf 10920688686960707141640) (lf 1794243) (lf 17181909176) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 123156577386536) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 7449747535) (lf 210015244632158)) (node (node (lf 774704907479523460) (lf 15772319828) (lf 774704907479523460) (lf 774704907479523460)) (lf 169328817643556) (lf 14967070931) (lf 3162411)) (node (lf 118207768879239) (lf 139100905971885) (lf 140202699514015) (lf 3457383)) (node (lf 1008894837687255184) (lf 98530627489893313900199942) (lf 13503584176538449985582) (lf 98966515908636))) (node (node (node (lf 1351813) (lf 15772057652) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 53331750395977) (lf 141304358969569)) (node (node (lf 7674638247921714299016) (lf 139653010145376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107957927) (lf 123709890978005) (lf 3277117)) (node (lf 88520954929289) (lf 69823216705567) (lf 15906660549) (lf 3539321)) (node (lf 11342749829) (lf 1646665) (lf 17248919761) (lf 100066161770526))) (node (node (node (lf 7305658333200028598407) (lf 13422362691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449600047) (lf 14027399313) (lf 3416479)) (node (lf 14295670931) (lf 136901614280873) (lf 9298167940976811344028) (lf 3490121)) (node (lf 1279072875734867994) (lf 175926021685296) (lf 127008828350631) (lf 98965710602256)) (node (lf 127005875314855) (lf 110514207752328) (lf 1024121) (lf 12080930868))) (node (node (node (lf 110511187370119) (lf 16913031292) (lf 110511187370119) (lf 110511187370119)) (lf 11215841098488869093392) (lf 188022797295686) (lf 3293467)) (node (lf 47830433718291) (lf 9224227824150620029082) (lf 105785658223678075989245982) (lf 3473751)) (node (lf 7010483411371519295630) (lf 13758963909) (lf 1941613) (lf 10201096216)) (node (lf 10920940892388331913224) (lf 6241787981) (lf 17114816731) (lf 1925155)))) (node (node (node (node (lf 873787397950718084) (lf 136350717116456) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925293) (lf 14027448519) (lf 141304358985951)) (node (node (lf 96216999387271) (lf 123159664394326) (lf 96216999387271) (lf 96216999387271)) (lf 103916265447589) (lf 1810525) (lf 3326251)) (node (lf 118209782145171) (lf 1135011022429847708) (lf 53332690051153) (lf 3211631)) (node (lf 1351843) (lf 127007486189767) (lf 17114718415) (lf 116558702215196))) (node (node (node (lf 1543577607) (lf 12214362166) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 123709085573321) (lf 17249050849)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 855785096552530086) (lf 139103053766813) (lf 3440961)) (node (lf 1269787) (lf 140200551866551) (lf 15168209060) (lf 3416479)) (node (lf 1368103) (lf 57729796874249) (lf 140753462198448) (lf 116558836432926))) (node (node (node (lf 13745036271621) (lf 14362001475) (lf 13745036271621) (lf 13745036271621)) (lf 12819226791) (lf 14698586323) (lf 3547567)) (node (lf 12147957893) (lf 1116994424628740264) (lf 53332690034775) (lf 3244363)) (node (lf 10537361549) (lf 565315) (lf 127008761233574) (lf 117657408552976)) (node (lf 127005875298439) (lf 12175328519692063703106) (lf 1024053) (lf 1335363))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 97318390276241) (lf 122609976631447) (lf 3440925)) (node (lf 30238247673863) (lf 8389107771) (lf 123710025162959) (lf 3293533)) (node (lf 8191210140627843072142) (lf 14295867589) (lf 1941677) (lf 117657945423896)) (node (lf 97318121824393) (lf 14027432133) (lf 2072701) (lf 16644333688))))) (node (node (node (node (node (lf 286727) (lf 98967321215016) (lf 286727) (lf 286727)) (lf 6789194545579406164104) (lf 13758931085) (lf 1153060609606910172)) (node (node (lf 6198790635083801870468) (lf 136352864600136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12282405043) (lf 999917328870719638) (lf 3227943)) (node (lf 84023517546408279781031942) (lf 8389107757) (lf 140202833862815) (lf 3408225)) (node (lf 88521357598865) (lf 1630279) (lf 16980484269) (lf 136349643374616))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (lf 1925307) (lf 16040714439) (lf 1153061709118423230)) (node (node (lf 113811198828687) (lf 138552827412566) (lf 113811198828687) (lf 113811198828687)) (lf 1499191) (lf 68725987057749) (lf 3522869)) (node (lf 6715326495144419672198) (lf 4228309039) (lf 193520556802128) (lf 3482023)) (node (lf 29140078370853) (lf 127008023109831) (lf 131407143362735) (lf 136349911810076))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 14027448465) (lf 3195139)) (node (node (lf 1728659) (lf 16913358972) (lf 1728659) (lf 1728659)) (lf 101717107974313) (lf 139103322218653) (lf 3227973)) (node (lf 120407194837147) (lf 140200551768223) (lf 57731273252903) (lf 3506559)) (node (lf 56628540137479) (lf 12101532530700077006856) (lf 2056419) (lf 15771877406))) (node (node (node (lf 40134926016521) (lf 15436636262) (lf 40134926016521) (lf 40134926016521)) (lf 16040452239) (lf 8043744303020015894674) (lf 3375385)) (node (lf 14295670941) (lf 12819341499) (lf 53332690001951) (lf 3293521)) (node (lf 8117414157133615939724) (lf 1859779) (lf 66527500509225) (lf 85772107743256)) (node (lf 1384489) (lf 1695939) (lf 17181909176) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 828759099802173576) (lf 8707854109071898083468) (lf 1153060608667254972)) (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 12550824083) (lf 14832853203) (lf 3457321)) (node (lf 100615985504407) (lf 139100906021045) (lf 140202699579599) (lf 3539297)) (node (lf 123705863938201) (lf 47833655336967) (lf 69826438291503) (lf 10469269532))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 8781650092566125265038) (lf 17249067261)) (node (node (lf 114909770817679) (lf 15772418144) (lf 114909770817679) (lf 114909770817679)) (lf 170428463505430) (lf 68725987057693) (lf 3473719)) (node (lf 18790686728) (lf 8523341871) (lf 1153045214564843680) (lf 3449251)) (node (lf 11611218085) (lf 7896134315035445444742) (lf 16040960177) (lf 10940039198))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 15101206733) (lf 3293443)) (node (node (lf 14295441555) (lf 139654620758136) (lf 14295441555) (lf 14295441555)) (lf 136901614297257) (lf 139103053652125) (lf 3375433)) (node (lf 1286173) (lf 175926021685296) (lf 1612345848116068390) (lf 86871082516496)) (node (lf 96218610196615) (lf 114362699792580) (lf 1859763) (lf 11274616867))) (node (node (node (lf 92918464454791) (lf 16643981379) (lf 92918464454791) (lf 92918464454791)) (lf 3288703017) (lf 120960574963908) (lf 3490073)) (node (lf 1237015) (lf 12819325083) (lf 69825364451415) (lf 3539285)) (node (lf 122606352326799) (lf 46734143692805) (lf 1958123) (lf 92369177608216)) (node (lf 10920940892388331929636) (lf 1053962173398220994) (lf 17114833147) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 126455112319016) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 6375989319) (lf 210015244632126)) (node (node (lf 918828892453707908) (lf 136353669906516) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716973740197) (lf 16846151899) (lf 3244331)) (node (lf 118209782161559) (lf 139100905971869) (lf 8265145767599913156766) (lf 3539303)) (node (lf 1335331) (lf 98531217785703672605851654) (lf 17114718439) (lf 100066027552796))) (node (node (node (lf 1613957) (lf 136351522422836) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 53331750363153) (lf 17249067233)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105015777091751) (lf 139103322218715) (lf 3350935)) (node (lf 12416458905) (lf 69823216672815) (lf 15235326117) (lf 3187075)) (node (lf 12148121765) (lf 57729796874311) (lf 17248919729) (lf 10603749406))) (node (node (node (lf 1122313) (lf 13423370312) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 15101206673) (lf 3449251)) (node (lf 10537345157) (lf 136901614280857) (lf 9298167940976811278492) (lf 3539273)) (node (lf 1279072875734867980) (lf 21475344432) (lf 131407143297191) (lf 100065222246416)) (node (lf 127004935774343) (lf 114362699792520) (lf 991317) (lf 12214255651))) (node (node (node (lf 110512261111943) (lf 17046683715) (lf 110512261111943) (lf 110512261111943)) (lf 97318524493969) (lf 188022797295638) (lf 3326235)) (node (lf 17044108140551) (lf 1548349) (lf 123710025195735) (lf 3490135)) (node (lf 8191075032088930599054) (lf 112713432342661) (lf 1639370194860736556) (lf 13087473688)) (node (lf 97318121824421) (lf 7315529805) (lf 17114816699) (lf 1335403)))) (node (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (lf 1433763) (lf 14966989007) (lf 141304358756543)) (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 12685090997) (lf 53332555817045) (lf 3178801)) (node (lf 100615985488007) (lf 1564735) (lf 1585320401457348688) (lf 3244399)) (node (lf 1368227) (lf 113812943986823) (lf 17114718383) (lf 117658213859356))) (node (node (node (lf 2617434119) (lf 13087719478) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 14027448521) (lf 17249018081)) (node (node (lf 1812127763) (lf 139653412798566) (lf 1812127763) (lf 1812127763)) (lf 855785096552530070) (lf 123709890928845) (lf 3506497)) (node (lf 10404369013426366930962) (lf 140200551866527) (lf 129757540286628) (lf 3506557)) (node (lf 56628003282983) (lf 12101532530700077023300) (lf 130857723101360) (lf 117658348077086))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 11745419407) (lf 14295916691) (lf 3383707)) (node (lf 14295441541) (lf 1116994424628641944) (lf 69825498701915) (lf 3260747)) (node (lf 12684861595) (lf 581699) (lf 130857387475110) (lf 123154966773776)) (node (lf 6715398561535624495238) (lf 1695949) (lf 696373) (lf 1597603))) (node (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 11879686313) (lf 122060220809414) (lf 3522845)) (node (lf 47830433718279) (lf 4094074925) (lf 140202833862871) (lf 3342685)) (node (lf 8191210140077751713934) (lf 117111747289221) (lf 16980484301) (lf 123155503644696)) (node (lf 101716168335497) (lf 14832771277) (lf 1711436585126035516) (lf 16912449571))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802173604) (lf 15906611405) (lf 1153060609606910140)) (node (node (lf 86321394720901) (lf 138551887888456) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 1794139) (lf 3309863)) (node (lf 100615582834835) (lf 8389107741) (lf 140202699612375) (lf 3440993)) (node (lf 123705863954585) (lf 47834058006599) (lf 15906480301) (lf 138548666662936))) (node (node (node (lf 9463472261) (lf 109963242962996) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 13893165199) (lf 1153061708313116862)) (node (node (lf 927837190414786694) (lf 139652339056726) (lf 927837190414786694) (lf 927837190414786694)) (lf 34638307581975) (lf 53332555767837) (lf 3359031)) (node (lf 1253401) (lf 4228309023) (lf 1153045214564942032) (lf 3252619)) (node (lf 24741763391493) (lf 118211393151111) (lf 9372022478413690945710) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 123709085556937) (lf 3227907)) (node (node (lf 14161240211) (lf 17046683755) (lf 14161240211) (lf 14161240211)) (lf 101717107974297) (lf 139103053717709) (lf 3342661)) (node (lf 120409073901723) (lf 860289795624386718) (lf 61029808136231) (lf 3539327)) (node (lf 88858040197222780681601030) (lf 114912455614661) (lf 2056403) (lf 136350046027806))) (node (node (node (lf 40134926082057) (lf 1925187) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715618958) (lf 1744981) (lf 3408153)) (node (lf 14295670917) (lf 12685107379) (lf 69825498701903) (lf 3375445)) (node (lf 1302559) (lf 1613893) (lf 893035) (lf 86871619387416)) (node (lf 57727649128487) (lf 1794255) (lf 17181909176) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 116559507521576) (lf 1597573) (lf 1597573)) (lf 828759099802157192) (lf 1695823) (lf 2089087)) (node (node (lf 112710479093893) (lf 126458065109076) (lf 112710479093893) (lf 112710479093893)) (lf 6863008549520194945170) (lf 16846135515) (lf 3506473)) (node (lf 118208171548823) (lf 139100906021021) (lf 122609976598687) (lf 3359079)) (node (lf 123705863905425) (lf 56630687948871) (lf 69826438094895) (lf 10940022812))) (node (node (node (lf 11074117765) (lf 126455917625396) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 1712209) (lf 141304359002337)) (node (node (lf 6493974569610265067656) (lf 136354475212896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 170427993604118) (lf 68725718491165) (lf 3506487)) (node (lf 10805780631) (lf 8523341855) (lf 1153045214430625952) (lf 3473785)) (node (lf 99517145063557) (lf 8486430125394151096454) (lf 17248936145) (lf 92369580261406))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 14027432081) (lf 3326211)) (node (node (lf 12147990675) (lf 139654889193596) (lf 12147990675) (lf 12147990675)) (lf 136901614297241) (lf 9298167940976811344076) (lf 3424585)) (node (lf 1279055281468424204) (lf 175926021685296) (lf 13208364209916567142438) (lf 9663963152)) (node (lf 127005338443943) (lf 936859236700815496) (lf 1728691) (lf 11275624488))) (node (node (node (lf 110510650499207) (lf 16644595832) (lf 110510650499207) (lf 110510650499207)) (lf 3288702993) (lf 1761367) (lf 3522841)) (node (lf 17044108140563) (lf 16845889723) (lf 69825364418639) (lf 3359063)) (node (lf 122608365609119) (lf 11953868503918561476612) (lf 1925347) (lf 98966247473176)) (node (lf 10920940888539839889416) (lf 1679437) (lf 16980599003) (lf 15435874339)))) (node (node (node (node (lf 1335443) (lf 11275165736) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 7449731143) (lf 210015244501054)) (node (node (lf 1171471) (lf 138552693194836) (lf 1171471) (lf 1171471)) (lf 12416622771) (lf 14698569883) (lf 3260715)) (node (lf 100615985488019) (lf 139100905906333) (lf 9371954918371161129118) (lf 3178861)) (node (lf 303139) (lf 98531217821735768159698950) (lf 16040911055) (lf 13087506460))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 12396576851988690042896) (lf 17249050873)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101717107859607) (lf 139103053766869) (lf 3375425)) (node (lf 12416393353) (lf 69823216672799) (lf 15839543492) (lf 3219847)) (node (lf 12148056197) (lf 44535120453641) (lf 15906513073) (lf 13087522846))) (node (node (node (lf 22541666164743) (lf 14227767363) (lf 22541666164743) (lf 22541666164743)) (lf 12819243183) (lf 8265082710607389065360) (lf 3482023)) (node (lf 12147990681) (lf 136901614182553) (lf 9298167940976408625308) (lf 3162443)) (node (lf 10805813403) (lf 21475328048) (lf 130857387704518) (lf 109960827043856)) (node (lf 100617059360903) (lf 114362699776136) (lf 991285) (lf 12215148598))) (node (node (node (lf 110510650499205) (lf 17047249022) (lf 110510650499205) (lf 110510650499205)) (lf 11879702697) (lf 188022327394326) (lf 3375389)) (node (lf 30238650343447) (lf 4094124085) (lf 140202833862875) (lf 3539287)) (node (lf 8191210140627843104918) (lf 14295834821) (lf 2072813) (lf 109961363914776)) (node (lf 101716168335525) (lf 5436448781) (lf 16846119099) (lf 1925283)))) (node (node (node (node (lf 872488965) (lf 139649252048936) (lf 872488965) (lf 872488965)) (lf 1532079) (lf 16040730831) (lf 140203773386943)) (node (node (lf 113810124972175) (lf 14362173526) (lf 113810124972175) (lf 113810124972175)) (lf 12416622757) (lf 68725987057755) (lf 3211569)) (node (lf 118208171532423) (lf 4228341815) (lf 193520556818524) (lf 3285391)) (node (lf 1466531) (lf 127008023060679) (lf 16040714415) (lf 123155772080156))) (node (node (node (lf 4764917767) (lf 109963377180726) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 114912858284177) (lf 1157564759124410592)) (node (node (lf 1237139) (lf 16643981419) (lf 1237139) (lf 1237139)) (lf 828762948696850582) (lf 139103322218709) (lf 3522881)) (node (lf 10404369013426501148690) (lf 105015642808479) (lf 15839297700) (lf 3359103)) (node (lf 56628540153895) (lf 12101424440460528091144) (lf 1153052362329948336) (lf 123155906297886))) (node (node (node (lf 40133852209157) (lf 15033172035) (lf 40133852209157) (lf 40133852209157)) (lf 16040452263) (lf 14698602707) (lf 3326217)) (node (lf 14295670937) (lf 1116994424494424216) (lf 53332690034719) (lf 3293515)) (node (lf 103914386186381) (lf 1614019) (lf 66527500755017) (lf 136349106503696)) (node (lf 8486322024707362447522) (lf 1679555) (lf 2039929) (lf 13422362659))) (node (node (node (lf 92919001391241) (lf 126457259802696) (lf 92919001391241) (lf 92919001391241)) (lf 11879686289) (lf 122060220809366) (lf 3490079)) (node (lf 47832447000599) (lf 4094074909) (lf 123710025162911) (lf 3211615)) (node (lf 88521357631641) (lf 13758931077) (lf 16980484269) (lf 126454038577176)) (node (lf 101716705222821) (lf 15906513101) (lf 141304224653533) (lf 16912769148))))) (node (node (node (node (node (lf 1106053) (lf 11274838056) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 14832738445) (lf 1153060609606779068)) (node (node (lf 112709673787525) (lf 139651399532616) (lf 112709673787525) (lf 112709673787525)) (lf 12550856883) (lf 6241869851) (lf 3375401)) (node (lf 118207768879251) (lf 95509714816837451367415836) (lf 122610245099679) (lf 3490145)) (node (lf 123705863954577) (lf 56630151028807) (lf 1957999) (lf 139648178307096))) (node (node (node (lf 1122437) (lf 116560312827956) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 16040845519) (lf 1148555359906676926)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 1396149973036613654) (lf 68725987057741) (lf 3408183)) (node (lf 18790686742) (lf 8523341879) (lf 1153045214564941984) (lf 3375481)) (node (lf 29139809902597) (lf 127008023044231) (lf 17248936173) (lf 139648446742556))) (node (node (node (lf 11208351879) (lf 12214689846) (lf 11208351879) (lf 11208351879)) (lf 4228259887) (lf 14027432137) (lf 3252619)) (node (node (lf 10537345171) (lf 17047576702) (lf 10537345171) (lf 10537345171)) (lf 136901614297269) (lf 121510330736797) (lf 3227975)) (node (lf 981886983818403986) (lf 1144019321196298414) (lf 1612349146718330950) (lf 83572547584016)) (node (lf 88859811084653856798556166) (lf 110514274869385) (lf 2056371) (lf 138549069316126))) (node (node (node (lf 79791760533807327459983364) (lf 1597547) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 186923151433796) (lf 3424537)) (node (lf 810733705035399300) (lf 12685107355) (lf 53332689936415) (lf 3391829)) (node (lf 10551960982613777399830) (lf 46734412161093) (lf 909419) (lf 10200834072)) (node (lf 57727112241161) (lf 1925327) (lf 2039992) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 385059) (lf 5436465223) (lf 69826438225983)) (node (node (lf 112711552966797) (lf 14227955796) (lf 112711552966797) (lf 112711552966797)) (lf 1482805) (lf 14832853147) (lf 3522857)) (node (lf 100615582834823) (lf 103915996946589) (lf 140202699579551) (lf 3424615)) (node (lf 1008894837821505680) (lf 56630687883271) (lf 13503516619794991923246) (lf 92369446043676))) (node (node (node (lf 13221601413) (lf 12080472116) (lf 13221601413) (lf 13221601413)) (lf 4094009381) (lf 53331750412361) (lf 17249067257)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396149973036613654) (lf 105181121517887267174711324) (lf 3522871)) (node (lf 12416393367) (lf 69823216705591) (lf 1892579) (lf 3506553)) (node (lf 12148088997) (lf 8486466157489704943750) (lf 17248936113) (lf 98966650126366))) (node (node (node (lf 13356032135) (lf 139650191573046) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 15101206729) (lf 3350935)) (node (lf 14295474323) (lf 101716973658265) (lf 8265136760400524181660) (lf 3457353)) (node (lf 1279072873654468620) (lf 21475344444) (lf 1612349146650951718) (lf 92368640737296)) (node (lf 100616656707719) (lf 936859236700815496) (lf 137454121795762) (lf 12080021539))) (node (node (node (lf 92919001325703) (lf 16912449603) (lf 92919001325703) (lf 92919001325703)) (lf 3288670225) (lf 52232641372183) (lf 3244315)) (node (lf 30238247673875) (lf 16845856923) (lf 69825364418591) (lf 3424599)) (node (lf 122608365592731) (lf 117111747322053) (lf 2056427) (lf 100065759117336)) (node (lf 10920940892388331929608) (lf 5436448837) (lf 16980598971) (lf 15436374118)))) (node (node (node (node (lf 1597587) (lf 15771959336) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 7449862223) (lf 1720444884026638398)) (node (node (lf 87420906365063) (lf 139652204838996) (lf 87420906365063) (lf 87420906365063)) (lf 103915996995749) (lf 9224371956933029675162) (lf 3309867)) (node (lf 118208171532435) (lf 851282596235411612) (lf 1843297) (lf 3309933)) (node (lf 319523) (lf 118211393167559) (lf 16040911023) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 139650057355316) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 12396644407632502292496) (lf 141304224751841)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015642742935) (lf 121510733455517) (lf 3408193)) (node (lf 828750302635278472) (lf 105015911309471) (lf 15839543460) (lf 3391869)) (node (lf 6641602578041397330052) (lf 57729259986953) (lf 140753462198480) (lf 109961766567966))) (node (node (node (lf 40133852209159) (lf 14228676692) (lf 40133852209159) (lf 40133852209159)) (lf 16040468655) (lf 14430150867) (lf 3514795)) (node (lf 14295474329) (lf 833265998702641304) (lf 1826911) (lf 3195211)) (node (lf 121506840682651) (lf 1597507) (lf 130857387704486) (lf 116557896908816)) (node (lf 127005875364007) (lf 647245) (lf 1024085) (lf 1597475))) (node (node (node (lf 92919001325701) (lf 116561655005256) (lf 92919001325701) (lf 92919001325701)) (lf 11879702673) (lf 1540282755446259734) (lf 3391773)) (node (lf 47830836387863) (lf 4094124061) (lf 123710025195679) (lf 3277149)) (node (lf 8191210140627843104910) (lf 13490495621) (lf 1941709) (lf 116558433779736)) (node (lf 101716705222823) (lf 6241755205) (lf 9372081034554964132026) (lf 16643981347)))) (node (node (node (node (lf 4630585349) (lf 100067638165556) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 14027448463) (lf 1153061709118554334)) (node (node (lf 96217938911367) (lf 15772336214) (lf 96217938911367) (lf 96217938911367)) (lf 12685058213) (lf 53332555816989) (lf 3391797)) (node (lf 118209782210711) (lf 4228341791) (lf 1585320401457348688) (lf 3309935)) (node (lf 1859747) (lf 118210990497927) (lf 140203773452495) (lf 126454307012636))) (node (node (node (lf 4765048839) (lf 116560447045686) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 15101206735) (lf 3162371)) (node (node (lf 1269907) (lf 16644923512) (lf 1269907) (lf 1269907)) (lf 855785096552431766) (lf 139103322218701) (lf 3547567)) (node (lf 87421711769747) (lf 140200551833775) (lf 1892455) (lf 3383707)) (node (lf 56627600613383) (lf 12101532526851584983048) (lf 140753461969072) (lf 126454441230366))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 12819226767) (lf 14430134419) (lf 3522833)) (node (lf 12147990661) (lf 4228358203) (lf 53332690001999) (lf 3342667)) (node (lf 10805813389) (lf 1630403) (lf 66527500754985) (lf 138548129792016)) (node (lf 8486285992611741450374) (lf 1794253) (lf 25233924200) (lf 13423108168))) (node (node (node (lf 110511187435657) (lf 13422649416) (lf 110511187435657) (lf 110511187435657)) (lf 11879653521) (lf 118211594469526) (lf 3522847)) (node (lf 47832447049751) (lf 8389107765) (lf 140202833862863) (lf 3318163)) (node (lf 88521357631633) (lf 14295801989) (lf 15906480301) (lf 10201423896)) (node (lf 97318121808009) (lf 14832738501) (lf 141304224522429) (lf 17046683683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11c2467c325069d 0x13243d148d18712 0x234e17982fd0c12 0x124416084790a25) (w 0x1cac38244798b9a 0x235628e85138cce 0x185246bc2830575 0x1bb423b48d9866a)) (q (w 0x4a446dc6630cb6 0x11da46fc4e311bb 0x142c23d48e189c6 0x239639f86ec91c7) (w 0x1c442a548e78d96 0x11dc32ac6f10caa 0x1bc61c48561037a 0x198c474c73f0d49))) (q (q (w 0x23b609382ab11d7 0x1cda477c4e911b1 0x172c2ab47378e72 0x23ce07e812691e3) (w 0x17b447ac5750c05 0x23e6472866291ef 0x1d0430a48fb88e6 0x6247ec6ef0ca6)) (q (w 0x11ac01988ff819e 0x240e07f82aa9203 0x1cf2482c5eb0c05 0x3fc23a49078e7e) (w 0x13bc47e84729213 0xe5c240490b81fe 0x3dc470490d89f2 0x243e2ba883491c3)))) (q (q (q (w 0x179a488c5751129 0x6bc29e491385a2 0x1ce433b491586ea 0x206c2ba89048cef) (w 0x1cd436b4917903a 0x246e2f586069233 0x1cf448ec73f0e01 0x2062490c521123f)) (q (w 0x1782491c2cf05a6 0x1cac35049258c52 0x249e1a082ba8d43 0x14d2494c7390dcd) (w 0x24b61ba892b8aea 0x11c448ec91d0dd9 0x24c60e88558925f 0x1c1a499c39d0ab1))) (q (q (w 0x24de35d89358e12 0x24e63a189350a3d 0x11aa49dc39d08fd 0x17ac302493d86de) (w 0x25061418926927f 0x18524a1c39f0901 0x1cfc35a4945864e 0x2526316891a928f)) (q (w 0xaa44a5c8e90d69 0x1e624a7c353129b 0x5ca4a8c79101ba 0x1a94154495382fa) (w 0x203406e880292ab 0x21dc06e882492af 0x256e2ba860a92b3 0x257641b80dd112d))))) (q (q (q (q (w 0x1b724afc7010a41 0x8441ec86970dfe 0x258e2cd822492c3 0x624b2c1cf0579) (w 0xe7c00c496781a2 0x194c374846692d3 0x53e252814f0cf2 0x1a66108864f0d31)) (q (w 0xd4a374c1cf057d 0x35c413496b8636 0xfaa4a8c95101aa 0x207a4b6c4b7098e) (w 0x20124b7c8030592 0x25be4b782cf058a 0x25c61e883f907a5 0x1a7a4b9c2310449))) (q (q (w 0x21b400c49758e72 0x15ec305486d8ff2 0x11fa4bcc4cb12ef 0xa2400c497b873e) (w 0x25fe0e482be92fb 0x1cf24c0c3390449 0x260e1a9873d928e 0x8224b4c35f12d1)) (q (w 0x1ca24c2c1990336 0x261e35c87298e56 0x1c324c4c4f31285 0x15d42db470d8e7e) (w 0x26362e682bc9317 0x8424c7c4bf0a49 0x25f415e46978d2e 0x81a4bec1d10742)))) (q (q (q (w 0x9ec2e04991835e 0x1ed400c49938afa 0xaf43ea47b58f56 0xd3a4cac19b033a) (w 0xc429c49979296 0x11f405e80190066 0x24024ccc4570336 0x3944b3490192da)) (q (w 0x10141ff853492cf 0x25b6440848907d6 0x173c249837907d5 0x11ac01980190182) (w 0x21dc22b899912da 0x66c1af88810756 0x624b6c551009e 0x2666480845b01c2))) (q (q (w 0x266e06d80cb0031 0x18bc452499d86be 0x17da4cfc34f064e 0x87c10e84930c32) (w 0x45c07280188c33 0x186414a85ce9343 0xa9e4a582a6852b 0x1d9230cc325119e)) (q (w 0xc1407586191342 0x240414a876308fa 0xb5c3c2877708ae 0x209a14ac21f0546) (w 0x1dba30cc77705a6 0x207a4d0c76d058e 0x26864d082cd05a6 0x25524d1c5d90f09)))))) (q (q (q (q (q (w 0xc9c4a749558cb6 0x26961bc846a929f 0x624d3c3270551 0xaa24d4c0d3018e) (w 0x1ae24d5c327132e 0x26724d6c6890e56 0x14e24d7c04f0336 0x17d42e749b186ea)) (q (w 0x26d617e89aa9367 0x17824dbc19b12cd 0x26ee4d189b98c6a 0x11f401980bd0031) (w 0x115c246849308d6 0x26ee4dd876c937b 0x1ab432b86f308e1 0x26fe19384e10552))) (q (q (w 0x17824e0c30506a9 0x1cac37749c38c5e 0xa524e3c741138b 0x26fc3bc83a30c6a) (w 0x26840ed89c30f0e 0x26ec14782d1058e 0xe0c1af85e70bc2 0x154402781b90336)) (q (w 0xcb41a9429588ca 0x196c37684709377 0x1b3639586cc9393 0x27361e089cb8e0a) (w 0x17ac30f49cf8a42 0x1aa639586a893a3 0x275615489d38e82 0x18c3a349d78c2a)))) (q (q (q (w 0x276618882248e8f 0x2762344c72b0d11 0x1a9415649d98616 0x138423849db8cb6) (w 0x1ddc2eb878493bb 0x1bb432d895e93bf 0xa5431a89de92bf 0x7de0fb85e6852b)) (q (w 0x125a4efc6b506a5 0x14d24f0c1430972 0xc9c1a949e38b02 0x279e2c0853693cb) (w 0x27a61fc83fd0a69 0xc3618683150449 0x14844f5c91f0c29 0x27be19689ed89d2))) (q (q (w 0x5e40b982eb068d 0x1936327864c868f 0x6bc29b85b30419 0x33400c45b385a2) (w 0x27c614385ce8c9f 0x14724f9c7090de5 0x37c32749f589c2 0x27de19389d68c9f)) (q (w 0x1dda4fcc5ed0b9d 0x175c3bb49fb8bb6 0xa5614a85e093fb 0x27fe274833513ad) (w 0x1474500c937069d 0x24be497851c9407 0x28162df82350b6d 0x209a503c91d0a39))))) (q (q (q (q (w 0x1bcc23a4a098bb2 0x282e15786ad0cae 0x1bcc32b86ad0559 0x892379c4770caf) (w 0xbfc4d54a0d8be6 0x138407e86f2941f 0x237e07b88de8de7 0x19b2368c7090da1)) (q (w 0x2846095866d8cb2 0x12509c42d0a45 0x14d2323c6470c8a 0x23540954a15880a) (w 0x285e0a0817491ab 0x26ca50cc05f0251 0xd40db4a1b88ba 0x287e34c8720943b))) (q (q (w 0x14e2510c0eb024d 0x10b42dd4a2386ca 0x289e14182a0944b 0x1aba347c6590d1d) (w 0x73411246af8cb2 0x196632c86a29453 0xe02351c1b3144d 0x14dc29c802b0802)) (q (w 0x148a2d9c1af0b66 0x6845114a2b9396 0x1a4e34982109447 0xf62516c065077d) (w 0xc241124a2f8db2 0x18d44664309861e 0x50c24b4a318c5e 0x28ce2f885090287)))) (q (q (q (w 0x199251aca310bc1 0x269a39cc69f0e72 0x23b2354c6b90d52 0x269a51bc0f5066a) (w 0x28e632d86a58d4a 0x19a4367c7230d9d 0x28f604482409477 0x1b9e32886e708cd)) (q (w 0x1d3a51fc2c7144d 0x148a520c06500c2 0x29160958a438a26 0x14da523c2c711ad) (w 0x3d41574a498b06 0x293647581289497 0x24a43324a4f855e 0x21340dc86a494a3))) (q (q (w 0x190431f80048d4b 0x1906032812a8c7f 0x176c41a85b31036 0x20d22d9c88508ca) (w 0xd7c2d94a538bb6 0x1544352865b0cc6 0x16ce2f08a35073a 0x16cc2f382c714a5)) (q (w 0x1a9619a8a4a8b67 0xa542eb89b90b65 0x195e32b84748b67 0x6e41c1884d01fa) (w 0x295e16385e694ab 0x16cc451829514aa 0x1a2e391868a8b67 0x4ac0f48a558cd2))))))) (q (q (q (q (q (q (w 0x23e647c847483d3 0x294a52cc1a10a71 0x129428e45b38b66 0x28362b78a0c94b7) (w 0x4a22d9c5d70b65 0x1cac3334a5d81f2 0xaba52fc6b90ccf 0x281c4ee4a61864a)) (q (w 0x18d42d94a0789c2 0x298e2f586208b67 0x287a2d9c5b30bc1 0x1854128858f0642) (w 0x1740954a1f8c22 0xd544a386ec94cb 0x196c37689dc928f 0x29a6290870114cf))) (q (q (w 0x4a2535c38313b9 0x115c23e4a6d80a6 0x13c1af89b694df 0x194c3a08944936f) (w 0x138423b86538dde 0x29ce1bf853894e3 0x11d24b3c35f12cd 0x297c0944a758dda)) (q (w 0x26ac41f4a7786aa 0x6e4317889714ae 0x26dc44a83050bc2 0x193a53cc9b90b66) (w 0x13c53c87990336 0x193e4db85b306be 0x16cc4dc88951412 0x28262ec8894936f)))) (q (q (q (w 0x213253cc3410c4d 0x24043d24a7b8bb2 0x283c4d588c305fa 0x6e40cd835f14f6) (w 0x26e41d18457009e 0x1bcc4264901936e 0xd7c4cc46f39146 0x1bca4ccc04f0336)) (q (w 0x6e41c189010bb2 0x28c2379c9b9052a 0x1bce37989018bb2 0x4a223bc95f08ed) (w 0x9f4059495f9476 0x28ee331812a941f 0xe0c4ee86ed0cb6 0xe644428a3100ca))) (q (q (w 0x1bcc0e8881b052a 0x198a32dc9b91146 0xdd41ea46ed94ce 0x17c3af845114fb) (w 0x28c4376812b00a6 0xd7c451865b0756 0xa544db804f0706 0x26e437981d11036)) (q (w 0xa441bc8a588cb7 0x19941f586510d3e 0xbf42e7812b137a 0x179c03287a50562) (w 0xe8c22b88851332 0x230c40d865b073a 0x1544027819b06be 0x1bcc0e889b71372))))) (q (q (q (q (w 0x19462ec82b1852a 0x55e0bd815702f1 0x196e40784e11039 0x23fa34fc49d140d) (w 0x1c9432280050036 0x129c3c883d90db2 0x3ec34f8a070956 0x20dc27088dd01e2)) (q (w 0x209440180650c5e 0x20d43e78821105e 0xe0c0cd86511052 0x26e414a804f06be) (w 0xe8c20689b70c9e 0xcec313401b8732 0x1a7e31788368c8b 0x1bcc414881f137e))) (q (q (w 0xe0c0dc801b03a2 0x6e2f083a30c9e 0x235236cca110e15 0x200c23e806509ae) (w 0xeac22b82cb056a 0x1a7a376c04f06be 0x20d40dc83051356 0x1e4425586ed103e)) (q (w 0x194441a88311332 0x26e414a85e712da 0x6c2f085b30c9e 0x10b453e45b3936e) (w 0x1c04094852300a6 0x1e4439f84ab0cc6 0x20c407e899914ea 0x1bcc40f8829106a)))) (q (q (q (w 0x193c4dc82950706 0x16cc1ce801b0bc2 0x28542354295936e 0x17142f883eb06de) (w 0x135c27088370c4e 0x15c42fd46519062 0x9bc3a884510b76 0x1aec39d835504ce)) (q (w 0x194428e87070e12 0x26643c884ab060a 0xd7c41488311006 0x6c32785530aa2) (w 0xa5415982cb073a 0x17644db85b30bce 0x6c15888348037 0x6e4dc864f0bc2))) (q (q (w 0x6c16986351069 0x225214ac5e10bce 0xb342f342b18bb6 0x14d22d9c01b0567) (w 0x193e2c089e7143a 0x240db83810a71 0xfac2f685cf051a 0x11741f546518c9e)) (q (w 0x87c4cd864f0ca2 0xb540ed8213043a 0xd7c0cd83a30bce 0xa3c00d8551009e) (w 0x2d22a8c5b3052a 0x18d42f1464f80fa 0x1bb600d82d50ca3 0x76c12986350b7d)))))) (q (q (q (q (q (w 0x16cc2a9819b0dda 0xd7c2a883ab0832 0xcd44854551809e 0x1bce2ed88968ddb) (w 0x26fc383c5db107d 0xa542ed88888e77 0x1cec00d89af073a 0x18a44d786f30706)) (q (w 0xa542d985510bc2 0x26a22a8c1b90036 0x1e94027835f0336 0x28c442681b9136a) (w 0x16cc2a882950036 0xc9415442958bc2 0x16ce19686148aa3 0x277239dc5d90529))) (q (q (w 0x1bbe3a0872b0dde 0x1bf239fc5d7107d 0x13c627883d91232 0xd52322c5f30c89) (w 0xb4c2f346fd84de 0x175c4ce882691ff 0x6c027819b11fe 0x209a00dc73b052a)) (q (w 0x9fc32742958bae 0x1cee27089448c9f 0x222a153c2a706a5 0x1764457490b8bb6) (w 0xb1c2f149199056 0x14e4200853692db 0x266e2ec88cc9333 0x178400d863b1161)))) (q (q (q (w 0x26a62eb88cc933b 0x26724d7c5d71115 0x16ca4cec5e10c5e 0x293452545b389de) (w 0x26de19389b581ea 0xa824dec06503dd 0x8d430285c70462 0x279e04d80b4846b)) (q (w 0x178a50ac72b0e81 0x85c1a44a1d8c76 0x14bc2ac4a4b8426 0x296627c847a949b) (w 0x29d622e84f308f5 0x46453fc45f08fd 0x2a0e08c886c9503 0x2a16032805f0ea9))) (q (q (w 0x188a543c0f70f71 0x13c15e4a898a06 0x239c1df4a8b809a 0x2a3e2978556951b) (w 0x2362548c043026d 0x111429648d989de 0x28543874a93897e 0x1c463918710942b)) (q (w 0x2652391c43f0a55 0x13e42954a958226 0x23943934a97887e 0xbc254dc4731533) (w 0x271c2394a9d8282 0x158c2af887c938f 0x2a862e98894953f 0x15d43024aa38ba2))))) (q (q (q (q (w 0x25ce12a8972954b 0x16fa553c5cb0541 0x19340024aa9889e 0x2aae04d81788c9b) (w 0x2602556c0970169 0x96415e4981867e 0x185a557c28311ae 0x2abc112473d8e7a)) (q (w 0x1afc35e4ab18bde 0x2ace3a283510d7b 0x152a55ac98111ad 0x271c2d94ab78712) (w 0x2742154ab989de 0x3c00380e89577 0x2afe02582b8957b 0x2a52387c72b0e1d))) (q (q (w 0xdc429a472b8546 0x14bc2aa4a958aee 0x2ace55985b29583 0xd4a33fc6bf0cfd) (w 0x166c5064ac3930e 0x1e7a562c6250c46 0x1e5a563c8b9060a 0x260a564c885060a)) (q (w 0x14ea4c1c5b3065a 0x2b363018acb8b86 0x2834112833b0c45 0x2b462778614959f) (w 0xa320eec19b03b9 0x15bc2fb428d833a 0x16962b585a48bef 0xea21d7c35f075d)))) (q (q (q (w 0xd7c1d643a986be 0xeae1af83aa875b 0xe02231c36108c5 0x66c0ed438186ba) (w 0x7860cd81e083b7 0x6da0efc19b03bd 0x6644b941b78332 0x15ce2b2857292e7)) (q (w 0x71a0e2c1970389 0xd641b641c7832e 0xe461ad839086db 0xe4a1cac35b0729) (w 0x159c2c8439386b6 0x163e2b3858e8b23 0x2982569c2cb0bcd 0xc4411a4a6181fe))) (q (q (w 0x25f61af897c846b 0x12325c64b0009 0x192400246438c86 0x19263488210800b) (w 0xf62108c6950421 0x1b5c1ec46918daa 0x1b5636d83d88d2b 0xf6236bc6dd07b1)) (q (w 0x1c2433543d98dbe 0x19f6384867c8cd7 0x197a33dc6bf0cf5 0x1ccc324465f8d7e) (w 0x1a4639986908c93 0x1a52321c7350c85 0x1c9434146958e6a 0x1afe39286c28d07)))))))) (q (q (q (q (q (q (q (w 0x12361c7250d8d 0x1c7410840058e3a 0x1b1e38e86d48423 0x1b22338c6ff0ce1) (w 0x1bfc37146c98dfe 0x1b6e37f86f88dab 0x1b5a325c6ff0c95 0x1acc33946d78dfe)) (q (w 0x1976359865c8ce7 0x62359c8690031 0xd8400c43e387c6 0xd761ae801886c3) (w 0x6236ec7d70031 0xd5c00c46df90ce 0xd7e1af801886af 0x621b1c3630031))) (q (q (w 0xfa400c43dd87ba 0x1b8e404801887d3 0x6237cc8530031 0x21c400c46ff90ae) (w 0x1c7643a80188e13 0x62392c85b0031 0x218c00c47339076 0x1dce3b980188e6b)) (q (w 0x623ebc85f0031 0x1e5400c48099046 0x5e00b83ea8033 0xfaa3cac7db07d5) (w 0x4c1f5400d801a 0xfae3fa87948027 0x1b72359c7f50d65 0x1fcc36f46dd8326)))) (q (q (q (w 0xd5e3ec83568dbf 0x1b8a1b1c19f06c5 0x1f7c37c46e38f9a 0x1bfe3f186fe8df3) (w 0x1c72384c7fd0e11 0x1f9c392471d9002 0x1cce3ea87328e4b 0x1dca39ac7ef0e69)) (q (w 0x1fac3eb47738ed2 0x1f5e3e888088f2b 0x1e9200cc78d0031 0x29f23c6c2fd05fe) (w 0x5c43647db889e 0x202645f800d0026 0x208e227837707a9 0x20ee087810506b9))) (q (q (w 0x214e087810510d9 0xaaa42bc3251205 0x16da42dc7450d5e 0xaea42fc5770896) (w 0x261c1a748639302 0x20941c4882c90cf 0x21c62c985b890d3 0x274431182610689)) (q (w 0xc143c848758bd6 0x73c1b0498785fe 0x10fc2924a7d931a 0x1edc192883c95ab) (w 0x2b660e8855695af 0x13243054adb8b26 0x2b7e24c851c95bb 0x2b8612a825f0159))))) (q (q (q (q (w 0x119a571c0310541 0x2b960958a5194a2 0x28ac1e14ae7894a 0x2ba62f586229457) (w 0x1522575c0ef0c8d 0x136c30a4aed837a 0x2bc606686fe95df 0x11fa579c5c70c11)) (q (w 0x137428e4af58b8a 0x65c0ca81ea95ef 0x141c22e89e095f3 0x1433049e18bda) (w 0x247c28e40058206 0x126c26d8aef0207 0x2bee07782aa8cc3 0x147257ec68b0e59))) (q (q (w 0x2c0624d8aff89b6 0x2bda581c50f15d1 0x3b40934b058936 0x2c262828808960f) (w 0x1ac2585c5ef0c0d 0x2bfa108c3070422 0x6f42a54307893e 0x34407283568d63)) (q (w 0x238e1cb88e286af 0x202257fc4c51279 0x11f4586c50d0a0e 0x26ea588c11f161f) (w 0x13a4290870b0d7a 0x115c57f8b109627 0x1cc435e83549623 0x4c38e4b158bbe)))) (q (q (q (w 0x2da58bc8c7001a 0x2ab2042c08500ea 0x2240564aad80da 0xcc430a4b19812e) (w 0x15407981288663 0x2bae07c8aea9637 0x250a58ec0650251 0x19fc0b34943823a)) (q (w 0x241c30a4b1f8e8a 0x2c8e08e897a9643 0x21b2592c50d0901 0x1e8a556c085155a) (w 0x4744364b27860a 0x4845414b29822e 0x91c12586129507 0x91c12586169657))) (q (q (w 0x1b8634886e0965b 0xe7423d4b2f886a 0x2cce31589d09663 0x2ba259ac34115d1) (w 0x9744ec4b378c56 0x10d259cc19b0ad6 0x9142a444358daa 0x16c09546d58496)) (q (w 0x104c20b85469677 0x2cf633687308827 0x2cfe466850f0f8d 0x5a22dfc5930b7d) (w 0x1940f6413b8276 0x2d062178a2e82d3 0x18525a1c5670c21 0x2cf42ef4b458642)))))) (q (q (q (q (q (w 0x2d1e22885ba967b 0x164c5a4c39d0aa9 0x2d361a087c69697 0x139429084110c21) (w 0x2d46190834e969f 0xd3a5a9c03506b9 0x4ea5aac2f9063e 0x15452e413b8492)) (q (w 0x297622b893a8493 0x177a5abc0e50e11 0x7c2396c68b0e5a 0x1cba52ac12b14aa) (w 0x164c2ad4b598da2 0x2d4e0cc8b5296b7 0x12025aec11f0581 0xab25afc0eb09ae))) (q (q (w 0x16644e84b6181ea 0x2d962be893e96c7 0xe8c2154b678622 0x143404e84430b2a) (w 0x246e315891a96d3 0x15ca5b5c01706bd 0x163a38bc6d70e2e 0x17bc54e4b6d8e42)) (q (w 0x2dc6289812896df 0x1a5a5a8c2f916a1 0x155a5b9c26904d6 0x2d9a5bac59703ae) (w 0x4c3924b778c56 0x2de644f8017001a 0x272e29089cb0785 0x2ab2590cb210d69)))) (q (q (q (w 0x26b40f74aad82fe 0x170c3134b7b86a6 0x2dfe48f894496fb 0x2e061cf812108fd) (w 0x18ac5b389810c45 0x1af41a74b838bd6 0x2e1e22b8482970b 0xd3a4e6c9cd0a45)) (q (w 0x1b642904b899642 0x2e365a289609717 0x2e3e33386b9069d 0x4aa5c8c9071289) (w 0x241c30b4b9394be 0x1cf639e8352972b 0x2e5e26584b91011 0xd4a5ccc5ef0c11))) (q (q (w 0x1b3c1e14b9b9642 0x23a41554b9d8cd2 0x2cc622b8b30973f 0x20225d0c39d07a5) (w 0x23ba5d1c43b088e 0x1812352c6a513a6 0x40c30a4ba58bde 0x27441308ace8207)) (q (w 0xd4a5b3cb6715d2 0x15f43024ba79726 0x191a5d4c22513b2 0x2c6e58d8b071676) (w 0x2d4a5d5c62f0bc9 0xc9c1554bad8026 0x2ec62748614975f 0x2b125d9c6af0e25))))) (q (q (q (q (w 0xc3c1848bb58686 0x2ee635782a8976f 0x2eee27284db0dad 0x28ba5dec8eb055d) (w 0x1a1a5dfc4e509b6 0x5c58b468792aa 0xe8c2ad4955918e 0x2e543804b178b2a)) (q (w 0x225c28787b8972b 0x2f0e3a286169783 0x14724dac3251369 0x18a45744937926e) (w 0x2f1e251851c978b 0xa825e4c4ab0a39 0x120a5e5c19d0332 0x11fa5e6c0eb0706))) (q (q (w 0x39400c4bcf874e 0xe7c5b54bd181c6 0x2e7c35a4b6b872e 0xe5c286847a973f) (w 0x2f56385852297a7 0x76a5e8c0d117a1 0x2f5e2ac855504ba 0x1b45ecc45107a5)) (q (w 0xf4c01583ca97b7 0xc9c5c889de8057 0xa9e0de82a693bf 0x12025eec6af134d) (w 0xd825efc39f0242 0x247c3084be188be 0x1314482491f8a3a 0x26c0594be38af6)))) (q (q (q (w 0xd0c3104be584ee 0x25c0564be78b36 0x13a4196873c97d3 0x1b5636a835297d7) (w 0x2fb607a83250555 0x14825f7c38308f5 0x70415444138826 0x103c2a34bf18646)) (q (w 0x104e2098bf38822 0x2fd605a80250165 0x14825fbc26d06a9 0x72415c4bf989ce) (w 0x2ff6282847a97f7 0x26762aa899d0aad 0x341af4bff8c1a 0x11ac25d84b1017a))) (q (q (w 0xf7c2684c01809a 0x24d439744d189aa 0x300e38a857289ab 0x24a602c4330a41) (w 0x9605980b5004a 0x14aa049c0eb057d 0x292295c5010872 0x2960ba817304be)) (q (w 0x2a0212fc6370bc9 0x18e43014637873a 0x30261a482ba980f 0x11ca605c5770a79) (w 0x11f248ec51d123a 0x23944684c0d8226 0x44c4c6847e981f 0x304e03883609823))))))) (q (q (q (q (q (q (w 0x11f460ac4210759 0x60c0848136982f 0x135c4a14c1980d2 0x202c2ae88129837) (w 0x307e24c891c983b 0x14da610c5d51005 0x155a611c5790366 0x1482612c5550036)) (q (w 0x14bc29b4c2789c6 0x30ae47284729853 0x1b8a616c52f0a69 0x11fa617c1150236) (w 0x3443714c3188ae 0x291a61ac0e51867 0x16f255fc283157e 0x14bc6124c37885a))) (q (q (w 0x3c407d864c9873 0x11aa61dc3d908e6 0xdd42354c3d88ae 0x31064728474987f) (w 0x184a621c4bd0c15 0xc3c3514c45942a 0x1a8e0908c30861f 0x311e24e84d91239)) (q (w 0x11d2624c1970551 0x23a43934c4b81fa 0x313e29785ce989b 0x21ba628c32710e5) (w 0x175c42a4c538bb2 0x315e2ed885498ab 0x14e262cc03308d5 0x29440934c5b86ee)))) (q (q (q (w 0x19b44794a51894a 0x1bd4336812698bb 0x3186252846698bf 0x30e2329c4e10ca5) (w 0xd6c6254c638b0e 0x319e2708a5a98cb 0x2472634c59b0c49 0x174c42a4c6b89c6)) (q (w 0x31be2ea882098db 0xbcc3158c51069d 0x23d2628c6090c06 0x2a642ef4c718c72) (w 0x114c2944a999896 0xe642aa4c738c72 0x5e263bc59f18eb 0x164c30f40a38146))) (q (q (w 0x31ee2e8886e98f3 0x215463ec0dd1041 0xefa63fc5d30baa 0x13fc3124c8196b2) (w 0x12f442a4c838b32 0x32162e885d310de 0xd641ad8563077d 0x322611d81b6990f)) (q (w 0x177a645c35b0d61 0x1942b18c8716b2 0x321e0f385de96b3 0x1892051c5010145) (w 0x14443124c8d8a06 0x13243044c8f8b32 0x1c9c4728c4a9923 0x32561ba853c9927))))) (q (q (q (q (w 0x3ac4764c9790a2 0xb542f34c9988fa 0x32762f58be69937 0x327e23e842108fd) (w 0x25da62fcc5f08e9 0x24a46304977897e 0x3186193834f0d6e 0xd3a645c5611915)) (q (w 0x9bc1a94b9f973e 0xbfc4cb85509943 0xbac3114551864a 0x1ad446742eb85de) (w 0x328e36783be85df 0x32962ec88ff1041 0x184a653c63b0bc1 0x314c4104ca9864e))) (q (q (w 0x18c631885e09957 0x32b623d804d08f9 0x32be08e83a50901 0x1ab2658c4571959) (w 0x59e19281670cfa 0x19f651c8701178d 0x59e07a816717d9 0x4a51cc9b910dd)) (q (w 0x11fc240841b08ba 0x10c02583d312e2 0x32ce08e848292e3 0x14e265ac5750a6d) (w 0x12c23f4cb78702 0x16162c281b69973 0x2eba65dc5870ab5 0x3f437a8cbd8d5e)))) (q (q (q (w 0xdd429a4cbf93ba 0x330e0de89be9983 0x331637a86af10ad 0x331e356866b024d) (w 0x21aa664c45715fd 0xe942414ccb8ba6 0x31f62ea8c7c999b 0x177a667c43b07a9)) (q (w 0x321c32b4cd18e4e 0x319446e88e50e4e 0x2162643c35b01fa 0x147424c8c87187a) (w 0x31f663e886a990f 0x32b2669c3a107a1 0x74c5264cd58b8a 0x15744308cd7874e))) (q (q (w 0x11141b883cc99b3 0x174c06e885499b7 0x116c022836099bb 0x30fc4d880290796) (w 0x214422787db06ea 0x1f6e63687d916b2 0x6bc29b857518f5 0x33743b887db100e)) (q (w 0x14c46038c7a8fb7 0x17242e9885508d6 0x4a298c7db0b86 0x14c23edc90d1312) (w 0x15d45d24531990a 0x262612a85bc921b 0x1f6a411c0791045 0x1c4088839f19b6)))))) (q (q (q (q (q (w 0x2e9629785388fb7 0x31ee27a85f1092d 0x321620d841d0c49 0xf2a298c53118dd) (w 0x17143014cdb8732 0x33761fc83fd08d6 0x21aa66fc2d30bc9 0x21ac31d85310bc2)) (q (w 0x117465645318a62 0x338e386854a99c3 0x25c6526897117ad 0xe7443282d10a5e) (w 0x1abc5e14ce590b2 0x339e22f893a9787 0x25c6297839d12e1 0xd5a490c9210c2d))) (q (q (w 0x1ecc62a84571646 0x218443781bd0d4a 0x339431a8873100e 0x17844e1877105a2) (w 0x217441c88ff0bce 0x314a62ac46d0a62 0x315441085e10c6a 0x319447f877098a7)) (q (w 0x13844a28741138a 0x176441089c310e6 0x314c42c853110ba 0x21ba51cca391072) (w 0x314e2f08635194a 0x3156226808b016d 0x2a92652c31312b5 0x2182672c5eb0626)))) (q (q (q (w 0x1d14645861318c6 0xc9c51c88510e26 0x21742f0862f10e6 0x19450888390a62) (w 0x314c3b88a3910a2 0x18d41688caa9473 0x28e440385e10bce 0x3272629cccb1473)) (q (w 0x18ac5b34c638c56 0x314c1ab885496cf 0x214449d886086af 0x250c26b8c869917) (w 0x20e45ac885106ea 0x28e44358c5310aa 0x3142643c53110ba 0x14dc29e85c308d2))) (q (q (w 0x15d46438807035e 0x17445f6886f0f66 0x1cc439786bd126a 0x215451c886b1072) (w 0x3146474835718a6 0x321e0d78cd9192d 0x201c5ac855f1915 0x1ecc2ba811d190e)) (q (w 0x177c2e88bed10de 0x21ac41c88e918a2 0x314c42a84571472 0xdd46164c5186ae) (w 0x2d642af885110c2 0x21bc2ba8c87100e 0x314439385df0ba2 0x215451c886b06ae))))) (q (q (q (q (w 0x9d44c8435798a6 0x14c0f389d9100e 0x6e409485df154a 0x19b4393862b0bd6) (w 0x2394439865710de 0x3f432985d10dea 0xd6c1ab885918ca 0x21ac41c88650fb2)) (q (w 0x31bc298885d1472 0xf2a0f3ca3910d6 0xe5c21d835786ea 0x1dc451c8c7c8a63) (w 0x16742dc41e783ce 0x1f66088847e8caf 0x147241cc41b0799 0xeb423d486589c6))) (q (q (w 0x314e64285bc98a3 0x28e443581e718d9 0x28e60ed855683cf 0x30f2632c5d510d5) (w 0x117423e4c6d86ea 0x14e4644853498df 0x2082643c5c918fb 0x79c16282cd18ca)) (q (w 0x322617e834e98cb 0x4da645c1d10411 0x179c4354c9780e2 0x256a632cc6518fe) (w 0x18ac3014c7f8c72 0x11aa64ec5eb0aea 0x18b44824cab897a 0x74415e4905897a)))) (q (q (q (w 0x336616686509997 0x4da674c4990c11 0x13fc5b14ceb8102 0x33b611c81b696c7) (w 0x2d666328b590ee1 0x4c00680170dfd 0xe9c5f04cef9122 0xa825f0c48108fa)) (q (w 0xeba678c1af050a 0xf2c1ea8423008a 0x33d601a81b699e7 0x14dc67bc535046e) (w 0x15d44ad86030b86 0x94c1044cf98c6a 0x33ee4ec829f041a 0x2aea67ec52f1261))) (q (q (w 0x128c48f443d887a 0x8941868b989577 0x4c00b877299ff 0x2a22680c781001a) (w 0x11140094d038c5a 0x260453144458872 0x341e07e82aa9a0b 0xb8c1124d0991d2)) (q (w 0x342e3038603047e 0x24f25fec45d17f9 0x1384239493d8976 0x1ab44f984729a1b) (w 0x1fea481c90301fe 0x241c2d94d0f8bb2 0x2e3c0934d118d6a 0x1941c488de971f))))))))) (q (q (q (q (q (q (q (q (w 0x17c1378ba69a27 0x2d40af80b0974f 0x3456274851c82bf 0x5a255bc197156d) (w 0x25920b4c195032e 0x17443fb49658242 0x34662e987e09a2f 0x346e52b85d30fed)) (q (w 0x34763fb80dd1a31 0x34468c4d1f94ae 0x1f82690ca570fee 0x348436e80e51a36) (w 0xb0c14182bd039e 0x6b401382089a37 0x260455c87fe9a43 0x1f9410487a90352))) (q (q (w 0x1b7409080410236 0x1fc40c982b71a42 0x348e05e80eb0586 0x12c36e80e51a31) (w 0x346c05e8d230572 0xb0c52b87f70506 0x346e2e887fa9a33 0x11ca55cc0f71571)) (q (w 0x75c5474d2389ae 0x2cf659e8126951f 0x1c6a692c0d10db9 0x1cb40b4471b8d86) (w 0x1cb62ba8d1a82d3 0x161c3a684510b76 0x2be42a4826704de 0x1cc4393868f0e1a)))) (q (q (q (w 0x1f82693c7f7032e 0x17442e987fb125a 0x157c3f68d298a5e 0x1f2c2b18d2b8fba) (w 0x34b652b87f71a32 0x1fa4697c4e10c21 0x1ffc2c38727120e 0x1d3422885bb0b26)) (q (w 0x6540cb81ed00be 0x1cc43478af904ce 0x1f742ef8d270fda 0x1fdc696876702d2) (w 0x295c68c87cb1a3e 0x349c31c8d1a9a4f 0x2be413384510b82 0x17c3a681690fba))) (q (q (w 0x1a3c0f68d1f0ece 0x6540cb85df0e62 0x1fdc68c87cb1a5a 0x295c3fb872d14ae) (w 0x295c39687f69a37 0x2e842a487ec9a4f 0x65c22885bb0b0e 0x1f946938d2d04ce)) (q (w 0x17c3ee874d1a36 0x14c68f876702d2 0x1a3c3868af903da 0x65c2ef87310e4e) (w 0x1f2c52b87f7032a 0x4aa0b4cd2d1a32 0x15ec49f4ba180be 0x174c12f87f69a33))))) (q (q (q (q (w 0x347268dc0dd0fc2 0x30a268dcd1b05a6 0x347e0d78d1d8aea 0x2ba2693c55d0fda) (w 0x31243ff831b09f6 0x1522696c197134e 0x33ea698c6ab0e22 0x14dc3ee8aa70102)) (q (w 0x1fc40c985751a4e 0x3f43f24193835e 0x33ee0cb8d2d055a 0x1492696c4bd18d9) (w 0x3f422784bd1a46 0x1ab44f98d2d0fca 0x346c3b3863919f6 0x174c3f081690fa6))) (q (q (w 0x349c2b187ca9a5b 0x177c69687dd1a4f 0x18e467d88e90e4e 0x5a43e98d1b0ece) (w 0x346e31c85e099f7 0x292267dccfb0fee 0x78c16d4d2d8366 0x5a419387d285b7)) (q (w 0x3944a18d249a67 0x1f7430a87e109ae 0x1d142ef8d270ba6 0x312447486af0e4e) (w 0x1f940b487d31a66 0x1ea2692c5e10fee 0x1f4c0cb8d2513fe 0x27fe67d87e902d2)))) (q (q (q (w 0x31243d4831b1605 0xd8a692c19716c2 0x12d406888e30026 0x181c22b8cc901ca) (w 0xa6c3ee87e11362 0x177c69385d3053a 0x17ac69288e90e4e 0x1fc43f289ff0ffe)) (q (w 0x1fdc3b381690fa6 0x17244d8429b8bc2 0x3f466382ac8fe3 0x1f4c3b3829b13ff) (w 0x34aa14dc19702d2 0x1c9c663c5df1a4e 0x164c5314d2591d2 0x1c8432e80669a57))) (q (q (w 0x7b457c859104de 0x2adc2a4854b071a 0x34ac3f680678abe 0x1cc4393868f0e1a) (w 0x1ea458187e5198e 0x269c18d83250ffe 0xb3c3e58d251892 0x40cb829b024a)) (q (w 0x1fdc10781950006 0xa6e0b487d30bc2 0xc000819700cd 0x1cc4347820f032a) (w 0x1482000c7270e1a 0x1cb42db4003885a 0x152c2c3846f0006 0x1c9c38681970a92)))))) (q (q (q (q (q (w 0x1f2c0c9872f126a 0x1f9407e87670002 0x1fa419287a91606 0xc6c3ff829b19f6) (w 0x1fdc39886af055a 0x65c0b487d30bc2 0x1f7448a87e08003 0x349c2e9872d0f96)) (q (w 0x4033c5df198e 0x3122000c5e10fee 0x1fdc0008067189a 0x60b487d30bc2) (w 0x177c6938d290fb9 0xc6c62488e90e4e 0x1ffc00087ed1a56 0x5a43e985e10fee))) (q (q (w 0x64e0cb89a68003 0x64c474872700cd 0x1fdc0b487d30002 0x14bc5a440018bc2) (w 0x18d403387f68327 0x65c4d388e90e4e 0x1ffc0b487d30002 0x1f72000c0010c56)) (q (w 0x14c032838317b2 0x1c443a681ed0a96 0x253c355826f0d16 0x178431787ff134e) (w 0xb4c3b38195032e 0x5a43e982d10f96 0x33404286dc80cf 0x1e2c4a1817f08a2)))) (q (q (q (w 0x9bc18284d70e9a 0x26ac3d489d704ce 0x1ffc3528327129e 0x19c2b087dd1386) (w 0x1f2c0b487d3032e 0x1fa400087fb05a2 0x19e1698767194e 0x21619389d30c25)) (q (w 0x5a43e98197134e 0x6542c987fe832b 0x19c3f68c390b0e 0xe02033cca70fd2) (w 0x19c2f341958802 0x83e27089f680cf 0x1f4c0cb89c30ffe 0x1fa403387e502d2))) (q (q (w 0x2bf40f64067994e 0x1fec0338d1682d3 0x10cc29140018002 0x65e075848280cf) (w 0xa6e2ab84230755 0x34321c6c59317fd 0x197607e86538ca6 0x14b2355c27313cd)) (q (w 0xcb41a746dd8836 0x1cb61f884ae8e23 0x1fda3a6c2871539 0xd9461647678baa) (w 0x1f3c31a8d0e8f17 0x339a3d4c5e10002 0x10742d247cb820e 0xe023e9c5b90b82))))) (q (q (q (q (w 0x15f430547dd806a 0x15ec22585c08fc3 0x1fa62cd8a628fcb 0x1d9a3f6c5871449) (w 0x600087cf0f52 0x2afa3b3cc650ee1 0x18ac6954771858e 0x1f3e1fd8cdc8f53)) (q (w 0x23da3fbc62b19c9 0x1cc43647fb896a 0x2f453f47ff9032 0x11fc4ca8a7c91ef) (w 0x12841ec49159502 0x130c652449b8936 0x253e00b8bac8987 0x1dd24caca9f1839))) (q (q (w 0x7b23a3ca850e8e 0x27424e9c1bf00aa 0x10043054a258c5a 0x29fe1ff87dc94fb) (w 0x2a161c480f108e9 0x152247dc8fb024d 0xe242a34a9d8496 0x2afe4e48726956f)) (q (w 0x182a57cc5eb0b9d 0x11ca57ec57d0622 0x73c1044b0381e2 0xe2423a4b4980de) (w 0x13a427188a4975b 0x1eec27087c897b3 0xea40284bd997b2 0x149a131c2630b3a)))) (q (q (q (w 0x18a44e843a98dba 0x112c26085288dbb 0x2ffe1ce8a748983 0x2cd260ec4eb0c21) (w 0x3dc0944c498c5a 0x14841f8851c989b 0x287e0008a1e98cb 0x190a31fc0010c7d)) (q (w 0x432646438002 0x191e00086468c9b 0x1a5a325c0010c95 0x434c46978002) (w 0x1a4e00086928d33 0x12324c0010c91 0x45c640058002 0x25860008960971b))) (q (q (w 0x8425b9c00116e5 0x458d42118002 0x2bae0008aea9637 0x1702000c0011875) (w 0x258261dc267085a 0x73c1054ca5885e 0x18d444a4cc780de 0x2ec61968bb099bb)) (q (w 0x1cb4363c6c70ded 0x2cbc13689608def 0x1cb62978ad884db 0x2b6644284330ebd) (w 0x2ec45c2cb850e89 0x8c42dd4bb1865a 0x19bc09d4ce58476 0x4ee32586470d2e))))))) (q (q (q (q (q (q (w 0x1e52673c4e10c2d 0x22ac00b800d0026 0x15ec22385b699f7 0x345e32683d89a1f) (w 0xd3c1aa831d16e5 0x117c08c847c9a4b 0x29f61ff8a7c9a4f 0x9c694c3fb0799)) (q (w 0x180a695c36f18b2 0x66c5144d338b8e 0x34d61628aae9453 0x23ea69bc11314dd) (w 0x87418b4d3981ee 0xb0c5134d3b8426 0x74c1d385589a7b 0x3506125858e9a7f))) (q (q (w 0x345a467c94b119d 0x1f7429b494b86ce 0x15b42b483e10a6a 0x15b42b48cc087c3) (w 0x351602283aa9a87 0x15ac2ab804f0aa9 0xe9c6594d478ada 0x282e07f8a0a9967)) (q (w 0xaa26a4c0bd026d 0xd942334d4b837a 0x353e2e988909a9b 0x3146658845718a1) (w 0x21240de8335055d 0x3ac08681130f86 0x354e07e89da9aa3 0x35564618c910f41)))) (q (q (q (w 0x22426abc0330701 0x35662e98d439a86 0x180a6adc5d3117d 0x14d26aec5690ade) (w 0x8646afc53719ea 0x18226b0c56d0ad2 0x12c5484d63899e 0x18ec22985b69523)) (q (w 0x15a42b58c251156 0x1241a34d658ada 0x17444614d67809a 0x114c2db86391ad3) (w 0x22fc2b4856b1ad7 0x87c10c82811aca 0x35be3158d689adb 0x277a6b8c4510b6e))) (q (q (w 0x15ac2aa49df89c2 0x6e42ab4d738ada 0x22ac2b6856b137e 0x231c6b983831ada) (w 0xe9c51c49bf9092 0x87c2b589bf113e 0x35824dfcd730ada 0x1f0c0c18137058a)) (q (w 0x1943c081131376 0x1af434781ef00a6 0x22042b185df0e62 0x22fc40b8267073a) (w 0x87c10c82811aca 0x155c0dc88c71ae6 0x26fe2b5856d137e 0x15a42b78ce9125d))))) (q (q (q (q (w 0x33a62ea88309473 0x28e4179894708e1 0x18f4270838304ce 0x227c1d584510b6e) (w 0x15ac4638d47137e 0x35b4455856907ce 0x87c10c82811aca 0x35c41d5463d9ae6)) (q (w 0x22fc2b483e708da 0x251e2b58d471aca 0x26fe06980c706bd 0xc6c3d483051185) (w 0x26fc3d0835306aa 0x1a3c0f780650f02 0x158c2ef87310d7a 0x251c44f839d1102))) (q (q (w 0x18f42ab8d470372 0x15ac6b288bf1ae6 0x205c133856d0fea 0x18f610f82190502) (w 0x22fa4a3cac30bbd 0x6bc29b4a398bbe 0x1cc2561c56d0ad2 0x2b0c4184bdd97ba)) (q (w 0x359631e8d478baa 0x155a6b6cbb90e61 0x15ac6b288bf03ee 0x32aa0fbc63d0ada) (w 0x115c62c463d88ae 0x263423e4d65897a 0xbf417f8d549ae3 0x35562b4856f05e6)))) (q (q (q (w 0x15a429b81fd0bcd 0x7f66a388bf0ada 0x35ce17a82fb0d31 0x35d615080d50631) (w 0x2f6a6bbc07f07a5 0x115c1b083e1073e 0x22ac4ef889f08be 0xa4c2f085cf0c76)) (q (w 0x14dc6b085e7006a 0x15a43fa856f0a6a 0x86414082670ada 0x176446147f5843e) (w 0x17844efc8310c6a 0x179c3fa8849058e 0x1945bd47f583fa 0x35e60de89a696f7))) (q (q (w 0x25826bdc7310d5e 0x22aa6bec2f90606 0xa042b4856b1ad6 0x22fc0fe821f0432) (w 0x356445f42198fea 0xa0c6b04d6b8fea 0xb041418ce89aff 0x35541f04ce98636)) (q (w 0x35fc15e82c51062 0x1e046a88ce9069a 0x99c33686bd0c82 0x22042ef87310d5e) (w 0x7f440b855f1ad6 0x7dc45a87f5117e 0xd346bc8848869b 0x157c2ef87310d5e)))))) (q (q (q (q (q (w 0x7f40fb88b5102e 0x23421a6c7f5117e 0x23941a6889f09c2 0x35ac44085df0e4e) (w 0x1fd445f855f0432 0x7f440b81f7116a 0xd36133896a8433 0x1af41a68d6f0c41)) (q (w 0x15ac2b785df0e62 0x22d40fe88170abe 0xd3610c88c703ee 0x231c1a689c3117d) (w 0xb342f242198432 0x17961a08a88869b 0x7c23fac0f711b9 0xc6c049496b80ca))) (q (q (w 0x2a266bd85de8127 0x7e602181f903bd 0x2c5265cc04f1971 0x1acc07288311aaa) (w 0x32e40f083ad1502 0x86413383e7043e 0x7dc45a88810aba 0x6e467143e788ae)) (q (w 0x22d41c4855d0432 0xf9c44f8cd103ee 0x7dc45a88810aba 0x13c1d643e79ab2) (w 0xf9e1f38d4e8d67 0x2a061f385e7117d 0x22fc54082c713bd 0x87c0fe81dd07ce)))) (q (q (q (w 0x22fa0eec1f70432 0x7760ee83e70bc2 0x7de2b685690a6d 0x34ba0fec5d91061) (w 0x86627080fd138e 0x179c16a82d31ac1 0x271e4728bac87cf 0x1384538854513ad)) (q (w 0x86607e83270432 0xf845a98c1b0cf9 0x115c22f87c31122 0x8640de889f0d4a) (w 0xa4c42488170b9e 0x1e042b782c705a2 0x26e446185e707ce 0x231c2b58c25116a))) (q (q (w 0x15a42b685351386 0x26e446181fd03ee 0x7dc31d88aa83ef 0x68414841f78bc2) (w 0x1d044e288d083fb 0x134a1f0c4e11a5e 0xd521f3c46b01ae 0x924325456d926e)) (q (w 0x21265c983548cfb 0x3f442dc85b1289 0x7c249bc327116b 0xeb24d6c355135a) (w 0xc40db49df8092 0x2a06077812694e3 0x2bba561cac3102d 0x16243084bad8636))))) (q (q (q (q (w 0x192438a4c1b89ca 0x10de37084368e2b 0x7dc45f8d591101 0x33460fb8d5a8dc3) (w 0x338e2ef8a110e61 0x1b84674c0650ac6 0x205c0fb88bf0f02 0x7dc6a388be8dc3)) (q (w 0x15c321869c8f03 0x1b82321c27100ba 0xc84309469d8f02 0x1e0620784708dc3) (w 0x19321e1c0650785 0x22fa40bc0f101f6 0x20c4697c1f70baa 0x354625e8d5c9a8f))) (q (q (w 0x350a6aac04d0755 0x2a6c2ef4d4399a2 0x356625085229537 0x1a5a6adc31b069d) (w 0x2eec6aec32b0642 0x18e46a88d4e9ac3 0x174446181f7117e 0x22ae45581f7117e)) (q (w 0x7dc45f85631585 0x16ec00188aa9187 0x13840ee85690ad6 0x22ac2ef872f126a) (w 0x2b0e46381f7117e 0x148a208c41112c1 0x16f4301842d0932 0x15a42b5856f0c56)))) (q (q (q (w 0x1cbc49a8ac303ba 0x22ac0fb88bf0bbe 0x7760fb88bf1ad2 0x93612682510a91) (w 0x1e822b4c8670bbd 0x3744488a5b01aa 0x1cbc49a88ab0d3a 0x7dc51c47a19062)) (q (w 0xf320fbcd2f0f42 0x15bc31347a1885a 0x15ae0fb84d70ad6 0x22420b9c04902e5) (w 0x77444f8cd114de 0x231a2b7c1f709ae 0x1f0c1a284e90ad6 0x7dc4558223043e))) (q (q (w 0x227c2b7810d0226 0x351a0eec69d03ba 0x7746a188811186 0x7de1808d5c83bb) (w 0x2ba210fc5031891 0xe3c23a42238c5a 0x18421a2c8170c9a 0x130a2b5c471082a)) (q (w 0x8bc0f844c38c72 0x15be2a282ae845f 0xf2a34ec2fd0521 0x1c438447c3889e) (w 0x219e2ba85c09063 0x345a440c2c50579 0xb02448c36b070a 0x774558489f8b96)))))))) (q (q (q (q (q (q (q (w 0x22fe0ec85589157 0xa42440c2831101 0x1420d1c1a305f6 0xb7c30a4051812e) (w 0x230e2c98ac085bf 0x1a4a463c5750a79 0x14ea51cc31f0652 0x327441a4ab18c02)) (q (w 0x7f45664ac3906e 0x7f62ba895b05e6 0x22461b3838b1121 0x2b144e882e312c5) (w 0x2a944638199046e 0x33b24b1c1dd0bd6 0x66c15c4c49805a 0x164c2ab4cd1833a))) (q (q (w 0x14d268bc52f19db 0x345c4164d2f8b86 0x160c0db4d43906e 0x20b44878c2c9a8f) (w 0x8960ee82249a9f 0xc22186c1dd0619 0x7744b9430983ba 0x26060ee898092e7)) (q (w 0x2b3a4ecc1dd13b1 0x77455a4acf83ba 0x218e0ee8862956b 0x4a006c1dd0019) (w 0x77400b401383ba 0x2e0e0ee8b82802f 0x2ea25b3c1dd16cd 0x7745db4ba983ba)))) (q (q (q (w 0x30060ee8c00976f 0x1f6a5b5c1dd16d5 0x77468547db83ba 0x34160ee8d049a17) (w 0x11124b8c1dd12e1 0x77467f444583ba 0x253e0ee894e99ff 0x1fba0eec1dd1451)) (q (w 0x1fbe0cd88011a2e 0xafa514c00d0fad 0xc8c34b4d518236 0x3400b87329ad3) (w 0x35be00b87089ad7 0x3400b80130e69 0x35fe1c184749af3 0x28a600b80131451))) (q (q (w 0x36060d585790a79 0x360e00680170dc5 0x31a25f3cbe7159d 0x36164ec8c698686) (w 0x35ba6c3c3430449 0x1a5a6b7c00d0026 0x1e3a6c4c2f505f6 0x166c4ec4d8b860a)) (q (w 0x258e31589629b1b 0x5f60be81830e91 0x5f43c481890e95 0x18ac6c2891a82fb) (w 0x1d2e17985688e93 0x2fea6c7c1af1749 0xcfc6854bfb9302 0x1ba608786e8867f))))) (q (q (q (q (w 0x364613a827b0449 0x8926c9c1af1a79 0x1e826cac33d066e 0x1e86095852100a6) (w 0x18142e0825713b1 0x343e2bd84471a1e 0x27646c8859b0b79 0x180c30283fb0616)) (q (w 0x200a6cbc5eb0af6 0x626ccc78f01aa 0x6600680170026 0x366e284851119f5) (w 0x16e26cec2891995 0x360a6cfc59304f6 0x4c6b54d838026 0x36861418cca9ad7))) (q (q (w 0x368e66585cb1261 0x252a6a8c1cf1aa1 0x46c3ca494b86d6 0x6a46ca4da5822a) (w 0xcf44bf4d3d9a7a 0x34f64ec8d3c9b4f 0x36a631c843f0a51 0x285e6ca8a170449)) (q (w 0x2a361c48a8d08e1 0x23d46d5c5751a5d 0x25f64be8da29b5b 0x36be08d811510d9) (w 0x23f214dc29b0ab1 0x82a47ec4730636 0x89c4b04d459a8a 0x1ffc05e82be9b63)))) (q (q (q (w 0x3484102820904aa 0x27640e481af03c6 0x1fe446488831b26 0x36ce0d58a489a43) (w 0x312a6dac5970aad 0x114c2964db78caa 0x36ee28088089b73 0x16f26d4c5011b51)) (q (w 0x276430082750b3a 0x36fe28488089b7b 0x89258cc06b1631 0x29241124dc18b06) (w 0x370e1ff83809493 0x29226e2c6ed0f89 0x94c4ec8cf1154e 0x204524c209041a))) (q (q (w 0x65429b4cf1835e 0x6bc4c28a489b8f 0x14dc0198194930b 0x175c45741958a72) (w 0x2c6613c8b189493 0x20d26e4c3831895 0x1340b94dcb8bae 0x1ab433588f282e7)) (q (w 0x340a6e6c0fd0556 0x126464e4d038bd6 0x37460298a4e9b9f 0x37225cecb9d0251) (w 0x1b3c1e04dc991ca 0x2ed65da8ace9ba7 0x36f24e3c9c70cc5 0x1bc1b14dd5887e)))))) (q (q (q (q (q (w 0x3244c28cb500ee 0x167c5124dd7835e 0x22dc2978194944b 0x2aa26ecc8830712) (w 0x14f2554c59b04ea 0x2a926edc57706e2 0x2aa62f58aa913b2 0x133a6dfc5111b7d)) (q (w 0x7746da4ddd8912 0x7762e185ef044a 0x23c42118d911a89 0x7446658da3050e) (w 0xf5420c83ae91e3 0xddc29e4ccb87a2 0x13b44a54d458362 0x311662285489b47))) (q (q (w 0x7826efca8b06bd 0x6e415641e184a6 0x45408d87089bc3 0x240e19289029bc7) (w 0x1c542b94de589c6 0x1c561c48ca28ae7 0x28e2651c43f1011 0xcf41604a398c8e)) (q (w 0x37a6225852c9bcf 0x24225c9cb93069d 0x138c69c4909998a 0x6640cd8204998b) (w 0x32ee1c18cba9bd7 0x9ce13c82730449 0x10b41da83d31105 0x277429080530706)))) (q (q (q (w 0x19b447287030256 0x9e637586e51252 0x1b9625984bf1011 0x2022375c41d1011) (w 0x2a4c293852b0966 0x2a4c4414ded9106 0x13dc4044a93915a 0xc746b4452b8a56)) (q (w 0x16841a18a629ad3 0x1e0c0c28dec8b43 0x170c65a4ded915a 0x14aa6f8cc711bdf) (w 0x6144418ded1526 0x892295c8ad0f06 0xb042e582871b6a 0x10cc1e04a939b2a))) (q (q (w 0x37ce07b81269bdb 0x168c2138429068d 0x18842138ae88853 0xd644a54df58bd6) (w 0x37de2448a289297 0xd0c4ec8b65159d 0x16542ad434395d2 0x37ee24488089bf3)) (q (w 0x14e26fec4a50f45 0x14e26a3c5351a8e 0x15626ffc377036a 0x29f41c0404b8096) (w 0x15d429b8535036a 0x16e2700c3b10a5e 0x67c65a4e038b0e 0x4c44784e058332))))) (q (q (q (q (w 0x37ac0e8820b0102 0x37ae07b87c48263 0x219a698cd310559 0x1ce41484867889e) (w 0x158470088b68e73 0xe661cc8df89c03 0x364417282e30571 0x367e2be8d9e85cb)) (q (w 0x16ea4f1c37113c5 0x12e43034df984ea 0x165411288090bde 0x381e4bc87f90b2e) (w 0x38262c9859512a9 0x17bc5ba8dc10c15 0x892705c6070b86 0x8cc2dc4e0d8676))) (q (q (w 0x9dc4f34e0f8afa 0x169c2cb8cfe93cf 0x384e2ed88329c23 0x16e263ac59518e9) (w 0x385e6da8e1584a6 0x28a270cc74d0449 0x166c6824e1b8876 0x16da70ec30d062a)) (q (w 0x97470a4e1f8b3a 0x16646fd86229c2b 0x15f42bd8d051302 0x17ac3fc893f0c0e) (w 0x36fc59a4dfb8c56 0x357c11885369c43 0x384e4dc8e129abf 0x388e2f684b90c11)))) (q (q (q (w 0x32ea712c2530b75 0xcec6c34cbb8372 0x330e1c48cc29b0f 0x269c2c381b90ab5) (w 0x241c4ee86170706 0x2dd41124e2791ca 0x38ae2e185ef1c53 0x11d423880fb1b45)) (q (w 0x29f43ee48919122 0x2a942e185350a6e 0x5e26d1c5750c6a 0x42c09b4e2d9b2a) (w 0x17c52a4e2f859a 0x37062f78dc094ab 0x38626cdcd9b1669 0x386630485831b2a))) (q (q (w 0x4a2718c6d71ab9 0x1945c54e3380aa 0x181c6e0860a9c6b 0xb8c18b4dc1861a) (w 0x38e60eb8de69c6f 0x14ea424c0651091 0x22c2054237846e 0x16041b884cb0892)) (q (w 0x31424a84629c77 0x31614389f105e2 0x1ba20fcc25303f1 0xb0c6d044958592) (w 0x27c61648b488dd3 0x1f925a4c62d16c5 0xb2466347e58c72 0x219e31c886696c7))))))) (q (q (q (q (q (q (w 0x353a5b3c50f16cd 0x18ac6cb4cc78bf2 0x33c61678cf09a9f 0x38726cbc2cf1bad) (w 0x87c6cd4da18c56 0x245615189149b37 0x10a2690c2c31a41 0x165c13144298b3e)) (q (w 0x7060e08a9c84c7 0x287a2cfc6391ba9 0x5fc58c4a1f9686 0x98e12e8262953b) (w 0x386258cc0f718d5 0x16844ec4c6b861a 0xd941c183ca9bab 0x276e4ed86629c33))) (q (q (w 0x21d24ffc1bd13fd 0xcec5d443438686 0x282e1928a0a8677 0x27626e6c3271b99) (w 0x36cc1124e1d8336 0x31ae63585c30bde 0x32d271ec3810a79 0x1840954e3f835e)) (q (w 0x390e67985b69c83 0x36ea722c5c70581 0x31a46e04dbb89ee 0x39262e186089c8f) (w 0x33f447884231aa9 0x314112472d8e5a 0x34b44ec8e2b1b2a 0x316141852f1c72)))) (q (q (q (w 0x281a478cd2f0c11 0x3892697c4671c32 0x36541128e4504ba 0x18242e185ef1a5a) (w 0x388c5d18d2f0932 0x384c4dc87f90626 0x2e843ae4d558aea 0x34bc38584510cda)) (q (w 0x35543d184a518ce 0x1f14270884b04f2 0x22da13cc9b91572 0x23944688d2f818a) (w 0x220c032812b0cc6 0x1fe4232846d04f2 0x1f14270884b1c26 0x23ec07589b91572))) (q (q (w 0x232c45684e10f06 0xc6c46b42799372 0x1c0407589070c2a 0x1e8c2528c67123a) (w 0x138470982c501aa 0x34826aac9b91196 0x206470985f90762 0x37f45034d219372)) (q (w 0x6bc6c98dd90626 0x384c4dc88cb08ca 0x355413c88191a42 0x9e64dc884b115a) (w 0x2a9411285c31a59 0x16dc12b89d9121a 0x1fe422788670aea 0x9e431c8e131372))))) (q (q (q (q (w 0x1e0c32088189a43 0x23440758d2e9aab 0x1fe4232846d08e6 0x2a1444883be9a5f) (w 0x224603283890ac2 0x30a40da8daf0189 0x34bc2758891116e 0x19a43e288e50d9e)) (q (w 0x20646aa8ab90cc6 0x21ac45e846508da 0x212c4658e130ff2 0x1e0c2ba8d211106) (w 0x167c37240c59372 0x1fe40d78d931be2 0xa840d988aa8b3f 0x2762448c283154a))) (q (q (w 0x36442988911a6a 0x18e42cf80c5058a 0x26e44258e130ff2 0x2aac50b40c584f2) (w 0x24dc46542799b2a 0x167e4dc80c50f06 0x3143c18dcd1195 0x1c6c2c748539372)) (q (w 0x1d7471d88088e37 0x1af445b8ca10732 0x275c3a281b9037a 0xc9c1898e23128a) (w 0x1fe47098cf11032 0x13842ba80c510a6 0x319a448c9b91196 0x138444887a316fe)))) (q (q (q (w 0x224606289b91196 0x22b431c852b1b89 0x4941d888cb1122 0x14ae06289b910a6) (w 0x10a47038b971c21 0x14bc189855b1a5a 0x5f41c188b70f46 0x328423888d118ce)) (q (w 0x1af44e289351032 0x1d043a181b91b2e 0x3ac4a289d70e8a 0x1fe437686530f8a) (w 0x31419382a31c26 0x13842cf852b1106 0x5f64dc88cb115a 0x29f42db859713b1))) (q (q (w 0x14d40da83810896 0x15d431c852f1852 0x167e5d9854a8853 0x1584448c1bd0552) (w 0x10a440c88b70712 0x1fe423288531b2e 0x232c06283271c26 0x5f44dc852b1106)) (q (w 0x37ec6c68d04818b 0x5f65bb862b0ff2 0x2ddc295cdbf17cd 0x17ac3fc862b1a1e) (w 0x5f46f2884a90a7 0x24de4dc8e13018a 0x220c42989030f89 0x384c062817d1096)))))) (q (q (q (q (q (w 0x12646a649039372 0x1a9c64e89631252 0x31e445b81bd14c2 0x214c3e2890309ae) (w 0x5f4425862b0bd6 0x26e44418e13018a 0x258e28187488d4f 0x22da429c8531105)) (q (w 0x1fe42b08e011baa 0x168419d87a8942f 0x23422d0c62b0bd6 0x22dc1c481bd0caa) (w 0x1fe42328a170b42 0x3140be884b0c56 0x22da32ac9b91c26 0x24dc37888ad0852))) (q (q (w 0x119432a87c501fe 0x3140be884b0ff2 0x19561d889b91c26 0x282c3e28d851549) (w 0x31e445b8389037a 0x1fe4353865509ae 0x5f4425862b0bd6 0x19564dc8e13018a)) (q (w 0x26e470988530189 0x138c55488ac8d4f 0x220c48186a70f8a 0x384c062862b0ff2) (w 0x1a9e4dc86551032 0x2ddc31585eb0a55 0x375a295c7f91a9e 0x1f1469c87831246)))) (q (q (q (w 0x31432a88190a56 0x2422378c9b91c26 0x135c63c88b70712 0x1a9c29587c50de2) (w 0x5f442586551032 0x17ac70989b90c56 0x6f44d540c5818a 0xb7e16f821082fb)) (q (w 0x14ae17b8b7306a5 0x19560948053079d 0x345a1a1c6290685 0x1892353c7a904b2) (w 0x16e426782550912 0x1fdc47a85751a1e 0x17ac55289d90b36 0xe246db46258c56))) (q (q (w 0x110429446f1837a 0x6046dd85288883 0x6f42cf89a68a53 0x162c5e18bf08b3f) (w 0x157c45347f7864e 0x26043d448539022 0x157c45d490396ee 0x383c3024909903a)) (q (w 0x1ea42c989810afa 0x185a491c5eb0c56 0x13844ee8bdd1976 0x24de393890711ca) (w 0xf161e283f90701 0x113c4ec859b0b6d 0x17ac3158625154a 0x174c06246258aea))))) (q (q (q (q (w 0x282e1938936818b 0x30a250bc5cb0575 0x260253ec52f19ee 0x2aa631587a91b3e) (w 0x2b6a24bc145092d 0x185a554caa9033e 0x172c2c382c10636 0xe0c07585590ab6)) (q (w 0x239448389dd08e6 0x7cc4384aab89c2 0x15d4614862b1a2e 0x20ec4be872c83e7) (w 0x46c38e483b8592 0x1f542d087b090e3 0x2764585822492fb 0x67c676880095b7))) (q (q (w 0xee45344b0b8336 0x14821dbc4e1076e 0x239438589dd0766 0xedc09586630cda) (w 0x3c447d43b789c2 0x236e46d81268773 0x1f5a47dcd5d069d 0x351a534c11b022a)) (q (w 0x2dfe1ba89b10062 0x185c632842f1c61 0x241c2708c1d1c6a 0x4ac336870b0cc6) (w 0x14bc4964bb380ca 0x2f0e0628893125b 0x13845d987ed1c69 0x15d44918d5f1196)))) (q (q (q (w 0x1fe443588bd0a5e 0x4ac33289750346 0x212c5e1888300ca 0x15d453e8c7e8fdb) (w 0x224c3f688ad097a 0x360a3f6c9b9018a 0x2062491c4b5098a 0x1fb63f68bb39372)) (q (w 0x1fb63f689b91065 0x1fb45e1c9b90f05 0x2f760188a728fdb 0x20925f3c5d5103d) (w 0x1754663882706ea 0x319e1da89dc97e3 0x2fc265dc5d5104d 0x33b6062853f19d2))) (q (q (w 0x1fb2678c2f516e5 0x33b63f68c2119da 0x33de2ef856317e1 0x33b4687c5d50ed9) (w 0x18ac45847ed8fda 0x33dc6104ced8c72 0x12cc25f8cee9843 0x34be29789b09a43)) (q (w 0x202269cc4e11239 0x1f126a3c4b5098a 0x74407580f71526 0x36cc1c18c5f0ff2) (w 0x1fb4569852f19fa 0x353612a822498bf 0x212a000c42f0001 0x264a62fcc5f1372)))))))))) (q (q (q (q (q (q (w 0x353e0e88a93089e 0x19a26aacd110e21 0x131400c4d859ba6 0x1e9a00cc4c9096a) (w 0x1264264879d13ea 0x367e55587009b1b 0x10b44c98e2b11e9 0x367c4fa85210932)) (q (w 0x1f44415883709c2 0x2aa655481d10baa 0x3142ef83b717e1 0x367c55587269b3f) (w 0x18ac2ea882b106e 0x29ca555c1d10a7e 0x2aa26cfc52f0362 0x2aa63f68c5f1556))) (q (q (w 0x24c61b1835f1261 0x264c72084530ea1 0x7446a78a93104a 0x264e51086390fa2) (w 0x239423a80eb1525 0x36cc1c189930cc6 0x1f440e8852f19fa 0x35fc67e44758baa)) (q (w 0x3dc6f9866311ca 0x317c2ea84750f5e 0x1a5a23acaa90fda 0x2f9a4c9c2f70602) (w 0x343c23acc5f08ea 0x2aa456987829553 0x11d63f684750ede 0x37342ea81f3106d)))) (q (q (q (w 0x33c3eb47ed88ea 0x308462e87309553 0x11d429f80c50fda 0x2aae07e8c2a8fdb) (w 0xd525e2cd231789 0x308617d82910452 0x312a615c8f308e9 0x1a4c34181c7007e)) (q (w 0x14fc45e8c21007f 0x2394332897503c6 0xc8c18e866b0d76 0x198c47482ad1a0e) (w 0x11d43f680fd1856 0xab4462803e8d07 0xc8c18e80fd175e 0x1a0c6108bc51a0e))) (q (q (w 0x239435d8d070636 0x198c335897511d2 0x3f429f8c2b0cca 0x2aaa01fc47503c6) (w 0x249441b42ad89c2 0x20ac0938663055a 0x3f401f88331a36 0x232a01fc7ed08ea)) (q (w 0x341c5d7831b0f52 0x3f4093866311d2 0x11d415182d70bce 0x351a01fc7ed007e) (w 0x1cec3c346839bea 0x1db42ea87828fdb 0x29ac5264aab807e 0x269c0dc8741138a))))) (q (q (q (q (w 0x29ae39d87450d5e 0xfc5558d1b0ef6 0x24943c3447588ea 0xfe01f8aab08ea) (w 0x31ca23ac5d51159 0x5c1ae4aab830e 0xdfc1bc83eb0026 0x30ae1ad8470978b)) (q (w 0xe2e02b838b11b9 0xe2a62ec0fb1c65 0x1c04001438b81f6 0x17b422c814298bf) (w 0x3f46864c738992 0x14a6651852899fb 0x2dca1adc35b13b9 0x328e1aa834f0642))) (q (q (w 0x1b72683cda112f1 0x13145144d238a22 0x35fe2e489e29a9f 0xc5a6a7c4b51a9d) (w 0xc1c5a042e785ce 0x389a18bcc650a42 0x2d0619384e111d2 0x36726e2c459189d)) (q (w 0x2ba6cec2c9020a 0x17544364dcd812e 0x4c00689309ba7 0xea43fd844b07d6) (w 0x367431c84bd0a5a 0x382c17281309263 0x12f40e882c91262 0xd7465541318c72)))) (q (q (q (w 0x5c172c3eb06c2 0x1fec2258013001a 0x18e425e852d0752 0xbf4688834e9263) (w 0x232c3e287a3065a 0x24c40c581850baa 0x1a645b64cab807e 0x11d6655847496db)) (q (w 0x207c13781311005 0x1f4423686ed1306 0x6143d7818d0ea2 0x20dc415803f1262) (w 0x224a098c9b908ea 0x346c06281311976 0x11d606281311116 0x12d44c1c45908d5))) (q (q (w 0x34462ba8a7c9957 0x36763b084430b79 0x14ea50cc0fd1431 0x23a442b4dd588d2) (w 0x1d7403088829baf 0x15f411985bc9bb3 0x348a6fdc41b1bcb 0x170c5524d238b32)) (q (w 0x36166c2812a9bfb 0xbf439cc7390255 0x257e4af83c09c03 0x23d46d685ed1789) (w 0x381e21385bc9b5b 0x2742538ca710a75 0x37ee2cc8d051bf6 0x3132705c4f518f1)))))) (q (q (q (q (w 0x175441b4e0f80ca 0x384e25e8c9d1c23 0x1d6a70cc51118d1 0x99c13785bd0886) (w 0x22ec1b287149c4b 0x4ac6148acd0cd2 0x221c2b18065053e 0x32742fc89170f0e)) (q (w 0x30fc06e8c7f0aea 0x1c5625e88f50b8a 0x33ea713c5d51055 0x892718c4b5098a) (w 0x17bc6d98d910cae 0x36b432bc5750b86 0x37406b82e69c67 0x12f44a4845918f6))) (q (q (w 0x321406e8e3685cf 0x13fc1d485250316 0x31ee05e80e68753 0x289271cc3eb06c1) (w 0x37242ad4a2589fe 0x293c09481b90cc6 0x2bf456d4dc981fa 0x16542cb8d2115b7)) (q (w 0x13bc3fa4e4b8fc6 0x1bc62b086f08feb 0x3832726c57b19dd 0x1d22706cc8f1c32) (w 0x264c69247498a12 0x10c425485229a4b 0x9a613483529c9f 0xcea692cd250646)))) (q (q (q (w 0xcee2f58c8f1c32 0xcec6c189230e91 0x207440187ad17c6 0x9344c947498f9a) (w 0x2cbc1378ca1162a 0x1c3439886bd0dae 0x1c6c1c94e198e4e 0x27742a2824f082a)) (q (w 0xc9c08086170552 0x2fda080c4e11a1a 0xe4e59789610602 0x375c1774415969e) (w 0x2394483810085df 0xc1c20a471b91d2 0x1af449a852118ca 0x241c5a287310e5e))) (w 0x41589c2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3813571724791107253361468708094853850387914756),(1,193528073035870),(2,212945636025492529259076435972),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1139532216055480348),(13,1121523314164293729),(18,515044718053547161499015979150),(21,114362699792517),(31,1139537711398584407),(37,1040455772025315463),(40,59847953106111429574983815),(51,1585320401322975249),(66,170982581846071),(73,828762947890700311),(81,68009715161149554038136982),(82,549707643026093256057979797638),(98,16979255381),(128,945889564609160917002119348279),(129,572010485298987070),(152,76776124638478873618284631),(157,214020291254243630300654520572190951052600703864324100),(161,75566055071195379098968221),(167,3579051193653321220108),(171,67103537305263849730130062),(175,7674638254518985408648),(179,423368603623178265),(180,13909313428480787251208),(185,8191250673024489439367),(190,572013781551865897),(201,130857387614409),(202,124259042656420),(203,999917328870719511),(209,169328347815977),(219,810742502202318980),(224,13208337187765825708079),(226,10846928735012546469894),(227,10847144907794660253702),(237,819750800968704134),(238,9335183031808640229538),(239,1035923583082487942),(240,1035927981732978822),(243,1491011),(244,1771072099553976197128),(249,140204712976553),(251,14905541226988338389021),(252,126455716831369),(254,11364347410012677111861),(263,572010484828921894),(264,307041168527758110209454997532),(268,4685936918815998140441),(271,1148557008301383839),(273,1148557008301703358),(274,102266259734690),(279,89464347848995859083894792),(282,9445872477612233072813),(283,1062973770028261549),(292,1261038134985170951),(294,1612345848116011055),(303,139104932864184),(305,72241213829253783685759111),(308,175926021578793),(310,17614096561584327188257083268694155310),(313,837766848812695697),(316,4503148070054836992469201363058833),(326,837769598330101906),(330,116560313163828),(333,8523413693230765883526),(339,3800308532600855928854),(342,15237582615368918556697),(344,138552693194805),(345,16711606425),(365,1116994424628510761),(367,63473212971790566438557358302467293212),(370,5132006768635867448208732695085188),(371,77078356066364233897836697),(373,1153061707239088283),(375,47832782790687),(387,1585336894333083677),(388,851279847053607069),(390,1139514621251829917),(391,828762948898234525),(395,8032705751221024315005589015511069),(408,1720444882952609823),(413,77380661434338376378761375),(415,633902378470293655521213210786),(417,631425893781113015585283154082),(418,1012738319093439244299231444996),(419,628940642055360348704992313486),(422,140754199961753),(427,117111948648646),(429,1540300898059345987),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(438,1459212463857246212),(448,954875284611965060),(453,423386198627786759),(454,140204444541154),(456,12027664488512367419398),(457,435579043755362817560307754595932004794397),(458,12027736550504854511622),(460,127007486189734),(468,5192928275965058052566550930882713),(469,963883583378350214),(470,1035941177416278150),(471,1035945575865442438),(475,4685945926015253028889),(476,51682885181459),(481,99135754491495030840434713),(482,954878033323925636),(492,15053020595190753755202),(494,923326993851793540),(496,4685968447312595968073),(497,932334193106534532),(499,623989487689469876103349305497),(500,986377388634980484),(501,119860593524899),(520,2251609936497483573855380341899308),(521,13209454081026391023695),(522,68629042065285668710175448152297291805),(532,76473081499813826927173794),(538,14942227534160608165904),(539,262472305868950137102397882384),(542,71939277553794800009076881),(544,77379554490089513927573649),(546,1013429776953188487),(561,981902380739747986),(570,9372085527155850346583),(571,3579091736498750930966),(572,554664542999747723825853546654),(586,855784545856987271),(587,75566055071195379099197599),(589,123314344747336099095494722),(608,9445746397714998100125),(609,139103321890973),(616,1135030266232471708),(618,3088737),(632,2555846082063747991168796903096350),(649,2892057),(660,5192910944804508079759049199165560),(661,122113314174700370214068253),(664,118211795869897),(680,562980193548156959),(692,66527433310268),(693,14094852773211955454031),(694,436900847075950640),(695,93695846661227923003334678),(697,4021867631414518071340),(706,8744680027829260558468),(711,1648378493358686254),(712,1648386740299874350),(719,4685941425713019543593),(720,9408979015303337099423),(722,1144045712428351662),(729,210015244443679),(735,1153061707843240112),(754,9445881521098324369567),(763,1144052860663316666),(780,9187433413538822389784),(786,9408979004859318968482),(792,17114800353),(795,1040449724912951443),(798,1139534415213011140),(799,1751936540138848260),(800,153936527171609),(801,12130544221903226470881691335905116169),(802,1148548761762881695),(803,1787965337157812228),(804,1751958533056086060),(805,1823994134176776196),(806,1842008532686258180),(807,7674606730971398152334),(808,16980582584),(809,572010484828921878),(810,84632482123891095309066262),(811,9445872514447617368226),(812,3547445),(813,9371909852130196578344),(814,572010484828921881),(815,3547409),(816,572010485097603134),(819,3449113),(821,3514649),(822,3547417),(824,3318043),(825,3350811),(827,3416349),(829,3547421),(830,1002816059063748984961352482820),(831,3547423),(833,633902378470284648873190735992),(835,163281637924902),(836,3449129),(837,3481897),(839,3547433),(840,14352044320389790793794),(841,1783483730447679532),(842,14499618272979467206722),(843,1819512527466643500),(844,1842030525603495980),(846,169328347742237),(847,1157562005512503348),(848,3449141),(849,968391031162069127),(850,4685909874125201203225),(851,140204712976559),(852,176480139534374),(853,62870599741582824055120008),(855,3547447),(856,13208337187766832390185),(857,1035941177416278183),(862,3547457),(863,3252549),(865,3252551),(867,12876304794493026664514),(868,3318087),(870,3449161),(871,3481929),(872,3514697),(874,13209309965838314881071),(875,14942340130748496445506),(876,23689633800),(877,3318109),(878,1148557009912447198),(879,80273342496875),(880,210015244632123),(881,756685010740740136),(882,9335169517714511872120),(883,229254349103172),(884,1040432131384615062),(885,9150661540731674001528),(886,69824827285535),(887,1724948482781536326),(888,3800421132487614603289),(889,139652204838965),(891,20605184100368234344513846969725632540),(892,900800198816596040),(894,175925887311889),(895,954843394345042004),(899,116560446799925),(900,1134987379439861884),(902,3383655),(903,3449191),(904,175930383761439),(906,5192923324204642512491786619789399),(907,32947139699609123953328172),(909,15237582615368918695991),(910,1143994578694602878),(913,1153045214564835488),(914,963850593599782998),(916,3449209),(917,968375087236669593),(918,69823362190029475353534626),(921,819735405523927094),(922,1035908187637710950),(923,3416445),(924,270245117116489736),(925,1720444883154165815),(926,572017632124321840),(927,116560447381558),(931,900803498021822473),(932,633901772531274975454041538590),(933,103911969849406),(934,75564874335441879613825181),(947,548888),(952,1121500773102297223),(953,684627416702812184),(960,1540282755446349903),(965,15839584325),(966,138548934582325),(970,1008886589873487968),(976,871594419880763675687321845785),(980,140204712976574),(986,711649014467035166),(993,123708548628676),(997,1040449724912705683),(999,1153060607123661005),(1001,9445877009802451091630),(1003,810728206269186100),(1004,968389381894381703),(1005,1013428127148482695),(1006,954875284611965093),(1008,1153060607593250989),(1010,139103322087600),(1012,1153061709319487663),(1014,115461787403787006149845016),(1015,10939777126),(1016,117112149975204),(1018,4685864846374794895368),(1019,572013783833567279),(1021,140754468692181),(1023,74960817064825511073480744),(1028,1117012568181407864),(1035,15089828501747556081668),(1041,123708548259973),(1048,76169742915970285777748092),(1052,8228180212511533465736),(1053,571992982950036486357219745924),(1060,328795761368440857),(1065,8486511172590022500448),(1067,170430141227039),(1069,572008833883758614),(1071,140753462108365),(1073,77075810226508334890238102),(1074,1585320401323089951),(1075,139103322054832),(1076,8486403092793753395252),(1078,1116972980930379896),(1080,76773541770015293968515198),(1082,77380661434346623051677854),(1088,824258248752439446),(1096,3837386676580274069545),(1103,1022421581300023446),(1109,626473526762809314453939830934),(1114,4685896380920115945497),(1119,1040455772025577607),(1121,17114652870),(1123,16980148388),(1127,170978085101599),(1128,1540287703718486089),(1129,626473226892776360600414953525),(1130,436900847075663880),(1131,855785096552554646),(1132,1720444882482815007),(1133,423386198426460182),(1134,3468379737509561810952),(1135,3579060201952221798408),(1136,12618009843414641926169),(1137,1148536116574019785),(1138,3383639),(1139,2810185),(1140,3383607),(1141,2547993),(1142,34088551653398),(1143,1720444883153903647),(1144,1139540462862368956),(1145,153937466810393),(1146,140754468946140),(1147,14430027923),(1148,154487222747158),(1149,14906410433264178659372),(1150,860257354125074454),(1151,16711590041),(1152,141303955308597),(1153,9408979015303471472802),(1154,1148557009039925461),(1155,3383679),(1156,9371981909726180876393),(1157,123159530176565),(1158,140754468438203),(1159,130304208502836),(1160,130306355986516),(1161,16711590057),(1162,64987068543702455215636612),(1163,9445723850024745402408),(1164,138553498959968),(1165,140204712886460),(1166,436900847076171798),(1167,572017632325910620),(1168,4685968444013859700798),(1169,9335047913926496157736),(1170,17114833145),(1171,9408668240540568117398),(1172,3416405),(1173,16980394180),(1174,139103724806345),(1175,436900847076171846),(1176,139103322153120),(1177,1040455773166575782),(1178,3514721),(1179,113949781466451338357882935),(1180,1724931989905834064),(1181,1040449725517078678),(1182,1013427028241260745),(1183,1153061709319864508),(1184,9408668240540769443990),(1185,999917328266420359),(1186,210015244501047),(1187,66527433310256),(1188,1148557008301686972),(1189,262470492295739760873408970758),(1190,176475777458214),(1191,981897982156251301),(1192,84118277095452),(1193,67101249760377172994998414),(1194,1144034165945630846),(1195,756688855675338792),(1196,900804043751358516),(1197,140754468700348),(1198,1143998426448035892),(1199,31435023117833409453539336),(1200,262470492037476332793191841836),(1201,77078356066364781506085023),(1202,7932928714643804070023),(1203,959376134184910982),(1204,7933005284632488460420),(1205,89464347903039054343864345),(1206,140754199961781),(1207,833250047327371304),(1208,1040449724912943272),(1209,105015844151461),(1210,3416373),(1211,1153060607928934588),(1212,1153060606586618013),(1213,968389382095683719),(1214,77078356093365488548495390),(1215,7010591510958125162646),(1216,1148522920622260386),(1217,120960977641668),(1218,1139511872942579848),(1219,98966516506685),(1220,9445804952206936891567),(1221,140754468847824),(1222,950360688727212182),(1223,9445872500154973159629),(1224,815248300920062088),(1225,1819512527667970077),(1226,1035937876733272169),(1227,20871364668),(1228,15168282788),(1229,139654889193525),(1230,1121527164602957950),(1231,96723548317138181417304119),(1232,1121498015665127448),(1233,138548666081304),(1234,120960574963917),(1235,170432825581606),(1236,139654889193557),(1237,69823015346214),(1238,3837193009700259790856),(1239,123159530414176),(1240,124259109773476),(1241,1017933926403367090),(1242,247718872306884616),(1243,4685720713594532995080),(1244,2072825),(1245,175930383663135),(1246,89464347903039054343880729),(1247,896305396825923718),(1248,175930249445405),(1249,2089209),(1250,3449175),(1251,1265568125979009046),(1252,227055460081734),(1253,31435650401713008532815880),(1254,31435650392705809278091272),(1255,31435650401713008532832264),(1256,1153061709319880926),(1257,89464348038143194538647559),(1258,210560637919270),(1259,572008833883758630),(1260,1139514621721690274),(1261,154485075001366),(1262,1540300898059345990),(1263,1035941177416278159),(1264,1139531116677685405),(1265,139103389196489),(1266,175930383720496),(1267,7674633752569565028488),(1268,15168315597),(1269,194072325898302),(1270,572010484359217183),(1271,69825498578975),(1272,824251651548455047),(1273,3514711),(1274,1585336894333091927),(1275,69825297047590),(1276,1139534965237235890),(1277,116558433525784),(1278,116558434115608),(1279,463918594066292761),(1280,23689936956),(1281,436900847075967036),(1282,140753461969069),(1283,572010485164728390),(1284,138552692867125),(1285,13909885432916423139383),(1286,1148555905367113890),(1287,7674624745369370738828),(1288,29058342920),(1289,193528073035868),(1290,3137895),(1291,1022421581367271574),(1292,10330568524684251570193),(1293,1017933926738911410),(1294,16711950520),(1295,14093884485548175376428),(1296,18791718937),(1297,15167168549),(1298,1148557008704381135),(1299,846777897297813668),(1300,981897982156111924),(1301,31435650392705809278074888),(1302,99135754459968184181399577),(1303,14610298737421724516418),(1304,141303955308668),(1305,9408830389920510238877),(1306,16711139452),(1307,69822679605273),(1308,262463237929012188374643032068),(1309,27649056776),(1310,71333560125763489279221905),(1311,1121499673590669476),(1312,756683907134595081),(1313,154487894016080),(1314,436899746758729736),(1315,1121500773102297238),(1316,138553498271829),(1317,139650795937950),(1318,15503769766),(1319,2287643984011888607240),(1320,3579051193653321211926),(1321,138550545711189),(1322,3837138962656105013265),(1323,16711606453),(1324,1013428127752904902),(1325,1585320401457291293),(1326,1040449725718405270),(1327,2629913),(1328,1396163716931960863),(1329,1153061709319880894),(1330,153936527040517),(1331,1860056471602651206),(1332,6752319066331931508788),(1333,1040401339421220919),(1334,153940822007830),(1335,122060220833942),(1336,8707881124070914621608),(1337,124259109470341),(1338,123709756727494),(1339,270242367599198216),(1340,9408965508355497320607),(1341,138550679355445),(1342,1062976518337495208),(1343,995412079304810661),(1344,153935319080979),(1345,9150553435095270719608),(1346,12618036865012607426579),(1347,7822131103828367581207),(1348,4686017987458655248425),(1349,896317493198864519),(1350,31435871762645741338132488),(1351,130857387352239),(1352,828754151395762311),(1353,69822218365786218780942486),(1354,15168282825),(1355,1153045214095073440),(1356,4464580488032411901977),(1357,544992735825420310),(1358,6383334645262242160775),(1359,1035937873579024425),(1360,138552693194873),(1361,16913170553),(1362,140754468946108),(1363,1022420481855627428),(1364,7859123709653852127284),(1365,9335065933273747415185),(1366,5030552625516973389041000359534712),(1367,828762948898250902),(1368,9335070436322008604836),(1369,4685864841978694729759),(1370,77075810226509984157679766),(1371,13208364209916567281737),(1372,69824827088921),(1373,4686036005155297280085),(1374,116558702772359),(1375,207264250781766),(1376,15973802182),(1377,990890882524741684),(1378,9445881505702812680354),(1379,1135033560404377661),(1380,1135017067729715261),(1381,138004548583588),(1382,9445872506202152796324),(1383,77380661294708645384437919),(1384,1720444882482872351),(1385,16711606441),(1386,1153045214564942031),(1387,900819991636017215),(1388,9298059812248247607377),(1389,9445872497403442348194),(1390,9445872506201682968733),(1391,193528878342238),(1392,7047444454062500708488),(1393,846777897163571333),(1394,414377899525873672),(1395,3579051193653321211912),(1396,1153061709319749822),(1397,14647012062339038109700),(1398,13208364209916567019561),(1399,1720444883154198590),(1400,7822234725106060394580),(1401,1139540462862303411),(1402,138003139313814),(1403,1585320401323122719),(1404,1148557008368713906),(1405,1396149973036507155),(1406,1153060607593193645),(1407,1139527817807634633),(1408,1585336894333083733),(1409,1540282755445891091),(1410,1585320401255964703),(1411,153933708468243),(1412,77078171589914098054824056),(1413,15503483006),(1414,9150589481488032718968),(1415,74961333861926786544353400),(1416,626472621212277855036726567032),(1417,572010484359102495),(1418,66527433293872),(1419,127008023109798),(1420,436899747228540953),(1421,14647975838707683155993),(1422,1261048030589820950),(1423,14130629332913430413334),(1424,176480139853886),(1425,968389382095757447),(1426,968387732626989206),(1427,1116978477884440637),(1428,9150553421901131186296),(1429,210015244132399),(1430,1720444882952527919),(1431,262470492148165809933201719312),(1432,1040453574143418569),(1433,140204713033950),(1434,9445881522747390484639),(1435,140204712902846),(1436,1139542110049312935),(1437,153934379556869),(1438,66527433007126),(1439,9298163434072474353694),(1440,15238051006223510855735),(1441,210015244607582),(1443,1071986467176579217),(1444,140204712927439),(1445,1148544913740849353),(1446,9408974489713611079710),(1447,1720568580225638479),(1448,175930384293947),(1449,108312969494662),(1450,175930249535519),(1451,9298118379385845235836),(1452,66525352976425),(1453,140203236311206),(1454,7932955736241568268447),(1455,118210788319255),(1456,1396146123605008409),(1457,824255500174696583),(1458,1153061709319471277),(1459,9408979006507244077215),(1460,1040449725315408017),(1461,65894390187793823386845316),(1462,33551602663459632861003820),(1463,76471568700152851159310493),(1464,194065480204296),(1465,1819512527466668073),(1466,127008761110703),(1467,140204712566957),(1468,981902380337037398),(1469,31434764813864688064708633),(1470,1148548762098712766),(1471,9335070431924297564328),(1472,968389382095954055),(1473,9408979010355669147810),(1474,25703202876),(1475,999917329072046230),(1476,69825297104956),(1477,436900846270357512),(1478,63473212927221098099327446318045315116),(1479,34088887197718),(1480,227057674731575),(1481,34088887197704),(1482,1589840494832894014),(1483,9335169515514481582200),(1484,1139540462862303419),(1485,69825297104944),(1486,31435023117832309941911560),(1487,34088887443478),(1488,153934379556881),(1489,1117012568382709880),(1490,15503753380),(1491,34087612129297),(1492,77380587633839737786450082),(1493,17114800312),(1494,1720480069539602523),(1495,170432825581590),(1496,69825498415135),(1497,139099496185896),(1498,9445881505701604638879),(1499,633902377326320781931528315037),(1500,238048428613670),(1501,122408425186410819356295234),(1502,1265545583842869270),(1503,119688342092277903713206338),(1504,8228216247351033626654),(1505,139098422444056),(1506,119861063303365),(1507,1585335794821480533),(1508,1585335794821480477),(1509,103366442524835),(1510,999917328869679127),(1511,1040449725516660871),(1512,117110136160284),(1513,968389382498754719),(1514,237501021913168),(1515,8523413684433464918150),(1516,1144031963700273247),(1517,110514207334535),(1518,15168348293),(1519,999917328266616967),(1520,8523395679379461947524),(1521,1153061709319676109),(1522,7674633752569565028492),(1523,100067638714422),(1524,53198639737299335484866695),(1525,572017632325533727),(1526,170427993546777),(1527,122060220809287),(1528,9334863215757259079752),(1529,1612345848116158543),(1530,7674638256168252850309),(1532,1585320400517718047),(1533,631405037375556281070769217698),(1534,140202431144134),(1535,1040455223679312073),(1536,557137400726875964603970633879),(1537,213312571277356),(1538,1585320401457192977),(1539,1139548160517742812),(1540,628929761796811335630515847318),(1541,13758922916),(1542,999917328870596761),(1543,1860043277261791305),(1544,7932991765588678590617),(1545,63778253305456582278062212),(1546,1035950523265114246),(1547,69521167673658758919274630),(1548,828749752879423623),(1549,1720444883556900943),(1550,1720444884026613847),(1551,995348850271772694),(1552,175942530408493),(1553,15168086189),(1554,1121527164602957921),(1555,1585320400987488287),(1556,15839584420),(1557,188022797295683),(1558,15839584452),(1559,6752265023136403062824),(1560,118211795796118),(1561,7859128219300793450536),(1562,959366237707616296),(1563,1153052362329686097),(1564,136905171460193),(1565,140753326710833),(1566,120960709206212),(1567,120960574963913),(1568,227054990180374),(1569,9445872506202488479932),(1570,4685968447862754230310),(1571,563003285842878486),(1572,98967322140813),(1573,1540278906014588953),(1574,1261055726500126728),(1575,137454457340082),(1576,8486502191235465855176),(1577,77380661366800326631866544),(1578,7563957791726800871560),(1579,14227628085),(1580,120960574963845),(1581,124258304163973),(1582,1261055727171215367),(1583,226513421869150),(1584,38386973823958131698753565),(1585,140204712517791),(1586,193520556818509),(1587,103367843486942514710650889),(1588,1153061707238989983),(1589,626464157550773273936029540509),(1590,120960709206217),(1591,122060489285782),(1592,139104999973084),(1593,9335052420825128099997),(1594,127008761307337),(1595,1148544913740783817),(1596,1153061709118496990),(1597,810733705035440260),(1598,1017921280006226052),(1599,139103322210492),(1600,13909313446075121041416),(1601,1153061707440578750),(1602,1153061706366836926),(1603,950367285595668612),(1604,175926021627933),(1605,8523224525001905701000),(1606,9445881514501254660255),(1607,1153061706232479903),(1608,9335178530960543547549),(1609,1697904892972556313),(1610,129756667912356),(1611,7416419867933875028103),(1612,8191322758099807690777),(1613,16711491737),(1614,17114833116),(1615,118211594543254),(1616,175926021529617),(1617,14906410433264178659369),(1618,17614238560735380151456110419145769004),(1619,2040033),(1620,210015244632119),(1621,139102919499972),(1622,122060220809351),(1623,999917328669073543),(1624,122060220833927),(1625,8523395679382683246727),(1626,16980394148),(1627,8338883196601329025156),(1628,118211594215559),(1629,116560313131092),(1630,238052790689814),(1631,4685909891719534927897),(1632,129757540425929),(1633,38387195238940657974698025),(1634,53332152672281),(1635,1139518469944688692),(1636,1139528917520589001),(1637,8486466154740724072582),(1638,8191322758109539254407),(1639,113812943962248),(1640,104465954168995),(1641,1040442027995627655),(1642,138003609215111),(1643,127008022798471),(1644,139104932520089),(1645,1040445877025054916),(1646,1157562007659970644),(1647,140754199945369),(1648,122060489285767),(1649,66527433007112),(1650,130855843766437),(1651,14093884489946423287870),(1652,66525352763417),(1653,7416419872882147139734),(1654,141304223744096),(1655,981901280825409620),(1656,14905446626656480796713),(1657,8818579612809165349060),(1658,887308094182588581),(1659,113648361906990899681460265),(1660,1139547609687818408),(1661,1008926177124515936),(1662,12618144956902162227225),(1663,76473265944715673285705885),(1664,981897982155882520),(1665,1148557008301441183),(1666,77380661434355418943291554),(1667,77380661434337277001351325),(1668,1860034479021023257),(1669,77380587633858430155210914),(1671,98966248038424),(1672,1139537712002793640),(1673,31133418915280303409061913),(1674,1585336894333091871),(1675,17114652838),(1676,1153061709319610556),(1677,16980582625),(1678,16980435108),(1679,139103724544169),(1680,9335065932723455115348),(1681,1148557009912193183),(1682,14906410421715883859997),(1683,122060220588179),(1684,8154384229017440518280),(1685,7859258844035449143429),(1686,139103388999853),(1687,127007888842916),(1688,4058752127205888016406),(1689,1153060608667254963),(1690,824258249356419222),(1691,999917329071923353),(1692,572010485164728342),(1693,103915929854108),(1694,626455392838612595821153370271),(1695,1040455773166313607),(1696,1648378493358686257),(1697,810739200848347188),(1698,129755862343813),(1699,9335169515514951745656),(1700,828750302635253896),(1701,1396172513494884393),(1702,860289795288826018),(1703,9335047913926496256052),(1704,7010591510957722427527),(1705,1860034478551121945),(1706,69824827326495),(1707,116561924391109),(1708,1585320400853270605),(1709,21476401212),(1710,1819524075560099884),(1711,1062973768954421416),(1712,314468810091802611547632033836),(1713,5132068671078403787905528015323292),(1714,1139534415213011077),(1715,628940642682585683704784609415),(1716,1819512527802261548),(1717,981897982156128310),(1718,207262103035942),(1719,1135026966690889852),(1720,8191322743814277611670),(1721,1842030525804879918),(1722,623978001639660807331530440857),(1723,936859236700463249),(1724,1035947774888738918),(1725,1697926885419704361),(1726,309517049676330112222436499502),(1727,139102382563529),(1728,13154754729),(1729,981897982156013608),(1730,3837283095438648614920),(1731,1148522919883980959),(1732,1819512527668027438),(1733,756690507694317608),(1734,871586563781514671605471174684),(1735,127006747828393),(1736,102266461036706),(1737,103366375415977),(1738,860288145685758111),(1739,139100369002649),(1740,756688853527756828),(1741,77380661434336727245512800),(1742,633902075685373372110017118224),(1743,127007888580741),(1744,9408978992213727133853),(1745,1139547609151111356),(1746,8264965591174996852832),(1747,6789226074075533926550),(1748,9335065932173363380383),(1749,16980598980),(1750,1153060607593455822),(1751,9150409306713055330424),(1752,428359293447726618612752400430),(1753,139103388934313),(1754,127008761045158),(1755,31435871731111196889497625),(1756,1153045214430232721),(1757,9150598493085333971064),(1758,5192923322995532342541559224672418),(1759,9408956492908697215096),(1760,9445872497402972487837),(1761,995412079304810628),(1762,1126026915134218418),(1763,8338883194402104443012),(1764,71939609054679745840750600),(1765,138550545391668),(1766,62870046294216368882516103),(1767,17114832989),(1768,5054687129612434219030),(1769,1116972980930379829),(1770,1062973771706179748),(1771,227054990057503),(1772,9150485859658302169097),(1773,13758963876),(1774,8265145769249046364316),(1775,60150848751903525773131908),(1776,170435509936150),(1777,9297983259302731743356),(1778,9445872507300859060397),(1779,6752310067929776644246),(1780,1153045214430601376),(1781,9150296695277598482455),(1782,99135754568056224639754248),(1783,16980598948),(1784,139103322210468),(1785,153937466613785),(1786,1153061709319626942),(1787,8228243265655498244148),(1788,1071986467646333097),(1789,77380661434338376915804322),(1790,140754468757692),(1791,124258304303237),(1792,238710573406298120),(1793,140753327489135),(1794,2072739),(1795,9445795937860856701104),(1796,1076487319165960318),(1797,9445881521098727366875),(1798,9445881497455267430559),(1799,10330568534579856269337),(1800,139650057355385),(1801,9335065928323260465273),(1802,140753327480999),(1803,9445804952208480682159),(1804,34437981668990916740608542063470800620314119446557),(1805,8043721780623161327668),(1806,1139514621721690279),(1807,1153051260939264175),(1808,633902378470284639525328380024),(1809,1139540462795194525),(1810,633897239908253894097582301225),(1811,123157382897760),(1812,8523413677836462293154),(1813,9335183031809378451618),(1814,549700692145365843807275499662),(1815,9187302795410767290504),(1816,9335061429123894853728),(1817,77380587638362031258935458),(1818,3579091732649990234137),(1819,860291444757594268),(1820,65894242622850078675615876),(1821,1139523419156750481),(1822,8707818078075520057476),(1823,139103388999849),(1824,153936527040529),(1825,77379960354484634089234628),(1826,1130507972356915350),(1827,633902378470167554729700483229),(1828,1139540463332327612),(1829,633901773490789448500026712148),(1830,9335119974269716119636),(1831,1585320400316342301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610326,get4 s2610326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92134c32b04d1 0x27aa012c0b3047a 0x2b32059c51d0636 0x9bc6ce423d853e) (w 0x16742b18b1504ce 0x8f41ba8bc5110e 0x245c41b880115b6 0x17b464e85750bf2)) (q (w 0x245e4ad82f311ea 0x99c49a80030b79 0xe2ef8b150e5e 0x16740018e171329) (w 0x2b6c11e8375178a 0x170c2ba87cd1006 0x256c17988f50bda 0x2b362ea891709c2))) (q (q (w 0x241c30885870005 0x157c001c5df0e4e 0xbcc2ba8d11105a 0x175448b84e112b6) (w 0x13840014acd959a 0x2b6c2ca8e168007 0x2f140018e05132a 0x245c566823d06ea)) (q (w 0x170c2f682f30baa 0xe2ba88f512b6 0x21944028dd70e01 0x20743a489231bf6) (w 0x314a3a4c4990f9a 0x2c542b482670636 0x34442cc882d0abe 0xbcc2ba88371452)))) (q (q (q (w 0x5c1b1853490cb 0x15d45e28013001a 0x166440089d8922f 0x284c2de4acd8b3a) (w 0x2c543978267126a 0x156c4844a138bbe 0x9541298419190a 0x38142dc85b713b2)) (q (w 0x219448b8acd1426 0x131425a84990aea 0xc2ea874905e6 0x148c21685b68e93) (w 0x21962ef872f126a 0x242470a8399110d 0x8942ce88650ac6 0x255441b8dd50366))) (q (q (w 0x24fc2e1881d1002 0x15d43a48aa5121a 0xc26284b50932 0x380c30843998baa) (w 0x15b43808267120e 0x126417984e10a3a 0xdd42aa89948e93 0x177c50385350706)) (q (w 0x247c38285870e52 0x2a942e184e10a3a 0xc24c83990e92 0xbbc3de40038aea) (w 0x37ec42182f30676 0x24fc7188e270fd6 0xcee0018575193a 0xd521ccc2770449))))) (q (q (q (q (w 0x177c39886bd1c4a 0x2f1443d859d0ac6 0x20ac4ec823d06ea 0x15d447a85ed0baa) (w 0xbcc00188110fd6 0x16dc21d887a8e93 0x389458a88658ac6 0x38c471389d90b3a)) (q (w 0x1fac2ba82f30e92 0x21923a4c0031022 0x219640888530b2a 0xc9c4218da50581) (w 0x1ef40dc83530636 0x241c71285b303d6 0x1c9c2ce86bd0d1e 0x6cc2ef82250e62))) (q (q (w 0x20ac6ea81a1036a 0x171c71888650baa 0x2a94486895b0b86 0x204419d88b10e92) (w 0xe2ba80030fd6 0x2ac219dc389157d 0x345e2801706c6 0x171e26284b50026)) (q (w 0x34c23a4cbcb0fa1 0x2d3c36b4865837a 0x241c49a8c65060e 0x9ac6ae87270e5e) (w 0x138458a85690bbe 0x2c540fb83529427 0x2ac6633812a83ef 0x10541958b2d06a5)))) (q (q (q (w 0x207432d85211562 0x2054403846d0c56 0x2394398866d0d7a 0x1cbc49a8727120e) (w 0x4ac00e814c957f 0x12ba00ec67b0cda 0x2e84597467b8d8e 0x31942908b4f1562)) (q (w 0x2d3a363c4e1060e 0x24d43938acd920e 0x2d0c4624b458e5e 0x9a41838b8c97ef) (w 0xc0435e8907126a 0x1cc4393872f168a 0x284e27085df1426 0x239448386670d8d))) (q (q (w 0xcac1c986b50d72 0x2cbc1378b9b0642 0xe4e27083070a42 0x11cc2c788170e41) (w 0x241c1348b3b0c22 0x1c0435e866d11ca 0x157c27083930e16 0x103c37743939426)) (q (w 0x1b1e2708521169e 0x1c0447289070ad5 0xd522b5c4e10d8e 0x287c363c30104d6) (w 0x241c39485df0abe 0x1c2c38087050d7a 0x1bbe1eb84e118ca 0x357c30885870b75)))))) (q (q (q (q (q (w 0x163a629c5750a5e 0x49a128c61104a2 0x19b42c7cb3b102e 0x32161ec8c678e62) (w 0x1e9a31fc63f0d81 0x6ec2c84d0d81ae 0x34460d08c288b23 0x234440980dd18a5)) (q (w 0x1c9c48388e5103a 0x18242f68e089a63 0x33d41bc8a7d19ca 0x14bc614853501ba) (w 0x34c45098c0f1176 0x10b464e8bf70aea 0x1d9c39389070a42 0x1cbc49a8e4f024a))) (q (q (w 0x17545614a7d8bbe 0x17e453e84e101ba 0xc6c295856894fb 0x3494427810b02f2) (w 0x1d8436b809d0306 0x196c5ec88c512aa 0x135c27084d90c56 0x148c28e8433085e)) (q (w 0x29f424c84b5098a 0x145c001846d1c9e 0x1cbc49a87310d7a 0x14ae09287670bbe) (w 0x1d8626c849f0a39 0x284c53ec62b110d 0x177c397893518ca 0x138453e4cf590fe)))) (q (q (q (w 0xc295880b19ea 0x14ae09287670a2e 0x36c61f80dd190d 0x1cbc49a851d0932) (w 0x18ac0014a7d86ea 0x1a744ae4d318a2e 0x34c41ba88c70342 0x3142958a7d09c2)) (q (w 0x14ae2ef87310cb2 0x204c629828f1b31 0x8bc58a469d903a 0x1a746868a1f04d6) (w 0x10bc23888d1076a 0x14ac47287310d1e 0x14842168727120e 0x8be2ef872f126a))) (q (q (w 0x1e5c06a85d51049 0x8be698852b045e 0x34c411784e11a19 0x18ac686422f8a56) (w 0x14ac1178a7d09c2 0x8be2ef85170006 0x33d2295cabf0ed5 0x284c3c38b3b0002)) (q (w 0x19b43158bf70a56 0x14843b089070e62 0x30ac397893518ca 0x62ef872711ca) (w 0x14bc45d84131c31 0x14ac5fb85351426 0xec41ba862b0aea 0x14846328c2b0002))))) (q (q (q (q (w 0x1c3447285170006 0x1d841178727120e 0x62ef872f126a 0x2cec1ec88170251) (w 0x1e1c4628e4f00ca 0x18ac295888710e6 0x24d43b087310cda 0x1a7626f84e10e5e)) (q (w 0x1952509c4df1909 0x152a237c38308de 0x1c8423785470b22 0x12a4291842d18ce) (w 0x14d429788bb1426 0x14ac4398787118a 0x1cc4336862b0aea 0x24d43b087270e1a))) (q (q (w 0x1a7426f84e10e5e 0x434e83750bbe 0x177c11785170006 0x11be0ec855a8003) (w 0x38446886e31026 0x7e4160452b9016 0x16ec1e785cb0a5e 0x33c29583750a6a)) (q (w 0xc6c2c380eb0706 0x2bbc60e847308e2 0x15ac67e86f7100a 0x1e3c3158575103a) (w 0x3142fc88150ed6 0x30ac48385170006 0x19ea0fcc42d11ca 0x148406285f90f02)))) (q (q (q (w 0x30ac397893518ca 0x1c9c4838bf711ca 0x11bc3b9452b8bbe 0x3843be85870ede) (w 0x234460e8945019e 0x23943ba87870ec6 0x38c412446f920e 0x11bc67487970baa)) (q (w 0x147429584710706 0x1c9c472872f126a 0xa443b6446f8bbe 0x1824179829f0256) (w 0xf3c0d085c300a6 0x11bc1ba88c70a6a 0x18ac2ba84710706 0x239439886590cda))) (q (q (w 0x10b428e84990e4e 0x177c39789350a42 0x8bc28b800303f2 0x14743938c650002) (w 0x177c39789350a42 0x11b4315865a83f3 0xa7e0fc85170006 0x1e1c237cce9110d)) (q (w 0xa44561447189c2 0x170c64880e305e6 0xdd446385350342 0x15d43d384c908e2) (w 0x1cc432c85f90c56 0x7e414f84e10bbe 0x145c001822f0002 0x3142ea89568003))))))) (q (q (q (q (q (q (w 0x158c2ea895883f3 0x29f406e8cf6845f 0x8bc000855f018a 0x7e600081f9018a) (w 0x30bc6ca829d142d 0x14bc4098219100a 0x231c29a81b50366 0x200c1db880b06ea)) (q (w 0x207455c85d50f5a 0x7e40008e050ed6 0x15d428b80030c56 0x1bbc2b58392845f) (w 0x1e5c43f8887053f 0xa7a1c9c8510eea 0x21843be879f1166 0xdd429a852f1212))) (q (q (w 0x8bc2b1855f0726 0xc31581f90002 0xfa117c5750a2e 0x6da14fc99501c6) (w 0x324407080e3062a 0xdd446385350b86 0x42ba822f053e 0x330444341f983f2)) (q (w 0x196c48485630a5e 0x7e4270862b0aea 0x145c001846d0002 0x2bbc596826c8003) (w 0x2d0c198832d1376 0x1aac04e85a483f3 0x16ec0c1807d0c9e 0x1d4441b827f1416)))) (q (q (q (w 0x365c64e85d50f5e 0x12646eb85df0aea 0x148428e842d0866 0x1cbc49a87270002) (w 0x1cb4416422f8bbe 0x17540f1896f103e 0x1c9c472846d11a2 0x38146cb83b10bbe)) (q (w 0xf52117c22f0002 0x221a136c3750102 0x12641368c9d0202 0x4290851d085a) (w 0x241c47287310d5e 0x177c39789350e4e 0x356c24a4101845e 0x32c4ac86f905fa))) (q (q (w 0x1cc435e80c501b6 0x404216826d107a 0x8bc39789350a42 0x7e214fc0010bbe) (w 0x1d9c64e8d0d168a 0x241c39886bd024a 0x126463285210e4e 0x7e639789350a3a)) (q (w 0x1edc0858da718d5 0xb2414f879703f2 0x126413687df107a 0x4290851d085a) (w 0x8bc2ef872f126a 0x30ec58a41018202 0x2a9424c82f30a46 0x15d42f58c9d0c56))))) (q (q (q (q (w 0xeec00f836c83f3 0x13542ef422f8782 0x20dc0fcc1f9053f 0x138400085d51b2e) (w 0xcec2ef41018202 0xe4e3158e468677 0x1c9c48381f90fd9 0x19b447981010bbe)) (q (w 0x27621dbc5df0e62 0xa0c161831117f6 0x43b48d9308e3 0x12561db81010ede) (w 0x1dd226ac0d10ee5 0xd941ba8053151a 0xb0c0d788c7130a 0x1dbc00085d50eda))) (q (q (w 0x23f2295c101076e 0x1ba40e882b901d6 0x4161852b0efa 0x1e1c1db876f0506) (w 0x4042ea876d092a 0x14ae0808d0e892b 0xb0c0728d5109a9 0x1e1c3b283410a56)) (q (w 0x424a84e109c6 0x12561db81010ede 0x24d426acdcf0a39 0x7da295c5df0e5e) (w 0x1d8420a86d7165a 0x30ac48387310d7a 0x24d4632872711ca 0x7de2b585df0e5e)))) (q (q (q (w 0x17e44878df918d5 0x1bdc60e85870fa2 0x148421681f70f22 0x15ac40f851d0932) (w 0x1ebc2fc80c5120e 0x24d46328c0f1572 0x1c9c4728c2b0e5e 0x2fdc2ea88370bbe)) (q (w 0x241c1db80010a56 0x105624a85df0e4e 0x1054295c5d51059 0x2cd2080c101007e) (w 0x207c41b87af0c56 0x138426b83b70baa 0x1e4a080c10109c6 0x303c0fb841581c6))) (q (q (w 0x241c5fb83b7109e 0x4040fc85df0e4e 0x25fc70e82be8ad7 0xb0c17985690636) (w 0x3ac2b585919b26 0x15ae08080011536 0x11c42b4831b19a1 0x218a327c2c305e6)) (q (w 0x289c5e581a91442 0x195616182830c9e 0x164434ec11510e1 0x7e45ec884f01ca) (w 0x4236856b09c2 0x25f22b5c101076e 0x1c9c472847301ee 0x211408084950bbe)))))) (q (q (q (q (q (w 0x7da239c56b076e 0x2394398866d1562 0x1cbc49a85210e4e 0x40420a81f78bbe) (w 0xedc239884f108e 0x25f44274415892a 0x15ac42284e30202 0xede1db841509c2)) (q (w 0x22ea20ac64f1235 0x3ac374879f03ee 0x241c20a8bf71536 0x24d428e84990e4e) (w 0x19520fbc5df0e5e 0x10562ef87310cda 0x38c2b581f70929 0x7de0008101076e))) (q (q (w 0x2f6445d869d0dd1 0x3940fb84e1082a 0x1254000846d076e 0x1df2080c56b0202) (w 0x386c13641f7807e 0x17545618825096a 0x157430680010bf2 0x343c3158be30202)) (q (w 0x40f9852a876f 0x317c13641f3876e 0x20dc41284e10e36 0x157400085d5103e) (w 0xede0f98d0f0202 0x14844e283b313b9 0x2d044a287010e82 0x20dc41684e117e2)))) (q (q (q (w 0x40406285d5103e 0x37d20f9c3b703e6 0x12d46c08a291c6e 0x2b0c55283750992) (w 0x18ac5f185d5104a 0x42fc860d0bd6 0x20da1d9c1010aba 0xecc2ea881f0432)) (q (w 0x49401f852b03e6 0xdd446341f383e6 0x365c0d787750767 0xede080855d0002) (w 0x36f42cc841b13a1 0x381464e8aa50b8e 0x105631585eb035e 0x86444344738002))) (q (q (w 0x40d788c706ea 0x11cc1db81010aba 0x6bc1d943b783e6 0x42ae83b7107a) (w 0x1df21dbc1f30202 0x7cc0008d1f1b2e 0x194c45d4495876e 0x468f80fd08e6)) (q (w 0x11cc68f884488e7 0x7cc00083b7092a 0x4c6bf8afe83e7 0x32ac1e88419075e) (w 0x9b61ba808104da 0x381429a883b007d 0x15d42978d9f1a3e 0x22ec2ae8886876f))))) (q (q (q (q (w 0x20b42ae882488e7 0x1df42ae8774892b 0x4042ea84948a57 0x5c00983628203) (w 0x24fc5f184b51bf6 0x15ae2ba862b193a 0x172c50b81f50581 0x2ae43d78d9514d2)) (q (w 0x15ac70885d50eda 0x35146c088c70a6a 0x11b4080837504da 0x4702857503e6) (w 0x36440e482048203 0x6bc6c9830b13b2 0x470281010586 0x423683b703e6))) (q (q (w 0x67c4d8400183e6 0x2a2467641018332 0xc9c2b441f39086 0x204442981f283eb) (w 0x7ce00088a70006 0x18e462182f303e9 0x26547098be70aea 0x15d460385c5187e)) (q (w 0x28b2136c1f3097a 0x20f43b783b78712 0x1b440fa8805108a 0x8f41b285df0e5e) (w 0x2654136871501ba 0x301c17985c5187e 0x7cc25e86391886 0x471341f38aea)))) (q (q (q (w 0x374674877a84db 0x9b4000881110f6 0x4671877a8b23 0x192c07881268b8f) (w 0xd541908b730c9f 0x1cc433686bd0ad2 0x171c02d86558bbe 0x1dec40888a910ba)) (q (w 0x171e000800319da 0xbcc2ba837511e1 0x6841d945c78b8e 0x177c398868f13a6) (w 0x20443bd85c70767 0x193c4c945c78002 0x363459d82690caa 0x19b449a83b30b8e))) (q (q (w 0x177c398872f0d7a 0x9b42c880dd0ef6 0x2044429862b19da 0x217445488a70006) (w 0x4b460440038002 0x34cc69d85ef0266 0x15d463f8c71193a 0x12f449881850316)) (q (w 0x61c3a743b38c72 0x2f141df8da900c2 0x1eb41c481fd06ca 0x204c405876b1006) (w 0x12f463885ed0c72 0x171e0c3874683fb 0x61c1aa826f0ea9 0x2f141db87b71b52)))))))) (q (q (q (q (q (q (q (w 0x17b463f82f306ca 0x29c2327c4bd18e2 0x1946714237846e 0x8dc327c64f10fa) (w 0x170c2d981fd1a1e 0x15d463f8c711c26 0x1af432c89070da2 0x177c39887270e5e)) (q (w 0xc25e81f30766 0x94c2de41fd932a 0x2b6c6ca8e450b3a 0x2bf43e687ad185e) (w 0x36a42e383be846f 0x1dd43be87650712 0x2f1421f82370c9e 0x8f42d9836506fe))) (q (q (w 0x31fc63887150bda 0x1af448386d10aea 0x177c39887270e5e 0x7cc4ca81fd01ba) (w 0x7ce0018639097a 0x113c2ba83751c85 0x11b4001863903e6 0x7ce06d8c868007)) (q (w 0xf2a0fec4591465 0x257211bc3d5008a 0x171e3c383b38baa 0x184a327c0e50ee5) (w 0x3f41938c930ade 0x1c9c48387310d5e 0x354406887948adf 0x3232ac2c301ca)))) (q (q (q (w 0x34f234ec43b088e 0x19563f58655067a 0x381425e8e3318e1 0x36c00982e48d57) (w 0x18b41d482e70196 0x160c2c084bd1292 0xa942a642e5920a 0x1aaa152c70d1882)) (q (w 0x365c41542e78c72 0x400185d50ef6 0x1aae50a8ab68753 0xea600182e70751) (w 0x42ea84151055 0x1ef432a8842882b 0x10544588ab90ade 0x42ef85d51056))) (q (q (w 0x231c0d78e26882b 0x10542ae887b06ea 0x8041ea44158002 0xea417384148adf) (w 0xb9c00143a98006 0xe00083a9114e 0x192a1d4c3271a11 0x1004304441594ca)) (q (w 0x164468f826c8cab 0xb94098426d8006 0x60018001007e 0x14bc2ba8e151b69) (w 0x400189d90c72 0x9b425e8c7f04da 0x6001892d1c0a 0xe13886490d35))))) (q (q (q (q (w 0x3ec02a838f11b9 0x4c6607866280ab 0x2012136c32112c1 0x812172c81d064e) (w 0x1764460438f8586 0x223a374c6290b23 0x174c44746ef8bae 0x1c6e2e888c08e2b)) (q (w 0x20ba396ca6f0e29 0x1acc15f47478baa 0x223c072882e8eab 0x48436f85d30baa) (w 0x1e0644e88470232 0x6cc2e78311154d 0x17ac22b8283156a 0x1754460888f105e))) (q (q (w 0x23143f985d10ba6 0x1e0644e88470f02 0x22f23f6c5db111d 0x1e0646287811756) (w 0x4c00680170dbd 0x20bc37485e09077 0x176441746e9858e 0x1ba438d88bc90bb)) (q (w 0x218e42388c50f02 0x15ac28585050019 0x2be43158be31706 0x223c41784570506) (w 0x22f43f985d30baa 0x218c42387810dd2 0x22f22b5c89d118a 0x115c23d46e98ba2)))) (q (q (q (w 0x44c46b87468f03 0x245401983d090c7 0x157440a887f0102 0x153c2a483830abe) (w 0x1d1a2a4c1130ace 0x6e42a7c2bd0506 0x322a4c1130a92 0x278c22e86df18ea)) (q (w 0x21fc49d87cb0a5e 0x20542ef81130ac6 0x22cc2a781d103b2 0x1d04394870f0a92) (w 0x159c431831b0c26 0x2c522a4c71b0226 0xb143a3454f84de 0xacc45e88470a92))) (q (q (w 0x12f438a4549908e 0x18e429289b9117a 0x1654560471b887e 0x1e0465889668e53) (w 0x175c2ec888f105e 0x22743f9871b1182 0x30041bf86de8e37 0x115c53787811962)) (q (w 0x230469386ef0fe6 0x1bbe38d8847113a 0x1c6e25984bf1075 0x46436f8d650e29) (w 0x211c44e872d0242 0x346c45e47158dde 0x33e2377c6ef0e2a 0x97e12f82cb058e)))))) (q (q (q (q (q (w 0x174c4478bc50c79 0x1c5412f88bc8e2b 0x25b442e425f8e36 0x1ba412f88c10c76) (w 0x13e4279825f1182 0x97e423889d0dde 0x1b7e08c81210dbd 0xc6c3e0811f0575)) (q (w 0x159c5fb861309d2 0x347c45946e98c1a 0x1bbe2b1855d102a 0x12d436f8b6b08fd) (w 0x1fcc63680e51992 0x344445946df88ae 0xe0c0dc854703da 0x47c03284830582))) (q (q (w 0xb0c2ba87c1102a 0x1ba426b84e90636 0x1c344838bf70c26 0x177c39887270d1e) (w 0x115c36f887f0dde 0x17442e988c1111e 0x22742b38a57117a 0x1dfc45482830c1a)) (q (w 0x152412f87470dbf 0x1ba6423889d0ad6 0x1fb238ac32d0c2d 0x13a43e0811f14de) (w 0x247a38dc82f09ae 0x159c5698cf90932 0x22f438d882f0b22 0x97c45486df0dd2)))) (q (q (q (w 0x211c44e856b0a92 0xfa469383ae84bf 0x11401383e50912 0x11ac1e583d509a6) (w 0x14f40cf85c90b62 0xdd469789b11bb6 0x111c2d28ce48a93 0x2922b5c21307b6)) (q (w 0x169467284510322 0x15ac26983e50912 0x30b40ef82c11496 0x2fc23582130af2) (w 0x6dc0078289017a 0x152401880e7190e 0xdd431785e705ae 0x29bc62783ae814b))) (q (q (w 0x134c1f28489091a 0x116c05e80c108d6 0xf5403d804506be 0xdd42d885770796) (w 0x11f203dc1010c76 0x111c00b83af0912 0x2f41e883d50832 0x11ac0738201001e)) (q (w 0x17240d785e71936 0x351461685350a7a 0xa4203dc37500f6 0x236441441918f1a) (w 0x64441b89a10f5e 0x1c2c3808659120e 0xd1c48c8bd90a3e 0xe7c024842d0912))))) (q (q (q (q (w 0xd8c1e883d509a6 0x4d409782130ad6 0x49416680cb0266 0xa7424c80a5036e) (w 0x68401885e708d6 0x30b429a853d0b92 0x1ec31d83750c5e 0x1f1c3c68bb080f7)) (q (w 0x350a052c5d91462 0x20b461c85870c26 0x241c15481b9037a 0x4be1a786b511d2) (w 0x200c09783270d3d 0xb4c09289a105aa 0x18ec415412f860a 0xb4c3c88835025e))) (q (q (w 0x64631d88ae826b 0x206a1a3c1350bb2 0x7cc23545498bb2 0xd1c052813483e7) (w 0x4d614182bc814b 0x11f423f850d0759 0x155402781da868f 0x17b463845918aae)) (q (w 0x2f341e0469f8966 0x1cbc33686d10252 0xea435a46df8e62 0x6740cf85ce8dd3) (w 0x1cb602782c08e37 0x1d1e41380c51051 0x1e3600080c50dfd 0x5400580110fce)))) (q (q (q (w 0x1fb61cb847a8f83 0x1fb23f9c4230b79 0xac1b047ed89f2 0xe5c3f68bdf1a4e) (w 0x1f0a015c4f90872 0x5c006835d16d6 0x31467744398026 0x4c1d6483b96f2)) (q (w 0x174c65d485d8832 0x21c60328b7090c7 0x120423f84910a29 0x4ac00f84669153) (w 0x1c0c494870b0cda 0x7f625b81fc803f 0x119e090811906b9 0x231613583031359))) (q (q (w 0x63a46cc327173d 0xd7c1a480d309f6 0x30445c08d7102da 0x954144898d19d6) (w 0xaf41438273057e 0x956164872b0226 0x27c2478c5d91191 0xafc15e828712e6)) (q (w 0x322a47ec2c90226 0x10841d6835f00ee 0xafc4b982890e56 0x44c16482bd050e) (w 0x88a12ac8fd04aa 0x13c68b422389f6 0x12ec235472b9186 0x91415448fd978a))))))) (q (q (q (q (q (q (w 0xd7c1b0847a920b 0x1cd468f86e29213 0x1f5c2ae85630e12 0x24662ea85df0ba2) (w 0x174448fce050e11 0x31441f492986ba 0xc144a8492d9082 0x252617e8bb09277)) (q (w 0x225a4acc2ff1761 0x303c380495d9756 0x25fe27588d092fb 0x222a4c2c9c7024d) (w 0x15624c6c0c50002 0xe744d6c19b033e 0x141451447e78fce 0x43a349c78a16))) (q (q (w 0x8546ba47479052 0xb4c1108199033a 0x6762fc85d90fa2 0x1fe40ce89b90ff9) (w 0x115c38d419d8ed2 0x66c008829a93e3 0x174c3f1429b833e 0x282c2f589f09417)) (q (w 0x67c0cc853693e3 0x34dc60a847e9427 0xeea50ac4570226 0x1f4250bcbf3070e) (w 0x5437f85d501ba 0x2a9250fc0110016 0x287a516c5eb0c56 0x6763b4819d0ba6)))) (q (q (q (w 0xeb250fc4d717dd 0x124c6284a338832 0x146a2fbc5f707ca 0x6644cc44e789ce) (w 0x2f443e8419f833e 0xcbe19786129333 0xc62525c4fb14dd 0x88410a874901c6)) (q (w 0xc144cc42158fa2 0x149a18cc01105fe 0x1d2627985278962 0x21b213cc11f04f1) (w 0x175c37f49998ba2 0x2e7a534c70914cb 0x17643844a7185fe 0x2a362eb870894fb))) (q (q (w 0x32b254dc36317ad 0x13cc6564ab189f2 0x3142eb88c8956f 0xf3a561c893157f) (w 0x17443c24af98892 0x170c1ff865495fb 0x41c06d83628cab 0x2bfe2e4847d195a)) (q (w 0x416082810f0e49 0x3732126c24d0da9 0x1cdc2fd46d580da 0x129c2914b418d6e) (w 0xe8c3944b458862 0x2dc614e88368e53 0x84c118823b0fa5 0x2f2e37888868fa7))))) (q (q (q (q (w 0x2dc64658b710bcd 0x30fa5e6cca71161 0x2f660188375190e 0x2f7e46589010bc1) (w 0x31ba5f3c5770a69 0x10bc23b4bef8a0e 0x276c094447789be 0x1c720e1c0570386)) (q (w 0x2dc24edc117023a 0x1fb44aa4b7197be 0x24f622b893d0962 0x38425efc5d11199) (w 0x221c2b1881d035e 0x1314298895497e3 0x31b42e888cd1956 0x225c2ef8bf106ea))) (q (q (w 0x2d7c093495596e2 0x171c5b847a18f42 0x1c741cf87a08b8f 0x22c42ea883701a2) (w 0x19b449a85c7127a 0x2dc44aa87310e5e 0x225c0188c6d06ea 0x221c6748b708b8f)) (q (w 0x38440d7881d0b8e 0x2dc41d98b710f0e 0x1554213847a8767 0x17405c86468b8f) (w 0xec09447a180ae 0x12c5eb403b80ae 0x24f61d18a588097 0x2c6058816b016d)))) (q (q (q (w 0xf3a05bc4bb1bd1 0x5ae22883a100da 0xecc452800117bd 0xdb21d9cb71112e) (w 0x13cc637436d87de 0x29662838bc492ab 0x26725afc39d0f85 0x18cc2df499d8a5e)) (q (w 0x2dc62e888348b7f 0x2fc62368bdf8e8e 0x2fde1ed83e509a5 0x2dae5b583970019) (w 0x122420d83fb1451 0x21c643885208837 0x2fee23284ab12a1 0x300641480c51b95))) (q (q (w 0x1f5a603c18d1b71 0x147a604c111020e 0x194573451f93d6 0x30465c886b493d7) (w 0x2f9260ac9b91069 0x290c7204c1d889a 0x1c0734c2f8866 0x10fc2258a289877)) (q (w 0x317e08f881e98a7 0x37da45ac4e11169 0x14f46568c9f0aee 0x32c60481b70fae) (w 0x7ce22b81f301b6 0x30423e84930b9d 0x14bc22b80c1817a 0x31ae2bb8c2c98cf)))))) (q (q (q (q (q (w 0x1ca45148c85978a 0x34fc6cf87d718ce 0x12542b1852f1006 0x106c1e54c8b904a) (w 0x2dc265dcb31073a 0x322c63685311a9e 0x33066638b709917 0x1ca429f8c67178a)) (q (w 0x34fc6cf87d7198f 0x17444874ceb8a5e 0x33b65968960921f 0x33d629a8c671789) (w 0x1b440f68a23077d 0x177c398872f0d1e 0x6e4412838300ca 0x20dc6a18b4b1186))) (q (q (w 0x3302511c52f0a7e 0x2cac3494b4b8a7e 0x207c19786c30452 0x161c1ca81ef03da) (w 0x155420781b903b2 0x1941df83c3149a 0x1f5c4128037074e 0x2d2c1b2837f06ea)) (q (w 0x1cbc34789070da2 0x20bc2ef87310e4e 0x331c297853f08da 0x322c67588031446) (w 0x32c5e783e88453 0x1f441bf8bc51812 0x15e40f9439588ae 0x8a43b68395185a)))) (q (q (q (w 0x11f20f9c72919d6 0x2a2440f4229938e 0x7cc4168c8b1a6e 0x302411488371006) (w 0xe5622b837906fe 0x20d430482f30e21 0x1af449a851d17f6 0x1ebc2ef87310e5e)) (q (w 0x141c24984891056 0x243c1ca84d709e6 0x115c6048229106e 0x2f141bc837f1916) (w 0x1db46748802872b 0xe561ba8825072a 0x103e5fe8ce10759 0x200c1ba8ce91049))) (q (q (w 0x1db46048c9e8927 0xdfc22b83950926 0x17b43a58608872b 0xc9c5b88c8b1a9e) (w 0x20dc0f1896f0927 0xde41bf8c090452 0x1b0e5e2839508ae 0x285465c825516c5)) (q (w 0x95622b8d37122a 0xde41148493106d 0x95440f8bc508ae 0xdd41ca8c090d86) (w 0x327c48781f306fe 0x8a61bf84571812 0x191a12ac11f0905 0x148a1cac05d00ae))))) (q (q (q (q (w 0x2b0424a429f853e 0x12f414f882a8927 0x106421d849310c6 0x107624c842d083a) (w 0x107620e8d4f10c5 0x124e461872b0755 0xa5220ec41d16e1 0x20ca361cc150962)) (q (w 0x20aa3a5c41d0bc2 0x314c20e88330d86 0xcb428f46c39056 0x138460f451f89d2) (w 0x243e0868c6e8faf 0x5ea48ac5791859 0x3ac18d80a9012a 0x9bc02f848f0f5e))) (q (q (w 0x28a42d987d71942 0x114421d88370ea2 0x197c35e841b1386 0x200c38089070e16) (w 0x148c1fd881f15a6 0x20cc361842d0932 0x55c5fb4095883a 0x2ac0ba40a9883e)) (q (w 0x28a422a848f02f6 0x138430a831b0152 0x3ac3d7862f106e 0x106c0328b1d189a) (w 0x1d2c28b85f907f6 0x1c04483870b0cda 0x1b0c21684990a46 0x209420e8833182a)))) (q (q (q (w 0x2ae56988028153 0x107441980950152 0xacc4194095903e 0x2543b6881f083a) (w 0x138449c873a812b 0x1264216862f106e 0x1d2c20e88330d86 0x1e042664095812a)) (q (w 0x2a61fd83e50832 0x23640abcc5f0f5d 0x29bc4c380eb0a3e 0xa5460a8499096e) (w 0x28a43a5862f106e 0x25441483fb0152 0x30542fc842d0836 0x1b0c28b841d1066))) (q (q (w 0x2a62eb8c14812b 0x181a0bac6bf045d 0x1c52117c6090b4e 0x1434514429589d2) (w 0x14c46a7441b8a0e 0x3054419874718da 0x305441988630bf2 0x218c419441d8bf2)) (q (w 0x11562748520883f 0x102a266c0791825 0x2cca046c373011a 0x18521b9c5990a16) (w 0x1a46e6425184a2 0x181e19285688a3f 0x146a13cc17f04f1 0x200a28dc4e5085e))))))))) (q (q (q (q (q (q (q (q (w 0xec424a856319ae 0x197e3238316892b 0x241c1988aef19d9 0x177c2b487270456) (w 0x1254274832d1736 0x13a4632882f1042 0xaf222ac455085e 0x2c6224ac2890232)) (q (w 0x115c4bd46bf8946 0x2e4433181268d87 0x3ac3b68b81103e 0x209465684d70d86) (w 0x254235471588ae 0x20dc4e3836f079a 0x1b0c0208cad0e2a 0x1f6422b8825073e))) (q (q (w 0x1b0e4128457073e 0x1c56412841d16e1 0x11f41c184d7139d 0x36c604474788fe) (w 0x1f5e26e89608e97 0x115c6a7822908d5 0x115c64f85d1106a 0x270c41b42298e96)) (q (w 0x1f6623289508e97 0x4be2f3812f0bc1 0x3054653882b0fb2 0x2aa2114c2291066) (w 0x122463747d981c2 0x101401384d318f6 0x1f6404a807b07aa 0xec463683750d86)))) (q (q (q (w 0x18ec60a85f90452 0x29bc05e835e80f7 0x207a3c0c7811962 0x4ac4a280650156) (w 0x1c2c380866d120e 0x1f645fb40ab8a3a 0x2ac26b8cb118a2 0x30542fc82290eda)) (q (w 0x1ec412863b1056 0x40a431c4990bc2 0x25be193893989d2 0x8ac076805d0275) (w 0x26ec38881270256 0x1af4336867f16a2 0x18543ec8745006e 0x12ac24e832d0f22))) (q (q (w 0x135c20d80ab0f5e 0x3164235878106f2 0x208403d882510c6 0x305422b87d1105e) (w 0x1db42f0863b1056 0x32e452640378452 0x209203dc457074e 0x31ec2558a5d0156)) (q (w 0x316403d87d90f22 0x3054114876d08ae 0xdc2f0863b1056 0x32ec412407b89ae) (w 0x1ec24c84690156 0x20ac114876d09ae 0xde01b85e10c76 0x2e3c46c832d02ad))))) (q (q (q (q (w 0x29bc3ec80eb130e 0x1db460a80371962 0x13145b840378452 0x269203dc0371066) (w 0x50a03dc07b08ae 0x33541d28a29096e 0x1ebc20d811d0902 0x115c3ec86c308aa)) (q (w 0x177c397893500f6 0x2ae01b88331916 0x29ba09dc00f1875 0x1db459e815781d6) (w 0x8a401b88331916 0x209402e865e88ab 0x1ebc41a80ed083a 0x115426b841b0ba2))) (q (q (w 0x1e4459e812b0072 0x1cbc33689350156 0x20bc41085df0e62 0x20cc64582290eda) (w 0x28a201bc07b006e 0x20ac22a84f309f2 0x1cc201bc07b006e 0xc5a03dc5df197a)) (q (w 0x7cc41940ab977e 0x12644d289c683e7 0x8a601b883708ae 0x274220dc62b17c5) (w 0x17ac3118d0b04c2 0x115c62c8780883b 0x1f4424c822908ab 0x197e2178bf88453)))) (q (q (q (w 0x328233fc62b0839 0x14bc6d946c3864e 0xbc20183808f23 0x206c16a8784805f) (w 0x15641e38ba48f5f 0x7ee29781fb0402 0x1bfa1e3cab91111 0x1f6605e80270082)) (q (w 0x8ce17182331a99 0x174444a48218406 0x1b5622486d4905f 0x102a431c5630bbd) (w 0x28e2043c37b010e 0x22fa1bdc0ed01e6 0x344384497b8742 0x261e297897b1bfe))) (q (q (w 0x28fc4d2c5d31191 0x14bc0d98537047e 0x26ca11fc987112a 0x35bc112846188c2) (w 0x15dc3fe8c7516ea 0x25ec6ff87090506 0xb0211fc23f0a5e 0x9860eb8a8f04c2)) (q (w 0x14dc2008c75002d 0x235c14e81950a72 0x17d417680d1017a 0xa0c29780c30b9e) (w 0x10062bc85368187 0x14bc0eb8c230449 0x10024c3c0c3002a 0x98415e8225053a)))))) (q (q (q (q (q (w 0x30c00a8283017a 0x224a061c52f130e 0x261e2e884018bae 0x6524d9caa11191) (w 0x14d24e3c1b51bfe 0x15d4715822f1b86 0x155c026826113b2 0xa0c4bd81d90ab2)) (q (w 0x1c92117c52f1a5a 0x30c11786ff018a 0x288e0cc8d1c845f 0x232a51cc9990e11) (w 0x2a3e44b8a3f8ba6 0x224c45684e11575 0x17444504aa98ba2 0x1ff2547ca8f1552))) (q (q (w 0x271c1174a239446 0x288c4d9822f8a5e 0x271c1af49b3951e 0x155c2aa819b03b2) (w 0x164c547c0c30a5e 0x6544bd835c9553 0x14bc0d985390066 0x16a42924abb8186)) (q (w 0xf7c1c085350b4e 0x173c23184910916 0xb1c16089b305da 0x7642ac8a8b009a) (w 0x30c141852f12f6 0x30c5348a8f0b0e 0x2aec5548225045e 0xeaa117c52f138e)))) (q (q (q (w 0x1564026835f1bfe 0x8bc0eb85a304c2 0x2a3c06182830a5e 0x25b42e887f8845f) (w 0x66451185370b4e 0x8be2978a8f045e 0x4a130c1010535 0x173c22c8bc517ce)) (q (w 0xeac02682c105da 0x308c11282830aa6 0x8bc130852f16ea 0x6d451c429b8b2a) (w 0x29cc1ae42ed83b2 0x25b417644638a72 0x76423185750b4e 0x14bc061829b0ab2))) (q (q (w 0x2d4c29a822f04c2 0xa6c2ac81d908c6 0x8bc13080c30a5e 0xd7c0da84628537) (w 0x14bc2ab855503b2 0x98611782610186 0x169c11f896d1331 0x37fc1ba85350aea)) (q (w 0x8bc130829b12f6 0x1452117c0c30a5e 0xf8c461811f0f86 0x1f9c52e8b3107d2) (w 0x25ec6ff839d06ea 0x8bc23680c30a5e 0x158c0b48918847f 0x6e4032896d10da))))) (q (q (q (q (w 0x29342aa87730b4e 0xd7c37c80dd0a6a 0x6bc0da8b530dc6 0x14bc06184630342) (w 0x32044314169847e 0x1b8a130c0650ac6 0x1da43fc8261071e 0xe0c1b280dd12da)) (q (w 0x14e42ab85a70b56 0x66c50989ad0fbe 0x30c0b4800b0332 0x22fa0b4c23f0a5e) (w 0x1654006419b874e 0x2a3211fc35d06fa 0x14d40da86ff0aea 0x89450d823f0a72))) (q (q (w 0x15544d681d71576 0x5a406182830ab2 0x75e297822f0336 0xdf40068a1b1c51) (w 0x2aec1af81b50a72 0x66c0b480c30506 0x8bc0eb83a30a5e 0x6640cf8cb68187)) (q (w 0x75c1ce80c30016 0x14bc117819b02d2 0x5a622e89f88187 0x20320ccc5d11035) (w 0x3143bc419f8ba6 0x31440741d78eee 0x2f1429a422f901a 0xa6e2ec88a2847f)))) (q (q (q (w 0x20ca176c5d91109 0x314450438f8ba6 0x12dc09d44639126 0x2e92245c45908d6) (w 0x14bc5e2823f0b0a 0x10242018c2c8923 0xafc14182dc8813 0x12ec6c142dd8582)) (q (w 0xa1c4b945258962 0x1566068864e8aa7 0x24522c2c26f1381 0xd741e845a386ea) (w 0x219c21445ab86be 0x1f8c37489e504ce 0x49401f80c50002 0x13d472686028853))) (q (q (w 0x17ac512861f1a42 0xfc7258429112e 0x18e400080c5024a 0x2cec62e86468853) (w 0x30b453f8d1c8c9f 0x40450546e98aea 0x1e344f887248dff 0x1da6008800b002a)) (q (w 0xd3a3c6c55d0fdd 0x1af42e987e30632 0x1ff43c685df0e62 0x183437f87df0ed2) (w 0x127465243198636 0x1bfe632851d0a42 0x20223c6c62d0839 0x5da3e1c4b10976))))))) (q (q (q (q (q (q (w 0x174c55f41778282 0x1fbe25e8d208fbf 0x243a082c1130209 0x3742ac48bf8a0e) (w 0x243e3158b648ab3 0x195a48ac45d156d 0x18ac6fd46579c0a 0x25ce314896c9233)) (q (w 0xeda2e3c3a30b8d 0x159c5b643b78ac2 0xfae1f584389333 0x295221cc38508ed) (w 0x8f4305447784de 0xfc61f886f6847b 0x70a199c3331209 0x157445c41c381f2))) (q (q (w 0x157442246f7910a 0xdc46354905907a 0x155c1298590935b 0x17c470545918b76) (w 0x260456249b38c66 0x271e18c89809383 0x170c50682530aad 0x1e5c2ae879e93e3)) (q (w 0x363c0d78dc693f3 0x158c40d4a0b8a5e 0x30c4124a0d910a 0x13ac1284a25907a) (w 0xfaa52ac72107b2 0x2d7c3948bff06e2 0x22342af880c87d7 0x2a2e1ca812a94ff)))) (q (q (q (w 0x1932546c4311ab1 0x4ac02e80571502 0x23c2bf840a951f 0x15fe07e891c811f) (w 0x1b52499c52f1265 0x13ec65646d58116 0x2ade31c8c429553 0x2aee1938b851951)) (q (w 0x6d40d783c50b21 0x30b4614852f0aaa 0x314000888c878b 0x2afe2e988b68b23) (w 0x2c6640d80011019 0xdb61e0836d077d 0xf062f889ad1add 0xdb227bc4f70a4d))) (q (q (w 0x6442f045278c7e 0x11642588c3e8323 0x19b43858acc8c7f 0x329c4d24b4b8cc6) (w 0x2d464e187de934b 0x22bc32e88ff0f09 0x233452987df134a 0xeac5eb49a596a2)) (q (w 0x294e1b88af88757 0x305203cc0791061 0x2694418c84d14ae 0x142431149a58fbe) (w 0x176c4d24af98be2 0x1c2406881b6934b 0x5ac2d18d2f00ea 0x157c45c8a0d06ea))))) (q (q (q (q (w 0x1ff44b340759036 0xdd403a83d482d7 0x1d65508a0d08a2 0xf441d080310e11) (w 0xdd469780cb00f2 0x22540188d2e80f3 0xf043104b51934a 0x198c18d82ad119a)) (q (w 0x30c4268a191b92 0x16c44578b51036e 0x34bc227843b0b52 0x17c1ba8c2d0b46) (w 0x1e43c280750ebe 0x157c45c89a5112a 0xa325a8ca0d1036 0x24284864514f2))) (q (q (w 0x237c0db8c4f0f8e 0x35bc1c1816b08b2 0x1cac46185930782 0x168c697852f18ee) (w 0x1d43af805f135a 0x269444a80790f0a 0x283440d855f1172 0x286415686628013)) (q (w 0xa1c2fa8dc482d7 0x2dd463a82251ade 0x26b42d1852f0ffa 0x240b588cc851b) (w 0x1e43c280750ebe 0x269444a828d109a 0x283440d855f1172 0x18fc66d8d6e8013)))) (q (q (q (w 0x26b45a88009115e 0x28344d2889506ea 0x2640d855f1172 0x14bc52e828d0095) (w 0x244518aa1073a 0x283440d855f1172 0x1d62708c0e8013 0x325a03cc0dd1541)) (q (w 0x23fc464416b8222 0x345c45c407980f2 0x2cf2156c1b9037a 0x1af4692864b01de) (w 0x177c398866d1676 0x338c02c82708783 0x264c324864b0d36 0x1af435789e50666))) (q (q (w 0xbdc18080f901de 0x177c0fa807b0e62 0x79c03d80f90782 0x30c44d407b8546) (w 0x2352138c55f1052 0x175c4d2433380ca 0x14260de8c448783 0x209a2d1c2f9173d)) (q (w 0x9f41cc40a98152 0x20dc01b80a88733 0x135c08140a99386 0x1a6e19689388c8b) (w 0x28a246ac39f137d 0x25420c84491306 0x17c1ea83d10ea2 0x2a4600882700a6)))))) (q (q (q (q (q (w 0x11ac5ec87f08893 0x207c32e874a8ea3 0x2a44148ca71056 0x24d4566474b95a6) (w 0x23123f8c6b50d76 0x299c41441a5834a 0x20ac05489c3106e 0x2543a8481f994e)) (q (w 0xe0c434835706ea 0x18442c38c39103e 0x270c41b84e1120e 0x20ac3a58c01104e) (w 0x2560548829194e 0x28ea1abc5951871 0xdd42244095812a 0x209c04a8065104a))) (q (q (w 0x2a43a588031802 0x30542eb8950812b 0xd3a054c0950eda 0x4bc0544449864e) (w 0x329c41580950eda 0x2a3c1ec4095982a 0x10bc1c289ce8153 0x165626c892e825f)) (q (w 0x107a044c089141d 0x3914313441f812a 0x2545ef88328e97 0x107c04a81f28edb) (w 0x2541c741f38eda 0x2c1c5458a2e871f 0x1db62178520883f 0x2c14546865f083d)))) (q (q (q (w 0x20cc01b8bde883f 0xde1c78827012a 0x1c5604a87151065 0x24d428e822917bd) (w 0x20cc2ae85df0e5e 0xdcc6a74229812a 0x20a42e888350cfe 0x135c01b88370fa2)) (q (w 0x25441987150452 0x20b41c788271056 0x2544198bf103e6 0x8a625e878c83e7) (w 0x1c56122824b0a99 0x1f4427d822916e1 0xdc41b838f104e 0xde04a883303e6))) (q (q (w 0x152c2c381b90e95 0xdc5ef41f38a8e 0xf0a01bc0951066 0x192204ac43106ce) (w 0x354c39342298646 0x192621289de871f 0x10423a5c6391315 0xcc463285210456)) (q (w 0x1c4414a8b2d15de 0x1cbc35e8907126a 0xcb45cd87310e4e 0xa5620c8b788457) (w 0xc9c284441187fa 0x1e360688b568a13 0x1f4648a8ab10025 0x2252401c52f1845))))) (q (q (q (q (w 0x18e44c7481f894a 0x11342bd840a904b 0x20a62858b08904f 0xe42415c111179d) (w 0x269444a43918d92 0xc463e46c99146 0x338a416c3751362 0x1414637483380be)) (q (w 0xe6e1cd83ca906b 0x3d419a84e910b5 0x21a62868254906f 0xafa462c5d3112d) (w 0xda46fc0430082 0x13741ec49399752 0x262e03c878492a3 0x263e25184ab0f31))) (q (q (w 0x120a4dfc5d31115 0x164444d49df96d6 0x26364c68898941b 0xda507ca7b006d) (w 0x28a61688a198bb2 0x28ee2d3829d0a6d 0x283c31d8843184a 0x283e2f085e70a5e)) (q (w 0x12e1d3804b179d 0x283e2f08635141d 0x1e440ee86e911e9 0x1b84134869883bb) (w 0x241c35d8a550346 0x19ac5a5843112ea 0x4ac71a86650cc6 0x328a0d1c4e100ca)))) (q (q (q (w 0xd723c8c2691b12 0xa344bd86c90c6e 0x228a146ca230a5e 0x33c5a981a30336) (w 0x38042ed87a5112a 0x21bc2c3853f00ca 0x6841c688cd1182 0x14dc01a828d110a)) (q (w 0x30942f085a70a6a 0x206c06180370a5e 0x66e159878515a6 0x5a0d1c0c31431) (w 0xacc3bb428d88c2 0x66e0d1819a88c3 0x1b220d1c2b30f09 0x26e40cd453f8bb2))) (q (q (w 0xdf4006419b941e 0x18de062889886fb 0x26e44bdc5d90321 0x283c06180371447) (w 0x175c444419b8336 0x2956581864e941f 0xf02533c28f05ad 0xc0c34c43c1818a)) (q (w 0x2a2e2eb880c94f3 0x3ac4388a1f12bd 0x28223a3c0650e8e 0x175c40d48718bb6) (w 0x33ba50fc80d1413 0x21da550c4b90996 0x37c5784ab18bb6 0x16b41e94ad38f32)))))))) (q (q (q (q (q (q (w 0x29345eb804315e3 0x2c0e297819b0546 0xd946358e091339 0x2c1e1e088a4960b) (w 0xda584cd1b1351 0x2d462ed8b2d91fe 0x165c1848da31351 0xdc4ce84651002)) (q (w 0x169c4ce43098bb6 0x2c1450d82249353 0x26a42f182930b2e 0xd943c58ba50476) (w 0x244c40e806515ce 0x2c1c400852f133a 0x1e9c44385db006e 0x1e1c58488b10612))) (q (q (w 0x7ec578429396a2 0x26742f085e712e2 0xa8c5838293073a 0x169c29b41fb8336) (w 0x14bc4ce82938bc2 0x2f120fdc1fb0766 0x8b41aa430989e6 0x19ac39b86bb0bf6)) (q (w 0x168a116c3030cca 0x26e43d74303863a 0x1eba2d1c1e31452 0x168c2f3478b8bb2) (w 0x20064838ca88b47 0x1dea31bc6371115 0x23fc50c499d994e 0x6424cec99d1353)))) (q (q (q (w 0x2c924cec99d1372 0x3041ae4a29821a 0x2f7402585c7178a 0x66c1518457187a) (w 0x7ea060c52f0b46 0x1de4297838d14d6 0xe364d4899d0336 0xa4a28fc1830a3d)) (q (w 0xa4e4ce8c390a5e 0x286c6808c8513f9 0x308c2cb8225050a 0x14bc61c8729006e) (w 0x26740ce89a90bb2 0xa5c304438d871a 0x17b425a8459189e 0x171e4dc8784852f))) (q (q (w 0xd5c4ce49a9871a 0x17f420283e686af 0x3045e2823f08ae 0x14bc0ce899d0a2e) (w 0x26e444a40c18bc2 0x26a41c680c114d7 0x1b0c3ab40c186ae 0x1ee435e851f15e3)) (q (w 0x30b4376874507f2 0x2224117858119ce 0x7ec193838d0d92 0x30e42c389a91386) (w 0x168c29783ab133a 0x10240cd82a306ae 0x8bc47f8490845f 0x3041d580070026))))) (q (q (q (q (w 0x26a42d1819b0546 0x26a2060c52f06ae 0x20ea060c0c116a2 0x108c4d68d6f16fe) (w 0x30e44b885e11606 0x168c0cd82a30a5e 0x30447f838d133a 0x26e436440c19352)) (q (w 0xe342d188ff105a 0x1d7a117c52f1352 0x1af43e386c30a3e 0x16b462487450dda) (w 0x228c40d829319ce 0xe342f088ff1372 0x26a44e181fb064e 0xeac4ce8c390b0e))) (q (q (w 0x3041f2852f045e 0x8be0cd82a30b46 0xd45a98c670701 0x12c2d38537185a) (w 0x8bc4b8845d0bc2 0x3041ef852f1872 0x26742d1819b0546 0x306314841c8097)) (q (w 0x38e2117c4c90f35 0x32fc5854293801a 0xe0c1af87950e4a 0xe366c5881a86af) (w 0x17842ab85a71425 0x1e541b1835f0036 0x2a6a00dc0d101ca 0x66c151801b01ca)))) (q (q (q (w 0x178200dc0d11226 0xeae29785e71476 0xeac2ab44099582 0x6c204804f0a5e) (w 0xc143cd401b994e 0x6e00d80368757 0x642204c0fd1a71 0x12464dc8ca7135e)) (q (w 0x30e42d3829d1851 0x6c2f085e70922 0x65c527401b806e 0xa4e00982928923) (w 0x136626c849f1239 0x147228fc6bd1ab5 0x16344904581972a 0xa2e145828c8b47))) (q (q (w 0x33d2146ca230035 0x1ca466b87090b4e 0x26e42978d9f1872 0x66c15182d70bc2) (w 0x4942f3801b051e 0x26e415842d78096 0x176416b801b0b5b 0x6e45ad42d78036)) (q (w 0xa6c16b828c8c53 0x7ea146c9b90036 0x26e40c889c30ca6 0x66c025828d01fa) (w 0xda00dc01b0bb2 0x17642f3804b85a2 0x7ee2eb888c8337 0x45e22f811708f9)))))) (q (q (q (q (q (w 0x376a146c32714e1 0xb4622383710ade 0x255a114c31d0451 0x18d440d42d78bb2) (w 0x11f61cc8bf488bf 0x15be3a78a411bd9 0x117e2fc845f0bc1 0x117622e8507092d)) (q (w 0x11aa24bc5051b05 0xeba329c525178a 0x115c3f6417382e6 0x20b666f80368e9f) (w 0x23fe4ab88f30ed5 0x1744489c5d31631 0x2676571803692e3 0x26524d4c3971451))) (q (q (w 0x175401b49af8e52 0x11f2514c0e31427 0x5fc13c86e3042e 0x264a23ec7cd019e) (w 0x1c561a783530e2a 0x8741b687a1028d 0x264c0ef8139003a 0xc6c19582dd02f6)) (q (w 0x1b5c51786c10e2a 0x201c72783070d22 0xf942ee8125102a 0x1c3439886bd081a) (w 0x1cbc49a86d10e4e 0x11f43c788130bbe 0xe9420c84250ade 0x47c12a83830746)))) (q (q (q (w 0x14342ef872f0da2 0x8aa09cc45708ca 0x259c509421d89d2 0xe9c00d88190f9a) (w 0xe9600d8819033e 0x2c621d3c0e3006d 0xe94206c80f0ba2 0xe9600d88190ba6)) (q (w 0x20343e684c90cfd 0x19b43978935083e 0x205410e881d0e62 0x125a212c5df100e) (w 0x1f341b9867f0836 0x147424c819908fb 0x23941c188e1101e 0x24d420f880d0e4e))) (q (q (w 0x2074398866d0e5e 0x201c40a85df043a 0x1a047278694892f 0x93c21281c50f1e) (w 0x152c2a3881b0076 0x135c26e85d117da 0x2054403865f092e 0x1abc1d288130706)) (q (w 0x1c9c38687310cda 0x7162ef872f126a 0x1b5c278860f0e29 0x38c3c7424f9c9e) (w 0xdc4068b19049e 0x17542e985470826 0x1af41c18815100e 0x24d4393870d0e62))))) (q (q (q (w 0x207426d85df0e5e 0x1f342ea803716ce 0x7143d683a51026 0x93e489880f1036) (w 0x3ac16e81390d65 0x2cf440e831b05ca 0x203436b847d0e2a 0x20544038a5b093e)) (q (w 0x17741d88383024a 0x1cc435e83a51026 0x7143d687270e1a 0x3194489880f1036) (w 0x1484217851d0932 0x177c3978935049e 0xc6c210817685bb 0xe6404583531b06))) (q (q (w 0x278405a80af04ce 0x14c16e878f02fe 0xec41d286490f9a 0x1b442b787310d7a) (w 0x206c0e287ad0706 0x14842168913101e 0x177c3978935049e 0x177c398866d0256)) (w 0x1778ba2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(1,32038674262801896899411984),(2,212945636025492529259076435972),(4,1134999473396588649),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1139532216055480348),(13,2040039),(14,15975150599754777567237),(15,1589821251701121029),(18,515044718533180521813973803150),(21,8302003220902126739618),(23,116561655931021),(27,1474612),(29,1261048030455603207),(31,1139537711398584407),(37,136901614182452),(40,59847953106111429574983815),(42,3800452665380647936007),(51,1585320401322975249),(58,15237582618668124790857),(60,138550613057660),(61,38387859362269052805554201),(66,170982581846071),(67,71334740884036637108084869),(68,7674624745370176069774),(70,71334740861516989435453573),(71,8117504253867792375965),(73,828762947890700311),(74,812120101421570639296444309529),(81,68009715161149554038136982),(82,77682782190751096734187673),(84,5679337159514505195041872379568153),(85,8032705751221024314995693410861085),(88,67405289081771194986889352),(89,860257354326458460),(91,1153045213960839328),(96,9408979025201693687970),(97,15503646901),(98,16979255381),(128,14295834787),(129,572010485298987070),(130,824242854582845526),(139,122060220391571),(151,31435650401716857226207240),(152,1265568126448885833),(154,828762948898177174),(156,19641303562781860783505732925720675075697578147865),(157,98966516727943),(161,75566055071195379098968221),(167,3579051193653321220108),(171,122060220833815),(175,7674638254518985408648),(179,423368603623178265),(180,1139534965237276850),(181,7933005276386017091719),(185,569519521350397852855865434266),(186,983023526947101451548082380870),(187,492750914984585657365360345113),(190,572013781551865897),(200,138555176222816),(201,130857387614409),(202,124259042656420),(203,999917328870719511),(204,138549740380200),(205,16711491709),(206,1335320),(207,116559507824680),(209,1135044007576961048),(210,4612154417530397589509),(219,810742502202318980),(224,13208337187765825708079),(225,463910897484767239),(227,10847144907794660253702),(235,1139528367697231896),(237,819750800968704134),(238,77380587548285639792599202),(239,1035923583082487942),(240,1035927981732978822),(243,1491011),(244,1771072099553976197128),(249,7261734054629727131314445500604486),(250,572023680109346871),(251,9334863232799689334808),(252,1148557001321414753),(253,126458065297510),(254,1148538315798208669),(263,572010484828921894),(264,307041168527758110209454997532),(266,1135024216435089460),(268,4685936918815998140441),(270,13909417047010304344095),(271,1148557008301383839),(273,1148557008301646014),(274,102266259734690),(276,1751958533391704108),(277,113945944449108415066161183),(278,154489773064237),(279,9335047914476721061916),(281,105016045478050),(282,9445872477612233072813),(283,114362699776135),(286,9445872506202152796341),(287,1062973771504853198),(292,1261038134985170951),(294,1612464595439247407),(296,14094960859603549274190),(298,8191322758108935544991),(303,7181353014),(304,4464440867097980248089),(305,72241213829253783685759111),(308,175930383654953),(310,2576128490155799620174094440710188),(312,64684283402706923586748457),(313,837766848812695697),(316,549710363957796167558068674705),(325,1017926779175133331),(326,572025875844210710),(329,981900731069595794),(330,8043744301370278731862),(331,76473265994280010950025381),(333,138552827101237),(335,544992736026787920),(338,1022571721747150195295640870967),(339,3800308532600855928854),(342,9408974452871380934695),(344,138552693194805),(345,16711606425),(360,112713432244393),(363,756688858427064360),(365,1116994424628510761),(367,63473212971790566438557358302467293212),(370,1144014372185038888),(371,139103322153129),(373,1153061707239088283),(374,138551887462453),(375,47832782790687),(385,68723436609558),(387,1585336894333083677),(388,8302039254097997709509),(390,1139514621251829917),(391,828762948898234525),(395,8032705751221024315005589015511069),(396,140200551669881),(407,1720444884026351671),(408,1720444882952609823),(409,3579091739247060000793),(413,4464580496830115799113),(415,633902378470293655521213210786),(417,631425893781113015585283154082),(418,1012738319093439244299231444996),(419,69521167673658756234920070),(422,140754199961753),(427,4685791280266009529418188837019673),(429,1540300898059345987),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(438,812186592599899355134134648836),(441,140204712845519),(445,262463237929012188375112933380),(446,119860593467525),(448,954875284611965060),(453,423386198627786759),(454,1134999475543580712),(455,1697904891965784089),(456,14942250052158476574726),(457,77078356052853981348880541),(458,14647043593583743614985),(460,102266460979345),(461,936862535437025415),(467,14295474228),(468,1860056470931300377),(469,963856090553565245),(470,1035941177416278150),(471,1035945575865442438),(473,139649050722388),(475,99135717629532080812924953),(476,51682885181459),(480,712789),(481,99135754491495030840434713),(482,8781713155605627584693),(483,7896161296493316399129),(492,15053020595190753755202),(494,923326993851793540),(496,4685968447312595968073),(497,932334193106534532),(499,623989487689469876103349305497),(500,986377388634980484),(501,127008694264009),(504,2515281262251981731508037960089628),(512,136353669947512),(516,4685909894469454848025),(518,963862687354880040),(519,77077507502626044510847176),(520,8744738593318865789014),(521,13209454081026391023695),(522,122414069741461539647537158),(525,140204712829133),(526,9445881522747390787746),(527,7140101458947501073167453675315225),(532,76473081499763791563776025),(538,14942227534160608165904),(539,262472305868950137102397882384),(540,436896997912944662),(542,71939277553794800009076881),(544,77379554490089513927573649),(546,1013429776953188487),(548,175930383761463),(554,999920077985456290),(558,9224362949183750496415),(559,139104932397096),(560,1121512867729408024),(561,1139547059529613432),(563,7932987261437885997188),(567,9371846778647279378457),(568,77078355904214853955690658),(569,9371981927318366920809),(570,9372085527155850346583),(571,468396903651024913),(572,554664542999747723825853546654),(574,77078356043844036737695784),(581,8080633278769633886343),(584,4503227309703474267309133080502280),(585,1148544912935469256),(586,968375087236694163),(589,123314344747336099095494722),(608,9445746397714998100125),(609,139103321890973),(614,7785431311701242953865),(616,1135030266232471708),(618,1585407273546293342),(620,436899197472710678),(627,12986944727638283509791),(635,9445746396066267529375),(644,4685968447862754172969),(649,2892057),(653,12987079838376689000521),(655,29059702844),(658,8302030245798761267240),(659,54500457405776322641773450942004379652),(660,5192910944804508079759049199165560),(661,8486403077402872586264),(664,118211795869897),(671,138552828133429),(676,138549739823144),(679,544992733543342097),(680,562980193548156959),(681,860288146155643045),(684,117110136160280),(692,66527433310268),(693,9371981930072179581093),(694,436900847075950640),(697,4021867631414518071340),(703,3579091739247999639577),(704,4685968444013859799102),(706,1441220602986995729),(711,15090697708023262289945),(712,1139537157682937943),(714,436899747497435206),(719,4685941425713019543593),(720,9408979015303337099423),(721,38386973864497126689980463),(722,1144045712428351662),(725,7416320781044350500996),(726,136903425753141),(729,210015244443679),(735,1148544913673683120),(739,136899399221272),(754,9445881521098324369567),(763,628949711544910372415047532730),(771,544992733543456799),(780,9187433413538822389784),(786,9408979004859318968482),(788,140203236311079),(792,17114800353),(795,1139533865390080096),(798,1139534415213011140),(799,123709756711113),(800,153936527171609),(801,12130544221903226470881691335905116169),(802,1004372542402297918),(803,1787965337157812228),(804,126457260597391),(805,1823994134176776196),(806,1842008532686258180),(807,119996218165282677155110930),(808,16980582584),(809,68010121093121211618361384),(810,1139535514053419196),(811,1153060609673781417),(812,3547445),(813,9371909852130196578344),(814,572010484828921881),(815,1585320400450560031),(816,572010485097603134),(819,3449113),(821,3514649),(822,3547417),(824,3318043),(825,3350811),(827,3416349),(829,2515281262251981731506388558430236),(830,1002816059063748984961352482820),(831,1148557008100360354),(833,633902378470284648873190735992),(835,163281637924902),(836,3449129),(837,3481897),(839,3547433),(841,1783483730447679532),(842,14499618272979467206722),(843,1819512527466643500),(844,1842030525603495980),(845,69825498677279),(846,119860794826885),(847,16980386011),(848,3449141),(849,968391031162069127),(850,4685909874125201203225),(851,140204712976559),(852,176480139534374),(853,14130701413602044862537),(855,3547447),(856,13208337187766832390185),(862,3547457),(863,4612122915425703157785),(865,1441221703438245905),(867,175924880678941),(868,138552828133500),(870,3449161),(871,3481929),(872,3514697),(874,61964864567030738534408327),(875,14942340130748496445506),(876,23689633800),(877,3318109),(878,1148557009912447198),(879,7647018130941633363885791708913672),(880,210015244632123),(881,756685010740740136),(882,9335169517714511872120),(883,229254349103172),(884,1139537714150539464),(885,9150661540731674001528),(886,69824827285535),(887,9334867719357222166601),(888,3800421132487614603289),(889,139652204838965),(891,9298194951023394496617),(892,900800198816596040),(894,175925887311889),(895,58488567378209363114513462012817031212),(899,116560446799925),(900,1134987379439861884),(902,3383655),(903,3449191),(904,175930383761439),(906,8194979941661379930896468487421981),(907,32947139699609123953328172),(909,16778936483),(910,1143994578694602878),(913,1153045214564835488),(914,963850593599782998),(916,15503909071),(917,17114652807),(918,7342659925882862485639),(921,819735405523927094),(922,1035908187637710950),(923,3416445),(924,270245117116489736),(925,1720444883154165815),(926,572017632124321840),(927,116560447381558),(931,532377689335602946719101558809),(932,9445746396066402181280),(933,139104194666704),(934,75564874335441879613825181),(935,1013428127954231497),(936,8117526769666906030248),(938,569514685130579030131716055190),(944,1585320401255981085),(947,548888),(948,140204712419449),(950,1585320401457242185),(952,1121500773102297223),(953,684627416702812184),(960,999917329071751300),(965,9298280511165211934744),(966,1135024216233525372),(968,14906410433264178602025),(970,1008886589873487968),(980,140204712976574),(983,9298280511169976664088),(986,711649014467035166),(992,139102583545977),(993,9150598491986426708088),(997,1040449724912705683),(999,1153060607123661005),(1000,1013428127752880263),(1001,1153061158020030629),(1003,17614238573113873849913672600012554271),(1004,116558367105108),(1005,1013428127148482695),(1006,954875284611965093),(1007,16643711061),(1008,1153060607593250989),(1010,139103322087600),(1011,127007083225174),(1012,1153061709319487663),(1014,1013428127752904905),(1015,1139534415615606868),(1016,176480139878479),(1017,9445795929614452318384),(1018,4685864846374794895368),(1019,572013783833567279),(1021,140754468692181),(1023,74960817064825511073480744),(1024,227057674862647),(1025,15503630509),(1028,1117012568181407864),(1035,15089828501747556081668),(1039,9298113844446847803421),(1040,472950223541155074972583215240),(1041,123708548259973),(1042,1139534415682732237),(1043,9335043405928150999180),(1044,9408956492909435781240),(1045,1040449725516685447),(1046,140754199715892),(1047,138552693170260),(1048,1135044003616964660),(1049,544992732268142609),(1050,140202431144086),(1051,572010482681241625),(1052,8228180212511533465736),(1053,9335034403677772824780),(1060,328795761368440857),(1065,8486511172590022500448),(1067,170430141227039),(1069,572008833883758614),(1070,8486484173537817460935),(1071,140753462108365),(1073,206716306792489),(1074,4058752127205888040982),(1075,139103322054832),(1076,7933045821429597528223),(1078,1116972980930379896),(1080,16913170485),(1082,77380661434346623051677854),(1088,824258248752439446),(1096,3837386676580274069545),(1103,1022421581300023446),(1108,76775054655261157344133270),(1109,626473526762809314453939830934),(1114,4685909891718998056985),(1119,120410952949913),(1121,17114652870),(1122,139652204839033),(1123,16980148388),(1127,170978085101599),(1128,1540287703718486089),(1129,626473226892776360600414953525),(1130,7933005284632488550553),(1131,855785096552554646),(1132,69823015346198),(1133,423386198426460182),(1134,3468379737509561810952),(1135,855785096552194183),(1137,1148536116574019785),(1138,3383639),(1139,2810185),(1140,3383607),(1141,2547993),(1142,34088551653398),(1143,1720444883153903647),(1144,138555109081141),(1145,153937466810393),(1146,140754468946140),(1147,14430027923),(1148,154487222747158),(1149,14906410433264178659372),(1150,8302016735000147902669),(1151,84631005870892159399788584),(1152,141303955308597),(1153,9408979015303471472802),(1154,8486403093895547002934),(1155,3383679),(1156,8191322731717166416004),(1157,123159530176565),(1158,140754468438203),(1159,140204712624301),(1160,130306355986516),(1162,123709756727431),(1163,1139530566788038860),(1164,9408979002109734609058),(1165,140204712886460),(1166,436900847076171798),(1167,734167012603887740),(1168,4685968444013859700798),(1169,9335047913926496157736),(1170,17114833145),(1171,9408668240540568117398),(1172,887289399934484601),(1173,16980394180),(1174,1139528367697477686),(1175,436900847076171846),(1176,139103322153120),(1177,127008023060646),(1178,3514721),(1179,113949781466451338357882935),(1180,77380587633839737316589620),(1181,689119468102066228),(1182,1040455223410835663),(1183,1153061709319864508),(1184,9408668240540769443990),(1185,999917328266420359),(1186,210015244501047),(1187,66527433310256),(1188,572010482547023901),(1189,262470492295739760873408970758),(1190,176475777458214),(1191,981897982156251301),(1192,1010191112170186327141122588703),(1193,67101249760377172994998414),(1194,123709756727446),(1195,756688855675338792),(1196,572025878662783007),(1197,140754468700348),(1198,1121512867796861012),(1199,31435023117833409453539336),(1200,262470492037476332793191841836),(1201,77078356066364781506085023),(1202,7932928714643804070023),(1203,959376134184910982),(1204,7933005284632488460420),(1205,89464347903039054343864345),(1206,140754199961781),(1207,572010485164466207),(1208,92367097618472),(1209,1148557009911996597),(1210,3416373),(1211,1153060607928934588),(1212,1153060606586618013),(1213,138555175993397),(1214,1589827299619561545),(1215,12618144960200965808201),(1216,1148522920622260386),(1217,120960977641668),(1218,463918595274121238),(1219,16644735101),(1220,9445804952206936891567),(1221,138550612819992),(1222,1139533865389334624),(1223,954848891298914397),(1224,815248300920062088),(1225,1819512527667970077),(1226,1035937876733272169),(1227,20871364668),(1228,4095636594410358423596),(1229,139654889193525),(1230,846777896961876020),(1231,96723548317138181417304119),(1232,1121498015665127448),(1233,138548666081304),(1234,138546787311701),(1235,170432825581606),(1236,968387732828315801),(1237,69823015346214),(1238,15503827145),(1239,7933032306780410945641),(1240,124259109773476),(1241,140203236532443),(1242,247718872306884616),(1243,4685720713594532995080),(1244,2072825),(1245,175930383663135),(1246,89464347903039054343880729),(1247,123159530381408),(1248,9445881505702342918306),(1249,2089209),(1250,3449175),(1251,1148522920622260345),(1252,227055460081734),(1253,31435650401713008532815880),(1254,31435650392705809278091272),(1255,31435650401713008532832264),(1256,1153061709319880926),(1257,89464348038143194538647559),(1258,210560637919270),(1259,572008833883758630),(1260,1139514621721690274),(1261,9371914350785645805694),(1262,1540300898059345990),(1263,549711271832923659125763883158),(1264,1139531116677685405),(1265,139103389196489),(1266,175930383720496),(1267,7674633752569565028488),(1268,15168315597),(1269,29319587400947447055491097),(1270,572010484359217183),(1271,69825498578975),(1272,77078282337941328869294242),(1273,3514711),(1274,1585336894333091927),(1275,69825297047590),(1276,8486403079601895841820),(1277,116558433525784),(1278,116558434115608),(1279,463918594066292761),(1280,23689936956),(1281,436900847075967036),(1282,140753461969069),(1283,572010485164728390),(1284,138549740085288),(1285,8523350635138126258308),(1286,1139537163924217958),(1287,117661972275286),(1288,29058342920),(1289,1474681),(1290,69521167687169556727668870),(1291,108210962388052655999623236),(1292,1474685),(1293,1017933926738911410),(1294,16711950520),(1295,138552693555240),(1296,18791718937),(1297,16710893621),(1298,1040441469917642804),(1299,846777897297813668),(1300,14295474297),(1301,31435650392705809278074888),(1302,17114833084),(1303,14610298737421724516418),(1304,141303955308668),(1305,1035942826683719814),(1306,16711139452),(1307,69822679605273),(1308,1135043455338201220),(1310,71333560125763489279221905),(1311,139654620758101),(1312,756683907134595081),(1313,154487894016080),(1314,436899746758729736),(1315,1121500773102297238),(1316,138553498271829),(1317,1148541614467752086),(1318,15503769766),(1319,2287643984011888607240),(1320,3579051193653321211926),(1321,923348437818286216),(1322,983027764680769056539849072665),(1323,16711606453),(1324,8228216247906159075487),(1326,1040449725718405270),(1327,2629913),(1328,1396163716931960863),(1329,1153061709319880894),(1330,954843394345042045),(1331,833265997897203765),(1332,1135023664128901252),(1333,136903425753172),(1334,153940822007830),(1335,122060220833942),(1337,124259109470341),(1338,123709756727494),(1339,270242367599198216),(1340,15089999660526044921902),(1341,138550679355445),(1342,1134987379439861813),(1343,8486457129394494054484),(1344,153935319080979),(1345,9150553435095270719608),(1346,12618036865012607426579),(1347,7822131103828367581207),(1348,4686017987458655248425),(1349,116559507857448),(1350,1585320400853246025),(1351,15090697700326681010201),(1352,828754151395762311),(1353,69822218365786218780942486),(1354,15168282825),(1355,1153045214095073440),(1356,4464580488032411901977),(1358,6383334645262242160775),(1359,1035937873579024425),(1360,9335047913376740253780),(1361,16913170553),(1362,140754468946108),(1363,1022420481855627428),(1364,1148541614467727495),(1365,9335065933273747415185),(1366,5030552625516973389041000359534712),(1367,828762948898250902),(1368,116561654906933),(1369,4685864841978694729759),(1370,77075810226509984157679766),(1371,1139540463198052540),(1372,69824827088921),(1373,69826370830391),(1374,116558702772359),(1375,136354877718613),(1377,136353669906519),(1378,9445881505702812680354),(1379,1135033560404377661),(1380,1135017067729715261),(1381,138004548583588),(1382,1860180168674123855),(1383,77380661294708645384437919),(1384,1720444882482872351),(1385,954862635798134812),(1386,1153045214564942031),(1387,900819991636017215),(1388,9298059812248247607377),(1389,9445872497403442348194),(1390,9445872506201682968733),(1391,193528878342238),(1392,7047444454062500708488),(1394,414377899525873672),(1395,3579051193653321211912),(1396,1153061709319749822),(1397,14647012062339038109700),(1398,13208364209916567019561),(1399,1720444883154198590),(1400,96721887637245757793689641),(1401,1139540462862303411),(1402,138003139313814),(1403,1585320401323122719),(1404,1153061707037786271),(1405,1396149973036507155),(1406,138548666638360),(1407,1022439175633936537),(1408,1585336894333083733),(1413,15503483006),(1414,9150589481488032718968),(1415,74961333861926786544353400),(1416,626472621212277855036726567032),(1417,572010484359102495),(1418,66527433293872),(1419,127008023109798),(1421,14647975838707683155993),(1422,1261048030589820950),(1423,14130629332913430413334),(1424,176480139853886),(1425,968389382095757447),(1427,1116978477884440637),(1428,9150553421901131186296),(1429,210015244132399),(1430,16711360564),(1431,262470492148165809933201719312),(1432,1040453574143418569),(1433,140204713033950),(1434,9445881522747390484639),(1435,140204712902846),(1436,1139542110049312935),(1437,153934379556869),(1438,66527433007126),(1439,9298163434072474353694),(1440,1445724207111176252),(1441,210015244607582),(1442,1585335794821341257),(1443,1071986467176579217),(1444,140204712927439),(1445,154489907322959),(1446,9408974489713611079710),(1447,1720568580225638479),(1449,108312969494662),(1450,175930249535519),(1452,66525352976425),(1454,7932955736241568268447),(1456,1396146123605008409),(1459,9408979006507244077215),(1460,1040449725315408017),(1461,8043748802220925706402),(1463,76471568700152851159310493),(1465,1819512527466668073),(1467,140204712566957),(1468,981902380337037398),(1469,31434764813864688064708633),(1470,1148548762098712766),(1472,968389382095954055),(1473,9408979010355669147810),(1475,999917329072046230),(1476,69825297104956),(1477,436900846270357512),(1478,63473212927221098099327446318045315116),(1479,34088887197718),(1481,34088887197704),(1483,9335169515514481582200),(1484,1139540462862303419),(1485,69825297104944),(1486,31435023117832309941911560),(1487,34088887443478),(1488,153934379556881),(1489,1117012568382709880),(1491,34087612129297),(1493,17114800312),(1494,1720480069539602523),(1495,170432825581590),(1496,69825498415135),(1497,139099496185896),(1498,9445881505701604638879),(1499,633902377326320781931528315037),(1500,238048428613670),(1501,122408425186410819356295234),(1502,1265545583842869270),(1503,119688342092277903713206338),(1504,8228216247351033626654),(1505,139098422444056),(1506,119861063303365),(1507,1585335794821480533),(1508,1585335794821480477),(1509,628933990896997336276363714585),(1510,139654687866976),(1512,117110136160284),(1513,968389382498754719),(1514,237501021913168),(1517,110514207334535),(1518,15168348293),(1520,8523395679379461947524),(1522,7674633752569565028492),(1524,53198639737299335484866695),(1525,572017632325533727),(1526,170427993546777),(1527,120410952949910),(1529,1612345848116158543),(1531,1135030266232430748),(1534,140202431144134),(1537,213312571277356),(1538,1585320401457192977),(1539,1153045214430175377),(1541,13758922916),(1542,999917328870596761),(1543,1860043277261791305),(1544,176480139853879),(1547,69521167673658758919274630),(1548,828749752879423623),(1549,1720444883556900943),(1550,7563953288127307718796),(1552,175942530408493),(1553,15168086189),(1555,1585320400987488287),(1556,15839584420),(1557,188022797295683),(1558,15839584452),(1559,436899746288967697),(1560,118211795796118),(1561,7859128219300793450536),(1562,959366237707616296),(1563,1153052362329686097),(1566,120960709206212),(1567,120960574963913),(1568,227054990180374),(1571,563003285842878486),(1573,1540278906014588953),(1576,8486502191235465855176),(1578,7563957791726800871560),(1579,14227628085),(1580,120960574963845),(1581,124258304163973),(1582,1261055727171215367),(1584,38386973823958131698753565),(1585,140204712517791),(1586,193520556818509),(1587,1040451924875976851),(1588,1153061707238989983),(1590,120960709206217),(1592,139104999973084),(1593,9335052420825128099997),(1595,1148544913740783817),(1596,1153061709118496990),(1597,810733705035440260),(1598,1017921280006226052),(1599,139103322210492),(1601,1153061707440578750),(1602,1040451374985887949),(1603,950367285595668612),(1604,175926021627933),(1606,9445881514501254660255),(1607,1153061706232479903),(1608,9335178530960543547549),(1609,1697904892972556313),(1610,129756667912356),(1612,8191322758099807690777),(1613,16711491737),(1614,17114833116),(1615,118211594543254),(1616,175926021529617),(1619,2040033),(1620,210015244632119),(1621,139102919499972),(1622,122060220809351),(1623,999917328669073543),(1624,122060220833927),(1625,8523395679382683246727),(1626,16980394148),(1633,38387195238940657974698025),(1634,53332152672281),(1636,1139528917520589001),(1637,8486466154740724072582),(1638,8191322758109539254407),(1639,113812943962248),(1640,104465954168995),(1641,1040442027995627655),(1642,138003609215111),(1644,139104932520089),(1646,1157562007659970644),(1649,66527433007112),(1650,130855843766437),(1652,66525352763417),(1656,14905446626656480796713),(1657,8818579612809165349060),(1661,1008926177124515936),(1662,12618144956902162227225),(1663,76473265944715673285705885),(1665,1148557008301441183),(1666,77380661434355418943291554),(1667,77380661434337277001351325),(1673,31133418915280303409061913),(1674,1585336894333091871),(1675,17114652838),(1676,1153061709319610556),(1677,16980582625),(1678,16980435108),(1681,1148557009912193183),(1682,14906410421715883859997),(1684,8154384229017440518280),(1685,7859258844035449143429),(1686,139103388999853),(1690,824258249356419222),(1691,999917329071923353),(1693,103915929854108),(1696,1648378493358686257),(1699,9335169515514951745656),(1700,828750302635253896),(1701,1396172513494884393),(1706,69824827326495),(1707,116561924391109),(1710,1819524075560099884),(1712,314468810091802611547632033836),(1713,5132068671078403787905528015323292),(1714,1139534415213011077),(1715,628940642682585683704784609415),(1716,1819512527802261548),(1717,981897982156128310),(1718,207262103035942),(1719,1135026966690889852),(1721,1842030525804879918),(1723,936859236700463249),(1724,1035947774888738918),(1725,1697926885419704361),(1726,309517049676330112222436499502),(1729,981897982156013608),(1730,3837283095438648614920),(1731,1148522919883980959),(1732,1819512527668027438),(1736,102266461036706),(1737,103366375415977),(1738,860288145685758111),(1741,77380661434336727245512800),(1744,9408978992213727133853),(1745,1139547609151111356),(1749,16980598980),(1750,1153060607593455822),(1751,9150409306713055330424),(1752,428359293447726618612752400430),(1754,127008761045158),(1755,31435871731111196889497625),(1757,9150598493085333971064),(1759,9408956492908697215096),(1760,9445872497402972487837),(1764,71939609054679745840750600),(1766,62870046294216368882516103),(1768,5054687129612434219030),(1769,1116972980930379829),(1771,227054990057503),(1772,9150485859658302169097),(1773,13758963876),(1774,8265145769249046364316),(1775,60150848751903525773131908),(1776,170435509936150),(1777,9297983259302731743356),(1778,9445872507300859060397),(1779,6752310067929776644246),(1781,9150296695277598482455),(1783,16980598948),(1784,139103322210468),(1785,153937466613785),(1786,1153061709319626942),(1790,140754468757692),(1791,124258304303237),(1794,2072739),(1795,9445795937860856701104),(1798,9445881497455267430559),(1799,10330568534579856269337),(1807,1153051260939264175),(1808,633902378470284639525328380024),(1809,1139540462795194525),(1814,549700692145365843807275499662),(1815,9187302795410767290504),(1818,3579091732649990234137),(1821,1139523419156750481),(1822,8707818078075520057476),(1823,139103388999849),(1824,153936527040529),(1826,1130507972356915350),(1828,1139540463332327612),(1831,1585320400316342301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115c69588f70dc5 0x11ac0208d28838b 0x360c618836f038a 0x2042127c45711c6) (w 0x1dac1e68837088a 0x44402087ad100a 0x360a16ecb231702 0x1b8c0e280271072)) (q (w 0x115c23d88f705ba 0x11ec24484691862 0x71640e8c6d08ae 0x7160e28bfd049d) (w 0x7120ccc9230331 0x10346368199072e 0xb5c3b5419988ca 0xe3417f83a6838b))) (q (q (w 0x3d45c7424f8bf2 0x203412782dd864a 0x7162eb81c50bae 0xe9641a8c9f1b05) (w 0x30b2206c44b1049 0x1882212c575178a 0x2ed2222c59b1312 0x291c172447b8a1e)) (q (w 0x47425581030636 0x135c0718c350f1e 0x6c1ed8a8b18a2 0xb9601b89c3103a) (w 0x115c0728b231865 0xb9601b82e51516 0xe3440684c708a9 0x1af449a8711178e)))) (q (q (q (w 0x13a430a87450e86 0x1f343d68515065a 0x20741ef83db0a2e 0x1524172881b1386) (w 0xb1c4a042e59036 0x1eb440280eb0cb6 0x37cc47981271792 0x1ae435d8667126a)) (q (w 0x137c5e4438d901e 0x19b411689610e16 0x3f418e88ff09b2 0xc6c1238771100a) (w 0x12ac1c6834f06aa 0x38c61a876b0f1e 0x2054403824f12ae 0x91e01b8465101e))) (q (q (w 0xb9617283ed1036 0x1db224bc49d0b29 0x176417244d989be 0x203a172ca1f1036) (w 0x35401b44dd8782 0x206c50482d681ab 0x1c441968b2085af 0x360c28387ad09e3)) (q (w 0x115c5378c9f09ae 0x201414680368a2b 0x1eb408e811f186a 0x93c28a80eb1762) (w 0x145661a8a18851b 0x14522a4c50f1962 0x1eb40e288050242 0xb94146881d0a92))))) (q (q (q (q (w 0xe9440d8a09101a 0x203422b828d103a 0x716172881b1412 0x203a146ca47006d) (w 0x18bc57c43a5998a 0xdc1c6834f0636 0x1eb40fe878f049e 0x176426e880d074a)) (q (w 0x5ec0aa817883fb 0x51c31782ea82ab 0xe341a7831b02f6 0x30d4068878f0142) (w 0x14442ec803701c6 0xe943d681fd1b06 0x28626e880d049e 0x54c29183f5048d))) (q (q (w 0x203412784ab0bb2 0x1c2c332867709ba 0xdc071878f0cda 0x38e26e880d0bb2) (w 0x91c52384a70165 0x207432d85d9006e 0x3ac07e80a1100a 0x137440680e3024e)) (q (w 0xb5c3b581c5101e 0x103a050c2e51036 0x360a059c3e50a0a 0x18bc64740e38a1a) (w 0x56c1198170828f 0x56e1a08af882a7 0x5ee4608001111d 0x7161c4855d1531)))) (q (q (q (w 0x241c6548545071d 0x22342ef8a990e4e 0xc2c50941fd818a 0x18e44338d91121a) (w 0x29fc2368219131a 0x3143f1888d03fa 0x33f4214898c83fb 0xc9c15586ad13e6)) (q (w 0x7f60fe80fd08da 0xda0d4c1a9006d 0xa8401b424785a6 0xa8646b8036849f) (w 0xda163c2c7006d 0xa3c07340dd81ba 0x326064803681cf 0xda068c0d1006d))) (q (q (w 0x39401b40d981b2 0xa7614e803681cb 0xda167c2cf006d 0xb0c01b41ad835a) (w 0xb1616280368587 0xda141c283006d 0xc2c01b4285850a 0x6be0d7803685a7)) (q (w 0xda0d9c1b3006d 0xa3c16c41b5836a 0x6de14781b685af 0xda14cc299006d) (w 0xc4401b42d98626 0xbae513803685cb 0xda185c96d006d 0x276401b4235846a)))))) (q (q (q (q (q (w 0xc4e55a80368623 0xda1c6caaf006d 0x33401b438f954e 0xe965c18036819b) (w 0xda207cb77006d 0x2edc01b442996ce 0x144659c803689bb 0xda28acbd1006d)) (q (w 0x37c01b430f861e 0x15261478c8681bf 0xda261c4c3006d 0x34d401b456f92ce) (w 0x183e1478d3a8b2b 0xda310c8ab006d 0x364c01b465b9102 0x1a464b180368d03))) (q (q (w 0xda1a1c343006d 0x168401b46b39a5a 0x1b066ff80368b43 0xda3b8ce3f006d) (w 0xa3c01f47a19206 0x18963128036807f 0xda23ac28f08e9 0xa3c0fb447188e2)) (q (w 0x8f611e803683ef 0xda412cadb006d 0xa3c63e483592e6 0x1bbe37780369073) (w 0xda440c28f18f5 0x308c01b48ab9416 0x122e147848a91af 0x4ea2acc559006d)))) (q (q (q (w 0x30c01b413b851e 0xf161e280368187 0xda09ac135006d 0xa3c3a8407980f2) (w 0x1d4652b8036851f 0xda470c98b006d 0x2b4c01b478d8f1a 0x200e401803691c7)) (q (w 0xda14bc297006d 0x6c44640379322 0x14bc62d48f79126 0x240e6d58aa491ff) (w 0x15dc2e083f90a79 0x406287b89227 0x1ee406287ba9283 0x23dc062889a92af))) (q (q (w 0x17cc14285ce92c3 0x17ce32088828b9f 0x30c217cc2f914f1 0xa82020c3cd0082) (w 0x199c52a42a1858a 0xf3635a86b911ca 0xf341a786c71ab9 0x127c27086d7145e)) (q (w 0xee432346418952 0x2cec190869318ba 0x2d2c1a786c704d2 0x190627086410fe2) (w 0xc1c3f8cc651719 0x19b45a589070e16 0x258e13486c70cc6 0x232c5e484d51191))))) (q (q (q (q (w 0x193c33689630e16 0xee443588bd079a 0x135662c8880879b 0x35ba327c5d511e1) (w 0x329c3a787c30ba2 0x31b425e84b10976 0x13060c084c08963 0x1ee20fec1fd10ed)) (q (w 0xc9c19288971a06 0x141430f474f8636 0x15742ef47c38be2 0x259e2ba8ab692c7) (w 0x26924b6cc65145d 0x25545e24973818a 0x262622b863d193e 0x14b24c5c1bd1ad9))) (q (q (w 0xf72296ca970dca 0x2e7a372c0d3018e 0x8bc451499185fa 0x3392117c2ff05fa) (w 0x1bf43ac845119e6 0x6dc14889750d6e 0xa6a4d2c80f0342 0xdd429e89d98bfa)) (q (w 0xc44d24a099112 0x8bc2f0801b1412 0x8be4448375051e 0x228c1d58b41133d) (w 0x15c423584990bfa 0x26c429e85c90bc2 0x179c163829d1082 0xeae4448375074e)))) (q (q (q (w 0x26c42e489d908d5 0x22241ba853d0bc2 0x122c1fd82948ae3 0x80466583d507a2) (w 0x8bc2f3801b1936 0x8be2b8888906ea 0xf541e884110a69 0x260c23582010b92)) (q (w 0x179c2b8822f051e 0x8be1d5888906ea 0xa3e2f086350535 0xf5214ac1af0a79) (w 0x18d4416429b8d3a 0x104614788a08757 0xd3c13486c704d9 0x104459688a084db))) (q (q (w 0x122e2e988888823 0x203a2b8c41101ba 0x13341ea45fd92e2 0x1a761ba80cb0202) (w 0xa4a416c3fb09a5 0x14d41e883fd0832 0x133422c85c906ea 0xa4e34e80cb0202)) (q (w 0xf541e5807106bd 0xf440408838899b 0x32c080835f06c6 0x1a7606d837501ba) (w 0x179c09981730149 0x122466980d70bc2 0xfec00984b5091e 0x32c06d84cd0876))))))) (q (q (q (q (q (q (w 0xe7c1498c3f0202 0x23c41ba807107a2 0x37434e8013096a 0x133421d8c3f07f6) (w 0xdd4065829301b6 0x1c606e85d50202 0x23c20b9c91709a5 0x23c2149c5b10bc2)) (q (w 0xa4c64a82010bce 0x119411788a0891f 0x20c2ea848e845f 0x10ec0b984b5004e) (w 0xf2c1fd844f08a2 0x123e038837507a2 0xdd46648cab02e5 0x7fc0db44cd8a62))) (q (q (w 0xf54149853c83ff 0x1e041ba80270062 0xb440db42938202 0x376c4e185e70ad6) (w 0x376c1ea802911e2 0xa4c24484d3105a 0xdd4258839d099a 0x16ea014c5d5091e)) (q (w 0x108c6658ce503fe 0x351c01f8ba30062 0xdd43278cab0aea 0x17544508071091e) (w 0x231c47840318052 0xc62ea83750062 0x2fdc2ba86350b6d 0xebc1e48423194e)))) (q (q (q (w 0xa4018801b1996 0x1c409d8375091e 0x116c5ee80e68053 0xdd4014846b0b92) (w 0x333c009402980e2 0x15241b08a9500e6 0x38406785c908b2 0xa41ba810108d6)) (q (w 0x4c21d839a8063 0x8042f48dd281cf 0x14d422885b10106 0xd8c1e883cb1362) (w 0x1c408080cf06be 0xc426384b701ce 0xa6a041c3750052 0xc425b8083004e))) (q (q (w 0xe9c014c3750052 0x11ac22781728063 0xf741f183610796 0xa4068810106be) (w 0x8da018c03106ea 0xdd401880e7088e 0x22018c02901ca 0x22ba041c29f0ba2)) (q (w 0x5ce04180e78ba2 0x22dc40c89ff1095 0x1c40b9822f0f06 0x10b424c8cab0c7e) (w 0xa746ef852f046e 0xfa465685cb0a7a 0x1224068810101ca 0x11641ba802908d6))))) (q (q (q (q (w 0x214c41941738062 0x2bf4041875b1022 0x281c4654083885a 0x187c041822f115a) (w 0x18fc03881730b52 0x114424684991956 0xfa4656852f046e 0x1224068810101ca)) (q (w 0x11641ba802908d6 0x23ca0b9c3830062 0x22b442585230a26 0x20c038822f0f06) (w 0x16c429e829d1bbe 0x32ac31f807102e6 0x8dc228842d0932 0xfa4656852f0b96))) (q (q (w 0x1224068810101ca 0x11641ba802908d6 0xa7429e40838062 0x5ce2f085e70b62) (w 0x20c14a85b5006d 0x8dc0b98045009e 0x34408080e507d2 0xde1ba80290062)) (q (w 0x338c3368bd510a5 0x20e2168afd0256 0x1d740ffca431741 0x20c3ff8783115a) (w 0xdc1e8805300e6 0x18fc038852f02e6 0x116423584991956 0xfa411b8451085a)))) (q (q (q (w 0x34408080e50062 0x1e0a01bc3750052 0x22b43ae881903fe 0x2423b881a80e7) (w 0x6842e888e10ebe 0xa742d885e900e6 0xdc4d88535035e 0x126411b842d08a2)) (q (w 0x116465583e908d6 0x34407280310c7e 0x1c41ba81010052 0xa64c680e68013) (w 0x14f2018c04d0e59 0x189a01bc5790366 0x387c188404d8b4e 0x16742dd40738bfe))) (q (q (w 0x53401082908107 0xcfa010c67712ea 0x360a073c5eb0c36 0x5364ca89af190a) (w 0x24220b9c5d501b9 0x24542798c59017a 0x26bc0a6852512aa 0x2f622b84b10f9a)) (q (w 0x177c398866d1441 0x29bc0b9876b017a 0x13e42798652817b 0x320a05ec457017a) (w 0x2f42fe41738c66 0x38e28380e2817b 0x203a0ffc4e90661 0x248a0a6c971029a)))))) (q (q (q (q (q (w 0x25c4407847d06e6 0x3472117c5d11036 0x5342ba8237852e 0x17542e8881b132a) (w 0x17bc1138224829b 0xc4438a86091aba 0x1440ec81d51026 0xed404386d70dc6)) (q (w 0x11342bd80b9085e 0x135c07180050a42 0x14c02e8a4100ae 0x393c12a811f167a) (w 0x4e418389230256 0x19b438689350f5a 0x1cbc10e88050d7a 0x1ec0bb87310e4e))) (q (q (w 0x8bc40e814d0bbe 0x201c3e688150baa 0x206c4b8880f08ae 0x2f4408880b0ba2) (w 0x1daa028ca290f1e 0x6642ea805101ba 0x204202bcbb300a3 0x3fc4c84087994e)) (q (w 0x117c05040bd864a 0x28404340e39032 0x146028881900ae 0x174c40c4057833e) (w 0x17b454a89de810f 0x25ca050c5c30b8a 0x329c04340ff8bb2 0x38a028c051101a)))) (q (q (q (w 0x144408405780ae 0x1114186405180ae 0x21e280844080af 0x38e404801b1af1) (w 0x24c209cc4f31011 0x15ec2de414d830a 0x18e422985c082ef 0x99c13789110eae)) (q (w 0x66606280010bf2 0xd4c06280010e9d 0x218c39886bd0332 0x22ac06c81d68333) (w 0x67e44b84750752 0x31fc55286570fdd 0x18b464641d98c72 0xc9c15288c50b0e))) (q (q (w 0x18e40ee422f8636 0x1f8c1d8855d141a 0x772149c0c50002 0x77606280010fc6) (w 0x145c0ee862d033d 0x3142ef87270002 0x1c9c000822e833f 0xbcc0ec41dd8bbe)) (q (w 0x215c4ab81dd069e 0x1abc0cf8a0d0712 0xa4c2ef87310d7a 0xec4000819900a2) (w 0x17b43044199818a 0x32743158682833f 0x2cec325879083b3 0x2b404b814883bb))))) (q (q (q (q (w 0x6dc118821702c6 0x22c0b180bf07be 0x52641082b8817f 0x5d6517843702e9) (w 0x75a10bc5d30eed 0x8be2368afd0002 0x23ea118c0090ee9 0x7546f342939326)) (q (w 0x175406142958242 0xa6e3408050852f 0xa7e37f865f0fad 0xa964c7881f0f49) (w 0xb4644b80c51149 0x224a198c5d3107d 0xdf4605433f905e 0x3143ac4375801a))) (q (q (w 0x170c302437d8eae 0xe6e2ba86350a6e 0x1ce201ec03d0009 0xa6432843a980b6) (w 0x2bac05543af9b46 0x4ac0938e4f00ba 0x36b2055c66b126a 0x31821dac8f50cae)) (q (w 0xf9426743c986ca 0x2c7c30a43cb87b6 0xf8e196856887bf 0x1eec0c3854f0eb1) (w 0xbcc43c856307c6 0x32744ad8009114a 0x24c41f2c639097a 0x18e425e83b500a2)))) (q (q (q (w 0x108e24588a0876b 0x142220c9311372 0x26e445082e707ca 0x26e445084410916) (w 0x836106805085cf 0x16aa0d7c1af00a1 0x2b8411243e58fce 0x5ac064886c8883)) (q (w 0x111e089859482d7 0x41e083811110d9 0x1ee203cc5d700f1 0x25ba22cc88b09c6) (w 0x212c3e287a30956 0x11de004887a88bf 0x14223ec4611125 0x1c441e406f80de))) (q (q (w 0x38e47e80e28917 0x4a104c20900a1 0xf92246c4c5096a 0x155a1f2c46d0f96) (w 0x18a2247c0fd1bc2 0xc6c64982af0706 0x164c07e848f16fa 0xc4a247c7310d5e)) (q (w 0x1a62189c113058a 0xd3c1aa832104d6 0x2de2266c2691ae6 0x2282202c489080a) (w 0x522138c05104e2 0x267401383110392 0x5260d682c30506 0x1ee20d6c5d10f05)))))))) (q (q (q (q (q (q (q (w 0x174c3ab44cf8ba6 0x174447044d38eba 0x222c31b80788a27 0x14962e988ac80f3) (w 0x133a298c2c70ca1 0x14467487b70012 0x133e3e385310f8a 0x4641c683110d01)) (q (w 0xb0c4b281490f6a 0x1f144a087bb099e 0xa0c3e387ab0a62 0x5241b18770899f) (w 0x46414182c312ca 0x334418c83488293 0x5241c6421b8436 0x1a04169821b0622))) (q (q (w 0xb0c1c641498586 0x2ae400082d08437 0x199c536820a8633 0xc6445287110d72) (w 0x36440e4821b01d6 0xbcc169831108e2 0x1a040a487c10586 0x12242bd883a8293)) (q (w 0x18ac1d2893f1bea 0xc6420789c71236 0x101210dc7c10002 0x18ac1d2893f1bea) (w 0x10163e089c71236 0x126434d82e71319 0x11c645285750c16 0x8ae274822b0bbd)))) (q (q (q (w 0x22942388639131a 0x103c202447190b2 0x86c12f827108e2 0x1fa210dc5dd0546) (w 0x2292202c9c70c56 0xc642ee827107c6 0xbcc1728311080a 0x1d2a10dc7c10436)) (q (w 0x242374271889e 0x52402883e3118a 0x2453f431985e6 0x30c4ca43e38186) (w 0x52418c85d307c6 0xc4423c871a8633 0x298c20282230a22 0x17ac4e3862b166e))) (q (q (w 0x86c172831906e6 0x244df42238292 0xc64674887a8633 0x2d64428431980a2) (w 0xf8c10e846e87c7 0x101602889950bbe 0x30c20280091189 0x86c236825f145a)) (q (w 0x10b4041444f8546 0x14d44f78225129e 0x17bc4f185370d66 0x126413386090b86) (w 0xcb427481031736 0xc642028e05089e 0x11b412f80c30aea 0x20e10d8a2d0546))))) (q (q (q (q (w 0x182424c869b1189 0x30c20285750012 0x28b4151846d04be 0x1a4a10dc5ed0436) (w 0x86c18c44059636 0x133c0a482230106 0x52631c89768107 0x86e42080011259)) (q (w 0x1cca111c5d31095 0x31c16b80d31832 0x5e40ac8ae085af 0x359c024806912a6) (w 0x30424080d306be 0x126063810d0312 0x1f5402482d701a9 0x1b940348ae08093))) (q (q (w 0x6240b78163061a 0x2b2c30440c18116 0x3540a980bf02df 0x25c05680070faa) (w 0x6246e683f907fa 0x50413980690116 0x1a404b80ad02e2 0x304045810d0312)) (q (w 0x1f544f0850d1ad6 0x14346b587d50dca 0x56422040ad93c2 0x254c0bc8a9d0282) (w 0x35c49680ad0092 0x1a408481890faa 0x34c3994049812e 0x2a82024c049018e)))) (q (q (q (w 0x329c51c40698992 0x142056c35d1c0a 0x6c39a85610336 0x40437c89290ff2) (w 0x2d4c65a870906ba 0x32d453440bf86c6 0x2fe05f836316a6 0xd8c5a98cb514f9)) (q (w 0x1c6c31785f68183 0x6c11084570bc2 0x86416387d4818f 0x18bc060871d042a) (w 0x1cd40ce80ad0f2a 0x40406387250036 0xd741b18b53196a 0x36dc0de8050815b))) (q (q (w 0x854185804b0e66 0x1c941c4819d017e 0xd8c5a98cb5018e 0x40437c801b0e6a) (w 0x299406080ad06ba 0x2d4c1b18cb50e12 0x174465a87fc815b 0x2d4c1ae80ad10da)) (q (w 0xd8c49540ad86c6 0x362205fc709015a 0x25cc0bd40c18fee 0x34e00a891e818f) (w 0x238a080c125007d 0x17d422e41098a2a 0x54e2868cae8283 0x1b520acca0d12c1)))))) (q (q (q (q (q (w 0xf6c642417b82fe 0x66e31a89028313 0x25ca043c187010d 0x243124215978e) (w 0x9ce35f89728443 0x24ea16bc5650ae5 0x159438b431985fe 0x4be26f812e86bb)) (q (w 0x14221a1c8350685 0x381405043f98abe 0x1ce30080728143 0x17a416ac2d500a1) (w 0x9ee13d805087fb 0x1420d4c1a900a1 0x9fc02842cb8596 0x9d613a805084ff))) (q (q (w 0x14203ec07d00a1 0x1dc02840818102 0x1ae035805080ef 0x142164c2c900a1) (w 0x72402842c38586 0x72e0e580508393 0x1420e6c1cd00a1 0x74402841d383a6)) (q (w 0x6ae0d5805083a3 0x1420d8c1b100a1 0x73c02842018402 0xb3e1678050839f) (w 0x142025c04b00a1 0x80c0284205840a 0x82e10580508407 0x76a028c20700a1)))) (q (q (q (w 0x78c0ef41db83c6 0x6de0f181b683bf 0x299a103c1e30501 0x174405f41e383c6) (w 0x110624e8af68503 0x14e2227c50f170d 0x176405f445d835e 0x2b41b1845d08df)) (q (w 0x6dc14e85e688e3 0x14d429c823b08e2 0x2b41b1828110da 0x14e411d81b688e3) (w 0xb542f3423b8a6a 0xf4604083d088f3 0x28720edc25903b5 0xf9c532448985aa))) (q (q (w 0x2b41b083dd07cf 0x4940ce83e90bf2 0x2fc140886d0912 0x2b411d82468913) (w 0x1224140886d06c6 0x17a431d83e68477 0x2fc2fc80ad0476 0x6741f483dd06c2)) (q (w 0x2b6092828110da 0x164c585835f0aa9 0x179a05fc71d06c6 0x2cac001423b8096) (w 0xa060e78470848f 0x2ca429e8371161d 0x22ca1afc53d06ee 0x151a1b0c8bd0036))))) (q (q (q (q (w 0x9d411243638b12 0x176c449437184f6 0xf9e04083d287bb 0x341a09cc4f90271) (w 0x38444943e98c56 0x222427e87b88913 0x15dc1bc853c893b 0x14c604b81de8a2b)) (q (w 0x7c40df80230a4d 0x27143448a85137a 0x1b341db80650712 0x140c6f588dc8047) (w 0x40447841bf89ae 0xb40db41018f06 0x15dc29d840b0472 0x43c238402d8896))) (q (q (w 0x11c2087cd49026e 0x21da09bc10f00de 0x327c3aa42398002 0x7ca281c4571862) (w 0x44c28141f38a8a 0x149e38686b08a07 0xe861d081d30ab5 0x29ca29ccc171861)) (q (w 0xeb20d8c52f0362 0x43a29dc3db0276 0x18d41fe410f81b6 0x377c35184708a8b) (w 0x153e16585e68a93 0x30c229cc4570a71 0x6c22b8347008a 0xaec12c81de808b)))) (q (q (q (w 0x9661448119092a 0x8221a3c3c11115 0x82a0f0c20d03c2 0x125615f82bd0aa6) (w 0xd1a2a9c8e91a95 0x37403c434780e2 0x15842cf407988da 0x155e00d88a70712)) (q (w 0x22ba03cc5d900f1 0x155c421807919b2 0xd1c43d89c31162 0x11b4014407988f2) (w 0xaa2014c079115a 0x2fa203cc26b1ad2 0x1254104434780d6 0xae41198204892b))) (q (q (w 0xcac2c586128aaf 0x229c2ae84768657 0x159620c87f28ab7 0x26fa2b5ce070905) (w 0x26341b98cfb0836 0x161c43288428ae7 0x15cc28287c31382 0x1656207898d0fd6)) (q (w 0x229c2c987c30ae5 0x210a2b9c98d0b2a 0x1ef42b980f50106 0x22bc4c687eb0852) (w 0xc441fd84448107 0x17ac2bd8d190c06 0x2ba4171890c87f7 0xfec67d850510ea))))))) (q (q (q (q (q (q (w 0x103c041877b0626 0x26341b987eb0852 0x1072041c5d5115e 0x34a171c5050972) (w 0xe82069c00b0022 0x6a410643138b26 0x10e0e58043044a 0x15aa0d4c0090ded)) (q (w 0x7346da43a18aca 0x1c9c3868aec8853 0x4c00b8470888b 0x12fc259800d801a) (w 0x32d43f287dc802f 0xba42e183710a6a 0x17e4069895b11ea 0x13e456a42e98aea))) (q (q (w 0x379410385bc8967 0x1f844e042078b4a 0x15966fe8cb4897f 0x17e406981af00e6) (w 0x15ae01a81b681a7 0x15ce2ba80c30789 0x9ee2bc827b0b81 0x11c22cac1af0a79)) (q (w 0x9ea2cfc8230fb6 0x3742e48091005a 0x2f142bb846b0816 0x62c22580db180e) (w 0x15dc2ca402d816e 0x28144f84091978a 0x213213dc5930b7e 0x812205c8b90de2)))) (q (q (q (w 0x2dc00640438086 0x14c604d85308897 0x112e54b87490895 0x140627b85010019) (w 0x6ae2c181ab0a6d 0x11be037807708dd 0x36409b42898512 0x3641404137859e)) (q (w 0x4d2140c0c90cb6 0x4d616181cf0242 0xf62014c0291131 0x4b409b45379ae6) (w 0x32096c2810192 0x361c026413787f6 0x165401b85c308f6 0x7e2026c50f08ba))) (q (q (w 0x21dc4468aa30aba 0x10bc27341f98ba6 0x7e60fc89be8503 0x5a273c40d0019) (w 0xba22bbc41d1692 0xba63198373002e 0x18cc0b98af90019 0x169e04e800c82e7)) (q (w 0x15de27d86330aed 0xba60fc82e91545 0x4b641f85d50259 0x4b44448199105d) (w 0x87c5438c40825b 0x324c393883f1546 0xe24096877712c6 0x21dc44682e91112))))) (q (q (q (q (w 0x38f2096c1f90ba6 0x12e425f41f98af2 0xfa46d0800d0a0a 0x37ca174c62b06e6) (w 0x12e639883e98cda 0x54005801108e1 0x4613a820c8017 0x4b400ac2211545)) (q (w 0x4b62e987e30baa 0x80e15b82330405 0x886104804f03c1 0x17542e987e30029) (w 0xade014877a802b 0x2041e8837707c9 0x74e49981d3073a 0x321e8c6e91939))) (q (q (w 0xdcc31583fb0f86 0x14bc0d7819487cb 0x89414580be897f 0x26b447f842918ee) (w 0x18342978803035e 0x2d2409b40bf8626 0xf9455141378c66 0x2a8c1e8812c8517)) (q (w 0x1ee42d08aa28627 0x2fc18943d19bae 0x2fe005812d0baa 0x4b64a38cf10ad1) (w 0x89212dc25b03bd 0xa1450d43138b9e 0x6cc2c18a3c8b43 0x2d1414f458385b2)))) (q (q (q (w 0x11e023825a853f 0x213212dc1130541 0x1cac0ed42a1969a 0x18ac45741db9a2e) (w 0x1a7c27340838106 0xc42273c4fb1692 0xf9651683e50b36 0xa8c0f38a810c95)) (q (w 0x1e6418d8c888b53 0x2c17483a5166e 0x1af42e9883f1546 0xfea2d5c5df0e62) (w 0x2c44a862b0baa 0x141400685d10ba6 0x11121fdc5ab0a16 0x177c5518b330b0e))) (q (q (w 0xc944c54445817e 0x18342ef84451782 0x22341fd80bf0ba6 0x2fcc21a43fb8ba6) (w 0x23446508c65025a 0x1ee422c831b184e 0x18ac59a83a515d2 0x2234445888f0016)) (q (w 0x1cc435e85d31112 0x24d4393870d11ca 0x2fc1fd85df0e5e 0x4b62e9883f1546) (w 0x1d5c6138399186d 0xd04650857d0f72 0xc6c19c861d1302 0x209219cc62b0016)))))) (q (q (q (q (q (w 0x298c2ea859b15be 0x2c44a862b0672 0x24d439886bd0ba6 0x135c05f85df0e5e) (w 0x222c41f812d0ba2 0x4b61fd85d31112 0xbc468c81450019 0xc446c38e0d050a)) (q (w 0x31a42ea840f1272 0x1ee400585eb0c56 0x177c393812d1bae 0x2a8c2e983fb1112) (w 0x303c00a8876825b 0x177c393812d09ae 0x174c44683fb1112 0x32241748798802b))) (q (q (w 0x274418d83391112 0x2c31587a10f52 0x1af449a8aa30b26 0x2fc2ef87310e5e) (w 0x174c41f80151116 0x2c1458888825b 0x175400a85930ba6 0x177c39385d507a2)) (q (w 0x4b400a85d30016 0x4dc27a83a4802b 0x5400585d51546 0x1fba096c5d3107e) (w 0x29843dc86911c1a 0x175420785771112 0x18cc05f800b037a 0x174c44a87310d5e)))) (q (q (q (w 0x26cc2ea8136828b 0x2c44a8145111a 0x4b42ef80150ba6 0xa5c44640158ba2) (w 0x174c05f80150abe 0x76c3d48aa2825b 0x542af888d025a 0x3200ac5d3017e)) (q (w 0x164c31989b310be 0x47608e8ccc817f 0x264a096c0610c85 0x55409d41378382) (w 0x55625a800c828b 0x70620d83730cfe 0xd1a142c0150a26 0x38400684710116))) (q (q (w 0x6742ea82848517 0x543b481c0833b 0xa5e1bf804c850b 0x474178c0d108e1) (w 0xdfc28a80b3001a 0x2fb43e381af009a 0x21342ef87310d5e 0x175400a84570352)) (q (w 0x142059c19d050a 0x5fc1454051835e 0x2c2e880b2833b 0xc4a059c0150012) (w 0x345c2978803039a 0x2cc2ea81cd8016 0x1e32059c01508ae 0x15bc2414285826a))))) (q (q (q (q (w 0x11c2145c00b08ae 0x4d4145811901ca 0x33a400a80b30baa 0x175400a81c111c2) (w 0x70444240b38016 0x2400580150166 0xbe2059c5d1002a 0x2dcc58a83530652)) (q (w 0x2d5432f83d90dae 0x1cc435e85630882 0x218c3978935168a 0x2b606d80ac8517) (w 0x141400680910029 0x2462ea80b30a16 0x2443bf87670515 0x238428780dd0eca))) (q (q (w 0x1414006841b0baa 0x33a400a80b30a16 0x1744041428b8122 0x13ec14580910ac6) (w 0x62454f40838166 0x2f2420d88848517 0x1cbc49a83a70f2e 0x175400684d70bbe)) (q (w 0x142c00a85050106 0x54048828b0166 0x2cc2858505001a 0x25a402084708123) (w 0x11ac06883a7105a 0x2440728cc906de 0x13ec00a84570baa 0x2cc2858505001a)))) (q (q (q (w 0x13ec04184770016 0x2d2020c0150166 0x20e0bf8c550b4e 0x2462b38ca904bd) (w 0x315404184430019 0x1243a9408384fe 0x47c3b24049909a 0xa2e7248cb48167)) (q (w 0x32189c6f70aea 0x5c4286815d183a 0xc5419e809b04f2 0x27840bf811f061a) (w 0x1434716409b8016 0x47c221809d0112 0xf62044c00b02fe 0x57626d8431099a))) (q (q (w 0x1aec3338935083d 0x44c05941718d72 0x1af432c8c208167 0x14c0bf808284f3) (w 0x1d141228bb88673 0x13942c686170e7a 0xce43ae4347864e 0x248219cce410256)) (q (w 0xdbe272842f0b12 0xe9638587130825 0x182467f85c30355 0x6ae005830d0aea) (w 0x321e8cbbd024d 0x16e42e1859d13d2 0x106c41443fb8b82 0x1f12207c00b0cfe))))))))) (q (q (q (q (q (q (q (q (w 0x1d140b3866d0672 0x121426d8aef090e 0x2e720b3c883064e 0x21740cbcdd9032e) (w 0x20242ce85bb0886 0x28dc3e289e1161a 0xfdc2ba81ab04ea 0x59c33d83f107da)) (q (w 0x52c2fc88b706de 0x220c22b886b117a 0x232c19380d70f06 0x12642ed8893081e) (w 0x14846b98a008827 0x139421783470df6 0xd1e193867b095e 0x20245b483a3032d))) (q (q (w 0x65e44189e1161a 0x10c40cb8a370f89 0x59c1a383ed07ee 0x22f40a585f90826) (w 0x103c465845710d6 0x35c3c188830932 0xd8a209c5db1126 0x89c5494363870e)) (q (w 0xd3c3e28d5d023e 0xe1e00588bd1762 0xbec6b98d5d0b45 0xe1e45b81d1070e) (w 0x1c0435e870d06c6 0x1bec36d85210e16 0x19ec25784e5085e 0xa1b1c86b117a)))) (q (q (q (w 0xd4c60282fb05ea 0x1d0c35e8935069e 0x107e26d8aef0e8a 0x33c13f80890339) (w 0x37642198b8a833b 0x93221ac8830eba 0x1d143a086bd0e1e 0x93645e8aef083e)) (q (w 0x17bc2cb83491c89 0x122446985bb1506 0x2c5c404857b089a 0x2ec412688b703a2) (w 0x9fc0ce87c5065a 0x232c24284db086a 0x35c3c18883081e 0x162c001424d9126))) (q (q (w 0x248417d82f5014e 0x13a45d88b13086a 0x3842384003917a 0x33c5868809023a) (w 0x29e449845713c2 0x29c3e2832d0005 0x103c46580d70f06 0x92c4cc40039126)) (q (w 0x248417d82f5014f 0x13a41968bb11626 0xc45b81970f8a 0xf5c1f683f70862) (w 0x104c425824d06c6 0x115c0a585f91106 0x103c46580d70f06 0xe24c85db1126))))) (q (q (q (q (w 0x148438089071835 0xe1c08ec42f09ca 0x1b6c290870b0d7a 0x212c272842f0df6) (w 0x22f41a3867b095e 0x1b341de419790d6 0x26ac1a785430d72 0xd4594424d864e)) (q (w 0x170c2418cb50a6a 0x21746ec824d11a6 0x9d42ce85bb0886 0x115c45b81ab0aea) (w 0x103c46580d70f06 0x202458680091106 0x6e4248403593c2 0x2da41d18b171bb2))) (q (q (w 0x27845868809006a 0x115c19389ed0f8a 0x1e0c20780091196 0x10642dd403581ae) (w 0x2c3440484830b3a 0x27bc3e289e1023e 0x115c0d5857504ea 0x212c126c40f1196)) (q (w 0xfb41fb8431006a 0x224c00480031106 0x932001c4990bb6 0x172c219823f07b6) (w 0x1f140ce8b5d0eba 0x72420f831b065a 0x22f40d585750486 0x103c00488831196)))) (q (q (q (w 0x6244044035890a 0x59c01a884a8313 0x244418003032e 0x17e424c840f1196) (w 0x224c06b87830296 0x1aea001c9b90bb6 0x16ea01ac4490156 0xde458641678aea)) (q (w 0x2fbc64f8bc4832f 0x115c62c846b1652 0x103c46589490f8a 0xbf416e423f8f46) (w 0x8fe11f8892849b 0x115c065882b08e1 0x1e8c252823e85bb 0xe4dc80030932))) (q (q (w 0x220409d8c6d0a71 0xbf460884488277 0xd1e00188f0847f 0x143428383ed0019) (w 0xdbc3e3841f0cf6 0x8fc1938a370fee 0x179c26b82cb109a 0x21bc24c846508aa)) (q (w 0x2c00d88b91182 0x89414382ba86c7 0xac2143c00b1b2a 0xd8e51a888506c6) (w 0xd8e1b187af0bcd 0xd8c24c8c6d0561 0xe00183470bb2 0x320c4c7290311)))))) (q (q (q (q (q (w 0x143452c43478a0e 0x1b6c5b98b1286c7 0xe1e33d84af085e 0x10c449080a71625) (w 0x22da1d1c32d07ae 0xe8c1c384850312 0x22f45d882fb05ea 0x103c465846510d6)) (q (w 0x12642ec88c909ae 0x38d21dec0031106 0x21ac45e867b085e 0xf5e00185d908ca) (w 0xf6e3e289e10311 0x232445b87a3077a 0x103a1dec0090bb2 0x104e2ec88c90932))) (q (q (w 0xe8c1c384850311 0x13a45d882fb05ea 0x22f42ec84131196 0x2cc4441846510d6) (w 0xf6c00188b7077a 0x1e8c2ec88c9116e 0xfc41fb89ca8747 0x19b40ee4387870e)) (q (w 0x3cc07681dd8d7a 0x121c57783df0e8a 0xcb417a836f070e 0x3ce2b080651762) (w 0x2c340458363104d 0x232c21a80f30f8a 0x22f424c84d7081e 0x1764464846510d6)))) (q (q (q (w 0xe8c00188830f46 0x3ce27480f285eb 0x25c0a289071759 0x4ac59484710cc6) (w 0x51609280e1019e 0x51471a843107ad 0x1f1403287a3086a 0xbd420988cb01e6)) (q (w 0x21ac23283a31106 0x51600185d9117a 0xfdc1e18a110da5 0x136c28c84e50cf6) (w 0x158420988cb028a 0x22f4001888300ca 0xe8c23285d910d6 0x68468e41458012))) (q (q (w 0xbf444180650e72 0xbd426a8a5c85eb 0xbd60a58457024a 0x1aec46583a504d9) (w 0x4ac335866d081e 0x22f444180650ac2 0xbd445b800910d6 0x514254849f05fa)) (q (w 0x176446480030932 0x4fc238414587ba 0x22c0bd808d02c6 0x27840bf88090af6) (w 0x388c006408d88a2 0x212a09fc575135a 0x1f141b18c0d02fa 0x115c20788cb1292))))) (q (q (q (q (w 0x232406b87a305fa 0x316423582dd116e 0xc24c889308ae 0x5160a287830bb2) (w 0x5160a2846507b9 0x170c65a856b0a69 0x22e20b1c57511ea 0x51400d85d91372)) (q (w 0x221407987c682f7 0x115461e800906c6 0x21bc46088950f0a 0x52c4dc800b0932) (w 0x17640a2817b146a 0x35c53540038006 0xe0a285d90006 0x225422b8c590275))) (q (q (w 0x1782079c01b1372 0x30f41b185e7014a 0x3cc4dc889508aa 0x176400184990016) (w 0x18d40b14003828a 0xe2ed8002814b 0x288a079c2130149 0x3c12c413b8006)) (q (w 0x13e4184400f8036 0x5842254145987a 0x22b444989670c72 0x4ec478813b0006) (w 0xd4c52f85f282c3 0x5862ed816082c7 0x13f446584f10f89 0x1e8c17e84d709f6)))) (q (q (q (w 0x1a7c259800c82f7 0x23c412cc639081a 0xc456816102f6 0x224a001c4990276) (w 0x13cc27c8639005a 0xb62ed82590272 0x17b447a857507f5 0xdac02e8ae68277)) (q (w 0x131c25b800c82c3 0x37642198a4482f7 0xf7216ec8830eba 0x70447842f58012) (w 0x1f1446583098a1e 0x21ac45e824d006a 0x2c3c187a305fa 0xdcc6a3840e849b))) (q (q (w 0x93612683dc86d7 0xd3c28e8e4f1ac1 0x25d435d870b1842 0xbf4332866b0cda) (w 0xd541908246870f 0x1a8435b8c21069e 0x19d433c8677120e 0x17400280bb02a2)) (q (w 0xe1c093812b0072 0x54661782fd1292 0x232428e84d70381 0xc33685d90e16) (w 0xc243e241c18016 0xa044a842478016 0xd3a140c51d1c9e 0x1c2c35e827906f6))))))) (q (q (q (q (q (q (w 0x91c076864d0502 0x49c095803900ba 0x11b40a888cb0382 0xbf443588bd0006) (w 0x1e0c3d1824d07ba 0x14da0a8c883115a 0x148c28d82450862 0x269c577834f13ca)) (q (w 0x23a448386bb0e16 0xc9c331866b0cda 0x24d42188522848b 0x280c57586bb177e) (w 0x91e1938b9f069e 0x2324126c9e10671 0x25bc3e282450bb2 0x9e643588bd0006))) (q (q (w 0x23c4140c4c9081d 0x9e645682791196 0x28dc122824d0f89 0x232443588bd0006) (w 0x113402b424d8bae 0xb8c404857b12f2 0x232c31583730bd6 0x175c16e88c9049a)) (q (w 0x22b400182791126 0x67202bc00b1106 0x3b4096419d93c2 0xd4c093812b0496) (w 0x160438586bd0cda 0xcb42748d1505f6 0x67447840ed9762 0xc16e80ed0f8a)))) (q (q (q (w 0x212c456888310d6 0xba4478412d80ae 0x15c425812d1196 0xd94413412d8016) (w 0x2024029808b15ca 0x5fc0448083172e 0x3b43e2811f17de 0xb7446482e91196)) (q (w 0xc09688930bae 0x212c44188ad10d6 0x2c3c1815100ae 0x1f1458888f080af) (w 0xbd402b40839292 0x7041c388ca80af 0xc44180650256 0x22b402b886b117a))) (q (q (w 0x3b63d180090f06 0xa04217815d1195 0x1aec38588c90a46 0x4ac335866d0bb2) (w 0xc44180650666 0x1e0c004886b117a 0x15e0768057115a 0x224076cbef0019)) (q (w 0x2365cb808c825b 0xf72044c09b0112 0x11c160405780ae 0x11e32482550b9a) (w 0xc3204dc00b0449 0x2c18841518016 0x7060058ace833b 0x24e2112c00b1589))))) (q (q (q (q (w 0x2c26e424b8016 0x9560058b6a849b 0x341213cc00b17c1 0x2c67f42818016) (w 0xb76005856e8583 0x3652171c00b0c41 0x2c1a142e98016 0xc260058dc085f7)) (q (w 0x2462186c00b1b41 0x2c41243118016 0xae005802a8673 0x19fa1a1c00b08cd) (w 0x2c20e43558016 0x8ce005823286e7 0x377a1bdc00b1381 0x2c1cc43878016))) (q (q (w 0xe8e00588d48733 0x39a1dec00b08f5 0x2c03940e78016 0xf0e005896880e7) (w 0x38321c9c00b0725 0x2c2a443d78016 0x80e005820287b7 0x10a1b8c00b06e1)) (q (w 0x2c02640438016 0x9ee005827a809b 0xf921efc00b0aad 0x2c14b43e58016) (w 0x12f40a282588017 0x23c402b83dd04b3 0xa5e25883dc80af 0x5e21fbcc6708e1)))) (q (q (q (w 0x32c2374047808e 0xb625e802c87f7 0x352c35689351a29 0x36c1fb4335866a) (w 0x36e22b882b0312 0x135c0d08aff1969 0x1adc4ba823f0522 0xdac46582fd0892)) (q (w 0x176446487a300ae 0xb402b429187ba 0x65c3e2402d91e2 0x1234465846b1292) (w 0x23c422b87a306d6 0x34dc0898457193e 0xa444258057142a 0x224a089c3dd115a))) (q (q (w 0x44c02b85db01b6 0x20c016c3dd005a 0xa4442583dd0f46 0xdac47840839196) (w 0xa5c456808307ba 0x35c449402d805a 0x176c01680570107 0x15e2ba8e22805b)) (q (w 0x36e21d839707cd 0x11a089c1bd0aa1 0x2cac0f74047823e 0x297c0ae41978376) (w 0x6ee2ec88b882bb 0x3461e84c70a75 0x51425d800c8523 0xacc41f414589f2)))))) (q (q (q (q (q (w 0xdae17e8448852f 0x1c1a0fdc1fb1171 0x45c3b943978596 0x192c26b80c087cf) (w 0x3bc02e8a6f048e 0x914476812b01d6 0x70c46688c1064e 0x6ec0f38a7b0bb2)) (q (w 0xb2c176897b0036 0x2e4a060c5e71372 0x225c193824700ba 0x176c15181e7111e) (w 0x368c17f82b080bb 0x194202ec05d05e6 0x21c4060805d072e 0x242c0608ab10182))) (q (q (w 0x1e2a060cca70182 0x30606085e71372 0x194199815d0255 0x21bc466815d885e) (w 0x176423682a304be 0x6c0dd85610e8e 0x26e417689b908ae 0x25ec06085e703c6)) (q (w 0x57452241c39372 0x1bcc62b815d80ca 0x70c02e825f0182 0x1760e18ab108da) (w 0x70c02e8ca71215 0x327c1b1829080bb 0x2cc5378c3117de 0x78c3c289590eca)))) (q (q (q (w 0x6c22b85e71372 0x1e1c4fd8ca70ef6 0xc01680c100ba 0x16b202ec02d1386) (w 0x17400480b38bb2 0x5b4281405d805a 0x81a060c2cd1c5e 0x182c201860f015e)) (q (w 0x15ec3e7813308d6 0x6c31a8651091a 0x8fc3d240af81ae 0x3042ec88cd109a) (w 0x192400980d7015e 0x14e40228c9f09ae 0x6c22b8a6f1862 0x2cc45f810d08f2))) (q (q (w 0x1efc4a4879e8027 0x176419a87c6815f 0x1ec44ac884c8167 0x1f22059c1bb0166) (w 0x22ec466884f0226 0x6c4dc82b30166 0x270c511801308f2 0x11441d18d768027)) (q (w 0x1b0c1b5875f0f4a 0x6f44d388e90d6a 0x6c2ec88b9119a 0x29ec23c80131372) (w 0x1744e189b90566 0x5e2001c003005a 0x1baa009c2b50a62 0x1fec2dc85c10f9e))))) (q (q (q (q (w 0xe544be8316805b 0x3c427081310256 0x106c710405d930a 0x118c02e88cb0c56) (w 0x3f442588bd10d6 0x22843c18883130a 0x32d202ec8f10006 0xafc1318201113e)) (q (w 0xcf40e4809f04ca 0x3840d58daf08e2 0x212c23184c9019e 0x17bc19b874c8167) (w 0x2cc13a837102a2 0x2ce45082191096 0x106c060cdbf0725 0x118c26480b31196))) (q (q (w 0x1e8c00185d91192 0x22dc3c188ad00ba 0x3dc27188da8167 0x22dc1c480b30f8a) (w 0x22b400188831142 0xc45081010f06 0x33e1f883328167 0x33c4bf81dd0de9)) (q (w 0xe2c46e89cf01e2 0x4bc1c4897309c2 0x246a067c0650ac2 0x33c4658101861a) (w 0x212c02e87a30992 0x22dc68986f10f8a 0x21ac464803f08c6 0xc44188a1117a)))) (q (q (q (w 0x176405988ad0f06 0x192c09e802080bb 0x357427583210ce2 0x1aec10f8c211196) (w 0x1994335884b12ea 0x2e4c07e80fb01e2 0x21ac17e89851c82 0xfc45b8883117a)) (q (w 0x1d746ec81651142 0x118c25e84d71556 0x863c1805d0006 0x1e8c63984c10a51) (w 0xc23184bd0042 0x8626b805d0c72 0x1f142778c9d1195 0x17423184bd0042))) (q (q (w 0x8600188a11192 0x36ea059c9c90cc5 0x2aac4f385a502ee 0x61c229808704fe) (w 0x3904095875d00a6 0x3f4425821f0166 0x118c25e8783130a 0x22dc1c4805d0c72)) (q (w 0xc45088c9007e 0x236a02ec0211106 0x1e0c02e87c501ee 0x232401f88b70712) (w 0x8444180031142 0x2284059812a80bb 0x17403287830006 0xfc45b83890042)))))))) (q (q (q (q (q (q (q (w 0xc44188a11192 0x28a010c5d90f06 0x24231403f867a 0x8647880210006) (w 0x273a02cc0590c95 0x8fa02ec3890ac2 0x35c231408789c2 0x228404387a31192)) (q (w 0x176401088cb0006 0xaf414484948147 0x2b2059c2c903a2 0x2d404b80ad8196) (w 0x1d74216818300fa 0xd44602852104ce 0x138460786b50e02 0x2b203ec8831196))) (q (q (w 0x1f418d82bf039e 0x224c08580b3116e 0xbf44a485db0f8a 0xb2400188a11196) (w 0x1f601080a31096 0xc45083c10105 0x1f4041c7a30042 0x18c219805c80fb)) (q (w 0x228403a888280bb 0xf6204bc8cb0006 0x1334727830709b2 0x942051c6b50e02) (w 0xc1c26c86950e32 0x28c48384e11c9e 0x9441c289dc8167 0x241c266872109c2)))) (q (q (q (w 0x2cc38586bd11ca 0x21ac45e80a3012e 0x2284465888300fa 0x1f617a80830006) (w 0x19c647851f0e15 0x18ac1aa84991a8e 0x96012890e80cf 0x351c501831b191d)) (q (w 0x106c6df83550932 0x92041c8f10c56 0xf5c221809d04fa 0xd543ae8d470306) (w 0x224c315841b00ce 0x1f401084d711e2 0x220c07f82fd0296 0x224c04180031142))) (q (q (w 0xc450807d01fe 0x12ac497402585fa 0x187c2cc8d4680cf 0x20e31585eb06aa) (w 0xc442cc890f0501 0x25e3158c9d1a8e 0xc6c07384991405 0x176446481d90106)) (q (w 0x2f442580ff1126 0xbf401287c509c6 0x9600188a100fa 0xbcc06082ef0f89) (w 0x118c264841b1236 0x943d188f11142 0x20e425800300fa 0x1f447884c90201))))) (q (q (q (q (w 0xf7404180250f46 0x23c2012c3dd0012 0x8401288ad029a 0x1f405e87c480fb) (w 0x1f642580031142 0x8403e80d70f45 0xfec087407d87ba 0x82a041c2c9030a)) (q (w 0x99c16480ad039e 0x22dc60786b506a2 0x232c23a832d09de 0x1f1400188a1012e) (w 0x62c3d182fd0106 0x22b403e82c9021e 0x23c44418021004a 0x224a041c02107f6))) (q (q (w 0xc450808301fe 0x2ce48981f88107 0x23c2041c2f50105 0x9bc55940b59262) (w 0x1f143ae82fd065a 0xc4508185031a 0x9445680830042 0x3fc05a88928107)) (q (w 0x228401288ad016b 0x1e8c46580830006 0x2d605a88a08107 0x20c478809708c5) (w 0x2d203ec00300fa 0x22b403e80030316 0xa3a010c021004a 0xea2012c0210006)))) (q (q (q (w 0x1c40fb407d834e 0x8400d800302b2 0x20e010801b1172 0x1e1205ac48b0edd) (w 0x10443bc407180e2 0x3064dc88a2817b 0x2732038c0711109 0x22ea065c4a70862)) (q (w 0x8c35c40e79796 0x3fe14b87768047 0x283a080c631112d 0x178a087c0c108ca) (w 0x37bc47a41138596 0x225449288968263 0x53600488868267 0x135c26f8db10449))) (q (q (w 0x4ee09d88f482a3 0x1b741b9859902a9 0x1784010416d8836 0x5e61e0802482ef) (w 0x1764426865d0321 0x8401281770c6a 0x5de01081771202 0x320c5c0210a9e)) (q (w 0x2dc27b85010e46 0xbf4320815c816f 0x1324079830882bb 0x22cc0ae879f0c6a) (w 0x6c012818b10c2 0x8400d81bb0042 0x6060c080b681e7 0x6c0798ca7114d)))))) (q (q (q (q (q (w 0x2443e40f38042 0x3ce010801b01e6 0x132456e83150149 0x69e2ba80210c6a) (w 0xeda067c15d019d 0x5761ac835b11ce 0x6ae2b386ab1685 0x5740d585d9019d)) (q (w 0x82067c56109c2 0x844bd815d9372 0x62c07980cf0387 0x2417640f3804a) (w 0x21ea079c0f302ba 0x7ea0aec009194e 0x6c00180cf02b2 0x3cc0c580250042))) (q (q (w 0x15b424c80a4819f 0x22546ae8b73044e 0x3cc010888f0bb2 0x940c584e10bb6) (w 0x1f43258b890642 0x223402a83b910aa 0x3cc010801b0bb6 0x156012818b09c2)) (q (w 0xe6c1bb87d3036d 0x183402a82f30336 0x176444a8cdd10ee 0x176c079801b019e) (w 0x14fa02ac0210316 0x84001888b1a36 0x941e0805501e6 0xdb41a286c480ab)))) (q (q (q (w 0x19a447286cf150a 0x19403e812b0cc6 0x6ea03ec3890ac2 0x51c0ad800d0836) (w 0x22ec31781770682 0x296010801b00aa 0x940528cc50f7d 0x6c44680210036)) (q (w 0xbf403e40a58042 0x1e9c0d3899a80fb 0x2940c5805500fa 0x1f405240cf804a) (w 0x6203ec0250316 0x1e243d28c9d1a46 0x6dc216808e8033 0x3428a80e11b0a))) (q (q (w 0x56c0a38bc502f6 0x640d387c70542 0x62c03281770546 0x225a00cc0210c5e) (w 0x62047c055019e 0xe242ec8d1300fa 0x940c580a50ac2 0x842ec8133011e)) (q (w 0x135c0f9401980aa 0x30ac2a3854b01d6 0x19b4472870d163a 0xedc1a086d30d96) (w 0x641ac88730f66 0x2942b083891a26 0x1540bb818b004a 0x22ec31888a68033))))) (q (q (q (q (w 0x6402a80210036 0x3dc31887bc80fb 0x5b46cd84d711ba 0x1944bd862f0836) (w 0x9403e83890316 0x5dc02a8019179a 0x87c29f408f8042 0x5dc0018055179a)) (q (w 0x64047888b0042 0x3dc47c8e0e8033 0x23c00c87b9014b 0x9403e83890316) (w 0x9631d81808033 0x22ea00cc5db0031 0x225a03ec01b1386 0x270c02a8019029a))) (q (q (w 0x270c44b40198042 0x660bc801880ab 0x132418482750275 0x6401083fd0ec6) (w 0x44c3b780871346 0x2f401083fd0f0e 0x1e92047c0030032 0x68c42680d7010e)) (q (w 0x6405e8a310f0a 0x176401086350006 0x194444a408f811e 0x33e3bb82d50bb2) (w 0x23e0108019011e 0x3863b289590f09 0x3ce3e386ed1099 0x1d8c051cc0f0145)))) (q (q (q (w 0x13843bf8767034e 0xc05e801b0efa 0x268c07bc0210032 0x44e00c808f0eee) (w 0x211404381a70f3d 0x2f40478635069a 0x6c08980030032 0x8400d81bb0042)) (q (w 0x21342648048810f 0x12405187928093 0x6ac02e8cc30ece 0x6405e84e10ac2) (w 0x306405640498006 0xd3416686350ebe 0x138402e80210092 0x17640018019017a))) (q (q (w 0x126089808f010e 0x6c4468cc301fd 0x1df406b80ae80bb 0x21e00c80210036) (w 0x28e00c80f701c1 0x1ec44a480d70f25 0x2b60108635069a 0x2f401081a301e5)) (q (w 0x2b42ec80030032 0x1240438cc30146 0x2f4047802100ba 0x82024c0030032) (w 0x270c02485d9146a 0x13840a640498042 0x8c42a2807080bb 0x1242ec80210032))))))) (w 0x1c600c8021019e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,14429388853),(2,212945636025492529259076435972),(4,1745097),(5,77076954059738445724942376),(6,14631420108),(7,9187446923794593243177),(8,828758549710569512),(9,38219808044221476516680770420911251497),(10,17114497145),(11,139103322218702),(12,8053497881),(13,2040039),(14,15975150599754777567237),(15,1589821251701121029),(16,16643981365),(17,53337382956510474502736107064760016921),(18,1121520016568869021),(20,123159664861280),(21,1013428127551529143),(22,77380587624860028469903480),(23,116561655931021),(24,896320791733747847),(26,2576128492271235292019663055331353),(27,13154754612),(29,1261048030455603207),(30,212947147625596995554257289220),(31,68009715129624356646543510),(32,17114521721),(33,56221839806623085169639464),(34,75263565330339043696885897),(35,4665503919204469264050270221099049),(36,540485287236149301),(37,136901613223976),(38,9408807859274566238248),(40,792724803009544232),(42,136903425769556),(43,139102919295133),(44,122406174318798821029650438),(46,9371905309497772138568),(51,4612122919274128392221),(52,1139532215585316948),(53,79723788034088),(55,84121834545192),(56,540485287235985448),(57,9335047911177784369204),(58,15237582618668124790857),(59,84121834528808),(60,122112945239815046927032358),(61,38387859362269052805554201),(62,16711139430),(64,110511187370024),(65,60753097768653432214167576),(66,170982581846071),(68,5132063712970537385525107441672312),(70,42041865936656154083709590591702704248),(72,210015244607574),(73,828762947890700311),(74,812120101421570639296444309529),(75,9408979024651333591160),(77,12483674284),(80,9335183026863723847830),(82,3210062270083918716953),(83,4095636594410358448172),(84,5679337159514505195041872379568153),(85,8701468188776658315400228334968857),(88,67405289081771194986889352),(89,77379074775640214139601028),(90,959366781020323864),(91,1153045213960470687),(94,117655797940248),(95,140203236532430),(96,136903559970902),(97,15503646772),(98,16979255381),(99,68177841971287),(100,10268860468),(101,37782769222615993248432136),(102,10537295924),(104,14295392308),(105,77380587503247444964442152),(106,10537345076),(108,10268745780),(109,968387732828266536),(110,14295441460),(111,10537181236),(113,68010121093121211617968230),(114,14295277620),(115,628943060570866151695617171481),(118,968387183273828502),(127,1121512861085384728),(128,1121520016501489748),(129,572010485298987070),(130,824242854582845526),(131,9150553418602596302968),(132,73672916631580),(135,136903559659605),(139,122060220391571),(142,572013784035090505),(150,64987289900114545158045841),(151,3837359664329499680776),(152,140754468700324),(154,968374534258720808),(155,8194979876983774790010822424141853),(156,9150598493086072537208),(159,9335092946074143785117),(160,990912328974688415),(161,75566055071195379098968221),(162,1013432526336352469),(163,1148554808070226079),(164,139103322087612),(166,139652271947848),(167,3579051193653321220108),(168,2854842504997494194848126569914335761137090606),(169,118211392823431),(170,1139532216055480524),(171,122060220833815),(172,1139537163924963430),(174,136903492632648),(175,7674638254518985408648),(176,3579051196402100281349),(177,74960780054202536018911257),(179,139104194527408),(180,1139534965237276850),(181,5030569956677818536771427964485684),(183,9335115471768526487716),(184,794789545334485120562950823961),(185,1148541613729366175),(186,3657466509564507952500820567272818978224357392),(188,8053760053),(190,572013781551865897),(196,9150625511935057764472),(200,138555176222816),(201,130857387614409),(202,124259042656420),(203,945875655210623438293335089160),(204,76472860089295311148228663),(206,139100905914420),(207,1139540462862557372),(210,4612154417530397589509),(212,9298194958170220077161),(214,136349643415576),(215,11073388584),(216,127007888285736),(217,11611185204),(218,11074052148),(223,5172628535200966648382453318885384),(224,9445881505701738938527),(225,8053850165),(226,4464575984432985858073),(227,10847144907794660253702),(228,100617059360808),(229,96218475716648),(230,1148544912665772072),(231,100616522227752),(233,1040449724912705576),(235,1139528367697231896),(237,1148544911391768617),(239,1035923583015108649),(240,69520023849405603923410984),(243,1491011),(244,1771072099553976197128),(250,572023680109346871),(254,5131974554688388895184877714333721),(255,1720444883153936415),(257,472950223541218124266982146088),(258,828759099600830504),(260,828753601908244520),(262,828759099466383400),(263,572010484828921894),(264,307041168527758110209454997532),(266,1585320401457307733),(267,116558434082840),(268,4685936918815998140441),(269,1139528365683712054),(270,13909417047010304344095),(272,69520577260744911948415016),(273,136351656353846),(276,1751958533391704108),(277,38387859362269055624429599),(278,154489773064237),(279,83571004596248),(280,117108189495320),(281,12819341489),(282,9445872477611964604468),(283,9335115477817384149044),(284,9334953287748799856712),(285,16710533160),(286,9445872506202152796212),(292,1261038134985170951),(293,9445872513896452309044),(294,77380661294716890849189940),(295,846777896962129972),(298,981902929958609095),(300,139103322169557),(301,968378385771470900),(303,7181353014),(304,4464440867097980248089),(308,175930383654953),(310,53171695959886790715772456505453125661),(312,139104194666697),(313,436896998315253785),(314,11879702568),(316,1040453574142902404),(317,9445881521648483180752),(319,11879456808),(321,12282388532),(322,76170259695040667379466280),(323,6789226073525979439254),(325,1139540462862303396),(326,1121500773102043188),(329,122113314269300150638051357),(330,7932924208295196221575),(331,1121512865716142134),(332,103916265316404),(333,103366374359080),(334,12416491572),(335,58488567378209362339718681320772435999),(338,1135023664799686749),(339,3800308532600855928854),(342,9408974452871380934695),(345,16711606425),(347,123159664394264),(352,9335115471767049961629),(353,101717106917416),(354,101717107744820),(355,136901614297140),(359,101715093651496),(360,1144053407936053374),(361,139100906020916),(363,490934144717930540),(364,139100905775156),(365,1116994424628510761),(366,117111344119860),(367,63473212971790566438557358302467293212),(369,76473819184913245789143092),(370,139100905906228),(371,139103322161238),(372,105015642783903),(373,846777897297674292),(376,117106982027316),(380,1842040974185308206),(381,9408979025201693409332),(385,68723436609558),(387,1585336894333083677),(389,140754199961652),(391,828762948361232436),(393,569518916370898127440248250473),(395,8032705751221024315005589015511069),(396,84121028821053),(405,210015244574767),(407,1720444884026351671),(408,116560447348790),(412,1153060607593136180),(413,4464580496830115799113),(415,138555109834836),(417,968382234062151812),(419,1004420928229703839),(422,140754199961753),(427,4685791280266009529418188837019673),(430,4021795574921199894572),(431,614089594041951697600054026360),(432,8053940326),(433,1004420928699408543),(439,4685936918815461417022),(440,12483698728),(442,119860593197189),(445,1153061707239055532),(446,1139528367697166352),(448,954875284611965060),(451,7342632904285098229892),(454,828762948495392820),(455,1022420481855488052),(456,14942250052158476574726),(458,14647043593583743614985),(460,12483698833),(464,633896634670517785849616531606),(466,1945612220541706319),(467,14295474228),(469,139104932274228),(470,1035941177416278150),(471,9335174014165904039988),(473,139649050722388),(474,9335065928875230830678),(475,99135717629532080812924953),(478,1153061706769203359),(480,712789),(481,968384434159108228),(482,8781713155605627584564),(483,7896161296493316399129),(484,59544282525911106206490653),(485,1008927826794635420),(486,8052730667180552387098780100698137),(488,279253416017076246),(492,15053020595190753755202),(493,64987621946024667106132100),(495,57128534202866953104949288),(496,4685968447312595968073),(497,109959283499049),(498,140204712845364),(499,67103315804719526932676632),(500,238050106138649),(501,127008694264009),(508,4686017990757190131753),(512,136353669947512),(514,5679337152260212272467215531630617),(516,4685909894469454848025),(517,623991299749632836744430034969),(522,122414069741461539647537158),(529,136353804877910),(530,1139537713949221070),(532,127008761045032),(539,262472305868950137102397882384),(540,436896997912944662),(542,71939277553794800009076881),(547,968374536943902772),(548,175930383761463),(551,9408807868623033196694),(558,124257967702056),(559,614073271440214840638880809057),(560,1121512867729408024),(561,1139547059529613432),(568,9798992004),(569,9371981927318366920809),(574,954863734370238488),(583,113950667378609957139570713),(584,4503227309703474267309133080502280),(585,1148544912935469256),(587,563003285842878534),(589,123314344747336099095494722),(590,8302039252440206442526),(604,207263780560921),(607,1040448075577327656),(609,139103321694260),(615,6752219967892031258649),(616,1135030266232471708),(617,136353670103056),(627,140204712927447),(644,4685968447862754172969),(648,1139542110049198132),(650,14295867556),(653,12987079838376689000521),(658,136354475016277),(659,15237479035874883067945),(661,8486403077402872586264),(662,633901773822803814731207671928),(681,1860043275114045481),(684,117106981371928),(685,8486511197329034125408),(690,140754468438180),(692,66527433310268),(696,117658012532788),(697,1139541563112325172),(703,3579091739247999639577),(704,4685968444013859799102),(705,9334845229949743407156),(706,1441220602986995729),(711,15090697708023262289945),(712,1139537157682937943),(714,129755525840936),(719,1013428127148482706),(720,1017933926738911284),(722,1144045712428351662),(724,14943123737838648082436),(729,210015244443679),(739,136899399221272),(754,9445881521098324369567),(761,10331293683944152965145),(771,544992733543456799),(780,9187433413538822389784),(792,17114800353),(798,1139534415213011140),(800,21103644608692004916113428338297774105),(802,1004372542402297918),(803,1787965337157812228),(805,1823994134176776196),(808,16980582584),(810,1139535514053419196),(814,572010484828921881),(816,572010485097603134),(819,3449113),(821,3514649),(822,3547417),(825,3350811),(830,1002816059063748984961352482820),(835,163281637924902),(837,3481897),(839,3547433),(841,1783483730447679532),(843,1819512527466643500),(845,69825498677279),(850,4685909874125201203225),(851,140204712976559),(852,176480139534374),(855,3547447),(862,3547457),(864,124258303909940),(865,1441221703438245905),(867,175924880678941),(868,138552828133500),(870,3449161),(871,3481929),(872,3514697),(875,14942340130748496445506),(876,23689633800),(879,7647018130941633363885791708913672),(880,210015244632123),(883,229254349103172),(884,1139537714150539464),(886,69824827285535),(887,9334597495682864062516),(888,3800421132487614603289),(891,9298194951023394496617),(894,175925887311889),(902,3383655),(916,15503909071),(917,17114652807),(923,3416445),(925,1720444883154165815),(927,116560447381558),(931,532377689335602946719101558809),(933,139104194666704),(936,16711606324),(944,1585320401255981085),(947,548888),(950,1585320401457242185),(966,1135024213079326772),(997,1040449724912705683),(1000,1013428127752880263),(1004,116558367105108),(1007,16643711061),(1014,1013428127752904905),(1015,1139534415615606868),(1016,520009945263137000742454331033440418644012),(1018,4685864846374794895368),(1024,227057674862647),(1025,15503564852),(1035,15089828501747556081668),(1044,9408956492909435781240),(1047,138552693170260),(1048,1135044003616964660),(1051,572010482681241625),(1060,328795761368440857),(1069,572008833883758614),(1073,206716306792489),(1075,139103322054832),(1076,7933045821429597528223),(1078,1116972980930379896),(1096,3837386676580274069545),(1108,76775054655261157344133270),(1114,4685909891718998056985),(1121,17114652870),(1122,139652204839033),(1123,16980148388),(1127,170978085101599),(1131,15168020532),(1132,69823015346198),(1134,3468379737509561810952),(1135,855785096552194183),(1136,138546787024920),(1138,3383639),(1140,3383607),(1141,2547993),(1143,1720444883153903647),(1145,153937466810393),(1147,116556286443604),(1154,8486403093895547002934),(1155,3383679),(1158,140754468438203),(1160,130306355986516),(1162,123709756727431),(1166,436900847076171798),(1171,9408668240540568117398),(1177,127008023060646),(1178,3514721),(1179,113949781466451338357882935),(1182,1040455223410835663),(1185,999917328266420359),(1186,210015244501047),(1189,262470492295739760873408970758),(1190,176475777458214),(1194,123709756727446),(1198,1121512867796861012),(1199,31435023117833409453539336),(1201,206716307038281),(1205,89464347903039054343864345),(1206,980554900497293909560847351874),(1207,572010485164466207),(1209,8322211925),(1215,12618144960200965808201),(1219,16644735101),(1220,1139534415213011094),(1223,954848891298914397),(1225,1819512527667970077),(1227,20871364668),(1232,1121498015665127448),(1236,968387732828315801),(1238,15503827145),(1242,247718872306884616),(1243,4685720713594532995080),(1244,2072825),(1245,175930383663135),(1246,89464347903039054343880729),(1247,123159530381408),(1249,2089209),(1257,89464348038143194538647559),(1258,210560637919270),(1259,572008833883758630),(1261,9371914350785645805694),(1266,175930383720496),(1269,29319587400947447055491097),(1273,3514711),(1274,1585336894333091927),(1275,69825297047590),(1276,8486403079601895841820),(1278,116558434115608),(1286,1139537163924217958),(1291,108210962388052655999623236),(1294,16711950520),(1298,1040441469917642804),(1301,31435650392705809278074888),(1302,17114833084),(1303,14610298737421724516418),(1304,141303955308668),(1305,1035942826683719814),(1311,139654620758101),(1316,138553498271829),(1317,1148541614467752086),(1318,15503769766),(1319,2287643984011888607240),(1320,3579051193653321211926),(1321,923348437818286216),(1333,136903425753172),(1335,122060220833942),(1338,123709756727494),(1339,270242367599198216),(1345,9150553435095270719608),(1348,4686017987458655248425),(1350,1585320400853246025),(1351,15090697700326681010201),(1352,828754151395762311),(1354,15168282825),(1359,1035937873579024425),(1361,16913170553),(1362,140754468946108),(1364,1148541614467727495),(1366,5030552625516973389041000359534712),(1372,69824827088921),(1373,69826370830391),(1374,116558702772359),(1375,136354877718613),(1377,136353669906519),(1379,1135033560404377661),(1380,1135017067729715261),(1381,138004548583588),(1382,1860180168674123855),(1384,1720444882482872351),(1387,900819991636017215),(1388,9298059812248247607377),(1394,414377899525873672),(1395,3579051193653321211912),(1397,14647012062339038109700),(1399,1720444883154198590),(1400,96721887637245757793689641),(1401,1139540462862303411),(1402,138003139313814),(1404,1153061707037786271),(1405,1396149973036507155),(1408,1585336894333083733),(1414,9150589481488032718968),(1421,14647975838707683155993),(1425,968389382095757447),(1427,1116978477884440637),(1428,9150553421901131186296),(1429,210015244132399),(1430,16711360564),(1431,262470492148165809933201719312),(1438,66527433007126),(1439,9298163434072474353694),(1442,1585335794821341257),(1443,1071986467176579217),(1447,1720568580225638479),(1454,7932955736241568268447),(1456,1396146123605008409),(1463,76471568700152851159310493),(1465,1819512527466668073),(1469,31434764813864688064708633),(1476,69825297104956),(1481,34088887197704),(1484,1139540462862303419),(1485,69825297104944),(1487,34088887443478),(1489,1117012568382709880),(1491,34087612129297),(1493,17114800312),(1495,170432825581590),(1501,122408425186410819356295234),(1503,119688342092277903713206338),(1504,8228216247351033626654),(1505,139098422444056),(1506,119861063303365),(1510,139654687866976),(1513,968389382498754719),(1517,110514207334535),(1518,15168348293),(1522,7674633752569565028492),(1525,572017632325533727),(1526,170427993546777),(1527,120410952949910),(1529,1612345848116158543),(1537,213312571277356),(1538,1585320401457192977),(1549,1720444883556900943),(1556,15839584420),(1558,15839584452),(1566,120960709206212),(1571,563003285842878486),(1573,1540278906014588953),(1584,38386973823958131698753565),(1585,140204712517791),(1588,1153061707238989983),(1592,139104999973084),(1596,1153061709118496990),(1599,139103322210492),(1608,9335178530960543547549),(1612,8191322758099807690777),(1615,118211594543254),(1619,2040033),(1620,210015244632119),(1622,122060220809351),(1624,122060220833927),(1625,8523395679382683246727),(1626,16980394148),(1633,38387195238940657974698025),(1642,138003609215111),(1646,1157562007659970644),(1649,66527433007112),(1652,66525352763417),(1673,31133418915280303409061913),(1678,16980435108),(1682,14906410421715883859997),(1696,1648378493358686257),(1706,69824827326495),(1707,116561924391109),(1710,1819524075560099884),(1713,5132068671078403787905528015323292),(1714,1139534415213011077),(1725,1697926885419704361),(1726,309517049676330112222436499502),(1730,3837283095438648614920),(1745,1139547609151111356),(1764,71939609054679745840750600),(1768,5054687129612434219030),(1772,9150485859658302169097),(1773,13758963876),(1774,8265145769249046364316),(1777,9297983259302731743356),(1784,139103322210468),(1809,1139540462795194525),(1821,1139523419156750481),(1831,1585320400316342301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610326 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc00c805d0179 0x8400c85c680bb 0x6c041887c810f 0xc00c80bd0042) (w 0x1244fb814c8107 0x1740418071037a 0xd3405a405d8092 0x12402e80870c6a)) (q (w 0x2132024c0190042 0x21c02e80490566 0x844e185d90042 0x2f410788968093) (w 0x6407f81bd0006 0x270c010801b111a 0x70c01080710092 0x19ba001c5d502f2))) (q (q (w 0x135c36f401995d6 0x283445c4021980a 0x35941a189888093 0x10cc010405d8c7a) (w 0x2104020884e8043 0x4a401e83be80e3 0x233402088a2807b 0x6e41c18a4c8107)) (q (w 0x6841b281ed04c2 0x158c2ba8d1d185a 0x218c398868f00ca 0x1eec02087c8810f) (w 0x24d40308020811f 0x86c42640218e5e 0x11e27e804680c3 0xc1c5dd876d0dad)))) (q (q (q (w 0x1ca421240a39c9e 0x2be2628154815b 0x19b4093803919c5 0x2d7201cc5df0e62) (w 0x1ca409f40b585d2 0x35e1348404819f 0x21a2070c0c704bd 0x376c2e4800d04aa)) (q (w 0x31c44e40f3996a 0x3de00a82d0818f 0x4ac01c80f100b1 0x17441e4059824e) (w 0x8e443c405d90ee 0x21e4020888681ff 0x49e00a88968227 0x1692099c0151189))) (q (q (w 0x228a015c02b04ae 0x31e2014c02905ce 0x2fc21f84ff04f6 0x26a407640bf8c66) (w 0x1504654413b821a 0x556578883e827f 0xaec2f781d50691 0x56e5798609057a)) (q (w 0x9e445484270325 0x5b61ce80070222 0x9b20bbcc291175 0x3720bcc0a31326) (w 0xc1d540dd8006 0x6062b18a8882f7 0x62e00182d91921 0x66e04d80030b41))))) (q (q (q (q (w 0x1ca4214845d178a 0x68e001852f1006 0x1bdc03d83a70f49 0x230406e87850346) (w 0xc00480831146 0x221406e878519d2 0x33a414241a78012 0x3743c281a7109a)) (q (w 0xc00488851146 0x258c03a8726834f 0x242368049110a 0x1e1432e80610186) (w 0xc0d3846d01ba 0x73422d835680eb 0xc39588c30362 0x6ac24788628357))) (q (q (w 0x12424988c30842 0x3743c28517038a 0x1d446681a708da 0x378a0d5c009110a) (w 0xc141892701ca 0x6c467482c28363 0x1244b184b90f8e 0x22140d580610186)) (q (w 0x11b406e87850012 0xc03a88cd034e 0x312c1c1855480eb 0x1ab404289f30b0e) (w 0x714024852f0556 0xc9c2368009110a 0x3743c281a701fa 0x2fc0e28048810b)))) (q (q (q (w 0x1d44578009110a 0x3743c281a708da 0x24a03ac085119a 0x1e341a78b3d039e) (w 0x1af4161829b05e6 0x30c0d485df0e62 0x69c236807500c2 0x1d600180dd0f0a)) (q (w 0x1d467480091109 0xd4a03ac0dd0f0a 0xc9c0518449026e 0x1af43868935010b) (w 0x1cc4393872f0ec6 0x1df42e185df0316 0x68c65a877b0a56 0x1d9c0d782590aea))) (q (q (w 0x1dd402087870efe 0xc00087790012 0x1562049c0dd00ea 0x1de4049876f026a) (w 0xc03a800101ba 0x2fe23483128127 0x23a4483813f0551 0xbcc09bc4490d6a)) (q (w 0x1e5c193807b017e 0x165443e85c30316 0x6bc2ba81a3196a 0x1d400081130126) (w 0x2fe001800910fe 0x71a09fc4690c11 0x28c15486850076 0x1bbc4748667126a)))))) (q (q (q (q (q (w 0x1aec4fc855b0aba 0xd3c2b486b50d72 0xc15181e7064e 0x62c0d182590012) (w 0x4fc0ce824305e6 0x15d42ca8cb50b86 0x59a01dc003035e 0xeec2a3842d0b0e)) (q (w 0x1c3436884830706 0x1c9c397836313b6 0x11cc3038963011e 0x67413a803b02ee) (w 0xd941bf813f05e6 0x68c65a85950b86 0x115c0d780010aea 0x1d400180090082))) (q (q (w 0xe3201dc093017e 0x23e00182c30686 0x9d40e5806b00a1 0x7401e406b8006) (w 0x28bc3398395027a 0xc84727830707b2 0x1cc4336821d0ad2 0x2e439789350da2)) (q (w 0x1b4450b806b08e2 0x1c9c39787530e1a 0x210c48289630042 0x20f442280710f26) (w 0xbcc0ce808f03ce 0xd941bf818b027e 0x68c65a85950b86 0x6bc00082590aea)))) (q (q (q (w 0x76001800908ae 0xc09a80e505e1 0xec070801c8043 0x3fa00ec09300ea) (w 0x1d400e84650012 0x1eec63188a48077 0x1c3449a8bed010a 0x1cbc0ce86bd0d5e)) (q (w 0x4fc3cd87310e4e 0x170c1d3855d12c6 0x32d444c85950092 0x6bc1da85751a3a) (w 0x400e8859018e 0xc049803b00ea 0xa0c0d783de8077 0x724001829b0586))) (q (q (w 0xec030829b033a 0x760018075003a 0x2b201dc0dd0461 0xf60018575046e) (w 0x21fc03d83a70f2d 0x53401e8a9f0006 0x1d401d80410012 0xd8c656403b803a)) (q (w 0x344072847108ae 0x54c05740498006 0xc06880e508e2 0x6cc14e82e280c3) (w 0x124030816f0c12 0x3942388295033a 0x874267811f01a2 0x44c42880e10aea))))) (q (q (q (q (w 0x20f4141887b0002 0x2a7c232805d0bbe 0x3741188009144a 0xc03a801d0076) (w 0x28c36382928077 0x1d9c13483a70ec6 0x1af402087870efe 0x177c39789350e62)) (q (w 0x7401d80030ac6 0x9643bd404181ba 0x33a403a80dd0082 0x15a201dc01d0076) (w 0x28c36389931aba 0x1cbc49a83b107c6 0x177c39886bd04d2 0x33a400e40418ac6))) (q (q (w 0x119407f80010ef2 0x37401d800900ea 0x76001823a8003 0x2c400684071879) (w 0x29bc0228c9f06c6 0x99c3e380eb17de 0x26dc527842d15b2 0x1942b0874716f6)) (q (w 0x740de8457110a 0x3743c2801b1172 0xc9c00088c90322 0x270c466403b8012) (w 0xee00088c90076 0xb1c072800f07b5 0x7401d884d0506 0x3e00180011192)))) (q (q (q (w 0x406e801d0f05 0x1164dc88828077 0x4fc3d182f30069 0x165465a85c30316) (w 0x79c0d788bd0aea 0xc00480450042 0x7442583e51196 0x3c01d80030042)) (q (w 0xde43e840218002 0x359431e80d110da 0x74010803b915a 0xc00784570002) (w 0x406e8bc28043 0xc1d34045801e 0xc1c727817880bb 0x1aec38583a5032e))) (q (q (w 0x19ac33689070d16 0x1862b086630cd2 0x1743d1806b8256 0xf9401e88cb116e) (w 0x19443588bd001e 0x2444180450042 0x401d80030002 0x26e4001800f08ae)) (q (w 0x10c436400f801e 0x67416980d104ea 0x212c161829b01ca 0x8600181af0432) (w 0x6bc0108d1d116d 0x6bc6f840218006 0x22b425e803b8006 0x228406e87830042))))))) (q (q (q (q (q (q (w 0x8600088c9001e 0x28b401682d306e1 0x232400185750c56 0x8600080211196) (w 0x13841e686d9062d 0xb6032886b117a 0x67437886a7116d 0x232c04b8a2d1096)) (q (w 0x220c02e87a3005a 0x3743c180030012 0x4464800f1142 0x16743a540218042) (w 0x17b411e8bc5087e 0x15d431c8c710672 0x232401088ad097a 0x74000c0030002))) (q (q (w 0x30410c88308043 0x64400d88b9001e 0xc00080dd0f0a 0x2214185840a805b) (w 0x30400d80090c5e 0x3743c2800f0002 0x2332007c0030042 0x2432007c00f005a)) (q (w 0x3a010c00305a6 0x1de2000c0011372 0x6b2007c0030ae2 0x5f2016c00101ba) (w 0x1744000403d860a 0x1c600180e4808b 0x11403ac05d0f45 0xd3c5a28d7c810b)))) (q (q (q (w 0x1aec385832b15de 0x198c335866d120e 0xc1401a408f823a 0x22f415181e7010a) (w 0x4004802d1106 0x132049c045115a 0xb407a87c50092 0x2d82024c003008a)) (q (w 0x344436404d919e 0x2ca4241804f012f 0x6e402687c50016 0x14544148457005a) (w 0x41828045035e 0x9fc028400b8006 0x13600180531bb2 0x2c02680490251))) (q (q (w 0xb40228009010a 0xc7419182d68017 0x1c2c2fd834f168a 0x19b411687370d76) (w 0xc1400586650cd6 0x220c00080850956 0x24c46580450012 0x2362005c045115a)) (q (w 0x6bc28a813902ae 0xe9c3d18001060a 0xc02288a10016 0x232c55480968093) (w 0x2c03884570092 0x2e00180451142 0x1c2c2fd8b4506b9 0x1994336822d0e6e))))) (q (q (q (q (w 0x1d4255830511e6 0x10e462382a303ce 0xb400580fd0002 0x11445680091106) (w 0x13600180d08093 0xc9446581730f89 0x2e7a027c31b064e 0x407e805d164e)) (q (w 0x1454027802d0016 0xc0228049035e 0x29bc4aa81448017 0x79c047812a8093) (w 0x13e19380650546 0x1ad433184151a49 0x3e407782a303ce 0x3ac22783830a4e))) (q (q (w 0x2d1460140518ac2 0x1cdc38582290bf6 0x293c332866d045a 0x232c3e280510252) (w 0x22f4182803d136a 0x6f4255888300ca 0x2401680850002 0x189a028c00b008a)) (q (w 0x164c0ed85f10a0a 0xb7424140758312 0x2f742838b291966 0xc29784570312) (w 0x40a582a308be 0x228402888b7010a 0x1d4465408f808a 0xa8c02888b7011e)))) (q (q (q (w 0x14602288a10016 0x2aa4594804d0245 0x401e88cb1496 0x2c01681250546) (w 0x22b4038808508ae 0x1d602288a100a2 0x38c48a82dd14e9 0x22b403a88b7127a)) (q (w 0x114450845700a2 0x161c40040518006 0x4a46e4866300eb 0x22dc032832701fa) (w 0x2c01680510de2 0x23e02280091106 0x232c39582dd1185 0x14437888b7011e))) (q (q (w 0x24441800b005a 0x237a005c003008a 0xb0c10282090466 0x11c2028c003039e) (w 0x12403881190242 0x394028886c8093 0x212c0d7829b009a 0x13600180450016)) (q (w 0x21ac45e806b0109 0x22dc441804d00ca 0x22b4004802d0186 0x2c42588a10092) (w 0xa7a028c003008a 0x8b4194831f0e16 0xc140958b930cda 0x22b402e87a30956)))))) (q (q (q (q (q (w 0x194005884b0092 0x24441802d009a 0x402288bd10d6 0x113c01882dc8093) (w 0x212c141811f0682 0xc6001800b008a 0x232c01880490f89 0xc602288a100a2)) (q (w 0x8b439b835d0bf5 0xc14255858f0cca 0x125c1ec805d0f46 0x22f443583890196) (w 0x22dc2b08001025e 0xb402680650186 0x212c00488830062 0x126001800b008a))) (q (q (w 0x158413780230b09 0x12b41f985fa8047 0x13b427584370e6e 0x4a446e895f0cca) (w 0x5d41b483b680a3 0x1b3c325897f17e6 0xc845b988e50e1a 0x21246c286630cd2)) (q (w 0x3c407d812b1726 0x1e8c182802300a2 0x22f4000846500ba 0x1342b0806510d6) (w 0x220c0188389005a 0x212c06188b70012 0xc02280490016 0x2161c480a480a3)))) (q (q (q (w 0xd04565837902e5 0x15e404287c50bca 0x6fc319837b0366 0x13403280511196) (w 0x220c0188389005a 0x212c06188b70012 0x11402488ad0016 0x32c41f3400b8006)) (q (w 0x185447784d70eca 0x1df419381bd13aa 0x6c2f38b2d1342 0x329c596877b0006) (w 0xc005801d00e2 0x270c5968786805b 0x2f401680030063 0x5f2016c00b0bba))) (q (q (w 0x17e443e805d1592 0x13c2b38508808b 0x2b1c01a40498ac2 0x1241b0805d0f3e) (w 0x1743ce404d8bf2 0x11402688a7007a 0x1740358792808b 0x211441e884300ca)) (q (w 0x177400d8045108e 0x2c00e800903ce 0x1160058ca70002 0x1f244ed8c9f01d9) (w 0x1940de8515136a 0x221c42788bb0766 0x115c00d84651386 0x2c038801d0012))))) (q (q (q (q (w 0x740054045808a 0x1246538898809b 0x244e18879114a 0x2c00d889b0002) (w 0xb40228841009a 0x17042168a2a805b 0x15e401b827d06ca 0xf43cb40458006)) (q (w 0x2b1c224404f9986 0x1d1435e805d009e 0x13e00d85f90e76 0x11b40278ca7056d) (w 0x1460ae800a809f 0x229c37680250f7d 0x22d400d80510de2 0x2c0268009009e))) (q (q (w 0x146193802d0002 0x6f45648997055d 0x29a035c0fd0de2 0x216c181841704d6) (w 0x2b1c0328abb14ee 0x3f4028806b10fa 0x6c01685f9009e 0x241938001009a)) (q (w 0xc4005404f8016 0xf42018c04f0006 0x1bc40de80fd15ae 0xfb40a8857e80a3) (w 0x12ac0a38af9001a 0x1ac3cb831b0646 0x311c181805100ba 0x17e4378815d10fe)))) (q (q (q (w 0x18bc07e81e70002 0x13c018800901ce 0x2c00d802d009a 0xc6027800b00fa) (w 0xc0058b2d0edd 0x6946ae404f8062 0xf6440b82f91712 0x32c46e858b0dae)) (q (w 0x13841f0811d092e 0x1462b0838900ca 0x1e4c0c380230ea5 0x210c31d8025016e) (w 0x11943fa87b100a2 0xe24032884703ce 0x702012c01b108a 0x135c3a98c69008a))) (q (q (w 0x1e4c25580670046 0x210c68987b100ba 0x9442786310c5e 0x20f403283890ac2) (w 0x79c00084650012 0xc4422804d005a 0x6027800b0036 0xc00087510015)) (q (w 0x2610b87828003 0x2e0018001059e 0x10c23880c90011 0x674169803304ea) (w 0x15d465a8595071e 0x8e00181af0002 0xdc45488141031d 0x8240f0800d17b6)))))))) (q (q (q (q (q (q (q (w 0x2046ed8221041a 0x3540d780db03a6 0x172423f40258006 0x1bc0888221032a) (w 0x134401281af097e 0xc000851701aa 0x11c403b81e0805b 0x9425f802d0063)) (q (w 0x406a80c909a2 0x6b40018517035e 0x3c005802311c2 0x44c340238006) (w 0x224c2eb88e0804b 0x4ec0b68470805b 0x14bc4d687cb0d82 0x455140438006))) (q (q (w 0x21dc0c0888c808b 0x114200404d912e 0x13e001800111c2 0x13a4240810d0f71) (w 0x22441c189d709ae 0x2234193855f037a 0x4028c5d3112e 0x419885170086)) (q (w 0x15cc03a872680bb 0x225c43b804d10c6 0x3492033c0030002 0x2e6404d406b8146) (w 0x200c2cb829900e3 0x437485731a3a 0x19a03ac0030aea 0x402e83310ba6)))) (q (q (q (w 0x19e06483c280bb 0x17241bb810708fe 0x1de0018cb5118e 0x35203ec003053a) (w 0xd9c37340818006 0x349403586d70e06 0x1aa41938661094a 0x22f404087a306de)) (q (w 0x6f40008893064e 0x1d445b806b9106 0x17442588cb00fa 0x13e01181e7009e) (w 0x13c00a83e50059 0x142027c0030002 0x145c00080150086 0x132028c0010662))) (q (q (w 0x15d4614804d8ba6 0x13202ec001002a 0x674038404d802a 0x1ba42b980718b2e) (w 0x15d402e81b3009a 0xc0288001008a 0x1002026c0010662 0x19c1e940518002)) (q (w 0x5940c7807f08a2 0x1b0a02ec0030a2e 0x1f140c1875d129a 0x5ac0de808100ba) (w 0x10c0da8327116e 0x23841f280771196 0x10e001851700a2 0x4011804d0059))))) (q (q (q (q (w 0x1ac465402d8006 0x1c202ec00307ca 0x22dc37485731006 0x10c016857500ba) (w 0x4027804d1096 0x108c001802303ce 0x2600080090002 0xe3c03780110339)) (q (w 0x32468e8cb50062 0x2a8c008c003035e 0x2e000800b0047 0x177c6bd89370b21) (w 0x7945cd402d864e 0xc9c270802d13ae 0x423685d10d92 0x2a8a016c0010662))) (q (q (w 0x11b4005802d01ee 0x2411780090002 0x2600480011586 0xc9c179813703e9) (w 0x3262005c015112e 0x182424c810309ae 0x22342e185c90016 0x22544888d1d196a)) (q (w 0x222444b85d1064e 0xc0d78001002a 0x2400083310ba6 0x5432e88968017) (w 0x57a016c3310ba6 0x11441cc803180da 0xb043ab8877013e 0x4240d98ba719d2)))) (q (q (q (w 0x182457985ef049e 0xc000814b05b2 0x14440cf800c8087 0x1ca44998193135a) (w 0x1ec43b855f111a 0x223c021879919d2 0x17444888895064e 0x5444b88370f72)) (q (w 0x552021c0030002 0xe0c43b86bd087a 0x224467485870e62 0x22342af83f90bbe) (w 0x135c41b87b90e52 0x222402184990206 0xc9c016800b05b6 0x4940008015112e))) (q (q (w 0x66c006404d8012 0x200c0c989ad0b2e 0x21dc2af888d0a5e 0x1a43cc8ce900f6) (w 0x174444a8043009a 0x544448897111e 0x4016800b05b6 0x2e0018009024a)) (q (w 0xcbc0de8b4f1a81 0x2444f28b7300f2 0x174c005402d8e3e 0x2a2005c0010662) (w 0xb6414540439602 0x126425188c90aea 0xc0d780011126 0x1f141af8d56809b)))))) (q (q (q (q (q (w 0x16542e4865512de 0x15d416c8cb51196 0x25cc46488a107ca 0x224c0d7804d00a2) (w 0xc2026c0030002 0x241c16f40319746 0x198c1358b9309ae 0x17cc0b1806519aa)) (q (w 0x9dc04c80311106 0x2e9c160875d0486 0x93c06f81b308e2 0x388c3048af3064e) (w 0x15d416c80cd1196 0x25cc46488a107ca 0x444984990946 0xc6001814b117a))) (q (q (w 0x13e000800b0801 0x10ac1cc85af1219 0x2345568255013a 0x135c5d3875d1c76) (w 0xf9446583270a3a 0xb642ba8e231746 0x16a403c40518006 0x1abc33689e50492)) (q (w 0x144385801f0d7a 0x224c06788b7037a 0x25bc3e282d9117a 0xc00083e51196) (w 0x241c35d802c80a3 0x2eec331866b11d2 0x147428d8a8d0086 0x251404a8bbe805b)))) (q (q (q (w 0x16a403c864703ca 0x1b344f28afb0492 0x1af4357866d120e 0x1c2c3808705003e) (w 0xc9c0288883005a 0x22841f280cd1196 0xc402789731192 0x22f4000889305b6)) (q (w 0x4940f3884b009a 0xb6001800b0012 0x15d465a85c906bd 0x6bc2eb88c90063) (w 0x102445080011126 0x16c00c40438006 0x318417080bb027a 0xfbc0a78ae714a2))) (q (q (w 0x148c2728b2f07ea 0x1984252896f0a3a 0x19f200cc327174e 0x1abc3368d2515f6) (w 0x64385801f0d7a 0xc9c45e83b10086 0x224c252896f0f8a 0x2bac5d740198002)) (q (w 0xbdc4f28b2b0d26 0x1aec35687430602 0x220c0b080ab006a 0x444988bd0032) (w 0x23241f288a08033 0xc000889312e6 0x6446585d7003f 0xb43d180011126))))) (q (q (q (q (w 0x2c425800903ce 0xc4dc88e08013 0x54c1a3400b8012 0x2a5436084711286) (w 0xc59640198006 0x2c00089fd0012 0xb60008a6a8017 0x6f43e380f507a1)) (q (w 0x50a01ac8cd064e 0x11c40da83750a0e 0x170c2e48b2317a6 0x126415280cd0032) (w 0xf52021c0030002 0x2fbc2d880eb1ba2 0x6d41bb83750a7a 0x17245918bd308e2))) (q (q (w 0x45a026c0030032 0xd4021804d0c8a 0x233445c81bd064e 0x26e42f089c30096) (w 0xb44b980c10bce 0x2132016c0030036 0x2c004802d1372 0xeb41938490805b)) (q (w 0xe0417d8007112e 0xf2c1ff8ddd1112 0x6f437880650b92 0x12c65a81310a7a) (w 0x194401083af05b2 0x337443b88951b46 0x6c28b88f71222 0xd600180010bba)))) (q (q (q (w 0x14f444383c90f2d 0xebc1f282f305b2 0x44428da30aea 0x10e00189730182) (w 0x1b5c54788eb00f1 0x252c57284a10936 0x293c5bd80ef01f2 0x23040de856106de)) (q (w 0xc9c33080651172 0x368c1798b92809b 0x400d8327009a 0x2b92026c04300ca) (w 0x14f424c804f86ca 0x23342ba83af0262 0x902028c0030002 0xc6c1268b7b04ce))) (q (q (w 0x170c4f586230f4a 0xdc46b8365005e 0x2cfc1de81b30af2 0xab42b089b50f8e) (w 0x28c402883e51172 0x6c0218065009a 0xd44b980c10002 0x13a017c003003a)) (q (w 0x12c29e849900ca 0x15d431a83af0262 0x20fc41e884d0ca2 0x79c000802d005e) (w 0xb600180090016 0x642e48b230211 0x22243cc87b9019a 0x6f432e803d0d4a))))))) (q (q (q (q (q (q (w 0x177400088f7003a 0x175c00080550006 0x2400580010e7e 0x1c5194019805a) (w 0x3ac05985c10906 0xc6c5bd8a4f04ce 0x235c2e185c90c46 0x18bc1de81b30af2)) (q (w 0x26d444b87b91782 0x1940de80491112 0x21dc00e86f10ac2 0x42ee801b11ee) (w 0x6401685d70006 0x1cfa003c0090016 0x1e01680070002 0x175c004c9730181))) (q (q (w 0x1ddc16780228017 0x2a2200cc0030002 0x49c00c80238abe 0x186450e40198002) (w 0x15ca016c0030002 0x18e4010809b0b2e 0xc401800111c2 0x224c00c888d0ba2)) (q (w 0x1c000888b005a 0xc16780108033 0x5c21f80d28023 0x443bd86390076) (w 0x322008c003000e 0xc141402d8006 0xd600181b2805f 0xa6201bc0030369)))) (q (q (q (w 0xc16c403d8006 0x12600182e48087 0xa32025c00305d5 0xc11a404d8006) (w 0x146001819c809f 0x33202ac0030719 0xc125405d8006 0x1a6001821080cf)) (q (w 0x37a035c003061d 0xc261406d8006 0x1c600180d880df 0x30a03ac00305c5) (w 0xc1e240778006 0x1ee00188e080f3 0xb1203ec0031005 0xc163407f8006))) (q (q (w 0x1ce0018072810b 0xb0a046c003035d 0xc223408f8006 0x24e001829a8123) (w 0xf9204ac00301a5 0xc2c140978006 0xe001825a8133 0x167a008c01100f5)) (q (w 0x2760bd8525005a 0x5ec0c684530a59 0x1a1c0f7409f8c72 0x27c3ae826f00c6) (w 0x14942e988830ac2 0x5ec0de8327013a 0x1c00c89730052 0x1e0a008c01100f6))))) (q (q (q (q (w 0x443bd8ca70ba6 0x28fa008c019000e 0x25cc014817b012e 0x139c3c34029800e) (w 0x4014877b03ae 0x4400c807b000e 0x1492008c0190bae 0x6400388a70036)) (q (w 0x165c04d401b8022 0xa6000807d00f2 0x18e40108ca7157e 0x6c2eb807b0aea) (w 0x26fa008c0190022 0x292200cc001000e 0x4003888b1372 0x660038019115a))) (q (q (w 0xec3f7843f0129 0x6e00088950c72 0x159400b843f00e5 0xee04686390076) (w 0x329c01d80451191 0x329c012403b8032 0x26a012c03b0032 0x9c4433804f04ae)) (q (w 0x198a01dc6390042 0x232401d85f30aa6 0x49465382db0046 0xec45c4023864e) (w 0x21c43b404587d6 0x174c0008895111a 0x329c16d8023008a 0x840144045824a)))) (q (q (q (w 0x22dc46485750c72 0x8e6538023008a 0x20c01d8ce90225 0xa400f88ca8053) (w 0x329c16d846d0046 0x942e8801f824a 0x420080110032 0x64012801f194e)) (q (w 0x174c0fe401f8022 0x5446282e70332 0x640008aa30002 0xa9a00ac01f0022) (w 0x404433832704ce 0x6c47b86f110ee 0xb9c23180fd018a 0x100200dc0010d92))) (q (q (w 0x5400d8001194e 0x460088019003e 0x1c4218ca70445 0x1e0008011107e) (w 0x26364800908c5 0x174c45040118bae 0x660008422802b 0x1f7c00dc1271125)) (q (w 0x460998010803f 0x80a004c5d30011 0x15415c8a83004e 0x174c46480510392) (w 0x23c049808d005e 0x80a011c5d7000e 0x72402a82b90fb2 0x24c046802f0002)))))) (q (q (q (q (q (w 0x20ba012c007011e 0x4449802500a2 0x9600e80070126 0x2200ec01d0046) (w 0x175c012801d0002 0x126434d4009804a 0xd414387b902b6 0x24423880510096)) (q (w 0x1c403f8105005a 0x222c44b800708da 0x2e4074401d8002 0x3cc00280331c46) (w 0xe443b805b118e 0xa8c6748ce3167a 0x242af885508da 0x1ddc0038077111a))) (q (q (w 0x2dca002c0010f72 0x1b842a68c1b0722 0x21dc22885bb0b0e 0x99c13780650eae) (w 0x2d40dc81eb03da 0xbc0d0803513a6 0x157c151846d04be 0x1dc000888d0012)) (q (w 0x2d1c43b4023800e 0x94c12e87570082 0x14437e8799016a 0x1417980430092) (w 0x1c3448387b90046 0x1c9c10e86bd0d1e 0x743bb85df0e62 0x11b412f802f1116)))) (q (q (q (w 0x25c44b88550546 0x444680090abe 0x19a002c00700ee 0xb4048838715ea) (w 0xbc038807f020a 0x18e4010800708da 0x1fb46748876803b 0x31fc30280170b8a)) (q (w 0x743bb86390012 0x4a011c001000a 0x2d43ab8055030e 0x1ee424e86fd023e) (w 0x1cc418d832d0d7a 0x12402885df0ad2 0x157c002802305e6 0x22342368009005e))) (q (q (w 0x225c488800700ee 0x160008895012e 0x1444980850ca1 0x160008895000e) (w 0x4e2fc8001067d 0x2142f34005800a 0x1600380050047 0x1a6c3e240258ba6)) (q (w 0x1294025803505d2 0xc04887a300a2 0x1c002807f0102 0x16741604003915a) (w 0x2642c0800d0932 0x16ec3ae85871c76 0x15d4004826704de 0x15c5d184e9065a))))) (q (q (q (q (w 0x2c6c4b6400d8086 0x1aec2c48667126a 0x13a44dd8beb0d72 0x1a6a013c32d0cc2) (w 0x9c00687a3094a 0xa8c236825f0012 0x1dc45b886b000a 0x2af40ef400d800e)) (q (w 0x114404485bb04ba 0x4133826f0eba 0x15d4004800700ee 0xa545b7809a8053) (w 0xb6017805d08e2 0x2c340b480a11ac5 0x41e78a530a66 0xaec01e802d0aea))) (q (q (w 0xdc174811f005e 0x11440038031006a 0x9dc12e85ba805b 0x1144016839f03be) (w 0x1dc029805f0eba 0xd405a85750012 0x7a4003802f0062 0xd405a81b90052)) (q (w 0x343e280310342 0x22b40038009005e 0x17ca006c0030f06 0xa60ff87450cda) (w 0xa406b806100d1 0x9c134834f04d6 0x194435832d02e2 0x2f9416040279106)))) (q (q (q (w 0x26422684cb0116 0x47c2ba812d02fe 0x1842f94029800e 0x220c032886b0f46) (w 0xa43ae402d8f06 0xa6004826704de 0x17ca018c1630011 0x6e44de868d0cd6)) (q (w 0xa4018831b16ba 0x158401387c5005a 0x24017800d1106 0x22dc151846d04be) (w 0x1e0c456800700ee 0x9400288c90006 0x232404b88ca8007 0xe001800d804a))) (q (q (w 0x219a013c2e9008d 0x1c03b82710056 0x171421f83a08053 0x18e463f8aa5002e) (w 0xcb430940178aea 0x1d7422985bd0b0e 0x15d431c826704de 0x1e0c2f98663120e)) (q (w 0x243068029003a 0xb66ab8aca8057 0xbcc0d08149154a 0xcb4015834b12d6) (w 0x15842ba86390002 0x1a2c03b88b71106 0x17cc33586bb0cd2 0x1834014801d0f06))))))))) (q (q (q (q (q (w 0x9a015c009000e 0x5c3ae8049030e 0x2403b826704de 0xb200bc007023e) (w 0x84c02480670292 0x25ac0dc81a1016a 0xac3e28017137a 0x17cc2b086690d16)) (q (w 0xa401087831106 0x232431c8575003a 0x43068025116e 0xc0038077005e) (w 0x142eb800d0012 0xc01180068007 0x77c0358abc8007 0x8aa002c05505d2))) (q (q (w 0x118c447801b0abe 0x4364897302b2 0x3c3b3800900ee 0x3600182b7000e) (w 0x24d410a85d108f9 0x138c00085b30e86 0xc15b8007001e 0x3c000800d003e)) (q (w 0xf04230400d8006 0xc0078001001a 0xcec43b400d800e 0x157c03f84ef0076) (w 0x56423181d70036 0x1dc00086c912e6 0x340038003001e 0xc646aa400d8012)))) (q (q (q (w 0x3c00087770036 0x3c00683c10006 0xf04007400d8006 0x1c00084610006) (w 0xc00a400d801a 0x4001800d078e 0x6a007c00d1572 0xc000800f0022)) (q (w 0x2b441f48744801f 0x3400180011112 0x3c001800b065a 0x214000895c8017) (w 0x2eac4524011800e 0x2f3200ac007010a 0x1c04282731756 0x440018015001a))) (q (q (w 0x62005c00f0016 0x1415e400d8006 0x1dc0178001009a 0x1600380850012) (w 0x4444810f0019 0x1d843f8400d8006 0x3e48384e1159a 0x31c4033803f0fdd)) (q (w 0x5631c8021000e 0x1d401a80490095 0x3c4458185002a 0x1af449a82690d8e) (w 0x177c39887270e5e 0x223c00680810f32 0x1dc44680090abe 0x2c3dc810b00fe))))) (q (q (q (q (w 0x6c55180070002 0x1c000847d0eee 0x3e00687df0ece 0xe640f8805f06f9) (w 0x32d42dd81a104ce 0x18442e185ef0b0e 0x5600480010c12 0xbcc02186410f31)) (q (w 0x148424c842d002a 0x215444784e113ea 0x1c9c48387310d1e 0xc2ef872f126a) (w 0x1dc000888d0abe 0x1a5a00ac009000e 0x1b1c37084d300b2 0x1e6401085870732))) (q (q (w 0x1bc31c827110ce 0x1b2448880151116 0x21546748877111e 0x1af41348727120e) (w 0x177c398866d0036 0x224c03b888d0abe 0x1c00680010006 0x1f7c0098009001e)) (q (w 0x263c48e4003801a 0x222c23884e100da 0x18ec075811b022a 0x1ee42f1800519ba) (w 0xa8c00082970022 0xc042800d0016 0x683c1000e 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h56 h58 h64 h74 h108 h114 h116 h120 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2610326 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4016,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1029,(R u101 Z1937 101),Z3204⟩,⟨⟨Z187,Z4109,Z187,Z187⟩,(R Z1229 u96 96),(R (R Z2221 u108 108) u123 123),Z3500⟩,⟨Z532,(R u32 Z1514 32),Z2417,Z3758⟩,⟨Z807,Z1760,(R u114 Z2796 114),Z3935⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4036,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1069 85),(R u101 Z1995 101),(R Z3259 u123 123)⟩,⟨⟨Z344,Z4130,Z344,Z344⟩,(R Z1336 u122 122),Z2340,Z3566⟩,⟨Z558,(R u32 Z1557 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3825⟩,⟨Z883,Z1801,Z2850,Z3956⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4055,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,Z2046,Z3318⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4158,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R Z1393 u123 123),Z2370,Z3632⟩,⟨Z647,Z1598,Z2601,Z3883⟩,⟨Z954,(R Z1843 u44 44),(R u120 (R Z2911 u116 116) 120),Z3975⟩⟩,⟨⟨⟨Z159,Z4089,Z159,Z159⟩,(R u85 Z1170 85),(R u121 Z2109 121),Z3427⟩,⟨(R u74 Z503 74),(R u21 Z1455 21),Z2388,Z3689⟩,⟨(R u74 Z709 74),(R u101 (R u65 Z1703 65) 101),Z2657,Z3917⟩,⟨Z988,(R u101 Z1892 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1039 u116 116),(R u101 Z1941 101),(R Z3209 u122 122)⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,(R u121 Z1277 121),(R u101 Z2304 101),Z3510⟩,⟨Z543,Z1532,Z2424,Z3763⟩,⟨Z814,Z1773,Z2823,Z3940⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u101 Z2000 101),Z3291⟩,⟨⟨(R Z378 u16 16),Z4135,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2344,Z3575⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1561 32),Z2485,Z3860⟩,⟨Z920,Z1812,(R u120 Z2888 120),Z3961⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4060,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1132 21),Z2050,Z3323⟩,⟨⟨(R u74 Z488 74),Z4165,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1428,Z2374,Z3649⟩,⟨(R Z670 u69 69),(R Z1603 u96 96),(R (R Z2616 u49 49) u59 59),Z3896⟩,⟨Z967,Z1851,(R u121 Z2942 121),Z3980⟩⟩,⟨⟨⟨Z172,Z4094,Z172,Z172⟩,(R u32 Z1187 32),(R u74 Z2161 74),Z3436⟩,⟨(R u74 Z507 74),(R u85 Z1482 85),Z2392,Z3710⟩,⟨(R Z748 u16 16),Z1725,(R u101 (R u85 Z2736 85) 101),Z3921⟩,⟨(R Z1010 u28 28),(R u101 Z1898 101),(R (R (R Z3104 u108 108) u116 116) u122 122),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z294 u69 69),Z4119,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1309 u10 10) u25 25) u28 28),(R u101 Z2313 101),Z3517⟩,⟨Z547,Z1544,Z2428,Z3789⟩,⟨(R Z829 u96 96),Z1787,(R Z2830 u56 56),Z3944⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4045,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1103 85),Z2022,Z3296⟩,⟨⟨Z402,Z4140,Z402,Z402⟩,Z1369,Z2356,Z3602⟩,⟨Z596,Z1569,(R u114 Z2573 114),Z3864⟩,⟨(R u114 Z925 114),Z1818,(R u120 Z2899 120),Z3965⟩⟩,⟨⟨⟨Z139,Z4079,Z139,Z139⟩,(R u21 Z1144 21),(R u120 Z2056 120),Z3331⟩,⟨(R u74 Z495 74),Z1435,Z2378,Z3658⟩,⟨(R (R Z694 u10 10) u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2636,Z3901⟩,⟨Z971,(R (R Z1868 u108 108) u116 116),(R u58 (R u57 Z2947 57) 58),Z3984⟩⟩,⟨⟨⟨Z176,Z4100,Z176,Z176⟩,(R Z1205 u56 56),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3447⟩,⟨Z516,Z1496,Z2408,Z3721⟩,⟨Z771,(R u114 Z1750 114),Z2753,Z3926⟩,⟨(R Z1015 u28 28),(R u37 Z1907 37),(R u121 Z3143 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4031,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1064 85),(R u101 Z1985 101),Z3240⟩,⟨⟨Z332,Z4124,Z332,Z332⟩,Z1325,Z2329,Z3525⟩,⟨Z554,(R Z1550 u96 96),Z2437,Z3820⟩,⟨(R u85 (R u65 Z862 65) 85),Z1797,(R u120 Z2840 120),Z3950⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4051,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),Z2042,(R u120 Z3304 120)⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,(R Z1389 u123 123),Z2365,Z3616⟩,⟨Z618,Z1592,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3875⟩,⟨Z936,Z1837,(R u120 (R Z2907 u116 116) 120),Z3970⟩⟩,⟨⟨⟨Z152,Z4083,Z152,Z152⟩,(R u85 Z1166 85),(R u121 Z2096 121),Z3339⟩,⟨(R u74 Z499 74),(R Z1442 u96 96),Z2383,Z3665⟩,⟨(R u74 Z702 74),(R u37 (R u1 Z1666 1) 37),(R (R Z2644 u116 116) u123 123),Z3908⟩,⟨Z982,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2953 57) 58),Z3991⟩⟩,⟨⟨⟨Z182,Z4104,Z182,Z182⟩,Z1220,Z2209,Z3454⟩,⟨Z520,(R u32 Z1504 32),Z2413,Z3747⟩,⟨Z775,(R u114 Z1755 114),(R u120 (R u114 Z2792 114) 120),Z3930⟩,⟨Z1021,(R u101 Z1932 101),Z3158,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4017,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1036,(R u101 Z1938 101),(R Z3205 u122 122)⟩,⟨⟨Z188,Z4111,Z188,Z188⟩,(R u121 Z1265 121),(R Z2222 u123 123),Z3501⟩,⟨Z538,(R u32 Z1515 32),Z2418,Z3759⟩,⟨Z808,Z1765,(R u114 Z2797 114),Z3937⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1073 85),(R u101 Z1996 101),(R Z3260 u123 123)⟩,⟨⟨Z346,Z4131,Z346,Z346⟩,Z1341,Z2341,Z3570⟩,⟨Z559,(R u32 Z1558 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3830⟩,⟨Z894,Z1808,Z2851,Z3958⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u120 Z2047 120),Z3319⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4159,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1422,Z2371,Z3635⟩,⟨Z648,Z1599,Z2604,Z3885⟩,⟨Z956,(R Z1844 u44 44),(R u121 Z2939 121),Z3976⟩⟩,⟨⟨⟨Z160,Z4090,Z160,Z160⟩,(R u85 Z1171 85),Z2112,Z3432⟩,⟨(R u74 Z504 74),(R u85 Z1475 85),Z2389,Z3694⟩,⟨Z721,(R u101 (R u65 Z1704 65) 101),Z2667,Z3918⟩,⟨Z989,(R u101 Z1894 101),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4022,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1040 u116 116),Z1957,(R Z3210 u122 122)⟩,⟨⟨Z288,Z4115,Z288,Z288⟩,(R u121 Z1280 121),(R u101 Z2307 101),Z3512⟩,⟨Z544,Z1533,Z2425,Z3764⟩,⟨Z816,Z1774,Z2824,Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),Z2009,(R u120 Z3292 120)⟩,⟨⟨Z388,Z4136,Z388,Z388⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2345,Z3577⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R u32 Z1562 32),(R Z2486 u108 108),Z3861⟩,⟨(R u114 Z922 114),Z1813,(R u120 Z2889 120),Z3962⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),(R u120 Z2051 120),Z3325⟩,⟨⟨(R u74 Z489 74),Z4166,(R u74 Z489 74),(R u74 Z489 74)⟩,Z1429,Z2375,Z3652⟩,⟨Z671,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z2618 u49 49) u59 59),Z3897⟩,⟨Z968,(R (R Z1865 u108 108) u116 116),(R u121 Z2943 121),Z3981⟩⟩,⟨⟨⟨Z173,Z4097,Z173,Z173⟩,(R u32 Z1193 32),(R (R Z2164 u108 108) u122 122),Z3437⟩,⟨Z512,(R u85 Z1487 85),Z2394,Z3715⟩,⟨Z759,Z1727,(R u101 (R u85 Z2742 85) 101),Z3922⟩,⟨(R Z1011 u28 28),(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4121,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1316,(R u101 Z2316 101),Z3521⟩,⟨Z548,Z1545,Z2430,Z3792⟩,⟨Z830,Z1788,(R u120 Z2837 120),Z3945⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4047,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1104 85),Z2029,(R u120 Z3298 120)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,Z1372,Z2358,Z3613⟩,⟨(R u74 Z603 74),Z1571,(R u114 Z2577 114),Z3866⟩,⟨(R u114 Z927 114),Z1824,(R u120 Z2900 120),Z3967⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,(R u85 Z1156 85),(R u120 Z2057 120),Z3333⟩,⟨(R u74 Z496 74),Z1436,Z2379,Z3660⟩,⟨(R (R Z697 u10 10) u16 16),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2639,Z3902⟩,⟨Z972,(R (R Z1869 u108 108) u116 116),(R u58 (R u57 Z2949 57) 58),Z3985⟩⟩,⟨⟨⟨Z177,Z4101,Z177,Z177⟩,Z1214,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3449⟩,⟨Z517,Z1500,Z2409,Z3722⟩,⟨Z772,Z1751,(R (R Z2776 u50 50) u56 56),Z3927⟩,⟨Z1016,(R u37 Z1908 37),(R u121 Z3144 121),Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,Z4032,Z35,Z35⟩,(R u85 Z1065 85),(R u101 Z1986 101),Z3247⟩,⟨⟨Z334,Z4126,Z334,Z334⟩,(R u74 Z1326 74),Z2330,Z3545⟩,⟨Z555,Z1553,(R (R Z2456 u44 44) u64 64),Z3821⟩,⟨(R u85 (R u65 Z868 65) 85),Z1798,(R u120 Z2841 120),Z3951⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4052,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u120 Z2043 120),(R u120 Z3307 120)⟩,⟨⟨(R u1 Z417 1),Z4153,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1390 u123 123),Z2366,Z3618⟩,⟨(R Z643 u5 5),Z1595,(R (R u114 Z2592 114) u122 122),Z3878⟩,⟨Z943,(R Z1839 u44 44),(R u120 (R Z2908 u116 116) 120),Z3971⟩⟩,⟨⟨⟨Z155,Z4084,Z155,Z155⟩,(R u85 Z1167 85),(R u121 Z2100 121),Z3341⟩,⟨(R u74 Z500 74),(R Z1445 u96 96),Z2385,Z3666⟩,⟨(R u74 Z703 74),(R u37 (R u1 Z1672 1) 37),(R (R Z2645 u116 116) u123 123),Z3909⟩,⟨Z983,(R u101 Z1889 101),(R u58 (R u57 Z2956 57) 58),Z3992⟩⟩,⟨⟨⟨Z183,Z4105,Z183,Z183⟩,(R u120 Z1221 120),(R (R Z2217 u108 108) u123 123),Z3458⟩,⟨Z521,(R u32 Z1511 32),Z2414,Z3749⟩,⟨Z776,Z1756,(R u120 Z2793 120),Z3931⟩,⟨Z1023,(R u101 Z1933 101),(R (R Z3182 u61 61) u64 64),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4018,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1037 u116 116),(R u101 Z1939 101),(R Z3206 u122 122)⟩,⟨⟨Z284,Z4112,Z284,Z284⟩,(R u121 Z1268 121),Z2276,Z3505⟩,⟨Z541,(R u32 Z1516 32),Z2420,Z3760⟩,⟨Z810,Z1770,(R u114 Z2798 114),Z3938⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4038,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),(R Z3262 u123 123)⟩,⟨⟨(R Z349 u69 69),Z4132,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1358,Z2342,Z3572⟩,⟨Z565,(R u32 Z1559 32),(R Z2482 u108 108),Z3854⟩,⟨Z895,Z1809,Z2858,Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),Z2048,Z3321⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1423,Z2372,Z3641⟩,⟨Z660,(R Z1600 u96 96),Z2613,Z3886⟩,⟨Z957,Z1845,(R u121 Z2940 121),Z3978⟩⟩,⟨⟨⟨Z161,Z4092,Z161,Z161⟩,Z1180,Z2117,Z3433⟩,⟨(R u74 Z505 74),(R u85 Z1478 85),Z2390,Z3707⟩,⟨Z724,Z1712,(R u37 (R u21 Z2710 21) 37),Z3919⟩,⟨Z996,(R u101 Z1895 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1041 u116 116),Z1958,Z3211⟩,⟨⟨Z291,Z4117,Z291,Z291⟩,Z1282,(R u101 Z2310 101),Z3514⟩,⟨Z545,Z1536,Z2426,Z3784⟩,⟨Z821,Z1782,Z2826,Z3942⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),Z2011,Z3293⟩,⟨⟨Z400,Z4138,Z400,Z400⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2349,Z3578⟩,⟨(R u74 Z592 74),(R u32 Z1563 32),(R Z2487 u108 108),Z3862⟩,⟨Z923,Z1814,(R u120 Z2893 120),Z3963⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),(R u120 Z2053 120),Z3327⟩,⟨⟨(R u74 Z491 74),Z4167,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1430,Z2376,Z3654⟩,⟨(R (R Z692 u10 10) u16 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2619 u59 59),Z3898⟩,⟨Z969,(R Z1866 u108 108),(R u121 Z2944 121),Z3982⟩⟩,⟨⟨⟨Z174,Z4098,Z174,Z174⟩,(R u32 Z1196 32),Z2170,Z3439⟩,⟨Z513,(R u85 Z1488 85),Z2399,Z3716⟩,⟨Z760,(R Z1737 u50 50),(R u101 (R u85 Z2745 85) 101),Z3923⟩,⟨(R Z1013 u28 28),Z1905,(R u121 Z3137 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),(R u37 Z1970 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,(R u74 Z1317 74),(R u101 Z2320 101),Z3522⟩,⟨Z550,Z1546,Z2432,Z3810⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,(R u120 Z2838 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),(R Z2034 u56 56),(R u120 Z3301 120)⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,Z1375,Z2361,Z3614⟩,⟨(R u74 Z605 74),Z1572,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3868⟩,⟨(R u114 Z929 114),Z1825,(R u120 Z2901 120),Z3968⟩⟩,⟨⟨⟨Z149,Z4081,Z149,Z149⟩,(R u85 Z1157 85),Z2059,Z3335⟩,⟨(R u74 Z497 74),Z1440,Z2381,Z3661⟩,⟨(R u74 Z698 74),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2641 u116 116) u123 123),Z3906⟩,⟨Z979,(R (R Z1870 u108 108) u116 116),(R u58 (R u57 Z2950 57) 58),Z3986⟩⟩,⟨⟨⟨Z180,Z4102,Z180,Z180⟩,(R u120 Z1215 120),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3451⟩,⟨Z518,(R u32 Z1501 32),Z2411,Z3724⟩,⟨Z773,(R u114 Z1752 114),(R u120 (R u114 Z2790 114) 120),Z3928⟩,⟨Z1017,(R u37 Z1909 37),(R u121 Z3150 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4033,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1066 85),(R u101 Z1987 101),Z3257⟩,⟨⟨Z335,Z4127,Z335,Z335⟩,(R u74 Z1328 74),Z2332,Z3546⟩,⟨Z556,(R u32 Z1554 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3823⟩,⟨(R u85 (R u65 Z873 65) 85),Z1799,(R u120 Z2842 120),Z3952⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4053,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),Z2044,(R Z3313 u96 96)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4156,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R Z1391 u123 123),Z2367,Z3619⟩,⟨(R Z644 u5 5),Z1596,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3880⟩,⟨Z945,(R Z1840 u44 44),(R u120 Z2909 120),Z3972⟩⟩,⟨⟨⟨Z156,Z4085,Z156,Z156⟩,(R u85 Z1168 85),(R u121 Z2102 121),Z3359⟩,⟨(R u74 Z501 74),(R Z1446 u96 96),Z2386,Z3668⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),Z2655,Z3915⟩,⟨Z984,(R u101 Z1890 101),Z3052,Z3993⟩⟩,⟨⟨⟨Z184,Z4107,Z184,Z184⟩,(R u120 Z1224 120),(R (R Z2219 u108 108) u123 123),Z3465⟩,⟨Z522,(R u32 Z1512 32),Z2415,Z3752⟩,⟨Z804,(R u114 Z1757 114),(R u120 Z2794 120),Z3933⟩,⟨Z1026,(R u101 Z1934 101),Z3198,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1038 u116 116),(R u101 Z1940 101),(R Z3207 u122 122)⟩,⟨⟨Z286,Z4113,Z286,Z286⟩,(R u121 Z1274 121),(R u37 Z2285 37),Z3508⟩,⟨Z542,Z1525,Z2421,Z3762⟩,⟨Z812,Z1771,Z2806,Z3939⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4039,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1076,(R u101 Z1998 101),(R Z3263 u123 123)⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,(R (R Z1362 u25 25) u28 28),Z2343,Z3574⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R u32 Z1560 32),(R Z2484 u108 108),Z3858⟩,⟨Z897,Z1811,(R u120 Z2887 120),Z3960⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1131 21),(R u120 Z2049 120),Z3322⟩,⟨⟨(R u74 Z486 74),Z4161,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1424,Z2373,Z3645⟩,⟨(R Z669 u69 69),(R Z1601 u96 96),(R (R Z2615 u49 49) u59 59),Z3895⟩,⟨Z959,Z1848,(R u121 Z2941 121),Z3979⟩⟩,⟨⟨⟨Z163,Z4093,Z163,Z163⟩,Z1182,(R (R (R Z2139 u10 10) u41 41) u44 44),Z3434⟩,⟨(R u74 Z506 74),(R u85 Z1481 85),Z2391,Z3708⟩,⟨(R Z747 u16 16),Z1723,(R u37 (R u21 Z2716 21) 37),Z3920⟩,⟨Z999,(R u101 Z1896 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1049 21),(R u37 Z1959 37),Z3231⟩,⟨⟨Z293,Z4118,Z293,Z293⟩,Z1288,(R u101 Z2311 101),Z3515⟩,⟨Z546,Z1543,Z2427,Z3787⟩,⟨(R Z827 u96 96),Z1785,(R Z2829 u56 56),Z3943⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1081 21),Z2016,(R u120 Z3295 120)⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R (R Z1366 u28 28) u59 59),Z2354,Z3579⟩,⟨(R u74 Z594 74),Z1566,(R u121 (R u114 Z2516 114) 121),Z3863⟩,⟨(R u114 Z924 114),Z1817,(R u120 Z2894 120),Z3964⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),(R u120 Z2054 120),Z3328⟩,⟨(R u74 Z492 74),Z1434,Z2377,Z3656⟩,⟨(R (R Z693 u10 10) u16 16),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R Z2620 u49 49) u59 59),Z3900⟩,⟨Z970,(R Z1867 u116 116),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨Z175,Z4099,Z175,Z175⟩,(R u32 Z1199 32),Z2188,Z3445⟩,⟨Z515,(R u85 Z1493 85),Z2401,Z3719⟩,⟨Z766,Z1749,(R u101 (R u85 Z2746 85) 101),Z3924⟩,⟨(R Z1014 u28 28),(R u37 Z1906 37),(R u121 Z3138 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u37 Z1972 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z331,Z4123,Z331,Z331⟩,Z1319,Z2325,Z3524⟩,⟨Z551,(R Z1547 u96 96),Z2435,Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,(R u120 Z2839 120),Z3949⟩⟩,⟨⟨⟨Z88,Z4049,Z88,Z88⟩,(R u85 Z1107 85),(R Z2035 u56 56),Z3302⟩,⟨⟨Z405,Z4151,Z405,Z405⟩,Z1384,Z2362,Z3615⟩,⟨(R Z616 u108 108),Z1591,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3874⟩,⟨Z930,Z1828,(R u120 (R Z2906 u116 116) 120),Z3969⟩⟩,⟨⟨⟨Z150,Z4082,Z150,Z150⟩,(R u85 Z1159 85),(R u121 Z2093 121),Z3337⟩,⟨(R u74 Z498 74),(R Z1441 u96 96),Z2382,Z3663⟩,⟨Z701,Z1659,(R (R Z2642 u116 116) u123 123),Z3907⟩,⟨Z980,(R u37 Z1873 37),(R u58 (R u57 Z2952 57) 58),Z3990⟩⟩,⟨⟨⟨Z181,Z4103,Z181,Z181⟩,(R u120 Z1218 120),(R (R Z2195 u44 44) u59 59),Z3452⟩,⟨Z519,(R u32 Z1503 32),Z2412,Z3746⟩,⟨Z774,(R u114 Z1754 114),(R u120 (R u114 Z2791 114) 120),Z3929⟩,⟨Z1020,(R u37 Z1910 37),Z3155,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u101 Z1988 101),(R Z3258 u123 123)⟩,⟨⟨Z343,Z4128,Z343,Z343⟩,(R u74 Z1331 74),Z2333,Z3564⟩,⟨Z557,(R u32 Z1556 32),(R (R Z2459 u16 16) u64 64),Z3824⟩,⟨(R u85 (R u65 Z875 65) 85),Z1800,Z2849,Z3954⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u120 Z2045 120),Z3317⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4157,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R Z1392 u123 123),Z2369,Z3620⟩,⟨Z645,Z1597,Z2594,Z3881⟩,⟨Z946,(R Z1842 u44 44),(R u120 (R Z2910 u116 116) 120),Z3974⟩⟩,⟨⟨⟨Z158,Z4086,Z158,Z158⟩,(R u85 Z1169 85),(R u121 Z2106 121),Z3399⟩,⟨(R u74 Z502 74),(R u21 Z1449 21),Z2387,Z3670⟩,⟨(R u74 Z708 74),(R u101 (R u65 Z1698 65) 101),Z2656,Z3916⟩,⟨Z985,(R u101 Z1891 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3994⟩⟩,⟨⟨⟨Z185,Z4108,Z185,Z185⟩,(R u120 Z1227 120),(R (R Z2220 u108 108) u123 123),Z3467⟩,⟨Z531,(R u32 Z1513 32),Z2416,Z3756⟩,⟨Z805,(R u114 Z1758 114),(R u120 Z2795 120),Z3934⟩,⟨Z1027,(R u101 Z1936 101),Z3200,Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

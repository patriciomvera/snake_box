import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2600730 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116561118134336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 16040730831) (lf 3326211)) (node (lf 7379454313395251101828) (lf 8781505959783715618958) (lf 1108007568553853078) (lf 3522881)) (node (lf 47832446984211) (lf 35738222026805) (lf 135255904026790) (lf 3408255)) (node (lf 122606218076311) (lf 13490495621) (lf 8892402629997261095088) (lf 136350046027806))) (node (node (node (lf 4630814725) (lf 1925187) (lf 4630814725) (lf 4630814725)) (lf 6715398561535624495238) (lf 62128917192777) (lf 3408153)) (node (lf 113809185431687) (lf 132503030849705) (lf 68725987057693) (lf 3260747)) (node (lf 100615985488007) (lf 35738356211759) (lf 16175145161) (lf 116557896908816)) (node (lf 18143888220177) (lf 13893165191) (lf 696373) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 14227955796) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 132506252353737) (lf 3375401)) (node (lf 7674638256168252833928) (lf 12550840499) (lf 123710025195735) (lf 3318163)) (node (lf 87971199107208) (lf 860289795624386718) (lf 1958123) (lf 117657945423896)) (node (lf 106113677910169) (lf 1044949476249747652) (lf 2072701) (lf 13087604776))) (node (node (node (lf 40134926082057) (lf 16643981419) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 14295908548) (lf 3506485)) (node (lf 29139004465157) (lf 170428463505446) (lf 140752589668560) (lf 3441009)) (node (lf 981886983952621714) (lf 140750441808032) (lf 13503521126143666798638) (lf 123155772080156)) (node (lf 319523) (lf 6241755205) (lf 141304224686305) (lf 12080472116)))) (node (node (node (node (lf 1597573) (lf 15772155968) (lf 1597573) (lf 1597573)) (lf 10846892702916925472774) (lf 13893165199) (lf 3547567)) (node (lf 86321394720901) (lf 35737416622097) (lf 1558297154291458074) (lf 3342661)) (node (lf 84022336846697872777953286) (lf 35738221977645) (lf 1908841) (lf 3539327)) (node (lf 8191210140627843104910) (lf 7822338331541218279556) (lf 2056439) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 16643981379) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929636) (lf 101553901283135817486237712) (lf 3522841)) (node (lf 113810124955783) (lf 106114751766697) (lf 6510338139) (lf 3178833)) (node (lf 7896026205551422750854) (lf 4362592287) (lf 15638012073) (lf 136349106503696)) (node (lf 53328528777233) (lf 40136939708425) (lf 2023639) (lf 1335403))) (node (node (node (lf 13356032135) (lf 138552693194836) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 8855378520966094717072) (lf 3506473)) (node (lf 14161240211) (lf 12550824083) (lf 123710025097375) (lf 3473761)) (node (lf 10738671752) (lf 11806208975238779502624) (lf 13429788191944845393964) (lf 131951596797976)) (node (lf 123708011454623) (lf 1044949476249731208) (lf 140754468946156) (lf 123156577386536))) (node (node (node (lf 92919001325703) (lf 136355548954736) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 1745092) (lf 3424567)) (node (lf 83418980840616371454885892) (lf 1396149973036613654) (lf 1153045214564843680) (lf 3539313)) (node (lf 33537319477269) (lf 1614019) (lf 16040714415) (lf 10940039198)) (node (lf 1351717) (lf 14027432077) (lf 141303956250817) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 13422362691) (lf 1335443) (lf 1335443)) (lf 11745435815) (lf 1712209) (lf 3457297)) (node (lf 95118293049477) (lf 62126769446957) (lf 53332555817045) (lf 3375433)) (node (lf 87421443301511) (lf 33538661785629) (lf 66527500509225) (lf 10939924496)) (node (lf 35736342749213) (lf 12027628456416746422278) (lf 2056371) (lf 12886237248))) (node (node (node (lf 1543577607) (lf 116561655005256) (lf 1543577607) (lf 1543577607)) (lf 92919941079177) (lf 132506252353743) (lf 3244321)) (node (lf 18143082831881) (lf 132504104607917) (lf 53332690001951) (lf 3424599)) (node (lf 18143619768329) (lf 106115691405495) (lf 16712016073) (lf 92369177608216)) (node (lf 53330676293657) (lf 57729796874249) (lf 25233924200) (lf 16643981347))) (node (node (node (lf 40133852209159) (lf 136353804124246) (lf 40133852209159) (lf 40133852209159)) (lf 4094009381) (lf 14698602707) (lf 3260715)) (node (lf 46730922074131) (lf 12148162724) (lf 1008928926708908190) (lf 3228009)) (node (lf 10404369013426366930962) (lf 1441187619047604256) (lf 139104396091597) (lf 10940022812)) (node (lf 106113677893777) (lf 1695949) (lf 7449862207) (lf 100067638165556))) (node (node (lf 110510650499205) (lf 11879702671) (lf 188022797295638) (lf 3391803)) (node (lf 47830433718291) (lf 1107986125593821334) (lf 15637979301) (lf 3449251)) (node (lf 10738704538) (lf 46734412161093) (lf 62129856716849) (lf 105563719991326)) (node (lf 10773132750418740527108) (lf 1695823) (lf 1157561459784024256) (lf 116560447045686)))) (node (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 100617059360903) (lf 53331750412305) (lf 3178773)) (node (lf 918828891648401540) (lf 62126769446929) (lf 68725987057749) (lf 3490121)) (node (lf 118207768879239) (lf 95509714816837451367415836) (lf 2040041) (lf 105562780467216)) (node (lf 53328528793625) (lf 14430052551) (lf 991317) (lf 13423108168))) (node (node (node (lf 4765048839) (lf 131954818023496) (lf 4765048839) (lf 4765048839)) (lf 1044928033423917192) (lf 114912724066449) (lf 3211559)) (node (lf 6493974569610265067656) (lf 132504104607889) (lf 6376087639) (lf 3391835)) (node (lf 1261021641035644936) (lf 106115691307167) (lf 132506789159081) (lf 10201096216)) (node (lf 88521357631633) (lf 12101532530700077023240) (lf 16712122600) (lf 98967321215016))) (node (node (node (lf 40134925950981) (lf 131956428636256) (lf 40134925950981) (lf 40134925950981)) (lf 11611185293) (lf 1744981) (lf 3244337)) (node (lf 46731190542357) (lf 1482916) (lf 1585320401457348640) (lf 3285391)) (node (lf 120407060603027) (lf 106115624206496) (lf 139104127393965) (lf 105563585773596)) (node (lf 123708011454617) (lf 1794255) (lf 210014103650366) (lf 109963242962996))) (node (node (lf 92919001391241) (lf 16040452263) (lf 1108007568553951430) (lf 3408193)) (node (lf 30238247673863) (lf 4094124059) (lf 15570862244) (lf 3219847)) (node (lf 34636831121431) (lf 117111747322053) (lf 13577312605488242360368) (lf 116558836432926)) (node (lf 12148088997) (lf 5302181903) (lf 3227907) (lf 136351656640566))))) (node (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 14027448463) (lf 3350935)) (node (lf 7379454317793767399558) (lf 1450033) (lf 9076798001593970114710) (lf 3547567)) (node (lf 30238650327047) (lf 35738222026781) (lf 130857454583974) (lf 3441023)) (node (lf 7010483411371519295630) (lf 14295867589) (lf 9445818464107209818288) (lf 11274616867))) (node (node (node (lf 9463472261) (lf 1597547) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 53331750363153) (lf 3424537)) (node (lf 96217938927759) (lf 106114751783057) (lf 105181121531399715726917660) (lf 3293515)) (node (lf 118208171532423) (lf 35738356211743) (lf 16175145129) (lf 117657408552976)) (node (lf 35736342732825) (lf 14430036103) (lf 2040055) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 15772319828) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 123709085524113) (lf 3408169)) (node (lf 1543675923) (lf 12148170899) (lf 123710025195679) (lf 3375457)) (node (lf 10738671766) (lf 1581121) (lf 2056427) (lf 123155503644696)) (node (lf 123705863954585) (lf 8560226109437932765320) (lf 68726792364093) (lf 109962437656616))) (node (node (node (lf 84122371432583) (lf 16644923512) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 1745106) (lf 3522869)) (node (lf 46731190509573) (lf 170428463505430) (lf 123709957996704) (lf 3457393)) (node (lf 1286173) (lf 1597507) (lf 16175194319) (lf 131951865233436)) (node (lf 1351843) (lf 7315628109) (lf 141304224686273) (lf 131953475846196)))) (node (node (node (node (lf 1204359) (lf 131954281152576) (lf 1204359) (lf 1204359)) (lf 10846928735012479320070) (lf 16040845519) (lf 3383707)) (node (lf 95117487743109) (lf 62126769446959) (lf 14967070875) (lf 3227975)) (node (lf 87421443301523) (lf 35738221977629) (lf 66528037642313) (lf 85771570872336)) (node (lf 8191210140627843072142) (lf 1630279) (lf 2023635) (lf 12214255651))) (node (node (node (lf 13221601413) (lf 16644595832) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 123709085573321) (lf 3277083)) (node (lf 113811198828687) (lf 97318390276241) (lf 53332690034719) (lf 3391829)) (node (lf 1253401) (lf 4228341815) (lf 16712081641) (lf 86871619387416)) (node (lf 53330676293661) (lf 57729796874311) (lf 2023607) (lf 1925283))) (node (node (node (lf 7305658333200028598407) (lf 123159664394326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 14430150867) (lf 3522857)) (node (lf 945853788618670227) (lf 1482805) (lf 122610245099679) (lf 3490145)) (node (lf 1269787) (lf 1441187619047702576) (lf 16980517101) (lf 136349643374616)) (node (lf 88521223381137) (lf 745549) (lf 17181942010) (lf 131952670539816))) (node (node (node (lf 110511187370119) (lf 138555109113976) (lf 110511187370119) (lf 110511187370119)) (lf 91277957943850287122137102) (lf 1761367) (lf 3473719)) (node (lf 1237015) (lf 855784546461073558) (lf 140752589553824) (lf 3252619)) (node (lf 51129505521685) (lf 1630403) (lf 1080995317913600174) (lf 92369580261406)) (node (lf 29140078370853) (lf 15906480325) (lf 141303956119745) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (lf 100616656707719) (lf 53331750412361) (lf 3522833)) (node (lf 112710479093893) (lf 35737416572945) (lf 68725987057755) (lf 3408201)) (node (lf 100615985504407) (lf 68723570810925) (lf 1621361844068098088) (lf 92368640737296)) (node (lf 53328528793629) (lf 12027664488512300269574) (lf 1728691) (lf 1335363))) (node (node (node (lf 2617319431) (lf 117661166649416) (lf 2617319431) (lf 2617319431)) (lf 792726454291169416) (lf 123709085573265) (lf 3178789)) (node (lf 26939175854089) (lf 106114751733905) (lf 6510338127) (lf 3473751)) (node (lf 18143619751945) (lf 106115691405471) (lf 16712016041) (lf 98966247473176)) (node (lf 53330676293649) (lf 12101532530700077023300) (lf 140754200477928) (lf 16644333688))) (node (node (node (lf 40134925950983) (lf 138552827412566) (lf 40134925950983) (lf 40134925950983)) (lf 7315365933) (lf 14430134419) (lf 3309867)) (node (lf 46731190509587) (lf 1482930) (lf 1004422578034032798) (lf 3342697)) (node (lf 87421711769747) (lf 1441187618913386528) (lf 139104396091565) (lf 92369446043676)) (node (lf 123708011454621) (lf 1679555) (lf 25636487262) (lf 105565196386356))) (node (node (lf 92919001325701) (lf 16040468655) (lf 188022327394326) (lf 3277117)) (node (lf 17044108140551) (lf 1107989974220062870) (lf 15906414757) (lf 3473785)) (node (lf 10537353356) (lf 46734143692805) (lf 13577312605488510992464) (lf 10603749406)) (node (lf 95119098552453) (lf 5436465223) (lf 3162371) (lf 123157516910646)))) (node (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (lf 12282355879) (lf 53331750395977) (lf 3277077)) (node (lf 918828892453707908) (lf 91880723694654925561987088) (lf 53332555767837) (lf 3539273)) (node (lf 118209782161559) (lf 1564735) (lf 1908937) (lf 9664225296)) (node (lf 35736342749201) (lf 13490512007) (lf 991285) (lf 14227767331))) (node (node (node (lf 9597689991) (lf 136352864600136) (lf 9597689991) (lf 9597689991)) (lf 1044931881915957384) (lf 132506252353741) (lf 3227943)) (node (lf 7674566190327676371080) (lf 8855301943827497320616) (lf 6376087583) (lf 3440987)) (node (lf 1261025489527685128) (lf 105015911309471) (lf 893035) (lf 13087473688)) (node (lf 106113677910173) (lf 12101532530700077006856) (lf 17181909224) (lf 100066832859176))) (node (node (node (lf 22541666230281) (lf 136354475212896) (lf 22541666230281) (lf 22541666230281)) (lf 15906218149) (lf 6241820741) (lf 3375413)) (node (lf 29138736029701) (lf 1499191) (lf 1585320401457250336) (lf 3309935)) (node (lf 102815008776339) (lf 140750441922736) (lf 1957999) (lf 109961632350236)) (node (lf 123708011454609) (lf 1794243) (lf 141304224751857) (lf 116560312827956))) (node (node (lf 110511187435657) (lf 12819226767) (lf 999917328870719638) (lf 3440961)) (node (lf 47830433718279) (lf 1414164371881811994) (lf 15839297700) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 13758963909) (lf 13577312604388730732592) (lf 117658348077086)) (node (lf 11342749829) (lf 100949364644900102929432590) (lf 3252619) (lf 12885450816))))) (node (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 14966972615) (lf 3449251)) (node (lf 7379454317793767399556) (lf 35737416622121) (lf 6376104027) (lf 3178821)) (node (lf 47832447049751) (lf 33539064504349) (lf 135255501095078) (lf 3473791)) (node (lf 8191075032088930599054) (lf 13758931077) (lf 9445818464106941382832) (lf 11275624488))) (node (node (node (lf 11074084997) (lf 16107044931) (lf 11074084997) (lf 11074084997)) (lf 57727649128487) (lf 62127843385361) (lf 3473689)) (node (lf 113810124972175) (lf 132504104607919) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 118209782210711) (lf 4362592311) (lf 16712016073) (lf 123154966773776)) (node (lf 53328528777241) (lf 7896134315035445444742) (lf 16712130775) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 131955623329876) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 132506252353681) (lf 3424553)) (node (lf 1234000593027235859) (lf 12550856883) (lf 123710025162959) (lf 3408225)) (node (lf 10268885128) (lf 35738356260897) (lf 1941613) (lf 10201423896)) (node (lf 106113677910161) (lf 1044945627757707400) (lf 141304224768237) (lf 116559507521576))) (node (node (node (lf 92918464454791) (lf 16912449643) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 14295908548) (lf 3359031)) (node (lf 83417800140907063963435012) (lf 170427993604118) (lf 140752589668512) (lf 3482023)) (node (lf 33537319477275) (lf 565315) (lf 16175194287) (lf 136349911810076)) (node (lf 1368227) (lf 14027432133) (lf 141304224555201) (lf 136351522422836)))) (node (node (node (node (lf 1335431) (lf 136352327729216) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 16040714383) (lf 3244303)) (node (lf 95118293082253) (lf 35737416605737) (lf 14698569883) (lf 3293511)) (node (lf 100615582834835) (lf 68723839311925) (lf 66528037642281) (lf 86871082516496)) (node (lf 1318945) (lf 47834058006599) (lf 2023603) (lf 12215148598))) (node (node (node (lf 13221798021) (lf 16912449603) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929608) (lf 132505178595529) (lf 3326235)) (node (lf 927837190414786694) (lf 132503030833321) (lf 53332690001999) (lf 3359063)) (node (lf 18143619768341) (lf 4228309039) (lf 16175145161) (lf 10200834072)) (node (lf 35736342700049) (lf 57729259986953) (lf 16577650871) (lf 16107044899))) (node (node (node (lf 1122313) (lf 14362173526) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 14698586323) (lf 3195179)) (node (lf 15944596496403) (lf 33538661720085) (lf 122609976598687) (lf 3514795)) (node (lf 32437673631771) (lf 1441187619047702560) (lf 16175177933) (lf 138548666662936)) (node (lf 106113677893785) (lf 745551) (lf 16980590828) (lf 136350717116456))) (node (node (lf 110512261111943) (lf 11879702695) (lf 52232641372183) (lf 3506487)) (node (lf 17044108140563) (lf 1107989974220161190) (lf 15906709701) (lf 3375481)) (node (lf 51131384602653) (lf 1728707) (lf 1974385) (lf 98966650126366)) (node (lf 29139809902597) (lf 13758931085) (lf 141303419248833) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 14227767363) (lf 873787397950718084) (lf 873787397950718084)) (lf 12282306727) (lf 62127843434569) (lf 3391763)) (node (lf 112711552966797) (lf 62126769446953) (lf 53332555816989) (lf 3424585)) (node (lf 118208171548823) (lf 68723570810909) (lf 1621361843598065704) (lf 98965710602256)) (node (lf 18144022437905) (lf 118211393167559) (lf 137455463973042) (lf 1597603))) (node (node (node (lf 4764803079) (lf 123158724870216) (lf 4764803079) (lf 4764803079)) (lf 1044931881915957412) (lf 132505178595473) (lf 3227941)) (node (lf 82209907429036952849055752) (lf 132504104607913) (lf 53332689936415) (lf 3490135)) (node (lf 10330320810210796666888) (lf 106115691372719) (lf 15638012073) (lf 100065759117336)) (node (lf 87046200935750735069642768) (lf 12101424440460528091144) (lf 140754200477928) (lf 16912449571))) (node (node (node (lf 22541666164741) (lf 15033262176) (lf 22541666164741) (lf 22541666164741)) (lf 11879686309) (lf 14698569875) (lf 3326251)) (node (lf 15944596496389) (lf 12148162724) (lf 1843297) (lf 3342701)) (node (lf 102815008792731) (lf 141300197744817) (lf 16980484301) (lf 98966515908636)) (node (lf 106113677861009) (lf 1794253) (lf 25636487230) (lf 12080144436))) (node (node (lf 110511187370117) (lf 12819226791) (lf 1540282755446259734) (lf 3350935)) (node (lf 30238650343447) (lf 9076653868811560468630) (lf 15839592644) (lf 3506553)) (node (lf 10738704524) (lf 11953832472922519257092) (lf 13577312605488510992432) (lf 13087522846)) (node (lf 11611218085) (lf 6376005711) (lf 3187075) (lf 12214689846)))) (node (node (node (node (lf 2483200005) (lf 15033172035) (lf 2483200005) (lf 2483200005)) (lf 11745419399) (lf 62127843418185) (lf 3211543)) (node (lf 9961593097067841052678) (lf 106114751783081) (lf 68725987057741) (lf 3195211)) (node (lf 100615985488019) (lf 35738356244535) (lf 1908905) (lf 13087408144)) (node (lf 53328528793617) (lf 14430101703) (lf 1024085) (lf 14228414548))) (node (node (node (lf 10134560903) (lf 117661971955796) (lf 10134560903) (lf 10134560903)) (lf 1044931881915941000) (lf 123709085556881) (lf 3309863)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 6376054863) (lf 3178845)) (node (lf 1261025489527668744) (lf 105015642808479) (lf 909419) (lf 109961363914776)) (node (lf 123705863954589) (lf 114912455614661) (lf 16980599003) (lf 105564391079976))) (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (lf 15906218125) (lf 51132995510293) (lf 3391797)) (node (lf 46730922074117) (lf 34638307581975) (lf 1585320401323032608) (lf 3342703)) (node (lf 120407194820755) (lf 140750441922720) (lf 7584211023) (lf 116558702215196)) (node (lf 1335331) (lf 1053962173398220994) (lf 141304224751841) (lf 117659824472116))) (node (node (lf 110512261177481) (lf 16040583343) (lf 1108007568553951382) (lf 3473729)) (node (lf 47832447000599) (lf 12819325083) (lf 15637995687) (lf 3359103)) (node (lf 86441664369572614550765582) (lf 14295834821) (lf 141303419363565) (lf 123155906297886)) (node (lf 12148121765) (lf 14027448519) (lf 3260675) (lf 13087801408))))) (node (node (node (node (node (lf 1335429) (lf 12885778496) (lf 1335429) (lf 1335429)) (lf 30239321546759) (lf 16040714439) (lf 3514795)) (node (lf 1155085) (lf 62125695688745) (lf 6241869851) (lf 3227973)) (node (lf 47832446984199) (lf 68723570860085) (lf 135255903748262) (lf 3506559)) (node (lf 8191210140627843104918) (lf 14295801989) (lf 9445818463007429755056) (lf 12080021539))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (lf 10920688686960707141640) (lf 62128917192721) (lf 3490073)) (node (lf 96217938911367) (lf 132503030849681) (lf 1826911) (lf 3359055)) (node (lf 7895918115861830975622) (lf 4362592303) (lf 16712016041) (lf 131951059927056)) (node (lf 35736342732817) (lf 1646665) (lf 16712130743) (lf 1925155))) (node (node (node (lf 13355901063) (lf 136353669906516) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 8855446076609906966728) (lf 3457321)) (node (lf 10403111059) (lf 12282388627) (lf 123710025162911) (lf 3440993)) (node (lf 87971199107208) (lf 35738221944865) (lf 62129722466349) (lf 15771828248)) (node (lf 123705863954577) (lf 1044949476249747592) (lf 140754468946156) (lf 117659019165736))) (node (node (node (lf 110510650499207) (lf 16913358972) (lf 110510650499207) (lf 110510650499207)) (lf 7449468967) (lf 14295908548) (lf 3408183)) (node (lf 83418980732527781374738436) (lf 1396149973036613654) (lf 1153045214564843680) (lf 3506545)) (node (lf 51129505521691) (lf 581699) (lf 132507191861423) (lf 10603487262)) (node (lf 1466531) (lf 15906513101) (lf 141303956250849) (lf 138550545711156)))) (node (node (node (node (lf 1597575) (lf 138551351017536) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 8781650092566125265038) (lf 3440913)) (node (lf 112710479126669) (lf 62125695672361) (lf 1126021967331868826) (lf 3342663)) (node (lf 118207768879251) (lf 35738221912093) (lf 62129453998121) (lf 9663963152)) (node (lf 18144022470681) (lf 47833655336967) (lf 2056403) (lf 12885426211))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (lf 10920940892388331913224) (lf 114912858284177) (lf 3490079)) (node (lf 927837191354310790) (lf 106114751766673) (lf 6510338135) (lf 3408215)) (node (lf 13745439023113) (lf 4228309023) (lf 16175145129) (lf 10939990040)) (node (lf 53328528744465) (lf 44535120437257) (lf 2039929) (lf 16107462768))) (node (node (node (lf 22541666164743) (lf 15772336214) (lf 22541666164743) (lf 22541666164743)) (lf 4094042157) (lf 14295916691) (lf 3244331)) (node (lf 29138736029715) (lf 1387141674136010772) (lf 1008928926708973774) (lf 3539297)) (node (lf 10404369013426501156891) (lf 11806208975238779502624) (lf 16175177901) (lf 86871887822876)) (node (lf 123705863938201) (lf 12175328519692063703106) (lf 17181941996) (lf 138549740404776))) (node (node (lf 84122371432581) (lf 12819243183) (lf 188022797295686) (lf 3522871)) (node (lf 30238247673875) (lf 1107989974220161174) (lf 15906709669) (lf 3424633)) (node (lf 87971467575436) (lf 1613893) (lf 62129856913457) (lf 100066161770526)) (node (lf 10773096719422698307588) (lf 1062963875027648652) (lf 1157563659344281824) (lf 109963377180726)))) (node (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (lf 11342766215) (lf 62128917192783) (lf 3490067)) (node (lf 774704907479523460) (lf 62125695639569) (lf 53332555767885) (lf 3457353)) (node (lf 100615582834823) (lf 95509714830349899919622172) (lf 1974505) (lf 100065222246416)) (node (lf 35736342749209) (lf 13893181639) (lf 1024121) (lf 13422362659))) (node (node (node (lf 2617434119) (lf 13422649416) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 123709085556937) (lf 3309861)) (node (lf 114908697043081) (lf 132503030800529) (lf 6510338079) (lf 3539287)) (node (lf 1261025489527685140) (lf 106115691372703) (lf 136905372803273) (lf 105563317338136)) (node (lf 88521357631641) (lf 12101532526851584983048) (lf 17181909238) (lf 16912769148))) (node (node (node (lf 40133852209157) (lf 15772418144) (lf 40133852209157) (lf 40133852209157)) (lf 15906250925) (lf 8043744303020015894674) (lf 3457327)) (node (lf 29139004497941) (lf 12148162724) (lf 1585320401457348688) (lf 3211631)) (node (lf 120407194837147) (lf 141300197744801) (lf 16980484269) (lf 100066027552796)) (node (lf 123705863905425) (lf 1695939) (lf 25636356158) (lf 13087703092))) (node (node (lf 110512261111941) (lf 11745419407) (lf 1540282755446259734) (lf 3375425)) (node (lf 47830836387863) (lf 4228358203) (lf 15839592612) (lf 3539321)) (node (lf 1302559) (lf 11953868503918561476612) (lf 13577312605488510795824) (lf 109961766567966)) (node (lf 99517145063557) (lf 7449747535) (lf 3195139) (lf 131953610063926)))) (node (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (lf 12282290311) (lf 62128917192781) (lf 3375385)) (node (lf 87420906365063) (lf 97318524493969) (lf 53332555702301) (lf 3244363)) (node (lf 118208171532435) (lf 4362592315) (lf 16712081641) (lf 109960827043856)) (node (lf 53330676293663) (lf 118211393151111) (lf 1024053) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 123159530176596) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 132505178579089) (lf 3326247)) (node (lf 7674638256168252850312) (lf 12282405043) (lf 6376054815) (lf 3277149)) (node (lf 87971199107208) (lf 864796144299327662) (lf 1941739) (lf 116558433779736)) (node (lf 88521357598865) (lf 110514274869385) (lf 16980598971) (lf 11274838056))) (node (node (node (lf 40134926016521) (lf 16107044971) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693858444) (lf 1531274456545656852) (lf 3473717)) (node (lf 46732801155093) (lf 1396149973036613654) (lf 141302345490641) (lf 3375473)) (node (lf 120409073901723) (lf 1153027620231053472) (lf 7584210991) (lf 117658213859356)) (node (lf 303139) (lf 6241787981) (lf 141304224751809) (lf 123157382692916))) (node (node (lf 110512261243017) (lf 16040452239) (lf 1108003719927611542) (lf 3506497)) (node (lf 30238650327059) (lf 1126004372998078618) (lf 135255904026822) (lf 3383707)) (node (lf 105014032031895) (lf 117111478853765) (lf 9445818464107210014896) (lf 131951999451166)) (node (lf 12148056197) (lf 14966989007) (lf 3293443) (lf 109964048269376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbae175858d05e5 0xbce31186f10d8d 0x175a436c2bf05dd 0x11c207486f865e) (w 0x9cc0b084c90316 0x11d2438c24904de 0x4ec30f860b0d5a 0x21d61f6809890e7)) (q (w 0x1a4443bc6ff0d59 0x21ee37f866490f3 0x21ba43ec2e30c3e 0x814170487f896e) (w 0x7bc1208881865a 0x17d42fd86330c9e 0x18ce00085f30bf2 0x4da441c58d0a01))) (q (q (w 0x152c2e3488581fa 0x187a444c5bd110f 0x2236238888b90ee 0x1ac430287030bad) (w 0x1ca414987cc911f 0x118a448c06300d2 0x22562e388938b1e 0x1bf244bc10505c5)) (q (w 0x44400a48998dfe 0x414239489b8216 0x227e4478470913b 0x1202450c105097e) (w 0x1f9a23dc47b0b16 0x2122240c7e30a96 0x2012451c8450a96 0x203a452c5df0bba)))) (q (q (q (w 0x203e452885d0bd6 0x92a42ec1c3028d 0x51a452c3330672 0x72440648a78382) (w 0x1df2454c85b0f02 0x1b0a455c1d90382 0x22be37e88ad8dfe 0x168c2dc48b189b6)) (q (w 0x175a45ac5251167 0x1aaa45bc60b0dfa 0x152c27a46ab8df6 0x22b435648b986fa) (w 0x141245dc46f115b 0x1b3436548bd8732 0x136c460c67f117f 0x11fa1a7c34f1187))) (q (q (w 0x181c38348c58732 0x231e1bc84608c0f 0x175a464c8c306a5 0x1bfc33b48cb864a) (w 0x182c33b8350919b 0x187408448cf8dfa 0x187643d86768213 0x16ea468c1b70305)) (q (w 0x163416945378a6e 0x2356154824a91a7 0x61246bc32506a1 0x110427548d9836e) (w 0x237637f86de91b7 0x173a46fc5a70b71 0x16442e448e18a96 0x22ee45d84da91c7))))) (q (q (q (q (w 0x1a8a472c1f905a1 0x9041e786530d82 0x23a62d285b691cf 0x11ba475c2c305a5) (w 0x180c32a43f987f2 0x16942dc46558482 0x23be225846291db 0xcdc109c21305d5)) (q (w 0x23ce2df824a91e3 0x1bbc302867b11ad 0x23d612a824a8c0b 0x232a32ec6fb0cb9) (w 0x52365c6cb0c0e 0x173a415c7b31056 0xb1c00a48f78aa2 0x23ee15f82d291f3))) (q (q (w 0x175a47ec8cf0bb1 0x7643e948cf919e 0x6dc3be48ff8fbe 0x79411c4901839e) (w 0x1bc4377490383c6 0xbc2482c67b0ddf 0x123a483c58b0b26 0x194c12049098b7a)) (q (w 0x1bf646e86fc8ca7 0x16ac1cd88f905e1 0x56424748dd842a 0xab42c3415988aa) (w 0x1ab423844558aa6 0x242e36188f98c16 0x1dd400a490d89b6 0x46408787698ed2)))) (q (q (q (w 0x226c3bd4775822a 0x1dd63ba87a11036 0x205c3ce889b0ef1 0x243e257890c9137) (w 0xd32488c1cd06c1 0x13f445949138c3a 0x2456192834c89fb 0xb7a48bc07b0281)) (q (w 0xc9417042df8c3a 0x246e30586651233 0x101448ec48b099d 0x13e2202c18b0306) (w 0x12bc237491f86fa 0x1ac637886b09243 0xca41a849238e06 0x1ab42374925833e))) (q (q (w 0x1bc434a49278c16 0xee4495c6c71253 0x1bc4334492d89b6 0xb84497c7030cd3) (w 0x1bc432249318bae 0xecc49386908c8b 0x24d6375869e9267 0x123a49bc2bf05a9)) (q (w 0x155427a448f82ae 0x24ee2aa84f69273 0xcfa49ec8af0bad 0x24fe0c5818505fa) (w 0x1652300c6030c01 0x1b3435a4595858a 0x175a4a0c66d0c07 0x251617789438636)))))) (q (q (q (q (q (w 0x24c24a3c2c50495 0x168c2da4949864a 0x253621084da9297 0x13644a7c8c10699) (w 0x254e21084dc92a3 0x1a624a0c94105c9 0x255632486998d9a 0x143c210822d0772)) (q (w 0x18243144957852a 0x4ea4acc13d0c53 0x109c26d495b81d6 0x17ec2fc800092bb) (w 0x9d4136835e8bf3 0x257e0aa81868bf7 0xd424b0c05b0275 0x10442c049638506))) (q (q (w 0x86c4a382ee92cb 0x1824325494783ca 0x19be304866e8c97 0xee24b3c2110495) (w 0x1844b4c4210a1e 0x1826304866292d7 0x902331c4210765 0x1a7c1e7464f8c9e)) (q (w 0x108403087ca8d3f 0x1b8e37286e292db 0x177c2da496f8d92 0x1a5e372869692e3) (w 0x23412f49738c4a 0x25de4b9813c92eb 0xd424bcc08902e9 0x25dc4b4497b8cf6)))) (q (q (q (w 0x155c27b497780c2 0x6c40d2875892fb 0x17d42f9800092ff 0x17d619b83588be7) (w 0x191a4c0c94108e5 0x260e31286478dca 0x174a4c2c38b1241 0x1362303c6b50c0e)) (q (w 0x3ac23a46b58936 0x262607c813a930f 0x188a4c5c1c506b1 0x263633d86238de2) (w 0x4f24c7c2c505fd 0x2334356499180ae 0x23362b884da8d5b 0x4ea4c9c38709f1))) (q (q (w 0x18409d4995931a 0x182c33282e4932f 0x199607584048c17 0x136a4ccc15302e1) (w 0x4ea456c475115a 0xe1c234497392e6 0xca425b85d69337 0x1f1e25787c6933b)) (q (w 0xb1c4cfc1530195 0x256436749a1889e 0x2e41f4844692b3 0x113c23149a3817e) (w 0x228619788a0934b 0x5c24d3c5a11079 0x112c23e49a982ae 0x26b614983529357))))) (q (q (q (q (w 0xa1c2e986fd0ae9 0xb7c1a849af8abe 0x26c61b7846885bf 0x175a4d9c44b08c9) (w 0x4f24dac4bf0652 0x184287822d1306 0x26e6030822c936f 0x3409349bb8a1e)) (q (w 0x162c23049bd8022 0x13bc16849bf8b6e 0x16dc2c4858d0b92 0x95416849c18b76) (w 0x270e12b85c90b22 0x2fa09ac88b0269 0x1bf42bc49c58146 0x147c2f385b48dfb))) (q (q (w 0x146428245e78b46 0xc09349c78b46 0x2340ba4005800a 0x17ae2f588e8824f) (w 0x1c7a4e4c4bf1151 0x16e24e5c06100b6 0x101c2b549cd8a62 0x274612c8174939f)) (q (w 0x1b824e9c879076d 0x1b7c2bc46e18de2 0x275601f81468de3 0x13aa4ebc4bf10dd) (w 0x1acc23749d9886e 0xd8415888a493b7 0xe2c28349dd86ba 0x168c28c85b893bf)))) (q (q (q (w 0x15ec370869493c3 0x1a5602f84250776 0xd741b082af1149 0x278e05182808dc3) (w 0x92a4f2c59105a5 0xd8419883350562 0x86c17649e786ba 0x11c443b86ec93d3)) (q (w 0x27b6198824a93d7 0x11c24f7c15505fd 0x5540b849239246 0x165c2cc884893e3) (w 0x23d613788f493e7 0x12fc4ebc92313ad 0x27de020850493eb 0xb4c16c82c111e9))) (q (q (w 0xdbc1dd49f986c2 0x27f621283ba93f7 0x211a300c6010001 0x16a428249ff8b3a) (w 0x17c1dd4a018a2e 0x281610f82f09407 0x62a503c8a10f01 0x27c05f4a098146)) (q (w 0x28360ff82d49417 0x27a2507c27905d9 0x16ac4364a118b56 0x28561cd83c69427) (w 0x285e101831b05d5 0x62a340c6830d01 0x9de19e82eb04ee 0x26d250cc02902e9))))))) (q (q (q (q (q (q (w 0x103a491c4bf1246 0xdf42324a1b814a 0x1c8414b8844943b 0x288619b82ea943f) (w 0x26fe4df84ed0b8d 0xdd41e789350d0d 0x164c27982d486eb 0x1a1e2318469112a)) (q (w 0x24d6288850d1071 0x27e42c8853f0b91 0x4a24fcc35d05a6 0x21d2511c2bf0586) (w 0xdac1d248758056 0x115e1b68456874b 0x8821c4c3690711 0x15042b5422183ca))) (q (q (w 0x8060f182008ad7 0x23d22d3c5a70b69 0x15044e748f583c6 0x152629d85488a83) (w 0x822105c1e10415 0xd941bb420983c2 0xe4e1b3839286ef 0x15821c8c3670721)) (q (w 0x77c0f745618a7a 0x7c60ef81f083df 0x251a478c12111e1 0x71437049478b56) (w 0x26fe2ee89be8dc3 0xfe246ec36b11b9 0xa5c34a43f9897a 0x9c613888708d2b)))) (q (q (q (w 0x2319c1df0c65 0x17dc00045ff8bfe 0x62fe80008bef 0x3122fec6150189) (w 0x193412040c58c2e 0x90632882408c2b 0xbea135c65704d5 0x1a741e742fb8ce2)) (q (w 0x193635083ce8c2f 0xf3a328c6a3079d 0x1a9c1fd43cf8d4a 0x195e35c848887f7) (w 0xfea244c6bb0911 0x1bec2fe43fb8dfe 0xbee37d82fa8bfb 0x184232bc6fb0cad))) (q (q (w 0x1b9413546118dca 0x189e366862684d7 0x312317c6cd0c5d 0x1a0c30940c58d9a) (w 0x17de37c85f68c27 0x185a30ac6f90c29 0x1bac31a46178df2 0x18ee375863a8c6b)) (q (w 0x1b42338c6eb0d15 0x1b6400046838dd6 0x90636c82408003 0x1a32326c6d90c99) (w 0x1b042ff468b8d82 0x194636086508bff 0x18fa316c6750c59 0xf5c00a463f8cea))))) (q (q (q (q (w 0xdb61b6801487af 0x521b4c3690029 0xd8c00a46759046 0xdae1b5801486c7) (w 0x521e9c3d30029 0x1f0400a43db87b6 0x1a7640980148d1b 0x52350c8170029)) (q (w 0x20bc00a46a38ffa 0x1a9e41380148d4b 0x5235cc81b0029 0x1cec00a46bb8fda) (w 0x1b3640f80148d83 0x52368c7d70029 0x4c1ee40158e3a 0x1b663ca83dc8027))) (q (q (w 0xf72004c00907b9 0x1eac36c400f801e 0x19d63d4867487bb 0x1a321b1c79306c5) (w 0x1e6434e468d8f0a 0x1a863ce86a08d3b 0x1a92351c7910d45 0x1ebc35346a58f6e)) (q (w 0x1ae63d086b88d4f 0x1b0235dc78d0d75 0x1e9436646c18e5e 0x1b463c486d08d9b) (w 0xbaa00ac7110029 0x143c34a46d9928e 0x9c600582708d2b 0xc8c44b861d0691)))) (q (q (q (w 0x113c1bf836c8693 0xf2230ec46308d2 0x110429686e586fa 0x3c009882a8dd7) (w 0xda237cc8630012 0x20aa37dc117021a 0x225a086c117021a 0x16ac28246ff8646)) (q (w 0x19bc1714711842a 0xb6239dc7090e3b 0xb0c16a479583f2 0xd323d4c1f90f43) (w 0xc2c1a447ab920a 0xa8c15789ec8693 0x254a3dbc36106ba 0x9ec05c47c18362))) (q (q (w 0x10841dd47d784de 0x172c12b88f28fdb 0xa8c12547fd8b9e 0x3bc2fc4813855e) (w 0x206e25485d6902f 0x207e20b841f079d 0x11fa411c5910b99 0x15c42ea48278b1e)) (q (w 0x20be06a813c8ae3 0x15d2255c4ab09b1 0x8a22bac53b0a7a 0x123a438c1e103be) (w 0x23ce2de84cb08a2 0xb0c229811f0195 0x204c394494782a6 0x13624e7c7b310c6)))))) (q (q (q (q (q (w 0x12a440d89ed915e 0x3bc171481b8922 0x289e25484d8944b 0x12442554a298922) (w 0x34407681368957 0x28ae026822e81db 0x2f2516c5bf0b95 0x9043394a2f814a)) (q (w 0x430d43198632 0x186e24a8a268003 0x289e26684cb0df1 0x1a8a518c0cd0bfd) (w 0x1a8e004800f0026 0x302519c20705c9 0x282a038c08900e2 0x23405c4a0b80ce))) (q (q (w 0x107c26e4a35813e 0x13c079813a946f 0x205e07c881681e7 0x28e607a832f05c5) (w 0x20aa51dc4cd08f5 0x20aa505c0711416 0x278a51ec11f0246 0x407449e3867a)) (q (w 0x15406e813c8003 0x28fe31486f681d3 0x1a7a520c0610455 0xf2c2144a438826) (w 0x33425243cb879a 0x19342fc86bf01a2 0xe4c1dc43cd8d3e 0xb5c2c885ca8727)))) (q (q (q (w 0x28fe51f85b08853 0x174a522c39909fd 0xfde25984db07ee 0xda2000c0c30001) (w 0x18409e4a47805a 0x262602789889493 0x292e32386f30b61 0x8ba526ca3f026d)) (q (w 0x1bd24c1c13d1306 0x6ec0b04a4f8d32 0x291e0f18a4694a3 0x1a8a482c9050b61) (w 0xa3432946a39012 0x86c2804809850a 0x1ae252ac56514a7 0x213c0098009001e))) (q (q (w 0x213e19a835a8d73 0x24ae26d892b0775 0xd32505c1b91415 0x1c242eb4a578d02) (w 0x296e44c88ca94b3 0x17324c6c98d0279 0x21ec1714a5d8b7e 0x29861a88a5f8cee)) (q (w 0x174a531c5bd0b95 0xe2c23d4a658ab6 0x29a62b186f894cf 0x1be243fc92f10fd) (w 0x16fc2e4492f91ee 0x27b64f685d68b93 0x17e2535c98d06a1 0x3b607980ed01d2))))) (q (q (q (q (w 0x291a079c36f076d 0xc941714a6d801e 0x187c538c87b14df 0x12cc254865094e7) (w 0x12cc254869e94eb 0x29de33782e08953 0x92a53cc91b0c81 0xb42158c2b1054a)) (q (w 0x136a53dc1e703c6 0x88253ec13d05e6 0x29fe28284ff04f2 0xf024bdc62312f5) (w 0x2982540c3c7004e 0x12dc47e4a61864a 0x114c1b64a838652 0x22be45785d2950b))) (q (q (w 0x23c0ba4a8789b2 0x27a619e89e89513 0x15aa545c5df0b6d 0xe2c23c4a8d8802) (w 0x12d625a84da951f 0x1bd2548c0c702c1 0x108c26d4a93917e 0x1ad254bc1af152b)) (q (w 0x10ac27446b58356 0x2b254dc4c91533 0x130c0c3818504f6 0x17742db40ad87b2) (w 0x2a7e03a8148953b 0x2812550c5e513f1 0xfc4fb4a058b56 0xbc401f814493ef)))) (q (q (q (w 0x2a9648584d89547 0x279a549ca9309b5 0x241c23f49e78bc6 0x1ac1b64aa78236) (w 0x2aae08881469553 0x51a556c063037e 0x522557c0630232 0x1732558c143007a)) (q (w 0x166c3dc4ab38aae 0x153c0fe84f6956b 0x2ade28587ca8a9f 0x13f627f84fd0a01) (w 0x2ae60cf84b109b5 0x4fa55dc52b0b69 0x146427a4abd80de 0x283e13e8a0e957f))) (q (q (w 0x11a2560c44b08fd 0x87c4e34ac386fa 0x168c28c84fc958b 0x2b2607e8470958f) (w 0x2b2e2d185190b69 0x15741c683f907f5 0x204c1ac43f990ee 0xcc447a43fb838a)) (q (w 0x1a441dc4acd926e 0x2b460ed87b6959f 0x11ca569c1e105c1 0x1cc0a44ad581fa) (w 0xb4c1618a4695af 0x6c409b4ad985b2 0xc8e191835095b7 0x2b7606c849b08bd)))))))) (q (q (q (q (q (q (q (w 0x223a56fc48d08c5 0x2092570c4af064a 0x14241d984210a3e 0x2b8e34b836506ce) (w 0x1ad2572c55b158d 0x1c7435b46b5895e 0x2ba613f818a95cf 0x2a92575c19d12b9)) (q (w 0x414576c4b10326 0x2bc62cc881495df 0x1382579c5971059 0xdfc2344af58882) (w 0x2be62cd87d495ef 0xd941b3850b0cc5 0x24560d589148cc7 0x17844434afb8616))) (q (q (w 0x22761b3889c95fb 0x138a57fc39709fd 0xd9c2394b018856 0xed602683b49607) (w 0x10c4009800906c5 0xd9c28883b6960b 0x16a423f4b0786ca 0x23162d488c49613)) (q (w 0x16c2582c43b1609 0x14445838a4f949e 0x13cc2334b0780c2 0x1bb443b8ad489e7) (w 0x13da586c8191617 0x15542e64b0f8a96 0x5d401181409623 0x2c4e29985ba8047)))) (q (q (q (w 0x50a445c88b026d 0x6fc48b4b1583b2 0x222e4458476922f 0x52258bc5251295) (w 0xa4c1a84b19804e 0x2c164108b049637 0x11da58ec9e11051 0x11c23e447781fa)) (q (w 0xe7c23d4b1f88f2 0x18bc336439f8246 0x23b628c88ec9643 0x276a591c1230905) (w 0xd9c292881115c6 0x2b524edc4af1166 0x16d243cc3b710f2 0x16244df45b58a4a))) (q (q (w 0x4ea2dbc5bb0b6e 0xdf427a49bf80ba 0x2c9625788ca95c7 0x293a593c66f14dd) (w 0x1732331c6630a16 0x22941ac4a4f8a96 0x2cae37685b09653 0x5ee0bd8b2105c5)) (q (w 0x2c862f281d909c9 0x2274288805f13a5 0x112c1be88191022 0x166440a846308d2) (w 0x1dcc38d87950f7e 0xd941b381c303ae 0x1041b6471b8fd6 0x247c01283c1089e))))) (q (q (q (q (w 0x1104375837d143a 0x2bc43c98b071022 0x13dc2a58af28783 0x1ce41e087bf03f2) (w 0x178457943c18e36 0x3c58246eb89d6 0x17842a585c70b7a 0x10ec2188597105a)) (q (w 0x145c1e088210dd6 0x1ce40e187728783 0x1bae1b38ad5113a 0x28722e4c54b0b91) (w 0x2b0c40a471b889e 0x2c342d847738b32 0x166440a84630896 0xf04412850b06ce))) (q (q (w 0x1e4e3b988110fd6 0xedc075804d0281 0x21dc34c86eb1606 0x20642d886ed0dea) (w 0xd941b384630896 0x1e4c39c8af10a16 0x20943b988110fd6 0xc941a543c18782)) (q (w 0xf061e08af88dd7 0xf9c230858f0b8d 0xf0458e473987ca 0x1e4e07e8a6e8783) (w 0x1efe14c84250af1 0x271a3f5c2030a0d 0x149c2dc48218406 0x2bc614a8578913b)))) (q (q (q (w 0x1c1c579cae50ba5 0x276c40e4b038c06 0x23b440c49db8782 0x114c462481993b6) (w 0x276e19285d4918b 0x14da458c8b10bb1 0x23c06045378bb6 0x165c414443f887e)) (q (w 0x16445274b059032 0x293c582882c949f 0x20644148af905a6 0x198c3b98810905b) (w 0xf0440e882d104a 0x5021e0c8191052 0x114423e466380d6 0x1dce10a82f088a3))) (q (q (w 0x1f5240cc1171545 0x20a41e0859b11f6 0x15142bd482d93c2 0x2a8e2f088e0949f) (w 0x283e3888a0f0a81 0x2a9a57cc0270289 0x2a9e2d6803f0082 0x26aa1eac3d509a1)) (q (w 0x56c17f49ab8b5a 0x2c160fc893682b7 0x3c00480130d41 0xe8c54248439086) (w 0x2a162d4847b08fa 0xb42583c2730ad5 0x2352586c1f90582 0x16ac17648d5853a)))))) (q (q (q (q (q (w 0x16562d58594963b 0x2382016c02d0401 0x10bc50d4b2d8bb6 0x297652e824a9437) (w 0x1b02597c50b0b61 0x1d1c004800f0026 0x10ac21b800e8e8f 0x2cce07e82e29663)) (q (w 0x67426d4b3590f6 0x14743884b378846 0x41c51981ee9673 0x194c32785ff0c6a) (w 0x18d61f9839083df 0x11c259dc4af08e1 0x4143368b3d8c06 0x22644da4b3f912e))) (q (q (w 0x11ba5a1c6771683 0xd325a2c4db0756 0xa4c5354b479686 0x146446f4a6b80b6) (w 0x13c627884649693 0x29060ef81e11481 0x1e6a5a5c5970f61 0xa5c4384b4d8b32)) (q (w 0x1a1e3438b4c969f 0x11c25a8c0f71245 0x292c5204b53894e 0x1ed445c879a9483) (w 0x4f245cc5970b32 0x2a9c0a34a4b80b6 0x2d562ee88e8954f 0x2d5e286829510e1)))) (q (q (q (w 0x2d6628481f9161d 0x2a725adc1e11231 0x1a1c3d84b5d8b46 0x92a5afcb5d0d0f) (w 0x8e44be8211161a 0x142c3cb807f03f2 0x16c43d381dd0a12 0x191c3768b570f06)) (q (w 0x1e3c48c866b10f6 0x2d7c2f085e50f5a 0x1e2c0f08b5d0f62 0x29e45ab4b5f91f6) (w 0x29e60f085e10f5a 0x2d5e2858b590f59 0x2464595c87b1655 0x2d325b0c1e116b3))) (q (q (w 0x142c3cb81f9123e 0x29e43c18b610a12 0x17943d887ad0f1e 0x23ec3c585dd0bc2) (w 0x2d5c288878294f3 0x172c2c78a1c96af 0x2d345b1ca7916c3 0x2904472878296cb)) (q (w 0x2d943cb85cb0b22 0x23965af872d14f2 0x23945ab8b630f2d 0x2354108823491cb) (w 0x1e0c0fc8b0d0496 0x152c2ab87ad0a1a 0x77628487a703ba 0x27023d3c8e51699))))) (q (q (q (q (w 0x1e9e3d387b114f2 0x11c2472c8e90f3d 0x7f44be49419282 0x18429287969483) (w 0xb9433586470456 0x1e0c0ef81e101fa 0x1e2c2dd85091626 0x2cc0be4a7991f6)) (q (w 0x1d9c38781050962 0xc6c0c681c103aa 0x23ec3c5835b06c2 0x2ce14187a70f46) (w 0x1e3c14a851f0f59 0x18bc11588710166 0x784335866d0c8e 0x1424589878303be))) (q (q (w 0x2ce53c872d0b76 0x1e3c0bec1c106b9 0x41418d876716b6 0x78405982e515a6) (w 0x29e439688fb0f16 0x2d643c740b391ca 0x2d5c45c879683bf 0x1a1a317c5b10a12)) (q (w 0x14d427b40b38166 0xa0c4c5468783f2 0x1c3e5a788710e1e 0x1d9c38787950f05) (w 0x192c569831b065e 0x1ec42d886f70cde 0x2cc47d878b0bbe 0x1c2457285d48e1f)))) (q (q (q (w 0x23ec3c58ad30cde 0x23ec3c585f1064a 0x1e3c2b680b30f4e 0x77c3d8470f8e1e) (w 0x1c3c3d685db0bc6 0x2cc47d878b03c2 0x1ec431785f083bf 0x1bb445980b30f4e)) (q (w 0x14240f0891910f6 0x23ec3c5834303be 0x1e5c0ee86868c5f 0x1ec4286850b0f06) (w 0x2cc2f185df0f5a 0x2cc317878e8167 0x163416a40b383be 0x77e0e08b2883bb))) (q (q (w 0x1ed416ac9e11695 0x101c1d240b38166 0x1a1e388862f8a02 0x1ec2387c39b0a09) (w 0xb14176472d8b36 0x1e0e159823a8ecf 0x1e1a3cbc497146d 0x135a3d3c0b30b42)) (q (w 0x162c23147ad895e 0x1e9c3cd85dd0b66 0x16ea3cdc2d50f6a 0xb543da87a78bbe) (w 0x1ec62c7846685ab 0x25223c5c8df0f15 0x1e8c257878b03c2 0x78616a878f0f36))))))) (q (q (q (q (q (q (w 0x78216ac89915e5 0xa7c4e241e18a32 0x1e3e1ff84ea8f17 0x1cb23cdc3df0949) (w 0x786059878703c2 0x27ba3d1c5ab14a5 0x3ac23847b5858a 0x22ce25782eb10e3)) (q (w 0x1e7a45cc36f157d 0x23120f0c1e111da 0x134115479f821e 0x154421d8586918b) (w 0x23962ad89648aa3 0x2cc3c381e10e59 0x7862d184fc8167 0xd2227ec5ab13d1))) (q (q (w 0x17742dd43498322 0x9c61ec82708b77 0x2b42396c19f1505 0x6b453547878bca) (w 0xfe625e83f891db 0x20e04180030109 0x1ca2042c41507f1 0xf3a1fcc7cd00fa)) (q (w 0x28c24b2c491092e 0x29b24c5c0b301aa 0x27942e549e98026 0xfae1f585ce9463) (w 0x4da51bc44309d5 0x3f409c4a53911a 0x17cc30c80e494d7 0x43c0a140e58166)))) (q (q (q (w 0x41425f847094db 0x109c211883894f3 0x1e3e3c784e49507 0x3f4080810701c9) (w 0x98c1338578957f 0xc9452f834a84cf 0xf4020847a94bf 0x1bf637e85d8807b)) (q (w 0x612568c4b90ba5 0x1a3c1c84ad3838e 0x12e425e88e68723 0x10cc004468f8166) (w 0x65c09d4b29887a 0xf7c26c4b4b81ee 0x2cc2f94b4d89b6 0x17de05985f68be7))) (q (q (w 0x17e2300c0b30c01 0x2cc2ff45f98166 0x194e05986528bff 0x193a32ac0b30ca9) (w 0x2cc30a464f8166 0x90605982408c2b 0x2022473c0b311cd 0x2cc18c48098166)) (q (w 0x3b605980ec8633 0x21e6c0b30799 0x2cc40b40018166 0x2ce05981ee902f) (w 0x8220f7c53311bd 0x1afa46fc5ff0c7a 0x146c5224b4f8c9a 0x85428e8500948b))))) (q (q (q (q (w 0x267452b870896af 0x1bf24cec19f0652 0x10842bc4a578842 0x20ac034814696b3) (w 0x294a56bcad7021a 0x3c3664b5b81fa 0x215e42b80130012 0x13aa5afc601079d)) (q (w 0x9740ba4b6383b2 0x259e0f2896696cb 0x46c4d54b678a06 0x204c04580b89357) (w 0x17dc0844b6980de 0x17de07b8a528213 0x30c0724b6b832e 0x996132856081cb))) (q (q (w 0x1dca5b6c37116bd 0x85428347738b56 0x2dc604c816e96df 0x2d5a433c59710cd) (w 0x1041d24b738b56 0x2c8e1d18b2296eb 0x140a5bbc6290271 0x18041c84b798716)) (q (w 0xbd41c589868723 0x13d24c3c5ab0a0e 0x11c2016c4f7005a 0x1144ea4b7b8202) (w 0x4140cf8a6093ab 0x6c407e8a6096fb 0x14fc2a185cc94c3 0x150e53b86f68a7f)))) (q (q (q (w 0xd4253bc5a31139 0x4fa5bfc329032e 0xc2432a4b81822a 0x6c41a84b838602) (w 0x2e1e1668352970b 0x2b2a489c9131665 0x10843d64b898bbe 0x26364c683529717)) (q (w 0xc9407e873b1195 0x254e4ac8952971b 0x4da23bc4af08ed 0x1a241bb495981de) (w 0x4744cf46898c02 0x13724cfc44f058e 0x2e3e20d83bb07c2 0x2784431853f10cd))) (q (q (w 0xfd42ae85788a7f 0x218e03083ba87eb 0x17e2433c44309c5 0xd2a5c8c64f040e) (w 0x3ec3004b93852a 0x157c3274b9581e2 0x2e6602383a4972f 0x2b225cdc81f09b5)) (q (w 0x125c26e4ac990ee 0x185630a8638973b 0x8221efc3df0af5 0xc7c32946158c2a) (w 0x17942e74639864e 0x2e8615f8772973f 0x16c25d1c1070bf1 0x9c1c447ab8f56)))))) (q (q (q (q (q (w 0x94e129857a974b 0x2c6a5d3c42109ad 0x21dc59d4ba98366 0x13c07d81389757) (w 0x5a60b4834a975b 0x194a5d7c5ff0c71 0x1afc2514bb184a2 0x9fc2a044a38c9a)) (q (w 0x18d631a846e8d7f 0x8ac11782630415 0xe601c822a9767 0x2ed60dd81d30ef9) (w 0x19ca5dbc1550305 0x161a18bc3170482 0x8a2339c54b0a5a 0x17941b041f183e2))) (q (q (w 0x2eee10f85049773 0x92a4a2c5891289 0xbc4198833503ca 0x8ba5dec53f05de) (w 0x12a00ec019003a 0x2ee25dfc09f00c6 0xc241674bc183b2 0xcdc1ae4bc383d6)) (q (w 0x2f1e19585d6978b 0x12a5e4c1eb0c65 0xbdc2eb4bcb813e 0x2f3e0e788da979b) (w 0x193e14782870c9d 0xe341e7863f0415 0xd601a803897a3 0x11cc01b80310455)))) (q (q (q (w 0xf8c1ef4031806a 0xd61fa84850946 0xe60f381e505d9 0x1f8a1efc04d0459) (w 0x13d21fac7df0bc2 0x40417144a38a2e 0x2f562ab820097a7 0x2f5e24084a30fc5)) (q (w 0x2292125c53f0495 0x14fc36c48a58a7e 0x277629f89dc8db3 0x1b8247ac53f11e9) (w 0x14fc00446e18a7e 0x1ede29f87b68013 0x204a3fec53f0ff9 0x14fc00748138a7e))) (q (q (w 0x4e29f8012801f 0x279a158c53f0561 0x14fc1fd49e78a7e 0x1e1e29f878687f7) (w 0x2352566c53f1599 0x14fc59848d58a7e 0x297629f8a5c9663 0x77a594c53f1651)) (q (w 0x14fc4f441df8a7e 0x2d9e29f8b6693d3 0x259a5b4c53f16d1 0x30c084453f8a7e) (w 0x7243954109905a 0x1b42455c8ab0e86 0xa542bd49678012 0xc86190865297b3))))) (q (q (q (q (w 0x2f6e47d81b70edd 0x86c153856513c5 0x2f761c5847293c7 0x2ed43b081c90e9d) (w 0x4c0078966976b 0x229446a835892cf 0x77c0fa823c97bf 0xd7419888d483bf)) (q (w 0x147427c4be186c2 0xc04184865297c7 0x41c1c7847297cb 0x6dc0df870a97cf) (w 0x1d3c0e5870c8e17 0x7e45f1470b8e16 0x7944de82f097d3 0x2fae05180b8937b))) (q (q (w 0x84a5f6c38b1671 0xab41254213822e 0x55412542a18542 0x5d40b8808d055b) (w 0xcf419d824a97df 0x2fc60e98be08677 0x29e10780a70095 0x92a5f9c2c70da1)) (q (w 0x27c412543318662 0x2fd6294871093e3 0x2d345ca83f3079d 0x4b406e84db1452) (w 0x2f7a1f9c367095e 0xd64154817102aa 0x2fc62f28bf097bf 0x2fde2f281c917c1)))) (q (q (q (w 0x2c3429a88d50479 0xaa44524bf983f2 0x5f60be836117f7 0x15fa198c3350661) (w 0x12063f184810a5e 0x1b325b6c37316d9 0x18025fec11d0242 0x1a725ffc0d101ba)) (q (w 0x157c2ea4c0197ea 0x2ce42a08b569807 0x13244b34b578b56 0x10c42734c058986) (w 0x257c12544318bc2 0xcf4574495f8676 0x2ba638885010a82 0x2fd2603c5230e21))) (q (q (w 0x1a434e48dd91ba 0x30260e1814297eb 0x4744154c0b8226 0x18bc2824c0d8242) (w 0x1504280462f8a4e 0x1d9406c874a981f 0x25be4b785789823 0x1d3e3a786b50ef9)) (q (w 0x304e3b080d90e85 0x11ba60ac0fb0bfd 0x180c45f847107e6 0x305e5ba823a87e7) (w 0x25f260cc5dd1625 0x2fb42374c1b83ea 0x2bcc38186b117db 0x169c2ee87df095e))))))))) (q (q (q (q (q (q (q (q (w 0x2c143f287e70a66 0x20aa299c5990b3a 0x14022d3c10b0222 0x10f437c4af38aca) (w 0x2a7c2d34b058866 0x307e5778780983b 0x24ba610c44509d5 0x1be2497c5bd0992)) (q (w 0x24bc2724c238992 0x6f44358afd0bc2 0x10c62648430925f 0x11c2056c15d0159) (w 0x3f40aec4af15c2 0x30960d7872895c3 0x28d2613c3f91075 0xe345674a3580ca))) (q (q (w 0x14bc27b4acf810a 0x155c1254c298a96 0x30b6137818a9857 0x248a617c97d0495) (w 0x2c346174923820a 0x30be11c823d04da 0x30c60fc807f0a6a 0x1aea619c1d106b1)) (q (w 0x240c6174c358216 0x24ec1c44c2f83f2 0x30e61398502986f 0x175402b855f11bd) (w 0x2dde5bb86b69877 0x17fa61ec97b1109 0x28d261fc6cd005e 0x16743f34a358556)))) (q (q (q (w 0x1f9460c8c418f2a 0x1f8a621c5990f2a 0xa6438a4c45965a 0xc9449f8a57037e) (w 0x15ac3e9840b081a 0x1db4108855b0bbe 0x4144e38ac71626 0x2484238838b01d6)) (q (w 0x31142b687d90fa2 0x2c0c25785990fca 0x22d42cc87e5095e 0x14cc2cc87e50e66) (w 0x1e5462187df1882 0x12bc58184709883 0x310c3ef8c4101fa 0x1e543e885990fca))) (q (q (w 0x55c37c45338a66 0x25ee4bd813a9607 0x11c2620c05d0532 0x274a573c0fd15ce) (w 0x21e24e9cbe7071e 0x274c5ff83cf071a 0x274e0d68c4090f3 0x14ca620c1f91851)) (q (w 0xa8460b45338b42 0x301c1628883080e 0x1a9a150c2150ee6 0x156c281477380d2) (w 0x305e0a9882a980f 0x30d2621c4370df1 0x3ac0ae4c358222 0x5fe0bf8170988f))))) (q (q (q (q (w 0xa0c2bc4bdf97be 0x109c26e4c498822 0xd543b34c4b835e 0xa644c6435591aa) (w 0xbd23b3c1ad00ba 0x8545ab898d867a 0x313e50387f8989b 0x18ba628c197026d)) (q (w 0x1504388462f8b46 0x301e1c58c0698a7 0x230c0d9829906a1 0x216a62ac4270366) (w 0x315e40685e5095e 0x1fe2626c5ab1899 0x2b44465855b16e6 0x1e0415985f498b3))) (q (q (w 0x6340d781990e52 0x317620086f898b7 0x20ea62fc3a50a0d 0x1be2630c85b13b2) (w 0xc8254dca9b0986 0x7040be431d863a 0x1d2c0e184e482fb 0x318454d432190b6)) (q (w 0x1d2c0e1883b0642 0xa743fe432190b6 0x2dae25f8b6a9537 0x2bcc1254c618f02) (w 0x16ac19d82f5058a 0x3196128831698c7 0xad42a9833106b5 0x31a60d9895c98cf)))) (q (q (q (w 0x25be213829912de 0x1eba628c0f718a1 0xd72635c1e31852 0x2fec1ae4c6d914a) (w 0x31be53281e097f7 0x2fee0e48bfb06c1 0x135a5e4c1ed1791 0x9bc3fe4c7188ba)) (q (w 0x81c1c7898098e7 0x80c1c5898098eb 0xe924c0c50109fe 0x103449f4c778086) (w 0x271a63cc5690816 0x9f463dc27f080a 0x27f263ec56b04f2 0x270c45249fd80be))) (q (q (w 0x31f25dccbb906ba 0x291c27a4c7d98f2 0x257c0a9855712fa 0x15a4206840b11b2) (w 0x271a46cc1130a32 0x31fe2b583a504f2 0xcf42a048d991b2 0x236410f8ac505d6)) (q (w 0x6bc4b048d98226 0x2b163838a6492c3 0x320607b819914a5 0xbcc525c1af1495) (w 0x11c2641c1af12ba 0xe2c4104b7796ee 0x8bc31d864e9043 0x7143db463b9766)))))) (q (q (q (q (q (w 0x2db61b28b6c9767 0x3dc25f818f14a5 0x321e2588c80990b 0x28a402784170799) (w 0x4ec55284db0f2e 0x1b0c35b862901ba 0x2a96257847110ee 0x31b24e0c5df1381)) (q (w 0x158c2814c6d8392 0x322e205895e9913 0x15aa63dc21b18f5 0x31ee19d8c7b1916) (w 0x322e08382071281 0x2f12646c5a10fc9 0x7344fc4bc58382 0x270c4528c1e991f))) (q (q (w 0x307e3d9835d06c2 0x307c57781c10f01 0x307e3d98c8f0eca 0x16ac506810d1779) (w 0x155c60f87f9057e 0x323c3b2849b0b9e 0x1ecc3a585a10fca 0x313a5dec59913c2)) (q (w 0xd744e18acd18da 0x7642d087e51782 0x1ecc3a58bbd10b6 0x239a566c9e10b32) (w 0xb041694bbd8abe 0x1fe40758a129783 0x20aa509caef15da 0xb644758ab103fe)))) (q (q (q (w 0x126c5094aed8b32 0x7041ab87650f02 0x16843f28aed039a 0x1d2c56685e510b6) (w 0x13e2509c9e10b32 0x1fe2566c4f517aa 0x7fc27c4aed91f6 0x6c22f4bd58702)) (q (w 0x307e02285048037 0x13d40ff83eb0711 0x21a42a584f7189f 0x31b61d385090a1e) (w 0x323e28787950f99 0xdec4f4842d0b0d 0x13dc27a85bd0562 0x324649a87c2885b))) (q (q (w 0x1d8a649c8a10fe5 0x10b264ac7530a1a 0x10b62a588870b92 0x325e3cc807f1205) (w 0x32663f1850d0f71 0x306c46a853f0469 0x1cba11acb0d03f2 0x7ec5f1472f992e)) (q (w 0xc8450343818702 0x2f8e4f08c8c961b 0x263e0aa85bf131d 0x227a607cc0f0a09) (w 0x12bc4e44c97895e 0x140a4e4c18d16b6 0x1be42fd8273072e 0x298c5cf85550ffa))))) (q (q (q (q (w 0x281a2fdc51b0f66 0x23ec4fc87f90376 0x2bb24fcc7b31822 0x284c4f0835d1392) (w 0xd842fd885a940f 0x1fe43c089c9190e 0x29045038331114a 0x27843d98a130a36)) (q (w 0x272607b87808bf7 0x284c09589f90bf5 0x27842d087e51076 0x1be42178a0a8bf7) (w 0x5d40ab8153011e 0xfec3944a0782e2 0x2a943c0831b035e 0xb0407e88a1113e))) (q (q (w 0x170447d82d30ff2 0x2d6e3d9882910c2 0x1fe4643c0fd192d 0x273c1fd85f50636) (w 0x2f0439481c50f66 0x2d6c6408c830f02 0x178c4348c5717c6 0x278450985e510b6)) (q (w 0x8d43f243fb8bf6 0x1ecc3e685290b42 0x278441d83fb13c2 0x10b6296842c87f7) (w 0x1a722fac4410ce5 0x17ee0098009001e 0xe2339ca9b06bd 0x16641fd4039866e)))) (q (q (q (w 0x2a6e5fb876c87f7 0x27e25adc59917c5 0x3f40308b770256 0x216c45484e49783) (w 0x2f0425384bf095e 0x284c1fd89e116b6 0xac62e482b09783 0xd74141818d1305)) (q (w 0x1ecc0fe833106b6 0x27e449b81e900c2 0x11646368bc10ff2 0x2d6c1fd8a130256) (w 0x1e545ad435b93c2 0xd6e4f0835b0f9a 0x1a5c3618c7110c5 0x11c45bb86b310ee))) (q (q (w 0x11c249bc06101fa 0x24dc5764135826a 0x14ca49bc4210a1e 0x216c49b87cd191e) (w 0x178c2f28c5710d2 0xfec50989e106b6 0x1a8a1adc59916b6 0x221c2bf85bd0ac6)) (q (w 0xb427a825507d6 0x1434405854b09ee 0x32221fdc5090446 0xdec49c4937872e) (w 0xd6c2cc880c9273 0x28b4125435b93c2 0x92a4fcc7b30aca 0x29542e78a138aa6))))))) (q (q (q (q (q (q (w 0x20ea516c5cb0b7e 0x271228fc51f0a42 0x159452e49c5854e 0x158c57f4b5b8afa) (w 0x1ed63da824a95ff 0x956016825509ed 0x301a5bbc5bd0b99 0x80c2814bc18406)) (q (w 0x17641c589190ab6 0x301e43b88991242 0x29562df8a550495 0x13da636cb2d1919) (w 0x13242704c718a2e 0xcec36c44e18856 0x106620c84da9903 0x322610285ff17c9))) (q (q (w 0x1ed2615c5bf1855 0x1ed62e685570676 0x2b1a647c6510c71 0x30d661a8c9798fa) (w 0xd425cdc6551735 0x19dc113809d0162 0x19ac43d864704d6 0x18342af82051232)) (q (w 0xa542ff85f917ca 0x4ea04ec2cd064a 0x82c11340b1809e 0xc9c31e863904a2) (w 0x4bc1a883530bfe 0x2a9433f864901f6 0xfcc53080d101ba 0xd6c14a85c10362)))) (q (q (q (w 0x2764602420b895e 0x22d43ec426b89ca 0x18453e460d8b42 0x18245e1463d8362) (w 0x25de0d8897694c3 0x2a962e58c2b0b9d 0x2632602c54517b1 0x48463f498d8436)) (q (w 0xcf43d182f50ad2 0x30ae28c85a30436 0x1c0f18c371599 0x13fc10f83a4986f) (w 0x173a64dc56b0a02 0x6dc46c4c9d8aae 0x325c62387f6993f 0xd0c23581b7193e))) (q (q (w 0x216456387af06b6 0x2142ae86f0988f 0xdbc56646f1882a 0xa2e1458be4993f) (w 0x1f4435a88d90ea9 0x1b9c19281bf117e 0x2d6452b87150eda 0x2b1c2ad896f0e5a)) (q (w 0xe9c235863d0e66 0x12bc1ad82950f12 0x1cb63f1850f0842 0x236649288c11571) (w 0x744b7c9550fd9 0xe3c0844ca18032 0x21dc00e892108e2 0x1ba436f83250c96))))) (q (q (q (q (w 0x2b1c2ad8b5914ae 0x1f84396820b11b2 0x12bc1ad82950faa 0x1cb63f1850f0842) (w 0x172c55285911855 0x1cb454e87de9857 0x1cb62d185a10f72 0x223607b888d1695)) (q (w 0x1cb6636872d0c19 0xdec21c808f07dd 0x27444be4a9d8aaa 0x1d603a814093a3) (w 0x2632636c72d1919 0xe2427d498d8b56 0x25604a82590122 0x115a0b0c48b02c1))) (q (q (w 0x165417f80c9091a 0x18c41540c9858a 0xbfe2d48a4484b3 0x154222bc521126d) (w 0x17845e7448d8bc2 0x219e0eb88668aa3 0x2bfa2fac5e10be9 0x20b407249378a42)) (q (w 0x29162e08bd681cb 0x26f21c8c3670721 0x2c05649bd83ce 0x2b628789fc8017) (w 0x2da24fec4b715d5 0xd941ba4aeb800e 0x2bfe2f18c6686eb 0x251211ac51d0469)))) (q (q (q (w 0x105456749458b22 0xa8629182a0959f 0x2f7a5b4c38f17a1 0x6e45034bcf8376) (w 0xd62ba8034940f 0xb4c2bac59308c5 0x16de2ee85b697a3 0x2baa51ac1b91469)) (q (w 0x17945fd4aeb83aa 0xd9e1b38b6897af 0x29aa5b4c5dd162d 0x2ff46404bdf80c2) (w 0x13be27785ce97f7 0x271c53f804518f9 0x14942d183971436 0x271c02281849437))) (q (q (w 0x5641ed839b013e 0x286c42b85bd02ae 0x2da43d28a9d0372 0x21f643e888482b3) (w 0x6ac24d855b150d 0x7fc61a4885958e 0xd0c2358bdb05b2 0x1d5a50dc76f06b6)) (q (w 0xa5446c8a1b110a 0x22163fb84af0842 0x143c14a8ae50df9 0x286e3a484af0842) (w 0x2a1e20e805916bd 0x295a5edcc470efd 0x4fa61ac4af15ca 0x2404366811113ee)))))) (q (q (q (q (q (w 0x143c14a8c350efa 0xb6447581ff17b6 0x14642d183a706b6 0x2f4c0188b6c9203) (w 0x1b7c337864b10ee 0x2f9c5b640318dd2 0x190443d887717a6 0xc45ec83af045e)) (q (w 0x13d427c854503d2 0xc614a850f06de 0x284a1d7c8af09b5 0x284e2e585cf0b7e) (w 0x1ed42df8c1b0495 0x1c0c358892097b7 0x6b402e813c986b 0x319e3858c96988f))) (q (q (w 0x3ac1018c7d0a01 0x168c1a18a6f1232 0x8542d58ae898fb 0x16242c882f495d3) (w 0x308e2618c229947 0x62c0c380ab1605 0x328c2e685551846 0x6f45ed820d067a)) (q (w 0x8363d9830b0eca 0xf1c28184030ad5 0xe6c10b804b014e 0xa842038b98814f) (w 0x92a150cb731672 0x290452a833b0192 0x145c15f85ab131a 0x1fe447d8be2878f)))) (q (q (q (w 0x17044974b0393c2 0x65c0d187810eca 0x29243e6492f8e96 0x11c407583c69493) (w 0xf1e3d9845908d6 0x3225ccc55d0721 0x290419d824b0b7e 0x32628d82bf131a)) (q (w 0x257e19d8a0912bd 0x110c54e8c2309c5 0x2bc420e868e9413 0xc7c19385d104a2) (w 0x1b8c33f835106a6 0x143c31286271306 0x1f34524829500c2 0x1d2a128c82910c2))) (q (q (w 0x2784581835b171a 0xc94497887c971b 0x1d2c07e815d10b6 0x21f64f08b0306b6) (w 0xaec1cd821d1871 0x146c5ea8a411056 0x110c3b288eb1416 0x23b461e87290346)) (q (w 0xc941a187cd052a 0x57442d8b6b0f02 0x2f8c1ad887d10d2 0x2c0c4f0874b01fa) (w 0x5c243ecbe30f2a 0x70c0118663182e 0x23b610383908047 0x115c3948a9d0df1))))) (q (q (q (q (w 0x1c2410186811752 0xc945bb88cb1262 0x1ecc5f18c310f9a 0x12bc2a58b0310fa) (w 0x1ad2497c35b13c2 0x12bc49787650d96 0x1b2e58189e106b6 0x1b2c42d85e11619)) (q (w 0x278443e812b074e 0x31e437c46cb9606 0x1d942818a63153a 0x11bc35a851b0716) (w 0x1c1c10186b1117e 0x6fc46589310e06 0x57462a80eb0e52 0xc9442d85f1095e))) (q (q (w 0x1b2c43488a10f02 0xd6c1a182db10fa 0x22497c9e11606 0x6040ab80931602) (w 0x8c0ba81710b4e 0x10dc1f740238386 0x2c009855506f6 0xe5c1cd80971056)) (q (w 0x146c2818a4100ea 0xb842ea82030ab6 0xd4433b887b1132 0xc9448b8729034e) (w 0x30c43e68869052a 0x8c3b281c30f66 0x1e0449781c3183a 0x2f8c43e86cb1142)))) (q (q (q (w 0x1d64f0835b1606 0x140c5208b5b13f1 0x1ac4237838b0a2e 0x232c49887030406) (w 0x2c0c1928be30f66 0x278442d84af06b6 0x141427782d68127 0xe2c2e585890b22)) (q (w 0x80c38186b108de 0x12bc5f189311196 0x216c04983430be2 0x27841ad8b03064a) (w 0x30bc49d8ba48127 0x313c638409797d2 0xfbe2a585e10a2e 0x1d45f1845910d2))) (q (q (w 0x2ec2277c09313c2 0x195c2ff822f05f2 0x116c1b98b6d0752 0x2245df882a86e7) (w 0x1d940b8817502a6 0x117c056816d0e52 0xd2c237838b06e6 0x1aac358892906a2)) (q (w 0x80c10286810c96 0x40438487010e06 0x232c49881c301d6 0x21845c6889f1916) (w 0x1e0404983251052 0xa543788b031142 0x20ec277850f06b6 0xd21b9c9e100ea)))))))) (q (q (q (q (q (q (q (w 0x117c1a8834b02da 0x1aac3718677006b 0xea6333866b10f6 0x143c1d98a87076d) (w 0x1aac37380348767 0x1a6c34986990d02 0x41c2368b6d0766 0xd614a850f0202)) (q (w 0x18ac0b282f9029d 0xd441a5864d018a 0xea433b837116da 0xb8c63a866d10f6) (w 0x1bc41b984b9006a 0x21842e0850f052a 0x24c26a83251052 0x2c0c1ad84ef1142))) (q (q (w 0xd64f080751076 0x14cc0fc8509012d 0x2f8c22c80350f9a 0x4da01ac9e100ea) (w 0x184433e40758346 0x23ec3064093816a 0x82c3fb4097874e 0x2b841e087f50f76)) (q (w 0xbe60c68c96818b 0xd0c2358ae511fa 0xc942578749052a 0x2284395815d01d6) (w 0x14dc06243738e6a 0x14dc1b943a986b6 0xdce1ad83a90e62 0xea602d81ad12f5)))) (q (q (q (w 0x1c942988bd502b1 0xa543be84a70752 0x14dc42c88a1113e 0x1f243f9832501fa) (w 0x25c1b987431826 0xd423583a70c1a 0x31204bc35b0686 0x286a062c35b165a)) (q (w 0x1cc439a8325165a 0x23ec1ad80c50e7a 0x218c38e869a818b 0x14640188879083a) (w 0x227c2878acf0972 0xc9407e8b2d10b2 0x21543e487f300c2 0xf040628743106a))) (q (q (w 0xd6c04b872d11f6 0x23ec3964031806a 0xd6c44287ee812f 0x1c7c0df8c96818b) (w 0xd0c3bb883918aa 0x319c3a74159864a 0x1a0445f8ba90d6a 0x156c2ec87090e0e)) (q (w 0x3ac0ac8901158e 0x314192889f1142 0xd6c257834308d6 0x325c0df8712818b) (w 0xc943b580eb18aa 0x1f2c3dd88a102ba 0x11ac2578b2d018a 0xd42062c35b0686))))) (q (q (q (q (w 0xc94480415982d2 0x1994239416986b6 0x150413f827d037e 0x271c28087250716) (w 0x8a4117820300be 0x168c28c82d903d2 0x191442c850f08d6 0x56433b867b10ee)) (q (w 0x22843be81690ec2 0xc945968859052a 0x31441a87c90fe6 0x22d41ad872d012e) (w 0xc62018c0350062 0xd34142828d179a 0x1ca204bc1b1170a 0x18a40ba89610372))) (q (q (w 0x322062c4710d6e 0x1e043d9845908d6 0x25c19287f90652 0x3641f9867f0e0e) (w 0x37c3f285c1095e 0x326430803506b6 0x13645ca841312c9 0x18a4361813b09b6)) (q (w 0x1841e386b710ee 0x7fc60680c91076 0xc9419487f90f02 0x1c1c43482d9012e) (w 0xfcc3f2820b0cfe 0x37406f81b101b2 0x218401a85c10e96 0xd6c25787cd1052)))) (q (q (q (w 0x115c1018930812f 0xc9425789390df2 0x152c5bb852d06b6 0x562064c8fb0ff2) (w 0x254434083031012 0x6ac24d85ff0d9e 0x36625780e30d6a 0x13d41c483ed02e9)) (q (w 0x11642a580c90a2e 0x22843c08765036e 0x30c06c80e5002e 0xb2c09588611052) (w 0xc9444f8035020e 0xd6c47d84af0ff2 0x60c0258c168193 0xaec137826d080a))) (q (q (w 0x10bc05d80bf011a 0x1ec54e86f9014a 0x255400e407b836e 0x20ec210850f0776) (w 0x3154531872900f6 0x32443485f1052a 0x39400b801f0032 0x41c3c080d90eca)) (q (w 0x227c45080eb0186 0xb2c47d87f9064a 0xd0c04b812b18da 0x1f3442d84af06b6) (w 0x11ac01888611052 0x25bc1174019806a 0x1ee5b683b28063 0x6204bc1bd09cd)))))) (q (q (q (q (q (w 0x157c47e40c996ba 0x38e616893e81b3 0x13ac272843b1845 0x308c27340e58386) (w 0x28c43f24169837a 0x32401a874b01be 0x32407280188417 0x10cc37c40e58416)) (q (w 0x155404c816904ff 0x10a42e7817503fe 0x1ecc5528a630486 0x12e4236807a8577) (w 0x24a45f382e30bae 0x19ec43d88771132 0x1fe419281590cee 0x1d94069807b91f6))) (q (q (w 0x143c63686f10576 0xd6c0728869052a 0x135401a81c30642 0x1f3441488610032) (w 0x396105812b0192 0x82e3c088a115d9 0x39663680c901ca 0x28246518b110131)) (q (w 0x1ecc606833b0432 0x9c437c4219837a 0xea43948a9d140e 0x8643fc832501fa) (w 0x554415824b1662 0x5c40ba815702a6 0x86614a87b3037a 0xca41a886ad08e1)))) (q (q (q (w 0x9c607b8197097e 0xaee15f8c0d1319 0x21ec15d87930ff1 0x143c125822f0c82) (w 0x5c441d815500c2 0x9c43c081bd0432 0xb640f481fd03fe 0x1ecc01a874b1822)) (q (w 0x1f342f2880d052a 0x6407285e110d2 0x190210ccc6d0192 0x2afc00e8271916e) (w 0x25215dc50f113e 0x1b8c33540958aae 0x15141718bd90643 0x2afc39484fb084a))) (q (q (w 0x5c0ff80890056 0x143c0b182cb1052 0x2dc1f4809886b7 0xd6c2d3814109c6) (w 0x73c0ba8459012a 0x8c41d82bb094e 0x1fe419288a10f02 0xb2c0b1821911f6)) (q (w 0x1794406829518da 0x20a43e685e110d2 0x32400c80e5006a 0x140c05582208047) (w 0x10ac63c8397081e 0x198c415800b0026 0x24e42d38c23122e 0x302c0e1851b17aa))))) (q (q (q (q (w 0x143c378807a8017 0x20a4430800b1076 0x1f342f2880d052a 0x6407285e110d2) (w 0x1d94069821918da 0x82c01a80c90046 0x29dc005cc6d0192 0x15a41d24019991a)) (q (w 0x643ca800a8047 0x6643a81748017 0xd63e4850d10b1 0x1ee49a8ab71921) (w 0x24842a18bc10bb1 0x1bb444c8877095e 0xef41f28388812b 0x219c0c089168157))) (q (q (w 0x70c0b881750132 0x2e2cc800a816f 0x236a064c39b06d5 0xe2c28240d38386) (w 0x3962d588771242 0x60637d88dd0541 0x22ea105c27d16ad 0x86625783ad0762)) (q (w 0x18a443b86cf1689 0x12bc10c813d0c3e 0xaee2d9883a8433 0x1df439289e31425) (w 0x18e406c865286b7 0xdce0788a5281b3 0x11c21d4c68b0c69 0x249a1d4c3a901f6)))) (q (q (q (w 0x2e1447e86771732 0x11ba1d6c4af0362 0xec626d84170722 0xece4238b69107d) (w 0x21641e3c5dd0b65 0x177415d43e990d2 0x300c34743f3906a 0x1f341e387c8881f)) (q (w 0x18e4530870888b7 0xdcc47e85ff0ba6 0x13c14a81b1095e 0x2b445cd437380aa) (w 0x197444c86cf1786 0xc9c310861f0c52 0xdcc47e813d063e 0x211414a8373895e))) (q (q (w 0x2cb456188151082 0x2b1c2ad81b10016 0x2d342098c8e88bf 0x12bc568863d0bb2) (w 0x18a4367861f1132 0x13be0d88061027a 0x4f4310865d1786 0x20e4412885f00c2)) (q (w 0x14b6563855b0362 0x6c44bb8821136d 0x6c41b94531852a 0x204441b8373852a) (w 0x117c596852d0a62 0xeca22fcac70ab6 0xe2c079452d9586 0x7a434b89c709f2))))))) (q (q (q (q (q (q (w 0x26dc4c186250406 0x143c0308519027a 0x1774615877881e7 0x14643f8883f186e) (w 0x14044be8c7a8a67 0x8bc075820303d2 0x188432181391376 0x143c03085190b46)) (q (w 0xedc2ab88b88a6f 0x9c4253846d12be 0x189c34c813901d6 0x150e030822f0c92) (w 0x7a44be899317f5 0x14641a285430bbb 0x65c3be87a5031a 0x68c3b081ad0e4a))) (q (q (w 0x150c2ee82ce8a87 0x1df43b085370cba 0x143c28c87f30f4a 0x65c0d18533031a) (w 0x11ac005829501e6 0xfcc59683e9078e 0x168c005845f0a5a 0x113437c40f38a32)) (q (w 0x92c1cb85bf0b2a 0x16ac3d987a309fe 0x13d448f825b1272 0xdca22fc51b06fa) (w 0x152c434845f0ab6 0x218428d837d09ea 0xdce00588471052 0x12bc27788e50c79)))) (q (q (q (w 0x218428b854b04aa 0x12141b344ef9052 0x1f045c7863d04ce 0x143c4bb8421136e) (w 0x2f0c2778869052a 0x197434b86e30d9e 0x4f431086250c52 0x6c41b9883b00c2)) (q (w 0x21c2133c7f910c2 0xd4418d82eb04a2 0x189c10188770cfe 0xa5452489b70c3e) (w 0xee420e840e84a3 0xc041a2827108da 0x1a645e182cf0272 0x192432e88990c4e))) (q (q (w 0x18411786430c82 0x13f2138c50f052a 0xe1c23389f10b26 0xd163d98c81181a) (w 0x1be41b3c43309c5 0x2ddc27d83831846 0x9c40f483450aae 0x68c3c087290eca)) (q (w 0x9440c68197035a 0x2b0c41d8aa310d2 0x20a4430826710b6 0x3cc3fc800b108e) (w 0x11ac3e383ae81e7 0x156c3e584210362 0x2b0c0f087c3165a 0x1f142d1851908b6))))) (q (q (q (q (w 0x3ce00580f30f9a 0x2cb43ef85310fc5 0x146456183c70fb2 0x1f943ed87b90b46) (w 0x31ba079c00b01e6 0x14641e38743095e 0x99e44c82518b46 0x10842ad85790dbe)) (q (w 0x1d2456382950a1e 0xf1c39e8b2d0e86 0x1cfc2d185191586 0x2c079874b0e62) (w 0x9c63d3880081e7 0x1a8c1b9c44d08c5 0x16cc2ef84010872 0x252a1d7c5a30a4a))) (q (q (w 0x4da207c5c1101e 0x12c407b84db05e6 0x12165d9871288db 0x11b453e876b00ba) (w 0x11b623587c70f0a 0x6640d784850ed5 0x1f243e1842108da 0x252c2db87cb0a4a)) (q (w 0x1eec3de85df165a 0x11b600587850f8a 0x326c5468255145d 0x12161218557011a) (w 0x4843da856918fd 0x12140168c7b0b8a 0x6340cc897f0ee2 0x12bc6418a7d0e32)))) (q (q (q (w 0x1fa403084211596 0x11ac3ff880b0f22 0x9c456183c708da 0x14642078ac70b46) (w 0x146459689710016 0x1cda138c5a301e6 0x168c138840f9516 0x15942c2427181e6)) (q (w 0x22241c18a6888db 0x152c27a82550afe 0xae41af42558a2e 0x211c12a88688573) (w 0x1afc05d42558016 0x22bc26d84110786 0x2b342ad80250052 0x146c1be845f123e))) (q (q (w 0x1842108a7c8787 0x13be19886d888bf 0x13d412d81c5000a 0xdf448f83c3159a) (w 0x1ca422f883b0a36 0x211c3d9846b1906 0x12bc3a587cd0016 0x273a12ac2550ada)) (q (w 0xcdc2e5835f0b7e 0x6340cc81af0f02 0x1b6212ac74b04aa 0x2b3427a825b000a) (w 0xdf448f81c506ae 0x117c41d83c30a36 0x1ca4005884708d6 0x21a43e68c571906)))))) (q (q (q (q (q (w 0x20343fc82550bc6 0x16138874b01e6 0xdf448f8a191599 0x121428043c38a36) (w 0x303441586d9043e 0x26941e185ab1336 0x164c276846088bf 0x87c65182f50b9a)) (q (w 0x117c4cd8c0d1056 0x1e043b28337134a 0x140c68199034a 0x315c4348c830e52) (w 0x211c23582550bc6 0x20343e6874b0016 0x9c43fc85ab01e6 0x16ac2908a2c800b))) (q (q (w 0x22a451b42558bca 0x20ec02d80f70e52 0x1f34524813d026e 0x308c272445f90b6) (w 0x1794454878113b2 0x117a242c80d10b6 0x117e406885b0bca 0x14c61af82a30ff9)) (q (w 0xdbc0f4854509f5 0x2b44c1857b0a6f 0x143c0308297084a 0x20343c3885a8a87) (w 0x150c39485958f66 0x20ec31286e30d2e 0x2a8c434845f1586 0x216c00588470f9a)))) (q (q (q (w 0x654221872888bf 0x216c2f2848509d6 0x1be22a1c18d101a 0x16f40b4850707fa) (w 0x172c2aa821b04e6 0x1d945cf8aa506be 0xcdc2ca87290342 0x17942d587b30f02)) (q (w 0x5a60c6880d10b6 0x1ca455283350a61 0x1fe43d98169032a 0x634406885b0bca) (w 0x1d2c3fc800508be 0x2512002c0f304e2 0x28fc09e40f3895e 0x1f420b4c0610a22))) (q (q (w 0xdf43ec41958b36 0x9c62cd8a450fb6 0x1f4a22fc1690016 0x12bc1d845958b36) (w 0x4dc02a80f10763 0x21dc45f8bad027a 0x1bdc37686f50c52 0x5a422f850d0b62)) (q (w 0x12c625885f688bf 0x1455a845f0009 0x86c19e88b288bf 0x16c43768877154a) (w 0x6c43c883fb0ee2 0x263c40943fb8332 0xcdc390875d06be 0x14c439345b38f3a))))) (q (q (q (q (w 0x284c152835e8b8b 0x52152c3370b8a 0x1c00687af0572 0x1e19b82a50022) (w 0x86c2c884af130d 0xd7c3fe85cb04e6 0x462cd8754801b 0x4e41e180610f31)) (q (w 0x7943a882f501d6 0x18a443b800d03ce 0x14342d886f70dda 0x2c19b85b3000e) (w 0x166c3b640078b56 0x6341fd8007001b 0x1e0d281af0332 0x1dac38983370a61))) (q (q (w 0x63400387850f7a 0x1e0d781990362 0x1e343b786e10e2d 0x6640d780070fd2) (w 0x1e002845f0362 0x9ce2d8850d04e1 0x1732152c59b0fb5 0xbc215ccc810aa6)) (q (w 0xae21fdc1e703ca 0x6c42ca40f381e6 0x16c428882728b67 0x146c4e886d884e7) (w 0xb3c5e6863a8b8b 0xdde1f083768bbb 0x20c43428b8b0fda 0x17740f685c50be6)))) (q (q (q (w 0x1f6c422850d095e 0x192c2f188151082 0x1a6437688990c12 0x3c437b8629175a) (w 0x22fc19b80eb0262 0x16cc00582730dea 0x1422f818d000e 0x166c1e187d88b8b)) (q (w 0x166c3f145dd831a 0x18364d887ec8bef 0x17142ee85110bee 0x1bd434c85e30262) (w 0x117c2d9800b04e6 0x21dc59d8005000e 0x1400582730dda 0x460d28010800f))) (q (q (w 0x1400880070019 0x1455a845f0332 0x1cca003c005032a 0x14003800d8b36) (w 0xd341458350800f 0x166c00240118c72 0xd4414a83f48263 0x17fc0e3863904d6)) (q (w 0x4f402d80550e2a 0x1f6412686810c52 0x9cc0b48c810dee 0x1f543e987df0eda) (w 0xfec09887b90fc2 0x3ac07b80f101f6 0x16ac00280070016 0x9ce1398ab48517)))))))))) (q (q (q (q (w 0x18a409b828b0329 0x2c00282730dee 0x1c5409387548517 0x1db40d681a31902) (w 0x3dc1fd81310fa6 0x16ac145818d01d6 0x16ac1fd8c8088bf 0x16ce561875a87f7)) (q (w 0x1c542218b5309c5 0x16c09887df0fb2 0x1c22f813900c2 0x1bb443b86f70c52) (w 0x634005800504e6 0x6540028ab50516 0x2940c54131800a 0x247a22fc4c90517))) (q (q (w 0xffc05f45c58a36 0x13ea2eec0a50316 0x328a310c5550706 0xd7c2e587fd0436) (w 0x18ee0f485c48c6b 0x14003859b0fbd 0x18d40f28ca2800f 0x3dc3b683370b96)) (q (w 0x1c5231ac5e501d6 0x18402d87d9146e 0x17942cd86350272 0x9cc37b8629156a) (w 0x16c386463d8016 0x4f409b80f70ed6 0x18f40c681c903b6 0x9cc37b8629000e)))) (q (q (q (w 0x1e098800b000a 0x4c61ae8c7306c1 0x3400280070329 0x181c2374005800a) (w 0x2dcc1c5855b000f 0x140edc4af1672 0x181c0f7885a8c0f 0x2eac30f4607800a)) (q (w 0x181c53b87f88c7b 0x231c37c4607800a 0x172c2c785bd0c87 0x28b2270cc1909c2) (w 0x1502324c7b30b56 0x16442808711131a 0x150610a85ab0b96 0x7a43108c2315d1))) (q (w 0x1e040758847059e 0x18860058c1901ee 0xd3402b8291175d 0x189c33c813d06a6) (w 0x218431086610cba 0x71c07d80f11052 0x1e0443487670e52 0x78cc1901ee)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555024665588318212),(2,76471199675180136859615252),(3,60479448473670),(4,119860593524869),(5,16979255381),(6,98966248038424),(7,119860593524871),(8,1000352269977598010409013837856),(9,119860593524883),(10,657604719426961424),(12,887303695330680976),(13,12544200348018799616005),(14,10920940892388331790341),(17,8818507547517941833862),(22,1062977067489263784),(24,2292169806059954773563903186337800),(26,8855446054064213532768),(28,1107991623487479967),(30,122060220211335),(56,62871559003799854209179781),(58,10330469431197724491796),(61,1080973873006977129),(65,900812294652559497),(66,1860048774350102601),(73,97019248719316160239206408),(74,13909889920022704799799),(75,9445746397715199418525),(78,84566322047582944556201748295585679799017740959793156),(83,594281343970872493833219801223),(85,954878033323925636),(86,12101573059248096878609),(88,10330361346455935041543),(89,421967749017640905964235219188644524998660),(91,557134680311587293981375144068),(98,337586529576672148214307416949698718801942),(100,905332937381265540),(105,9445818456958035026073),(108,8194373286364155847656212084916256),(113,549703412597462412191520178318),(114,15238055540614094397527),(116,10330559509787811454981),(118,983009019136208714960300400665),(120,12706325281765438015544836349687378630306722494120051645538324),(121,7748506939099349374149895295606871),(132,16321605477540953281576964),(134,9150409303414520447096),(147,95118494507153),(152,1153060605781098656),(154,28412966638541544515338248),(172,11806208975237974040597),(173,9224227823600260079763),(174,436896996973273110),(176,1004404982089474194),(180,4464440851152645595156),(189,28412044404924499362005014),(190,9445602253386978418841),(191,860275500429582487),(192,596751783735744091855202230404),(202,100067638714422),(237,100616656134231),(238,16577372324),(239,574462515393227964764774408328),(240,16712057064),(247,16711606441),(248,6004316231097827095129925926305796),(256,810742502202318980),(260,1324083581899038726),(261,1080995315027730601),(262,2821381866274285271420543330224502978755665973),(265,855784545856987271),(268,31737881825087617392386068),(272,819750800968704134),(282,1139516820744904866),(288,1806001728584532012),(293,102266259734690),(296,14094452019919221088280),(297,111225344837124888237309997),(298,76473450434689253334507682),(300,74959046177398833338679416),(306,1648379043718479921),(307,15238150152489213288472),(309,77379554395491928366112820),(312,9334863215757930168392),(313,13873091053102629331028),(315,8191178623676855869590),(319,74961702832839809553277048),(325,67103020796430335752716433),(336,8892294523811706249378),(338,116560313131092),(342,6420241645857945133211),(344,9445872508949119770786),(348,76473782548130276459143318),(349,9445840978804395147336),(362,27718000734),(367,19647332212727234408218646),(373,104465886920854),(377,2892057),(380,5050914270235864887768793306284065),(381,1878035133500973082),(383,15973671113),(395,307041168638452088749129302044),(396,307041168527758110209454997532),(398,14905446628856175190060),(400,3023159),(401,11806208971389683367967),(408,869299743725289634),(413,860288145685758111),(418,614082641537726133438724153464),(420,26296534901074886576562205),(423,240188780329896536974230421536),(426,636375536251859229494211821730),(429,5192923329040751628323823634595856),(433,80273342496835),(435,1013431975841890449),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(441,1794261),(442,32039854985043498058162180),(443,1459217412196442116),(448,13490266245),(452,954875284611965060),(456,2878016373705731522564),(457,6653437518338606477285825278181382),(463,999917328669073543),(466,963883583378350214),(468,122416357232313820437348377),(470,153823748502460996121088884052152757043204),(471,626472924329176478631333077056),(472,58492968678424515818731843088990388228),(473,9335007374927008104532),(474,12101681149487780249668),(480,1491011),(481,76472417308923187992723613),(483,1139547611433074913),(485,12396716470724299653136),(486,168797668150216573936684183442075429158916),(487,15053020595190753755202),(489,923326993851793540),(490,1008928925903593630),(491,932334193106534532),(493,986377388634980484),(494,119860593524899),(495,10921089541962830520358),(500,76473634969701022371283040),(501,140754468577477),(503,9335137992516516249781),(505,626472924587516459102948294728),(506,9482765963555997745204),(507,1720568578212225056),(508,9150490359409638965264),(509,100616857968790),(514,554661822473859659052858130574),(519,9335174032854379659288),(524,12986944728737727643665),(532,140754468380836),(534,9445872508949656772770),(536,9335137992516180377759),(543,72845344589573134576918664),(552,1108007568822427798),(554,77380587593332631719485609),(555,132505044328614),(557,76473634933637040980099112),(559,68009715161141307633746065),(566,9445818460806795624623),(571,12618009843414642122777),(573,122060220711062),(576,633897237842002364171157372980),(578,76473708580975357479878686),(580,1891563526716874778),(582,9335137996365679403184),(583,9224371956382669463709),(593,16175169732),(596,14610298741271156064322),(597,12986944727088862855199),(600,3579060181061500870676),(602,12986944721041146249247),(624,633901772974199536445841203320),(631,869295344940499094),(632,128107400544421),(633,130306423799973),(638,100617260753055),(655,132506788495432),(662,1139521214697177172),(664,77380587377136756774404241),(665,2821383228732757916263565116750448362827202590),(667,7315431461),(671,102266125492391),(672,633901773527687417154443141270),(673,626472620695350128475166220313),(676,1639378441399271468),(679,132506721886381),(680,9335137992515777699993),(688,1648379043718479918),(693,131957436039342),(696,1720437185498824753),(698,1745075),(714,105565196853312),(723,9150301217023463555192),(729,117108457930780),(730,140754200477897),(731,139104932864213),(733,139104932921569),(738,14295834788),(740,140754468872379),(750,512564606734553706001419346056),(755,16712081633),(757,136904298913985),(761,1751936540138848260),(762,1139543211977023664),(763,131953475919984),(764,1787965337157812228),(765,981897982156275784),(766,1878015339741216787),(767,1823994134176776196),(768,1842008532686258180),(769,3514711),(770,1697892797337960480),(771,626465366365813317988075880468),(772,3547445),(773,227052842434582),(774,99139776030338931602563080),(776,3481873),(777,3547409),(778,32038674249289998237229062),(779,14499618272979467206722),(781,1585320401255530525),(782,117111478567046),(785,3449113),(787,3514649),(788,3547417),(790,3350811),(791,9187442428990119526534),(793,51509734935509093791482097238045409284),(794,42041399386758956268380932116773543959),(796,1819512527936544812),(797,14295834661),(798,154487893975062),(799,3350823),(801,74961444555905329373192312),(802,3449129),(803,3481897),(804,77380587624862778524098680),(805,3547433),(807,14610330271413866733609),(808,14942340130748496445506),(809,1819512527466643500),(810,1842030525603495980),(817,905311496300576903),(820,3449143),(823,3547447),(824,3252551),(825,77380587377136757244182688),(826,80273342496875),(832,3547457),(833,3252585),(835,609136624922052027832320966790),(836,25390246427791075900964868),(838,756685010740740136),(842,4169450589554852831249),(843,3481929),(844,3514697),(846,900800198816596040),(847,14610298737421724516418),(848,954843394345042004),(849,981897982156210240),(850,1134987379439861884),(851,1080944183911415920),(853,3416405),(856,3449175),(860,981902380337037398),(861,819735405523927094),(864,684627416702812184),(870,1008886589873487968),(872,810728206269186100),(876,104465886970006),(880,1153027618351866001),(881,3481969),(882,1044952225498603656),(885,1441187618913443888),(887,3449209),(888,4169432582853663203376),(892,1117012568181407864),(894,34156213156235533949059120),(895,1396163717603188767),(901,725163654659670032),(903,1108013065172205703),(904,127556637876393),(909,14295834771),(919,1044928033221836824),(924,1153060607123661005),(925,210560637919254),(931,981897982155882520),(947,34154847921514998585786385),(948,711649014467035166),(953,72541784865505680842326128),(954,689133764974657566),(961,8560158537849188262024),(963,9335065917328345809041),(965,62870599741582824055120008),(967,140752589545632),(970,1482921),(971,12987016787981436035104),(973,105181121517887267174752284),(975,118210990121107),(976,12148048019),(980,12148088979),(981,4464580475937247166496),(982,1585320401323090000),(984,16846069956),(986,76473782286916550269329565),(987,9445602261083559821457),(991,111225344864159680946511889),(1003,7047444454062500708488),(1013,135255903748135),(1014,99136086640987943144554504),(1028,14905446628855839596585),(1031,1157562001754161216),(1033,869296994543485073),(1035,14647012062339038109700),(1036,1107986125593714823),(1037,436899197338763296),(1039,123314603042287727034376258),(1040,16710688807),(1041,16980476083),(1043,1130538760830238870),(1045,1116972980930379896),(1046,67),(1047,10330320812410021150725),(1057,981901280825409620),(1063,1153027619761291439),(1067,1008926177124515936),(1070,1013397337601654920),(1073,99135754491495030840434713),(1078,1107989974220185750),(1079,210013029589023),(1081,28412966809682178847457288),(1082,108313439240333),(1083,3383639),(1085,3383607),(1087,170980568129567),(1088,170427993677865),(1089,130857454428326),(1091,140754468946161),(1092,140754468872411),(1093,28412966809682178847457300),(1094,3468379734761185419272),(1095,23019110462),(1096,74959046136860937992806449),(1097,2056405),(1098,140754468831445),(1099,1396163717401862175),(1100,3383679),(1101,7822108621017824526366),(1102,16712122537),(1104,5838921759),(1105,1067469668241768532),(1106,869299742987010207),(1107,869282149525799048),(1108,9150310206077084893214),(1109,869283245211238424),(1110,29319919505397767626555414),(1112,4058720597062372016160),(1118,1108013066112016550),(1119,3514721),(1120,2892097),(1121,1445708813008764960),(1122,10921089541962360733732),(1124,29319919473864323226796064),(1125,210013029670967),(1126,106389641590200916993515552),(1127,423374103261872160),(1128,57429843203460139597349006),(1129,2023605),(1130,869296994543542434),(1131,1441187618577842208),(1132,3579060207452061827103),(1133,1153054010859135136),(1135,19948973304261589440970756),(1136,17181942001),(1137,140754468831411),(1139,262470492037476332793191841836),(1140,17181909207),(1141,1482899),(1142,193140409412957765198275559428),(1143,1761493),(1144,869295344739147911),(1145,1139531116677685405),(1146,105015844151461),(1147,140754468872397),(1148,227055460081686),(1149,1499317),(1150,4058707070319363227680),(1151,6641553030194527731764),(1153,127554691555464),(1154,21542936680),(1155,116010759012502),(1156,1139532766213980314),(1157,194070111248406),(1158,3579091736498750619670),(1159,436896997979717654),(1160,1153027619291373721),(1161,26296534932603932728623129),(1162,11806353092076122857501),(1163,905310946544763025),(1164,170428664832038),(1165,227053513662502),(1166,1008928926440472731),(1167,127557644656804),(1168,188022998622278),(1169,47833118335007),(1170,1441205211434975263),(1172,3449161),(1173,257520848090832965900827885576),(1174,257520848090832965900962103304),(1176,51681207705638),(1177,31435539689723368883929156),(1178,1080973869852729385),(1179,135256105148617),(1180,139103791849673),(1182,23690199102),(1183,549703412597448901392638066830),(1184,423386197419933718),(1185,25637150814),(1186,1720513058646966366),(1187,968373436358566035),(1188,51681409032230),(1190,12987016787982039982112),(1191,1589806406750928928),(1193,279803768724151286813908172808),(1195,279803768023161519357078847496),(1196,10330424396850718212115),(1197,1261090910939324424),(1198,12987016787982039646225),(1199,4503148070054836992469201363058833),(1200,10330613552982870114321),(1201,1441249191900200992),(1203,981897982156111924),(1204,99136086609449551411879944),(1205,99136086609449551411879961),(1206,72541747719780215866728457),(1209,1481701871268839432),(1210,8707655931444088512657),(1212,87971467501701),(1214,139103791587492),(1215,864776896871931929),(1216,9076870068525601316886),(1218,188029843808343),(1219,846822924968054183076010115159),(1220,10330424401798990340103),(1221,14942159953224739758086),(1224,10330505461644010881029),(1225,127557644353669),(1226,1445673074249875464),(1227,10330505466592283009046),(1228,87971601817747),(1229,1745029),(1230,53330676514847),(1231,959367336615452819),(1232,7859137221553789517971),(1233,4868332964281059952614886513688712),(1234,1745043),(1235,117661971955765),(1236,120407261962397),(1237,999917329071923353),(1238,11806208974137992675345),(1239,4169450606599027941417),(1240,1744965),(1241,14430150852),(1242,210012559908895),(1244,89464347903039054343880729),(1245,89464679944432381115809817),(1246,9076761955201610662040),(1247,10330505461644010897425),(1248,139104932602037),(1249,1153060604975915181),(1250,72845455265533977341075592),(1251,16711729318),(1252,9150296695277598482455),(1253,900799093062967305),(1254,16712122569),(1255,9150454357554480742416),(1257,34154847921516098097430545),(1258,91819959591047),(1259,423386197419876374),(1260,1153045213423935648),(1261,210014103412791),(1262,9445818439363231744159),(1263,135255903486023),(1264,249),(1265,1085468127255584913),(1266,2056373),(1267,9335137974922383736992),(1268,981897982156251301),(1269,207264250781718),(1270,436900847075967008),(1271,9224227823600260079773),(1272,6420241645858012258461),(1273,16913170553),(1274,47832447049750),(1275,135255500595335),(1277,12101951378660031799304),(1278,1585329197751197713),(1279,136353669947512),(1280,132505581174950),(1281,99135754491495030840434705),(1282,100617260548231),(1286,12148162693),(1287,74357793419942941401956521),(1288,104465887019183),(1289,1153060609002422434),(1290,1044949476249239687),(1291,100615380787239),(1294,14295908553),(1295,8855391997672062066729),(1296,869295344537821334),(1297,7896021713497137275014),(1298,1396149973036507155),(1299,9150589481488032718968),(1300,1585320401255964704),(1301,10921089541962830520356),(1302,77380587615855579269357730),(1304,17181941941),(1305,1396146123806261255),(1306,6383334645262242160775),(1308,170427993546777),(1309,968387732626989206),(1310,9150553421901131186296),(1312,139103791653037),(1313,980480551227314684194674253890),(1314,1139518469944770612),(1315,108312969494662),(1317,10330613552982870097937),(1318,4464580457792821968916),(1319,13577871053491303743536),(1320,65893578449967793822720146),(1321,3468379716618840883220),(1322,626473529050466816410596507810),(1323,279807698175895012606894129200),(1324,28991799358),(1325,227055459901495),(1326,1139540459775164578),(1327,292766964819296278),(1329,17181941979),(1330,25637544030),(1331,122060220317767),(1333,10330568524683177787400),(1334,118208238657683),(1335,170428664832022),(1336,227053513662486),(1337,154485746229270),(1338,14942340134597927993410),(1339,2039977),(1340,188022327271455),(1341,1482915),(1343,9076843028242515689606),(1344,1044949476249747589),(1345,1080973868241920017),(1346,999917325649100932),(1348,112710680551569),(1349,139104933036225),(1350,131957436063918),(1351,1108007568553951303),(1352,981886983952621719),(1353,1697910392141512736),(1354,12986944728737324990481),(1355,12986944728737324933137),(1356,9445746397715132653728),(1357,5132006761078974153860047088025630),(1359,110511657263237),(1360,9335065917328211591328),(1361,16980517089),(1362,140754468323490),(1363,7932924198398115102855),(1364,63778253305456582278062212),(1365,720663361822457991),(1366,87421443252359),(1367,968361891083722887),(1368,10738671751),(1369,16980590765),(1372,12986944724889504325663),(1373,140754200477937),(1374,720660063086321797),(1376,1108003720128938134),(1377,1745097),(1378,28724551774),(1379,2040046),(1380,1860038328989442073),(1383,4169432582853663203336),(1385,68010268423848631332905102),(1386,1540278906014588953),(1387,74960153085634294752362616),(1388,13221929094),(1389,10330613566177009647636),(1390,12544222866020157857817),(1391,14698586267),(1392,436896996973273113),(1393,129757943079113),(1394,2039919),(1395,423386197889835033),(1396,594281344745698800822033571990),(1397,58337533764408135539343493),(1399,3579082729297818148893),(1400,111225344864159681416273961),(1401,1108018015054979238),(1402,1153054010859307209),(1403,14295834757),(1404,108312164221061),(1405,11806353092075787296797),(1406,139105000104161),(1407,76473450488728050145239202),(1410,9150598490336890331256),(1411,131957436039345),(1412,118211594469526),(1413,1697904892972556313),(1415,139104396050596),(1416,16980590797),(1417,17181909161),(1418,123708011389078),(1419,17181909193),(1420,108312634007685),(1421,11806208975237504303121),(1422,104465887019174),(1423,1108007568553951367),(1424,1139534415682609305),(1425,9076798001593969795207),(1426,1720428389808480311),(1427,238048629940246),(1428,1013429776952729733),(1429,20871848040),(1430,16980582641),(1431,206716307120201),(1433,1396163717401862169),(1434,1860034479021023257),(1435,12986944728737324982289),(1436,13289054377),(1437,188022998622230),(1438,235851553103894),(1439,423386197889835039),(1440,227054990139423),(1441,176477455261727),(1443,3210026236890128318495),(1444,2039991),(1445,10330568530181138620424),(1446,1585320401457225760),(1447,12876304794493026664514),(1448,47833118138393),(1450,139104932864215),(1451,131953677680809),(1452,111225344864159682557190192),(1454,16980582625),(1455,262470492037476332790507159556),(1456,140754468643017),(1457,1153045213625196697),(1458,130303739035805),(1459,8781695123063431332009),(1460,139104932864201),(1461,391848903789715476),(1463,1108016363505901737),(1464,61661563200969706373775492),(1465,15973408937),(1466,963883583378350217),(1467,16980476123),(1468,130857454321735),(1469,1540282755446136851),(1470,3579060199205053530143),(1471,1441187618107940889),(1472,968361891486441608),(1473,15089914069593136472110),(1475,96716463884617087231197205),(1476,16980582593),(1477,12987016787981905879113),(1479,871608923411475771952847912968),(1480,17613609726801645310645872814238875652),(1481,11806425149670295044137),(1483,14610330274165867102252),(1486,12986944723789992796192),(1487,139104060448961),(1488,100617462030486),(1489,119989097627488584571437060),(1491,12987016787982040137801),(1492,11806353092076256960529),(1493,227055661408278),(1497,9445602261083559813265),(1498,869283245211238428),(1499,57430876234641815261855886),(1500,633901772974109453457707761823),(1501,1108013064971018375),(1502,2292187139941215097370564656316460),(1503,59847953106113079178043527),(1506,1153027619761152153),(1507,210013029621815),(1508,51509734935509093791522631834990166022),(1509,59847953106111429574983815),(1511,7121204409860025983127),(1512,1745077),(1513,1396163717401862163),(1514,127556839186565),(1515,9335065917327406284959),(1516,111225344855152482161532969),(1518,188029843726358),(1519,84628017435285879810891796),(1520,9445602261084029599904),(1522,14905446628856040955950),(1524,13154820265),(1525,53199193144132843315757192),(1526,1540331689216819287),(1527,6420196608762159800465),(1528,76472859994753809337565341),(1529,6752319077325906935860),(1530,60452526669359389095264328),(1531,76472859994753809337565343),(1532,7416460411876467294344),(1534,8264965591174996852832),(1535,15089819494548301324294),(1536,59848580340443732211957832),(1538,111229919670200760267186217),(1539,8377402759253773450245642115334199),(1540,123705729687702),(1541,123707340349593),(1542,9150409306713055330424),(1543,1108017465299157158),(1544,9150287705672744869909),(1546,122406949266701350246432772),(1548,139104932864169),(1549,139103791587497),(1551,1108013064970756231),(1552,1153054010858799249),(1553,9150598493085333971064),(1554,9150233644883486449689),(1555,9150202119684417191952),(1556,139104395534500),(1559,1139538261221646472),(1561,869299193499590801),(1562,210562986991686),(1565,519970233481413762000324896781683858153478),(1567,1002799137054100239357063610372),(1568,139104395632809),(1569,74961702832839809687953528),(1570,1139547607002906676),(1571,10330505479785952739345),(1572,13577744987886713684072),(1573,12987016787981905371153),(1574,8855261411980271149206),(1576,10330568530181138620436),(1577,8855513643247157493929),(1578,4169401061503622692881),(1579,77682819079699906169593920),(1580,945861149650386617584029720641),(1581,614076596908614527499574190105),(1582,9150661540731674001528),(1583,74357719520362363369078918),(1584,74959230527714089452642324),(1585,596757223385373982377452494998),(1586,307041168638452088749129244700),(1588,12987016787982039916561),(1589,139099563647088),(1592,16175169700),(1595,963883583378350223),(1598,421991512071685276963499887030922564345911),(1602,391830211957825556),(1603,436896996771946521),(1604,144290691023950803611259243151416832868356),(1609,1008906378532282399),(1610,8855193845888011018268),(1612,8855247895680609230900),(1613,609139043437837106785461657774),(1614,17181941933),(1615,9335097435377904943173),(1616,2292169806059954773563903186214917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2600730,get4 s2600730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2600730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1a310cc190c91 0x484324c2150b56 0x188427085410c9b 0x2c60c884708d6) (w 0x20345b587810a3a 0x15d462644e19832 0x11341cb8c428c43 0x1dc23183c50792)) (q (w 0x211c3108c0d06fe 0x192203bc00b1832 0x8343f243978006 0x1e2c64d420d9832) (w 0xcec4af845f09be 0xe5c4158a3500ca 0x17843d985ab1342 0x68c0784065838e))) (q (q (w 0x1d9c39480650eca 0x211c23580eb041a 0x178403b883b10d2 0x3c60058c190fca) (w 0x2ba2106c64d0419 0x1d940d18a53094e 0x71c423846b00ca 0x178443487670e52)) (q (w 0x19340058c191076 0x11ac03b80f1041a 0x147460c880d0bc2 0x306440684e118c2) (w 0x19460c87f880cb 0x2c4a032c0050c0e 0x291c11940778bbe 0xb1446a8465004e)))) (q (q (q (w 0xbb408e8c0d0b26 0x16ac47883371442 0x161a078c7b3042a 0x1e0a106c2b515fe) (w 0x109c41d872907f2 0x104410688690842 0x1ecc10a8223121e 0x83603b885b00ee)) (q (w 0x8ec2108427184d 0x178c1aa8869121e 0x8542d58223041a 0x83603b885b0f66) (w 0x1e0407b81990a3a 0x1dc423885b01e2 0x95415042338016 0x164450785008543))) (q (q (w 0xbb610a85ab0b96 0x1dc3d985e50542 0x20ec02e81348543 0x12fc0c782a10a52) (w 0x1d943c0872901ee 0x8cc5f88bd70f0e 0x4d623580770f66 0x19409a80770ff1)) (q (w 0x3943614065800a 0x63e3d2835a826b 0x104422a8a55110d 0x6c4257813509b6) (w 0x16ac2cd87890fbe 0x222a09ac595042a 0x150438880eb0716 0x6c4258876d095e))))) (q (q (q (q (w 0xa4614886388467 0x4d42cd82330fbd 0x86413841358b2a 0x1bb210cc00b0b62) (w 0x1f7c0d8821901ca 0x86610a856d0b36 0x1b44119c1fb1325 0x17c208ec121023a)) (q (w 0x19409a85af0432 0x4d60328595000a 0x16ac1238c530a01 0x82c5b94219842a) (w 0x16ac2f08a2c8417 0x137c57442478f12 0x1c540e3878b0a82 0x28743ec8b75188e))) (q (q (w 0x4745ab8c4d0b26 0x2dcc59c8407048e 0x2cbc50e87d8823b 0x318c62687e30b26) (w 0x21dc37a847301d6 0xe2c08e861f0c4e 0x8542358b391836 0x2c2cd87db0f12)) (q (w 0x21dc5ee8b38823b 0x1db407b8c510c3e 0x11b208ec59b023a 0x178450982b7088a) (w 0x19408e8594848f 0x194a08ec135000a 0xd4a09ac303061e 0x1222148c34d0522)))) (q (q (q (w 0xc4432942a18972 0x147408e4355860a 0xe44de411d800a 0xd6e25f88f88073) (w 0x1db407b81370c3e 0x2f840c68bd70b36 0x76c3ef43978bca 0x2fca0edc3970b36)) (q (w 0xcc41758b1d008e 0x85459c8c1b0466 0x47401c81da872f 0x194002846b0b56) (w 0xa4411f8be48073 0x4762ff80118022 0xe603280390329 0x14a4090806d014d))) (q (q (w 0x179412a82ec80cb 0x277c23740a78a52 0x320edc5d90ab6 0x7bc3a5400d8072) (w 0x1401c8735001a 0x2f4c61d8a6a800b 0x18a444c838f05ce 0x1bdc3768b0b0cde)) (q (w 0x3f416d83c1165e 0x311c1238714801b 0x2b6c3ef85230f12 0x343f18b350c3e) (w 0x3f42cd87d3064a 0x110c1e4400d8446 0x6b43ef871506fa 0x29ac09b8adb009a)))))) (q (q (q (q (q (w 0xc942948b350c3e 0x166c3ed87d30fb2 0x14005800d01fa 0x17943c48530801b) (w 0x8fe59d87de8073 0x1c5459a831b0072 0x29ac09b805d031a 0x1bdc376862910ee)) (q (w 0x142cd800d01fa 0x158c53189e88073 0xe0c2f182b50902 0x2cbc52287e31852) (w 0x1f6c01c82478b82 0x36006800b0b36 0x1db411f85e504d5 0x21dc09b8a79031a))) (q (q (w 0x3f437b86ed0c52 0x2c56187da8073 0x36006859b0fb2 0x1f6211fc0fd14e1) (w 0x8fc2cd87d30072 0x18a42cd87b917be 0x3413986f70dda 0x27c2006c0050016)) (q (w 0xe2c60d85030422 0x6342ea84730ab6 0x1d943c085bb0f66 0x180c384851d0b76) (w 0x1d4192866d0cde 0x4dc0068a6f18a2 0x203201cc00501fa 0x3401c80759832)))) (q (q (q (w 0x95621988428073 0x187c43d8a6f00e9 0x3400280fd0072 0x17542ad89808073) (w 0x216c38485a30a4e 0x29bc56d83250cde 0x10c202426b81fa 0x271c18d862f008e)) (q (w 0x11c44a0888f0406 0x201425781990ee2 0x634235826b101a 0x10e1d380fd026e) (w 0x21dc5378b3b1009 0xe4021861f10f6 0xe6002800d01fa 0x138c1e483791845))) (q (q (w 0x20ec394851d0886 0xfca021c8470f02 0x10c2d1852716d2 0xe4006800b04d6) (w 0x4e40268adb18a2 0x3f409b81ad031a 0x1407e8a73000a 0xe0406489c68087)) (q (w 0x9ae3c889410406 0x9aa176c4af1591 0x1ffc40284af134a 0x10c406880100ea) (w 0x2c00680fd0072 0x9fc0604039800a 0x22942de825d0ab2 0x179429885cf0b96))))) (q (q (q (q (w 0x19bc52c40438f66 0xc6c3c08b33097e 0x1ecc2f285310086 0x4e402687290566) (w 0x17407e8137031a 0x179458980fd0272 0x29e45eb87808087 0x1ecc021861f10ee)) (q (w 0x2cd2021c5e51626 0x4dc242861f065e 0x2c4c021883b0a86 0xd0c07e84d50bca) (w 0xa0415681888087 0x196203ac40107fe 0x93c14d85150d06 0x15dc2b982cf04c2))) (q (q (w 0x1b7c0f4855b0ad6 0xbb411b85030cb6 0xe9c294839b0a8a 0x1d4007844716ee) (w 0x23c20885e310d2 0x229405c80bf0ce6 0x20ac10b8a35013e 0x1e044bc89990566)) (q (w 0x6bc0cc87650e52 0x4dc026818d034a 0xd0c11180fd0272 0x1d6021885b0f66) (w 0x1d411bc2ed0c3d 0xe403b804310b6 0x2b6a01cc005001a 0xf1c3e987df046e)))) (q (q (q (w 0x1f942d1852700ee 0x3400280fd0072 0x10e561883a8073 0x211c336862717be) (w 0x29bc03ac7cd0016 0x29cc56d425d81fa 0x97612e880c84d7 0x20d213fc0fd14e5)) (q (w 0x9fc5ef8281939a 0x3f413585a30f92 0xe4002825d16ba 0xe2c4e3426b801a) (w 0xb94410896a84ff 0x187c312887b0d2e 0x1ffa14dc0fd17be 0x2014405829b139a))) (q (q (w 0x2cb45ae826b0f7a 0x34002825d0b46 0x22a4098425d8072 0xd0c03a8b33065e) (w 0x1d63d985e509aa 0x69441d83c30ec9 0x8dc09b8bdf031a 0x211c3e6807510b6)) (q (w 0xe400680fd0016 0x116a03ac25d000a 0x13542d18bdf0a32 0x271c1c58ad484d7) (w 0xb94101887700ea 0x1407e861f10f6 0x9ac28c82ba8537 0xe400680050536))))))) (q (q (q (q (q (q (w 0x2da412e85df0b46 0xc6c573426b80ea 0x1740c687130a62 0x1e1407e8139026e) (w 0x1f242ef8237095e 0xedc0018c9e846f 0xe2c20383a50a1e 0x2cb44e383e90a02)) (q (w 0xa6e1d385a30a32 0x1a5c17282031676 0x187c312887b10ee 0x11ac11b8bdf00c2) (w 0x1401c800d01fa 0x36135807504ba 0x8de2d185b50f85 0x1dda156cb171069))) (q (q (w 0x2c5c3cc89cb0dc2 0x4e409b81990bbe 0xab407e863d01fa 0x1401c800d046e) (w 0x9ac12e80750bbe 0x1ccc2cd874a801b 0x271a03ac00d0073 0x80c38186b1130a)) (q (w 0x2c94384866f1232 0x1d45ae87430e6e 0x1d2002c005001a 0xb209bc00d04a2) (w 0x143c2b98545193a 0x2cb42ad87490842 0x1c143718519158e 0x1cc458b873d026e)))) (q (q (q (w 0x1d0c00280770bbe 0x16006807516ba 0xe92006c5690a0d 0x11c574402d801e) (w 0x1d628e8b390c92 0x141428084070059 0x16f4233853f0706 0x14742c4858f0b7e)) (q (w 0x4de0de8074805b 0x261a128c59b10b5 0x22644a1859114ca 0x2874016425d90ee) (w 0x32742e5826b8b1e 0x166c3b242ad88d6 0x6f422684d28577 0x2bd446d845708c6))) (q (q (w 0xf1e06b82ba876f 0x2a940de82430689 0x166c3fc87b30f02 0xf1e00284bf078e) (w 0xb3447c812d06a5 0x192c2d98061045e 0xa5437b86ed0d02 0x1d643b18c9504e6)) (q (w 0x35c00587530eca 0x3c00983688793 0xe0e1c3838307ba 0x1e021a2c1bd0689) (w 0x90c1a283e9911a 0x20ec3e68aa500c2 0x166c3fc87b3101a 0x284a1a2c3c91586))))) (q (q (q (q (w 0x48462f43c98436 0x16ac0de83fb0862 0xfe62b2821b0486 0xedc41d806107d2) (w 0x20343e68a130436 0x11ac2cd87f90f66 0x35c1e383450576 0x2ff44834345800a)) (q (w 0x26e4231899b0406 0xede42c8295106a 0x36c099804f0239 0x18ec11743c7819e) (w 0xd414a83b7078e 0x20743e4885b10b2 0x256c1fd403590aa 0x63c121805b035a))) (q (q (w 0x18a432580351426 0x2d4437b877d0d02 0x1f243d2880504e6 0xab41a287f310b6) (w 0x211a01ac0050016 0x2c01a818f8b36 0x85428e80e4806b 0x180c3838c58855b)) (q (w 0x108420b86510752 0x1b0c5a684db0022 0x21a415681b10cee 0x1fe44308829101a) (w 0x392156c4af0b36 0x23841564345842a 0x7943da42ad806a 0x164c27684fd01ca)))) (q (q (q (w 0x118c23488950b1e 0xede12e85ca8753 0xf1c0088c150275 0x33c06d86770c3e) (w 0xea44da878087ff 0x1f340d883ff1132 0x2184414880d10d2 0x35c15d859b0ff2)) (q (w 0xf260f283c88753 0x2d2c2c280610a3d 0x13f458e878104de 0x1b0c26d84110aea) (w 0x284c2b283b70c3e 0x20343e681b10792 0xea42cd87f90f66 0xd42578005055a))) (q (q (w 0x1c4201ac00b031e 0x1922137c3b90716 0x10741e78601005e 0x1872137c46b04de) (w 0x4b408e406580ca 0x47606780db01f6 0x196294821900c9 0x14a430e839b0e21)) (q (w 0x12fc09b87808433 0x1ecc10c846b094e 0x11a2156c0d70eca 0xe841d4c4c30706) (w 0x147459c80750c92 0x1ecc10c846b037a 0x21ca221c0d70eca 0x4222ac051071e)))))) (q (q (q (q (q (w 0x65c22a85ff1686 0xab4221878101ee 0x203443482191076 0x1fe443088290f66) (w 0x1406780db0b36 0x1412156c0350be2 0x9dc44181210046 0x8e2d5821b09fa)) (q (w 0x2a410f81210095 0xe0c1b480830742 0x26642338091011a 0x27c42c785bd02ea) (w 0xe1c1b440838f6a 0x164c163812108ce 0x6f404184fd04ee 0x20c26483a88107))) (q (q (w 0x65c47c83fe8153 0x2a43c080f7097e 0x1d943d9882910c2 0x2b0c43487cd01ae) (w 0xab42cd87f9101a 0x63c00280350be2 0x178412842778016 0x173213bc03504ee)) (q (w 0x118c2c785010afa 0xab629185ab042a 0xab41d4c59b0ff1 0x2c0c784d50be2) (w 0x3ce07580f28887 0x3ac606802b0189 0x163c1f487b30572 0x20ec234846300c2)))) (q (q (q (w 0x1af41e5879a818b 0x136c02785f30d52 0x1b0c09d896109b2 0x2c2e08bab0c3e) (w 0x13542f8856d095e 0x13e40681b11052 0x2ddc2c789370c85 0x16ac1fd85530572)) (q (w 0x13c07589c90f66 0x20343e680c5074e 0x36c06b859b0eca 0x13542f884af019e) (w 0x9dc0c784430752 0xd6002800b006a 0x2e7c2e5855704d5 0x3160e98130809f))) (q (q (w 0x2d9443a83310a61 0x224c2e5427782ea 0x2c2cd88470573 0xf2e5e78a208753) (w 0x5d404481530d41 0x253441d43e982e2 0x83447c85290d86 0x3c462d878101ee)) (q (w 0x3c642d800b108e 0x108428789b11255 0x2d430986ce841b 0x11561e1883a8887) (w 0x4b43c081bb041a 0x211c00280f7025e 0x3c43e6885b0016 0x143c306420d90d2))))) (q (q (q (q (w 0x74422a845b80c2 0x187c34889610e52 0x3c43e6820d11f2 0x1d9462b885b10d2) (w 0x178c2cd87f9108e 0xd41a183a90bca 0xd6002800b01ae 0x17438a81c700e9)) (q (w 0x1474137405d8fb2 0x11ac25384b900ba 0x35406687d50fc2 0x2fb434c87d90fc6) (w 0x1bb437a8877010a 0x1943ec8b2f0a16 0x1f4c02ecb510eda 0x1f8c3aa800b0fb6))) (q (q (w 0x26e40758a1680cb 0x18a4325813b06a2 0xa5437b80610d02 0x1ee41398c990fb2) (w 0x143f180651586 0x1f943e8800b0fb6 0xd43e987550346 0x129c5f640659546)) (q (w 0x2cbc3768877026e 0x1e2423582190fb2 0x1f8c00587db00eb 0xedc10189b881e3) (w 0x1bdc37684a70c96 0x326404187d9052a 0x3c456187b904e6 0x1db43e887890fc6)))) (q (q (q (w 0x1f6c3f287d316a2 0x20e032800b006a 0x20c50988db07f1 0x1e242358065037a) (w 0x1f4c5a8876d0fa2 0x10845494065806a 0x154c2e34083965e 0x2c5b087da81e3)) (q (w 0x6c43f180830fb2 0x1f4c01a87e5095e 0x19601a80650fbe 0xf2419e85751639) (w 0x1e243ed80651426 0x2d443b687d10016 0x1f8a032c0350fa6 0x17600587db00ba))) (q (q (w 0x18e44c580fb0161 0x18a41a98159061e 0x9cc14a86f70d02 0x2c0d1805d0f72) (w 0x1763f187d50fc2 0x1f8c5a880750ed9 0x1743aa800b0fb6 0x87c090890680eb)) (q (w 0x1d4054861d08c6 0x142f8805d0eaa 0x1f443c4800b0fb6 0x1f943e98b510eda) (w 0x2cea02ec065006a 0x1bb443b889901e6 0x15b41fa82ad04e6 0x2d443b6806500ba)))))))) (q (q (q (q (q (q (q (w 0x2c3c487db0fa6 0x17601a87e50fa2 0x12bc25f8a9b0fbd 0x27ac12340658f12) (w 0x29c3b687d901ee 0x2c3c487db17ee 0x14a41cb407580ca 0x1d43ef80830fb2)) (q (w 0x1943c4800b0fb6 0x69403a87de80cb 0x11344b3407580ca 0xdbc219843d08ce) (w 0x10440d088630e2a 0x72431a84e70276 0x179425384bf0eda 0x29e030800b0fb6))) (q (q (w 0x3dc31a81c90ed9 0x2b0c3ec80a708e2 0x29e3dc800b0fb6 0x20c23880fb0761) (w 0x29c3ef84af034a 0x18a443b8699117e 0x326437b86ed0dea 0x33406a807504e6)) (q (w 0x1f943e880050016 0x1d601a87e300ba 0xf2c3ef81990ed9 0x1e2410a8bf100ca) (w 0x172c13b87b080cb 0x29e2f281d3173e 0x2c3ed818d0785 0x1c540e883c28153)))) (q (q (q (w 0x116c3ec80a912ba 0x22fc05387df095e 0x1ee413986f50d32 0x1f8c03a875500ca) (w 0x1f4400587890fb6 0x19602e80350fca 0x1e243ed8523072d 0xf2412e40758016)) (q (w 0x2a8c3ef84af0b96 0x178c03a82730dda 0x1f943e8805d00ca 0x123a01ac00b006a) (w 0x2b5202ec5bd089a 0x23c37c856916f2 0x27c414f80a3017a 0x6f43d9851d1836))) (q (q (w 0x1e04253805d160a 0x1c243368603136a 0x211c3b28a6f0cde 0x3f44e987290016) (w 0x216c19288691076 0x216c0de8bef0422 0x21a441d89d30e52 0x1c244da8781064a)) (q (w 0x1d9407e8a6f0cde 0x211c56184710f66 0x29bc33686030016 0x19b43018b3b01fa) (w 0x3f42cd880d14de 0x89c1038c8880cb 0x191c33b82cd078e 0xa54335887b14be))))) (q (q (q (q (w 0x203443487cd14de 0x3f4032859b10c2 0x36c06b82db0782 0x3f459d4065819e) (w 0x1d4551885a80eb 0x2034537866d0c06 0x19607e80650b36 0x2cbc053ca710dd9)) (q (w 0x2b0c3ec40a981fa 0x2c3ed80a90163 0x9ac57e40a98fc6 0x19b430180750fbe) (w 0x11ac29182e31836 0xc9400587db01fa 0x3cc053827281e7 0x1943f287d30152))) (q (q (w 0xd407e80050016 0x29e0f580b280cb 0x3092027c5e5009d 0xcc415813b12f2) (w 0x26644a088df005e 0xcb419787810376 0x3f4176861f190e 0x216c25782db0782)) (q (w 0x211c2358223009e 0x179406240338016 0xd641518bee809f 0x1e044b081bb0e52) (w 0x3f4643831b065e 0x187c3d9804f10b6 0x13c42d84af11f2 0x1ecc3b280330f9a)))) (q (q (q (w 0xd403280fd0b36 0x1406780db01ae 0x1f6c2f282b88067 0x2cbc058404f8016) (w 0x113c38786d08153 0x28741c082030b16 0x16c43ec85091282 0xbb437640b1965e)) (q (w 0x13c3ef84af0162 0x2c3ed80fd0fc6 0x259c2de8afc809f 0x29e43b681c90862) (w 0x148c15a848d10ee 0x1f6c12382708163 0xbb405887de8167 0x13c2b680b30dda))) (q (q (w 0x724098404f8016 0xbb43ef87890bca 0x1bb443b8a790eda 0xcc3f2804f04e6) (w 0xce005803500ca 0xd63ab83450ec1 0x149c2dd81ef0fe5 0x19643b8b3b009f)) (q (w 0x2fbc3c5807d0fdd 0x1c5c20884210372 0x19fc45f8c6909b6 0x1fdc3b7811d095e) (w 0x1e343fa87e90fe6 0x3dc09681ef0782 0x1dc06b803500ca 0x187201ac5270b76)))))) (q (q (q (q (q (w 0x10842ff87ef005e 0x1fdc0d884db0022 0xf043c687f50fd2 0x1b0c02784af03de) (w 0x33c06d80350cee 0x2cb40198077000a 0x7bc3f840118066 0x46019800b0022)) (q (w 0x191c33f8b87045d 0xd609d86250c4e 0x6b4392802317dd 0x1842878035031a) (w 0x1d843d2846b106a 0x2d7442c829501ae 0x1b3401783908047 0x2694234837f08e6))) (q (q (w 0x129c25e8023074e 0x36c0678b5d0a32 0x2d744da877d08e2 0xa6a011c89910ee) (w 0x1f242d789bb0406 0x13c29683f2809f 0x24a432280658a32 0x11ac097811d0cf6)) (q (w 0x168c2d780050016 0xa5442a881d0066 0xf1c032407d8f92 0x8c33b86410d22) (w 0x20143e4829500fa 0x1fcc40e885510b2 0x14005846b16ba 0x4401985a30b5e)))) (q (q (q (w 0x472011c033165a 0x136c1b286cf0d02 0x4bc25784211256 0xb52032c50f025a) (w 0x20441e3407d895e 0x1b92058c7c3106e 0x2c441c40b38a4a 0x1344b684110166)) (q (w 0x19dc0d8813b09b6 0x1a22058c6c30c3e 0x1fb45c5838f07c2 0x1a44030850f12d6) (w 0x27dc05940c58d86 0xdfc0f0836d075e 0x14942318469134a 0x258438c80c50ffe))) (q (q (w 0x1fec3c8880b0f7a 0x36c2d1800b0162 0x1f430f84af019e 0x20dc408811c8163) (w 0x27dc0f2836c818b 0x9c1df844f0a0a 0x1494059846308d2 0x108406240278b46)) (q (w 0x2fbc12183fa8167 0x1d8c3bf87270372 0x2cc3ff40c58f5e 0x9c54180c50842) (w 0x3dc09684db0822 0x19dc36180b101d6 0x1f625780d700fa 0x2eac03289cd0fdd))))) (q (q (q (q (w 0x1fdc3dd81b107fe 0x1f41e087f50fd2 0x4401985a3000a 0x2e240198b2d0046) (w 0x3dc29940238066 0x2c2d783b308d6 0xd40cb853280fb 0x20c4030850f00fa)) (q (w 0xa542d7846b0766 0xd600588450f8a 0x89a032c0651755 0x19ec31c864503d6) (w 0x4bc08e85ff075a 0x3941018bab01f6 0xffc03288310a4a 0x36c14a80350362))) (q (q (w 0x210440a87f1019e 0xd600588450f8a 0x1962d18a8b1001 0x19401a8b2d0065) (w 0x14019800b0046 0x9fc1dc40118022 0xd62b785d48047 0x8e01a85710045)) (q (w 0x2f944bc8999187d 0x8a01ac1b910aa 0xd452f89130266 0x6e45f782610422) (w 0x33c06d89d30e4a 0x1d843d282db0782 0x1df4335869701ae 0x180c337870914f2)))) (q (q (q (w 0x20141928a6f0cda 0x215a011c0fd00ee 0x11a41bc89810802 0x1740118835004e) (w 0x29e43be8471094e 0x2014537866d0c06 0x3f42d1852700ee 0x13a011c0d70ec2)) (q (w 0xa5433586470d2e 0xd63e4806114de 0x2d94452853110e9 0x1e943be8bb502ea) (w 0x163c23389f50ec2 0x201440785cf0b96 0x3f42e0846b006a 0xcc008802301ae))) (q (q (w 0x168c42c8281000a 0x18ba011c03316ba 0x19bc17288df005e 0x98410880750d6e) (w 0x1e4438c877117de 0x6344bf81b10332 0x3f4235842109b6 0xe9c03b82db0782)) (q (w 0x88c17686c3152e 0x5744054035895e 0x3f406780db006a 0x15a4546403580ee) (w 0x11341bc84ff0d46 0x9c2318469077a 0xd4027c5a30ffe 0x3f40ae852700ee))))))) (q (q (q (q (q (q (w 0x2f24327822e806b 0x1adc447866f0656 0x25ac1c784710bf2 0x190434880610a1e) (w 0x201c4058bab0f7a 0xb6c1e080cf01b6 0xd407e815d095e 0x15a43c28aa480bb)) (q (w 0x1fb456383830a1e 0x1a4436184db0266 0x16f4233836f05da 0x12bc21085cb0b1e) (w 0x1f602e85df006a 0x14c45b288a50efd 0x4ec393818d0332 0x18447c861f12c2))) (q (q (w 0x1ebc3b187cb0b9e 0x35c02e85df00fa 0x17601a84af01fa 0x13e02785250ffd) (w 0x21dc30588ed08ed 0x9f4563407d81fa 0x14c45b288a50682 0x187c4b0871f03a2)) (q (w 0xfac2fd83f100fa 0x163c2df85bd08ce 0x1e643ad85cf0b96 0x13c2ef8b17046e) (w 0x8c0ae803500ba 0x33c06d80d70066 0x4407e82db000a 0x20fa011c033165a)))) (q (q (q (w 0x8c005803316ba 0x13e5d586c2806b 0xcc01a815d00c9 0x2c011801101fa) (w 0x8e0d689be8023 0xd625784211219 0x1ee400f850f10c5 0xd407d81ef0002)) (q (w 0x108426d86c71252 0x259a02ec4af0faa 0x11341bc81e10802 0x118c2348525004e) (w 0x4c2032c7db0fb2 0x6340d887d30bbe 0x1e24032805d00fb 0x1760058b5d0fbe))) (q (q (w 0xa54187830301b1 0xa5c4dd40b18522 0x2ecc17587150406 0x2c43e985df066e) (w 0x7bc3b6898b0f72 0x2eac07580f701f6 0x1b3c36186810c96 0x1f543f0842109b6)) (q (w 0x1740d284af0f12 0xdb202ecb5d0fbe 0xdfc22783bd1776 0x168c2348463004e) (w 0x1e2402e87d90a4a 0xd2013c00b0fb6 0x1f7c3c4806500fa 0x1f4407e800b16ba))))) (q (q (q (q (w 0xcc0028c45004e 0xf0405340118022 0x12e4238402785b6 0x17cc30c80e68067) (w 0x151c5cb405d905a 0x193c20e857b0af2 0x6e45f740658d3e 0x136c30d8a4280fb)) (q (w 0x4401c40a7969a 0x11d401b89568073 0x11c201bc38f00a6 0x7c65040b18212) (w 0xdc058401f8a1e 0x108446c84af10ee 0x2bc201bc295003e 0x108401b86df15ca))) (q (q (w 0x1cc420787490a1e 0x2d743a185a303de 0x44002803905b6 0x12bc43d8c06806f) (w 0xbe426d40b1864a 0x41439580b10d86 0x1dc39b815d01d6 0x1084257846b0a4e)) (q (w 0x1cd43a48b5d0e86 0x2740d5834e80ef 0x1bc408380c300ba 0xc940ae8b7d003e) (w 0x1084257882d052a 0x2b942b9401f8a1e 0x99c36f85cf0a8a 0x143c00f87370bbe)))) (q (q (q (w 0x10843a280770e62 0x1d240058b5d0e86 0x1ccc00280370e6a 0x1cf2002c0390022) (w 0xe42d18005139a 0x1601c8b2d0022 0x7e21082951191 0x2b5a01bc59b10d1)) (q (w 0x138a01cc1cf0b36 0x141c20883830816 0x50402680410776 0xdbc2d58117043e) (w 0xac0ba404d88d2 0x156c3738af080bb 0x1ca42838699084a 0x143c0318041009a))) (q (q (w 0x20ac3e68141043e 0xe42d5859b021a 0x113415d81cf00ba 0xdc2348463089e) (w 0x5240398768806f 0x19da01cc18d0322 0x1eac1a6878106b6 0xc6c32485090072)) (q (w 0x2c74605881901d6 0x16ac235821505e2 0x1340eb87288073 0xd2c33d8929015a) (w 0x20ac10f82f50636 0x11a41b785ab021a 0x21a43e682950a1e 0xc2c01c859b070e)))))) (q (q (q (q (q (w 0x164c227844d006e 0x9441d3846308d2 0x10340254037800a 0x45c10f8507001e) (w 0x18741cd837900d6 0x11342cd87b31076 0xdc2d5846308d2 0x2c544064037800a)) (q (w 0x12fc3b840398b36 0x2c62025c4a71642 0x166c406810d03b2 0xdc00284690072) (w 0x644467403784a2 0x1b4201cc4bf0652 0x11a4231844f15f2 0x118c2c98819000a))) (q (q (w 0x13601b80050b56 0x1db405484bf13d5 0x1f8c02680eb0226 0xde00280370fca) (w 0x1e02026c09f0175 0x20ac3b288910692 0x70c0e7859b0ff2 0x50c0a2844f15f2)) (q (w 0x1401b846308d2 0x1e041978b3e80bb 0x13ac39c84a71846 0x1fe40ec85e51642) (w 0x1401b859b101a 0x30243b6405d80ba 0x2a4376887714f2 0x1743f287e30fa2)))) (q (q (q (w 0x20aa02ec005006e 0xe1c41540778b36 0x118c22784690b36 0x19b425f8b3c813b) (w 0x166c3fc8a6f0f02 0x1401b809d0222 0x1e02054c05d01d6 0x12c2cd87f913ae)) (q (w 0xdc054809d0222 0x12e02e80eb000a 0x42c088899b0da1 0x259a04ec9230eda) (w 0x13ac3c7873906e6 0x2743e988ff0bca 0x1402e804b0fa2 0x41c5194037806e))) (q (q (w 0xdc12887de8097 0x17842918a2c806f 0xda4230405d8b56 0x4c1ee809d86da) (w 0x222421d800f0012 0x2a62f084eb0f1e 0x1d94194830b168d 0x6342cd880d0f02)) (q (w 0x2a40e781c303b2 0x2b61288005006e 0x1f44149805d0f71 0x1c543c489230072) (w 0x1d540e1876d03ae 0x23fc00280a9039e 0xdc05687df0152 0x1140a04037800a))))) (q (q (q (q (w 0xe8404c89c700c6 0x1734366885716ca 0x2b7c2c7802b07da 0x5d423189a508d2) (w 0x2014185876102e2 0x31f201cc5a31516 0x19dc3be887b0a32 0xc9452f834b020a)) (q (w 0x11ac01c8b490fe6 0x201453b87c9052a 0x2cb442c85a31516 0x156c28787be8073) (w 0x14645618501106a 0x1df410181bf0e4a 0x21ec37188971232 0xc941a886770cfa))) (q (q (w 0xe40c68b490fe6 0x201453b87c9052a 0x2a2c2db87df10b2 0x1401b85a3165a) (w 0xdc0c787da806f 0xdc41f8b5d0016 0x7044f340378016 0x60c48e818a8073)) (q (w 0x1bfa02ec0a30bba 0x25cc1dc40ad90f6 0x2ee0ec878e8167 0xf7a061ca5102e5) (w 0x7544f340c58506 0x36624f84dc819f 0xa141a840db8836 0x5042278aa881cb)))) (q (q (q (w 0xda2073caf708c6 0x39c23481110216 0x392073c1b715ee 0xb5c3c440e5864e) (w 0x3de0898a2081e7 0x140207dca7b0f11 0x107c06c410984ea 0x4465a784a481b3)) (q (w 0xfda02ac055105d 0x39c3ec411d9132 0x39e3b687550f12 0x4862cd8bd10f71) (w 0x4b62e982690ac1 0x1ea097c59b0fb1 0x2b8c3ff41319586 0x8ba09bc5e30a96))) (q (q (w 0x17c501857b0a6e 0x13b42e64141852e 0x162c2c7846909fe 0xe2c2e984630ab6) (w 0x1bb444c887708de 0x4c20acc5b1095e 0x202a098c2b90bc6 0x1ef42868511026e)) (q (w 0xae40ac85090262 0x118c2c785cc8263 0x5ce153805c826f 0x16bc2f8854b026d) (w 0x4c41a184d50572 0x1e428e81de8263 0x1e543f141378566 0x85c06381288307))))))))) (q (q (q (q (q (q (q (q (w 0x4a63ca812e818f 0x2382097c1011745 0x6862fb818f8bc6 0x1c6c1be80c90789) (w 0x4a4064c23300fe 0x56428581310a12 0x4c40d0850b0e5e 0x4a600281590a12)) (q (w 0x142428580c90ffd 0x4a42ca41a18f22 0x4a409580108253 0xf9c1f284f48023) (w 0x17140f180c88253 0x32428587d883c3 0x2482064c7890fc6 0x1c0c26d86b10756))) (q (q (w 0x9c405888cb0d86 0x15b42cd87d1095e 0x440ac85090016 0x442cd80c88023) (w 0x5642848131000a 0x4462081308023 0x3260d0880a8163 0x68640587af0469)) (q (w 0x142c3ff87990469 0x6860fc85c50342 0x2c400881590262 0x1ea43b98c2e83cb) (w 0x2fd461741ef8e92 0x7bc285873d0f52 0x171457081ef8a12 0x142409881f90466)))) (q (q (q (w 0xdf43f7420782b2 0x81c3fb8be90a16 0x4c400880b103ca 0x178c1b0401182b2) (w 0x31040c68595056a 0x232a058c1310022 0x15945b3838b186a 0x306c2578a5d0492)) (q (w 0x1424098854b18d6 0x2c40ca856d02b2 0x1dfa058c1311882 0x6563d78727026e) (w 0x1e6438f81370eed 0x64c0d481950a16 0x1d6c2858762826f 0x77c063823a832b))) (q (q (w 0x1e41598903027e 0x5c42e685550132 0x4dc0ca802d02ea 0x1460d81e10192) (w 0x4c423581a10466 0x440c681590a12 0x142c073402d8162 0x7840f7859b0306)) (q (w 0x67c0d585090466 0x2c4008802d0362 0x7ba063c13102b2 0x140fc82330b8a) (w 0x2c401681b1018e 0x56428481310022 0x13d40c080048023 0x152c1198c4118d6))))) (q (q (q (q (w 0x1424098846b0ada 0x12016c01102b2 0x2c62e281e103f2 0x2e84002820b0425) (w 0x101c05883a5008e 0x440168b731672 0x11ac09881590a12 0x8fc3764011806e)) (q (w 0x262c4c885fe805b 0xb601685b08163 0x16442c984f30b99 0x4600882d305b2) (w 0x31e2d882950c09 0x3262ed85e31019 0x19da073c9e300f9 0x14a42824131815a))) (q (q (w 0x112c23c41378732 0x6062b184fe82b3 0x1f8447785a11081 0x60e3fa884d11f6) (w 0xd9a0cac2051721 0x143c5ac41a18992 0x7860d984da83bf 0x140427f80490441)) (q (w 0x200400888028093 0x7be11f867683cb 0x1f72103c27d067d 0x269a105c7db0016) (w 0x2c350420d8b6e 0xe5423c42138022 0xa9447488468433 0x89e2cc882a843f)))) (q (q (q (w 0x2a6210cc4c50431 0x14344224233898a 0x1ae40058842846b 0x8fe2cc87f8846f) (w 0x87a123c5990fc9 0x91c2d0821f8bca 0x11642f288e9043e 0xf741b489b284a3)) (q (w 0x2ca4421800f0026 0x1ce4224425d887a 0x130412e821f0152 0x9445b184e50f1e) (w 0x2a82054c1d90bca 0x76405482cb01f6 0x87e2d088468153 0x210a128c59b0da1))) (q (q (w 0x1be41b484610b32 0x4c1ee836d11d2 0x298c4ec8009001e 0x17940ec80a90466) (w 0x8ce2c488268153 0x976259855d0bb1 0x18a406e801b0279 0x6e36286ab0d9e)) (q (w 0x13fa133c5f10b9d 0x56a134c5a30a32 0xe0c230415b8b7e 0x98e13182e084d7) (w 0x9be2c6859308f1 0x9c61b5836d08f1 0x1a9c3528c410d19 0x2cbc2cb86d10a22)))))) (q (q (q (q (q (w 0x1a92139c59b0b62 0x166435042778b2e 0xa062cc81e484ff 0x15220a0c4250281) (w 0x2672142c6550daa 0x4441f42918616 0x44105429b8016 0x27843d9420b8fba)) (q (w 0xa962a58c708547 0x3ca153c3250d75 0xa8c0f181e70b36 0x79e2aa84fa81e7) (w 0x11e2151c1a91529 0x2a3a156c4d7094e 0x165c41542b9894e 0x4cc4fd89b28577))) (q (q (w 0xb3619585d48267 0x1faa16ac5a508f1 0x175417382d78ab6 0x120c07581250d76) (w 0xb9e079836d06d6 0xf6c2cc8b550df1 0x26cc35083d307ae 0xaea17ac0f306d2)) (q (w 0x3cc1b6836b05aa 0xaea17cc2f50d4a 0x2c9c38443278b4a 0x3ac08d86bb1196) (w 0x65c3a3832708fe 0xbe425384c70ed2 0xdac1ed82f50d4a 0x3cc1b683d307ae)))) (q (q (q (w 0xdb41b5847e85f3 0x23bc13f432781e6 0xcfe19385a51056 0x6c40cf87470eea) (w 0xf5c1ed82f910ae 0xbe623580f307a6 0xf12153c5ad054d 0x1a3448f81370462)) (q (w 0x2cbc284850d0bf6 0xdac1b483db0b62 0x4de07983d307ae 0xa5447e855b04d1) (w 0x1a32134c0f306d6 0xb542538269113a 0xdb41b587690652 0x9a62d282f901e6))) (q (q (w 0x9a41a0c12508fd 0x1694079836d06d6 0x23f416b891a84d3 0xd4433b80f306d6) (w 0x129c13842d7864a 0x3cc14a82d7068b 0x9a435d85a505f2 0xd2633482e285af)) (q (w 0x16941a2c0f30689 0x156c29384fe869f 0xd6e079836b0bb2 0x169423f80eb0691) (w 0x1a341a7835b0e06 0x9a435d832505ae 0x3cc1b6836b0b4a 0x20ac09b827e84d3))))) (q (q (q (q (w 0x215a09bc5a904d2 0x129c26385d9119a 0xb5c2d4848285af 0xb8c07580f50ed2) (w 0x19bc44c88bf06a2 0x1bdc37686f50d02 0xdac1ed8325026e 0x3cc1b683d307ae)) (q (w 0x156c5b7413785f2 0xb5e079836b0bb2 0x1c0c3778b2f1801 0x233c14a868d05ae) (w 0xd1216bc0f306d6 0xd1609b86bb0b5a 0xca43b48125064d 0x20ac17c834505ae))) (q (q (w 0x4dc35d85ad04d2 0x1e40eb8148824b 0xa6414a80150d1a 0x1aec538867706a2) (w 0x3ac08a811b09a2 0xbe41b6836b08fe 0xf5c1e981250e8e 0x562d480f307b6)) (q (w 0x3cc00a85a904e1 0xca43ba847e802b 0x4943a38015054e 0xf4c1eb836b07b6) (w 0x5623580f306da 0x46c3ba832f0d75 0x17fa08dc33f08d6 0x9fa06ec0d101ba)))) (q (q (q (w 0xdac42b84c702b2 0x3cc1e983db07ae 0x49619787690b52 0x1a8209bc45d0559) (w 0x4e409d81370266 0x3cc1b6836b0267 0x22fc37b86290b52 0x1bd434c87ed0842)) (q (w 0x1a7408d86c104e6 0x8431941379056 0x3bc4dd822b051e 0xcac09b82dd01f2) (w 0x192c33783630cea 0x1a6403087ed0dee 0x1b0434e82730dea 0x94209bc82b0236))) (q (q (w 0x1aec41580eb10da 0x10843f681370266 0xc6c079836d06d6 0x1bdc31480610b52) (w 0x9cc37a88bf0d32 0x20ac08d86c10d3a 0x37c47d86d08267 0x1da206fc4650d42)) (q (w 0x3ac0bc8483098e 0x1aec06f813902d2 0x18a40998857024a 0x1a3403082730dee) (w 0x146428e869d1056 0xdac1b485090a36 0xf4c1ed83d706da 0x16a408d86c101e6))))))) (q (q (q (q (q (q (w 0x13fc13c856a81bf 0xdac06f811b8a0a 0x3cc1eb85a90ada 0x9c41a084d081bf) (w 0x1a8c2f5836d06d6 0xf6c1e983d7002a 0x175a00ac5a901e6 0x129c23f80eb0e76)) (q (w 0x3cc1b6836b05aa 0x5435d85a501be 0xd7447a8360802b 0x1a9400a82ba824b) (w 0x1424595413385ea 0x1da42d484ff05ce 0x175425384b70ab6 0x215c06f836b0bae))) (q (q (w 0xf4c00a882b0266 0x37e07983db07ae 0xdac2b685090235 0x4ce2d480f307ae) (w 0x16c4376889901bd 0x5609980151056 0x46a06fc21304ed 0xdac2b685a30a32)) (q (w 0x1ae2099c0f307ae 0xf4c1eb801501be 0x4cc41580f307b6 0x37e2ce886a802b) (w 0x1d32099c50f10d1 0x19c02641378b2e 0x4e627882d8809b 0x6020acc1b31359)))) (q (q (q (w 0x100c05c4179873a 0x17a455d40b98182 0x84e26584508303 0x946203840b08f5) (w 0x2662134cc1f14fd 0x66c58d4273836e 0x136c179899684ef 0x75e0eb8c2084ff)) (q (w 0x9c2147ca5b0ced 0x47e5428123023e 0x175a138c5970fcd 0x9c2115c22b05ba) (w 0x5540b7420b8416 0x5e62d4817882df 0xac2138c54d0945 0x66426d42a78bc6))) (q (q (w 0x9e428242ad896e 0x15ac2d483990a36 0xac61e883d484f3 0x5e216ac5e31425) (w 0x4b42eb41798a2e 0x12cc20984d6825b 0xb9e19788b085af 0x27b217ac3a31611)) (q (w 0xbe60c984b7065e 0x11f41c584a71259 0x12a4053432788fe 0xca61928ba8814f) (w 0xe2213ec27d0ad5 0x212219fc02b07da 0xccc5db43418b2e 0x16c21a2c1b91026))))) (q (q (q (q (w 0x35c3af43498a22 0x1664435434f8e82 0xd8e2cb89fe86b7 0x21a21b2c0150d4d) (w 0xe140f343678b32 0x2b4a1b5c1ff0012 0x28121b6c1570986 0x16643e24373822e)) (q (w 0xdf62cc880086f3 0xdfe5bf81971329 0xe0639f800b0e81 0x20ea1c1c59f10a5) (w 0x1ee03d87cd0266 0x2142099c59f10d5 0x23d21c2c8470016 0x17d41f742c5858a))) (q (q (w 0xe260d188d70506 0x10c41c8c8f71085 0xe24531875d037a 0x445a881ef0ef2) (w 0x4ac00285e10016 0x1e7421683ee837b 0x2c09580050bc2 0x22843bc41ef8022)) (q (w 0x7bc0de88008713 0x2ee20dec0110016 0x520e4c1c90bca 0xb640ff82d30586) (w 0x9161228aea83df 0x56a1cac1cb12f1 0x178c216415b8666 0xa1629d8284872f)))) (q (q (q (w 0x2a9a08fc5a9023d 0x6e44af4117822e 0xe860dc83e88737 0x192131c32d04c5) (w 0xdec13840658a1e 0x1404136804884e3 0x130c04b40498b02 0x9b60048364812f)) (q (w 0x2ffa173c4b705cd 0x4f609e813b01f2 0x25621d4c41b1739 0x15c028860117fe) (w 0x146c45e4051827a 0x2ac02440578b52 0x16a427f81ff03f2 0x12628b84a318e2))) (q (q (w 0x138a055c1a71635 0x1f1209ec433098a 0x235a0d3c7cf0022 0xd6a0d6c1ad0532) (w 0x156c52b429993c2 0xeae03f8bf886b7 0xeb614c8bd11091 0x2aa1d7c9e110d5)) (q (w 0x1a045d443b1920a 0xede08c86628767 0xa621dcc3a30a0d 0xecc36743bd8b3a) (w 0x14602883ce8767 0x136a076c0ed0d3d 0x278412343bf8826 0x1f6c477820a848f)))))) (q (q (q (q (q (w 0x82e4f087e5048e 0x91e20d837110c5 0x28421b8c5991079 0x7f416c4335866a) (w 0x2e3c05343c3914a 0x16c437a8699117e 0xf1628b854e814f 0x265a17dc32b05f5)) (q (w 0x1bdc06a8629102e 0x694053834902d2 0x2c1de40d580c2 0x1ae0358aaa82d3) (w 0x1ae035810b06c9 0xd82085c2991091 0x21fc51c43bd854e 0x440058844878f))) (q (q (w 0xf2e55883648793 0x82a1e8cad91365 0x166439f43d38b36 0xf5e2cc875c87ab) (w 0x1d721edc8fb0415 0x20fa1eec4990942 0x2d3408843df8b32 0xa6e14d884a8223)) (q (w 0x521f0c00b1095 0x239a00ac9791332 0x48c17a43e5935e 0x1d74005875e85eb) (w 0x9fc15c80b287d3 0x2ce030832701d6 0x67c25b88c31249 0x9fe16c820a833f)))) (q (q (q (w 0xae605686c31571 0x20fa16cc11906c9 0x2abc1b2432787c2 0xb6616c8a8487c3) (w 0x2a121e8c3d10415 0x28ea087c2d9021e 0x30c0ba42d9822a 0xfae4fb8a148187)) (q (w 0xae2169c2d30415 0x3c13642b98842 0x1574458426d8026 0xfbe3cb8b5e87db) (w 0x9461ce826904a1 0x9a6400800b1005 0x2c21f8c5651425 0xab2058c13501f2))) (q (q (w 0x3e625b832f127a 0x312a156c43704d9 0x17d2179ca4b05e6 0xccc4f743f392c6) (w 0x16640d343338582 0x185c36b812c87eb 0xde61bc87cc87f3 0x82a1dfc4ad077d)) (q (w 0x4442042c38586 0x72401b43fb90ca 0xd621ffc46b0536 0xb7418d88a7018a) (w 0x12bc59d85d701d6 0x1de43ce81c107fe 0x3162cc801114f2 0x13a41af8c491089))))) (q (q (q (q (w 0xa6c0c685e5037a 0x4ec253831b0ba2 0x3f423882e31676 0x11ac062838100c2) (w 0x192c314866f0b32 0x1bb444c88770dee 0x442d886f30dc6 0xdc0e48778818b)) (q (w 0x11ac14d879d14f2 0x1e541e941c98022 0x3162e080c507ea 0x1f121dec5e30779) (w 0x1e743ca8397046a 0x8d609580050016 0x68c10889f107d1 0x15bc16f81a7031a))) (q (q (w 0x140c42282030a1a 0xa6c1c5855b037a 0x290403a8ad513b6 0x19b433786030e12) (w 0x8d4134832505c6 0x1e7423585c10a12 0x2c450877901fa 0x72203ac12b000a)) (q (w 0xa0443b800b05da 0x1d42d886ed005a 0x1e741cb402d88d6 0x2520d3c00b00eb) (w 0x6f619285b10a42 0x1c843bc81310155 0xc9427581d70386 0x2b433b83f28263)))) (q (q (q (w 0x1544098875c8393 0x6f414d85e10882 0x11ac3e281a704d2 0x4c6005802d0e7e) (w 0x236c3bc818d0391 0xb439f85e101a6 0x16c2069c3250016 0x34c1938095812a)) (q (w 0x4c429c846b064a 0x178c0be838881a7 0x11ac09880d30502 0x2c016873f0f3a) (w 0x10c404b839081a7 0x25e0e384450bc2 0x9b2098c43d04a9 0x68404b84c31512))) (q (q (w 0x9f4283417d838e 0xdb40c48047008a 0x68404b83a1013e 0x4c40ab89090b16) (w 0x1160be81c709c6 0x82a04bc2d10415 0xafc105413183ee 0x5f6160820a82af)) (q (w 0x82a0c4c1f90415 0x7fc10541a183fa 0x6f61658200834f 0x82a0e3c9c30415) (w 0x251c10541c9941a 0x7de511820a83af 0x82a0fcc4290415 0x234c10541fd8f2a)))))))) (q (q (q (q (q (q (w 0x806518820a83ff 0x82a0eec1dd0415 0x3104105423591d6 0x9a65e8820a84ab) (w 0x82a13ec9c10415 0x2f5410542bf9482 0xde16580368583 0x82a002c2cb0009)) (q (w 0x279410541398272 0xb461b5820a8597 0x82a0f7c1ef0415 0xeb410540498092) (w 0xc9e1e1820a85db 0x82a1b5c7a10415 0xf14105436d8756 0x82e199820a8713))) (q (q (w 0xe0a199c9e1108d 0x83442943838b82 0x2c3bc420d8706 0x2c3bd43838022) (w 0x10ac15643918ef2 0xe860be8096855b 0x20c21d5c02d0681 0x179c42343ad805a)) (q (w 0x298c15684ea8787 0xcbc069802d1156 0x179426a80c51062 0x50a069c3251002) (w 0x1de40e08a9f00d6 0x9f613e8846855b 0x46a156c8a10559 0xdb428d82ff04a2)))) (q (q (q (w 0xb6c3ce83990b52 0x25a08dc2ad107a 0x9462f188870b22 0xbfa14cc00b0531) (w 0xf6c3fc42ad84f2 0x4e609c85b886db 0x27721e2c9e110a1 0x9a41b843d38bc6)) (q (w 0x144406a43f3878a 0x78621181e081ab 0x1f321fac1d112f1 0x27841bc812113c2) (w 0x82e2df820a8243 0x22a21bcc9e10709 0x166c4288765190a 0xd3c008876487ff))) (q (q (w 0x112c2db83ff01ae 0x13543c781d308c6 0x35e2f280bb0686 0x1d2c00888ef0e81) (w 0x179405d80d70b6e 0x2ec2d083328177 0x2c1e140bb8b36 0x163c2de826a81af)) (q (w 0x214206bc0d715fa 0x35e05d80d7041a 0x35c0e9c8ef043d 0x35e2cd80d716aa) (w 0x15542e585bd04d9 0x35c05d85e5173e 0x35e0fe81208177 0x802106c8310a22))))) (q (q (q (q (w 0xfa205dc0bb0bca 0xe4439081a3008a 0x1845a580230276 0x1bdc314801101fa) (w 0x2ec00581e50692 0x11141f885828047 0xa541e488a30bc2 0x443ce85c10506)) (q (w 0x4ee05d800b03ca 0x144400880d305c5 0x2c1a486f70cde 0x2a8c0a0884481a7) (w 0x107447342018016 0x8404282a10776 0x59418783030bfe 0xd2c422813502da))) (q (q (w 0x7a410282dd054a 0xb6c1e0822f045a 0x14442e083fb0022 0x192c34086ef0dda) (w 0xd2437a86990dee 0x40405d800b03ca 0xfa409d80d3020e 0x4141c8800b008a)) (q (w 0x1c82010c01101a6 0x144400880210402 0x1bd434c86f70c96 0x2c1a486f30dc6) (w 0x111428b85868043 0xf2445187210bc2 0x170414182950526 0x2ec00581e50022)))) (q (q (q (w 0x2c19281e481a7 0x8140f8413b8176 0x2b40da8135061e 0x17e401b86370c62) (w 0x17c02c80530bfe 0x2f4c1a8834b0042 0x192c01180d30276 0x1bdc37686810cde)) (q (w 0xb6c1e085110692 0x7942e083fb09aa 0x7f2010c0bb0016 0x8409084d5006e) (w 0x4dc00883808043 0xf543a5402388d6 0x34e2cc87f080a7 0x2e390800b0e45))) (q (q (w 0xa2a09ac37110a1 0x7fc5604137837e 0x4ee08c81450082 0x5961f9814587a2) (w 0x9fa0dac23d0241 0x166442d41e5834e 0x29b415d82ec83e3 0x8062f581d90152)) (q (w 0x79410082350d99 0x27840f8420187e6 0x5960b2883f03e3 0x482116c5a90771) (w 0x156c11641898312 0x1ec14b84250dfa 0x280441d812110d2 0x1ca43fc8781065e)))))) (q (q (q (q (w 0x10403189d50bd6 0x1a401e84a7098e 0xedc08c8147022e 0x2a4176859703b2) (w 0xf61f9820102ca 0x1dfa031c1c11701 0x1ee3fb876305f2 0xf82054caaf03dd)) (q (w 0x7541de823503ca 0x287c515411781f6 0x7bc08c8aaf027e 0x7a41a486f70c96) (w 0x73413f8831108a 0xe4a0a3c12104d2 0x1bd433884b30d32 0x10841a480a70106))) (q (q (w 0xbc39081a900be 0x1d7408b88451082 0x484416813b1062 0x165c1768599028e) (w 0xd92053c3f3007a 0x63c11a80a703ca 0x165c1768145041a 0xe5c08d40a787e6)) (q (w 0x51407d83db0fe2 0x165c17683f3014e 0xdb2053c1fd0b32 0x1e0407dc49b05f2) (w 0xef448881c10eca 0x1ecc1a180c9054e 0xac40b08b70822f 0x164c0be80410906)))) (q (w 0xb4c054813f0342 0x3ec3b2827f03fe 0x8d4415811909aa 0x211c08b886903ca) (w 0x1d92054c781028a 0x1e0405481cd01f6 0x54c145108e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555024665588318212),(2,139098422173749),(3,60479448473670),(4,119860593524869),(5,1139528367697166352),(6,1107999321075605670),(7,119860593524871),(8,139102516093015),(9,119860593524883),(10,5903674262249203089521),(12,887303695330680976),(13,13023815693936053395461),(14,10920940892388331790341),(15,279803768797938281253037219872),(16,76472860089295311148228663),(17,83571004596248),(19,421967749017621098016838501415330152333316),(22,76472380415402599543922713),(24,2292169806059954773563903186337800),(25,188022595969046),(26,4169401057655868620822),(27,139094664077365),(28,76473450290564167573430425),(30,869278847165186100),(33,136353737015368),(34,76472860080309007312625748),(36,72846562344928217310609460),(37,1396163716931985415),(38,62871558931741709610090631),(39,194070312574998),(40,381133865048022566926482104952647709884441),(41,136353670168600),(42,10330361346456203501573),(43,14430052518),(46,37222724788103240020365959704943403144),(49,968380033428299912),(50,65804249997893968256935446047940362281),(53,72542965488658743544701060),(56,62871559003799854209179781),(58,9335137985368952414292),(59,1116972980930379829),(61,72542264503375091307651164),(62,783715406275911825),(65,4464621025928227135520),(66,1860048774350102601),(73,97019248719316160239206408),(74,70122162118142023243907127),(75,11946721332),(78,959355790870757508),(83,869278848842907700),(84,5132063712970242125026636386279476),(85,11806208975237504278545),(86,1860034479222349855),(88,25577460692159741781977912399438903222636397125650),(89,40878122108417200351131589983590416409),(91,557134680311587293981375144068),(92,7637744768020833730696),(93,16980385985),(97,8043649713130565681292),(98,76471679078830482542633015),(99,36574175475913289959284768),(100,1157564208629350464),(103,76473450290564167573381265),(105,116560447348790),(106,2454434034649325269473229829021721),(107,426024),(108,12987016787980898795549),(109,12986944719391476154397),(110,14942245541958624911366),(111,138555109081173),(113,549703412597462412191520178318),(114,1441187618040913952),(115,8892154891330926125201),(116,10330559509787811454981),(118,381133865048022566926482073413704879431705),(120,1153060609606951085),(121,163),(123,869295344537821337),(124,436893148011290649),(132,1108016365787668655),(133,16913170556),(134,9150409303414520447096),(135,8855437072706233901188),(136,3925099952609621029030692009547774545323360284),(141,594275299341882503775438430260),(142,1860180166660710432),(143,999917325649174660),(144,1376296),(146,1153027619962527904),(147,95118494507153),(148,15570968781),(150,1720576275800375374),(151,14647106643980540108804),(152,92919806599220),(153,138555109081141),(154,136353804877910),(155,67103020796429785594249361),(156,1121531561441378356),(158,1013428127551193233),(160,911223011752229737491532685329),(162,118211795427380),(171,12282388532),(172,11806353092076122742801),(173,9334921798841399500947),(174,436896996973273110),(180,712789),(183,842261101920100492),(185,40047537162667575893057693577821429896),(188,16174997711),(189,28412044404924499362005014),(190,12550823988),(191,860275500429582487),(192,136905708413121),(193,7181353014),(196,11073388584),(199,16980517057),(202,2150098843603716459575852614696964),(207,436893148682518559),(208,11611185204),(211,11074052148),(214,11806425149669824995345),(218,1044931881580167208),(222,774711505958502453),(227,1153060604707446836),(228,11946467380),(233,136353871233077),(235,968361341596360756),(237,115465034454120277624938558),(238,16577232948),(239,111225344864155832655675433),(240,12986944728737325260817),(242,1089588),(243,139101979836580),(247,8993513524),(248,15033172053),(251,7896012694752540540980),(252,140754468241460),(255,2023476),(259,1076465876877131958),(260,1324083581899038726),(261,9334921798840124416052),(265,1108005919286091926),(268,9076811512392852299977),(271,136353669906485),(272,819750800968704134),(275,1116972980930379861),(277,7748613360533734592657328120717320),(281,138003139313814),(282,1204276),(283,9335034403677772824780),(287,136351656353846),(288,1806001728584532012),(290,7121222419309793493125),(291,812120101421570639296444309529),(293,102266259734690),(296,1139543209829236788),(297,111225344837124888237309997),(298,139104395534388),(300,74959046177398833338679416),(302,1720437186572705854),(305,170427993694255),(306,1648379043718479921),(307,9335169525961855860928),(308,1744948),(310,131956026753228),(311,122060220711091),(312,16174915785),(313,87421711753363),(315,11806208975237504294929),(316,1080995316638531785),(318,9335007370528961495092),(319,1343540),(320,1139528366354800704),(322,4575283464424686731308),(325,67103020796430335752716433),(327,176477925023799),(328,436884901539864605),(332,8322211925),(333,1139533865389334624),(337,12986944728737324965905),(338,16980517028),(339,1139543209829343394),(342,131955825426633),(348,34155733464316877956636703),(349,1116972980930379901),(351,139103791587380),(352,127556838793268),(353,12013690932),(354,860288146155643045),(357,2056244),(358,210014103363639),(360,1139530566317678644),(361,1458228),(362,1139543209829318818),(363,1585320401323024457),(364,968387732626989209),(367,19647332212727234408218646),(371,4058720589364112654367),(373,104465886920854),(374,16912449588),(377,34155733486817281222803473),(378,118211594150023),(380,436899745081057309),(381,1878034033922203674),(383,15973671113),(395,307041168638452088749129302044),(396,307041168527758110209454997532),(398,14905446628856175190060),(400,3023159),(401,11806208971389683367967),(403,869299742315896884),(404,11806353092075787198481),(408,869299743725289634),(409,14228062292),(410,106115154460847),(413,860288145685758111),(415,116561655931021),(416,138552693170260),(418,477898356109135971996419629198),(420,206716306792489),(426,14905446626656480772125),(429,591769494770175552853354463280),(433,16644735101),(434,131951194325124),(435,136355548889173),(436,887298196832829572),(437,11007057972),(440,117661972242518),(441,100617260572807),(442,32039854985043498058162180),(443,1459217412196442116),(444,139102583947384),(446,116561118437440),(447,2398292919408463626248),(449,1139497575264215070),(450,1139547059529613432),(452,16174653492),(458,86321931624581),(461,549700692145365843257385468049),(463,999917328669073543),(464,12550701108),(466,963883583378350214),(468,12986944723789791436832),(469,64080484575676366804410393),(470,626461737411345919634829664281),(471,16912449656),(472,36573843258877927512842257),(473,13023838200941087367185),(474,12101681149487780249668),(478,1139543209829220512),(479,12986944724889437282336),(480,1491011),(482,14362280022),(483,53330005188633),(484,1139542655241158743),(485,1080951881767993476),(486,168797668150216573936684183442075429158916),(487,15053020595190753755202),(489,9335137974920974434463),(490,116558434082840),(491,116558702518300),(493,1499188),(494,954848891298914397),(495,123159530381408),(498,1260139123313870600421830444561783207416397865),(501,1108013065642254471),(502,34155733495845924578508832),(503,3925084980185476497832361012339828235668865028),(505,14362001460),(506,106113409360005),(507,1720568578212225056),(508,945820043848112871114478813250),(509,558512881428783188),(514,554661822473859659052858130574),(524,12986944728737727643665),(543,72845344589573134576918664),(545,106690655276233193636855816),(555,132505044328614),(596,14610298741271156064322),(597,12986944727088862855199),(602,12986944721041146249247),(631,869295344940499094),(723,9150301217023463555192),(740,140754468872379),(755,16712081633),(761,1751936540138848260),(764,1787965337157812228),(766,1878015339741216787),(767,1823994134176776196),(769,3514711),(772,3547445),(773,227052842434582),(776,3481873),(777,3547409),(778,32038674249289998237229062),(781,1585320401255530525),(785,3449113),(787,3514649),(788,3547417),(790,3350811),(799,3350823),(803,3481897),(805,3547433),(808,14942340130748496445506),(809,1819512527466643500),(810,1842030525603495980),(823,3547447),(832,3547457),(842,4169450589554852831249),(843,3481929),(844,3514697),(847,14610298737421724516418),(848,954843394345042004),(850,1134987379439861884),(853,3416405),(876,104465886970006),(881,3481969),(885,1441187618913443888),(892,1117012568181407864),(894,34156213156235533949059120),(901,725163654659670032),(924,1153060607123661005),(971,12987016787981436035104),(975,118210990121107),(981,4464580475937247166496),(982,1585320401323090000),(984,16846069956),(987,9445602261083559821457),(1003,7047444454062500708488),(1014,99136086640987943144554504),(1028,14905446628855839596585),(1033,869296994543485073),(1035,14647012062339038109700),(1037,436899197338763296),(1039,123314603042287727034376258),(1041,16980476083),(1045,1116972980930379896),(1063,1153027619761291439),(1070,1013397337601654920),(1079,210013029589023),(1082,108313439240333),(1083,3383639),(1085,3383607),(1088,170427993677865),(1091,140754468946161),(1092,140754468872411),(1095,23019110462),(1100,3383679),(1101,7822108621017824526366),(1102,16712122537),(1104,5838921759),(1105,1067469668241768532),(1106,869299742987010207),(1110,29319919505397767626555414),(1112,4058720597062372016160),(1119,3514721),(1120,2892097),(1121,1445708813008764960),(1122,10921089541962360733732),(1125,210013029670967),(1127,423374103261872160),(1128,57429843203460139597349006),(1131,1441187618577842208),(1137,140754468831411),(1145,1139531116677685405),(1146,105015844151461),(1148,227055460081686),(1157,194070111248406),(1158,3579091736498750619670),(1159,436896997979717654),(1162,11806353092076122857501),(1163,905310946544763025),(1164,170428664832038),(1168,188022998622278),(1169,47833118335007),(1172,3449161),(1176,51681207705638),(1177,31435539689723368883929156),(1178,1080973869852729385),(1180,139103791849673),(1183,549703412597448901392638066830),(1186,1720513058646966366),(1188,51681409032230),(1191,1589806406750928928),(1193,279803768724151286813908172808),(1200,10330613552982870114321),(1204,99136086609449551411879944),(1205,99136086609449551411879961),(1210,8707655931444088512657),(1212,87971467501701),(1214,139103791587492),(1220,10330424401798990340103),(1225,127557644353669),(1228,87971601817747),(1230,53330676514847),(1231,959367336615452819),(1233,4868332964281059952614886513688712),(1236,120407261962397),(1237,999917329071923353),(1250,72845455265533977341075592),(1255,9150454357554480742416),(1261,210014103412791),(1264,249),(1267,9335137974922383736992),(1270,436900847075967008),(1272,6420241645858012258461),(1273,16913170553),(1278,1585329197751197713),(1279,136353669947512),(1298,1396149973036507155),(1299,9150589481488032718968),(1300,1585320401255964704),(1310,9150553421901131186296),(1317,10330613552982870097937),(1318,4464580457792821968916),(1319,13577871053491303743536),(1326,1139540459775164578),(1329,17181941979),(1331,122060220317767),(1335,170428664832022),(1338,14942340134597927993410),(1340,188022327271455),(1344,1044949476249747589),(1348,112710680551569),(1349,139104933036225),(1352,981886983952621719),(1359,110511657263237),(1361,16980517089),(1366,87421443252359),(1368,10738671751),(1369,16980590765),(1372,12986944724889504325663),(1374,720660063086321797),(1377,1745097),(1378,28724551774),(1383,4169432582853663203336),(1389,10330613566177009647636),(1390,12544222866020157857817),(1399,3579082729297818148893),(1400,111225344864159681416273961),(1401,1108018015054979238),(1405,11806353092075787296797),(1411,131957436039345),(1415,139104396050596),(1416,16980590797),(1423,1108007568553951367),(1425,9076798001593969795207),(1435,12986944728737324982289),(1437,188022998622230),(1440,227054990139423),(1458,130303739035805),(1467,16980476123),(1469,1540282755446136851),(1473,15089914069593136472110),(1477,12987016787981905879113),(1481,11806425149670295044137),(1491,12987016787982040137801),(1493,227055661408278),(1502,2292187139941215097370564656316460),(1503,59847953106113079178043527),(1506,1153027619761152153),(1507,210013029621815),(1509,59847953106111429574983815),(1516,111225344855152482161532969),(1525,53199193144132843315757192),(1538,111229919670200760267186217),(1543,1108017465299157158),(1544,9150287705672744869909),(1561,869299193499590801),(1573,12987016787981905371153),(1578,4169401061503622692881),(1582,9150661540731674001528),(1586,307041168638452088749129244700),(1588,12987016787982039916561),(1595,963883583378350223),(1609,1008906378532282399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2600730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xec0c58b11144d 0x70419380630596 0x8d441581190152 0xfcc0f287b3007a) (w 0x5f447a403d814e 0x27fa031c36106ba 0xfcc01e82ed028a 0x141a01ec9e1014e)) (q (w 0x126457740a7843a 0x216c3fc87650f02 0xd441840a98532 0x1d7408d81050326) (w 0xe0c00883c90fe2 0xd601e846b0536 0x156c1c580a70495 0xb9c45681a103de))) (q (q (w 0x12bc0f181ff0842 0x1fe40c98043020a 0x2a2c42d87810eca 0xb4c0be81ff04fa) (w 0xa641ed827f006a 0x21a2053c2ed007a 0xf6c01a80a71516 0x7fc01e82ed0532)) (q (w 0x1d8c250807a806b 0x7fc09c407b90b2 0x1fe2053c2d30b26 0x3ee4f0878110de) (w 0x12841ee80a70ec9 0x3ec38388bf1716 0x211a053c03d095e 0x29c4f080a90086)))) (q (q (q (w 0x22740904043807a 0x2a64f0885a814f 0xf6c01a807b0086 0xf2a01ac0350b2e) (w 0xd40e6823503ca 0x50c0fb82d2806b 0x76401e846b1562 0x941b24035806a)) (q (w 0xb4c1618ab10292 0xd613f80350382 0xaea021cc930ef9 0xef41768ab1046a) (w 0x9fc012803503c6 0xb4c2f48062804b 0x18c012814880c7 0xbe2012c03504fe))) (q (q (w 0x1fe43c087650942 0x734021859700c7 0x55c01e80250382 0xbb42f18886804b) (w 0xb4c01a82cb004a 0x9601a81ff0302 0x17b4092817d05a5 0x9fc01a802503b2)) (q (w 0xd654f806a804b 0x2ba01ec0690241 0xabc12280c10806 0x10e03781d50486) (w 0x129c25789ab0789 0x1ae11c812080d3 0xd4c18f828d0ca9 0x1ee0728b83069a))))) (q (q (q (q (w 0x1c82057c5990ef1 0x20c2072c7290b32 0x72c55e40fb8b32 0x4660798368822f) (w 0x27203bc9e100ed 0x954090409d81e6 0x49614c83fa8237 0xe7a09cc2c902b5)) (q (w 0x7443db413b899a 0x46008802c8287 0xc8a016c0f3021d 0xc021410f832e) (w 0x560dc80148007 0xc2013c1ed004d 0xaa409040318a1e 0x51615581208087))) (q (q (w 0x4820a3c1f30241 0xacc0904157853a 0x58615a812082b7 0x4820b2c52f0241) (w 0x14d409041818a3a 0x6a615b8120832f 0x4820ecc29f0241 0x1fc090407980f2)) (q (w 0x1ce039812080ff 0x482036c06d0241 0x83c09041318262 0x796108812083c7) (w 0x4820f9c2170241 0x7d409041f7842a 0x7ee0fd812083eb 0x4820fec2310241)))) (q (q (q (w 0x88c11041218476 0x6f611181bc83ff 0x202100c2230579 0x14ac11340818446) (w 0xd9408c854b09ea 0x165c352809d0d42 0x4660fb8504813b 0x8363ff8ac31001)) (q (w 0x20aa08cc5ab0231 0xbaa04ec09d13c2 0x314140420f83ee 0x8414d40c588d6) (w 0x1084602402188d6 0xd0c42d886904ce 0xe9402386d88423 0x2f2023c1190662))) (q (q (w 0x76a01dc0c10076 0x23e407582eb0636 0x226443b85ab03ee 0xfac540809c817b) (w 0xbfc28d82790802 0x264a08cc3990b52 0x4620edc18103f6 0x4c413f41fb8f3e)) (q (w 0xbc416281208263 0x594090421585d6 0xe04580028243 0x22e146831d05c1) (w 0x2bca10ac21500d5 0x27210bc16503ca 0x26004800f0026 0x122007c0bb1001)))))) (q (q (q (q (q (w 0x13da009c54b07b6 0x1da024c55703ea 0x6d2039c03d00e6 0x1ca03bc25704b6) (w 0x93c12941f5858e 0x88e03c81488443 0x2fc04780a104d9 0x294004403b8076)) (q (w 0x28620b84b4811f 0x52603f81cf0291 0xd60e1803510b9 0x111a0e1c15b1865) (w 0x30405c825f07ce 0xe8412540b9811a 0x3cc1c48189042e 0x85e0e58a888183))) (q (q (w 0xe82113c51b1271 0x9d4125822903d2 0x12ac07642298406 0xd92050c7970142) (w 0x155c4ba40ed963e 0x299c4b5422d8342 0x8be39f883f1062 0x2b6a087c295021d)) (q (w 0xf042ff80dd01de 0x7444d140dd85b6 0x10fc04780be81df 0x1e40d4808f8372) (w 0x3cc0e083d283a3 0x23c21a80088463 0x173a047c1a9087e 0x60a11ac347149e)))) (q (q (q (w 0xf4a11cc53d13b6 0x7341ac423b81e6 0x157c14381de847b 0x2ef425983ec83bf) (w 0x6e404742459162 0x108c0e88728811f 0x4a400441b98822 0x4a62c3857f0ace)) (q (w 0x746185828f1229 0x93e14a8421033d 0x152c1388b770011 0x1b24371821084a7) (w 0x108428784d509b6 0x27840e9421190d2 0x4a62a5812883a7 0x28212ac1d917d5))) (q (q (w 0x1c243838629117e 0x97e0ab884e8143 0x9ae0dd833906bd 0x221c0b285bd0251) (w 0x3cc06482d502c2 0x9b62d48b228253 0x4a213cc58f05e9 0x2b0c10f41298686)) (q (w 0x92e079824a843f 0x204a13ec0f31149 0x3cc4f3427f81e6 0xa1e0798a5c8503) (w 0xcea146c0f30661 0x3cc4f8428f81e6 0xa76079839a8537 0x1f214fc0f305a9))))) (q (q (q (q (w 0x3cc01c407d81e6 0x33e07980ce8073 0x39a150c0f309dd 0x3cc0a140e781e6) (w 0x47e079811e8287 0xa9a154c0f30689 0x3cc02342a781e6 0x3ce0798228808f)) (q (w 0x77e440832103bd 0x4fa114cac3108d 0x20aa0eac1d500f2 0x2fc04483fd1796) (w 0x24fc07181530fae 0x13340528137030a 0x20aa052c115036e 0x17e2071caad022e))) (q (q (w 0x92a07fc10301fe 0x2e2081c25502de 0x2240818145028e 0x5160d289528207) (w 0x14041218569008d 0x6042d581f7181e 0x51e0b48846808f 0x12bc249849d07c9)) (q (w 0x21ac561838482df 0x14435418583a6 0x162cf81d310a2 0x317212ac14710a1) (w 0x22242bf85870e72 0x74c48788508557 0xd92157c83b0842 0x7940f9824b0272)))) (q (q (q (w 0x6040ed850312fa 0x169c0fe813e8273 0x6040ed81390a06 0xabc43441f38382) (w 0x180c562813883fb 0x196c1678b3b03d2 0x21441c5838511f2 0x643b2413983a6)) (q (w 0x1e40b5844f08ce 0x1b0c09f8b8b00e6 0x76c47c85a70092 0x21ac1c280050302) (w 0x660e98851031a 0x214443584af0272 0x4e641d886903a6 0x13e4035836f0769))) (q (q (w 0x6416781e90302 0x182434b82e50406 0x11d435b86b30cde 0x214425784210272) (w 0x6641d886903a6 0x643fc81f701ed 0x43409f4019800a 0x4e603c839501ef)) (q (w 0x6743fc87650e52 0x643c088a10326 0x6340e98851000a 0x59c243814e8033) (w 0x194c31585ff0bfa 0x102463b414f8482 0x640fe4167880a 0x2f1c0ca4019901a))))))) (q (q (q (q (q (q (w 0x21dc44c860b16f6 0x223c195814e832b 0x1b0c5c58b3b0d5e 0x12bc0f581ed032a) (w 0x23e432d414f83be 0x12bc1c7814f059e 0x12c0a782ce832b 0x11d435b866f0c12)) (q (w 0x2efa025c4af032a 0x5403e85a7043a 0x1ca40b58765072a 0x1b0c36f81411716) (w 0x5628786410d22 0x12c002838b1756 0x21840e9885102ee 0xfd43b2414f9052))) (q (q (w 0x59c394816b0b4e 0x5418d81411716 0x192c34b86e30d86 0x1adc3598877111e) (w 0x634002814f08ea 0x5dc02584af0a1e 0x74c428883b09aa 0x2034434882910c2)) (q (w 0x173200ac01903fa 0xbbc2c8835904ae 0x44c19b85ab0542 0x203400280150ff2) (w 0x560fe818d10d6 0x22843fc810d0541 0x1ca41ca8175011a 0x1e040c9819d0eca)))) (q (q (q (w 0x140fe818d002a 0x2b0c0e98851101a 0x560e9886b070a 0xaaa00cc1291019) (w 0xe14153854b0a2e 0x21ac00a80c903a6 0x7340314015901a 0x167c00a404b8382)) (q (w 0x1034205818a802b 0x59c0f98359160e 0xe140c0804904fa 0x4143c080498382) (w 0x1354075886b10a2 0x4fa031c1d3000a 0x96c05c412980e6 0x173403987290eca))) (q (q (w 0xb1c0c6819d0326 0x10c26d87810b22 0xa84361833705e2 0x2f40fb820f0b56) (w 0x21a421080630ff2 0x12bc26a883b01d6 0x74c428800510d6 0x2cdc05e86c28087)) (q (w 0x75408287290ff2 0x12bc02182310f02 0x54075880d10d6 0x74c428883b000a) (w 0x4fc4cc80728087 0x140e084a10eca 0x87c2cf804280c7 0x15141bb86948087))))) (q (q (q (q (w 0xe1c2f984fb0d0a 0x262014c0170052 0xa1204cc5550aae 0x93434983e305f6) (w 0xdbc43a87ed0d2a 0xa404c85cd0f62 0x404414872900be 0x77c2878299020e)) (q (w 0x52c0ba883b0086 0x4143c081c102e2 0x20340028851002a 0x2e643581d3070a) (w 0x8aa02ec05d00f9 0x196c32f88990c8e 0x1640f680e1059e 0x127c24a869f025e))) (q (q (w 0xe3400340e1895e 0x266407140078aba 0x1e040e080eb0172 0x74c4288015020a) (w 0x38205cc005101a 0x1d94257850f000e 0x5443088290172 0x20ec02181d310a2)) (q (w 0x4fc16e88c4800f 0x22645e380270bae 0x1b3c361866f0c96 0x12bc0ef8007174e) (w 0x20ec28780eb10c2 0x1e040e081010086 0x74c4288015020a 0x1e4348005101a)))) (q (q (q (w 0x1ca40c981270ec9 0x22fc3c08b3709b6 0xbbc383833706ae 0x2acc2e78823128a) (w 0xe1421080690aae 0x74c15085ab000a 0x10e075883b10d2 0x203443580070ff2)) (q (w 0x4ca003c59f002a 0x140e080698476 0x74c42881050f02 0x251407882a08173) (w 0x1ca459b86c31132 0x32401c80cf0f02 0xe6257880d10d6 0x20ec07580050b3e))) (q (q (w 0x2e43fc81d310a2 0x87c4068015000e 0xcac1108316800f 0x11c4359888f0dc6) (w 0x2e62e1816e802b 0x136c32880850d85 0x5b41aa849f092a 0x1ca2042c421095e)) (q (w 0x211c41483950052 0xc41b787b08053 0x26402f82970b9a 0xa441d40318e52) (w 0x8aa014c00502ea 0x194c01385ff00b2 0x22643718bc70442 0x1b0c364866f0c96)))))) (q (q (q (q (q (w 0x10842578b8b0d9e 0x41c08081df0a1e 0x12541968244804f 0xc44042816d093e) (w 0x16621084af060a 0x144cc85a70251 0x9ec1ec80ee810b 0x4fc17e824b1522)) (q (w 0x1e40ad81c3011a 0x1b0c4fe40e1839a 0x38408288f90e52 0x5c40ed80850f02) (w 0x1643b281cd02ea 0x203400288611052 0x211c25784d5000e 0x74c428886902d2))) (q (q (w 0x2eac42840859076 0x3ac02440e183a6 0x21dc53c878101c2 0x1426a880d0d86) (w 0x20ec43480851716 0x12609981d310a2 0x6e43d6817f00c5 0x22fc18a87651352)) (q (w 0xd6418d85d70e0e 0x58400282db0096 0x21ac2578007101a 0x214441d80490032) (w 0x1e4090406383a6 0x2cdc17487290406 0x22fc0318781020a 0x175c38487070cde)))) (q (q (q (w 0x21ac02583590636 0xb6c02481610032 0x12bc41d880d000a 0xa7a00cc1d310a2) (w 0x203443580c904be 0x1e400180f68093 0x1c1c45f8b370e52 0xcdc14685d70f02)) (q (w 0x1d940e6823d0636 0x11c0b08049062a 0x203400280190ff2 0x2144257883b000e) (w 0x12bc00a400383a6 0x1640ef850f0842 0x1c001882910c2 0x560e988511076))) (q (q (w 0x162417b835b0a0d 0x26401885cd18ca 0x204020803f052e 0x38c09f80290e52) (w 0x540758101020e 0x1643b2899902ea 0x12bc00388611052 0x1e040e08169108e)) (q (w 0x143c002880d1142 0x74c428800303be 0x13a00ac86b1076 0x20a400a8b8b004e) (w 0x74c428800710c2 0x21a42cf883b0006 0x22843c081c100d2 0x74c428880d000a))))) (q (q (q (q (w 0x12bc0c6890c802b 0x20ec21081d310a2 0x12bc0b6890c8033 0x208c1b940278842) (w 0x2d94048808d0102 0xa60ba82a1027e 0xd642c983350401 0x244015828d08ce)) (q (w 0x5d4014810d072a 0x10c00c80270eca 0xc003880d000a 0x20ec43480150ff2) (w 0x74c428886b070a 0x1b0c02188f88033 0x203443580191716 0x74c4288869095e))) (q (q (w 0x6600a87f91076 0xc6c56780b913d9 0x1e041ae805f033a 0x50c5e281cd0e52) (w 0xc1c18985ef0eca 0x143c00c85c1062a 0x14430882910d2 0x135441d8007101a)) (q (w 0xc0e98851095e 0xa8a001c0150ff2 0x73439487651216 0xe414080cf01d6) (w 0x12bc41d880d10d6 0x543fc80030b3e 0xe0e98851000a 0x16741144007830a)))) (q (q (q (w 0x2bea001c0070006 0xd92003c1ab1186 0x268c1fe8bcb04e6 0x40c0ec81e5017e) (w 0x1f405181bf00f2 0x238c2768108802b 0x32c23388d10b1a 0x38c2ad844f02a6)) (q (w 0x5414a850f0dfa 0x1c3b2807d0146 0x31543c080eb0e52 0x20ec21082b902ba) (w 0xe1419284af000a 0x21a40e9885110d6 0x135400183430be2 0x74c43583851586))) (q (q (w 0x5625781d0800f 0x660d9894f03c1 0x18fc36985131265 0x140c1c589490412) (w 0x1134233836f02ca 0x23c10382750822 0x1741248261138a 0x1ca40d4807d00f2)) (q (w 0xc9416d84af0032 0x41c07580070ada 0x6dc435838502ba 0x1e0441d80150eca) (w 0x74c42884d51142 0x6600280030686 0xd4448c82890c29 0x78436786810cde)))))))) (q (q (q (q (q (q (q (w 0x1cc04787290366 0xc2418089991352 0x1c19284af0032 0x1d940db815d020e) (w 0x1e04430883b002a 0xc0e988511142 0x6f41524019800a 0x1f408b8243004f)) (q (w 0x1ca41d981e08053 0x543b280190052 0x57445080eb0f02 0x214425780051076) (w 0x74c4358003064a 0x21ac1c28ac3000e 0x2f2003c59f03a6 0xc2c26d86c3003e))) (q (q (w 0x5621084af0356 0x2ae4394870b0445 0x12bc05e86c318d2 0x6641d88510842) (w 0x2344245800d099d 0x59c10d80a3053a 0x6cc147829b0e52 0x12bc2e7821116ca)) (q (w 0x44c2d583430be2 0x21a41278781036e 0x21ac41d84d510a2 0x543b280190b3e) (w 0x1fe4001800510d2 0x74c428883b000e 0xbc40fa8214801b 0x44c2d5816503ee)))) (q (q (q (w 0x3400182910f02 0x5600280070ff2 0x44c0db899f0251 0x1ca40e581388033) (w 0x1e045a086c303c2 0xc0b488470032 0x74c428883b095e 0x1d9400280070ff2)) (q (w 0xefc1e74015802a 0x1b0c03d80db0c36 0x56200cc1ab0cee 0xfe200fc1e11182) (w 0x12bc06d861b077e 0xa600c88990356 0x12bc096838d1241 0x21dc44c807b0dba))) (q (q (w 0x6401486cf0d02 0x20a4430800d0ada 0xc0d5883b002a 0x96200cc1d310a2) (w 0xcf40b9402980de 0x27c0aa88d08057 0x234415828f0496 0xa401581750112)) (q (w 0x44c0b48847133e 0x7c3c087290e16 0x1fe42578005133a 0x74c428883b000e) (w 0xc00a800d09aa 0x110a00fc0190eca 0x108c0d981e10526 0x5d4394808700be))))) (q (q (q (q (w 0x67a015c1b701ce 0x9a018c4230526 0x72c1ca8175011a 0xac3c080310e52) (w 0x20ec00387f9095e 0x21ac4288015001a 0x74c001801f061a 0x87c00280190eca)) (q (w 0x28c0af824a8007 0x4dc0c581870df2 0xc01b4005837e 0x278409981d310a2) (w 0x1e21780088007 0xa006c11109b1 0x11439040038b36 0x201a00ac75d0ef2))) (q (q (w 0x60c43289db0176 0x3c42440198a7a 0x7e2608008801f 0xa2a013c00f107d) (w 0x10e4003402b899a 0x1034266818a800f 0x94a018c2ff055a 0x109c05a403782f2)) (q (w 0xe602d81af052e 0xfe41982991061 0xea00cc01910a9 0xee038809d00ce) (w 0xea020c00704fe 0x114c10c4007800e 0xee2d482ad0232 0x46a021c39d05b1)))) (q (q (q (w 0xc06b40458006 0x12600183da808f 0x98c1718a250161 0x1a04337862911ae) (w 0x68c2d887ab0dee 0x55c125404b864a 0x1660018268809f 0x30202ec3a10495)) (q (w 0x18e001818903ba 0x1ac0e381e300b9 0xf6001803d036a 0xdac01e81310139) (w 0x62417681810006 0xd0c03185f1007b 0xd8a02ec00309aa 0x164029805d00b2))) (q (q (w 0x17602c89f280a7 0x6840098565050d 0x174009c54b054a 0x27fa031c00300b2) (w 0x1674176406780b2 0xc02c8063108e 0x4d400180590026 0x7ec1ea401380b2)) (q (w 0x1641b8801300b2 0x108411a835080c7 0x20c442282951726 0x1b8c37b86810b32) (w 0x16449a85b10de6 0x17426a85f1064a 0x14c1a1801300c6 0x1d2a031c05901a6)))))) (q (q (q (q (q (w 0x4c031885103f6 0x29432580f280d3 0x289c00486e9000a 0x15142ab855517b2) (w 0x75c1338a630052 0xd4439481ab0eca 0xc9443482950652 0x13541a185f10ff2)) (q (w 0x99a002c003022a 0x19f43718bd90a8a 0x1e042ce82ed000a 0x1d2c1a184d5049e) (w 0x108402c88470a1e 0x1a441d800310d2 0x14c009806310a2 0x164012837c800b))) (q (q (w 0x1641ea80030027 0xc00280128053 0x14e25380828027 0x4e02c801307a9) (w 0x18e3a580251019 0x1600180050026 0x4e02c804513e5 0x8da022c3250129)) (q (w 0x24c4101845716ee 0x152c19284af04e2 0x16423585970216 0x144428b804480d3) (w 0x1642cb8069007e 0x4c02c80d308d6 0xc01e4013800a 0x88418c403d8b2e)))) (q (q (q (w 0xfc3758bc70842 0x6ac34088990dc6 0x1bb437982050a36 0x24c402288cf0dee) (w 0xf2428682950b62 0x165c192810b024a 0xc257846b00b2 0x4c2f8803d01a6)) (q (w 0x1641a1800509aa 0x13da009c0050046 0x8e001818900ee 0x1402c8013028d) (w 0x140318029000b 0xb2c2e640058006 0x228c42480030027 0xa602c856d0b2e))) (q (q (w 0x202416683f704c9 0x1b6c0d8823911ae 0xa62cc8028807b 0x17c401fc00303f1) (w 0x165c42484d50686 0x116001818900b2 0x2114022850d018d 0xf2022c1b100b2)) (q (w 0xf60d888d7052a 0xa406985990089 0xd02014c059000a 0xc02c818904a2) (w 0x9ac06a875c808b 0x1d40d0824b1062 0x94415385e30b92 0x1641e387791082))))) (q (q (q (q (w 0x20041a08003008a 0x12a420c404580b2 0x25845258817079a 0x166402240639312) (w 0x34c00283c10052 0x74000404580b2 0xc14b8a4b12c2 0x20c4029822e8003)) (q (w 0x23cc09182a9000e 0x27c0dd884509aa 0x474019800c803b 0x7441e80fd095e) (w 0x43908979013a 0x18a4420812b1312 0x1bb443b86f70c96 0x16c437a88bf0d32))) (q (q (w 0x58c2e088450a1a 0xf1c3bc81bb1332 0x8cc58880088003 0xaa4116827d0056) (w 0x27c47981230746 0x6ec4cc8979013a 0x314418400d8006 0x1c84006883d0022)) (q (w 0xf1c3bc8001035e 0x17442280470a1a 0x7fa000c0591002 0x15a415f809b009a) (w 0x146c0e282c10802 0xbfc02b82ad044e 0x18c0088721107a 0x125424f80551062)))) (q (q (q (w 0x43ae80d5034a 0x18a41e387791082 0x16c437a88bf0dee 0x170442280470a1a) (w 0x114014880100ba 0xc1e0800500b2 0x36001820a8003 0x9bc09181c90139)) (q (w 0x25a4253838b045e 0x1c4188061174e 0x4ac26a88f303ae 0x1e0018059108a) (w 0x1a00ecb8b0759 0x1e0e2800d04fe 0x205c2fc80cd1499 0x1544c484d90952))) (q (q (w 0x1c3ae81a501b2 0x312c390801d107a 0x1a6445f805d0002 0x16c437b86f50c52) (w 0xf1c3bc80470a1a 0xf0442088451002 0x14022802900b2 0x3a403140018b32)) (q (w 0x1e24b8491035e 0x13a00eca2900a1 0x1b40be81b50046 0x65c0c481ef012e) (w 0x3402040238006 0xc0dd81d711e6 0x16400080d28053 0x19c587886a8003))))))) (q (q (q (q (q (q (w 0xc434818902ca 0x21ac2a580128057 0xc02c88470932 0xce00080668027) (w 0x189c44c867f0079 0xea400e8a750c3e 0x760d884d905ae 0x8945e382470951)) (q (w 0x37404588090bf2 0x24a446b8a251312 0x1a0433786291132 0x1b3c36186c70036) (w 0xc9401b883b003a 0xcc14c886b10a2 0x16442381b10026 0x1fe4015886910c2))) (q (q (w 0x4e00080050782 0x402c80df108d 0x21a4009880d031e 0x62401f40138002) (w 0x15b42f880df0006 0x8c02c884709aa 0xfba00dc0130002 0x22fc512825d01d2)) (q (w 0xbc43d88990c46 0x7bc33b867b0cfe 0xa5419288d71036 0x16442383c10362) (w 0x1fe4002801310c2 0x21ba00ec0030002 0x8e0cc84b70142 0xae05a80870185)))) (q (q (q (w 0x109c52586250c22 0x1ca40d7805b052e 0x23cc0eb800d0052 0x16442380230f02) (w 0xbe001856d10c2 0x2f1c316815102f5 0x12dc050881b103e 0x3d40cc832f01f2)) (q (w 0x188c36480068067 0x21c01c860f0c22 0x184c01540078186 0x109c0038c4b0d9e) (w 0x1ca40d7805b052e 0x23cc0eb800d0052 0xbc06880330f02 0x21ac428801d101a))) (q (q (w 0x16442383c10532 0x4c2b687f910c2 0x58c00080050036 0x1e00080670006) (w 0xb041bd8a2701d9 0x211a014c00309f2 0x8e43080590046 0x2b7407480d906e9)) (q (w 0x1aac31188bf04ba 0x19e433d867f1132 0xc9446b881b0cee 0x21844068295034a) (w 0x6c0038765074e 0x211c00287f90026 0xa2015c00100b2 0x16342c982c30a36))))) (q (q (q (q (w 0x214404b80030ada 0xa600180230f02 0x69c13e8a3d0061 0xac0e280290342) (w 0x1ca42b6829910a2 0x126c011878105e6 0x211c0038c110eca 0x4c00d812b00b2)) (q (w 0x41e080050ff2 0x164423859d0006 0x7402340078002 0x28f200dc001101a) (w 0x289a00ec18b12f2 0x30a00ec01d03ce 0x92c051801d067e 0x1ca44e7822d04fa))) (q (q (w 0x16342c980b3035e 0x3441d8059012e 0xc47981bb03ae 0x155413c85cc801b) (w 0x69c04e813b0012 0x143c0eb88f3001a 0x214443580f90f02 0x108402c88470532)) (q (w 0x512004c0031076 0x243b28c110936 0x4ac02380610036 0x1fe402c8847000a) (w 0x400980071076 0x64f0800100ce 0x160018aa305d9 0x20fc2f388470b2e)))) (q (q (q (w 0x1e0008059108a 0x772004c00305a5 0xc15f400d8006 0x6e00182c08027) (w 0xbb200ec00305a1 0xc0c440238006 0x9600180248053 0x7c2001c00303dd)) (q (w 0x12015c0070002 0x1601580070b3a 0xe5410b801f0059 0x27841b3401f827a) (w 0xf7a002c007000a 0x4054800100b2 0x20c40258014800f 0x167419940159092))) (q (q (w 0x1642cc80268057 0xbe02c80fa804f 0x10c08f82130039 0x762d48115098e) (w 0x15b4003803b005d 0x66c049402f800a 0xa5402f842504ee 0x1c8400f875c8063)) (q (w 0x6340c885990e7e 0x1bdc340835104ee 0x1c2b680590692 0x11c0028295064a) (w 0x74057402f805e 0x22019c00700b2 0x14001826d0b26 0xcc1ea4003898e)))))) (q (q (q (q (q (w 0x260118059005e 0x21c018801f0e51 0x27842b681cf02ea 0xbe0a682fa803f) (w 0x19400b80ff14dd 0x232c25384bb005a 0x19dc44c887b0ada 0x6441a8867d0dc6)) (q (w 0x2bc200bc295064a 0xb628784150aba 0xb400b8303005d 0xd4433c867d0dc6) (w 0x1e0400f87650322 0x218441d874b003a 0x27841e080230012 0xc942b680070076))) (q (q (w 0x260238005052a 0x6b400c85990029 0x1bb43408899021e 0x16428685b10dee) (w 0xec23580010782 0x24002856d000e 0x3d41bf4015808e 0x5c0018780802f)) (q (w 0x15b401d883b00c2 0x27840238005052a 0xe0048015000e 0x2032004c001004e) (w 0xc00483af0176 0x165c001c00713c2 0xe00180590056 0x16439f80250419)))) (q (q (q (w 0x4140c882de8013 0x1ac3bc82830406 0xc941eb8035036a 0xf54004814900fe) (w 0x20c40cb883d0052 0x20f441883ab00b2 0x142b6859900b2 0x29a004c003000e)) (q (w 0xa402c8847001a 0x16741bc810a801b 0x3402c8003002b 0x245c00540098012) (w 0x226c05b83d70156 0xc9433b89230ef2 0x2e41e80110e7e 0xf5c48b83b101c9))) (q (q (w 0x2b43bc889b016e 0x146c009801b0016 0x44192873f044e 0x16bc003810b001e) (w 0x20f400480050a1a 0x165c02c88310006 0x16419940058b32 0x1c02c8014800f)) (q (w 0xdc2002c003000a 0x27ca003c0590006 0x402c80070042 0xc02c8255000a) (w 0x278411f400193c2 0x12400080590fe2 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h63 h64 h74 h92 h94 h108 h110 h114 h115
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2600730 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4068,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z930,(R u101 Z1987 101),Z3327⟩,⟨Z190,Z1180,(R Z2221 u108 108),Z3619⟩,⟨Z528,Z1501,(R u115 (R Z2642 u113 113) 115),Z3882⟩,⟨Z763,(R u114 Z1754 114),Z2908,Z3978⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,Z983,Z2028,Z3433⟩,⟨Z333,Z1215,Z2345,Z3666⟩,⟨Z555,Z1558,(R u115 Z2679 115),Z3907⟩,⟨Z788,(R u115 Z1810 115),(R u58 (R u57 Z2956 57) 58),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2054,Z3508⟩,⟨Z405,(R u121 Z1268 121),Z2409,Z3756⟩,⟨(R (R Z613 u74 74) u108 108),(R Z1605 u127 127),(R u101 (R u85 Z2742 85) 101),Z3930⟩,⟨Z809,(R Z1865 u108 108),Z3158,Z4021⟩⟩,⟨⟨⟨Z161,Z4156,Z161,Z161⟩,Z1129,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3569⟩,⟨Z476,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2482 u108 108) u110 110),Z3828⟩,⟨(R Z670 u69 69),(R (R Z1658 u92 92) u94 94),(R Z2829 u51 51),Z3952⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),Z3304,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z959 u51 51),(R u101 Z1997 101),Z3339⟩,⟨Z284,Z1190,(R (R Z2299 u41 41) u61 61),Z3641⟩,⟨Z533,Z1511,Z2647,Z3886⟩,⟨Z774,Z1760,(R u121 Z2935 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4097,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1011 u28 28),Z2034,Z3439⟩,⟨Z344,Z1219,(R u63 Z2385 63),Z3689⟩,⟨Z564,(R u63 Z1563 63),(R u115 Z2683 115),Z3915⟩,⟨Z792,Z1822,(R u121 (R u115 Z3039 115) 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),Z2060,Z3514⟩,⟨(R u65 Z450 65),(R u121 Z1280 121),Z2417,Z3761⟩,⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R Z1627 u28 28),(R Z2778 u50 50),Z3936⟩,⟨Z813,(R Z1870 u108 108),(R (R Z3206 u94 94) u122 122),Z4025⟩⟩,⟨⟨⟨Z175,Z4162,Z175,Z175⟩,(R u21 Z1144 21),(R (R (R (R Z2169 u74 74) u108 108) u110 110) u122 122),Z3575⟩,⟨Z484,(R (R Z1367 u25 25) u59 59),(R Z2486 u108 108),Z3832⟩,⟨Z683,(R u101 (R u65 Z1692 65) 101),(R u115 Z2851 115),Z3962⟩,⟨Z883,(R u101 Z1935 101),Z3308,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u115 Z969 115),Z2011,Z3395⟩,⟨Z290,Z1197,Z2330,Z3652⟩,⟨Z543,Z1517,Z2667,Z3899⟩,⟨Z780,(R Z1788 u51 51),(R u121 Z2941 121),Z3988⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4103,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1018,Z2045,Z3471⟩,⟨Z358,Z1223,Z2389,Z3719⟩,⟨Z570,Z1580,(R u114 Z2687 114),Z3922⟩,⟨Z796,Z1837,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4011⟩⟩,⟨⟨⟨Z150,Z4130,Z150,Z150⟩,(R u21 Z1081 21),(R u121 Z2102 121),Z3522⟩,⟨Z463,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2432 u127 127),Z3795⟩,⟨(R Z643 u5 5),(R (R Z1631 u28 28) u64 64),Z2793,Z3942⟩,⟨Z817,(R u101 Z1889 101),(R u63 Z3231 63),Z4034⟩⟩,⟨⟨Z180,(R u85 Z1158 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3591⟩,⟨Z516,(R Z1391 u92 92),(R u114 Z2583 114),Z3861⟩,⟨(R (R (R Z720 u74 74) u94 94) u110 110),Z1723,Z2869,Z3966⟩,⟨(R Z908 u50 50),Z1958,(R Z3315 u127 127),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,Z979,Z2020,Z3412⟩,⟨(R Z296 u69 69),Z1202,Z2341,Z3658⟩,⟨Z547,Z1525,(R u115 (R u114 Z2675 114) 115),Z3903⟩,⟨Z784,(R u115 Z1799 115),(R u58 (R u57 Z2949 57) 58),Z3994⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4110,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1039 u92 92),Z2050,Z3500⟩,⟨Z400,Z1228,(R u63 Z2394 63),Z3735⟩,⟨(R (R Z589 u28 28) u44 44),Z1587,Z2692,Z3926⟩,⟨Z805,(R Z1843 u44 44),(R (R (R Z3102 u92 92) u108 108) u122 122),Z4017⟩⟩,⟨⟨⟨Z157,Z4137,Z157,Z157⟩,(R u85 Z1108 85),Z2117,Z3547⟩,⟨Z472,(R (R (R (R Z1340 u74 74) u92 92) u94 94) u122 122),(R (R Z2458 u44 44) u64 64),Z3823⟩,⟨Z651,(R (R Z1653 u92 92) u94 94),Z2799,Z3946⟩,⟨Z822,(R u101 Z1895 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4038⟩⟩,⟨⟨Z184,(R u85 Z1168 85),(R Z2217 u108 108),Z3615⟩,⟨Z520,(R u21 Z1455 21),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3868⟩,⟨Z730,Z1749,(R Z2884 u64 64),Z3970⟩,⟨(R u114 Z924 114),(R u37 Z1971 37),Z3321,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u101 Z1988 101),Z3328⟩,⟨Z192,Z1182,Z2222,Z3620⟩,⟨Z529,Z1503,(R u115 (R Z2643 u113 113) 115),Z3883⟩,⟨Z771,(R u114 Z1755 114),Z2909,Z3981⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4093,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,Z2029,Z3434⟩,⟨Z334,Z1216,Z2353,Z3668⟩,⟨Z556,Z1559,(R u115 Z2680 115),Z3908⟩,⟨Z789,(R u115 Z1811 115),(R u121 (R u115 Z3027 115) 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),Z2055,Z3509⟩,⟨(R u1 Z408 1),(R u121 Z1271 121),Z2412,Z3758⟩,⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z1606,(R u101 (R u85 Z2746 85) 101),Z3931⟩,⟨Z810,Z1867,Z3178,Z4022⟩⟩,⟨⟨⟨Z172,Z4157,Z172,Z172⟩,(R u21 Z1130 21),(R (R (R (R Z2166 u74 74) u108 108) u110 110) u122 122),Z3570⟩,⟨Z477,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2483 u108 108) u110 110),Z3829⟩,⟨Z671,Z1659,(R u115 Z2838 115),Z3957⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1913 37),Z3305,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z962 u51 51),(R u101 Z1998 101),Z3341⟩,⟨Z285,Z1191,(R u101 Z2317 101),Z3645⟩,⟨Z539,Z1512,Z2664,Z3896⟩,⟨Z775,Z1765,(R u121 Z2937 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4098,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1013 u28 28),Z2042,Z3446⟩,⟨Z346,Z1220,Z2386,Z3708⟩,⟨Z565,(R u63 Z1566 63),(R u114 Z2684 114),Z3919⟩,⟨Z793,Z1824,(R u121 (R u115 Z3040 115) 121),Z4008⟩⟩,⟨⟨⟨Z139,Z4124,Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),Z3515⟩,⟨(R Z455 u74 74),Z1288,Z2421,Z3762⟩,⟨Z618,(R (R Z1628 u28 28) u64 64),(R u114 Z2790 114),Z3937⟩,⟨Z814,(R u37 Z1875 37),(R (R (R Z3207 u94 94) u110 110) u122 122),Z4030⟩⟩,⟨⟨⟨Z176,Z4165,Z176,Z176⟩,Z1154,Z2170,Z3577⟩,⟨Z512,(R Z1388 u92 92),(R (R Z2487 u108 108) u110 110),Z3854⟩,⟨Z684,(R u101 (R u65 Z1698 65) 101),(R Z2856 u127 127),Z3963⟩,⟨Z894,(R u101 Z1937 101),Z3309,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,Z2016,Z3399⟩,⟨Z291,Z1199,Z2332,Z3653⟩,⟨Z544,Z1518,(R (R Z2669 u50 50) u51 51),Z3900⟩,⟨Z781,(R Z1791 u51 51),(R u121 Z2944 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1036 u92 92),Z2046,Z3488⟩,⟨Z359,Z1225,(R u63 Z2390 63),Z3721⟩,⟨Z576,Z1582,(R u114 Z2688 114),Z3923⟩,⟨Z797,(R Z1839 u44 44),(R (R Z3099 u108 108) u122 122),Z4012⟩⟩,⟨⟨⟨Z151,Z4131,Z151,Z151⟩,(R u21 Z1085 21),(R u121 Z2106 121),Z3524⟩,⟨Z466,(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),(R Z2434 u127 127),Z3800⟩,⟨Z645,(R (R Z1632 u28 28) u64 64),Z2794,Z3943⟩,⟨Z819,(R u101 Z1890 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4035⟩⟩,⟨⟨Z181,(R u85 Z1159 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3602⟩,⟨Z517,(R Z1392 u92 92),(R u114 Z2586 114),Z3862⟩,⟨(R (R (R Z722 u74 74) u94 94) u110 110),Z1727,(R Z2880 u64 64),Z3967⟩,⟨Z921,(R u37 Z1959 37),Z3317,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u115 Z980 115),Z2022,Z3417⟩,⟨(R Z298 u69 69),Z1203,Z2342,Z3660⟩,⟨Z548,Z1553,(R u115 (R u114 Z2676 114) 115),Z3904⟩,⟨Z785,(R u115 Z1801 115),(R u58 (R u57 Z2950 57) 58),Z3995⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4111,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1040 u92 92),Z2051,Z3501⟩,⟨Z401,Z1230,(R u63 Z2398 63),Z3737⟩,⟨(R (R Z590 u28 28) u44 44),Z1591,(R u37 (R u21 Z2710 21) 37),Z3927⟩,⟨Z806,(R Z1844 u44 44),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4018⟩⟩,⟨⟨⟨Z158,Z4138,Z158,Z158⟩,(R u85 Z1109 85),(R u58 Z2134 58),Z3563⟩,⟨Z473,Z1341,(R (R Z2460 u44 44) u64 64),Z3824⟩,⟨Z656,(R (R Z1654 u92 92) u94 94),Z2806,Z3949⟩,⟨Z823,(R u101 Z1898 101),Z3301,Z4039⟩⟩,⟨⟨Z185,(R u85 Z1169 85),(R Z2218 u108 108),Z3616⟩,⟨Z521,(R (R Z1470 u25 25) u61 61),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3875⟩,⟨Z747,(R u114 Z1750 114),(R Z2885 u64 64),Z3971⟩,⟨(R u114 Z925 114),Z1983,Z3322,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,Z941,(R u101 Z1995 101),Z3333⟩,⟨Z193,Z1187,(R u37 Z2278 37),Z3632⟩,⟨Z531,Z1506,(R u115 (R Z2644 u113 113) 115),Z3884⟩,⟨Z772,(R u114 Z1757 114),Z2910,Z3982⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4095,(R u65 Z64 65),(R u65 Z64 65)⟩,Z996,Z2030,Z3436⟩,⟨Z335,Z1217,Z2354,Z3670⟩,⟨Z557,(R u63 Z1560 63),(R u115 Z2681 115),Z3909⟩,⟨Z790,Z1813,(R u121 Z3028 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),Z2057,Z3510⟩,⟨(R (R Z429 u25 25) u41 41),(R u121 Z1274 121),Z2413,Z3759⟩,⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z1609,Z2753,Z3934⟩,⟨Z811,(R Z1868 u108 108),Z3186,Z4023⟩⟩,⟨⟨⟨Z173,Z4158,Z173,Z173⟩,(R u21 Z1133 21),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3572⟩,⟨Z480,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2484 u108 108) u110 110),Z3830⟩,⟨Z674,(R u37 (R u1 Z1666 1) 37),(R u115 Z2839 115),Z3958⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),Z3306,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4076,(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,(R u101 Z2000 101),Z3385⟩,⟨Z287,Z1193,(R u101 Z2320 101),Z3649⟩,⟨Z541,Z1513,Z2665,Z3897⟩,⟨Z777,Z1770,(R u121 Z2938 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4099,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1014 u28 28),Z2043,Z3449⟩,⟨(R Z349 u69 69),Z1221,Z2387,Z3716⟩,⟨Z566,(R u63 Z1571 63),(R u114 Z2685 114),Z3920⟩,⟨Z794,Z1828,(R u121 Z3041 121),Z4009⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,Z1076,(R u121 Z2096 121),Z3519⟩,⟨Z460,Z1305,Z2426,Z3763⟩,⟨Z621,(R (R Z1629 u28 28) u64 64),(R u114 Z2791 114),Z3938⟩,⟨Z815,(R u37 Z1879 37),(R (R (R Z3209 u94 94) u110 110) u122 122),Z4031⟩⟩,⟨⟨Z177,(R u85 Z1156 85),Z2188,Z3578⟩,⟨Z513,(R Z1389 u92 92),(R u114 Z2579 114),Z3858⟩,⟨Z687,(R u101 (R u65 Z1703 65) 101),Z2859,Z3964⟩,⟨Z897,(R u101 Z1938 101),Z3310,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4081,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u115 Z971 115),Z2017,Z3403⟩,⟨Z293,Z1200,Z2333,Z3654⟩,⟨Z545,Z1519,(R (R Z2671 u50 50) u51 51),Z3901⟩,⟨Z782,Z1796,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3992⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4105,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1037 u92 92),Z2047,Z3491⟩,⟨Z379,Z1226,Z2391,Z3722⟩,⟨(R Z587 u44 44),Z1584,(R u114 Z2689 114),Z3924⟩,⟨Z799,(R Z1840 u44 44),(R (R Z3100 u92 92) u122 122),Z4013⟩⟩,⟨⟨⟨Z155,Z4135,Z155,Z155⟩,(R u85 Z1103 85),(R u121 Z2109 121),Z3525⟩,⟨Z470,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2435,Z3817⟩,⟨Z647,Z1641,(R u114 Z2796 114),Z3944⟩,⟨Z820,(R u101 Z1891 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4036⟩⟩,⟨⟨Z182,(R u85 Z1166 85),(R (R Z2195 u44 44) u59 59),Z3613⟩,⟨Z518,Z1393,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3863⟩,⟨(R (R (R Z723 u74 74) u94 94) u110 110),(R Z1735 u50 50),(R Z2881 u64 64),Z3968⟩,⟨(R u114 Z922 114),(R u37 Z1960 37),Z3318,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4085,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u115 Z981 115),Z2023,Z3424⟩,⟨(R Z322 u5 5),Z1213,Z2343,Z3663⟩,⟨Z550,Z1554,(R u115 (R u114 Z2677 114) 115),Z3905⟩,⟨Z786,(R u115 Z1808 115),(R u58 (R u57 Z2952 57) 58),Z3996⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1041 u92 92),Z2052,Z3505⟩,⟨Z403,Z1231,(R u63 Z2399 63),Z3742⟩,⟨(R (R Z591 u28 28) u44 44),Z1596,(R u37 (R u21 Z2716 21) 37),Z3928⟩,⟨Z807,Z1845,(R u121 Z3137 121),Z4019⟩⟩,⟨⟨⟨Z159,Z4139,Z159,Z159⟩,(R u85 Z1112 85),Z2135,Z3564⟩,⟨Z474,Z1358,(R (R Z2461 u44 44) u64 64),Z3825⟩,⟨Z657,(R (R Z1655 u92 92) u94 94),(R u63 Z2814 63),Z3950⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),Z3302,Z4040⟩⟩,⟨⟨Z186,(R u85 Z1170 85),(R Z2219 u108 108),Z3617⟩,⟨Z522,(R u85 Z1487 85),(R u115 Z2630 115),Z3880⟩,⟨Z749,(R u114 Z1752 114),Z2887,Z3972⟩,⟨(R u114 Z927 114),(R u101 Z1985 101),Z3323,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4073,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R u101 Z1996 101),Z3337⟩,⟨Z247,Z1189,(R u37 Z2285 37),Z3635⟩,⟨Z532,Z1507,(R u115 (R Z2646 u113 113) 115),Z3885⟩,⟨Z773,(R u114 Z1758 114),Z2911,Z3983⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4096,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1010 u28 28),Z2031,Z3437⟩,⟨Z343,Z1218,Z2382,Z3680⟩,⟨Z560,(R u63 Z1562 63),(R u115 Z2682 115),Z3914⟩,⟨Z791,Z1818,(R u121 Z3029 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4121,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),Z2058,Z3512⟩,⟨(R u65 Z443 65),(R u121 Z1277 121),Z2415,Z3760⟩,⟨(R (R Z616 u92 92) u108 108),Z1620,Z2769,Z3935⟩,⟨Z812,(R Z1869 u108 108),(R (R Z3205 u110 110) u122 122),Z4024⟩⟩,⟨⟨⟨Z174,Z4159,Z174,Z174⟩,(R u21 Z1142 21),(R (R (R Z2168 u74 74) u110 110) u122 122),Z3574⟩,⟨Z481,(R (R Z1366 u28 28) u59 59),(R Z2485 u110 110),Z3831⟩,⟨Z675,(R u37 (R u1 Z1672 1) 37),Z2842,Z3961⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),Z3307,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4077,(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,Z2009,Z3394⟩,⟨Z288,Z1195,(R Z2325 u110 110),Z3651⟩,⟨Z542,Z1514,Z2666,Z3898⟩,⟨Z778,Z1774,(R u121 Z2940 121),Z3987⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,(R Z1015 u28 28),Z2044,Z3465⟩,⟨(R Z352 u69 69),Z1222,(R u63 Z2388 63),Z3718⟩,⟨Z567,(R u63 Z1572 63),(R u114 Z2686 114),Z3921⟩,⟨Z795,Z1831,Z3052,Z4010⟩⟩,⟨⟨⟨Z149,Z4128,Z149,Z149⟩,(R u21 Z1078 21),(R u121 Z2100 121),Z3521⟩,⟨Z462,(R (R Z1309 u25 25) u28 28),(R Z2429 u127 127),Z3764⟩,⟨(R Z642 u5 5),(R Z1630 u64 64),(R u114 Z2792 114),Z3940⟩,⟨Z816,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3210 u94 94) u110 110) u122 122),Z4032⟩⟩,⟨⟨Z178,(R u85 Z1157 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3579⟩,⟨Z515,(R Z1390 u92 92),(R u114 Z2580 114),Z3860⟩,⟨(R (R Z718 u74 74) u94 94),Z1712,Z2866,Z3965⟩,⟨(R Z906 u50 50),(R Z1957 u110 110),(R Z3311 u127 127),Z4053⟩⟩⟩,⟨⟨⟨⟨Z35,Z4082,Z35,Z35⟩,(R u115 Z972 115),Z2019,Z3408⟩,⟨(R Z294 u69 69),Z1201,Z2340,Z3656⟩,⟨Z546,Z1524,(R u115 (R u114 Z2674 114) 115),Z3902⟩,⟨Z783,(R u115 Z1797 115),(R u58 (R u57 Z2947 57) 58),Z3993⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4108,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,Z2048,Z3495⟩,⟨Z392,Z1227,(R u63 Z2392 63),Z3724⟩,⟨(R (R Z588 u28 28) u44 44),Z1585,Z2690,Z3925⟩,⟨Z804,(R Z1842 u44 44),(R (R (R Z3101 u92 92) u108 108) u122 122),Z4014⟩⟩,⟨⟨⟨Z156,Z4136,Z156,Z156⟩,(R u85 Z1106 85),Z2112,Z3540⟩,⟨Z471,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z2456 u44 44) u64 64),Z3820⟩,⟨Z648,Z1642,(R u114 Z2797 114),Z3945⟩,⟨Z821,(R u101 Z1894 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4037⟩⟩,⟨⟨Z183,(R u85 Z1167 85),(R (R Z2196 u41 41) u59 59),Z3614⟩,⟨Z519,(R u21 Z1449 21),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3864⟩,⟨Z724,(R Z1737 u50 50),(R Z2883 u64 64),Z3969⟩,⟨Z923,(R u37 Z1961 37),Z3319,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4086,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u115 Z982 115),Z2025,Z3432⟩,⟨Z331,Z1214,Z2344,Z3665⟩,⟨Z551,(R u63 Z1557 63),(R u115 Z2678 115),Z3906⟩,⟨Z787,Z1809,(R u58 (R u57 Z2953 57) 58),Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4115,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),Z2053,Z3506⟩,⟨Z404,(R u121 Z1265 121),(R u63 Z2401 63),Z3746⟩,⟨(R (R Z612 u74 74) u92 92),(R Z1601 u127 127),(R u101 (R u85 Z2736 85) 101),Z3929⟩,⟨Z808,Z1848,(R u121 Z3138 121),Z4020⟩⟩,⟨⟨⟨Z160,Z4154,Z160,Z160⟩,(R Z1128 u94 94),(R (R Z2139 u41 41) u44 44),Z3568⟩,⟨Z475,(R (R Z1362 u25 25) u28 28),Z2469,Z3826⟩,⟨Z660,(R Z1656 u94 94),(R u63 Z2815 63),Z3951⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),Z3303,Z4041⟩⟩,⟨⟨Z187,(R u85 Z1171 85),(R Z2220 u108 108),Z3618⟩,⟨Z524,(R Z1496 u94 94),(R u115 (R Z2641 u113 113) 115),Z3881⟩,⟨Z762,Z1753,Z2907,Z3977⟩,⟨(R u114 Z929 114),(R u101 Z1986 101),Z3325,Z4067⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

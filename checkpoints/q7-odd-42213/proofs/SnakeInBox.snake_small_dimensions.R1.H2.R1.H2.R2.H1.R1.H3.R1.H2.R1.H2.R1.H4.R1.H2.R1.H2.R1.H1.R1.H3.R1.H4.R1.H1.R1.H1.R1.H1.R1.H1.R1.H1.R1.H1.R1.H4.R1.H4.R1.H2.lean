import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (lf 57727112241189) (lf 1026937276964839556) (lf 57731273269289)) (node (node (lf 110512261111941) (lf 126455112319016) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 5302181903) (lf 67076786634802)) (node (lf 117108525670547) (lf 4228309031) (lf 1108004270019068102) (lf 140204578824383)) (node (lf 10625612834976674545680) (lf 106115557138589) (lf 123710025162959) (lf 3326251))) (node (node (node (lf 10000343173) (lf 125353990062096) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 127008023060679) (lf 16712016101)) (node (node (lf 918828891648401540) (lf 123157516910646) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702697) (lf 53331750412361) (lf 9224480056518695862450)) (node (lf 3691192327) (lf 101717107875993) (lf 136903762026697) (lf 3260675)) (node (lf 55528357437477) (lf 11732696719620923932718) (lf 6913040483) (lf 3326271))) (node (node (node (lf 11208302727) (lf 92369446043676) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 468418346611146760) (lf 130307497500845)) (node (node (lf 172051) (lf 126457259802696) (lf 172051) (lf 172051)) (lf 3691405331) (lf 14027399313) (lf 16577781943)) (node (lf 119309428007049) (lf 9150449853405433495704) (lf 14967070931) (lf 3293461)) (node (lf 125906229502117) (lf 35738221944865) (lf 9003074085041039229124) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 1638472) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 5436448837) (lf 1958125)) (node (node (lf 15944596496389) (lf 139653010145376) (lf 15944596496389) (lf 15944596496389)) (lf 32988905898004) (lf 5704818709) (lf 1007677)) (node (lf 103914654638221) (lf 35738222026805) (lf 5704884253) (lf 3178789)) (node (lf 10847144912193109417990) (lf 55531042086981) (lf 495452590436827174) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (lf 468400752277372964) (lf 56630687899719) (lf 66527500509225)) (node (node (lf 110512261243017) (lf 109963242962996) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 4058707078566841466894) (lf 2007251)) (node (lf 117108525703317) (lf 855785096552530086) (lf 119311441764553) (lf 2089153)) (node (lf 88521223381137) (lf 864795044787617948) (lf 1144037465621479638) (lf 3260721))) (node (node (node (lf 11074117765) (lf 98966247473176) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123400) (lf 118211393151111) (lf 136904835899561)) (node (node (lf 44533509529617) (lf 109964048269376) (lf 44533509529617) (lf 44533509529617)) (lf 97318390276241) (lf 53331750363153) (lf 16443547861)) (node (lf 5838921735) (lf 106115288703129) (lf 136904298930329) (lf 3350935)) (node (lf 29140078338053) (lf 106115691372719) (lf 1876069) (lf 3227973))) (node (node (node (lf 13356032135) (lf 109961632350236) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 8560226109437932765320) (lf 69826438291503)) (node (node (lf 679955) (lf 123159530176596) (lf 679955) (lf 679955)) (lf 12148170899) (lf 5704933395) (lf 16711884985)) (node (lf 972878684850651272) (lf 4094124083) (lf 1126021967331868826) (lf 3277079)) (node (lf 1026919682362613892) (lf 292768064666468384) (lf 9003074083391570215076) (lf 3293521))) (node (node (node (lf 79790579942186610048679940) (lf 1867876) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 893005) (lf 1958065)) (node (node (lf 46730922074117) (lf 139653412798566) (lf 46730922074117) (lf 46730922074117)) (lf 103916265447589) (lf 972894631594852500) (lf 69827243663455)) (node (lf 846764701413179532) (lf 35738221977629) (lf 1826911) (lf 3309861)) (node (lf 100616656707719) (lf 11953940565911115702276) (lf 9076870068535266394310) (lf 3342691)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 56630687883271) (lf 128108608659657)) (node (node (lf 1155085) (lf 125356405981236) (lf 1155085) (lf 1155085)) (lf 35737416605737) (lf 14027448463) (lf 2023635)) (node (lf 99516339626117) (lf 1107989974287311014) (lf 136904298930391) (lf 1843393)) (node (lf 123705863938193) (lf 69823350956091) (lf 1843297) (lf 3277107))) (node (node (node (lf 13221798021) (lf 116558433779736) (lf 13221798021) (lf 13221798021)) (lf 483375) (lf 1035941177416278150) (lf 15638012073)) (node (node (lf 2951695242168969035784) (lf 125357211287616) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12953460905) (lf 15101206735) (lf 17114800375)) (node (lf 1253401) (lf 136901614280857) (lf 9150593986187843141784) (lf 3178765)) (node (lf 10773348923201055662084) (lf 864796144299327662) (lf 57731139018789) (lf 3211591))) (node (node (node (lf 40133315338247) (lf 125354795368476) (lf 40133315338247) (lf 40133315338247)) (lf 12685025453) (lf 647245) (lf 17114718439)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 14430150867) (lf 1007675)) (node (lf 102814874558611) (lf 12819341499) (lf 6107602973) (lf 3195163)) (node (lf 25841275035655) (lf 12953526433) (lf 61029808365639) (lf 3342675))) (node (node (node (lf 92918464454791) (lf 98967321215016) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 13758931085) (lf 1712305)) (node (lf 46732801122309) (lf 9002857885867424759956) (lf 1098997070629994644) (lf 69827176546366)) (node (lf 53328528777241) (lf 4362575901) (lf 69825498701911) (lf 3260711)) (node (lf 127005338427527) (lf 125908377215173) (lf 9076870068535266164902) (lf 3342697)))) (node (node (node (node (lf 2483200005) (lf 105562780467216) (lf 2483200005) (lf 2483200005)) (lf 101716168335497) (lf 12027736550504854511622) (lf 15638257833)) (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 11215841098488869093392) (lf 16040845519) (lf 2056371)) (node (lf 6641530511650192507012) (lf 101717107974297) (lf 136903762043033) (lf 3195139)) (node (lf 864779649611399312) (lf 69823216705591) (lf 6510223393) (lf 3162431))) (node (node (node (lf 319495) (lf 126454038577176) (lf 319495) (lf 319495)) (lf 1532079) (lf 468418346611163204) (lf 7315693613)) (node (node (lf 7674638256168252850316) (lf 116561655005256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691421747) (lf 14027432137) (lf 17114783975)) (node (lf 18143619751945) (lf 7084382990303170461848) (lf 1007707) (lf 3293453)) (node (lf 125905692598437) (lf 1581121) (lf 468429893160960036) (lf 3162443))) (node (node (node (lf 13745036271621) (lf 1376296) (lf 13745036271621) (lf 13745036271621)) (lf 15906218149) (lf 1794253) (lf 17114718383)) (node (node (lf 46730922074131) (lf 139652339056726) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 14430134419) (lf 17114816699)) (node (lf 1286173) (lf 12550824091) (lf 6510256157) (lf 3211553)) (node (lf 56627600613383) (lf 55530505183301) (lf 495453140528414790) (lf 3211615))) (node (node (node (lf 110512261111943) (lf 116559507521576) (lf 110512261111943) (lf 110512261111943)) (lf 11879702671) (lf 6376005711) (lf 1007667)) (node (lf 86321931657363) (lf 1499191) (lf 51682885648454) (lf 17114816735)) (node (lf 35736342700049) (lf 95507501207548606221221916) (lf 12913153249393756520526) (lf 3195179)) (node (lf 1035927981531652230) (lf 125907840311429) (lf 57731273498697) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3260783) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 1630279) (lf 66527500738633)) (node (node (lf 92919001391241) (lf 139649252048936) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 7449862223) (lf 2023669)) (node (lf 117110136283283) (lf 34088551858214) (lf 1108007568621101254) (lf 9408965512754617893054)) (node (lf 10625756950164750401552) (lf 103915996946589) (lf 140202833862871) (lf 3178801))) (node (node (node (lf 11074084997) (lf 126453501706256) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 118210990497927) (lf 15638241481)) (node (node (lf 96216999387271) (lf 125356540198966) (lf 96216999387271) (lf 96216999387271)) (lf 12953460911) (lf 53331750412305) (lf 16712114405)) (node (lf 5838675975) (lf 136901614297257) (lf 119311307448473) (lf 3293443)) (node (lf 29139809902597) (lf 11732696719620923899950) (lf 194620404039779) (lf 3350935))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 119310502125765) (lf 130307430383788)) (node (node (lf 3422724115) (lf 136352864600136) (lf 3422724115) (lf 3422724115)) (lf 11289668611578937106450) (lf 15101206673) (lf 16577650871)) (node (lf 828750302635262088) (lf 9150449853405299277976) (lf 16846151899) (lf 3326229)) (node (lf 125906229436549) (lf 292768064666468384) (lf 9003074085041039229092) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 1736788) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 663629) (lf 16040960177)) (node (node (lf 29139004497941) (lf 126459138850916) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447603) (lf 46734747664404) (lf 892989)) (node (lf 720662262378037388) (lf 4362575931) (lf 696349) (lf 3195173)) (node (lf 100617059377319) (lf 55531042021381) (lf 128108608413863) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 468396903785332744) (lf 47833655336967) (lf 13282128667113555558440)) (node (node (lf 6198790635083801870468) (lf 116560312827956) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622121) (lf 14027448519) (lf 2007219)) (node (lf 99516071190661) (lf 9076653869361651925158) (lf 136903762043093) (lf 17114603713)) (node (lf 106113677893785) (lf 864795044384964764) (lf 1144037465621479630) (lf 3326257))) (node (node (node (lf 13221601413) (lf 100065759117336) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 127007486173319) (lf 128108474212521)) (node (node (lf 2951623176328392572936) (lf 116561118134336) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879686313) (lf 12396576851988690042896) (lf 16443547829)) (node (lf 1252030384833708038) (lf 136902151184565) (lf 136903761928345) (lf 3178761)) (node (lf 55528894341157) (lf 140200686117047) (lf 59930162520133) (lf 3260741))) (node (node (node (lf 891803995215036551) (lf 116558702215196) (lf 891803995215036551) (lf 891803995215036551)) (lf 4094009357) (lf 8560262138234951729288) (lf 61029808201775)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 6107619411) (lf 9187586568371679461560)) (node (lf 972878685320454280) (lf 4228341811) (lf 6510305365) (lf 3293463)) (node (lf 1026919682631049348) (lf 35738289045536) (lf 9003074085041038983332) (lf 3162451))) (node (node (node (lf 79791760533807327459983364) (lf 1884262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3154436111) (lf 14027432133) (lf 1941713)) (node (node (lf 46732801155093) (lf 139654620758136) (lf 46732801155093) (lf 46732801155093)) (lf 101716973625493) (lf 1098997070630109332) (lf 69827243663423)) (node (lf 1318945) (lf 4362575925) (lf 53332690034775) (lf 3326245)) (node (lf 127005875314855) (lf 117111747322053) (lf 9076870068535266394278) (lf 3178857)))) (node (node (node (node (lf 1409359877) (lf 1179664) (lf 1409359877) (lf 1409359877)) (lf 92919941079177) (lf 12027664488512367419398) (lf 128108608659625)) (node (node (lf 9887797121271134814221) (lf 126455917625396) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 26941055115281) (lf 14966972615) (lf 2023603)) (node (lf 117108525670533) (lf 1107989974220161190) (lf 123709622509721) (lf 139654621561024)) (node (lf 123708011454621) (lf 35738356211759) (lf 6510338129) (lf 3309875))) (node (node (node (lf 1105927) (lf 117657945423896) (lf 1105927) (lf 1105927)) (lf 163831125229612) (lf 1035945575865442438) (lf 136904835670185)) (node (node (lf 6493974569610265067656) (lf 126456722931776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879653521) (lf 123709085573265) (lf 16712130791)) (node (lf 2214797333) (lf 106115288604825) (lf 1794139) (lf 3195149)) (node (lf 10773348927599370608644) (lf 1144019871287689398) (lf 59930162274341) (lf 3227975))) (node (node (node (lf 22541666164743) (lf 126454307012636) (lf 22541666164743) (lf 22541666164743)) (lf 15906250925) (lf 745551) (lf 16040911055)) (node (node (lf 945853788618653843) (lf 125358687682646) (lf 945853788618653843) (lf 945853788618653843)) (lf 33538661834789) (lf 14698586323) (lf 8523833435)) (node (lf 120407060603027) (lf 12685107355) (lf 745501) (lf 3244315)) (node (lf 56628003282983) (lf 7121298999747529801888) (lf 61029808365607) (lf 3178845))) (node (node (node (lf 110510650499207) (lf 100066832859176) (lf 110510650499207) (lf 110510650499207)) (lf 4058562945784431820814) (lf 1062963875027648652) (lf 1071986469257216176)) (node (lf 83417800140907063963435012) (lf 9002839869819446395028) (lf 1761367) (lf 69827176415294)) (node (lf 35736342732817) (lf 33538661785629) (lf 69825498701903) (lf 3309863)) (node (lf 127005875298439) (lf 117111478853765) (lf 9076870067985174806694) (lf 3178861)))) (node (node (node (node (lf 4630683653) (lf 109960827043856) (lf 4630683653) (lf 4630683653)) (lf 128104447402121) (lf 118211393167559) (lf 136904835915977)) (node (node (lf 112710479126669) (lf 109963377180726) (lf 112710479126669) (lf 112710479126669)) (lf 11215908654132681342992) (lf 14966972559) (lf 1859795)) (node (lf 7822230220957683957892) (lf 136901614297269) (lf 123709622493385) (lf 3219847)) (node (lf 1008911880453062800) (lf 69823216672815) (lf 53332622835744) (lf 3211583))) (node (node (node (lf 581639) (lf 136349643374616) (lf 581639) (lf 581639)) (lf 12483674284) (lf 360328107062231048) (lf 1639370194458083372)) (node (node (lf 7674638256168252850312) (lf 117661166649416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 14027432081) (lf 17114783959)) (node (lf 17593863929864) (lf 9150449853405433594024) (lf 745499) (lf 3178773)) (node (lf 99517145063557) (lf 35738356260913) (lf 486445941139210276) (lf 3195211))) (node (node (node (lf 40133315338245) (lf 1474612) (lf 40133315338245) (lf 40133315338245)) (lf 15906349229) (lf 1794255) (lf 140203773452495)) (node (node (lf 29139004465171) (lf 125359358771296) (lf 29139004465171) (lf 29139004465171)) (lf 32988906012708) (lf 14698569875) (lf 16846119099)) (node (lf 2214830101) (lf 16845856923) (lf 794701) (lf 3244321)) (node (lf 56628540203047) (lf 55531042054213) (lf 495453140528414758) (lf 3277151))) (node (node (node (lf 84122371432581) (lf 117659019165736) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 7449747535) (lf 811091)) (node (lf 99516071190675) (lf 34638307680295) (lf 9076798002144061571270) (lf 17114816703)) (node (lf 53328528744465) (lf 106115557187765) (lf 12913288357932669026382) (lf 3244331)) (node (lf 1384489) (lf 125908377182341) (lf 57731273498665) (lf 3342701))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 47834058006599) (lf 66527500738601)) (node (node (lf 110511187435657) (lf 100067638165556) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 6375989263) (lf 2056437)) (node (lf 86321931657349) (lf 101717107957927) (lf 1108007568553951430) (lf 2089209)) (node (lf 10625756967207516209176) (lf 864795044787683500) (lf 140202699612375) (lf 3211569))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 127007083520135) (lf 15638241449)) (node (node (lf 113811198713999) (lf 126456051843126) (lf 113811198713999) (lf 113811198713999)) (lf 11879702673) (lf 53331750395977) (lf 16712114389)) (node (lf 5838921753) (lf 136901614297241) (lf 136903762026649) (lf 3318163)) (node (lf 55528894308389) (lf 11732696719070832541742) (lf 15504023779) (lf 3178821))) (node (node (node (lf 11208351879) (lf 100066027552796) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 8560262142083443769540) (lf 1957999)) (node (node (lf 221203) (lf 139651399532616) (lf 221203) (lf 221203)) (lf 12282405043) (lf 1728595) (lf 2039929)) (node (lf 972865490711117960) (lf 1531963) (lf 14967070875) (lf 3211543)) (node (lf 810742502202318980) (lf 35738289143856) (lf 8707908163813707907236) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 1753174) (lf 40134926016521) (lf 40134926016521)) (lf 3288719375) (lf 630853) (lf 1958121)) (node (node (lf 46731190542357) (lf 139653278580836) (lf 46731190542357) (lf 46731190542357)) (lf 101716973740197) (lf 119311307530389) (lf 8188166204)) (node (lf 846764701413228692) (lf 4094124085) (lf 630813) (lf 3227941)) (node (lf 96218610196615) (lf 11953868503918762827780) (lf 127008828350631) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 468400752277372936) (lf 56629748359175) (lf 15638257893)) (node (node (lf 7379454313395251101828) (lf 117659824472116) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26941189333009) (lf 14966989007) (lf 2056439)) (node (lf 117108257235077) (lf 1107989974287311026) (lf 119311441764505) (lf 2040033)) (node (lf 123705863938201) (lf 1564735) (lf 1144037465621446862) (lf 3162419))) (node (node (node (lf 11074183301) (lf 105563317338136) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 127008023044231) (lf 16712016073)) (node (node (lf 2951695233922430500872) (lf 117660629778496) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12953460909) (lf 12396644407632502292496) (lf 16443416757)) (node (lf 1252047977019752454) (lf 101716973658265) (lf 9150593986187843240136) (lf 3211529)) (node (lf 55528894275589) (lf 140200551866551) (lf 59930162520101) (lf 3293509))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 8560262142083443769480) (lf 1648378493358686254)) (node (node (lf 12013707411) (lf 136353669906516) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 5839151123) (lf 2056315)) (node (lf 7969822190145161560200) (lf 8254906427) (lf 794715) (lf 3326231)) (node (lf 1368103) (lf 35738154827808) (lf 1892455) (lf 3227987))) (node (node (node (lf 79791760605869319544422404) (lf 2031736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 7449468967) (lf 15906513101) (lf 1908945)) (node (lf 46731190509573) (lf 6936804533563976614036) (lf 9002984002601856041108) (lf 69826438225983)) (node (lf 18143888220177) (lf 35738221912093) (lf 69825498701915) (lf 3211559)) (node (lf 127004935774343) (lf 125907840344261) (lf 8781695141208057757862) (lf 3211625)))) (node (node (node (node (lf 2483101701) (lf 98965710602256) (lf 2483101701) (lf 2483101701)) (lf 101716705222823) (lf 12027736546106405347334) (lf 16712016103)) (node (node (lf 9887797121271134789636) (lf 136351522422836) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416605713) (lf 16040714439) (lf 2056419)) (node (lf 117110136348821) (lf 106115288719541) (lf 136903762043081) (lf 3162371)) (node (lf 123705863905425) (lf 69823350956087) (lf 6510338081) (lf 3244349))) (node (node (node (lf 73735) (lf 123155503644696) (lf 73735) (lf 73735)) (lf 1433773) (lf 1646665) (lf 1941613)) (node (node (lf 7674566190327676371080) (lf 136352327729216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460881) (lf 14027448465) (lf 16712130775)) (node (lf 1677893641) (lf 136902151184537) (lf 778331) (lf 3244301)) (node (lf 99517413531813) (lf 1144019871287689390) (lf 486445941139456068) (lf 3293511))) (node (node (node (lf 40133852209159) (lf 136349911810076) (lf 40133852209159) (lf 40133852209159)) (lf 12684992677) (lf 181425459019852) (lf 16040911023)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 14295916691) (lf 8523833403)) (node (lf 102265051635858) (lf 16845873339) (lf 6510256205) (lf 3326235)) (node (lf 30239321546759) (lf 1613893) (lf 56631493189671) (lf 3293533))) (node (node (node (lf 92919001325703) (lf 105564391079976) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 1695823) (lf 1007715)) (node (lf 83418980732527781374738436) (lf 9002857884217955877012) (lf 6376054867) (lf 69826371108926)) (node (lf 53328528777233) (lf 4094074925) (lf 69825364451415) (lf 3326247)) (node (lf 819750800968704134) (lf 125907571875973) (lf 1908841) (lf 3195245)))) (node (node (node (node (lf 4630814725) (lf 117657408552976) (lf 4630814725) (lf 4630814725)) (lf 101716168319113) (lf 127007486189767) (lf 136904835915945)) (node (node (lf 112710479093893) (lf 116560447045686) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783081) (lf 8781650092566125265038) (lf 1859763)) (node (lf 3691192339) (lf 106115288719529) (lf 136904298930389) (lf 3227907)) (node (lf 1351717) (lf 11732417495893935570990) (lf 1013431976446263456) (lf 3277119))) (node (node (node (lf 4765048839) (lf 139648178307096) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 468414498119122952) (lf 15906676941)) (node (node (lf 7674638256168252833928) (lf 123158724870216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 15101206729) (lf 17114783927)) (node (lf 119307280490633) (lf 9150449853405433594008) (lf 6376087635) (lf 3227925)) (node (lf 125906229469349) (lf 35738356260897) (lf 128108474179749) (lf 3244363))) (node (node (node (lf 22541666164741) (lf 1490998) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488437388) (lf 14631420108) (lf 140203773452463)) (node (node (lf 46731190509587) (lf 126458870415456) (lf 46731190509587) (lf 46731190509587)) (lf 32988906012692) (lf 981902380739747986) (lf 139654822838458)) (node (lf 4093911069) (lf 9224227824150620029082) (lf 794653) (lf 3293473)) (node (lf 10846928735012546469894) (lf 46734143692805) (lf 468430992672604198) (lf 3293535))) (node (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 6375989319) (lf 811059)) (node (lf 117108257235091) (lf 4228309043) (lf 999917878962176198) (lf 17114718431)) (node (lf 53330676293657) (lf 103916399665309) (lf 12913288357382577635406) (lf 3260715)) (node (lf 26940786663461) (lf 954875284611965060) (lf 66527500755017) (lf 3162479))))) (node (node (node (node (node (lf 141838207991812) (lf 3309935) (lf 141838207991812) (lf 141838207991812)) (lf 216195324652584968) (lf 56630151028807) (lf 57731139051561)) (node (node (lf 110512261177481) (lf 105565196386356) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715618958) (lf 7449731087) (lf 2007267)) (node (lf 99516339658901) (lf 105015777091751) (lf 123709622509781) (lf 2089185)) (node (lf 10625756967207516209168) (lf 864795044787683484) (lf 140202699579599) (lf 3244337))) (node (node (node (lf 10000375941) (lf 1245208) (lf 10000375941) (lf 10000375941)) (lf 8560118005452542083208) (lf 127008023109831) (lf 136904835899593)) (node (node (lf 113261375774854) (lf 139650191573046) (lf 113261375774854) (lf 113261375774854)) (lf 106114751766697) (lf 44535388905489) (lf 16712114357)) (node (lf 5838921747) (lf 106115288703145) (lf 123709622395033) (lf 3326211)) (node (lf 55528088969221) (lf 106115691405495) (lf 15436906723) (lf 3195205))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 3020201997) (lf 7969930299079227113608) (lf 69826438291535)) (node (node (lf 417811) (lf 117661971955796) (lf 417811) (lf 417811)) (lf 12550840499) (lf 5839167571) (lf 16712130777)) (node (lf 972878685320454292) (lf 4228358203) (lf 14698569883) (lf 3227927)) (node (lf 1026915284316102788) (lf 35738289143840) (lf 9003056068993060733092) (lf 3211601))) (node (node (node (lf 40134926082057) (lf 1835104) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 7315497029) (lf 1958097)) (node (node (lf 29138736029701) (lf 136354877866086) (lf 29138736029701) (lf 29138736029701)) (lf 103915996995749) (lf 1098997070630109380) (lf 2089087)) (node (lf 846763051944411276) (lf 35738221977645) (lf 12839366270349736509468) (lf 3260709)) (node (lf 127005338443943) (lf 11953940561512800755716) (lf 131407143297191) (lf 3309923)))) (node (node (node (node (lf 9798992004) (lf 3219847) (lf 9798992004) (lf 9798992004)) (lf 468400752277356552) (lf 56630687948871) (lf 136904835916005)) (node (node (lf 7379454317793297612932) (lf 123157382692916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 35737416622097) (lf 16040730831) (lf 2023651)) (node (lf 117110136316053) (lf 1107986675685277862) (lf 123709622509769) (lf 2040001)) (node (lf 106113677893777) (lf 35738356244535) (lf 1144036915530088654) (lf 3227955))) (node (node (node (lf 13221666949) (lf 109961363914776) (lf 13221666949) (lf 13221666949)) (lf 483373) (lf 963883583378350214) (lf 16712016041)) (node (node (lf 2951695242168969052172) (lf 123158187999296) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879686289) (lf 14027448521) (lf 1117027413064843444)) (node (lf 1252047979033018374) (lf 136901614280873) (lf 8265118743802991411352) (lf 3293449)) (node (lf 10773132750418941878276) (lf 140200551833775) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 22541129293831) (lf 123155772080156) (lf 22541129293831) (lf 22541129293831)) (lf 11879686309) (lf 8560262142083443753096) (lf 1648386740299874350)) (node (node (lf 14161191059) (lf 139652204838996) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 12470404365078758055954) (lf 1040507)) (node (lf 1270064574820999186) (lf 4501284810151336230938) (lf 745557) (lf 3162395)) (node (lf 30239724216359) (lf 12953575585) (lf 61029942616135) (lf 3277139))) (node (node (node (lf 84122371432583) (lf 2080894) (lf 84122371432583) (lf 84122371432583)) (lf 4228243471) (lf 15906480325) (lf 1908913)) (node (lf 46732801187861) (lf 9002857885867424759972) (lf 1098995421161226388) (lf 69827176546398)) (node (lf 35736342732825) (lf 4362575917) (lf 53332690001999) (lf 3227943)) (node (lf 127005875364007) (lf 112713432342661) (lf 9076843046387410583718) (lf 3228009)))) (node (node (node (node (lf 4630585349) (lf 100065222246416) (lf 4630585349) (lf 4630585349)) (lf 97318121824393) (lf 12027736550504451858438) (lf 15638257865)) (node (node (lf 86321394720901) (lf 139650057355316) (lf 86321394720901) (lf 86321394720901)) (lf 35737416572945) (lf 13893165199) (lf 2056403)) (node (lf 117110136283269) (lf 101717107974313) (lf 119311441666201) (lf 3187075)) (node (lf 123708011454617) (lf 69823350956079) (lf 53332689952801) (lf 3277117))) (node (node (node (lf 122887) (lf 125354526933016) (lf 122887) (lf 122887)) (lf 1532077) (lf 40136939708425) (lf 7315693645)) (node (node (lf 7674638247921714299016) (lf 139650862661696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 123709085556937) (lf 16712130743)) (node (lf 2214797321) (lf 136901614182553) (lf 745555) (lf 3260685)) (node (lf 95119098552453) (lf 1144019871287656622) (lf 486445941139456036) (lf 3342663))) (node (node (node (lf 40134925950983) (lf 139648446742556) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 1695949) (lf 17114718415)) (node (node (lf 29138736029715) (lf 136353804124246) (lf 29138736029715) (lf 29138736029715)) (lf 29140480991253) (lf 14698602707) (lf 17114816731)) (node (lf 119859250946194) (lf 16845889723) (lf 794709) (lf 3178785)) (node (lf 56628540153895) (lf 46734412161093) (lf 61029808136231) (lf 3342685))) (node (node (node (lf 110511187370119) (lf 109962437656616) (lf 110511187370119) (lf 110511187370119)) (lf 12819243183) (lf 5436465223) (lf 1007699)) (node (lf 83418980840616371454885892) (lf 9002857885867424645268) (lf 6376054855) (lf 572024230268092478)) (node (lf 53330676293661) (lf 4094074909) (lf 69825364418639) (lf 3162411)) (node (lf 1035923583082487942) (lf 125908377247941) (lf 66527500755045) (lf 3244397)))) (node (node (node (node (lf 2508919334607006007301) (lf 123154966773776) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 101716705222793) (lf 113812943986823) (lf 128108608430249)) (node (node (lf 918820095555379332) (lf 117659958689846) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318524493969) (lf 1712209) (lf 1728691)) (node (lf 5838675987) (lf 106115288719513) (lf 123709622493337) (lf 3252619)) (node (lf 29140078370853) (lf 11732696719620923932726) (lf 1859683) (lf 3309887))) (node (node (node (lf 9597689991) (lf 1277980) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 468418346611163144) (lf 15906676909)) (node (node (lf 1204243) (lf 125357748158536) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 123709085524113) (lf 16577781975)) (node (lf 119307817394313) (lf 9150418326558640242840) (lf 6376087579) (lf 3277077)) (node (lf 125905424130181) (lf 35738356162593) (lf 130307497435301) (lf 3260747))) (node (node (node (lf 40133852209157) (lf 1572928) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 1679437) (lf 1144045712428351662)) (node (node (lf 46732801122323) (lf 136354475212896) (lf 46732801122323) (lf 46732801122323)) (lf 29140413874196) (lf 1744981) (lf 1007725)) (node (lf 4093878293) (lf 1548349) (lf 696397) (lf 3326241)) (node (lf 10847144907794660253702) (lf 55530236715013) (lf 495453140528185382) (lf 3318163))) (node (node (node (lf 110511187370117) (lf 125355600674856) (lf 110511187370117) (lf 110511187370117)) (lf 11745419407) (lf 7449731143) (lf 679987)) (node (lf 99516339626131) (lf 3691405351) (lf 1108007568621101266) (lf 17114718399)) (node (lf 53330676293649) (lf 106115557138605) (lf 123710025195735) (lf 3309867)) (node (lf 22542605918217) (lf 1026932878649892996) (lf 66527500754985) (lf 3211631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e2476c40909f1 0xc42477c40f0ade 0xbda184c3090d26 0xc32176c2ed0d16) (w 0x1b3c3794311858a 0x23ce33b86f291e3 0x1dc47ac07f001d 0x28623880a091ef)) (q (w 0xae447cc0eb05b9 0x23f619482f091f7 0x161c27d48ff8702 0x17400349018d76) (w 0x1a1c2e5490380a6 0x73c18145c58b8a 0x1dec0d882330736 0x1c7438b871f0ec2))) (q (q (w 0x17aa2e5c0070e2a 0x55a482c6930d3a 0x55e0b1816906a6 0xbc483c101001d) (w 0x13a2484c4e709d6 0x13fa274c4f10d12 0x42c00744f18d76 0x1a44281490b81f6)) (q (w 0x160420d84fd89fa 0x45c1f984ec8a07 0x243e07182dc921b 0x17623b8c8050ee1) (w 0x148445549118b42 0x22e2489c8b51152 0x2332295c5250a56 0x14ae29588c30a46)))) (q (q (q (w 0x20ec41785211061 0x43c275452b8a56 0x245e40787ba922b 0x52c48cc19710cd) (w 0x246e43e88af0666 0x52c48d819710bd 0x247633d85b89237 0x247e45485231155)) (q (w 0x1402490c62b0b81 0x19dc37749238842 0xfac273492589f2 0x231429388e0924f) (w 0x218429388669253 0x245635689149257 0x236a496c3950de5 0x203c3a8492f8bee))) (q (q (w 0x20fa498c7d90ea3 0x24d642f89338316 0x8ea49bc7450255 0x43c4254939836a) (w 0x41c42d493b9086 0x24fe34982f0927b 0x8ea4a0c7450259 0xccc42c4943854e)) (q (w 0x9bc1358302928b 0x9be1f584e884d7 0x23324a3c2b905bd 0x1d2a44ac895021e) (w 0x1f7c3e047258e4a 0x1d2e11984550efe 0x8ea066c0cd001d 0xb2417848cd8cb2))))) (q (q (q (q (w 0x3a4a5c1031293 0x121c492494d8206 0x108c00744878902 0x253e0da82ec924b) (w 0x1e024a8c38d0619 0x13aa3c0c2330e52 0x1af4186495389a2 0x255e33e85b892ab)) (q (w 0x222a3a3c80b0e8d 0x222e49d81070212 0x24ee43883211109 0x24ec196831910e5) (w 0x112c235844c9277 0x1d36394874c92b3 0x93c11d495b8256 0xfac08084e892bb))) (q (q (w 0x2586166800e92bf 0x8ea4b1c1e30611 0x62c4574965875a 0x6344334967831a) (w 0x25ae26384e292d3 0x1bca4b6c18d0289 0x1a7c187496f8da6 0x1af418749718d22)) (q (w 0x25d633f84e292e7 0xc3a3bfc77f0465 0x54c2a4496192c2 0x1b0c187497789b6) (w 0x18c4158822892f3 0x253608b894c92f7 0xb824bec2b905b9 0x9bc22e497f834a)))) (q (q (q (w 0x253427584d31303 0xfac08984e89307 0x134c26a845d001e 0x190c33949859212) (w 0x43407e800e930f 0x262e04281449313 0x13aa4c6c70f1159 0x20aa4c7c4d11312)) (q (w 0x22124c8c8290636 0x26464c883250662 0xc0a4c9c3950795 0x9d41e94995872a) (w 0x3e4007499784fa 0x171a4cdc1051333 0x1b6c350499d87e2 0x268625c844e933f))) (q (q (w 0x14844c149a387d6 0x245c3ff49838d4a 0x269e32689a588aa 0x12421784d11211) (w 0x265433c892c9353 0x202c38e49ab8ae2 0x26be0d28208935b 0x115400389ad0f79)) (q (w 0x26c631a86e4935b 0x24da4d9c01d0415 0x1c6e00387190e36 0xbca49bc3570db9) (w 0xae416d49b59272 0x26e640587bc936f 0xbca4ddc6750b6d 0x15c427c49bd858a)))))) (q (q (q (q (q (w 0x2706163823a937f 0x16e24e1c2b90605 0x1ca439349c5834a 0x1ca616480d28e4f) (w 0x4444e3c0ff001d 0x272e16586a09393 0x25224e6c64d0de1 0xb2c11d494981fe)) (q (w 0x274626384f8939f 0x216a4e9c3951385 0x18f42e049d58d4e 0x9d410a81f493af) (w 0x27663528862842b 0xf324edc6d90475 0x181c10549dd86d6 0x23ee1b588fa93bf))) (q (q (w 0x1c7c3bdc77b0465 0x1a4f0c0070e3a 0x279638f89e38e3a 0x4ea4f3c6a30b81) (w 0x181c21e49e982fa 0xc6c42d49eb80ce 0x27be26b899e93db 0x27aa4f8c0310389)) (q (w 0x1e0440449f38806 0x228c1ed889a93eb 0x7bc4e7830c93ef 0x27e616282ee939f) (w 0x1a824fdc0670419 0x8ec4e782cb06ae 0xb2400749cf83de 0x27fe0f3823a93fb)))) (q (q (q (w 0x22fa500c38306fa 0xff2501c3e307ba 0xc6c4de4a0588de 0x281e387885e937b) (w 0x22da504c2cf0d41 0x19f41814a0b8e0a 0x283e33a85b4941b 0x1152508c0670879)) (q (w 0xdec11d4a138f7a 0xe0c1be823a942b 0xbc40dd89fc942f 0x1c1442b42f785ee) (w 0x1a641aa89b493fb 0x286611b83b0936b 0xbc250dc02d05e1 0x3ac16f4a1d84aa))) (q (q (w 0x288618d89f8943f 0x1c7638f871d1205 0x138a38fc31b0621 0x5c4423490387aa) (w 0x19e43794a2382fa 0x1c5c38a8006944b 0x271a38bc1210e2b 0x285c51082f1005a)) (q (w 0x1c7a4e3c2c50636 0x7bc4e34a27871a 0x19341c889f4938f 0x28a637786f304e2) (w 0x23ca4efc1a513bd 0x289e2b889bf144e 0x260e024841d1305 0x3a515c5210d95))))) (q (q (q (q (w 0x1a7c16484ef004a 0x6d412882f30456 0x3a516c94d05ee 0xbcc35081bb09aa) (w 0x26d451689c1129a 0x1acc0f3832f05ee 0x253435385e50bc6 0x1c1436e42f78092)) (q (w 0x124217845b136b 0x28b61fd85c69383 0x1354517c00f130e 0xb8c17489c10d42) (w 0x17942f385e30d66 0x9d411c82350d4e 0x260c217848b08ae 0xb2451742e38092))) (q (q (w 0x115c4a682f31383 0x28be353842f0916 0x3c4c3c1c3130d 0x115c35084d51463) (w 0xb9c353842f0916 0x9d44c182e3145e 0x178c2f385e5046a 0x8e44da86b30092)) (q (w 0x1244c1842f08b6 0x1b2c195838885c7 0xb8c28584d11212 0x1a9c2f180490d66) (w 0x254a171c239046a 0x253435382e78a16 0xb2451849b58092 0x28be35382f105da)))) (q (q (q (w 0x19ca4e0c2e51381 0x71c26a84ed0b7e 0x270417a8987001e 0x179c2f18a2f0d92) (w 0xbdc4a686a70bca 0x115c1718275046a 0x260c4da842f0916 0xf3445642e38092)) (q (w 0x289c1e688b69307 0x190c33982891306 0x1a8426a800f0386 0xd541a88a230e06) (w 0x124c4e3823b06f6 0xd7c21784570916 0xbc412a850b0a42 0xc6c16289bd0d96))) (q (q (w 0x253417b82e303ea 0x178c02486b30806 0x1a9c41385e50bce 0xbde2ab886285c7) (w 0xe0417842e385c6 0x261e073813a9307 0x1243878909108d 0x1344285855d0d4a)) (q (w 0x27062ae8844936b 0x26d44e984d11212 0x142c3528049039a 0x274c4c649b585ee) (w 0x73441389b5024a 0x10bc2908984931b 0x21724c2c6a50092 0x26405c498d931a))))))) (q (q (q (q (q (q (w 0x271e15b82dc936b 0x26a23a7c80d0e9d 0x26a64c284210a16 0x288e4c68705114d) (w 0x23624d4c6a51351 0x26a42138705024a 0x209c511898d05ee 0x289c4c689fc944f)) (q (w 0x288c15c836b121e 0x1c3c4c68a0b104e 0x282e15b830c931b 0x13a2511c2af0171) (w 0x19c09d4a2787f6 0x3542ae8841145f 0x134443089a909d6 0x1a9421084270a16))) (q (q (w 0x5f44c681eb05ee 0x2142518ca07104e 0x139c06a83f112fe 0x10bc420852109d6) (w 0xdac3528049130a 0x242441f48418d2e 0x1b72484c6a50092 0x273c18682370df6)) (q (w 0x242436486990d2e 0x1a5c35285e50d66 0x281c518884108b6 0x210617b898d03d6) (w 0x2426430806710b1 0xf3414489b10ce5 0x21bc367817d06d6 0x178c2f388270916)))) (q (q (q (w 0x261603389de92ff 0x1a824bfc70512fd 0x278a4d8c4d5059a 0x1ef4405811f0246) (w 0x25fc42d47bd88aa 0x21d24bfca0705c6 0x210a4e7c89903d6 0x28c4421c9a90aba)) (q (w 0xbdc4bf82e3085e 0x49444649e38092 0xb8c413898d110a 0x210a446c9e30842) (w 0xb8e17b897f05c6 0x1a8426289bf13f9 0x26a42ae8841109a 0xc1421085e50806))) (q (q (w 0x1484365897f111a 0x1a942f186b313c6 0xed2171c2e305ee 0x1a9436545e582a2) (w 0x155c4ec48418a4a 0x2174496885e9087 0x27d43264335866a 0x24b64208862911b)) (q (w 0xb8c2f186b3064a 0xcd619a892c92ff 0xcd2496c3371081 0xb8c2f186b312fe) (w 0x13fa19ac5570d9e 0x263c43245e389a2 0x218c17180490a4a 0x210c2ab83350ae2))))) (q (q (q (q (w 0xd6c1ac86a085c7 0xb8e171886e866b 0xd6622a89170fb1 0xd4c1c2435b8afa) (w 0x15f6044814c86a7 0x211a48bc2970799 0x1c14171497f86ee 0xcc435386ca85c7)) (q (w 0x263e1bf8a14931b 0x212a4d4c2550711 0x8dc1c549d98aba 0xf542744387870e) (w 0xb8c38688e08717 0xdc40b783cc93c7 0x278e38289e293fb 0x285616f867d0b6d))) (q (q (w 0x1b2a515c6a51455 0xed2518c6a50a16 0x17ba519c235046e 0x28d6359860f0b4a) (w 0xe9e1d383a90475 0x286e1628a1b1441 0x288636184d90a01 0x24761ed891d09c5)) (q (w 0xc3a3d3c80f0f4d 0x19243a54a378092 0x19ec2ee4a398c8e 0x28f625e844e9477) (w 0x52a51fc5a50bd5 0x100c2f94a418082 0xe344784a438c8a 0x52c0108146948b)))) (q (q (q (w 0x292635186ca948f 0x26a2525c6b30c1e 0x26a617982f106a2 0x1772526c1ef0615) (w 0xeac1854a4f8806 0x141c2f14a518d7a 0x8401182ec94a7 0x295e32285e894ab)) (q (w 0x296630485ff1181 0x257252dc5130295 0x10c2f7495d84ee 0x297e08784ec94bb) (w 0x2986343869d05dd 0xbca531c6510be5 0x1a532c6870d3a 0x15fc27e47278e4e))) (q (q (w 0x183435f85ee94cf 0x1942204a698b4a 0x29b60f9830e94d7 0xed2537c4090bbd) (w 0xebc4b24a7186a2 0x1aac0e182f292cb 0xc4413e830e94e7 0x16842ed4a75858a)) (q (w 0x29363608a4c94ef 0x29c253cc6c10621 0xbca538c31114ea 0xd543504a1d943a) (w 0x29ee4b2831086ab 0x177253ec02902d1 0x2a062048a7f8b42 0x29c61628a7105e1)))))) (q (q (q (q (q (w 0xc4253dc6bd14f5 0x1132541c3ab0d7a 0x1702542c4bd0c2e 0x295a543c63d07da) (w 0x16942f44a578806 0x2a2e36786f09513 0x2112542c4251509 0xdc44294a8d86e2)) (q (w 0x2a461b88848951f 0xf9c22a89b90f51 0xa412b81c69373 0x28601580a08053) (w 0x1c7a281c50f0a05 0x1a9c4de4a938d6e 0x28c635a8a30937b 0x23fa541c3151505))) (q (q (w 0x1aa44ce48ff820e 0x286e18d8a1a933b 0x297a516c6a91459 0x17e45404a5f8d5a) (w 0x121e2bb84869503 0x1a391c723000d 0x1c8400347198e32 0x1c863bb8232800f)) (q (w 0x8ca3bbc7790465 0x1e3c16142338efa 0x1df63c882c28ef3 0xb0a3c7c7930585) (w 0x1ee422a42c38f1a 0x1e463dd84548f1b 0x11523c9c7bf08a9 0x1f0c22a47b98f82)))) (q (q (q (w 0x1eee3e684ce88ab 0x133a3dfc7cf099d 0x1f2c26747c18fa2 0x1f0e3f285a2899f) (w 0x168a3e5c7e90b45 0x1f9c2d147cd8fc6 0x168e3f085a28f9f 0x1ff23ccc80d0f31)) (q (w 0x203439047d1901a 0xb0e40682c28e43 0x133a3c6c80d0f19 0x20342d144cf901a) (w 0x1cce40787328b47 0x1fd23b1c80f0ec5 0x203c38c47e1901e 0x1dde40787768e33))) (q (q (w 0x1f323c8c80f0f21 0x202c39e47cd901e 0x1d9640587648e7b 0x1ea23b7c80b0edd) (w 0x202c3d947a99016 0x1f8e40587ee8f67 0x1eea3bcc80b0ef1 0x202c3e147bb9016)) (q (w 0x1d9e40287668f87 0x1eaa3f2c8051005 0x201439b47ab900a 0x1e2640287888e6f) (w 0x8ca003c805000d 0x20143c94233900a 0x1cbe3ef872e8f27 0x1d0239cc7df0e71))))) (q (q (q (q (w 0x1f7c3ae47418fbe 0x1eb63ef87ac8ebb 0x1f223dac7df0f69 0x1f7c3ea47c98fbe) (w 0x1f763ef87dc8fab 0x1ee2391c7df0e45 0x1e8c3d047b98fbe 0x1dae3d1876a8f43)) (q (w 0x1dd23aac7a30ea9 0x1e8c3a147758f46 0x1d7e3d1875e8e87 0x286a3c5c7a30f15) (w 0x69450a47a38d4e 0x1f9e0d285ba8fbf 0x1fa60d2895705b5 0x22fa3f7c0771509))) (q (q (w 0x27823fac6090c0a 0x68c3fec2bd0576 0x113a401c2e105ba 0x17ba402c62307e2) (w 0x20360f5880b8d82 0x170c163863f0711 0x1aac53282ed05e6 0xbc2407c625037a)) (q (w 0x1a6436c8a1d0712 0x25564b2895492af 0x285625e86310899 0x90c233c4670e95) (w 0x231250dc5b70b72 0x2182542c8e507b6 0x255a54ac8690c06 0x7ac2f549578d0a)))) (q (q (q (w 0x1af431285a50ca2 0x2a661ea84ee952f 0x2a6e13b82830165 0xa6176802902d1) (w 0x27824bac97505b9 0x279254ec1d303b2 0xe341e94a9f823a 0x25be2b6896e9543)) (q (w 0x4ea062c0c5029d 0x1c3a440e181c2 0x1c9a552c12f1547 0x4ec07480d90242) (w 0x2aa608e8726954f 0x2172555c1cf0ef5 0x8c41d14aad862a 0xeac437439f873e))) (q (q (w 0xc544fc43a390ba 0x2abe2d586808757 0x13aa558c0070e7d 0x106c4804ab3822a) (w 0x2ad608b84ea9203 0x110255bc6790605 0x20fa55cc06707b6 0xc541864abb82e2)) (q (w 0x2afe0c78812957b 0x1e7254fc121153d 0xe861a383a10466 0x11c6238802b07fd) (w 0x2b0608a850909d5 0x134435688471152 0x2b1639187689587 0x1bc2486c6ad1219)))))))) (q (q (q (q (q (q (q (w 0x4ea563c26304ce 0x1e443e34ac981aa 0xbd416283409597 0xe41054acd85da) (w 0x2b2c2554acf80a6 0x2b4e0ce820a95a3 0x98c1308ab7158d 0x2b5632686ee956f)) (q (w 0x8fc50d86750b42 0x1e143ff829b045e 0x1c843c14ad78f22 0x16ea56dc29b15b3) (w 0xe641814add8036 0x1afc21084fa95bf 0x2b8e20d845c95c3 0x1eba56fc2bf15bd))) (q (q (w 0x2b9600d83e50e4e 0x2b9e162831505e1 0x1344574c50909fd 0x2bb600d813a95d7) (w 0x2bbe1a587790ef5 0x1152578c67d0bb9 0x2ab41e9478b8f16 0x217c1d18aad8702)) (q (w 0x2bce0be816b1576 0x1a0257ac2630605 0xbfc3404af78b42 0x106620c89ea95f3) (w 0x3da4f5c5ad0d01 0xec2ee4ab19562 0x99c1308a7695f7 0x174074813a95fb)))) (q (q (q (w 0x2c062d085b695ff 0x11f4581c4830bb1 0x4ec03383e4960b 0x2c1e3938ab10f5e) (w 0x2bea576c05d15d9 0x27943c34afb8072 0x2c2e2d085b49613 0x16ea56ec1a715b9)) (q (w 0x1bc2586c46508d2 0x47438c4b0f873a 0x2c4614d87850242 0x1e441c887ff1399) (w 0x16dc58086750e96 0x1b543794b13961a 0x2b0c4554b158722 0x2c5e23485b49587))) (q (q (w 0x2bea58cc4210bd1 0x13442774b1b8b42 0x2c7e1af83c6963b 0x16b434080c9099d) (w 0x2b6c1a583470dca 0x165414d88f10f06 0x2b1c2a6855702f6 0x2b52064c23f0d9e)) (q (w 0xa6c05585930946 0x1f4439b8789012a 0xdc58d873b0e7e 0x4ec0608ab101ee) (w 0x8fc10281a70192 0x2b1c2ae855b0aae 0x2ab456140c98d9e 0x2ab6033843e8fa3))))) (q (q (q (q (w 0xe3456b847f0fa2 0x165455d88f10dde 0xa240b5817b0b32 0x15742a6855b0aae) (w 0x4ba3e8c6cf158e 0x16840f087730e4a 0x2ac45768ac38b72 0x2b56105813b0182)) (q (w 0x2b5e56786cf158e 0xa6c1f286390b75 0x1bba590c7830f4a 0x2c8e2b9859b08f6) (w 0x2c9631c82410dc9 0x2b6c593c39911e1 0x2b1c0bd85950fa2 0xc044e647d18d9e))) (q (q (w 0x1841058ad703ae 0x1e443c187ff0536 0x3243e88b230f1a 0x15342ad855705a2) (w 0x1b3c5928ac70aba 0x3dc3c6873a8193 0x8140d3813b0182 0x1f461c883c68f07)) (q (w 0x1e0c589874b0dc6 0xb44064817d1646 0x15742a6855b0aae 0x3263678b25158e) (w 0x1e0e35684d11581 0x1b9420b85b30881 0x1edc22a83790912 0x1c39386790f2e)))) (q (q (q (w 0x2bf408e83030242 0x8c4131826704ca 0x16642ca8af31622 0x156c14482d102f6) (w 0x8fc2ae80c90a9a 0x1e0d381fd040a 0x2ae05584a30f19 0x1b92132c6df13d5)) (q (w 0xb1455e4417941e 0xf9413284168f2f 0x27ae250843e939b 0x1e341618379139a) (w 0x254055829b0462 0x1eac39b87890f2a 0x48401d8037099e 0x2ac439d873f0e7a))) (q (q (w 0x1c09d80c101ee 0x15742a6855b05a2 0x69c102823f0aae 0x105c1a58264800f) (w 0xf943908363078e 0x1e3201bc5570ab6 0x1eac01b843f0942 0x1cec39f803b099e)) (q (w 0x4ec06080f71562 0x69c003817d0516 0x156c168823f040a 0x1e2ab855d0a9a) (w 0x3a01bc0c11561 0x1e0c41f40ab8062 0xde643088630587 0x82a1f2c5570aba)))))) (q (q (q (q (q (w 0xc02e8aed1586 0xdc51783e48e6f 0x155c2ae82d10e6e 0xc0a1f2c17d159e) (w 0x1dfc101867d071e 0x2c1c391813b0b72 0x474148828b006e 0xc0437183c68e6f)) (q (w 0x174576820b0b76 0xa2c56783e50e6e 0x15742ad82d102fa 0xde21f2c0070aae) (w 0xdc09d873780ce 0x1dbc3c3478385a2 0x168412181e10536 0x82c2dc85bb04c2))) (q (q (w 0x1e0e3c1805d15da 0x1e0c030828d15a9 0xa245798acf05a2 0x19f457a8b208f07) (w 0x4ec2dc80670406 0x47401b8b070e2a 0x1e143a8814e8f13 0x1b8c56d829b069e)) (q (w 0xbfc18086750486 0x82c2dc85bb04c2 0x4743c4805d15da 0x1e2625484408b77) (w 0x4ec01b8aed06f2 0xb4456785bb00c2 0x155c2ae854d0ab6 0x18e44dd8b248b77)))) (q (q (q (w 0x7c1ef83788f2b 0x1e1439987190126 0x48410582610536 0x1e5409b8133023a) (w 0xf943c185bb02f6 0x156c2ae80c9000e 0x82a003c8690aae 0x1944381401f8032)) (q (w 0x69c02e820e8127 0x134428489228193 0x4ec01c80368537 0x15740648737041a) (w 0x1b0c3cb43e585a2 0x1cce2b488f08b77 0x8ea003c00707c9 0x155c00342a38546))) (q (q (w 0x134408a84ee800f 0x11041ea886307cb 0x166439b8abb06f2 0x1ab4431437982e2) (w 0x217a003c00706f2 0x155c003437982fa 0x1cde15a8816800f 0x1bc23c1c5730de5)) (q (w 0xa9411d47ab8daa 0x2736384886e854b 0x21a2507c70910ad 0x1fe431d4007800e) (w 0x20243264abb8f72 0x2b063028868957b 0x19442f54007800e 0xd8c3e84ac38c2e))))) (q (q (q (q (w 0xa2c148877e8fa3 0x2b561cb83ca959f 0x2b5e32a81ef0bd5 0x1e436800710c9) (w 0xe92576c3a5078d 0xe4c1e54af38f3a 0x2c4634a8702960f 0x2c4e36184230a01)) (q (w 0x108c26886bb0a01 0x2c9626885049643 0x10f2594cb150e95 0x16842dc4b2b87be) (w 0xe0408a8ae6965b 0x75c1054b2f8d5a 0x14242688ae09663 0x2cce32286ee95c3))) (q (q (w 0x117259ac40309f9 0x1ed43bf4b378ca6 0x12bc25c845c9673 0x24260fd89089677) (w 0x13fa59ec10309d5 0x2cfe35a84d10a16 0x71a5a0c39511e1 0xc6c35389f90f46)) (q (w 0x2d0e32a85f08f47 0xe345198b1f0f45 0x1ad40fd87050e3e 0x10f238fc00710ba) (w 0x1c7c42f47a387aa 0x15cc2b687b88e3f 0x2c1a5a2c6f31467 0x15b45094b078516)))) (q (q (q (w 0x12842cd4b478ae6 0x2d2e32286f49693 0x2cfe0038b3f10c5 0x2a7c3bd82bf0605) (w 0xf6c3038b2d034e 0x2d3e382886e969b 0x181c59681a11699 0xa2c1064b4d87b6)) (q (w 0x2cfa5a6c607169a 0x142c2734b3f8aae 0x2b242754b5189a2 0x1a9c28584d116a7) (w 0x2d56484800710c6 0x2a9c1ed87b70831 0x1dea5abc1210833 0xe3c5a64b59953e))) (q (q (w 0x2cb40d381a116b2 0x166c58384a116ae 0x15a443083db0c0e 0x166c2508418960f) (w 0x15a443081d503ae 0x2d5442f8869160e 0x1066484871f167e 0xa8a38fc4950e05)) (q (w 0x1c3c20c42a3855a 0x100c28242ad800e 0x141434d85ee8833 0x1c38783789213) (w 0xb0c17b4007855a 0x13f2003c0070aba 0x100422542ad8842 0xa040fa42c392b2))))))) (q (q (q (q (q (q (w 0x1132140c5ef0bd2 0x1112039c0730982 0x13b2583c44d004a 0x13640074b3f8206) (w 0x2d5636786ee969b 0xbc2003c00710c9 0xa625abc115142e 0x18c3c4478b8f16)) (q (w 0x10e423e859a8f13 0x2bf41e54b5b8942 0x2d762038b0295fb 0x2d725afc3d9162d) (w 0x2c142cd4b618b42 0x2d8e01e8412960b 0x2d961c981db0605 0x2d9e23d84770bb1))) (q (q (w 0x1ffc3274b05960a 0x2dae328867296d3 0x13ea5b6c2950799 0x9240d74b6f8b0a) (w 0x17a44f185ea835f 0x1b924f1c6b10dce 0x1bec49b4b7186d6 0x24de3f9863a8df7)) (q (w 0x12a42cd4b738e42 0xe541e34b7582f6 0xecc11c83b696ef 0xede24984328767) (w 0x13e25bcc6a509d9 0x1b045364b7b8ad2 0x1604021843094db 0x29725bec4ff0a02)))) (q (q (q (w 0x1040a44a5d8082 0x25c42804b7f861e 0x2e06249843092e3 0x2e162808b8389fe) (w 0x21de43b85fd1101 0xf9a5c3ca650b8d 0xbc25c4c7150f4a 0x28ec4764b8b8d5a)) (q (w 0xe3418481cd1477 0x2e3620485fd11e2 0x2e3e31f81c10b85 0x2e462f482e30bd5) (w 0x279a5c9c5a50b85 0x14025cac60f0b4a 0x16945c84b9789a2 0x1c9a5ccc6b30c1e))) (q (q (w 0x12225cdc11f0246 0x13442734489890e 0x189c28a86ca973b 0x2e861ed85b8973f) (w 0x1a825d1c50712a5 0x2e9e3518ba58b4a 0x2ea6273802f09d5 0x13a25d5c51f1229)) (q (w 0x24a5d6c11307e6 0x10742f440938d72 0xcb40de82ec975f 0x2ece0de82229763) (w 0x7125dac6bf0a01 0x1afc4914bb784b2 0x6f419382ec9247 0x2eee1f884ec9773))))) (q (q (q (q (w 0x2c1e21084bd160d 0x14025dec3f10b89 0xf2a5dfc4ff0926 0xae43404bc1852e) (w 0x123426b845c9787 0x11344ac850109fa 0x2f1602086b50a2a 0x26aa4f1c65113c5)) (q (w 0x15c45a049ab83ae 0xb7406a84e8978f 0x2f2e1b482dc9793 0x13aa5ddc6a91775) (w 0xf440a44bcd8212 0xddc16e43d1828a 0x2f46257844e979f 0x13aa5e9c42312b1))) (q (q (w 0x5bc1e34bd58a8e 0x2f3e15c8bce97af 0x13a25ecc0d512d5 0x2f760878bdb87e2) (w 0x2eea5efc4d509d5 0x16942e34be189aa 0x2f96026814497c7 0x17c25f3c3950789)) (q (w 0x1b2a5f4c6bf0842 0x13644914beb8c3a 0xa045e285ee97db 0x2f1630d84210d6a) (w 0x2f125f7c107028d 0x26c05e4bf18b4a 0x243a5fac4bb17e7 0xfc4222490f8572)))) (q (q (q (w 0x2fe620e844c97ef 0x13f403b848d088d 0x2f762918bdc97f7 0x254e087850d12a5) (w 0x29225cec3f11739 0x135c27f4bfd864a 0x171c5db85c097ff 0x2f825dbc6890d36)) (q (w 0x1dc0a54be181fa 0x300e31f85c49803 0x193a602c6c30625 0x7ac1874c0784da) (w 0x43c35682f29813 0x10402189709817 0x11642c54c0d8d86 0x1adc1928840981f))) (q (q (w 0x178e36185e29823 0xbca609c6610b85 0x78260ac2c50d56 0x54c0694c178ede) (w 0x1f243b94c1989b6 0x18fc2e14c1b895a 0xc5c0de8c14983b 0x30861b583c6983f)) (q (w 0x13f427f842d1699 0x3044f04b4d8d7e 0x308e1818b65071e 0x1b0c310851917f9) (w 0x6f416382ee984b 0x250e14e8942984f 0x30a60f382a10451 0x17a2615c6c10615)))))) (q (q (q (q (q (w 0x14d422a4c2d8d72 0x1afc14d4c2f88d2 0x272e36089ca8537 0x30c632886b90be1) (w 0x30ce1cc839b0e95 0x17642ee826d03b9 0x30de2d2880c986b 0x209a61cc17f1025)) (q (w 0x3c43934c3b82fa 0x1c9c6174c3d81be 0xb6c16e86e50032 0x1ff63fe82dc985f) (w 0x2dba5cec6a91739 0x14b25b7c6bb09ae 0x30fe0a18147010a 0xae415e801d0e35))) (q (q (w 0x310627082dd05c2 0x30da621c51309f9 0x4a43914c378c26 0x8e41c24c458efe) (w 0x11dc20a4385846a 0x1ab408784ee988f 0x312e50e8a7a9893 0x28fa626c5831885)) (q (w 0x18409d4a3f83de 0x3146606814a989f 0x2eea629c69f05e5 0x2c625ddc4d10a12) (w 0x1e4c3df4b198b4a 0x21043498c0a98ab 0x1b3c2b886ee98af 0x316e31d86e498b3)))) (q (q (q (w 0x309a5a1c1e71685 0xdee19386ab06f6 0x17ac613c495085d 0x1aa41f884ee98bb) (w 0x317662e880c98bf 0x318635986151081 0x318e35b83230d95 0x14b22bec5270af9)) (q (w 0x31960a381430112 0x2ff21c5c0d50715 0x2240a24bfd8d6e 0x31a6369868098cf) (w 0x2c8c23b8677137d 0x28fe3608a3e98d7 0x248a4f1c61513c5 0x1aa42384c6d8a2e))) (q (q (w 0x31c635484ea98df 0x31ce0a583cf0611 0x2e72173c6a505cd 0x148c5f04b9d8a12) (w 0x254e356895297c3 0x1fba5f6c51717d9 0x1ab41f247ef8a4e 0x29fe2fb8a7e87cb)) (q (w 0x2c6a63ac5f714ed 0x1acc5c84c778bee 0x2e9e3598ba69723 0x2ad263cc6c3172d) (w 0x18646144ab58d5a 0x315e1988c569853 0x2cf25a1c6191685 0x1b0c4b84b3d8d5a))))) (q (q (q (q (w 0x2ae63038ab892e3 0x2d5a590c5091641 0x5e45e04b578d5a 0x1e5611f879498f7) (w 0x16262c4845b0b19 0x16362f6868f0be1 0x238a2f6c4d51679 0x251a2f8c5ff0c0a)) (q (w 0x155422a4b3d834a 0x16844e24c7d8a96 0x21de52c8876938b 0xd1c0608afb13c1) (w 0x82416f82db04c6 0x31fe0eb82b91386 0x31fc104824105b5 0xb7a63fc1d70572))) (q (q (w 0x82c15c8c7f0026 0x6942d081d70bf6 0x1c9c3e5868098ff 0x102c204812705fa) (w 0xb7a640c4f911e2 0x14c1054c83835a 0x2c2414c4c8583b2 0x98c50685da990f)) (q (w 0x10242ec4a0d84ce 0x2a62645c5a11913 0x2a6627c8439098a 0x89a646c6bd0d41) (w 0x46a647c07503d2 0x26b208dc00d0012 0x324627c811f081e 0x324e3c887d90af5)))) (q (q (q (w 0x13bc221c44309d5 0x153c22a4c95929a 0x3ca64cc727192f 0x319264dc7150e76) (w 0x11e421f4c9d865a 0x6ca64fc40513a2 0xa4c2564ca1847e 0x329607d81469947)) (q (w 0x329e28f81970299 0x32a6432857110dd 0x2122655c55d107d 0x5d441f4cad8aba) (w 0x4a464d41759026 0x1f7a657c125024e 0x14f43df4cb181d6 0x32ce0bc8b6c8f7f))) (q (q (w 0x32d618180390259 0x13f265bc04909f9 0x15d43774cb98086 0x1edc20a4cbb8da6) (w 0x15d42bb874a997b 0x33063018438997f 0x13ba47cc2bb11f1 0x166a661c6870d36)) (q (w 0x12843a54cc588c6 0x318e3148c62998f 0x332645185f71149 0x1d2a58cc6111631) (w 0x166c6628ad1052a 0x332e482830e95a3 0x16940f586130bd5 0x333e32f8672999b))))))))) (q (q (q (q (q (q (q (q (w 0x96612c824f0ce5 0x6c2668c7150e55 0x1dbc0ee4ac5958a 0xe3c5674cd38ef6) (w 0x13fa66ac3c7079a 0x88a66bc4d90d86 0x29d266cc2290046 0x32e40a24a758632)) (q (w 0x1a4418f830c9973 0x1f4c2b34cdb8d3e 0x14ee29d87d38f1a 0xb6c16e80191589) (w 0x2a2c13689c2958b 0x157c2a78c330e96 0x13e266ec37506ca 0x2bca66fc577080a))) (q (q (w 0xc5c4fc4af38466 0x33860608c9a93f3 0x338e2b7856b1425 0x29ca672c2670c99) (w 0x1c0a673c10b0632 0xf5c4d64ce992ca 0x30263608c0899d7 0xfcc086852309d1)) (q (w 0x33be30a8b9099db 0x23c2666c6c11999 0x10c2174cf19952 0x33d630685ea99e7) (w 0x105267bc1a5041d 0xc0a67cca130f66 0x75c4e14cfb8ba6 0x1ad43518b9e99fb)))) (q (q (q (w 0x33fe0eb820c973f 0x32f2653c10d194d 0x27c42e04cbd8e4e 0x1f0c34049f18b86) (w 0x340e18f81469a03 0x3a682c0fd0291 0xc0a683c02f0196 0xb141854d09944a)) (q (w 0x91412685b69a17 0x343e47988ec9a1b 0x344615d82bd1539 0x2652689c17d0795) (w 0x1d2a68ac1d715e2 0x250268bc36306de 0x28ea4a0c2c10e32 0x33440354a3b8812))) (q (q (w 0x34663b2877a99a3 0x2bc60eb8af10605 0x1c6a68dc067041d 0x13dc6844d1d81be) (w 0x347e0eb83951a2a 0x10c2690c0490a01 0x1b3c3724d238092 0x15c41ca86f49a4b)) (q (w 0x30d439187729a4f 0x34ae2a68a389a53 0x34b6476867b1911 0x51a697c67f11d9) (w 0x69416d4d318212 0x34d60738b589a67 0x26b25c6c5711719 0xaec16d4d3781ae))))) (q (q (q (q (w 0x2b7e56f8ada9a73 0x34ee2b986470ddd 0x34f639387af07d1 0x34fe07583db12e9) (w 0x13e24f0c79513c1 0x350620484cb0aea 0x83a6a1c5d70415 0x12b26a2c1a10522)) (q (w 0x3ac1704acb9596 0x69c1f185b89a8f 0x7642088a7e9a93 0x129423284409a97) (w 0x17c02a8b08894b 0xe443d54b098532 0x353e3bc86809a9b 0x16726a8c0670881))) (q (q (w 0xd9437244bf897e 0xc5c1884d538da2 0x355e1ea896a9aab 0xd3a6acc17d1841) (w 0x1ddc3b64d5b829e 0xe443bf4d5d83be 0x942744d5f872e 0x358e23f84549ac3)) (q (w 0x294a513c113144d 0x22450a4d658d7e 0x359e33a85da942b 0x28ea6b4c065087d) (w 0x19b405d4d6b83ae 0x35be09489e49adb 0x35c61e281fd1385 0x35ce13482710bb5)))) (q (q (q (w 0x32d26bac10d0291 0x941fe4aa39546 0x35de0c58d30996b 0x33825e0c17f1781) (w 0x35e626384f90076 0x35ee00981a7041d 0x9a41a382450efd 0xf34106820f0e46)) (q (w 0x4cc09a81230796 0x35fe01a820c9afb 0x1e3c1a583490789 0x3640748d7c9b03) (w 0xf861f08b169b07 0x2c5e53f847f0c9d 0x32440fe848314ed 0x13842a785b91426))) (q (q (w 0x3a44f285a1098e 0x16846a583e101b2 0xd2c09983c69b0b 0x1dfc36883630d02) (w 0x36407484c70e46 0x362629c86809b0f 0x1154648840f1605 0x153c581c4c71736)) (q (w 0x11946a585a11923 0x362e26384e307c6 0x13e46c6c47f16a9 0x362c4354d8f8aee) (w 0x9a437083c49b17 0x1db46c081e10d02 0x48c2d787190e46 0x131c08f820d041e)))))) (q (q (q (q (q (w 0x9a41044d9187c6 0xdbc34085af0efe 0xf346c083470dc2 0x47c09b87230796) (w 0x138c1f18d9100a6 0x364616885cd098e 0x1b4410585b30dc9 0x1c8c3b6877f03c2)) (q (w 0x4ec09183c10e32 0xa2c14883e3023e 0x16ac1a586809b27 0x1b441b186e5078e) (w 0x47c09b87230efe 0x138c1f18d9300a6 0xa2c14885cd098e 0x362e42c8d8b1b22))) (q (q (w 0x36166c58d851b06 0x19d42d683630dc9 0x7846c3877b0416 0x48c4f287190eda) (w 0xa4406c80e9026a 0x362c6c28d830516 0x11dc2a58a128b5b 0x131c2cd84f9198a)) (q (w 0x16b62d688589b07 0x16b26c2c6390dc9 0x2a0c42345ad824a 0x32426c5c857108a) (w 0x48c2d08d4907c2 0x36461a5878e9923 0x2a0c3cb86c111d1 0x217c541c3a310ba)))) (q (q (q (w 0x32f46c9c47f16aa 0x16b427183db07c6 0x48c08f84c709f2 0x9840f04d959922) (w 0x32626cbc20b041e 0x3654074855f1b26 0x13e408f81231922 0x2c0a648c5ad098e)) (q (w 0x35246a58c910a6a 0x22821f0c5a107c2 0x2a0a581c8a70e16 0xf8c42f87bd0aee) (w 0x131c271853508ca 0x36562d6885e9b27 0x3a42ba85770f79 0x364c5418d998abe))) (q (q (w 0x16b464883e11b2a 0x1e3a1f0c859024a 0x365c34081b3045e 0x1ef43b687690a72) (w 0x1c8c3e58067080a 0x4945cd8b890e32 0x119427c8123023e 0x2a0e3688c5a8b5b)) (q (w 0x1e343a58c918fe6 0x74c1488d938a9e 0x2bfc105820f0782 0x103c5c48017003a) (w 0x1b926cac4650812 0x18ec3bb8d9b8da2 0x1db414887e11b3b 0x365c10783c104c2))))) (q (q (q (q (w 0x5c00e8aff0416 0x119442f8d950b5a 0x131c27c82d109c6 0x3656091811f024a) (w 0x6cc106822d03c1 0x35f26cfcd971942 0x48c3918b15159e 0xe941e14da1823e)) (q (w 0x6cc117822d048a 0xa446c343c39942 0x82c10781d30baa 0x367c42f8da10786) (w 0x1c8c3b6879b0ed2 0x3a409981350e32 0x4941f082d11b2a 0x131c27c8123023e))) (q (q (w 0x16b42048b888787 0x119427c8123023e 0x1c2c18a88a08b5b 0xe8c1c083d310de) (w 0x155c5aa8d879b16 0x1dd46cb4d958772 0x175c23f8da188aa 0xa242b1854f1b2a)) (q (w 0x2bfc105820f02d6 0x11942d68017003a 0x48c09282d109c6 0x32622d6c4c709f2) (w 0x367c2078c998abe 0x1c64391876d0ed2 0xf0c2d680e9026a 0x13e4092811f0246)))) (q (q (q (w 0xf0e1f082d1098e 0x2e24556847908a9 0x16b627b811f1736 0xd243d585d30d01) (w 0x3656062834e8ba7 0x18ec3f9874f0e42 0x176433e86750dca 0xa441df8d930906)) (q (w 0x98427b885f0782 0x74107820b0ac6 0x11942d68aff002e 0xf8427185350246) (w 0x36723a7c3c3098e 0x1f8442f83c10522 0x4943a78d970eda 0x83c105826115fe))) (q (q (w 0x11942d68017003a 0xf841e185350246 0x174a3a7c4c709c6 0x1b3c3a58d93068e) (w 0x365c0c3857b0526 0x1e4c3ba875f0fb6 0x9842ca84c708aa 0x361a3edc20f0416)) (q (w 0x15dc3ed4d878772 0xa242ca816b1b0e 0x1d3c2b183b9041e 0x16b400b801d15fe) (w 0xf0c29a83e1024a 0x131c27184650246 0x1f6e1b18a828e9f 0x217c6be8acf0522))))))) (q (q (q (q (q (q (w 0x3a406c87230ff2 0x174c1e34a838246 0x2b3c10583910daa 0x15ec42f8d7d1942) (w 0x14d454184510aaa 0x131c3ec81330786 0x1db439187691b3e 0x3a409a80d90e32)) (q (w 0xf8409281230e9e 0x64c43343e185a2 0xbb418a87368ba7 0x24410780b1033a) (w 0x174c6c381690512 0x11e42bb8d8b0702 0x338c1dc853508aa 0x27941f0855f024a))) (q (q (w 0x39406a83c30e4e 0x4cc09180d901d2 0x1bc2048c74f026a 0x1da46cf40b1872a) (w 0x39638c87230eda 0x23921e1c57508a9 0x8321f0c8db0e16 0x2e222e9c20b1942)) (q (w 0x216239bc017086e 0x1b8c17040918122 0x1d3e42d8cb1034a 0xc3c36086bd11d1) (w 0x10142a787bc9507 0x48c08f874f1712 0x131c271846509f2 0xf04170885a9943)))) (q (q (q (w 0x7457f820f10be 0x131c2718ca1002e 0x35f6075885a9963 0x3282658c0911962) (w 0x11fc3a54ca19afa 0x103c3a54d8796aa 0xc4c36086bd11d2 0x361c1d183d3067e)) (q (w 0xadc15d835f06ea 0x153c42d8a1f05c2 0x83c0e6828904c2 0x5ac232801d0416) (w 0x3a402e8aff09c6 0x13e40928cb11942 0x1b140988091098e 0x14d409185ac867f))) (q (q (w 0x1d3c26384e308ca 0x1e3a1d1c33f0122 0x157c22a45ad8e46 0x35f23a7c5750aee) (w 0x216a1d1c3a30122 0x17646cb40918122 0x1d2c3bb84830eda 0x3286105820f04c2)) (q (w 0xb8433e82bb0482 0x13dc1078091143e 0x14d40928465003a 0x4074805d09c6) (w 0x246263833f0746 0xcfe1b381ab05c1 0x1bcc37a85391ac5 0x23c41388d868747))))) (q (q (q (q (w 0x24442c4a1f96aa 0x358e1b78d849963 0xb1418686c110d5 0x2bdc20a4d858632) (w 0x284c39387b3018e 0x2d54367847f08aa 0x13e4232854f0076 0x131c27183db07c6)) (q (w 0x361e658882695ef 0x367630b84bd0889 0x12f4222861710d5 0x29da6d1c8610a4e) (w 0xf141d281d304e2 0x217c36886e1159e 0x1e8439380c70d02 0x168420784550f72))) (q (q (w 0x36744744da58076 0x16a41ea8929150a 0x131c6d2870707b6 0x2a161f1840308ca) (w 0x1c9c22a840f1b45 0x11941ea8a85024e 0x131c27c803b0806 0x219c2a783db07c6)) (q (w 0x131c2718af71b0e 0x41c1c08028950b 0x20fc6cec32915ef 0x259c57b4da5832e) (w 0xee41948da5109e 0x158c413885b15ef 0x2a162d48cb1150a 0x284c3b0876f1b3d)))) (q (q (q (w 0x32046cf4da58f1a 0x1b3c4dc84370812 0x320622a87750ed6 0x5c00e8d4319f1) (w 0x2d5423f8c8107ba 0xbfc2e94da78a9e 0x1dd46cf4da98d02 0x367e2d187cb0ec2)) (q (w 0x369a5a5cb4b0b19 0x131c27c803b08ca 0x1a0429c8da49b4f 0x369607280c71b3e) (w 0x1f2c3b485391b51 0x25ce18c89728a73 0x4aa6d4c7470255 0x30c2392c7730e4a))) (q (q (w 0x22f447088dd0c22 0x368e6d188db1b57 0x41c18c82c51895 0x22dc6c588990d56) (w 0x822625c8871162 0xe9411682690366 0x1b443708acf078a 0x1e642d1876b0d02)) (q (w 0x31c3d287af0f5a 0x26e45c483e7081e 0x364a3ccc03b08ca 0x36b62a7874b06c6) (w 0x1dda6d7c3631b35 0x1db43edc7e10fb6 0xa446d6840f1b2e 0x74107820b04c2)))))) (q (q (q (q (q (w 0x36923f0c465002e 0x1e6420284370812 0x11942638c4b0fc2 0x2e223ccc54f0076) (w 0x1cdc20481d71366 0xf7420289ac8fc3 0x82c0e68da29367 0x1f844d98b89003a)) (q (w 0x153c3cc81270e6e 0x11941ea8da70ac6 0x13e401d840309c6 0x32c45428827098e) (w 0x1c9c39185388f33 0x1cdc26383dd1366 0x119401d81270fc2 0x746a184148a73))) (q (q (w 0x284c64087b307ba 0x13e401d8b5508fe 0x2b9c5814c4b898e 0xf8408383810d56) (w 0x225a1f0c3b91b16 0xf861f0888f0e16 0x2c0e4948bef10ad 0x2fbe19481970e16)) (q (w 0x13e42018af71b56 0x734640c85b098e 0x1f845c4801d0416 0x312c1f081270a72) (w 0x131c27c803b08ca 0x2d541f045398a9e 0x1cdc4dc812708fe 0x153c29c8017086e)))) (q (q (q (w 0x32c441387990ac6 0x13e401d84e308ca 0x1d2a29cca85098e 0x1dea39bc40f03a6) (w 0xc0954799982e 0x119463e89b90e9a 0x62c6ce4a858a96 0x14e62ab8538982f)) (q (w 0x2142625c1f30bdd 0xe9c1864d43982e 0x15442b089ac9b17 0x4c00f455181da) (w 0x1586076871a803f 0x36760098019041d 0x20f26d1c2c512e5 0x369e41a8da58e0e))) (q (q (w 0x103c2ea8d491b59 0x73418c82c51506 0x2b2c22045d58abe 0x1c1c4504a83880a) (w 0xa446d385d5114e 0x646ce820b0516 0x131c27c8d790026 0x13e401d80c10ac2)) (q (w 0x185c6184561898e 0x1c1c46e88bd0bab 0x21bc2af854f1506 0x82c14b81cd03ae) (w 0x35e400980191b3a 0x131c27c840309c2 0x1db46cb4a838ac2 0x175c1808da09863))))) (q (q (q (q (w 0x153c5aa88f108fe 0x64105803b0abe 0xb4429c8d790026 0x158c65884c709f2) (w 0x13e401d871a9b43 0x1b4c32686f69b4f 0x131c6d34dab88a6 0x36b6146877a9b4f)) (q (w 0x36c60cf836705c1 0x216a68ec0f11a39 0x9041704da19b42 0x1b4c22a4db3833e) (w 0x36d6121820e8da7 0x26cc11883991b55 0x20245c487e10b96 0x251c39381a5033e))) (q (q (w 0x13e401d82b9024e 0x1f8626384e308ca 0x39600d83db01c9 0x1bdc0eb847f0c99) (w 0xe6415f86d50606 0x68c3f046f78462 0x10246cb47e1928e 0x2bc6684dab886e)) (q (w 0xae40cf85ca9b6f 0xd9450f45cb834a 0x369c15e82dd0a9e 0x119427c81a3033e) (w 0x287a6d3c4c709c6 0xb8415d854f06ea 0x119427c8da705be 0xec68e84c709c6)))) (q (q (q (w 0x1dea50fc4c709f2 0xb6c47883750736 0x279440486f70b96 0x49c3f080f1187a) (w 0xec6d08a1f0572 0x1bde65884c709f2 0x1bbc6c8847f0f71 0x365a3f0c679144a)) (q (w 0x1dec39b8a1f8ede 0xd1c37947378416 0x169461643478daa 0x26ca512c60d0ca2) (w 0x68c0d28b890a9e 0x1b8c3ef4c2d88ca 0x1c643b68dab1712 0x13e401d84e308ca))) (q (q (w 0x1cda6d0c2e1098e 0x83c6d982610a9e 0xaec6d080170416 0x138c2328c2d05be) (w 0x30b626384f90076 0x10246d0c7b90f9d 0x103c2d14da7880a 0x369c1f389b90f4a)) (q (w 0x36ae23286e10d02 0xb740d284c70a9e 0x30b400182bd05be 0x14e426384f909c6) (w 0x36ce35e8312985b 0x229c49481971a05 0x24a641e88b711c2 0x36e62af854f1425)))))))) (q (q (q (q (q (q (q (w 0x82a149c2931b59 0x1dec149826119a2 0xd9469c429393ca 0x102421b80e499a3) (w 0x10de6db820c81cb 0x34e654e82930411 0x13843f386e30fd1 0x32c4078871a9b5b)) (q (w 0x13e401d8c2d0182 0x118c60d4db7898e 0x36742208d97052e 0x15446bc80130032) (w 0x396202840901ca 0xec60dc0c10e35 0x262a6ddc4c709f2 0x222440a8527032a))) (q (q (w 0xa5c2b0888f1052 0x32c40728dbb1b3a 0x30b406080d50dee 0x36dc26384f90076) (w 0x11543ba81e081cb 0x223a0f0c4050812 0xf842d48af70e16 0x153c0f08929104e)) (q (w 0x82c130885f0abe 0x3b400980191b3a 0x35437b8cb11b76 0x131c27c803b185a) (w 0x3622072c0e51b6e 0x69423289b30f9e 0x131c15c894709c6 0x2aac10443e18812)))) (q (q (q (w 0x138c2328b888ac3 0x2bde0eb8c22902b 0x2e2607881a3128d 0x131c59e83e11029) (w 0x15821f0cb890e46 0xb6c1b38361159e 0x10146dc4b3d8572 0x49c0948b8913ca)) (q (w 0xd341c9877a985b 0x1f3c14b8681078a 0x67c66a8af70306 0x1d6c15c8b3d06d6) (w 0x1b445558436869b 0x11442408681012a 0x1c8c65e8c470f9e 0x279439a87270f6e))) (q (q (w 0x270c131877a88a3 0x114434081fd0da2 0x67c64c840f0f9e 0x1c8c4f284c70572) (w 0x34e4228448181de 0xb6c1b283750526 0xae41a681850902 0x27943ad8723098e)) (q (w 0xf846168dad01de 0x4a40938cb11712 0x1146194885a87c3 0xf8429c85631af1) (w 0x39465884c709f2 0x1b4465187808903 0x11543c886810f8e 0x118c6dc854f0f86))))) (q (q (q (q (w 0x6c6ce84050882 0x82c17f81d7039e 0x14e424080190026 0x131c07284f907c2) (w 0x2a0e541885a8e6b 0x2a0c42f8c81104d 0x3b465887351507 0x4c10581d7039a)) (q (w 0xf8429c84810032 0x131c07286f709f2 0x1d2c3aa8d948e6b 0x10142a78c970dc6) (w 0x2c3433a8a830486 0xbfc39a8d4915ba 0x7340e7830103ae 0x646ce80ed0416))) (q (q (w 0xf8429c84810026 0x32c426380e509f2 0xca417640e58dee 0x3962ab80e487c3) (w 0xf5e1eb840b1365 0x120601c80350415 0xb8229cc5e501a5 0x1c6a1b9c19f06e6)) (q (w 0xb7c1f185e5857a 0x1bde0d284c709c6 0x68c6d88715126d 0x1cd616e82bd05c2) (w 0x8343f9828b0e41 0x1cd401a80390c76 0xb7433c82bb0dca 0x177a39ac36b1b62)))) (q (q (q (w 0x1f640e9857b1472 0x284c3c8874b0f86 0x177c0ff843e926f 0x26ce3d787cb07ce) (w 0x7fe10281ff04e5 0x168c102c1d30bbd 0x7fc21f83e70f4a 0x26cc3d08781073e)) (q (w 0x11e424284830aee 0x1b846d58681126e 0xb7c16e819f06ca 0x157c39a85570bca) (w 0x7fe26384e30a6a 0x10fc106828d0959 0x102c02b87c703a2 0xe7e4dc87910e96))) (q (q (w 0xf9c3d687f918b5 0x11f423c8035087e 0x19e415d82d3073e 0x1f3a169c481033e) (w 0x10fc2ef83e70f5a 0x11e424180350072 0x1b846d5839f0d02 0x67c16982dd06ca)) (q (w 0x157c2ab81ff0902 0x7fe26384e30a6a 0xdd413087371941 0x82c107867d0576) (w 0x68c00b82df05c2 0x14d42af81ff0002 0x1c6a0ffc4c709c6 0xb4e06f80f10902)))))) (q (q (q (q (q (w 0x33d21cfc1ff05ae 0x179635c85a50ca2 0x32c407284e103fd 0x102c02b843c8e6b) (w 0x157c1458d928e6f 0xf146af857a8f43 0x1ee43c887d90f42 0x1e862af85350aae)) (q (w 0x1d743ce818315d9 0x1fda3e3c77f0466 0x1a04541c63b0f86 0xa2c3e386d11b36) (w 0xe410685df052e 0x11f42418577006a 0x157c2ab84c70f42 0x15ec3678c5a9557))) (q (q (w 0x1ee43c887f90fb2 0x15ee2af85350aae 0x1f663408a830dc9 0x24a43838709115d) (w 0x1cdc555857b0aee 0xb4c0cf82d91a3a 0x3541cf87350aae 0x158c0728cb103fe)) (q (w 0x120416986f683ff 0x7fe65881ff034a 0x11e424187271365 0x36ac3408937024e) (w 0x157c0cf83650dc2 0x251c29a82dd0aae 0xae40948b8909c6 0x75c2ef42d3898e)))) (q (q (q (w 0x270c1318436873f 0x67c04a8c45039e 0xb6a21bc7150e62 0x1a0436884370dc2) (w 0xd340c2839f0f96 0x11e424284830872 0x13842af8db908fa 0x1c8c61e85630aae)) (q (w 0x37c38a875713ca 0x131c15c812905a6 0x7fc0728cb11712 0x26bc13189c2830b) (w 0xdd4391877f039e 0x251c16d80df06ca 0x2e240948185034a 0x1c9a0c2c1ff0572))) (q (q (w 0x1dc46cb41ff818e 0xd363d6876885a7 0xe421f85d307ce 0x423e8479006a) (w 0x15c01c85d2886f 0x10dc3dc89b90ed2 0x3742a840578002 0x10de30685c081bb)) (q (w 0x7400b82ff0415 0x1f3c09386810e4e 0x5c1054551898e 0x15ee0938727003a) (w 0x224444b85e51125 0x1cc609487188def 0xf1a39ac18510b5 0x10da0afc15f02b6))))) (q (q (q (q (w 0xafc34044378b4a 0x49c00f80f28e6f 0xe401a85d28ee3 0xc54194882a9123) (w 0x1cfc3b388909253 0x1cfe002800101e6 0x4c00c87251b2d 0x158c39f8c1b0006)) (q (w 0x1c960fd8091030a 0x1d9e46d85e511b9 0x224629a855f1925 0xbec6ce8ce50de1) (w 0x201c09386811936 0x1dc43dc87c303aa 0x158c2af8db90e86 0x614263874f0d9e))) (q (q (w 0x7ec07285350122 0x155c0fd80e51122 0x2fbc3b341d58e4a 0x1d9e48c83291606) (w 0x20f441b85e51071 0x73442f86f70ece 0x6142b18caf003e 0x10e42bb85570122)) (q (w 0x75423e847909c2 0x75639281fb01ca 0x2b9a37bc6d10e6d 0x65c42747258702) (w 0x1c9442747378316 0x350c35587111142 0xb1435589828e4b 0x1c944158837104a)))) (q (q (q (w 0x158c42d885f1252 0x3540fd81850122 0x158c64d47678aae 0x7ec0c28091003e) (w 0x7540eb81270252 0x75c2a841d58ece 0x10fc49545518af6 0xca40a18147009a)) (q (w 0x41c50743298e6e 0x324c23e84790652 0x155c2af80e50a6a 0xca62b1885f03f6) (w 0xca441a870b1079 0x155c42f81fb0122 0xca40fd87348653 0x20fc08387248653))) (q (q (w 0x15ee42d81fb104e 0x1d3c3dc80570aa1 0x3942bb8575030a 0x15462af86cf03f6) (w 0x15ea385c6ab11fd 0x131c2b184e30aa2 0x217c0ea81850122 0x7ec07283290ae2)) (q (w 0x2440c28ce083ab 0x1f6c3a2432983f6 0x15ee14582910256 0x1cfc19480031b3a) (w 0x7ec04881850abe 0x32ba194c56303aa 0x7ec2b18329030a 0x1b84680877a8e4b))))))) (q (q (q (q (q (q (w 0x1d74567473586c6 0x1f641e386d10306 0x1cfe17f83010e6a 0xa2c148829703ae) (w 0x157c3928d9d003e 0x7ec04884c70ac6 0xca6194855703aa 0x9a4392c1830795)) (q (w 0x6cc1f3820900ca 0xa2c3b5875f0f5a 0x367c39a87cb0f9e 0x1cd6370868106de) (w 0x10fc03282030e49 0x1d743ce83e7074a 0x1e043bf82330f5e 0x31c39a85df03a6))) (q (q (w 0x11f423c84830e36 0xdbc1b180571926 0xa2c14b87c68e4b 0x60c03283e68e6b) (w 0x6cc3b4875d0f5a 0x1e623a2c209041a 0xf141e6874504d2 0x1d163ec86d10e6a)) (q (w 0x19410181830799 0x1d7c3d683e7087e 0x1b9431d87fb0ff2 0x1d142ec85df0cea) (w 0xf9c6b481828e8b 0x1e6c3cf87a70eba 0xa441e283cd074a 0x31c3a2822f045a)))) (q (q (q (w 0x11f423c84830e36 0x61439280571926 0x39429a84e30122 0xca42af85630aae) (w 0x8b60fd81d5098e 0x7400b857b041d 0x157c27180570006 0x6140ea83290a6a)) (q (w 0x131c0fd809101ca 0xd8c1b78936874b 0x83c03281828af7 0x1b941488249079a) (w 0x1a046d3857b0f42 0x1d3c4dc875f03fe 0xe9411685770d9e 0x138c048818500ae))) (q (q (w 0x158c2ab80e50a6a 0x75426383290abe 0xe4c3bf41ff83f6 0x33541e5836f045b) (w 0x19437b8183159e 0x1c8c64f87590f9e 0x15c2b188150e62 0x49c241839f030a)) (q (w 0x138c2a88c9308fa 0xca42af85570a6a 0x7ec0ea80e50122 0x1cfa02bc1ff098e) (w 0x82c1458291052e 0x15c00e8017041e 0x324c23e8483073e 0x155c29a84e30aa2))))) (q (q (q (q (w 0x7fc263855f0ac6 0x244072832903aa 0x305c427405783f6 0x75641a888f115e) (w 0x2a2a0ffc5351925 0x824194c26d04d2 0x365a1cfc6cf158e 0x4c00c8d490b42)) (q (w 0x2aba1d2c0f30002 0x1c4442f45518dbe 0x155c2b181d50af7 0x7ec04881850b52) (w 0x7446bf41d580ae 0x1cec3a08721159e 0x226a392c0f31936 0xa40a283190a4e))) (q (q (w 0x216c413883f020e 0x9a41e5873182d6 0x1dfc6cb8209009a 0x1cfe0fd8773159e) (w 0x1340358731015d 0x287a057c1fb041e 0xa2c14b877b00d6 0x1cbc39c8095015e)) (q (w 0xd7c1b1836f0e7e 0x16a42db86750dca 0x229a035c3db07c6 0x361442d40958e0e) (w 0xf141c680951b4a 0x1a0436886e10e6a 0x244403581a10b5e 0x120c43380c70aa2)))) (q (q (q (w 0x7fc23e8479090a 0x61404884c7000a 0x155c0fd855f01ca 0x1cd2035c05703aa) (w 0x353c3bd40959b36 0xa2c04a83630dc2 0x351410685af0b66 0x1c6c01c80350902)) (q (w 0x61426383e300d6 0x7542ab80570122 0x1dbc1d2406b83f6 0xb4c3a440958e7a) (w 0x120464d812b0026 0x60c57783c6815f 0x83420b829704ca 0xe401a823106c6))) (q (q (w 0x640d08c9b0e4a 0x11f42418911015e 0x30404a875b1b72 0x614263806b09c6) (w 0x7542ab80570122 0x1b92035c1fb01ca 0xe7c06385511a2e 0x31c34040af8d9e)) (q (w 0x1b3c26380af0b5e 0x14d402b855f0aee 0x138a057c1fb01ca 0x1ac26380af0182) (w 0xd8c3bc40af83aa 0x16bc2d986810dca 0x138c1f189e50902 0x1b3c50980af012a)))))) (q (q (q (q (q (w 0x131c29a806b0aee 0x157c048818501ca 0x158c0fd81d500ae 0x1b9204ac12700d7) (w 0xa4c2b040af8cf2 0x16ac31c86f703ff 0x27940ff423193ca 0x16cc240823083ff)) (q (w 0xd8c1b781fe8463 0x12042db86750dca 0x73c1c9827283ff 0x1dec56784850906) (w 0x4a44f287231b72 0x7fc0d085af0dee 0x131c1f183db0462 0x75402b806b0122))) (q (q (w 0x7fe04a81fb01ca 0x1d643a88d5b0eed 0xa5c18083c70306 0x326c6bd801f0516) (w 0x6142dc84810cfa 0x14d42ab81d50122 0x2542b181fb01ca 0x1ac26381ff09c6)) (q (w 0x1b8c02b86390dbe 0x99415f872481cb 0x24431c80e50032 0x158c0fd81d5030a) (w 0x131c0ff84e3012a 0x1c92035c05700d6 0x105c56e836306de 0x2540ff84e300d6)))) (q (q (q (w 0x61404884c70ac6 0x15e0ea805703f6 0x2792035c1271add 0x1c244594091824e) (w 0x396384885e812b 0x15c42c418590de 0x7fe0948c3c83ab 0x8c604486311479)) (q (w 0x6f431286ab170d 0xb4e6be88268527 0xe7e31281b91839 0xe9631281b91805) (w 0x216a20bc035087d 0x1a0c49f4485864e 0xb1c46687028ac3 0x3ac41545ab8d32))) (q (q (w 0x2bec61a45af910a 0x1b862d981b08dbf 0x361a392c67905b5 0x2f8a397c319062e) (w 0x149c63347318c26 0xd841b3877e8e6b 0x20d4075888e8e73 0x1d062938a148e7f)) (q (w 0x1d164888c0714fd 0x20fa118c5270461 0x624409474992d2 0x3a45cd4767907e) (w 0xacc31882288ee3 0x1e7e1b183c68f3b 0x1cc635581bd0e61 0x1c1c3d0c55710cd))))) (q (q (q (q (w 0x259450b894e8f4f 0x7a44b947c7875e 0x22429381488fb3 0xa84155823a8fb7) (w 0x64e0c9885e900f 0x211a40ac7610361 0x2b2447c197031a 0x27e2123c247047e)) (q (w 0x30d2448c6ab037a 0x1e9c43748cd8b42 0x23fe09288268f4f 0x2092494c76d1199) (w 0xb143ec492b9392 0xf5414989f68fb3 0x24de1668c088527 0x203249fc56310ad))) (q (q (w 0x2036604869d0c32 0x30aa4a7c2c51811 0x2e6c3a7496983d6 0x260e388886692e7) (w 0x1f3a4d9c85f0aae 0xd2c2a886810ba2 0x1b3c37783471b36 0x27e66d386808aa3)) (q (w 0x2af250ac6c114e9 0x10f20efc1df0eea 0x4e1ee84e30026 0x77a50fc3dd19d5) (w 0x342423f85d704da 0xec02b83950dea 0x77e3d384c709f2 0x29fe06c80e90e4d)))) (q (q (w 0x16e42da8019035d 0x6be41b88390b42 0x167c2d28c351149 0x1aac0de862b0b8e) (w 0x287c1f1889b1146 0x1dd453f84e307aa 0x15c263874f12e6 0x13dc3d385770aea)) (w 0x20ac2dac123023e 0xa8383aa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8412530502476195242009),(9,3837305618384789487621),(15,468396903785209861),(20,564557484216872355952596328596),(27,3099287206958400061444),(43,544992735355641897),(53,218258897035268),(57,8560262138234951311495),(72,1787976884512931844),(73,1148555359436914878),(74,140203168415808),(80,108313439240333),(85,108312969494662),(87,7248248883),(88,572024230267854903),(98,155037179543579),(100,3837377657284981891077),(102,98416291004548),(110,382848851226304518),(112,144131132672245765),(114,2089024),(141,954862087519248519),(171,8043501078399339872396),(175,35738288889877),(186,85771571437601),(194,1032256),(201,123705863938112),(215,48521487364904870177694267526902644757),(234,756671264831758421),(239,36573843389496063555018807),(240,1825632288867770111421064421892102),(255,15089828512194930057237),(258,4058752127206894723113),(266,833265998501306502),(278,14905261980171605827628),(280,1013420430231675033),(281,220455974060076),(291,2951681734118866010120),(300,1071984268623061157),(306,490947890223923237),(309,30239925592079),(311,972894631259349140),(320,609136625549358428175966994566),(329,4056937537677594379740630032621622),(333,127008023158985),(337,12953534641),(338,102266461061265),(342,1040453574210543817),(353,574473094970082794893887996036),(361,98966247743509),(369,1121523314164293729),(371,136903627808916),(374,846777897163456660),(379,1736801),(388,104465954168998),(392,1107989974287311029),(404,8523210791),(410,9076897086833086128283),(415,454899300049461268),(419,69825297096763),(422,2662693),(425,864795044384964763),(426,74357940935336641697374386),(428,192970331111500),(429,4649007398023202455628),(441,238715522013962260),(444,105559626096665),(445,1031430430090764457),(450,105565801316527),(451,105565801316508),(453,118761550553109),(463,1099004218327802025),(464,4648867771589669011500),(465,15053115172981817532478),(466,125907236135081),(467,106115691372716),(469,9002880406064719110308),(473,139650863194294),(475,1035950524204638342),(481,15053115173532311601228),(488,972883632652976264),(491,27204041057644087159070738),(496,7121289988698641997972),(498,968391031027835037),(523,468418346611163143),(524,1108007568553951303),(539,1099008066954502340),(545,73752334255334215948738708),(552,106115288473652),(554,224306412503116),(563,32946549349750620708782124),(568,125357748953229),(576,57177356402695),(578,106115288604724),(579,69824827482127),(580,38387453479846891496267846),(594,468427692728459272),(607,8302034751047320469649),(615,14351972260597132320786),(628,118761551593620),(632,1148539965267435730),(638,122060287959238),(641,123709488226505),(661,977347095474798616),(668,5152252032179510946872818614304915),(669,3542153207406987018267),(680,1000293938605717246658923192379),(688,1112492474403037332),(701,1843264),(702,68009493773195773224362132),(708,139653010940118),(710,1071984270166769830),(721,213861857525859),(725,77078097798420458015973548),(726,17531416866987303042596868),(727,6715425574331791884309),(730,30243608438705404182760877652946894873),(733,968380035508920501),(738,1062977070777794724),(741,2576009637333004807194080471728132),(745,722988418703555085364703068164),(746,1148544912062988454),(753,999917878962200759),(754,140203236565158),(758,118761551470739),(760,1035953266741813289),(873,1837538475210555468),(879,88859885128367218314625064),(880,88255606532848564664836100),(891,53881573171255),(893,16846110911),(901,8449478080004806123673),(906,213856219611140),(907,1751930493294755844),(908,216055242866692),(909,243207575225548804),(910,1787951593732325385),(911,77078245480477032680317118),(912,213858904293420),(913,222652312633348),(914,67623992074276),(915,224851335888900),(916,945855437886095507),(919,55919571480725637013626965),(920,1040457421158785193),(921,14966317118),(922,8301940149613870915732),(923,869283249036984348),(924,1819489987679658030),(926,3252501),(927,8264952076524132671509),(928,1013420430365892761),(929,3350805),(930,906210194384796718875747663942),(931,3252503),(932,88520954478620),(933,3320765255823988736044),(934,3350807),(935,1837538473331581013),(936,3219739),(938,3350811),(942,3318049),(943,3350817),(945,3219749),(946,3252517),(947,88520953921552),(949,3350821),(951,3252519),(952,1842020082054799381),(954,3350823),(955,216057927548972),(956,14646976032994075500562),(957,217707194990636),(958,14757656497436332810258),(959,222105241501740),(960,224854020571180),(961,572024229395554366),(964,3837359656632179695633),(965,222852783928976735628062687248),(966,213861052039244),(967,14905230450026009223186),(968,216060075294796),(969,220458121805900),(970,57181383041069),(971,1107991623957405877),(972,30829748465705265861550086),(974,7416419872882549727368),(975,35738289135648),(976,1835093),(977,887266306096152584),(979,1032277),(980,3252549),(981,69826370846779),(982,3318085),(985,3252551),(986,3318087),(988,222657145061452),(989,14647120165776485146642),(990,3320805789321354485764),(991,14757823148216879308818),(992,15052948535398095282194),(993,218259904036963),(995,631407153032656616115714367636),(996,3318097),(997,224307217989731),(998,216060880781411),(999,222108194734179),(1000,69823350923296),(1001,3542180232303420735516),(1002,3318109),(1004,9408663735840825090183),(1005,8301940157860812103828),(1006,3318111),(1007,3984965149811403989012),(1008,2576098779594782961546606078746642),(1009,3252585),(1010,3285359),(1011,3984965149812410720297),(1012,3837377668281373466665),(1015,1040455222470844551),(1018,1026930674324283433),(1022,18135842856281024290144260),(1025,18135842856281025699545094),(1026,8449581680390435315848),(1027,12483698857),(1029,8560329705973257527462),(1030,1040440377923264681),(1031,69218087551423673300910228),(1034,14315123785353289572356),(1056,9187586561773334364313),(1057,16712114273),(1083,1035937876733272169),(1093,689132662241525788),(1094,4095636594410358423596),(1095,1013398437112578076),(1096,1031427681043259561),(1098,9150274193224595308596),(1126,727940178971597763232290635782),(1142,463922444504809545),(1143,463924093772251215),(1144,8523595838),(1145,69825297276990),(1146,905307647540011142),(1147,110511187443849),(1148,382838957635182617),(1149,382841706145816601),(1150,73751596286481079238598804),(1151,10201260087),(1152,9408812373322977894601),(1153,108307600261140),(1154,1071984270166614182),(1155,959353042293014660),(1156,74357498236003469619675302),(1157,99516071190662),(1158,7969952822025367494789),(1159,270246217769000985),(1160,495453140528439366),(1161,8006751685094735937600),(1162,972894631594729625),(1163,292766963879641105),(1164,106113677860960),(1165,65288783350134616770478120),(1166,3837377677628094578708),(1167,8006751703236677795904),(1168,73753182891143743537709225),(1169,1040450275608510665),(1170,968384434159108228),(1171,9002984002601856114889),(1172,970576426671532297112518983686),(1173,6678405983748827086872),(1174,9187586561773334241433),(1175,8412724170455587283040),(1176,2875675),(1177,106113677860892),(1178,88520954216476),(1179,1040432681274646675),(1180,837769048171552933),(1181,833250047327371304),(1182,86321931657268),(1183,139648446742613),(1184,3173087706696705425412),(1185,106115355779241),(1186,106115288473640),(1187,30240126828564),(1188,9002857885867424587923),(1189,9002970478057333629075),(1190,117110136283270),(1191,1040432681274745001),(1192,1107986675685277759),(1193,118211795656857),(1194,1148519072331612332),(1195,77078282130749907755303060),(1196,8560262140434176327816),(1197,1842001936019243014),(1198,105015844151461),(1199,7969952819276588228755),(1200,9076626847212990677124),(1201,855785096552505513),(1202,140200551833772),(1203,725165861937872960),(1204,8523251547150365376681),(1205,47834460618772),(1206,8302007697010741903496),(1207,69825498669118),(1208,7969961822626411634854),(1209,4685900884521286574084),(1210,382843355748802580),(1211,1126021967331434643),(1212,968375087236792486),(1213,7416460413525734768776),(1214,32989040254996),(1215,864776894657568821),(1216,8043753310768690962580),(1217,1581152),(1218,3726571094801937383449),(1219,238708374114467845),(1220,117108257235078),(1221,7969898751338826858641),(1222,9187586561773535666329),(1223,106115557138606),(1224,1121498015665127448),(1225,571992890495336480),(1226,571992890495352870),(1227,7121289990348647751840),(1228,707149264137011332),(1229,86321931657350),(1230,8560320698775009566884),(1231,74357940935341590908985522),(1232,8560262140434176311432),(1233,8560262144832491298952),(1234,201766424133708),(1235,4095636601008770613294),(1236,604172774658092074357392375956),(1237,38387195238940657437827113),(1238,3320765255821304053764),(1239,3837377660034230853670),(1240,75566940623001156706558099),(1241,696384),(1242,62870636653085369849487502),(1243,32989040255012),(1244,30226466255621554296102916),(1245,554002134774620196),(1246,1121496924677243028),(1247,572010484829143110),(1248,100066027905078),(1249,34088551882790),(1250,3837386693623106936873),(1251,98410317651988),(1252,99516339626118),(1253,75566866777478066511241399),(1254,1581182),(1255,8523260544995784310824),(1256,51682885673030),(1257,571992890495377446),(1258,16712114228),(1259,9003056068993060806852),(1260,116558702321748),(1261,140204578291884),(1262,35737685065760),(1263,3726571094801937383432),(1264,257522055688347380787703758852),(1265,140204444541154),(1266,218254266122244),(1267,9187541525778134745284),(1268,436884899660726280),(1269,3837359659931050491912),(1270,136901614297140),(1271,74357940935341591244529842),(1272,604186074354943536044875022504),(1273,7342259045035504115737),(1274,201764276387884),(1275,8412616117598292582454),(1276,2474701586857401911911482160373810),(1277,3837251556495415623705),(1278,35737349365785),(1279,1040433780048076967),(1280,8523247041900530950301),(1281,1026930671908069381),(1282,1067469673342738564),(1283,2039872),(1284,75566940623001156505264275),(1285,1107989974287310899),(1286,3837386668333064380454),(1287,106113342095388),(1288,3837251568591855493145),(1289,217709342736460),(1290,1040432131384664217),(1291,103915996954781),(1292,864796144030826669),(1293,2109620692289712716710386317246500),(1294,9002839869819446468756),(1295,27203967239142594794635270),(1296,972895730301067411),(1297,7674624745369370738828),(1298,140203236565190),(1299,1031443076219117701),(1300,38387896237737305700835372),(1301,9187586561773334503608),(1302,8560320698775009263749),(1303,328785314934104084),(1304,1121523864994226360),(1305,1824027674583752780),(1306,1121523316177813670),(1307,9076694401758298259591),(1308,38387490413869084560539692),(1309,3837386689776091471910),(1310,8560302678878136598664),(1311,8781695141208258961583),(1312,7969822193993922060423),(1313,9076838540034976899143),(1314,12818833502),(1315,972878685320454277),(1316,9187586561774408368312),(1317,1121523316177961144),(1318,8523251547150365376687),(1319,896273507364388902),(1320,9408708773487305965734),(1321,1108009218291196117),(1322,846777897163235461),(1323,9076843046387409870919),(1324,1035937873579024425),(1325,8302003208254991310984),(1326,9076843046387410083975),(1327,7969952822025031950489),(1328,1022420481855627428),(1329,9408947490108965699750),(1330,1022418282630906004),(1331,1013430327178879174),(1332,1040457422433992870),(1333,3837283095438514528273),(1334,1040432681274720391),(1335,4058752127208035786790),(1336,628947897897755379609068019860),(1337,8449437547608159715461),(1338,1107986125795221657),(1339,495453140528439334),(1340,1040435979876753589),(1341,1148519072331636908),(1342,6936718953624775065733),(1343,1842018978516606982),(1344,463926292795432998),(1345,3691846728102471050666253455368246),(1346,2028481146425340089351534157168646),(1347,9003056068993060806857),(1348,9076870068535266418886),(1349,8523726910),(1350,819740898450972726),(1351,1035913683047817277),(1352,900805692213436477),(1353,136901949841589),(1354,125357748330601),(1355,1148544913941913769),(1356,4949435350481835827335046489514054),(1357,7047444454062500708488),(1358,31131979875570177766735876),(1359,218256749305860),(1360,7121289990348714803263),(1361,212944427136656475319624056836),(1362,387339255975821316),(1363,15089819488501457166344),(1364,1842002485842067460),(1366,3837283095438648746009),(1368,25389360799403214108672004),(1369,9002984002601855918237),(1370,972894631594729605),(1371,69822679752751),(1372,3726625152843020312601),(1373,4021840617514677665836),(1375,106113677893648),(1376,125352446599209),(1377,9408947490108965724326),(1378,247606143699950350403966746630),(1379,69827176046639),(1380,81915763957768),(1381,3542180230654153293840),(1382,5030641754480161663230886806749332),(1383,1819489987478298665),(1384,16118796218247631997453358877349625888),(1385,743151115872550920),(1386,571992890025566240),(1387,9076843046387410460847),(1388,167679415926828),(1389,2361444477154332344336),(1391,314456114820962973672685223952),(1392,1040453574143418569),(1393,981902929958609095),(1394,25390246441303524251942918),(1396,9076798001594171539657),(1397,1108007568553976009),(1400,3837386676580274069545),(1401,4648863265240792809516),(1402,247725470584791078),(1404,549493036112338983),(1405,57181517660167),(1406,31435871794158843363450912),(1407,382828510462550021),(1408,486445941273698340),(1410,3837386691975785865248),(1411,70126220946839223790018693),(1412,1480737233094692327419541605974025),(1413,486445941273698372),(1414,57181383270436),(1415,787368252881775604444546121774),(1416,9408947493957323702462),(1417,7969961829224622252167),(1418,69825297129531),(1419,906210194384828244073138995238),(1420,9076870067985376272585),(1421,57181517684743),(1422,1098996520874180756),(1423,103908211408928),(1424,1148536116775297159),(1425,572024229395554336),(1426,1108007568553976006),(1427,69825297080375),(1428,314465183056012789434441646124),(1429,3837377671030823256069),(1430,468430992873914404),(1431,959372835784401053),(1432,3837386668332527419400),(1433,131400163344478),(1434,122060287959111),(1435,131407143452876),(1436,179774043832364),(1437,14631444681),(1439,73752444949314404689027219),(1440,69825297129527),(1441,1108012515215138985),(1442,14942434723934132338750),(1443,1783495277937418316),(1444,436900846203641888),(1445,70126220825214540153864254),(1446,1040453574210543748),(1447,2039934),(1448,1121530462063993028),(1449,73752444949314393681895432),(1450,8523726942),(1451,7859141737249454276765),(1452,2140070035821533798404),(1453,3837359659931050475552),(1454,3837386691975651647561),(1455,468429893161033801),(1456,3837386693624919089225),(1457,12027664488512367419431),(1458,463906499438460975),(1459,468430992672694351),(1460,1765480330611507246),(1461,9408902454662783434928),(1462,292766964148076561),(1463,1148538315999994054),(1464,67077457584181),(1465,4021840609816753848364),(1466,436900845800595473),(1467,571992890830938144),(1468,9187451443338951557268),(1469,122601385640006),(1470,609136020865042665328319463561),(1471,609131788111892360949530787975),(1472,1035950523265114246),(1473,609136020532996765652469997702),(1474,74357424381469331744686214),(1477,7859159753297432559764),(1478,455617247499285297356117565513),(1479,9003056068993060610221),(1480,9187550532977523703905),(1481,9003074085041173471396),(1482,1121526065091354820),(1483,1108004270019092678),(1484,1121527164602982497),(1485,224855966556164),(1486,125908511531209),(1487,1121522215726686392),(1488,3837377684775725768740),(1489,1099002018566676628),(1490,75566940623003906559590578),(1491,9224493560170953719986),(1492,1098997070630109317),(1493,1013427028241064089),(1494,972894630990553221),(1495,74357719601440902302261449),(1496,8449455562006065258644),(1497,70126146975196100158628006),(1498,1040450275608510662),(1499,70126147096801536703266948),(1500,8449478083853298245780),(1501,1031442526463664276),(1502,8707908163812835532964),(1503,1108004270019068111),(1504,436884902143926289),(1505,549493036112338997),(1506,75264155684704446714396840),(1507,572010484829003831),(1508,7969952814319322701874),(1509,292763116192899092),(1510,9002984002601855721625),(1511,30240126771220),(1512,8560262141533687939208),(1513,70125667499474967975755911),(1514,9002997515050206584980),(1515,292768064666312729),(1516,81919455436868),(1517,1031443076219478164),(1518,1031441426146566297),(1519,1098997070629601427),(1520,1031441426146336915),(1522,972865490711117833),(1523,571992890830938160),(1524,8781695141207319584934),(1525,75264709168100248393285801),(1526,1040449724912705683),(1528,75264155698215245596508328),(1529,62871706577752443885592712),(1530,7563957791726800871560),(1531,70126147119328882568274118),(1532,70126220906302428560302216),(1533,534855084371945943980223701127),(1534,9187523509729485054105),(1535,1108007568822436055),(1536,7969898764533436194951),(1538,968378385771675814),(1540,1040432681274720425),(1541,7859141737249454194841),(1542,7969961814929762754695),(1543,1144037465621381325),(1544,1121523864859762841),(1545,9003087595839921340580),(1546,8449437548707872800916),(1548,986386185466314899),(1549,243207575426875396),(1550,9003056068993060544676),(1551,1031424932129874068),(1552,35738289086496),(1553,2089249138005804045390101610545156),(1554,1121522215726538905),(1555,1076477972109123718),(1556,1040432680737775752),(1557,8523251547150365376678),(1559,302086084451810955135031590918),(1560,970576426634427123838486642694),(1561,38386715538020300621275180),(1562,727940178971584252433408524294),(1563,1040457421293019305),(1564,79171347292193),(1565,83569393803297),(1566,1842018980395655174),(1567,5030592243528567713122289458512017),(1568,3136257273893818138630),(1569,1013431976379072665),(1570,26296276646654006083600388),(1572,959382182505652377),(1573,74357498236005667501957255),(1574,1148541614467629209),(1575,184665178586120209),(1576,65289927187904618030112903),(1577,9002961468658854166676),(1578,27204004159657838140555282),(1579,9187523500931043066009),(1580,69826371133527),(1582,40878466961410820634091620507504132230),(1583,1031441426750709908),(1584,1121523315103957145),(1585,9187577552925013500073),(1586,5030592243528567713127237730640020),(1588,572011034853392434),(1589,4685909891720273322016),(1590,1040449725517078681),(1591,1103499020117516429),(1592,1031443076219551892),(1593,65289115531165375212494984),(1594,544996034964398118),(1595,66527366520839),(1596,972895731307823287),(1597,292768063391211537),(1598,224306882322510),(1599,463926290647785513),(1601,454892702778163205),(1602,3837386660635610390535),(1603,121332028120386467543837097988),(1604,4058752127208774099017),(1605,4058752127208975425609),(1606,77078245471472032650027186),(1607,70124486763719268796407943),(1608,14315123802946817974316),(1609,4649011904371877331020),(1610,73752334255334215948607622),(1612,382848850487984132),(1614,5030592243528567699616438848528532),(1618,7969822201690503454867),(1619,68009936535594184767242373),(1620,139652338819167),(1621,1278049),(1622,109961632555080),(1623,3209981195394148900868),(1625,292766964148019217),(1626,954875284611965065),(1627,999917878961823879),(1628,67103352950413652806238343),(1629,69826371084375),(1631,38386900045993434027507756),(1632,4464566973385440542788),(1633,124808865546388),(1634,53332622811168),(1635,240187571441019956135555612716),(1636,8486529194685113376822),(1637,74357719601440899483492518),(1638,1071983720276615337),(1639,628944875140655635248625090734),(1640,3959857188),(1641,17531416839961858464342022),(1643,999917878961954963),(1644,8560118009301034123397),(1645,950365636999438489),(1646,4685855843575600177205),(1647,572004986935435337),(1649,1783478785128718412),(1650,1648378493358686257),(1651,8449433044008532385925),(1652,77078245480485829779841196),(1654,117111478493317),(1655,1121527164602957921),(1656,1144031961619898430),(1657,963883583378350217),(1659,3837377660034230853640),(1660,30830929165428868883472390),(1661,4095641109555126394930),(1662,463904850171043881),(1663,3837386668332997222408),(1665,7969862735186661417108),(1666,7969952807728494829704),(1667,108312298430598),(1669,9076653869361651949734),(1670,468429893160902701),(1671,4685936917166730846270),(1672,31131795439656287464644612),(1673,436884902143983641),(1674,38387232159441056772317225),(1676,161082346160172),(1677,3837251556495415607321),(1678,3136189716049170702342),(1679,38387232159450402621153321),(1680,9076770979996205637767),(1681,1035941177416278183),(1682,8523710524),(1683,4685968444013389815863),(1684,2109625644049131880372248789434372),(1685,38387490413872932851236908),(1686,4058752127208505663561),(1687,463922444504735795),(1688,7969952807728964673689),(1689,454896551270432809),(1690,17531453764976303054987285),(1691,222852783928994738480156295172),(1693,572024229798355023),(1694,30226244885681618611650564),(1695,3726625148993857298457),(1696,572013783632502857),(1699,382838957232390169),(1701,4464575992130506661895),(1702,69826370871355),(1704,3837283095438514528281),(1705,7248240693),(1706,1107989974220185769),(1707,108307734503444),(1708,436884902144024601),(1710,30829748429675369062522886),(1711,1819524072808636460),(1712,972894627433619589),(1713,67076987822125),(1714,1040455223880638677),(1715,554003234286264358),(1717,31435871762645741338026025),(1718,8596975459853730431112),(1720,19647332235249081842475045),(1721,468430992672546863),(1722,7969952807728494739589),(1723,7969952812678377611417),(1728,122103906101030099490308114),(1729,14610258207224705490976),(1732,53882177339442),(1733,9076667380160534036652),(1734,69825297244231),(1735,69824827506767),(1736,14905252968024146075666),(1740,4685900884521286574101),(1742,468400752277233669),(1744,3763586205431351590988),(1745,1148518522441482393),(1746,123705259704344),(1748,1787958740490797062),(1751,7248289851),(1752,292763115857453076),(1753,1148522370866495654),(1754,4021858607171692167176),(1756,26575806542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3c270876b035d 0x1e9c6cc87a700ae 0x2a0c397894f183e 0x31dc46641af83aa) (w 0x21a2466c8371072 0x25cc1f18aab983e 0x138c3a78775119a 0x1e9c02b84c7035e)) (q (w 0x1cbc4a78c1f09ee 0x6be47f81d51506 0x272404381e90f39 0xf8c50188511042) (w 0x167c61a88c08f3b 0x18d42e285c90c56 0x6f4448835f0dca 0x4ec0bc879d0d56))) (q (q (w 0xb1439780171812 0x48c2da8b9b143e 0x158c41384f7023e 0x11541ea80570d9e) (w 0x15d423287b90ee6 0x131c06a84e30aee 0x1ba457c45b58f4e 0x169441c85d90bba)) (q (w 0x1aac0de85c70b3e 0xf8c41788370c56 0x13dc0948727143e 0x11542da8125024e) (w 0x35427183d508ca 0x7544d984c7035e 0x6be3d385770aea 0x16d6450857d1135)))) (q (q (q (w 0x304095800101e5 0x1d3c3a687430ac6 0x3ce3d381af0262 0x253c46e857d1181) (w 0x3a2e4c749065a 0x15f443046e980fa 0xf6c55582928afb 0x32743ed8861065a)) (q (w 0x3cc27185630e92 0x1b1426384f309be 0x75419687a70ae2 0xd421e40f3835e) (w 0x1f6c43042938816 0x2aaa3a6c32d10ce 0x20fa3b9c85d07b6 0x8c4430479d8ac6))) (q (q (w 0x41c3ce482190ce 0x3ce0d780f3119b 0x3b43a4857d1939 0xcb436284f309be) (w 0x37606e8cae92e7 0x131c50f801309c6 0x236a4e4c129024e 0x21823edc8bf0fb6)) (q (w 0x6f453285c70c56 0x3723edc7db0d56 0x1f6a06ec12912e6 0x119422a872707c6) (w 0x131c06e84e307aa 0x49c0ea832d0ae2 0x3cc27b89c90252 0x1e9c2ba8577035e))))) (q (q (q (q (w 0x1f6e1ea882081bb 0x272406e80d509c6 0x15dc0d780f309ee 0x1e9c26385710aea) (w 0x1d1c6dc40dd83aa 0x131c27c803b0256 0x6be138864c81e7 0x131c66f80c101e5)) (q (w 0x208606e81310f4e 0x131c367854f13f1 0x20843b984e292e7 0x1dce46681d5098e) (w 0x16d42e4840f01e5 0xec38d80ed0e92 0xcb409884c709f2 0x3743b981d50182))) (q (q (w 0x5ac6d48d8281db 0x304076859118ca 0xec36284f309be 0x4c406e84c709f2) (w 0xf22076c1d5065a 0x192451c8ad11a1a 0x29da1e4c5a10dea 0xf241cb86eb03ba)) (q (w 0x2a1406385a10d02 0x33e42a584650256 0x360c23b87470ede 0x152c632816b0b36) (w 0x138c232874d0b22 0x1b1427984df01da 0x13e401d8b1500ae 0x1e9c4d980dd098e)))) (q (q (q (w 0x1dcc0ea832d0262 0x138c2ab87da81db 0x7543b980ed01aa 0x1dc422a40ed898e) (w 0x3042af80f30a9e 0x253a079c4c709c6 0x4ae41588390e5e 0x1e9c2638cdf01e5)) (q (w 0x16b43e58c6881e7 0xf741ed83d71736 0x102409580f3023e 0x13e401d8b1503aa) (w 0x1e9c4d980dd098e 0x31c3f040ed81da 0x153c67c85d10d02 0x1b3c5aa855f08fe))) (q (q (w 0x1e9c26384f90076 0x3740ef80dd01da 0x138a06ec85b1366 0x37426382931a3a) (w 0xb4c27140ed8262 0x3ce06e82d1098e 0xc842be40ed81da 0x138c06a80ef0e92)) (q (w 0x3b42b880dd098e 0x1e9c2b888670f4e 0x4ae12482da81db 0xf120eacd5f1515) (w 0x3ca0eec6f119ca 0x15c42c885d01da 0x3ce56383c481db 0xf6c1eb82bd12e5)))))) (q (q (q (q (q (w 0x92400e86e08527 0xf261b586e505c2 0x1d3c3b584e10af6 0x37407687a70d9e) (w 0x1e9c2b8886700ae 0x37c0788c9881db 0xf241ce43d789c6 0x1ee43b2879b0aa2)) (q (w 0x13842a78db90f22 0xf5c13886cf0abe 0x13e401d8b5508fe 0x1e9c02b88f1098e) (w 0xa4a076c0ed01ba 0x337c2af83d70a9e 0xec06e87a7098e 0x10e2149c4c709f2))) (q (q (w 0x287c22a83c988c6 0x13dc00981270e4e 0x15d407684c70252 0x3102009c7a70aee) (w 0x4a42bb83d719ba 0x3b426380dd0f4e 0x1d2439a886087af 0x1644231c0d501de)) (q (w 0x119400e89ac8a97 0x49c2a584e305be 0xae42ba85770026 0x3743d384c70252) (w 0x118c271401381da 0xe6c1d144638b22 0x91439389e50ef6 0xb7c1a3c347003a)))) (q (q (q (w 0x118c27084651882 0x4c4e881270526 0x131c09482b90262 0x23fc07680dd0f4e) (w 0x4941eb401381da 0x11941a343d781da 0xae427182df05ba 0x1d241998c64868f)) (q (w 0x9040564333915e 0x91c16d40ad8496 0x166c3bd8181015a 0x11dc243839b0732) (w 0xae42aa8c7d0746 0x1cfa056c75b13a2 0x1cac03680ad0666 0x3c40ff89e50e2a))) (q (q (w 0xa4c1a380d501de 0x4944e881df024e 0x13cc26f801307ae 0x4a416880570d8a) (w 0x3b406e87a7098e 0x21b2009c05710b2 0x14a40a340578e1a 0x362c538406d831a)) (q (w 0x1e82056c2c5143a 0x336206ec01300ae 0x8a2076c62f0542 0x19542f540ef99e6) (w 0x91e38687a083bf 0x213a125ca050b85 0x285c17642938ac6 0x1acc5f54107820e))))) (q (q (q (q (w 0x170c0178a048667 0x1a4c17983478b8e 0xb1c49c43a38d1e 0xf5e50b82f105da) (w 0x1bc2231c57111e1 0xfb42e2448784da 0x29841a3454b8c7a 0xb5c2dc45519772)) (q (w 0x125440380ee8aab 0x302440682cb120a 0xe5c07940ef83d6 0x113c245843281e7) (w 0x19142c6457d8896 0x16d600e89748b5b 0x1726341868f0b8d 0x4ea370ca37001d))) (q (q (w 0x153c3a546eb809a 0x18a4524472b8abe 0x1cd61af8aa08e5f 0x6c22d6c4030b59) (w 0x123c22e473f9a32 0x8b61c7822c891f 0x8ea3a6c0591735 0x54170474f83be)) (q (w 0xcde19b88268eb7 0x2e423b5c70d10cd 0x68c2e5476f9666 0x1dce144820e8b97) (w 0xa023d3c4a914d5 0x5ec62747cb984e 0xdce1b988028fb7 0x3a3f0c6530b19)))) (q (q (q (w 0x70c2e34807884a 0x181442c480d87ea 0x354481482190d2 0x240e20e858c919b) (w 0x154249cc12510b9 0x1f822a8c327037a 0x1b0466547e1883a 0x25ce3298bae929f)) (q (w 0x2c024d6c4af08b9 0xe5467e49b38bf6 0x1bbc1c88a389393 0x2b5c11d49d18de6) (w 0x8ec1a28ace93f3 0x280e3068b92868b 0x1dbe34a86cd0edd 0x28ba502c7b91abd))) (q (q (w 0xaec3a54a4982fa 0x29ae32e8a3e94c3 0x1372541c19f05b5 0x272c1ae80d10a8e) (w 0x1bc00740d18596 0x2a1635f8b188a8f 0x339a2f1c50d0bc5 0x56449a4aa1858a)) (q (w 0x152e311854a926b 0x323a3f0c6170fc1 0x17ec4e24aab8642 0x2abe2868d04938b) (w 0x2b5a406c6ab1019 0x185c4b94abd8d82 0x2b462ff8cfe92e7 0x242256bc6bd19d1))))))) (q (q (q (q (q (q (w 0x1ab464a49098d7e 0x16ae34985aa95bb 0xe8a3e3c3170f8d 0x1aac2a843a38d06) (w 0x28360ed8a0c8aa3 0x782077c61901dd 0x17e464541e18816 0x2b9e03b844c8817)) (q (w 0x2dda576c1a305bd 0x1ec0a24aef82ee 0x2be62a2816295ef 0x1c6c01c84110bc1) (w 0x178641080128823 0x17c443f85f71101 0x220c2ff88e88e37 0x2c064b9845c9103))) (q (q (w 0x2c0e347869d0619 0x2c6647285f711d1 0x1bd2497c92f11b9 0x1a743228313071a) (w 0x26fc20185ef0b1a 0x13e2599c5710d82 0x17dc4284b3d8b9e 0x180c2fb88c0970f)) (q (w 0x22fc2fe88e29713 0xaf416f4b939712 0xb840d687fc975f 0x357c1e3433f867e) (w 0x1e8e20187a29773 0x28b45f1c02d09d1 0xe345054beb87f6 0xc4a505c3c705ba)))) (q (q (q (w 0x18444ce4bef856e 0x18440946118b4a 0x8ea030c13b10b2 0x1b0462e4c0384ee) (w 0x24141894c0783d6 0x23cc377838d0c8a 0x1b042b88b330cee 0x302623583fe9667)) (q (w 0x305e0f586191665 0xf32613c2bb05b9 0x30b61b382e1047e 0x211a620c61b1455) (w 0x146c5ed41938326 0x311e1fb845c97b7 0x30c2627c17d078d 0x1e941f44c318e32))) (q (q (w 0x31160cf8c448f4b 0xf341e38391159d 0xac01280b498b7 0x1cec07a4c5d87fe) (w 0x6416d4c658e2a 0x73c4e14c6798ca 0x290c27c4c698736 0x24de19089369487)) (q (w 0x290e4798a430de9 0xb82247c46b091d 0x34ca1c5c7e90716 0xaf45724c818572) (w 0x31fc4344ae585c2 0x323e33d84f89917 0x325640984a910c1 0x26fa50cc2351431))))) (q (q (q (q (w 0x7345404c978cfe 0x98456d4c998616 0x1f9e1ea87e69937 0x23f264ec1d71501) (w 0xf7c2dc48fd821e 0x23b264fc607034e 0x13144764ca18996 0x325664a859a9947)) (q (w 0x32be42981711071 0x20fa658c28b0795 0x148c5734cbd82ee 0x332e2d08b0495cf) (w 0x3192658c3971961 0x148c2734cd5824e 0x2b943f44cd987e2 0x2e6a572c1a51a66))) (q (q (w 0x1740704cdd80ba 0x338602e898681c3 0x31ae2b88c6b0b35 0xdb61b682910799) (w 0x23cc0d7c1af0ddd 0xec67c48f38cee 0x19ec36f4ce789f2 0x33a647684090dbf)) (q (w 0x2182675c1f31665 0x56c4be4cf38c12 0x319c4be415d82ba 0x1e441368b6898cf) (w 0xfa25b4c40b1502 0x33d621f8439002e 0x338e67a87a919c5 0x1a439681270e31)))) (q (q (q (w 0x4a421c843f002e 0x35c39340698812 0xfc4224472d81ce 0x261c3914cf98c56) (w 0x34062fb886899ff 0x2292682c1251109 0x17f44304d09824a 0x22c430188a89a1b)) (q (w 0x22cc2fe88a89a2f 0x3476269845c9a33 0x34e647485fd1189 0x350e41c85fd105d) (w 0x1a3c58182110625 0x1d6c09d4d458d3a 0x28462048a108eb7 0x2eda6a4cb9b0f5d))) (q (q (w 0x10c2224d4f821a 0x1041894d5b889e 0xe3c035877a9ad3 0x2cae02f8b2a9adf) (w 0x34a26bcc01b0879 0x12fa694c409023e 0xe5c1e244bf8322 0xc5c3608d0a9af7)) (q (w 0x3046324d0b83d6 0x241413d82249afb 0x3c4ff823b14ba 0x9ee34982c9058e) (w 0xa62482c3951a1d 0x5fc4084ad995b2 0x348c184481182ee 0x35fe03f8d749a1f)))))) (q (q (q (q (q (w 0x17626c1c11714e5 0x13645be4d858bfe 0x2a263298a8896fb 0x115c25c865f04b1) (w 0x18fc0e2465f846a 0x362e00a82089b0f 0x31926c9c63516e1 0x27945098db90aa6)) (q (w 0x13a46a784e69b2b 0x2d9c23c8c8e9a9f 0x323e0bf859a96cf 0x29da6cbc0e7153d) (w 0x1240fa4a7783b6 0x4ea6ccc5eb0bd2 0x106421f4d9b81d6 0x367e0bc88128833))) (q (q (w 0x13ea6d3c0490625 0x28840074da98836 0x277c130820e9b57 0x11726d6c1a500ce) (w 0x36a2236c48b08da 0x11726d4c5810a1e 0x15042c54a6794ce 0x243a2a0c4fd0a02)) (q (w 0x16b427c490f86ee 0xdbc1e645ad96aa 0x36ee0be8db78522 0x36f61b78363197d) (w 0x9dc16589430769 0x17a213bc309061e 0x250e35985a50c1e 0x2184042c0851025)))) (q (q (q (w 0x1242f24dbf829a 0xdd45414dc1944a 0x335666a8c1a9507 0x370e0e18a651459) (w 0x2e8a6e2c54d08a9 0x34a5d1c6ad022a 0x171a6e3c4d9059a 0x364c2e24dc98c1e)) (q (w 0xb8416e819d0cf2 0x11ac6674d9386d6 0x2aac374446b88ae 0x24dc19081eb044e) (w 0x2aae1b582da8dd3 0x104a667c00710f5 0x90c1044b399672 0x23b20d0c1a11366))) (q (q (w 0x14d427c4b5d96ba 0x11941e44dcb8996 0x373623487d28793 0x14021acc3590af1) (w 0x134436185e31702 0x191c1ac4b818a1a 0x37c0788aa29b9f 0x11f43a54aa38572)) (q (w 0x1eae1cc87aa9ba3 0x2d8e2ed8b630bb1 0x39c06b81230e45 0x36407487229ba7) (w 0x375e35684e69bab 0x13ba6ecc61b0501 0x32326edc6ad129a 0x1acc6ec4c8d858a))))) (q (q (q (q (w 0x377629084e69bb3 0x13fa6efc51f09d1 0x43c5c54de18b02 0x1c6606b87189717) (w 0x2bf62d08d7315f9 0x1d2a48bc17f122d 0x34a26f1c5530aca 0x3102694c05f00aa)) (q (w 0x109c5444c418d66 0xc60188be29bcb 0x2ce05e84910165 0x2cc2248c62113ad) (w 0x19c20c4be380ce 0x2cfe3568b3e9bcf 0x93612682430799 0x25ea6f4c5a51015))) (q (q (w 0x135459f4deb863a 0x37b615c8aaa967f 0x16726f7c6091a35 0xd4c0b44df18a36) (w 0x11841f4416382c6 0x314618f8c5086a7 0x23926f9c57f17fd 0xf541708d930b62)) (q (w 0x23ac009896b0bea 0x37222d8c36b01d6 0x26326e4c6a30b4a 0xac4111498d8a32) (w 0x4246ef4327864e 0x90411f82e09bbf 0x33601680cc9beb 0x51a6fbc37116ed)))) (q (q (q (w 0x189c5fb4df9831a 0x157444584ea8c4f 0xfdc2744bf789be 0x37f608281449bf7) (w 0x31e25d0c19d1741 0x295c27c4c79885a 0xb3c0694a5796aa 0x379635f8de49bff)) (q (w 0x2792700c63d086d 0xffa701c05f00aa 0x37042174e058d52 0x134427d4e07944a) (w 0x13aa704c6b50a16 0x303a705c4e91c0a 0x2742394c0f88ae 0x18346f2409d87de))) (q (q (w 0x6be0d786f287df 0x1284377847f0871 0x5f41e6447f8ae6 0x2ed62168bb49bcb) (w 0xc3a706c17d16ed 0x33e2707c6c3059a 0x3582708c079083e 0x4244b6410d821a)) (q (w 0x358635f84fe92db 0x1522709cd730de1 0xf2a683c4e71a0e 0x2c0ab4e158482) (w 0x37763528ddc82af 0x1c620c8c1910b39 0x11dc5b3471981ce 0xd441288c0288ef)))))))) (q (q (q (q (q (q (q (w 0x1a1c3418ac296cf 0x39c00a89469807 0x1b7c27c4e17930e 0x10bc249871e8dbf) (w 0x1b042128c4a8e3f 0x8ec26d899e9c33 0xa14189499f88ba 0x386e36081ef147e)) (q (w 0x125422e8a87085d 0x3435585a51016 0xbc2405c4db09b2 0xd461628351060e) (w 0x170c2378b0107f9 0x34453c82e90b8e 0x2c35585a50d82 0x136c26c84d50d2e))) (q (q (w 0xd4440585ea8017 0x169436080cf0016 0x11bc580400b8d56 0xbac1a385c70b86) (w 0xd5c394810314f2 0x2c35083350db6 0x1aac16285a50d82 0x7bc5c7823a8017)) (q (w 0x33e00586ab0b4a 0xc3c11d82eb1839 0x2c35582c51c36 0x34636085a5019e) (w 0x7042e1825b05e9 0x3443a7825b8d56 0x1694360800b019e 0x13741aa400b858a)))) (q (q (q (w 0x18fc22d82f50476 0x20342e1842f068e 0x3c35580090386 0x17ac2f48a3f03e6) (w 0x2c16285a50d82 0xd1c70c800e819f 0x70412d85c7005e 0x2c35582c50b4a)) (q (w 0xff433085c0805f 0xd5c35084dd08b2 0x1b0470c81f30626 0x2c35582c50b4a) (w 0x8ec005800f019e 0x70c60940d1805e 0x33c35585a501a2 0x2e3a067c2c51c36))) (q (q (w 0x275c22e40d18d56 0xd5c35084d3188e 0x1aac16285e70626 0x169455e80d10476) (w 0x96e32986c1019e 0x3a1a8c1c3001d 0x7cc1aac351145a 0x2c12d85ef06af)) (q (w 0x96e36080cf0b4a 0x2c2d283570bd5 0x33e12d86c1019e 0x96e2d2800b06a9) (w 0xd5603386090879 0xd5e360842d1895 0x116600783f9166d 0x27bc22c83510b8d))))) (q (q (q (q (w 0x17a40f7802f0476 0x1aac16286c10bde 0x33c1ab825b0016 0x27bc4fc43518b4a) (w 0x70c2e383f908ba 0xb14360802f001e 0xd5c12d800b0d56 0x33c1a884270b4a)) (q (w 0x7041d5400b8c1a 0xbe35583a7131e 0xb1450e895514e1 0x1aa462385c0819f) (w 0x1d7c2b1818284b7 0x60e3a58455049a 0x173c41c81eb0b59 0x131c2fa84f916aa))) (q (q (w 0x90c1e243518026 0x2a2c24186f28757 0xeac31d87f30f1a 0x157c2a7836b0d9e) (w 0x269a1d5c36b1a4a 0x1bc413384830a6a 0x2dc423483c50de6 0x25721fcc36b0d9e)) (q (w 0x1a6c5bc44278596 0x199c04580211722 0x185c222844b0982 0x148c6bf408b8a42) (w 0x38409189e488b3 0x203c50085ea89b7 0x6f41a383a31762 0x186419685a50d56)))) (q (q (q (w 0x77423489a4868f 0x120c29a86cf0dca 0x2e921d1ca8b11e2 0x2e8c42d44dd8d52) (w 0x166c2a68cc68b9f 0x1c42c45e7998a 0x339455b89f48e53 0x1d7e1e48a388e9f)) (q (w 0xdbc1e282430dc9 0xafc67d86f69017 0x23c42ba875f09ea 0x132c3af44f58812) (w 0x13d41cc86ed11da 0xf7c21c44f58812 0x10e63dc847b0c76 0x10e423d841713c9))) (q (q (w 0x13e426584cd0e96 0x1dec65f87fb16aa 0x2d5220bc77f0f02 0x7d221cc8f104e2) (w 0x1274360804504fe 0x2632022c5e90b1a 0x1ab44a544cd8d6a 0x203e35688fc8ebf)) (q (w 0x370a47ec6a919b1 0x146c493494b822e 0x25763068a88924f 0x189a248c6a30921) (w 0x147c4b646278a42 0xbe1d4802e92db 0x11aa1d4c6011421 0x17ec0d0446b88de)))))) (q (q (q (q (q (w 0x263618f8c728343 0x2eba4d2c60117c5 0x1aa46a749d781ae 0x27e6360830e93eb) (w 0x29a500c0671a51 0x2d605e80b504f2 0x229213ccd0110d5 0x364a508c89b0bfa)) (q (w 0x17d40758a3f9aae 0x17d451f4a798026 0x2840b14a3f8026 0x182c3b887f08143) (w 0x173421a85a903f6 0x27fc19347718026 0x169406881bd06f6 0xf543b8896a864f))) (q (q (w 0xcb46d2437b8e62 0xf545ec82f28ee3 0xbd41af8d2493ff 0x27fc3b8896b01aa) (w 0xf5413d863506f6 0x1cc4068880d1406 0x4c2fa86ab037a 0x7fc4b5427b8b4a)) (q (w 0xdee415882903ff 0x100c27c85771b71 0x2f0a3b8c4c70e82 0x1dc441588290d9e) (w 0x15dc3c849ff898e 0xd442af8533150f 0x1ba461b841d08ba 0x1fb43e687e313fe)))) (q (q (q (w 0x17342d481fb0c16 0x4c2fa843504f6 0x7fc4534a898a96 0x1ba41ea8707112e) (w 0x1fc45448da50462 0x17342d481fb0c16 0x4c2fa843504f6 0x229c6f688b683ff)) (q (w 0x1c4449b8771112e 0xd442af8a868463 0x3a374c83d13fe 0x38644ff47718fde) (w 0x17d43b8883d001e 0x15d41a847718026 0x8c441e86e913fe 0x6740df87070ee2))) (q (q (w 0x1f343f185a503fe 0x4c0fd860b0fda 0x9ec2e685a9086a 0x8c609288a683ff) (w 0xd460ff81eb1271 0x131c6dc85770b59 0x25a2374c0130bea 0x1ba23b8c3a7063a)) (q (w 0x16a40fd860b0fc6 0x1ba62e684350026 0x22dc11d82cb0ee1 0x225c11885b1157a) (w 0x6e438383510dd2 0x169400985f50d8a 0x88a1a8c1ff04f6 0x16c445b82b1063a))))) (q (q (q (q (w 0x1ba654b81eb112e 0x1b1437487070461 0x7fc13d80130bea 0x1c4444c435186a2) (w 0x7fc13d8d0514f2 0x1a020ffc1ff024a 0x1b3c545838d17de 0x3334322827b898e)) (q (w 0x7fc0f586e98d82 0x182c3f687cd06a2 0x16a421a801303f6 0x157c6d041ff8b9a) (w 0x13e42bb8cbb04f6 0x17342d4827b898e 0x17ac3228de90806 0x1b0400985f50b4a))) (q (q (w 0x20a457f89b886a3 0xb4c4b58a3f10e2 0x16440b587490326 0x254454541938b52) (w 0x1a0410382b719ca 0x1ffc00e80170c16 0x1e444dc87eb0f86 0x131c009878d1426)) (q (w 0x60a169c6cf0abe 0x2b3c1cb8207009e 0xb5c41683ab1a4a 0x3ac15d8c3d05aa) (w 0x13e3dc84550b22 0x1df46c08ce51a99 0x1a04061804f110e 0x1f0c3ff896b0c16)))) (q (q (q (w 0x1e443dc82d30fd6 0xd0c3c687931426 0x1c440c9859d0a4e 0x15a42ba85770ac6) (w 0x734367855f14ae 0xbe400586c106a2 0x4c2fa84c70d8a 0x17342d484bd086a)) (q (w 0xdea027c1ff0b4a 0x167429385af024a 0x339c22a85690326 0x7fc2e684bd086a) (w 0x153c4b5804f0abe 0x339a0c1c4c70ac6 0x131c6c785cd0a9e 0x17246c384368327))) (q (q (w 0x90410342d38d06 0xd2412f81cd0f02 0x19846928d990bd6 0x357c44c42078c6a) (w 0x9643228a8b05fa 0x81c2e281c5047a 0x5c305868105a6 0x1fac3e18011003a)) (q (w 0x115450987b91372 0xf540c985750f1a 0x10d400985f50306 0x16942e685a9097a) (w 0x13c367855f03fe 0x60e38884c71b1e 0x3802022c41d0089 0x26e44b5419387da))))))) (q (q (q (q (q (q (w 0x772061c0030186 0x30c3be8d910692 0x1ee43e187ff0d02 0x77650987930f22) (w 0x14cc2e688ff1132 0x10d4367855f1b1e 0x1d242ce4207898e 0x1c4410382d38a4e)) (q (w 0x14cc2b18ce70ad2 0x173425e84350b22 0x81e2638d8f0abe 0x112169c59105a5) (w 0x339c2b4845d0ca6 0x12f421a80130bea 0x131c6c7855f0b9a 0x1aac0c982070a9e))) (q (q (w 0x16a4027818305a2 0x3062022c1ff0b4a 0x1c1c437404f859a 0x20f2022c0450307) (w 0x17fc43541ff8462 0x22cc2ff8874840f 0xb4e2b182d285ab 0x1e3451c8dbd1921)) (q (w 0x7563dc81d50c92 0x6f460f88cd0b89 0xd7c31a8d2485fb 0x2d5217ec89105fa) (w 0x1c1c0ff4349967a 0xd461b78cb283ff 0x2d041ca880b03a9 0x20ac41c8711105a)))) (q (q (q (w 0x153c2af8d8f1272 0x16a426381ff0d9e 0x11443541ff808a 0x224450b893e86f7) (w 0x16be36285b1112e 0xa840f183171765 0x22dc2d885af112e 0x1c1c3888883107a)) (q (w 0x17d4362837b0bfe 0x216a2d7c1ff0026 0x17d40ff82fd14f2 0x217c00984c70b5e) (w 0x2aac33e84108b93 0x1bb407880df0492 0x7541d58a3f16e2 0xd242e4882d1052))) (q (q (w 0x153c2af8d8f05f2 0x17d40ff82fd0b52 0x16bc36784c70026 0x22cc53c889283ab) (w 0x131c17e81d51072 0x7fc02280130bea 0x29e40ee41d58b5e 0x157c2d4854f1072)) (q (w 0x7762638d8f0d9e 0xb540ee85ff10b1 0xbe4022801303aa 0x1c4421a85af03fe) (w 0x1d04383888083ab 0x131c27c83490806 0x11600981d5008a 0x15a40ea84bd05a5))))) (q (q (q (q (w 0x21a4022c37b008a 0x756009886b0bee 0x100c27c856905a5 0x209c25e84c70e82) (w 0x77402285e083bb 0x2dc41b1878e83bb 0x36020ffc6cf1a4a 0x18ec12182491a8e)) (q (w 0x1a0406181ff0dc6 0x1e343dc87c30fe6 0x157c45881251b72 0x131c2a78d8f0d9e) (w 0x29fc1f1896a8187 0x157c22a81231736 0x774263854f1b1e 0x11421a87110186))) (q (q (w 0x1160ee81d50b9a 0x1a544ed82750bd5 0x1140c140c38d72 0x21242fe8852808b) (w 0x7766d0868083ab 0x1aac39881bd0495 0x30f44b541ff8b4a 0x1ba444d8455143e)) (q (w 0x16b42af8d8f0aea 0x19f400985f5098e 0x92e0f68033057a 0xc8445b85b11079) (w 0x13cc45380ef063a 0x100c322827a81df 0x173461b8ccd0d82 0x15d43dc427b8b52)))) (q (q (q (w 0x1f3c66f85ad05a7 0x226c367855f0d02 0x1b14077824b04f6 0x173400985f5098e) (w 0xb4a077c1ed0b52 0x1a043e785ad1b1e 0x17d426386cf0abe 0x7b42d485cd0026)) (q (w 0x11438380ef0572 0x7fc42d870710de 0x11400985f509be 0x33cc00940ef8012) (w 0x3be0778859008a 0x92e44d800b1111 0x1824439800b10e1 0xf0c0d7427b8496))) (q (q (w 0x3bc54a42d39012 0x4a077c0450026 0x365216ac045152a 0x287a06fc0f101be) (w 0x25ac2a781dd018e 0x4c301855f098e 0x13cc603885c818f 0x3bc02280130bea)) (q (w 0x182442c82d50b4a 0x11443081290026 0xbf638888a883bb 0x49453f824b147e) (w 0x153c6c7855f08aa 0xb5438384c7118a 0x31a125c04503ba 0x31e2638d8f0d9e)))))) (q (q (q (q (q (w 0x17340638a7f05a5 0x1b3c2af84c71b1e 0x8c21a4c24b03ba 0x18241a48883180e) (w 0x4c2fa84f30496 0x16940778707008a 0x198c115424b85aa 0x7fc1a385c3004a)) (q (w 0x16943558731037a 0x31c06f885a868f 0x131c6c7832d0693 0xd1c1a4437b8abe) (w 0x17342fa84df06f6 0x157c2638d8f0026 0x1c9c00881fe86f7 0xb4c1fc81271052))) (q (q (w 0x137c1bd882d072a 0x363c2e680130bea 0x2164367855f098e 0xd1a0ffc0130c12) (w 0x301c41588851276 0x7fc06380df04f6 0x17342fa84df09e6 0x363c00986090b4a)) (q (w 0xd22063c55f098e 0x363c2e685f5064e 0x4c063855f098e 0x3bc16a81dd0496) (w 0x182442c8183008a 0x31e02288610026 0x21aa06fc6d305a5 0x218400985fd018e)))) (q (q (q (w 0x9244db4045808a 0x2a9a063c3751a4a 0x15cc5a384551c06 0x17c02a8aa881df) (w 0x8fc2db41dd954e 0xc541d3830a83ff 0x22ac02288ac8497 0x2bd4104427b916a)) (q (w 0x1174215895c85a7 0xb5635985a50922 0xcca193c10117bd 0x11f46c64347865e) (w 0x11ec23c8b548693 0x258c1cf823a86f7 0xe7e18682cb1606 0x9a613482710bbd))) (q (q (w 0xd4e21f83530879 0x37f21d5c60719ed 0x145c15643c380fe 0xf8e5b28d6e855b) (w 0x2eaa208c31b0d95 0x1a24629447989a6 0x11f628b8c0088f7 0x1d3a248c2c512f1)) (q (w 0x1b3c54583630f06 0x38344c98241072a 0x17dc58545ad82fa 0xa0630a82808b5f) (w 0x5322d8ccdd0275 0x15c421c45c98212 0x182e20289ea8bc3 0x318a152c2af0549))))) (q (q (q (q (w 0x156c3dc42af8d46 0x7760ee84548cc7 0x280a34ac24d1a49 0x182455646d38d52) (w 0x1bb604c8a228dd3 0x1a5c2628b7b0e05 0x8ec4ed89ca8e07 0x1906320825a8e63)) (q (w 0x11523a0c10515ed 0x99c2ef474f88ee 0x177e13483cb04c2 0x21e260808719f1) (w 0x3452390c3930e41 0x7e23b8c5ff166a 0x1b6c1ae477d8082 0xb4e0e782d28db7))) (q (q (w 0x11723c7c98f10b5 0x2ac23c9cdf31bc2 0x183406847cf803e 0xe641a747e38b4a) (w 0x33a3f5c6d5057e 0x1a2634486910632 0x5140a380830675 0x1fbe0948cd48fdb)) (q (w 0x216a3f8cd71136d 0xc64605482992ae 0x2ea40074871858a 0x34cc5b948738bda) (w 0x9f40fc48759506 0x251c09a820a9103 0xe6408e81210b96 0x9ca441c1d71386)))) (q (q (q (w 0x9ac32481db141a 0x385c54f48858736 0x76c55b8272910f 0x9ae1cd826b0c92) (w 0x1b5c2c289771249 0x1b8c3f384e884e7 0x111620f84448fcf 0x1242444c31510b5)) (q (w 0xddc6924315862a 0x225e1bb883e9127 0x233a466c04510c5 0x212a46cc8d9008a) (w 0xc22425c84d008a 0x35403048ff8082 0x190e11a864280c3 0x2b8a49bcdf308b9))) (q (q (w 0x1b0c2878a211be6 0x254628d826e927f 0x2c724abcb2f10b5 0x1e6c1ce49638d52) (w 0x25a612482e0873b 0x218a4b5c3751a4a 0x2c4c4394977965e 0x21ce35684d10a12)) (q (w 0x155c2ae8977107d 0x155c4ec497790b6 0x1c444bb886692f3 0x263e3f0845c92ef) (w 0xe724c9c55b1a55 0x26e6478839d8eee 0x316a4e5c0e71a6d 0x2aaa39cccb10e72))))))))) (q (q (q (q (q (q (q (q (w 0x674005885b056e 0xc341c68d5893d7 0x198436485c313d6 0x16945c886a30d66) (w 0x1b26005885b0c1e 0x155c4318525104d 0x19c5a946c98d92 0xfc412d88bb09a6)) (q (w 0x96e0be88c710f6 0x2e9c27f85430db9 0xd5c05582cd09b2 0x155c4378c5904b6) (w 0x170c4f88237104e 0xabc5fe866113ce 0x1acc4f186530d92 0x2e44322800b0d46))) (q (q (w 0x1cc211bc60f0b4a 0x8dc42e425b94d6 0x117211bc70f10be 0xabe4ed86d70c82) (w 0x1daa2a1c67916e1 0x3543f34237846e 0xdbc3c046418fbe 0x150e2a182dc8d47)) (q (w 0x29321c5c1a50715 0x1c42d46c9875e 0x1cc634d89228dbb 0xcfa3efc32310b1) (w 0x1f9e1b583c7072e 0x35c3918d5f1ab1 0x5f409187e701ce 0x190c33947e79ac6)))) (q (q (q (w 0x277c01c8c308c87 0x35c07380670c0e 0x69403389e38276 0x28a4202841693cf) (w 0x30467f8738882f 0x216c0be81231492 0x6944f149eb80ce 0x216c434806702fa)) (q (w 0x281c11b85cd000e 0x218441388590ed6 0x2194518886293c7 0x91c42e86150646) (w 0xc94630886293e3 0x217412389f113c6 0x1b3c3f3887e93c7 0x217460b876a8fcf))) (q (q (w 0x8dc4f587e713c6 0x1dac4f182d1140e 0x185460888268fcf 0x1dac17b87e710ba) (w 0x318417b47e790c2 0x216c42e831b0ed6 0x29b44a649eb8fce 0x27ac29782c5019e)) (q (w 0x216c353831b0d96 0x1acc4f184f30fce 0x21743b585910c2a 0x310417b47e78e1e) (w 0x1f9c42e876b0636 0x278e17b876a8637 0x278c4f5c29b10c9 0x33ac42e49f18fce))))) (q (q (q (q (w 0x27fe3b589f10c2a 0x27c442e86151665 0x97411d4a0d8ed6 0x32c1c3809f06ba) (w 0x2f54069409f8202 0x19c4335845d013e 0x27e26a84af0982 0x22c1f98bdf001d)) (q (w 0x28ac60889ff0646 0x2834171885d0d66 0x278c29086150ed6 0x11340268ac90fce) (w 0x724007876f013e 0xc1404583f307d6 0x28340f782e3060e 0x1c3c11b817d13fe))) (q (q (w 0x1484608831b140e 0x18544f18a2b0646 0x15c442e86b30fce 0x304441389f10ed6) (w 0x22e42e861513c6 0x22c04fc8430ed5 0x32e35384108117 0x22e382808b10dd)) (q (w 0x376402086670899 0x169404582f9146a 0x726353834681a7 0x33b427481170671) (w 0x5143a08546846f 0xb8e3528b5084bb 0x1e7a182c36b12f9 0x2f1c4164307871e)))) (q (q (q (w 0x1c14387886f0637 0xccc419851d106a 0x1a9430e808b1462 0x24b443143239062) (w 0x187435983370646 0x2a8a191c76b0aae 0x274c16f83338072 0x2d3a19bc2b9072a)) (q (w 0xd1e0458339978e 0xc0a1aec4cd104d 0x2422199c2b90666 0x1fc21c3c9d3039a) (w 0x134c275441186d6 0x151e1ca84108a3b 0x199e42d841110b1 0x281c0458395169d))) (q (q (w 0x1dbe4dd8b708ce3 0xd1e50383470ed5 0x1cc45e247e790ca 0x1cc604582f90a2a) (w 0x199c3f3861506b9 0x22c1918a070ce2 0x64c32a899e8647 0x376416484950fc6)) (q (w 0x22c17c86b3001e 0x186c2d2880d0d4e 0x64c21280d28327 0xd1c43d80071732) (w 0x216c30d81c90646 0x155c43c40d38ed6 0x13cc1918193800e 0x72404582f917e2)))))) (q (q (q (q (q (w 0x34e42d80d30ed6 0x31ea1aec12510c9 0x207c382886f072a 0x186c03983230116) (w 0x2434007842510fa 0xcac45785ed09a6 0x1acc353861b0d96 0xfac4c746678392)) (q (w 0x1acc2f7869b1bae 0x26b2338c61b0cce 0x19c4020844d12b2 0x2432333c6670c36) (w 0x199c6ec800f0d36 0x17b40e4808b05f2 0x8de1f982368ccf 0x17b400784250ccd))) (q (q (w 0x186c365832b046e 0xbe40e486b30d4e 0x123c2f446678116 0x13ac274869b09a6) (w 0xc8c1a38006891f 0x123c175861110b2 0x1acc35386cb0392 0x349c5a7448f8c36)) (q (w 0x1846045887b0bd3 0x22c30885e9000d 0x17a632281c90646 0x16342f481251159) (w 0x189c22680410e62 0x724191808b091e 0x1a9c30d86cb0656 0x17b400786670d66)))) (q (q (q (w 0x186c365832b046e 0xbe40e486b30d4e 0x17b411b88070116 0x1b2c19580d30e1a) (w 0x22c17c86b30c36 0x34e42d81c90d4e 0x33bc11bc12511a1 0x1a6c268842f092a)) (q (w 0xc8c045800f156a 0x1a6c140432b8bda 0x22c17c86b3156a 0x17b4007832b0392) (w 0xffc37e8c0e8503 0x10be0928cce8657 0x219c19181c90116 0xb8c195858c891f))) (q (q (w 0x123c2688e091a42 0x185414080090d66 0x13ac1758c128657 0x169435986a70d96) (w 0x194c62382d48bd3 0x13a41758dc885ab 0x17a426982d485d7 0xa0430a832b1286)) (q (w 0x292c62382ea8657 0x8de217823685d7 0x10b421584d305d6 0x22c0e4832b0502) (w 0x10b424742eb8646 0x17aa215c2810656 0x10ac2d2860f0bd2 0xa04195804905d6))))) (q (q (q (q (w 0x10b42c642818d66 0x45c0188c5285d7 0xdc44264031956a 0x1c34140432b915a) (w 0x21fa140c0d310b6 0x1bd2003c8db000e 0xe5408e896f01de 0x8dc42d40ef82fa)) (q (w 0x10ae2418358846f 0xf6c2b489f309f9 0x232443e88af1682 0x1ca40458323117a) (w 0x34c11b84f3000e 0xc8c387870d0502 0x216c382886f0392 0x3bc43140078116))) (q (q (w 0x117c43080ef90be 0x2e5450181c307fa 0x1c3c5cc86450cc2 0x1c14437808b0646) (w 0x1c38688670d4e 0x1e140885b01a6 0x34e003851110cd 0x1f9a0e4c1250645)) (q (w 0xcd436d40d381a6 0x285c11d84d3058e 0x2e643e5865505aa 0x142c66785a50fc6) (w 0xc8c04582f90d66 0x34c003885b0d4e 0x117c07742378c2a 0xfbc045870f08ba)))) (q (q (q (w 0x1a9c16389ef0c8a 0x4c41a382370a5e 0x10d42c880070646 0x195442d87e30476) (w 0x1acc2d280d31732 0xc8c069885b0326 0x2d3c21a8347046e 0x3c58f894881df)) (q (w 0x2d0c61480ed0086 0xcbc35986a703ce 0xe54191817d10b6 0x1c14437808b140e) (w 0xbaa076c0d301de 0x64e30e800f03da 0x3c0f686eb0451 0x3fc29781930cd2))) (q (q (w 0xf5c06a81150222 0x1c353813101da 0x216c19784350b22 0x1874503832302fa) (w 0xeca076c0d301de 0x1c3c04582f90e0a 0x157442640ed81da 0x2764285812501df)) (q (w 0x3b4003808b0aae 0x34a076c0d30646 0x1454463808b0672 0x244c00380ed1172) (w 0x1c36280ed0e1e 0x142c09288ba8327 0xc8c04581930a42 0x34c2ab800701da))))))) (q (q (q (q (q (q (w 0x34e02f8986800f 0xb9a076c70f1151 0xdac43182dd01aa 0x22c15c855710be) (w 0x21943b5870f000e 0x64e1b58b76800f 0x1b9211bc78d0f49 0x25f2095c3750256)) (q (w 0xa0615c8a831a6a 0x1e04581c9000d 0xb72045c32f10b5 0xdc415c8df702b6) (w 0xb561c787208393 0x216a175c3f30af9 0x311c27343238702 0x7041bf82ee865f))) (q (q (w 0xcd6084826e85df 0x63e0c782b517e5 0x51a19ccddb10b5 0x2fa21a3c1090a1a) (w 0x106c5fd43818c2e 0xf5e34a8d5e8767 0xff629183f113e9 0x2d2208ac11510b5)) (q (w 0xb2442d441b8ade 0x10be1928b7e8593 0x98c6168a6105b9 0x4aa247c3c7079a) (w 0x4c43145118cfe 0x5bc0718c2c8a5f 0x2dc411f87248afb 0x17a61b3824d079a)))) (q (q (q (w 0x216a2a8c6130aa1 0x6d442d43838706 0xcc6198885a836b 0x216a179c2f310b5) (w 0xbc442d43118622 0xdfe1bf885a85e3 0x216a087c10f10b5 0xbb442d42f585ea)) (q (w 0x466168811885db 0x216a088c11110b5 0x3ec42d40ff81fe 0x40e081885a81f7) (w 0x216a085c10b10b5 0xb443574117822e 0x1846356885a8c1f 0x216a30ac6ab10b5))) (q (q (w 0x6ec42d432d865a 0xc5e18b885a8377 0x216a18cc31910b5 0xb9442d42c5858a) (w 0xb1e163885a85cb 0x216a1bec37d10b5 0x70442d41bd837a 0x70e0e1885a8383)) (q (w 0xcf21a1c2d10685 0xb4419d433d85a2 0x71616881c48677 0x216a0e5c2d10395) (w 0x245442d42e985d2 0x187650b885a8c37 0x216a313c9bd10b5 0x297c42d465394aa))))) (q (q (q (q (w 0x198650e885a8cab 0x216a333c9a910b5 0x29ec42d466994e2 0x1a56539885a8ce3) (w 0x216a353ca6510b5 0x16ec42d46ab8f2e 0xf961f2885a8b77 0x216a356cacd10b5)) (q (w 0x243442d45ed8bda 0x1ace4a6885a8d5f 0x216a36dcb5710b5 0xa442d46eb9526) (w 0x1bf65ee885a8053 0x216a390cbab10b5 0x312442d47259216 0x1cc6605885a8e53))) (q (q (w 0x2eda1c2c2d10709 0x305442d479785a2 0x1f2e4a9885a8f4b 0x216a3f3cadd10b5) (w 0x329442d47f198ae 0x46e168811a900f 0x216a421ca7510b5 0x355442d48799542)) (q (w 0x21fe6d1885a90fb 0x216a056c0ad10b5 0x1c2c42d45ab8b56 0x231e495885a8e17) (w 0x216a484ca1510b5 0x1f1c42d48919122 0x15862b0885a8f8f 0x216a083c10710b5)))) (q (q (q (w 0x203442d490b9292 0x203e407885a901b 0x216a486cd0b10b5 0xf8442d49139296) (w 0x1336266885a87c3 0x58a48acb8b10b5 0x375c42d416385a2 0x24b6646885a9257)) (q (w 0x216a3ecc7d910b5 0x1d7c42d4943967e 0x2e005885a8ebf 0x216a017c02f10b5) (w 0xb4405040cf819e 0x346068885a8143 0x216a4a4cd8310b5 0x92c42d447988f2))) (q (q (w 0x1246248885a8497 0x216a23dc47b10b5 0x32c42d487190e2 0x21ce439885a8197) (w 0x1fb2344c68910b5 0x1f8c42d47ed85a2 0xc5618a885a8fc7 0x216a018c03110b5)) (q (w 0xbbc42d494b9566 0xb4616883fc85df 0x23c21fec55110b5 0x10ae36786f10856) (w 0x15461bd8349087d 0x3c607885b505c1 0xb821acc53506b1 0xe642e545b5833e)))))) (q (q (q (q (q (w 0x216e0738aec8b97 0x1b6636c82c70d41 0xbd2486c7c71219 0xcba4a6c2c706fa) (w 0xcbe28384d10d52 0x2c924a9c51f1bf1 0xd8c35149598d76 0x241e5d689068d47)) (q (w 0x27924c3c3190621 0x85c13b498f823e 0x19142278673043e 0x216437783eb0c62) (w 0x349431a838b08ba 0x1b0c367856906d6 0x36a4287886904f2 0x15fc2c184d10d86))) (q (q (w 0x217c6ee886d10de 0x160c21084b707d6 0x17b466b8a21127e 0x1c445ce84d10a1e) (w 0x11cc31a8542842f 0xdac06a800f004e 0x217c26883eb1256 0x85c25b89510e22)) (q (w 0x87e28784d11626 0x113c0cc866f016d 0x8e405384bd0b3a 0x1524010802702aa) (w 0x117434284e90afe 0x2eb46768ba907e6 0x1b0c6d4850f1626 0x87c10b871109a2)))) (q (q (q (w 0x143c2688b13001e 0x108c5cb4027842e 0x217444b897c82ab 0x55448389508333) (w 0x143c26889270d06 0x24ac013819882ab 0x143c1f584d101aa 0x1172013c15512a2)) (q (w 0x1a0c34685031a0e 0x55601384d10a1e 0x143c6f98ae30a01 0x143c2818a668333) (w 0x1a0c5d4800f0846 0x9c268850f0332 0x15fc0aa8bfe8333 0x143c006850308ba))) (q (q (w 0x1e4a0aac199004e 0x13440aa84eb0d06 0x373a013c50f004e 0x159454588f10aa6) (w 0x349429a8dcc82ab 0x7fe12181fe8333 0x349210bcc331515 0x67c1ba82090486)) (q (w 0x27946628a12843f 0xbca11cc0e70266 0x215213bc6830d26 0x67c6da43f39096) (w 0x18f431185c088e7 0x145c0a244b787da 0x11a431d454980ee 0x179a337cb710c77))))) (q (q (q (q (w 0x2c8c3a546859466 0x14e029820e8d1b 0x270a349c2d51029 0x532138c26d04e2) (w 0xb040964793927a 0x17fc57889950076 0x1dec446874703ae 0x69431d412d872a)) (q (w 0xb061178cd11aa6 0x2f8447b85231009 0xb4631182d08c77 0x18ac490846d0895) (w 0x1a6c29183f10d52 0x18ec5f088f709a6 0xb4647e86fd05a2 0x462236c66b0b89))) (q (q (w 0x13a434d84d517d6 0xb441f886a909ce 0x2f4422e41198c46 0x1e5c00784b700f2) (w 0x289c193869b09a6 0x188c1f886a909ce 0x12bc70841198232 0x135422e8797001e)) (q (w 0x111231dc62307e2 0x3a222c45d095e 0x1bf61f881191286 0x111622284b91ab5) (w 0x1e5e406869b0d5d 0x1e5c1f884450df9 0x24aa222c6230232 0xfc408c844509a6)))) (q (q (q (w 0x209c0bd88128233 0x317a222c4c105a2 0x111441384d300c2 0x12e422e82d10982) (w 0x19ac21b4061895e 0x264a21bc3f10d52 0x5ec06a882312d6 0x15c462c859b1986)) (q (w 0x25aa222ccd110ca 0x31644c98cc301aa 0x334422288331072 0xb44354866b0b82) (w 0x130424f85090c46 0x67408c843707e2 0x317a21bc061037a 0x394222cd9301aa))) (q (q (w 0x1840de83f10c46 0x1112030c43710de 0x184236443787e2 0x347443383f10c46) (w 0x46428d84b9095e 0x46428d886680c3 0x11b66b48448888b 0x12e631f81c10b89)) (q (w 0x8ec00781f103bd 0x19ae3478b1083e3 0x464284835d104d 0x134c31d435d85a2) (w 0x18ee384882c89a7 0x1c2437f83430619 0xd761ae885c8dfb 0x1bfe1db86570cd5)))))))) (q (q (q (q (q (q (q (w 0x171434e86fd04b1 0x1aa41d2863f0b82 0x148431182d107e2 0xd7435e80610232) (w 0x11b66d3846c874b 0x1e414380470891 0x71432c82a103c6 0x1a74165899d0476)) (q (w 0x18431183f108da 0xd741d289650d7a 0x8440668312850f 0x1af435481c5073e) (w 0xa1c1ae83a512ca 0xe7e37f84328423 0x112410c87090685 0x1a745818313073e))) (q (q (w 0xfc41438211133a 0x1484284862305a2 0x259435e80610232 0x1122108c35d074a) (w 0xb4010899d073e 0x188c1f882110012 0x259403081190a12 0x96a108c35d074a)) (q (w 0x1aa41d282110b4a 0x464272835d0c46 0x8662ae88248423 0x100c12dcc9705bd) (w 0x4ec10c428781de 0x1124043804d02ea 0x1841688101050e 0x67408c850901aa)))) (q (q (q (w 0x714222821110de 0xb41f885c10c7e 0x3c3548623133a 0x21e311899d005a) (w 0x96c21b8deb1159 0x7a403c84490806 0x21bc31f81c5010e 0x26742e0819d005a)) (q (w 0x18431183f10d52 0x139406a835d088a 0x21e08c85090422 0x3c236838d19e1) (w 0x18431180ef0202 0xb434e868f06ba 0x1424108844510de 0x86604383f10232))) (q (q (w 0xe3412c8d450389 0x15c437786f30c8a 0x188c16f86790432 0x21c06a835d00c2) (w 0x844437802d033a 0x264c62c402d888a 0x354c42b885312d6 0x44c10cc0ef0aba)) (q (w 0x33c445b411381aa 0x86212dc38d074e 0x96c236800f0202 0x18d431f81131b26) (w 0x1a742d2802d0b8a 0x35410880870d1e 0x464284862307e2 0xb61ae844500c2))))) (q (q (q (q (w 0x11544c982050f01 0x17fc2a6855b06ea 0x235443d8d531a4a 0x125456b886f137e) (w 0x8c2248403076e 0x18fc23a89730012 0x347426981bf0c6a 0x12dc3488697098a)) (q (w 0x330c62f899d0b82 0x188c1f886a9005a 0x111403081190a12 0x1914545402d86ba) (w 0x21bc2c4803f093a 0x107c1c689650892 0x135468e800f08da 0x317c25b880d0d22))) (q (q (w 0x18428d86a91986 0xb141f886230972 0x464284835d005a 0x2594678886e810f) (w 0xdbc5944101871a 0x211c2f085711a76 0x15742ad832b10a6 0x18d43678d250a9a)) (q (w 0x1a3c35e85c110de 0x44c23686b28227 0x12e403086a90202 0x2c16283f10c46) (w 0x111404381150a12 0x4641ae802d12ee 0x464290886d005b 0x16c4091872c80c3)))) (q (q (q (w 0x40628d84be810f 0x21da089c4bd1be1 0xf1a016c71b005a 0x12a4647411987ae) (w 0x90c3e8868c840b 0x3cc1e6855b0a9a 0x1b3c1b58b7102fa 0x32e35b80ca8423)) (q (w 0x309a01ec03d19a5 0x8fc4db421986c2 0x96e07583328487 0x359a143ce15078d) (w 0x2a2a130cac704c2 0xe44e1432b8c92 0x1ffc3278b628667 0x11fc50943438f62))) (q (q (w 0xe7e003886a86bb 0x29411d43a590da 0x1e1c0b98298814b 0x43c3448720876f) (w 0xe6c24389c287af 0x3384391873887e3 0x2b2c3d48cf48867 0x15dc24444379426)) (q (w 0x357a224c37b0c8e 0x180c417446d9ac6 0x143c25f4487906e 0x125644888588913) (w 0x1c5a24ec39507f1 0x155c44e44b7823a 0x1a8c5638ad48973 0x15343dc84550232)))))) (q (q (q (q (q (w 0x466367817f0ab6 0x216225ec7cb10c9 0xc8c3ce44bf8456 0x144c0a688630ca6) (w 0x11440858867032e 0x3a0a6c4bd10ca 0x144c2288197100e 0x134e19182ec898b)) (q (w 0x21940a684c510cd 0x13162fe8af0829b 0x237442c83fd11b5 0xff62fe86090c06) (w 0x1396343869d05e1 0x1dca2c4c3230525 0x162417683d3033a 0x13403a88590c12))) (q (q (w 0x237c45e84510286 0x194e49e82928b83 0x1c3c228847d0b82 0xac442c45c19192) (w 0x196632981428563 0x236a346c45100ea 0x213c38581071742 0xc0c15b867d0ac6)) (q (w 0x22f4346885903ae 0x1a361c6845108fa 0x10452e86650be5 0x114449e814309ca) (w 0x2374149842d0d7e 0x11f445e83fd0d1a 0x170438788df08a2 0x4f428046659192)))) (q (q (q (w 0x17cc025869b09ca 0x2162272c6bf085a 0x17ce02680751662 0x236c0dec1bd10b1) (w 0x354201891d098a 0x6742f981430096 0x12c32983e08097 0xa1414184e511ba)) (q (w 0x17041c68665132e 0x114423e88bd07fa 0x12e464870f11be 0x228418a80410cb1) (w 0x246446484510096 0x162443284bd029a 0x2962025c4bd1192 0x12a0a6c7f514d2))) (q (q (w 0x1f2c17b404b8e22 0xc562ab88ce850b 0x12e025828510c9 0xa160078bed10d5) (w 0xbca1f0cbed001d 0x11f607d83fd8592 0x216225ec3a70b75 0x233443644c58e5e)) (q (w 0x219c2798cf089cb 0xb1c15183d3071a 0x13cc296880f10de 0x51c02584510e12) (w 0x219a151c70f08a2 0xa8c0c584519956 0x148c34f8bf68547 0x155c4318611101e))))) (q (q (q (q (w 0xa8e38882a310ce 0x219a2c4c04510d9 0x32ac4c1417582ea 0x2a62151c2a30646) (w 0x12a2ddc57706f6 0x1706151810f119a 0x12c38785891129 0x219a025c5c10546)) (q (w 0xa8c087893d12f2 0x1d442c404b8096 0xa8e317885880eb 0x170645182d11135) (w 0x22822f9c10912a5 0x65c6bb898d1382 0x2abc0078d210296 0x18bc361885c8c5f))) (q (q (w 0x89e11388588c5f 0x24ca329c97b10b1 0x52402580d5179e 0x1dba317c62f0296) (w 0x1acc17a4659834a 0x1a36241888c8ccb 0x98c3fe468f8162 0xf3401a83c70afa)) (q (w 0x15f607183690276 0xccc34bc0191af9 0x153c2af842a8dfb 0x21bc385c0450dff) (w 0x19c238dc8670e2f 0xbda390c3190706 0xc641628721122a 0x5de0bb8c3b107e)))) (q (q (q (w 0x2192390c09902d1 0x219c43180dd14b6 0x6d411587310bea 0xc640b582c50552) (w 0xc640bb86710106 0x1f40a140dd904e 0x8ae18c816b0216 0x275430883f30a59)) (q (w 0x33c0a380890f8e 0x1af443e83190286 0xaa428981748553 0x21f407d81470f8e) (w 0x5ac1dc822b001e 0x5d63ec83190d7a 0x5d4115c1731025 0x219206ec82701ba))) (q (q (w 0x147c294817589ca 0x7dc0248a41189a 0xc6435e884310fe 0x209c0bb816b10ce) (w 0x1c1c43340dd81ba 0x37606e817d02ef 0x20fc154c16f104d 0x14b661d886689cb)) (q (w 0x187401446718e0e 0xc6449e86c9121a 0x2c0b582c50ce2 0x32f4433402981ba) (w 0x219a014c0290e0e 0x144c0ba40dd9872 0x51a294c51f0a52 0x8ac1f9467182d6))))))) (q (q (q (q (q (q (w 0xc3c248806f0d6e 0x43c3928a410296 0x5ac16285290ce2 0x147c0ba422b8632) (w 0x5ac03681470a26 0x1b6115893d0632 0x204440f8173109d 0x8c13b8843020e)) (q (w 0x5ac085814300f6 0x2b2085c06d0632 0x219a0bac9d50d6e 0x24f465e422b80da) (w 0xfce65e822a84ef 0xb423183bf041d 0x134041886510b2 0x206c5c6881c805b))) (q (q (w 0x50c0bf802d1046 0x5ac0a385230a1a 0x2424438819d10de 0xa41f982c50db6) (w 0x21b411582770632 0xc64115827702ea 0x14e4007402d8052 0x30fc36188430622)) (q (w 0x1a240a182c500de 0xb406e831902ea 0x5ac115827707e6 0x42c03683b90052) (w 0xe342c8871a805b 0x19a2036c3110052 0xa430883b9022a 0x1f4a036c06d10c6)))) (q (q (q (w 0x102423484491b96 0x146c1af88611a4a 0x218c08a84eb0ac2 0x1b0c4358865008a) (w 0x1b434186910d82 0x16440ac802910de 0x14b2036c02d0a5a 0x1b402b40dd805a)) (q (w 0xb4413406d81ba 0xb403684e481bb 0x18dc23285ae80db 0x191c6de81988217) (w 0x1b3c37888f10c92 0x1dec064898e82eb 0x5d41cb83bf0722 0x5bc6a58d630216))) (q (q (w 0x16ea0bac5ff0d9e 0x2c435422b880a 0xc5c42c85ff1042 0x9de03689ed10da) (w 0xe040f984211b55 0x1174322886b013a 0x15a42bf86ef13a2 0x2ae4430850f0912)) (q (w 0x1cac31a847506f6 0xef41c88d250a9e 0x367c261870b072e 0x1b3c6b1804510ca) (w 0x734602409d8abe 0x157c5b982490412 0xef41df83911a4a 0x27438b838d072e))))) (q (q (q (q (w 0x2164162804510ca 0x9dc2728c3b062e 0x27b4436802910de 0x374016852d00da) (w 0x9246f78860813b 0x7ce4348b73088a 0x1f5406f84530acd 0x5d46b18d5f0f02)) (q (w 0xe44692846903e6 0x1b3c1cb83bd077e 0x67435640df90c6 0x21841af83c11bde) (w 0x15a42bb81010332 0x173c43280df11e2 0x2744318611022a 0x30ec18b88590772))) (q (q (w 0x367c15484e50a5a 0x21b401480dd10de 0xa6016806d13da 0x2182016c02710c5) (w 0x18c442c406d80c2 0x3760c48740813b 0xeca06fc6111295 0x185417741018a2e)) (q (w 0xc6308803082eb 0x36b20c7c4bb031d 0xb1412541998c0e 0x92e35b842e83e7) (w 0x35aa13bc64914ed 0x99c13042a98c02 0xbbe1b5854284c3 0x1992188c04b07ad)))) (q (q (q (w 0x17dc3a243818c22 0xef634887028767 0x972079c6cf01e5 0x103c22443d78312) (w 0x10160d18c4487e7 0xe2a217c5fd09e9 0xa9c42c44458c82 0xaae1558858854f)) (q (w 0x21620dbc1b710b1 0xa7442c41b5836a 0x11263148858853b 0x2162244c63310b1) (w 0x184c42c44c38c4a 0x13d6315885889cb 0x2162294c61910b1 0xc7442c45398c3e))) (q (q (w 0x12162428858863b 0x2162159c2b310b1 0xa7c42c42a18542 0x20e0418858853f) (w 0x2162044c08910b1 0x1c442c407d80fa 0x1e603c885880e3 0x21620ddc1bb10b1)) (q (w 0xc5c42c43218642 0x86e10d8858862f 0x21620f1c1e310b1 0x79c42c41e583ca) (w 0x7b60f6885883cf 0x21620f5c1eb10b1 0x6fc42c41b98372 0x2060408858837f)))))) (q (q (q (w 0x2162109c21310b1 0x7a442c421d843a 0xcb6196885883d3 0x2162045c08b10b1) (w 0x88442c42238446 0x8a611488588443 0x7d2112c22510b1 0x7ec0fb41f583f6)) (q (w 0x71e0fd81c683ef 0xd020e2c1fb0389 0x7ec046434183f6 0x23e0fd808e811b) (w 0x4b20fdc1fb0675 0xbc355412d857e 0xdd42398d24805f 0x18540de85c68677))) (q (q (w 0x16be15882288a87 0x384a2ddc1eb0bdd 0xb4445545ef8c92 0x3a303c8b11152) (w 0x186644c861383d2 0x76e13881db0bb5 0x7d2138c4a9087d 0xc6448a461f84fa)) (q (w 0x130c2a14625858a 0x16ee36085ba8c53 0xeac668803913c1 0x19c0d289850332) (w 0x333 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,2040039),(5,127008962437172),(9,66527433515093),(15,468396903785209861),(19,123709488275657),(20,100609676443681),(22,123709488177236),(23,1108011415368032308),(24,972894629849505844),(27,3099287206958400061444),(30,21460573363691889757585447),(34,123703179010133),(37,12953264180),(39,986388934245384339),(41,3837138962656105013255),(43,1843320),(48,15369674953),(52,2109625640724954896890133483814928),(53,218258897035268),(54,15369674824),(56,79723788034088),(57,8560262138234951311495),(58,84121834545192),(60,110510113611816),(62,84121834528808),(64,110510113595432),(65,84122371432488),(66,110511187370000),(67,15089828494601804316697),(68,110511187370024),(69,136901613223976),(70,7379346223155702169641),(71,7379382251952721133609),(72,1787976884512931844),(73,1148555359436914878),(74,140203168415808),(78,15638011944),(79,2040053),(80,487806410264181954128701947957),(82,932347388990988431),(85,108312969494662),(86,76775866442592694123528244),(87,7248248883),(88,572024230267854903),(89,7637744768020833730696),(90,62871743399174749788635270),(97,77078282337941882249027756),(98,155037179543579),(99,69822679785517),(100,3837377657284981891077),(101,1121523865061089332),(102,98417364869254),(103,74357940782199960312643636),(104,1044961022799355956),(105,328791912003870725),(110,972863841443651717),(111,972894631594532916),(112,184665178854596613),(114,2089024),(118,136902620020800),(119,117658213949526),(120,46733271146501),(121,69823350931503),(125,84122639949876),(127,86321663205428),(128,7933032307332046069895),(129,117107988783156),(131,6789185535630768283700),(133,66527366520909),(134,972894627769163909),(135,117108257234996),(136,86321663090740),(137,1013431976244879520),(138,117108525670452),(139,117107988668468),(140,572010484225024017),(141,954848892909838389),(149,67073766473773),(150,1416262035217067225583749366279567945563971608),(166,64987142393719795766599721),(170,4685936918266175275037),(171,8043501078399339823237),(174,30240126803997),(175,35738288889877),(177,58034785742125818446970933),(186,8449478081654073696308),(187,2089056),(193,1843326),(194,1032256),(199,923344037020311688),(200,8302034751047790207121),(201,571992890495377440),(204,257522056241767714649190580228),(208,463926289976598566),(215,13503588686185123004494),(218,95118829191208),(219,95118829854760),(220,125905692565544),(221,90718635196456),(222,125905154768936),(223,125905155432488),(224,125905692565556),(225,125905155432500),(226,774709854475821097),(227,1026915284114505769),(228,571992890495377437),(229,1026915284114505781),(234,8486403079601895841820),(237,3837386691972967079983),(238,222854899623069649558040739865),(239,9076843046387410395302),(240,222855504012178968679329153063),(241,100617059360808),(242,96218475716648),(243,127005338427432),(244,100616522227752),(245,127005875298344),(246,127004801294376),(248,609136625549358421578225959044),(249,9076667379610039926836),(250,819750800901324841),(251,1035923583015108649),(253,9150449853405432553513),(255,468429893160804397),(258,436900845800923153),(259,126451958226985),(264,572010483352510489),(265,91820295004200),(266,833265998501306502),(267,38387453461827544915828780),(268,35738087759892),(269,128104312938536),(270,101715899654184),(271,4685941398223551012902),(272,6789194543930004275240),(273,8560118009300832780328),(274,8560081975006121230376),(275,8560118003803140194344),(276,8560118009300832550952),(277,604179119931968313305472819273),(278,1819489987813892140),(280,1144014369366663193),(281,220455974060076),(283,30226466282644251840389124),(284,1967626491485306554723745086455814),(289,270246217769164845),(291,2039893),(293,75263602088707107264299143),(294,59927746158624),(300,1071984268623061157),(301,3173222820734921252885),(302,65287897924442826560651409),(304,572014334193311791),(306,490947890223923237),(308,468430990793498671),(309,572013781216280623),(311,972894631259349140),(312,3837359656632313847816),(313,77077101642721328830324868),(315,4685941425715099918383),(316,126459139006569),(317,9150598488138068787264),(320,18136027364259107579437081),(322,7933005259341841858662),(323,35738289020960),(329,123155772080213),(333,127008023158985),(334,106114751782952),(335,97318524297256),(336,11879702568),(337,16712015912),(338,12483698833),(339,106114751766568),(340,3800452665382795665449),(341,11879686184),(342,1040453574143320217),(343,631425288691045456954275774638),(344,12953460776),(345,11879456808),(352,200115076112425),(353,574473094970082794893887996036),(354,12282388532),(355,12550823988),(356,12013690932),(360,125908377215129),(361,3837170492802037260324),(362,1751935993403334700),(369,136903627808964),(370,101716839407668),(371,136903627808916),(372,103916265316404),(373,4706088545755149238312969694134405),(374,846777896022474804),(375,59377990410260),(376,9002857885867223187508),(377,9002839868169239298100),(378,9002857882567748780084),(379,1736801),(382,123708480487488),(386,35737819324436),(387,35738087776288),(388,104465954168998),(392,1013427026428895284),(394,139652204839009),(395,101717106917416),(396,101717107744820),(397,58034047723711092918509592),(398,106115288719400),(400,101717107744808),(401,106115556941876),(403,1098997070629675155),(404,8523210791),(405,69825901084719),(406,101715093651496),(407,8449622215536330580174),(408,136901614051380),(409,34088551882759),(410,7969952819276588228761),(411,314462765019847561098163421208),(412,959382182505267252),(413,4685941398223551012872),(414,9150449853405433364533),(415,30527775292244086690578438),(416,9150449853405433364521),(417,7951016556957226502676187510800430),(418,14905752932454842638377),(419,7933059319581545570457),(420,8523472967),(422,2662693),(424,35737148006417),(425,802216581217963555740656402436),(426,4464440867097980248089),(427,8560329705974398378119),(428,432397796801888332),(429,4649007398023202455628),(430,8032148676692114832385104281149508),(438,292758717542432797),(441,18135842856279375626797062),(444,105559626096665),(445,8523489359),(446,103916399468596),(447,106115557072948),(448,7859159749997756465204),(449,103915459944500),(450,105565801275445),(451,4706091023448653364388929567383605),(453,65289853040595266313822249),(462,2361467000100808409132),(463,2039910),(464,4648867771589669011500),(465,572013232131653692),(466,983142),(467,106115691372716),(468,3800421132488487018521),(469,3726571094802407170056),(473,110621361619237330831917126),(475,980468157966578024442530897949),(478,9408911450314413629510),(481,7969898751339095335045),(484,57179772624966),(488,972883632652976264),(491,7969700589106596298897),(496,8523364146484884848772),(497,255041944627725441412461068292),(498,968391031027638324),(503,127008962699471),(504,572024226576769071),(505,69825901289551),(508,572013232131653685),(510,9002839860471584153652),(514,215419098289421144135301373970),(517,495452590638293065),(520,292768064330965033),(523,11602029740151546291766294611676051600805300912172),(524,609133602644441471966394261512),(525,436896997912944672),(531,860288146155643045),(533,4685905389770248912958),(535,314473344080171035315707240492),(537,314456416978594864540265103366),(539,17281992423875962987930555386316767248),(540,8523595823),(545,73752334255334215948738708),(546,65289853058611316842209321),(548,136904835899432),(552,1835164),(554,224306412503116),(556,959377233897791621),(561,69825498636350),(563,32946549349750620708782124),(565,76775349870719781284741294),(566,14905541235786981580863),(568,125357748953229),(569,4021858611570007154696),(571,468430991934496847),(572,1013430326977044532),(573,950360687451996212),(574,9002839860471919697972),(575,38387896246746154290192452),(576,57177356402695),(578,106115287646248),(579,8412616101108034379800),(580,136904835670056),(583,222852783929048800919285923860),(584,968375087236694068),(586,1031427681042202664),(590,572013232131596341),(594,468427692728459272),(603,213858702794756),(604,116560447152182),(606,968380035039068212),(607,8560118009300698333224),(609,15638241320),(610,9187586560124268249128),(614,1121523864993734708),(615,14351972260597132320786),(617,7121271964953813876788),(621,119989097514885949906165778),(622,75566940564456010818404530),(626,128108608659496),(628,118761551593620),(632,1148539965267435730),(634,128108474212392),(638,122060287959238),(641,123709488226505),(648,67075779764269),(654,1098998720098902164),(660,15638257704),(661,977347095474798616),(662,123155503390753),(663,116556353568855),(668,128108608430120),(669,3542153207406987018267),(672,76775866352538295910121670),(673,8560320698773867495464),(675,571992890495377449),(676,7933005263191407755399),(677,125907840344228),(680,572014332582895624),(682,31435797993673398306627605),(688,1112492474402766900),(701,1843264),(702,2398315437956624752644),(708,136354542051413),(710,1071984270166769830),(721,213861857525859),(725,9408839381174766108724),(726,4685932415214894374937),(727,8560158546095525396520),(728,15089828488004130512916),(730,270245117720600596),(733,8560329705973257527336),(736,7859132714651801419830),(738,1062977070777794724),(740,65289853400915678606860424),(741,314455812589526081664652034054),(743,1013428127953821748),(745,722988418703555085364703068164),(746,1148544912062988454),(751,3837386676580475330592),(752,69825498636335),(753,999917329071923353),(754,140203236565158),(755,29319919442335276604948512),(756,35737685041184),(758,118761551192116),(759,4686022491058282971183),(760,1035953266741813289),(761,1013427026496037017),(771,7084238830028674629696),(773,3837359664329499680776),(775,1117027413064843317),(776,16443416628),(777,824250550828695592),(778,16443547700),(780,58034601211620937035071528),(781,972894631594500148),(782,103915527053364),(783,860287595594170409),(786,959370087005102132),(787,1121496923536261172),(788,1031448572635545640),(791,4381532852988701921376667887009924),(797,140197933613080),(801,71939646583255715068379311),(809,7416460413525533196328),(810,7969952822025031721012),(812,3984965149812209393705),(815,76775349870719781553152165),(816,9002839868169843277876),(817,222657614921806),(819,604172774658092072706648473652),(821,1148548762098712766),(823,13429779179795036676140),(834,8214690355568160367837084209479712),(838,4095636603756207259692),(839,2576168107864461350941290377101356),(841,247607655226182268162763169796),(842,8449437545956878884916),(843,3099219652964190953478),(849,224854490456110),(851,1022418281489924148),(855,7969952822025367101492),(857,117107988676660),(873,1062976521022120100),(876,77078097897519442973646900),(877,7859141735599918260276),(878,8412152194057900466201),(879,727940178971566247381821734952),(880,74356280539203979342659716),(884,4464472393944773500953),(885,136901949841460),(886,7674624745370176069774),(891,53881573171255),(893,16846110911),(894,207992666979528472166406488085),(895,572009935006244926),(906,213856219611140),(908,1769943792292634630),(910,1787951593732325385),(911,631424986976031819071848169606),(912,6936754982421794029713),(913,222652312633348),(914,84122639843380),(915,224851335888900),(916,959382182505422900),(918,1842001386330562566),(920,7859141735599247138868),(921,14966317118),(922,7121271971551084273725),(923,869283249036984348),(924,14905541204447678767136),(926,3252501),(927,30225285519868054475153412),(929,3350805),(931,3252503),(932,88520954478620),(933,3320765255823988736044),(934,1842020078028201993),(935,123314270987379752888311884),(936,3219739),(938,3350811),(941,2213847997219260760069),(942,3318049),(943,959370087072161844),(945,3219749),(946,3252517),(947,88520953921552),(949,2039904),(952,4503229787092090940668270696914985),(954,3350823),(955,216057927548972),(956,14646976032994075500562),(957,217707194990636),(958,1035927981531652233),(959,222105241501740),(960,224854020571180),(961,572024229395554366),(964,3837359656632179695633),(965,222852783928976735628062687248),(966,213861052039244),(967,106115557081140),(968,216060075294796),(969,65288783381671362859958324),(970,57181383041069),(972,30829748465705265861550086),(974,1278037),(975,35738289135648),(976,1835093),(977,896324634721984520),(978,8449437548706731819060),(979,3837359656632179826705),(980,3252549),(981,69826370822199),(982,3318085),(985,3252551),(986,3318087),(988,222657145061452),(989,14647120165776485146642),(990,3320805789321354485764),(991,14757823148216879308818),(992,15052948535398095282194),(993,218259904036963),(996,3318097),(997,118211795427380),(998,216060880781411),(999,2109578588423922127133101053329414),(1000,69823350923296),(1001,3542180232303420735516),(1005,436871705521192977),(1006,3318111),(1007,136901614297128),(1008,127007486189734),(1009,127008962355252),(1010,3285359),(1011,7859258841836291145780),(1012,3837377668281373466665),(1013,571990141984759834),(1014,5030572429837740226422768355385397),(1015,26297235877335942033481732),(1016,9187523500929902125108),(1018,1026930674324283433),(1022,18135842856281024290144260),(1025,18135842856281025699545094),(1027,7969822190145161551924),(1029,67074571878445),(1044,77078282130749906077515828),(1056,9187586561773334364313),(1057,1107986125392388148),(1069,238718270792998917),(1080,959367336950964276),(1081,968391031363395636),(1082,269893900368656104646276137001),(1084,1031424930250530868),(1088,1035932929870848134),(1089,38387232159432809629687833),(1090,4685941425712012869679),(1091,1787959292192882713),(1092,106115288719412),(1093,689132662241525788),(1094,4095636594410358423596),(1095,1013398437112578076),(1097,69826236555293),(1123,5608481308422950846488),(1126,123709286195287),(1132,9371959417022582866041),(1142,463922444504809545),(1143,463924093772251215),(1144,8523595838),(1145,13503588675189469765710),(1146,905307647540011142),(1148,382838957635182617),(1149,382841706145816601),(1151,855785096552194183),(1152,9408812373322977894601),(1153,8781695141206782714022),(1154,38387195225429859092668471),(1155,7969952817074612117638),(1157,9002857885865813893172),(1159,30240126771225),(1160,495453140528439366),(1161,8560320691626237272116),(1163,436884902009708561),(1164,106113677860960),(1165,65288783350134616770478120),(1166,3837377677628094578708),(1167,8006751703236677795904),(1169,1040450275608510665),(1170,968384434159108228),(1172,970576426671532297112518983686),(1173,972894631594852404),(1174,77078245471472032650027060),(1175,8486529217774857560160),(1176,2875675),(1177,106113677860892),(1178,88521223381056),(1179,9076811512942943649996),(1180,12214525977),(1181,833250047327371304),(1182,86321931657268),(1184,3173087706696705425412),(1186,106115288473640),(1187,30240126828564),(1188,8449568153646620778548),(1190,9002853371271070253108),(1191,8781695141205239062694),(1194,1148519072331612332),(1195,959372835784204340),(1196,1148539965200310470),(1197,1842001936019243014),(1198,1108012517295775942),(1199,7969952819276588228755),(1200,9076626847212990677124),(1201,1031442526463623316),(1202,140200551833772),(1203,725165861937872960),(1204,490925348289355796),(1205,69822545502228),(1206,1013427024684064904),(1207,69825498669118),(1208,7969961822626411634854),(1209,1108012517094449353),(1210,382843355748802580),(1211,12953509940),(1212,14228357217),(1214,32989040254996),(1215,864776894657568821),(1216,8043753310768690962580),(1217,1581152),(1218,3726571094801937383449),(1219,1107989974219956276),(1220,117108257235078),(1221,7969898751338826858641),(1224,1121498015665127448),(1225,4685972950912223100972),(1226,571992890495352870),(1228,707149264137011332),(1229,86321931657350),(1232,8560262140434176311432),(1233,8560262144832491298952),(1234,3800358072196287201305),(1235,4095636601008770613294),(1237,38387195238940657437827113),(1239,3837377660034230853670),(1240,75566940623001156706558099),(1241,486445391383175204),(1242,62870636653085369849487502),(1243,32989040255012),(1244,38386863048912599305797676),(1247,572010484829143110),(1248,100066027905078),(1249,34088551882790),(1250,463926291520200745),(1251,98410317651988),(1252,4685936901221664596009),(1253,27203708975707365537128454),(1254,1581182),(1255,8523260544995784310824),(1256,314473646016437503046470606892),(1257,571992890495377446),(1258,16712114228),(1259,29139474259987),(1261,140204578291884),(1262,35737685065760),(1263,3726571094801937383432),(1266,218254266122244),(1267,252570296084630703747365077017),(1268,436884899660726280),(1269,127007888842838),(1270,136901614297140),(1271,74357940935341591244529842),(1275,8412616117598292582454),(1276,1040432681274720422),(1277,3837251556495415623705),(1278,35737349365785),(1280,257522661627167865630718369801),(1282,38386715538020300755558444),(1283,2039872),(1284,75566940623001156505264275),(1285,609122116667910466134786441236),(1287,106113342095388),(1288,8486403093895547002934),(1289,217709342736460),(1292,105565935550637),(1293,2109620692289712716710386317246500),(1296,972895730301067411),(1298,140203236565190),(1301,9187586561773334503608),(1302,8560320698775009263749),(1303,328785314934104084),(1304,1121523864994226360),(1305,1824027674583752780),(1307,9076694401758298259591),(1308,38387490413869084560539692),(1309,3837386689776091471910),(1310,8560302678878136598664),(1313,609136323133165828765366542398),(1314,12818833502),(1315,972878685320454277),(1316,3578997148809330630676),(1319,896273507364388902),(1320,9408708773487305965734),(1321,1108009218291196117),(1324,1035937873579024425),(1329,9408947490108965699750),(1334,1040432681274720391),(1335,4058752127208035786790),(1342,6936718953624775065733),(1344,463926292795432998),(1345,29140413947945),(1346,1071983720276877513),(1349,8523726910),(1350,819740898450972726),(1351,1035913683047817277),(1352,900805692213436477),(1354,125357748330601),(1357,7047444454062500708488),(1358,31131979875570177766735876),(1359,218256749305860),(1362,387339255975821316),(1367,7933059319581075726472),(1368,25389360799403214108672004),(1373,4021840617514677665836),(1375,106113677893648),(1376,125352446599209),(1377,9408947490108965724326),(1378,247606143699950350403966746630),(1379,69827176046639),(1383,1819489987478298665),(1384,4464575966839121977352),(1385,743151115872550920),(1387,9408965508355497320620),(1388,2140043014223769698320),(1389,2361444477154332344336),(1391,314456114820962973672685223952),(1392,1040453574143418569),(1393,981902929958609095),(1394,2109620688057955812204622354128902),(1395,70125556787483129102409863),(1396,9076798001594171539657),(1397,1108007568553976009),(1399,4685909879624235933725),(1400,3837386676580274069545),(1401,4648863265240792809516),(1404,8228234233164321685644),(1405,57181517660167),(1406,3837386693622905561120),(1407,382828510462550021),(1409,124807321944247),(1410,3837386691975785865248),(1411,70126220946839223790018693),(1412,1480737233094692327419541605974025),(1414,57181383270436),(1415,787368252881775604444546121774),(1417,7969961829224622252167),(1418,69825297129531),(1419,906210194384828244073138995238),(1420,9371981942711529709673),(1421,57181517684743),(1424,1148536116775297159),(1425,572024229395554336),(1427,69825297080375),(1428,314465183056012789434441646124),(1429,3837377671030823395333),(1430,468430992873914404),(1433,70126220757660545743331415),(1436,212949263467218826628199448582),(1437,14631444681),(1440,69825297129527),(1442,14942434723934132338750),(1443,1783495277937418316),(1444,436900846203641888),(1445,70126220825214540153864254),(1446,1040453574210543748),(1447,2039934),(1450,8523726942),(1452,2140070035821533798404),(1453,3837359659931050475552),(1454,31435871780660140451684425),(1455,468429893161033801),(1456,3837386693624919089225),(1458,463906499438460975),(1459,12819341489),(1460,311992023466418580665611681865),(1461,9408902454662783434928),(1462,292766964148076561),(1463,1148538315999994054),(1464,67077457584181),(1465,4021840609816753848364),(1466,436900845800595473),(1470,609136020865042665327647940745),(1472,69521167687169556727668870),(1473,609136020532996765652469997702),(1474,74357424381469331744686214),(1475,8412417925680926089244),(1476,1035937873579024485),(1478,455617247499285297356117565513),(1481,1035953272043544681),(1483,1108004270019092678),(1485,224855966556164),(1486,125908511531209),(1487,1121522215726686392),(1494,972894630990553221),(1498,1040450275608510599),(1500,14905541204448148553760),(1501,1031442526463664276),(1502,8707908163812835532964),(1503,1108004270019068111),(1504,436884902143926289),(1507,572010484829003831),(1508,7969952814319322701874),(1509,292763116192899092),(1510,9002984002601855721625),(1511,30240126771220),(1513,70125667499474967975755911),(1515,292768064666312729),(1517,1031448024021803156),(1522,972865490711117833),(1523,571992890830938160),(1526,1040449724912705683),(1530,7563957791726800871560),(1532,70126220906302428560302216),(1536,7969898764533436194951),(1537,1148552610657673382),(1538,968378385771675814),(1540,1026935627428962436),(1542,7969961814929762754695),(1543,139653010940109),(1544,1121523864859762841),(1549,243207575426875396),(1552,35738289086496),(1553,2089249138005804045390101610545156),(1554,1121522215726538905),(1555,32989308690452),(1557,8523251547150365376678),(1558,292763115857379348),(1559,302086084451810955135031590918),(1562,727940178971584252433408524294),(1569,1013431976379072665),(1571,1031444175731146949),(1575,436884902144081945),(1576,65289927228437014676447367),(1578,27204004159657838140555282),(1580,69826371133527),(1582,564563529583925776382690467982),(1586,25388475337673277540712452),(1587,1703870976136140161012897509687302),(1588,571987392802971689),(1589,572010484829118496),(1590,1040449725517078681),(1591,1103499020117516429),(1592,1031443076219551892),(1594,544996034964398118),(1595,66527366520839),(1596,8523368657785120546951),(1598,224306882322510),(1599,463926290647785513),(1600,454896551404675113),(1601,454892702778163205),(1602,3837386660635610390535),(1603,121332028120386467543837097988),(1604,4058752127208774099017),(1605,1026877343580725289),(1609,4649011904371877331020),(1610,900799096821628960),(1612,4989943235330579381096770515427401),(1613,2361444477154198085648),(1614,3800484190580187258921),(1615,454917443333464069),(1616,463922444773285961),(1617,950316152532951113),(1619,68009936535594184767242373),(1620,139652338819167),(1621,1278049),(1622,109961632555080),(1623,8486204919017993150497),(1624,571992889958408224),(1626,954875284611965065),(1627,999917878961823879),(1628,67103352950413652806238343),(1630,85768417058849),(1631,38386900045993434027507756),(1632,4464566973385440542788),(1633,124808865546388),(1636,8486529194685113376822),(1637,3837386693625053306912),(1640,3959857188),(1641,17531416839961858464342022),(1643,999917878961954963),(1645,950365636999438489),(1648,238713322386694149),(1649,17281992426353354334483322461829537862),(1652,727940178971566247382023061544),(1654,117111478493317),(1657,109959283810345),(1658,802216581217963559589350285382),(1662,463904850171043881),(1665,7969862735186661417108),(1668,1035927976699158553),(1670,109959283810407),(1671,69520835587228885514125495),(1672,31131795439656287464644612),(1673,436884902143983641),(1674,38387232159441056772317225),(1675,8412616123098266935360),(1676,8486403099393105141824),(1677,3837251556495415607321),(1678,117112150016204),(1679,38387232159450402621153321),(1680,9076770979996205637767),(1681,1035941177416278183),(1682,8523710524),(1686,4058752127208505663561),(1687,463922444504735795),(1688,7969952807728964673689),(1689,454896551270432809),(1690,17531453764976303054987285),(1692,9371981927318366920809),(1693,572024229798355023),(1694,30226244885681618611650564),(1695,3726625148993857298457),(1696,572013783632502857),(1697,8486403077402872586264),(1700,178676478189572),(1701,4464575992130506661895),(1702,69826370871355),(1704,3837283095438514528281),(1705,7248240693),(1708,436884902144024601),(1710,30829748429675369062522886),(1711,1819524072808636460),(1712,1040453574210543826),(1713,67076987822125),(1714,1040455223880638677),(1716,9076653868811560231047),(1718,8596975459853730431112),(1721,468430992672546863),(1722,7969952807728494739589),(1723,7969952812678377611417),(1724,3837251568588701106181),(1725,571992890830880815),(1730,4464607518428148318249),(1732,53882177339442),(1733,3837138962656239099909),(1735,69824827506767),(1738,23576857495682409895608324),(1739,1787959292192825365),(1741,382835107532316680),(1742,468400752277233669),(1751,7248289851),(1752,292763115857453076),(1753,1148522370866495654),(1755,35737148137504),(1757,436884901003075609),(1759,65288783381669163500634128),(1760,140203236565127),(1762,224306882265164),(1763,968374535534575763),(1765,6107619398),(1766,4021822603116570853404),(1768,28715308972093318854197292),(1769,1824005681397833749),(1770,1824004580007124998),(1775,1013427027301343385),(1777,351312659859472413),(1778,436884902009765913),(1779,4990022472863264538348701790576665),(1782,35737819324452),(1783,4464440855001540362265),(1786,29140346839060),(1789,1031443076219510932),(1791,945858736420978835),(1793,1787969185918369801),(1794,9039863975001919627396),(1795,9408879935014238273736),(1797,65289853518033461059944580),(1799,968375087236694163),(1803,247727118711201797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8433e86e30b6d 0x1e5464d462b85be 0x2ee2107c20f0416 0x2b92318c17906a2) (w 0x25ac1ce46338902 0x1c8c1608ace8c83 0x33843fd880301ae 0x21e1b580870246)) (q (w 0x2022322cac715b1 0xece20483b31736 0x874332ce0f001d 0x1f433240238046) (w 0xc742d7421d8642 0xc8404482268b5f 0x30ac0db83a68ccb 0xbd2334c31d044e))) (q (q (w 0x1d6c2be46718c22 0x184a2bec0e306d2 0x1adc58183091362 0x15f2309c6a50fbe) (w 0x191c488457d82de 0x1c38788b28d13 0x1ab615584be8d57 0x1b2615582a10475)) (q (w 0x266c21181e912e1 0xc8404485170292 0x5140fd80888dc7 0x148c17546ef828e) (w 0x27422642eb8012 0x86c4b047038112 0x86e190807d00ea 0x1c2e0f5831d14a1)))) (q (q (q (w 0xfde31e83f70b89 0xfe05e803f0171 0x23a05cc11509a5 0x3f468140218042) (w 0x134e03e8ca6817b 0x1c5e28f831f1aed 0xc3c1c6869d1485 0x1c6e36081eb0612)) (q (w 0x1cae0a58075001d 0x334416e80190361 0x1d8c3bb83650576 0x291c62889988e5f) (w 0x1d0618f818b1a06 0xc2466d8d211709 0x1d431747458d86 0x1d8e0f483088eb7))) (q (q (w 0x13445cb8bbf1a1d 0x9cc5b7476f8d86 0x259c0b24273975a 0xe2a3b9c35f06d6) (w 0x37fa3c3c60506d6 0x32dc0fb415182a2 0x20403c800e8f2b 0x1354125800e8f2f)) (q (w 0x7b42c647b18d3e 0x1f46ba41ed884a 0x1f565c18b968f8f 0x13942d281bf1459) (w 0x24606862e837f 0x3812317c4d1063e 0x303c27584e9021a 0x1fee70284e88fb3))))) (q (q (q (q (w 0x2426889450eb5 0x71632f81c48eb7 0x72c11d82cb0cd1 0x8a411382a7053a) (w 0x522153c53903d6 0x2742d781e91312 0x19a615b8bca8cbf 0xfb61f686231341)) (q (w 0x1fc2402c4931a45 0x1ec4275480d837a 0x1b2a3d8c9d5021e 0x72a407c7df0912) (w 0x12411280b704ae 0x130403982b3008e 0x13443ea40478012 0x1ce0218b968093))) (q (q (w 0x2b23eac1eb0439 0x7da408c6110632 0xb34707830d04fa 0x9f643c87b083ef) (w 0x26223d8c0611179 0x20560a3814b00ea 0x266a406c4491019 0x207e0a3814b00ea)) (q (w 0xc2418784270451 0x20860f1823a884f 0x1e9232fc0890cbd 0xe541d147a5837a) (w 0x215630289ae9097 0x216600e801b128d 0x251c4be83650809 0x21ee1b28c2690ef)))) (q (q (q (w 0xf8a43ec7a907d1 0x276c56b42fb85f6 0x73456985c687c7 0x171e2f285a50c1a) (w 0x28aa43fc46916e5 0x109c11344898912 0xc2c5b38222884f 0xcae1cb832a9123)) (q (w 0x1600280d70ff9 0x1a9435b8521101d 0x2d546b98dd0901f 0x168451c86f11222) (w 0x6ac2db48958d9e 0x17f43d841ab8c72 0x7ca2dbc8dd125e 0x7ce1bf878f03c6))) (q (q (w 0x1e404e81e90b5d 0x27432881ec86ff 0x8ec0da84be83db 0x88a3d8c1e50082) (w 0x201466b4897836a 0x87400788059442 0x4fe03a807d027e 0x77e29481e703bd)) (q (w 0x237e26181bd0b89 0x2cac21f84770765 0x16842fe84091402 0x311c31e88de91ef) (w 0x1ec63d882228c7b 0x2f418f84d30e55 0x1ef2269c51f032e 0x23b433f84cb10b6)))))) (q (q (q (q (q (w 0x6e431f86d28e57 0x1f603e800e8da7 0x237e16687bd80ea 0x88207dc0fb019d) (w 0x124247ec1e900e2 0x1fda248c31703d2 0x2d623fbc1b10eca 0xa44154909985a)) (q (w 0x167c2a1490d82fa 0x150e5ad8b0507aa 0x1d2a488c5371b11 0xe3c34985e716c2) (w 0x30842f4855b0a9a 0x37b400c82b916ca 0x12fa48ac5fd060a 0x253415087b100fa))) (q (q (w 0x11f4261893d020e 0x41e0de832d0c2a 0xf341e381ff0459 0x7fe22a87b90d46) (w 0x1e143c88ccb0e5d 0x17a42a682630532 0x1ec60be8d5913ba 0x52a490c2f710cd)) (q (w 0x10c428249278642 0x10c635d845b09ae 0x19ba22dc7071241 0x9b466944d78fee) (w 0x1fde2fe88bc8cdf 0x24be43d8b7305dd 0x2bcc36884d719a1 0x98c2ad892f01ce)))) (q (q (q (w 0x5f42f48de5078e 0x22449346d186d6 0x1fba293c527031a 0x1fbe1828ded0032) (w 0x168463b84131869 0x250e0dd800e927f 0x1e4a356c1b50d59 0x1d3409d4793831a)) (q (w 0x7ac190894e8e9b 0x8a24a5c6510a52 0xa8629482a103ce 0x1cea4a7c1251141) (w 0x6407a86fd05aa 0x15743f742d58182 0x259436488968e77 0xc5c0f58c2b075a))) (q (q (w 0x8ea1d6c529058a 0x29f417a46d98db2 0x23c05a47ef8222 0x2d616389ee811f) (w 0x12dc09a87610ba5 0x362c10644b7803e 0x138a44bc30100d6 0x2c46d43e787ce)) (q (w 0x25462ff860511ba 0x254e372855f16e5 0x187e2f28dc10c3d 0xb824b0c2b91505) (w 0xdac0d287e909c2 0xe3c1b5828089c3 0xa2c04342818726 0x18ce0d28632810f))))) (q (q (q (q (w 0xd8c1c988970ef5 0x36dc14b89171782 0x17a4043489782fe 0x2422043c17d1bca) (w 0x24260be82b916ca 0x2c224acc40312b1 0x1eb467a496580c6 0x1434190876e92cf)) (q (w 0x140455789248edf 0x1344190808908b2 0xe3c42e44598a12 0x1534131855b0e96) (w 0xdac4ee85e9078e 0x1aec28684fe92e3 0x245227fc45b09a2 0x20ac41788390a5a))) (q (q (w 0x1f2c413491589fe 0x219c22d891512f7 0x144b2491590be 0x12845ad8419002e) (w 0x25f41b08908800b 0x1ec2484c17d1c2e 0x33446a985b30f12 0x226c57986d10ab6)) (q (w 0x98c2f488a51422 0x1e260be89dd1ab2 0x8b406b81210e45 0x17a43c483051c2e) (w 0x219c373817d1ab2 0x348c282422d922a 0x6f426182248f13 0x1c41ad8c94844b)))) (q (q (q (w 0x1b2422e82250a66 0x130c2a1894d07ee 0x17f430886e7037a 0x14ce22d811510c2) (w 0x1684582854d03fd 0x17f40be855b15fa 0x10c43c485328a87 0x134435d84f308ba)) (q (w 0x6f422d84c307ee 0x10a6214850487ef 0x4ec01b89591af1 0xe02218c45b09be) (w 0x16ac05b80bb02c2 0x220413f84b5046a 0x18c112881303f2 0xfdc2148431009a))) (q (q (w 0x21a40de894d0d92 0x17f408a81210a86 0x1aec430883f0ab6 0x157422d861109a2) (w 0x245442e886b02fa 0x209a05bc867045a 0x94c11141618bc6 0xb3c11d81b90b86)) (q (w 0x1c0419e800f09ba 0x17ac286842d0cba 0x270c0e684f10a0a 0x6fc26886bb0d8a) (w 0xe342d2845b0d52 0x896701843c83f3 0x2b8a05bc0b710bd 0x2eb4139892512be))))))) (q (q (q (q (q (q (w 0x13ec228822d8a12 0x1aec05b82538a12 0x2de384845b09a2 0x25c42f483930009) (w 0x5f41b58d59079a 0x13fc413885f10c2 0x1c2426886bb10ba 0x2dc433845b15c2)) (q (w 0x157416a830484ff 0xb5641682cf9bda 0xcf626886bb15d1 0x24c33581df13b5) (w 0x1a6404943818ca2 0x6d450c83830ce2 0xfde4bd845a8707 0x8ec4a681511285))) (q (q (w 0x321c282825f085a 0xe341e58287023a 0x184426886bb0702 0x18c1c1845b022a) (w 0x20fc218811500be 0x2184296855d0242 0x1c2442e83f710be 0x9fc05b8ae10f96)) (q (w 0x214a13fc86708b6 0x13ec116855d170e 0x134435d850900c2 0x8fc16a428788b6) (w 0xb564158ded13ba 0x1b9c44d86030da1 0x116c05b8ae104fe 0x218430186928703)))) (q (q (q (w 0x277411f8d591c2e 0x14b416a83811bda 0x2b8438484df09fe 0xe0613f80b708b6) (w 0x7e40f382af0125 0x22c42f285a507de 0xe0444c88a90c06 0x2b84384827f0bea)) (q (w 0x7e6433845b016e 0x16943f181e70db1 0x13443088a950bca 0x7e4157c6bb08b6) (w 0x116c13f80b715c2 0xd6c10287b0816f 0x1b9c279800510d6 0x98c22d84d10d76))) (q (q (w 0x15342f483cd078e 0x178c413855b06d6 0x178c296886108b6 0x354a002c0b708b6) (w 0x3920fcc22f1576 0x1aec5758867000a 0x356442f400588b6 0x19ac1c6882710ce)) (q (w 0x14a438481eb0bd6 0x178c35d80050ca2 0x3462002c0b708b6 0x2e243848d430da2) (w 0x178c37385b7050e 0x1405b82f908b6 0xe346ac886684ff 0x17ac68b84870cd6))))) (q (q (q (q (w 0x1c2457081eb0bca 0x142fa827f0ca2 0x116c05b85e30d76 0x184435980ce800b) (w 0x143848491062e 0x1c1c35d845b016e 0x2de1408410800b 0x258422d84df059d)) (q (w 0x1427f882b0c76 0x284c0cc887c84ff 0x153406b84a106aa 0x33846f389590ab6) (w 0x137c35d817d145e 0x14304845b09a2 0x2dc454419990be 0x1c2400281991136))) (q (q (w 0x134435d825304fe 0x66441340b788b6 0x218422d80b70bc6 0x1e1c42340b78e12) (w 0x1e1c41b419990a2 0x6662ae819884a7 0x116c35d8aeb016d 0x38469e40b790ce)) (q (w 0x256408e843106aa 0x116c26f84a50242 0x13cc36e85a900ce 0x1f2c22d427f800a) (w 0x209a140c827016e 0x1d0c3d742878096 0x41a980f7059f 0x28bc21880c112b2)))) (q (q (q (w 0x2264486835b8aba 0x19c098845b09be 0x182427986dd0b52 0xde413f4381800a) (w 0x1c2400286090702 0x9fe43080b70502 0x58622d833d02c2 0x116c26f802906b5)) (q (w 0x1b742d480670c12 0x1c2442f800509e6 0x116c19e827f02c2 0x116c19e8861016e) (w 0xc22002c70710ce 0x2de190876f03d6 0x204a0b0cc4712c5 0x81406a87670fda))) (q (q (w 0x15a4362855d060a 0x219c22d850d000a 0x217c002858310ba 0x20d429682d484ff) (w 0x160c26f827f105a 0x25c213fc45b000a 0x4c429688671692 0x160c2b4827f10be)) (q (w 0x2f3213fc709000a 0xc3c413868b0a1a 0x7a422d84d10d76 0xb564a58b808503) (w 0xe341408cbd078d 0xdac19080b705aa 0x10d422d885f104e 0x12843c540b784fe)))))) (q (q (q (q (q (w 0x17a42cd854d04c6 0xdac2968c4f079a 0x117422f858310be 0x2dd409885870b0a) (w 0x219c05b80050ad2 0x2de38480050b06 0x2e4a13fc52916d5 0x161422e863d055e)) (q (w 0xa0622d80050b0e 0x21ac57e85a103fd 0xacc1f2846f04fe 0x20fc2a6849f0942) (w 0x14b42ae859b192a 0xa0442f885d10d2 0x10d422f85830ad2 0x117405b863d0f96))) (q (q (w 0x116c00285870b0a 0x169c37c892c83ff 0x134431e81ff075a 0x142c3858508ba) (w 0x219c22d80b70c22 0x2de38480050b06 0x217c1b58acf0799 0x1e343dc87f30582)) (q (w 0x161c2c2845d08be 0x2dc2a6859b0942 0x7fe38480050ad2 0xe2c084816110d1) (w 0x143442f836b197a 0x9fc296882c84ff 0x18242c181ff0e12 0x142c38585016e)))) (q (q (q (w 0x9fe22d897b08b6 0xfc047802102ad 0x12ec15a818f0136 0x5c41bc8813107e) (w 0x86098845d02d6 0x7fc06a81610db9 0x9fc5ba8021145e 0x161c2b4845b09e6)) (q (w 0x2dc21a80050b0a 0x86002858310ce 0x23e04e80891345 0x117422d850d10c2) (w 0x8400285870b0a 0x1e1c45f409b904e 0x117465681091bf6 0x8400285870b0a))) (q (q (w 0x84454845b0a1a 0x55e1b5897e816f 0x2dc168878710d1 0x211a0c7c45b0a1a) (w 0x2dc19a818f0aba 0x161c2c2845d0a1a 0x94a05bc45b000a 0x84417850900c2)) (q (w 0x26c05b882d08b6 0x84430409b8e12 0x14241f5892a816f 0x26c3e5882f031f) (w 0x161422e845b09a2 0x26e01080050b0e 0x4ec026809d089d 0x166c24f84e901aa))))) (q (q (q (q (w 0xfac284809b0ad2 0x142c3858508ba 0x6620ffc0b708b6 0x1aec5ce8501045a) (w 0x7fc05b850909a2 0x2e5a0ccc70908b6 0x218441f8509045a 0x2da0ffc6bb02e2)) (q (w 0x26c0ff8199031e 0x161422e845b09a2 0x219c01080050b0e 0x21bc002c0050b06) (w 0x26e19081428043 0x2de3e881190c89 0x1ef400781050135 0x1b0c3b1830d059a))) (q (q (w 0xac41e9418f8642 0x101c33a8d848333 0x11fa0ffcd3b0c8e 0x68c55d87ad07d2) (w 0xb046688d330ff2 0x8bc15d8d5306ca 0x8b62a6855b0d9e 0xc2411e82cb1041)) (q (w 0x191c37a4253861a 0x99c446427f8ae6 0x9cc483898084cf 0x13442848b211202) (w 0xa0627285c284e7 0x1f7c06a897d10b9 0xdac17382a31462 0xe341298d5e855f)))) (q (q (q (w 0x21b4157886284a7 0x292443042af8aae 0x21b443182e701aa 0x21a2159c2af0aae) (w 0x2e741ea886b138a 0xacc431800705c6 0xabe157855710da 0xb9c4138109107d)) (q (w 0x157443682af10c6 0x7da157c76b0aae 0x3635a8007001a 0x21b20fbc3dd09ad) (w 0x16d2157ca07055e 0x10344e542b386ea 0xabc43642d5880e 0xb8e0278ae2855f))) (q (q (w 0xb9e2bf8581065d 0x72e114824f0395 0x93e1b283750ef5 0x140c49b432f953e) (w 0x2ac51e433d8a1e 0x2740078081097e 0x152c03f81c48103 0x25ca0e2c62307da)) (q (w 0x145c63685410d36 0x8321adc4210d7e 0x178a0e9c1d304c2 0xda4577426185ce) (w 0x17142358cb486f3 0xaac31f81b9097e 0x281c43641b9846a 0x88c3be84be846b)))))))) (q (q (q (q (q (q (q (w 0xe0664287228557 0x232a1c1c76b10d9 0x10e41ce43ad8aae 0xa9a1eec57511e2) (w 0x1c2c166831d0f2e 0x16943548280854f 0x11540698b9a8503 0x1b3c69d80d38ab6)) (q (w 0x373437243e582fa 0x9240fb43eb8d9e 0xbbc4ba8d3f05c2 0x69449741f786d6) (w 0x2e6c00b84e28493 0x115426380eb1b36 0x1c8c31840178abe 0x330a02cc36b00b2))) (q (q (w 0x300c2f5869b0886 0x1af432881eb0baa 0x148c2e443ed813a 0x10a63008a3a87ef) (w 0x109a218c3210e35 0x14a40f5830f11be 0x240a221c3210d82 0xfc053444f8cb6)) (q (w 0xe141288099136a 0xf5a01fc16902c6 0x126c62e86a9064e 0x147c0c8818d08ae) (w 0x238a053c1091bbe 0x52a0c8c83905a2 0x20aa041c1950106 0xabc43241958b82)))) (q (q (q (w 0x233c2ab88e084a3 0xeb61d688dc870b 0x228202cc11f00b1 0xf5e11a855711f6) (w 0x21b412880071a11 0xf962a683e488af 0x347202cc05913d1 0x1cb4275845508ea)) (q (w 0x11c40b805901aa 0x1e5c00789a30066 0x14840308bad064e 0x21142a6855b1136) (w 0x2284352855d07ca 0xf5c1518193113a 0x8d443682510e1a 0x5f44a7404788ae))) (q (q (w 0x9443868235008e 0x21b4382823110da 0x44309404784a2 0x94c18687230d32) (w 0x1664e3830c8023 0x8ec0db8025097d 0x78c30984ef0d92 0xc2434c869f0596)) (q (w 0xe3402c80d5061a 0x1f7c35b82a31ab2 0x8d402386a506d6 0x21b4386886710da) (w 0x16607581f6804b 0x1b3c11a802510c6 0x230440783ac804b 0x48c0084193800e))))) (q (q (q (q (w 0x11c3ef86b7023e 0x8d46ac838d10da 0x462ab886304a2 0x23242a783f3002d) (w 0x64c00888bd101e 0x11c436870d004a 0x8d4098852d04a2 0x32a2008c86d0e1a)) (q (w 0x444374017855e 0x2392008c86d0e0a 0x200a012c8c500c2 0x191c62c404781e6) (w 0x33842ad8b9b08aa 0xe94008817d0a9a 0x10ca008c23504a2 0x64e0be8123023e))) (q (q (w 0x21b2008c0110705 0x4443741b78e0a 0x319a008c86d0e0a 0x15c448241f78572) (w 0x304442e82af10ca 0x21b41518011104e 0x8d4436839f10de 0x44413423190c6)) (q (w 0x1d9c1928d3084a3 0x14942ae885d107e 0xe944d5820504a2 0x8c4436857110c6) (w 0x8c61578865046a 0x21ba129c59319c5 0x8c643687050462 0xabe2b5856f16d1)))) (q (q (q (w 0xc964178061106d 0xe0e417880f1055 0x5c11a8b4110dd 0xe0c608885c802f) (w 0x8c443682a3002e 0x21b438288630022 0x8d63168c10802f 0x20e441689c91079)) (q (w 0xe0e008886d000e 0xe0c3558c7f0c0d 0x23a21c1c86d0e1e 0xe7e43680070a8e) (w 0xe7c4e48c810049 0x22621c1c38306d6 0x1c3c076882d046a 0x230411a88a4873f))) (q (q (w 0x18b445f4235800e 0x6560ca8c110c42 0x8d40ca85fb0715 0xe0c1cf836b04a2) (w 0x44118852b10da 0x218c4368705002e 0x219c2ab886d0ed6 0xd72008c86d0e1a)) (q (w 0x153413285b30f76 0xae469286cf0ab6 0xfc41974017936e 0x65615c8c830d9e) (w 0x1d4a118c3331ab9 0xd3c2b6814f153e 0x6436a8b270732 0xb7406b80e3136e)))))) (q (q (q (q (q (w 0xf2451942358572 0x1a0429b84ce84a3 0xd760d887610b46 0xe0e5ba85690831) (w 0xe7e2068055087d 0xd561aa8403172d 0xe964be837516b1 0x13ac1ea868306a9)) (q (w 0x2d621aac4d109d2 0x216c09983d790f6 0x1cfc17043e58572 0xf42ed441991f2) (w 0x78c185403d8bb2 0x115e6a483528867 0x115a057c0af05b9 0x31a41f24135826a))) (q (q (w 0x23c43468a8a87cb 0x7446174457873a 0x37bc10682d905ae 0x182421c8ac70aee) (w 0x1b3c06b80670022 0xb046e987f883a3 0xcec0e8812508ae 0x74603380110c12)) (q (w 0x28e43a582691515 0xfcc6a083c912d6 0x4443d84090bfa 0xb5c07187d285af) (w 0x17f41f98d410792 0xe0a16cc0110812 0xbdc46443838952 0x18c0bd813a8873)))) (q (q (q (w 0x11ae010801088bf 0x84432446f90ca 0xd5c34e8a6c88ff 0xc742d782230046) (w 0x217c0f585290562 0x23a400288d48047 0x126e0f58b32890f 0x6bc326856d042d)) (q (w 0x127e367855b1646 0x26dc07380d706b9 0x31c15c86cf12fa 0x1efc22988f286bb) (w 0x35c1d244a58f76 0x1f0c34084a50006 0xd741b2824f0466 0x31c15c872f0ffe))) (q (q (w 0x2002001c6cf07e2 0xfc4063849f110e 0x65400b42338d9e 0x44301811d0266) (w 0xe26f8002802f 0x137c00180170465 0xc2ab84388007 0x3154132400390ce)) (q (w 0xdd431c8d24802f 0x20045a381ae823b 0xe001885c832b 0x844435802310c9) (w 0x8ca001c00310ce 0x1824033833b07ca 0x219c001885d0022 0x2b1c194820c8047))))) (q (q (q (q (w 0x155c11641af8d9e 0x6bc19d821108ae 0x219c008860900ce 0xe001802305f2) (w 0xc011c49d0af5 0x15ec001423390ba 0xb7415b8c0484cb 0x380c54a843c86bb)) (q (w 0x21a42018d630ef6 0x1a1c35483d50b76 0x35406b84eb09d2 0xfe41c6839106ba) (w 0x1344283852903d6 0x3cc367843510d6 0x1621aec01106d6 0xd7443140598d9e))) (q (q (w 0xec21e435d80b2 0x16cc7018603067e 0xb843bd8b73057a 0x11a4079896b05ba) (w 0x441b586cf16e2 0x9941ae8864867f 0x279a001c0030466 0xe445b983ab077e)) (q (w 0x9945b883f908d2 0xcec0d7823305f2 0x1b3c001860900ce 0x8ce49c80038022) (w 0x9964b5887b08ad 0x219c43585710e35 0x273c2948b3286bb 0xe9617c88b3115e)))) (q (q (q (w 0xc1d2831d06b9 0x1e8c66142338466 0x8ca1aec5eb0b1a 0x74413242338af6) (w 0x4943048067035e 0x6be00182330022 0x219a0e8c87b067d 0x4cc2f442338422)) (q (w 0xcfc6e983a59abe 0xc0d783f90722 0x22dc00288ac8007 0xcfe0318382835f) (w 0x23821c1c00308dd 0x6121f2c8d1000a 0x106c06943f18006 0xe0c433817d0a9a))) (q (q (w 0xc43740d387e2 0x219a001c0d30e0e 0xd9411a40d38306 0x21642cc8440846b) (w 0x1dec4438a9f026e 0x31c15c85fd110a 0x24421c1c011046a 0x1ee429a8b550ba2)) (q (w 0x10f42208407094e 0x2a7c09b818710b2 0x1dfc3bd875d110e 0xae42fe888510f6) (w 0x4de008890f018e 0x1fac23486470a75 0x34d41b28d530f56 0x243c1c1813701d6))))))) (q (q (q (q (q (q (w 0x17f415c8885018e 0x2afc65541378022 0xe744c98a8a830f 0x21721c1c96b10f6) (w 0xb741af83d3063a 0x17bc545867d071a 0x17f40c383830c92 0x117c09b82b10d9e)) (q (w 0x9420c3c0110006 0xe7439188f1081a 0xb52128c5fd0efe 0x2a2c5aa82690ada) (w 0x442fe855b0c92 0x153400b81f8863b 0x5e15d8cd11aa6 0xb5450982370449))) (q (q (w 0x3ac69d811d0a9a 0x1b3c2ad80d701ce 0x5c12880110bfa 0x39c0758d3b063a) (w 0x44367855b01ae 0x219c0018137030e 0x4de237885f0e22 0x380c2068c7706a5)) (q (w 0x61e3bd87ad0e46 0x1c8c112c40d06a5 0x14fc0a742378f5a 0xaec58a86d5069e) (w 0xa643c287510eee 0x1a242564251878a 0xe7c21e835307b2 0x1eb43e48723081a)))) (q (q (q (w 0x17f40c3877e8533 0x357a0c3c32b0fa2 0x5e409c82510532 0x16419585fd030e) (w 0x35c07180e706d6 0x4e6008821103a2 0x141c2748c6f09d5 0x58c431817989a2)) (q (w 0xee421a852d107e 0x17a4432816b01aa 0x38c02c8139047a 0x11bc001813703a2) (w 0x34b4323823880b3 0x47c2fe85710246 0xb5c16c80111a82 0x4de00885fd0026))) (q (q (w 0x1c543d6805506a5 0x19ba02ac7610ed2 0x19f464485dd0072 0x10242fe81b105be) (w 0x19bc2ee41398022 0xb7c1ba867d1912 0x17c21e801d05c2 0x21ec20485fd0002)) (q (w 0x25a4057405f8022 0x15409c80af86ea 0x21ec09288f700be 0x47c2fe80130812) (w 0x24a202fc1370022 0x49409181350e32 0x4c204805f01ce 0xc02c80110bfa))))) (q (q (q (q (w 0x8342eb8a8a80b3 0x21ec1598adb073a 0x17f403381d31106 0x44517817d08be) (w 0x67c6fa8d1a80bf 0x165c43d89b8826f 0x28bc0be805f0dd2 0x19c0e98883026e)) (q (w 0x2bea02fc0110bfa 0x4e640182dd0cfa 0x1f7432385350af1 0x1dfc1ce86f30de2) (w 0x4e41b583650d9e 0x19c44181d300be 0x11fc00885fd026e 0x17e02c80030022))) (q (q (w 0x8da09bc7bf0d01 0x17f454e877f130a 0x39c07580670022 0x1eb4112413981ae) (w 0xb043f987f90e2a 0x4e415d83651a66 0x74c06b80e701d6 0x58e00885fd00ce)) (q (w 0x19e41a985d7161d 0x1c6416d87af0f36 0x82c4d982410e5a 0x67c2398d1b190a) (w 0x39c0758163045e 0x17f403381d31106 0x24c40a741638022 0xd3c323853f0af2)))) (q (q (q (w 0xe4436a8d4d189e 0x53e1b082bb162a 0x4e40cf82911a35 0x17f40e98163029e) (w 0x35c07180670022 0xc02f801108fe 0x15c416c405f80b2 0xea4230872b0026)) (q (w 0x10242fe86e908ee 0x372c64941398022 0x11843958a2f0b2e 0x17f437484770752) (w 0x53e00881390812 0x53c07383b30269 0x4c37484770272 0x17f402c805f0812))) (q (q (w 0xe41380110006 0x1664be8245128d 0x96a02fc357001d 0x90c5f34139872a) (w 0x180c20b414f86ce 0x58e3678b73197e 0x61e1cc86fd19a1 0x26dc19981390d2d)) (q (w 0xdac1ca81c9060a 0x1d2c2ca87d08273 0x1b3c69d854d1652 0x7262d081aa8363) (w 0xf241f9842f042d 0x442fe8d410812 0x19dc5ae8d9483a3 0x4ac0d483c90cea)))))) (q (q (q (q (q (w 0x4a402c89b7024e 0x442fe84090572 0x27941db412b86ea 0x49c61083c503ee) (w 0x37b400c8c2305f6 0xae40948b65060a 0xdac00885fd0026 0x357c0af83ea8033)) (q (w 0xcac16b87b90362 0x10241f983c91a82 0xdac00885fd0026 0x6a61298d2e82bf) (w 0x17f4009840905ba 0x14444df41b18022 0x56c1f541f78d9e 0x4c1f98d4105ae))) (q (q (w 0x85e1b580110bfa 0x44563832910a9 0x182411642258d9e 0x1940c0422d8022) (w 0x22343bb860b0eb2 0x15c462c822d0bce 0x182400985e10aba 0x11a40b1422f8022)) (q (w 0xe8c69280f30722 0x1784116877e82c7 0x8de00886090026 0x7e403281d30e95) (w 0x4430483c9086e 0x694668889483f3 0xf243dc823703f2 0x18240098d4107e6)))) (q (q (q (w 0x1d3a0fcc4090022 0x440098cf51b96 0x8de3c087af0812 0x8e600886090ab6) (w 0x94c34b81d91475 0x21ec668855b0aba 0x102400886090026 0x1fe423b896683b3)) (q (w 0xf246e582c11576 0x4430480131aa6 0x19421b42418812 0x7e40e4833b03ee) (w 0x4c6a083f30792 0x72620480110c12 0x7e614582690789 0x182412083c9046d))) (q (q (w 0x344211bc4090022 0x27145408d3307be 0x19f42aa4237846e 0xe5411889d28483) (w 0x239400288d28463 0x7342b48b4a8487 0x9161ca89d3070e 0x9462d08b05127d)) (q (w 0x2d941b383611a69 0xe3c69a42538572 0xf341e389b7047e 0x2d940be890904a6) (w 0x191c20942538572 0x1dfc3da803d186a 0x96e58d87770eda 0xc43089eb10d5))))) (q (q (q (q (w 0x21ec320429985ee 0xb560998c6a8583 0xb0416a854d134d 0x178462c88f10ab6) (w 0x84414c81250ae2 0x22ec00288c485af 0x215c002884c85b3 0x217403082a685f7)) (q (w 0x494430886f10be 0xc16b829910d6 0xc7622d88ce854f 0xa9e16b8557054e) (w 0x21ac43783ed10b9 0x2bcc43d80d510c2 0x37942f48263024a 0xa9c1b5817d1ab2))) (q (q (w 0xb5c14c8557063a 0x320c1eb42998006 0xa9e06382b904d6 0xa9c434806110c5) (w 0xae41358d350aae 0x9ae4308235018e 0x168464181db16b1 0x219400280250bee)) (q (w 0x9ac15c805910f6 0x13d45de40598022 0x1bdc2a687c0854f 0x76c57d8d350e5a) (w 0x9458c85a10356 0x35c43280051776 0xb642e6805901aa 0x9626f801104d6)))) (q (q (q (w 0x9ac012845b0629 0x16842f7825a804b 0x1842e6886904f2 0x94008896b10f6) (w 0xc14c88610d9e 0x17bc4c9803c80b3 0x173466488a30b42 0x288201ec6cf0022)) (q (w 0x2eb4137800f05c6 0x217c1bf88650a12 0xf42ad801683b7 0x20fc0ed88a3023a) (w 0x16406a80d700c2 0x1b3c69d80250aba 0x137c001829910c2 0x96008847f05ee))) (q (q (w 0x17dc2d08b05002d 0x67431a82a70486 0x33446a980d70ab6 0x5e008831d10f6) (w 0x1db436885f704a1 0x5c3bf87770f6a 0x94c131821105b2 0x155c6ac8de50bd2)) (q (w 0xc012836b02fa 0x371200bc0110532 0x156c09282c10e5a 0x17842b8821111e2) (w 0x9636781231a76 0x166a01ec55b1b89 0x30d202cc56f08ee 0x166c16f84f70cfa))))))))) (q (q (q (q (q (q (q (q (w 0x2e6c3e284ab002a 0xf43c687750e9a 0x48c09d855b0a9a 0x18443441db80b2) (w 0x17dc121c8610423 0x9418e81db04a3 0x76e00881250aae 0x1c9c12181ad0c55)) (q (w 0x192c3bb4253807a 0x1b7c33d876d0bb2 0x47c129840f11de 0x9418e85950246) (w 0x76c43d81250aae 0x9418e8251015e 0xf20edc0110aae 0x76c02c80e71736))) (q (q (w 0x94121831c84a3 0x4412885f70aae 0x5c00181db0266 0x15ec43340178532) (w 0x1052121c01703b7 0x15d426584f90246 0x374c236425188a6 0x2f6c367886907f2)) (q (w 0x114431825381aa 0x159a12dc8610022 0x1e043db87d704a2 0x11412d8219015e) (w 0xdac692846901e6 0x34c119857d0022 0x96e00180170486 0xfac2d082411221)))) (q (q (q (w 0x441b5886904f2 0x2f6c27483d50b9a 0x23c2120c0d50a36 0xfac6e98575074a) (w 0x1141b583f301c6 0x48c3fe40e38022 0x2bc1708b73035a 0x3494234832b0432)) (q (w 0x38c43341ad86d6 0x5c12d80d3035a 0xb443240e38486 0x38c00181ad90c2) (w 0x9c432421981d6 0x5c10c886684b7 0x16cc07984188433 0x2bc177897505c2))) (q (q (w 0x38c0d6836b01e2 0x219c12182190006 0x5e071846f002e 0x2182071c45b10dd) (w 0x922078c00304b6 0x157c05782e101e6 0x15ec431836b01d6 0x93a078c01701e2)) (q (w 0xe2c4eb820f0e3a 0x21a40d28605044a 0x219428488670fb6 0x4443d823300c2) (w 0x1dfc1c08456835b 0x1814112811d19a2 0x83e00888d3034a 0xe743bf86371689))))) (q (q (q (q (w 0x694112844519a2 0x2b0428486cf10d2 0x47443442198022 0x18410788670432) (w 0x6b406b80e70466 0x216c1978c80835b 0x18463488690572 0x31c63483d6841f)) (q (w 0x6b210cc2b910b6 0x25bc23341ad841e 0xe7469d89c51366 0x89408e8cd108ae) (w 0x2482119c6cf034a 0x3c60788017035a 0x8d43bd8d970431 0x21820d6cc69018e))) (q (q (w 0x2252078c00301e2 0x334422b83dd0c6e 0x1e1c112811d088a 0x86600881a50c0a) (w 0x22c2023c36b008d 0x24ba11ac0610e22 0xfcc1204243815e 0x15f4234824304a6)) (q (w 0x8d41b58b7101e6 0x1142c886cf0432 0x866092851b0022 0x2be09180af008d) (w 0x42099c1330e71 0x4ca10cc219119a 0x86443041339ba6 0x866001801701e2)))) (q (q (q (w 0x219c2f0802504c9 0x2792057c125015e 0x334422b877b1a96 0x236c0d28225023a) (w 0x4409988c900c2 0x35e06b80e701d6 0x6544d387b304a1 0x316401282d50ab6)) (q (w 0x35a012c6cf0bc2 0x3ac01288c9041e 0x9416040af815e 0x15c40c981ad11e2) (w 0x86405788bd0bc2 0x9600b800301e2 0x15ea057c01108fe 0x11418e851b0f0e))) (q (q (w 0x11418e82110022 0x11a431940d78022 0x35c43040e78cb2 0xc00b8025015e) (w 0x4430280e681af 0x21c46d40e786d6 0xc073806106d6 0x137c06b80af002e)) (q (w 0x6945868632802f 0x217a043c0110c0a 0x944378709002e 0x2be22d8384802f) (w 0x2bc001801710c1 0xe413802501ae 0x5e008860509c1 0x3302012c4430005)))))) (q (q (q (q (q (w 0x207a057c34906f6 0x217206bc003128a 0x4740b14025804a 0x94011886681d7) (w 0xc269885e8047 0x21ba078c85d004b 0x60a099c0031296 0xc12011c8670046)) (q (w 0x11c40b4416381aa 0x65640a80028327 0x3540848bcf108d 0x8c43541ad8006) (w 0xc843ea81488047 0x13445da898910ba 0x83e00188650a1a 0x8ec4ed84d51411))) (q (q (w 0x37040ef86d3001e 0x1aa409988a70d72 0x21720dfc5a5037e 0x8c27281bf0936) (w 0x21720dfc20f0b9a 0xdac07541338266 0x15c421888a31136 0x8c00181bf0266)) (q (w 0x3ae008820f0b9a 0xc840f586c1084d 0x14e4001808910ba 0x4c439d40eb81d6) (w 0x6fe01181338006 0x11fc07584df0b9a 0x1a5c16e420f8022 0x846001813105b6)))) (q (q (q (w 0x86628684d11ac1 0x9b437a85691952 0xccc10883610462 0xc1bc814f132a) (w 0xae426f85cd0046 0x83c07583950dce 0xae4094821081d7 0x83e075885e829f)) (q (w 0x896254805b0881 0xfda118c9cd041d 0xd2401e42358316 0x604254805b0876) (w 0x1e0400181310bce 0x31c2f0877f0eba 0x16e42c8571164e 0x16c48f86ef1151))) (q (q (w 0x53c12789350122 0x6b42ae85e1108e 0xbe426f80030d8a 0x16e00880230252) (w 0x24cc1c6835f0331 0x15c42ae88f1029e 0x16c048c003128a 0x8c11880eb09be)) (q (w 0xc221885d0b9a 0x16c1a3886480b7 0x20fc1078003128a 0x16e001820f1266) (w 0x16a06bc18b01ad 0xbdc2e680230aba 0x22ca02dc5cd0046 0x1e0401e40eb837e))))) (q (q (q (q (w 0x4ce099885e8333 0x4ac00c41ad89be 0x217c43080030262 0x21944e681ad0046) (w 0x3ae02d80ea8033 0x260c0d6c1ad01a5 0x6b44a282351956 0x219400180190112)) (q (w 0x2b14028843c8033 0xb745e480db07aa 0x6b602d886a80a3 0x2bec10882bb19a5) (w 0x6ac2058a8104da 0xdac26f88610b42 0xb3c07a41ab8aba 0x304000803506a6))) (q (q (w 0x3d40d4821081eb 0x4c4204855b0362 0x6ac43081a98006 0x34342ae836b09be) (w 0x6442f81ad0022 0xf1c1c683088357 0x2174190819502d6 0x147c1b58a81039a)) (q (w 0xd2c02841b18006 0x177c41f881315e6 0x5ac0c685e9078e 0x21741908083032a) (w 0x147c1b584090362 0x34e2028c8610006 0x6ac43380510e0e 0x4402d885f035a)))) (q (q (q (w 0x6442e40518032 0x123c06a81488033 0xdac00185230ab6 0x166c25187668357) (w 0x15742a681ab0ade 0x148c0ca816b0112 0x34c0d5c0030642 0x273400c805110be)) (q (w 0x31c217401990ca 0x316445988991152 0x35043a540518022 0x226c0d483f30c72) (w 0x6b45b88b151422 0x156c0288bc706d6 0x16c2b8855d0bc2 0x64367801109be))) (q (q (w 0x4ae09581d080a3 0xc09888991152 0x15d40ae87d28353 0x23c41e384690aee) (w 0x5761ca836b1a4a 0x6c601181a909be 0x34940af82170499 0x6a41b581b11136)) (q (w 0x14600c80510046 0x1b7c3b68d410f21 0x2d5420486470792 0x2444528a111136) (w 0x6a602d80110ae2 0xc098812b10c1 0x6a4011886701e2 0x1441dc801909be))))))) (q (q (q (q (q (q (w 0x31c593899280a3 0x31e2b88c5901d6 0x170458a811d1325 0x316406388a51132) (w 0x137c02d80030ae2 0x137c0ae885e818f 0x640288435018e 0x24442e405190ba)) (q (w 0x6426f80511306 0x2465c6886080a3 0x31e00183210022 0x2184409829502bd) (w 0x5ac0418025079a 0x147c0ca818d02ae 0x31c43380030642 0x960288019035a))) (q (q (w 0x6ac2ae8935108d 0xc1908523032a 0x18640e58664818f 0x274175814901fa) (w 0xb44291832105f2 0xc012805b0112 0x32fc4e840eb80a2 0xa541c886370aa6)) (q (w 0xf341e38d25051e 0x20fc40988690d9e 0x149c041815701d6 0x5ac063802310ce) (w 0x9429182d1032a 0xc02883210032 0xc8404881ac8047 0x197a012c0110006)))) (q (q (q (w 0x134c43380250a46 0x14419080190046 0x219a00cc8650006 0x6417b4023919a) (w 0x219400c80110046 0x4c409c885c8033 0x9627980238006 0x13cc23f885f0032)) (q (w 0x31c2028c0110032 0xa041c4d10212 0x1434048c83f01ae 0xc00c855d05ee) (w 0x144c43340c780a2 0x2f3c06a814681af 0xc48c89450122 0x31c00c800301ae))) (q (q (w 0x218a028c85d00a2 0xc36184590ab2 0x24641f801900a2 0xf1c1c686690619) (w 0x2443a4891b06d2 0x5240b580d50dc6 0xc8428b8089124e 0x6400180510d86)) (q (w 0xa7c2de88fc8123 0x4241da83ff0336 0x1a2c1658c0f09ce 0x7a451b8149084e) (w 0x178c5cb87c7027e 0x13440ca8b810ede 0x16c2c882f70a1a 0x1b0c1908011000a))))) (q (q (q (q (w 0x31e00c800300a2 0x54418681e30769 0x1b0c16684d91c1e 0x16c5be87bc81d7) (w 0x6400180510d86 0x5ac06a8a0a81e3 0x1b0c19089270292 0x3f600c800300a2)) (q (w 0x47604880c710cd 0x246c3a4836901f9 0xc8408e80f1124e 0x244063800300a2) (w 0xc04880c701ae 0xf3c18640c78032 0xac404e84bf019a 0x2240a489270d86))) (q (q (w 0x1d6c5c0409d8642 0x2761bf809c819b 0x2743a283cf124d 0x64001805b0642) (w 0x87206bc0c700a2 0x35c60687bd100a 0x144190805b013a 0x27606380190006)) (q (w 0x65c493808901e1 0x22606380510006 0x130c0ce891d11b5 0x266c0f484270442) (w 0xc840c5809b01aa 0x1a8204dc2b10d86 0x6e437d85a70c1e 0x86c16684d9009e)))) (q (q (q (w 0x26c1d387bd027a 0x158c39b884f031e 0x14436183210d8a 0x10e417b88bd018e) (w 0xc28685130a2e 0x16c00c8005013a 0x1434066404f8022 0xeb417b87f68137)) (q (w 0xc00880910136 0x31c028801900b6 0x144c044404f809e 0x660018019009e) (w 0x64658836906e5 0x11fc012885e809f 0xbda012c01109e6 0x371c49240518a1a))) (q (q (w 0x178c2c5854519da 0x440028b131312 0xc2688bbf172e 0x1fec28e405b8d86) (w 0x13c41f40898212 0x22465e8e0b01aa 0x140018c0f0b16 0xcc00484d10022)) (q (w 0x1b0c2688bbf0092 0x12602d80030bc6 0xd7c027c9171025 0x6400180dd02ce) (w 0x382c274802b1956 0x2624607858b0a8a 0x1402d804918f2 0x13445df85e30022)))))) (q (q (q (q (q (w 0x217c01286c30006 0x44002835a804b 0x9417b40498006 0xa2c6bd402590ce) (w 0x94235405b8032 0x254a012c00300a2 0x3494234842b0722 0x6436780170a9e)) (q (w 0x94433401780b6 0x1b140fd8146804b 0x63428980110032 0x232028c003004a) (w 0x5e40868c09007e 0x20c6ef8073177e 0x51400c84d1004e 0xfe001818d0a26))) (q (q (w 0x1644431833b002d 0x641b5804d09e6 0x144c0a286c3007e 0x940288003031a) (w 0xcc023401788d6 0x41400c8db1001e 0x5c06a800301f2 0x5e00884f308fe)) (q (w 0x218c1c5826110d1 0xdac011883f0ac6 0x5c00180250a26 0x13cc23f84f30032) (w 0x53200bc85f0022 0x4402180770082 0x912011c0190006 0x296416c889b085a)))) (q (q (q (w 0x17d427980030a2e 0x9600880190c12 0x12342a086bf10d5 0x1421184fd089a) (w 0x6400885ff0bea 0xfbc2a0403f8046 0x29643fa86bf085a 0x440028019007e)) (q (w 0x2ed40c88a58807f 0x17fc302813109a2 0x11e00180190022 0x11c08d818d007d) (w 0x8c012814b0292 0xfd443440258006 0x21ac21080478896 0x442ff86050bea))) (q (q (w 0x182443080170032 0x1460088019002e 0x17fc001807f0509 0x218402dc0190022) (w 0x1ce00c80110c12 0x218203fc07f07c1 0x1cc435805107c2 0x7ec01285ff0c12)) (q (w 0x5c00c80110d8a 0x2c1c1f040258006 0x64103801080a3 0xcdc10089d280e7) (w 0x145c16c889b1172 0xc09880250a1a 0x6400b860909e6 0x12342a040258022))))) (q (q (q (q (w 0x1cc21082ad089a 0x14001803f00b6 0x2f4a01fc5f50022 0x17c2011c5f50046) (w 0xcf40118051038a 0x6400885f5000a 0x1b0c01f80030d86 0x5c00c801119e6)) (q (w 0x145c4304023804a 0x5c30480030046 0x5e42f80110032 0x2d5443d82b31325) (w 0x62c2a480d50032 0x108c27e8569002e 0xf42011c0030a2e 0x21aa012c0030236))) (q (q (w 0x5c01280210046 0x145c008807705a2 0x111a011c8670006 0x42416184010cda) (w 0x2400b818b0a92 0x108c27e8c0f00ee 0x4400280030a2e 0x322c4e040258046)) (q (w 0x9400c802310ce 0x34ec63e402390d6 0x1e044318afb0cea 0x82c1cc819f0b96) (w 0x640e981d719fa 0x9407c8be4804b 0x21741e1800f017e 0xb4428b80170316)))) (q (q (q (w 0xc16889790006 0x21746458018804b 0x44279847f004a 0x8e433802310d6) (w 0x12640808a850801 0xa6c5a68541181e 0x108435f85170012 0x1c4402480228013)) (q (w 0x1d042284023802e 0x8c00180170a2e 0x8c38880168047 0x4400c82070047) (w 0x3c03f8046804b 0x945f684210012 0x17d40018517000a 0x4400c80230c0a))) (q (q (w 0x662004c0170e22 0x218443581ff045a 0x6463489610012 0x5c4c184df0022) (w 0x5c17b89828047 0x44279847f0046 0x1f640a2402390ba 0x13445da89890432)) (q (w 0x142ae89330a1a 0xc00480170022 0x5a011c0230b22 0xbdc01180259306) (w 0x4340a44023804a 0x18bc60789891c16 0xc7c28684d10bc6 0x14001859105ee)))))))) (q (q (q (q (q (q (w 0x8c00480170022 0x2600b871110ce 0x5e4328bc710bd 0xc09881391159) (w 0x2400b40238012 0x5c099846e802f 0x256c01e401789be 0xaf44df8d8f0076)) (q (w 0x156c1c888750cfe 0x4c42f084631a4a 0x961b580190006 0xaf41ef848118c9) (w 0x69469987e905c2 0xee00c80030262 0x11fa00bc01710b9 0x51a011c0110046))) (q (q (w 0x26dc20280db0e92 0xc140b18393071e 0x147c00c841106d6 0x8c42f800310ce) (w 0x4400c86c503f6 0x21ea00bc85d002e 0x8e0018131030e 0x7a01fc00910c9)) (q (w 0x1dec43b89e50602 0x15742318023024e 0x64094896118d2 0x8e1688860803f) (w 0x12643480478006 0x218443586b91585 0x16e42cf805190de 0x1ac4e18859039a)))) (q (q (q (w 0x3204169824f0742 0xae402481a518fe 0xfc00f801912c2 0x2b6a00fc4df0772) (w 0x21dc42c8d9d044a 0xd94127812700d6 0x1260a7801912c2 0x1940c0841b0079)) (q (w 0x1c541318757041a 0x49c4e181a30e4e 0x4c402481cf05a6 0x6415c81290006) (w 0xee401f801f0aba 0xb44434401f89be 0x7c4c1404990c2 0xb444724017802e))) (q (q (w 0x15340f0401f918a 0x72411781f7043e 0x178400c80030262 0x5e00b885c80b7) (w 0x76433f8a830471 0xfa035c42904da 0x5e00880170a5e 0x311a039c5231315)) (q (w 0x29a03bc6a90a3a 0xdac027407f8966 0x306a027c01910ce 0x90c1488d9d01ea) (w 0x10240fc855b046e 0xdac009801705f2 0x6401f80030262 0x1bb41f140838022))))) (q (q (q (q (w 0x12d40f78493092e 0x194470385e5144a 0x24437886b0113 0x20c00182d10312) (w 0x219c01285a9008e 0x13c01f801705f2 0x39c03988be804b 0x4401f80130032)) (q (w 0x1ce00181890212 0x94039803b10d1 0x4401f836b0026 0x208a012c83f009e) (w 0xa2c40d823712ba 0xc4c1c683c5052e 0x2840218041047a 0x1fc348869f12da))) (q (q (w 0xfec62384eb001e 0x6346ef83270a3a 0x641dc80170212 0x9428f836b007e) (w 0x20fc354800305a2 0xc28f878710d2 0x9601280190022 0x1a4434f8d6912d9)) (q (w 0xfec19384eb001e 0x377c084851f0d52 0x156c02d40438006 0x13e01f801705f2) (w 0x10fc2e384090129 0x1e9c254806507aa 0x206202dc03f0032 0x13c437805b0e12)))) (q (q (q (w 0x219c3548025008e 0x1ce027886e80b7 0x4c4476806b1a59 0x1ae01f80190006) (w 0x2403980890129 0x1ac0018189002e 0x15c40c2406b8b52 0xfc02d804700d6)) (q (w 0xc1688867004a 0x4242918146808f 0x231202dc18b063e 0x16c38488bf0466) (w 0x5c17c800310be 0xa340f0406b8032 0x15341d589df04e2 0x22c43d3806507b2))) (q (q (w 0xfc00b82f91032 0x1ac02789cd0032 0x247c4c54065804a 0x1ae0c481091152) (w 0x2314043873508c5 0xad402d8709117e 0x5c00c806b063e 0x624008803f0026)) (q (w 0x9442f405b8006 0xf4c39083a680d7 0x1c24472803b06be 0xfc0848013056a) (w 0xc18f81890022 0x16c035804f002e 0x11c433802500ca 0x52c60088f4808f)))))) (q (q (q (w 0x24cc291831f017a 0x211c00180171092 0x283a02dc025008e 0x219c02d8847009e) (w 0x163a023c025008e 0x1b044b987070a8a 0x1dcc459859f0226 0x6941c589c50b72)) (q (w 0x4c00486071152 0x223c28f85910032 0x1c5c6ef83d50212 0x9402380170006) (w 0x1672004c011007e 0x1c1c25888b70e66 0x147c0218077071a 0x1c5c6ef8109111e))) (q (q (w 0x9402380170006 0xec1af81928087 0x4421a80131162 0x1c5c0048043007e) (w 0x223c00b81091bbe 0x20fc0128003008e 0x5e433855d0013 0x56c1b687d116e5)) (q (w 0x224c07985650486 0xe2c43783770032 0xddc00180170a3e 0x5c38380090032) (w 0x13 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1245237),(2,17114521721),(3,2040039),(4,117104968212533),(5,127008962437172),(6,9187446923794593243177),(8,983093),(9,66527433515093),(11,123159597350965),(12,434216),(15,9371905340286178197576),(16,14429438073),(17,125908376821832),(19,123709488275657),(20,100609676443681),(22,123709488177236),(23,1108011415368032308),(24,972894629849505844),(27,3099287206958400061444),(30,27381211214),(31,704565),(34,123703179010133),(36,117108256833608),(37,12953264180),(40,1017904783707390024),(41,3837138962656105013255),(42,5943003535624355665485093599854596),(43,1843320),(44,3837386691425358962720),(47,70126220951342271513641092),(48,15369674953),(52,2109625640724954896890133483814928),(54,15369674824),(56,79723788034088),(58,84121834545192),(60,110510113611816),(62,689131016531525672),(64,557138307089100190409538191400),(66,110511187370000),(69,136901613223976),(71,7969952819276588195880),(73,1148555359436914878),(79,2040053),(82,932347388990988431),(85,108312969494662),(86,76775866442592694123528244),(87,4686017985807777341508),(88,572024230267854903),(89,7637744768020833730696),(90,74357940935341591244529716),(91,2576168106352676887119549243392032),(92,7859182271294428389428),(97,77078282337941882249027756),(98,155037179543579),(100,3837377657284981891077),(101,1121523865061089332),(103,74357940782199960312643636),(104,1044961022799355956),(105,1032288),(111,972894631594532916),(112,184665178854596613),(113,1736830),(114,2089024),(117,5152264411579645568767187355852840),(118,136902620020800),(119,117658213949526),(121,69823350931503),(125,609140250887782074881512988724),(127,86321663205428),(129,117107988783156),(131,1031410636598706216),(133,66527366520909),(135,117108257234996),(136,86321663090740),(138,117108525670452),(139,117107988668468),(140,572010484225024017),(150,1416262035217067225583749366279567945563971608),(154,2109618213084866758569319096033284),(155,990388907281792193805437779986),(170,4685936918266175275037),(176,8449590688689537269908),(186,8449478081654073696308),(187,2089056),(193,1843326),(208,463926289976598566),(215,864760405808562240),(218,95118829191208),(219,2089080),(221,90718635196456),(222,125905154768936),(224,125905692565556),(225,125905155432500),(227,1026915284114505769),(233,4685941425711475925000),(234,8486403079601895841820),(237,786496),(238,222854899623069649558040739865),(239,1108012517094187048),(241,100617059360808),(242,96218475716648),(243,127005338427432),(244,100616522227752),(245,127005875298344),(246,1148544912062472232),(248,609136625549358421578225959044),(249,9076667382909312073768),(250,819750800901324841),(258,436900845800923153),(259,126451958226985),(265,91820295004200),(266,833265998501306502),(273,8560118009300832780328),(275,8560118003803140194344),(276,8560118009300832550952),(277,604179119931968313305472819273),(291,2039893),(293,75263602088707107264299143),(300,1071984268623061157),(302,65287897924442826560651409),(307,4095636594410358448172),(308,468430990793498671),(313,1148536116775297181),(315,4685941425715099918383),(316,126459139006569),(317,9150598488138068787264),(318,75264081852691054882660404),(319,572013784035090494),(320,8707903660213207859240),(323,12952436760),(329,123155772080213),(334,106114751782952),(336,1040432680737505320),(337,16712015912),(338,12483698833),(340,3800452665382795665449),(341,574473698252265859756737200168),(343,311992023466450110261653766217),(344,12953460776),(354,12282388532),(355,12550823988),(356,12013690932),(360,125908377215129),(364,900789202827526216),(370,101716839407668),(371,1031448024693006549),(372,103916265316404),(374,846777896022474804),(376,9002857885867223187508),(377,9002839868169239298100),(378,9002857882567748780084),(379,1736801),(381,702630819223224348),(382,123708480487488),(387,35738087776288),(392,1013427026428895284),(395,101717106917416),(396,101717107744820),(397,58034047723711092918509592),(398,14228111444),(401,106115556941876),(402,959350290225102872),(405,69825901109295),(406,101715093651496),(408,136901614051380),(410,7969952819276588228761),(412,959382182505267252),(415,609131486839312320218980884497),(416,9150449853405433364521),(417,7951016556957226502676187510800430),(418,14905752932454842638377),(420,8523472967),(422,2662693),(424,35737148006417),(426,534855084593068139745034706969),(428,432397796801888332),(430,40878588658345833742912813246712455176),(446,103916399468596),(465,572013232131653692),(468,3800421132488487018521),(478,9408911450314413629510),(484,57179772624966),(498,1008875593884500054),(499,802215371738732613350342164484),(503,127008962699471),(505,69825901289551),(510,9002839860471584153652),(533,4685905389770248912958),(535,314473344080171035315707240492),(537,74355948497810652570968104),(548,136904835899432),(551,9408884439712907468966),(552,1835164),(554,224306412503116),(557,2089172),(561,69825498636350),(572,1013430326977044532),(573,950360687451996212),(574,9002839860471919697972),(575,8456708182),(578,106115287646248),(579,1035897191648772182),(580,9187586551327168593960),(584,968374534258720808),(586,1031427681042202664),(603,257521753346225520739598147605),(604,116560447152182),(606,968380035039068212),(607,8560118009300698333224),(609,15638241320),(610,9187586560124268249128),(614,1121523864993734708),(621,119989097514885949906165778),(628,118761551593620),(638,122060287959238),(654,1098998720098902164),(660,15638257704),(661,977347095474798616),(680,572014332582895624),(688,1112492474402766900),(701,1843264),(708,136354542051413),(725,9408839381174766108724),(726,4685932415214894374937),(728,15089828488004130512916),(743,1013428127953821748),(745,722988418703555085364703068164),(746,1148544912062988454),(752,69825498636335),(754,140203236565158),(758,118761551192116),(761,1013427026496037017),(771,7084238830028674629696),(776,16443416628),(778,16443547700),(781,972894631594500148),(782,103915527053364),(783,9408879935012694573097),(786,959370087005102132),(787,1121496923536261172),(788,1031448572635545640),(801,71939646583255715068379311),(802,38387896039554180803002384),(809,7416460413525533196328),(810,7969952822025031721012),(816,9002839868169843277876),(817,222657614921806),(819,604172774658092072706648473652),(824,7859159749997756579892),(834,8214690355568160367837084209479712),(838,4095636603756207259692),(839,2576168107864461350941290377101356),(842,8449437545956878884916),(849,224854490456110),(851,1022418281489924148),(853,16710942784),(854,8560118007649551155240),(855,7969952822025367101492),(857,117107988676660),(868,12483698728),(873,1040457422299570216),(877,7859141735599918260276),(878,8412152194057900466201),(880,74356280539203979342659716),(884,4464472393944773500953),(885,136901949841460),(895,572009935006244926),(897,7969930299079226761256),(911,631424986976031819071848169606),(913,222652312633348),(914,84122639843380),(916,959382182505422900),(920,7859141735599247138868),(921,14966317118),(926,3252501),(931,3252503),(933,3320765255823988736044),(938,3350811),(943,959370087072161844),(946,3252517),(947,88520953921552),(949,2039904),(952,4503229787092090940668270696914985),(954,3350823),(955,216057927548972),(956,14646976032994075500562),(957,217707194990636),(959,222105241501740),(961,572024229395554366),(967,106115557081140),(968,216060075294796),(969,68010047175511386971242548),(970,69521425955105633276846121),(971,110510717607976),(972,30829748465705265861550086),(974,1278037),(975,35738289135648),(976,1835093),(978,8449437548705657290792),(980,3252549),(988,222657145061452),(997,118211795427380),(998,216060880781411),(999,2109578588423922127133101053329414),(1000,69823350923296),(1005,436871705521192977),(1008,127007486189734),(1009,127008962355252),(1010,3285359),(1011,7859258841836291145780),(1013,571990141984759834),(1015,73751411773992799587835956),(1016,9187523500929902125108),(1018,1026930674324283433),(1027,7969822190145161551924),(1029,67074571878445),(1030,9187509990130280988712),(1031,1121513418693992488),(1032,76775866302980553905963060),(1044,77078282130749906077515828),(1056,9187586561773334364313),(1057,1107986125392388148),(1061,572013232131637303),(1080,959367336950964276),(1081,968391031363395636),(1084,1031424930250530868),(1087,490947338857463852),(1092,106115288719412),(1093,689132662241525788),(1094,4095636594410358423596),(1096,4990047223805073543605530114949160),(1098,314468205850280762412575965228),(1099,31435650370179563595833361),(1123,5608481308422950846488),(1126,123709286195287),(1132,9371959417022582866041),(1144,8523595838),(1151,855785096552194183),(1157,9002857885865813893172),(1161,8560320691626237272116),(1169,1040450275608510665),(1180,12214525977),(1181,833250047327371304),(1182,86321931657268),(1184,3173087706696705425412),(1188,8449568153646620778548),(1190,9002853371271070253108),(1192,67706597951743497194602537),(1193,36875927229899889306877996),(1194,1148519072331612332),(1195,959372835784204340),(1207,69825498669118),(1209,1108012517094449353),(1211,12953509940),(1212,14228357217),(1213,118211794599960),(1219,1107989974219956276),(1221,7969898751338826858641),(1224,1121498015665127448),(1226,571992890495352870),(1234,3800358072196287201305),(1235,4095636601008770613294),(1240,75566940623001156706558099),(1248,100066027905078),(1266,218254266122244),(1270,136901614297140),(1275,8412616117598292582454),(1276,1040432681274720422),(1277,3837251556495415623705),(1278,35737349365785),(1282,38386715538020300755558444),(1283,2039872),(1293,2109620692289712716710386317246500),(1296,972895730301067411),(1298,140203236565190),(1302,8560320698775009263749),(1303,328785314934104084),(1304,1121523864994226360),(1314,12818833502),(1319,896273507364388902),(1321,1108009218291196117),(1324,1035937873579024425),(1329,9408947490108965699750),(1335,4058752127208035786790),(1349,8523726910),(1350,819740898450972726),(1351,1035913683047817277),(1352,900805692213436477),(1354,125357748330601),(1357,7047444454062500708488),(1358,31131979875570177766735876),(1362,387339255975821316),(1368,25389360799403214108672004),(1375,106113677893648),(1384,4464575966839121977352),(1391,314456114820962973672685223952),(1395,70125556787483129102409863),(1400,3837386676580274069545),(1404,8228234233164321685644),(1406,3837386693622905561120),(1407,382828510462550021),(1410,3837386691975785865248),(1411,70126220946839223790018693),(1419,906210194384828244073138995238),(1420,9371981942711529709673),(1425,572024229395554336),(1429,3837377671030823395333),(1430,468430992873914404),(1436,212949263467218826628199448582),(1437,14631444681),(1440,69825297129527),(1447,2039934),(1450,8523726942),(1455,468429893161033801),(1459,12819341489),(1460,311992023466418580665611681865),(1462,292766964148076561),(1478,455617247499285297356117565513),(1487,1121522215726686392),(1494,972894630990553221),(1504,436884902143926289),(1507,572010484829003831),(1515,292768064666312729),(1530,7563957791726800871560),(1532,70126220906302428560302216),(1554,1121522215726538905),(1569,1013431976379072665),(1571,1031444175731146949),(1580,69826371133527),(1594,544996034964398118),(1602,3837386660635610390535),(1612,4989943235330579381096770515427401),(1614,3800484190580187258921),(1615,454917443333464069),(1616,463922444773285961),(1617,950316152532951113),(1621,1278049),(1622,109961632555080),(1623,8486204919017993150497),(1624,571992889958408224),(1628,67103352950413652806238343),(1652,727940178971566247382023061544),(1654,117111478493317),(1673,436884902143983641),(1674,38387232159441056772317225),(1678,117112150016204),(1679,38387232159450402621153321),(1682,8523710524),(1693,572024229798355023),(1704,3837283095438514528281),(1711,1819524072808636460),(1713,67076987822125),(1714,1040455223880638677),(1718,8596975459853730431112),(1742,468400752277233669),(1751,7248289851),(1753,1148522370866495654),(1755,35737148137504),(1757,436884901003075609),(1759,65288783381669163500634128),(1760,140203236565127),(1770,1824004580007124998),(1777,351312659859472413),(1789,1031443076219510932),(1795,9408879935014238273736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x218c004857b002d 0x26008803f0026 0x181400bc6090091 0x2400c80110006) (w 0x263b38dbe8007 0x662ab800310c5 0x6443388cd007d 0x1e82001c0110006)) (q (w 0x15a43b84011808a 0x9600187ca8033 0x9f201dc0031019 0x2d201fc0030a4a) (w 0x311c11d80438006 0x1f8c1f781df0c52 0xc30a86bf0b4a 0x102400d8134808f))) (q (q (w 0x3a024c3a9145e 0x104027c6b307fa 0xac44898223097e 0x1060de86150986) (w 0x1ad4001808b0989 0x7a4359405b8a16 0xb1424a87a51122 0x19604581bd0d6e)) (q (w 0x1ae432800312f5 0x130c08380d10711 0xbcc039c2c70006 0x43c19686a705da) (w 0xc03bc1bd0c2a 0x52203fc06b0636 0x19541fd800f00ea 0xcb428f847b08fa)))) (q (q (q (w 0xc0de8615021e 0x4544a6823a8107 0xdc4446882504be 0x1b4c31a8d251b5e) (w 0x10bc2bb88390502 0xc94545880b11e2 0x6f436786150b52 0x20ec4168003072a)) (q (w 0x1ac03f88670106 0x20e001828680ff 0x94432407f80fe 0x153411589a6804b) (w 0xaa41cd80878ab6 0x181c304846316aa 0x16a42b88bc7116a 0xc08784df0c2a))) (q (q (w 0xadc0ce86708113 0x22340e789950412 0x202c1af836304ce 0x1b3c5458d1f0746) (w 0x5c046c003072a 0x11e422e84750b52 0xc28f810f1bf6 0x217c436808910ce)) (q (w 0x20c413807f004a 0x960018040802f 0x1cc4353807305d9 0xc02580768083) (w 0x1ffc2ad879080e7 0x2bc41c980778c9e 0x1024537856f0ad6 0x1fe30481d70552))))) (q (q (q (q (w 0x18d437286a30079 0x1b34061825f0ce6 0x11d4245871f03ea 0x370430f86b90ca2) (w 0x1f8c7038a250bca 0x21ac43780030c1a 0x13cc16882f900fe 0x9a403b408988fe)) (q (w 0x29bc2b7856b15e2 0x18240eb82a90812 0xce42df867080ef 0x19cc31a86e506be) (w 0xef42d586cd0186 0x100c249848b0e3e 0x370430f86b90ca2 0x1f8c3068e07144a))) (q (q (w 0x22445b80771166 0xb44025810f05f2 0x8c001847f09e6 0x5c069801700e6) (w 0xc0e18a2c802f 0x209c00b886c8047 0x4643cf8644802f 0xe54689817d1016)) (q (w 0x1ce00b885f0d9e 0x1de164810305e5 0x88c15581e5009d 0x1cc24282b11226) (w 0x6f417c86150986 0x1b3c69d804f8006 0x2e2039c8670b9a 0x22cc6578089890a)))) (q (q (q (w 0x11c02785ad1646 0x1b3c00b81bd0262 0x2372027c00300e6 0x13e039804f008e) (w 0x22b424280b901dd 0x1cc02788d10b5a 0x13e0018017037a 0x202c3c180b71a25)) (q (w 0x1ce367839502fa 0x222027c04f08fd 0x49402740898006 0x2a445eb404f802e) (w 0x173c1ca88490123 0xc03088bb05b2 0x219204ac06105fa 0x10aa04dc0030b9e))) (q (q (w 0x13f420183c90a6a 0x15a404d884d0a0e 0x2542c883951682 0x97c446409b88fe) (w 0x1b4c31a823b1b5e 0x4544a688d50502 0xc0de86150b9e 0x213402381d4813b)) (q (w 0x120c04d85fd013a 0xe545a080b11016 0x25421a847f0d9e 0x2f5c1ca847e808f) (w 0x13c42f804706e2 0x4940278711002e 0x1da023c86d002e 0xd2459c404f8006)))))) (q (q (q (q (q (w 0x230468a8cb10fa2 0x223203bca5905b2 0x121c545879f0aa2 0x12dc0eb81cf0602) (w 0x36dc03b8067145e 0x1de0018a590242 0x32c43e8868f1681 0x179443740958d9e)) (q (w 0x182451784b7039a 0x17346db809505b2 0xc2d4806100ee 0xafc43f86e480ef) (w 0xefc1e083030cf2 0x2694568823f0516 0x214a04dc06703ae 0x235446e809d8b9e))) (q (q (w 0x5bc0be88610136 0x73c4fd409b8006 0x202c1b183c1111a 0xe5442580b10aa2) (w 0x1824033847f0d9e 0x18404d85cd10c2 0x22ea03bc0770b52 0xc42488bd0b9e)) (q (w 0x5c03b80468137 0x4da03bc017024a 0x19343ff87e50f9a 0x1b3c2a88a8b11e2) (w 0x75c0e784870143 0x30425b830105fe 0xc0338609145e 0x74c11f8ade814f)))) (q (q (q (w 0x18240eb89a515a2 0x5ec43580b580ce 0x16a426f806d014e 0x174c1a683e8816f) (w 0x2a46a8801d08ca 0x75c4d28ad1016a 0x7600180670c12 0x219c00e809d11a9)) (q (w 0x137c03680a7016e 0x7623f80030b52 0x276459871111b9 0x2d40d7871107c9) (w 0x740b8816d013a 0x1b426f85a9014e 0xbfc050847e803b 0x30425b81cf0602))) (q (q (w 0x182426f85a9145e 0x742e6806d00ce 0x54c0f8409d8006 0xc8c0b081650086) (w 0x8c3f18615022a 0x1afc1f785a50c1a 0x5ac42f883f0006 0x5c40ed402390ca)) (q (w 0x7600e809d0046 0x5a011c2e714a5 0x49403b8047003a 0xc3e74017802e) (w 0x180425b813a803b 0xc0be806703ae 0x5e00b886c8087 0x43c025893b0081))))) (q (q (q (q (w 0x1064138003037a 0x11e001861b1055 0xc361810f1021 0x217404ec82700ef) (w 0x28600b8865000a 0x357a053c01710b9 0x15341e3801f0cc6 0x25541af8db700b2)) (q (w 0x230452c81c10052 0x21c430386250632 0x137c2d4804b05a2 0xc9400182c50016) (w 0x21a00fc0410b52 0x182462c85e1171a 0x1660018319021e 0x70402c895510dd))) (q (q (w 0xb1430a88710632 0x219c00f88270006 0x28400b80a70082 0x1060018310803f) (w 0x7e053801f104e 0x88c1138b6711fd 0x16600181e9062e 0x13c00780878986)) (q (w 0xb1418b89490c2a 0x28600181bd092a 0x1d1c07b8001025d 0x1f443bd80c10e7a) (w 0xa45178db71962 0x137c42f80018006 0x1b4050895702b2 0x5c053847f0006)))) (q (q (q (w 0x417d40a9803e 0x103402a85d28003 0x3844358aa50072 0xa451780c10002) (w 0x12f2000c00300ce 0x2134423888902ea 0x8a01cc003058a 0xbc45740238d86)) (q (w 0x219400186c30046 0x1b400080390aba 0x2c26f85a90152 0x5c00f80a70142) (w 0x12443540018006 0x13b200bc0030052 0x1ba41ea85971946 0x22cc02484090752))) (q (q (w 0x18542d48957022a 0x32ac001800b09be 0x13cc09885910a62 0x40368017086a) (w 0x7c053800b0142 0x76c00185a909be 0x16a4000806d002e 0x29c050800b09be)) (q (w 0x2962000c003003e 0x2c050800100c2 0x64368003014e 0x5e00184cd104d) (w 0x7e43280010c42 0x2184433804310d5 0x18400385a910ba 0x4386800100b6))))))) (q (q (q (q (q (q (w 0xbe5a780008047 0x7e00f802310c9 0x7e00f8a070001 0x7c0008bc70ed5) (w 0x357a011c85d005e 0x115435183c71b76 0x15342ad86490f72 0x1b3c0be8c591a76)) (q (w 0x22c012882c8073 0x9600180010076 0x9401785710551 0x1aac00f806101da) (w 0x7c09280010046 0x8e3b58000803f 0x209a00fc85d003e 0x9600f8001007e))) (q (q (w 0xbe00180650001 0x94432803910dd 0x1c143108a31005e 0xc000801f13da) (w 0x217c000800710d6 0x601180010e1e 0x661ca801911e1 0x7e001804b10bd)) (q (w 0x38a011c00110c5 0x2f1c50340258002 0xee2ab8022805f 0xc49e8189028d) (w 0x3a401c8aa4807f 0x10e0be8a2f01b2 0xbc2024c00305e5 0xc17a40558006)))) (q (q (q (w 0x18600182ec80b7 0x40a032c0030229 0xc08b406d8006 0x29e00182c88143) (w 0x1852054c0030c21 0xc16240b58006 0x2e600182e4816f 0xdf205ec003058d)) (q (w 0xc0d940bf8006 0x31e00182e88187 0x186a066c0031115 0xc4c840d18006) (w 0x35e001861c81a7 0x1e3a06cc0030c4d 0xc33040db8006 0x386001866681bb))) (q (q (w 0x20a2071c0030d29 0xc3bc40e78006 0x3b600185ec81d3 0x2ac2077c0030d5d) (w 0xc01b40f18006 0x3d600186dc806f 0x1baa07bc0030db5 0xc3f340f98006)) (q (w 0x40600187f081fb 0x21e2081c003100d 0xc05641058006 0x41e00188c6815b) (w 0x242a084c0030ac1 0xc2e7410d8006 0x45600187288227 0x33a08bc0030ebd))))) (q (q (q (q (w 0xc35940cf8006 0x2e001800a8237 0x32a08ec00310e1 0xc39240cb8006) (w 0x49e00188728243 0x37a094c00312ed 0xc07f40df8006 0x4ae001831881ff)) (q (w 0xcc2097c00313d9 0xc49e41318006 0x43e001810e8267 0xc8a018c0030061) (w 0xc08841358006 0x4de001894c8223 0x6f2045c0030115 0xc02541398006))) (q (q (w 0x4f6001832c8097 0x6ea09fc0030909 0xc01441478006 0x52600183168053) (w 0x210a0a5c0030369 0xc23e414d8006 0x5460018494829f 0x1e4a0a9c0030f49)) (q (w 0xc07d41578006 0x56e00186ac81f7 0x12420aec0030ce1 0xc0f9415f8006) (w 0x58e001895082c3 0x261a0b2c0030fdd 0xec43340038006 0x5b6099825c82cf)))) (q (q (q (w 0x2a2c1b1836f0d19 0x10aa0b8c3a311e2 0x5d62af854f072a 0xec00086ff10c5) (w 0x5e6279803b872a 0x1c340bc802110d9 0x444007402182ce 0x5e62af83588223)) (q (w 0x236443180450075 0x840b3800108b6 0x59c2bd816700ae 0x15443a5402190ba) (w 0x31201dc06306a2 0x11541b187eb0eaa 0x2f411d40638e96 0x29e053800e818b))) (q (q (w 0x4820b3c1af1169 0x4e40008831010e 0x840a4815302a2 0x4140a7800e8243) (w 0x840a48139016a 0x840af8827029f 0x46008886482f7 0x4e441d8087029d)) (q (w 0x41a043c02102a2 0x112402c814f0ac6 0x4840bd8011010e 0x5240a981510272) (w 0x130c25f40118042 0xf34144813b009a 0x3540a8835f0272 0x84014814902a6)))))) (q (q (q (q (q (w 0x78c11140118022 0x130c02cc2b101b6 0x52409c80011156 0x21e008802102a2) (w 0x544361816110bd 0x16206dc0110042 0x155c04340598292 0x5442618059115e)) (q (w 0x21e00880210272 0x130c386805904f5 0x840a881390002 0x604380db0022) (w 0x213c0958133019d 0x254c1b88557106a 0x1b0c1dc80b50b52 0x32c43e88db70d9e))) (q (q (w 0x401080290046 0x13242af83e68023 0x1666ea8723145e 0x16a446e8163190a) (w 0x155c00080210016 0x1ea40088aff0186 0x32c43bd877f0eca 0xa42d48db70fa2)) (q (w 0x4600080210046 0x41409586e11885 0x1ccc01086c3016e 0x4ac00180fb071a) (w 0x209c01086c3016a 0x162008c0110772 0x5c202cc0010b52 0x16464280530776)))) (q (q (q (w 0x1d9406187a90efe 0x16a44a98aff0ef6 0x32c43e88db70d9e 0x8401480230022) (w 0x400582070002 0x4643680250042 0x840088c25104d 0xcc071800e804b)) (q (w 0x21bc517804301aa 0x219c43588610e0a 0xa400580b7004a 0x345cf802305f2) (w 0x40108011025e 0x643280110e1a 0x8c2ab858910cd 0x601182470002))) (q (q (w 0x442f81290041 0x2e03588628003 0x407a807310b9 0x2e433800b10be) (w 0xf2c1cb86851abd 0x358c59181190c8a 0x36367855b0fa2 0x2182008c6e70139)) (q (w 0x3d4434800d024e 0x218c00080290022 0x2840a38048801b 0x1b406740218152) (w 0x5240af8021001e 0x2194006800a8047 0x2a405b8022801b 0x3443340238d86))))) (q (q (q (q (w 0x8c07a882c801b 0x22ac45788ad00ee 0x4373800b001a 0x772005c8670aae) (w 0x209a006c17d0abe 0x443440258256 0x10e09f86528067 0x46c007814700c1)) (q (w 0x7940214053822e 0x2f40a5823b00f2 0x51c007806500aa 0x4fc09a810d0112) (w 0x35b411440438152 0x204c55f80710146 0x10c4308a95067e 0x8ec007829d03ca))) (q (q (w 0x4240a58147017a 0x22409a810d00aa 0x2a409f883f00ca 0x218c2ae800109a2) (w 0x10e433800b0106 0x2e00580f50105 0x10a02ac0f5104d 0x155c43380010016)) (q (w 0x10e094885c8017 0x219a02cc0ff0221 0x2e43688650016 0x3200bc2a3002d) (w 0x21841ca896f04fe 0x1c42f886310d6 0x1b2c28a8a310016 0x27c151808b0d6a)))) (q (q (q (w 0x2b2006c00b002e 0x22c04f815f00b2 0x3425c40178d6a 0x5c151808b1462) (w 0x3643286e70016 0xa8c0458a3112f1 0x36432800d0016 0x1b9c00b81751141)) (q (w 0x22c1518a311192 0x2324149800b11a2 0x234404582a31462 0x3600688af0016) (w 0x36006870f0015 0x4c4000801780aa 0x2f0440940558016 0x21741ca8519007e))) (q (q (w 0x27c35a8133015a 0x2c006885f0dce 0x32ac0008055002e 0x400680f50106) (w 0x3a005c86510ce 0x3440768d1d083e 0x148c0478ced0e06 0x5e5e3800a801b)) (q (w 0xa840ad80c501ed 0x7ac4fc40558a52 0x1b6373871280d7 0x1484244869101bd) (w 0xbc00540718116 0x1c44e0402f80da 0x291464c4071901e 0x1de05b86b700e7)))))))) (q (q (q (q (q (q (q (w 0x1e634886c701bd 0x19437380ad1145 0x1dd467440878002 0x226c2fc8d3b007a) (w 0x2263678571114a 0x2240f18a450615 0x23e2b8808701ee 0x21c04780b70111)) (q (w 0x22c04f800700f2 0x1574428407980e2 0x1cc42940878002 0x1adc043855d1092) (w 0x1c403c89c1016e 0x2c04580070ae2 0xbe17b802f00da 0x2102038c0dd038d))) (q (q (w 0x71a039c1310212 0x1cc348825501de 0x4c429088410202 0x18b4039c001021e) (w 0x32c039882a80f3 0x15c45a0862d0a42 0x1ce036802f0016 0x226c01f8205102d)) (q (w 0x2ac274403f9382 0xfc05b811d0496 0xfe292810f01da 0x20e44158077105d) (w 0x5c069803f106e 0x1c005857100e6 0x229200bc00100da 0x71a01fcbc70072)))) (q (q (q (w 0x27c06c80dd0062 0xc6000812f016e 0xe62ae803910a5 0xe4039c0650159) (w 0x5c01f86b7025e 0x1c017800b0dce 0x226200bc06d013e 0x1e44548c9d0062)) (q (w 0x1c4598525021e 0x1ca003c0011162 0x226442386b7025e 0x1c41681250aba) (w 0xbc00586e7002e 0x1e17b806d013e 0x10c00581250106 0x286a003c867000e))) (q (q (w 0x69c06486810996 0x13aa005c72301d2 0x144c05484d1021e 0x1c2c88178802f) (w 0x1b3c0588b410906 0x2194089883e805f 0xe54003859102aa 0xe609e85f28063)) (q (w 0x213201fc1131066 0xe8a00bc825002e 0xc401f801706e2 0x2652018c007072a) (w 0x120c0eb8277025a 0x358c1ca88f11516 0xfe01986cf0c0a 0x67403282b702b9))))) (q (q (q (q (w 0x73c1048017132a 0x5c41e0835f06e2 0x358c01f80950746 0xe5436780310c0a) (w 0x11a00bc033000e 0xc644f84d10a0e 0xc400880411065 0x1f2008c007002e)) (q (w 0x6340ab8cb90206 0x5e289813d0266 0x15a400b879d10c5 0x5e1ca800711e2) (w 0x1b0c186838d0dfd 0x164442e8863016e 0x4400b8007027a 0xd44a0401190ca))) (q (q (w 0x8341048995002a 0x640b8828b039e 0x560198605072a 0x5c42b485cd0f29) (w 0x534187838d11e2 0x1b0c0958cb10006 0x1c28980b70052 0x1c289801510ba)) (q (w 0xe41388650022 0x7c0018057000d 0xbfc5274003904e 0x18c29e868109fa) (w 0x16840aa832b0216 0x23c424185690b22 0xe54367880b1516 0xbc43185070066)))) (q (q (q (w 0x35945474011800e 0x218c08980110746 0x1c4788569005e 0x24404d4011872a) (w 0xbc43180270226 0x16441ca80110c06 0x460018033000e 0x18200ac02d000d)) (q (w 0x3c3648147017e 0x16407580590102 0x1c28786e7107e 0x158c42e815f0292) (w 0xea00bc3b9002a 0x1f4432285650aa6 0x2a340b789fd01e6 0x226c44e8113107e))) (q (q (w 0xcc3678d63000e 0x6401188628033 0x2bc50240198772 0x226c4fb86ff0a9e) (w 0x1b3c6b180070b22 0x1d2a011c0010abe 0xf6c2a78397015e 0x1c2c888610dfe)) (q (w 0x1f442af86cf1ac6 0x64011c0230052 0xc0088033002e 0x157c2a78894802f) (w 0x288434d805e8033 0x185c58384211246 0x6443540278a1e 0x217401487d1004e)))))) (q (q (q (q (q (w 0x1b3c6b18007002a 0x3cc3e88de2802b 0x154441f8a8d02de 0x226c44e80670226) (w 0x3541aa4019800e 0x218c4308507145e 0x358c00c8029000e 0x8c00180330d9e)) (q (w 0x440198017002a 0x217401382788007 0x40088003000e 0xe0008003152a) (w 0x4642f8711000d 0x1aa001c8650006 0x21b200ac0b70292 0xe003870d0006))) (q (q (w 0x209a00bc70d000d 0x17cc4314019827a 0xc00380450032 0x5cc2178dbe8047) (w 0x2a2c1e383a302d6 0x43c1b886cf1016 0xe54431883f0a3e 0x9e0018007008a)) (q (w 0x21744318041000d 0xc0038045004e 0x209c00c8023004f 0x8c00f88268047) (w 0x24e4001401f90da 0xb609280028047 0x132c08f80e90d01 0xcac1f9874b0ef6)))) (q (q (q (w 0x1f4443585a10216 0xb40118029002a 0xcc00186cf1ac6 0x7e436801f0022) (w 0x18145a085770119 0x43c42e80030066 0x7c01283b90682 0x209c2f98026804b)) (q (w 0x1144318025000e 0x2a012c003000e 0x18142d083f3023e 0x1dec00186cf0066) (w 0x136c00e400b8efe 0x1e644f2805d0276 0x1143bd800b023e 0xcc3028123000e))) (q (q (w 0xa465887d10006 0xb401986cf1ac6 0xe00f80250046 0x5940ae8257038d) (w 0x403280a902d2 0x21b40018010800f 0x403880488007 0xe00b80028017)) (q (w 0x460018b1718e9 0xd0a00bc00308fd 0x5c436401f8006 0x7e3bb801e8047) (w 0x32012c00310dd 0xcd428e845d095e 0x3603280a90a46 0xf43a586a316d9))))) (q (q (q (q (w 0x2bf4582855b0a9a 0x9e2fb85a1060e 0x4c18e800d104d 0xc01180330bee) (w 0x9e0bf8026801b 0x3282006c00d10c1 0x1a42508b69055e 0x17dc2d08b5f004e)) (q (w 0xe4413402d8006 0xc74006802d10ce 0xcc2fb80230026 0x9c004400d8006) (w 0x32b409e80cd0a46 0x4c2ae802d104a 0xc0c140098bee 0x340048867004f))) (q (q (w 0x17dc0118013063a 0x24e442e80030066 0x26c2004c86d0046 0x3608d800f01ce) (w 0x52405b83af0865 0x2a400640238d7a 0x7a4187400d8d7a 0x8c006c0f7001a)) (q (w 0xee401080250d7a 0x52405b85cd0b4e 0x11fa004c0010012 0x116c58c80138026) (w 0xc2e68009063a 0x8400640098002 0x8c35e8149016e 0x26004886c801b)))) (q (q (q (w 0x21aa010c0fd0ba9 0x84c01040238012 0x7b43cb84d5009e 0x116c01180a900aa) (w 0x5da00cc83f0032 0x9400c80238aba 0x218454a835c8033 0x1d402980d703ce)) (q (w 0x14a43288055009a 0x1ae422d810f027a 0x64004886b0002 0x8c413883f004a) (w 0x144324019804a 0x6409280168047 0x116a00bc86d10ba 0xc2d388e9001a))) (q (q (w 0xee400480150002 0x1c140124009802e 0x94384885f0012 0x36001831c8013) (w 0x1600282731185 0x561c9838f003d 0x2f0440e81891315 0x16840eb81a1002a)) (q (w 0x5600486051176 0x2b9c0fa82750c85 0x121c30b87e1083a 0x11d42578657002a) (w 0x148c28e833508ba 0x2a40b388d71176 0x24000800500ca 0x2140a240058006))))))) (q (q (q (q (q (w 0x5643b3852300ca 0x242fd885f112e 0x34019800510c2 0x217c44b8008802b) (w 0x21430b8bf8802f 0x147422e84af10d6 0x148c19a80650152 0x24302801710c2)) (q (w 0x7d410a8642802f 0x107434e8ae70016 0x11745d68973089e 0x1ae432886171676) (w 0x230c473851d066a 0x1400a80170a56 0x3403280330152 0x114441380090002))) (q (q (w 0x21740418867004a 0x33a002c0250e0a 0x3408780a90096 0x1409580250d7a) (w 0x160128707104e 0x4004812501e9 0xa5c6ce8036801b 0x217200ac0090fb6)) (q (w 0x219c002800d801a 0x660db8024802f 0x2a7409d801b1659 0x344c3cf820303fa) (w 0x2dc0e68db3071a 0x3d408f817d1b6e 0x6e00080090c0a 0x7400885b11011)))) (q (q (q (w 0x5f40918afd0036 0x3d44348605023e 0x82008c0010012 0x1442ea869b084a) (w 0x82200dc00310d6 0x67412c8723068a 0x35c09d805b00ba 0x6c0e681ef003a)) (q (w 0x4443586510c2e 0x181400a88130982 0x48c05b80a910d2 0x940ac806502fa) (w 0x2400280f5023e 0x5c2ae883f0002 0x219c00b812910be 0x33a002c8610032))) (q (q (w 0x4bc35880a900ca 0x218c0138004802b 0x5e076816c800b 0xffc0158af90125) (w 0x117468e81150dae 0x29200cc001021e 0x12d405980bb0132 0x661528bf50032)) (q (w 0x1ec037804f001d 0x452007c0a90282 0x2ec1ff84b51a3a 0xec454d8283012e) (w 0xa940078bf50032 0x408780a9026e 0x1bc053800a801f 0x2e004814100f6))))) (q (q (q (w 0x50c05c80c7000d 0x3c0058009021e 0x225c3b38813002e 0x209c41f886b021e) (w 0x1fd41dc80a900fe 0x219c011855d086a 0x217400180010012 0x940db8025000a)) (q (w 0x2a409580ce800f 0x209c03286bd0772 0x9400388671956 0x1c0068866800f) (w 0x167c2018a628017 0x327c59581cd10d6 0x21a4078801d0022 0x1fd435e80f50246))) (q (q (w 0x1451780c1086a 0x157400080090052 0x1c005802510ce 0x19c014813a801b) (w 0x3e407080d50012 0x2a4436812f002a 0x2c00680b70772 0x160128005000e)) (q (w 0x218c00280e50049 0x1e26f8005804e 0xc47286050025 0x23ac0008009000a) (w 0x1c14003845b0006 0x4a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h11 h15 h28 h44 h46 h58 h59 h62 h64 h79 h120 h128 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,Z993,(R Z1763 u97 97),Z2657⟩,⟨⟨Z183,Z4027,Z183,Z183⟩,(R u85 Z1168 85),(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z492,(R u11 Z1358 11),(R Z2220 u75 75),Z3252⟩,⟨(R Z798 u15 15),Z1538,Z2413,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3910,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,Z1799,(R u120 Z2684 120)⟩,⟨⟨(R Z296 u69 69),Z4056,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1215 120),Z2016,(R u121 Z2945 121)⟩,⟨(R u11 Z520 11),Z1428,Z2263,Z3323⟩,⟨Z896,(R Z1577 u15 15),(R u57 Z2490 57),Z3612⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3943,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R (R Z1844 u44 44) u164 164),Z2798⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4107,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u57 Z1251 57),(R u120 Z2056 120),(R u121 Z3040 121)⟩,⟨Z611,Z1445,(R u101 Z2313 101),Z3418⟩,⟨Z927,Z1620,Z2588,Z3668⟩⟩,⟨⟨⟨Z158,(R (R Z3969 u15 15) u79 79),Z158,Z158⟩,(R u21 Z1130 21),(R u37 Z1906 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z470,Z4140,Z470,Z470⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u46 Z2135 46),(R u62 (R u46 Z3168 46) 62)⟩,⟨Z711,Z1501,(R u46 Z2347 46),Z3488⟩,⟨(R Z962 u17 17),Z1729,(R (R Z2620 u59 59) u179 179),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u148 148),Z1773,Z2667⟩,⟨⟨Z187,Z4038,Z187,Z187⟩,Z1182,(R Z1983 u167 167),(R u121 Z2933 121)⟩,⟨Z498,(R Z1388 u75 75),Z2251,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z814,(R Z1550 u126 126),(R Z2431 u79 79),Z3548⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3923,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1040,Z1809,Z2688⟩,⟨⟨Z373,Z4067,Z373,Z373⟩,Z1220,Z2029,(R u121 Z2980 121)⟩,⟨(R u11 Z532 11),Z1432,Z2268,Z3328⟩,⟨Z900,Z1584,Z2541,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3949,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),Z1867,Z2824⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4115,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,(R u121 Z1271 121),(R u57 Z2074 57),(R u128 Z3097 128)⟩,⟨(R Z615 u75 75),(R u21 Z1452 21),(R Z2325 u110 110),Z3427⟩,⟨(R Z933 u81 81),(R (R Z1630 u64 64) u160 160),Z2592,Z3694⟩⟩,⟨⟨⟨Z162,(R (R Z3973 u15 15) u79 79),Z162,Z162⟩,(R u21 Z1140 21),(R u46 (R u37 Z1913 37) 46),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z474,Z4153,Z474,Z474⟩,Z1325,(R Z2165 u110 110),Z3225⟩,⟨(R Z723 u110 110),Z1512,Z2382,Z3495⟩,⟨Z970,(R Z1737 u33 33),Z2641,Z3774⟩⟩⟩,⟨⟨⟨⟨Z35,Z3896,Z35,Z35⟩,Z1017,Z1785,Z2676⟩,⟨⟨Z247,Z4042,Z247,Z247⟩,Z1193,(R u101 Z1988 101),(R u121 Z2937 121)⟩,⟨Z502,(R Z1392 u75 75),Z2255,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z818,Z1557,Z2435,Z3559⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3929,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1050 21),(R Z1814 u97 97),(R u120 Z2692 120)⟩,⟨⟨(R Z379 u136 136),Z4071,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u120 Z1226 120),(R u120 Z2045 120),(R u121 Z3026 121)⟩,⟨Z565,Z1436,Z2274,Z3372⟩,⟨(R Z906 u17 17),(R Z1600 u79 79),Z2557,Z3644⟩⟩,⟨⟨⟨Z148,Z3953,Z148,Z148⟩,(R u85 Z1104 85),(R u37 Z1873 37),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R u121 Z2093 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z650,(R u85 Z1475 85),(R u46 Z2336 46),Z3443⟩,⟨Z942,(R u128 Z1651 128),Z2606,Z3706⟩⟩,⟨⟨⟨Z173,Z4017,Z173,Z173⟩,(R u21 Z1144 21),(R u101 Z1938 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨Z479,Z1337,(R Z2169 u110 110),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z790,(R u62 Z1516 62),Z2388,Z3503⟩,⟨Z981,Z1752,Z2645,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3903,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1023,(R Z1791 u33 33),(R u120 Z2680 120)⟩,⟨⟨Z287,Z4050,Z287,Z287⟩,(R Z1205 u56 56),(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨Z506,Z1423,Z2259,Z3319⟩,⟨(R Z824 u79 79),Z1566,(R u46 Z2450 46),Z3606⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3933,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u85 Z1066 85),(R (R Z1839 u44 44) u164 164),(R u62 Z2771 62)⟩,⟨⟨Z403,Z4103,Z403,Z403⟩,(R u57 Z1239 57),(R u120 Z2049 120),(R u121 Z3036 121)⟩,⟨Z576,Z1441,(R u46 (R u37 Z2284 37) 46),Z3378⟩,⟨Z922,Z1606,(R (R Z2565 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨Z152,(R (R Z3963 u15 15) u79 79),Z152,Z152⟩,(R u85 Z1109 85),(R u101 Z1891 101),(R u120 Z2841 120)⟩,⟨⟨Z463,Z4132,Z463,Z463⟩,Z1305,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨Z671,(R u85 Z1490 85),(R u46 Z2342 46),Z3470⟩,⟨Z946,Z1724,(R (R Z2615 u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨Z177,Z4023,Z177,Z177⟩,(R u85 Z1158 85),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨Z486,Z1341,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3240 128)⟩,⟨Z794,Z1521,(R Z2404 u15 15),Z3519⟩,⟨(R Z988 u81 81),Z1757,Z2650,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3822,(R u1 Z5 1),(R u1 Z5 1)⟩,Z995,Z1765,Z2661⟩,⟨⟨Z184,Z4033,Z184,Z184⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R u121 Z2930 121)⟩,⟨Z495,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2221 u75 75),Z3263⟩,⟨(R Z799 u15 15),Z1543,Z2414,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3911,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1037,Z1800,(R u120 Z2685 120)⟩,⟨⟨Z332,Z4057,Z332,Z332⟩,(R u120 Z1217 120),Z2020,(R u121 Z2974 121)⟩,⟨(R u11 Z521 11),Z1429,Z2264,Z3325⟩,⟨Z897,(R Z1578 u15 15),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),Z1846,(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R u1 Z414 1),Z4111,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1256 u17 17),(R u120 Z2057 120),(R u121 Z3041 121)⟩,⟨(R Z612 u75 75),Z1446,(R u101 Z2316 101),Z3420⟩,⟨Z929,(R (R Z1627 u28 28) u160 160),Z2589,Z3670⟩⟩,⟨⟨⟨Z159,(R (R Z3970 u15 15) u79 79),Z159,Z159⟩,(R u21 Z1131 21),(R u46 (R u37 Z1907 37) 46),(R u120 Z2889 120)⟩,⟨⟨Z471,Z4141,Z471,Z471⟩,Z1315,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u62 (R u46 Z3178 46) 62)⟩,⟨(R Z719 u110 110),(R u62 Z1504 62),(R u62 (R u46 Z2348 46) 62),Z3489⟩,⟨Z967,Z1732,Z2630,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1013 u28 28) u148 148),Z1774,(R Z2670 u56 56)⟩,⟨⟨Z188,Z4039,Z188,Z188⟩,Z1187,(R u101 Z1985 101),(R u121 Z2934 121)⟩,⟨Z499,Z1389,Z2252,(R u128 Z3300 128)⟩,⟨Z815,(R Z1552 u126 126),(R Z2432 u79 79),Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3924,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1041,Z1810,Z2689⟩,⟨⟨(R Z375 u136 136),Z4068,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 Z1221 120),(R Z2034 u56 56),(R u121 Z2981 121)⟩,⟨(R (R u11 Z533 11) u15 15),Z1433,Z2269,Z3351⟩,⟨Z901,Z1586,Z2547,Z3637⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3950,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1084 21),Z1868,Z2825⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1274 121),(R u57 Z2076 57),Z3102⟩,⟨(R Z616 u75 75),(R u21 Z1458 21),(R u46 Z2330 46),Z3428⟩,⟨(R Z934 u81 81),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2593,Z3697⟩⟩,⟨⟨⟨Z163,(R (R Z3974 u15 15) u79 79),Z163,Z163⟩,(R u21 Z1141 21),(R u101 Z1932 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z475,Z4166,Z475,Z475⟩,Z1328,(R Z2166 u110 110),Z3226⟩,⟨Z777,(R u62 Z1513 62),Z2383,Z3496⟩,⟨Z971,Z1749,Z2642,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3897 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,(R Z1787 u33 33),Z2677⟩,⟨⟨(R Z271 u5 5),Z4043,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1194,(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨Z503,(R Z1393 u75 75),Z2256,(R u128 (R Z3313 u126 126) 128)⟩,⟨Z819,Z1558,(R u46 Z2437 46),Z3560⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1817 u97 97),Z2693⟩,⟨⟨Z400,Z4072,Z400,Z400⟩,(R u120 Z1227 120),Z2046,(R u121 Z3027 121)⟩,⟨(R u11 Z566 11),Z1437,Z2276,Z3373⟩,⟨(R Z908 u17 17),(R Z1602 u79 79),Z2560,Z3645⟩⟩,⟨⟨⟨Z149,Z3954,Z149,Z149⟩,(R u85 Z1106 85),(R u37 Z1879 37),(R u120 Z2838 120)⟩,⟨⟨(R Z455 u75 75),Z4125,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1293,(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨Z651,(R u85 Z1481 85),(R u62 (R u46 Z2339 46) 62),Z3445⟩,⟨Z943,Z1653,Z2607,Z3742⟩⟩,⟨⟨⟨Z174,Z4018,Z174,Z174⟩,(R Z1154 u151 151),(R Z1957 u110 110),(R u120 Z2908 120)⟩,⟨Z480,Z1338,Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z791,Z1517,Z2390,Z3505⟩,⟨Z982,Z1753,Z2646,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3906,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1025,Z1796,Z2681⟩,⟨⟨Z288,Z4053,Z288,Z288⟩,(R Z1206 u56 56),(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨Z510,Z1424,Z2260,Z3320⟩,⟨(R Z827 u79 79),Z1571,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3608⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3937,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z1840 u44 44) u164 164),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z404,Z4104,Z404,Z404⟩,(R u57 Z1242 57),(R u120 Z2053 120),(R u121 Z3037 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1442,(R u46 (R u37 Z2285 37) 46),Z3412⟩,⟨Z923,Z1608,(R (R Z2567 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨Z154,(R (R Z3964 u15 15) u79 79),Z154,Z154⟩,(R u85 Z1111 85),(R u101 Z1895 101),Z2849⟩,⟨⟨Z465,Z4133,Z465,Z465⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨(R u46 Z684 46),(R u85 Z1493 85),(R u62 (R u46 Z2343 46) 62),Z3471⟩,⟨Z954,Z1726,(R (R Z2616 u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨Z178,Z4024,Z178,Z178⟩,(R u85 Z1159 85),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨Z488,Z1352,Z2217,(R u128 Z3241 128)⟩,⟨Z795,Z1527,(R Z2406 u15 15),Z3521⟩,⟨Z989,Z1758,Z2651,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,Z1770,Z2662⟩,⟨⟨Z185,Z4034,Z185,Z185⟩,(R u85 Z1170 85),(R u37 Z1973 37),(R u121 Z2931 121)⟩,⟨Z496,Z1369,(R Z2222 u75 75),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R Z800 u15 15),(R Z1548 u126 126),Z2420,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,Z1801,(R u120 Z2686 120)⟩,⟨⟨Z336,Z4058,Z336,Z336⟩,(R u120 Z1218 120),Z2022,(R u121 Z2975 121)⟩,⟨(R u11 Z522 11),Z1430,Z2265,Z3326⟩,⟨Z898,(R Z1579 u15 15),(R u121 Z2516 121),Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),Z1865,Z2806⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4113,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R u121 Z1265 121),Z2064,Z3052⟩,⟨(R Z613 u75 75),Z1447,(R u101 Z2317 101),Z3424⟩,⟨(R Z930 u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2590,Z3689⟩⟩,⟨⟨⟨Z160,(R (R Z3971 u15 15) u79 79),Z160,Z160⟩,(R u21 Z1132 21),(R u46 (R u37 Z1910 37) 46),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z472,Z4147,Z472,Z472⟩,Z1316,Z2147,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z720 u110 110),(R u62 Z1507 62),(R u62 (R u46 Z2349 46) 62),Z3491⟩,⟨Z968,(R Z1734 u33 33),Z2636,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1014 u28 28) u148 148),Z1775,(R u120 Z2674 120)⟩,⟨⟨Z190,Z4040,Z190,Z190⟩,Z1188,(R u101 Z1986 101),(R u121 Z2935 121)⟩,⟨Z500,(R Z1390 u75 75),Z2253,(R u128 (R u120 Z3307 120) 128)⟩,⟨Z816,Z1553,(R Z2433 u79 79),Z3553⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3925,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),Z1811,(R u120 Z2690 120)⟩,⟨⟨(R Z376 u136 136),Z4069,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u120 Z1223 120),(R Z2035 u56 56),(R u121 Z2982 121)⟩,⟨(R (R u11 Z534 11) u15 15),Z1434,Z2270,Z3352⟩,⟨Z903,Z1592,Z2548,Z3639⟩⟩,⟨⟨⟨Z141,Z3951,Z141,Z141⟩,(R u21 Z1085 21),Z1869,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u65 Z440 65),Z4121,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1277 121),(R u57 Z2080 57),Z3105⟩,⟨Z617,(R u21 Z1462 21),(R u62 (R u46 Z2332 46) 62),Z3430⟩,⟨Z936,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2594,Z3701⟩⟩,⟨⟨⟨Z165,(R (R Z3978 u15 15) u79 79),Z165,Z165⟩,(R u21 Z1142 21),(R u101 Z1934 101),(R u128 (R u120 Z2902 120) 128)⟩,⟨Z477,Z1335,Z2167,Z3231⟩,⟨Z788,Z1514,Z2385,Z3500⟩,⟨Z972,Z1750,Z2643,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3901,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,(R Z1788 u33 33),(R u120 Z2678 120)⟩,⟨⟨(R Z272 u5 5),Z4047,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1196,(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨Z504,Z1421,Z2257,Z3317⟩,⟨Z821,Z1560,(R u46 Z2439 46),Z3601⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3931,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1060 85),Z1818,Z2753⟩,⟨⟨Z401,Z4076,Z401,Z401⟩,(R u120 Z1228 120),(R u120 Z2047 120),(R u121 Z3028 121)⟩,⟨(R u11 Z567 11),Z1439,(R u46 (R u37 Z2278 37) 46),Z3375⟩,⟨Z920,(R Z1603 u79 79),(R (R Z2562 u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨Z150,Z3958,Z150,Z150⟩,(R u85 Z1107 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2839 120)⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,Z1294,(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨(R (R Z665 u69 69) u79 79),(R u85 Z1482 85),(R u46 Z2340 46),Z3449⟩,⟨Z944,Z1712,Z2610,Z3747⟩⟩,⟨⟨⟨Z175,Z4019,Z175,Z175⟩,(R u85 Z1156 85),Z1958,(R u57 Z2923 57)⟩,⟨Z481,Z1339,(R u11 Z2183 11),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z792,(R u62 Z1518 62),Z2394,Z3506⟩,⟨(R Z983 u81 81),Z1754,Z2647,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1029,Z1797,Z2682⟩,⟨⟨Z291,Z4054,Z291,Z291⟩,Z1213,Z2009,(R u121 Z2943 121)⟩,⟨(R u11 Z515 11),Z1425,Z2261,Z3321⟩,⟨Z883,(R Z1574 u15 15),(R Z2483 u110 110),Z3610⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3939,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R (R Z1842 u44 44) u164 164),(R u120 Z2791 120)⟩,⟨⟨Z405,Z4105,Z405,Z405⟩,(R u57 Z1245 57),(R u120 Z2054 120),(R u121 Z3038 121)⟩,⟨Z606,Z1443,(R u37 Z2287 37),Z3415⟩,⟨Z924,Z1609,Z2583,Z3665⟩⟩,⟨⟨⟨Z155,(R (R Z3965 u15 15) u79 79),Z155,Z155⟩,Z1128,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2850⟩,⟨⟨Z466,Z4134,Z466,Z466⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2112 u97 97),(R (R Z3155 u117 117) u126 126)⟩,⟨(R u46 Z687 46),Z1496,(R u62 (R u46 Z2345 46) 62),Z3473⟩,⟨(R Z957 u17 17),Z1727,(R (R Z2618 u59 59) u179 179),Z3755⟩⟩,⟨⟨⟨Z181,Z4025,Z181,Z181⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨Z489,(R u11 Z1353 11),(R Z2218 u75 75),(R u128 Z3245 128)⟩,⟨Z796,Z1532,(R Z2408 u15 15),Z3522⟩,⟨Z990,(R Z1760 u97 97),Z2655,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3824,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R Z1010 u28 28) u148 148),Z1771,Z2663⟩,⟨⟨Z186,Z4035,Z186,Z186⟩,Z1180,(R u37 Z1974 37),(R u121 Z2932 121)⟩,⟨Z497,Z1372,Z2250,(R u128 (R u120 Z3298 120) 128)⟩,⟨(R Z801 u15 15),(R Z1549 u126 126),Z2425,Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3919 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1039,Z1808,Z2687⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4064,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1219,Z2024,(R u121 Z2976 121)⟩,⟨(R u11 Z528 11),Z1431,Z2267,Z3327⟩,⟨Z899,Z1580,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1082 21),Z1866,Z2823⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4114,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R u121 Z1268 121),(R u57 Z2067 57),(R u128 Z3084 128)⟩,⟨(R Z614 u75 75),(R u21 Z1449 21),(R u101 Z2320 101),Z3425⟩,⟨(R Z932 u81 81),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2591,Z3690⟩⟩,⟨⟨⟨Z161,(R (R Z3972 u15 15) u79 79),Z161,Z161⟩,(R u21 Z1133 21),(R u37 Z1911 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z473,Z4151,Z473,Z473⟩,Z1319,(R Z2164 u110 110),Z3211⟩,⟨(R Z722 u110 110),Z1511,(R u46 Z2351 46),Z3493⟩,⟨Z969,(R Z1735 u33 33),Z2639,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3868,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1015 u28 28) u148 148),Z1782,Z2675⟩,⟨⟨Z191,Z4041,Z191,Z191⟩,Z1190,(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨Z501,(R Z1391 u75 75),Z2254,(R u128 (R u120 Z3308 120) 128)⟩,⟨Z817,Z1554,(R Z2434 u79 79),Z3557⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3928,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1046 21),(R Z1813 u97 97),(R u120 Z2691 120)⟩,⟨⟨(R Z377 u136 136),Z4070,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 Z1224 120),(R u120 Z2043 120),(R Z2998 u126 126)⟩,⟨(R (R u11 Z538 11) u15 15),Z1435,Z2271,Z3357⟩,⟨(R Z904 u17 17),Z1597,Z2551,Z3641⟩⟩,⟨⟨⟨Z147,Z3952,Z147,Z147⟩,(R u85 Z1103 85),Z1870,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u65 Z441 65),Z4123,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1280 121),(R Z2086 u33 33),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1470 u157 157),(R u62 (R u46 Z2335 46) 62),Z3441⟩,⟨Z941,(R u128 Z1642 128),Z2600,Z3703⟩⟩,⟨⟨⟨Z172,(R (R Z3980 u15 15) u79 79),Z172,Z172⟩,(R u21 Z1143 21),(R u101 Z1937 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨Z478,Z1336,(R Z2168 u110 110),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z789,(R u62 Z1515 62),Z2387,Z3501⟩,⟨Z980,Z1751,Z2644,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3902,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,(R Z1789 u33 33),(R u120 Z2679 120)⟩,⟨⟨Z284,Z4049,Z284,Z284⟩,Z1199,(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨Z505,Z1422,Z2258,Z3318⟩,⟨Z822,Z1562,Z2444,Z3602⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3932,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u85 Z1062 85),Z1822,(R u62 Z2770 62)⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,Z1235,Z2048,(R u121 Z3029 121)⟩,⟨(R u11 Z570 11),Z1440,(R u46 (R u37 Z2281 37) 46),Z3376⟩,⟨Z921,(R Z1604 u79 79),(R (R Z2563 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨Z151,Z3960,Z151,Z151⟩,(R u85 Z1108 85),(R u101 Z1889 101),(R u120 Z2840 120)⟩,⟨⟨Z462,Z4130,Z462,Z462⟩,Z1296,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R u85 Z1488 85),(R u62 (R u46 Z2341 46) 62),Z3469⟩,⟨Z945,Z1723,Z2613,Z3749⟩⟩,⟨⟨⟨Z176,Z4022,Z176,Z176⟩,(R u85 Z1157 85),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨Z484,Z1340,(R u11 Z2188 11),(R (R Z3237 u59 59) u191 191)⟩,⟨Z793,(R u62 Z1519 62),Z2399,Z3517⟩,⟨(R Z985 u81 81),Z1755,Z2649,Z3813⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3909,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1032,Z1798,Z2683⟩,⟨⟨(R Z295 u69 69),Z4055,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1214,Z2011,(R u121 Z2944 121)⟩,⟨(R u11 Z516 11),Z1426,Z2262,Z3322⟩,⟨Z894,(R Z1576 u15 15),Z2488,Z3611⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3940 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R (R Z1843 u44 44) u164 164),(R u120 Z2792 120)⟩,⟨⟨Z406,Z4106,Z406,Z406⟩,(R u57 Z1248 57),Z2055,(R u121 Z3039 121)⟩,⟨Z609,Z1444,(R u37 Z2291 37),Z3417⟩,⟨Z925,Z1614,Z2586,Z3666⟩⟩,⟨⟨⟨Z156,(R (R Z3966 u15 15) u79 79),Z156,Z156⟩,Z1129,Z1905,(R Z2858 u117 117)⟩,⟨⟨Z469,Z4138,Z469,Z469⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2117,(R u62 (R u46 Z3166 46) 62)⟩,⟨(R u46 Z690 46),Z1500,(R u62 (R u46 Z2346 46) 62),Z3475⟩,⟨(R Z959 u17 17),Z1728,(R (R Z2619 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨Z182,Z4026,Z182,Z182⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨Z491,(R u11 Z1355 11),(R Z2219 u75 75),(R u128 Z3246 128)⟩,⟨Z797,Z1537,Z2409,Z3524⟩,⟨Z992,(R Z1761 u97 97),Z2656,Z3820⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

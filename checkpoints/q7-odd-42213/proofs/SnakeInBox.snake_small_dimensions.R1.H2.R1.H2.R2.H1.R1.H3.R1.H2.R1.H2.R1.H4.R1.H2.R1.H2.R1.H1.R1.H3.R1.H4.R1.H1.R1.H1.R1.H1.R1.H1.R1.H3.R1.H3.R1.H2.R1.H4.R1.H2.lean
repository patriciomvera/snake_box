import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s2755598 : Store4 := (node (node (node (node (node (lf 286727) (lf 12819341499) (lf 130857723298000) (lf 14227767350)) (node (lf 237573) (lf 55530236715013) (lf 3375401) (lf 15033368672)) (node (lf 123708011454609) (lf 6376005711) (lf 3342687) (lf 123708011454609)) (node (lf 7315234853) (lf 6510338081) (lf 125354795368476) (lf 7315234853))) (node (node (lf 1105927) (lf 106115557187765) (lf 2072701) (lf 12885737536)) (node (lf 5838921751) (lf 56630687899719) (lf 3359031) (lf 5838921751)) (node (lf 125905692598437) (lf 14027399313) (lf 3244399) (lf 125905692598437)) (node (lf 12819226767) (lf 129757943210180) (lf 10604077086) (lf 12819226767))) (node (node (lf 4899282953) (lf 7084401006900703232156) (lf 211114555015232) (lf 1597542)) (node (lf 1286173) (lf 128107668906181) (lf 3293509) (lf 1286173)) (node (lf 88859811120685952352403462) (lf 1540282755446358038) (lf 3187075) (lf 88859811120685952352403462)) (node (lf 97318390276241) (lf 57731273269289) (lf 11274731560) (lf 97318390276241))) (node (node (lf 783713206245908614) (lf 4362575905) (lf 3211535) (lf 125358553464916)) (node (lf 4362346527) (lf 1794243) (lf 3244369) (lf 4362346527)) (node (lf 483373) (lf 68725987057749) (lf 123154966773776) (lf 483373)) (node (lf 34638307680295) (lf 68726792429613) (lf 12080144436) (lf 34638307680295)))) (node (node (node (lf 1597573) (lf 1548349) (lf 129757943038128) (lf 835638)) (node (lf 696325) (lf 97926681079912863791333380) (lf 3162411) (lf 15301804132)) (node (lf 417827) (lf 5302181903) (lf 3514795) (lf 417827)) (node (lf 15906218125) (lf 15101264032) (lf 10469965852) (lf 15906218125))) (node (node (lf 4764917767) (lf 139100906021045) (lf 8389500989) (lf 138551351017536)) (node (lf 47832446984199) (lf 98530627489893313900199942) (lf 3522871) (lf 47832446984199)) (node (lf 125906229436549) (lf 5704933395) (lf 3482023) (lf 125906229436549)) (node (lf 26941189333009) (lf 57731273252903) (lf 11274616867) (lf 26941189333009))) (node (node (lf 110512261111941) (lf 35738356211743) (lf 3195139) (lf 16913031292)) (node (lf 103364831715482) (lf 8560226109437932765320) (lf 3342663) (lf 103364831715482)) (node (lf 26940786663461) (lf 15034163412) (lf 3416479) (lf 26940786663461)) (node (lf 11879686289) (lf 66527500509225) (lf 109962437656616) (lf 11879686289))) (node (node (lf 82209907429028706310520840) (lf 869299194305052832) (lf 3473689) (lf 138552693194836)) (node (lf 4362346513) (lf 5436448837) (lf 3473749) (lf 4362346513)) (node (lf 876603) (lf 51132995575837) (lf 9664659472) (lf 876603)) (node (lf 1396149973036613654) (lf 15906676909) (lf 12080300084) (lf 1396149973036613654)))) (node (node (node (lf 73733) (lf 35738221977629) (lf 811059) (lf 16912449590)) (node (lf 1237015) (lf 125908377247941) (lf 3309873) (lf 983142)) (node (lf 55528357437477) (lf 1712209) (lf 3457381) (lf 55528357437477)) (node (lf 7449485359) (lf 6913040483) (lf 10603642910) (lf 7449485359))) (node (node (lf 1140924423) (lf 139101174472885) (lf 16980476092) (lf 14228676692)) (node (lf 153933775552520) (lf 44535120453701) (lf 3350935) (lf 153933775552520)) (node (lf 30239724216359) (lf 1744981) (lf 3252619) (lf 30239724216359)) (node (lf 35737416572945) (lf 13208337187768711561254) (lf 13422362659) (lf 35737416572945))) (node (node (lf 95118293082253) (lf 11732412989545260630046) (lf 3293443) (lf 125357748158536)) (node (lf 86440483642843358226989070) (lf 745549) (lf 3195211) (lf 86440483642843358226989070)) (node (lf 10920940892388331929608) (lf 6376104027) (lf 86871082516496) (lf 10920940892388331929608)) (node (lf 3691421747) (lf 893035) (lf 125355600674856) (lf 3691421747))) (node (node (lf 7674638256168252850312) (lf 680003) (lf 3211553) (lf 876630)) (node (lf 106113677910173) (lf 5167947789) (lf 3539287) (lf 106113677910173)) (node (lf 1925295) (lf 53332690001999) (lf 98966515908636) (lf 1925295)) (node (lf 1573032) (lf 1957999) (lf 12080472116) (lf 1573032)))) (node (node (node (lf 4630814725) (lf 68723570810925) (lf 8389615707) (lf 116561118134336)) (node (lf 3691241495) (lf 8412670172895966150788) (lf 3309875) (lf 16912449643)) (node (lf 55528357404677) (lf 15101206735) (lf 3539303) (lf 55528357404677)) (node (lf 12819243183) (lf 59930162274341) (lf 116558836432926) (lf 12819243183))) (node (node (lf 4899020805) (lf 103915996946589) (lf 8389599329) (lf 15033983072)) (node (lf 120407194837147) (lf 12101532526851584983048) (lf 3522881) (lf 120407194837147)) (node (lf 56627600613383) (lf 1769685) (lf 3449251) (lf 56627600613383)) (node (lf 11879702697) (lf 57731273498697) (lf 15301640227) (lf 11879702697))) (node (node (lf 87420906365063) (lf 12819325087) (lf 3547567) (lf 13422755912)) (node (lf 855771900802187414) (lf 12175328519692063703106) (lf 3342667) (lf 855771900802187414)) (node (lf 11342749833) (lf 1794202) (lf 9664225296) (lf 11342749833)) (node (lf 1482805) (lf 1941739) (lf 11275272232) (lf 1482805))) (node (node (lf 10335994003) (lf 1613893) (lf 3326245) (lf 125359358771296)) (node (lf 123708011454623) (lf 15906513101) (lf 3211615) (lf 123708011454623)) (node (lf 4094042157) (lf 12913153249393756454942) (lf 109961632350236) (lf 4094042157)) (node (lf 8254890043) (lf 16040960209) (lf 12885426230) (lf 8254890043))))) (node (node (node (node (lf 9518817198302440767492) (lf 12685107355) (lf 130857723297968) (lf 704566)) (node (lf 434205) (lf 55531042086981) (lf 3408169) (lf 138553498501216)) (node (lf 864779649745649808) (lf 7449747535) (lf 3375457) (lf 864779649745649808)) (node (lf 7315365933) (lf 12986944728738600452128) (lf 10469818396) (lf 7315365933))) (node (node (lf 2617319431) (lf 106115557187741) (lf 8389615709) (lf 12885778496)) (node (lf 30238650327059) (lf 47833655336967) (lf 3408183) (lf 30238650327059)) (node (lf 125906229469349) (lf 15101206673) (lf 3285391) (lf 125906229469349)) (node (lf 8781505959783715618958) (lf 129757943210148) (lf 15771877406) (lf 8781505959783715618958))) (node (node (lf 79791760605864921497911300) (lf 1564735) (lf 211114554818624) (lf 983107)) (node (lf 103914654638235) (lf 119310502109321) (lf 3342661) (lf 103914654638235)) (node (lf 11275657350) (lf 1540278906820018198) (lf 3219847) (lf 11275657350)) (node (lf 11879686313) (lf 66527500738633) (lf 105564391079976) (lf 11879686313))) (node (node (lf 927837191354310790) (lf 4362477601) (lf 3522833) (lf 14227914836)) (node (lf 6509830175) (lf 1925339) (lf 3342673) (lf 6509830175)) (node (lf 876589) (lf 68725987057741) (lf 9664512016) (lf 876589)) (node (lf 1396149973036711974) (lf 13429788191944845393964) (lf 13087703092) (lf 1396149973036711974)))) (node (node (node (lf 1597575) (lf 68723839311931) (lf 1007699) (lf 876598)) (node (lf 696373) (lf 97926681115943859833552900) (lf 3195179) (lf 138553766936676)) (node (lf 811043) (lf 7449862223) (lf 3342691) (lf 811043)) (node (lf 1433647) (lf 15101198496) (lf 138548935098396) (lf 1433647))) (node (node (lf 4765048839) (lf 139100906021021) (lf 8389369917) (lf 13422362691)) (node (lf 270359) (lf 98531217785703672605851654) (lf 3178813) (lf 270359)) (node (lf 1026915284316102788) (lf 6107619411) (lf 3359091) (lf 1026915284316102788)) (node (lf 35737416605737) (lf 61029808136231) (lf 12080021539) (lf 35737416605737))) (node (node (lf 110512261177481) (lf 34638576148511) (lf 3227907) (lf 116561655005256)) (node (lf 103364831715468) (lf 8560262138234951729288) (lf 3457353) (lf 103364831715468)) (node (lf 26940786647049) (lf 14564360392) (lf 3383707) (lf 26940786647049)) (node (lf 12953460905) (lf 15638241481) (lf 116559507521576) (lf 12953460905))) (node (node (lf 82209907429036952849055752) (lf 1597507) (lf 3490073) (lf 15033172054)) (node (lf 6509830161) (lf 6241787981) (lf 3359063) (lf 6509830161)) (node (lf 10994736881380318609442) (lf 105181121531399715726917660) (lf 138548129792016) (lf 10994736881380318609442)) (node (lf 12953493673) (lf 16980484301) (lf 123157382692916) (lf 12953493673)))) (node (node (node (lf 4630585349) (lf 68723839311925) (lf 679987) (lf 12885450816)) (node (lf 3691175955) (lf 125908377182341) (lf 3326257) (lf 16912449638)) (node (lf 55528894308389) (lf 53331750395921) (lf 3539301) (lf 55528894308389)) (node (lf 4228243495) (lf 106993846205060452603936802) (lf 105563719991326) (lf 4228243495))) (node (node (lf 2751537159) (lf 106115557073053) (lf 2072764) (lf 704579)) (node (lf 1269787) (lf 40136939708425) (lf 3375425) (lf 1269787)) (node (lf 56628003282983) (lf 6241820741) (lf 3375481) (lf 56628003282983)) (node (lf 11215841098488869093392) (lf 13208364209916567142438) (lf 14227767331) (lf 11215841098488869093392))) (node (node (lf 918828891648401540) (lf 12953575611) (lf 3326211) (lf 13422608456)) (node (lf 86441664369572614550798358) (lf 745551) (lf 3244363) (lf 86441664369572614550798358)) (node (lf 10920940892388331913224) (lf 6376087635) (lf 92368640737296) (lf 10920940892388331913224)) (node (lf 3959873587) (lf 909419) (lf 11275124776) (lf 3959873587))) (node (node (lf 7674638256168252833928) (lf 811075) (lf 3178789) (lf 1925206)) (node (lf 123705863954589) (lf 7315628109) (lf 3359067) (lf 123705863954589)) (node (lf 128655344124076) (lf 53332690001951) (lf 10469425180) (lf 128655344124076)) (node (lf 1531963) (lf 1648378493627121710) (lf 15772057652) (lf 1531963)))) (node (node (node (lf 13221568645) (lf 68723570810909) (lf 8389615675) (lf 12885606464)) (node (lf 5838725143) (lf 1630279) (lf 3375413) (lf 16913358972)) (node (lf 88253503491431971867082756) (lf 15101206733) (lf 3178861) (lf 88253503491431971867082756)) (node (lf 16040468655) (lf 13134568226422340206660) (lf 10603905054) (lf 16040468655))) (node (node (lf 2751602697) (lf 139100905971885) (lf 8389599297) (lf 15301640259)) (node (lf 120407060603027) (lf 12101532530700077023240) (lf 3547567) (lf 120407060603027)) (node (lf 56628540203047) (lf 1745092) (lf 3473785) (lf 56628540203047)) (node (lf 106114751783057) (lf 57731273498665) (lf 835619) (lf 106114751783057))) (node (node (lf 96216999387271) (lf 12819226783) (lf 3383707) (lf 138551887888456)) (node (lf 1318945) (lf 1695949) (lf 3539277) (lf 1318945)) (node (lf 8560081976655523119240) (lf 53332555817045) (lf 109960827043856) (lf 8560081976655523119240)) (node (lf 4094074917) (lf 1958123) (lf 138549740404776) (lf 4094074917))) (node (node (lf 237587) (lf 46734412161093) (lf 3211559) (lf 15033221216)) (node (lf 106113677893777) (lf 15906480325) (lf 3277151) (lf 106113677893777)) (node (lf 7315267629) (lf 1843297) (lf 116558702215196) (lf 7315267629)) (node (lf 4228341811) (lf 16040960177) (lf 548918) (lf 4228341811))))) (node (node (node (node (lf 1106053) (lf 12819325083) (lf 130857723101360) (lf 15033172022)) (node (lf 696349) (lf 55531042021381) (lf 3457321) (lf 15301656676)) (node (lf 303139) (lf 6375989319) (lf 3408225) (lf 303139)) (node (lf 15906250925) (lf 15101264080) (lf 10469859356) (lf 15906250925))) (node (node (lf 4764803079) (lf 139101174472891) (lf 8389615677) (lf 15772155968)) (node (lf 47832446984211) (lf 56630687948871) (lf 3473719) (lf 47832446984211)) (node (lf 125905424130181) (lf 5839167571) (lf 3309935) (lf 125905424130181)) (node (lf 1450033) (lf 1062977070777794724) (lf 10604183582) (lf 1450033))) (node (node (lf 110510650499207) (lf 35738356244535) (lf 3162371) (lf 1597560)) (node (lf 103914386186381) (lf 128107668906121) (lf 3211591) (lf 103914386186381)) (node (lf 11678310534) (lf 1540282755446259734) (lf 3244411) (lf 11678310534)) (node (lf 106114751766673) (lf 66527500738601) (lf 11274838056) (lf 106114751766673))) (node (node (lf 9346855575561) (lf 11806208975238779502624) (lf 3375385) (lf 14227955796)) (node (lf 4362346525) (lf 1053962173398220994) (lf 3375445) (lf 4362346525)) (node (lf 385059) (lf 68725987057693) (lf 9664552976) (lf 385059)) (node (lf 1396149973036711958) (lf 16980484325) (lf 109963242962996) (lf 1396149973036711958)))) (node (node (node (lf 1597587) (lf 68723570860085) (lf 1007667) (lf 1925174)) (node (lf 3557007365) (lf 125908377215173) (lf 3244331) (lf 876646)) (node (lf 1351717) (lf 6375989263) (lf 3375461) (lf 1351717)) (node (lf 3288719399) (lf 123709555343520) (lf 92369580261406) (lf 3288719399))) (node (node (lf 9597689991) (lf 106115557138605) (lf 14020088513050138345532) (lf 13423370312)) (node (lf 188425) (lf 109964519030918) (lf 3244349) (lf 188425)) (node (lf 1026919682631049348) (lf 5839151123) (lf 3391859) (lf 1026919682631049348)) (node (lf 26941055115281) (lf 13208364209916567371846) (lf 442403) (lf 26941055115281))) (node (node (lf 1155085) (lf 34638307647519) (lf 3252619) (lf 13422477384)) (node (lf 1302559) (lf 8560262142083443769480) (lf 3490121) (lf 1302559)) (node (lf 10920940892388331929636) (lf 15034163400) (lf 3309953) (lf 10920940892388331929636)) (node (lf 11879653521) (lf 15638241449) (lf 11274993704) (lf 11879653521))) (node (node (lf 6493974569610265067656) (lf 565315) (lf 3522841) (lf 15301640278)) (node (lf 6510092321) (lf 7315529805) (lf 3473751) (lf 6510092321)) (node (lf 1433773) (lf 105181121517887267174711324) (lf 10469269532) (lf 1433773)) (node (lf 1573044) (lf 16980484269) (lf 125356405981236) (lf 1573044)))) (node (node (node (lf 303109) (lf 68723839311917) (lf 1666398938913718322) (lf 13087801408)) (node (lf 5838659603) (lf 7822338331541218279556) (lf 3162419) (lf 983147)) (node (lf 55528088969221) (lf 12396576851988690042896) (lf 3359079) (lf 55528088969221)) (node (lf 7449468967) (lf 1876069) (lf 10603749406) (lf 7449468967))) (node (node (lf 4899020807) (lf 139101174472877) (lf 16980476092) (lf 1597526)) (node (lf 87421711769747) (lf 12101532530700077023300) (lf 3408193) (lf 87421711769747)) (node (lf 30239321546759) (lf 1531274456545771588) (lf 3408249) (lf 30239321546759)) (node (lf 11215908654132681342992) (lf 1908841) (lf 704547) (lf 11215908654132681342992))) (node (node (lf 25840603766799) (lf 12953575599) (lf 3350935) (lf 13422649416)) (node (lf 105014032031887) (lf 745539) (lf 3260747) (lf 105014032031887)) (node (lf 97318121824421) (lf 8255168603) (lf 98965710602256) (lf 97318121824421)) (node (lf 3691405331) (lf 876643) (lf 11275165736) (lf 3691405331))) (node (node (lf 188435) (lf 1614019) (lf 3260709) (lf 983126)) (node (lf 106113677910161) (lf 100344827939109294114897932) (lf 3178845) (lf 106113677910161)) (node (lf 1417261) (lf 52232909938719) (lf 105563585773596) (lf 1417261)) (node (lf 4228358203) (lf 1958095) (lf 12080578612) (lf 4228358203)))) (node (node (node (lf 11074117765) (lf 95507501207548606221221916) (lf 8255135803) (lf 123158187999296)) (node (lf 3691175943) (lf 47834058006599) (lf 3391797) (lf 16912449656)) (node (lf 88255274378863047984037892) (lf 15101206729) (lf 3342701) (lf 88255274378863047984037892)) (node (lf 12819226791) (lf 13134568226422340206628) (lf 123155906297886) (lf 12819226791))) (node (node (lf 4899086345) (lf 139100905971869) (lf 8389402689) (lf 15302418532)) (node (lf 120409073901723) (lf 12101532530700077006856) (lf 3178821) (lf 120409073901723)) (node (lf 56628540137479) (lf 52232641372183) (lf 3506553) (lf 56628540137479)) (node (lf 12953460911) (lf 66527500755017) (lf 983075) (lf 12953460911))) (node (node (lf 96217938927759) (lf 1581121) (lf 3178761) (lf 14227783764)) (node (lf 2214846493) (lf 1925325) (lf 3178833) (lf 2214846493)) (node (lf 385069) (lf 68725718605909) (lf 116557896908816) (lf 385069)) (node (lf 1387141674136125476) (lf 1941613) (lf 12080037940) (lf 1387141674136125476))) (node (node (lf 434195) (lf 55530505183301) (lf 3260711) (lf 15033262176)) (node (lf 123705863938193) (lf 15906480269) (lf 3293535) (lf 123705863938193)) (node (lf 4094009381) (lf 6510338141) (lf 10469687324) (lf 4094009381)) (node (lf 8254906427) (lf 16040927441) (lf 1597494) (lf 8254906427))))) (node (node (node (node (lf 1204357) (lf 104466222637210) (lf 130857454665904) (lf 15301640246)) (node (lf 434181) (lf 97926090784102505085681668) (lf 3522857) (lf 15301697636)) (node (lf 319523) (lf 7449731143) (lf 3490145) (lf 319523)) (node (lf 15906349229) (lf 123709555343520) (lf 15771861020) (lf 15906349229))) (node (node (lf 2617434119) (lf 103916399665309) (lf 8389501021) (lf 12885884992)) (node (lf 47832447049751) (lf 56630687883271) (lf 3506487) (lf 47832447049751)) (node (lf 125906229502117) (lf 6107603027) (lf 3342703) (lf 125906229502117)) (node (lf 35737416622121) (lf 127558718357668) (lf 138549069316126) (lf 35737416622121))) (node (node (lf 110512261111943) (lf 35738356211759) (lf 3187075) (lf 16912449603)) (node (lf 846764701413228684) (lf 8560262142083443769540) (lf 3227975) (lf 846764701413228684)) (node (lf 1384489) (lf 123709622493385) (lf 3391869) (lf 1384489)) (node (lf 12953460909) (lf 57731139051561) (lf 13087604776) (lf 12953460909))) (node (node (lf 82209907356971112272592904) (lf 12953575601) (lf 3408153) (lf 14228062292)) (node (lf 6509830173) (lf 1679437) (lf 3391829) (lf 6509830173)) (node (lf 483375) (lf 68725718556749) (lf 15771762704) (lf 483375)) (node (lf 1396146124410372118) (lf 15906676941) (lf 116560312827956) (lf 1396146124410372118)))) (node (node (node (lf 106662426886276) (lf 35738221977645) (lf 811091) (lf 983094)) (node (lf 5704687645) (lf 117111478853765) (lf 3309867) (lf 1925222)) (node (lf 29140078370853) (lf 1071971074416623758) (lf 3391845) (lf 29140078370853)) (node (lf 4228259887) (lf 123709555343520) (lf 98966650126366) (lf 4228259887))) (node (node (lf 1122313) (lf 106115557138589) (lf 2072812) (lf 14227767363)) (node (lf 270345) (lf 1646665) (lf 3211583) (lf 270345)) (node (lf 1368103) (lf 6107586579) (lf 3539315) (lf 1368103)) (node (lf 35737416605713) (lf 13208364209916567371814) (lf 12885426211) (lf 35737416605713))) (node (node (lf 9887797121271134789636) (lf 11732417495893935505438) (lf 3260675) (lf 123158724870216)) (node (lf 52231030448159) (lf 647245) (lf 3162443) (lf 52231030448159)) (node (lf 10920940888539839889416) (lf 1794139) (lf 85771570872336) (lf 10920940888539839889416)) (node (lf 12953460881) (lf 15638012073) (lf 123156577386536) (lf 12953460881))) (node (node (lf 7674638256168252850316) (lf 581699) (lf 3490079) (lf 835670)) (node (lf 87046201075363972919820304) (lf 7315497029) (lf 3490135) (lf 87046201075363972919820304)) (node (lf 1532079) (lf 53332690034775) (lf 92369446043676) (lf 1532079)) (node (lf 1474728) (lf 9298226494919463764140) (lf 12080431156) (lf 1474728)))) (node (node (node (lf 565253) (lf 68723839311901) (lf 25233924200) (lf 109964048269376)) (node (lf 2080563207) (lf 8412634141899923931268) (lf 3277107) (lf 1925240)) (node (lf 55528894341157) (lf 12396644407632502292496) (lf 3457383) (lf 55528894341157)) (node (lf 7449600047) (lf 55531981545509) (lf 109961766567966) (lf 7449600047))) (node (node (lf 1140924421) (lf 139101174472861) (lf 1949886) (lf 15033172035)) (node (lf 102815008792731) (lf 12101424440460528091144) (lf 3440961) (lf 102815008792731)) (node (lf 56628540153895) (lf 14497259716) (lf 3424633) (lf 56628540153895)) (node (lf 97318524493969) (lf 66527500755045) (lf 15033172003) (lf 97318524493969))) (node (node (lf 9961593105864873598982) (lf 12953575583) (lf 3416479) (lf 15772221512)) (node (lf 105014031999119) (lf 876635) (lf 3293515) (lf 105014031999119)) (node (lf 11342766245) (lf 104576584825608357357961242) (lf 9664118800) (lf 11342766245)) (node (lf 92484965266054652776169490) (lf 1007723) (lf 15771959336) (lf 92484965266054652776169490))) (node (node (lf 417811) (lf 1630403) (lf 3309861) (lf 16912449622)) (node (lf 123705863954577) (lf 14027432133) (lf 3277149) (lf 123705863954577)) (node (lf 3288703013) (lf 52232641437727) (lf 10469531676) (lf 3288703013)) (node (lf 4094124083) (lf 1958063) (lf 138550545711156) (lf 4094124083)))) (node (node (node (lf 13221798021) (lf 95509714816837451367415836) (lf 13946297033705294348346) (lf 125357211287616)) (node (lf 5838659591) (lf 56630151028807) (lf 3522869) (lf 5838659591)) (node (lf 88255274414894044026257412) (lf 123709085524113) (lf 3211631) (lf 88255274414894044026257412)) (node (lf 16040452263) (lf 13134550210374361710628) (lf 10604036126) (lf 16040452263))) (node (node (lf 40134926016521) (lf 139100905906333) (lf 8120967233) (lf 835651)) (node (lf 837756402579759250) (lf 119311039013061) (lf 3227973) (lf 837756402579759250)) (node (lf 88858040197222780681601030) (lf 1540282755446358086) (lf 3539321) (lf 88858040197222780681601030)) (node (lf 11879702673) (lf 66527500754985) (lf 16912449571) (lf 11879702673))) (node (node (lf 113810124955783) (lf 35738356162593) (lf 3178765) (lf 123159530176596)) (node (lf 2214846481) (lf 1925327) (lf 3211601) (lf 2214846481)) (node (lf 368675) (lf 53332555767885) (lf 9664380944) (lf 368675)) (node (lf 12617949348) (lf 68726792429645) (lf 105565196386356) (lf 12617949348))) (node (node (lf 696339) (lf 55531042054213) (lf 3309863) (lf 15772418144)) (node (lf 123708011454621) (lf 5436465223) (lf 3318163) (lf 123708011454621)) (node (lf 3020201997) (lf 53332690051105) (lf 123155772080156) (lf 3020201997)) (node (lf 3959840795) (lf 16040730801) (lf 13422362678) (lf 3959840795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0220fc3d7083d 0x9540b9469f864a 0x152428746a184a6 0x116c27583448d47) (w 0xdcc352c0b108ca 0x1aa61b983448d4f 0x1282355c54b09d5 0x1abe23286ad8a96)) (q (w 0x1192358c5490a8d 0x104c1a046b38d56 0x1ade0e881e48d6b 0x5640ef46b9814e) (w 0x1aee053834282b3 0x11f2354c09b0d51 0xf942f6447d8a46 0xf9433046bd8bee))) (q (q (w 0xe441d646bf8cd2 0x13ac2a584e48d83 0x1b0e2a484b489d7 0x13420d1c3f70345) (w 0xc741c246c58a86 0x1b2611884328d8f 0x14ae22d852b0829 0x13b2365c23b0865)) (q (w 0x139a366c5170a52 0x142428346cf8a92 0x1b461db86788a0f 0x78a1f5c3eb085d) (w 0xf9421a44a18942 0x123c27f84d68da7 0x5ca36ac16b05b2 0x89411a83db07ee)))) (q (q (q (w 0x10ca36bc4310806 0xbdc16646d9847a 0x152424e42cd8596 0x1916322800e893b) (w 0x145229bc5390a6d 0x123c0b545158a96 0x2ee05d8358891f 0x147a29cc6c30a8d)) (q (w 0x112a2a3c2d90d8a 0xc24686c38a62 0x8a411d81728d8b 0xc36184d28477) (w 0x7440ee46c385b2 0x2e605c83588db7 0x5ca36ec1d103c5 0x114a115c22b047e))) (q (q (w 0x103c1cd423f88aa 0x115c273850f066a 0x115628484ee88a7 0x6142004457894e) (w 0x61620083ef080e 0xd14273c45703cd 0x1a9a277c0a103a2 0x1424266450f8136)) (q (w 0x11b622c846c899b 0x15c2353c27f0669 0x112c00146df810a 0x116c250444b889a) (w 0x101c17c83ee889b 0xf1c15c445b8806 0x1b8601d80b08943 0x121a250c0410941))))) (q (q (q (q (w 0x1164254448788b2 0x116622c849e8953 0x5aa24fc6c502d5 0x10415c448d891a) (w 0x134e26982d88d8b 0x5ca110c22102e5 0x15d411cc239044e 0x14a426546e38c4a)) (q (w 0x1b7a372c4690997 0xf42a946df8116 0x2640f446e78082 0x1abe35780b08dd3) (w 0x111622384450005 0x1212223c08b0bed 0x1bae23484858a52 0x157a273c4e70685))) (q (q (w 0x27405846ed8076 0x143e071850e8ddf 0x1642378c24903d1 0x22c2ee46f38136) (w 0x1bde0e881e68deb 0x1be619d8279056d 0x1bee1a1841303cd 0x2c237ec05100dd)) (q (w 0x86c2ba46e58dca 0x115e22b83428437 0x532110c22d0441 0xbe420146ff890e) (w 0x1abc37442f9880e 0x103c1d647018132 0x17403847038686 0x1c1e02880ca8e0b)))) (q (q (q (w 0x1c26118869b0441 0x88e111823302e5 0xec2385c6cd0685 0x14a428b470d881e) (w 0x144629485108a2f 0x81a294c70d0685 0xefc3294207816e 0xc74203470d8792)) (q (w 0x8fc001470f8796 0x16602c8070847f 0x12e2038c391075d 0xc8c03944b98976) (w 0x1c4e1c883b08e23 0x8940b947158542 0x29c3084225846a 0x9fc34542358b4e))) (q (q (w 0x9d414c47178cb6 0xa5613a82948533 0xab214bc275052d 0xf641f7427784ee) (w 0xf8e1e883e2855b 0x50209fc107027d 0x4240eb4141820e 0xa2e136828a83af)) (q (w 0xaa2144c26d0511 0x9bc15542a984de 0x46e082811a8557 0xa1a1f7c3d307e5) (w 0xf541c9428784da 0x476082811c8727 0x1c5208fc105023d 0x29c37843f38772)))))) (q (q (q (q (q (w 0x1c6630686a08e2b 0xa228c4510005 0x113c00144498892 0x113e244816a8007) (w 0x75a0b5c48b02d5 0x12640eb4489892e 0x75e24a81d68917 0xb6224ac4cf05b1)) (q (w 0x135416c449789a2 0x133e26b82d88933 0xbd216cc4d905b1 0x13cc1ab42f589b6) (w 0xe4e285839286af 0x1052268c52d0829 0x151420f44158a5e 0xd5e2a58356883f))) (q (q (w 0x11aa268c54909a1 0x1424237446b8a12 0x118e25d846288df 0x75a227c541089d) (w 0x150424a41d78a82 0x11262a18448892b 0x125a0b5c54302d5 0x14c425f44978a86)) (q (w 0x12fe29884c68977 0xa23ac52308e9 0x148c24c40038a46 0x130627f84c08933) (w 0x1142263c4ff09f9 0x13fc267445189fe 0x11e62588478899f 0x3a249c4b10925)))) (q (q (q (w 0x9ac007427584ea 0xb86170800e84d7 0x3a258c5c7001d 0x18b400744d58c7a) (w 0x1366318800e89af 0x3a26dc615001d 0x18d400744f38c92 0x13fe2fe800e89fb)) (q (w 0x3a284c641001d 0x178c007450b8c72 0x3600682e4801f 0xb92004c00905c9) (w 0x42c1c9400b8016 0x844109858a85cb 0x2c00686448423 0x7921c9c6970012))) (q (q (w 0x1002291c249014e 0x10ca296c3e70636 0xbbc36a452f830e 0xe741cf83d102f6) (w 0x179415085ee8a63 0xddc1ba84ce8a83 0x150e18c8384899f 0x15162f283c30bd9)) (q (w 0xa1a2a4c2790675 0xc9c361454b897a 0x4e424f45c78652 0x6ec0b941338266) (w 0x24c22541bb838a 0x178e09b83ae838b 0x127a2fec13700e1 0x4140a6461583a6))))) (q (q (q (q (w 0x18340dd462d820e 0x3ec2b941bb8aae 0x7540f246318aae 0x1642049c0930c6b) (w 0x104c0f2463984ae 0x190609b83b08c7b 0x136a324c07b08a1 0x136e004800b001a)) (q (w 0x1b56020827f0579 0x9a2022c04500b1 0x25c058405984ae 0x2740e240978066) (w 0x3ec0788550813b 0x154604c81e4838b 0x112a38dc4ab0439 0x9a238ec08900fe))) (q (q (w 0x114423b471f8486 0x9b419a4721823e 0x3c402c472384e2 0x125428d83e28e4b) (w 0x125426e472787a2 0x13760bd83e2892b 0x5c143823f0985 0x4340ef472984da)) (q (w 0x1cb61ea839c8e57 0x1cbe11780590b21 0x1cc60838105029d 0x1cce1ef828308a5) (w 0xec202cc0f500b1 0x63403840298052 0x144429d41918322 0xe4420b839d0e6b)))) (q (q (q (w 0x1ce618583ac8e6f 0x1cee118822f0b15 0x105a013c0270051 0x14f420b40298a6a) (w 0x11b429f473d88d6 0xa1a39fc4170162 0xe441cd474185d2 0x1d16020814e8e87)) (q (w 0x105a29bc537082d 0xdb23a3c4850a76 0x112c27b807f00f6 0x77a1b6c4d30932) (w 0x1b2431147498462 0xccc394474b8d32 0xbce179839a8e9b 0xaea3a7c391004d))) (q (q (w 0xf4439647518082 0x1bbe01986ee8e5b 0x14f23a9c015029d 0x6f40b94755899a) (w 0x136e31284da837b 0x114a3abc3f7086d 0x15d2176c2e905da 0x10e43144453810a)) (q (w 0x73c2ab4759887e 0xf441ea839a8eb7 0x1d7604c81e687a3 0x105c29dc5170a75) (w 0x1d8621f861a8ebf 0x34004800b09f9 0x1b2433b47638ce6 0xcd23b0c7610872))))))) (q (q (q (q (q (q (w 0xa0415c4765864e 0xfb61f684348503 0xec2357c6af03d1 0xe441dd85fd060e) (w 0x1d8433a4767826e 0x25e04b871c8ec3 0x146238ec009052d 0x113424045198952)) (q (w 0x1da611e81de889b 0x2c2380c2490e01 0x6f2375c1510dd6 0x1b2c35041bd838e) (w 0x141628283828d97 0xa6616682990595 0x15f20c2c3f50309 0x2642cd42cd810a))) (q (q (w 0xa7e14f87388ed7 0x9f43b6c3df0735 0x26412481e484fb 0xbee17d82968edf) (w 0x79a3b8c14502b5 0x114404e8773827a 0xeb23bac48f091a 0xfba181c30305fe)) (q (w 0x60408d451f8a3e 0x1bc604c86f08eef 0xae23bcc3e5085d 0x174a15cc2a104fe) (w 0xa223bdc5c9077a 0xe8a25ec445097a 0x10ca093c3e9024e 0x1b341d8477d846e)))) (q (q (q (w 0xd1c14683368d9b 0x1aac28a8702866f 0x1dfe18e84088e07 0x794049813b0c29) (w 0x2841a1461583d2 0xadc01e85588f03 0x9b413783110646 0x1e0e3568532856f)) (q (w 0x1e023c2c0850c5d 0x1d5a3c3c27104de 0x14cc20b478984aa 0xe6a3c6c6ab0f17) (w 0x18fc1db84170e6a 0xf9431d827304da 0x18ee323842f07ba 0x18aa39ac3230715))) (q (q (w 0x18ec321478f863a 0x9c413786ba8c77 0x18ee21d863a8d77 0x10da3c8c43f0c25) (w 0x13ac391479387ea 0x1d5420b44eb8d76 0xa635180288d77 0x191a3aac2370869)) (q (w 0x1e023cac4390d92 0x1df42bb47978f1a 0x1e3a3ccc6470106 0xef431f42b7856e) (w 0x1bfe37f85128f1f 0xe2a3cdc4d10945 0xa541d3479d81fe 0x1e8601e80b08f3f))))) (q (q (q (q (w 0x1e8e26582b70709 0x1e623d2c6c70c6d 0x1e443ca85e10872 0x18ec32147918c86) (w 0x1e5607c83888c77 0xe223ccc7910f49 0xffc13447a581fe 0x2c43d1846887ff)) (q (w 0xe240808559007a 0x1654315857701ba 0x1e542ca80990f4a 0x18dc31d86130f32) (w 0xada06ec5fb0f22 0x1e04276838b0996 0x3fc138826f0c66 0x156618e838a856f))) (q (q (w 0x105a2cac3470f09 0x1e0435585330f1e 0x15dc2ca862b0c66 0x190c138826f056e) (w 0x18dc31d861301ba 0x32206ec5fb0f22 0x105a064c0ff045e 0x84c0ee42b7878a)) (q (w 0x165611e86d28427 0xe6a2fdc3f5080d 0x184e139826d076e 0x9c4137878d0685) (w 0x18ae1f483a484e3 0x1dfa31dc19507dd 0x6123c2c3e90386 0x79a0c2c2db0632)))) (q (q (q (w 0x96410346b58d6a 0x15d436c85de8f1f 0x15d23c8c0850116 0x65409f4795847a) (w 0x5ca3ccc3ad0762 0x10cc21781870402 0x79c01583428403 0x14fc29984a90d56)) (q (w 0xbfc15547a38152 0x41408482128f4f 0x1c2e38583b08427 0x1ea602082a10a1d) (w 0x1d1608281070e89 0x1d123d5c43b0b79 0xef42dd47458e8e 0x1e2e356878a8e8f))) (q (q (w 0x1eb620b878303cd 0x16d23d7c109020e 0x42408381e70142 0x1b64042856c8f63) (w 0x1b1e1a386c68f67 0x16c23d9c7b30b66 0x14cc20b87b30e8e 0x1ec62d687b10d5a)) (q (w 0x16f23d9c0a103cd 0x2843d747b18f62 0x1ec43b085b68f5f 0x16a415b85b88f6b) (w 0x16bc11881eb0da6 0x14cc3d885b7087e 0x1ed405081e70d5a 0x42408385ad0b7a)))))) (q (q (q (q (q (w 0x1ec61f884368b73 0x16e62dc87ab0b7d 0x1eae2dc81eb0b5d 0x1ed62de87af0b59) (w 0x16a43dbc3bf082d 0x1ee62de85bb0f56 0xaa426484930369 0xebc1d8803b060e)) (q (w 0x121c28a862d0e62 0x41c3dc853f0a66 0x5940af810b0002 0x16a41df85b90f6a) (w 0x1d142de85bb0f56 0x16f43d585a9077e 0x151c1f740018b76 0x410985aa8217))) (q (q (w 0x596146833a82bf 0x16f20dac7af0b79 0x3fc1c742138e8e 0xaa618e8347051b) (w 0x16c42de84390b6e 0x20c2b681b50426 0x16ac0af85af0b5a 0x57e24e85b30002)) (q (w 0x42408387b30b59 0x22c0af84a3020f 0xe3a0afc0010b56 0x1ab408341b5868e) (w 0x10cc10481dd0936 0x57c2df81050212 0x62da80010b56 0x1c4a082c27305c9)))) (q (q (q (w 0xedc0384107876e 0x57e1db874e8213 0x1cda02cc1cf00b1 0xb7c0c24213876e) (w 0x9ce1e386d4830b 0x1cca172c3bb0bf9 0xbac176438f86ce 0x1764025856885db)) (q (w 0xd6c1af82d8878f 0x4040864886b7 0x151e386877a8927 0x7d403a8027093d) (w 0x79c0a681dd031e 0x12a424384590dba 0x7d6000813703a2 0x7d40a6817903b9))) (q (q (w 0x4dc0e8848708b2 0x65c226814c82f3 0xb9409b83bb0322 0x9c03a845083eb) (w 0x1ab41cf81e7002e 0x74424184810d46 0xeec089839101ba 0x5e203ac001026e)) (q (w 0x10520bcc0dd0022 0x114414384190652 0x4c15982ef09ba 0x144c1cf839d0a62) (w 0x53c0a6802502f2 0x113c260851b00ea 0xec43b380dd091e 0x7d41c881370776))))) (q (q (q (q (w 0xb941e9811303a2 0xcbc20a40758002 0x171c20a41f5883a 0x1c9c25d841b050e) (w 0xa1e00082ef09a6 0x105422283270a95 0x1d4143841d03ea 0xe7415982ef02f6)) (q (w 0x3740bc8513073e 0x53417283d30ece 0xeec1d8814f004a 0x1d60008391026e) (w 0x12f20a6c52107dd 0xc4415d41f58002 0x1ab435586b4850f 0xcb404a83428567))) (q (q (w 0xd2a197c2a1064f 0x10561c4838b063a 0xeb2226c6b30d3d 0xb942e743ad8542) (w 0xeb2240c6050cf6 0x2541a043ad8722 0x105c3c181e48907 0xa94361449f8132)) (q (w 0x434f833f012a 0x130627c8378897b 0xa841a1451b892e 0xb641ae83348a63) (w 0x152e000823f03ea 0x15b605281d503cd 0x1c822d4c177023d 0x5dc044808b00fe)))) (q (q (q (w 0x40208151029e 0xadc15985328b57 0x1e3434f45ad8142 0xa5e14b833a8b5f) (w 0xd022d8c31b0715 0xaaa2d9c09b06ea 0x22411f85b58992 0x1fc05880250b6f)) (q (w 0xac2db45b98002 0x16e406781e90126 0x12a423686ab0f02 0x105c2d7853f0a66) (w 0x24e000809b064a 0x16de04d80e10161 0x1112099c0010265 0x400144458002))) (q (q (w 0x112600084488007 0x112a11fc001047d 0x4228444b8002 0x123e000848e88a3) (w 0x113a246c0010919 0x40b5444f8002 0x25e000809682d7 0xdb22dcc0010e99)) (q (w 0x4394436d8002 0x276000809c8b77 0x18522dec0010ee9 0x111422e40018002) (w 0x114423b40438086 0x2c285411d823a 0x117633f800d0012 0x9a22dfc23f05b1)))))))) (q (q (q (q (q (q (q (w 0x10441d745c781f6 0x14cc254851503ce 0x20c2bd45fd8a7e 0x32a316c08b0c2b) (w 0x4720c3c189030e 0x90200ac1dd002a 0x134a08ec16d02de 0x792324c37106de)) (q (w 0x1172359c1d10142 0xb8c16f82dd0872 0x12fc15542dd8d2e 0xf6421842df89a6) (w 0x10c609b86e885c7 0x10da22ec0df0161 0x4dc2d646b587b6 0xf6c13384368b5b))) (q (q (w 0x1b0e09b815084cf 0x161a36ac6ff0739 0x1c2417145878106 0x16d20b8c1710d36) (w 0x8240ef45b5847e 0x1bfe21f867e8dd3 0x1e02384c3d9085d 0x12a4050863d8c7a)) (q (w 0x1c4e29986ab0a7e 0x1c86083833d03d1 0x60e0be81830739 0x189421d87090d35) (w 0x14a2133c69704ce 0x10da294c2a70152 0x16b2384c3db0486 0x14fc25481370e42)))) (q (q (q (w 0x11fa2d6c5330a2a 0x772390c79908a2 0x8dc2c347278226 0x1a6c0b885f3086a) (w 0x1aec15d417187b2 0x19cc2b382a1007a 0x195c18882dd0646 0x1a5c34783cf02e2)) (q (w 0xf6c2028403076a 0x168a0b8c26707b2 0x1ad412182570862 0xed420b853f0952) (w 0xf641ed82670806 0x18340b885d70d2e 0x90c35941718d1e 0x5c60b8862485bb))) (q (q (w 0x161e1cf87770735 0x168e13f835d0ec9 0x6ae08881ab02a5 0x1e6224ac495062d) (w 0xe440af833d0142 0x454142839e82bf 0xa161538106822b 0xc8c2b341398272)) (q (w 0x3b607680e90cfe 0x17ce34b843b02e1 0x14fc10484b904c9 0x6c4384841705c6) (w 0x1a6c34b83230ace 0x100c1da85d70be6 0xf6c202817101da 0x5c437f826707b2))))) (q (q (q (q (w 0xa8433940ed8d2e 0xc8c2b3803d0576 0x14f426686ff0622 0xf3c32b868f082e) (w 0x3b42018405076a 0x99c1ec83db02e2 0x10415e40ed8d2e 0x123409a844a82e3)) (q (w 0x25404f823e84cf 0x9401186fa85c7 0xac11f40238142 0xf6e054844a87b3) (w 0xeba201c13d0a51 0x53a202c193032e 0x5e6089839102f2 0x542096c12d02b5))) (q (q (w 0xaac294c0250056 0x8fc1a184c90acf 0x11222ebc033015a 0x175c2628151026a) (w 0x1fc34f83050ace 0xc9405087810112 0xa9c1a144c58f0e 0x1a4a2ebc2e3047e)) (q (w 0xd5a2f9c5830db2 0x14ac2dc81ff83fe 0x12f41f1841d0736 0x2242eb851d0722) (w 0xd5e19286ab00fe 0xbce14182f30669 0x6ac0a883570265 0x224355869f015a)))) (q (q (q (w 0x36c1c5413380fe 0x122c0fd81f704ca 0x2ac38143578972 0x134c13282a50616) (w 0xd5420f81fd03f2 0x120418e835683f3 0x2ac0a883430756 0x7ec0fb8265015e)) (q (w 0x4cc0fc852b0916 0x14fc24384b9055e 0xe4417981d90d56 0xc9429a86cf0d46) (w 0x4e4044844b08a2 0x17cc20b85330a2a 0x2be03f80850876 0xf5c0b484890a55))) (q (q (w 0xc9400180af02d3 0xe4403f808903b2 0x105c29985150272 0x2be042843b0be6) (w 0x1c4083830707dd 0x149c26e82130292 0x10d20a4c1910a3a 0x15dc32383dd047a)) (q (w 0x175c0a441f98c26 0x14cc28a86ab03f2 0xbcc03f8089010a 0x14d436786a30722) (w 0xeba0a4c325082e 0x1ce20fdc41107de 0x5a426984bd054a 0x1aac19280030896)))))) (q (q (q (q (q (w 0x13dc1b541fd8a2a 0xc741a443578932 0x176a1d5c2cb0592 0x1da438b43d78876) (w 0x2141ca80af0ae6 0xf8c109810d0876 0xcd4295848b02c2 0x121c099835106aa)) (q (w 0x175c28e84510a7e 0x10ec0fc81fd05ae 0x145409c807f010a 0x1b3c35182f30112) (w 0x1aac0ec83910a6a 0x2be19284170a66 0x522099c0410571 0x133409980af0876))) (q (q (w 0xd0a057c4170a7a 0x4ce171823f0a52 0x59c0c9821f04c9 0x2b40d581510282) (w 0xc1415541498156 0x52434f81ab8686 0x112c22484ad08f6 0x1fc09984c9010a)) (q (w 0x159a0fcc3250112 0xc9434f8343060a 0x27c21d81f88427 0xc9409984c90426) (w 0x1aac29f84870972 0x1fc04484170a66 0xd440a4869e83f3 0xb64256847b06ba)))) (q (q (q (w 0xa8c14e844b0892 0x1a9c17683d10942 0x4cc0fc827304fe 0x12e40ec832501ba) (w 0x1a8c367853f090e 0x133429986ab0a6a 0x22404284170a7a 0x1da4349414980fe)) (q (w 0x2b40a7810d0b06 0x14fc24385af03f3 0x5a2109c085082e 0x7e40d5416987aa) (w 0x132423d81410426 0x121c192823f0892 0x105c29986ab0a7e 0x69c03f8089010a))) (q (q (w 0xcc13180b0834f 0x14fc23681a7013e 0x69e21d8149082e 0xa7411f84e3062d) (w 0x9fc17684a10546 0x133429a81a704e6 0x1fc04484170a7a 0x52631f81490362)) (q (w 0xbb41e8835106d9 0x9cc13f86a70546 0x14d435186cf064a 0xc14044853d099a) (w 0x10fc0578148834f 0xb642d182aa815f 0xf5a0a4c23f0992 0x6ae042856f0db2))))) (q (q (q (q (w 0x91c0a640af815e 0x4e42d682e50896 0x5220a6c5330a2a 0x9fc0d382ed07a2) (w 0x1a8c36785b504e6 0xc1429e84cd0a6a 0x5420d3c07f0112 0x4d401981e904be)) (q (w 0x1fc0a681a70dde 0x121c23684a90112 0x1e0418287870a7e 0x1aac050869f064a) (w 0x2bc0d584170a66 0x5361188794815f 0x6ae20681ff0915 0x14aa0fcc6d90ae5))) (q (q (w 0x18441ae84190356 0x11440fe808503f2 0xc941c8811505e6 0x1a8c367853303b2) (w 0x27c04a84170a6a 0x6340a041ab8b5e 0x77a0ffc14f02a6 0x43404280af029a)) (q (w 0x224224847b03fe 0x27c0d580ad012a 0x105c29f84870b5e 0x164402c8556829b) (w 0x15cc2fc822f0427 0x13c17f830900ce 0x534308838f0292 0x117c0b481ff0222)))) (q (q (q (w 0x1124222800308f6 0x21404480ab015a 0x25404f809b0356 0x76419285af067e) (w 0x14fc2318487015e 0x14cc35585350d9e 0xc7c1c54149882e 0x5362ff85570c0a)) (q (w 0x6940dd803b02a5 0x3fc21682690732 0x15cc3088605045e 0x7cc0fc85f90c72) (w 0xcd4295848b03ee 0xdbc2d9835106aa 0x21403f81fd08a2 0xe4409c811505e6))) (q (q (w 0x121c05781d9064a 0x1ac435186cf0a7e 0x14cc28a86ab0a6a 0x53a08ac149082e) (w 0x27c01983430056 0x11ec05681fe8357 0x6ac0d384490686 0x1aac29f8487064a)) (q (w 0x7ce03f80890a66 0x14ac0fb81d70e35 0xcd41cc8397085a 0x1b3c299835106aa) (w 0x17e20ebc5350d62 0x36c0a641f7815e 0xde415180b101be 0x8fc27d83430296))))))) (q (q (q (q (q (q (w 0xb6424c82e30266 0x9a403381ba8297 0x3fc06c804f016e 0x18142c8822f08be) (w 0x2ac0568573088a 0xd0c31c8091013e 0xc14180830d06ee 0x121c236860b0296)) (q (w 0x14cc355853f08c6 0x75c29a838f0112 0x7cc08881f90c22 0x76420b808500fe) (w 0x7e43088439064a 0x52408a808503ee 0x16cc127404f815e 0x65c16c81d3095e))) (q (q (w 0x175c17981e70892 0x4dc09c85ad05ca 0x1b3c29f84a90722 0xc1428a85350d46) (w 0x28434f83250f02 0x22420b85330d56 0x12bc127409180fe 0x24c0c780d982d6)) (q (w 0x7a40e981510222 0x1e8c01981ab0546 0x12a404881a7026a 0x1e04182853f090e) (w 0x1aac050869f064a 0x7a2048c4170a66 0x4d40d280db0e3e 0x8bc0d384c50dde)))) (q (q (q (w 0x188c2c282e504fe 0x21404883d307a2 0x13c05087810d3e 0x1a8c355851501ba) (w 0x14cc254846d090e 0xc9420b853f0a6a 0x2462e0804f815e 0x123c0ba820702e5)) (q (w 0x66c1f880710276 0x74c12b8269086e 0x173c2c6852b01fe 0x11441b785b306aa) (w 0x175c15382f305b2 0x14542ea85c50722 0x1a7c1928781060a 0x45607686ab0142))) (q (q (w 0x174a09ac0ff0829 0x1fc2b7822f022a 0x1a8c04880850112 0x105c29a85330d9e) (w 0x13e057804f0b86 0x24630385950ae5 0x47c0a8815d0281 0x992057c1ff0b52)) (q (w 0x5840ae817d04a2 0x184208ac5a9023e 0x2142fc80910876 0x4e62d780a1009e) (w 0x15ca0a0c3e50c0d 0x5043aa41498e5e 0x1ac10941418ae6 0x9a20a5c1d90b52))))) (q (q (q (q (w 0x69402b8067038a 0x52c0a78153031a 0xbc42b98639045e 0x152c1b3833505d2) (w 0xa8415281410c22 0x11ec23b8169015e 0x1124228800308c2 0x21404480ab015a)) (q (w 0x27c04d826f0272 0x16bc19f80a1012a 0x121c02781d9064a 0x14d4367853f08c6) (w 0x19e20b85330d56 0x5a43a8830105b1 0x9b4171800303ea 0x25619e80950142))) (q (q (w 0x19241b5843b0bf1 0x111427a844b010a 0xc94299800302d2 0x28404f808900fe) (w 0x4e620b835103b2 0x4e4167835f06f1 0x13e404d806706a2 0x27c044807f0892)) (q (w 0x54c0d883168273 0xb4c3a885f9022a 0x26c04a864903ea 0x137c257844b067a) (w 0x114423b800302d2 0x764050809f0892 0x13e404d8378822b 0x17e20a5c09f0892)))) (q (q (q (w 0xb3c168814b087e 0xc9409c8335022a 0x121c25c8533009e 0x133429a86cf0a7e) (w 0x22403384170a7a 0x2b405580a100fe 0x3c407f859c822b 0x134035875a8273)) (q (w 0x4e40a480cb034a 0xb641808573045e 0x5f4216404d86a2 0x6940a9811f0302) (w 0x15cc30881390292 0xcd404a835503f2 0x7641928649009a 0x13604d809f0142))) (q (q (w 0x1ae16882cf06f1 0x1ac21c81410c21 0x11dc0b48115009a 0xc11f844b09f2) (w 0x764192844908a2 0x118c2438533009e 0x14d435886cf0a7e 0x19c20b853d099a)) (q (w 0x28403f8089010a 0x2b4055809b013e 0x16a40d5404d81ba 0x1ae23c8133047e) (w 0x11d4001811f0355 0xe355816302d2 0xeaa04ac3810161 0x1cac0d540ab8796)))))) (q (q (q (q (q (w 0x14cc355853f090e 0xc141a88378815b 0x9c403585010686 0x14cc355808900fe) (w 0x76420b853f090e 0xb441bc4115864a 0x130c1a183050512 0x1aac138806b0a02)) (q (w 0x76429f84870a66 0x105c29a86cf066a 0x5fc034411f864a 0x74c24781ad02a6) (w 0xde416b83550a56 0x3bc057813100ae 0x1184238847b08ee 0x41422484510b56))) (q (q (w 0xa8415882a30162 0x45419a811f0082 0x14d4367846308da 0x14041a18305010a) (w 0x22403f827100d6 0x14fc24385330d56 0x97419281d9082e 0x2b42f185b480af)) (q (w 0xf542c28003045e 0x14fc24381d907a6 0x1842001c5330a2a 0x9340fd40698d92) (w 0x24c09b843103ce 0xb641b38069015f 0xd0c28a84a90006 0x121c138806b0a4e)))) (q (q (q (w 0x1aac2d981d90a7e 0xe19284170a66 0x36c26983870cf9 0x2c4225831105d6) (w 0x10415181710696 0xcc41998003055e 0x14f4266853f08da 0x9c403f8089010a)) (q (w 0x14cc35585b30686 0x1812001c325082e 0x2bc1988573026a 0x1ac29385150952) (w 0x121c29986ab04e2 0xc9420b81d90a7e 0x36c1c4867c80d3 0x9ec1a580b105b2))) (q (q (w 0xcd403482af0082 0xcc402b85b30006 0x21429a86cf08da 0x9c40358343060a) (w 0x14cc355808900fe 0x76420b853f090e 0xd843a54003864a 0x244308405786b6)) (q (w 0xebc0cb824e80d3 0x7a40f3841103a6 0x11242da84af026e 0x12a439d8069015a) (w 0x1aac1a185150a7e 0x9c421c825d0a66 0x1594117805880d3 0xb6407585850b42))))) (q (q (q (q (w 0x1a4020827b0162 0xdbc1b98057066a 0x1ac0f8825d0006 0x1341388343060a) (w 0x19c042808900fe 0x11b424386cf0d56 0x105c29f85350a66 0xe02781d9064a)) (q (w 0x13600180a10b81 0x7d402bc2a70ba5 0x112426040678b8a 0x19c15085d280d3) (w 0xc941a1807f0112 0x105c29986ab009a 0x12c2033c003009e 0x16340ef80b50252))) (q (q (w 0x175c01082a30126 0xd4406482d9047e 0x17542e28067066a 0x1fc04485350d9e) (w 0x1a7c1928343060a 0x105c29986ab009a 0x2142b7822f0b82 0x173c0f8804f0ba2)) (q (w 0x171403440678006 0x73c1344069860a 0x154c00081750d42 0x17542e280df019e) (w 0xbc055406b81da 0x16d4034806b0162 0x9e413d85c900ae 0x11b425485c50662)))) (q (q (q (w 0xa6c03f80890a7e 0x1a7c1928343060a 0x105c29986ab009a 0x13c2e8822f0b82) (w 0x15bc0f885cf01fe 0x19c1688003010a 0xd2c18f8052809b 0x61c1c4838b0252)) (q (w 0x32c2ed87550e92 0xb9c026833506ce 0xcc42e780ff00ce 0x1b3c02785d1064a) (w 0x7c411784170a6a 0x13600180850ade 0x1654029c4390bb5 0x1744042856f009a))) (q (q (w 0x122a001c04f0006 0x1af4217404d88a2 0x10e42fb404f8bee 0xe00181ee80af) (w 0xb1a033c0f30829 0x65c0384069863a 0x1de436c858080d7 0x246008875280e3)) (q (w 0x1232055c0fd0e69 0x8dc2fc40ad8352 0xd7426940af8ae6 0x6b405640b586ce) (w 0x3261f782e4815b 0xeca065c77d0ae1 0x29431a40ef826e 0x45609b82aa820b))))))))) (q (q (q (q (q (q (q (q (w 0x5ca08fc0ed0d41 0x3b422d412981da 0x506076822a8267 0x8820a4c0ed0471) (w 0x3b4111414b81da 0x53e0768224829b 0x220a9c0ed0475 0x3b4005400981da)) (q (w 0x36076800c8017 0x6f20aec0ed0e39 0x3b4365416181da 0x3b6076820082c7) (w 0x5a620d81d30a55 0x123a007c009001d 0x60c10e416b848e 0x5f639a855682e7))) (q (q (w 0x14220bfc00d09e5 0x606004800d0016 0xb620c1c1470005 0x1c8c03f82830bae) (w 0x61e1928089066a 0x14cc36786ab0c12 0xdbc1b884170a6a 0xb7c0128094831b)) (q (w 0xcd40c387810506 0x11b436786ab0d4e 0x105c29f85350a66 0xdbc0c680dd0142) (w 0x1b0204ac32506e2 0x146c182830b0ebe 0xc9419a87230506 0xe6c1ef8442831b)))) (q (q (q (w 0xd0c137851b0506 0x131c23e854d02be 0x60c192837909f6 0xc2c360415f8722) (w 0x1454288815f060a 0x63427284e90d56 0x59c09f415f8c12 0xa9c228804d08fe)) (q (w 0x4fe1c886c1075e 0x59c0ca82850099 0x175c293813f07de 0x134428a808900ee) (w 0x60c19285350a66 0x105c29986ab0722 0xb541aa860903b2 0x13604a815f05a6))) (q (q (w 0x424781e100d5 0x12ac0b9842d07c2 0x1344222845103a6 0x28406e8391054e) (w 0x136a035c6b10d46 0xf3c07981850b62 0x164c30e86170aea 0x214353839503d6)) (q (w 0xc9420b85350d9e 0xa0c182851b069e 0x1b3c35583350f02 0x37420b85350a66) (w 0xc1928095009a 0x1de0f58002809b 0x1aac35381870125 0x105c29a85330d9e))))) (q (q (q (q (w 0x17e2049c32509d6 0xddc049809580ee 0x15a026c04d06ea 0x17ba09fc04d0116) (w 0x17dc28d835500d6 0x21403f8283060a 0x22419a87810116 0x12a436786ab0a2a)) (q (w 0x105c29f85350a66 0x13419286f501ba 0x22c2ef406b827e 0xdd404986f4827f) (w 0x136026806b06ee 0x532035c3f70e1d 0x72c21b872507ee 0x1b7c045858f04ae))) (q (q (w 0x3a049c00306e6 0x1052007c00d0016 0x22c2f580ff0662 0x1de03b80930dbe) (w 0x24e1e681210c55 0x57e09183cd074d 0x14d4367833504f2 0x4fc0c185c3082e)) (q (w 0x13403b861f064a 0x22c0f580ca809b 0x1e440268003010a 0x96c3ab404d809a) (w 0xe72065c15300ef 0x22c2c7413f8722 0x8fc012834282cf 0x5ce21f804c804b)))) (q (q (q (w 0x1fc04d80250b6d 0xf641a14025864a 0x9240538715020a 0x5fa0c3c51b05b2) (w 0xeaa0bfc0090016 0x1e41e784f30092 0x17c06b80d50696 0xc641878437071a)) (q (w 0x3cc2d8817f07ea 0x61c1a783750b4e 0x1e042c5829b060a 0x1a0c1928331010a) (w 0xa0c0af868a8093 0xcd413c80170092 0x14cc25486cf0d56 0x184420b853f0a6a))) (q (q (w 0x60c192843b0bb6 0x12606e8173009a 0x17e12d82590251 0x134024843b088d) (w 0x146c01282d88093 0x1e604585ea804b 0x356360863b020d 0xf3c11e81590755)) (q (w 0x153a06bc64f0afe 0xbc02580b101d2 0x15e41e7831d0592 0x28414d80d70db2) (w 0xc19881f90f02 0x14cc355853f08da 0xcd413c80850d4e 0xc9420b85350d9e)))))) (q (q (q (q (q (w 0x12e024804d087e 0x12c04280710091 0xddc1ba81868097 0x5661c8839e81af) (w 0xa0c06b806702cd 0x1b7c00b83250662 0x22c2f6401780f2 0x12a406e80170ef2)) (q (w 0xcd429986ab0a7e 0x14d4367843f0dea 0xc94026804b082e 0x8c1b640178092) (w 0x10ca024c0890162 0xdf400b404b8196 0x32e0f585f8809b 0x15ca06bc3250f2d))) (q (q (w 0x19c302415f8f02 0x1aac0af87810b22 0x146c18284170a66 0x3741a883250662) (w 0x920afc01706ce 0x14cc044846d0d56 0x5c1a884170a7e 0x32c012c37701ba)) (q (w 0x8c11f40cb8006 0x29c058807f0112 0xac044844a82cf 0x59c067810503d2) (w 0x14cc254846d0d56 0x29c06b84170a7e 0xb6426980cb0057 0xd441b380dd06ee)))) (q (q (q (w 0x169a065c15f002e 0x33e2c5868300ce 0x1a2c13281230dd1 0x104400082f3035e) (w 0xf412485230b6a 0x2c4314856b0046 0xc9406d80ff01fa 0x12a425c80a101ae)) (q (w 0x1a8c367853f08da 0x105c29986ab0a6a 0x22403f80cf082a 0x162c06b830506ae) (w 0xcc406586110d06 0xc06e801706a2 0x12c2c84001810a 0x175c2c140038002))) (q (q (w 0x1404355808900fe 0xc1420b83790a66 0x5c1a8832501ae 0x146c18280d68197) (w 0xc36c80cb06d2 0x406e801706a2 0xda40124003809a 0x436481f90bf2)) (q (w 0xbcc0384025802e 0x1a8c3c885230822 0x14fc29a84a90d9e 0xd441928357082e) (w 0x5c3648421009a 0xac16c407186ee 0x94038836909a6 0xd44000800306ee))))) (q (q (q (q (w 0x606e804d002e 0x146a001c43b0b25 0xd9c05a82d90056 0xc1400b835106c2) (w 0xd7c024402581ae 0xc14050835106fe 0x14fc23684a901ae 0xae20b85330d56)) (q (w 0x1dbc20882f3009d 0x3cc07f858f0bbe 0xc9404286df06ae 0x12a406b830506a2) (w 0x14d435186cf0a7e 0x9401585eb082e 0x17ac20a80170bc2 0x5c19880250056))) (q (q (w 0x42ee80010bc2 0x5e0ec80788003 0x1772000c08b0001 0xf3c1654025812a) (w 0x12605085ae8057 0x7e2012c001004a 0x177421d8611010a 0x60008049004a)) (q (w 0x9618e83cf080d 0x126107811703b9 0xe2a000c08b0001 0x1cb4343404d8632) (w 0x1612027c10d0246 0x1a6404281df047a 0x14d4351804f0876 0x17540f584170c46)))) (q (q (q (w 0x22c00085f10306 0x13e04285888003 0x4a2038c2790591 0xdcc34f40798f1e) (w 0x1b343c04095814e 0xfdc0dc870e8197 0x35e36c804e819f 0x8cc082c3f70265)) (q (w 0xf415d4133829a 0xe2c39a83110aaa 0x59e21e869c82bf 0x16fa0b9c1d10a45) (w 0x4a20c1c2a7054a 0x5aa0c3c1c1036e 0x504219416b848a 0x63628a80748283))) (q (q (w 0x63200ec01d018d 0xe74289850d090e 0x31e0e883910226 0x15ba0c6c0eb0dc1) (w 0x3e42c6418f810a 0x69e0a784328337 0x13a0d4c08b0be9 0x2c26b4135826a)) (q (w 0x1c120d5c00d0012 0xeec09f41ad837e 0x6c601980b0827f 0x1cd2087c10f03b9) (w 0xcac2d940f781ee 0x6ee1df86c2836f 0x60a03cc14900f1 0xeec063418384de))))))) (q (q (q (q (q (q (w 0x1d60898074818f 0x4ca0dec3b90759 0x14641d84133846e 0x32c20884e6837f) (w 0xbc16440cb8142 0x71604285828383 0x19ea06bc0d70351 0xedc2f741a9877e)) (q (w 0x1b4433d41d78bda 0x404581d683c3 0x16020f9c77901ae 0x54c21941f5876e) (w 0xf0c1db865282a7 0x19441de868483ef 0x7d42f941f983ee 0x404284210db2))) (q (q (w 0x7ce3bc81f301ae 0x4a20fac52f085d 0x57419d41fb8332 0x6c604f81b082bb) (w 0x320fec0e90f41 0x28437941ff8176 0x16e02d806c8403 0x1622036c1370565)) (q (w 0xd641c9420f8106 0x84e1f5843707ea 0x68a10ec0830b05 0x4dc3d6405d80ba) (w 0x15ca0d1c1d1077e 0x7640f7421f8106 0x1b6053806c8443 0x68a111c40f067d)))) (q (q (q (w 0x80c10942258142 0x84e0fa80ed0252 0x105a115c2bf080d 0x2840c642398bfa) (w 0xd341e7822a8477 0x1962115c33b0672 0x24211ec569007a 0x31c09f8513090e)) (q (w 0x24609b83bb0226 0xaea063c4590e4d 0x103c0df42458dca 0xa5a0dfc4e703ce) (w 0x104c0df4247800a 0x1e2c36e40cb8196 0x7c436481ee837f 0x67c147812c83df))) (q (q (w 0x8ac1a682c30582 0x72c0b683390676 0x1e4a096c1eb034e 0x4b40f7419f84ae) (w 0x6e41fb822a825b 0x7bc09681ed02a6 0x1e240d3412d8ef2 0x10dc25482dc8457)) (q (w 0x4a420b83f70a7e 0x5741ac820303f2 0x904061815e849f 0x14f410184cd0a82) (w 0x1794007841706b2 0x10cc0fa824f0a8a 0x8c228400f87d6 0x5ac058807d010e))))) (q (q (q (q (w 0x3e363800e8047 0x5f4236803d0b6d 0x14fc2c880af0bfe 0x105c03b80c10186) (w 0x80c0fc81290482 0x5740fa843306b2 0x3e00786c707d6 0xd6405f8007052d)) (q (w 0xfac025815d015f 0x5760a9816f0db2 0x6e40ae83f70049 0x9da007c00f02a6) (w 0x3b40d0830f048e 0xc6416d83f5086e 0x1acc024802282bb 0x11b425481d10142))) (q (q (w 0x14cc355853f08b2 0x1b1c0ae4023882e 0x1b64057400f801e 0x84c101807703da) (w 0xfac219839306b2 0x8ac0f7812d001e 0x4b40ae812d0d8e 0x3e3bc812d0d8e)) (q (w 0x4dc024c0a10195 0x4dc1508048815f 0x4b612187b08197 0x28429987130e06) (w 0xf0c0afc41702bb 0x3c0f986630542 0x199c00781f30c02 0x7cc007864b0cc2)))) (q (q (q (w 0x5be11b861482d7 0x32a0bec04b0b31 0xf3436b40cb8782 0x10fc30c86bf0396) (w 0x7b633383950842 0x5e20b5c77902d5 0x10da0bcc487026e 0xfc40bc85e702c6)) (q (w 0x14fc299851505ca 0x19841e28665056e 0x3c0f986630b96 0x199c0f9800f0c02) (w 0x179a0b1c1f3001e 0x8dc118857b0106 0x58c0f9800f0da6 0x7be21f866682c7))) (q (q (w 0x7cc0b186190cbe 0x7c14c4213801e 0x2c4017815b0056 0x4bc0b7826901b6) (w 0x1acc0f3829b0486 0x11b41a480a102ba 0xedc20b853f0952 0x179c300866303a2)) (q (w 0x199c0f583cf0396 0x3c330821302d6 0x7cc32f81ed03e6 0x186200fc213001e) (w 0x7cc32f801f03de 0x31c29f401f801e 0x74401182b704c2 0x58c30c86650c5e)))))) (q (q (q (q (q (w 0x3c0f985cb078a 0x4dc3c587148057 0x179c331817d078a 0x58c30c85cb0056) (w 0x199c0f9800f0cc2 0x7cc30081f3001e 0x69a015c779001e 0x31e0e5802507ee)) (q (w 0x18bc01180db0829 0x31c30c86610cca 0x7cc0b5801f0056 0x3c0f98601001e) (w 0xb2413c85868047 0x11140588473005e 0x11b4351829b054e 0x14d40ae808100f6))) (q (q (w 0x28407284170a7e 0x179c36c857b0c02 0x198c1c883b70046 0xc741e780c70c32) (w 0x51c00f816b0c5e 0x3c0f986610056 0x1de400781f30cce 0x44c3968178801f)) (q (w 0x8e0d2871e803f 0x1a32015c0a507b5 0x147a052c3d3037a 0x6f41f98497032a) (w 0x4c14540a5814a 0x572009c2bb056a 0xdc0c140c78542 0xacc1d48344806f)))) (q (q (q (w 0xedc30f40e58d56 0xef42f241138c42 0xa8436241638bde 0x5be0cd85c282d7) (w 0xa020bcc54102b9 0xa9c1a2417d8072 0xcb4241409f813e 0xa8419787208337)) (q (w 0x99a0d3c6ab0a2a 0xc0411141bd8262 0x2740f341ed8606 0x74403e8087037a) (w 0x3c19c865c813b 0x3cc00782cc83df 0x17a2109c38903de 0x40c36c81f30116))) (q (q (w 0xe1419182130712 0x1b2407f86de8207 0x1972081c3890206 0x40c0f74213801e) (w 0x61c02d82e08207 0xf42e682930abe 0xaf40b8866d005e 0x14f435184cd0e86)) (q (w 0x19bc1de84170a6a 0xe2c19d831104f2 0x80c06180c507ba 0x10cc21783590282) (w 0x84c00783470c9a 0xbea02dc1030176 0x19b205dc33b0ef2 0x20c2f440c38ef2))))) (q (q (q (q (w 0x3c02d80c58afa 0x2fc00380ba8283 0x19741a383590096 0x10cc2178229001e) (w 0x1e02d81030282 0x1d0a02dc1010e69 0xec22e40bb84fe 0x40e3c581e8817f)) (q (w 0x122008c0110161 0xe720a0c13d054e 0x72403941198232 0x6c0ad41718642) (w 0x43a0c3c125074e 0xd4c052410f8432 0x1aac28a827d0a62 0x119c23283010d46))) (q (q (w 0xe4435280b1048a 0x17a20e4c2a10772 0x22422841ef801e 0x3c34e421380fe) (w 0xe401a81a68447 0x4dc1c886d4806b 0x69e09b86f68073 0x7542b6832d0f35)) (q (w 0x8ae0a682688453 0x1dca0dec1d30379 0x1c419a4027804e 0x8c60e785c680e3) (w 0x7ea02bc1ef00ad 0xbfc0f641ef840a 0x84410d862883db 0x35c33341dd83ba)))) (q (q (q (w 0x2040d8844a81af 0x28422b81e88103 0xf040b541fb864a 0x1d60e8807482d7) (w 0x7a01cc3bb0071 0x10401a401f8776 0x196c1de8692806b 0x1a4c1db868a840b)) (q (w 0x17fc1de86088423 0x162c06781488437 0x15bc0f586de8293 0x71400083bf010a) (w 0x77a0e2c31d0f3a 0x22c2ef81230dc6 0x170c06784530182 0x10ec0e28621077e))) (q (q (w 0x48c0ef40c18002 0x176c04284470292 0x7cc0608693077e 0x4cc13440c18002) (w 0x52613c81c0819f 0x8440e2843b0225 0x30606081f30002 0xa54002801b0ee1)) (q (w 0x24c09084090636 0x151c0fc81c307d2 0x1e7a049c3b502da 0x100420383e702aa) (w 0xa540ab83a68227 0x51400281130636 0x44e21b8331033a 0xe9c091808b02c5)))))))) (q (q (q (q (q (q (q (w 0x151c1da831b052a 0xcc400080c103f2 0xc11a4155800a 0x126c35681e50d72) (w 0xd2c2a1400383ba 0xf9c0f783590016 0xed40aa8401080e 0x304049843703f2)) (q (w 0x6aa0aac3310002 0x1820abc181077a 0xc3c20381a1039a 0x7cc00140618632) (w 0x58c17081ff03a2 0x151c0868123024a 0x3040ab821b03f2 0x7bc1ac40038002))) (q (q (w 0xc1d38295030e 0x9dc296806102ae 0x47c02f811302aa 0x151c1da84370486) (w 0x304198809303f2 0xef42c140038002 0xd2c1c2405f8af2 0xfe4060833100c3)) (q (w 0xed409282950742 0xcc400181f90a8e 0x1dc2049c0010182 0xa5400d83fb000a) (w 0xed404983a70746 0x419881f90a8e 0xe00183f70182 0xcc4001831b00c1)))) (q (q (q (w 0x5dc1ce40038182 0x1864001861a800b 0x6dc269401b8c4e 0xe3c2358455012e) (w 0x1a4a030c4a3094e 0x21c03a4093877e 0x79c2528517090a 0x25e075856a80eb)) (q (w 0x1a72060c05102e1 0x24c2ed41138006 0x1d64000844703d6 0x24e34e81130d06) (w 0xe2089c0770299 0x2a438540398222 0xbf415640a9854e 0x1aac31e41258312))) (q (q (w 0x84c24741558d5a 0x5b61e4875082af 0x26c0cd80110305 0x5c61b980e30d52) (w 0x1160e783210089 0x17d20c0c09b0689 0x5e202bc5eb00ae 0x17bc2ee85f502c6)) (q (w 0x58c19b81d682f3 0x5e20b1c0570bea 0x15c0b184170d8e 0x17a20b1c5e90bea) (w 0x15c0b185e70006 0x37c39f40578bea 0xf740484163807a 0x2463bc842f0cda))))) (q (q (q (q (w 0x90c12b85510b35 0x23e047857c82f3 0x1d8a0c3c3b70185 0xf74217418987d6) (w 0x1340c480070176 0x14d435185590c9a 0x19bc0c3866d082e 0xff409940078ef2)) (q (w 0x5e42be843704d2 0x14fc25481d10106 0x7ac0e58057082e 0x19dc21d861b0c06) (w 0x19b433783b7000e 0x64408540bb8716 0x54413e82e50ece 0x14cc24386a30a2a))) (q (q (w 0x4dc01f853f0a6a 0x193405d85cd0f6e 0x157c18e8391076e 0x1cd41c5866f0c06) (w 0x16c40268763069e 0x1c33b86330ce2 0x1bb40dd403f8cda 0x15a05dc1a5039e)) (q (w 0x884134810b8296 0x180c29f84870176 0x2ee33785cd0f6e 0x72c134814d0189) (w 0x10dc1fb80bb03d6 0x10c43c187b68177 0x52e30185cd0cde 0xc8c1de81630abd)))) (q (q (q (w 0x1e1433784090c9a 0xfa404c814b079a 0x47c301859b02c2 0x2ec121825704a6) (w 0x19dc21d861b007e 0x53c1f64007800e 0x30a01fc255023e 0x14cc3518515003e)) (q (w 0x15c20b853f0a6a 0x180c33783bf0ec2 0x8dc062401f8b9a 0x7c0f581cb04d2) (w 0x10e430d8677007e 0x1e003866b087e 0xedc01485490e85 0x19b421783dd0cde))) (q (q (w 0x1df4047401f8ef2 0x7c32e86c900ae 0x19341de8162803f 0x21432e86c70053) (w 0x4042af80ff0afa 0x19ac07c859b0132 0x1c00f86770872 0xa604c8028803f)) (q (w 0x180a01fc1eb00ad 0x10ba00fc66f003e 0x3b2047c43707f6 0x10ec33b808f0332) (w 0x12da047c01f0c36 0x10cc10482650a6e 0x1c337818701b6 0x19dc025859b0492)))))) (q (q (q (q (q (w 0x26600f861b0876 0x79401380a308a1 0x11cc23b844f03a6 0xe6c0bb80190236) (w 0x12a43518515073a 0xe4429f85350a66 0x54c1ee818b082e 0x18cc3388147085e)) (q (w 0x19bc0c387790cda 0x19dc025859b0492 0x26400f861b0876 0x1e2c378401980ae) (w 0x61c00c85cd026e 0x15c025859b0cde 0x7c30d843b0cee 0xd643b140198c06))) (q (q (w 0x3b409487930406 0x19dc21983eb03ea 0x9e00f861b0876 0x942cd80290abd) (w 0x4742e680f301fa 0xfdc30184330122 0x23c00c81d9004e 0x10fc33b866b0cde)) (q (w 0x1c00f861b0876 0x6609b8238800f 0x19a200fc1d50379 0x1d2012c6770126) (w 0xc4c1c14027826e 0x9e0e880268053 0x12e2be80030af5 0x1d633780030cc5)))) (q (q (q (w 0x19aa047c0f90715 0xbbc2dd4091801e 0x5603e80148133 0x1362051c76100ad) (w 0x7c0f440bb8116 0x1b6a00fc0dd03ca 0x2843b540c3821a 0x37404e848c818b)) (q (w 0x28435681e70262 0x2760e8810f03a2 0x1732076c22f00ad 0x17640298101801e) (w 0x43e0b0872480a7 0xa1a08dc09b02c5 0x5bc2e9838b0542 0x105c29e84cd0236))) (q (q (w 0x17642e785cd04ba 0x16c02986e70aa6 0x14c2e785d90a8e 0x4f40ab411b8b92) (w 0xc2e6411d8276 0x4c618e81b50b96 0x46c09880ff031d 0x4c602985cf0bb2)) (q (w 0x46c09886c70b95 0x10ec2e180530b9e 0x14c08085da80a7 0x8b402b40538bb2) (w 0x46e0ef80568203 0x15a098c22700ad 0x1e402b41238246 0x15e093805680f3))))) (q (q (q (q (w 0xe92093c0070ce9 0x52e1f3840905ee 0x46a0a7c0870b79 0x3c0b341318262) (w 0x54e07985b082a3 0x14540f184110c81 0x55e29f85330952 0x24a002c17b0009)) (q (w 0x4dc0ab409383e6 0x90c3d880ee82af 0x3be29981570a2a 0x6fa025c04b0b11) (w 0x2620abc195032e 0x22c1ce815900fa 0x180a04cc391076e 0x1a062c201018a))) (q (q (w 0x4dc3484159801e 0x5de007867482df 0xe2a0b8c1b702e1 0x10a0bcc10b07fe) (w 0x22c333417b835e 0xfe01f8052830f 0x4a0c4c24b0d71 0x4e26984950976)) (q (w 0x181430080030c05 0x63e0e580528317 0x142a091c12300a5 0x29c15941918872) (w 0x65608f8268814f 0x157c2b480030ab9 0x66607085a4832f 0x18c40cec2330e0d)))) (q (q (q (w 0x20c0b185730aae 0x180c38c85ff0136 0x183c0c583470436 0x3c27941a186f6) (w 0xf3c02941a589fa 0x11607a80448357 0x352054c13d0151 0x70c02940d5876e)) (q (w 0x6ee1e68052836b 0x14a0dec1cd00a5 0x11c02941b98372 0x4860908052808f) (w 0x50a029c15b00a5 0x51c0954143828e 0x51e0a381f08257 0x56e0dd8123074d))) (q (q (w 0x6420dfc2750675 0x6fc05d41c18006 0x6940e086448177 0xedc28441bf89fa) (w 0xa7c05241c18c8a 0x2843c083450656 0xe4428a82a10d56 0xcac2eb85268387)) (q (w 0xa8428a80a501aa 0xc0c052c6ab065e 0x5f40e180350576 0x1a8c13582a104fa) (w 0x14f426685150a6a 0x105c29985090722 0x191427e81a50382 0x6441a3806881ab))))))) (q (q (q (q (q (w 0x6fc26c82750536 0x69406a84d70356 0x105c284815d0c8a 0x13fc32284fd0382) (w 0x35609681e880d3 0x1424096c13705ca 0x14cc28a853f0952 0x1a432281c1082e)) (q (w 0x13f427f80a109aa 0x4b6050812c80d3 0x135c27f80cb0a11 0x1364034816502b6) (w 0x9d405d84fd037e 0x6f407e871080d3 0x105c29d810881fb 0x48402941098d16))) (q (q (w 0x6e4094415b836a 0xa840c04191836a 0xe920d2c6590cea 0x10220dcc3e70522) (w 0xc6c1f3818f0376 0x1cc016806e837f 0x1be0b2864e805b 0x1ce1a183050681)) (q (w 0x7061f081170739 0x1ac41ce81db0859 0x70e207840b0d46 0x19ec0f083bd00dd) (w 0x197c00b803e80df 0x22c01f401780de 0x5e00b861c80df 0x71621d80910d05)))) (q (q (q (w 0x53200bc1a9002e 0x30c02941a98f12 0xbc2de81ab0432 0x1cfc125864f00fa) (w 0x158406d813902c6 0x4bc0c9823104d2 0x1bdc0438243031e 0x19f431b86b70346)) (q (w 0x1164041857f0952 0x30e0e884170a7e 0x6406ac4a901a9 0x105c01f853f026e) (w 0x19ec30280a10186 0x404082810a8187 0x6ac099857f0106 0x59433c812d031e))) (q (q (w 0x12a428a82a10c9e 0x105c29f853302ba 0x30c000865f0cf6 0x24433586050d06) (w 0x71430e4001802e 0x6430040018002 0xcc401240178cc6 0x421c81590123)) (q (w 0x14c08680988187 0x49c01585208203 0x41c0ab830707de 0x40409781090dee) (w 0x12a43518515011a 0x105c29f85350a66 0x11c15780210c8e 0x1a2c1db818f0356))))) (q (q (q (w 0x169c097875c8057 0x12a435187250202 0x162c29f85350266 0x841db802b082e) (w 0x11c0d582af031e 0xfc30881d10d16 0x1a010c1650d26 0x105c308802b818e)) (q (w 0x19a4010865b077a 0x10e434984390eb2 0x12a428a812c8043 0x184415b853f0a66) (w 0x18440778416808f 0x1a2c0b2865b0542 0x10e43348127008e 0x30c3498021077e))) (q (q (w 0x8600081590872 0x49c34980cb0c21 0x236000843902b2 0x196c0b280470d15) (w 0x49c04686930cd2 0x244000843902b2 0x11e00081590872 0x196c015c02b082d)) (q (w 0x6ac34986110872 0x812046c439076a 0x1a048c21102ca 0x56c10840c38142) (w 0x11ac058802f028a 0x1adc2d384a7093e 0x90c08f825704aa 0x77c61103a2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033376864),(1,123703179010133),(2,13134550210374361554989),(3,991318),(4,119860593524869),(5,119860593524871),(6,119860593524883),(7,2072663),(8,153933775552517),(9,29961965646353113882593929260879361990813391798288),(10,6247229765882061438279230744231942),(11,64077533047094323223797782),(12,36574064795469738422902806),(13,123709286776896),(14,6936718953624775114885),(15,767554863178799545422083964932),(16,15033491577),(17,869298092913451057),(18,16913170556),(19,3800484172986658922518),(20,106389051217826614702506001),(21,544992736429285431),(22,7674638256168252833927),(26,8376892688969767052955846305038345),(27,2150190460839210870385625299820553),(28,32644797613767974040477737),(31,12952436776),(33,178283314408939000453610389508),(34,905329638645047431),(35,15033376809),(36,3837386685926659776550),(37,123709286481948),(38,15101190304),(39,10469965909),(41,8560081975006121230376),(43,127558718169140),(44,106115489849489),(45,15101075601),(46,7010555477762455625873),(47,900805695502098460),(48,3467936037169352932579636176921313463501062175),(51,123709286506653),(52,9798992004),(53,1031448023216292015),(54,124825391327875843876003871),(55,12952707112),(56,6896593732291355463455466140115026),(57,1540278906820091926),(58,123709286195302),(59,1433759),(60,783720903834050612),(64,983009019209995691255138590738),(70,1135035207322968104),(71,123709018349727),(72,1135024212408213609),(73,8322211925),(74,12618009843415648755743),(75,1134986279256858657),(76,881449881777718280593219026950),(78,8377397775155182643885397886017577),(79,1540287703718486023),(81,6510264372),(82,68623849709004500470598734502997540868),(83,15237433991081509568543),(84,31435871780660140451487751),(85,15100780689),(86,14610298719827592028177),(87,3837386685926659776553),(90,119688268305299409180672066),(92,14698143901),(93,80273342496821),(95,1261030437732663313),(96,7416370328338242347144),(97,8120623127),(98,1294359),(99,13909313462568936349751),(100,906280311418238056168472035369),(101,463918595274367017),(103,70126110122245297188110493),(106,1950119665238065174),(107,16980279416),(108,32038895686787773401235486),(110,67),(114,124825465155388385798840342),(118,106115556941876),(119,343043177383161720834765516367853426835478),(123,15100797073),(126,8301741978034784763944),(129,4464580474287509782550),(133,106115557081140),(135,869298094659068061),(137,106115556958365),(138,807160482324201356930176049158),(140,107598382910851810972770309),(141,12617809972),(142,262474421304599456975421800487),(143,12953575596),(144,125905692565544),(145,125905154768936),(146,138554371768461),(147,86),(148,12483674284),(149,1026915284114505769),(152,102815344336948),(154,1013426477343899733),(159,13134568225872583925796),(160,468430991934283783),(161,11208278057),(163,1572905),(164,8560226109437931724809),(165,1044961021390094500),(166,106115557081245),(167,421967749342159459622661977500297076244498),(168,65977207939137),(169,123708816744605),(170,15237402456538739040278),(172,2072697),(175,4464580496829645897783),(176,12953534641),(178,15369674953),(179,138546518958145),(180,15237573608719084118071),(181,12101528030948740333609),(182,12101609091893742321705),(183,65974388989991),(184,846835615589746799793427546143),(185,11437373174605322559519),(187,2072696),(188,72241619626106455852318772),(189,11964390762045099975159079520547422212),(190,12101532542244949114885),(191,1135026966690889852),(192,1540282755446259743),(193,262474421489161483201370275844),(194,1135034664748851407),(195,14228062261),(196,11437373171306787676191),(197,116556353503286),(198,1261061224729329681),(199,12953460776),(200,12483698728),(202,869298093988085920),(203,123709286383632),(204,86869472190497),(205,188022797295635),(206,869289846577012881),(207,13893116063),(208,68010084109550616089894943),(210,12618473732320418054175),(211,11437445226701668032534),(212,12953559197),(213,15638011944),(214,7674633752569565028488),(216,1261055727171272711),(218,11879686184),(219,188022595969055),(220,1044961021927202980),(221,15638241320),(222,11879456808),(223,1031448023484866600),(224,107599010100150317097590829),(225,1032479775680835256241600749621),(228,2535556246633138598867306583080968),(246,108211478896886720404004943),(249,16979255381),(251,109959283810405),(252,125357748330601),(253,3210116313280856645670),(254,1261048032200409105),(256,10603913239),(258,1135017065582633065),(259,855787295844065437),(263,10469965877),(265,222656809418758),(269,109959283810358),(270,10469818421),(271,10469425205),(273,8322482263),(274,4464575984431777882153),(276,4501446954581060010003),(277,7121298993149788815517),(280,869299194304897169),(284,36574064795469738422878230),(285,10330613578273650974737),(286,109960827437065),(287,1842008532686258180),(318,107599010100150317097787465),(326,1013428677374386333),(340,1013427027637182621),(345,15237433991081509568534),(378,130567973429475023482552332),(380,130857454641328),(403,188022327394323),(457,119860593524856),(483,905298849701363728),(513,108211478896886720403791879),(514,13208337187768711503919),(536,11437445230550092947487),(549,1787965337157812228),(550,1265563178176782358),(554,3514711),(556,3547445),(558,1261024939570503688),(565,3514649),(566,3547417),(567,3514655),(582,1783483730447679532),(583,1819512527466643500),(585,222655534047238),(590,3416373),(596,3547447),(607,3252551),(613,3481929),(614,3514697),(615,122407650373614628820762655),(631,3468379737511575330854),(642,15348127970173423058976),(643,3514721),(647,436896997308620808),(650,3383655),(651,3481959),(657,11437373174605322534943),(661,1860053722890649650),(664,12618036865013211799574),(668,3121473),(694,1396163716931960851),(731,1261055728781877256),(734,421967749342159459622661963987299036446724),(765,127557309161648),(790,14228357173),(796,106115690315806),(849,3416421),(853,3383639),(854,3383607),(855,2287643984012358369288),(857,1396163717401862197),(859,1396149973036736534),(867,15101239497),(871,3416405),(877,1387141674270367780),(885,31433842382079912250097672),(892,12102023423059460407304),(894,62870636653085369849487502),(896,2398324448454615752712),(897,124825649627337670324174870),(902,109959283810345),(906,11437373174605322436639),(914,869298093987979421),(926,18858582120),(927,544992731664138248),(928,11953868506667541897220),(939,1556655),(940,138551350992993),(950,107599010100150317097787460),(958,16980123805),(959,1062977070509400240),(969,1695934),(973,1400686560898859058),(974,123709018349725),(978,123709555220637),(979,12027736547755672788998),(980,3800466176181677662239),(984,1556591),(987,206716307038249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2755598,get4 s2755598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2755598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x196c0b280990d15 0x14c2b5810d007a 0x4f4351814d0462 0x8e429a858b005e) (w 0x24420b80830e7e 0xfc41fb8693028a 0x105a04cc611031e 0x26421b4101818e)) (q (w 0xfdc17c409981de 0x2e402c817f029a 0x38c2c585a7033e 0x30c04c80e7012e) (w 0x19a40c7808d0c22 0x1d64010804700de 0xfc000843902b2 0x40ac8759008e))) (q (q (w 0xfa40da84088003 0x10ec00d40218376 0x11e0ac8001004a 0x56421d802b0d25) (w 0x81421d81590c22 0xae0ac843b0cb6 0x1be1de81010bf1 0x5f415d81ed0149)) (q (w 0x145401a84cd04fa 0x14cc29e86a30d56 0xe441de82a10a6a 0x185c0378620806b) (w 0x11a015c0070056 0xae000802b0d8e 0x24006800b0175 0xa841de815e808f)))) (q (q (q (w 0x1d40c580030c96 0x1be000837b000e 0x1c0c06280b9043d 0x6fc023843707e2) (w 0x182401a82a10c0e 0x1e4c06e86110bfe 0xac00384170a66 0x8aa03ac00102b2)) (q (w 0x20c2bc808d81fe 0x1d5c015818f018e 0x23410e40978002 0xac0c78757012e) (w 0x1c20b80750002 0x234041805e80eb 0xac0c780750eae 0x1e942b9405f8002))) (q (q (w 0x1acc31c81a10106 0x420b853f0952 0x1d60158243000e 0x3442678055091d) (w 0x10ac06f82f501a6 0x165c2ad820d0852 0x561de80150caa 0x167c2b1803d08b9)) (q (w 0x19400a40558ca6 0x37c05880d10062 0x1541de85970ab6 0x11ac23783590166) (w 0x12a40238279093a 0xc8c1d284a3094e 0xfa435b83110632 0x2840df81210042))))) (q (q (q (q (w 0x2440fc81f703a2 0x5d403a83b50436 0x17c121811f04ae 0x564015806f01ba) (w 0xac01f80070002 0xc443ce821e802b 0x182402082a10576 0x105c29e84cd0bfe)) (q (w 0x5438680070056 0x92c2cf40318002 0x1a3410e809d0172 0x56411286b30d26) (w 0x14cc29f84590952 0x27202fc70d082e 0x1a4c346859f0312 0xc6c04780a1034e))) (q (q (w 0x1164018805f008e 0x105c29f85330952 0x1c01581590f26 0x1d400a870d0002) (w 0x4a018c0150e1a 0x164410080bf036e 0xba418881ed011e 0x1454266816b02da)) (q (w 0x14f401a846d0d56 0x1edc150853f0a66 0x182c30885ff0c12 0xcc406e815906f6) (w 0x54386800100de 0x62009c0070056 0x5e200cc0a10f62 0x1cfc3ab843701b6)))) (q (q (q (w 0x1c3400c86530082 0x4c01580a10002 0x660038031002a 0x152018c1370205) (w 0x28439e803100b6 0x6412182570026 0x400380150e1a 0x2403440138056)) (q (w 0xaa004c00d0016 0x4c000831d0f3a 0x4c00086c70c5a 0x14fa005c02b007e) (w 0xefc3db801701aa 0xc0508663026e 0xdec00580070316 0x1b1c00040038002))) (q (q (w 0x17ea000c0130006 0x48c0a580090632 0x93424640038376 0x14aa003c01f0496) (w 0x362005c1d50652 0x360f481e703a6 0x22009c1bb0d11 0x26079804d02a6)) (q (w 0x65200ac0ab0ad1 0x88c33a4017833a 0x7e07b86808033 0x20c2c481130e49) (w 0x196433a80cb031e 0xae31386910c1e 0x16240788257019d 0xac0d581650106)))))) (q (q (q (q (q (w 0x1a22018c627031e 0x199c0b28031004e 0x183c050802b0116 0x14a015c6910cea) (w 0x1b6c08681170026 0x1df42de869d0432 0x4bc09d802f00fa 0x624277850f010e)) (q (w 0xdcc34a864303a2 0x19d4150802b0b4a 0x16243078627031e 0x12a422c87a90106) (w 0xdcc34881a509e2 0x196433a802b0b4a 0x4ec0e0814e8027 0x29c07281890336))) (q (q (w 0x119435186ad0d56 0x7441b9809b08ce 0xc4c28240318722 0xd8c1ef80430386) (w 0x3940b884030682 0x2c41b986ab0a2a 0x26c018807d0022 0xa4021403581c6)) (q (w 0xdcc0b8809f06c6 0x38c04d80110162 0x86408b86da8053 0x624359824d0b7a) (w 0x140c01484f10952 0x4403e80350936 0x59434480190062 0x190c0e8808b0cce)))) (q (q (q (w 0x1694071809b0d2a 0x1a4400982af0056 0x183a014c60f0cea 0x199c0b28689004e) (w 0x169404d86910116 0xa400986750056 0x11a426586f88027 0x2ac188823d0162)) (q (w 0x3fc32c82a10716 0x19d404d80830b12 0x1a04313802b0b4a 0x1622013c1870026) (w 0xc8c31380830f3a 0x169401380df0ad2 0x1a4400986810056 0x16241548186804f))) (q (q (w 0x189c00986810106 0x5dc0b34013804e 0x1a02014c013004f 0x22015c013004e) (w 0x26107802b0172 0x119435681730c1d 0x4e33a80130b6e 0x169400980ab0479)) (q (w 0x26015820f0012 0xa4009c6c70d01 0x26004808b0cce 0xa612b8207021d) (w 0x18a015c3730b4a 0xb602886fd005a 0xfc004c0010011 0x6600080188063))))) (q (q (q (q (w 0x6201ac0cb0d21 0xfc3134041887a 0x2400086810082 0x10e0188626807f) (w 0xd6405e80570251 0x16943c980770726 0x11e00482430492 0x4a41ac82030235)) (q (w 0x8420383f70006 0x7f42b481bd0646 0x1964150815508ca 0x11c0b281270142) (w 0xfc0dd81230372 0x434880090002 0x452001c0010086 0xcb42b6832700e6))) (q (q (w 0x28406e84bf0896 0xd601a8126807f 0x40b286590006 0x15a001c0010c1e) (w 0x24c33a40478012 0xc4313804d887a 0x199a018c0030cce 0x1360008003009a)) (q (w 0x63408f82310ad1 0xac1598465008e 0x5bc1e586750142 0x1962028c00901da) (w 0x189c0288035806a 0x43078031009a 0x40018667009e 0x13600086668063)))) (q (q (q (w 0x42a027c0090235 0x2405140518012 0x156004807880a7 0x48a02bc0090261) (w 0x434040098012 0x66438040318062 0x35c012405b8b4a 0x1dc02a40258006)) (q (w 0x2c40bd826480ab 0x22403f846b0966 0x79408e84a70d5a 0x92420684250836) (w 0x1ac094405f827a 0x15c18e80210322 0xc33380850096 0x7f400a40098012))) (q (q (w 0x12c29884f108da 0x28419280850d22 0x2433386750cb2 0x19c2d240098006) (w 0xcd2010c249002b 0x15405a805b0292 0x22403f80470896 0xa9415384a30d9e)) (q (w 0x840fd81e90536 0x5bc04286910096 0x1a5433a80a1064a 0x2401280030cce) (w 0x2401a831d0796 0x2601880dd0002 0x6a010c0010085 0x4d4333401b8006))))))) (q (q (q (q (q (q (w 0x2401880010036 0x430740038006 0x6ca001c0030013 0x74095401b800a) (w 0x960008688803b 0x2dc001801d009d 0x3e41348161038e 0x1134058401d8352)) (q (w 0xc401982128063 0x9600180248063 0x400c843d0025 0x7ec11480368027) (w 0x924066869500b6 0xea408c81828067 0x12d40aa800b0d46 0xe440d782650966))) (q (q (w 0x74c3cd85228017 0xcc0058037823a 0xd742118367084e 0xc9405083910856) (w 0x2e34a824901c2 0xbc14d86cf00e1 0x1c5402d81fb0946 0xce12480cd064a)) (q (w 0x10e10582150239 0x6bc216853904c9 0x17c021803707c2 0x2841c8800b0066) (w 0x9240708325055e 0x6ac0208681063a 0x1a543078013009a 0x406e80250032)))) (q (q (q (w 0x4943bf400b824e 0x15a41e381bd01fa 0x162421081ab0016 0x64009804d010a) (w 0xc00080410d02 0x16240208681002a 0x4009804d010a 0x994248801a8017)) (q (w 0x2ac2c482170926 0x119428681fd0ad2 0x10f40aa86810966 0xe4406e80e10492) (w 0x4ec05081410032 0xee409382a10092 0x183c012800b0cb2 0xf40e440138002))) (q (q (w 0x54400f401581d2 0x4c2d280150ad2 0x183c050800b0cb2 0x9400c81270002) (w 0x4348400b81ba 0x2e010800b0027 0x4dc0f484050019 0x6a4014400d8016)) (q (w 0x3d40d68050802b 0x73c00b401980b2 0x6a411d856901f6 0x1b434840178016) (w 0x169400b84650037 0x2c0d480150056 0x4fc036850c802b 0x1a241f081110d22))))) (q (q (q (q (w 0x1db200bc0030016 0x1d0417f83150776 0xd041c1840f0f4e 0x1a8c22a85070302) (w 0x5c00384a3094e 0x1384050869506e6 0x1e001800b0d12 0xd9400380190b49)) (q (w 0x153426184c90882 0xbc1908081047e 0x2c42b4807b0926 0x28411d81b10022) (w 0x189c00a858901ce 0xdcc00d40078016 0xf8401c40118016 0xeec1c8800d000a))) (q (q (w 0x3c34e80110d22 0x119435186ad0a2a 0x284013800708ce 0x1a2434a805301ba) (w 0x430780030016 0x1962002c0010d02 0x1b1c00280078002 0x183a002c04d000e)) (q (w 0xabc003c00b006a 0xcc4002c0050002 0x3e1628184801b 0x182008c1470015) (w 0xeec0578431054a 0x32200ac00b000a 0xc412685170a4a 0xdcc071801509da)))) (q (q (q (w 0x2bc15280a1012a 0x56002800b0776 0x5a40568089007d 0x119437586ad0d56) (w 0xc9411d803b01d6 0x5e002800b0142 0x73c0a1805d00a1 0x15a4022825700b2)) (q (w 0x37400a80170b4a 0x24c0008695026e 0xe4419283bb0152 0x441578127004a) (w 0x4200ac0050016 0x3c0164017851a 0x8c40ca82550182 0x6a407f831d039e))) (q (q (w 0x1aba001c0110006 0xec06f86eb0046 0x4dc2d28003032e 0x2840f980250776) (w 0x5c0d480ff024e 0x400a8681063a 0x14006800b0022 0xc12b801c8007)) (q (w 0x4400080150d02 0x21402540038016 0x400a86810006 0x1c0098005001a) (w 0x90002 0x0 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h110 h111 h120 h123 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755598 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1475 85),(R (R u120 Z2906 120) u128 128),(R Z4054 u91 91)⟩,⟨(R u12 (R u10 Z470 10) 12),Z1728,Z3508,(R Z4138 u124 124)⟩,⟨Z823,(R u37 Z1960 37),Z3757,Z823⟩,⟨(R u21 Z1083 21),(R u64 Z2445 64),Z3953,(R u21 Z1083 21)⟩⟩,⟨⟨Z88,Z1527,Z3158,(R Z4072 u115 115)⟩,⟨(R u12 Z522 12),Z1773,Z3572,(R u12 Z522 12)⟩,⟨Z922,(R u120 Z2056 120),Z3821,Z922⟩,⟨(R u85 Z1169 85),(R (R Z2588 u113 113) u122 122),Z3975,(R u85 Z1169 85)⟩⟩,⟨⟨(R u12 Z161 12),Z1547,(R u64 (R (R Z3286 u56 56) u63 63) 64),(R Z4090 u115 115)⟩,⟨Z671,Z1858,Z3639,Z671⟩,⟨Z962,(R (R Z2193 u44 44) u59 59),Z3866,Z962⟩,⟨Z1220,Z2657,(R Z4018 u91 91),Z1220⟩⟩,⟨⟨(R Z347 u69 69),(R u64 Z1622 64),Z3384,Z4116⟩,⟨(R u12 Z783 12),(R u101 Z1898 101),Z3691,(R u12 Z783 12)⟩,⟨(R u21 Z1046 21),Z2341,Z3909,(R u21 Z1046 21)⟩,⟨Z1352,Z2771,Z4036,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1500,(R (R u120 Z2911 120) u128 128),(R (R Z4058 u91 91) u115 115)⟩,⟨(R u12 (R u10 Z474 10) 12),Z1735,Z3517,(R Z4145 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1971 37),Z3763,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1112 85),(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z3958 u124 124),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1533,(R u64 Z3173 64),Z4077⟩,⟨Z532,Z1787,Z3579,Z532⟩,⟨Z929,(R u57 Z2074 57),Z3830,Z929⟩,⟨Z1188,Z2604,Z3981,Z1188⟩⟩,⟨⟨Z183,Z1559,Z3319,Z4100⟩,⟨(R (R Z720 u74 74) u110 110),Z1867,Z3651,(R (R Z720 u74 74) u110 110)⟩,⟨Z990,(R (R (R Z2272 u76 76) u107 107) u124 124),Z3875,Z990⟩,⟨(R u120 Z1224 120),Z2667,Z4022,(R u120 Z1224 120)⟩⟩,⟨⟨Z376,(R Z1656 u128 128),Z3436,Z4122⟩,⟨(R u12 Z794 12),(R u37 Z1906 37),Z3712,(R u12 Z794 12)⟩,⟨(R u21 Z1057 21),Z2347,(R Z3915 u124 124),(R u21 Z1057 21)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u120 Z2792 120),(R Z4040 u107 107),(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1512,(R u57 Z2927 57),(R Z4063 u91 91)⟩,⟨Z512,Z1755,Z3550,(R (R Z4151 u115 115) u124 124)⟩,⟨Z896,Z2011,Z3780,Z896⟩,⟨(R u21 Z1133 21),(R u57 Z2490 57),(R Z3965 u91 91),(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1539,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4082⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1819,Z3613,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨Z941,Z2117,Z3854,Z941⟩,⟨Z1199,(R Z2618 u59 59),Z3993,Z1199⟩⟩,⟨⟨Z287,(R Z1579 u63 63),Z3325,Z4106⟩,⟨Z745,(R u37 Z1875 37),Z3663,Z745⟩,⟨(R Z1014 u28 28),(R u37 Z2278 37),Z3897,(R Z1014 u28 28)⟩,⟨(R u57 Z1239 57),(R u37 (R u21 Z2710 21) 37),Z4026,(R u57 Z1239 57)⟩⟩,⟨⟨Z404,(R u37 (R u1 Z1677 1) 37),Z3470,(R Z4127 u107 107)⟩,⟨Z806,(R u37 Z1912 37),Z3724,Z806⟩,⟨(R u85 Z1068 85),Z2387,Z3944,(R u85 Z1068 85)⟩,⟨(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u124 124),Z2806,Z4044,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1518,(R u57 Z3111 57),Z4068⟩,⟨(R u12 Z518 12),Z1763,Z3560,Z4158⟩,⟨Z902,(R u120 Z2045 120),Z3792,Z902⟩,⟨(R u85 Z1157 85),Z2560,Z3970,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z156 12),Z1543,(R u64 Z3276 64),Z4086⟩,⟨Z648,(R Z1842 u44 44),Z3619,Z648⟩,⟨Z946,(R (R (R (R Z2166 u74 74) u105 105) u110 110) u122 122),Z3861,Z946⟩,⟨(R u120 Z1215 120),Z2650,Z4001,(R u120 Z1215 120)⟩⟩,⟨⟨Z331,(R u127 Z1595 127),Z3339,(R Z4111 u124 124)⟩,⟨(R Z773 u111 111),(R u37 (R Z1888 u5 5) 37),Z3670,(R Z773 u111 111)⟩,⟨(R u92 Z1029 92),(R (R (R (R Z2325 u105 105) u110 110) u111 111) u125 125),Z3904,(R u92 Z1029 92)⟩,⟨Z1288,(R u101 (R u85 Z2736 85) 101),(R Z4031 u124 124),Z1288⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z1712,Z3496,Z4133⟩,⟨Z813,(R u101 Z1934 101),Z3752,Z813⟩,⟨(R u21 Z1078 21),(R Z2406 u63 63),Z3949,(R u21 Z1078 21)⟩,⟨(R u21 Z1456 21),(R u120 Z2888 120),(R Z4050 u91 91),(R u21 Z1456 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1481 85),(R (R u120 Z2907 120) u128 128),(R (R Z4055 u91 91) u107 107)⟩,⟨(R u12 (R u10 Z471 10) 12),Z1729,Z3509,Z4139⟩,⟨(R Z824 u76 76),(R u37 Z1961 37),Z3758,(R Z824 u76 76)⟩,⟨(R u21 Z1085 21),(R Z2457 u44 44),(R Z3954 u115 115),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1529,(R u64 Z3161 64),Z4073⟩,⟨Z524,Z1774,Z3574,Z524⟩,⟨Z924,(R u120 Z2057 120),Z3823,Z924⟩,⟨Z1180,(R (R Z2589 u113 113) u122 122),Z3976,Z1180⟩⟩,⟨⟨Z164,Z1553,(R u64 (R (R Z3288 u56 56) u63 63) 64),(R Z4097 u124 124)⟩,⟨Z700,Z1859,Z3641,Z700⟩,⟨(R (R (R Z986 u81 81) u91 91) u115 115),(R (R Z2194 u44 44) u59 59),Z3868,(R (R (R Z986 u81 81) u91 91) u115 115)⟩,⟨(R u120 Z1221 120),Z2661,Z4019,(R u120 Z1221 120)⟩⟩,⟨⟨(R Z352 u69 69),(R u64 Z1626 64),Z3399,(R Z4117 u115 115)⟩,⟨(R u12 Z784 12),(R u101 Z1901 101),Z3696,(R u12 Z784 12)⟩,⟨(R u21 Z1048 21),Z2343,(R Z3911 u115 115),(R u21 Z1048 21)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2777 u56 56),Z4037,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1504,(R u57 Z2924 57),(R Z4059 u91 91)⟩,⟨(R u12 (R u10 Z475 10) 12),Z1737,Z3519,Z4146⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1972 37),Z3774,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1129,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3959,Z1129⟩⟩,⟨⟨(R u1 Z104 1),Z1536,(R u64 Z3174 64),Z4079⟩,⟨(R u12 (R u10 Z566 10) 12),Z1788,Z3598,(R u12 (R u10 Z566 10) 12)⟩,⟨(R Z932 u81 81),(R u57 Z2076 57),Z3833,(R Z932 u81 81)⟩,⟨Z1193,Z2613,Z3983,Z1193⟩⟩,⟨⟨Z186,Z1565,Z3321,Z4103⟩,⟨(R (R Z723 u74 74) u110 110),Z1868,Z3656,(R (R Z723 u74 74) u110 110)⟩,⟨Z1001,(R (R (R Z2273 u76 76) u107 107) u124 124),Z3881,Z1001⟩,⟨(R u120 Z1226 120),(R u120 Z2685 120),Z4023,(R u120 Z1226 120)⟩⟩,⟨⟨Z379,Z1659,Z3437,(R Z4124 u107 107)⟩,⟨(R u12 Z795 12),(R u37 Z1907 37),Z3716,(R u12 Z795 12)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2353,Z3916,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1431 92),(R u120 Z2793 120),Z4041,(R u92 Z1431 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1513,(R u57 Z2928 57),Z4065⟩,⟨(R u12 Z515 12),Z1758,Z3551,(R Z4152 u115 115)⟩,⟨Z898,Z2026,Z3783,Z898⟩,⟨(R u21 Z1140 21),Z2511,Z3966,(R u21 Z1140 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1540,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),(R Z4083 u107 107)⟩,⟨Z618,Z1822,Z3614,Z618⟩,⟨Z943,(R u10 Z2135 10),Z3858,Z943⟩,⟨(R Z1205 u56 56),(R Z2619 u59 59),Z3995,(R Z1205 u56 56)⟩⟩,⟨⟨(R Z296 u69 69),(R u127 Z1583 127),Z3327,(R Z4107 u115 115)⟩,⟨Z747,(R u37 Z1879 37),Z3665,Z747⟩,⟨(R Z1015 u28 28),(R u37 Z2287 37),Z3900,(R Z1015 u28 28)⟩,⟨(R u57 Z1248 57),(R u37 (R u21 Z2716 21) 37),(R Z4027 u115 115),(R u57 Z1248 57)⟩⟩,⟨⟨Z405,(R u37 (R u1 Z1678 1) 37),Z3488,(R Z4128 u107 107)⟩,⟨Z807,(R u37 Z1913 37),Z3733,Z807⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2389,(R Z3945 u91 91),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1447,(R (R Z2830 u56 56) u63 63),Z4045,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1519,(R u57 Z3112 57),(R Z4069 u107 107)⟩,⟨(R u12 Z519 12),Z1765,Z3563,Z4159⟩,⟨Z904,(R u120 Z2051 120),Z3810,Z904⟩,⟨(R u85 Z1159 85),(R Z2562 u58 58),(R Z3971 u107 107),(R u85 Z1159 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1544,(R u64 Z3277 64),Z4087⟩,⟨Z651,(R Z1843 u44 44),Z3620,Z651⟩,⟨Z954,(R (R (R (R Z2168 u74 74) u105 105) u110 110) u122 122),Z3862,Z954⟩,⟨Z1216,Z2651,(R Z4003 u115 115),Z1216⟩⟩,⟨⟨Z332,(R u127 Z1599 127),Z3341,Z4112⟩,⟨Z777,(R u101 Z1889 101),Z3679,Z777⟩,⟨Z1038,Z2330,Z3906,Z1038⟩,⟨(R u10 Z1305 10),(R u101 (R u85 Z2742 85) 101),Z4032,(R u10 Z1305 10)⟩⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z1723,Z3500,(R Z4134 u115 115)⟩,⟨Z817,(R u101 Z1937 101),Z3754,Z817⟩,⟨(R u21 Z1080 21),Z2435,Z3950,(R u21 Z1080 21)⟩,⟨(R u21 Z1458 21),(R u120 Z2889 120),(R Z4051 u91 91),(R u21 Z1458 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1487 85),(R (R u120 Z2909 120) u128 128),(R Z4056 u91 91)⟩,⟨(R u12 (R u10 Z472 10) 12),Z1732,Z3512,(R Z4141 u115 115)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1969 37),Z3759,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1106 85),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3955,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1530,(R u64 Z3162 64),Z4074⟩,⟨Z528,Z1782,Z3577,Z528⟩,⟨Z925,(R u57 Z2067 57),Z3824,Z925⟩,⟨Z1182,(R Z2590 u113 113),(R Z3978 u124 124),Z1182⟩⟩,⟨⟨Z174,Z1554,Z3317,(R Z4098 u124 124)⟩,⟨Z705,Z1864,Z3644,Z705⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R (R Z2195 u44 44) u59 59),Z3869,(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨Z1222,Z2662,Z4020,Z1222⟩⟩,⟨⟨Z354,(R Z1627 u28 28),Z3432,Z4118⟩,⟨(R u12 Z789 12),(R u101 (R Z1904 u69 69) 101),Z3707,(R u12 Z789 12)⟩,⟨(R u21 Z1049 21),Z2345,Z3912,(R u21 Z1049 21)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u120 Z2790 120),Z4038,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1507,(R u57 Z2925 57),(R Z4060 u91 91)⟩,⟨(R u10 Z476 10),Z1752,Z3521,(R Z4148 u115 115)⟩,⟨Z883,(R u37 Z1973 37),Z3775,Z883⟩,⟨(R u21 Z1130 21),(R (R Z2486 u111 111) u128 128),Z3963,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1537,(R Z3183 u58 58),Z4080⟩,⟨(R u12 (R u10 Z567 10) 12),(R (R Z1815 u107 107) u115 115),Z3601,(R u12 (R u10 Z567 10) 12)⟩,⟨(R Z934 u81 81),(R u57 Z2080 57),Z3835,(R Z934 u81 81)⟩,⟨Z1194,(R Z2615 u59 59),(R Z3985 u91 91),Z1194⟩⟩,⟨⟨Z247,Z1570,Z3322,(R Z4104 u107 107)⟩,⟨Z724,Z1869,Z3658,Z724⟩,⟨(R Z1011 u28 28),(R (R (R Z2274 u76 76) u107 107) u124 124),Z3891,(R Z1011 u28 28)⟩,⟨(R u120 Z1227 120),(R u120 Z2686 120),(R Z4024 u107 107),(R u120 Z1227 120)⟩⟩,⟨⟨Z400,(R u37 (R u1 Z1666 1) 37),Z3439,(R Z4125 u107 107)⟩,⟨(R u12 Z796 12),(R u37 Z1908 37),Z3721,(R u12 Z796 12)⟩,⟨(R u85 Z1060 85),Z2354,Z3941,(R u85 Z1060 85)⟩,⟨(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u124 124),(R u120 Z2794 120),Z4042,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u124 124)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1515,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4066⟩,⟨(R u12 Z516 12),Z1760,Z3553,(R Z4156 u124 124)⟩,⟨Z899,(R Z2034 u56 56),Z3784,Z899⟩,⟨(R u21 Z1142 21),Z2541,Z3967,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z150 12),Z1541,(R (R (R Z3210 u110 110) u122 122) u128 128),(R Z4084 u107 107)⟩,⟨Z645,(R Z1839 u44 44),Z3615,Z645⟩,⟨Z944,(R (R Z2138 u44 44) u58 58),Z3859,Z944⟩,⟨(R Z1206 u56 56),Z2647,(R Z3997 u107 107),(R Z1206 u56 56)⟩⟩,⟨⟨Z308,(R u127 Z1588 127),Z3328,Z4108⟩,⟨Z764,(R u37 Z1882 37),Z3666,Z764⟩,⟨Z1016,(R u37 Z2290 37),Z3901,Z1016⟩,⟨(R u57 Z1251 57),(R u37 (R u21 Z2719 21) 37),Z4028,(R u57 Z1251 57)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R u101 (R u65 Z1692 65) 101),Z3493,(R (R Z4130 u107 107) u124 124)⟩,⟨Z811,Z1931,Z3742,Z811⟩,⟨Z1076,Z2395,Z3946,Z1076⟩,⟨(R u21 Z1449 21),(R u127 (R u120 Z2840 120) 127),(R Z4047 u124 124),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1521,(R u57 Z3124 57),Z4070⟩,⟨(R u12 Z520 12),Z1770,Z3564,(R Z4165 u124 124)⟩,⟨Z906,(R u120 Z2054 120),Z3817,Z906⟩,⟨(R u85 Z1166 85),(R Z2563 u58 58),Z3972,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z159 12),Z1545,(R u64 Z3280 64),Z4088⟩,⟨Z660,(R Z1844 u44 44),Z3632,Z660⟩,⟨Z956,Z2188,Z3863,Z956⟩,⟨(R u120 Z1217 120),Z2655,(R Z4011 u124 124),(R u120 Z1217 120)⟩⟩,⟨⟨Z334,Z1606,Z3351,(R Z4114 u107 107)⟩,⟨(R u12 Z778 12),(R u101 Z1892 101),Z3689,(R u12 Z778 12)⟩,⟨(R u21 Z1044 21),Z2335,Z3907,(R u21 Z1044 21)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2753,(R Z4034 u91 91),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z1724,Z3503,Z4135⟩,⟨Z818,(R u101 Z1941 101),Z3755,Z818⟩,⟨(R u21 Z1081 21),(R u64 Z2438 64),(R Z3951 u107 107),(R u21 Z1081 21)⟩,⟨(R u21 Z1462 21),(R u120 Z2891 120),(R Z4052 u91 91),(R u21 Z1462 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1496 u89 89) u125 125),(R (R u120 Z2910 120) u128 128),(R Z4057 u91 91)⟩,⟨(R u12 (R u10 Z473 10) 12),Z1734,Z3515,Z4142⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1970 37),Z3762,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1111 85),(R (R Z2483 u110 110) u111 111),Z3956,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1532,(R u64 Z3172 64),(R Z4076 u124 124)⟩,⟨Z531,Z1785,Z3578,Z531⟩,⟨Z927,(R u57 Z2070 57),Z3825,Z927⟩,⟨Z1187,(R (R Z2591 u113 113) u122 122),Z3979,Z1187⟩⟩,⟨⟨Z177,Z1558,Z3318,Z4099⟩,⟨(R Z718 u74 74),Z1865,Z3645,(R Z718 u74 74)⟩,⟨Z989,Z2260,Z3874,Z989⟩,⟨(R u120 Z1223 120),Z2663,Z4021,(R u120 Z1223 120)⟩⟩,⟨⟨Z375,(R u92 Z1637 92),Z3433,(R Z4121 u124 124)⟩,⟨(R u12 Z790 12),Z1905,Z3708,(R u12 Z790 12)⟩,⟨(R u21 Z1050 21),Z2346,Z3913,(R u21 Z1050 21)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u120 Z2791 120),Z4039,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1511,(R u57 Z2926 57),(R (R Z4062 u91 91) u124 124)⟩,⟨(R u10 Z478 10),Z1753,Z3524,(R Z4149 u115 115)⟩,⟨Z894,(R Z2009 u111 111),Z3776,Z894⟩,⟨(R u21 Z1131 21),(R (R Z2487 u110 110) u128 128),Z3964,(R u21 Z1131 21)⟩⟩,⟨⟨Z141,Z1538,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),Z4081⟩,⟨(R u12 (R u10 Z576 10) 12),Z1818,Z3608,(R u12 (R u10 Z576 10) 12)⟩,⟨Z936,(R u57 Z2083 57),Z3841,Z936⟩,⟨Z1196,(R Z2616 u59 59),Z3987,Z1196⟩⟩,⟨⟨(R Z272 u5 5),(R Z1577 u63 63),Z3323,Z4105⟩,⟨Z734,(R u37 Z1873 37),Z3661,Z734⟩,⟨(R Z1013 u28 28),Z2276,Z3896,(R Z1013 u28 28)⟩,⟨(R u120 Z1228 120),(R u120 Z2692 120),Z4025,(R u120 Z1228 120)⟩⟩,⟨⟨Z403,(R u37 (R u1 Z1672 1) 37),Z3465,(R (R Z4126 u107 107) u115 115)⟩,⟨Z801,(R u37 Z1911 37),Z3722,Z801⟩,⟨(R u85 Z1066 85),Z2383,Z3943,(R u85 Z1066 85)⟩,⟨(R (R u92 (R (R Z1444 u76 76) u91 91) 92) u124 124),Z2804,(R Z4043 u115 115),(R (R u92 (R (R Z1444 u76 76) u91 91) 92) u124 124)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1516,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4067⟩,⟨(R u12 Z517 12),Z1761,Z3559,(R Z4157 u124 124)⟩,⟨Z901,(R Z2035 u56 56),Z3789,Z901⟩,⟨(R u21 Z1144 21),Z2551,Z3969,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1542,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z4085⟩,⟨Z647,(R Z1840 u44 44),Z3616,Z647⟩,⟨Z945,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3860,Z945⟩,⟨Z1214,Z2649,Z3999,Z1214⟩⟩,⟨⟨(R Z326 u5 5),(R u127 Z1589 127),Z3331,Z4109⟩,⟨Z767,(R u37 Z1885 37),Z3668,Z767⟩,⟨(R u92 Z1017 92),Z2299,(R Z3902 u91 91),(R u92 Z1017 92)⟩,⟨Z1256,(R u37 (R u21 Z2720 21) 37),Z4029,Z1256⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R u101 (R u65 Z1698 65) 101),Z3495,(R Z4131 u107 107)⟩,⟨Z812,(R u101 Z1932 101),Z3746,Z812⟩,⟨(R u21 Z1077 21),Z2400,Z3947,(R u21 Z1077 21)⟩,⟨(R u21 Z1452 21),(R u127 (R u120 Z2841 120) 127),Z4048,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1525,(R Z3129 u63 63),Z4071⟩,⟨(R u12 Z521 12),Z1771,Z3570,(R u12 Z521 12)⟩,⟨Z908,Z2055,Z3820,Z908⟩,⟨(R u85 Z1168 85),(R Z2565 u58 58),(R Z3974 u115 115),(R u85 Z1168 85)⟩⟩,⟨⟨Z160,Z1546,(R u64 Z3283 64),(R Z4089 u115 115)⟩,⟨(R Z665 u69 69),Z1855,Z3635,(R Z665 u69 69)⟩,⟨Z957,(R (R Z2191 u44 44) u59 59),Z3864,Z957⟩,⟨(R u120 Z1218 120),Z2656,Z4013,(R u120 Z1218 120)⟩⟩,⟨⟨Z344,Z1614,Z3372,Z4115⟩,⟨(R u12 Z782 12),(R u101 Z1896 101),Z3690,(R u12 Z782 12)⟩,⟨(R u21 Z1045 21),Z2340,(R Z3908 u107 107),(R u21 Z1045 21)⟩,⟨(R (R (R Z1339 u74 74) u89 89) u122 122),Z2770,Z4035,(R (R (R Z1339 u74 74) u89 89) u122 122)⟩⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z1726,Z3505,Z4136⟩,⟨Z819,(R u37 Z1959 37),Z3756,Z819⟩,⟨(R u21 Z1082 21),Z2439,Z3952,(R u21 Z1082 21)⟩,⟨(R u21 Z1464 21),(R u120 Z2895 120),(R Z4053 u91 91),(R u21 Z1464 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

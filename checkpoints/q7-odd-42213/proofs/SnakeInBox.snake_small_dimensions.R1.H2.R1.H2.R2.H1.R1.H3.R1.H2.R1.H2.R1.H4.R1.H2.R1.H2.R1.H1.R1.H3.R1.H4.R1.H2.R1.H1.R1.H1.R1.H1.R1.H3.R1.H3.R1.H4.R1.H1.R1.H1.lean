import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2678448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349106503696) (lf 57349) (lf 57349)) (lf 30239321546759) (lf 1026932878448541828) (lf 13503516619794991923246)) (node (node (lf 11342520453) (lf 1597603) (lf 11342520453) (lf 11342520453)) (lf 15906218149) (lf 14966972559) (lf 2056315)) (node (node (lf 99516071190661) (lf 14362894422) (lf 99516071190661) (lf 99516071190661)) (lf 33538661720085) (lf 8389369933) (lf 3293463)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 108202919607636519910162470) (lf 3490135))) (node (node (node (lf 1089541) (lf 15771828248) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 13356277897) (lf 8892402629997261095088)) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 16174948497) (lf 141304224522429)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (lf 1396146124410372118) (lf 12913148743045081579550) (lf 3375401)) (node (lf 855771350710796430) (lf 4362592311) (lf 136904835916005) (lf 3539303))) (node (node (node (lf 13221798021) (lf 10469859356) (lf 13221798021) (lf 13221798021)) (lf 128104984289417) (lf 1925325) (lf 2023651)) (node (node (lf 936845489248256140) (lf 12080144436) (lf 936845489248256140) (lf 936845489248256140)) (lf 106114751783081) (lf 1761367) (lf 17249050873)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 12685107355) (lf 17181688016) (lf 3506485)) (node (lf 319523) (lf 864796144299262110) (lf 136905372803241) (lf 3449251))) (node (node (node (lf 13355901063) (lf 10604077086) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 13758931085) (lf 1135043461982748852)) (node (node (lf 29139004465171) (lf 12214689846) (lf 29139004465171) (lf 29139004465171)) (lf 8855301943827497320616) (lf 991319) (lf 3293443)) (node (lf 102814874558611) (lf 68723839311917) (lf 128108474179749) (lf 3547567)) (node (lf 88255274378863047984037892) (lf 1597507) (lf 13429720636300764741676) (lf 83572547584016)))) (node (node (node (node (lf 548883) (lf 10200834072) (lf 548883) (lf 548883)) (lf 56628540137479) (lf 12027664488512300269574) (lf 1080995317913796814)) (node (node (lf 11342651529) (lf 15302156388) (lf 11342651529) (lf 11342651529)) (lf 1433647) (lf 16174948559) (lf 1007707)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 14832853149) (lf 3490073)) (node (lf 52229017165851) (lf 139100905971885) (lf 9076870068535266394310) (lf 3514795))) (node (node (node (lf 4630618117) (lf 86871887822876) (lf 4630618117) (lf 4630618117)) (lf 26940786647049) (lf 15637979273) (lf 1007715)) (node (node (lf 113809185431687) (lf 11274838056) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 745555) (lf 9445872513900345131196)) (node (node (lf 100615582834823) (lf 136353804124246) (lf 100615582834823) (lf 100615582834823)) (lf 105015642742935) (lf 14967038111) (lf 3522857)) (node (lf 999903581552427150) (lf 4228341815) (lf 16175145191) (lf 3211631))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 1044928033423917192) (lf 1794243) (lf 2056403)) (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 52232641372183) (lf 17249050817)) (node (node (lf 10268885140) (lf 16644923512) (lf 10268885140) (lf 10268885140)) (lf 12550824091) (lf 15504023779) (lf 3424567)) (node (lf 1368227) (lf 1441187619047702576) (lf 1925227) (lf 3219847))) (node (node (node (lf 13745036271621) (lf 138549069316126) (lf 13745036271621) (lf 13745036271621)) (lf 4094042157) (lf 8707854109071898083468) (lf 16577781975)) (node (node (lf 29138736029701) (lf 138550679928886) (lf 29138736029701) (lf 29138736029701)) (lf 3691421747) (lf 1794139) (lf 3416479)) (node (lf 981886983818403986) (lf 68723570810909) (lf 9003056068993060733092) (lf 3342663)) (node (lf 99517145063557) (lf 811075) (lf 132507057823917) (lf 10939924496)))) (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (lf 100616656707719) (lf 15503909063) (lf 141303419363565)) (node (node (lf 86321394720901) (lf 1925155) (lf 86321394720901) (lf 86321394720901)) (lf 3154436111) (lf 132505178595473) (lf 16980598971)) (node (node (lf 47832447000599) (lf 1925315) (lf 47832447000599) (lf 47832447000599)) (lf 1098981675319574676) (lf 16980353181) (lf 3490077)) (node (lf 86441664369572614550798358) (lf 9298023808194401697964) (lf 9076870068535266164902) (lf 3424613))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929608) (lf 1044949476048404616) (lf 679987)) (node (node (lf 113811198828687) (lf 126455112319016) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622121) (lf 14698569875) (lf 9445872510601273245884)) (node (node (lf 118208171532435) (lf 15772450916) (lf 118208171532435) (lf 118208171532435)) (lf 1107986125593821334) (lf 1004422578034032798) (lf 3309867)) (node (lf 18144022437905) (lf 106115691405495) (lf 15638257833) (lf 3359091))) (node (node (node (lf 9597689991) (lf 98966650126366) (lf 9597689991) (lf 9597689991)) (lf 483373) (lf 6241755205) (lf 1728691)) (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 135804653068487) (lf 17248952513)) (node (node (lf 1269787) (lf 16913399932) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 59930162520133) (lf 3359035)) (node (lf 29140078370853) (lf 106115691421873) (lf 1007723) (lf 3441021))) (node (node (node (lf 9731907719) (lf 12080930868) (lf 9731907719) (lf 9731907719)) (lf 7315365933) (lf 7449862223) (lf 25233924200)) (node (node (lf 3557007381) (lf 125357211287616) (lf 3557007381) (lf 3557007381)) (lf 3691405331) (lf 14832853147) (lf 3383707)) (node (lf 51129505521685) (lf 106115557187741) (lf 57731273482279) (lf 3293515)) (node (lf 125906229502117) (lf 1859779) (lf 139104127590605) (lf 105562780467216)))) (node (node (node (node (lf 1597575) (lf 117657945423896) (lf 1597575) (lf 1597575)) (lf 127005875298439) (lf 118211393151111) (lf 141303419314353)) (node (node (lf 112710479093893) (lf 1966243) (lf 112710479093893) (lf 112710479093893)) (lf 91277957943850287122137102) (lf 14027432081) (lf 1711436586065690716)) (node (node (lf 47832446984199) (lf 16644595832) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 6376087583) (lf 3522847)) (node (lf 105014032031895) (lf 35738356244535) (lf 57731273498665) (lf 3359079))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 12175328519692063703106) (lf 2007267)) (node (node (lf 927837191354310790) (lf 136350717116456) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941055115281) (lf 761877) (lf 210014908956734)) (node (node (lf 118209782210711) (lf 15435915366) (lf 118209782210711) (lf 118209782210711)) (lf 4228358203) (lf 140752388325584) (lf 3375413)) (node (lf 35736342732817) (lf 106115691307167) (lf 16712016101) (lf 3252619))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (lf 1925293) (lf 14832771277) (lf 16712114357)) (node (node (lf 14161207443) (lf 13087719478) (lf 14161207443) (lf 14161207443)) (lf 132504104607913) (lf 1108007568553951382) (lf 3195139)) (node (lf 10404369013426366930962) (lf 35738221977645) (lf 13134568226422340206660) (lf 3375425)) (node (lf 55528088969221) (lf 140750441922748) (lf 2056427) (lf 3383707))) (node (node (node (lf 84122371432581) (lf 12886237248) (lf 84122371432581) (lf 84122371432581)) (lf 11879686285) (lf 14966972615) (lf 140754200477940)) (node (node (lf 99516071190675) (lf 16107700288) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 1810525) (lf 3178773)) (node (lf 121506572181645) (lf 139100906021021) (lf 56631493189671) (lf 3490133)) (node (lf 8412490009117514285188) (lf 15369609413) (lf 9298226494919463764140) (lf 125353990062096))))) (node (node (node (node (node (lf 155653) (lf 138548129792016) (lf 155653) (lf 155653)) (lf 56628540153895) (lf 1630279) (lf 132507192058063)) (node (node (lf 92919001391241) (lf 14362001443) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 16040714383) (lf 1024123)) (node (node (lf 99516339626117) (lf 15301640259) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136125476) (lf 8389369885) (lf 3375385)) (node (lf 990895282651824268) (lf 139101174472877) (lf 13208337187768711561254) (lf 3391835))) (node (node (node (lf 1409359877) (lf 16107372568) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 15638077639) (lf 9445818464107209818288)) (node (node (lf 25840603766799) (lf 98967321215016) (lf 25840603766799) (lf 25840603766799)) (lf 12819226791) (lf 16174948497) (lf 139104664395965)) (node (node (lf 87421443301511) (lf 14362173526) (lf 87421443301511) (lf 87421443301511)) (lf 1396149973036613654) (lf 14967070935) (lf 3408169)) (node (lf 999886538786652302) (lf 35738356146207) (lf 15638257893) (lf 3178861))) (node (node (node (lf 1105927) (lf 15771861020) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 1695939) (lf 2023635)) (node (node (lf 936845489248256136) (lf 13087703092) (lf 936845489248256136) (lf 936845489248256136)) (lf 97318524493969) (lf 6376054855) (lf 141304224751809)) (node (node (lf 10330320810210796666888) (lf 1966187) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16845873339) (lf 17181671632) (lf 3522869)) (node (lf 417827) (lf 860289795624386718) (lf 16175145129) (lf 3473785))) (node (node (node (lf 13356032135) (lf 15771877406) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 15906611405) (lf 16712130791)) (node (node (lf 3556941843) (lf 15772074038) (lf 3556941843) (lf 3556941843)) (lf 8855234388183685070992) (lf 712729) (lf 3318163)) (node (lf 120407060603027) (lf 68723839311901) (lf 9003074085041039229124) (lf 3162439)) (node (lf 99517413531813) (lf 565315) (lf 13429788191944845393964) (lf 85771570872336)))) (node (node (node (node (lf 9518817198302440767492) (lf 10939990040) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 14430101703) (lf 1080995317913796782)) (node (node (lf 6198790635083801870468) (lf 15435874339) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 14027448465) (lf 1007675)) (node (node (lf 17044108140563) (lf 876611) (lf 17044108140563) (lf 17044108140563)) (lf 1387141674136010772) (lf 139103053766813) (lf 3293467)) (node (lf 34636831121431) (lf 139100905971869) (lf 9076870068535266394278) (lf 3195235))) (node (node (node (lf 2483200005) (lf 10469269532) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 15638077577) (lf 1007699)) (node (node (lf 96217938927759) (lf 13087604776) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 679955) (lf 9445872513900345000124)) (node (node (lf 118207768879239) (lf 138552827412566) (lf 118207768879239) (lf 118207768879239)) (lf 855784546461073558) (lf 14966972575) (lf 3162411)) (node (lf 18144022470681) (lf 4228341791) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957384) (lf 1925339) (lf 2056371)) (node (node (lf 1812127763) (lf 12080472116) (lf 1812127763) (lf 1812127763)) (lf 132503030849681) (lf 12617996332616565440534) (lf 17249018097)) (node (node (lf 84122707067016) (lf 16912449643) (lf 84122707067016) (lf 84122707067016)) (lf 16845856923) (lf 8634112179769926238370) (lf 3473719)) (node (lf 1466531) (lf 1441187619047702560) (lf 893035) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 11274616867) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 1695823) (lf 16577781943)) (node (node (lf 1677893637) (lf 12885450816) (lf 1677893637) (lf 1677893637)) (lf 3959857203) (lf 6376104027) (lf 3449251)) (node (lf 981886983952621714) (lf 68723570745373) (lf 9003074083391570215076) (lf 3162443)) (node (lf 125906229469349) (lf 1614019) (lf 139104396091597) (lf 92368640737296)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 14430036103) (lf 132507192107217)) (node (node (lf 95117487743109) (lf 1335403) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 1712333) (lf 16846119099)) (node (node (lf 30238650327059) (lf 1966147) (lf 30238650327059) (lf 30238650327059)) (lf 1098977826827436180) (lf 139103053652125) (lf 3359007)) (node (lf 86441664369572614550798350) (lf 9298023808194401632412) (lf 9076870067985174806694) (lf 3457381))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 127556637982856) (lf 1666398938913718322)) (node (node (lf 783713206245908614) (lf 11275165736) (lf 783713206245908614) (lf 783713206245908614)) (lf 26941189333009) (lf 761939) (lf 8255299647)) (node (node (lf 118209782145171) (lf 16107995236) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220062870) (lf 17248805085) (lf 3326251)) (node (lf 35736342749209) (lf 106115691405471) (lf 136905372803301) (lf 3391859))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 7315497029) (lf 9224480056518695862450)) (node (node (lf 14161191059) (lf 138550545711156) (lf 14161191059) (lf 14161191059)) (lf 132504104607917) (lf 122609976533143) (lf 1157563659344281792)) (node (node (lf 17044376608787) (lf 138555109113976) (lf 17044376608787) (lf 17044376608787)) (lf 68723839311931) (lf 55531981545509) (lf 3391803)) (node (lf 55528357437477) (lf 141300197744817) (lf 1941739) (lf 3506557))) (node (node (node (lf 92919001325703) (lf 12214255651) (lf 92919001325703) (lf 92919001325703)) (lf 7315234829) (lf 14027448519) (lf 141303956283625)) (node (node (lf 3556941829) (lf 126456722931776) (lf 3556941829) (lf 3556941829)) (lf 12282405043) (lf 14967070875) (lf 3522823)) (node (lf 85837127663781805736280084) (lf 139101174472891) (lf 61029942616103) (lf 3342667)) (node (lf 125905692565637) (lf 1613893) (lf 139104127590573) (lf 9664225296)))) (node (node (node (node (lf 1335443) (lf 125354526933016) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 127008023044231) (lf 132506789224625)) (node (node (lf 112711552966797) (lf 16643981347) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 132505178579089) (lf 1711436586065690684)) (node (node (lf 84023517438318590189256710) (lf 16912449603) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307680295) (lf 6376054863) (lf 3178789)) (node (lf 105014031999119) (lf 4362592315) (lf 66527500754985) (lf 3408231))) (node (node (node (lf 13221601413) (lf 117658213859356) (lf 13221601413) (lf 13221601413)) (lf 128104447402121) (lf 1695949) (lf 2007251)) (node (node (lf 792713258540826760) (lf 138549740404776) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737416605713) (lf 565269) (lf 210014103650366)) (node (node (lf 118209782145159) (lf 15772467302) (lf 118209782145159) (lf 118209782145159)) (lf 4094124083) (lf 14899970256) (lf 3391797)) (node (lf 35736342700049) (lf 105015911309471) (lf 136904835899561) (lf 3375481))) (node (node (node (lf 11208351879) (lf 117658348077086) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 15906513101) (lf 16980549861)) (node (node (lf 7748434236364146507923) (lf 117659958689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030800529) (lf 1108003719927611542) (lf 3227907)) (node (lf 87421711769747) (lf 35738221977629) (lf 13134568226422340206628) (lf 3408193)) (node (lf 55528894341157) (lf 1153027620231151792) (lf 1941613) (lf 3408255))) (node (node (node (lf 9731907717) (lf 548899) (lf 9731907717) (lf 9731907717)) (lf 15906250925) (lf 16040714439) (lf 136905708437736)) (node (node (lf 99516339626131) (lf 136352327729216) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 8389369947) (lf 3211543)) (node (lf 846763051944411276) (lf 106115557138605) (lf 61029808136231) (lf 3539285)) (node (lf 1368103) (lf 13758931077) (lf 1957999) (lf 126453501706256))))) (node (node (node (node (node (lf 548869) (lf 85772107743256) (lf 548869) (lf 548869)) (lf 56627600613383) (lf 56630687948871) (lf 132507192058031)) (node (node (lf 10268844169) (lf 14362632278) (lf 10268844169) (lf 10268844169)) (lf 15906349229) (lf 8781650092566125265038) (lf 8389615707)) (node (node (lf 702645114753925252) (lf 15302418532) (lf 702645114753925252) (lf 702645114753925252)) (lf 1387141674136125460) (lf 68725718491165) (lf 3408153)) (node (lf 1302559) (lf 139101174472861) (lf 13208364209916567142438) (lf 3211615))) (node (node (node (lf 2483101701) (lf 136349643374616) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 14027382921) (lf 9445818464106941382832)) (node (node (lf 43432789811215) (lf 100066832859176) (lf 43432789811215) (lf 43432789811215)) (lf 11745419407) (lf 1728595) (lf 139104127525053)) (node (node (lf 100615985504407) (lf 15772336214) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579116744491030) (lf 14967070879) (lf 3424553)) (node (lf 999903581552459926) (lf 4362592303) (lf 128108608659625) (lf 3309933))) (node (node (node (lf 1543577607) (lf 16107405340) (lf 1543577607) (lf 1543577607)) (lf 1044931881915957412) (lf 1794255) (lf 2023603)) (node (node (lf 936845489248239752) (lf 117659824472116) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030849705) (lf 6376054807) (lf 17249050865)) (node (node (lf 84122707067016) (lf 1966315) (lf 84122707067016) (lf 84122707067016)) (lf 12819325083) (lf 6913040483) (lf 3359031)) (node (lf 811043) (lf 1581121) (lf 16712016041) (lf 3539321))) (node (node (node (lf 1122313) (lf 16107421726) (lf 1122313) (lf 1122313)) (lf 1053944579064430754) (lf 14832738445) (lf 16712130775)) (node (node (lf 29139004497941) (lf 16107618358) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320592) (lf 8120885273) (lf 3326211)) (node (lf 120407194820755) (lf 33538661785629) (lf 9003074085041039229092) (lf 3211591)) (node (lf 95119098552453) (lf 581699) (lf 139104396091621) (lf 86871082516496)))) (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 15503843527) (lf 1080995317913600174)) (node (node (lf 24740957921293) (lf 15436374118) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 16174948559) (lf 8255135803)) (node (node (lf 17044108140551) (lf 1925187) (lf 17044108140551) (lf 17044108140551)) (lf 846776247694688404) (lf 16980353229) (lf 3391773)) (node (lf 52229017165847) (lf 139100905906333) (lf 8781695141208057757862) (lf 3375461))) (node (node (node (lf 4630683653) (lf 10940022812) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 127557309087940) (lf 1007667)) (node (node (lf 113810124972175) (lf 117659019165736) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 14698602707) (lf 9445872513899808129212)) (node (node (lf 118209782161559) (lf 126459138850916) (lf 118209782161559) (lf 118209782161559)) (lf 1107989974220161190) (lf 122610245099679) (lf 3195179)) (node (lf 18144022470673) (lf 4228309039) (lf 16712016103) (lf 3342703))) (node (node (node (lf 4765048839) (lf 10940039198) (lf 4765048839) (lf 4765048839)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 1859795)) (node (node (lf 82814444134824463330082835) (lf 15772057652) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766697) (lf 122609976631495) (lf 141303956250817)) (node (node (lf 10268885128) (lf 16913358972) (lf 10268885128) (lf 10268885128)) (lf 1548349) (lf 1876069) (lf 3506487)) (node (lf 1859747) (lf 1441187619047604256) (lf 909419) (lf 3391869))) (node (node (node (lf 9739988966106397196292) (lf 11275624488) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094009381) (lf 6375989319) (lf 16577650871)) (node (node (lf 3556974613) (lf 13087801408) (lf 3556974613) (lf 3556974613)) (lf 3557187603) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 1286173) (lf 95507501207548606221221916) (lf 9003074085041038983332) (lf 3195211)) (node (lf 125905424130181) (lf 1630403) (lf 139104396091565) (lf 98965710602256)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 15503777927) (lf 141303419347153)) (node (node (lf 95118293082253) (lf 1925283) (lf 95118293082253) (lf 95118293082253)) (lf 4228243471) (lf 16174948557) (lf 1135045110511911098)) (node (node (lf 30238650327047) (lf 1966275) (lf 30238650327047) (lf 30238650327047)) (lf 9002857884217955877012) (lf 1135028616763637916) (lf 3440927)) (node (lf 86441664369572614550765582) (lf 9298010295745849426076) (lf 1908841) (lf 3506533))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 127557309087880) (lf 2023669)) (node (node (lf 927828394321764486) (lf 15771959336) (lf 927828394321764486) (lf 927828394321764486)) (lf 35737416622097) (lf 679957) (lf 210014909087838)) (node (node (lf 100615985488007) (lf 136354743648356) (lf 100615985488007) (lf 100615985488007)) (lf 9076653868811560468630) (lf 17248805073) (lf 3457327)) (node (lf 35736342749201) (lf 106115691372719) (lf 16175145189) (lf 3424627))) (node (node (node (lf 11208302727) (lf 105563719991326) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 7315628109) (lf 16980582645)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (lf 132503030833297) (lf 1108007568553951430) (lf 3162371)) (node (lf 32437673631771) (lf 33539064504349) (lf 59930430971941) (lf 3522875)) (node (lf 29139809902597) (lf 106115624304816) (lf 1958123) (lf 3539325))) (node (node (node (lf 10268778631) (lf 12215148598) (lf 10268778631) (lf 10268778631)) (lf 11879686309) (lf 14966989007) (lf 1153058410315284712)) (node (node (lf 83417800140907063963435012) (lf 12885778496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550840499) (lf 16846119067) (lf 3178761)) (node (lf 85837127663781805736230924) (lf 103916399665309) (lf 61029808365639) (lf 3391829)) (node (lf 125906229436549) (lf 6778626117) (lf 8855504637150434525356) (lf 13087408144)))) (node (node (node (node (lf 1597587) (lf 126454038577176) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 8486466157489704943750) (lf 9445818464107210014928)) (node (node (lf 918828891648401540) (lf 16644333688) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 1974481) (lf 1711436586065559612)) (node (node (lf 87421443301523) (lf 16913031292) (lf 87421443301523) (lf 87421443301523)) (lf 1396149973036711974) (lf 6376054815) (lf 3227941)) (node (lf 122606218043535) (lf 35738356211759) (lf 66527500738601) (lf 3424615))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (lf 128104984289445) (lf 1679555) (lf 2007219)) (node (node (lf 936828446616682632) (lf 100067638165556) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737416572945) (lf 6241689621) (lf 1720442135247568958)) (node (node (lf 6715326495144419672198) (lf 16108011622) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178124558541550665754) (lf 17181688028) (lf 3424565)) (node (lf 1335331) (lf 105015642808479) (lf 15638241449) (lf 3408249))) (node (node (node (lf 13355835527) (lf 125354929586206) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 14832738501) (lf 16980549813)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 132504104607889) (lf 1108007568553853078) (lf 3252619)) (node (lf 102815008792731) (lf 68723839311925) (lf 13134550210374361710628) (lf 3440961)) (node (lf 55528894275589) (lf 140750441922736) (lf 68726792429645) (lf 3441023))) (node (node (node (lf 92919001325701) (lf 1597475) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 13893165199) (lf 140754200477928)) (node (node (lf 86321931657349) (lf 138551351017536) (lf 86321931657349) (lf 86321931657349)) (lf 12550824083) (lf 6241869853) (lf 3227927)) (node (lf 990878240020267148) (lf 106115557138589) (lf 13208364209916567371846) (lf 3359063)) (node (lf 30239724216359) (lf 15369543813) (lf 7449927759) (lf 15771762704))))) (node (node (node (node (node (lf 286727) (lf 86871619387416) (lf 286727) (lf 286727)) (lf 56628540203047) (lf 56630687883271) (lf 132507191861423)) (node (node (lf 11342585993) (lf 15301640227) (lf 11342585993) (lf 11342585993)) (lf 15906218125) (lf 1712335) (lf 8389615675)) (node (node (lf 810733704834072708) (lf 15435874371) (lf 810733704834072708) (lf 810733704834072708)) (lf 1387137825643986964) (lf 16980353243) (lf 3424537)) (node (lf 18144022454295) (lf 103915996946589) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 57727649128487) (lf 15637995657) (lf 9445818463007429755056)) (node (node (lf 87420906365063) (lf 105564391079976) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 712787) (lf 9445872513900345131228)) (node (node (lf 118208171548823) (lf 16107880534) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841255) (lf 14967038159) (lf 3457321)) (node (lf 999903581552459918) (lf 4362592287) (lf 136905372803303) (lf 3342701))) (node (node (node (lf 4764803079) (lf 136349911810076) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 1925327) (lf 2056419)) (node (node (lf 1204243) (lf 125356405981236) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 5839052823) (lf 141304224686273)) (node (node (lf 84122707067016) (lf 16643981419) (lf 84122707067016) (lf 84122707067016)) (lf 16845889723) (lf 106993846205060452603936802) (lf 3408183)) (node (lf 1351843) (lf 11806208975238779502624) (lf 9150666052579048063144) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 136350046027806) (lf 13745036271623) (lf 13745036271623)) (lf 3288703013) (lf 15906480269) (lf 16712130743)) (node (node (lf 1946361877) (lf 136351656640566) (lf 1946361877) (lf 1946361877)) (lf 1466419) (lf 991257) (lf 3350935)) (node (lf 981871590655615122) (lf 68723570810925) (lf 8707908163813707907236) (lf 3227975)) (node (lf 125905692598437) (lf 680003) (lf 132507057823949) (lf 9663963152)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 13893165191) (lf 1076488969238724782)) (node (node (lf 42333143965709) (lf 876579) (lf 42333143965709) (lf 42333143965709)) (lf 7449485359) (lf 14027448465) (lf 16980599003)) (node (node (lf 30238650343447) (lf 1597547) (lf 30238650343447) (lf 30238650343447)) (lf 1098981675319574692) (lf 14832738461) (lf 3440925)) (node (lf 52229017165839) (lf 7084401006900703232156) (lf 9076843046387410583718) (lf 3391845))) (node (node (node (lf 9463472261) (lf 92369446043676) (lf 9463472261) (lf 9463472261)) (lf 10920940888539839889416) (lf 114362498449544) (lf 811059)) (node (node (lf 113810124955783) (lf 125355600674856) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 14430134419) (lf 9335178535360133824700)) (node (node (lf 100615985488019) (lf 15301697636) (lf 100615985488019) (lf 100615985488019)) (lf 1107989974220161174) (lf 122609976598687) (lf 3244331)) (node (lf 35736342749213) (lf 4228309023) (lf 136904835915945) (lf 3482023))) (node (node (node (lf 79187223900077411688054791) (lf 92369580261406) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 385069) (lf 1679437) (lf 1859763)) (node (node (lf 10134659219) (lf 16107601972) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 118211661586583) (lf 17249018049)) (node (node (lf 10268868744) (lf 16644964472) (lf 10268868744) (lf 10268868744)) (lf 35738222026805) (lf 57731139264549) (lf 3522871)) (node (lf 1351717) (lf 1441187618913386528) (lf 876643) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 12080021539) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 7449731143) (lf 2039929)) (node (node (lf 29139004465157) (lf 117660629778496) (lf 29139004465157) (lf 29139004465157)) (lf 3959873587) (lf 14967087323) (lf 3547567)) (node (lf 33537051025429) (lf 106115557187765) (lf 1892455) (lf 3244363)) (node (lf 99517413499013) (lf 1728707) (lf 132507057627309) (lf 100065222246416)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 127008023109831) (lf 132507057660081)) (node (node (lf 112710479126669) (lf 1966115) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 16174948557) (lf 2072701)) (node (node (lf 47832447049751) (lf 16643981379) (lf 47832447049751) (lf 47832447049751)) (lf 1098981675319459988) (lf 1826911) (lf 3490079)) (node (lf 87421577519247) (lf 1564735) (lf 66527500755045) (lf 3539301))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (lf 97318121824393) (lf 127557309071496) (lf 2056437)) (node (node (lf 927837190414786694) (lf 16107503656) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605737) (lf 761925) (lf 210014909087806)) (node (node (lf 118208171532423) (lf 138553766936676) (lf 118208171532423) (lf 118208171532423)) (lf 1531963) (lf 17248788689) (lf 3178801)) (node (lf 35736342732825) (lf 106115691372703) (lf 132506789388457) (lf 3539315))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 14027432133) (lf 16712114405)) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 999917328870719638) (lf 3187075)) (node (lf 50029859676187) (lf 68723570860085) (lf 57731139018789) (lf 3178813)) (node (lf 55528894308389) (lf 1153027620231151792) (lf 1925347) (lf 3359103))) (node (node (node (lf 11342520455) (lf 12885426211) (lf 11342520455) (lf 11342520455)) (lf 12685025453) (lf 16040730831) (lf 1153058410315284712)) (node (node (lf 86321931657363) (lf 15772155968) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 9224371956933029675162) (lf 3391763)) (node (lf 121506572230805) (lf 139100906021045) (lf 61029808365607) (lf 3424597)) (node (lf 6641602578041397330052) (lf 6778560517) (lf 9298240007368015970476) (lf 117657408552976)))) (node (node (node (node (lf 873787397950718084) (lf 10201423896) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 14027382981) (lf 9445818464107210014896)) (node (node (lf 918828892453707908) (lf 16912449571) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702671) (lf 1712273) (lf 14020088513050138345532)) (node (node (lf 100615582834835) (lf 125358687682646) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036711958) (lf 6375989279) (lf 3309861)) (node (lf 122608365592727) (lf 35738356211743) (lf 132506789404901) (lf 3457383))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (lf 128104447385737) (lf 1794253) (lf 2056439)) (node (node (lf 7674638247921714299016) (lf 105565196386356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11215908654132681342992) (lf 1531274456344330260) (lf 141304224751857)) (node (node (lf 7896026205551422750854) (lf 136354877866086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819341499) (lf 140752388325584) (lf 3473717)) (node (lf 303139) (lf 864796144299327662) (lf 16712081641) (lf 3424633))) (node (node (node (lf 11208417415) (lf 126454441230366) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 15906480325) (lf 16443547829)) (node (node (lf 1677893651) (lf 126456051843126) (lf 1677893651) (lf 1677893651)) (lf 7084346957107568115856) (lf 9076798001593970114710) (lf 3260675)) (node (lf 120407194837147) (lf 35738221912093) (lf 13134568226422339960868) (lf 3522881)) (node (lf 88253503491431971867082756) (lf 140750441906352) (lf 68726792429613) (lf 3539327))) (node (node (node (lf 10268778629) (lf 1335363) (lf 10268778629) (lf 10268778629)) (lf 11611185293) (lf 16040845519) (lf 140754200461544)) (node (node (lf 99516339658901) (lf 14362001475) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 68725718605853) (lf 3277079)) (node (lf 990895282651873428) (lf 139101174472885) (lf 13208364209916567371814) (lf 3424599)) (node (lf 56628003282983) (lf 125907840311429) (lf 7449927727) (lf 16107307024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25560d7839f0795 0xcae19586450665 0xc36186863d062d 0x7be08181ef070e) (w 0xc32199c2f3065d 0x1ae24abc10303d2 0x256e1d789598d06 0x1ab23c7c7cf0f1d)) (q (w 0xc12356c6b10c6e 0x257617486b181da 0x1f324afc7d90e89 0x11740c049618f9e) (w 0x18e42b6496388c2 0x7f418e45678ace 0x1cbc0f08253075a 0x1b6c36b86dd0e36))) (q (q (w 0x5aa2b6c00b0daa 0x25960be81830682 0x1d3435c862d063d 0x1e0437586ed0fba) (w 0xba418f49678efe 0x1f5a4b5c11712d3 0x1ae43e5896d8fb2 0x1a0c28e896f8d3a)) (q (w 0x56c07d817a92e3 0x474091801e92e7 0x135c32184dc92eb 0x1376293840b09af) (w 0x25de0db80e70285 0x231a4bcc0e50609 0x25ee46788d30bca 0x25f632c865d12a5)))) (q (q (q (w 0x9924bfc63f0d4d 0x15f21d9c3b30772 0x1f3c38643b98a8a 0x1f5c3ec87ba8e1b) (w 0x171432a867e9303 0x228c46989838d82 0x1f3c3ad498591a2 0x19fc31a867c930f)) (q (w 0x19fe3e4876c8cfb 0x18ca4c4c49d0a71 0x1ae23d8c6f10f62 0x262e3ac86f10fae) (w 0x1ce24c6c7c10e79 0x264618e898f92be 0x213c4c9c5c50cf9 0x1f3c3ba499590ce))) (q (q (w 0x265e2f285628eeb 0x104433482130b1d 0x229c47988d51333 0x10442c7499b91de) (w 0x20644cc880c933b 0x1cea4ccc811103a 0x16c4479499f930e 0x26624cdc8a71336)) (q (w 0x266640e880d0b62 0x1ad24d0c41109b5 0x264418349a38d06 0x269601183069323) (w 0x1dda4d3c6550cf1 0x14a426c47778f82 0x26ae34186b69353 0x1ae24d6c41309ad))))) (q (q (q (q (w 0x26c634189af8742 0xf324d9c7d90eb1 0x26d63eb86f10eb2 0x257c3ac49b78d6e) (w 0x1d744c6830a9373 0x19f24dec3c71377 0x191418849bf8b7e 0x1bee37d811a9383)) (q (w 0xc72166c2cd04c9 0xf32148c2950522 0xb641ef42958742 0x27163a2831c9387) (w 0xc1a4e3c49d0a85 0x199c33d49c985d2 0x1ab24e6c5c51397 0x1b8c38049cf8bca))) (q (q (w 0x1bb637687108dc7 0x10e439887870ee1 0x199433c470184a6 0x197432a88d08e23) (w 0x274e108833093a3 0xc424eac6670cf1 0x171433d49d785ee 0x276e209801e93b3)) (q (w 0x277632e837f0d55 0x1cce12986e70e65 0x136a4c8c2e91321 0x1f3c3de49df8c76) (w 0x18c12449e18e76 0x2796317855c93c7 0x279e1c5865d0d55 0x1bf24f4c69104c9)))) (q (q (q (w 0x115c21a46fd8f72 0x9d413249eb8866 0x27be3e7873a93db 0x246644e8919003d) (w 0x144c4f8c5eb0d59 0x1de43c4874093e7 0x27de17d801e93eb 0xcaa4fcc38b0621)) (q (w 0x26cc3eb49fb8416 0x27fe4da86ba93fb 0x276a3bcc7890ef1 0x72412449db87da) (w 0x176c3564a01838e 0x28163e087be9407 0x28263388a078eba 0x148c4d64a0b879a))) (q (q (w 0x283e29484d6941b 0x1872508c7d90f31 0x19441984a138bca 0x18b435c4a158c86) (w 0x286606881a0942f 0x94a50dc50d0a71 0x3dc0a347318e62 0x287e28889e6943b)) (q (w 0x1892510c47b0c1d 0x117c30e4a238da2 0x10544fb8330944b 0x11324fbc2130cd6) (w 0x150c23c84ef08ba 0x58c27b4a278a82 0x216400f4a298962 0x4ac0908859909a)))))) (q (q (q (q (q (w 0x25d442d4a2b824e 0x25d651588851202 0x21d4515c66d0661 0x27e2516c1c90396) (w 0x92a4fcc2f30cba 0xf7a517c5c305b2 0x26e41e54a31870a 0x28d64c687d09467)) (q (w 0x1a7251bc7c10fa1 0x28ee1858a39946a 0x1d6c51ec3a10795 0xba4182873b0dd2) (w 0x29060428146947f 0x1bac34187d10d39 0x1a0c34e46eb8e7a 0x290e042814c8e7b))) (q (q (w 0x1f2a522c6830d35 0xe8434e831d12be 0xe8418e4a478d06 0x292e37887451493) (w 0x28ce1d08a330639 0xf2c4c3c9870f99 0x1cec3e78722949b 0x3740a54a4f845a)) (q (w 0x294e07e814e94a3 0x295639287c10eb9 0x1f52349c6930ca5 0xc0a52bc69d0dde) (w 0x19fc3d44a599472 0x29763008a5b8872 0x1d223bfc7c10efd 0x297e3ee87498f82)))) (q (q (q (w 0x1b6a530c6b9063a 0x2c3978a638f72 0x299e1c4826494cb 0x299a392c7c10e49) (w 0x298c3b74a6786ee 0xc0a531c4390016 0xbcc1894a6985d2 0x1bc637889c494d7)) (q (w 0xc724e2c62f0639 0xe341324a6d85d2 0x75c2ae438d86f2 0x68c1a283be94df) (w 0x1b9c3724a718352 0xeec13e82648dcb 0xbcc19983130622 0x1e063c487808dcf))) (q (q (w 0x275a539c07b086d 0x1a0435c49d781f6 0x29de17c826494eb 0x29b253cc6830d31) (w 0xe845304a7b8742 0x29fe1d883d894fb 0x19d2540c7cb0d39 0x267c1e54a838cae)) (q (w 0x1872543c305150b 0x18742fc862504f6 0x2a2e4c3869a9513 0x20c2546c0dd0301) (w 0x196433b4a8f81ce 0x2a4e3bb87d09523 0x1b6e36e86db0015 0x1b76151829b07ad))))) (q (q (q (q (w 0xc8a54ac15d0349 0x12b43494a978212 0x2a6622986988d27 0x72410b8a77065d) (w 0x2a6e179830e94ef 0x1d3a394c6ef0e51 0xe5c35b474f8dde 0x1bbe3778742953b)) (q (w 0x2a6a3a1ca6504a5 0x1cbc1294a6583e2 0x1dbe3b784388e5f 0x99254fc36f04c9) (w 0xc52550c38706ea 0xf41884aa38c96 0x2a9e13e8310954b 0x2a3a554c0ed060d))) (q (q (w 0x18b44d74a8f81da 0x2ab604881829557 0xc8a557c5f30ac9 0x1b540054ab1821e) (w 0x56c0d246d58dae 0x2ace1d78ab08daf 0x1cf2393c7af0e4d 0x1d6c55ac6e90f9a)) (q (w 0x1c1a51eca3d156f 0xe7c19147078f82 0x1df64d9877c9573 0x21924d9c2e90641) (w 0xebc4b84abb875e 0x295e52b875e957b 0x136255fc63d065d 0x1a72560c1090a2e)))) (q (q (q (w 0x2b161828ac38c5a 0x1ba6374873b0f9a 0x36a39dc2d50181 0x1d0456247cd82b6) (w 0x1e405e47d38fa6 0x2b263ec8720958f 0xe7c5364acb8e8a 0x2a165428302959b)) (q (w 0xd2e1a583490ca5 0x19fe21c867f0f09 0x2da3c2c3410721 0x2240a74acf854a) (w 0x2b4e15e83ce95a3 0x2a7a56ac6590cf5 0x9f41c94a9f86f6 0x203c27188c495af))) (q (q (w 0x2b6e4c7830495b3 0x2b761e689b90645 0x14ea56fc5290a75 0x12bc3294ae188e6) (w 0x2b963ec878c95c7 0xe9c35c47458e8a 0x4941974ae78a3a 0xc1c317855a95d3)) (q (w 0x189422d861e95d7 0x192c13a830e95db 0x30a577c27b0d52 0x127c2174af18156) (w 0x5540ab870095e7 0x1f5e57287d695eb 0x10bc219849d0b8d 0x2b963e087dc8b8f))))))) (q (q (q (q (q (q (w 0x169c57bc6cb0ced 0x95c1e04af98cc6 0x1b3c3884afb84aa 0x1e4257fc65915fb) (w 0x2c0634d8791946e 0x2a961798aa51535 0x2c0e256852309a9 0x4cc582c4af09b5)) (q (w 0x4cc48c4b078cda 0xdfc4a68a9e9613 0xdc41c082649617 0xbd40fc830e86e3) (w 0x18c198438184ae 0x11ec3064b0d80c2 0x17f42ff8700961f 0x2c4e281873c9623))) (q (q (w 0x87258ac5ad0cf5 0x28541978b178546 0x1540a64b198ca2 0xcbc5868b169637) (w 0x2c5e09684db0662 0x4040a780330625 0x2c7e28e895a963b 0x1d2c35e862d0649)) (q (w 0x1e7c3e087af0fba 0x16fc47c4b218f3a 0xf7c1da83709647 0xdc453f4b2587ba) (w 0x2c9416982c904ca 0x1434249854294ff 0x2c86590857e964f 0x177425f8a930d3d)))) (q (q (q (w 0x1e442ad4a9387ea 0x1e462ef81d30d3e 0x5ca594c5bf1289 0x2b943ce4b2b82ae) (w 0xf7c16983b295cb 0x1ebc3cf4b2d87b2 0x2cbe29485408f3f 0x28b23c8c36b0f21)) (q (w 0x2c5e58b8a2d825a 0x2cc624685270a81 0x14f2599c50f0a85 0x1e6259ac5230a12) (w 0x1fc52947999592 0x2cde1cb89589593 0xcc24fac9f5097d 0x2ce609684db0b0e))) (q (q (w 0x5223c9c7af0f25 0x19ea59dc14d0062 0x198c2d08b3d8cae 0x1b2c2d3867c8b43) (w 0xc4419f8ad68b4f 0x3fc1864ad78626 0x2d0614d83dc967f 0x9925a1c64b0621)) (q (w 0xf7c1d883b505a6 0x28dc3df4b4587b2 0x28de1d882648f7f 0x2d1e01880330619) (w 0xa8c194805f0435 0x2d262f286a88653 0x163a4f6c29d13d9 0xbd44f64b4b80ae))))) (q (q (q (q (w 0xc5e1ef8311062e 0x2d3631c864f061d 0x2d3e31c864f0625 0x18925a8c45b0a85) (w 0x27a5a9c5b5093a 0x1b940054b5588ce 0x5d40468af48dcb 0x24fa046c1ad02e6)) (q (w 0x140c55e4b578406 0x2d6e29184d696b3 0x28c57a836b0119 0x1c540ca8191014a) (w 0x2a7a051c1ad0e1e 0x2d04196436b8592 0x13844924715876a 0x24ca5a0c12d15eb))) (q (q (w 0xed454f4b5d8b3a 0x21925afc3df07ba 0x6a25b0c8e5022e 0xcfc1e04b638156) (w 0x2d9e1d3897096cb 0xe4a5b4c5030d39 0x7d41894b6b84ba 0xa9c1964b6d8cbe)) (q (w 0xccc151833096df 0x1a441328b7185e6 0x15142bf4b738c7e 0x2dde335833296eb) (w 0x2d961998b7116c9 0xc4a5bcc4150869 0xaf43ff4aa7954e 0x2d9e2818b6696f7)))) (q (q (q (w 0x1d843af4b7d86c6 0x2dfe14d832a8ebf 0xb825c0c5450b05 0x1b9c5b24b8384ea) (w 0x2e16179831116e2 0x19645c3c6cf13a9 0x12742d484349713 0xece1d983dc9717)) (q (w 0x2e3600a800d0209 0x1aea5c7c05f0659 0x1f043ce4b9195ca 0x28b618c8a2c8f3b) (w 0x2e4e1c1837304c9 0x97612a825d0729 0xf721cac5490b11 0x10b25bfc3b516fe))) (q (q (w 0x1d8438c4b9587e6 0x2e5e20a8b8a8e33 0x20ca573c68315cd 0x26d25ccc8e906c6) (w 0x2d124dacae7074e 0xf7a1b5cb5f06d6 0x1aa25afc37b05a6 0xc4418b864b0ba6)) (q (w 0x4fa18bc37f07b2 0x25625cdc2f305ee 0x9fc0fc4b9d8a3a 0x16c56740398072) (w 0xca60e48328959f 0x1a5201cc1c70071 0x175430746958bb2 0x18262ea86088c1f)))))) (q (q (q (q (q (w 0x182a20ec3ed0839 0xfc42a5460b8baa 0x10061f584008a97 0x87a10dc1c90435) (w 0x72410e421f8392 0x18362ea860c843b 0x17da2fac5d30be9 0x174c2fc45f78ba6)) (q (w 0x7e60e381f88bf3 0x28820fbc1c703ed 0x196454d4a218baa 0x2e863338332973f) (w 0x2a42535c65914d5 0x71c4f64ba38cce 0x2c3e2ea8b0e93db 0x178a5d2c6cb137d))) (q (q (w 0x172c2f045e38b96 0x10261f284088bc3 0x18020efc1bf03bd 0x173c2a346018b9a) (w 0x7860df81e08a8f 0x2ba2557c65b155d 0x199c55f4ae98cce 0x2c563318b14957f)) (q (w 0x2bba5d3c1171571 0xfac5134aef8712 0x29de3358a76944f 0x2c62130c2610701) (w 0x140454943818c86 0x27de1f689f69527 0x2c4258cc6691671 0x2dc43734b118b9a)))) (q (q (q (w 0x2c5e18c8b168dcf 0x2a2b6c1bf0ad9 0x1b6400546e18dc2 0x2e36f800a8db3) (w 0x332027c6f3009d 0x1cac12940cd8dee 0x94e39682528dbf 0xcf214cc7350531)) (q (w 0x1d4c19e46f38ea2 0xcf63aa833c8def 0x10e2395c76b0871 0x1dc421c472d8eda) (w 0x10e63b984388e6b 0x151a276c78309d9 0x1ecc31945478f16 0x1d4e3da86328ea3))) (q (q (w 0x1c4a319c7b70c65 0x1f6437947138fb2 0x3363e780cc8de7 0x13b237bc7cf0ded) (w 0x1f3c3a844ed8f9e 0xa663d782988ea3 0x1c223a9c7c10ea5 0x1e2438b47098f12)) (q (w 0x13e3b0804e8e2f 0x1d8a19ec7610679 0x1f1c36f47558f8e 0x1cae3e3872a8dbf) (w 0x94a36cc7c90db1 0x1f2439642538f92 0x151e3e485468e5b 0x1d9a38ec7b90e39))))) (q (q (q (q (w 0x1eac00547618f72 0x1c2e3c3870a8017 0x1cd2370c7870dc1 0x244400f47358f0e) (w 0x110e221801e8ec7 0x7a1f7c3ef003d 0x21f400f43eb87d6 0x1dae487801e8ecf)) (q (w 0x7a1f0c3e1003d 0xfc400f43ed87da 0x10f621e801e87e3 0x7a224c449003d) (w 0x241400f476d9156 0x1dce476801e8ee3 0x7a3c1c91d003d 0x240400f4787922a))) (q (q (w 0x1e2e46c801e8f13 0x7a3d5c909003d 0x230c00f47af902e 0x1ed63fa801e8f67) (w 0x113200fc839003d 0x2204226401d803a 0x4e009844c8f6f 0x1eda00cc0190899)) (q (w 0x22543b1444d912a 0x152e0e6854a8ec7 0x1daa3b3c1bd0ecd 0x21fc1f0476b9126) (w 0xfc60e683f087c3 0x151a3dbc6591549 0x21b43b64547838a 0x1dc644487708edb)))) (q (q (q (w 0x1e0a3b9c8790ee5 0x22643c347839142 0x1e2644287888f0f 0x1eaa3c5c8750f15) (w 0x202c3d747ab911a 0x1ece43887b28f5f 0x7a3dac7e90f69 0x1974577401f905a)) (q (w 0x1f0653b832a8f73 0x2baa3e3c66d162d 0x28241e747c983ae 0x75c4f283028f9f) (w 0x1fa61d38a0a8fb3 0x21223fac075172d 0x1d0a40bc35b06ba 0xc140ea82ed05d6))) (q (q (w 0xcc0fc42ed8616 0x1f6241cc313154e 0x24623ecc9ef0f1e 0x25240098019003a) (w 0x12741fe843690fb 0x47c1f548818b6a 0x47c48c48ab8252 0x45c18f48c38252)) (q (w 0x19ac2c748d9873e 0xc7a480c21311db 0xebc58f87df0e9e 0x1aaa482c11705d2) (w 0x25aa484c5f5050a 0x2784182490f875e 0xf2a488c2e90ce2 0xd6c3e74915940e)))))))) (q (q (q (q (q (q (q (w 0x245648a8670923b 0x170c21a49e1874e 0x114c38049e5893a 0x156c2ae85cb04d6) (w 0x239417488d89417 0x29de504895491b3 0x4a445583ed0865 0x7a41894aa5823e)) (q (w 0x24f2577c2f315d7 0xd8c4184b178b2e 0x8441f74b3986ba 0x24243534b97942a) (w 0x2ea624685389213 0x2eae1748adb12d5 0xb4451b4bad873e 0xb461ef83d9058e))) (q (q (w 0xb1c51bc3b507b9 0x1ada163c2d11726 0xf41874baf8bf6 0x98613082f51763) (w 0xf643dc829d04ca 0x60a5d9c31707be 0x12a45314bb58072 0xa042fa4a638956)) (q (w 0x1aac1878bb788c6 0x2ee631f86450d52 0x1ab4355827b13d1 0x7fc102874293d3) (w 0xdfc32e8bb2840b 0xbd413083109767 0x2eee32484da84c3 0x8b25dec20316e9)))) (q (q (q (w 0x36a5dfc1c1037e 0x56c17b84af0262 0xedc1974bc181f6 0x219c33682f30272) (w 0x1a443554bc391ce 0x2f1e13a81f8978b 0x1ae25e4c461013d 0x80c2c14bcb8a2e)) (q (w 0x1dca5e7c545179b 0x2f460098019003a 0x3125e9c62d0639 0x1ae25eac09100f6) (w 0x156c4434bd78756 0x26b25ecc1bf038a 0x1c640c849ad826e 0x1a6c4a54bdb8fbe))) (q (q (w 0xdb25eec5cb0ba2 0x14bc26b436d8eae 0x2f7e343869c8eaf 0x1ada584c13b1611) (w 0x178a5f0c28d051e 0x1cae2e5872b0f46 0xafe15f86df0e6d 0x135239bc3a90639)) (q (w 0x178a5f1c6690822 0xbbc39b4be584d6 0x2f9e17983108e6f 0x160a5f4c5cf0ab5) (w 0xa3418e4beb8c5e 0x7040df822e97db 0x2f7e1a98bde97df 0x2dd25f8c04b0b05))))) (q (q (q (q (w 0x1f0a145c28f0516 0x1245f84bf38f26 0x2fd62a2855897e3 0x2fde32e837f1535) (w 0x2fe618a864b0d55 0x2fee2e885cd0d69 0x2ff61cd868b0d71 0x16225fcc65d17f1)) (q (w 0x15145f84bff8822 0x2fa62e58be89803 0xfaa601c39b0795 0x17b40fc4c058082) (w 0x3026015822e980f 0x4c00e80190ee1 0x303633683329817 0x2c2a607c7270461))) (q (q (w 0x3012585c37f1142 0x4e419a4c05838e 0x304e28b84d69823 0x304a5e8c8f717a1) (w 0x30560848c138806 0x1ada1d1c3a30799 0x1e7c3e14c178d16 0x2a762fd8a9c9833)) (q (w 0x124430184170909 0xfb2248c52f015a 0x1e942f04c1b803a 0x1eb43004c1d8e6a) (w 0x307e3b0876e8f5b 0x1cc2601c3531805 0x1e22610c2b1056e 0x249400e80130032)))) (q (q (q (w 0x30961da83d69847 0x29561e68a550461 0xf2a613c75f0795 0x4e44334c299316) (w 0x2d5e2d48b569857 0x257c4b68aab063d 0x1e663cc82309557 0x16645de846f0b05)) (q (w 0x10d2616c2030a8a 0x100c26b4c2f8822 0x16a46174c318212 0x2936526873c9867) (w 0x7e261ac6910d51 0x30de32c8a9b0f6e 0x99453385ed0d51 0x2d9457d8c369873))) (q (q (w 0x646024b659742 0x30ee3a787a0986f 0x2a2c1e54c3d863a 0x1bc637887209517) (w 0x160a525ca4b0e41 0x16642a282030f32 0x30fe38481428f33 0x992620c7070285)) (q (w 0xc3a621c2d30592 0x306a622c1cb038e 0x1e1a60dc40b0826 0x311e4a2801d0032) (w 0x31263ac895f063d 0xf3a625c3fb086d 0x104426b4987930e 0x104c0388434989b)))))) (q (q (q (q (q (w 0x27ac2008432989f 0x2aae1d08aaa98a3 0x314e250807b0869 0x163c2c482a70435) (w 0x1c4250843498ab 0x152e2eb854a98af 0x316621a80350859 0x2b7262dc4010859)) (q (w 0x2ec41884add8406 0x3176101822c9763 0xc8a54bca9709ad 0x135a62fc5831876) (w 0xfba630c4130276 0x10042174c63895e 0x319e04b818298cb 0x31a616580ab0181))) (q (q (w 0x1aa45d88c07061d 0x19e2603c63f0c8a 0x11dc3064c6b8d86 0xad615a83a298db) (w 0x10221d1c39f063d 0x81c18e404d809a 0xbc0604c6f873a 0xaec1e74c718186)) (q (w 0x77e13781de8577 0x15fa55cc10f1571 0xd7434d4c738bf6 0x31de1a3869498eb) (w 0x31e62df86cd0cf9 0x304061802f013d 0x19f4215854298f7 0x31f624385408857)))) (q (q (q (w 0xaa405b4c7f8a56 0x1494154c1a50346 0x1b044d34c81888a 0x28605080c2934f) (w 0x320e24080590171 0xdc2328179013d 0x321605e80c304f2 0x1db2643c4790839)) (q (w 0x10445834c8980ea 0x3236080814e9917 0x197418b4c8f80fe 0x324636286a6862f) (w 0x1a9a649c667134d 0x310c51b4c958bca 0x325e5a283731726 0x52264cc839029d))) (q (q (w 0xd040b44c9b825a 0x327e09389a8993b 0x159a5a5c0551695 0x1540a54ca18bce) (w 0x4b426c4ca38662 0x329e3638c96994b 0x3f4654c079029d 0x31ae32a8c6a9957)) (q (w 0x32b632a86bf0cf1 0x32be0968a1509b5 0x2cf2658c07507dd 0x48c0a64cb38b72) (w 0x2ee265bc06f196b 0x15840fc4c07980e 0x14c0a745618082 0x2a9c0fc4cb98292))))) (q (q (q (q (w 0x7c42b24cbb8626 0x198c33b4cbd8bd2 0x3dc07e876c997f 0x330e1de8ae89983) (w 0x512662c5490ac9 0x332607e8cc780f2 0x2e825b7c2ab16dd 0x2e3e1798667171e)) (q (w 0x189a665c05f0439 0xda44b74ccd893a 0x1ada4b7c6830a06 0x40c5b64ccf95ca) (w 0x334e24e854099a3 0x33560e081c30639 0xc7a66bc95f0f75 0x1b3c29e4cd98742))) (q (q (w 0xe7c1b18a4c99b7 0x20da66ec503035e 0xe7c1e64cdf9592 0x338e365891299c3) (w 0x338c29e4ce58cf2 0x522673c4f109e6 0x1b444894ce981aa 0x13c4279853d19d7)) (q (w 0x33be5f9855899db 0x13c427986c51311 0x33be677867099e3 0x244a679c49f0a75) (w 0x14fa678c91b19e2 0x293229fc6c50946 0x1b4a67ac3630a06 0x13cc29e853b093a)))) (q (q (q (w 0x205267bc69709e2 0x33dc6784cf989ce 0x1cf2673cce719da 0x10342c44ced86c6) (w 0x33de2ce855c99e3 0xd260b483490621 0x2a0267dc1eb0619 0xf9c174835d0f62)) (q (w 0x149c5704a8187d2 0x26604c896495c3 0x24341f081670026 0x14ec249801299fb) (w 0x33fe093852909ba 0x340629384870a75 0x33fc0b380fd19f9 0x33f6680890d07c2))) (q (q (w 0x1524681c66917fd 0x166c2fd8903120e 0x1fa44ff85950b3a 0x14a415e8857036a) (w 0xe8445487f30a2e 0x124c04480850a76 0x34406a801d028e 0x27fe4868d0119fa)) (q (w 0x27fc67ec4e111fd 0x27fe46b88eb19ce 0x341600e801307c1 0x341e4868459091a) (w 0xc121a4cc9d0691 0x3c41ad89f593ea 0x32761f183e705d2 0x18d431d8c9f19f9))))))) (q (q (q (q (q (q (w 0x59c64e88c10692 0x102c62c4349906e 0x19c4270859511fe 0x2e2c2ff89069a13) (w 0x1be4205807f0dbe 0x138407a836111fe 0x12fc5ef869d0d6e 0x1eec3ba896112da)) (q (w 0x1a0c5408d090f7a 0x1444287891b0026 0x24341f0834902da 0x14485887b07ce) (w 0x13e40a083e30012 0x20da002cd070742 0x1434287891b19da 0x138447f84dd003a))) (q (q (w 0x2627c890d12c2 0x21452681b90fe5 0x246c41b843706c6 0x74286850f08ba) (w 0x13842ca88ff09ba 0x35400487bd0ce2 0x243468383a1000a 0x235c47589ff09f2)) (q (w 0x2240a3400599ce 0x19c455a87bc8013 0x16002891281eb 0x20dc0808c9d1181) (w 0x14068817707c2 0x235c47589ff09f2 0x246c36483d8800b 0xba41a4c30506d2)))) (q (q (q (w 0xd041a286ef1182 0x5a441b877b0202 0x3440bb84bf07c2 0x13e41f183e701ba) (w 0x1fce24785408df3 0x12fc3bd86ef0691 0xf8c1f382e901e2 0x2d1c0a7434989f2)) (q (w 0xd041a283491182 0x15021a0c83702d2 0x23fc293848719d6 0xd04287801309c2) (w 0xd0637c890d07c2 0xd021a4c0f10609 0x339c00286f919d2 0x19a426d400591ae))) (q (q (w 0xf8c0eb8cf68683 0x152462a46f987d2 0x240c3bdc6690822 0x16542cd859d120e) (w 0x1ef4338490b9152 0x1be637c878f13ff 0x53a55ac3850d59 0x52406a83e100fe)) (q (w 0x268633489a099d3 0x33ae1f483e51799 0x3f447f8cff02cd 0x33a406883e109c2) (w 0x33e40028ce7121a 0x59e62c8c5a800b 0x316e666849d0bd6 0x29ba673c5f10d5d))))) (q (q (q (q (w 0x51a674c3e907c6 0x33de07e8183005e 0x287a67fc4110b21 0x1bbc3cb4a1f8d82) (w 0x342620584da9a0f 0x342e3d887390609 0x343636186550e21 0x27d265fc5ad197d)) (q (w 0x27d61f183e701e2 0x26a2687c7230465 0x1a0c54049a98cca 0x34463ea873c9503) (w 0x3162689c2db0189 0x31241e54d158b2a 0x346615e83cc9a2f 0x19f268dc6590621))) (q (q (w 0x1b3c33e4ce399c6 0x347e1cb83dc9a3b 0x245c690cba51225 0x14ea002c0051a47) (w 0x1b2c33e4d2589f2 0x135403084d89a4f 0x34ae03a814c9a53 0x4dc696c41909ad)) (q (w 0x34c633289a69a5f 0x19ea699c6650cf5 0x12b400c4d358caa 0x27ac26d84d708ea) (w 0x15402f8665086a 0x2bde3328af69a6f 0x136a69cc5e50ac9 0x196458a4d3b80be)))) (q (q (q (w 0x34fe28b85389a7b 0x29826a0c6810ea1 0xba41824d438406 0x351e1ad83049a8b) (w 0x27aa6a4c3690609 0xebc18f4d4b8826 0x353e28b89b09a9b 0x1ab264ac65b1929)) (q (w 0xba43a84d5196a2 0x35560db83ca9aa7 0x14ea6abc5291359 0x4ac67e4d59892e) (w 0x1467c8075029a 0x14ea002cd21122e 0xfe42174d218926 0x6cc1e54d5b8926))) (q (q (w 0x19c26afc39f1abb 0x12bc06d4d618f76 0x358e09080f905ee 0x283626e8a0d0031) (w 0x30d2682c0191a09 0x24346824c358bca 0x35961b180f49a0b 0x149c696c12b1a59)) (q (w 0x35a603f88809acf 0x28326b5c493085d 0x1d409584131ab6 0xf846b18cfc9ab7) (w 0xd340bf4d6d80fe 0x35c6095814c9adf 0x35d667c8d7380ea 0x35d41f080f919f1)))))) (q (q (q (q (q (w 0x35ac5064d75807e 0xf8403a812b0826 0x2836486810101f2 0x23fc27388151aea) (w 0x1d46b64d6b89c2 0x33e46b58005029e 0x2d2632d8b4899f3 0x35ae29185271a09)) (q (w 0x246a6b6c3a10791 0x1b4436288eb1502 0x27d61b489f49503 0x1434287891b106e) (w 0x2a044894d7589f2 0x142468285270a82 0x23fc48d89f5106e 0xba46ba84f909c2))) (q (q (w 0x23ac36485409503 0x20dc6828c9d0a4e 0x35d454085110a0e 0x13e417484e111fe) (w 0x141c2438d0491d7 0x14246824a8188b2 0x13e44fa8837090e 0x23ac540891b08b2)) (q (w 0x22421a483785d2 0x4243a38d4c91d7 0x327c26c875110ae 0x12b427b863f0d02) (w 0xba400283e907ce 0x235c67c88c1106e 0x139c40a84e111fe 0x146808d04800b)))) (q (q (q (w 0x235c67c88c1106e 0x23fc6b584e111fe 0x1fc217400589c2 0x134c1f083fb10af) (w 0x33fa4fac12b0242 0x27d40a64a818cd2 0x1424984e111fe 0x33aa64ec4e7102a)) (q (w 0x26843dd89071422 0xf8448584af0ce2 0x22403a807f1152 0x23fc46b89f5193a) (w 0x124c273881509c2 0x14249853b000a 0x235c67c88c1106e 0x20de287853a800b))) (q (q (w 0x336246bc5031479 0x196433c490785d2 0x160028d229217 0x244a4fac2850bed) (w 0x16bc33d4c9d8b82 0x33e61ae830299d7 0x268267fc3970349 0x34dc2c74d4d895e)) (q (w 0x16b4208866518aa 0x35d604488389a6f 0x273a6bbc0970189 0x181c30f4d798716) (w 0x35f603a84429af7 0x10ca6bfc075028d 0x306c6828b071afa 0x35f6002890d10fe))))) (q (q (q (q (w 0x35ae2568d6b09b1 0x14096866d1afa 0x36061cb83349afb 0x35f66be8493086d) (w 0x1f1a6c1c1b50fd1 0xf8417d84af1342 0x4b46be808900ea 0x12b426c4d7d800a)) (q (w 0x124c6b58d049b0b 0x10cc23980050cda 0x4b46be807f086e 0xa843074d05800a) (w 0x35f624e853a9ad7 0x34aa6c3c49d086d 0x341467e4d2b8252 0x2cf63338b3c9a0b))) (q (q (w 0x34160028d05122e 0x244a651c1291945 0x273a682cd050b6a 0x19b419a4d898d8a) (w 0x143338ce49b17 0x13e4215814c99cb 0x10ae1f183e7097e 0x240c6748c9d1151)) (q (w 0x3740a44c9d8b2a 0x140c25f442b8856 0x337c1f183e701e2 0x10ac094811f07c2) (w 0x19cc64e87950ef2 0x34140028c931236 0xf8e67286591182 0x494215c0890299)))) (q (q (q (w 0xf8e1f18ce28f2b 0x22a424e8089086d 0x3414481859d1226 0x22a248dc3e3122e) (w 0xf8c48b80890df2 0xcba37ccd051206 0x165448d48a98ca2 0x246e1ad89e09207)) (q (w 0x4b448186f90299 0xf8c48b8cfd000a 0x240e10983308df3 0x23fc0968a0d0011) (w 0x23041f1891709c2 0x268264ec0050df2 0x52c10e88390c76 0x2834651833116e2))) (q (q (w 0x138447f866d025a 0xbcc1f189171a0a 0x327400286f91182 0xd401f814a87c7) (w 0x2c1c210814c8df3 0x1409686f907c2 0x4b40a643e187c6 0x32ba506c00507c7)) (q (w 0x3276336805500ae 0x33f400283e1141a 0x199c65943e19a46 0xbcc32f8312941b) (w 0x7ac07c83129947 0x35d40a54cdf8cbe 0x12c40b180da99c7 0x316422f840082c7))))))))) (q (q (q (q (q (q (q (q (w 0x106c63144b1885a 0x318e33484d709b2 0x33960f582f5061d 0x34d2166c2c10599) (w 0xfc2004ce98cc6 0x1154275843899fb 0x348e02081f69a0b 0x35d607180f30dc9)) (q (w 0x4c00c801d0f5d 0xd140b44d8d9042 0x121c24980189b1f 0x364e19f82649b23) (w 0x311e4a28013188d 0x1a6c01586e51a09 0x3656181869d060a 0xcac02c81250169))) (q (q (w 0xc412140b5959e 0x4b426b4d97807a 0x6fc0e18cf89b33 0x366e365889699f3) (w 0x19e26cec66718d5 0x366e33386591b36 0x136a6cfc5bf112d 0x2c643e34da1825a)) (q (w 0x36962e188969b47 0x304c35c4da78f8e 0x1d443cd87db0b06 0x7044458da7094a) (w 0x4b42ca81c50386 0x1d9c0808ce29827 0x8642d1863b095e 0xcc41cb8c131632)))) (q (q (q (w 0xbcc096866d0666 0x304e27088829633 0x1a0c6cd889b1632 0x369e2da88969633) (w 0x20246d4c4e71135 0x2c666cd8b191b57 0x24524e9c13b13a5 0x225a6d6c363035e)) (q (w 0x36be44881bd194e 0x36c639387c30ce1 0x36be58c8daf113d 0x188a6d9c5950ce1) (w 0x16a42ed888b18e6 0x7046d388870ab6 0x1e3c2ca81c5037e 0x128c3dd8a110f7a))) (q (q (w 0x2efc15782bd0fce 0x1b146d987c50e52 0x227c2ca8d9b1136 0x2c666d788771632) (w 0x225a5dfc4e71011 0x366c6d44b199632 0x15fa6d3c80918e7 0x21aa60cc6711832)) (q (w 0x278258ccb191b4a 0x138444d4da5835e 0x19b44418d9b1b5f 0x36d60968c129b67) (w 0x364a6dbcd9b1136 0x1f4186824d04ee 0x364e44881bd03d2 0xe4c13b80890499))))) (q (q (q (q (w 0x197454f8aa1067e 0x22440de8313061a 0x36dc1998b711632 0x36a1c9cdb305e6) (w 0xd145c28db98c76 0xe4c0f182650762 0x22440de8d930ece 0x8441998b711632)) (q (w 0x36cc1798db70662 0x3e408087668727 0xcc410883931b27 0x2efc1798db31b6e) (w 0xf2a1c9cd9b1136 0x36d44044db7835e 0x36cc5b88d9b1136 0x36d624e86209b67))) (q (q (w 0x30a6d9cc731b65 0x2e044454dbb8946 0x36f60e084030822 0xcc43b38c8b0439) (w 0x369c096807f00ea 0x19b46d9839305e6 0x4045868c508727 0xbcc096814b1b26)) (q (w 0xe4c5df866d1632 0x364a58ccd9b1136 0x4b40a58c8b9ab6 0x2c644488c731012) (w 0x366c44d8c130726 0x2c6664e814c8727 0x9841a38b4905c5 0x534132807300de)))) (q (q (q (w 0x364c3dc829d0256 0x1b2418b83df07b2 0x197444881bd06fe 0xaf4525822a98e7) (w 0x1cc037886b0fce 0x6fc0e181c100ca 0x226c36087109497 0x21dc5258d709b37)) (q (w 0x292e1c9887318e6 0x221a6b8c66918a9 0x166c2ce888b0ef6 0x2b423bdc59510d6) (w 0x292c3bd8da79b26 0x704524477b8726 0x257c6b04a4b8386 0x1dec525ca4b1ac3))) (q (q (w 0xe4c4398c7310ee 0x19f23bdc65d1b36 0x304a639c6c11b3e 0x1dee639889b0ef6) (w 0x366e28685f50d51 0x367e00c801d0ecd 0x1dec5df4db38026 0x1dec639889a8ef7)) (q (w 0x31ce0f88aae8ef7 0x15fa5ffc54917fd 0x297c35b4b919722 0x34726e0c3a11b7f) (w 0x2e9444b4dc38b72 0x70c25387509b8b 0x37146d74dc7838a 0x145c3418a7c9b5f)))))) (q (q (q (q (q (w 0x1dec44f81c30382 0x36aa53ec39310e6 0x292c44d4dab9b8a 0x292e1c988731b8a) (w 0x220c4488d5b1b4d 0x21ac4438dab1b5e 0x226c525859b0b2e 0x3132525c88b1b8a)) (q (w 0x36bc4418a4b024e 0x1d9a6d3ca7d1b56 0x19346c98c5515d6 0x4ac090863b0ca2) (w 0x292c33484d709aa 0x29f46d58daf1106 0x257c3dd86710b2a 0x369c425839f19aa))) (q (q (w 0xe4c4398dc51136 0x36bc4418a4b0822 0x292e4b6895a8727 0x29f60908c8f0ecd) (w 0x62575c9a10256 0x135c4f58cd588fe 0xc446c9812b00ea 0x16242c782a7153e)) (q (w 0x21dc3348891037a 0x1934328863b0726 0xe4e2088aeb095a 0xe4e1c985a9112d) (w 0x2bae3388bf317b1 0x371444d8393177d 0xe4c6d788828727 0x197c1b78ce48727)))) (q (q (q (w 0x1946d8822e97e7 0x5226c9c1bf0382 0x322c4488d5b14fa 0x371444d8c131122) (w 0x165c3384a7d9b56 0xe4c4458a7d110e 0x1d42609cdc51136 0x1d9439686850952)) (q (w 0x1c0e184c10812 0x2f642ee888f10f6 0x1dec44f87bd0f1e 0x28442c1857f08de) (w 0x165c0e28c130f76 0xe4c4458a7d110e 0xe4e0e08dc51136 0x371c3bd8683113d))) (q (q (w 0x304c3de83931106 0xe4c67c886e8727 0x7960f2824c8ea3 0x34723bdc32110e5) (w 0xd34501487b8b8a 0x280e14385f4911f 0x14443554a7d88ce 0x3c41a6882b17b3)) (q (w 0x6fc0e183070606 0x27fa609c39310de 0xb0c57849ff93de 0x2bc623a85428587) (w 0x17d2645c3a70795 0xabc1ef45f584f6 0x33dc6cf4cf9869a 0x220c44885110a46))))) (q (q (q (q (w 0x1f40a74d9f9b5e 0x60c50186ac9b4f 0x20ac2888d51138e 0xc0c06e80f1069a) (w 0x21bc0df81c3060e 0x36ca501c65b0726 0x4b43bd4dab9122 0x7044d0877b8212)) (q (w 0x18ec6d788830386 0x15746de8b949b67 0x12746d9888b0b2e 0x36bc44181c5037e) (w 0x1e4c44b8dc51136 0x1ce439f895f1422 0x280e32d88871406 0x2e561fe807f0865))) (q (q (w 0x33526a6c1211a99 0x268426b89eb095a 0x35343b3812b1696 0x15242088589172a) (w 0x36bc44188910cd2 0x70c0e0877a972b 0x367a3bdcdaf1106 0x136428885271aa2)) (q (w 0x3c431f86491056 0xc1c6d788831826 0x21bc0df8303069a 0x294266ac1c30726) (w 0x1bbc5f7830700ca 0x221a528c7c50e52 0x371444d859d172a 0x22440de8c96972b)))) (q (q (q (w 0x364c0a341bd912e 0x325e6e2889b1123 0x3744ffc9ff060d 0x6fc0e18b95192e) (w 0x371444d839310de 0x347c0788990992f 0x21ac16c8a311056 0x21bc0df81c1192e)) (q (w 0x6f443988970726 0x364e06e8008992f 0xb646c98d1f1321 0xe4c43781bf0382) (w 0x6f60de8873112e 0x21bc0df81c313fd 0x26466e2889b0726 0x371444d859b1121))) (q (q (w 0x226c2cd899101ba 0x222c0de886b1b8a 0x128c59741bd992e 0x6e40d787e71096) (w 0xe4c437835b0796 0x271a448cdaf1106 0x224441589918a22 0x21dc66a89ef0eb6)) (q (w 0x22465018897037a 0x220c1d385291095 0x6f443b88911b5e 0x19b445484d89097) (w 0xe5c42583a110e6 0x220c0de88771122 0x350460941bd9b5e 0x27bc18381c5096a))))))) (q (q (q (q (q (q (w 0x70c1c9886f037e 0x280c0de877b0e8e 0x3714575889a837b 0x226c0de8bbe9097) (w 0x125c31341bd9b8a 0x36a2454c5eb1123 0x14346a849ff9b8a 0x2bae25185409407)) (q (w 0x1e8c23787550811 0x114c5f285830afe 0x212c445822d0aba 0x16d42d4886b110e) (w 0x1ca43c78a110b86 0x19c43e287bd0f76 0x7140df80070382 0x16546e2889b1b5e))) (q (q (w 0x1e44f8897037a 0x150c29184971b55 0x36bc4418b310a7a 0x20ac1b48a58837b) (w 0x334c2918dab0a1e 0x2cc434181bd09f2 0x36bc44181bf0386 0x225c003839310de)) (q (w 0x1c3688896800f 0x227c3628896837b 0x1dec3a389ef0ea2 0x27fc404842b000e) (w 0x2f52003c1bd10ee 0x20ac3b381bd893e 0x39409d81330fce 0xc84404887300d6)))) (q (q (q (w 0x36bc44181090ef6 0x1bbc1838bef0e9e 0x1ca411682af0386 0x226c0e086710f8a) (w 0x21ac1c9886f1b8a 0x222a0e0c1bf000e 0x226c2ca859b172a 0x716003886b1b8a)) (q (w 0x71433881c114a1 0x6fc0e189ff1012 0x371444d800710d6 0x2052003c39310de) (w 0xfa42a341bf87c2 0x6760ce8c828383 0x2e020e1c45d19f9 0x165c60041c58b2e))) (q (q (w 0xf8632d8c348727 0x274a2a3c6591761 0x16b467447518cda 0x1d9e2e58d048eab) (w 0x32ba3bdc65f19c9 0x6d415a47e78cda 0x202631a8bb8856b 0xb1a40ac635180d)) (q (w 0x197461c42c78d92 0x212e3628c5a9057 0x16362c686410b21 0x2ef22c8c2f719bd) (w 0x199c5b2486b8b32 0x10cc01f8c5090df 0x166c2ce892c90e7 0x1fe42cb87fa90ef))))) (q (q (q (q (w 0x22e403b89189107 0x222e0678b04910f 0x35e244bc54514dd 0x7461b489b8a22) (w 0x274e53e8182913f 0xce40648bf10e85 0x8b41838303051a 0x1ca43778a6d0642)) (q (w 0x1c10182e90e9e 0x8b413483028e87 0xba439486ef0e86 0x1bc411642698406) (w 0x80c2cc828b052e 0x324370428b90d6 0x1574190802d17e2 0x27bc3c7895f060e))) (q (q (w 0x1417487230e42 0x16640eb85450632 0x9a2016c0070406 0x1417486ef134a) (w 0x12ac31940c98632 0x114c5f286e10d0a 0x15742ad8a0b004e 0x8b402380c90f2e)) (q (w 0x1b7c3d1802d045e 0x30b418c80050e62 0x151410185990b06 0x17340eb82e90516) (w 0x18ca016c00710d6 0x114c395868714c6 0x12a43194269800e 0x9ac01682690d1a)))) (q (q (q (w 0x3243cb855d0ab6 0x17346168319000a 0x8bc023822d10d6 0x151410185990b06) (w 0xa2e333867684d3 0xa5e347850b13cd 0x26fa229c49f0a85 0x1704145450b8d7e)) (q (w 0xc1c683855c8517 0xce419d831c8c67 0x1a364e2857e8677 0x31b2146c28f051a) (w 0x24c460546bf8542 0x17b41c486ac8de3 0x5400681068e57 0x26960808ca88e87))) (q (q (w 0x271609080f90291 0x64009801d0f69 0x2bc429e49e78ffa 0x1abe28886ae93ff) (w 0xaea505c78f0f91 0x31241e442bb8376 0x46a528c3a105d2 0x298e18f831d0092)) (q (w 0x29be02f806309ad 0x29f6029805709ad 0x256c4c0c9810ce1 0x19a42088b0295e3) (w 0xebc08b8322960b 0x340388c6496cb 0x1ad45fe8b109703 0x13ec2ef853b0a2e)))))) (q (q (q (q (q (w 0x1a0c39e869b09f2 0xbac3584b95800e 0x126424780128d63 0x28e00380a29773) (w 0x2c42046c0070119 0x1c1764b11800e 0x816003820485db 0x2a36ac0070da9)) (q (w 0x1c36c400b800e 0x1b9600386e48db3 0x1b8236dc0070db5 0x1c39846e1800e) (w 0x1cce00387328e63 0x1b7a397c0070e5d 0x1c12946df800e 0x1c06003870084a7))) (q (q (w 0xafa5dec0071841 0x1c6ca42bf800e 0x1e0038d74977f 0x26a25f2c3a71ab9) (w 0x19946564bef8272 0x2ff62fe893c97e3 0x300607b80fd1231 0x301e46e859711bd)) (q (w 0x1cc25ffc5a317fd 0x16bc4e54c0b8dc2 0x308604182429827 0x1f7a61ac60f0c41) (w 0x9d43104c27984e 0x1b5437a42818502 0x784370871e8dab 0x17ac24a861c8deb)))) (q (q (q (w 0x30de37284388e3f 0x29b261cc37107bd 0x81c2ff83ad1b7e 0x19b409984d89893) (w 0x75c1834c5b895e 0x31b62ee870098cb 0x320e0958a7d028d 0xc0c182802b0de9)) (q (w 0x7ce0f985668deb 0x2b1264bc28f0c01 0x25844f7850301e2 0x32a60808b6c958b) (w 0xd22656c9b912a9 0x19ac481434986b6 0xba4088831e9207 0x33562d6867c995f))) (q (q (w 0xb6445a4cdf87a6 0xca45214ce5928a 0x16a42d8859305c6 0x308c68184110cd2) (w 0x96427384e11042 0x111c220825f0baa 0x337c4a485d70896 0x308c2d18d028653)) (q (w 0x111c22085d509c2 0x187266fc5d70896 0x33a62e985d5093a 0x174c2ec865b0d51) (w 0x34161b4884299fb 0x218a68fc0dd1391 0x36326a0c3b7173a 0x2d1c6464d5189ce))))) (q (q (q (q (w 0x35760968330991b 0x174c2ec865d0d51 0xc4406b87629aeb 0xb8a06bccb90292) (w 0x8f465b81f90b66 0x3e418783c30ec6 0x19e406b86450cce 0x97c12c86590cfa)) (q (w 0xf4c1e88c8d04c6 0x27146b9876281af 0x35c4a484e11846 0x112c2238441191a) (w 0x4ac57a40d787a2 0x1c9c1188065029a 0xba4101831d0e96 0x34ac471423d8b36))) (q (q (w 0xc7a11ec397047a 0xb644a24c8d9ac2 0xabc11e8ce4996f 0x35c46683291276) (w 0x308c090842a847b 0x112c223844109c2 0x2bd26bcc23d0ec6 0x47c17d8a150f8e)) (q (w 0x534067814e9b27 0x1c9c11880651b2b 0x238c1018a6d0e96 0x22d410e859b1b26) (w 0xabc11e87631af2 0xca449d839704be 0x8c211ec0d7119a 0x80c5368acb9596)))) (q (q (q (w 0xabc0328241116a 0x2b2c18f4d798b2a 0xf0a565c2e90406 0x5346ca87630246) (w 0x98c12f83191af2 0x2334194893b072e 0x8f44a4867d01ae 0x4a43b14d9387a6)) (q (w 0x90410e4d9f823e 0x367c0a6833100aa 0x238c33386790c7a 0x8f44a4867d1b26) (w 0x8f619483d304be 0x2ca46c9c4e11291 0x367c33e8d929b3f 0x2cec1e9812d124a))) (q (q (w 0x19543544d9f847a 0x264c64689489b53 0x53c01e82490b2a 0x4241e9839700fa) (w 0x3412f821f1676 0x35c46682e9047a 0x32361948d9f11c6 0x210c67e8d491299)) (q (w 0x75c06e80fd1262 0x16546bc822d029e 0x1d1c4f78203055e 0xba418f874b0e4e) (w 0x159a67ecb3b0212 0x75c0a78931007e 0x2b2c1168065039e 0x33f433e89490b36)))))))) (q (q (q (q (q (q (q (w 0x80c18f874b0e4e 0x238c1748c8d116a 0x8f459d81091b3e 0xf4c1cb85d3055e) (w 0x2334194893b07a2 0x293c18340d781ae 0x29b211ec2e90406 0x80c5584a4f8406)) (q (w 0x112c06b8d509563 0x36a2565c441088e 0xc3a646c5d30bb2 0xb9c466854703f2) (w 0x1c844af831d149e 0x22d412c82030462 0x199c59486768a8f 0x15341cb854711c6))) (q (q (w 0x2c422a3c8b500d6 0x33f635b89590a32 0x18b4175827107ea 0xc2c44b855b10c6) (w 0x1e3c4b683b71552 0x1c8c39088e313de 0x75c0768233047a 0x1ac2a38659119a)) (q (w 0xb7416c89e7116a 0xe5c48682af128a 0x111c22580d71b1a 0xca449d85450882) (w 0x2b2c4a48c8d129a 0x339206bc3d307a2 0xca449d80d70b32 0xca62dc867681af)))) (q (q (q (w 0x25142a3c5b30cf9 0x2b2c4a480d71262 0x16d467440d787a6 0x80c19688e287a7) (w 0x1b441e9467783f6 0x534095876287a7 0x364c49249e79b2a 0x2b2e3328cb29553)) (q (w 0x2512646c6cf1291 0x19f21e9c93107a6 0xebc1914ce58b72 0x4b443188e30406) (w 0x8c26a4c109024e 0xb744a24d518406 0x35e645a806b0ffa 0x367e33682f30ced))) (q (q (w 0x23346cf8d5111c5 0x1664119823103ae 0x23340eb823c9b3f 0x4b406e810111c6) (w 0x20840a6814f13ce 0x166415780651af2 0x367a11ec3d3116a 0x35c157823d1b62)) (q (w 0x112c61188b50b32 0x8f61e98441088e 0xc0c1d482710059 0x257c4f782e9149e) (w 0x1e3c2ad87211422 0x16642a281d70e46 0x251436683d8805b 0xcba1d4c0d7069a))))) (q (q (q (q (w 0xb9c390c32d1996 0xb447183a90606 0x35c12f872313de 0x112c61186650ade) (w 0x8f44a48441088e 0xea61e988b503ae 0x8b433b863d15f9 0x35c15781d70752)) (q (w 0x199445a83d30b32 0x1104223844b1846 0x251206bc23d1292 0x196438883a98d9a) (w 0x1104223844b1846 0xf4c06b88cc87a7 0x19f206bc23d1292 0x35a11ec3a91652))) (q (q (w 0x35e11e894909c2 0x35a11ec02d0459 0x139c64640d7996e 0x35c66a893a8753) (w 0xea61d484e71292 0xf4e2d885a905c5 0x111c22083a91b19 0x2c2c6ba43a98896)) (q (w 0x158a33bc94d04be 0x1d8a57ec5651a46 0x3472646c0f90202 0x13844a48cb78b5a) (w 0x104449280d71276 0x2c2a665c0d71276 0x2c6a585c34d1626 0x19a45544b1b80be)))) (q (q (q (w 0x16b42c44aa98cc6 0x332c2ea8aa91a47 0x35e62eb80d71276 0x100410d803f1935) (w 0x127c042842f1702 0x138466f892507a6 0x162411c8d791292 0x24ec6658aa90b26)) (q (w 0x175412c80d70752 0x35e2eb844104be 0x340c2d485b105c1 0x175412c84e1124a) (w 0xea606b85d704be 0x25621e9c1af0fd1 0xea44a44aa99302 0xea42d389448753))) (q (q (w 0x18402e8a708753 0x3f407b83ec9997 0xabc6b64cdf828e 0x25b450b831c9af3) (w 0x367e3e287bb0e9e 0xd6c4a686af1085 0xf326d4c8cd06ba 0x13626d5c3a70366)) (q (w 0x4940a64daf942a 0x36ce030841c9b63 0xb9424f8087086d 0x96428886ad0d8a) (w 0x36f606b85d304be 0x9b613682710ab5 0x9c606b83a111ed 0x36fe03989c50ec5)))))) (q (q (q (q (q (w 0x2246e2c4e71041 0x7a44f38af49b8f 0x371c27388210492 0x238c096832a93cf) (w 0xabc1e4839704e2 0x2592138c0d711ee 0x1004007803b007e 0x18d431d865b193e)) (q (w 0x25346de86af0a22 0xd341ad835d1086 0x174c22584410bb2 0x210a6dec0d711ee) (w 0x48439e8503143a 0x1b1420983ed129a 0x24c467489e51102 0x28143388597128a))) (q (q (w 0x9c43ad875d12c2 0x139c41080891b7a 0x22544f388cd15ea 0xcaa138c3a91276) (w 0xd6439949e78272 0x267c1e44a1d869e 0x33a63658944933f 0x17f46dec0070ecd)) (q (w 0xc1434d873d0412 0x258453686b7135e 0x1d6c4af896d13de 0xe8417483c90eb2) (w 0x19f26e3c35d0d06 0x9c44a48dc999d2 0x372e360867c84e3 0xb826e6c63d0659)))) (q (q (q (w 0x75c11e4dcf9a4e 0x10d211ec5990406 0x9c46e74dd1810a 0x373e12f80d704b2) (w 0x29226e9c3a710c5 0x1f143a7820317d6 0x1da25f5c7bb1422 0x132423784090dca)) (q (w 0x1adc022802505e2 0x29245f5822d0646 0x80c1d089b11aa2 0x1f14394874f0d06) (w 0x166c33887bb12da 0x2c1c62b83ea88df 0xcd2264c42d18a6 0x316c17d85290782))) (q (q (w 0x19b4131825f0266 0x2e541a6830c8ed3 0x156444b85dd119a 0x220401f89310a8a) (w 0x128c1f98421180a 0x97c12c82e105be 0x25b43de89610f1e 0x25242cd86710f76)) (q (w 0x23dc1d4893b116a 0x104c3b1890d01ae 0x104c3b4876314e6 0x11bc47188950992) (w 0x128c30e86c5129a 0xb842ea85d305be 0x373c4a4825f04b2 0xea449d8271116a))))) (q (q (q (q (w 0x243415780d711ee 0x9c66e7894915ea 0x1bea237c9e711c5 0x1b2264c2f10db2) (w 0x2ca4138406d8daa 0xe8423788628dab 0x3712237c397074e 0x90436a8949029a)) (q (w 0x2fac338424184e2 0x9c42ca84030df7 0x1b544a483a91276 0x1da606b88b511ee) (w 0x24c631a8645061d 0x1da6120876909ad 0x1da428b8d9f0ce1 0x165412088b50406))) (q (q (w 0xe841d4893b04e2 0x35c47b86d51292 0x9040938dc48483 0x367a120c6d51292) (w 0x150445a85170406 0x1ff430c861b05b6 0x1d7c1e681b5128a 0x24ec13882af0f8a)) (q (w 0x35c47b83a10752 0x252413885950ce2 0x904431461b8daa 0x19b46d742418c36) (w 0x18f41798da88c37 0x35c47b85d30bb2 0x4e41e04769869a 0xf243b48331065a)))) (q (q (q (w 0x97c3e2875f08de 0x35c47b82af04c6 0x19c412088e30cda 0x1b544a482710b2a) (w 0x249436a8d928483 0x2c6c20e42418482 0x1394410849f086a 0xb941d484470982)) (q (w 0x96417082370472 0x9c6120825f01ae 0x53458d812d043d 0x8dc1d4825f05cb) (w 0x9c44928dc50482 0x35c12f825905c2 0x315c2da8b8084e3 0xb7c13884410942))) (q (q (w 0x87403180d704b2 0xb7e12083a904be 0x111c4f280630839 0xb7c11b82710752) (w 0xb7c11b82e50482 0xea412f84e71042 0x18c69d42378482 0x14a46e9895884e3)) (q (w 0x19f44a442df8a2e 0x90411c82e5846e 0x8e611b894919d2 0xb9411b8b291291) (w 0xb8411b89490d96 0x97c06b82590472 0x8de5948dc881af 0x8e60938b3b18c5))))))) (q (q (q (q (q (q (w 0x1d8a120c34d0791 0xb960a68b3b193a 0xf221d4c1d70605 0x77c2ac446f93fa) (w 0xbbc18e41df8aba 0x1da636f87a28dab 0x15723d1c2050b05 0x25222aec1d907ee)) (q (w 0x1aba410c2371b8a 0x174c2ec865d0716 0x1cbc10086da93cf 0x1a1c1ab869a94e7) (w 0x2ca650483c895eb 0x1d8a5c0c2371b25 0xcc42578b1d1636 0x2494336812d0ca6))) (q (q (w 0x19742eb85d91702 0x19da5cac2f31042 0x2da33bc94d0d92 0x5a466580f91482) (w 0x14a453881a509ae 0x279c2258447024e 0x97c13183bf129a 0x25121dfc8210cee)) (q (w 0x25541a68d750d8a 0x1f143af83bf10c6 0x238c5c089250ce2 0x210c11b8949172a) (w 0x19dc47b894d13ce 0x51407f8168877f 0x5402d80550346 0x112c131825f043a)))) (q (q (q (w 0x53459d8dbf1042 0xcc41e085290472 0x2494336812d0666 0x97c44a82f31702) (w 0x24ea0b4c82104c6 0x135c2018beb0822 0x249447b89b10a2e 0x25b40b488e31702)) (q (w 0x8dc4a486710f76 0x2cec6df4447877e 0x249422388b5029a 0x1eb2223c8211702) (w 0x24346a482010dca 0xc8c149831f05e2 0x1d8c01083a10212 0x112e410812b0242))) (q (q (w 0x1d8c2258da71169 0x111c0958121191a 0x26c423887c50e9e 0x5a447183a10d6e) (w 0x1eec4b6868311ee 0x8dc4a483bf0ce2 0x5a64108b81124a 0x2512223c3971a81)) (q (w 0x35c22383dd0da2 0x4b44e282e48897 0xb96410844b124a 0x145c294895b10c5) (w 0x2cec53e87628897 0x1d8a33bc821029a 0x112c33b812b191e 0x238c5c08925138a))))) (q (q (q (q (w 0x1eec4b6816905ca 0x252441083bf0ce2 0x7441024169846e 0x1724119823103aa) (w 0x127431142e5921a 0x17544a689450d8a 0x60a1dfc0d70ba6 0x2b144214895813a)) (q (w 0xcd24f3c82101ee 0xb940fd893b0cd6 0xf241cb839b0462 0x19c43e287290ebe) (w 0x1ff2172c2371292 0x19417282bd1482 0x31c17d89e7028e 0x4943de835d0ec6))) (q (q (w 0x1eec4b68ae710c6 0x25240b488cd0ce2 0xb9645a8821046e 0x172418581d105d9) (w 0x1bc44a439b921a 0x3740b881471086 0xf3c1e483a50736 0x13e4410844104b2)) (q (w 0x2f841cd44418086 0xb9406e80430882 0x1bbc45a8b3b0292 0x218c092873d0d06) (w 0x25b41ae882115ce 0x1d7c3de89610f76 0x252446686710f8a 0x98c34b8391046e)))) (q (q (q (w 0x23dc1df816904b2 0xb964f3876284b3 0x53459d814900e6 0x2b9c431812504b2) (w 0x1eec4b687bd1042 0xd7411b89490ce2 0x5a41df88cd11ee 0xb7c62d867684b3)) (q (w 0x208412c8925025a 0x252433887bb12da 0x9661df88f7046e 0x11c43b38049000d) (w 0x26c4488831f0d6e 0x238c17483a114f6 0xd7434d873d04b2 0x25844b683bf0d06))) (q (q (w 0x1f143de87bb0e9e 0x233448688f70ce2 0x1e11b894902d2 0x194c35184250a85) (w 0x41c25782fb160e 0x4b40a68b3b0292 0xf7c5c089250cda 0x35c2eb85d91462)) (q (w 0x966364882102d2 0xb7e36485111569 0x233411b89111291 0x18ec64f439b82d2) (w 0xf6c35483c30c6a 0x2e04492839b069a 0x238c16f884301e2 0x97c2ec86c904b2)))))) (q (q (q (q (q (w 0x233406b85d304c6 0xb9212cc82102d2 0xcac59d81491636 0xf541a68b411042) (w 0x25b43de80d7088e 0x9644a686710f76 0x8dc4a48169119a 0x3dc682425f9042)) (q (w 0x52464e876313ce 0x2494096814d1676 0x19c43de882104be 0x5a44668259129a) (w 0x218a12fc2371292 0x424093831f075e 0x10940a342639042 0x244427c80dd0a76))) (q (q (w 0x135c11b89490d3a 0x3dc33b42df9042 0xb7c1b488430292 0x2e04492844b04c6) (w 0x25b412f88e305d2 0x1ef43dd874f12c2 0x253434186710f8a 0x5a4466800704b2)) (q (w 0x1e11b89491042 0x25120b4c4a30c45 0x35c2e985d51b6a 0x2472003c0070b2a) (w 0x18a42bf40d7857a 0x96631a86a8846f 0xf2453682230605 0x97e3af874f0dde)))) (q (q (q (w 0x2e531800b0dfd 0x8ba131c3a1149d 0x3260eb85450192 0x68a16fc2fb0f99) (w 0x3cc36d405d80ba 0x1b141c58bd885cb 0xefe2ef869a8737 0x1106284850f17a1)) (q (w 0x1ada223c6c51135 0xd6c185444b8742 0x76c18545c983ae 0xd841df45d386b2) (w 0x175636289c6877f 0x175e2d4849d0859 0x311a2ecc5a90859 0x1d43c146778926))) (q (q (w 0x17942da86268d47 0xdfc36483de8dff 0x1d9e0038b728ec7 0x9923e6c2190b1d) (w 0xcc41d883b50392 0x30223fec007065e 0xacc39748218046 0x7441ac830a8567)) (q (w 0x218e3458bd69087 0x225624e85b50859 0x75c17481d10ad9 0x1a2c19c86b883a3) (w 0x20cc1c288d48673 0x140427d876e8adb 0xace15c82b28edf 0x61e0c581870de5))))) (q (q (q (q (w 0x15fa0b7c16f078d 0xbac3d8418b840a 0x1bce36288ce8573 0x158a44dc6c511c9) (w 0x99245ac5490b3e 0x1c5134265800e 0x1f0600387c0919b 0xe32373c0070dcd)) (q (w 0x1c550438d800e 0x23de0038a9e91c7 0x2a221b8c00706e1 0x1c592490d800e) (w 0x24960038b2c923b 0x27b21b5c00706d5 0x1c5a2493b800e 0xece00383b2928b))) (q (q (w 0x299a4a4c0071725 0x1c5c2494d800e 0x4e003801293cf 0xb424f6c0071765) (w 0x1c4f442d1800e 0x66003801893d3 0x20aa00ec0070039 0x1c621482b800e)) (q (w 0x28c60038ca6944f 0x306a531c00714fd 0x1c6ad4a67800e 0xb1e00382c694ff) (w 0xb32544c0071a6d 0x1c6c842cd800e 0x2a860038bb8953f 0x30e244fc007113d)))) (q (q (q (w 0xbbc3d84007800e 0x89439b82b2956b 0x1b60df86db00da 0xdaa112c6871569) (w 0x4c3d942b38da2 0x1cde09a832a8d0f 0xdb21cec39d0e61 0x31144f6436d8dbe)) (q (w 0x1e2a55ac37f0cba 0x2a7c592c013003a 0x7400c87aa965b 0x117c2fc4b418026) (w 0x2242e18d86968b 0x7400c868696e7 0x79c2f485648d0f 0x743b64b818b6e))) (q (q (w 0x1a446cd4b858026 0x1ee416689e917e6 0xdfc3b189c30582 0xec41664b938cba) (w 0x28da5cac3df07b2 0x2e541b98949059a 0x2ece2a2855a946f 0x27025dcc45b0d4d)) (q (w 0x99c1e449c18c6a 0x1cc237ac3030dea 0x20ba5ebc34f06b2 0x2244f24bf386c6) (w 0x30260dd87e293cb 0x306e0e581c70625 0x233a61cc4a31a25 0x203a621c82301da)))))))))) (q (q (q (q (q (w 0x2a3e547880501e2 0x992629c5c31999 0x2a6a62bc2c5059e 0x992646c65f03d6) (w 0xf1a653c3bd0776 0x3dc0a44ccb855e 0x34162e1843299d3 0x189c689c2a11299)) (q (w 0x17ac24a871f0d52 0x6400f4d378cba 0x1ab269dc013003a 0x40c3d7427d84fa) (w 0x13b2356c80501f6 0x170c3124d418d0a 0xbec4814d49893a 0x2e1600c8b849ab7))) (q (q (w 0x645924d75964e 0x36461d88264964b 0x16c4481864f1201 0x2e4e3648b929b27) (w 0x366e0e38bf71141 0x277239bc2110e6d 0x277632e837f1686 0x2e4a5a1c3b51b21)) (q (w 0x27ea5c9c65d188a 0x325c1e44d91877a 0x1b145d44c978d6e 0x298e3688a629b4f) (w 0x2a566538a9504c9 0x36a636886c511f9 0x364a6d7cbe10791 0x3fc56849f793ee)))) (q (q (q (w 0x247416083709b27 0x4940a44371972a 0x21c4535889c923b 0x4bc48c4a6b838e) (w 0x39c4124b95826a 0x4bc00f4db5908e 0x2c3e1558b0e9b7f 0x371624983fb085d)) (q (w 0x372641480e7100d 0xbcc55387fd13cd 0x374e36783709b9f 0x412145c6cb0515) (w 0x416067800d0252 0x2b5e188894d15ad 0x187a5ecc6c117b1 0x276254ec3d7153a))) (q (q (w 0x79c5574dd58cb2 0x47409189189baf 0x376e302858a9bb3 0x21f26eec50910f9) (w 0xc426efc48f0932 0xbdc07d815b1b72 0x378625185429b73 0x14ac43e4de38d8a)) (q (w 0x379e2958da69bcb 0x188a640c1651901 0x16dc2b24de98c0e 0xe2c59f4deb8bca) (w 0x37b614e81a8967f 0x278a6f7caaf04c9 0x278e04489e50b86 0x25343bd8b4d1bdd))))) (q (q (q (q (w 0x1dee124824d0536 0x349a5a6c0731969 0x238c1864def8b82 0x100421b4df181fe) (w 0x11ce628843b08e6 0x2d464848b510d4d 0x1dee0f58a010ef5 0x27d2675c66319d5)) (q (w 0x15a44fac56507f2 0x27645d286411262 0x27660f585c50cb2 0x726f9cba51045) (w 0x1726fac5090a1e 0x138c412405d80c2 0x37e6288853c9bef 0x37726fdc0f91231))) (q (q (w 0xfe42b34ddd8a1e 0x14343434dfd8bce 0xe946d74dff8a0e 0x380626289b09b5f) (w 0x1bd2701c49310f9 0x15a237ac75f0dde 0x2dd2702c6350c82 0x2c341f64e07999e)) (q (w 0x382e14d821e9c13 0x1c02706c24d0492 0x1782707c50109f6 0x23345b947698ed2) (w 0x150a708c49d13ca 0x143c6c64e13892e 0x385e4f783489c2b 0x201270cc5af0cf9)))) (q (q (w 0x101461b4e1b8a06 0x385c3a34405880e 0x30de5ea8800880f 0x21f270bc0ad0185) (w 0x21f270ec5070a1a 0x2c9c29e8c7f0a0e 0x31fc292887c9c3f 0xe761cc839c9c43)) (q (w 0x387e70f8b271c41 0x37ae0e38deb1131 0xfdc710ca1104d1 0xb418386330e72) (w 0x388e17481d70a8a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,9445602257236074447005),(4,92919001432212),(5,421964425521710937570674693505602948218884),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(22,10957829906074121445417),(28,125355601207437),(38,1468220762757849127),(39,130868802688602808906743815),(46,999908529354784903),(54,51509734908271692327510681772242288644),(70,3166850113202627131669033295454382120826470417),(76,544759511306613043529272934533),(80,936845489248206863),(81,38365811920806453636391324482660539411576364630033),(90,7600914342913118437519),(100,589428548463732511108972005697780283940902),(102,126033542186047456325828627),(107,299612923976687449788758859793),(122,563016480854868028),(130,824244503850426503),(177,8080475631340185878675),(179,1044960471835836614),(180,9445818464107209556113),(183,792301272474824569175759085589),(195,1022575346901097381969671741463),(197,3991983132392807325053001755931206494487461892),(206,122607224676495),(222,96767560523909),(223,548888),(224,216060880781411),(225,125359158239381),(226,13208413748962578186278),(232,421967748591690496340153399992239440052228),(239,7221260807318735326679160785797124),(240,10773348923201055662084),(242,8560081978854747472005),(247,99517413433477),(249,8707908163811694452869),(251,810742502202318980),(252,1026915284316102788),(258,2150190453584585897409895756611588),(269,819750800968704134),(270,1035923583082487942),(271,1035927981531652230),(274,15237573608719084118071),(283,13208422760010325221414),(284,8523395679379462021273),(286,3800484172986658979881),(288,1441255788969967664),(297,1769972931565568044),(300,9445872513900546457788),(302,1135011022027219100),(303,1072075721353374567144484126761),(304,9003038032051945513128),(305,11437445232199360487465),(306,102266259734690),(308,59488956659663841706005026728650768388),(310,13134550210374361653293),(312,1108003719927357575),(318,9445872506202152607909),(320,8892402627796626940069),(325,1121530463808577705),(326,886458763716739078921877053478),(328,1396146124410445839),(330,1441187618577842208),(331,1153060607526084765),(332,128452426897000134244352014),(340,67102983763327300746215558),(345,1085473625350774946),(346,1441187618040832017),(348,15237560097920202006581),(349,11806208974138261053457),(351,32038895664264827462058000),(353,7674633757517367353480),(355,1139516820879065233),(358,869296994543542434),(360,9445602263833748193425),(367,63475357754257671850197139),(370,14647012061239258005510),(374,51177427936563469212387987541813526534),(390,103366241058964),(395,9445872482560035274900),(404,1153058410315284709),(405,104465886920854),(409,1107989974220185750),(412,210013029638203),(413,1396149423549374502),(414,130870721258093759498174490),(416,1040449725517054102),(420,1387144422915194909),(421,9076897086833086128283),(437,9445818439364641202338),(438,262462633392378466706752110620),(440,9445602261084029599901),(448,69521019978091384634785926),(454,1139514621251829917),(457,13208413748962577801223),(458,9076870068535266418886),(461,9335178535360469049501),(462,14905446628856175190060),(465,11437274089915626545174),(468,11363649245956354228265),(473,9445602257235940229279),(476,13208364209916567396422),(479,14020088513049668362285),(489,4464580475936307404829),(496,9445872508951535780027),(497,118209782161544),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(512,125358017388676),(514,2150190460839210870385628521054212),(515,1400655221797306397),(516,1468220762757849094),(526,1035945575865442438),(533,11342651542),(540,15053020595190753755202),(542,923326993851793540),(544,995408780232728640),(545,932334193106534532),(547,1139543212245295261),(548,986377388634980484),(549,1720442135247331383),(550,119860593524899),(553,17181671569),(567,1724914395572043824),(569,1044960471768170628),(584,8892371093253319286929),(600,1067480670338154694),(612,1744450650623841049373604325670916),(619,122060220711062),(622,14430101654),(630,126035018123768025208995866),(645,16980582641),(671,1139543211775852689),(675,140754200436965),(677,15436906723),(686,13134550210374361489413),(688,1049447026616762533),(691,1062977070777794724),(694,9334903781686459678748),(710,1071984270166769830),(712,1031423831812808851),(720,16711999717),(723,16712081639),(739,74961887345310495071862920),(740,93091014645392451370721300),(745,11363649248705133256724),(746,16980517084),(747,132506654916804),(748,1085494517749563588),(752,1639370194458083372),(753,1639378441399271468),(762,1080994217999302833),(763,1135039063399170220),(764,1135037413527748780),(768,1648378493358686254),(772,131957436235982),(773,131957436235950),(774,131957436039342),(775,131407076245678),(781,999917327058518166),(793,257522057164172478927826354196),(827,131956026777806),(830,17181909224),(831,12950091770787864870978),(835,981897982156111924),(838,886458763938104537795170590758),(841,74357940935341591244529842),(842,138555311210682),(849,9297848144166145523836),(854,6678405983748827086872),(855,9335178535360133562525),(856,1387141674538803225),(863,131957436063921),(874,1396149973305188390),(875,8191210140077953040531),(876,1769950938648330244),(877,1787965337157812228),(878,1153027620096827559),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,609140250555727159211389534356),(884,15385147558008749203476),(885,169882935853116),(886,3514653),(887,3547445),(888,1026940575633997924),(889,141304224186420),(890,589385676195812714953657517110199597547526),(891,126035017979635242799349786),(892,108312164221061),(893,36573843430019113010257961),(894,3252503),(895,9445872508951535943856),(896,262470492037476332793191841836),(899,3449113),(900,3514649),(901,3318043),(902,3416349),(904,140754200461527),(905,3383583),(906,9445840957362778030255),(907,3514655),(908,3547423),(910,3252517),(911,9445872508952140120269),(912,74357424264358147099312296),(914,3449129),(915,3481897),(916,3547433),(917,9445872508950931742893),(918,14499618272979467206722),(919,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(922,14942340130748496445506),(923,855784545857036423),(925,8892267487367984693388),(926,208915598639164),(929,98966516703367),(930,2924855),(932,3449143),(935,3547447),(936,968374537145360519),(937,1896082519909613618),(938,16980582631),(939,968387732626989206),(943,3547457),(944,3252551),(945,139101174407344),(947,76473819180408546650243222),(948,32947139744644019507281964),(949,80273342496875),(950,756685010740740136),(951,14610384314611744227394),(952,1026900988382969956),(953,864771401797632064),(954,3416405),(955,3449173),(956,3514709),(957,9335097462316812542088),(958,2810177),(959,3449175),(960,3514711),(961,1134987379439861884),(962,9298023808193998979227),(963,131951194325124),(964,963850593599782998),(965,819735405523927094),(967,3416421),(968,2535603289261842429467073706270749),(969,3481957),(970,100616656642201),(972,31133566412661804285370376),(974,3449191),(975,3481959),(977,3991977687542609296293890848450006720660520964),(981,1035908187637710950),(982,1837529677708247086),(983,684627416702812184),(984,1860053722890649650),(985,810728206269186100),(986,657604719426961424),(987,1121499673590669445),(988,1153060604975915181),(991,3121529),(992,1040435979809554582),(995,69521167673649411661299865),(996,881506399244266231986032812052),(998,74357498236005667501957255),(999,4464580475937112850464),(1001,15790975927630359339028),(1003,3137893),(1004,126034354072493372836585513),(1011,968382783818088601),(1012,4464580475936307413023),(1017,140752388219025),(1018,132506654548103),(1022,9076667379610442629270),(1028,77380587620358628872519861),(1034,77380587620352029118341288),(1035,1134992872366907445),(1040,10920940888539839766533),(1045,633901773896662832675353378978),(1051,122059751006365),(1052,73752887527039391577047177),(1057,11363487112520941248532),(1061,9335137996365880672432),(1067,936857587298803845),(1068,711649014467035166),(1073,210013029621791),(1077,13208364209366676987945),(1079,616563055420211393316076634262),(1081,1044960471164297352),(1083,1035953266741813289),(1085,16711688361),(1086,1117012568181407864),(1088,132506520191109),(1089,8486529173794392449040),(1091,9150242661430939549736),(1093,1108003719121903763),(1095,1153060607592603709),(1096,9445818463007429730480),(1098,132506520699076),(1099,107598235332395619655786537),(1101,141304224202806),(1103,981897982156251301),(1108,9445872508951737245872),(1109,7268841412844082880644),(1114,9003096605238333579460),(1121,9150409303414520447096),(1126,140751448629445),(1131,4611978785392207069213),(1132,93700606276992106924253215),(1137,851279847053607069),(1141,1044949476048183449),(1142,8560329705973257527462),(1147,869298644079460514),(1152,8560329705973257527465),(1153,1040432131183288470),(1154,562997785868541983),(1155,1396151622304178198),(1156,633901773896676373164203933900),(1157,140754200477877),(1158,633901471333153050184327495884),(1159,1396163716932083743),(1160,4464580473187998277652),(1162,4464580475937247166496),(1164,1116972980930379896),(1165,36573843258872979106553885),(1166,100615985504404),(1170,9445818439364976591007),(1176,135802303979684),(1181,105015844151461),(1186,9445818439364976763042),(1188,1139516821281816738),(1190,1139514621721690274),(1194,11806208974138932191261),(1195,846776247090651269),(1196,210015110283326),(1197,1720443783440949279),(1198,1387141674270367769),(1199,3383607),(1200,3416445),(1201,7564052382712138514580),(1202,66498963570875804693971084),(1203,1544786353395785750),(1204,1396149973036736534),(1205,11437373172956055117855),(1206,3383679),(1207,563001634629001245),(1208,4612100397426023039007),(1209,6936791010669057171596),(1210,689133764974657566),(1211,10330469431197724491784),(1212,11363464594523139842073),(1213,1067452076055625780),(1214,134702322122872),(1215,9445872512251077689564),(1216,25703686248),(1217,16980582569),(1218,810716110701101096),(1219,1715907196182986784),(1220,140753663410396),(1221,176479804309566),(1222,3449141),(1223,2548021),(1224,140754468872349),(1225,17181909161),(1226,1153008374078832670),(1227,76473561187228334476247236),(1228,68309917077839400690581528),(1229,68311392817365298125914152),(1230,9076843046387410722982),(1231,1391648023146627120),(1232,127008023134358),(1233,210015110414430),(1234,99516071157893),(1235,16980582646),(1236,1121514518809403542),(1237,210015110414398),(1238,122060220391559),(1239,1720442134173589559),(1240,1720443783441031223),(1241,1396146124611698710),(1242,4612077867332318527519),(1243,4501500985682430394400),(1244,2629943),(1245,1445688469291827220),(1246,160950945671151468505186172948),(1247,17181909233),(1248,135802303979668),(1249,1153054008711545001),(1250,118209647943827),(1251,17181843676),(1252,1387138925356941332),(1253,136905574121655),(1254,136905573720233),(1255,9445872508951536042172),(1256,139104663568436),(1257,72544293960510362747117716),(1258,140754200461495),(1259,1098981675319402643),(1260,1135044010664435881),(1261,968383332164452484),(1262,9445872497404247711892),(1263,1108020212937572502),(1264,4464580475937112719391),(1265,1085460429935943815),(1266,132504440086681),(1267,609140250887777570182977994900),(1268,633901773675207329297907171490),(1269,127557107761288),(1270,77380587534764394274947234),(1271,3416373),(1272,9445872508950931939516),(1273,9445872508949925167261),(1274,5111771407403501709985382514794660),(1275,8523220013705227059332),(1276,1139511323186667668),(1277,855784546259771542),(1278,3137857),(1279,17181671631),(1280,127554691555464),(1281,140754468577468),(1282,3449209),(1283,3088705),(1284,21542936680),(1285,1032535084037082625523725967380),(1286,16711983287),(1287,118210788843670),(1288,3383655),(1289,77380587593335931865440464),(1290,116010759012502),(1291,210013029646387),(1292,7010478902823754031246),(1293,1153060607727632589),(1294,15089914069593136472110),(1295,1139548161389797533),(1296,131407076188334),(1297,8892402627796627103920),(1298,77380144857964063808397509),(1299,1085473625552068770),(1300,9224371956933029240979),(1301,968374537145335958),(1302,118209782243481),(1303,1085473624411127944),(1304,1139543209829392546),(1305,2398346975799809458208),(1306,3121461),(1307,9445872482560169549986),(1308,1391681012522254396),(1309,37783433282875301464145940),(1310,4612100385331260874784),(1311,2398346975800010735636),(1312,84122707067025),(1313,10268885137),(1314,208915598770236),(1315,37782326356633689086378022),(1316,1396151622304153638),(1317,1860055371889434655),(1318,4612100385331395133472),(1319,11437445230550093045801),(1320,2398346975800010866710),(1321,86321931550853),(1322,257511175503540295367743766536),(1323,1445724208050700348),(1324,37783433282875301464260644),(1325,13540387581146570522690),(1326,274854729019115366590001463342),(1327,3137847),(1328,4501428926438655279142),(1329,1085473625350619293),(1330,9003042535651304448173),(1331,8043748802220791185540),(1332,1387141674270367780),(1333,824248351939559476),(1334,1396149973036736550),(1335,122060220457095),(1336,67102467358087024028598414),(1337,17613609726801645310645872814238875652),(1338,210023566000190),(1339,36573843258876828940754973),(1340,208915598770268),(1341,1396151622304178214),(1342,122060220211335),(1343,125908511039623),(1344,1071984270166909094),(1345,1153058410315186405),(1346,19647332235247982129479712),(1347,19647332235247982129446932),(1348,9187519004480523124904),(1349,37783433354935644885319712),(1350,8117414155484147056661),(1351,98966516727829),(1352,1153058410315186357),(1353,37783433323419794349195284),(1354,549700692219197857197899096214),(1355,93699942342885263777652774),(1356,14020088513049064480837),(1357,1098981675453816996),(1358,7748514366741540756574026067214458),(1359,14631444615),(1360,119860794368133),(1361,9261364506677514371220),(1362,70124449775646732236947588),(1363,1098977826827509908),(1364,563016480854884414),(1365,1860038327513047062),(1366,8117414155483744444549),(1367,9335097462319832473764),(1368,93695551328666361425813529),(1369,1396146123605008409),(1370,9445872501802294223016),(1371,176480005619772),(1372,11437274089914821238809),(1373,131951999049783),(1374,4612100397425888780319),(1375,1121531010141839510),(1376,1108003719926767639),(1377,1711436584052031539),(1378,1878069768117198877),(1379,7674534665130284777605),(1380,10537345157),(1381,16711983319),(1382,11437274089915827929119),(1383,113260906021007),(1384,11342651540),(1385,11806208974137992675345),(1386,136905708339381),(1387,4949383369998979579158318583873684),(1388,117659825012788),(1389,1400652473018236948),(1390,255035295425001063863829135382),(1391,120960709165215),(1392,120960709157063),(1393,75566940623001156840734867),(1394,3137895),(1395,1720443782971269151),(1396,9187334333253817720985),(1397,140753663410321),(1398,9445818464106941358256),(1399,9002835366219214913669),(1400,4612231011163213062175),(1401,108864805675144),(1402,1711436585125765173),(1403,1121530463808979159),(1404,136905574195431),(1405,105565935476894),(1406,604186074354943536044875022504),(1407,136903627645109),(1408,1607853794636169276),(1409,135254628819142),(1410,15503941847),(1411,118210789040275),(1412,9150553435095270719608),(1413,14020394794663338688541),(1414,1107994922022486151),(1415,131957435982015),(1416,33551491928950896100589612),(1417,208915598376989),(1418,16712106215),(1419,1080990362527146085),(1420,968374535467483271),(1421,11208433799),(1422,1098977826827346053),(1423,1720443782971187231),(1424,2231322579063310946018978504687638),(1425,136904835596352),(1426,981897982156128310),(1427,17181941965),(1428,4464580475937247166512),(1429,703177750965524787600768081940),(1430,8043721781722874298422),(1431,140751918465183),(1432,140753663353039),(1433,140751448678557),(1434,140752186957981),(1435,210019539722334),(1436,810733703222796349),(1437,10268885125),(1438,136904768790711),(1439,1139510222534189209),(1440,1035947774888738918),(1441,869299743725289634),(1442,1135037413527691436),(1443,103366240837765),(1444,9445872513900143747260),(1445,9076843046387410083975),(1446,92919404109959),(1447,124806717800596),(1448,77380587633871627583520988),(1449,1153054011731779760),(1450,1067447680156934276),(1451,74962293196155224401977383),(1452,4612077864584009211933),(1453,120410953269398),(1454,1080989263015518249),(1455,1153054008711487661),(1456,1080963976730959895),(1457,8191210148874180280465),(1458,1396163716931960863),(1459,4612077867333123825693),(1460,1711436586065297437),(1461,9298023808193663434908),(1462,1031423832416747653),(1463,1108016912255041711),(1464,1107986125795221654),(1465,132504305868953),(1466,13208364209916567396390),(1467,1040435979809628310),(1468,1044962121102721159),(1469,1080943079768596521),(1470,562997786539450397),(1471,1153027619761283222),(1472,9003096601389706879145),(1473,8855301943827497287845),(1474,981897982156013608),(1475,136905573802167),(1476,136902151168181),(1477,132506654916744),(1478,85772108734599),(1479,1121500773102297223),(1480,33249297426094277888819238),(1481,1139516821214765225),(1482,9150409306713055330424),(1483,63777589254200074196631684),(1484,9297978754048064987190),(1485,7896021713497137275014),(1486,1720443782971244575),(1487,1121499673590669476),(1488,1121500773102297238),(1489,1153058409375260853),(1490,2040049),(1491,11437373174605322436639),(1492,1153054010657964239),(1493,26296424243129542303277076),(1494,26296534923593984560586772),(1495,210022760923198),(1496,1098981675319574661),(1497,13134568226422474448932),(1498,68916889132195395157598356),(1499,1080994217999442085),(1500,77380587633871626241188045),(1501,1130538760830238870),(1502,14905446628855839596585),(1503,34714098371530974360876913147404806476809793323014),(1504,968373436358566035),(1505,74961333785352945877303326),(1506,9445872510600199241915),(1507,1026918033095172228),(1508,887303695062114436),(1509,210021687181374),(1510,108202698242201285109932073),(1511,108202698242202934377373737),(1512,981897982156210240),(1513,1396183508611162150),(1514,936845490053587077),(1515,14905446628856040955950),(1516,9335178538109449502877),(1517,115758115495227372037423126),(1518,208924121587772),(1519,1711436584052072507),(1520,210014908588079),(1521,127008492937426),(1522,1441187618913247257),(1523,1098981675453816980),(1524,1603340298196131876),(1525,113945095885355380191453225),(1526,11437229051170506792998),(1527,1121514518809600159),(1528,139104932995287),(1529,6198808639032118452264),(1530,13134568226422474448964),(1531,1139516820879220900),(1532,77380587498732848476881044),(1533,25636462686),(1534,131956831281231),(1535,1108016365720871127),(1536,9150292209824074612856),(1537,1441220604597854240),(1538,108312969494662),(1539,8486529194685113376822),(1540,5756032705080064180249),(1541,262463237744553761983627837444),(1542,968378385771700374),(1543,15680200863405396246536),(1544,74356870862035935812698271),(1545,1121530463137489065),(1546,118203875909655),(1547,210014103388219),(1548,4464607518978239905830),(1549,134152566628500),(1550,269902968788186869195566759980),(1551,12064648055249806393410),(1552,6494015113553259995281),(1553,981902380337037398),(1554,9445602263833748308143),(1555,1724914395572043808),(1556,4501428928088392564768),(1557,9150553435095270621214),(1558,13208332683068297371689),(1559,1044962121573073032),(1560,122060219670551),(1561,1085494518219407496),(1562,596758434119235748101247860910),(1563,74961075454361527011704848),(1564,1085460428660768904),(1565,2941239),(1566,1616826354777866278),(1567,15827450544176243048456),(1568,15532302638996890222600),(1569,131953476173845),(1570,134153036538019),(1571,131956026753228),(1572,549495783079452719),(1573,1044949476517675141),(1574,127008492937366),(1575,1044953325009772679),(1576,1044960471164190852),(1577,1153054011597127849),(1578,609136625549358428175966994566),(1579,1085469776657326242),(1580,127557309087877),(1581,122060220588179),(1582,89464348038150891925479460),(1583,257522661627091298389806333974),(1584,122060220588167),(1585,8523395679379461947524),(1586,11363649242107862130708),(1587,8117490733720443977873),(1588,8892267488468435869836),(1589,139104933036225),(1590,20771398479259925572409333558976823340),(1591,11437445232199360462895),(1592,936845489248256133),(1593,9335097462319832539309),(1594,14020088513050138124341),(1595,138555311210687),(1596,16712081601),(1597,62871669684270893469147278),(1598,17181688015),(1599,17181565087),(1600,8080390059098773782662),(1601,999917325045104775),(1602,8154397711225463095432),(1603,1035950524204638342),(1604,6198795139782940852264),(1605,1441187618913255455),(1606,1031427681043259561),(1607,12147957893),(1608,9335178535360469500124),(1609,16980582583),(1610,9445872513900143747292),(1611,7748786737422262034443442565136444),(1612,73752887527039391577088148),(1613,118209782161556),(1614,968374535467376775),(1615,1108003719927292057),(1616,8892375604549394137252),(1617,1031424932129833108),(1618,9076798001593969991833),(1619,860288145685758111),(1620,1031423832416788613),(1621,86321931624581),(1622,11474167580812160262173),(1623,11437373172956055117849),(1624,7785255666367503343748),(1625,16712122597),(1626,87421443178631),(1627,16711999681),(1628,10268868743),(1629,73752887527039391577047172),(1630,73753367372096930460377261),(1631,140754200461543),(1632,6198813158030546354216),(1633,9187302805307445731481),(1634,9003074085041173471396),(1635,689133216293068933),(1636,707149264204210309),(1637,11806713380046446755872),(1638,1153054011597586608),(1639,197370525368382),(1640,1031423832416821381),(1641,17181843678),(1642,17181909223),(1643,3088695),(1644,1396151622304153622),(1645,136904097628353),(1646,562985691240456221),(1647,60150036978056947540492422),(1648,11806208971389683367967),(1649,73752887527039390570430612),(1650,17181909221),(1651,76473782561666368001384636),(1652,86321931665555),(1653,136905574113449),(1654,1711436584052072477),(1655,4464598511778850947140),(1656,9076870068535266394319),(1657,14899970193),(1658,562985691710226461),(1659,8117414155484080029829),(1660,140750440865841),(1661,1031427680908943508),(1662,63473172402018691619650015179443634207),(1663,999886538786652223),(1664,14765711567),(1665,1071984270166999255),(1666,1085476375002161288),(1667,2924853),(1668,1108003719927685270),(1669,36875853429412795251048468),(1670,139104932782273),(1671,15348159470078624301064),(1672,237502900961340),(1673,9335128965523971645602),(1674,114362497933417),(1675,19647332235249081641074710),(1676,11806208975237504303121),(1677,1121499673456427156),(1678,16712007873),(1679,1387190602537803812),(1680,14899970253),(1681,9187586565073077551302),(1682,14899871837),(1683,16712081640),(1684,1108007568553951367),(1685,12282175623),(1686,999917328669024391),(1687,999917328669073543),(1688,16980582615),(1689,136905574121687),(1690,139104933036264),(1691,633901773896662857965731487906),(1692,76473561187228334476247204),(1693,981897982155915292),(1694,16711999669),(1695,140752254009439),(1696,126035128804232467466305562),(1697,36876037950897827520856105),(1698,1387141674270367764),(1699,11363487112521276694548),(1700,1153054011731345577),(1701,1044953324808372359),(1702,127008022667411),(1703,1720497661591167031),(1704,89464348038150891925479432),(1705,15385134050509878386741),(1706,11806208975238779346969),(1707,14429708423),(1708,132506051117261),(1709,1040432130579153043),(1710,9076766458802244731033),(1711,11806208974138932191257),(1712,20871848040),(1713,968373436022988947),(1714,4612231011163078926365),(1715,118211392774279),(1716,132506520330373),(1717,131407076245681),(1718,1441187618913443888),(1719,990878240020267069),(1720,574474002033395896488501248134),(1721,14429659271),(1722,9445872496305608392744),(1723,7674768869354344947848),(1724,1441249191900184631),(1725,77380144848956864486310063),(1726,16175055068),(1727,84122707067015),(1728,9076622340864584368191),(1729,4464580475936307404817),(1730,1108007568822427798),(1731,132506722009224),(1732,1139543212245614780),(1733,7932955736241568268438),(1734,981897982155882520),(1735,981889732597473426),(1736,824254950418931862),(1737,99517144998041),(1738,10268860552),(1739,792726454291046533),(1740,999917328065290393),(1741,869295345544487036),(1742,139104932602039),(1743,1697908740726382630),(1744,9076766473646994022553),(1745,70427862038360383542329497),(1746,4464580475937112711197),(1747,1139543211775852751),(1748,141303418421312),(1749,1441187618107940889),(1750,37783396443433098956496925),(1751,14094753691269427855407),(1752,100615985504392),(1753,1035945575865442455),(1754,1116978479696379925),(1755,11806208975238779363357),(1756,6936791010669057196179),(1757,1085464276951482504),(1758,269899643983874462139260510214),(1759,55314223014629288371585052),(1760,1400686561704026167),(1761,16711983297),(1762,112713230516357),(1763,37782732189509659102978096),(1764,711654513232298005),(1765,16980582632),(1766,1108020211259728038),(1767,74357940741665912989597844),(1768,1044949476048052369),(1769,9187347844052095877277),(1770,136905707921577),(1771,9335097462319832473769),(1772,9150301217023463555192),(1773,74357830281905344559308966),(1774,1117014217448464504),(1775,1117012568382251128),(1776,140753663393937),(1777,139104395952273),(1778,9150589483137300160632),(1779,1139543211641528479),(1780,77380144848943670346776751),(1781,9335151505515360886947),(1782,8191151602079024464014),(1783,16712081577),(1784,6678505071188846551193),(1785,16711352344),(1786,121509860581523),(1787,136349643374679),(1788,140754468716701),(1789,74960079226594357287092344),(1790,1085495068914720932),(1791,1139532215585505332),(1792,14093875470100637081623),(1793,1117012568382750840),(1794,1112516666678870180),(1795,36876296250373398803759142),(1796,74356280534697629862477956),(1797,1035927981732978822),(1798,70126183859670450447646854),(1799,309517049787010571166598676524),(1800,140753662976153),(1801,140753663393997),(1802,8154442778558623580184),(1803,7674777876553733906568),(1804,140754200354985),(1805,702645113142878232),(1806,1139547059999326328),(1807,1153060609472061560),(1808,68627399130685138332218700268078137348),(1809,31435871794153345201283092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678448,get4 s2678448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b20e8c1d503a1 0xb411782691876 0x80c17481d7047a 0x389665f88de80db) (w 0x199c419856d17b1 0x38822b6c6550c7e 0x156c3cb878d0e52 0x2f66174854503ae)) (q (w 0x1aa42dc85bf176d 0x346c4e0864b1522 0x203c1bf89dd061a 0x33c198464b8caa) (w 0x31fc2838b2c93bb 0x2e12548c53d0a82 0x14945924b2d8a0e 0x1b0c1bf8814976f))) (q (q (w 0xcb436e8720902b 0xc2c44787c89a37 0x2a8e01c8aa2911f 0x302710c6030b19) (w 0x2e94467427f84fe 0x38a630186249c4f 0x15a2715c0751231 0x163a716c3fd03ea)) (q (w 0x12243134e2f80be 0x1a3c51383f9113e 0x34e244fc5650ac6 0x2d7445b4d398cb6) (w 0xf84323889e96bb 0x227e2f2865b1692 0x228a500c0891401 0x202a718c8c70b3a)))) (q (q (q (w 0x47c3e04e339402 0x157413447c19686 0x1d2c3c787270f3e 0xba40eb85450e8e) (w 0x38de70f88669c6b 0x23271cc12516fd 0x227a047c175011e 0x127437f489f8b6a)) (q (w 0x38ee1f08a268dff 0x2f42710c40d1c41 0x38a271ec5070a1a 0x1fc7154e298912) (w 0x33c63018cf09c57 0xe842cc8e35149d 0xd244c78a4e9c7f 0x2eca720c2e90742))) (q (q (w 0x181c30e4bb38b32 0x27f64fe8a169c87 0x39161d08a330796 0x391e57e82750ac9) (w 0x9dc1c7833f0e41 0x152464a8b490a22 0x391c32086470c9e 0x1bfc24e861d0542)) (q (w 0xe3e2da85e50cb6 0x3312596cb271659 0x27544724cc58b3e 0x388e2cc8e229c8f) (w 0x392649e8e3f1c8d 0x392e243852b0a71 0x1f5e5fd87d717d1 0x1a9a5f4c6e117ad))))) (q (q (q (q (w 0x214a289c5f10a26 0x2aba2f8cb271522 0xd2213ec5f304fa 0x11bc4d74a9185d2) (w 0x3f4556446f8742 0x39364cf830a955b 0x5aa4fec9fd150d 0x285c18244f389e6)) (q (w 0x1d643ad896d13de 0x267c1824e4f8792 0x2f22728c2e90742 0x19a45ff4bc98076) (w 0x32a61798ca897ff 0x38826fec5b51bf9 0x166444b4e218b52 0x22a636288a8912f))) (q (q (w 0x26421cdc65d0735 0x20c61c49918d8a 0xca632b83289873 0x334a6f5c1cd1bd5) (w 0x197c7164e538d96 0x1bfe36286fe9c5b 0x144a678c5a919e1 0x166c6a845138cb6)) (q (w 0x320600a8c809aa3 0x1f024ecc98313b1 0x306c37347c18036 0x8e629482388dcf) (w 0x279a1f2c3e50809 0x1bfc42544059836 0xa36103828c9097 0x2f624f3cc1b15ad)))) (q (q (q (w 0x75c1344ad78b32 0x19741c589d684d3 0x37ae32d8dea97b3 0x2b125c9c37f1725) (w 0x166471a4ac586d2 0xe2c07f89c09c6b 0x149428385389383 0x35d663f8d749cab)) (q (w 0x31fc5938bb70be1 0x1b0432a8e488be3 0x141c5a84bb78eaa 0x2edc45b4e498d1e) (w 0x2ede6e585bf119e 0x17c272bcce51035 0x16e449945f1830a 0x2edc6e5cdcb0b7e))) (q (q (w 0x28443938268976f 0x20447118e569cb3 0x20343aa881d1926 0x138c36084c115b2) (w 0x1aa42fa83de95b3 0x23404287ee8beb 0x225c1f983f5085e 0x1cfc3a087930dda)) (q (w 0xd344a4830b0512 0x121c2a084790bea 0x392427c8b2508d6 0x16fc31f856d1212) (w 0x34746358853164e 0x238471285f103ae 0x195445288d510ea 0x2362a68c930d82)))))) (q (q (q (q (q (w 0x2d0463f890f10bd 0xc1c39c895f164e 0x15b617481d71c46 0x17d44b5834d15b5) (w 0x2654593863f075e 0x15b44538d7518d6 0xba433e85bf1c92 0x153456c81bf011a)) (q (w 0x138c5db86c10eaa 0x16fc467408d8caa 0x2edc04688bf1a3a 0xfcc6c3408d9b96) (w 0xabc11884bf00ca 0x1e6c31287290eea 0x36342c1847b0f42 0x12c427c85070806))) (q (q (w 0x15142a686a90d56 0x160a23dc49d0b32 0x1d1c3cd8323098e 0x181c352861c8be3) (w 0x127472a8d8d1c96 0x1d6466586248beb 0x6bc590895f0bf6 0x201c08b851d174e)) (q (w 0x11ec1a6894d0bea 0x202c253849d1a6e 0xe842cc85450406 0x19d431f8a1f100a) (w 0x1d5440e88230b7e 0x195436089d51022 0x138c3608e5709c6 0x17d6672880888f7)))) (q (q (q (w 0x204c1bf89a7174a 0x138c40686c108f6 0x1954723447b811a 0xf942c146078d82) (w 0x5cc3cf815302ae 0xfd419181af0e96 0x12fc2ae8b6110ca 0x1c343ba878f18fe)) (q (w 0x17c44a18c47108a 0x80c1d084a70a8a 0x324c303893d1266 0x392433e85950cc6) (w 0x19545a8850d09f2 0x1b0467289a70c7e 0x3394404834d116e 0x269c4e086c10a16))) (q (q (w 0x339440a8b2287cb 0xf944d386c10cfa 0x2364c1808d08f6 0x265a1f2c5251bc9) (w 0x191c639447b8b6a 0x25341f08b4904ca 0x17942da861d0542 0x1d9a285c9350dfe)) (q (w 0x19745a4830f03e2 0x2d8c54a460785e6 0x34ac6fd470d994e 0x1e6e092891d1676) (w 0x202624984870025 0x21f240ac1171c6d 0x30c59384ef0902 0x20040428aeb1bc6))))) (q (q (q (q (w 0x26f443ac2af057a 0xe3c1d3893503ae 0x239c433835b035e 0x264440a8e1f108e) (w 0x22e441286c5093a 0x522484c8d1078a 0x24244a7490f9802 0x2462484c08d09c6)) (q (w 0x338c07c81011a56 0x2656179865d0a9a 0x1bfc3038d130c39 0x265449a85b50bca) (w 0x127440a88e7132b 0x138c412889d0d8a 0x253c4848109011a 0x2140504815811a))) (q (q (w 0xaf43898801032a 0xc2c4de8739055e 0x239c1c7893503ae 0x22e4468835b175a) (w 0x211c0d7849d078a 0x387c43388251322 0x28604684e30d8a 0x100c1e3877d0995)) (q (w 0xf1e1798b1c871f 0x22741e388c31329 0x28432e8825093a 0x387c433851d074e) (w 0x205404684e30d8a 0x38a414d821a8e27 0xe3a3bec5a91c42 0x324435584b1069a)))) (q (q (q (w 0x387429c85310d1e 0x13043fa85a90efa 0x211c0d7849d094e 0x28432e88251322) (w 0x387c433851d074e 0x205404684e30d8a 0x54c605438f8e26 0x6440e9804702aa)) (q (w 0x1c5c11682310b06 0x17fc2ae87270f3e 0x2c843c7874b0e9a 0x15142cc85f116ca) (w 0x251c1c7893f0406 0x6bc40a88b9122e 0xe9c28e8991108e 0x239c3628e1f10ce))) (q (q (w 0xe3e2a6808d0e26 0x1aae24e86c510e9 0x284355838f0a15 0x387c433851d074e) (w 0x209444e86c5093a 0x205404688b909c6 0x1df2050c08d129e 0x227c49a438f8fea)) (q (w 0xebc5d5856d069a 0x387451888e7071e 0x22e444e85d50a0e 0x1b2470f8867104a) (w 0x23427180a111f6 0x53c0e1842e8a17 0xff4455814c8387 0x191c557856b0852))))))) (q (q (q (q (q (q (w 0x2d0c49d85f30d52 0x196c1ef83d90762 0x234285894e8763 0x5340ce85408853) (w 0x27a403a849f190a 0x227c14e891905c6 0x1ee44f683d901f2 0x1d8c1bf8317191e)) (q (w 0x1b2421488d113a2 0x209444e80a111f6 0xf2a050c08d09c6 0x38444a742e393fa) (w 0x23427188250142 0xc5e01d84008143 0x284214c6c5129d 0x2b44412408d811a))) (q (q (w 0x39c41640a189c6 0x2ed45fc450b9016 0x1b042b5c5110716 0x269c3228c988adb) (w 0x39c41745f38caa 0x31fc6c64713901a 0x18fc69b849d1caa 0x1b042df86550cea)) (q (w 0x2c9c7248c468ec7 0x205628889ff138e 0x1b603681190641 0x46632a86c11029) (w 0x205645e80f11065 0x232443ac0f1107d 0x231c078883c9157 0x38d4420806c9213)))) (q (q (q (w 0x3c407180f305d2 0x233c2cc820309c6 0x22ac6498815174a 0x242432a86c1197e) (w 0x20bc078898480db 0x23434b811900da 0x18742fd8b2080db 0x37242ed851d022e)) (q (w 0x12742df87630ab2 0xe842f888230f1e 0x192c409850b0976 0x80c2a280dd05fe) (w 0x195436089d51022 0x138c3aa881d0b32 0x15b42f987131036 0x23427180dd00da))) (q (q (w 0x253a036c6c119ca 0x4662888543093a 0x253a285cdd90291 0x234407888471322) (w 0x1aba2acc06d011a 0x19744e981831546 0x15ac362838b0a22 0x15ae2ac808d01ba)) (q (w 0x7e22b6cded14e1 0xbcc1898aa7078e 0x6421e3c65d11ce 0x257c38b875902de) (w 0x271a0b7c1af0e9a 0x80c49f838f1c3a 0x22e4355816f16ca 0xebc08b83190a3a))))) (q (q (q (q (w 0x219c06e83c702df 0x253c55a88fb1c3e 0x15ac4238db50ab2 0x1b4214808d00da) (w 0xe3e0368df68323 0x211a1e3c06d1c3d 0x23446880f10232 0x2534303411980da)) (q (w 0x239c30e88c30542 0x16d437f8d69093a 0x211c2f2889d02de 0x227c47d416f888e) (w 0x1874150816f129a 0x17942da86ff093a 0xe3c0c8889d011a 0x1b408c83c710ce))) (q (q (w 0x1b4214806d129e 0x1b4050898300db 0x22c2036c08d01ba 0x23643b88af0b2e) (w 0x286406859b1039 0x1b208cc59b116d 0x165c464416f89c2 0x165c40e4191918e)) (q (w 0x1ab44fc438f9036 0x2f1413243c7900a 0x2232214c65d129a 0x2162223c8890b2e) (w 0x2c5c4994559803a 0x17c608489068ad7 0x223a2f9c0891045 0x181e0eb89ef0f1e)))) (q (q (q (w 0xc2a325c9ef1415 0x72419842298452 0x2a8405e41cb8396 0x6a20cbc15f032e) (w 0x992355c52b015a 0x2440cb46af853a 0xd541b28730832f 0xb8e1d382e286cb)) (q (w 0x22a2389c2eb0609 0x28a400e471798ae 0xec01a80bc8ec7 0xeb40fe8a6c806b) (w 0x205608f8d5a8077 0x1eb2444c0a70179 0x3bc37047ad8e66 0x10c176488f81c2))) (q (q (w 0xd9644783648087 0xea2447c65b1989 0xba41d448ab933e 0x31940778268915f) (w 0x1d2c4f787270f3e 0x21b2484c2e90e8e 0x22451749859c66 0x190c328832c932b)) (q (w 0x95412b83c2932f 0x1bbc4108c648787 0x2b5c5d987970e52 0x80c174859903ae) (w 0x267e3238b488f2f 0x188a4d3cd070615 0x26f62468da708fe 0xdcc4a48a271bd1)))))) (q (q (q (q (q (w 0x2706244843486e7 0x375c62b8d7b04c9 0x16dc2f286470d22 0x274e243853893a3) (w 0x188a4f4cadb195d 0x1ac60749ed8c1e 0x14ac2a049fd8e96 0x10a639584289417)) (q (w 0x32639482030191 0x1cae12a82cb18f5 0x38a250fc2b10799 0xe9450f4a298b52) (w 0xe0c1bf8afc943f 0x179464a89cf0c8e 0xb2e16582648707 0x1caa4e7cc4510e1))) (q (q (w 0x7244ca472b8156 0x72461087b4932b 0x6c0088017038e 0x122e2458e1694e3) (w 0x16123bdc5bd0ef5 0x165c47845858806 0x4c1f74a9591e6 0x10dc02b842c9547)) (q (w 0x311c7258864955f 0x2b661ad8db695af 0x2b6e24484950025 0x51a57ec3a50791) (w 0xe844524b179696 0x2c8e09689a09643 0x19c25a8c35d1515 0x743b54b618f7e)))) (q (q (q (w 0x23d25b1c0190026 0x1daa5d3c8cb18ea 0x53407b8bad993a 0xda442081491676) (w 0x145c35d4bb5825a 0x186e195861b072e 0x1daa5dbcbf11285 0x194417d82711676)) (q (w 0x9c6096866d065e 0x19cc5c88b151271 0x19ce2e685cf0b2a 0x31d447a86cd1285) (w 0x25843398ad51196 0x17442e586bb0fb6 0xe5c0fd866d0b9a 0x19ce5db894b04e2))) (q (q (w 0x161c49c8ccf0b01 0x100c31d89cb0b2a 0x19cc28b84d709b2 0x19b42e785cd0ba2) (w 0x9c41cb81fb025a 0x18ec2e28da28b03 0xc9c2c087110cfa 0x2ed45ee427184e2)) (q (w 0x232c30d87db12c2 0x252c138833105e6 0x4b433685cd176e 0x2cec5d6814c84e3) (w 0x268449c4327825a 0x1f7450286710b36 0x160626c851717f6 0x173c2e6859b1831))))) (q (q (q (q (w 0x160425783268b0f 0x9c44a3812d0cda 0x22cc096842a84e3 0x251a138c8e104e2) (w 0x139c40f432789ce 0x316c62c876a8b03 0xe5230dcc610816 0x16fc4a143958c06)) (q (w 0x139c4a384870c36 0x19ce31d84d48c37 0x248c138861b103d 0x264c459461b91c2) (w 0x15f44a185990d96 0x173c2e684111272 0x173e3e58a110806 0x1b362e885cb0d32))) (q (q (w 0xd343db835d1195 0x1c442e78bdc8e23 0x1b3427c8cdb11ea 0x6cc54545cf9296) (w 0x17442e58711074e 0x2e1c47a46cd9296 0x18ec09c88610d9a 0x19b42e784d509ae)) (q (w 0x173c630876a8b9f 0x19b465945cf98b6 0x207c19385cf125e 0x173e470892304e2) (w 0x1b36283850d16c5 0x160649182710b01 0x19242568bb916c5 0x192421184d48c93)))) (q (q (q (w 0x1b0432a85390cea 0x173c3668581128e 0x248c470866d0c36 0x139c69889468b03) (w 0x22cc6e988408b9f 0x1f5c3ed81d7158a 0x224c5c488cb17f6 0x192632c89d48c37)) (q (w 0x1b360d983a716a1 0x195c49785950c35 0x1b3447a89d50cfa 0x17442e586491196) (w 0x250a2e7c5cf1296 0xc9c40f85cf0d96 0x145c2948861103e 0x238449182710b02))) (q (q (w 0xc9e09c832e84e3 0x10ec24a860f0501 0x7f4539428184aa 0x173e2ed8c748b03) (w 0x186e0df86db0edd 0x381a37bc1550ded 0x86a388c3ad040e 0x1dae2c5858900c6)) (q (w 0x140c1828a350d3d 0x289a3b7c36901e2 0x2d7c49283b306de 0xece283853c86df) (w 0x201a3ebc4e7101d 0x1d7c5f2484189ce 0xba4203890690c3 0x434372440791ce)))))))) (q (q (q (q (q (q (q (w 0x35a372c4390216 0x148c1d940d78372 0x2312470c6c91167 0x18d46e6492582de) (w 0x1b60368928925f 0x206449cc4e71251 0x5bc44249d59926 0x22145188926946b)) (q (w 0x23860b788e114e7 0xdfc0f88b4307b1 0x102c26a4b5197ee 0x274e29389d296bf) (w 0x2d7a4eac16f13a9 0xa240474b5f8a4e 0x31f2047c34d1292 0x1b2470e8b638a4e))) (q (q (w 0x21f25c3c9d51a1a 0x23845c389d3164e 0x2e1e4ea8d0d0d92 0x318462d8c5907dd) (w 0x19b4243840b16be 0x139c5c34b918a4e 0xfac53385d6970f 0x740098c471682)) (q (w 0x1b245934bad8032 0x2ed45b18d8c976b 0x238436489d5170e 0x6b4078808e93ab) (w 0x23143fb885b08d6 0x2dfc0968c231076 0xb1c1d889491c72 0x2c9c0a081bf11c2)))) (q (q (q (w 0x144427c89d50d92 0x23e18c816f04e2 0x23c163ca2d1109 0x24a2047c9d502de) (w 0x25245bf812d0ce2 0x275464986c90762 0x1c3c50282c702de 0x23e4ea816f011e)) (q (w 0x1a5c0478d9b16a1 0x74083408f8d92 0x4b45b181491676 0x28c40b789268763) (w 0x238459385110762 0x2754364808f156a 0x23c55a83b1146a 0x27543648b2711c2))) (q (q (w 0x167448f408f8a22 0xec40b788ad1252 0x2c9c64988e1156a 0x23c28889d50d92) (w 0x28b45a883b0811f 0x2384047816f14e6 0x14444ea86c9164e 0x36540088106811f)) (q (w 0x2245688a371726 0x27543648511011e 0xec63368da0811f 0xfb41f7816f1846) (w 0x27fc226801d0026 0x1b246958b27011e 0x308a047c9d511c2 0x19342c9470f82de))))) (q (q (q (q (w 0x13522c9c66909aa 0x149c3f948e18c9a 0x25fe31a897e8fe7 0x311a339c6350ce5) (w 0x1b245938b631166 0x24241d78a6c93ab 0x1bc410188590d0e 0x34ec5c28529156a)) (q (w 0x38446698895175a 0x299c1f589d51322 0x4c00e8019164a 0x22cc5938b63089a) (w 0x4f244ac08f0d92 0x139c3d749098a52 0x136a518c89513ab 0x21f433284d51212))) (q (q (w 0x225404784431462 0x242636488b314ce 0x2424518cb630031 0x1132484c6c91166) (w 0x28c41f74a3596c6 0x1b244598a351212 0x28c631f8bba9213 0x28c44bf89df0d4d)) (q (w 0x1b2459389088d4f 0x1b24459801d0026 0x4ec09983ea9213 0xbe416683c092ff) (w 0xb361958331053a 0x277e1f683ef09a9 0x216251ac5171551 0x28de3c5877314ee)))) (q (q (q (w 0x236a539c3f916b9 0x13844774b5182de 0x2e1e365864896ff 0xf745c9c2f9144d) (w 0x6ec5694bb78e42 0x10ec22b8c3495a7 0x27a617489e888af 0x7360e481cd0b1d)) (q (w 0x2ee644286690822 0x2a0a5ddc5090899 0x1d843974a838b66 0x9ac11647618812) (w 0x1f1439481d31766 0x22620e9c7bd0f1e 0x2e943c34995932a 0x22645d2889c978b))) (q (q (w 0x223e2f2888e97ef 0x1ada5ddc50f1775 0x2fee3418bf99302 0x2262290c67f0a41) (w 0x13845dc467f8b52 0x221233fc88d0cfe 0x13845fb4c0b89c2 0x100c2cd86fa981f)) (q (w 0x28dc093852909ae 0x19fc2cd878b0ee6 0x4400d8017003e 0x306c43846fb869a) (w 0x1e2437d89ce946f 0x3fc00d80170022 0x6e453846fb90e2 0x1d7c6b683cb055e)))))) (q (q (q (q (q (w 0xd341d086710f8a 0x1dcc37d886d139e 0x21c407f801f0f16 0x1bee008801b002e) (w 0x16542cd8a0110d9 0x22842818d649403 0x3fc37d801f0cba 0x19fc4388a010ee6)) (q (w 0x1bee00d80170022 0x145c3c384f91af9 0x4400d89b10e7a 0x71c186834d002e) (w 0x1eec4b687bd12c2 0x19fc50088a10ce2 0x5c008801b0ee6 0x1e2c37d8a370cba))) (q (q (w 0x303c00b80110036 0x28b44058bf710e2 0x4460787891016 0x374237dc0170036) (w 0x17f42904a378806 0x1f143a78a7a94e3 0x1db4101859b0ce2 0xb1c3c587730cfe)) (q (w 0x306600d80170022 0x2a610c50f1a41 0x30d617480e301e6 0x6c2238dfd0f0d) (w 0x15bc0e380170022 0x226436289f2888f 0xd741ad88a1105a 0x1e2c2238911069a)))) (q (q (q (w 0x311600d80170022 0x2f5c370820914f5 0xc8262bc89310fe 0x1b6c0f082090726) (w 0x224c43f872f0e3a 0xe4c34581868727 0xf2c1048267186a 0xe844838a7b1ada)) (q (w 0x1d7c60c822110fe 0x38c0798c5714d2 0x28441748c6f188a 0x1f14377874f0f76) (w 0x1dcc33f84470ce2 0x303c37d82c70f16 0x5c008880b17ee 0x22412341878036))) (q (q (w 0x24442ca859b10da 0x71c4ba814901ba 0x1e2c6b682af0392 0x19fc60786fb058e) (w 0x4400d877317ee 0x53a1c9c80b002e 0x30c05c8d0102f2 0x5c24f8085018a)) (q (w 0x20b40da87b504b6 0x6141cf89550796 0x1e246b682af0726 0x303c163878b0ee6) (w 0x6c00b80111016 0x4241d1897482f3 0x3742cd886d0012 0x27bc5028d450ce2))))) (q (q (q (q (w 0x1d643ad875d12be 0xba43b9867f02f2 0x2fdc60782c70f16 0x6c00b80111016) (w 0x1b1444c40098df6 0x1444680844d1166 0xd74450835b105a 0x303c3c481870012)) (q (w 0x5c008801b0ee6 0x38c17240098df6 0x33cc0bb810681c7 0x135c23e80b71482) (w 0x6c29481a9034a 0x2de12d80170022 0x135c154847d0345 0x61e527876c82f3))) (q (q (w 0x10aa154c59b1309 0x293c18f886d0212 0x293a163c2e91016 0xe5c16342e5875e) (w 0x444ba82ff016e 0x1d3c426880b0982 0x165415440b78f8a 0x2de05b86710553)) (q (w 0x1f144ca874f030d 0x4400d82a90ce2 0xebc004880b002e 0x226205bcc0b016e) (w 0x240c3c6cf137e 0x2de05b889d0553 0x202c3c58a2d1815 0x6c00882a91232)))) (q (q (q (w 0x334a05bc0b7002e 0x145c3c382a98da2 0x28b43c5897512b6 0x202c00484e10f12) (w 0xb1e00d80170022 0xabc1ef86d10f0d 0x1ca44b08d511616 0x19c400f87c50f7a)) (q (w 0x10ac07f80650eda 0x280412d8149029a 0x13843c48a2d0f16 0x5c00d80110012) (w 0x28044c082c71016 0x2dc45088711016 0xdfc32e89ce858f 0x61c44e439390e2))) (q (q (w 0x2405b8393058e 0x15fc026857c816f 0x1ef44b08a78809b 0x1ce472c873e830f) (w 0x116429e42c785d2 0xe8e27389188727 0x2162223c4e11231 0x15fe28b852915e2)) (q (w 0x283a33fc49f15bd 0xd7468b46fb824e 0x3ac370487f85d2 0xa9c30640df81be) (w 0xf7a449c58f0b12 0x19c2450c3d91276 0x149c6944187830e 0x26162918d289303))))))) (q (q (q (q (q (q (w 0x37824cac1b51369 0x4043c449b58da2 0x4a43c449bf81f2 0x1f43c449cf823e) (w 0x10340b34a0180e6 0xea2585c5ad141f 0xea64f789611586 0x2b0e15e81b5079d)) (q (w 0x26ca1cac4170729 0x14b46c24c0f8406 0x2a161ae8a849833 0x1ff63fe82f904c9) (w 0x19a42c4847f09a9 0x31567178c54988b 0x315e06780d502f5 0x31be07283690615))) (q (q (w 0x60a639c4f102d5 0xf3a3c2c17d0f0a 0x151a63ec3630372 0x148c6c245478d96) (w 0x123436585389933 0x175e20885d6995f 0xba40db80e5150d 0x26c423886b69967)) (q (w 0x384024896d0c36 0x2a1c68b87590056 0x28cc51e83cb150a 0xe84659868305d2) (w 0x6d468c402b86c6 0x32fe0428d868c37 0x136a665c5ef1121 0x102c0094cdb8242)))) (q (q (q (w 0x11dc5854a6794ce 0x2c2e69188930876 0x13bc23a84590d0d 0x11d652f8b6488b3) (w 0x26252fc651193d 0x51a04cc43f0a1e 0xab405c4ce381fa 0x333e667886a855b)) (q (w 0xd8c683c3a71499 0x2652689c5031a1b 0x4843d94995857a 0x2f4c6674d1d8256) (w 0x21ac3d0874f0406 0x4dc09889de97a7 0x1e743464ccf98c6 0x384c3434d218e9e))) (q (q (w 0x348e4598b311bfe 0x34a624684970d0d 0x34de09d81330f65 0x14f42a185231a51) (w 0x389c27088d09ab7 0x35d644a87d69acb 0x333430e82c90c1d 0x1a642ed849d1af7)) (q (w 0x25846ad8b3109f2 0x166c34186710f7a 0x231446786d11146 0x389c46888c91aca) (w 0xdcc71d86269b37 0x196c1c18dff091a 0x1b446cd88d312f6 0xdce438854d119e))))) (q (q (q (q (w 0x383a1c1cd7511a1 0xa2423685210756 0x13a45fd89a30772 0x123469485fb0c1e) (w 0x17742ef86270c3e 0xd3434e869b0bb6 0x258434188cb1182 0x1eec4b68a110f7a)) (q (w 0x187e46488d30ce2 0xe5c554851719a5 0x187c2cd86d107b6 0xe0c46986d1118e) (w 0x166c1b98d65118a 0x389c46888c91146 0x2d0c17c87208707 0x1d8230fc8710cda))) (q (q (w 0x74c0e285ff008e 0x80c4358c2d1aa2 0x289c19b861f117a 0xe0c15782c905a6) (w 0x1f143dd87291422 0x231446588710ce2 0x2324451859b1aca 0x389c4688373118e)) (q (w 0xbbc2c041c5919e 0xcde5c983d683a7 0x1adc3ef8d210fb9 0xe0e71388d086e7) (w 0xd2c32984f50d29 0xb244a48e3a8697 0xbf617e80da89eb 0x22d21cac6690729)))) (q (q (q (w 0x120c156461f8bce 0x120e3368ca4855b 0x233a3b0c4e11189 0x116429b894999a6) (w 0x19940938d8488b3 0x25ee27388d08a6f 0x13d2379c6f31a45 0x299c26b44f58d8e)) (q (w 0x168c153858e8d8f 0x183433484110a92 0x1fc65846098c12 0x249437988ce8c1b) (w 0xe562cf8394944f 0xcc21a0c41b0681 0x2e4e33682fb0266 0x5a616e86d102d1))) (q (q (w 0x1a1a652cb3901e9 0x262343c5230a4e 0x35fa04cc00f01fa 0x9dc3574cb18256) (w 0x12bc09e46af867e 0xcd456781a09a43 0x1b6a0aec2f902ba 0x1f32085c10b021a)) (q (w 0xc3a086c66b082a 0x15240f88565050a 0x6862d1865f05e6 0x2dda187c33f17cd) (w 0x197c069830f01b2 0x2f9c0678b7681a7 0x34c3298343068e 0x197c17985490cd6)))))) (q (q (q (q (q (w 0x85c0d08264819f 0x2772069c0cf0036 0x36633580d305e6 0x7c42b282850629) (w 0x2dbc13241a18cbe 0x34c2c580d90342 0x1524335801b019e 0x38b41f640cf85e6)) (q (w 0x162c2c481c90432 0x34e06785490cd6 0x15a401f810d07d5 0xbcc2a481f10342) (w 0x23b206cc0cf0cbe 0x15243358219161a 0x2e8c22341a185e6 0xfac44985630c22))) (q (q (w 0x6841f684430f12 0x33c32f85490cd6 0x6862a48e2d01a6 0x18445d184e11139) (w 0x71c44c88850aca 0x197c2a480d30342 0x68632f8cbc81a7 0x866335841b0f99)) (q (w 0x4c1bb86030bed 0x30141ff83150aca 0x197c2a483eb007e 0x1e1c309842c807f) (w 0xfc2b4856303ea 0x85c06c82650d26 0x19ac2c78589039a 0x864067865f05e6)))) (q (q (q (w 0x34c208854901a6 0x7c41c48314807f 0x23dc53240cf8cbe 0x20a2069c65f1686) (w 0x168c01f40d98366 0x7360b78818807f 0x23e210bc16f1159 0x1d84468430f96f6)) (q (w 0x12a427d8d408687 0xf9c1f482b8868f 0x18043d4872d04a6 0x13ac147845504d6) (w 0x1cf463a8bdd08e2 0x1f5435c86b70792 0x27bc377896d0eb6 0xd7434186970e72))) (q (q (w 0x11c42758a5c8573 0xf2435c86b7051e 0x1eec4b687c50ebe 0x31d422a869717ba) (w 0x25841ae873d0d06 0xbe449d43898f7a 0xfa615e8c7c87cf 0xfac3c385a90865)) (q (w 0x125421b441587da 0xdfc44f8ab4888f 0x29222c7c6c51c22 0xc8a308c62d1ac2) (w 0x184e1d7867119ae 0x1a6c64b845514b5 0x1a74275868301ea 0x25843e2875f0d06))))) (q (q (q (q (w 0x19c43dd896d0f7a 0x1cb65fd8aa908e2 0x1a6a3e6cc991541 0x227e1b083c904d6) (w 0xe841b18ab70791 0x46608c893c91db 0x273a4eec66515a9 0x14b429b49cf825a)) (q (w 0x27ee1da89fa8a6f 0x384229fc5110a7d 0x12b44c24a5b8da2 0x29962578cda930b) (w 0x34a550c66d1821 0x37ac4e840d3876a 0x2ad620b8c4493a3 0x2c6255bc669199d))) (q (q (w 0x17343d64b0d8252 0x9a617482688f5b 0x26f258ccc1b1b9d 0x1b441b749bd8d8a) (w 0x2e8e2268bac86df 0xb3222bc45f08ad 0x166406442cd8396 0x2c2e3318b0a8193)) (q (w 0x2e25d6c1bf1869 0x2e606280bd053e 0xa7e46d8d6d11dd 0x2f9e42f859710b9) (w 0x30464a08597126d 0x187a5d3c5cb174d 0xa6c3b5461f87f2 0x58a3b5c6210b16)))) (q (q (q (w 0x13bc4e3416385f6 0x30d63688c1b8552 0xaea622c43b0a29 0xb3c66642bb86c2) (w 0x289448645e98bd2 0x31f62468484944b 0xd9c522826f14d1 0x1ef44b087c50dde)) (q (w 0x2c141fc8ba2992f 0x32f62b785d7072a 0x1e2a5b5c25516d5 0xec61f683ef0762) (w 0x1a72667c6651ba9 0x1bc2342c68509d6 0x378266bc497091a 0x2d0c1964cdb8d96))) (q (q (w 0x2dfe5bf88fa9a47 0x25e25f6cbed0459 0x168c4ce497986d2 0x18ca4cec6690a92) (w 0x8bc16380270046 0xba4101802d14d2 0x336a011c1d70a8a 0x2ebc310402789f2)) (q (w 0x1d642ca85db12da 0x1a0c1e589151516 0xe84613844a975f 0x107c3b54cdb836e) (w 0x1524334858903d6 0x197c2cf88b5198a 0x16262d98af6883f 0x16022d9c1b91a31))))))))) (q (q (q (q (q (q (q (q (w 0xbbc316831b113e 0xe4c597431b85e2 0x378c49e43938a52 0xaac30545818a22) (w 0x4dc20c81a9090a 0x123c293853a826f 0x182e0b789208833 0x124c29c476b9a62)) (q (w 0xe9c4c58c8a9a33 0xd341c288f3036a 0x145c294885f1406 0x1fec28886811a32) (w 0x23268cc60b0b02 0x24542ca856b0e2e 0xde447981b5074e 0x217c501834d070a))) (q (q (w 0x16043fd888d0a52 0x1dac49f85130c16 0xde6288853d1a32 0x22cc1bc89d31681) (w 0x24f21bcc60b0a22 0xc8a1bcc3790d8a 0x141d0831f0636 0x2e04132431b8632)) (q (w 0x144e09d8d8a870b 0xbe632782f90709 0x2bda1c2cba512a1 0x30fc3a0456b8b7e) (w 0x6bc1748a868b03 0x17ec225471786b6 0x11e46d9476b8b16 0x150c0a681c309a6)))) (q (q (q (w 0x339424f80850a82 0x3114298447999aa 0x30fe03f8ce29703 0x3116216845d02cd) (w 0x27bc63280e904d1 0x1d2c3cf87270e8e 0xd6056803481d3 0x299a134c8cd1b0d)) (q (w 0x142427b47279842 0x2040f2415f82be 0xe14270895283cb 0x40407c878289ef) (w 0x338e0f6824c919b 0x1a8a12ec25d0db9 0x16a420e46a380fe 0x29a41b289c88dbb))) (q (q (w 0xfe424a842c86cb 0x40407c8e089a33 0xbcc5154d4185e6 0x13dc6b9892a9457) (w 0x53c4e286a29aa3 0x354446684f71256 0x23361c289528d47 0xe7c3388a070c35)) (q (w 0x165c2a28cee940f 0x70e2da81c299df 0x354614384670bf1 0x2c441b68157068d) (w 0x218c22785df0bfe 0x1a1c53c869d1346 0x356c4a484f90a2e 0xf1446088cb0d06))))) (q (q (q (q (w 0x1eec4b687bd12c2 0x234c59788510da2 0x12742d488c9144e 0xe0c33783430da2) (w 0x177c1368a44868f 0x234a136c9610f1e 0x1843c3436d944e 0xe0e0a68ac91b2a)) (q (w 0x23061a982ef1a2d 0x1622165c2d50595 0x140c47645898cae 0x37e06f873091db) (w 0x268e1fe8081086d 0x3102625c0811895 0x21466f4c4180ca 0x80c62f4cdf8826))) (q (q (w 0xefa62fc5450b32 0x261e1b082b7130e 0xbe239dc0950e75 0x389c4bd42f98c7a) (w 0x345e2938d9892f7 0xe9c4284d61882e 0x35d628b852912b2 0xbec28b8b37065d)) (q (w 0x2c3459d87b318c6 0x203c096866b10e2 0x32f44674b3792f6 0x362e251853a9b0b) (w 0x389c4688d850ec1 0x366e27c80f49b0b 0x1eec4b68b370685 0x234c6c28e310ce2)))) (q (q (q (w 0x88471388d1144e 0x361607b87b2966f 0x1ecc03e8d970295 0x8e43f382cd0836) (w 0x20543358871025a 0x203c59b88a30426 0xb36713834312f6 0x106e71387d711a1)) (q (w 0x13e407a8cdf1671 0x1d7c30d87ed0a76 0x228c2cd86710f8a 0xe9c71388d110e2) (w 0x2e5c37c8b728f67 0xb3446488710f66 0x32646948c5b1b32 0xdb4336812d09b2))) (q (q (w 0xdb671388d10fae 0x35a41408b7303ed 0x1ece2da8dfd07f2 0x234c3d981911551) (w 0x1a1c1d3841b144e 0x2344166836d0a2e 0x233c71383431c4e 0x3264438872686db)) (q (w 0x234c27c8ca50df6 0x252469486c50a76 0x214409288d11932 0xd0c33688cf06da) (w 0x389c1a185291c4e 0x228a1a1c36d10a2 0x23441a1859b0f2a 0x214416688c91c4e)))))) (q (q (q (q (q (w 0x389c46887d706da 0x27ec17c832e8687 0xdb60408ce285f3 0xdb417c8d370ec1) (w 0xb642ca85e91686 0x6441a188bf0da2 0xb34464859b1146 0x6464388e2711a2)) (q (w 0x6443368d651189 0xd1c2da88c68323 0xd342ed8a9c85f3 0x20c4281869d0d32) (w 0x21c40e282d906e2 0x234c34186d1059a 0x25841a188bf011e 0xbe43dd896d0f7a))) (q (q (w 0x23441a188bf0ce2 0x64646781911c4e 0x235a0e2c28716a9 0x20c40c888bd1672) (w 0x7145108620850f 0x16540a380371866 0x231407a86fb024e 0xb6c16184e10a06)) (q (w 0x1fb42518c390106 0xa1c0d781b910a2 0x20c471388d11672 0xb0e3798924850f) (w 0x1424343872713c9 0x234c14388710a1e 0x30fc6c242cd8586 0x14ec2698413028e)))) (q (q (q (w 0xb3424e89e50112 0x1d8416188d3050e 0xa1e45f8e2711a2 0x42468e80210635) (w 0x1d7c0c888bd1196 0x1ef44b087c50e9e 0x23242cd8bea859b 0xb3426b84030822)) (q (w 0x23443dd896d1aea 0x234c0c888bd1c4e 0x32f446442cd944e 0xb34338859b1c62) (w 0x389c46884e1118a 0xa1e45f82871146 0x166c5f58c310645 0x1f143a783a10406))) (q (q (w 0xbe64708d02859b 0x87a143c2870835 0x175c6bd431b80aa 0xebc1a1caa90b2a) (w 0x1164231845d10a2 0x356c59886870a52 0x64445e84e1118a 0x234c36889490a2e)) (q (w 0xa1c71388d10586 0x11345334191919e 0xb0e3fa8920850f 0x2fb21a3c6c51425) (w 0xdc60fe874f0e52 0x351220dc4f50dfd 0x642226c0f106d2 0x11b42be445991ee))))) (q (q (q (q (w 0x141c2868c2288db 0x17a61bf819089eb 0xdca228c4511531 0x18461d082030c22) (w 0x62343c4e7104d 0x682379c9851302 0xbe23b0c5490b3e 0x286a17cc6690822)) (q (w 0x11c460e47958d8a 0x1f544ac86b718ea 0x1f5e39c86ef12da 0x1e1a3f3cae51799) (w 0xbc40e943418682 0x1fb663c886483a7 0x24f40118cf90479 0x16542d68933116e))) (q (q (w 0x31e433e8ce51326 0x205603a8cb4901f 0x31e447286cf101d 0x20c608e8786901f) (w 0x370c65d4851902a 0x196407c82f715a2 0x2a4c3a480a290e3 0x1ffc101893316ca)) (q (w 0x1b3c23c88b719ca 0x147428184a710f6 0x35cc65c892701ba 0x5040df88710f0e) (w 0x196458a893d1286 0x4240c88c8f18f2 0x24c23a4c683075e 0xf7c1ec82611276)))) (q (q (q (w 0x21ec3678ce50cf2 0x1d2442242618cb2 0x64463c834d06fa 0x64463c88e504c2) (w 0xdfc36185f484c3 0x9843f6437f98d6 0x1d440a814d04c3 0x203c0c8837f12a2)) (q (w 0x214413043d998f2 0xf643c380f90292 0x6441bf8951191e 0x872130cc79101e) (w 0xcbc19883b5196e 0x10ac59d878705f6 0x9846958c790cce 0x1c841cb80a286ff))) (q (q (w 0x18f41858715131a 0x391c66a87ff03ae 0x21ec3678479116e 0x37425385031526) (w 0x1fc422814f06d2 0x249c3c3851d1592 0x494096811f0fda 0x5040df837f0212)) (q (w 0x24cc33383191286 0x36744a88683141a 0xdfe1308d2b18f2 0x273465d80f90f0d) (w 0x64432c82f3191e 0x9845068d2b06fe 0x13dc495426198f2 0xf66271892686ff))))))) (q (q (q (q (q (q (w 0x31e4411819115fe 0x138c411447984c2 0x311a33cc2610beb 0x108c33e46c38a12) (w 0x199458185230a82 0x8145ba44238d9e 0x5540a981571622 0x1e4c376855d02e6)) (q (w 0x1ce439f87411422 0xda463781ab0f22 0xe4c4a888650d06 0x108c623844f164e) (w 0x244c4a185450b32 0xca449981d716c6 0x1b3c43d88b70cca 0x19da102c4f901ca))) (q (q (w 0x2d8c29e85430a46 0x211428786c28847 0x32dc49e8423040a 0x1b3c33c892716c6) (w 0x816130882308f2 0xec19d806b057d 0x8c11785cb04d6 0x1e5c11e802d01d2)) (q (w 0x80c17481d70b32 0xba40748a4e8047 0xee63c8204805b 0x87a074c1b10285) (w 0x138c45641b18546 0x8f66ab8786840b 0xa620afc52502bd 0xa442ff8207051a)))) (q (q (q (w 0x139c4a7428d875a 0x25a214cc03b0523 0xafe08481271576 0x211422683691471) (w 0x28e219dc4f90a12 0x11341d6c3690a06 0x10941c188450847 0x2544291833b0a76)) (q (w 0x1a0c211433b912a 0x219408c8af0884b 0xe0c28b85290112 0x299c21288451842) (w 0x10444a886830676 0x249a19dc899112a 0xcee19d867989c2 0x10943c38ac91089))) (q (q (w 0x2d6c4a8812b0242 0x208c2708927112a 0x121c68a86708d87 0x257c04c80130f76) (w 0x4ac09082bf0f0e 0x29cc21642bf8df6 0x124c578859511d6 0x137426b8c470a2e)) (q (w 0x1a0c2118845057e 0x225437d886512a2 0xcec36184e1124e 0xec4a782991046) (w 0x27146b987868533 0x64433c82bf991e 0x1b0e27388228677 0x1b0a38ac033085d))))) (q (q (q (q (w 0xec4a782990676 0xcee207842c8533 0xbec6a684af0f8d 0x35cc2158b3b0f0e) (w 0x4cc3c34749825a 0x82c49747918276 0x19e63a486788fdb 0x239433c82911045)) (q (w 0xa4601d894f0532 0xdb462581e50bf1 0x23c16c85c3199a 0x1ff20f2c49d0da2) (w 0x19b4606832b04ba 0xcdc68d425d9686 0xcde5b08a448533 0x31621b6c4630bf1))) (q (q (w 0x274a33cc5a90822 0x183c21d84450a2a 0x4436889448ffb 0xa143fe8622901f) (w 0x23c5a183b507a2 0x2eda1dac49d0da2 0x1b441ee43d18592 0x19b436883b507a2)) (q (w 0x44336829914c6 0x1b440f2849d0cf2 0x7941da880e83cb 0x127433c801114c6) (w 0xa66273880483cb 0x20621dac2d31995 0x1b746e243d189c2 0x10ec006807f1b0e)))) (q (q (q (w 0x139c1e843fb87f6 0x7960f283fb0dbb 0x13be2a084ef0a85 0x30d42a18a630a29) (w 0x23c008849d0da2 0x271a0f2c29103ca 0x23c5318c1b0a2a 0x138441d47fd8da2)) (q (w 0x1ff660587fc901f 0x21c602a80530655 0x10b23fec7fd0521 0x4ec099897f07da) (w 0x741f5842c9147 0x228c64c8a670032 0x275245ec66d1722 0x22fe00d8017145a))) (q (q (w 0x4cc5838c9914cd 0x137400c48c58cda 0x231e336813b130a 0xf6c0c8834d0751) (w 0xe5c1b584f90f7a 0x2aa416e84530ce2 0x1db428b85c70116 0x277c3c1877107da)) (q (w 0x170c2da85a90762 0x22f446283eb0b2a 0x19b424e86d1011e 0x2622045c8c70632) (w 0x22fc045436b8a46 0x794148803b0ffa 0xf6e2d48bb88117 0x332c2f785a913d9)))))) (q (q (q (q (q (w 0x298c12e825505a6 0x10ec24e86d1011e 0x4cc21e4453917e 0x114e45f84530276) (w 0x1b722f7c4e11241 0x47c36e47fd8252 0x1ff660587fd087a 0x27dc4fd860f1a91)) (q (w 0x22fe21d86d105b2 0x10fc21d85310551 0xb4c3e0821c9193 0x38e41ee832b087a) (w 0xedc45f86d11a56 0x1ff460588c90dba 0xa440f2808b08a6 0x79641581908117))) (q (q (w 0x2914169c26f0615 0x1a8c413445386ce 0x137e53384de8f83 0x22ca3fec4e1123d) (w 0xffc009482b8d82 0x22fe3168c7487ff 0x23ba366c6830d99 0x2c3c2c548c989c6)) (q (w 0x304c31c892f1202 0x162e10985af0cc6 0x33aa465c6cf1c31 0x138c46d48cf8caa) (w 0x162e2c588e491a3 0x642469c4990a85 0x49452148f795aa 0x24961b087329203)))) (q (q (q (w 0x64249dcd3d0321 0x22fc182486f90de 0x25161d38e4e917f 0x14a409c87cd0a75) (w 0x25262948df88f9b 0xe0a4bdc16f1075 0x265442287ff010a 0x2dec726498196fa)) (q (w 0x2ba404280dd072e 0x26044328db1123a 0x2c5431c863d1616 0xd742d6893303ae) (w 0xe140c88cb711f2 0x228a4c0c5f51926 0x193424989a118b2 0x2c145c88b0b1746))) (q (q (w 0x16b44c089270822 0x34f445b88990ade 0x162e472858b0b42 0x5ea1a0c7910681) (w 0x26ec569498198e6 0x169c2c5498581da 0x143c28480128b17 0x9a624e8268931b)) (q (w 0x1f5439e84f90a85 0x26ee1ae849d0dde 0x150a171c1b305c5 0x26824f2c4ef1c2a) (w 0x196467549ed9146 0x27ee288854293ef 0x5221ccc3991181 0x25b43b548319062))))) (q (q (q (q (w 0x1cf452387cb03f6 0xc1425c876b8d06 0x1b2c57c89bb0c72 0x198c409882306ba) (w 0x27dc0c882e90b5e 0xe0c42248c18b16 0xd743b58b0b0a06 0x168447c85f30c72)) (q (w 0xba446085a719d6 0x162c33189f70322 0xe122d0c8cb0b5e 0x2eb22d0c5a1119e) (w 0xba418f831d0092 0x1dae09587868b5f 0x1418f81d30645 0x1b2c47c41d38632))) (q (q (w 0x162c1d088c199aa 0x242c0c848cb996e 0x97e174825e919f 0x93c15888ab0bc1) (w 0x11c439a8a5d0f4a 0x26c435b84eb08aa 0x13ae5d88190849f 0x1cf45ee824f18e9)) (q (w 0x1a0c12f87d50fbe 0xd741748319000a 0xe142c5856f049f 0x22da2f0c8cb0eaa) (w 0x16862d085e10b4e 0x24ea2d3c76b18c5 0x168665b88c10b42 0x169e2d3812118c5)))) (q (q (q (w 0x93a2f0c1270ead 0x2d2c5bc424f8742 0x93e34b824e8eaf 0x1dae4c68df507d9) (w 0x2a8a3d2c80918b1 0x20262498487153e 0x2972455cbf31175 0x2a2c342844b08aa)) (q (w 0x25b4555896117ba 0xf2c51e87590eb6 0xe843418319000a 0x230645588a68d0b) (w 0x232e47783631075 0x30c05e8279013d 0x50c5558702813f 0x2cd43f98c4684f3))) (q (q (w 0x126429d490b91a6 0x238462a84d693ef 0x284e1ad8cb291c3 0x241a50dc34f150d) (w 0x1682513c6831b82 0x3b44f44a2d9192 0xe141d0835d0b42 0x27a62c5893b0eaa)) (q (w 0x249c4ae86cb1375 0xd742d0858b13d2 0x28b43aa83851276 0x2ad46f788928b43) (w 0x2c5431c863b1512 0xc6433185a10822 0x162e65b85ad0b16 0x1f5c3ad87d5113d)))))))) (q (q (q (q (q (q (q (w 0x140427d89ef0dde 0xd7418c800512ba 0x1c8a2d0c3a10d06 0xda45b445ad8c96) (w 0x1e1c64387a48c73 0x4bc09a81390a4a 0xe5c1d38abf10ca 0x272c56a819112de)) (q (w 0x162c47288f90cce 0xe1443d85c50a2e 0x11cc6d9464b908a 0x22464788eb0856) (w 0x333c4ec85c50b16 0x1cf40b883048cc7 0x5c61b182e90056 0x355429a86631045))) (q (q (w 0x25840b881911326 0x1f7c3ed875f0dde 0x21141d089b106c6 0x21ec325894311f2) (w 0x35da0b8c3850a2e 0x1ffc623849f010e 0xabc0dd852b0a4a 0x357c1e483cb10ca)) (q (w 0xe0c29a88ea8c97 0x171441185f31326 0x64466783d88a6b 0x1f7c3af864b06ba) (w 0x17ce28b83a11362 0xb8c432852907b1 0x2b540c8835d01da 0x14d42f988e50cce)))) (q (q (q (w 0x145c01d88f90b8a 0x247a0b8c171070a 0x64229ac85d0a52 0x260c0b845f39b26) (w 0x192e1508a2082e3 0xa8412a85f91999 0x12740b3890d1442 0x5c66f7817084ab)) (q (w 0x277a331cdef11f1 0x1d246b98e0d007a 0x2b442e2858b0cca 0x2362391c0891b2a) (w 0x17cc564874f154a 0x2df457388450fbe 0x260c1c280890b8a 0x5c439189270856))) (q (q (w 0xf470645f39bde 0x21940928b4d10a2 0x224568842b0be6 0xf62e2858b1bde) (w 0xf4215cdef1045 0x1714719887b0cc6 0xcbc09c83d8807b 0xf2c1cb83a111ca)) (q (w 0x2f94432863d0c6a 0x10dc01a84728be7 0x57c24f8087188e 0x6ec42287ff1842) (w 0x18dc43285f3036e 0x1d6c5f286570c76 0x1e8201ac5c506ba 0x4e42be886510c2))))) (q (q (q (q (w 0x249c26a84d90806 0x13ec2808b1109c6 0x15543178913127a 0x174c39e869b11ca) (w 0x257418586b1060a 0x162c01a89ef12c2 0x18d41ae868301da 0x195c6f789330c76)) (q (w 0x4c426c4035870a 0x168451c4473895e 0x3b44a188e51a8a 0x13622bec35d0d06) (w 0x1294332895f0be2 0x351468589270e72 0x23942a282e909c6 0x1a0c076858b127a))) (q (q (w 0x5c401e857d06ba 0x26ec4ae88d08afb 0x27342be86cb15ee 0x5c41c2835d006a) (w 0x25ea01ac03d0b8a 0x2d441d08a131bf2 0x1b044e686750cca 0x17140b880350caa)) (q (w 0x28e44bc4035807a 0x25a20b8c50306d2 0x21ec47c457d8212 0xf6201ac0351bde) (w 0xd40c88ccf1bde 0x1b046fc4035807a 0x16861d0887e807b 0x234a2e9c1b71811)))) (q (q (q (w 0x9ec0f945f18a1e 0x9ee1be819083e7 0x22da02ec05d0839 0x774319437d98f2) (w 0x82406f41dd87ee 0x138445640df840e 0x10761be82079172 0x22ec231845d0685)) (q (w 0x150c5968517170a 0x213c1d7854109de 0x1074368849d165e 0xdf445c808b114a) (w 0x17ce27388b88687 0x10743688b310685 0x107633c89ec8687 0x2382319c5a91501))) (q (q (w 0x11fc33484110b2a 0x2d7408c8bff0c12 0x18de1a1837d1172 0x1e4426f84af0ed9) (w 0x18dc10c8c5910da 0x11fc23b843b088a 0x19a45ff85490c12 0x16545ae81190822)) (q (w 0xdf61be88b90686 0x19c226fcb050f49 0x6e451e4637811a 0x13e43b5882f1182) (w 0x198e34b88a710da 0x229c41788c111ad 0x19d60908ce90d2e 0x19d40da8adf109d)))))) (q (q (q (q (q (w 0x48426e88a70cc6 0x19d60428d948cc7 0x22ec37f864b068d 0x19d43f5849d0cc6) (w 0xd0c6b48a7f0eda 0x34645ad8b848c97 0x1db409084dd0c96 0x20344568a7f1ad2)) (q (w 0x165408c84e709c2 0x46645c86370ce2 0x18de45c84e71019 0x2cc45c2850d1c25) (w 0x198e2938cae8c97 0x64233ac4970f29 0x2e840c840ff81fe 0xbde17b81908d37))) (q (q (w 0x2ee0d386af0175 0x6420d3c35d1479 0xe1c0c846b18f6e 0x78e0f18190870f) (w 0x642189c3130321 0xccc0c841ef83de 0xc4618881908667 0x6421bdc37b0321)) (q (w 0xc340c84315862a 0x1c8e4b98190861b 0x6423aac9570321 0xbfc08341038206) (w 0x3ee07d8190820f 0x64207cc0f90321 0x19640c841018202 0x197632e81908cb3)))) (q (q (q (w 0x642330c2ff0cc1 0x7a40c8465f8cbe 0xbce179819083d3 0x64217ac2f50321) (w 0xddc0c8437586ea 0x7ae0f5819086ef 0x6420f8c1f10321 0xbfc0fb41f583ea)) (q (w 0xe4617f839083ef 0x6421c5c38b0321 0x27e40c8479592fa 0x1ede54d81908f43) (w 0x6423ebcb9f0321 0x238c0c846e78dce 0x21865c481908fd7 0x64243dcb470321))) (q (q (w 0x2a9c0c847b98f72 0x224e4a6819090ff 0x642202c4050321 0x2c740c848d196e2) (w 0x23665b6819091a7 0x642470cb4f0321 0x2f040c848e39786 0x24365cd819091d7)) (q (w 0x64241cc8390321 0x323c0c8493b971e 0x255e67d8190929b 0x6424b7cd630321) (w 0x328c0c8497399a2 0x16462c8819092f3 0x64214bc2970321 0x26940c8497d938a))))) (q (q (q (q (w 0x1d0e17f87429307 0x642498c9310321 0x1d9c0c849939952 0xe6e1cd81908ecf) (w 0x6424d2cb190321 0xbfc54749bb96ee 0x1ab63568190938b 0x310a4e5c9e70321)) (q (w 0x36e40c849cd85fe 0x279e646819093b3 0x642159c2b30321 0x2cfc0c849e99be2) (w 0x275e4eb819093f3 0x6423cdc79b0321 0x38b40c84a1397b2 0xf1e1e381909443))) (q (q (w 0x6423bdc77b0321 0xdbc0c844298852 0x1926324819086df 0x642516cb870321) (w 0xbfc3c249dd93ba 0x297657f81908f0b 0x2e9a069c0d30321 0x6840c84a7385fe)) (q (w 0x33e06781908343 0x1eca01fc03f0321 0x107c0c842ff85fe 0x1ece5158190883f) (w 0x642351c6a30321 0x35040c84a2b95de 0xafe15f81909503 0x6423e0c7c10321)))) (q (q (q (w 0x26fc0c8458f8b1e 0x6463b08190937f 0x26fa24dc49b0189 0x1d860a4814d00ea) (w 0x34ac4e78ce90f11 0x1d43c44a879592 0x2b240a4814d01ee 0x2a3e2cd8aa89513)) (q (w 0x37d43be8921075e 0x1b444e3851706fe 0x22b449382a91322 0x236c3c480f715a2) (w 0x2b245448975150e 0x10d2543c4e71032 0x127436889c70386 0x14c03089270387))) (q (q (w 0x139c40c8a89150e 0x2a1e3a18cb880c3 0x1ff43be8e231241 0x271c442841b09ea) (w 0x206452d83430da2 0x106e04588db09ce 0x2a1c20d842506fd 0x2064030880f01e2)) (q (w 0x249c04588db09ce 0xdbc2c78b808837 0x1b444e38c1b0836 0x221403089270552) (w 0x1482030c4e71032 0x1adc4ac841b88e2 0xfe4234458f8d06 0x3741824469812e))))))) (q (q (q (q (q (w 0x2c6c11d821c8efb 0x24a211dc14d0662 0x156252dc0610076 0x19da2acc0190026) (w 0xdd418a4677890e 0x23ac11e4a8785ea 0xa6c15280c2847b 0x380c2a14a898fd6)) (q (w 0x2a4e5b18ddd166a 0x22fa492c3531249 0x2a1245fc9ef12c2 0xe841748a8b0aaa) (w 0x2092542c35d0d06 0x1eba54cc86705c6 0x136a54dc0090762 0x1bcc09e8c99050e))) (q (q (w 0x1ba43de413d96be 0x1a0c67e42878ce2 0x23e254ec2ef0de7 0x32640094a9f8522) (w 0xff40198dfd1c0a 0x14345334aa39102 0x1b445974aa58a0e 0x13fc5384aa7893a)) (q (w 0xc743178bcc94e3 0x1eec3a78ab59422 0x19642b54abb8f8a 0x194417b813c957f) (w 0x3544b1413d8c8a 0x184e101861295ab 0x311a27bc16f09ed 0xece5b18b270766)))) (q (q (q (w 0x23c2572c60917fd 0x139c47d4ae9997a 0x100c2bd8a9695df 0x299c4e08bd08af7) (w 0xbcc3e349c190f2 0x2a5e1018aba8f8f 0x60a55dc80f108d 0x45419049819302)) (q (w 0x14544ff42018402 0x150a190c43b088a 0x158a222cb311c3a 0x158e1fc85e70b6a) (w 0x2b6e2da8adb086d 0x249a57cca5b11dd 0x151c4934aff974a 0x2c2e57f89289607))) (q (q (w 0x2c3e4aa89b91599 0x2c5610183a106e5 0x273a22bc4570801 0x3fc1884b199326) (w 0x16e441c4b1d8716 0x191433e8659029e 0x1bfc4934645919e 0x6bc49587e9055e)) (q (w 0x3fc2cd883b1196 0xbcc01f83111242 0xd3458583c50cbe 0x30c02c8788919f) (w 0x3fc4eb8bd5028a 0x21437f892b1196 0xaf449387f70942 0xd341e2865f055e))))) (q (q (q (q (w 0x2cde17b8310965b 0x35a43fa89bf0f12 0x19c42cd89271242 0x197c1e6875d140a) (w 0x3fc0a74b399616 0x1fdc41d8085167f 0x236a5a3c1b5035e 0xd344678b39073e)) (q (w 0x232c49548cf968e 0x1644500877b01fe 0x233a3bdc34d12ae 0xf143bd88ad165a) (w 0x216c40a89be8ef7 0x35fc3c448cb8ef6 0xc440fa82f712ea 0xd3432f88cb061a))) (q (q (w 0x16dc493477b8ef6 0x532465c2af049a 0x1644500810112ea 0x280446548cf830a) (w 0xa7a465c1eb0b22 0x288214fc3c50ebe 0xa7c3e286710b2a 0x6143bd8b0b12ea)) (q (w 0x7ac467897911c2 0x1644500814d1196 0x26fc4f18926853f 0x164450081eb0296) (w 0x26fc4bc813e9197 0x16541cf8b28827f 0x90c12488db055e 0x232c09f805f0252)))) (w 0x1644500829f10b6 0x4fe3bd8b0b03d6 0x28242cd82c3124d 0x2439616))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,9445602257236074447005),(4,12886237208),(5,421964425521710937570674693505602948218884),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,31133566385640206856691737),(19,136905372082269),(21,37782842865465004040388637),(22,31133566376633007601950745),(26,2039977),(28,125355601207437),(29,2040001),(30,139104932839581),(31,127008962437172),(33,51178016225478991900676069276831260692),(38,886463599641382996314285588558),(39,130868802688602808906743815),(46,69521425946093487897436314),(48,117660697174102),(54,139104865665144),(69,12953510009),(70,1035953269896061033),(71,16980123831),(76,923324795566891141),(79,62871669594184056575164548),(80,8486258962214796730392),(81,38365811920806453636391324482660539411576364630033),(90,7600914342913118437519),(91,10939588632),(92,62871743390167550533894278),(93,4503162922312883160502189606142088),(100,1072164276793168497290850508841),(102,126033542186047456325828627),(103,9335083923479846879284),(105,8449478085502699847732),(107,36573843258872979710517265),(108,5829873724570430832665),(111,2150190453584585946951140925186069),(113,1787965339506745350),(116,84625951183758698876117000),(122,563016480854868028),(124,84122639949876),(125,86321663205428),(127,86321931657268),(128,84122639835188),(129,86321663090740),(130,824244503850426503),(131,702643465285042229),(133,14647012049144898576388),(134,1044962122311065735),(140,13873068562592282632232),(155,4868347824397788202099940827185287),(158,64987289895621940714078260),(159,69218899140593523377053748),(174,4989982851225372839188888946917520),(175,1126020317460029597),(177,8080498149338322731155),(179,1044960471835836614),(180,1085498367919267985),(183,2072663),(184,4612235486722340921369),(188,67103315804720627518144646),(195,563016481123401820),(197,3991983132392807325053001755931206494487461892),(200,1085494519158644788),(203,48060594305461619596001413),(206,122607224676495),(208,8892375604550803234868),(211,4612100385330925314080),(216,1035932929870848134),(222,96767560523909),(223,548888),(224,216060880781411),(225,1085476374800703624),(226,130302598029444),(229,135252212474006),(230,139102583455768),(232,51509734935509093791522631834990166022),(233,767554863178799545422083964932),(238,31435797993665151767838725),(239,7221260807318735326679160785797124),(240,10773348923201055662084),(241,95119098552372),(242,633901773896662832674883518516),(244,92919806599220),(245,125905424130100),(247,95118292983860),(248,125905692565556),(249,8560320682279919001733),(250,125905155432500),(251,774711505958502453),(252,1026915284316102788),(256,11437229051169969790983),(258,117659018788889),(259,136353804517416),(267,139102583586856),(268,8560329705974398378119),(269,819750800968704134),(270,1035923583082487942),(271,1035927981531652230),(274,15237573608719084118071),(276,93089501958333012635713545),(283,13208422760010325221414),(284,1040449722295509145),(285,609136927743726177906211365014),(286,8855405516722181013556),(288,1441255788969967664),(289,11843773549763489349673),(295,4612145421327199019049),(297,1769972931565568044),(298,77380550699844485777227980),(300,9445872513900546457788),(302,5192920845301511531941116196913302),(303,130868618329269356340879401),(304,16711688345),(305,11437445232199360487465),(306,102266259734690),(308,1153054011328880776),(310,15385147564608570802221),(312,7181353014),(316,232752374459506206446622769160),(317,106115556941876),(318,77380587552798587014054061),(319,7674638263316420632718),(320,8892375605099149762725),(323,37783396443447942229434388),(325,1121530463808577705),(326,1052357243690878499665100554287),(328,1966273),(330,1441187618577842208),(331,1153060607525888052),(332,85772108505116),(340,16175055041),(342,131402243891334),(345,1085473625350619188),(346,1441187618040832017),(348,11400650843585379811381),(349,11806479192864682352657),(351,131955824992308),(355,93393320049403090404974596),(357,1085469776657268881),(358,933473892936810283072366239785),(360,9445602263833748193425),(361,11363685274753373151252),(367,63475357754257671850197139),(369,28412155107918484628250644),(370,11437445226701668032543),(374,51177427936563469212387987541813526534),(377,12282388532),(378,12550823988),(379,12013690932),(380,1071984270166966487),(382,7748474768760792842387),(383,8892366597350139043893),(390,103365100077108),(391,1080969473349263401),(392,1098981675118002228),(393,1098976176620339252),(394,9002857882567748780084),(395,125358017388685),(397,1035927981531652233),(400,140754401484956),(403,9076766462650871070879),(404,140754200477925),(405,104465886920854),(409,1107989974219931700),(411,563016481123401788),(412,210013029638203),(413,1044949476652384391),(414,130870721258093759498174490),(416,72544072541029185182908548),(417,132504104534056),(419,9335137999664684245200),(420,1387144422915194909),(421,76171403532808471092543643),(434,6247244621162348395399592877989894),(437,1153054010523738327),(438,1135037413527888044),(439,1085473623941308468),(440,130870057143776410199203876),(441,36876296250373396186456102),(442,103916399468596),(443,139100906020916),(444,139103657238630),(445,106115557072948),(446,968380034031886376),(447,16913186940),(448,69521019978091384634785926),(449,1080973322513227912),(450,16913473660),(451,103915459944500),(452,113945870644100677342052405),(453,139100905775156),(454,1139514621251829917),(455,8486529178192438960152),(456,9298023808194401632309),(457,140751918440607),(458,1085494519158989007),(460,4611978784842451255318),(461,1139548160852729908),(462,14905446628856175190060),(465,1116972980930379801),(468,126035128835757662777286697),(470,1391681012521934877),(472,64985740238497216365363254),(473,1153060608935706839),(474,9445818460806594437293),(476,13208364209916567396422),(479,14020088513049668362285),(481,105015575683230),(483,76471310283577087125323800),(488,117657945710616),(489,4464580475936307404829),(492,16107880473),(493,132506654629974),(496,9445872508951535780027),(497,118209782161544),(498,1117015316825890936),(499,860288146155643045),(500,11806479192864413949969),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(509,1085485171699032197),(511,1031444175261311109),(512,125358017388676),(514,74357940782199408342237236),(515,74960115971417532077940758),(516,1468220762757849094),(522,8523125425466923597956),(524,120960709157009),(525,274854728760860953956114251806),(526,596757225156455092429889396898),(527,596759038729724023150615117876),(529,563017027322028061),(530,68723168157725),(532,77380587593326032367927348),(533,136900540301336),(540,15053020595190753755202),(542,923326993851793540),(544,995408780232728640),(545,932334193106534532),(546,77380587624862777383452792),(547,1085495067304034440),(548,986377388634980484),(549,1720442135247331383),(550,1387177408398270493),(552,1711436586065436741),(553,14020912673427523215380),(555,596757225119620143928652972164),(556,869298643609600052),(564,71335072956955161271705745),(566,108202919607636519910367311),(567,4501428928088258306096),(569,1108007568553533587),(570,1724926489730007071),(572,16711688244),(573,9335151512112632447172),(577,999917328870596761),(581,932341890560434312),(584,8892371093253319286929),(589,8892253978218370007176),(600,1067480670338154694),(612,1744450650623841049373604325670916),(619,122060220711062),(622,14430101654),(623,1044962121572991109),(629,1098981675117879348),(630,126035018123768025208995866),(631,17181663440),(633,1004404982089474194),(634,1139532216122589270),(635,1015895),(645,9150301217023262228600),(649,7932955736241568268423),(656,262472003637517751443241058334),(666,1026943317298561054),(667,1121516718168203417),(671,1139543211775336593),(675,16712081637),(677,15436906723),(684,981897982155931678),(686,13134550210374361489413),(688,1049447026616762533),(689,1099010815599329485),(691,1062977070777794724),(693,136905574195415),(694,67102467358088673296040078),(701,767589927672524290240012599351),(702,1396198901773951029),(703,4523509699961951955948041107472439),(704,11400231966485950660616),(706,13208765033582005379110),(707,544994385696464934),(708,136905372770519),(709,2040039),(710,1071984270166769830),(711,7748189985644614468088869446729758),(713,8781690632659889864870),(720,4611978782643293782038),(723,72544072572557129944342660),(726,89766727071536027625922580),(727,767548818549701477223274577941),(729,11806208975237504278545),(739,74961887345310495071862920),(740,93091014645392451370721300),(743,14020592917858610585653),(745,702640711069343769),(746,16980517084),(747,132506655056068),(748,1085494517749563588),(752,968387732626989209),(753,1639378441399271468),(756,139101174472756),(759,126458199482470),(760,140751246958737),(761,136350716461081),(762,16107372631),(763,1135039063399170220),(764,1135037413527748780),(768,1648378493358686254),(771,8458398706495535807934369781587988),(772,1080995317578129614),(773,139103657705574),(774,950348592085876873),(775,131407076245678),(776,36574064795469739094106153),(777,36573843430010865062240278),(781,11806208975237504294929),(783,1099010815733571789),(793,1085498367583903910),(795,136350717378600),(796,1711436586065240093),(802,9445854454415751282740),(804,140754199961652),(805,77380587593324935607812136),(812,16712114228),(814,16980549684),(815,16443547700),(816,1135043461982748725),(817,1121528813132112079),(825,134705074331846),(826,139104395968717),(827,16107913425),(828,1085494518219407493),(830,17181909224),(831,120960708763793),(834,41873217420988650921319952953110691862),(835,138548666663033),(838,886458763938104537795170590758),(841,74357940935341591244529842),(842,138555311210682),(845,1121500773102043188),(849,138548733771828),(851,77380587570808036982833302),(853,932349587141869713),(854,5608481308422950846488),(855,105016045478050),(856,1121499673590276148),(863,131957436063921),(865,16107372665),(867,8191336271656999207062),(870,4612172442924828844057),(874,1396149973305188390),(875,8191210140077953040531),(876,1769950938648330244),(877,1787965337157812228),(878,14362542201),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(882,2150158270771006118226982751887364),(883,74357940741653817556369460),(884,15385147558008749203476),(885,169882935853116),(886,3514653),(887,3547445),(888,1026940575633997924),(889,7748189984737403504464144032432159),(890,589385676195812714953657517110199597547526),(891,1032478867289171909012273487901),(892,108312164221061),(893,118210788843673),(894,3252503),(895,139104396026032),(896,262470492037476332793191841836),(899,3449113),(900,3514649),(901,3318043),(902,549700692145365843257385468049),(903,1139530566855147724),(904,36876296250373398803701807),(905,1387141674538803220),(906,936857587298902149),(907,19647332212729982717501460),(908,3547423),(910,3252517),(911,9445872508952140120269),(912,74357424264358147099312296),(913,6936691930377072246836),(914,3449129),(915,8191336271656663662749),(916,3547433),(917,72845455396146612872118417),(918,2535600813986337466978386953355324),(919,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(922,14942340130748496445506),(923,855784545857036423),(925,8892267487368790024334),(926,208915598639164),(929,85771907293237),(930,2924855),(932,131955825238169),(935,3547447),(936,968374537145360519),(937,1896082519909613618),(938,846769649215381556),(939,9076843046387410665607),(943,3547457),(944,963854442963845172),(945,75566055071188231870718099),(947,76473819180403598176731188),(948,32947139744644019507281964),(949,8154388731515140022406),(950,756685010740740136),(951,4612235516959112183837),(952,1026900988382969956),(953,864771401797632064),(954,3416405),(955,3449173),(956,3514709),(957,69218899068499094290276404),(958,1387190602873348146),(959,3449175),(960,3514711),(961,1134987379439861884),(962,623988277804234892915739033653),(963,131951194325124),(964,963850593599782998),(965,819735405523927094),(967,3416421),(968,1080982120351064196),(969,3481957),(970,134698496884788),(971,3984960646211910934569),(972,31133566412661804285370376),(973,9150409306713189449780),(974,3449191),(975,3481959),(976,1139511321575981108),(977,3991977687542609296293890848450006720660520964),(978,127557980176517),(981,1035908187637710950),(982,4095636594410358423596),(983,684627416702812184),(984,1860053722890649650),(985,968374536339898420),(986,657604719426961424),(987,1098981675453677620),(988,1153060604707446836),(991,3121529),(992,138546787024920),(995,69521167673649410990088244),(996,881506399244266231986032812052),(998,74357055442066662317236357),(999,4464580475937112850464),(1001,15790975927630359339028),(1003,1121499673590530100),(1004,126034354072493372836585513),(1011,115758484614792717451845673),(1012,4464580475936307413023),(1013,851275997957562420),(1014,1103486374592766121),(1017,140751918456977),(1018,132506654548103),(1022,125358687854692),(1028,981900731270578322),(1031,117658214146076),(1034,10671562887),(1035,1134992872366907445),(1040,10920940888539839766533),(1045,139104932815063),(1048,8855153311843909419140),(1051,122059751006365),(1052,73752887513523093794529332),(1056,86871620132894),(1057,11363487112520941248532),(1061,1139543212446761136),(1064,1080951332012220548),(1067,936857587298803845),(1068,711649014467035166),(1072,136902151168052),(1073,210013029621791),(1077,13208364209366676987945),(1079,616563055420211386168579899444),(1080,104465886683271),(1081,1044960471164297352),(1082,1035913683047718933),(1083,1035953266741813289),(1085,103363288014900),(1086,1117012568181407864),(1087,1098976177224319028),(1088,132506520191109),(1089,8486529173794392449040),(1091,9150242661430939549736),(1092,7674561686727914750087),(1093,1108003719121903763),(1095,1139543212379906212),(1096,9445818463007429730480),(1097,1139514621251829812),(1098,139102650900633),(1099,13134545706772720951337),(1101,141304224202806),(1103,114859759342613973703311405),(1104,1153027620096917669),(1105,70125630574449525920030852),(1108,1139543212446818480),(1109,9297915703653281800232),(1111,11363649245956488470569),(1113,140754468692183),(1114,9003096605238333579460),(1118,70125630574461072201498756),(1119,126035128867268016761905172),(1120,9298023796647515365416),(1121,9150409303414520447096),(1122,968386082352939155),(1123,118211191693447),(1124,117660629598233),(1126,16912449656),(1128,1107986125392363572),(1129,1098976175882018868),(1131,4611978785392207069213),(1132,1031422181135917108),(1137,74961333785319406343454750),(1141,968361341596360756),(1142,562985691240595485),(1147,136905708339252),(1152,100615985504401),(1153,1040432131183288470),(1154,562997785868541983),(1155,1396151622304178198),(1156,1139528917050818753),(1157,9445813950610568093841),(1158,7896012694752540540980),(1159,9150292209824141721720),(1160,4464580473187998277652),(1162,4464580475937247166496),(1164,1116972980930379896),(1165,36573843258872979106553885),(1166,100615985504404),(1170,15089999660526313381934),(1175,134702926586022),(1176,135802303840308),(1180,136353803845657),(1181,1121500773101920308),(1186,28412155107918485769150484),(1188,1153060607257469085),(1190,10268745780),(1194,11806208974138932191261),(1196,210015110283326),(1197,1720443783440949279),(1198,1387141674270367769),(1199,3383607),(1200,3416445),(1201,7564052382712138514580),(1202,66498963570875804693971084),(1203,1544786353395785750),(1204,1396149973036736534),(1205,11437373172956055117855),(1206,3383679),(1207,968358592548855860),(1208,4612100397426023039007),(1209,1031422181739896884),(1210,689133764974657566),(1211,10330469431197724491784),(1212,1031424930988851252),(1213,139102583488540),(1214,118207768846388),(1215,7932987261437885997188),(1216,56826376422338053885018252),(1217,84122371399732),(1218,19647258416739891890298897),(1219,37783433323410446352719904),(1220,140753663410396),(1221,176479804309566),(1222,121509860581509),(1223,2548021),(1224,16980517021),(1225,1031424930250530868),(1226,4612077867331848757265),(1227,116011228913830),(1228,68309917077839400690581528),(1229,68311392817365298125914152),(1230,127008962699430),(1231,9445872508951536099516),(1232,127008023134358),(1233,1044961021591363717),(1234,9076897063189559279668),(1235,1607818055877165076),(1236,1121514518809403542),(1237,210015110414398),(1238,122060220391559),(1239,1720442134173589559),(1240,1720443783441031223),(1241,1396146124611698710),(1242,132505916678289),(1243,4501500985682430394400),(1244,2629943),(1245,1040435979809374260),(1246,9335137998564367130800),(1247,7895895596213285339188),(1248,596757224676839743213832044608),(1249,1153054008711545001),(1250,85772107948053),(1251,17181843676),(1252,1387138925356941332),(1253,604172774658065048909860995124),(1254,131951596314645),(1255,824242854582845526),(1256,77380587638373577205080233),(1257,140752254066895),(1258,684627416702812281),(1259,1098981673708707892),(1260,6936691930377273630772),(1261,968383332164452484),(1262,136904768675892),(1263,74357129229031411410845828),(1264,4464580475937112719391),(1266,9445669827722018488344),(1267,1031427681043161140),(1268,6420205617060791918644),(1269,127557107761288),(1270,574474001627545014366379458692),(1271,3416373),(1272,9445872508950931939516),(1273,9445872508949925167261),(1274,5111771407403501709985382514794660),(1275,122060556312721),(1276,1139500876215558196),(1277,140754468602013),(1278,93997819614000074572636177),(1279,17181671631),(1281,140754468577468),(1282,3449209),(1283,36573843258874079222161425),(1284,21542936680),(1285,140751448694943),(1286,16711983287),(1287,8560329707073440440524),(1288,3383655),(1289,139098758209588),(1290,116010759012502),(1291,210013029646387),(1292,7010478902823754031246),(1293,19647332230744382502076436),(1294,15089914069593136472110),(1295,1441187618040913952),(1296,1044961022799028276),(1297,8892402627796627103920),(1298,633901471333153050184327495877),(1299,4612181450124217982998),(1300,1153054011261837488),(1301,9002835359620735737908),(1302,136905372393524),(1303,1085473624411127944),(1304,138003139313814),(1305,2398346975799809458208),(1306,1004371444501381182),(1307,1044949473028087879),(1308,1391681012522254396),(1309,37783433282875301464145940),(1310,4612100385331260874784),(1311,2398346975800010735636),(1312,84122707067025),(1313,10268885137),(1314,208915598770236),(1315,37782326356633689086378022),(1316,1396151622304153638),(1317,1860055371889434655),(1318,4612100385331395133472),(1319,11437445230550093045801),(1320,2398346975800010866710),(1321,86321931550853),(1322,257511175503540295367743766536),(1323,1445724208050700348),(1324,37783433282875301464260644),(1325,14362878038),(1326,136903627644980),(1327,1108003717846917273),(1328,4501428926438655279142),(1329,1085473625350619293),(1330,1108003719121936531),(1331,981902929958592674),(1332,1387141674270367780),(1333,824248351939559476),(1334,1396149973036736550),(1335,122060220457095),(1336,170159628649101209790013394910390052438045),(1337,14020390255875379257397),(1338,210023566000190),(1339,36573843258876828940754973),(1340,208915598770268),(1341,1396151622304178214),(1342,122060220211335),(1343,125908511039623),(1344,74356280534688833165500468),(1345,1153058410315260133),(1346,37782806134111940899151904),(1347,9002853371271070253108),(1348,515040184249637175666559483956),(1349,37783433354935644885319712),(1350,8117414155484147056661),(1351,4612231010613457305641),(1352,1387144423049437213),(1353,1153057858478383224),(1354,8486529200182671515712),(1355,113945095885355379990126633),(1356,5030428816701637232613488501104660),(1357,64986847011609844342243352),(1358,63473172354968809508570266264886673439),(1359,1966144),(1360,7932955736241568268447),(1361,72846340952474135001481349),(1362,1139532216189640866),(1363,132505581133983),(1364,563016480854884414),(1365,1860038327513047062),(1366,8117414155484079988869),(1367,127557309071495),(1368,93695551328666361425813529),(1369,1396146123605008409),(1370,8377402720568368475406257415856166),(1371,8523395679379462021252),(1372,11437274089914821238809),(1373,136353804419100),(1374,4612100397425888780319),(1375,136905372655668),(1376,1108003719926767639),(1377,11806208974137992667153),(1378,229256563433501),(1379,7674534665130284777605),(1380,10537345157),(1381,16711983319),(1382,11437274089915827929119),(1383,113260906021007),(1384,11342651540),(1385,11806208974137992618001),(1386,61964717119177838510112915),(1387,9445813950610769805342),(1388,11806208975238309601309),(1389,8892362087702593601669),(1390,255035295425001063863829135382),(1391,120960709165215),(1392,120960709157063),(1393,75566940623001156840734867),(1394,1080990919531618510),(1395,1720443782971269151),(1396,8892371093252312170560),(1397,140753663410321),(1398,9445818464106941358256),(1399,136352327270425),(1400,4612231011163213062175),(1401,108864805675144),(1402,1711436585125765173),(1403,1121530463808979159),(1404,14362001472),(1405,105565935476894),(1406,1441187618913386543),(1407,16711860310),(1408,1607853794636169276),(1409,136904567341142),(1410,15503941847),(1411,118210789040275),(1412,9150553435095270719608),(1413,14362280022),(1414,118209782161543),(1415,19647258425753688349073437),(1416,33551491928950896100589612),(1417,208915598376989),(1418,36876296250373396387782697),(1419,609136625549358403434807722119),(1420,8449433028613557108788),(1421,11208433799),(1422,9335151477473183735860),(1423,1720443782971187231),(1424,819747495520755752),(1425,1040449725516931225),(1426,981897982156128310),(1427,17181941965),(1428,4464580475937247166512),(1429,703177750965524787600768081940),(1431,140751918465183),(1432,140753663353039),(1433,140751448678557),(1434,140752186957981),(1435,1098981673104728116),(1437,10268885125),(1438,136904768790711),(1439,86321931550772),(1440,1035947774888738918),(1441,869299743725289634),(1442,1135037413527691436),(1443,64683176440414521541271583),(1444,9445872513900143747260),(1449,1153054011731779760),(1451,74962293196155224401977383),(1452,4612077864584009211933),(1455,135254360342735),(1457,17181630671),(1459,4612077867333123825693),(1461,1135012671898640540),(1463,1108016912255041711),(1469,1080943079768596521),(1470,562997786539450397),(1471,136353804714048),(1473,8855301943827497287845),(1474,981897982156013608),(1477,132506654916744),(1478,85772108734599),(1480,1044953324942975138),(1481,118209782268051),(1482,9150409306713055330424),(1484,9297978754048064987190),(1486,1720443782971244575),(1490,2040049),(1492,1153054010657964239),(1493,26296424243129542303277076),(1495,4888575750733743584399049871556640),(1497,13134568225872583925796),(1498,16980222145),(1501,121509860630685),(1502,14905446628855839596585),(1503,34714098371530974360876913147404806476809793323014),(1506,136898996650116),(1507,1026918033095172228),(1508,108313439338637),(1509,210021687181374),(1510,108202698242201285109932073),(1511,108202698242202934377373737),(1513,4058747622507218919465),(1514,936845490053587077),(1515,14905446628856040955950),(1517,115758115495227372037423126),(1519,1711436584052072507),(1520,210014908588079),(1521,127008492937426),(1522,1441187618913247257),(1523,8486529181490973843486),(1524,2150098845719558045365482201071620),(1525,113945095885355380191453225),(1527,1121514518809600159),(1528,139104932995287),(1530,13134568226422474448964),(1531,1335416),(1532,549505682375508030),(1533,563016481257619518),(1534,131956831281231),(1535,130857387729111),(1536,9150292209824074612856),(1537,1441220604597854240),(1538,108312969494662),(1539,8486529194685113376822),(1541,14362632313),(1543,11437445226701668032534),(1544,9298194966416557285481),(1546,118203875909655),(1547,210014103388219),(1548,1108005919286091926),(1549,140753663385793),(1550,269902968788186869195566759980),(1551,12064648055249806393410),(1552,14899847325),(1553,981902380337037398),(1554,9445602263833748308143),(1555,1724914395572043808),(1556,4501428928088392564768),(1557,9150553435095270621214),(1558,13208332683068297371689),(1559,1044962121573073032),(1561,1085494518219407496),(1562,16175030465),(1563,74961075454361527011704848),(1565,2941239),(1566,1616826354777866278),(1567,86321931665541),(1568,15532775520806256164884),(1570,1044960472708284614),(1571,131956026753228),(1572,549495783079452719),(1574,127008492937366),(1575,1044953325009772679),(1576,1044960471164190852),(1577,1153054011597127849),(1579,846763051743076492),(1580,127557309087877),(1581,122060220588179),(1582,89464348038150891925479460),(1583,31133566412665653045829654),(1584,122060220588167),(1585,8523395679379461947524),(1586,11363649242107862130708),(1587,8117490733720443977873),(1588,8892267488468435869836),(1590,20771398479259925572409333558976823340),(1591,11363757328497979400217),(1592,936845489248256133),(1594,14020088513050138124341),(1595,138555311210687),(1596,16712081601),(1597,62871669684270893469147278),(1598,8892402622299001897102),(1599,17181565087),(1600,986375739636080784),(1601,999917325045104775),(1602,8154397711225463095432),(1604,6198795139782940852264),(1605,1441187618913255455),(1608,9335178535360469500124),(1609,16980582583),(1610,9445872513900143747292),(1611,1697925782686834733),(1612,135254628819094),(1613,118209782161556),(1614,968374535467376775),(1615,1108003719927292057),(1616,8892375604549394137252),(1619,860288145685758111),(1621,86321931624581),(1622,11474167580812160262173),(1624,118207768854663),(1628,10268868743),(1630,132506655170775),(1631,1085495066699702417),(1632,6198813158030546354216),(1633,9187302805307445731481),(1634,9003096605238333579428),(1635,689133216293068933),(1636,707149264204210309),(1638,1153054011597586608),(1641,17181843678),(1643,1085492869153300580),(1644,1396151622304153622),(1645,36876296074709370749034521),(1646,562985691240456221),(1647,64987105338097116107686033),(1648,11806208971389683367967),(1651,76473782561666368001384636),(1652,86321931665555),(1654,1711436584052072477),(1655,544994935452770372),(1656,1108018014988288207),(1657,14899970193),(1658,562985691710226461),(1659,8117414155484080029829),(1663,999886538786652223),(1664,14765711567),(1666,1085476375002161288),(1667,4612100385331260686367),(1668,1108003719927685270),(1669,36875853429412795251048468),(1670,4612100385329381629981),(1671,15348159470078624301064),(1672,237502900961340),(1673,562985689696952349),(1675,968387732627185817),(1679,1387190602537803812),(1680,64987548150027427373047942),(1681,74356059173768746019111074),(1682,14899871837),(1683,16712081640),(1685,12282175623),(1686,999917328669024391),(1687,999917328669073543),(1688,16980582615),(1689,136905574121687),(1690,139104933036264),(1692,9335137996365948010660),(1693,981897982155915292),(1695,140752254009439),(1697,36876037950897827520856105),(1698,1387141674270367764),(1699,11363487112521276694548),(1701,1044953324808372359),(1702,127008022667411),(1703,1720497661591167031),(1704,138554371768461),(1705,15385134050509878386741),(1707,14429708423),(1708,132506051117261),(1710,9076766458802244731033),(1712,1040449725315604633),(1715,118211392774279),(1716,132506520330373),(1717,131407076245681),(1718,1441187618913443888),(1719,990878240020267069),(1720,574474002033395896488501248134),(1721,14429659271),(1724,1441249191900184631),(1725,633898146602654646518383493313),(1726,16175055068),(1727,84122707067015),(1728,9076622340864584368191),(1729,4464580475936307404817),(1731,132506722009224),(1732,1139543212245614780),(1733,132506051117201),(1734,981897982155882520),(1735,981889732597473426),(1736,824254950418931862),(1738,10268860552),(1740,999917328065290393),(1741,995364245246640188),(1743,1697908740726382630),(1746,4464580475937112711197),(1748,141303418421312),(1749,1441187618107940889),(1750,37783396443433098956496925),(1751,14094753691269427855407),(1752,100615985504392),(1754,1116978479696379925),(1757,1085464276951482504),(1758,269899643983874462139260510214),(1759,55314223014629288371585052),(1763,37782732189509659102978096),(1768,1044949476048052369),(1772,9150301217023463555192),(1773,74357830281905344559308966),(1774,1117014217448464504),(1775,1117012568382251128),(1776,140753663393937),(1777,139104395952273),(1779,1139543211641528479),(1780,77380144848943670346776751),(1783,16712081577),(1785,16711352344),(1786,121509860581523),(1790,132506520756388),(1792,14093875470100637081623),(1794,1112516666678870180),(1796,74356280534697629862477956),(1797,1035927981732978822),(1799,309517049787010571166598676524),(1800,140753662976153),(1801,140753663393997),(1805,702645113142878232),(1806,1139547059999326328),(1808,132506654990502),(1809,3800484172986658922516),(1813,1116976830026424440),(1818,11474338740137988890665),(1822,1139532215585603648),(1823,3800484178484351377449),(1824,3800322043400073584669),(1825,77380144848956864553672879),(1826,3468280652822214918176),(1831,28412155116929533650272276),(1832,2398346975800010866708),(1833,16712081630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2678448 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fdc1578dbb124d 0xe7c1218ac30792 0x3402c805312ea 0x90c4a687888487) (w 0x1dec09f88ad11b6 0x90c4df831305ee 0x22b43bd865f11b6 0x2d1c1e54243827e)) (q (w 0x7d44ba839f053f 0x2c6446d877b0486 0xd1c342892a8587 0x11bc225851f0bf6) (w 0x89c4938b47093a 0x1d64504896d0b2a 0x18b40fe82030586 0x1dec585831f0646))) (q (q (w 0xe7c084813f115a 0x236c12181f512ea 0x1d6414f413f9632 0x25d41cf813f12be) (w 0x2c6446d824303ea 0x4fe57c87610ef6 0x46a121c06111dd 0x2924191804b05e2)) (q (w 0x1bf4101859b152e 0x1f143a7872f0f5a 0x116c2fb429f8742 0x64244833a8587) (w 0xcec24a8aae8677 0x2fe0e280be8677 0x7163508e431125 0x309a0f8c1f10629)))) (q (q (q (w 0x23da22dcae7074e 0xd3c389446f8cce 0x19943608328892b 0x17de2a388b68b23) (w 0x22943e382ff1179 0x28143b68119095e 0x1f7424e8a7f1ad2 0x21b455489590b2a)) (q (w 0x1a1645c84e1115a 0x327c29d8c5b1011 0x4b44278c990a52 0x1a1459083a70cda) (w 0x22e443684e1115a 0x192e459864a8d0b 0x13dc45d88ad0d8a 0x15bc40685f70d0a))) (q (q (w 0x16241024685916e 0x81645b84e71172 0xd0c45346858d0a 0x1a1645b86850d43) (w 0x81a133c26714d1 0x1e943b642078b16 0x203453f8d4d160a 0x168c2c588b909ce)) (q (w 0x22c410386fd8822 0x3b42d742078d0a 0x22dc28b8d7c8b5f 0x147c21c4207840e) (w 0x1d9402646858a32 0x305c35b82530c52 0x1d8624e8ade84a7 0x13da3bdc6cb116d))))) (q (q (q (q (w 0x1244b4480996fa 0x2e9445b48b194da 0x233e27088b91197 0x81c28785091709) (w 0x816102880c91c3 0x13e439e87bf0231 0x233c45686fd040e 0xbfc3a44119914a)) (q (w 0x32641c085150f8e 0x81c436866d025a 0x22b41028a7f0dfa 0x22ec4608119119e) (w 0xff442b41198bee 0x121c26e81210eda 0x141c5528b85090f 0x29fc103886d0a1a))) (q (q (w 0x1bf646788ad040a 0x1efe3388ac50f79 0x4641a1837d057e 0x22b441785f71172) (w 0x1bf445d8205119e 0x238453384868233 0x29fc08c850f0a12 0x81c46788ad040a)) (q (w 0x2b243b6411990da 0x35cc66081490242 0x29946448c50840b 0x2fc42f942078232) (w 0x34fa1bec205101a 0xd7412a82e30a1e 0x2afc2df86cb01da 0x46427388b90b16)))) (q (q (q (w 0xd0c4538205101a 0xdf61be88bb093a 0x213c2948e530be5 0x22dc102880d06fa) (w 0x1b2c2df8254840b 0x85c08c88b70b16 0x81445684e11172 0x124c3bd8542842f)) (q (w 0x22b427088b90a1e 0xd22102c217040a 0x12fc318862b075a 0x18da10bc7d30ef2) (w 0x19e410343499196 0x165404686690822 0x22e446788ad0232 0x192c456408d9196))) (q (q (w 0x23045894119919e 0x1ef44b081191176 0x20bc1a4808d0ce2 0x127446588b9040a) (w 0x23440641198686 0x140c07a84e7093a 0x20bc36288bb1156 0x46446588b9040a)) (q (w 0x27c2046c8b70d42 0x5bc03041198a1a 0xee2030c16f1616 0xf0c1eb42058f3a) (w 0x2ed45b18908840f 0x2d02030c0610d92 0x21f21a1c87d0b16 0x13ac48c43498a46)))))) (q (q (q (q (q (w 0x364431a87eb13ae 0x1cdc179889d0666 0x28ac3f687ea86fb 0xdf45ca81030eaa) (w 0x1d9c571437d913a 0x13ac2a581e30f5e 0x197444989e70f6e 0xbcc3a889031016)) (q (w 0x20921d6c66d11a2 0xf5e01d83b98116 0x2664326849d0839 0xc6440585950b3a) (w 0xbe220ec8190ade 0x145c2fd82f98b52 0x107620e8aa917f6 0xe5c41184e11032))) (q (q (w 0x4e439384d6890f 0x1bcc588880709d2 0xd8c1a9896d100a 0x145c3dd85dd0bbe) (w 0x2fec0c380f51032 0xe3c2708aa90ce2 0x202c0df8487103a 0x15341eb8813072e)) (q (w 0x6d46c587e0890f 0x9b42908e0f1806 0x1ef42fe85ff0ebe 0x19c45fd85170f8a) (w 0x20741c785451552 0x204c1cb881f037e 0x140427c854d1046 0x206420e84e109f6)))) (q (q (q (w 0xf5c1cb848709c2 0x32f440c426d9046 0x8d45c9441d89c2 0x37f419d8d870f5e) (w 0x228c45e8c9907f2 0x1654050849d1346 0x2064336880b0ce2 0x186c3f040a189c2)) (q (w 0x4e403d808d100e 0x1ebc55188811346 0x2e4424e8c5b18c2 0x1ae428b880b0b6a) (w 0x1f143dd875f12da 0x1a0c27088190142 0x9b4411881b083a 0x2861eb8813072e))) (q (q (w 0xe4211ac9e70119 0x1fcc4f2426d867e 0x25c219dc6cb0946 0x209419d8819004e) (w 0xcee1d08388804f 0x328219fc4e111b5 0x1a721ebc01307fe 0x29a21ffc4f906d2)) (q (w 0x3c410b42c7858e 0x147c0528192842f 0x121e38c87de8327 0x182a249cbdb0d71) (w 0x11fc2a044e999e2 0x23bc4f08595068e 0x1b1457f892900c2 0x150627a848d069a))))) (q (q (q (q (w 0x12342a08a0b10b5 0x27fa2a0c6c509ea 0x158c61145f38d8a 0x3254323868f0be6) (w 0x1506362865b0a82 0x3254323865b0ac5 0x6d43fb45f38d8a 0x26f46f382cb10b6)) (q (w 0x1a3c34885f31846 0x23bc3628885192a 0xb2e2a085e500c2 0x20ec0d78c7f10b5) (w 0x1504165851109ea 0xb2e362806111de 0x362427a848d1415 0x2fe22a0c2cb0d8a))) (q (q (w 0x189c31185950bf6 0x1fa42cd84e88be7 0x6bc1d385f3055e 0x2744046854110b6) (w 0x191c340883b091a 0x2d2428884f50c7e 0x1b142f282cb1b12 0x2bfc494806111de)) (q (w 0xf4c4c8883a8597 0x18447782af1252 0x283c30544e995fe 0x247c27485950b2e) (w 0x10ec57f89290596 0x180c30544e9891a 0x15062ca85970c4a 0x17de36284e91451)))) (q (q (q (w 0x334c4c8848118f5 0x170c046861b0fee 0x1d7c1d3843b0bda 0x13a42a086710f8a) (w 0x18447786c5091a 0xb2c48f8aff1252 0x186c57587f68903 0x23403088ef0d8a)) (q (w 0x1204311847f18a6 0x19c43e2875f074e 0x1b1424684e90a82 0x2bfc494806111de) (w 0x307a23fc2cb123e 0x33bc344804d07ea 0x189c2fd85db0d6e 0x182c2a2847f0c4a))) (q (q (w 0x1eec508896d0bee 0xe9c27485410ce2 0x23bc36288ff1246 0x247c57f892900c2) (w 0x216c246846b0596 0x1752026c6c518fe 0x2bc2026c04d09ea 0x934046447f8a2e)) (q (w 0x1eac65e8770849b 0x2164578859b0b3a 0x2a9c3c5808d0a2e 0x1b440458e1119a6) (w 0x25f435187871232 0x296c4a68a5d112a 0x7ae0f5808c8903 0x13a64148af11065))))))) (q (q (q (q (q (q (w 0xb2636882c907bd 0x120652d8d730901 0xc4a27ac0b71119 0x1e1a189c0f905ee) (w 0x2f3220ac41507b6 0x3e459b45419876 0x17de4c188008bdb 0x2462311c12d11a1)) (q (w 0x53a315c1210256 0xf0c1ea463790f6 0x47c32f8bc703f2 0xcc48687870622) (w 0x130465c814f0292 0xf0e568830d0902 0x18dc1e18cb91061 0x53c01987868787))) (q (q (w 0x25345e340339972 0x270c17a83110cbe 0xf0c36888a107be 0xc8429843c3861a) (w 0x17a424084c10643 0x1b4460d82a904f6 0xdbc6058dd887ab 0x12042608c7907aa)) (q (w 0x2d6447343d5929a 0x130455d84e110ce 0x1a8c13d834d0902 0x5241ea88510bd2) (w 0x19121e1c94d0786 0xf0e56883c30d9e 0x253a1eac4e10901 0xf0c4308a6b0566)))) (q (q (q (w 0xc821e1c48109c2 0x1b441b782a91836 0x130423c806d129e 0x2dc1e180ff0902) (w 0x23205bc3d50282 0x1fd449f407380e6 0x3e40808919016e 0x253c24084e10786)) (q (w 0x2de23c848109c2 0x384a1e1c6830c71 0x284406443d58a1e 0x926124808c8193) (w 0x10521efca2f0119 0x341220ac4c11a9a 0x11e63c383eb07da 0x1eb2240c6050c65))) (q (q (w 0x18ce22585e988e2 0x163a31bc62d142e 0x2dac390463992da 0x2602322c2f309d6) (w 0x95c1c3809518ae 0x6e40d787e4812b 0x17de2fb891884af 0x192e0db81af100d)) (q (w 0x36632580d91009 0x3e400f81af10b1 0x138442d464b8202 0x6e403c87e48d1f) (w 0x1f8a348c82910b2 0x6bc0da801f00f2 0x32e40a7811f0d22 0x95c55d401f8292))))) (q (q (q (q (w 0xcc43d9806f0cce 0x192c0828b1b029a 0x200200fc2f3003e 0x21f2082c7f709c2) (w 0x112451689bf09c2 0x10f43c384431536 0x2418c810101f2 0x7c695891d0282)) (q (w 0x3fc48e401f878a 0x3fc0a44257803e 0x6d42fb464b803e 0x234c3c345f790ce) (w 0x1a461798659145a 0x1a3a350c4e1139d 0x1a8403c8105036a 0x4a408f86910bee))) (q (q (w 0x53c12b864b025a 0x269200fc01f01fe 0xb8203cc6590cce 0x6743aa872105f2) (w 0x2f4544829b055a 0x24403d849f17aa 0x254099813b0f5e 0x1f040508333065a)) (q (w 0x1f8400482f30f42 0x138440c866d036a 0x6cc00f8185078a 0x1d9c1cd8822812b) (w 0xccc0508afb0f82 0x19b404a86ad0276 0x6cc27080091032 0x5b400f83c5030a)))) (q (q (q (w 0x25400f8840812b 0x67600f86dc812b 0x65c0bd42578cda 0x22220bdc09110f6) (w 0x382426b419780aa 0x72c1998ca703de 0x67409c852911d6 0x256179809504ae)) (q (w 0x676055849f18e1 0xa6c0ce8bc51729 0x2f20cec12f026a 0x40c46c80911072) (w 0x57c5ca8ddf06fa 0x24bc4cb863f0cce 0xef4055819d065a 0x40c0bd40ab85e6))) (q (q (w 0x1c3c63b8720817b 0x1964333828b0ca6 0x10f422183f10b16 0x2e54224878707de) (w 0x4e417987eb017a 0x2ac5fb812f026a 0x202c0d9884c8157 0x4ec271885a817b)) (q (w 0x219c32c89d710b2 0x2f43f580950366 0x1584579417b803e 0x24ec57d867b006a) (w 0x275c70486ad00a6 0x196433387d70622 0x5b41e2817b104a 0x2ac05e87eb05e6)))))) (q (q (q (q (q (w 0x209205ec01f012a 0x21920bdc8670366 0x2ac0bd81b3174a 0x208a0cec01f012a) (w 0xc441c2834d004e 0x5b417986ad078e 0x30a013c3a70cb2 0x24ec05e849f053a)) (q (w 0x9c006805900a6 0x2ac0ce880702f6 0x2092013c01f012a 0x14e04a801f1be6) (w 0x6ec4008ba50ffd 0x254013805980a6 0x16604a8058804f 0x8445c1849f0185))) (q (q (w 0xf143c3805500b6 0x1fac3eb80fb0206 0x21bc01c819680b7 0x1b2c1458a83043a) (w 0x1fac3eb805b0946 0x1e40e5833111a2 0xbcc2c586590cce 0xe602c8027078a)) (q (w 0x21c41f280971111 0x29c39d8ca70e1a 0x21f202dc4a3113a 0x8740af8c69012e) (w 0x1aac1be863f0c86 0x128c19989bb0656 0x276448c40ab80b6 0xef465387eb03de)))) (q (q (q (w 0x253c44e805b0156 0x14c0d9803910ce 0x9e04a802700b2 0xe642381b71049) (w 0x363c0d18529101d 0x14e0538135002a 0xcc4498827504fd 0x14c21f809f00aa)) (q (w 0x329c09a800d05e6 0x302029c0a7002e 0x127c02982770506 0x329c0db85d3014e) (w 0x7c01380d9002e 0x2e3432e887e80a7 0xbcc02980a10f82 0x9c06c8017194e))) (q (q (w 0x2e3403c4053803e 0x36409a80530072 0x20ea029c01f004e 0xe41e881b709ca) (w 0x14c199869b0cda 0x7c01380d9026a 0x9c0db829880a7 0x2adc10e4059803e)) (q (w 0x197444983ad09d6 0x234419980a10f82 0x19b409c85290f66 0xbcc02c800907a2) (w 0x7c01380d9078a 0x10ac1c0405980a6 0xf1400481391352 0xd410e405b8b16))))) (q (q (q (q (w 0x199c179833111a2 0xc405d40798b16 0x67c0cc819b0126 0x19145b58ca71396) (w 0x1ebc2758035039a 0x1f8402d8079025e 0xbcc00488050372 0x162c02980d9078a)) (q (w 0x16401c86670cb2 0x211202dc01f004e 0x24c01880c50946 0x2dac65389cb0d5e) (w 0xf1417984eb0c8a 0x234410e4079905a 0x1e2049c2f30662 0x36fc33386590b16))) (q (q (w 0xd4333858b0126 0x37bc422407992f6 0x174c03c81390126 0x162c333805b036e) (w 0x36402980590072 0x5fa00fc01f004e 0x3632013c15b01f6 0x1b144f985230a4e)) (q (w 0xd1a029c38b0a7e 0x46202cc49d0b6a 0x22423c405b8d8a 0x24e2d48d7080f3) (w 0x136c518834d04b1 0x176c0798109058e 0x38d43cb8e231366 0xc640498b410406)))) (q (q (q (w 0x1e241f887870762 0x110c1f783ed02de 0x1dc40eb843d0892 0x281c3da4095811a) (w 0x1bec2e38559010a 0x24c5a0859b07d6 0x110c1f883ed0632 0x1dcc046843d0892)) (q (w 0x2fc448c8095016e 0x24e3c386c50f0e 0x1e2204ac65b08f5 0x145c729409f89ca) (w 0xc8c3a787df1362 0x1eac43c82030742 0x27c44e858b0076 0x2343c387890222))) (q (q (w 0x139c27a409f87d6 0xfac260878707b6 0x16fc3078a24814f 0x29c44e86cb17e2) (w 0xf6c12d84010876 0x1e1c24e83eb0982 0x29c2c483a2814f 0xfac3c383db09ea)) (q (w 0x27c3c540a78982 0x13dc19480350cce 0x162c27a87870d96 0x29c3c484e1113a) (w 0x11742a1403587d6 0x1b2c01a8401093a 0x29c3c484e1113a 0x360201ac3eb0f0e)))))))) (q (q (q (q (q (q (q (w 0x2fc41d1409f8cda 0x1e0c3c384f70f12 0x176c2f940a78012 0x1e0c03080a68157) (w 0x2fc44ea8918814f 0x1e404983b08177 0x110c21e84490e1e 0xd43c18095014e)) (q (w 0x23203cc78707e2 0x2ec3c340938b86 0x110c03c87830e1e 0x1e60538449087a) (w 0x29a04ac49d0ced 0x19541c240a78036 0x2f62978d2e8177 0xb7a088c5d114e5))) (q (q (w 0x6c4624119825e 0x4d65dd876a825f 0x2c720cbc50f13ed 0xbcc69141998cba) (w 0x67644c85a68337 0xeca0cfc3fd15b5 0x172c3b441cb99a6 0x9660d98ce084af)) (q (w 0x307212dc5ff0e21 0x3cc0ee42758b96 0x7760d7891a81e7 0x22fa13bc5b51545) (w 0xeec0ae427f86ba 0xa2e2cd861082bb 0x1f3214cc6831b5d 0x1a940e2429d8cda)))) (q (q (q (w 0x4de0578136838b 0x85a135c26b1839 0x15fc03c421786d2 0xb1e2e0808c80f3) (w 0x232167c2cf0119 0xb0404641e383c6 0xb5e16b808c8583 0x23216cc2d90119)) (q (w 0x171404642df8b76 0xca62db808c85c3 0x2321bec5a50119 0x16ac04643818b7a) (w 0xe8e2d8808c8737 0x23216dc2db0119 0x20c04642c5858a 0x21e043808c8107))) (q (q (w 0x232044c0890119 0x1dc046407d80fa 0x7a60f4808c80ef 0x232105c20b0119) (w 0x83c046420d841a 0x85610a808c841f 0x232109c2130119 0x7b404641e783ce)) (q (w 0x206040808c83db 0x23211fc23f0119 0x91404642118422 0x92e125808c848b) (w 0x86a046c2470119 0x88410e421b8442 0x7e611081f8843b 0x1e1a0fbc22103ed))))) (q (q (q (q (w 0x25421642218b6a 0xeb632b8d32848f 0x11241f68035048d 0x22421942218442) (w 0x24c22482468767 0x91e01a83ed0f0e 0x72427a839b0489 0x2416c8141038e)) (q (w 0x267427a40098282 0x13843c482210392 0x13d20e3c1410ee2 0x50401a87870bae) (w 0x1eaa01ac4e10f12 0x135c33481090c26 0x1bec42c807913be 0x167401a83ed0762))) (q (q (w 0xd60e384e10f12 0x1e1c01a8009048d 0xd61638d268013 0x2448c8d270f0d) (w 0x2448c87870b7e 0x2f1448c400993aa 0xa4c31b40098012 0xefc18f832305de)) (q (w 0x71e34183a10896 0x72616781e70119 0x79e03e8b930011 0x30ba110c0890491) (w 0x185c1614247893a 0xeee3368d5c8587 0x5960b285250349 0x18820d2c2db0935)))) (q (q (q (w 0x36d459542db8652 0xb1413243bd908e 0xc0f042cf859e 0x1b8c36f811b0e36) (w 0xc1c5eb834f06b2 0x16bc18f8209060a 0x1bbc3a782e9063a 0x46e1ae8d448007)) (q (w 0x78604480930869 0x22183c5270691 0x4e00e80190026 0x6606280510181) (w 0x36540a681290011 0x744388008803b 0xd26039800880a3 0x2c341a7c0f70011))) (q (q (w 0xf1e0968c9b1676 0xf6e4b481091675 0xd3a1f5c0830299 0x4b40a68149193a) (w 0x1d5c62c8008869f 0x168c2a4860908ee 0xfb6208866917fe 0x8e01183a10059)) (q (w 0x476091811d0011 0x872091c16105f9 0xb7c1d6416194de 0xeb6630821c85fb) (w 0xfbe04080770011 0xfc626d89eb095e 0xd6c0788503050d 0x10ae17088f6850f)))))) (q (q (q (q (q (w 0x86a216c2e10cf5 0x2240a644338536 0xa0614081f6887b 0x4b459182131429) (w 0xfe42da8446887f 0x111e0898be88887 0x80c16685171b3d 0x25844b681c68893)) (q (w 0x1f143de87bb0e9e 0x11761b188d6838f 0x2cf2163c2c70cf9 0x7a4186447785be) (w 0x73c04644798202 0x3064363447b83f6 0xfe41fe87910a52 0x84c0f343f98cda))) (q (q (w 0xcbc151821c83cf 0xa8e17d81331726 0x126e1268e0b0491 0xcac19883e70495) (w 0x4a408f800887cf 0x13960f589788253 0x2227ac3570e25 0x1cc03e823f0626)) (q (w 0x14960c68914847f 0xadc5de839d0da9 0xf9e1f38248873b 0x14be19686af0489) (w 0xe961d285ff1355 0x2c042ef81db0ab5 0x66a0edc3670bbe 0x66e1bd84590416)))) (q (q (q (w 0x29e0088017014d 0x3263e280c90f75 0x15413281e30499 0x83c6ed453f841a) (w 0x24c44845598736 0x1d3c101868c8ab7 0x15863dd8a110f8a 0x141e28685070025)) (q (w 0x2ca286c5271751 0x34b437d8593054a 0x149c20b8c7d15d6 0x1874162860e8167) (w 0x15822adc0930ab6 0x1d3c1d78a970af6 0x267c69c45618f8a 0x29c19481eb038a))) (q (q (w 0x1040fb40a78d2e 0x180c17c41c584fa 0x29fc004427d8a4e 0x14fc122457b9ad2) (w 0x23a417288688a7f 0x2cc400942e59282 0x2cd41ea80128aff 0x118c00943d59662)) (q (w 0x118e5b184ef0a86 0x1cc277c07d0011 0x10122d2c2fb0b47 0x1eca08fc11f01f2) (w 0x9322d3c2110276 0x2a1c162853f09de 0xc4c19480ff13d2 0x462277c1eb0cbe))))) (q (q (q (q (w 0xde441f453f895e 0x25c0548c468b57 0x22054c0190186 0x4600d8011002e) (w 0x9fa00bc1b91229 0x7200dc4f504ae 0x30e044801d9592 0x33cc21a85090e4d)) (q (w 0x95e008849f010e 0x126a13fc089167d 0x932031c24900c6 0x70a16bc2d7010e) (w 0x70e049808904d2 0x84c09681e707cd 0x79e1be85490432 0x2241d983fd0829))) (q (q (w 0x267410a84110746 0xece24b801286fb 0x1c427acc5b0011 0x111c12f407b80f6) (w 0x2b341cf81fd12d2 0x111e174874f0402 0x16c64198cab0fdd 0x13ce17a82f709e5)) (q (w 0x7c632f838703e1 0x331a17ac2f50d25 0x12ac3d84387824e 0xdc41b245b785e2) (w 0x19c43e286ef05d2 0x14659d805086cb 0xdc646a80b71021 0x1e122ddc12d0665)))) (q (q (q (w 0xd7459445bd81ba 0x170e05b881a8b83 0x23c225ec4bd0615 0x12f43ec45c38b86) (w 0xea61ae81d70752 0x97a25ec35d14b1 0xd6c53b45c586ba 0x2322e3c865108a)) (q (w 0x22046c1eb0652 0x7b412641318262 0x6922e5c0810702 0x9d457a41a5812e) (w 0x10442ec425184a2 0x32e06581588ba7 0x17442e6844b04e1 0x176609c880682b3))) (q (q (w 0x27e173809f142d 0x17622fbc2eb1435 0x32c0ca45d9825a 0x6562ca867a8197) (w 0x225a147c28f0f59 0x4a304c1d7134e 0x1b2c1b5452d8a5a 0x1b2c2a183b306d7)) (q (w 0xd744a243b38cc6 0x208c17188648c23 0x343a171c51706ba 0x164449981d70c0e) (w 0x1ffc4e6882300d6 0x2dec3328d350b2a 0x14e2303c6c11216 0x541514613812a))))))) (q (q (q (q (q (q (w 0x1ce2151c6650b16 0x13e41d946178c72 0x4e464c80948c6f 0x18e6294853b0cca) (w 0x123e24784990025 0x208c4c28cf30ffd 0x24ca24cc35d03ae 0x191629484991596)) (q (w 0x3b417184991265 0x18dc3228acb1046 0xb8e698838509f2 0x14a437d85370e4d) (w 0xe7c6a144998022 0x14de472886505d2 0x1f543808e3f04a1 0x312412f851f056e))) (q (q (w 0x219429b839f1b8e 0x1a0c1ae894311ca 0x13ec2c58499127a 0xf1c0a081bf0a02) (w 0xe1417184f90766 0x185c4ae42519a62 0x250c41188e50742 0xd4260800506ba)) (q (w 0x1bca12fc639030a 0x1d6c4b689ef05a6 0x1b345f285f70eb2 0x208c43281b3074e) (w 0x24f41ae8913139a 0x97e01a858b04be 0x2b246b98d950011 0x94412f82d38112)))) (q (q (q (w 0x34c41c284fb0a02 0x14a4309425189f2 0xe1212fc82b0d82 0xd442242e39a62) (w 0x239201ac2e30a06 0xb8e64988451c82 0xf1e1c285031089 0x18dc49e863705c6)) (q (w 0x34c41e342e38b16 0x9441718034878f 0x21f424b8444806b 0x94636288b30a1a) (w 0xb8e01a84f9129e 0x24fa24cc4f90ec1 0x17ec1378b1105f2 0x25b44f789ab0616))) (q (q (w 0x17dc28b87590eb6 0x2a641d386cd17ca 0x245c24c886702f6 0x13ec1ae882501da) (w 0xd417189530a02 0x9bc3698a9284df 0x9be1e2803505c6 0x57a24cc96d1355)) (q (w 0x57e2568c990c7e 0x14a4093853b012a 0x20040da8c288a6f 0xb542de86108bef) (w 0x243a16ac3c5055e 0x219c04b82d50032 0xe9c31585f712a6 0xc1c04c84970d06))))) (q (q (q (q (w 0xd7429b88670a2e 0x93a16ac25112a6 0x1d64473895f149e 0xe9c256861b0906) (w 0x125c251887d1002 0x219c16a853b091a 0xb5612889530a6e 0xe9c2fb80830349)) (q (w 0x219c28b83070d06 0x147c6de408386ba 0x16845458c290092 0x239c1748a3f1466) (w 0xe9c25681b50906 0x128c43e88010d06 0x20c29d848d092e 0x9444a9835d05aa))) (q (q (w 0x9bc29b8867122e 0xd44a7803509f2 0x22cc28680128093 0x254a041c6c50cea) (w 0x4b420341a58a06 0xb8c0d2426f8212 0xd601a8049108e 0x1c02024c2c11849)) (q (w 0x13e44e341a58a3e 0xd447d894f0da2 0x252171c3c70583 0xb8c1e3c543166a) (w 0xb8e27c82c10d9e 0x23e2203c5031069 0x31e4171c03505c6 0x16b411945a18582)))) (q (q (q (w 0x2bb430e82af0bb6 0x134c25845ad83ae 0xaac1508335199a 0x18f42d6860f054e) (w 0x235407685bf0ad6 0xb1c011859900d6 0xe1420385f10fe2 0x204c47988f117e2)) (q (w 0x4c24b85390b42 0x162433186cb06d6 0xb042c5866505c6 0x532011c03509f2) (w 0x1b441ea42ab80e6 0x8e2171c94f058f 0xecc47c42398022 0xd401182c104c2))) (q (q (w 0x28e46a2402389f2 0xd5c1b3872e806b 0x3942c08d448583 0x57c43e40e586d2) (w 0x3264009436789ba 0x44132436b89ba 0xe36008838c84cb 0x11621d9c0110fd5)) (q (w 0x4444943d58022 0xb4600882d0880f 0x299a0f2c01103c9 0x4463144598022) (w 0x1e00880068b03 0x329a2d0c0111685 0x4453145ad8022 0xace00882b28b7b)))))) (q (q (q (q (q (w 0x2e42214c0110851 0x444bf45bf8022 0x17de0088ab68be3 0x1832069c01101a5) (w 0x441d8460d8022 0x184600886ae8763 0x337a309c0111c11 0x4439346178022)) (q (w 0x18de0088a808c3b 0x22f231cc01113d9 0x4412e463d8022 0xdbe008836e84bb) (w 0x276a322c0111549 0x44277464b8022 0xfe600883f889df 0x66a167c011059d))) (q (q (w 0x44297419b8022 0x3a603580e88023 0x5a2072c10f01c9 0xa1400c80c1055a) (w 0xf741db85a10506 0x30636884a305a2 0x2041268c051b0d 0x972142c0930012)) (q (w 0x118c666425d876a 0x1b4416c849d0126 0x303a168c8fb129e 0xf76087844d131e) (w 0x127436884631af5 0x24fc1ee88e70b7e 0xb445538867197a 0x209447d806112a6)))) (q (q (q (w 0x24fa297c94f0b6a 0x3941ee80651866 0xa40c540e58356 0x225c2cc85451622) (w 0x59c584825c8053 0x24fc20885a90cf2 0x1a7c2ef85dd0052 0x245c4a380230d06)) (q (w 0x211c1b4849d0da2 0x239c49a806112a6 0xef40aa815301ca 0x1bb43ea817302ea) (w 0x1d043778a110f26 0x75c63787390e7e 0xda40d5852f126a 0x1844a98023108e))) (q (q (w 0x2a9c433849d05a2 0x2094076894f11f6 0x23ec4a786d11526 0x62e3418a3a81cb) (w 0x22cc45484591095 0x1914622425d8d8a 0xef624e844485a3 0xc9a1eec94f0d8a)) (q (w 0xe5c43382e70cda 0x2934683817111ce 0x254c1ad8683034e 0x2094423803907ba) (w 0x137a0b8c02301ca 0x144412841a78822 0xd9a173c171129e 0x219c29488370272))))) (q (q (q (q (w 0x1f54473875f17ca 0xd74341873d006a 0x253c24e82e712a6 0x209407280ed02e2) (w 0x290c40040e58046 0x5c61748c6481db 0xba407080ef0015 0x1d3c377811b0017)) (q (w 0x291c0d787d50412 0xd6c1d0802b0e7a 0x7b42b440e185d2 0x2431d864d0df2) (w 0x149c6968d0918b6 0x942077c12d0cda 0x180c05941ed9c3a 0x5540a980288167))) (q (q (w 0x5cc0ba827302ae 0x28443c986ed1766 0x1ce439f874107ea 0x75c078830b0c12) (w 0x37f403f82808053 0x3b20aac5b50886 0xa447381ad025a 0xbfc1b489351c46)) (q (w 0x219c43e81c312a6 0x30d436888951662 0x251c48b8023154e 0x211c07880e5129e) (w 0x7b44a740ed927e 0x211c072826f09ba 0x361c1f9821682e7 0x253c01180930112)))) (q (q (q (w 0x5cc4a9884701ca 0xdac17f893482eb 0x1bbc33681750b92 0x1cf407087d511ce) (w 0xd6c137817312a6 0x8c26080ed11f6 0x3940a08947122e 0x24fc42380f1129e)) (q (w 0x1fd433c891881c3 0x253c24e80e11a9a 0x3dc2d140e181ca 0x294a076c14d0292) (w 0x3b4090862b0b46 0x5d607280e102e7 0x6b6244840b03c1 0x7b608a81130db5))) (q (q (w 0x82607082e311f5 0x377426e8ac90c55 0x8240ba894f05aa 0xc7a070c0e101ca) (w 0x1f543a786f5022a 0xd741cf82e90e7a 0xd742e28d1081cb 0x18ec5f741158742)) (q (w 0x23945f2842d10ca 0x273437480350eb6 0x34d41c2835d0d06 0x19940118823153e) (w 0x24ca01ac0e105c2 0xe84411893d005a 0x10da016c58b1596 0x14a41fc849f00f6))))))))) (q (q (q (q (q (q (q (q (w 0x2f9456988650ffe 0xe141ae86e90eb6 0x135a03dc5b90b22 0x14a412f81390c8a) (w 0xa61ad802882eb 0xa442285110c0d 0x208c0ba88650366 0xa6489858b127a)) (q (w 0xa41c2835d0315 0x273403d893303ae 0x9c4011882311ca 0x38401a8a9f005a) (w 0x15f447240298982 0x1ae428b848309b2 0x1f543e5874f12da 0x2194341873d074e))) (q (q (w 0x2ec64f8a9f06ba 0x1994170867b0c76 0xd630b84da805b 0x24f203dcacb01c1) (w 0x1d2447240bb8b16 0x2a7c05d89331c7e 0x8c0708029005a 0xc6c126402380f6)) (q (w 0x17244024029848a 0x2e94011402d938a 0x93c4a0402381c2 0x138c494407b91be) (w 0x38641280230177 0x11a20bac3e50a75 0x8c036418b8bce 0xcc42d283e68413)))) (q (q (q (w 0x936335839b0426 0x159c0f982c3086d 0x154c49a83810b96 0x12fc6ec81cf07e6) (w 0x1ddc044843d0612 0x1f2c3e886ef0f62 0x2af41e188670faa 0x38447382e90d06)) (q (w 0x8c49484a706d2 0x1844a9850301e2 0x294a0f9c84711f6 0x3840768dd900fa) (w 0x1afc125425183e6 0x24fc1d1858d086a 0x1dfc19284cb0af2 0x1f6c3ee874f1aa6))) (q (q (w 0x2c7c1d7851d0fbe 0x1844a982e90d06 0x239c4338117094e 0x53c6008b1b0706) (w 0x7cc12889290112 0x7ce07088fb0046 0x7cc0e1c6d10385 0x13da0f9c8fb01c2)) (q (w 0x239c0118929084a 0x140c10b424b908e 0x25b46a7853a842f 0x46c20787391bba) (w 0x211c07080dd1802 0x25842e7862084a3 0x289c3a382af0bf6 0x5240848cd914a2))))) (q (q (q (q (w 0xd74341821704a2 0xba413486c512a6 0xfcc0f088e703e6 0x24c044849d086e) (w 0x2b1a0f9c0e1129e 0x24a205cc0b908fa 0x30c42380231012 0x70c47d8db110ce)) (q (w 0x253c070808903e6 0x5dc05781a283e7 0xb7406040af9802 0x5de2fd89aa8183) (w 0x52405a8a1900a1 0x2ba028c125076e 0x142a057c0fd1bb2 0x38440a8ac91802))) (q (q (w 0xae0dc802a816b 0x16d46fe83b503ed 0x1de425f8551126a 0x11343b78d0b0e82) (w 0xfec27c84a701e2 0xaa436883e5138e 0x251c174802b11f6 0xda4400892903e6)) (q (w 0x1b44a98683108e 0xae01180e1129e 0x23ec27c8a5707d1 0x94624e82a90a76) (w 0x6e41e78ac50eb5 0x14ac02888fb057a 0x1a0c01588e704a2 0x8c036895306d2)))) (q (q (q (w 0x253c40080e103e6 0x26544a9402b908e 0x24a4154806d11f6 0x30d4368832080a3) (w 0x8244a9899511f6 0x7cc015886700a2 0x253c40080231252 0x38ac1cb86d68057)) (q (w 0x4943af81470792 0x1cf405788e70faa 0x377415e835d022a 0xaa429d88fb09f2) (w 0x26444a9849d03e6 0x371c12740af81c2 0x182425b8a3a8413 0x24fc0aa893503ae))) (q (q (w 0x7cc06e8c010fea 0x1b4447d835d0d06 0x200405783e51666 0xac4c88953093a) (w 0xe42128c0e1129e 0x5fc321809b02ba 0x38ac0ad811902fa 0x8244738251028e)) (q (w 0x376436888fb057a 0x14ac1fd850f1666 0x245c01180af07ca 0x254c24e880103e6) (w 0x3844a7802b1322 0x38842198a28815f 0x1af42ba893f0fea 0x354c3c087df0996)))))) (q (q (q (q (q (w 0x129c3a3874d0e9e 0x239c08b83af12d6 0x30d436885bd0a62 0x1474028899511f6) (w 0x254c34180af10ce 0x20044a7802b1322 0x8c49481f301c2 0xfcc2da8cbe8057)) (q (w 0x28ec0eb8217126a 0x51c06e868309f2 0x23ec5b38867024a 0x1b44a983690182) (w 0x24a40f98847129e 0xac042824b0046 0x140c51d405181c2 0x5d4221893503ae))) (q (q (w 0x4940a380dd00a2 0x30447d8b6710ce 0x24a442383690496 0x1a0c042849f03e6) (w 0xac4a7806d12a6 0x2d4028c02301c2 0x1b44828952815f 0x8c49480af10ce)) (q (w 0x3740218c00816b 0xac45ea88c3028e 0x25841e4889f055e 0x1f7c3ed875f0dde) (w 0x23ec1ae8ae7074e 0x219c05a88e70b7a 0x254c3418051015e 0x127c042894f00da)))) (q (q (q (w 0x24a44a389170056 0xae07081f30046 0x2bfa021ca3d11c9 0x8c028c38502de) (w 0x98441140af8056 0x1bac54840b591f2 0x2bc1b488e50a06 0x2246d840c1953e)) (q (w 0x202427188651046 0x2a7c01180c1124e 0xfa448087fe81c3 0x20243ad882310ca) (w 0x3044938ac509c6 0x8c0578a9f01c2 0x8c1ec40c1908a 0x3745d5886481c3))) (q (q (w 0x23940a788510742 0x2d406180891592 0x33a2076c82301da 0x34ac56480090252) (w 0x2dec28b8cf28253 0xe846e384f914c2 0x239417481150406 0x162c49e86830252)) (q (w 0xd7407688231226 0x8c49380e1016a 0x8e01580c1015e 0x34e2057c2690869) (w 0x8a05acc950c8e 0x8ea011c02b174a 0x199c2c581251986 0x30630589408057))))) (q (q (q (q (w 0x252c225806111e9 0x3862e885cd04e2 0x218c1d581890679 0x25b43e2835705d6) (w 0x209a076c6830f76 0x148c009411580c2 0x57610c80088253 0x241c4d785250b5d)) (q (w 0x25b43e2874f0742 0x5d601186710f76 0x5f61ac82671ad9 0xd7434181750235) (w 0x22d428381c48237 0x167c44785e50cb6 0x62636283950a92 0x2502047c08f126d))) (q (q (w 0x1b9429041c58b56 0x7ce04a8c2e83af 0x11b2104c4e70045 0x112c12986bb0c52) (w 0x1ad210cc3a102b2 0x8ee2ff81ff046e 0x2f5400480710151 0x1f14377845280e3)) (q (w 0x17da054c7bd12c2 0x57c30e424b8f4a 0x11442ee8bf484a3 0x97e16c8a2284a7) (w 0x4e43368c2106d5 0x167457488f284c3 0x2a400d42678b36 0x6e3e286ef0f7a)))) (q (q (q (w 0xdaa038c48f00e1 0x206c09c866d1bfa 0x28ec2ab8811039e 0x386c1438423042e) (w 0x204c3418805138a 0x2a60118209154e 0x116426b8c590261 0x2a441b87610a12)) (q (w 0x2a624e85291aae 0x22c40980d91a0d 0x201470d84231022 0x82440386830046) (w 0x6d454288108263 0x21c1f787e1160e 0x20743968411048e 0x201c1d3881f037e))) (q (q (w 0x8c41180930152 0x3b458842698412 0x19c45fd850109f6 0x165c0ed80f513c2) (w 0x1a0c0df82690a8a 0x24c0548807074e 0x76e10480231046 0x27bc4b0845304e9)) (q (w 0x115427d84b90a3e 0x2a2c6838c290eb6 0x9a61d386831916 0x95c22185270251) (w 0x9a2137c093010e 0x206c13787e1036a 0x4c440381bf03b6 0x82441180930152))))))) (q (q (q (q (q (q (w 0x1b445b189e483b7 0x4c40ed881304e7 0x208c24e80930152 0x9cc40241318412) (w 0x4c41ae83691026 0x20641048823093a 0x16fc40841318412 0x27140418e510a0e)) (q (w 0xabc36289490a52 0x72a0edc20904ba 0xe9c4e28e4f0a2e 0x9ce1048813100e) (w 0xe34286805b0025 0x9d636288b30a22 0x20141ad81db04e5 0x204c15782c504ea))) (q (q (w 0x24c08a86c504ba 0x208c0988209104e 0xdaa098c2091032 0x92a0edc1390cda) (w 0x14a41d18b050822 0x9ce27080228497 0x1bbc1d441318262 0x167433887c50f7a)) (q (w 0x147c13542758046 0x2aa42e0845509f6 0x166c1d3833701ea 0x32f4054881d100e) (w 0xd7413a881b0b6a 0x824098881f037e 0xe9c30d40a98046 0x1bbc4fd802c84d7)))) (q (q (q (w 0x4c42ce86710f8a 0x35aa016c0230412 0x16d41a382818b7e 0xb440d81890dfe) (w 0x204c05488270d8a 0x824411808b093a 0x60a016c0230262 0xd340b38c4508c2)) (q (w 0x16a42eb80dd138a 0x20740b888af0822 0x19c43e280c90dde 0x4c440f881b0b3a) (w 0x2a6104849d0046 0xebc064caa7100d 0x1d3c1318a4f1026 0x20742cd86710f8a))) (q (q (w 0x82409880a9197a 0x12bc5af40a98046 0x4c63348ae507da 0xb440880a91045) (w 0x82401183d10412 0x273c0208d86805b 0x10fc11083e7124e 0x2a633582130112)) (q (w 0x85a0b8c02d0b2a 0x361c4cd883f07e6 0x152c06181c30112 0x16540168171127a) (w 0x35a44e741898632 0x19ac0f38927049a 0xbfc00941e7805a 0x4b4077866d1932))))) (q (q (q (q (w 0x6240f38921127a 0x156a077c02d0b2a 0x1b1424e836b0bd6 0x24f4096866d0b7e) (w 0xb40b880c11282 0x2912060c0ef0b2a 0x155425a87530fa2 0xae418183050a9e)) (q (w 0xba4341835d0742 0x247c46d824301df 0x2242ca82470046 0x24aa0b8c0c1005a) (w 0x5c41238189809a 0x5c601680890b2a 0x104458287a518a1 0xb40448171124e))) (q (q (w 0xabc72841718b2a 0x71412e80f106b6 0x70c47980ef1822 0x2484496893d11be) (w 0x1654016802302e2 0x3944ba40ef8182 0xc143be84b9028e 0x241d080c70572)) (q (w 0x35a412182e906ba 0x249c46d81890fea 0x6fc011808906fa 0x3042a6802d0282) (w 0x4d43b140e581de 0x2504157825c82e3 0x21d41ad82171ca2 0x148c31f8171107e)))) (q (q (q (w 0x48400983f306d6 0x110c6c3843511e6 0x70c53f857b035a 0x237c0168089093a) (w 0x3bc0728921127a 0x19c2060c0c10b2a 0x216a072c8db0676 0x934092872d074e)) (q (w 0xb40a081bf0046 0xd7449389211246 0x5040df802301ca 0x249c0c48243005a) (w 0x91a072c0c10046 0x351a077c39b0112 0x5040df81dd0016 0x22c417486ef005a))) (q (q (w 0x19c43e2874f0742 0xd346bc400b8046 0xb2092c05b1152 0x2b044b441e781de) (w 0x327c42a83af12b6 0x225446a4209805a 0x264422422191d2 0xe5c1a0801315b2)) (q (w 0xcac5c98c9910ca 0x84c0968239142a 0x84e334802d1ac2 0x7ce04483a303e5) (w 0x239448381091932 0x1f143af874f0426 0x8c334802d0ce2 0x6743a783da8427)))))) (q (q (q (q (q (w 0x2bc433885170f8a 0x219421f88e5075e 0x23e444a89510472 0x30401181e70426) (w 0x217a0f3c0e5005a 0xe5c1d3832f14be 0x5a109c66d025a 0x84c1c481c506b6)) (q (w 0x6fc09683eb0ff6 0x8c338802d0282 0x46c00581c4802f 0x1f14377801711be) (w 0x5e01180c10ce2 0x24f400b81c311e5 0x5e072802d03ce 0xb2060cb0503e5))) (q (q (w 0x138400b40e585a6 0x24420f3c56f0046 0x291a0bac02302ea 0xba434184bd08f6) (w 0x15c453041f386ba 0x12cc29d8d0b0a2e 0x5d40f984f90972 0xabc044849d0126)) (q (w 0xd741d08dc7124e 0x24840168141037e 0x9cc0f3868305d2 0x5d601182730486) (w 0x1a14076889f0e65 0x5040df83a713c2 0xd740118683005a 0x1ef44b087c50ebe)))) (q (q (q (w 0x140c0d78d0681db 0x30c6d8880f10b6 0x236c011835d0112 0x90c016827302ea) (w 0x249a061c2730046 0x30c1bf8273009a 0xe9c0768aa8809b 0x31d41ae869d08aa)) (q (w 0x1ef44b080230d06 0x78407b864a8187 0x254424e8149187e 0x3b6026802d1092) (w 0x29fc37080f31265 0x3dc488800917ae 0x26440a48c3f01ba 0x8c0168141037e))) (q (q (w 0x1c7c69d417585d2 0x171c36280931166 0x17ec2bb80ed02ea 0x25b40ac84dd0432) (w 0x1bbc3af817d0016 0x2844174828d14f6 0x4241d088b10f86 0x1d3c4838113030a)) (q (w 0x8c33887bb0f8a 0x5d602684c1002e 0xfd425f845519dd 0x12ac2db86890e02) (w 0xc5eb80f30dc2 0x17f42bb8911092a 0x6fc0a4821901ba 0x5643de87750282))))) (q (q (q (q (w 0x1bbc3af817d12da 0x5c174828d14f6 0x22c43e187bb1422 0x1d3c48381090742) (w 0x8c0ba86710f8a 0xe016804d0982 0x774419899111c9 0x226c0e541758046)) (q (w 0x1340ba88530a52 0x156a001c00311d2 0x6b421b89c108be 0x22cc044849d0126) (w 0xb447e88f91b52 0xe00181e7009a 0x13e442985371065 0xe9407a80c3050e))) (q (q (w 0x1bbc016811b06ba 0x19c43dd896d0f8a 0x13426080170046 0x73c19485648237) (w 0x18d432085db11e2 0x82453c80f31392 0x129470781ed01c6 0x2efc6a983570582)) (q (w 0x147c47c81130aee 0xc7c53688b11356 0x5040df83af15e2 0x1f14377874f005a) (w 0x258408887bb12da 0x19c464b82e90f7a 0x1a0c0118c49009a 0x49c294825081c7)))) (q (q (q (w 0x38c42a80f38df6 0x46c46a8ac5106a 0x4442608017005a 0x19c43de89610006) (w 0x15ea001c023009a 0x30444a880ed0242 0x134011800303ce 0x39402640e3805a)) (q (w 0x22cc22c81e081cb 0x3b6362849d0886 0x38c0728845107a 0xc00b85970112) (w 0xb402684c10046 0x6bc0788a3e81cb 0x2192072c0e506b6 0x44628889910a6e))) (q (q (w 0x211437d86450ec1 0x13407181111052 0x7245e440e3805a 0x320415781b1018a) (w 0x49c0098e5102ca 0x12740d68d8701e2 0x21a417f857b14fe 0x16540f38c1112a2)) (q (w 0xd6c0b6804d0046 0x19fa088c02d0112 0x21943ff84dd0a0e 0xabc483825d0212) (w 0x28fc728895f0372 0x44454880f10e72 0x38c1ad804d0b2a 0x22ca071c00301ca)))))))) (q (q (q (q (q (q (w 0x110c0d68b251136 0x23a460388e50112 0x79c016802301c6 0x3b2071c003009a) (w 0x23f454a88f90112 0x1340f3802d01c6 0x220a071c0030046 0x134c01a836b05fe)) (q (w 0x14ec26684d1036a 0x79c24e81e1175e 0xb41ae8023009a 0xd436983c6806b) (w 0x1a5c011804d0cde 0x4c291853a806b 0x20f40d6849d0886 0x7cc27c8035108a))) (q (q (w 0x6fc0448dc7055e 0x165c1d085950282 0x1342608023002e 0x15cc24c4035805a) (w 0xd456c8b0f0eb2 0x130400b83a106ba 0x110c0094035809a 0x1d8429d8be70a46)) (q (w 0x2240f38023093a 0x3960268d01005a 0xe4c56b8b351089 0x13e407286d310ca) (w 0x19bc6e382af03e6 0x1a5c2ca8141037e 0x1342608023002e 0x1a0c211802d0112)))) (q (q (q (w 0x5e0718003006a 0x85c31f81711065 0x4840f083f309b2 0x29fc24e8d870a46) (w 0x6b459284ad0af6 0x301c47280890886 0x79c026802d002e 0x38c00185950046)) (q (w 0x148c220853a802f 0x108c4e08835093a 0x23e404481ad0886 0x1a0c00b88d5152a) (w 0x79c011802d01c6 0xe0018595009a 0xb41e281c3153d 0x77401140038006))) (q (q (w 0xd604483e2802f 0xe026802d0006 0x48c197820b0781 0x19b417d84af1726) (w 0x152c3308652809b 0x20d4131883e81c7 0xec2072c0031066 0xc6461f8cb10a7e)) (q (w 0xac457e40ed825a 0x6fc17681118006 0xc421802d0282 0x59615e8d828237) (w 0xb448385b110a6 0x1d3c00480230006 0x1f140848121024e 0x8c33881491972))))) (q (q (q (q (w 0x1fe20b8c02d02da 0x178c3e4853502ca 0x7dc2b38a1d0f4e 0x71404d84670476) (w 0x5b41a6835d0306 0x25b450887bd0f1e 0x1f1437788430f76 0x113c01180030ce2)) (q (w 0x217a04dc5170a1e 0x27c1d381fb0b06 0x26c182862f142e 0x35342018421084e) (w 0x308454d8517160e 0xdac5208075187e 0xc64138866d0282 0x5c409681470982))) (q (q (w 0x28443e286ef005a 0x8c33887bb12da 0x3664201804e8137 0x88c28b818f031a) (w 0xe9c4f083c90d72 0x2dec4c88802809f 0xd741808233057a 0x554071409f8006)) (q (w 0x19bc01686d30d2a 0x1ffa071c0030046 0x2dec3e78865036a 0x48c04f80e31322) (w 0x150c6a682fb095e 0x30fc04a850f1536 0x5041b58a4100ea 0x51c0328c990632)))) (q (q (q (w 0xc33887c50e52 0x19b4016812d0046 0xb204dc09b02e2 0xc2c3dd896d009e) (w 0xc64138875f0236 0x1bbc182862d0982 0x8c00186710f8a 0x4c24b86d2809f)) (q (w 0x19bc570853d0a76 0x14a401686fb0046 0x5c4076809a813f 0x35cc004409b805a) (w 0xb407b80fd005a 0x30c424409b8136 0x1d7c40b8111002e 0x30e01186710f8a))) (q (q (w 0x30c4148ac510d1 0x25b40ac87bd0136 0x8c26086710f76 0x75468f81488187) (w 0x6fc00b8833088e 0x1f14377802d0282 0x3b601180030ce2 0x446414800b10a5)) (q (w 0xe9c076857d1065 0x1f143a78111002e 0x19c43dd896d02b2 0x4b452040ed8046) (w 0x16c4224111805a 0xb4096866d06d6 0x8a40274165802e 0x3740b2834d0792)))))) (q (q (q (q (w 0xe9c30d87e30222 0x1f14377875f002e 0x30c01180030ce2 0x5e260809b01da) (w 0x13e00180d70045 0x73c1b58dfd10c9 0x3742e4830b10ba 0xd6c02787e50222)) (q (w 0x19b409680171052 0x19c43e286ef01da 0xb426080230006 0xa1c47440178136) (w 0x130411c80e50016 0x1d3c01680170136 0x13e01186710f8a 0x172449b841105fd))) (q (q (w 0xe4c42486d301e2 0x27c27c85150e7a 0x205c027866d1932 0x49c37d809b0cde) (w 0x1f14377802d002e 0xc33887bd12c2 0x18bc3d1404f8046 0x351c46f80c70002)) (q (w 0x2408d84951086 0x15c06e835b0016 0x5340a48b3b01ca 0x26c0a081bf0472) (w 0x5c37d8403024e 0x1bbc3a7875f005a 0x25b40ac8a110f8a 0x130400186710f76)))) (w 0x18046 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7932964742886100312117),(1,434216),(2,1491011),(3,1153027619291512989),(4,9798992004),(8,609136623999638260204197675048),(9,14631420108),(11,7932964729691960778805),(12,936845489248239751),(13,933444572242730808486924763156),(14,100615851286664),(15,100609676443681),(17,983093),(19,8117414156583860068404),(20,70126183859674299409661992),(21,9187527988037794652313),(22,1245237),(25,1080954630547079314),(26,118209782161448),(28,9150287705672744706081),(29,2040001),(30,139104932839581),(31,127008962437172),(33,72542264354721116077916192),(36,9445602263833748299816),(38,4361193489074380852818412053880872),(39,9298127392629594791989),(40,16711860348),(41,626470505591841300915952189464),(44,139104396099813),(45,139104395829436),(46,69521425946093487897436314),(48,2072769),(49,70126183936238790938525736),(54,139104865665144),(56,8855419036866912075921),(57,84121834545192),(59,9195020328),(60,552186242671136713372295036983),(61,76170812957706756037189673),(62,84121834528808),(64,9195003944),(65,1139543211775852759),(67,9731907624),(68,10268778536),(69,12953510009),(70,72846230033291969760231464),(71,1026926830194491492),(73,16175145000),(74,1786065),(76,923324795566891141),(77,7932964729142204964917),(80,7047480478460130828312),(81,38365811920806453636391324482660539411576364630033),(83,5192923329040936266926642786893864),(84,8560329682330736836648),(85,633898145569384717432048689214),(87,1153054011328954504),(89,9445818460257509826713),(90,77380587593332633129156772),(91,12953264180),(92,4219233945453398261093766553190533),(93,136353804124185),(94,118211392823431),(95,586846449257846766231025156228),(96,127008022667304),(100,8892299023560961409048),(101,389329884951174371177438968872876080586766),(102,126033542186047456325828627),(103,9335083923479846879284),(105,1031430430359216180),(108,711654513232584737),(111,2150190453584585946951140925186069),(112,210015043280982),(113,349852148866634246100933490431471209824309),(116,84626320145663420233056273),(119,1085494518218956840),(121,118208171581593),(122,563016480854868028),(124,84122639949876),(125,86321663205428),(127,86321931657268),(128,84122639835188),(129,86321663090740),(130,136353804320784),(131,702643465285042229),(133,14647012049144898576388),(134,1044962122311065735),(138,106113073643544),(140,7748456757111532191891),(142,87421443301508),(143,74357940782199408543555636),(145,7748474770410060284051),(146,96723400707166698312572983),(148,122609976590540),(151,118211191693459),(152,131956899356887),(154,995408780702490758),(155,594280740282933130139152932999),(158,64987289895621940714078260),(159,1031441972680376372),(170,72846267165492339047571497),(172,210013902258241),(174,70126220951342271513641092),(175,986406526565720214),(176,8486502191232848289833),(177,8080498149338322731155),(179,1044960471835836614),(180,1085498367919267985),(183,2072663),(185,9150553420801753677864),(187,210022760947774),(188,67103315804720627518144646),(189,9150296712871999447073),(195,563016481123401820),(196,132505513459798),(197,72846230231473447740088465),(200,1085494519158644788),(201,86441110967250403264249873),(202,136905708437609),(203,122059549286545),(204,1139508572796952628),(205,9076667382909312073768),(206,8855477608954727702660),(207,1085493418908516485),(208,8892375604550803234868),(210,2150170653798176430888464083681311),(211,127558852731013),(214,1085485721589063720),(222,96767560523909),(223,548888),(224,216060880781411),(227,113945870644119918795481110),(229,140754468716759),(230,139102583455768),(232,51509734935509093791522631834990166022),(233,767554863178799545422083964932),(235,17614197995917684079190267902617116676),(237,118211191693471),(239,7221260807318735326679160785797124),(240,1085481872694386728),(241,95118829191208),(242,77380587633869974691758132),(244,90718635196456),(245,125905154768936),(246,14647012062339440762884),(247,95118292983860),(248,8449410521610939695156),(250,125905155432500),(252,1026915284114505769),(256,11437229051169969790983),(258,15532653963203970900038),(259,77378373745325516384477342),(261,100617059360808),(262,96218475716648),(263,127005338427432),(264,100616522227752),(266,127004801294376),(267,562987341179166749),(269,819750800901324841),(270,1035923583015108649),(271,1035927981531652230),(272,7932919690948250173494),(274,15237573608719084118071),(282,1031427681042202664),(283,13208422760010325221414),(284,127008022716569),(286,8855405516722181013556),(287,9003060530805272379432),(288,1441255788969967664),(289,117655865049152),(290,1044931881714614312),(291,1085495069049020552),(292,1044926384022028328),(293,127008022716456),(295,4612145421327199019049),(297,940942028867070225683328049229),(298,77380550699844485777227980),(299,8560289167526545465384),(300,11806208971389683359769),(301,4501473984978004402223),(302,1139543212446900400),(303,8892402627796627103784),(304,999917327058460829),(306,12483674284),(307,72845713596490758838812713),(308,309515235402098419148494471199),(309,1441187617638178833),(310,9298023809294114586677),(311,8892362086050708987944),(312,7181353014),(314,563005483121025065),(315,8892362086053997363333),(316,232752374459506206446622769160),(317,106115556941876),(318,132506655056079),(319,86321930862632),(320,8818588628804982726833),(322,1085464277018525736),(325,4464607518425933602857),(327,4095636594410358448172),(328,1966273),(330,1441187618577842208),(331,1153060607525888052),(332,14094753692918695297071),(334,8117535766968072806533),(335,282115945888128172369474182367183090283817530919469080),(337,1121514516997365801),(340,16175055041),(341,84122706960424),(342,131402243891334),(345,132504104656948),(346,1441187618040832017),(349,11806479192864682352657),(351,131955824992308),(354,132503030849576),(355,132505581133981),(356,132504104698031),(357,1139543212245565526),(358,933473892936810283072366239785),(359,132503634845736),(360,9335097461769741459664),(363,1044941227429077032),(364,132504104607784),(365,72846562344935913623519272),(367,136904835899432),(370,767598995169893507983779209257),(377,12282388532),(378,74357940935341591244529716),(379,12013690932),(380,1085498367583961303),(382,136904567349288),(387,1117015317564457080),(390,103365100077108),(391,1080969473349263401),(392,1098981675118002228),(393,1098968479300739124),(394,9002857882567748780084),(395,125358017388685),(404,132506789388328),(409,1107989974219931700),(412,210013029638203),(415,117659958976566),(417,981897982155620454),(420,689131016531509288),(421,76171403532808471092543643),(423,968374535735943300),(434,20106723629176317131498320186482860038),(435,74961333834880449634287736),(437,135254360293526),(438,1135037413527888044),(439,132504104460340),(440,819690320177823768),(441,36876296250373396186456102),(442,103916399468596),(443,139100906020916),(444,139103657238630),(445,106115557072948),(447,16913186940),(448,15638241320),(450,16913473660),(451,7932816108158431928453),(453,139100905775156),(455,8486529178192438960152),(458,1085494519158989007),(460,4611978784842451255318),(461,132506789404712),(462,1000349247404609903721594560550),(470,69521425950584441463431209),(473,103915527053364),(476,1116998822742130712),(477,968374537145335961),(478,9445872512800632004728),(479,14020088513049668362285),(489,4464580475936307404829),(490,106115557081140),(491,72846340952475784269037701),(492,16107880473),(494,139104865673336),(495,1085473624209555496),(496,9445872508951535780027),(498,1117015316825890936),(500,11806479192864413949969),(503,9799016488),(504,74357498163936528591667240),(509,1085485171699032197),(511,14020520860264572559389),(512,125358017388676),(514,74357940782199408342237236),(515,139100905914420),(516,1468220762757849094),(522,8523364120095464931460),(524,120960709157009),(525,274854728760860953956114251806),(526,8892371100946209382424),(527,596759038729724023150615117876),(532,9445872508950931685428),(533,136905706864680),(540,15053020595190753755202),(544,995408780232728640),(548,933471773848556985929699876905),(549,1720442135247331383),(552,1711436586065436741),(555,596757225119620143928652972164),(556,119861197504711),(557,4612077867333123833887),(558,562985691240464413),(561,140753394917584),(567,136904768413748),(569,1108007568553533587),(570,1724926489730007071),(571,136904567087144),(572,846760851511083048),(575,8227810873355314585631),(576,1085494518219137190),(577,999917328870596761),(579,3137823),(581,932341890560434312),(583,14631444625),(584,8892371093253319286929),(585,36875705765372818387845142),(589,70126183859667699789512744),(600,1067480670338154694),(612,1744450650623841049373604325670916),(619,122060220711062),(622,14430101654),(626,1031424929914322984),(628,450657932625700365393917100060),(629,1098981675117879348),(630,126035018123768025208995866),(631,8892362054164602585128),(633,1004401133798776884),(634,999917327058256004),(635,1015895),(643,16980353230),(646,1153054010523705551),(649,7932955736241568268423),(662,1004420928229703839),(672,93997819861729392307134505),(675,16712081637),(684,9076883578784056729640),(685,633898146602645627224366620712),(686,13134550210374361489413),(688,933473892936733721878029738015),(689,1099010815599329485),(691,1062977070777794724),(693,136905574195415),(694,67102467358088673296040078),(701,1085493418707329170),(703,1153054010389487820),(704,1040453574142902404),(706,13208765033582005379110),(707,544994385696464934),(708,136905372770519),(709,2040039),(711,7748189985644614468088869446729758),(713,8781690632659889864870),(723,968374534258720808),(725,139103656787996),(726,105015642783903),(729,11806208975237504278545),(731,1860053722890428435),(733,9076766462650870865972),(734,132504104657053),(735,127557778923703),(737,1026875694917255192),(745,1085494518219407556),(746,16980517084),(747,132506655056068),(748,968374535332282392),(752,968387732626989209),(756,4095636603756207259692),(758,1098981673440272436),(759,126458199482470),(760,968382234062151812),(761,633898146602546530434740592702),(762,16107372631),(763,1040453574142976132),(764,1135037413527748780),(768,1648378493358686254),(774,116008745582729),(775,131407076245678),(776,12819341489),(777,9076694401208206639236),(781,11806208975237504294929),(783,1099010815733571789),(785,9076766458802043297844),(789,9150553418602596302968),(793,7748182556795637309047839455035436),(795,9076694401206528942132),(796,70126220901799928511520900),(798,8560257638484017602692),(802,139103053734087),(804,140754199961652),(805,118210855846020),(812,16712114228),(814,16980549684),(815,16443547700),(825,134705074331846),(826,139104395968717),(828,1085494518219407493),(834,15053020597939398524959),(835,138548666663033),(845,1121500773102043188),(849,138548733771828),(851,77380587570808036982833302),(854,5608481308422950846488),(856,1121499673590276148),(865,16107372665),(876,1769950938648330244),(877,1787965337157812228),(880,1823994134176776196),(883,74357940741653817556369460),(887,3547445),(888,1026940575633997924),(889,7748189984737403504464144032432159),(891,1032478867289171909012273487901),(893,118210788843673),(895,139104396026032),(896,262470492037476332793191841836),(899,3449113),(900,3514649),(901,3318043),(906,936857587298902149),(907,19647332212729982717501460),(910,3252517),(913,6936691930377072246836),(914,3449129),(916,3547433),(917,72845455396146612872118417),(918,2535600813986337466978386953355324),(919,1783483730447679532),(920,1819512527466643500),(922,14942340130748496445506),(926,208915598639164),(929,85771907293237),(930,2924855),(935,3547447),(943,3547457),(944,132505916858527),(954,3416405),(967,3416421),(968,1080982120351064196),(970,134698496884788),(972,31133566412661804285370376),(973,9150409306713189449780),(975,3481959),(985,968374536339898420),(988,1153060604707446836),(991,563016480854548509),(992,138546787024920),(1003,1121499673590530100),(1011,115758484614792717451845673),(1012,4464580475936307413023),(1018,132506654548103),(1022,125358687854692),(1028,47833118138397),(1031,117658214146076),(1034,10671562887),(1040,10920940888539839766533),(1051,122059751006365),(1077,13208364209366676987945),(1080,104465886683271),(1081,1044960471164297352),(1083,1035953266741813289),(1088,132506520191109),(1091,9150242661430939549736),(1093,1108003719121903763),(1098,139102650900633),(1101,141304224202806),(1103,114859759342613973703311405),(1113,140754468692183),(1121,9150409303414520447096),(1123,118211191693447),(1124,117660629598233),(1126,16912449656),(1128,1107986125392363572),(1137,74961333785319406343454750),(1141,968361341596360756),(1142,562985691240595485),(1147,136905708339252),(1157,9445813950610568093841),(1160,4464580473187998277652),(1162,4464580475937247166496),(1170,15089999660526313381934),(1176,135802303840308),(1180,136353803845657),(1188,1153060607257469085),(1190,10268745780),(1194,11806208974138932191261),(1196,210015110283326),(1199,3383607),(1200,3416445),(1201,7564052382712138514580),(1202,66498963570875804693971084),(1203,1544786353395785750),(1206,3383679),(1207,968358592548855860),(1209,1031422181739896884),(1211,10330469431197724491784),(1214,118207768846388),(1219,37783433323410446352719904),(1220,140753663410396),(1221,176479804309566),(1222,121509860581509),(1224,16980517021),(1225,1031424930250530868),(1226,4612077867331848757265),(1232,127008023134358),(1234,9076897063189559279668),(1237,210015110414398),(1238,122060220391559),(1240,1720443783441031223),(1242,132505916678289),(1243,4501500985682430394400),(1244,2629943),(1247,7895895596213285339188),(1251,17181843676),(1252,1387138925356941332),(1255,824242854582845526),(1257,140752254066895),(1259,1098981673708707892),(1262,136904768675892),(1264,4464580475937112719391),(1273,9445872508949925167261),(1274,5111771407403501709985382514794660),(1276,1139500876215558196),(1278,93997819614000074572636177),(1281,140754468577468),(1286,16711983287),(1288,3383655),(1289,139098758209588),(1291,210013029646387),(1295,1441187618040913952),(1296,1044961022799028276),(1304,138003139313814),(1306,1004371444501381182),(1307,1044949473028087879),(1310,4612100385331260874784),(1312,84122707067025),(1316,1396151622304153638),(1317,1860055371889434655),(1318,4612100385331395133472),(1319,11437445230550093045801),(1322,257511175503540295367743766536),(1325,14362878038),(1326,136903627644980),(1336,170159628649101209790013394910390052438045),(1338,210023566000190),(1339,36573843258876828940754973),(1340,208915598770268),(1342,122060220211335),(1343,125908511039623),(1347,9002853371271070253108),(1349,37783433354935644885319712),(1350,8117414155484147056661),(1351,4612231010613457305641),(1353,1153057858478383224),(1355,113945095885355379990126633),(1358,63473172354968809508570266264886673439),(1359,1966144),(1360,7932955736241568268447),(1363,132505581133983),(1364,563016480854884414),(1365,1860038327513047062),(1366,8117414155484079988869),(1368,93695551328666361425813529),(1369,1396146123605008409),(1370,8377402720568368475406257415856166),(1372,11437274089914821238809),(1373,136353804419100),(1375,136905372655668),(1378,229256563433501),(1379,7674534665130284777605),(1381,16711983319),(1383,113260906021007),(1386,61964717119177838510112915),(1390,255035295425001063863829135382),(1391,120960709165215),(1399,136352327270425),(1400,4612231011163213062175),(1403,1121530463808979159),(1405,105565935476894),(1409,136904567341142),(1410,15503941847),(1411,118210789040275),(1413,14362280022),(1416,33551491928950896100589612),(1417,208915598376989),(1418,36876296250373396387782697),(1419,609136625549358403434807722119),(1421,11208433799),(1427,17181941965),(1431,140751918465183),(1432,140753663353039),(1434,140752186957981),(1437,10268885125),(1439,86321931550772),(1442,1135037413527691436),(1449,1153054011731779760),(1451,74962293196155224401977383),(1463,1108016912255041711),(1470,562997786539450397),(1471,136353804714048),(1477,132506654916744),(1478,85772108734599),(1484,9297978754048064987190),(1486,1720443782971244575),(1490,2040049),(1495,4888575750733743584399049871556640),(1509,210021687181374),(1511,108202698242202934377373737),(1513,4058747622507218919465),(1514,936845490053587077),(1519,1711436584052072507),(1520,210014908588079),(1521,127008492937426),(1522,1441187618913247257),(1525,113945095885355380191453225),(1533,563016481257619518),(1534,131956831281231),(1537,1441220604597854240),(1546,118203875909655),(1548,1108005919286091926),(1552,14899847325),(1553,981902380337037398),(1556,4501428928088392564768),(1557,9150553435095270621214),(1558,13208332683068297371689),(1563,74961075454361527011704848),(1566,1616826354777866278),(1568,15532775520806256164884),(1570,1044960472708284614),(1571,131956026753228),(1574,127008492937366),(1575,1044953325009772679),(1576,1044960471164190852),(1580,127557309087877),(1581,122060220588179),(1582,89464348038150891925479460),(1583,31133566412665653045829654),(1584,122060220588167),(1587,8117490733720443977873),(1590,20771398479259925572409333558976823340),(1592,936845489248256133),(1598,8892402622299001897102),(1600,986375739636080784),(1601,999917325045104775),(1602,8154397711225463095432),(1608,9335178535360469500124),(1612,135254628819094),(1622,11474167580812160262173),(1624,118207768854663),(1630,132506655170775),(1631,1085495066699702417),(1634,9003096605238333579428),(1636,707149264204210309),(1638,1153054011597586608),(1641,17181843678),(1643,1085492869153300580),(1645,36876296074709370749034521),(1646,562985691240456221),(1651,76473782561666368001384636),(1654,1711436584052072477),(1655,544994935452770372),(1656,1108018014988288207),(1657,14899970193),(1658,562985691710226461),(1659,8117414155484080029829),(1663,999886538786652223),(1667,4612100385331260686367),(1670,4612100385329381629981),(1673,562985689696952349),(1675,968387732627185817),(1680,64987548150027427373047942),(1682,14899871837),(1688,16980582615),(1701,1044953324808372359),(1702,127008022667411),(1704,138554371768461),(1707,14429708423),(1708,132506051117261),(1715,118211392774279),(1716,132506520330373),(1719,990878240020267069),(1725,633898146602654646518383493313),(1727,84122707067015),(1731,132506722009224),(1734,981897982155882520),(1735,981889732597473426),(1740,999917328065290393),(1741,995364245246640188),(1746,4464580475937112711197),(1748,141303418421312),(1749,1441187618107940889),(1750,37783396443433098956496925),(1754,1116978479696379925),(1768,1044949476048052369),(1772,9150301217023463555192),(1774,1117014217448464504),(1776,140753663393937),(1777,139104395952273),(1780,77380144848943670346776751),(1786,121509860581523),(1790,132506520756388),(1792,14093875470100637081623),(1794,1112516666678870180),(1799,309517049787010571166598676524),(1805,702645113142878232),(1808,132506654990502),(1813,1116976830026424440),(1822,1139532215585603648),(1826,3468280652822214918176),(1833,16712081630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2678448 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c62d860d028d 0x2e01685290906 0x6a4550847d159d 0x27e62d81791b1e) (w 0x123c64280ad0a0d 0x41c018809f053a 0x3264328800b0e86 0x43368c5b0906)) (q (w 0x49c37d809b009e 0x600b8529005a 0x272428b833903a1 0x2cec06e85811222) (w 0x42408988f30292 0xebc100831f149e 0x5040df88d505d2 0x1bbc3a788f5005a))) (q (q (w 0x19c43dd896d0f8a 0x5e01180030002 0x19440b583450669 0x15422084db02fe) (w 0x326400a8d6700ae 0xc609681470cda 0x150a027c07f0059 0x2546a6813501c6)) (q (w 0x12bc09184dd06d6 0x32640048b0705f6 0x26e016812d0cda 0x51c1a68031009e) (w 0xb442a8017025a 0x9b4289404f8002 0x259426d82830ca2 0x5402b80550062)))) (q (q (q (w 0x4b40a3866d1932 0x13e40168855002e 0x23f4341804f0d3a 0x433887bd12c2) (w 0xbc4b240158046 0x13e400a809b001e 0x23f4341804f0d3a 0x8c33887bd12c2)) (q (w 0x19b409681471932 0x40168855002e 0x3c4c888f8801f 0xd3c00b400f8002) (w 0x3c07e800110aa 0x3e01680f3005a 0x74434583550ded 0x80418f83650226))) (q (q (w 0x5040df82e9075e 0x1f143a787bd005a 0x5601180030ce2 0x3c41a87bf0045) (w 0x1b1447c40178002 0x4b4336836b164e 0x400b88fd005a 0x23d442a801511aa)) (q (w 0x56000800f106a 0x2452780d119fd 0x52459d88f300ae 0x1d3c46a8239029a) (w 0xc00086710f8a 0xb409386fb0046 0x38f2017c0150a52 0xa742478ac7015a))))) (q (q (q (q (w 0x24328809f006e 0x120c64c874311fa 0x19b4005801718b6 0x1bec0938529005e) (w 0xb4000800f002a 0x2e03a802c8003 0x3e016812b029a 0xc011859b00f5)) (q (w 0x21dc2bd893c802b 0x166c2ca802d034e 0x48400480030046 0x4007802d0296) (w 0x240908148802f 0x5c007802d00fe 0x1fc6a68008802f 0xc60d38414805f))) (q (q (w 0xde441f83a70e2d 0x166c42f88df002a 0xc201bc0030046 0xb401b802f805e) (w 0x374000800f0b2a 0x19142ea400f802e 0x1bec11c893d002a 0x42cd802d001e)) (q (w 0x352a007c0030046 0x24f2005c5950016 0x2c017887702aa 0x8c2cd859506d6) (w 0xb4096866d0006 0x23e2005c00f0002 0x8c001800104ce 0xffc27440018016)))) (q (q (q (w 0xaa43688517138e 0x19c43de8961058e 0xa44005c0010046 0x1f143a782e50d06) (w 0x225400180230ce2 0x1e2007c001005a 0x8c15487f50cf2 0x2540168d4d0002)) (q (w 0x3c0008291160a 0x1a0c00588e4801f 0x41e2800f0442 0x22c011400b805a) (w 0xba005c00b0002 0x118c6bd800f8fea 0xaa4368849d0a4e 0xb400585950522))) (q (q (w 0x2a9c148400b8002 0x1782000c0010016 0x4a40ce400b882e 0x5e0c48926802b) (w 0x8c270802f8002 0x9d425c801a8063 0x14043e2875f0532 0x1eec4b6835d01ea)) (q (w 0x23bc01780030ce2 0x6e000802314b6 0x6a017c06f0011 0x90a00dc02309c2) (w 0xc419f824f09c2 0xc00d859b0002 0x3dc52040378046 0x6bc0da883b020a)))))) (q (q (q (q (q (w 0x16740a081bf04d2 0x19bc0458b7f06ba 0x35a400489cf0062 0xdc2a4810d124e) (w 0x166c000802d0bde 0x6c2ca80030046 0x18ec30f8c22809f 0x33c407b811902c6)) (q (w 0x35a400489cf0cd6 0xdc2a4810d124e 0x8c2cd802d0bde 0x216c00d85950006) (w 0x412027c001009e 0x1d6c1f983e9197e 0x13c4078ac5042e 0x2dfc0188595124e))) (q (q (w 0x6c01b802d0116 0x8c33780010006 0x16743fe802309c2 0x8c00180010036) (w 0xe28b82cc8003 0x2d200dc00105e9 0x40f586c50652 0x41bb83e08047)) (q (w 0x409f8818805b 0xde4af8ab48063 0x26c2027ccad1571 0x1a0c50f8c030c66) (w 0x15e5cc8d9a80ab 0x914124861110e1 0x1f424d406f8422 0xc55440758012)))) (q (q (q (w 0xe1d0859b0ce2 0x112203cc59b18b9 0x192c21a407b8742 0x8dc359831c80fb) (w 0x2dc477407f8c5a 0x7c204ac0011032 0x26e00081a10c9e 0x244d680bd0a59)) (q (w 0x432f85631442 0x2d632684d8813f 0x44fc80ff0065 0x31f429986248067) (w 0x388410d82a50536 0x180c24687f5081a 0x141c24680a6817b 0x8e00086c50046))) (q (q (w 0xc42053c00103dd 0x41bd40c38002 0x3460008314818f 0x1c8a06bc0010619) (w 0x407c40dd8002 0x396000810081c7 0x1962076c00105ed 0x432e40f18002)) (q (w 0x3de000865e81eb 0xdd207cc00105e5 0x40fa40fd8002 0x41e000838a8203) (w 0x1f5a086c0010f29 0x434d41118002 0x46600086e68227 0x23da08dc0010765))))) (q (q (q (q (w 0x435841238002 0x4fe00083d48253 0x101a0aac0010f71 0x446841638002) (w 0x5ae00088e282cb 0xcca0b8c00111d5 0x40f241758002 0x5f6000894c82f3)) (q (w 0x25ba0c1c00109d5 0x44b9418f8002 0x6a600082968343 0x24c20d8c00112f9) (w 0x44c941c38002 0x72600089a4838b 0xaca0e8c0010d59 0x44fc41d58002))) (q (q (w 0x79600089d683bb 0x284a0f3c0010f35 0x421441ef8002 0x7ce000864883e3) (w 0x29720fac00113b9 0x406941f78002 0x7ee000840481a7 0x33a0efc00103bd)) (q (w 0x401f40cf8002 0x806000841e807f 0x1a8a104c0010f65 0x431b42118002) (w 0x85e000846e8427 0xafa10cc0010f81 0x44df42238002 0x64600081908453)))) (q (q (q (w 0x3fa07dc00101f5 0x413d40ff8002 0x40e00081028473 0x4f211dc00106dd) (w 0x4543413d8002 0x66600081988487 0x8f2126c001157d 0x40f5423d8002)) (q (w 0x2de00080b683d7 0x14a127c0010bd9 0x40f440538002 0x9e000802683d3) (w 0x78a00fc001003d 0x431141e38002 0x98e000831284a3 0x8fa133c00109dd))) (q (q (w 0x411a423f8002 0x9a600084e4846b 0x9fa136c00108f1 0x459f42738002) (w 0x47e000811e84eb 0x169a13dc0010855 0x40cd427f8002 0xa0e00085c28337)) (q (w 0x232143c00106e1 0x42dd408d8002 0x600084f2851b 0x98c1c08a7f00e9) (w 0x208c148c1eb01ee 0x8642b780310046 0x33c132429789ee 0xb415080ed01c6))))))) (q (q (q (q (q (q (w 0x33e37f80590af6 0x1ec33842998d8a 0xa640c4429d8b36 0x20920c4c21909ee) (w 0x4542c48813053a 0xa5c10c8189039a 0xa74698894e8313 0x624493806111f2)) (q (w 0x62627b8219052e 0x1cc124805f0299 0x15bc07b826300ea 0x64a02fc32903d6) (w 0x1a1438580a50196 0x6d449287311c1e 0x14041b08353056a 0x1dc21a407389f6))) (q (q (w 0x40c0e880fb0c96 0x27c09e407582da 0x67a04fc64f01da 0x1d841f780090a12) (w 0x6d440381711aae 0x27c068834d175e 0x1f8403a8243059e 0x7ac137849d1bfa)) (q (w 0xca407b8af7104a 0x1cac10f808c80eb 0x3643f08d57010e 0x23b451e82af0372) (w 0x1d44028e1b06c6 0x15bc1d0849d1bfa 0x1d60c4805f03d6 0x91401482a716a5)))) (q (q (q (w 0x1d440986d105b2 0x17c19481eb0ade 0x13842a3882480eb 0x17c03a808d9032) (w 0x215423f853a80bf 0x1d605b81711bea 0x188421a85fb0b09 0x1e411782af00ca)) (q (w 0x176c1a680d1039e 0x20d428181870d3a 0x284414e868300ea 0x1ef43dd872912c2) (w 0x80c2cd86710f8a 0x38c076849d016e 0x1d6203ac12109ba 0x14ec30d85171496))) (q (q (w 0x29046fa88671002 0x48426e80e302e2 0x1e605b88fb0742 0x23b415e8a411001) (w 0x1d447d8079108e 0x12742bd80e30242 0x93405b80f70b6a 0x51c664802e80eb)) (q (w 0x11fc2b0402f81fe 0x208425f40a58b36 0x1cbc37986db08a2 0xbbc025829f1c1e) (w 0xc8c44f85b70c62 0x25844b685751492 0x1d7c3a787290eea 0x1eec5f585ff0bfa))))) (q (q (q (q (w 0xe8414587c50f7a 0x13845bf86710d06 0x80c337859b0b0e 0x32e23a8b9c8097) (w 0x3740d180b10235 0x158c04e83e50026 0x32040ad80db0c9a 0x35fc520800901da)) (q (w 0x16d407b80ff0136 0x26e6b4811d0a8e 0x1d3c4b68e010645 0xd8c39e87d50f96) (w 0x219c04d8abb0a06 0x80c1d080cb0a8e 0x80c01b409d9616 0x2dc025809c806f))) (q (q (w 0x62402f8075000a 0x2742a38b7e813b 0x17c0c480b700ea 0x19c405280c880eb) (w 0x204c2c488250b36 0x6242c48825053a 0x1d4046805f00ea 0x1d62b7829080bf)) (q (w 0x19040e189f51c09 0x7ac07b82df0246 0x138403a8030811b 0x62434b808d129e) (w 0x12a03ac05f1046 0x208c05b88f9053a 0x240718148811b 0x27640a817d023a)))) (q (q (q (w 0x249c06580b190ca 0x2344a783a11596 0x2dc47c80750406 0x140c4805f1046) (w 0x1d614c821880bf 0x644100860504c9 0x23403a881c811b 0x179436282cb005a)) (q (w 0x15ea03ac21909ee 0x36607b81eb04c6 0x2fec1a983610bd1 0x186a06dc72d1552) (w 0x14ec3fd85171316 0x5c46fa8a4110be 0x37609084dd01c6 0x23b415e8a410ff5))) (q (q (w 0x38c09080dd107e 0x1a0c65e849d0af6 0x4041eb40dd8742 0x49c2948c190bee) (w 0x47633483950b3e 0x17c03a80dd01b1 0x37465e88f281bb 0x138401880b700be)) (q (w 0x243158b1681bb 0x185429d413d8cd2 0x33141eb8307166a 0x167c07b81010132) (w 0x16241ca8ddd023a 0x63c257834a8133 0x3fc04c813d01da 0x4744338cdd108e)))))) (q (q (q (q (q (w 0x23ec2a4859f0cd2 0x1a5c07b8589127e 0x2744334099816e 0x151c1338abb1012) (w 0x2142018b8a81db 0x26544b388010996 0x26c433851d022e 0x3b425385470742)) (q (w 0x26e04c8547127e 0xa3c3d481c10449 0x25644d5851b0c02 0xac415b87cb12da) (w 0x140c1b188ed0e7a 0xe84076809b1576 0x26458584a70a9a 0x3742a3805f00ea))) (q (q (w 0x2dc06e854711f6 0x162c20e882480eb 0x1d602f8075103a 0x3fc5568c670029) (w 0x14a467b819c802b 0x106400a4099824e 0x264432861b0ffe 0x2dc47c8511020e)) (q (w 0x4c3408ce6802b 0x3dc28b85230d72 0x7b40e940998a0e 0x138409889268137) (w 0x1d449e858b129e 0x26e4558405f80be 0xf2203ac3a117ca 0x1f7c3af874f073a)))) (q (q (q (w 0x10e449280750b1e 0x80c2ff85fd0e6a 0x37628084fb0742 0x254c076c4e700bd) (w 0x1ca011c5890046 0xaec1e586f3090e 0x1f2039c5010376 0x1f608180fb110e)) (q (w 0x176c4b6817705b5 0xd341e58a8b0eb2 0x1f412180d1059e 0x9bc04f88010376) (w 0x50407b849d1bfa 0x1624341832903d6 0x17c01184e70742 0x211c01c845c8203))) (q (q (w 0x5042738101023b 0x8e011858900be 0x9942f3801b0685 0xe543348559198a) (w 0x3dc49f85490322 0x164343401b83d6 0x4060a0828b0bf6 0x1bfc0aa82a104c9)) (q (w 0x254c362802d00b2 0x22080c5890202 0xb404641038206 0x24fc4a985e50d8a) (w 0x2362c4810109ce 0x200462781bd0011 0xd3415782bd03ca 0x43c0d9807515ba))))) (q (q (q (q (w 0x27c0d041018742 0x355c41b81710012 0x3dc08088670a52 0x12742da81410b12) (w 0x8c04680ed023a 0x8e02f81410b12 0x3b40118cbd127d 0x116462c40238b12)) (q (w 0x1d8461080090a12 0x14a42da849d1aae 0x2e9405d408d82e2 0x8e02f802301da) (w 0x97c01482a70489 0x6c2b7849d05b2 0x7ac19480ed11f6 0x2a5a00dc5890046))) (q (q (w 0x25b435c8323182a 0x1f143a7820300fe 0x2ba014c7bb1422 0x36d40d5814300ca) (w 0x1d343848a93108e 0x219c101810f1566 0x16d424e8aa7127e 0x1b442c48141197a)) (q (w 0x8c47d805f0036 0x2ea00dc58901da 0x6c46484e70076 0x253a00dc05f0046) (w 0xf6400d80ed1596 0x239200dc05f0036 0x8e00d881101b2 0x2904429826b0fdd)))) (q (q (q (w 0x15ec09080e3011a 0x19c43e2875f1022 0x8c65e88df0b36 0x6c472858911ce) (w 0x239444d80ce8077 0x2e64589405f8036 0xec419805f0432 0x166c33887bd12c2)) (q (w 0x16244738cbd11be 0x6c011881111ca 0x23942c488e709ce 0x139c14340238036) (w 0x23942c488e70046 0x151c47340238036 0x6c4728023067e 0x18b461e82368037))) (q (q (w 0x55c276402386e6 0x1a2428c84fd0952 0x20940fb88128077 0x23cc0fb893e80bf) (w 0xdfc028806c80ff 0x132c24f8a3680a3 0x265428e810512ce 0x29da036c3a1022e)) (q (w 0x3941c3408d869a 0x672057c5f7013f 0xca4037409f813e 0x44194882280df) (w 0x13dc018866d0776 0x3e410c81630416 0x33e00d823503d6 0xca40b1820b0021)))))))) (q (q (q (q (q (q (q (w 0x7ac07c894f12a6 0x139c23b801b046a 0x46067801b0cda 0x33c00884e700a1) (w 0x71413180088023 0x14600d81eb01ee 0x2841978d070bb1 0x8d41a680f9104a)) (q (w 0x9fc028866d003e 0xca428182170036 0x9fc028882303a2 0x46008801b04d2) (w 0x142067c4e10061 0x7ac412894f00de 0x33c23b801b046a 0x2202008c01b0022))) (q (q (w 0x12746fe863d0102 0x206273801080df 0x11dc4a785b500dd 0x1be04081eb0036) (w 0x6c27184771251 0x46008808100de 0xb6409f820b0489 0x204c17e8aee80df)) (q (w 0x19b413f819b00a2 0x146008801b046a 0xca45d2806f16fd 0x4400d823503d6) (w 0x199c4a7406f80a2 0x249c47c84e10336 0x8d4008805100de 0xe9c61540118036)))) (q (q (q (w 0x5e2028c397065e 0x47c12886131462 0x3e407b81c5139e 0xb400d866d0982) (w 0x9dc27a402d8d8a 0x1be09c85291aae 0xa02040c2110d0d 0xfc02c86ff0b6a)) (q (w 0x1a042f940598036 0x20602c8080819f 0x58c6cc8d670131 0x94430983970012) (w 0x3dc0e2828d023e 0x6c33683c501f2 0x19c43dd896d0d86 0x20449e89510b36))) (q (q (w 0x206008801b007e 0x2044a7805912a5 0x7143098d9880b3 0x20600d866d01f2) (w 0x208c24e85b50c41 0x316c53c85db0102 0x11c428b89611c1e 0xd4c15782b10bf6)) (q (w 0x2fec55487bd06c2 0x7c33889150fd2 0x6c18c84c104e2 0x2661d381bf0022) (w 0x24f440e811f0af5 0x4401f80f70b36 0x20206cc01b0cda 0xa3408f8397146a))))) (q (q (q (q (w 0x20600d866d01ee 0x76c29480b50ac5 0x3dc04c85d9100e 0x204411801b0cda) (w 0x16427383c501b2 0x2d667a88468133 0xa340fd839701fe 0xf1407b81c51186)) (q (w 0x26402c866d003e 0x62c18340d98036 0x140c42380ed99e6 0x3b2080c49d09f2) (w 0x29341b188471bba 0x26402c801f0202 0x6c2da85bf093a 0x176c25c869881db))) (q (q (w 0xff408485670286 0x31846fe800906d6 0x40628b81cf18b6 0x1c9438389590466) (w 0x1d6c3ae896d12c2 0x1ac15e83cd0eb2 0x19b400f80ed1002 0x4400d80590d06)) (q (w 0x26406c88250b6a 0xe9c0378866822f 0x16d42df811700df 0x2644a780990036) (w 0x2564080822a822f 0x25b44b087250e0e 0x1d643ad875d0ae6 0x1ac15e83cd136e)))) (q (q (q (w 0x19b400f80ed1002 0x16544a780590d06 0x6c01f893f022e 0x26406c88250022) (w 0x16544a785bf00de 0x2b2c04c801b022e 0x16427b803080b3 0xd3407f80c280df)) (q (w 0x202422d8abb0133 0x209400f80f901ee 0x6c02c803109c2 0x283400d406f80de) (w 0x16449c406f80de 0x30e03784e300de 0x138c06180591605 0x24e4018406f80de))) (q (q (w 0x1384412405980b2 0x13840f388668187 0x1bc00d882501b3 0x164271805909c2) (w 0x23f202cc01b141a 0x23ec016859b0102 0xfc05b88f911e6 0xb600880590036)) (q (w 0x16401683b91025 0x2dfa016c0310036 0x16426080c3016e 0x1b445a9402d805a) (w 0xa6c4a7805911f6 0xcb409d821d16de 0x24a4069866d02ea 0xfc07c84e711f6)))))) (q (q (q (q (q (w 0xb402c80110036 0x130427380ba8023 0x6c506802d0022 0x7a41a481448023) (w 0x49c0ee817101fe 0x93c3258c508037 0x24c008808904da 0x3943258872805b)) (q (w 0x24c044814b01c6 0x78c13240318022 0x38c0c780d7068a 0x82201fc26d0012) (w 0x19b41288c4d075a 0x2405385ac80b3 0x3e409c8171065e 0x142037c27f0cda))) (q (q (w 0xf7a028c66d01f2 0x22040c077041a 0x8541ef40a783d2 0x83c24040bb80ee) (w 0x34e07d81028187 0x2ec04084570861 0xb6400680770826 0x2fa006c0110126)) (q (w 0x3431381e9055a 0x21c25082d70c4a 0x9ea006c2d90126 0x58c01f40778cca) (w 0xfe13f828d04a2 0x42420185410645 0x20610184d909aa 0x87205dc12d0391)))) (q (q (q (w 0x29c205fc165171a 0x1d40118e450bba 0x1a0c1b18a8b147a 0x8e10183a10b32) (w 0x285a03acced1009 0xc8c52484c70fce 0x15142cc82030742 0x1d7c09286f081c7)) (q (w 0x19c43e281ad0126 0x22cc03088f1053a 0x58a030c0110d8a 0x21dc12e802d058a) (w 0x139c40d80610b2a 0xb6008856f01ea 0x127404982d11311 0x247a030c0110d8a))) (q (q (w 0xb60088933005a 0xb4076c24d1269 0xb6008891f1266 0x335c05985070a85) (w 0x1b1427388b31036 0x24b4008858b126a 0x4448f8933005a 0x16c4638008805b)) (q (w 0x94405d816301ca 0x24d4273881b023e 0x19b436280f503e6 0x345c28340f78022) (w 0x94405d81f10426 0x3ee33686c501ea 0xb446e808f01ed 0x444998937123e))))) (q (q (q (q (w 0x31142f886a6805b 0x174c2d481a70962 0x44362849d0822 0x24dc0b7802c811f) (w 0x484053402d8022 0x224018841300c6 0xc624e81e10126 0xb418c856f0006)) (q (w 0x24cc40d824d126a 0x18e0088283123e 0x24b4007c5a9001d 0x24cc40d8063014f) (w 0x2632031c011123e 0x1d8400481670816 0x355c24e8171106e 0x139c03140f78022))) (q (q (w 0x4448f893301da 0x16428b8a8e80c7 0xa341cb812d006a 0x24d405380598cda) (w 0xb4499881b049a 0x4448f806311ba 0x16a407b402d89ce 0x247c01680ec80c7)) (q (w 0xb627080111266 0x24cc0168ba51269 0x165c129402d8022 0x20c000817e814f) (w 0x66407f81ef0066 0x6288801b020e 0x93c0098d670011 0x22cc07a805b04da)))) (q (q (q (w 0x141c6f1401b8d8a 0x24540da8b310fc6 0x1b1400d834d12aa 0x433887c50ebe) (w 0x2409582aa8067 0x29dc1a6826d049e 0xe8407a8033108a 0xc6401840338002)) (q (w 0x53459d834881db 0x4a080c1270362 0x22cc059839b024a 0xcc43286c501da) (w 0x19c43e2875f0202 0x27cc4e980128067 0x1b1428881070352 0x1b14459857e81db))) (q (q (w 0x41e1a6805b0207 0x208c076880514ee 0x14a403041178432 0xcc4118117100e) (w 0xb1412e40338432 0x1862ca801b02c6 0x30603080c11279 0x10440618c4503e1)) (q (w 0x208c1c786c5093a 0xcc2ca85970182 0xce0088219005a 0x29dc1a68a030205) (w 0x1f8a060c6c50b56 0x4c6f0805b011a 0x186c06080b30a0e 0x23607686c51166))))))) (q (q (q (q (q (q (w 0x12740078b2f10bd 0x1f143af86c5011a 0x18a45e5408d8ce2 0x1674010855d033a) (w 0xac404d872e8183 0x29dc1e9835f06a2 0x19c43e2874f0742 0x2194294809e8137)) (q (w 0x16cc3ff80c10136 0x23449e8015108a 0x1f143af83a100f6 0x1eec4b687bd0f1e) (w 0x56016859d0ce2 0x7642af86290155 0x26c15783f70aba 0x14c251880507a6))) (q (q (w 0xe840df861b0fc2 0x1ef43c787c50ebe 0x236362859d0ce2 0x201424885b30fc1) (w 0x252433a881d0026 0x1d7c1d0807b1166 0x201c29486c50f8a 0x38400a8823011a)) (q (w 0x167433887bb12da 0x86401681bf0066 0xd346d24015802e 0x6c030883310a6) (w 0x6080800101f6 0x4472866d007d 0x60c09780088003 0xce07c80f500b6)))) (q (q (q (w 0x58c4f085d902c9 0x19b400f8033069a 0xcc047838e8067 0x4411881104fe) (w 0x41c48a40018022 0x3ec41983a7035e 0x19d4081403381da 0xcc429803f8a52)) (q (w 0x2c6c004403381f6 0x2ec08f820901ca 0xcc472866d025a 0xb42ce80f5078a) (w 0x3d406786a88067 0x23c40e407b8d8a 0x11ac38083f519de 0x1b140df88b30026))) (q (q (w 0xec1a8807b0bb6 0x14c251805b100a 0x1f8415782b7069a 0xe9c30d87e913c2) (w 0x1d7c00f8a1f0f7a 0xee2ce86710f8a 0x14a426b86450105 0x204401d88070bb2)) (q (w 0x9c400080331046 0xb410c8017002a 0x5607780308003 0xd400a40178632) (w 0x36b4139880e802b 0x27442d40318742 0x53a018c0310067 0x17bc04487f50452))))) (q (q (q (q (w 0xc601680310b2e 0x146406d80a70e01 0x2fec5548be108e2 0x25b43c783a70fd2) (w 0x1f143af8c030f76 0x19c43de8961077e 0xcc01dc02d0d06 0x14e00f89230067)) (q (w 0x16542cb80a90bdd 0x54018833f00a6 0x5600081bf005a 0x219466e82731089) (w 0xd447240318202 0x400a89270062 0x9402284c8802b 0x634118822d1492))) (q (q (w 0x1540e382b103fa 0xc012c9b101b6 0x1d3c3af81bf0742 0x25841df87c50e52) (w 0x56400086830f7a 0x167433887bb12da 0x86c2c94003805a 0x1c0446f8289082e)) (q (w 0x2f7c00985dd0de6 0x14ec27c8509030e 0x3fc25181971906 0x145c23885190fde) (w 0x2aa400f88330bf6 0x186c01d8dad17f6 0x25b43e2875f074e 0x1ef44b083bf0f76)))) (q (q (q (w 0xb4341859d0ce2 0x2b7c07980568063 0xd64298697093a 0x36c28b856f02c1) (w 0x94419883971552 0x19b40968a1f051a 0x1f143af80f9003e 0x116016859d0ce2)) (q (w 0x11447280310069 0x56400081bf0006 0x167433887bb12da 0x92018c02d002a) (w 0xf140df83a10096 0x1f14394874f0ebe 0x1a0c3de8961077e 0x1eec4b681590002))) (q (q (w 0xb400a859d0ce2 0x7c01940258062 0x5640188025067e 0x167433887bb12da) (w 0x401681bf002a 0xc7c0538a9c802b 0x1d3c01d818d038e 0x25841df878f0f8a)) (q (w 0x26c41d086830f7a 0xb433887bb12da 0xc670d8074804b 0x94403809301ed) (w 0x20640df89b10a2e 0x1eec4b6881f1046 0x19c43de89610062 0x201a012c001002a)))))) (q (q (q (q (q (w 0x204400f806f0076 0x1ef44b08031004a 0x206400081bf0ce2 0x258a012c015103e) (w 0x33746148805069a 0x2f8c40880d50a2e 0x222c1d381b51342 0x201c3f084af160e)) (q (w 0x92c04383ef1b1a 0x175c58286690822 0x16541c7824704fa 0x20640008683004a) (w 0x9600880151046 0x9400a80031031 0xec2ec832e8007 0x3e400f866d0142))) (q (q (w 0x942ce80031022 0x400a8819103e 0x37a2000c1bf005a 0x1b1428386a5091a) (w 0x3c49f400382c6 0x34c41ee40158b32 0x337442340258432 0xc6080817310ce)) (q (w 0x8fc13a8cdd1089 0x3c42b581f510ca 0x344a018c1010062 0x219c4738847003e) (w 0xc403b810102e6 0xaf461b4031804a 0x51c0848add055e 0x1e449f8e2b0012)))) (q (q (q (w 0xe8424e800f1962 0x337442380ff049a 0x18646e84033849a 0x18ac0488bd50172) (w 0x2a4c6588a41010a 0x200425180ff049a 0x211c0c28033036a 0x52019c24d19ba)) (q (w 0x35640094015849a 0x1e6449f800b1bba 0xbc0328801057a 0x3fc0af8171028e) (w 0x100c0938529049a 0x2bc49f400b8df6 0x1cf440087cb006e 0xd8c4768503057a))) (q (q (w 0x1bec201800b108e 0x5401988670a52 0xc40168025049a 0x522005c2230742) (w 0x4b402880b501fe 0x88a00ac8e7003e 0x940058015049a 0x208c12688248017)) (q (w 0x60008b0b0016 0x1ae42f586811921 0x20c28685170026 0x1eec162896d0006) (w 0x18400d867102c6 0x3242001c8b301ea 0x20c2f5851714ea 0x23cc05985070026))))) (q (q (q (q (w 0x19c43dd802912da 0x21541d780030b3a 0x3ec01f88b30442 0x2dc10c8da901ea) (w 0x2e00788f28007 0x16743388003014a 0x25405b88f9002e 0x2a009c02d0002)) (q (w 0x215437d8403179e 0x19c43dd8a110026 0x25401680170b3a 0x2e00080b711f2) (w 0x2354007805911e5 0x2dc47c80030016 0xe0008095005a 0x2e24e809304bd))) (q (q (w 0x2a007c0c7040d 0xebc08a8bfb0bf6 0x175a009c23b100e 0x16541c78ccd168a) (w 0xb6411d800f0026 0xc6408a86970da2 0xa440e40138022 0x2fec28b85fb05f2)) (q (w 0x167433883af15e2 0x204c08a88230026 0xb400080950006 0x204c41180950192) (w 0xa1a009c0030002 0xc40980130116 0x93447d40038002 0xc02f80b711f2)))) (q (q (q (w 0xa52000c001012a 0x35a001c1bb057a 0x2416781e901fa 0x132009c0d3050a) (w 0x4e06980130266 0x18e4583864d02b9 0x12742d481a70822 0x4e13f8012802b)) (q (w 0x1b4411c82c9000d 0x139c000400785b2 0x4342b583bc802f 0x2c2c00b88cd0d8a) (w 0x5440c0401b802e 0x145c5458493069a 0x156c4c485db1aa2 0x1a5c12a843b0a1e))) (q (q (w 0x44049849d0d06 0xfc408d8ad4804b 0x175c061888702ce 0x19a40d38411048e) (w 0x44049849d00fa 0x1a642ee86f28053 0x1c0c4b0896d005f 0x77a018c6830e0a)) (q (w 0x1b841f985b70f1a 0x19403380691b0e 0xce0498319000a 0x37c0ef87451565) (w 0xcc0a184bb01d6 0x1cc4397871d0062 0x20046928d0706c2 0x251c18c800504ae))))))))) (q (q (q (q (q (q (q (w 0x151404983a1093a 0x474014893f04b6 0x219c08783990d06 0x35ba019c14102f6) (w 0x14cc614849302a2 0x9401980358a2e 0xe84433817b021e 0xa4049849d00fa)) (q (w 0xce3418141023a 0xcc01bc52901ed 0xce0a0811d0126 0xbe4b087df005d) (w 0x2c543a3874f01ba 0xc6400286831562 0x29f4690403b8742 0x50a01fcbe30b02))) (q (q (w 0xd343818151151a 0x145c6148aab0926 0x3114032803f08c2 0x104412385d70802) (w 0xec49f85a9034e 0x5ec08789870732 0x251c18c868310ce 0x50408e83a1093a)) (q (w 0xa022c0110066 0xc8c400895f0eb2 0xd9c10181bd0212 0x24fc0048cd30c32) (w 0x18c0b880f7106e 0xcc02285291aae 0x12740a083a1023a 0x24fc10280a28007)))) (q (q (q (w 0x113c20184110a2e 0xdb42fc84b11312 0x3c66685fb1002 0xb64049800b001a) (w 0x251c18c80050d2e 0x2a4c4238503093a 0x2a9c43383af0da2 0x118c0b440338022)) (q (w 0x21ac07485fb1002 0x1d2c3a6879f0e12 0x2a4c6da849d1562 0x219c08781410da2) (w 0x1c1c0514045954e 0x26d40a185171002 0x19401f804b889e 0x10441238167188a))) (q (q (w 0x11403f85a9034e 0x6ac08783af0066 0x211c6da88670a06 0x23ec3688a93154e) (w 0x140a0849d0006 0xb400889470632 0xe00d8001002e 0x13fc2ef82930349)) (q (w 0x13c66d8c290a0a 0xe6401d40059516 0xa019c987021e 0x1c0094003849a) (w 0x3440208714800f 0x2934205834d0ce6 0x3a2009c4f91bba 0x1c1c28081d70972))))) (q (q (q (q (w 0x1a6201dc61b0eba 0x146401d8bdf18da 0x17f44b6896112b2 0x26dc3ac875b03fe) (w 0x1ac15e861b14aa 0x840098cf31002 0x318462d80d30012 0x1a0c4c380f9122e)) (q (w 0x640694013874e 0xabc0858097006a 0x36ac2ae872f1002 0x1d7c3c78a1f0c36) (w 0x30a43ef87db06a6 0x4c28b83070d72 0x1a0c4c383a71526 0x2a4a009c545122e))) (q (q (w 0x4c47d80198da2 0x1c24e8015127e 0xb42de88fb02f6 0x9c400d80010282) (w 0x5c433800311ce 0x2c024860e8027 0x19b404985bf0336 0x23ea005c6d1002a)) (q (w 0x6ac2818d0d03aa 0x239c4338013108e 0xc00d80170002 0x14a41304013849a) (w 0x2932020c8e70043 0xd8c022c50300a2 0x23ec00f8041108e 0x394c0c288e702d6)))) (q (q (q (w 0x5c00180130a52 0xefc37940038036 0x1d643ad896d12c2 0xd412b880100e6) (w 0xa403e893f004a 0x245c4a38683093a 0x43c1cc83af02da 0x1654016850111ce)) (q (w 0x145c25c82788027 0x69c1238065007e 0xb40098599127e 0x239c08780030b2a) (w 0x5c0bd801b10ce 0x14ea009c0010282 0x10d4209840b026a 0xebc087803500ca))) (q (q (w 0x1d3c01740358d06 0x50c06f8ab30e8e 0x24fc0128031006a 0x1a0c24e802900fa) (w 0xe641d78917128e 0x28f41b08867021e 0x1654473814102f6 0x89c55c4025805a)) (q (w 0x1f7c3ac874f04b2 0xfc28b89b11556 0x166449f81a7048e 0x5040168013004a) (w 0x43c00185950036 0x400b886711ce 0x166400a893e8027 0x6447d8013000e)))))) (q (q (q (q (q (w 0xdc00b802d0006 0x12003c0030b2a 0x1a0c1b18d0d0732 0x161d7810f0356) (w 0x145c6c38c410145 0x200429c844f08be 0xdb42fc8db50a06 0x50424e8ccd001a)) (q (w 0x6ac48b89470d2e 0xb64368884710ce 0x165416c800f0022 0x23ec36883af021e) (w 0x211c43388e7000a 0x12a006c947122e 0x19401f8db50a06 0x91c2eb8401188a))) (q (q (w 0x1fc24e81a70822 0x1447d800d0b32 0x504473810f075e 0x6ac48b89470b2a) (w 0x16008884710ce 0x2c2cc801500fd 0x6ac0028d1311f6 0x106a002c84710ce)) (q (w 0x336c614850509fe 0xe41b183a1147a 0x245c4a386830282 0xd8c02288e7108e) (w 0x61411d88fb0072 0x5040038847000a 0xb400d80170002 0x3c457b40058006)))) (q (q (q (w 0xe0018595000a 0xc00b8ba51251 0x253c03b89268007 0x2ac2002c003002e) (w 0xc3c3ff820313fa 0x14440f9890b11ca 0x162c49e81f70d82 0x6cc3418032800f)) (q (w 0x30a42ae803a8017 0x2c443ad83530f1e 0x1ffc4db8dab17fa 0x15144a18913061e) (w 0x1a0c4c3858b127a 0x140427d802d0366 0xe9c0028007070a 0x449381f711f2))) (q (q (w 0x3600b8003129e 0xd4c1578b11136d 0x145c2918c2900e2 0x13ec280800d19e6) (w 0x1a0c4c3891309f2 0x2c47282a30366 0x23e41d38007070a 0x44a1893d03ee)) (q (w 0x253c2c58927005a 0x3600280170006 0x1e440fc8afb0225 0x341c1a681290222) (w 0xe1400588e5001a 0x24f44a1802d000e 0xe9c00081b30b16 0x5c4a781f711f2))))) (q (q (q (q (w 0xc4328005124e 0x54c06640078022 0x1d9436c82f10956 0x2f3c4bb80470812) (w 0x1e7c384855d185a 0x1d2c3a680e70f1e 0x23940878ab10e8e 0x23e448986c103e6)) (q (w 0x24f42a2892703ee 0x344c1c2400b8b16 0x1400388450016 0xb443281b3074e) (w 0x249c0fb88f90002 0x1e0018017129e 0x194407881830479 0x7dc47c8043069a))) (q (q (w 0x2e294803d070a 0x121463884cf0ad9 0x311c09b80ad0012 0x6ec3ff848f032e) (w 0x17ec06e84ad0016 0x23941d08bd30102 0x23e44a189130002 0xb42c5893d0a8a)) (q (w 0xf41c2866508e6 0x253c0fb80070a52 0x140018927002e 0x1c00189270042) (w 0x14a436081ca8013 0x2fc198400b924e 0x239407c81390232 0x1400583850046)))) (q (q (q (w 0x1c0048845036e 0x244c0008141005a 0x24f433280f11286 0x253c0fb88f90b16) (w 0x6540018927002e 0x249c4a780f10cca 0x1384000c0170006 0x202413988468007)) (q (w 0x209405b88fb10ce 0x27441240058002 0x2002c003000a 0x1b2002c00509c6) (w 0x130443380cb16ae 0x239c1d0816f0432 0x129c41280b711f6 0x262d480bc800f))) (q (q (w 0x37740048c5f127d 0x145c26184c50a76 0x2e24e884711ce 0x38ac15e8241004d) (w 0x37645208147020a 0x23ec29d83e507f6 0x127442380ff016e 0x24071893e801b)) (q (w 0x1d7c3a7800d1bba 0xb400589590fbe 0xe840b782190982 0x1c41280b711f6) (w 0x211c000800511ce 0xc5c21740098006 0x188427885a900ba 0x122c2328d510a2a))))))) (q (q (q (w 0x20940428cf3018a 0x145c2fd80110946 0x20044b686b90896 0x1cf415782bd0f96) (w 0x5b41b1850311da 0x239c1d080070012 0x5bc10c86830982 0x2dc47d8001000a)) (q (w 0x72003c003104a 0x20044238825010a 0x2dc47d89951012 0x1c06c8001104a) (w 0x4412816f0432 0x42718003000a 0x13844a74003974a 0x9ca002c0030002))) (q (q (w 0x2df406588450406 0x13dc002858b127a 0x2c41d080010006 0x427180031046) (w 0x116c04c8844800f 0x48c015886516fa 0x3e400084f701e2 0x1c4728667003e)) (w 0xc2fa80050006 0x18a9f0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h44 h56 h58 h59 h63 h64 h80 h92 h100 h106 h112
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2678448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3915,(R u1 Z3 1),(R u1 Z3 1)⟩,Z944,(R Z1763 u106 106),(R Z2829 u56 56)⟩,⟨⟨(R u100 Z183 100),Z3992,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1109 85),(R u101 Z1999 101),Z3105⟩,⟨⟨Z499,Z4084,Z499,Z499⟩,Z1305,(R u42 Z2346 42),Z3428⟩,⟨Z722,Z1540,Z2617,Z3722⟩⟩,⟨⟨⟨Z35,Z3935,Z35,Z35⟩,Z989,(R u100 Z1848 100),Z2908⟩,⟨⟨Z300,Z4014,Z300,Z300⟩,(R u85 Z1159 85),(R u100 Z2056 100),Z3200⟩,⟨⟨Z542,Z4126,Z542,Z542⟩,(R (R Z1365 u28 28) u59 59),(R Z2404 u48 48),Z3508⟩,⟨(R Z771 u80 80),(R u63 Z1560 63),Z2675,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1034,(R u101 Z1892 101),(R u121 Z2936 121)⟩,⟨⟨(R Z403 u80 80),Z4036,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1213,Z2170,(R u112 Z3302 112)⟩,⟨⟨Z565,Z4152,Z565,Z565⟩,(R u85 Z1481 85),(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3569⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1603 u127 127),Z2691,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),(R u101 Z1938 101),(R Z2998 u106 106)⟩,⟨⟨Z465,Z4059,Z465,Z465⟩,Z1230,(R u44 (R u42 Z2226 42) 44),Z3325⟩,⟨Z650,Z1515,Z2583,Z3620⟩,⟨Z906,Z1659,(R Z2776 u56 56),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3920,(R u1 Z16 1),(R u1 Z16 1)⟩,Z956,(R Z1787 u36 36),(R Z2853 u127 127)⟩,⟨⟨(R u100 Z187 100),Z4002,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1129,(R u100 Z2043 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z512,Z4090,Z512,Z512⟩,(R Z1313 u58 58),(R u112 Z2359 112),Z3437⟩,⟨Z728,Z1544,Z2641,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3940,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1001,(R u100 Z1860 100),(R u57 Z2923 57)⟩,⟨⟨Z333,Z4020,Z333,Z333⟩,(R u85 Z1169 85),(R u57 (R u42 Z2070 42) 57),Z3206⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,Z1384,(R u112 Z2415 112),Z3515⟩,⟨(R Z775 u80 80),(R u63 Z1566 63),(R u100 Z2679 100),Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3959,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1039 u92 92),(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z408 1),Z4043,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1217,Z2188,(R u112 Z3306 112)⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4157,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,(R u85 Z1490 85),(R u121 Z2516 121),Z3575⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1628 u28 28) u64 64),Z2700,Z3868⟩⟩,⟨⟨⟨Z152,Z3979,Z152,Z152⟩,(R u21 Z1078 21),Z1957,(R u121 Z3039 121)⟩,⟨⟨Z473,Z4063,Z473,Z473⟩,(R u57 Z1239 57),Z2276,Z3331⟩,⟨(R Z669 u69 69),Z1519,Z2591,Z3651⟩,⟨Z923,(R u37 (R u1 Z1678 1) 37),Z2792,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,(R u100 Z1799 100),Z2887⟩,⟨⟨Z284,Z4006,Z284,Z284⟩,(R u21 Z1141 21),Z2047,(R u121 Z3138 121)⟩,⟨⟨Z522,Z4094,Z522,Z522⟩,(R Z1337 u92 92),(R u112 Z2371 112),Z3456⟩,⟨Z747,Z1548,Z2645,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1014 u28 28),(R u100 Z1867 100),(R u57 Z2928 57)⟩,⟨⟨Z346,Z4027,Z346,Z346⟩,Z1187,(R u121 Z2109 121),Z3210⟩,⟨⟨Z551,Z4143,Z551,Z551⟩,(R Z1391 u92 92),(R Z2434 u127 127),Z3524⟩,⟨Z782,Z1580,(R u100 Z2683 100),Z3833⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3964,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z437 65),Z4047,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,Z2213,(R u112 Z3310 112)⟩,⟨⟨Z618,(R Z4163 u56 56),Z618,Z618⟩,Z1503,Z2547,Z3589⟩,⟨Z894,Z1634,(R u37 (R u21 Z2720 21) 37),Z3876⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3984,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1085 21),(R u37 Z1972 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u42 Z478 42),Z4071,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3341⟩,⟨Z684,Z1529,Z2598,Z3668⟩,⟨Z927,(R u101 (R u65 Z1704 65) 101),Z2796,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,(R u65 Z27 65),(R u65 Z27 65)⟩,Z982,Z1809,Z2903⟩,⟨⟨Z291,(R Z4010 u56 56),Z291,Z291⟩,Z1154,(R u112 Z2052 112),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z532,Z4098,Z532,Z532⟩,Z1341,(R u63 Z2398 63),Z3467⟩,⟨Z762,Z1554,Z2651,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3948,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R u37 (R Z1888 u5 5) 37),(R u121 Z2932 121)⟩,⟨⟨(R Z352 u69 69),Z4031,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1194,(R u44 (R u42 Z2130 42) 44),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z557,Z4148,Z557,Z557⟩,(R u21 Z1449 21),(R u112 (R Z2482 u108 108) 112),Z3563⟩,⟨Z791,Z1587,(R u100 Z2687 100),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3968,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1064 85),(R u101 Z1933 101),(R u121 Z2976 121)⟩,⟨⟨(R u65 Z447 65),Z4052,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1226,(R Z2219 u108 108),Z3319⟩,⟨(R Z643 u5 5),Z1511,(R Z2562 u58 58),Z3614⟩,⟨Z899,(R (R Z1655 u80 80) u92 92),(R u101 (R u85 Z2746 85) 101),Z3881⟩⟩,⟨⟨⟨Z178,Z3988,Z178,Z178⟩,(R u85 Z1105 85),(R u101 Z1995 101),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z488,(R Z4075 u56 56),Z488,Z488⟩,(R u121 Z1274 121),Z2329,Z3412⟩,⟨Z715,Z1536,Z2610,Z3713⟩,⟨Z932,(R u100 Z1750 100),Z2804,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3916,(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,Z1765,Z2838⟩,⟨⟨Z184,Z3997,Z184,Z184⟩,(R u85 Z1110 85),(R u101 Z2000 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z502,Z4087,Z502,Z502⟩,(R (R Z1310 u28 28) u58 58),(R u42 Z2348 42),Z3432⟩,⟨(R Z723 u80 80),Z1541,(R Z2618 u59 59),Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3936 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,(R u100 Z1850 100),Z2909⟩,⟨⟨Z308,Z4017,Z308,Z308⟩,(R u85 Z1166 85),(R u112 Z2057 112),Z3203⟩,⟨⟨Z543,Z4127,Z543,Z543⟩,(R (R Z1366 u28 28) u59 59),(R u112 Z2409 112),Z3509⟩,⟨(R Z772 u80 80),Z1561,(R u100 Z2676 100),Z3810⟩⟩,⟨⟨⟨Z88,Z3956,Z88,Z88⟩,(R Z1036 u92 92),(R u101 Z1894 101),(R u121 Z2937 121)⟩,⟨⟨(R Z404 u80 80),Z4037,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1214,(R u44 Z2175 44),Z3303⟩,⟨⟨(R Z586 u28 28),(R Z4154 u56 56),(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1482 85),(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3570⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1605 u127 127),(R u100 Z2692 100),Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u101 Z1939 101),(R u121 Z3027 121)⟩,⟨⟨(R u42 Z469 42),Z4060,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1231,(R u44 (R u42 Z2227 42) 44),Z3326⟩,⟨Z651,Z1516,Z2588,Z3642⟩,⟨Z920,(R u37 (R u1 Z1666 1) 37),(R Z2777 u56 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z967,(R u100 Z1796 100),(R Z2854 u127 127)⟩,⟨⟨Z188,Z4003,Z188,Z188⟩,(R u21 Z1130 21),(R u100 Z2044 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z513,Z4091,Z513,Z513⟩,(R (R Z1314 u28 28) u58 58),Z2365,Z3447⟩,⟨Z730,Z1545,Z2642,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3941,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1010 u28 28),(R u100 Z1863 100),(R u57 Z2924 57)⟩,⟨⟨Z334,Z4021,Z334,Z334⟩,(R u85 Z1170 85),(R u57 (R u42 Z2074 42) 57),Z3207⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,(R Z1388 u92 92),(R u112 Z2417 112),Z3517⟩,⟨Z778,(R u63 Z1569 63),Z2680,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3961,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1040 u92 92),(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z417 1),Z4044,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1218,(R Z2196 u59 59),(R u112 Z3307 112)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4158,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u85 Z1493 85),Z2537,Z3577⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3873⟩⟩,⟨⟨⟨Z158,Z3981,Z158,Z158⟩,(R u21 Z1080 21),Z1958,(R u121 Z3040 121)⟩,⟨⟨(R u42 Z474 42),Z4065,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3333⟩,⟨(R Z670 u69 69),Z1520,Z2592,Z3661⟩,⟨Z924,(R u101 (R u65 Z1692 65) 101),Z2793,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R u100 Z1800 100),Z2888⟩,⟨⟨Z285,Z4007,Z285,Z285⟩,(R u21 Z1142 21),(R u112 (R u100 Z2048 100) 112),(R u121 Z3150 121)⟩,⟨⟨Z524,(R Z4095 u56 56),Z524,Z524⟩,(R Z1338 u92 92),Z2375,Z3460⟩,⟨Z748,Z1550,Z2646,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3945,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1015 u28 28),(R (R u100 Z1868 100) u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z347 u69 69),Z4028,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1188,(R u44 (R u42 Z2118 42) 44),(R u63 Z3226 63)⟩,⟨⟨Z554,(R Z4144 u56 56),Z554,Z554⟩,(R Z1392 u92 92),(R u112 Z2464 112),Z3525⟩,⟨Z783,Z1582,Z2684,Z3835⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3965,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u121 Z2945 121)⟩,⟨⟨(R u65 Z441 65),Z4048,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1223,Z2214,(R Z3312 u127 127)⟩,⟨⟨Z619,Z4165,Z619,Z619⟩,Z1504,Z2551,Z3591⟩,⟨Z896,Z1641,(R u101 (R u85 Z2736 85) 101),Z3878⟩⟩,⟨⟨⟨Z175,Z3985,Z175,Z175⟩,(R u21 Z1086 21),(R u101 Z1985 101),Z3089⟩,⟨⟨(R u42 Z479 42),Z4072,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3349⟩,⟨Z694,Z1530,Z2601,Z3670⟩,⟨Z928,Z1712,Z2797,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,Z983,Z1811,Z2904⟩,⟨⟨Z293,Z4011,Z293,Z293⟩,(R u85 Z1156 85),Z2053,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z534,Z4099,Z534,Z534⟩,Z1352,(R u63 Z2399 63),Z3488⟩,⟨Z767,(R u63 Z1557 63),Z2656,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3951,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1025,(R u101 Z1889 101),(R u121 Z2933 121)⟩,⟨⟨(R Z400 u80 80),Z4032,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1196,(R u44 (R u42 Z2132 42) 44),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z558,Z4149,Z558,Z558⟩,(R u21 Z1452 21),(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3564⟩,⟨Z794,Z1591,Z2688,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3971,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),(R u101 Z1934 101),(R u121 Z2977 121)⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,Z1227,(R Z2220 u108 108),Z3321⟩,⟨Z645,Z1512,(R Z2563 u58 58),Z3615⟩,⟨Z901,(R Z1656 u80 80),Z2753,Z3882⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3989,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z491,Z4076,Z491,Z491⟩,(R u121 Z1277 121),(R u42 Z2335 42),Z3424⟩,⟨(R Z718 u80 80),Z1537,Z2613,Z3715⟩,⟨Z936,(R u100 Z1751 100),Z2806,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3918,(R u1 Z7 1),(R u1 Z7 1)⟩,Z946,Z1782,Z2839⟩,⟨⟨(R u100 Z185 100),Z3998,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1111 85),Z2009,(R u57 Z3111 57)⟩,⟨⟨(R Z507 u106 106),Z4088,(R Z507 u106 106),(R Z507 u106 106)⟩,(R (R Z1311 u28 28) u58 58),Z2349,Z3433⟩,⟨Z724,Z1542,(R Z2619 u59 59),Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3937,(R u1 Z38 1),(R u1 Z38 1)⟩,Z995,(R u100 Z1851 100),Z2910⟩,⟨⟨Z309,Z4018,Z309,Z309⟩,(R u85 Z1167 85),Z2064,Z3204⟩,⟨⟨Z544,Z4128,Z544,Z544⟩,(R Z1367 u59 59),(R u112 Z2412 112),Z3510⟩,⟨(R Z773 u80 80),(R u63 Z1562 63),Z2677,Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3957 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1037 u92 92),(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨⟨(R Z405 u80 80),Z4040,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1215,(R u44 Z2177 44),(R u112 Z3304 112)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4155 u56 56),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u85 Z1487 85),(R u57 Z2490 57),Z3572⟩,⟨(R u21 (R u1 Z849 1) 21),Z1606,(R u100 Z2693 100),Z3864⟩⟩,⟨⟨⟨Z141,(R Z3977 u56 56),Z141,Z141⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),(R u121 Z3028 121)⟩,⟨⟨Z471,(R Z4061 u56 56),Z471,Z471⟩,Z1232,(R u44 Z2233 44),Z3327⟩,⟨Z657,Z1517,Z2589,Z3644⟩,⟨Z921,(R u37 (R u1 Z1672 1) 37),Z2790,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,(R u100 Z1797 100),(R Z2856 u127 127)⟩,⟨⟨Z261,Z4004,Z261,Z261⟩,(R u21 Z1131 21),(R u112 Z2045 112),(R u57 Z3124 57)⟩,⟨⟨Z517,Z4092,Z517,Z517⟩,(R Z1335 u92 92),(R u112 Z2369 112),Z3452⟩,⟨Z731,Z1546,Z2643,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3942,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1011 u28 28),(R (R u100 Z1865 100) u108 108),(R u57 Z2925 57)⟩,⟨⟨Z335,Z4024,Z335,Z335⟩,(R u85 Z1171 85),(R u121 Z2102 121),Z3208⟩,⟨⟨Z548,Z4141,Z548,Z548⟩,(R Z1389 u92 92),Z2421,Z3519⟩,⟨Z779,(R u63 Z1571 63),(R u100 Z2681 100),Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3962,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121)⟩,⟨⟨Z429,Z4045,Z429,Z429⟩,Z1219,Z2207,Z3308⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4159,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,Z1500,Z2541,Z3578⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1631 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3874⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3982,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1081 21),(R u37 Z1969 37),(R u121 Z3041 121)⟩,⟨⟨(R u42 Z475 42),Z4066,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u57 Z1245 57),Z2299,Z3337⟩,⟨Z671,Z1521,Z2593,Z3663⟩,⟨Z925,(R u101 (R u65 Z1698 65) 101),Z2794,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R u100 Z1801 100),Z2899⟩,⟨⟨Z287,Z4008,Z287,Z287⟩,(R u21 Z1143 21),(R u100 Z2049 100),(R Z3155 u127 127)⟩,⟨⟨Z529,(R Z4096 u56 56),Z529,Z529⟩,Z1339,(R Z2380 u106 106),Z3463⟩,⟨Z749,Z1551,Z2647,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1018,(R (R u100 Z1869 100) u108 108),(R u121 Z2930 121)⟩,⟨⟨(R Z348 u69 69),Z4029,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1190,(R u44 (R u42 Z2121 42) 44),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z555,Z4145,Z555,Z555⟩,Z1393,(R u112 Z2469 112),Z3540⟩,⟨Z785,Z1584,(R u100 Z2685 100),Z3837⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3966,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1224,(R Z2217 u108 108),Z3317⟩,⟨Z621,Z1506,Z2554,Z3596⟩,⟨Z897,(R (R Z1653 u80 80) u92 92),(R u101 (R u85 Z2742 85) 101),Z3879⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3986,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R Z3099 u108 108)⟩,⟨⟨Z480,Z4073,Z480,Z480⟩,(R u121 Z1268 121),(R u101 Z2322 101),Z3351⟩,⟨Z697,Z1532,Z2606,Z3708⟩,⟨Z929,(R u42 Z1729 42),Z2802,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3933,(R u65 Z32 65),(R u65 Z32 65)⟩,Z985,Z1817,Z2906⟩,⟨⟨(R Z296 u69 69),Z4012,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1157 85),(R u112 (R u100 Z2054 100) 112),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z539,Z4100,Z539,Z539⟩,(R (R Z1363 u28 28) u59 59),(R u63 Z2401 63),Z3491⟩,⟨Z768,Z1558,Z2662,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3953,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1028,(R u101 Z1890 101),(R u121 Z2934 121)⟩,⟨⟨(R Z401 u80 80),Z4034,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1199,(R u42 Z2135 42),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z559,(R Z4150 u56 56),Z559,Z559⟩,Z1470,(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3566⟩,⟨Z830,Z1596,(R u100 Z2689 100),Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3973,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u121 Z2979 121)⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,Z1228,(R Z2221 u108 108),Z3322⟩,⟨Z647,Z1513,(R Z2565 u58 58),Z3616⟩,⟨Z903,(R (R Z1657 u80 80) u92 92),Z2770,Z3883⟩⟩,⟨⟨⟨Z181,Z3990,Z181,Z181⟩,(R u85 Z1107 85),(R u101 Z1997 101),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,(R u121 Z1280 121),(R u42 Z2336 42),Z3425⟩,⟨(R Z719 u80 80),Z1538,(R Z2615 u59 59),Z3716⟩,⟨Z941,(R u100 Z1754 100),(R u63 Z2823 63),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3919,(R u1 Z10 1),(R u1 Z10 1)⟩,Z954,Z1785,Z2842⟩,⟨⟨(R u100 Z186 100),Z4001,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1112 85),(R u112 (R u100 Z2042 100) 112),(R u57 Z3112 57)⟩,⟨⟨(R Z510 u106 106),Z4089,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R Z1312 u28 28) u58 58),(R u112 Z2358 112),Z3434⟩,⟨Z725,Z1543,Z2630,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3938,(R u1 Z39 1),(R u1 Z39 1)⟩,Z996,(R u100 Z1854 100),Z2911⟩,⟨⟨Z331,Z4019,Z331,Z331⟩,(R u85 Z1168 85),(R u57 (R u42 Z2067 42) 57),Z3205⟩,⟨⟨Z545,(R Z4129 u56 56),Z545,Z545⟩,Z1378,(R u112 Z2413 112),Z3512⟩,⟨(R Z774 u80 80),(R u63 Z1563 63),Z2678,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3958,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,(R u101 Z1896 101),(R u121 Z2939 121)⟩,⟨⟨Z406,Z4042,Z406,Z406⟩,Z1216,(R u44 Z2179 44),Z3305⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4156,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u85 Z1488 85),Z2511,Z3574⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1627 u28 28),Z2695,Z3866⟩⟩,⟨⟨⟨Z146,Z3978,Z146,Z146⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u121 Z3029 121)⟩,⟨⟨(R u42 Z472 42),Z4062,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1235,(R u44 (R u42 Z2239 42) 44),Z3328⟩,⟨(R Z666 u69 69),Z1518,Z2590,Z3645⟩,⟨Z922,(R u37 (R u1 Z1677 1) 37),Z2791,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u100 Z1798 100),(R Z2858 u127 127)⟩,⟨⟨Z262,Z4005,Z262,Z262⟩,(R u21 Z1133 21),(R u112 Z2046 112),(R u121 Z3137 121)⟩,⟨⟨Z518,Z4093,Z518,Z518⟩,(R Z1336 u92 92),(R u112 Z2370 112),Z3454⟩,⟨Z733,Z1547,Z2644,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3943,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1013 u28 28),(R (R u100 Z1866 100) u108 108),(R u57 Z2927 57)⟩,⟨⟨Z344,Z4026,Z344,Z344⟩,Z1182,(R u121 Z2106 121),Z3209⟩,⟨⟨Z550,Z4142,Z550,Z550⟩,(R Z1390 u92 92),Z2426,Z3521⟩,⟨Z780,(R u63 Z1572 63),Z2682,Z3830⟩⟩,⟨⟨⟨Z113,Z3963,Z113,Z113⟩,(R u21 Z1044 21),Z1905,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z434 65),(R Z4046 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,Z2211,(R u112 Z3309 112)⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4162 u56 56),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,Z1501,Z2545,Z3579⟩,⟨Z883,(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3875⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,(R u21 Z1083 21),(R u37 Z1970 37),Z3052⟩,⟨⟨Z476,Z4069,Z476,Z476⟩,(R u57 Z1248 57),(R u101 Z2304 101),Z3339⟩,⟨Z677,Z1527,Z2594,Z3665⟩,⟨Z926,(R u101 (R u65 Z1703 65) 101),Z2795,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z980,Z1808,Z2901⟩,⟨⟨Z288,(R Z4009 u56 56),Z288,Z288⟩,(R u21 Z1144 21),(R u112 Z2051 112),Z3158⟩,⟨⟨Z531,Z4097,Z531,Z531⟩,(R Z1340 u92 92),Z2382,Z3465⟩,⟨Z761,Z1553,Z2649,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1021,(R (R u100 Z1870 100) u108 108),(R u121 Z2931 121)⟩,⟨⟨(R Z349 u69 69),(R Z4030 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1193,(R u44 (R u42 Z2128 42) 44),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z556,Z4146,Z556,Z556⟩,Z1447,(R u112 Z2475 112),Z3545⟩,⟨Z789,Z1585,Z2686,Z3841⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3967,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u121 Z2974 121)⟩,⟨⟨(R u65 Z446 65),Z4051,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,(R Z2218 u108 108),Z3318⟩,⟨Z622,Z1507,Z2557,Z3598⟩,⟨Z898,(R Z1654 u92 92),(R u101 (R u85 Z2745 85) 101),Z3880⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3987,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1104 85),(R u101 Z1987 101),(R Z3100 u92 92)⟩,⟨⟨Z486,Z4074,Z486,Z486⟩,(R u121 Z1271 121),Z2325,Z3403⟩,⟨Z704,Z1533,Z2607,Z3710⟩,⟨Z930,(R u42 Z1732 42),Z2803,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3934,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z988,(R u100 Z1845 100),Z2907⟩,⟨⟨(R Z298 u69 69),Z4013,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1158 85),(R u112 (R u100 Z2055 100) 112),(R Z3183 u58 58)⟩,⟨⟨Z541,Z4125,Z541,Z541⟩,(R (R Z1364 u28 28) u59 59),(R u63 Z2402 63),Z3495⟩,⟨Z769,Z1559,Z2674,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3954,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1031,(R u101 Z1891 101),(R u121 Z2935 121)⟩,⟨⟨Z402,Z4035,Z402,Z402⟩,(R Z1206 u56 56),(R (R u42 Z2142 42) u58 58),Z3301⟩,⟨⟨Z564,Z4151,Z564,Z564⟩,(R u85 Z1475 85),(R u112 (R Z2485 u80 80) 112),Z3568⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1601 u127 127),(R u100 Z2690 100),Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R u121 Z2981 121)⟩,⟨⟨(R u42 Z463 42),Z4058,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1229,Z2222,Z3323⟩,⟨Z648,Z1514,(R Z2567 u58 58),Z3619⟩,⟨Z904,(R (R Z1658 u80 80) u92 92),Z2771,Z3886⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3991,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1108 85),(R u101 Z1998 101),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z497,Z4083,Z497,Z497⟩,Z1288,Z2339,Z3427⟩,⟨(R Z720 u80 80),Z1539,(R Z2616 u59 59),Z3719⟩,⟨Z943,Z1757,(R u63 Z2824 63),(R Z3914 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

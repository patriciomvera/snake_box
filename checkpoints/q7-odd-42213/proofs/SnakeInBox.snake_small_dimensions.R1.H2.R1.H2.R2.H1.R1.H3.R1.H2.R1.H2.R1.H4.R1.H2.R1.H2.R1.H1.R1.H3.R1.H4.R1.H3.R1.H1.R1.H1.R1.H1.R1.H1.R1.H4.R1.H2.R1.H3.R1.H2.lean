import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12215148598) (lf 57349) (lf 57349)) (lf 88858040197222780681601030) (lf 100949364644900102929432590) (lf 114248139091603012690067514)) (node (node (lf 92919001325701) (lf 15033983072) (lf 92919001325701) (lf 92919001325701)) (lf 4228243471) (lf 14564368537) (lf 3227941)) (node (lf 117108525670533) (lf 101717107974313) (lf 141302345490641) (lf 3391829)) (node (lf 10403111055) (lf 15369674949) (lf 8389501005) (lf 3473789))) (node (node (node (lf 1409392645) (lf 16912449571) (lf 1409392645) (lf 1409392645)) (lf 26940786663461) (lf 6510223377) (lf 141304358756543)) (node (node (lf 9731956871) (lf 15772319828) (lf 9731956871) (lf 9731956871)) (lf 26941189333009) (lf 8389402715) (lf 3326251)) (node (lf 118207768879251) (lf 12819341499) (lf 59930162274341) (lf 3342687)) (node (lf 2214797329) (lf 15503777927) (lf 7449731119) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 138549740404776) (lf 4764803079) (lf 4764803079)) (lf 8560118005452542083208) (lf 5704933397) (lf 3195139)) (node (node (lf 7674638256168252850312) (lf 16644833376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318457376912) (lf 1826911) (lf 3391803)) (node (lf 10330320810210796666888) (lf 69823216705591) (lf 131407143297191) (lf 3539301)) (node (lf 417827) (lf 1044953874094915720) (lf 1657385143260479536) (lf 10201096216))) (node (node (node (lf 13745036271623) (lf 13087719478) (lf 13745036271623) (lf 13745036271623)) (lf 11879686309) (lf 999917878962077846) (lf 3178765)) (node (node (lf 46732801155093) (lf 16912449643) (lf 46732801155093) (lf 46732801155093)) (lf 12148056213) (lf 15101321431) (lf 3211591)) (node (lf 10537361555) (lf 21475229728) (lf 15638257833) (lf 3539313)) (node (lf 95119098552453) (lf 7315529805) (lf 2072789) (lf 10469531676)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 14966972615) (lf 17249050813)) (node (node (lf 10268844169) (lf 1925187) (lf 10268844169) (lf 10268844169)) (lf 12819243183) (lf 136904298930329) (lf 3227943)) (node (lf 30238247673875) (lf 136901614297257) (lf 1153045214564909216) (lf 3539285)) (node (lf 14966841499) (lf 8412670172895966150788) (lf 110016824868412175078228012) (lf 3383707))) (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 123709085573265) (lf 1153061708313116862)) (node (node (lf 13892706439) (lf 123159664394326) (lf 13892706439) (lf 13892706439)) (lf 3288703017) (lf 8389353501) (lf 3375413)) (node (lf 100615582834823) (lf 103916399665309) (lf 13134568224772871192612) (lf 3473761)) (node (lf 10805813393) (lf 14027382981) (lf 140203773452495) (lf 125353990062096))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 1761367) (lf 3293443)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 69825498701911) (lf 3375425)) (node (lf 1261025489527668744) (lf 140200551866551) (lf 127558852591782) (lf 3457383)) (node (lf 1351717) (lf 745549) (lf 1007715) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 125356540198966) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 136903762043093) (lf 3391763)) (node (node (lf 86321931657363) (lf 16913465468) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973036711974) (lf 140202699612375) (lf 3162443)) (node (lf 14698111123) (lf 680003) (lf 16712016041) (lf 3473779)) (node (lf 99517413499013) (lf 14027432133) (lf 1745077) (lf 123155772080156)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 16040714383) (lf 69826438225983)) (node (node (lf 86321394720901) (lf 16913031292) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 778331) (lf 3408169)) (node (lf 47832447000599) (lf 136901614280857) (lf 6913040483) (lf 3473751)) (node (lf 999903581619568790) (lf 56630687883271) (lf 1067481769849749676) (lf 3506559))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (lf 10920940888539839889416) (lf 15101206673) (lf 141304358969569)) (node (node (lf 82209907356971112272592904) (lf 15772336214) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288670225) (lf 8389402701) (lf 3506485)) (node (lf 14429642899) (lf 139100905906333) (lf 57731273252903) (lf 3228003)) (node (lf 15100813457) (lf 15638143175) (lf 1076488969238724782) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 125356405981236) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 1540278906820018198) (lf 3449251)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 12913153249393756520526) (lf 3506497)) (node (lf 119309428007061) (lf 17114325175) (lf 57731273498665) (lf 3342701)) (node (lf 55528894308389) (lf 1679555) (lf 811059) (lf 15771828248))) (node (node (node (lf 92918464454791) (lf 16644489270) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 123709622509721) (lf 3277079)) (node (lf 117108525670547) (lf 11437260579116744491030) (lf 14967038159) (lf 3293515)) (node (lf 86322065875085) (lf 1613893) (lf 876643) (lf 3449251)) (node (lf 1368103) (lf 5436465223) (lf 17249018041) (lf 16644276252)))) (node (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 53331750412305) (lf 1720444884026638398)) (node (node (lf 95118293049477) (lf 123159530176596) (lf 95118293049477) (lf 95118293049477)) (lf 16040452239) (lf 8255135771) (lf 3195179)) (node (lf 10256777027746147745798) (lf 1116994424628641944) (lf 57731139264549) (lf 3293533)) (node (lf 2214830105) (lf 15503843527) (lf 7449927759) (lf 92368640737296))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128105521160359) (lf 6107619411) (lf 141304291852512)) (node (node (lf 114910844559501) (lf 125359358771296) (lf 114910844559501) (lf 114910844559501)) (lf 97318524493969) (lf 5704884253) (lf 3424567)) (node (lf 14429905047) (lf 8523341883) (lf 13208364209916567371814) (lf 3391845)) (node (lf 123705863905425) (lf 15638143185) (lf 7449747505) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 16644472884) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 122060287959238) (lf 3178761)) (node (node (lf 29139004497941) (lf 138553901154406) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 140202833862875) (lf 3227973)) (node (lf 7969822186296669536392) (lf 21475344432) (lf 15638257893) (lf 3408241)) (node (lf 55528357404677) (lf 1053962173398220994) (lf 2040037) (lf 10940022812))) (node (node (node (lf 11342520455) (lf 14228676692) (lf 11342520455) (lf 11342520455)) (lf 4228259887) (lf 15101272277) (lf 3473689)) (node (lf 99516071190661) (lf 104465954168998) (lf 6510338129) (lf 3211601)) (node (lf 846764701413228684) (lf 11953940561512599404548) (lf 1941613) (lf 3375485)) (node (lf 56628540153895) (lf 7449731143) (lf 8389615707) (lf 11275624488))))) (node (node (node (node (node (lf 155655) (lf 1597475) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 14027448519) (lf 2072701)) (node (node (lf 10268778629) (lf 15301640259) (lf 10268778629) (lf 10268778629)) (lf 7449600047) (lf 136903762026649) (lf 3309861)) (node (lf 117110136348821) (lf 101717107974297) (lf 141302345490593) (lf 3424597)) (node (lf 12819062935) (lf 14295801989) (lf 8389500973) (lf 3506557))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 12396644407632502292496) (lf 140754603065566)) (node (node (lf 11745239183) (lf 16644735060) (lf 11745239183) (lf 11745239183)) (lf 3288719401) (lf 6510305309) (lf 3457325)) (node (lf 10268893319) (lf 12685107355) (lf 13134568226422340206660) (lf 3375457)) (node (lf 6509830169) (lf 127008023109831) (lf 69826438291535) (lf 116557896908816))) (node (node (node (lf 2617368583) (lf 139649252048936) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 5704818709) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318323159184) (lf 53332690034775) (lf 3211583)) (node (lf 1261025489527685140) (lf 69823216672815) (lf 130857454854342) (lf 3359079)) (node (lf 811043) (lf 1044953874766020744) (lf 1657385143260282928) (lf 13087473688))) (node (node (node (lf 22541666164743) (lf 116560447045686) (lf 22541666164743) (lf 22541666164743)) (lf 12685025453) (lf 122060220711062) (lf 3326223)) (node (node (lf 46732801187861) (lf 16913358972) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 140202833862863) (lf 3227975)) (node (lf 12550643867) (lf 1597507) (lf 16712016101) (lf 3359091)) (node (lf 125905692598437) (lf 630853) (lf 2072757) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 16040714439) (lf 140754468831420)) (node (node (lf 11342585993) (lf 2031683) (lf 11342585993) (lf 11342585993)) (lf 11879702671) (lf 16711884953) (lf 3309863)) (node (lf 47830433718291) (lf 136901614297241) (lf 1153045214564843680) (lf 3359063)) (node (lf 14966841487) (lf 1630279) (lf 139104127590605) (lf 3408255))) (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 57727649128457) (lf 15101206733) (lf 140203706269886)) (node (node (lf 13892968591) (lf 125358687682646) (lf 13892968591) (lf 13892968591)) (lf 26941055115281) (lf 6510256205) (lf 3391797)) (node (lf 118207768879239) (lf 139100906021021) (lf 13134568226422339960868) (lf 3490145)) (node (lf 15100813469) (lf 14564253893) (lf 140203773452463) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 116560312827956) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 52232641372183) (lf 3326211)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 69825498701903) (lf 3408193)) (node (lf 101715094462613) (lf 17114325179) (lf 130857387475110) (lf 3506535)) (node (lf 29140078370853) (lf 745551) (lf 1007699) (lf 125354526933016))) (node (node (node (lf 9739988966106397196292) (lf 126456051843126) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906218149) (lf 119311441764505) (lf 3522835)) (node (node (lf 99516071190675) (lf 17047683198) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036711958) (lf 14967070935) (lf 3195211)) (node (lf 1286173) (lf 811075) (lf 1117020816129425576) (lf 3506547)) (node (lf 125905692565637) (lf 15906480269) (lf 1135043460841767092) (lf 125354795368476)))) (node (node (node (node (lf 1335443) (lf 15301640227) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 8781650092566125265038) (lf 1720444884832075870)) (node (node (lf 112709673787525) (lf 17046683715) (lf 112709673787525) (lf 112709673787525)) (lf 16040452263) (lf 745555) (lf 3424553)) (node (lf 47832446984211) (lf 136901614182553) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 999903581619568782) (lf 12027664488512300269574) (lf 1135037413930401964) (lf 3539327))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 1008921229322190992) (lf 141304224751841)) (node (node (lf 82209907429036952849072140) (lf 16644751446) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 401449) (lf 6510190621) (lf 3522869)) (node (lf 118209782145171) (lf 1135011022429913260) (lf 61029808365639) (lf 3309923)) (node (lf 88521223381137) (lf 14564253833) (lf 1144045712696787118) (lf 139647641436176))) (node (node (node (lf 11208351879) (lf 126455917625396) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 1540282755446259734) (lf 3514795)) (node (node (lf 29138736029715) (lf 15435915366) (lf 29138736029715) (lf 29138736029715)) (lf 169328347856932) (lf 12913288357932669026382) (lf 3522881)) (node (lf 6789122479188201341064) (lf 17114325167) (lf 7047274537) (lf 3285391)) (node (lf 55528088969221) (lf 1695939) (lf 679987) (lf 16644243480))) (node (node (node (lf 9731907719) (lf 138550679928886) (lf 9731907719) (lf 9731907719)) (lf 8707709976289488437388) (lf 16711885015) (lf 3375385)) (node (lf 86321931657349) (lf 105015777091751) (lf 17114587351) (lf 3342667)) (node (lf 6936696433977169445004) (lf 55531042086981) (lf 1007723) (lf 3187075)) (node (lf 30239724216359) (lf 6376005711) (lf 141303956185273) (lf 138548935098396)))) (node (node (node (node (lf 1409359877) (lf 1335403) (lf 1409359877) (lf 1409359877)) (lf 8486285992611741450374) (lf 5436465169) (lf 14093884496544365527102)) (node (node (lf 112710479093893) (lf 125358553464916) (lf 112710479093893) (lf 112710479093893)) (lf 8781505959783715618958) (lf 14967070875) (lf 3244331)) (node (lf 10256777044238822162438) (lf 1116994424494424216) (lf 59930162520101) (lf 3342685)) (node (lf 53328528777241) (lf 13893165191) (lf 7449927727) (lf 98965710602256))) (node (node (node (lf 1105927) (lf 11275165736) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 5839151123) (lf 141304157634784)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318390276241) (lf 8389304349) (lf 3473719)) (node (lf 7896026202252887867526) (lf 4228309039) (lf 13208337187768711561254) (lf 3424613)) (node (lf 1335331) (lf 1044953874766020804) (lf 7315529777) (lf 92369177608216))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (lf 3020201997) (lf 999917878962077846) (lf 3227913)) (node (node (lf 46731190542357) (lf 139653412798566) (lf 46731190542357) (lf 46731190542357)) (lf 169328347742228) (lf 15101321435) (lf 3260741)) (node (lf 7969822190145161576584) (lf 21475344416) (lf 128108608659625) (lf 3441009)) (node (lf 55528894275589) (lf 1679437) (lf 2040021) (lf 92369446043676))) (node (node (node (lf 84122371432581) (lf 14362001475) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 136904298930389) (lf 3490073)) (node (lf 117108257235077) (lf 104465954168982) (lf 6510338081) (lf 3293521)) (node (lf 846764701413179532) (lf 14295867589) (lf 8389501029) (lf 3391869)) (node (lf 56627600613383) (lf 5302181903) (lf 8389615675) (lf 12080021539))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1335363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120682653817520134) (lf 14966989007) (lf 8389615725)) (node (node (lf 11342520453) (lf 15302418532) (lf 11342520453) (lf 11342520453)) (lf 91277957943850287122137102) (lf 16711950553) (lf 3326245)) (node (lf 7822230218758660702340) (lf 136901614297269) (lf 1153045214564909264) (lf 3473749)) (node (lf 12819062927) (lf 15369543813) (lf 68726792429645) (lf 3539325))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 15101206735) (lf 140754603065534)) (node (node (lf 13892722831) (lf 138552693194836) (lf 13892722831) (lf 13892722831)) (lf 3288719377) (lf 8389353557) (lf 3522861)) (node (lf 12282175639) (lf 12819325083) (lf 13134568226422340206628) (lf 3408225)) (node (lf 6509830161) (lf 127008023044231) (lf 69826438291503) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 100067638165556) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034107016) (lf 1531270608053633044) (lf 3252619)) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 69825498701915) (lf 3277119)) (node (lf 1261021641035644936) (lf 11732696719070832541742) (lf 130857454854310) (lf 3408231)) (node (lf 1351843) (lf 1044953874766004360) (lf 1657385142991847472) (lf 116558433779736))) (node (node (node (lf 13745036271621) (lf 117659958689846) (lf 13745036271621) (lf 13745036271621)) (lf 15906250925) (lf 123709622509781) (lf 3457297)) (node (node (lf 46732801122309) (lf 17046683755) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 15101321423) (lf 3293511)) (node (lf 14698127515) (lf 565315) (lf 136904835899561) (lf 3391859)) (node (lf 99517145063557) (lf 7315497029) (lf 1876181) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 13893165199) (lf 2089087)) (node (node (lf 11342651529) (lf 2031811) (lf 11342651529) (lf 11342651529)) (lf 16040468655) (lf 9150593986187843240088) (lf 3326247)) (node (lf 30238247673863) (lf 101716973658265) (lf 9445746397715736690848) (lf 3408215)) (node (lf 855771900466610318) (lf 56630687948871) (lf 130307497500845) (lf 3441023))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 10920688686960707141640) (lf 14027432081) (lf 141304359002361)) (node (node (lf 927837190414786694) (lf 126458199326806) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288702993) (lf 8389402709) (lf 3424565)) (node (lf 118209782161559) (lf 103915996946589) (lf 1062977070777794724) (lf 3514795)) (node (lf 10805780625) (lf 14564335815) (lf 140203773255855) (lf 9664552976))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 1540282755446358086) (lf 3350935)) (node (node (lf 10403111059) (lf 16644866148) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 69825364451415) (lf 3440961)) (node (lf 119309428007063) (lf 12819292335) (lf 1908841) (lf 3539303)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 1007667) (lf 126454038577176))) (node (node (node (lf 9740061023700435124228) (lf 12214689846) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12684992653) (lf 15101272279) (lf 3178773)) (node (node (lf 117108257235091) (lf 139654889193596) (lf 117108257235091) (lf 117108257235091)) (lf 1396146124410372118) (lf 17114587355) (lf 3244363)) (node (lf 2214830107) (lf 1614019) (lf 893035) (lf 3539315)) (node (lf 8412526037914533249156) (lf 1062963875027648652) (lf 17249018089) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 15302156388) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 1712209) (lf 1720444884832075838)) (node (node (lf 95118293082253) (lf 17047249022) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 1007707) (lf 3457321)) (node (lf 47832446984199) (lf 1116994424628740264) (lf 1876069) (lf 3539287)) (node (lf 999903581619536014) (lf 12027736546106338197510) (lf 1957999) (lf 85771570872336))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331913224) (lf 5839167571) (lf 141304291885304)) (node (node (lf 82209907429036952849055752) (lf 138552827412566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288670225) (lf 8389402653) (lf 3359031)) (node (lf 12282159239) (lf 1564735) (lf 61029808136231) (lf 3342691)) (node (lf 123705863938201) (lf 15638077637) (lf 7449976881) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 12080472116) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 46730922074131) (lf 15772467302) (lf 46730922074131) (lf 46730922074131)) (lf 169328347856916) (lf 12913288357382577635406) (lf 3547567)) (node (lf 7969714099905612644488) (lf 1144019321196298414) (lf 7047258153) (lf 3342703)) (node (lf 29140078338053) (lf 1794255) (lf 1666398938913718322) (lf 138548666662936))) (node (node (node (lf 92919001325703) (lf 139650191573046) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 14564384921) (lf 3408153)) (node (lf 99516339658901) (lf 105015777091735) (lf 17114587343) (lf 3457359)) (node (lf 720662262378037388) (lf 55531042021381) (lf 1941739) (lf 3219847)) (node (lf 56628003282983) (lf 7449747535) (lf 1153058409375531192) (lf 139648446742556)))) (node (node (node (node (lf 2483101701) (lf 2031651) (lf 2483101701) (lf 2483101701)) (lf 8486322024707295297670) (lf 6510223437) (lf 141304358887647)) (node (node (lf 112711552966797) (lf 126458065109076) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 14899962010) (lf 3260715)) (node (lf 10268893331) (lf 1531963) (lf 55531981545509) (lf 3211615)) (node (lf 2214830097) (lf 15503909063) (lf 8523735119) (lf 100065222246416))) (node (node (node (lf 1543577607) (lf 15771959336) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034123428) (lf 1744981) (lf 3162371)) (node (node (lf 7674566190327676371080) (lf 15033262176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318457409704) (lf 12839492374438240419868) (lf 3506487)) (node (lf 1253401) (lf 8523341879) (lf 13208364209916567142438) (lf 3457381)) (node (lf 303139) (lf 972891882010476680) (lf 7047094321) (lf 98966247473176))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 122060287959190) (lf 3293449)) (node (node (lf 29138736029701) (lf 2031723) (lf 29138736029701) (lf 29138736029701)) (lf 103916265447589) (lf 123710025162959) (lf 3293509)) (node (lf 7969822190145161560200) (lf 175926021586976) (lf 16712016103) (lf 3457393)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 2039989) (lf 98966515908636))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 123709622493337) (lf 3522841)) (node (lf 117110136316053) (lf 101167352037526) (lf 6510223393) (lf 3342673)) (node (lf 10805797015) (lf 15369609413) (lf 7315693645) (lf 3416479)) (node (lf 56628540203047) (lf 7449862223) (lf 8523833435) (lf 12080930868))))) (node (node (node (node (node (lf 1106053) (lf 14227767331) (lf 1106053) (lf 1106053)) (lf 88859811120685952352403462) (lf 16040730831) (lf 208915598884972)) (node (node (lf 92919001391241) (lf 15436636262) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 15101272217) (lf 3211559)) (node (lf 1237015) (lf 101717107875993) (lf 1013431976446263456) (lf 3490133)) (node (lf 14966546575) (lf 117111747289221) (lf 68726792429613) (lf 3359103))) (node (node (node (lf 4630814725) (lf 17046986878) (lf 4630814725) (lf 4630814725)) (lf 57727112241161) (lf 14027448465) (lf 140754602934462)) (node (node (lf 11745222791) (lf 139652204838996) (lf 11745222791) (lf 11745222791)) (lf 401455) (lf 6107602973) (lf 3522863)) (node (lf 14429659287) (lf 104466222637210) (lf 13134550210374361710628) (lf 3440993)) (node (lf 10805813401) (lf 8486466157489704943750) (lf 110621361574202983892762670) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 118761551593620) (lf 3260675)) (node (node (lf 82814444134824463330082835) (lf 126459138850916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959857203) (lf 53332690001999) (lf 3350935)) (node (lf 1261025489527685128) (lf 12819325111) (lf 1071984270166769830) (lf 3424615)) (node (lf 1368227) (lf 647245) (lf 1657384043480219696) (lf 117657945423896))) (node (node (node (lf 22541666164741) (lf 123157516910646) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 14564384981) (lf 3522833)) (node (node (lf 83418980732527781374738436) (lf 17047576702) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34638307581975) (lf 17114603743) (lf 3342663)) (node (lf 120407060603027) (lf 581699) (lf 15638241449) (lf 3424627)) (node (lf 125905424130181) (lf 893005) (lf 1876149) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 16040845519) (lf 69827243532351)) (node (node (lf 9887797112474236461060) (lf 16912449603) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819226791) (lf 1794139) (lf 3375401)) (node (lf 47830433718279) (lf 136901614280873) (lf 1153045214162190496) (lf 3424599)) (node (lf 999887088542466190) (lf 47834057990151) (lf 1135037413930598572) (lf 3473791))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929636) (lf 123709085556881) (lf 141304359002337)) (node (node (lf 1187857) (lf 14362173526) (lf 1187857) (lf 1187857)) (lf 401453) (lf 6510256157) (lf 3473717)) (node (lf 12282159251) (lf 139100905971869) (lf 1892455) (lf 3539297)) (node (lf 15100813465) (lf 14027382921) (lf 1144045712696983726) (lf 16644177936))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 1540282755446358038) (lf 3416479)) (node (node (lf 84672462880915) (lf 138553766936676) (lf 84672462880915) (lf 84672462880915)) (lf 1482805) (lf 69825364418639) (lf 3473729)) (node (lf 101715094446217) (lf 140200551833775) (lf 7047274597) (lf 3309933)) (node (lf 29139809902597) (lf 1695949) (lf 811091) (lf 10201423896))) (node (node (node (lf 84122371432583) (lf 15772074038) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 136904298930391) (lf 3211543)) (node (lf 99516339626131) (lf 1396149973036613654) (lf 140202699579599) (lf 3260747)) (node (lf 1946378261) (lf 1630403) (lf 909419) (lf 3252619)) (node (lf 8412526040113556504708) (lf 1695823) (lf 17249018073) (lf 10469859356)))) (node (node (node (node (lf 873787397950718084) (lf 15435874339) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298439) (lf 6510223439) (lf 1720444884831944766)) (node (node (lf 112710479126669) (lf 117661971955796) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 745499) (lf 3522857)) (node (lf 10256632912558071889926) (lf 1116994424628740248) (lf 59930430972003) (lf 3277149)) (node (lf 1318945) (lf 14430101703) (lf 8523735143) (lf 10939924496))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 101716168335497) (lf 5704933395) (lf 141304291885280)) (node (node (lf 114908697043081) (lf 139652339056726) (lf 114908697043081) (lf 114908697043081)) (lf 401425) (lf 8389304397) (lf 3408183)) (node (lf 14429642887) (lf 4228341815) (lf 13208364209916567371846) (lf 3375461)) (node (lf 123705863938193) (lf 14564237449) (lf 7449944113) (lf 10200834072))) (node (node (node (lf 11208417415) (lf 15772057652) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 122610110881991) (lf 3383707)) (node (node (lf 46732801122323) (lf 16644882534) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 123710025195735) (lf 3178821)) (node (lf 7969822190145161576596) (lf 4228259873) (lf 136904835916005) (lf 3375473)) (node (lf 55528894341157) (lf 1794243) (lf 2072825) (lf 139648178307096))) (node (node (node (lf 10268778631) (lf 14227767363) (lf 10268778631) (lf 10268778631)) (lf 3288719399) (lf 136903762043033) (lf 3424537)) (node (lf 117108525703317) (lf 855785096552431766) (lf 1843297) (lf 3178833)) (node (lf 846764701413228692) (lf 11953868503918561476612) (lf 1958123) (lf 3277179)) (node (lf 30239321546759) (lf 6375989319) (lf 8523849851) (lf 11274616867)))) (node (node (node (node (lf 4630585349) (lf 2031779) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 5436448785) (lf 141304358887615)) (node (node (lf 1216014783430647814) (lf 14227955796) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3288719401) (lf 6510305365) (lf 3309867)) (node (lf 100615582834835) (lf 11585104751532957909018) (lf 57731139018789) (lf 3318163)) (node (lf 6509830173) (lf 14430036103) (lf 8523735087) (lf 9664225296))) (node (node (node (lf 2617319431) (lf 16644374568) (lf 2617319431) (lf 2617319431)) (lf 8560081976655523119240) (lf 5704933445) (lf 3187075)) (node (node (lf 7674638256168252850316) (lf 15772418144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318457409680) (lf 12839492371139302883356) (lf 3522871)) (node (lf 18143619768329) (lf 8523341871) (lf 128108608413863) (lf 3506533)) (node (lf 319523) (lf 1044949476048404616) (lf 1657385143260479568) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 11068532859376786243596) (lf 118761685827734) (lf 3326217)) (node (node (lf 46730922074117) (lf 2031851) (lf 46730922074117) (lf 46730922074117)) (lf 12685058213) (lf 140202833862871) (lf 3162439)) (node (lf 1270064576834273307) (lf 175926021586976) (lf 136904835915945) (lf 3482023)) (node (lf 99517413531813) (lf 663629) (lf 2072805) (lf 100066027552796))) (node (node (node (lf 9731907717) (lf 15033172035) (lf 9731907717) (lf 9731907717)) (lf 7449468967) (lf 16711885013) (lf 3277083)) (node (lf 99516339626117) (lf 104465886920854) (lf 1585320401457250336) (lf 3375445)) (node (lf 12819112087) (lf 13758931077) (lf 7315693613) (lf 3441021)) (node (lf 56628540137479) (lf 6375989263) (lf 8523833403) (lf 12214255651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1132300c5730c01 0x1c9a477c38d098e 0xb8a393c6770ee2 0x7a607f81e9065a) (w 0x23c607f81e505c5 0x113a479c5f70c2d 0x9a40b948f5886a 0x172c30b426784ce)) (q (w 0x65402c841284d3 0x23de144828d09ca 0x5a47cc561077d 0x1ce247dc0770106) (w 0x23f63ac87398efa 0x19cc32b870b08a5 0x38416a48ff828e 0x1162481c2c51203))) (q (q (w 0x1e2438544ef89de 0x241e3c486b4920b 0x50c17589098ce6 0x1dea485c0e1058a) (w 0xa4c17f490d8efa 0xcc4129834f0c4a 0x2b2487c60b0656 0x4440a149118532)) (q (w 0x24562cb86149227 0x113c48bc9050ce5 0x185c2e682ea9233 0x1944329878d0d7a) (w 0xf6248dc70f0e26 0x113a48ec4e509b6 0x49c22e491f8ba6 0x248e3c487869243)))) (q (q (q (w 0x3bc0b949258ef2 0x48c00b492782c2 0x36c0a04929823a 0x24343ac492b8332) (w 0x24be06c82d4925b 0x2164498c5d710b5 0x24d62f188e89267 0x6bc0ad49378bba)) (q (w 0x24ee28885369273 0x24f642c847f1095 0x24fe24584811145 0x24fc3e9847f0f89) (w 0x122c24388c09283 0x1f4c24287c89287 0x1e2437f49459286 0x1df436549478e16))) (q (q (w 0x252e3ba86ea9293 0x1e1c4a6c7890e45 0x251c222494f89fe 0x195c3b185d492a3) (w 0xc34188883e8ec7 0x254e31885f4861b 0x22a2356c7710d59 0x1c424aac48708ea)) (q (w 0x1aa24abc7490ebe 0xd4417b4959920e 0x25762b485f492b7 0x1c024afc35105f5) (w 0x253438549618efa 0x258e1078548929b 0x1b44395c72d0e55 0x2524355496589fe))))) (q (q (q (q (w 0x25a61ce845e92cf 0x1172381c7710e05 0x121c462496b89c2 0x20a4189885892db) (w 0xe7c230430d861a 0x185a4b7c4f308c3 0x1e243644971867a 0x25d63c4877892e7)) (q (w 0x1b2208bc66f022d 0x69c0c6466f920e 0x25e6245885892ef 0x63a4bdc37b088d) (w 0xb1416b497d834e 0xb1c309834492ff 0x1e243ab49818b9a 0x24c24c2c7431307))) (q (q (w 0x178445149318bba 0x1c7c37849878bae 0x262612483cd0d3e 0xbea4c5c20d05f9) (w 0x1934350498d866a 0x9a422646a18492 0x264610682f6931f 0x24824c9c5d10a4d)) (q (w 0xfa41e1492189e6 0x98412943e98782 0x265e3be86aa932b 0x223640f888d002d) (w 0x2666183831310e1 0x1c1c4cdc72d0d61 0x267e22282d7133b 0x122c45949a1858a)))) (q (q (q (w 0x1d7c38249a388ea 0x149c22289a58e7a 0xd261a48252934f 0xd824b9c9730f0d) (w 0x1cb438349a992ce 0x7140e382408e0f 0x26b62bc860a9357 0x116a4d7c1b502a9)) (q (w 0x1e243a149b189c2 0x26d62e984449367 0x1e1a34fc69f0491 0x26de30a89839306) (w 0x26e62b082110485 0x12724ddc20f05f9 0x9a4227416782ce 0x4ac0908016937b))) (q (q (w 0x203443e8928937f 0x202449449c1824e 0xbf4400492990f2 0x47c00b49c3838e) (w 0x225443a89c58252 0x2726337835a938f 0xb54356c6ad0efd 0xacc4d482da9397)) (q (w 0x259c16a49cd83a2 0x27460448154939f 0x1de24e9c2b306c1 0xc4442549d5920e) (w 0xc143df49d78f8a 0xc4442249d98f7a 0xba24ecc9d90616 0x3a400b49db867a)))))) (q (q (q (q (q (w 0x272417449dd81e6 0x25243bd49df867a 0x25263be86908ef7 0xb4c11789e18d56) (w 0x278e0e882b30aaa 0x23ec4f2c0f302b9 0x23ea4e2c11f138a 0x27140ad815701d2)) (q (w 0x1e34389898e91f7 0x1ae435e86510ca6 0x194e19e84c905d2 0x1e344c7c7710e1d) (w 0x174c4b889c5889a 0x194e26486530b9a 0x1ae63c687710d71 0x190a4f3c61705d2))) (q (q (w 0x1434d89e98ede 0x994135824493d7 0x1dc4349426b8b26 0x144f486ec8d27) (w 0x1de430349e9879a 0xb1416949ed8cae 0x27c63b786ec93df 0x11324f9c5c90a49)) (q (w 0x59424e49f58992 0x27e619e835e93ef 0xba24fdc5d105d1 0x25c05e49fd858a) (w 0xcac198825293ff 0x28060e885268657 0x6540c7832506a9 0x192e326864a864b)))) (q (q (q (w 0x19362eb84ad0fa9 0x1af4501c72d0e25 0x281e0e8822e940b 0x19343e24a098aaa) (w 0xcf44fe4a0b8bb6 0x283e2798622941b 0x1ad432b86a91205 0x284e21a844c9423)) (q (w 0x285616a896706b5 0x188a50bc2f30c49 0x225a22bc5f508ae 0x1dec3034a198bb6) (w 0xbb250ec3611437 0xb142298a1f940a 0x160c3034a218222 0x28962da86069447))) (q (q (w 0x117233ec6550cf9 0x17644284a2789d6 0x191432180049453 0x19162ec88d08c87) (w 0x1c024a3c94713e9 0x58c0c849499292 0x1a5e32a86969457 0x94a35fc6550d7d)) (q (w 0x3844bf4a2d8416 0x28be32a86b292ff 0x9224f5c9eb0491 0x1724291469b8d36) (w 0x1bb637683cc9463 0x28ce196832904a5 0x1ca43aec75f0eb9 0x28de27689f6946b))))) (q (q (q (q (w 0x28e6355877d0ce9 0xb5a51dc2b31411 0x28f63558701136a 0x19543b04a3f8c9e) (w 0xb5a32ac6d30b8e 0x17344b84a4181c2 0x195c35a878713b6 0xc9e0b183269487)) (q (w 0x185a522c30505f5 0x24240a34a478b9a 0x258433a490985de 0x18fc31e80049493) (w 0x29360b081909497 0x176449881d1119d 0x29463658360949f 0x233a380c7010c9e))) (q (q (w 0x24143544a538aaa 0x4444bf845114ab 0x1d7c34a4a57886a 0x23b252dc67914b3) (w 0x11344fa84c10c56 0xde252ec5410716 0x18f431f86d71476 0x7c031810b000a)) (q (w 0x28f40a481430956 0x195c32786730d1e 0x68c52e870b0e1a 0x21cc10782f31082) (w 0x20840f8838b14ae 0xbce0708435111e 0x244c31ec91708a1 0x297231fc4350222)))) (q (q (q (w 0x10d44fa88ed06a2 0x3840d1863f10e6 0x287c2284a3d8716 0x297608882c514af) (w 0xd4447684c90c2d 0x50c08382fb066a 0x1e3452085cd0346 0x195c32886730d52)) (q (w 0x28f4070870b0e1e 0x83c4208a4f05e6 0x10d44988a5d10e6 0x282c0f8838b116a) (w 0x41c22942f3873a 0x1c3e1a8862a8ca3 0x13b43154a3d8982 0x298627b863694bf))) (q (q (w 0xf62179c4ad05e5 0x1dc433b4a6382ca 0x50c532c6cd0cef 0x29a621a89f494cf) (w 0xbca535c5cd0c25 0xe7444b42f38bae 0x29be48b814694db 0xb52538c4150789)) (q (w 0xbb2327c64f0d56 0x1142539c4510ba6 0x1c2c5394a758ba6 0x29940a34a738d6a) (w 0x176444d4a7786c2 0x181c53dc57b14f3 0x172c53986570ef2 0x229253eca5d0222))))))) (q (q (q (q (q (q (w 0x29ee17985d714f6 0x20c40d182b31439 0x229453e8863041e 0x212c1c581f10bae) (w 0x29ec50582f30bba 0x1c2c51e844c94f7 0xacc1b086c90cae 0x172c2fb88a70346)) (q (w 0x83c418854114f6 0x175c4528a7d10c6 0x1774425838b03e2 0xbea32bca0b05e6) (w 0x3740a44a0b8be2 0xbcc32b8a6c947b 0x195e365835a85e7 0xb52179c5db05e5))) (q (q (w 0x266e0a1867b1336 0x2536229894d09fd 0x3c4067c161019d 0x29ee092815294db) (w 0x1fca53ec07b0179 0x1fca53fc4af034e 0x29fc47d8a81895e 0x71c24585d7114a)) (q (w 0xbcc18585db06de 0x29fe3c4868e91f7 0x1c4c39686bd1419 0x2a164768a8394d2) (w 0x86424583130be9 0x23b4312828f150f 0x71c0f888b51506 0x150429f805b0716)))) (q (q (q (w 0x23ec439893105e6 0xe742eb85db114a 0x2344ee815c9507 0x13fc42087f3032e) (w 0x1a3c3918a3b095e 0x7c4509870b0f12 0x16c1b7838b038e 0x5644ee8a808e17)) (q (w 0x71c1478219011a 0x56a540c05b06de 0x10843d88089035a 0x2a0431584c10e16) (w 0xe2c0f88a57020e 0x22d421a8873058a 0x17bc1ce88b5150a 0x233c4528a830be2))) (q (q (w 0x175c2ec85db10e6 0xe2c0f8893111f6 0x55a385c2f30a82 0x1fd447dc9dd034e) (w 0xe2c0f8865293bb 0x1c2c3018a608ca7 0xf344a5871c94c3 0x29f226ac4d51297)) (q (w 0xc8c1994a7d8122 0x2a0614880ac8647 0xc4c541c08d02b9 0xadc1ae4a858916) (w 0x2a2e15883609513 0x1142546c4ad0e15 0xbc61788a05940a 0x69c547c4b50fc9))))) (q (q (q (q (w 0x2a4e092895e9523 0x1a54303875f0f01 0x15ec4f18a3b0b9a 0x41c548815a8d2b) (w 0x29cc2e589ec9523 0x218c1628a9114ae 0x1a54418820f011a 0x226c2bd838b03e2)) (q (w 0x17c42ed88970bb2 0x1c2c1798a8d0916 0x27b423b892093db 0x212a4f6c2f314c2) (w 0x17744f685db151a 0x298624585f493db 0x14fc02d81c7150d 0x1702539c9ed05e6))) (q (q (w 0xa8c543c6131306 0x49417d42a38b3e 0x2a461858a60951b 0x2a564f682f30a7e) (w 0x132454bc5f712e1 0x176c32988629533 0x176434a889a8ca7 0x225c23b85f513ae)) (q (w 0x176c09e81f10ca6 0x12b42ed8831114e 0x29cc105828f0c4a 0x150417989ed152a) (w 0x278a179c70b0a7e 0x21d442188d1058a 0xc2c18985d910ba 0x231424485f50bba)))) (q (q (q (w 0xc4c10c465383e2 0x18941478a610616 0x194e02d81c70ca6 0xbba385c95905a9) (w 0x188a4ebc35f0cde 0x29ce2a089ed89ce 0x219c4548a21109d 0x188c2608a730f92)) (q (w 0xbcc2ee838b03e2 0x272c3034a738a82 0x15045078a729397 0x219a507c541142e) (w 0x22a442783511442 0x188c2608485128a 0x17d422b85dd0c4a 0x14fc1c581f1141e))) (q (q (w 0x217222bc2f30a82 0x229c2ee843514ba 0xe2c1ce88b70bb6 0x115c0f887d710ea) (w 0x14fc2a082f30ca6 0x285e3488a3a941f 0x38416d86ab0efa 0x176c46888a703a2)) (q (w 0x210c2ee885d0bb2 0x115c3eb8a0f041e 0x150429f81f10ca6 0x1034531445785e6) (w 0xdbc48e81950322 0x194e27085068a7f 0x7c442186950c89 0xbcc462863311da)))))) (q (q (q (q (q (w 0x176c453491d88ae 0x1e243548903141f 0x22dc08882ed0d6a 0x21d416281f1073a) (w 0x277248ec91d041e 0x1adc25d82ed020e 0x71c0f886ab0efa 0x2776162805b06de)) (q (w 0x26fc45b843514ad 0x5740ab8081020e 0x34407187f5036a 0x21d416289dd05aa) (w 0x229c34a8843041e 0x17642ed85f111a2 0x7c448e87d70912 0x23b41b7838b038e))) (q (q (w 0x115c17988c50c66 0x26fe1b88446923b 0x247648e85dd10b9 0xd824eec697045d) (w 0x1a544274a2194ce 0x230c2ec85dd1172 0x115c48e86310c5a 0xd8234ac1f105e6)) (q (w 0x1e2439b4a5d8332 0x299e0d38a8494c7 0xb5425d80d10fd2 0x12ec3f44a738d52) (w 0x1ad4176810711f6 0x71c0f88a730f12 0x219c02d836f058a 0x17c434a8835041e)))) (q (q (q (w 0x213c2ed88990bde 0x18b431888c30bba 0x17be1798457123a 0x44431584f31151) (w 0x1adc4fe82ed066a 0x1f2448186ab0efa 0x226442782c50bde 0x83c43385db0bba)) (q (w 0x24743188695106a 0xbcc2a081f108ae 0x17be1858a8c88af 0xb5c316c5d10a49) (w 0x1dc4359873b0d2b 0x1aae3c2877f0daa 0x186a359c9b70b81 0x14da30dc5370b92))) (q (q (w 0x1e2622886b58b9e 0x184a47dc0a30181 0x298c3c3491d8b2e 0x26de4c185c48f0f) (w 0x1522531c7710f19 0x2540bd45578aae 0x2a3626b845894e7 0x189a099c13308bd)) (q (w 0x25d43a14a9589ce 0x14442bd85390c0e 0x14f44ab845092eb 0x16402d82fc8a7b) (w 0x2a7620585b29537 0x16962d185a51311 0x14da54fc5cf0a75 0x1d6a4c2c5c1130a))))) (q (q (q (q (w 0x1d6e3a385c10ee2 0x14e2550c28f0435 0x2a6c550475b8eb6 0x4b422f82fd05f6) (w 0x17dc2cb89749537 0x165c2bd875a9543 0x23f42e04aa38a22 0x1cb43a5853a954b)) (q (w 0x14da389c7130ba2 0x1c4c1784aa78b92 0x10ac28742f188a2 0x1cee3b8873a8e27) (w 0x1d1a4d2c9a50a45 0x1d7c3a44a6394c6 0x2a6c09689c28e93 0x1d0e53f87429387))) (q (q (w 0x181a53fc08313c9 0x1d7c39e4a9b8af6 0x56c01581568e7b 0x2aae1c585489553) (w 0x1142556c21505f1 0xdc41f64a9f953e 0x119422e4aaf8af2 0xac01682e288cb)) (q (w 0x2ace2cb889c9563 0x15224cac2891329 0x192c0024ab5809e 0x2ade02682fc8c97) (w 0x65255cc21705f9 0x2840604abb8146 0xd261a78348957b 0xbf255fc29305f1)))) (q (q (q (w 0x1862560c2fb051e 0x144429c4ac392e6 0x2b1e26f845c958b 0x2b260f8833505ed) (w 0x1b4a565c5970b81 0xcd417c46d38daa 0xbdc1488194959b 0x2942094acf869a)) (q (w 0x2b4e531861895a3 0x18523a3c7710e8d 0xe2c1de4ad58bee 0xcd43134ad788a2) (w 0x1b6256cc5cd05d6 0x27c61bc83cd13e2 0x2b6e129834b0c4d 0x2a02488c4111221))) (q (q (w 0xdbc1d34a8180a6 0x16c62bb85b0874f 0xe222d7c5770b5d 0x71c10c438986da) (w 0x8760e3821c8433 0x16ca10dc1c70435 0x15d42c845b38aee 0x164e2ba85928b23)) (q (w 0x7b22c7c5750b1d 0x7140f741ed838a 0x293e2eb8a4e83df 0x265256ec3031525) (w 0x15dc54e4995838a 0x16262b68588953b 0x802102c1bf0409 0x6fc1034201837e)))))))) (q (q (q (q (q (q (q (w 0x80e0df8202840f 0xe4a1bcc36506f1 0xd9c1ca439386ce 0xdde1b28376872b) (w 0x144a2d3c56f0b4d 0x6f40ee45138ae2 0x25be09b896e83bb 0x271a4dcc0791371)) (q (w 0x6cc53e49c7904e 0x9ae2ba826a94fb 0x2a8a29fc1ab0a7d 0x153c55045758a9e) (w 0x16962b785a49543 0x25d2145c28b11ed 0xb944e148f78a9e 0x2606162898092eb))) (q (q (w 0x12324c6490009 0x191c00246418c82 0x191e33480c6800b 0x922063c66b018d) (w 0x1a7412446698d32 0x19ae351825e8493 0xa1212fc6a504bd 0x1b0418f42858d4e)) (q (w 0x1a6637483cc863f 0xf3234ec6eb0799 0x1bc41e646a38dde 0xf3637983cc8d4b) (w 0x144a200c6f50801 0x1cd428946a78e62 0x144e39985128d83 0x1752374c7650ba9)))) (q (q (q (w 0x1db42ea46eb8ece 0x1bc63b585d48ddf 0x18022eac7690ba9 0x1df432346018eee) (w 0xc7e3be831e8c8f 0x1992374c77d0dd1 0x1d7c33546658ebe 0x10063af84008cd7)) (q (w 0x19ea375c7710dd5 0x1b54333467b8e5a 0x31e36a80c68ccf 0xa1212fc6d504bd) (w 0x1dcc36f42858daa 0x1a663b986988dab 0x19a2320c7750c81 0x1dd434e46698eea))) (q (q (w 0x196e3b7865a8d3b 0x1a22340c76f0d01 0x1dbc36c46898ede 0x1b7e3b786e28db3) (w 0x1b6a353c76f0d4d 0x1d4c00246db8ea6 0x9263a98248800b 0x1972351c7530d45)) (q (w 0x1c7c36e465d8e3e 0x1b8e38f86e48dbb 0x1c62372c71f0df5 0x1c7c32446f38e3e) (w 0x1a9638f86a48c93 0x1a12331c6c70cc5 0x1b1c34646858d8e 0x197e363865e8d1b))))) (q (q (q (q (w 0x5a1e9c3d3002d 0x200c00b436d86da 0xd8e1b180168d8f 0x5a1b7c36f002d) (w 0xf5c00b43d187a2 0x1bd6417801687af 0x5a37dc885002d 0x224400b471990f2)) (q (w 0x1cb644a80168e3f 0x5a398c87d002d 0x221c00b473390c2 0x1d4e3e180168e6b) (w 0x5a3afc881002d 0x1e8400b47659092 0x5e3f180168ecf 0xf6200ac01507b1))) (q (q (w 0x441ec400b8016 0x6ee0dd86c68023 0x1b021b1c80506c5 0x70c28943d98386) (w 0x1a9e0e186a68a27 0x1bea360c7f90de9 0x202438c46c7902a 0x1bee411871e8deb)) (q (w 0x1cc238cc8270e59 0x2004399471f901a 0x1cc640c87348e5b 0x1d7a399c7b90ea5) (w 0x1ff43b247359022 0x1d7e3cb87668ea7 0x1a5200bc7d9002d 0x264c169469583a2)))) (q (q (q (w 0xb1c4f5476583a2 0xb540e787678592 0x1ce43b2476985b6 0x544464765932e) (w 0x1dae46f800b0022 0x22323b6c7390a49 0xb4a3b7c129023e 0x1dfc517873b0c5a)) (q (w 0x15542bd86070f0a 0x1afc175477183a2 0x7ba3bac7930ee7 0x15844dc824104c2) (w 0x165c42947778422 0x1e5e48d88f48efb 0x1e86094811f0ea5 0x14923e1c20f0a89))) (q (q (w 0x17243f1c6af0e7a 0x7442aa877105a6 0x26a416948018af6 0x1dc42e688009007) (w 0x20be20a80c28ee3 0x74c424c6d706ed 0x105c29285230d32 0x17242fc84ad0962)) (q (w 0x24343ae8a9b0b8e 0xd8436586cf0e72 0x2186159857b0aaa 0x265c4b089b505a9) (w 0x7d40fd89ea90f3 0x22062ca85c090fb 0x190a442c1f1045d 0x7e429c48878212)))))) (q (q (q (q (q (w 0xf32448c5110b2e 0x16fa44ac417083a 0x7e456249938afa 0x14338811a936b) (w 0x26e616589ea8237 0x270e2e2861109fd 0x27ae2b6856f0b81 0x2a8e0df81bd045d)) (q (w 0x1d8256fc4eb13ed 0x1d844e14ae18cfa 0x1d3c2c449c38e5e 0xb34175474f8d4a) (w 0x2332572c10915c7 0x16542e24ae78aaa 0x2bae279845895d3 0x13ba576c1f90a75))) (q (q (w 0x13ac3b54aef872e 0x165c29b4af189e2 0xe7446b8af38a22 0x14842e34af58716) (w 0x2be60fb82ec95ef 0x239c00580110e31 0x24403f80c295f7 0x2af60398abc95fb)) (q (w 0x2bfe05080950175 0x1182443c10d110d 0x15ec2914b01826e 0xd941b58883111e) (w 0x15cc30388e09607 0x17dc54d4b058ada 0x2c26452889b160f 0x2232585c4f108b5)))) (q (q (q (w 0x223255ecafd157a 0x1852586c131026e 0x1bda587c27904f6 0xe7422c4b118d32) (w 0x2c56233845c9627 0x149258bc3510c4d 0x9dc1774b198ae2 0x11c29d4b1b84f2)) (q (w 0x9ec13b8ac4963b 0x19c06f814884f7 0xfdc1fe8536963f 0x2c760228b1c9643) (w 0x23b2591c3dd06ed 0x14442914b2589e6 0xf8c1f3852a964f 0x15cc2b786129653))) (q (q (w 0x2cb61f385229657 0x132c27f83f50c25 0x2c662b68b18965f 0x1816302851b0ec5) (w 0x1b1a518ca310c0d 0x2cc600580150022 0x2cce0e980670469 0x50a59ac46712d1)) (q (w 0x296c11a4b378cf6 0x4e417f4a5b8292 0xe2c260845a9673 0x2cf62ff86149677) (w 0x1a7a59fc01506dd 0x1c7a14fc29f0552 0x22c400a800b0022 0x22c60d48abc8e3f))))) (q (q (q (q (w 0xd6a1a2c6c50689 0x522362c6770d9a 0x2b0c1af4a6594ca 0x2b0e33e8b1e957b) (w 0xf0a58fc3db0ed5 0x1afc3a64b41873a 0x2d1650d835a9687 0x2d1e26584c50d49)) (q (w 0x2bee473801515f5 0x257a5a4c4f3114d 0x1c9c27f4b4b8272 0x12b443947278292) (w 0x2d3e39c8522969b 0x2cfe1cb839f167d 0x2d46364890705d5 0x2d4e216837f0789))) (q (q (w 0xf025aac77b06c1 0x8625abc3e90712 0x8662a485430526 0x2d4a5acc4eb08b1) (w 0xbc1dd4b5380fe 0xe241dd4b5b8786 0x188c14b85b096bb 0x17dc3094b5f8c4e)) (q (w 0x2ab61a68aac96c3 0x13fa13dc27b06bd 0x1241c94b219642 0xcec0fe82e896c7) (w 0x221c0ff82ec96cb 0x221e34f869b0c92 0x2d9e1fa83f10a6d 0xa405f4b219642)))) (q (q (q (w 0xab41b04b698182 0x2db610482f896d7 0x18342a184570a89 0x2dc6212850c96df) (w 0xa540564b7389ca 0xf5426d8191031e 0x2dde374878a96eb 0x2a1e2cb85f7150d)) (q (w 0x1e2c5bcc90d1535 0x2df620483a696f7 0x1ace2bd85f70d65 0x2dfe04180f902b9) (w 0x2e06388875d0b7d 0x25aa5c1c75d0b89 0x14b25c2c471024e 0x13455a4b878af2))) (q (q (w 0x2ad603d815c809b 0x171a5c4c12d08bd 0x48c0ad4b8b8842 0x1be03781ad171b) (w 0x5725c7c5970c31 0xde25c8c1570096 0x26225c9ca4b0dae 0x185c1fc859f0bfe)) (q (w 0x2414491844d0c32 0x2e5e0568194972b 0x2e6607480f30d81 0x2e6e2a182f30a89) (w 0x155a55fc297157d 0x298c29c4557842e 0x2e7e02b821a973b 0x114c5d0c9570a6d))))))) (q (q (q (q (q (q (w 0x2e964ab853a9747 0x24744c1c9830b7d 0x26cc3c44ba78b2e 0xa1c10d4789920a) (w 0x2eae53186149753 0x14924d2c9a50889 0x26e25d6c5110a9e 0xbbc1758ae503fa)) (q (w 0x2ebe08884509373 0x1ac25d8c2c505a9 0x17744234b37966e 0x279604089e49767) (w 0x246a5dac1a30285 0x223a5dbc4c9067a 0x176c43b84ad0bae 0x14225ddc87f1773))) (q (q (w 0x289430a4bbd835e 0x1de45e0c359177f 0x1ba43b186cb0f16 0x17dc1b58369058a) (w 0xd9c5d74bc3867a 0x267416a4bc586d2 0x4041c18446933b 0x2f262188506978f)) (q (w 0x2f2e2d483990a85 0xd8a5e6c4150a0d 0xb525e7c0150016 0x2d6c5ae4bd181c6) (w 0x1dce3b9871496b7 0x1d025aeca2f05a9 0xa40aa49dd93ba 0x552014c0f302f6)))) (q (q (q (w 0x175c4454bd38106 0x2f5e517874097ab 0xb524e8c1ad13a1 0x25aa5ecc7630d52) (w 0x60c3134bdb88de 0x2f7e2ed888a97bb 0x21fa5f0cb5106b5 0x2f8e43b888f095a)) (q (w 0x2f961ce855d07d1 0x2f7e5ea8bdf17c5 0x2f8e5018791152d 0x2eca5f3cbc3108d) (w 0x2ddc54b4be99786 0x130427388930bee 0x2fae162836b06d2 0x2f7c24486311779))) (q (q (w 0x298c29b4bed9116 0x2fb45f4889297df 0x217c4458bd5111e 0x17745f5884697d3) (w 0x2f54447885f17d2 0x1bc25f4c88b17be 0xcf430a46f19406 0x1156088845497d7)) (q (w 0x11525f6c4850be9 0x21ea22ac36906ce 0x17744454bf189c2 0x2f54447885f17ce) (w 0x2b1c26f8bdc97ab 0x21ec4a88bc497bb 0x176c43b80e117ba 0x1f0442f836506d2))))) (q (q (q (q (w 0x2f54449863117d2 0x25425eac88b17be 0x21ec43b8bc501c2 0xd941b4846f08f6) (w 0x1f0442f884717aa 0x17744458bdf17d2 0x6c4286447b9116 0x2f16239845e92a3)) (q (w 0x16fa5eac54900ae 0x2d5a47ec52311fa 0xe842ed85d9009a 0x14225eec0070aba) (w 0xcf41754bdf8356 0x11125f4c2c517cf 0x2fce1b2836901c2 0x2fd63a686bf13b5))) (q (q (w 0x3025fbcb7316bd 0x8442a4428b8516 0xb143744bf98742 0x13842368b0097f7) (w 0x126e24d850897fb 0x111a5ffc42b0a0d 0x6bc28743818702 0x22240088bce9803)) (q (w 0x164e13885929113 0x12725e7c4e50a0d 0x26742224c0389ae 0x10142038628980b) (w 0x302626d8888980f 0x18cc4498bc3111d 0x211c6008c0b8c62 0x4443b94c018bba)))) (q (q (q (w 0xcf45f882c508aa 0x217c3e084e71126 0x302c60085050982 0x141a22ac85f1116) (w 0x11545d9485f8356 0x4445f444559116 0x254627389509767 0x11ec24e84251111)) (q (w 0x1014604447b88aa 0x1154215845508f6 0x1712202c88b090a 0x10145dd44558566) (w 0x220c2aa8b02880b 0xe745ea821888f7 0x253c30c48898aba 0x2f5652481449777))) (q (q (w 0x5525a7cb4f0e19 0x10144454bf1824e 0x30061078240880b 0x4a4604c07702b5) (w 0x30362ec888a9817 0xd62607c1b502ad 0xd4417f4c118566 0x305618389ba9827)) (q (w 0xbe232ec65d0d15 0x2ee44454c1786a2 0xd941b484449773 0x2c0e2a68b029833) (w 0x38c0ab81b50fc1 0x10141858c1901a2 0x6d453f4c198912 0x47c1b184bb0fc2)))))) (q (q (q (q (q (w 0x1cfc3838c190252 0x175c44784891606 0x10141858bb910fe 0x21dc2ee8847181a) (w 0x23449c43638bb6 0x1cec23d882d024a 0x224c2fb8a9b0efe 0x223c1b185f50c62)) (q (w 0x101418584890bae 0x2ee443f8c0d1106 0x6bc0ab43639116 0xbc01a815888f7) (w 0x2c0e0278b88805f 0x9025dcc08d02b5 0x3844894c0d810a 0x306e48f82ec9833))) (q (q (w 0x4400580150de9 0xd2c1934c1d9142 0x308614685b2983f 0xf32611c38d14d1) (w 0x309e1f38c258922 0x30a61a083431311 0x14dc29d827f0401 0x30b6184895c9857)) (q (w 0x192a568c42715a1 0x1cca617c0d701ca 0x1f440058011002a 0x109421580109863) (w 0x44448f82ea9867 0x94a61ac905120e 0x192c6134c378642 0xb4c16a86070046)))) (q (q (q (w 0xcc015823a9873 0x1d9e3b382d49877 0x258a61ec08902a5 0x2be40ee4c3f8ab6) (w 0x1a6c3248681022a 0x10442d846818d3e 0x94419942998532 0xfc41ca43338496)) (q (w 0x6f40e082d28823 0x1bac3c686169883 0x310e10782f88dd7 0x202a362c6c50285) (w 0xcd42f74c4588e6 0x312610a8544988f 0x522625c38b00b9 0x4441764c4d80d2))) (q (q (w 0x31462b48a60989f 0x14e218cc21f0631 0x1ae430a4ad395a6 0x1db43484c53867a) (w 0x7040df8c4e8edb 0x31562ee881c989f 0x31543fd89971881 0x31664f1881298af)) (q (w 0x316e40385db1039 0x2a5262ec5d91025 0x12b44078c5f8c62 0x28344fe8825066a) (w 0x316c62a87fb037e 0x315c35b4c61903a 0x12242fa4c5798c2 0x176462c87f698c3))))) (q (q (q (q (w 0x7040df85f50ad2 0xc2c2458c550ff6 0x315e62b87ff103a 0x17dc3b187791535) (w 0x70c0e08631104a 0x318e256880e98b3 0x316c40e843518b2 0x315e40e8c5d18ae)) (q (w 0x6f44bf8959189d 0x1edc62d8c550ff6 0x70440047b798ae 0x7064098c550ff6) (w 0xc246318c5917d9 0x204c0e087f70ad2 0x1ffc62d84350bb2 0x16420e0c81d0f6e))) (q (q (w 0x2a0a2c8c3eb04e2 0x23453d47b7890e 0x256604681529003 0xdc41c584150775) (w 0x20842eb881c94f7 0x3444df41c18382 0x2fb627385089507 0x552627c2b911f5)) (q (w 0x17f43744c57811a 0xfc42e589f498b7 0xbbc3ff4c5d965e 0x189c08382f5066a) (w 0x11bc26f8ac70bea 0xbd60e0880b037e 0x6ea3ffc1c11889 0x155c09983c1070a)))) (q (q (q (w 0x17c40b839d1112 0x8b4409854d0aa6 0xacc51d87ff1546 0x1fec0de81bf043e) (w 0x29640e0880b18aa 0x316417a41338d5e 0x10fc2fb880f104a 0x15ec2948607095a)) (q (w 0x17642eb88131042 0x176c40381c3037a 0x1abc39e86a9120e 0x1fdc2b48a2f0f0a) (w 0x31043fd41338266 0x4ce40e813318aa 0x25a20ddc08102b9 0x11d44b441bd8242))) (q (q (w 0x706531891c837f 0x144a0e1c3630f81 0xdac353422d86d6 0xd8e1b583d885eb) (w 0x70a1b5c3eb0b25 0x11d40de43d997e6 0xfae2398be4837b 0x224221fc56d184d)) (q (w 0x153c57945138aa6 0x164e00387768aaf 0xb0a353c56d0e9d 0x26d2160c2c10496) (w 0x1e42c942c38aa2 0xf0401a8b568b27 0x20fc04587ae8e9f 0x20fc03c888c8eef))))))))) (q (q (q (q (q (q (q (q (w 0x127c25583cc8f83 0x1fee2888a008fef 0x182c2c8c59102f5 0x201e51782d28fff) (w 0x16d4292480b858a 0x8bc161880b0e82 0x202e28881f90aa2 0xb5a407c3630ec5)) (q (w 0x4cc5c9481383b6 0x20763178622902f 0x208648389051835 0x209616b8bd70a4d) (w 0x22460a1891711e9 0x184c324859f0d3d 0xb5c2e682c9058e 0x245e099857f0a42))) (q (q (w 0x2cc24dac9fb0a71 0xfc10049fb9196 0x2a8e085844e9403 0x2bce03a820d0481) (w 0x1134085838d13d1 0x134a4f4c13311ea 0xbb234ec69d0e3a 0x2ad238ec113059a)) (q (w 0x3ac0ab4ab581f2 0x16ac3154b318242 0x27ce4f98a9a9727 0x2f5e13b827f0b89) (w 0x1a9a5f2c7390d29 0x2fce2df85c504b2 0xd625b5c1a116d5 0xcf45a8c2c516a2)))) (q (q (q (w 0xa541368c369837 0x6444be817502ee 0xba4022811884db 0x4c422e411985d6) (w 0x186261bc4e1184f 0x15fc4c449b7936e 0x4cc293852507ca 0x31061ce8a8c87cb)) (q (w 0x31162fe84cd0c25 0x262262ac6e70729 0x316609984cd099e 0x1e14631c6d306b1) (w 0x319e163890098cb 0x31a621784290015 0x1692635c62f162d 0x4cc3b445a58266))) (q (q (w 0x21f6099887c8ed3 0x12525c1331495 0x4cc32040058266 0x192e099864a8c83) (w 0x1922321c1330c85 0x4cc34f46498266 0x1a8609986a08d3f 0x19a234dc1330d35)) (q (w 0x4cc12446698266 0x46e099811a8493 0xa7a4c4c1331311 0x4cc443429f8266) (w 0x2e560998b94910f 0x30a24dcc1331371 0x4cc3b34c298266 0x30e60998c388ecf))))) (q (q (q (q (w 0x1a02617c133185d 0x11ac45941338266 0x120c3e3446b8fa6 0x2232234c46b08d2) (w 0x834121446b81d2 0x1594463448380ea 0x11dc3e246818abe 0x3cc4464c6d912e)) (q (w 0x1a2c1014c6f81d2 0x1a8c38b4c718c92 0x31d6324869e98e7 0x2852234c46918d9) (w 0x156c2a24c6d81c2 0x7c411d4c77841e 0x165c2a78ad298f3 0x292c32c4ad38a22))) (q (q (w 0x74463dc06d0cb3 0x1a0a63ec2d71026 0x74341c1dd0c92 0x3845208c7d0452) (w 0x1a6c34482008453 0x31fe267861898fb 0x2242640c4c90c31 0x4439a4c838222)) (q (w 0x321645f80150016 0xa7a643c64b0799 0x32261ad8361066e 0x8f2645c1d105ad) (w 0x1f92646c243005a 0x5ea647c0e101b2 0x28b2648c27104de 0xc0c5604a2d838e)))) (q (q (q (w 0xb5401186829927 0x7ac296468385a6 0x45e320811683d7 0x15221a2c2490689) (w 0x1bb21d2c211074a 0x18aa64ac4c70986 0x12042234c978692 0xef207dc38301f6)) (q (w 0x32661c184470056 0x326e162811105d5 0x327637686df0729 0x327e0ad80c902b9) (w 0x2452650c1f913f9 0x165c3594ca38bee 0x2c465888422994b 0x2622653c67d0289))) (q (q (w 0x265c4f74ca98b06 0xbea655c1d10d22 0x14925cfc2f9173e 0x29ac16a49dd93ba) (w 0x32b601382da94d7 0x192c62a4caf93e2 0xbfc1c5865098ab 0xbb42e98bae8ca3)) (q (w 0x32ce07981529963 0x32d602c80550649 0x55407980e906dd 0x15dc3e14cb78366) (w 0x32e609289388f87 0xf1265dc08d090e 0xc0417c4cbd8116 0x33060d08422997f)))))) (q (q (q (q (q (w 0x22820c4c18902ed 0x175c2ed88e3095a 0x331636983609987 0x15dc4f6c63113d9) (w 0x5e40188176998f 0x332e4b383589993 0x3292666c5d711c5 0xc2417c4ca58a9e)) (q (w 0x333e19a833d10de 0x334616382c910f9 0x8d2669c4ad117d 0x19640354cd5839e) (w 0xe4408a8a9e8cb3 0x335e0d1835e953f 0x25f215ec21f0579 0x54c0b8818d0c42))) (q (q (w 0x25f60508123017a 0x2a52591c4a51645 0x35c08b4cd986a2 0x1d563508754822f) (w 0x334a66dc59b1311 0x176c47188a1090a 0x334e2fa88df0bae 0x281e50387431589)) (q (w 0x215c2eb877111c5 0xc2441e8cdd8bba 0x33862ec88ca99bf 0x272464d4cdf99be) (w 0x1e142fb86069393 0x240c6638a2f11ce 0xc4c66187d1117e 0x22842bd8771107a)))) (q (q (q (w 0x17642ed88571196 0x337c4378ccd0bba 0xdd44f447d199a6 0x31434148a1888a) (w 0xb1465082d505d6 0x28345118a9b03fe 0x1e4c51786bf0bee 0xcf4651878b121a)) (q (w 0x21bc0f88a0c998f 0x15de2bb87c30a8a 0x2a8465181f1199d 0x1e1435f857711aa) (w 0x17dc54d87791246 0x177442b863111ce 0x175c4718cc3117e 0x1dc441e45778fa2))) (q (q (w 0x238c2ee88570aee 0x328a2bbcce10bae 0x2d3c47a47c3866a 0x17dc5bc87448fa3) (w 0x15dc2b4883c90af 0x15dc2b188cb19ba 0x15fc2be89888aef 0x21be5328360907b)) (q (w 0x2a5c48d891f0ee9 0x24723bac33d0222 0x74416948bf938a 0x23566328a9a9197) (w 0xd62471c6d31385 0x246e65188e792e6 0x221a4e1c3351935 0x4bc53649c581a6))))) (q (q (q (q (w 0x2d3e26783cc94db 0x194a5bcc3391679 0x7dc321465388da 0xacc2e34cc38d36) (w 0x13fc2508894999b 0x42c087864a999f 0x33762fd860699a7 0xbea66fc4171311)) (q (w 0x17dc48e4ce18602 0x339644a84fe99c7 0x339e2e282590b7d 0x141a674c1a306b5) (w 0xfc6584ceb88f2 0x142a658c1110082 0xf7c2e34ced8862 0x33c609c846499df))) (q (q (w 0x33ce19f83390d3d 0xbea553caa71229 0x1da267ac1250606 0x14e267bc2db0396) (w 0x165c48e8cf98b92 0x33f6183895e99f7 0x27f2659c0811965 0x225267fc3590442)) (q (w 0x7fc54f4d01893e 0x9f41418538953f 0x46400286708507 0x19c623a8bb88233) (w 0x237a681c0e50c85 0x43c0a245778aee 0xfcc2e248df80c6 0x139c6354d0587fa)))) (q (q (q (w 0x341e317862698d7 0x192c684c39108a1 0xa4410d4d0b99a6 0x304c1a8819500a6) (w 0x33cc63f4d0d8356 0x2cb61b98b2c98ff 0x343e3ef8c130fe9 0x2d82686c4e71a19)) (q (w 0x3446267844d07f2 0xefa689c1a100d9 0x1c5c25e4d158862 0x6c42874d178d46) (w 0xf3432f806c9a33 0x346e1fb839480db 0x1fda68ec5870c0d 0x1241184d1f99a6))) (q (q (w 0x43c08588169a43 0xd9440b4d2386ce 0x349e1f188169a4b 0x27c2694c01f102d) (w 0x11440a283f7003e 0x34b600f81489a57 0xf8c47a84911a55 0x171a695c435088a)) (q (w 0x257c42e4d2f856e 0x15b42b986069a63 0x133c25b83cc9a67 0x75c16d4d35899a) (w 0x344e0208d129a6f 0x189269cc10712bd 0x2b1269dc5ab06a6 0xa6431542218442))))))) (q (q (q (q (q (q (w 0x34fe1a88d3d832a 0x31141ca85330ec5 0x14ce49183cb092a 0x35061c681f51311) (w 0x2b2667d8ac9171d 0x1d8a6a1c2170a91 0x16fa6a2c5730ae2 0x1a6a6a3c3f107f2)) (q (w 0x72c16d42a18542 0x45e07281169a93 0x17f41e64d4b8386 0x353630c861707f2) (w 0x45a6a7c59f0c31 0x17208bc1c3008e 0xfc427f4d518142 0x1c5c36d83789aa7))) (q (q (w 0x55a36dc3e3097a 0x12943764717890e 0xaac1504d55896e 0x9dc32c82308543) (w 0x70c321869b0542 0xa860e1887d045e 0x27a155cd270889 0xb9c1ac409f8502)) (q (w 0xb9e029821a8503 0x8c2690c0411a41 0x34842288045007a 0x345c1f38cee9a43) (w 0xbe2677cd050922 0xb1c1504d27838e 0x355e08984508543 0xbac0fc860f101d)))) (q (q (q (w 0xcd454a460f85da 0x4940d78716901f 0x2b8e0898ae28e2f 0x243a129c57704a5) (w 0x15dc195490f8aee 0x28ce2bb8a328657 0x265229fc5770a7d 0x15dc1a449958aee)) (q (w 0x2b6e2bb8ada8693 0x42005c5770015 0x15dc00a40118aee 0x2cfe2bb8b3e802b) (w 0x31a2619c5771865 0x15dc1364c698aee 0x325e2bb8c9684db 0x1d8a2bbc5771459))) (q (q (w 0x47437d4a2d8596 0x17ec5164d5982ae 0x356e0058752945b 0x1a7217bc13505ed) (w 0xcec34f4d5d87ee 0x30a6614869c9abf 0x358600580150e59 0x358e24380891271)) (q (w 0x2c6b2c0150df5 0x359e21584251866 0x35a6215842515f5 0x2c00a80110e61) (w 0x35b61fe893a9ad7 0x356e00a80111ab5 0x1b026b7c10702ad 0x14926b8c00b002a))))) (q (q (q (q (w 0xd4c1294d738a22 0x211407087be9aeb 0x35e658e8c2a9aef 0x35926bdc04108a1) (w 0x315a6b2c00b0022 0x95c1ac4c57890e 0x1eda6bec2d30d06 0x3844274d7f836a)) (q (w 0x83c2d84d818f92 0x2dac21185c69b07 0x6843ca4d85855e 0x362628885269b0f) (w 0x6526c5c4310a19 0x6ac2854d8d8532 0x214407087ca9b1f 0x2e4e1a98b929b23))) (q (q (w 0x364e0d381af0fd1 0x2ba26cac08702b9 0x32342a38415053a 0x23e6107856111f2) (w 0x24e2574c1a712b1 0x15ec2954d97890e 0x366625b869c8a57 0x2ea6cdc491095a)) (q (w 0x5ec0c0832b0572 0xa626cec09102ea 0x4a44c84d9f841e 0x3a407987349323) (w 0x77615781dc9b43 0x190c6d1c2c905a9 0x36964b0844506ea 0x256c0ca8d9f0c55)))) (q (q (q (w 0x1c8461784449b3f 0x124434e84d307c6 0x1c862438bc889a7 0x369e1a6834704a5) (w 0x56a6d4c5111855 0x25b44f2808d138e 0x205c3438da8938f 0x5941364da98c82)) (q (w 0x188405189769b57 0x69c0bb826d0656 0x45e08b844c84db 0x30c0bd82b90655) (w 0x190a310c42d012e 0x75c169497786ea 0x36be0708d4a9b5b 0x35c26d8cb9304a5))) (q (q (w 0x446b04d718022 0x25b64b68bb89ac3 0x2f26d9c375190d 0xfbc2d94db58146) (w 0x9f613e82029b6f 0xbda028c0510321 0x48c0a94db9841a 0x9fc1014dbb80ea)) (q (w 0x9fe2438c0a8407 0x7a45198da716d9 0x4d439a4b6d91e2 0x37c3254dbd825e) (w 0x6646964dbf81aa 0x37062cf86149a5b 0x365a6e1c7b710cd 0x14445964d97811a)))))) (q (q (q (q (q (w 0x17f448e4dc58e72 0x258a6e3c38d1a2e 0x31da6e4c5610716 0xd626e5cc3f153a) (w 0x288c67986150b6a 0x133c35285f70c0e 0x369c51582529b9b 0x37461838cba9b9f)) (q (w 0x1702587cb0f06b1 0x21447c4dd38b3e 0x4bc22887330716 0xcac0bd4dd5820e) (w 0x37666a38c549baf 0x376e64681ef0479 0x120c1a3c3471329 0x315a241c99115e6))) (q (q (w 0x80c30c4995836a 0x147440b420393fa 0x111416b83e3004e 0x205e07a8d7e8a3b) (w 0x11ea579c1071825 0x177440f447b824a 0x177442747fd8ffa 0x4bc4464d7f9182)) (q (w 0x369c17d4ddd826a 0x28cc17181df1bbf 0x2db42ee8ddd159e 0x98c042823a959f) (w 0x60c133809902e6 0x4bc3a982f91b4e 0x215c5624267826a 0x17644288de18efa)))) (q (q (q (w 0x99c0f8820f10a6 0x99e42c81ab0ffa 0x24ca6f1ca9d0a89 0x12144ae4de5926e) (w 0x55a6f4c6311bcf 0xe26f5c1b50912 0x37be2968ded86d6 0x2b3a6f8ca350b89)) (q (w 0x28cc0c44acf8356 0x2b3c6ee8ac105f6 0x6263fe81ab16da 0x6243fec4ad1181) (w 0x24c20c4c5e311d2 0xf8c68b4ac1895a 0x8346ee82fc959f 0x62407780ff111a))) (q (q (w 0x1fc425d89368313 0x15a412141898312 0x6262ee818896db 0x213a6f9c4ad109d) (w 0x37ca6fac4ad1bd2 0xa640c9426784ce 0x37e604c81729bef 0x24c2606c5691819)) (q (w 0x37d642e88591bea 0x280c3a4879119f5 0x99c4984dfb8e22 0x99e0c48df510b2) (w 0x49408280331819 0x2164133843d0192 0x15d44284c0d8312 0x214c14e85d91262))))) (q (q (q (q (w 0x15a41228df510b2 0x83c3a9802b0066 0x32460681f1041a 0x99e0c4885904ce) (w 0x3784429457585fa 0x37862458bb8981b 0x17644988c0d10a1 0x9544c44c0d90b2)) (q (w 0x83c0f88c0c9beb 0x99c69881890aea 0x12ec49842678312 0x62413388590fba) (w 0x99e2f388cc8313 0xc06184830110b1 0x24b454d41898312 0x324025813a8aeb))) (q (q (w 0x3162496c2e30482 0xabc25b86e90596 0x32943c58ac504ee 0x144442b8ca30b2e) (w 0x17dc21a856111ae 0xa7446a4c0d867a 0x142a16fc2df047a 0x594066813b1866)) (q (w 0x24b4170863502ee 0x17dc306860305be 0x21c440b81ab067a 0xa44147819285bf) (w 0xe2c2ca8543043a 0x280c3c984510c2a 0x4ec35e86bf019a 0xb7c0f8805705de)))) (q (q (q (w 0x1f4c3ba84c1181a 0x101421a88170356 0xcf408385f70892 0x12ec3f842df90e2) (w 0x223216fc2df125b 0x23d2698c11d0246 0x90a5f1c4c917c6 0x87c14e82b70eee)) (q (w 0x2f8c16f88c09bfb 0xb7e0c48871020e 0x6526fecdfd11a9 0x28cc6fe8291051e) (w 0xb840bb4291903e 0xcf46fe42e18356 0x11126fec5f710e2 0x1ba46df82cd12ee))) (q (q (w 0x258421a85110722 0x58417082e292ef 0x235c108888d01de 0x280c376845112ee) (w 0x1adc35e84b71a6a 0x23c46fe81f105de 0x13342678c0d0522 0x1f4c08887750982)) (q (w 0x101421a81ab102e 0x846438833d0bee 0x4443e980f515d1 0x21c410888c117c6) (w 0x84649682df0312 0x1a7a148ca631589 0x342c32486fd1b0a 0x28b45968027059a)))))))) (q (q (q (q (q (q (q (w 0xe445d685230ec6 0xfdc6d888d70a22 0x1cec3ae8baf11ea 0x1dfc3c086d3120a) (w 0x10d454d87850ef2 0x366216fc57b103e 0x35b434e42e187ee 0x2ebc38884b70e92)) (q (w 0x31e2170c43505c2 0x17c0d087af0572 0x72422181451226 0x1ce417685230a4a) (w 0x1c5438686bf0cfa 0x2e4c46b82e111ea 0xb7c2e685c90bf2 0xca419682750af6))) (q (q (w 0x205c3e984f71466 0xca647584e7103e 0x1d5a4bbcc1f04a5 0xfdc1fe8d050f12) (w 0x6846414a638d3a 0x15843d788d714c6 0x8ec120829d0576 0x1f0425b84a500ae)) (q (w 0xb8c06880c90276 0x41c202821f03be 0x298e22488710fa6 0x25dc128827505bd) (w 0x23c43e984f714c6 0x101443881070652 0x62440f881709ce 0x320a16fc21111d6)))) (q (q (q (w 0x1ebc46b81a105c2 0x8ec12082bb0ac2 0x32409d87c100ae 0x87c0ef82e301a2) (w 0x112443887d3080a 0xa343e0823a8277 0x724171862b0192 0x1ce4176852503e2)) (q (w 0x23d438a870d0d7e 0xd4c5c988d705c2 0x17242fc813b12ee 0x23c42bd82df0b9a) (w 0x205c3e984e70652 0x21c4202821f020e 0x84447584f70312 0x2924489413b903e))) (q (q (w 0x2eba11dc435088a 0xfdc1f983fd1702 0xaec45842df8d3a 0x124416f42e18862) (w 0x68411d8c8306e6 0x34407782e10f5e 0x13dc21a81df05c6 0x77e40b857b0fa6)) (q (w 0x6540b080a71119 0x77c4bb83530322 0x6ac273832911e2 0x1f4c08888eb103e) (w 0x21c4202813b102e 0x2eba09dc2110312 0x3bc06741df974a 0x24b409d87fc8423))))) (q (q (q (q (w 0xa96152835c8277 0x345a170c4e50ed5 0xaec060432986e6 0x13b43b547fd84a6) (w 0x13245db88f4902f 0x4ee09d89369493 0x258433d8a031a55 0x99a531c6b70d7a)) (q (w 0x1c457f413b8276 0x15841d0874e84cf 0x2bfe08e872c95d3 0x2e0603a81231271) (w 0x2e960d78dbb1ab1 0x192a4bbca3312ed 0x23bc1e68be3953e 0x20403a86fa981b))) (q (q (w 0x31e608e86c6983f 0xb8a6accdbb02ae 0xf126b6c0f51466 0x2d5c1e784030712) (w 0x366636987609b0b 0x4ea6d8c5950a89 0x87461d413b8bba 0x37f640782ea9877)) (q (w 0x2eba6ffc6b705d5 0x280c0a181451a26 0x1c52689c1110cf6 0x66411d4ca7994e) (w 0x95c2e040db81b6 0xe440ff82f09c03 0x380e619850685e3 0x192c68986bd15c9)))) (q (q (q (w 0x3816157869e9a27 0x129422182df0fa1 0x15ec0888435096e 0x99e15d82668fa3) (w 0x381e48289b31819 0x342a704ccb1028d 0xe344a64e0b8e1a 0x38362638417129b)) (q (w 0x30aa707c1111491 0x1fdc1df868d0716 0x13fc5908371082a 0x25843a48723088a) (w 0x30ae3868711120a 0x1bfc0ec8cf31729 0x1a941ba8445134e 0x12ac6158c2313d2))) (q (q (w 0x68c21a849f0992 0x7f429c41d98a22 0x16046544c2b8b36 0x38463198de69953) (w 0x1f72709c11d0ea5 0x48c3a984bb01e6 0x6bc6cb8a85193e 0x21644bc8df3011a)) (q (w 0xd7a70ac13b10b6 0x68415b85c71b32 0x1054218879b1c2f 0x36c42f87dc9c33) (w 0x2ebc0d08a6e81b7 0x17c045838b0f36 0x36c1b883c50776 0x15a421a857b1c32)))))) (q (q (q (q (q (w 0x36e42c84850222 0xcf43ba84c11452 0x216c42c8de910ba 0x4ec4228e150f7a) (w 0x4ec42d8df30312 0x29bc2eb885894df 0x745ea413b8276 0x344c1ba89a7088a)) (q (w 0x35541e6865b1b7e 0x4441788511096e 0x385c3d7465b886a 0x6ac28584150862) (w 0x180c496857b0c6a 0x130430689370fa6 0x21c4088833d0f2e 0x87c18687d30312))) (q (q (w 0x4ec18788cd1182 0x2f56658814494df 0x148c06f85871371 0x1afc4b08739088a) (w 0xe345d787150e1a 0x44421a82f10cb6 0x1daa32dc511094a 0xb7c61a49b982ca)) (q (w 0x1dca658c4450dfe 0xb7c3e888f50ba2 0x12dc2bd8111086a 0x10d465847d1894a) (w 0x2b9401f8c7a9963 0x68435f814505de 0x30d464187150ce6 0xdd416f811111ea)))) (q (q (q (w 0x15ec21a87d11962 0x28c23e8c4a5096e 0xfd45884cb18886 0xd5c2e385c11623) (w 0x1d746588c830342 0x1c343888739121a 0x12943e882df11ea 0x15ec0888435096e)) (q (w 0xfd42e042df8fa6 0x101416f47d18b8e 0xc3c438821f061a 0x29bc49a81890276) (w 0x12b409d830f119a 0x151c46b42df926e 0x29be2d6862a926b 0x217216fc5e705bd))) (q (q (w 0x141c26084e70eea 0x65c0d0879b0862 0x213c26080da9963 0x4ec422830d0f7a) (w 0x36e16f821f0312 0xbbc58d803f18e1 0x19cc35f835f028e 0x23d461a87150d92)) (q (w 0x196c2428cb101b6 0x101406a80df0886 0x87c18687bd0222 0x4ec42c8189108a) (w 0x1b1206dc2df109e 0x44406d84851962 0x211410f830d0f7a 0x213c09d88590312))))) (q (q (q (q (w 0x216449882df10a2 0x317c42e40db85be 0x36c19a813b867a 0x213c42c8189108a) (w 0xb7c42c85d905be 0x36e16f88591582 0x186a0c4c3910a79 0x1c4450187490f22)) (q (w 0xe3426785a3089a 0x1364271876a85bf 0x168e27a88168a7b 0x1ba422282d10a4d) (w 0x268230dc9610e72 0x342c21f465b83b6 0x181447a82c9099e 0x269438686ff03b6))) (q (q (w 0x10d430d8445134e 0x181607085110bee 0x148616d85210c0d 0x1c543868a2f121a) (w 0x133c0208c9c902f 0x1c340a288f508a2 0x21e2560c4350cea 0x14864cb890d0a42)) (q (w 0x1d9c587c33f161d 0x28bc16d8d3703b6 0x2c6e365878b0e12 0xcf41c58a0505d5) (w 0x21e458d4a05858a 0x34c40ad4b1b888a 0x250c04681b513ca 0x351c6cd4cb189ee)))) (q (q (q (w 0x24143ae845111ea 0x2a6c3bc87811a27 0x3856445857b086a 0xb543548d130d5d) (w 0x17343e980e11a27 0x1fc44458e151962 0x10d406d857b0976 0x139c0d58d9e9c2b)) (q (w 0x1f4c088887106a2 0x1fc470a81071962 0x3762658c60d0976 0x144402480d701ca) (w 0x1d7417682d508a2 0x1afc51789050ec6 0x2a6c3c287790f02 0x367e162857b086a))) (q (q (w 0x114447a8d471851 0x24143ac82eb1b5a 0x1cdc39c86bf145e 0x10d429184b70e82) (w 0x17e42e482c50af6 0x351c34e45239b3e 0x24143ae845111ea 0xb5435486af1853)) (q (w 0x17e429183730886 0xb142bd84351b3e 0xb5406889948a47 0x1fc454d8785145e) (w 0x376606d82c50976 0x1d743d784151a5d 0xb5435787210a0e 0x139c4a1899501a2))))))) (q (q (q (q (q (q (w 0x6d41628523020e 0x183444584f71332 0x36c2bd84bb0fe2 0x1de461487809a5f) (w 0x17346894c29886a 0x38421a8c290c0e 0x344e06d84a5096e 0xa9c1e685a10b81)) (q (w 0x76c0eb876719a6 0x1e043558a2f0eba 0x1a6a70ac10f0f0a 0x170432182af054e) (w 0x1abc2ca83750eba 0x172416a862b134a 0x38543038cdd0b9a 0x42c087835109ce))) (q (q (w 0x38425b84a51a26 0x10d469787d3062e 0x36c44584f7059e 0x18d4658860d0af6) (w 0x370a658c8e9119a 0x122427b8d9308f6 0x1fd40da89c688f7 0x41c6cf847a9a5f)) (q (w 0x13dc06d8d9302ae 0x12ec09e81c30912 0x370e1538dd288f7 0x31644c4838f0899) (w 0xb541638dc30ece 0xb140ed8d2f071f 0xb543558d37094a 0x1d7423d80d1096e)))) (q (q (q (w 0x1de43c08a2f120a 0x15ec54d84bb0f0a 0x70c06d84f7086a 0x41c4b6447b827a) (w 0x1fd40da89c70a46 0x70c23d85f70976 0x11ee27b80db027a 0x12dc43c86051581)) (q (w 0x342c5a74605894a 0x25b621a8ac111ea 0x1f344dd85931ba9 0x10d42958bad06e2) (w 0x1cec3bc89050af6 0x2a6c3c0875d0efe 0x1f32295c7d70bee 0xb443b189630a22))) (q (q (w 0x11443df838b0a56 0x241416784351b3e 0x1dfc38183d90ef2 0xb4607085691536) (w 0x26ec02385570f99 0x3843eb87bf1a96 0x454638452b820e 0xb143b1c9db198e)) (q (w 0x1f5c6e182d10a56 0x87c07080d701ca 0x26cc3c286bf0af6 0xf643c0875d0ef2) (w 0x36c54d877f0e06 0x1f5c70a8c2885a3 0x34dc2528375071e 0xf6416884b7088a))))) (q (q (q (q (w 0x28bc48287030eba 0x1e143bc877f0f02 0x36c2bd84351536 0x236c6a38d7885a3) (w 0x1d744dd8d550d0e 0x21d432186411366 0x43c35486af06ea 0x269408381110216)) (q (w 0x1f5c0708d1305aa 0x17342e485f71126 0x10d423d857b05a2 0x36c31884f7043e) (w 0xb143b18d9e85a3 0x87c06b80e51aee 0x1e1435f8405059e 0x2a6c3c0875d1b86))) (q (q (w 0x14ae2bd80db0bee 0x34dc25281db071d 0x1d7429584b70d56 0x1de43c08a2f120a) (w 0x10d42fb8a9b0f0a 0x14ae2bd840501b6 0x21d43eb81110a45 0xc2418984050a56)) (q (w 0x18c427b80db05a2 0x1d8e65d887285a3 0x6ee0d781bb1749 0x11413b837518e1) (w 0x2b8c48a844506b2 0x1c1c36589db05d6 0x1ac44cb89071246 0x6ec06882d50d52)))) (q (q (q (w 0x10d43b182c5067a 0x1224476888f043e 0x271e1c5844c8ec7 0x9dc1ba82af18e9) (w 0x2b8c2228359008a 0x1c1c36589db05d6 0x1aa43588997120e 0xcf40dd80d105aa)) (q (w 0x17342ff8cbb10e6 0x223c06d84350ec6 0x378a0ddc48911da 0x1d8e1078963155a) (w 0x21e458d870d1a11 0xe9a4edc0e1086a 0x2b061e083c50806 0x23644ed8b4f86e2))) (q (q (w 0x4d437d80850ec6 0x23b44478449025e 0xa461488914974b 0x282c17e833503e2) (w 0x41c5d24c298b2e 0x12143b188d91852 0x18c406d88ed0ad2 0x17c669892a974b)) (q (w 0xe341e083cd1a2e 0x1d8c46c85570716 0xdc41ba8569090a 0x19ec3838445165a) (w 0x1abc35889b30e7a 0x17242fe82d50d52 0x13dc21a8ba50b9a 0x36c07088ed111e)))))) (q (q (q (q (q (w 0x18c416881bb0faa 0xe345d14b2d9962 0x24144b64ba3899e 0x30a666983cc974b) (w 0x326a63ac9971205 0x21cc508c33d1422 0x36c0dd87d5165a 0x32c431882d111da)) (q (w 0x21cc50887d48377 0x23b40dd83090626 0x32c431880db05a2 0x2e4408f86c68377) (w 0x12240da89e51bd6 0x3440718d910fd6 0x1d436342d1859e 0x356409280e91272))) (q (q (w 0x1fac24481b513ca 0xfbc1d34a118976 0x6404289f10782 0x220c09781350d8e) (w 0x28bc6334b2d86e2 0x95415387931312 0x369c48d8ca305be 0x129425b8435066a)) (q (w 0x1c241648b5c9a13 0x111400c870d12da 0x4bc59686c710f2 0x231c6848a0b1b72) (w 0x11242b484850ec6 0x129425b88151106 0x23441688a110f96 0xb4621a80db0c62)))) (q (q (q (w 0x26ec4638d091415 0x28443e582d1020e 0x18c446888151106 0x279463c42d181b6) (w 0x36446f58dbb0912 0x2f023b1c1ab01a2 0x28bc49186cb0f0a 0xb544b6c6a9132e)) (q (w 0xcf425d87eb0ec6 0xb3c1688869058a 0x18c446885f701b6 0x4445318c9a85a3) (w 0x21a46c887cb067a 0x234416883090626 0xb3c0dd88cf1106 0x6ee658863101b6))) (q (q (w 0x38c54281b50fe9 0x16437d42d181a2 0x282e30686348ec7 0x159c0f383850a59) (w 0x344c2bc8ddd1423 0x257c596c1071116 0x282c4758a930fa6 0x32c647481bb09ee)) (q (w 0x2a4008837d077d 0x15644687c100aa 0x16341d38b931b9d 0x28441df853f081a) (w 0x1540038085070a 0x6542b3881f043e 0xd440c8816102ca 0x1daa02ac4e70356))))) (q (q (q (q (w 0x59402a84250856 0xd4427381ab0322 0x1fc431a860d165a 0x32c418387d30976) (w 0x23a40dd84f70892 0x1b4c5178d7c80ab 0x8b454f8c2e8153 0x1d2450186a505aa)) (q (w 0x265c69a86e9096e 0x1aec35e84cf099a 0xcf417587970d6e 0x8b616284350bee) (w 0x79c1c28ded1421 0x3843e9808d1a62 0x357447a453f81a2 0x1aa448287c188a2))) (q (q (w 0x12dc252853f05aa 0xb14474888b086a 0x13dc083822d020e 0x36c438888b0a2a) (w 0x14fe0dd88e900aa 0x114447a83f709a5 0x1ac401d89050e0e 0x3a416a888d0d52)) (q (w 0x6d462b80d101e6 0x1fc444584f7086a 0x34aa269c2c50976 0x1ac4482867b0e0e) (w 0x2cb64818a9f8d52 0x222c26987d301c2 0x141c51b8c3289a7 0x139c07980e9111a)))) (q (q (q (w 0x1f4c4a281b518ae 0x282c47584d30222 0x21c425d87f10a7e 0x13dc06d88e900aa) (w 0x51202ac1bb0a2a 0x9c00e88790cea 0x1bba29fcc8709a7 0x4540548c2f06c6)) (q (w 0x35dc162833d198e 0x1014167843501ae 0x1b2c5e04a0b8bee 0x2a44cb87850f26) (w 0xcf408a811305aa 0x338a5e0c5f7058a 0x248c36587851b9a 0x32c63548997145e))) (q (q (w 0x1d14321802710f1 0x112c26785371aaa 0x3840888b2c9a5f 0x1542ec81ba965b) (w 0x6ee4f286fa80ab 0x34407189950fe1 0x594701888c932b 0x32e06581af01e6)) (q (w 0x1c6257fc12315fd 0x18ea6acc123023a 0x148c45c4d5d80aa 0x183409284ad10ce) (w 0x36c02a81070c6e 0x181a291c13d0386 0x243437482d30a36 0x15431b451b932e)))))))))) (q (q (q (q (w 0x364c4a28bb89af3 0x148c256813d0976 0x344a291cd5d0626 0x21fc6bc860d0af6) (w 0xa425dcc10700aa 0xcd46d382550b4a 0xb1c17e82fb03e2 0x17dc45d851117b2)) (q (w 0x204443f88c51376 0x112c6d442918612 0xdd448289b313d2 0xb544d288bb0d52) (w 0x256c2e685c9041e 0x42c0878e151536 0xa44306857b1a26 0x10d417283091772))) (q (q (w 0x129425b887f043e 0x172606d80551aba 0xcf44adc3f71b35 0x241464d88f5175e) (w 0x44448186a9120e 0x22e43e485c910ce 0xb3c21a8d8110fe 0x12b429180db00aa)) (q (w 0x17260d38de08a47 0x3243a780f30ec5 0x234245856914ce 0x172425787f3087a) (w 0x15446184af0fe6 0x17266ae83130a46 0x23e446c83911b49 0xdc41c586fb010a)))) (q (q (q (w 0x1114228812f026a 0x265c4b089050eba 0x19cc33c84c70dda 0x50c44884ab0cea) (w 0x127c467888f020e 0x68c06d843501c2 0x148c46185c90faa 0x1d8e6ae830900aa)) (q (w 0x19cc4b089051141 0x76402f81490cea 0x10d424f821f0956 0x3842648891021e) (w 0x35e20ecc1a301b6 0x3574184876312be 0x265c69b89888ec7 0xfdc450c3370676))) (q (w 0x320c485867507c6 0x44460c823b0c7e 0x233c447876310e6 0x68c06d80e1093e) (w 0x148c46185c90faa 0x1566ae85d900aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,65288930955623952536486021),(23,7969880750134456926341),(38,127558852092039),(40,8191210140627507470471),(42,77682781830419692210806869),(54,17614096554156082120555970151365787652),(55,972878684850626695),(79,1216014784571498502),(84,8782530966338594028248931724574726),(99,130869245464505973024653331),(101,614086269754229171809661690005),(103,86321730322579),(109,6235476935654773530676),(125,14295441541),(139,56826403581735156358489833177929146389),(140,51509329287318229683920247373133037572),(141,25994340335139282386731012),(153,28317776298909169624835092882556359134184931999748),(157,75263934161626724898889780),(179,122060488810643),(196,272378244514514778270625611783),(221,41875063323312256233845407101609885820),(222,127008022667411),(223,127008022667414),(224,1616862093402497118),(225,548888),(236,21193658327148424928015424374112936497176165924889),(238,10773348925949834731524),(239,2109625644049759195788039638269977),(244,828761848849604741),(245,8707908163811694452869),(246,1026919682362613892),(247,1026919682631049348),(256,10846928735012546469894),(257,520002970203373528736757681221962320642054),(258,10847144912192706764806),(259,10847144912193109417990),(264,99516339634323),(268,8560329690579020873862),(269,1035923583082487942),(270,1035927981531652230),(272,886398317425758372751909134373),(276,3434430467545675139617442544597636995849723910),(278,172884213733463818491512453273053517226006),(285,26297272829385728552280084),(292,1806001728584532012),(297,102266259734690),(303,15975366782983526973452),(307,6383334645811997974663),(308,1720444882952806462),(309,76171071437359852419358856),(310,42706622005485980760060997551237791889),(317,886461786031288140784453672992),(318,10847144917140509089798),(319,8301863596116787011719),(320,1441182120549867543),(321,13208337187768711503919),(322,130870278536229392593764366),(325,4564057206446336809721012212007047),(328,1557201813903546793117428536859796627703627041358863573012),(332,16040902799),(335,1819512527466668073),(336,27038962371691805634444794568189611609302321119236),(337,38387896264764402096791593),(338,1441185968773398545),(341,6896266878942124250284575321800708),(350,97318457409577),(352,11879645328),(353,13208364209366676987945),(360,5152348601475401448999324421103637),(367,38387232159450403762200638),(368,1117016417613070540),(371,1035923583082487951),(376,257522661221316971963724513287),(377,1121523314164293729),(378,218259904036963),(379,855785096552431751),(384,101717107875892),(390,101715093651496),(396,1116994424628510761),(399,15385134030717125541914),(401,1135011022027194523),(402,76774980719648480066453646),(403,104466222637213),(404,20605184120177088583188296594428018716),(405,1139514621251829917),(409,138551150149807),(418,38085074311363111413989420),(419,105015642824869),(420,1148522920622260386),(433,224307217989731),(437,16913375373),(438,887298196832829572),(439,896305396087570564),(443,1459212463857246212),(444,1459221259950268420),(448,125908578640020),(452,1026937276964839556),(455,18481884193362856778855716637635741726380052232594999138746372),(457,1468220762757849094),(458,1468229558850871302),(466,1044962121572753543),(467,1035945575865442438),(486,15053020595190753755202),(488,923326993851793540),(489,932334193106534532),(491,986377388634980484),(492,186922681524277),(498,484579704875981214396874133141171615416356),(500,1044953874564694152),(501,1121523315238346888),(512,128452427041132916653998094),(514,1491011),(520,1468229559052197894),(543,1837528577726857282),(554,1657385142991847465),(555,1121523314164293758),(560,999917878961684615),(562,1013431976379195542),(564,1121515609998917656),(565,9150292209824074612868),(573,2832533598839112156972455877735173468128469077),(577,8560118013149324714119),(589,9445746396066468855963),(617,25691629188329614759591941),(618,311992929939422362203222278210),(631,1148536666665377990),(649,13208440770560342286377),(653,126035128930338204230787122),(654,462835196298483054924904660332433415225350),(656,126035128930338204432113684),(661,30243365007702013190555082921748389973),(665,8377442341600506425073592768544774),(670,1148554259522642124),(671,9683451996560131978845315613720726800782755774470),(683,1612358492500041798),(698,202868284932197),(699,1040433780048076967),(708,13429788191944442740780),(711,138554371768492),(712,8744783615018199654548),(713,8523422683936004055175),(721,140204377366732),(722,314470321470415540720478142508),(723,13503584176538181550126),(727,139654017630382),(728,131407076245678),(729,139654017433774),(746,1909593318791725106),(759,136901949841561),(768,14757962780698666025018),(770,11602063187185955664350003984733210292079885991956),(775,562214267069036816479660004715971211501590),(781,8458066893528130193255825274339381),(784,5131957236223072967631589717713032),(790,13134568226422339821604),(798,1265559329550417942),(799,26297272838392927807021076),(800,1769950938648330244),(801,1787965337157812228),(802,139654687866980),(803,126033542186047456325828627),(804,1823994134176776196),(805,1842008532686258180),(806,1121479876609220632),(807,229251731570708),(808,103370500236976676494098519),(809,123709488234656),(810,1445714860993806384),(811,27917795360),(812,19948161548430509430849540),(813,250089580634885929502739955717),(814,2416905),(815,3350793),(817,3350799),(818,3481873),(819,3547409),(820,1769972931565568044),(821,15680218877804174147596),(823,2629943),(824,7932928706946014584982),(827,3449113),(829,3514649),(830,3547417),(832,1121524411662123108),(833,6247229765881803170348101124898822),(834,3350821),(836,3252519),(838,3350823),(841,3449129),(842,881506399244266231986032812052),(843,3547433),(844,14352044320389790793794),(845,1783483730447679532),(846,311992929976338370547801489474),(847,1819512527466643500),(848,1842030525603495980),(849,14794766178158820032578),(850,14942340130748496445506),(851,307042076661112988414421516332),(853,115154169283443240294711316),(854,3121461),(857,38388006954236044078727216),(858,13208364209916567248966),(860,3137847),(863,3547447),(864,756685010740740136),(866,279240770760917012),(867,1026900988382969956),(873,3547457),(874,3187015),(876,3252549),(877,37480390189263293207773188),(878,3318085),(879,3252551),(881,3318087),(882,3318097),(884,1878068121400131634),(885,38387896219722907459764274),(886,14610298737421724516418),(887,1945622115810689074),(888,1544801748974714930),(889,3318109),(890,954843394345042004),(893,1134987379439861884),(896,22884515872),(897,3449173),(899,3514709),(901,170977615298580),(903,140203706269879),(905,1153045214162165920),(907,1013411083510292628),(908,1143994578694602878),(910,1396163716931960851),(911,981902380337037398),(912,1013431972687716497),(915,29319919473846178935898120),(917,3514721),(918,819735405523927094),(920,1035908187637710950),(921,684627416702812184),(922,1008886589873487968),(924,3416421),(925,3449189),(926,3481957),(929,2941225),(931,3449191),(932,3481959),(935,70126110225840184721842312),(937,810728206269186100),(938,1652879341253935148),(941,33249445004553216239992870),(942,3481969),(943,657604719426961424),(946,15385052987364913618985),(947,6247244621162274576897000062631940),(948,6247244621162274576897001472032774),(949,136354073264332),(950,10957852425724613115940),(951,1116993323170717828),(952,68726255165481),(953,1544768760739938326),(954,4686035996358532849689),(955,136348636086288),(957,3121473),(958,1035926878865449012),(963,3137893),(964,124825649627337670324174870),(971,38386863152510234679238678),(976,6752319063033396625460),(987,8301863588420205617300),(992,465527215438950560121555613528082893783062),(993,1720480069539831911),(1000,1657384043480211504),(1009,11400574283493642354724),(1019,15053020599039514230850),(1021,107598235332395619655786537),(1022,4219201763848670492047683966058632),(1023,77380587534761644086501524),(1024,6789226070776395014292),(1025,238718271262851104),(1027,238047824592932),(1029,886454532439467932373360123940),(1031,140754602958911),(1033,11363649242107861958661),(1035,103670001267467563626307604),(1038,1148557009174143198),(1040,15237433991081509568534),(1042,257522057164172478927826354196),(1047,6493974569610130817105),(1054,269902968825080357342314709038),(1060,1747442840008957956),(1067,197370861035621),(1071,1013431976446263453),(1072,37782843027617681242398752),(1079,216190375977713672),(1084,1878047778421514260),(1086,2150190453584585897409895756611588),(1088,1657456061760471088),(1090,10921224649951651635236),(1091,3456759802610970293228846808983953707041439748),(1092,1121523315238158504),(1094,136349240836228),(1096,28412966877236173258014740),(1098,15053020599039849799746),(1104,567608602343815729944972586764578786287636),(1112,9150521906049991196817),(1119,38387896242240905932324934),(1125,1387164214124494889),(1130,563017030409109552),(1135,10330568516986596392967),(1137,794795892453346561441669709856),(1139,25703202864),(1143,12618036870511105556559),(1144,6936804533563372576901),(1145,1720444885033271358),(1146,1540282755446382614),(1147,4612235518061979672614),(1149,7674638264415596716168),(1150,33249445004552116728627268),(1151,28412966809682178847457288),(1152,1387155418031472665),(1153,1387155418165714969),(1154,3383639),(1155,3383607),(1156,18740379517029239962648584),(1157,25691961310803128658108438),(1158,3416445),(1159,633902378470230584783518539926),(1160,131401304367238),(1161,10330568524683647590420),(1162,1720444884832018494),(1163,34896786078917436165541591087193280535101471506436),(1164,1265563178176757782),(1165,572025879065509936),(1166,1720444884832018526),(1167,1540282755446104086),(1168,140202229817497),(1169,3383679),(1170,3137917),(1171,6936791011218812985484),(1172,954847243776589908),(1173,10330559503190271901704),(1174,136349911851093),(1175,1387137825643929625),(1176,16711122996),(1177,12080611380),(1178,9150657044827889516646),(1179,1482876),(1180,8302007711854148894856),(1181,13208364209916567396422),(1182,119309091897396),(1183,14563876948),(1184,14563311640),(1185,14563876960),(1186,14563409944),(1187,12581251468754743345222),(1188,2793769),(1189,12950091770787864870978),(1190,255044968012293734397450125334),(1191,1724931989905735712),(1192,9445881507353825247377),(1193,9408961001457536663736),(1194,119307280056406),(1195,2941271),(1196,6789163015433339715732),(1197,38085775481313039399575618),(1198,1153058408301527209),(1199,140200082071702),(1200,3416405),(1201,1044962120432017577),(1202,1445708813008764960),(1203,2629941),(1204,127008090284182),(1205,123709555400854),(1206,1391682112235454526),(1207,140202229817479),(1208,1720444884831944759),(1209,3137857),(1210,69521204589656107308613785),(1211,9408654724793481052317),(1212,119309092462644),(1213,118761551667348),(1214,42706621894078026427078628511581274247),(1215,11363577185613537116185),(1216,945882303675396962261567692846),(1217,1724939137671037008),(1218,33249445004553216240173104),(1219,2072660),(1220,262470492037476332793191841836),(1221,828762948092739719),(1222,101167351906367),(1223,3449175),(1224,7010591510957722378375),(1225,13577299091390624038989),(1226,614086267798590569366935740437),(1227,3416373),(1228,101716168220726),(1229,1955580069388444942356),(1230,187470289715220),(1231,25692699239112873404039188),(1232,25692699239113973116993556),(1233,14563876950),(1234,267426484283635822124312592404),(1235,257522057164249056065618214932),(1236,20737032224),(1237,1044936279962443912),(1238,140754468438125),(1239,68010047053911997807755400),(1240,1013428677844189334),(1241,3383655),(1242,886458763938104537795170590758),(1243,38387453524886736060530736),(1244,1117005970977038491),(1245,1040432681274646678),(1246,115465033918152339079282710),(1247,118761551200325),(1248,84122774044758),(1249,11437841561061196996633),(1250,28317776302989068642130713966038496449290116964356),(1251,1540340480276619346),(1252,3210012722242485747737),(1253,4612235516959112183828),(1254,454892702174281748),(1255,176475173437460),(1256,972861642219094161),(1257,21475172384),(1258,3121463),(1259,2287643989510319243286),(1260,1121498015665127448),(1261,1416263395516112269887184883626915081012584470),(1262,267426484283635801780595769380),(1263,571987392601571360),(1264,2531625),(1265,454892702778335270),(1266,65288783422205409042309253),(1267,38387896201690914952200230),(1268,31240779577655527425639675988981227375052806209540),(1269,202317321011248),(1270,140204444598497),(1271,169328482099236),(1272,262473514794756239832709087236),(1273,114861087508179586827198500),(1274,12618144956902162448454),(1275,14899962013),(1276,1441221703438303264),(1277,1026940575633997924),(1278,1396149973036736550),(1279,62871706505693199774892168),(1280,10846928735012546469897),(1281,3514711),(1282,60148745390680774917136406),(1283,272378244514577812723161440294),(1284,10920927384338698674214),(1285,247750821026538649702860982124161177673749),(1286,1396185707164639270),(1287,139654687866964),(1288,129757741392005),(1289,1540282755446382662),(1290,279252317310812180),(1291,1873552973880434726),(1292,136903559659604),(1293,176480005865580),(1294,563017030878756896),(1295,1544764912113598486),(1296,216190375977730068),(1297,208915598884909),(1298,1711436586065715249),(1299,120411020517526),(1300,136901278072884),(1301,8191210155471317213334),(1302,15237573608719084118071),(1303,3547445),(1304,114861087508179586827198532),(1305,851279847053607069),(1306,3023201),(1307,17114554525),(1308,2531609),(1309,1333121018595975206),(1310,10330415389651463372805),(1311,15384967400829044949012),(1312,11363577184513824161817),(1313,1860056471401062438),(1314,1121500773102297238),(1315,1720444882952634419),(1316,4685909891720541560854),(1317,1751936540138848260),(1318,8191210140627708854419),(1319,136897519493157),(1320,27917680672),(1321,1135032458745290793),(1322,2810165),(1323,26297162157928486757777430),(1324,3481897),(1325,257506036793989633953746812936),(1326,175925081907225),(1327,140203706245310),(1328,1153058409375269017),(1329,6308091860250353609142682482032660),(1330,1445673074249859080),(1331,1121489226485145748),(1332,12618144956902162473030),(1333,115463779539564123392483348),(1334,117110270566547),(1335,1148539964663251119),(1336,1044953873960206417),(1337,6936754982421794029713),(1338,1540278906014556182),(1339,216190375977730056),(1340,136903425556564),(1341,1044953866242154565),(1342,7674552683927042113669),(1343,7969822190145430036613),(1344,113260906021007),(1345,118761550553109),(1346,1121489226686472340),(1347,38388006945228844958466096),(1348,175926021455889),(1349,175924612169745),(1350,1013430327178879174),(1351,954848891298914388),(1352,1153058409375260825),(1353,140200082071705),(1354,140754602959038),(1355,1720444885033271351),(1356,14093884498192760496183),(1357,208915598884965),(1358,139654017376430),(1359,6267527041043050268294787979460628),(1360,572025879065829414),(1361,12617996332616565071891),(1362,1607845547359404080),(1363,945894393560854487196821405758),(1364,7969822190145161576581),(1365,127558852329543),(1366,127005942538415),(1367,936861431831044165),(1368,846777897163235461),(1369,1035944471051493460),(1370,65288783476248604302254213),(1371,828762946817564807),(1372,1040432681274491015),(1373,8191210148874247389329),(1374,4685968442362444513312),(1375,131403989049519),(1376,70126184012817578937352326),(1377,15975263196342934249477),(1378,13208364209916567396390),(1379,1148541614534877334),(1380,7748766889280406320438367570681950),(1381,13577375654783514107952),(1382,101167352037439),(1383,307041169819174324852394311708),(1384,1071978770998018193),(1385,4685936921015491215398),(1386,1720444885033402430),(1387,846816276540187612969203023894),(1388,93701196901639459355156502),(1389,9445881505701738938530),(1390,140200014946457),(1391,14698602653),(1392,3023129),(1393,1396163717401862163),(1394,1396149973036507155),(1395,136354743525417),(1396,571997214891512016748615368839),(1397,140202229817542),(1398,108202698242201285109932073),(1399,140202229817551),(1400,136354408882380),(1401,140200014823447),(1402,108208011408953200889102437),(1403,111225012782220763120140325),(1404,11437229051169969717255),(1405,1144034165945630846),(1406,7674638256169058181253),(1407,819739254955474998),(1408,122060287959175),(1409,7969961814377993674887),(1410,25503432811),(1411,208915733127269),(1412,14020660528483910279252),(1413,972895730905170070),(1414,136353871487108),(1415,1720550988039798831),(1416,274854728797754439354754285584),(1417,127008492945623),(1418,122060220833942),(1419,140754602934455),(1420,1603340298196131876),(1421,172883715272957966974168034506966216900614),(1422,13208337187768711176199),(1423,136354073264205),(1424,886471457437845056170932953120),(1425,11954053159750426206212),(1426,1135029716073300092),(1427,13134568226422474448964),(1428,1603338648727167012),(1429,210015244607582),(1430,262473514684107295089345601561),(1431,115465402853049207104331808),(1432,65289927187903518518485139),(1433,89464348029139843910148101),(1434,127008023158934),(1435,1391629878721429524),(1436,118210252169382),(1437,972895727079120967),(1438,1720444884026376251),(1439,8043748802220791185540),(1440,8560329700476840444040),(1441,2941239),(1442,563017030878871584),(1443,122408425186410819356295234),(1444,1004420928631717972),(1445,140202162454711),(1446,1135007168165748790),(1447,70126184012817574910804037),(1448,279253417023897622),(1449,1044953874564259973),(1450,25568870432),(1451,70126110225840184721735812),(1452,120411020517574),(1453,70126110225840185393381574),(1454,238047824592916),(1455,1153061707776245966),(1456,1720444885033402462),(1457,1468220762757849127),(1458,1396172513025081391),(1459,13208337187768711651407),(1460,7674638256168252850309),(1461,175924880547857),(1462,9187307307807158878344),(1463,1148554810150944999),(1464,9445746397715736682656),(1465,1153045214162182304),(1466,68010157747887788702957702),(1467,1724945734069534770),(1468,210015244632123),(1469,210564866326629),(1470,1035950524204638342),(1471,7969822201690503454853),(1472,8302007711855222661255),(1473,1914090321751965744),(1474,15101255833),(1475,1044961020786016365),(1476,972895730301067417),(1477,13577290084191100600337),(1478,7969822190145161461895),(1479,1720444883556876350),(1480,7969822190145161560199),(1481,140203236507823),(1482,562167573797991605099480959979389916266540),(1483,549707644132965457773498335366),(1484,6198813158030546354216),(1485,1121527164670107745),(1486,14130701413602044952614),(1487,8486358059002946240680),(1488,12654961887705280823366),(1489,314470019275912684101796749334),(1490,311325883165638893071464152589277592789580620805324804),(1491,38387896264764402701156432),(1492,1035925232349929606),(1493,1616862093402554430),(1494,1603340847884836900),(1495,12617964804669589348377),(1496,169328482099220),(1497,11437553330685045284889),(1498,1261061223655587860),(1499,12655038445049581330454),(1501,38387453493361538668937248),(1502,1153045214564909209),(1503,115466435870718985784246321),(1504,21104029981900300370021548501644795924),(1505,572025876649533493),(1506,136903627686038),(1507,118761551274117),(1508,1013431976445870225),(1509,140203303690447),(1510,1013431976445870161),(1511,1013428677374501024),(1512,1387155418031472669),(1513,7969714099905612644485),(1514,6937351691901245574964989965533191),(1515,1657381842846081063),(1516,4501446951832146821140),(1517,136904298913942),(1518,136904701575303),(1519,1153045214564909213),(1520,279253416822439958),(1521,67964043233924354043150126101660057604),(1522,1032535084037082625523725967380),(1523,1396185707164614678),(1524,1396185707164639254),(1525,1720444884832075831),(1526,1153061707440652448),(1527,14130701413602044952646),(1528,7969961801733610045576),(1529,61147003097275227364555517762478899266),(1530,1616862088905768998),(1531,77380661330765483305795744),(1532,127558852354183),(1533,15385134050509878386741),(1534,15101255815),(1535,1013431976446238880),(1536,70126220762173494038659208),(1537,123709756727450),(1538,3136315825087020679188),(1539,1153061706366836926),(1540,7969822190145161576583),(1541,7969822202790015082631),(1542,267918644895784199447479418080907264428498130846236676),(1543,68010047175511386971357332),(1544,21475344425),(1545,140200014823574),(1546,1040432130579177622),(1547,140200082071718),(1548,84628017489329076144701465),(1549,571987392802979862),(1550,981901280825409620),(1551,9297920205609078169724),(1552,139654017433777),(1553,103367843513969610435764303),(1554,15053020597939532824642),(1555,122060287959187),(1556,2150158273491163044391430960373764),(1557,13208337187768711438383),(1558,1153058408301519017),(1559,15089819494550180372486),(1560,981897982155882520),(1561,123709689569415),(1562,15237433991081979469849),(1563,123709555400851),(1564,4237560836368527143661732561939059442133909510),(1565,4665409825786960047547857780129925),(1566,6789122479188201341073),(1567,1040457421293019305),(1568,1040455223679320279),(1569,1040435979876753577),(1570,1720444884026613847),(1571,136901479833663),(1572,1071984270166646959),(1573,6124994650490130194503),(1574,10330361346455935025169),(1575,7674633757517434462344),(1576,1153058406153920665),(1577,1400689311288770615),(1578,30830486412040401280090116),(1579,8301796029477522948244),(1580,2576128491667288936085707345477676),(1581,15385156568508619440178),(1582,7748752081750438496603893685411872),(1583,140204444491966),(1584,9445854489604955504793),(1585,29058646064),(1586,25568985136),(1587,1387155418434150425),(1588,1013429776952729733),(1589,140204712927415),(1590,3136225744847934586905),(1591,1116979029519540358),(1592,252559716987521837668862312452),(1593,12876304794493026664514),(1594,1878047777549099033),(1595,1071983720276615337),(1596,8412404431376664789092),(1597,19948751844240868136501252),(1598,262460819745340580137078677510),(1599,1000371008844328908165869068332),(1600,14093884489946423287870),(1601,28412966877248818111520788),(1602,1008926177124515936),(1603,262470492037476332790507159556),(1604,14906410421715883860000),(1605,11363649242107862130708),(1606,8560118009301034123397),(1607,954848886466486293),(1608,1067448230181314708),(1609,824258249356419222),(1610,119687567288493311217205314),(1611,9408911456361258516642),(1612,972894631460651141),(1613,11437373172956055117849),(1614,262474119257666047147430658054),(1615,7969822190145161552008),(1616,11437445230550093045801),(1617,1720444885033345086),(1618,4686036001307274756144),(1619,1544748417559986184),(1620,309517956961044677848063229998),(1621,1337624618357661737),(1622,1387146621938204677),(1623,51177428020752459749913281373636304916),(1624,6267579042081187684210558640947266),(1625,55616823422432118175875205),(1626,76774980796214072717869191),(1627,4381493223491685054086858595696774),(1628,8302007711856162185352),(1629,1013411083510423705),(1630,8560262142083107987601),(1631,855784546662424742),(1632,101553310987325458780266521),(1633,17613609726801645310645872814238875652),(1634,29058531360),(1635,4686036001304925888565),(1636,846764701413228677),(1637,20737146928),(1638,1657384043480219689),(1639,1010265462141159845005571407904),(1640,2150190453584401461496005454520324),(1641,15089828501747556081668),(1642,89464347812967061796225029),(1643,1441205211233648665),(1644,140754602959031),(1645,2251609940426824538008949281472556),(1646,208915598770235),(1647,2150175605558518084890695901233196),(1648,855784546662424726),(1649,1720444885033345118),(1650,1010265461440143036158426234912),(1651,1657385142991847469),(1652,175928370511897),(1653,1013431976244936864),(1654,1153045214564450449),(1655,7464233775313929065273563631976476),(1656,1013431976379195575),(1657,1819524075560099884),(1658,104465887043737),(1659,762603103169222970812420751366),(1660,13208422760010325221414),(1661,115465624213968196417077286),(1662,1148518521636069526),(1663,96725502829749450922336293),(1664,15053020599039514255426),(1665,119989023840511190087385094),(1666,1657381843852976176),(1667,1148557008301703358),(1668,17448716534347396932838823253180704156217233547289),(1669,8296352310013454361379438493581316),(1670,77077507516117049029140630),(1671,6125021676485269176348),(1672,115465033918169381509677135),(1673,1884584492360144005296582571346024469098602518),(1674,8560302668982195986568),(1675,307041169819174324852864073756),(1676,1153045214162190481),(1677,1468229559991721990),(1678,1711436586065633325),(1679,2150175604651971303139510736576516),(1680,846840451219166216171825692679),(1681,247614304797877565876598923268),(1682,3689691126247949647876),(1683,104465954168995),(1684,30225949706249592599814150),(1685,465562775817001839479646700767038520082452),(1686,10330487445596233957381),(1687,52251047471061044617945692211536004182664514379445134872922963974),(1688,136349710737540),(1689,25502392427),(1690,1010197460063806521014512951362),(1691,1387164214124453908),(1692,140200082071575),(1693,140754603008175),(1694,9408875427564709216406),(1695,9408875427564239454358),(1696,144296839210555928168030771995941166981159),(1697,1044962120432017543),(1698,227056332455986),(1699,1657384043480211527),(1700,1387137825308483604),(1701,25691666153874806527926278),(1702,8276168942867201469388755357417534),(1703,1720444882952634415),(1704,7305658333200229924999),(1705,12986944728737727963168),(1706,14610384314611207356482),(1707,12617964804669589348371),(1708,1143998428126150782),(1709,981897982156111924),(1711,14905446627756328017964),(1712,981897982156128310),(1713,1013411081497002129),(1714,1135026966690889852),(1715,1135030815786934396),(1716,1144038015041675390),(1717,1035947774888738918),(1718,55617266207344130883035289),(1719,7969822190145161560087),(1720,981897982156013608),(1721,13134568226422474448932),(1722,1148522920823586978),(1723,6715425574331791884309),(1725,12617964804666367746055),(1727,15033172020),(1728,8264952076524132671509),(1729,8818471509373396263079),(1730,70126110225840185325715588),(1731,702640708921819161),(1732,13134550211474074664996),(1733,9445746397715736297617),(1734,8818579617206003564694),(1735,1153045214564843677),(1736,8412526029114077519893),(1737,88520954478620),(1738,65288783422205408773832849),(1739,1013411082570768534),(1740,3023169),(1742,42040263495061917167090103663262236805),(1743,20771662145633012776334384528580059158),(1744,8264848494286016135264),(1745,169328347611155),(1746,69294062159502982301324592787904167942),(1747,105015642783906),(1749,549711572108798485146731987092),(1750,1387164214124494893),(1751,3136189716049103593478),(1752,127558852329583),(1753,17614319690375003757757909580850020358),(1754,7674633752568625463432),(1755,139654017171535),(1758,1008906931979452512),(1759,15089819494548301324294),(1760,1720444884831682607),(1761,1657394489109315631),(1762,15385052988466640101453),(1763,4259615216966928981901610472289188769471938588),(1764,127005875314759),(1765,9371986446864738533545),(1767,549700692219197857197966205078),(1768,123707340431513),(1771,76470978287234057325674636),(1772,22655784442520134493905287926439164759760700088375),(1773,574473093789347045242760929446),(1774,136351724003460),(1775,828762948294164630),(1776,9187307303958264094870),(1777,9371990951564951273638),(1778,1015860),(1779,1153058408905506985),(1780,1148554809278136489),(1781,75263934134592488791523476),(1783,623991905946860888497117528197),(1784,1589831148581290032),(1785,1008905280966795316),(1786,428359293447726618612752400430),(1787,8818579617206003564698),(1788,56825896815999337094086789),(1789,12655038448898946088998),(1790,93701196901641104059154454),(1791,1873531533537984534),(1792,13577299093589848334373),(1794,1819512527466668078),(1795,37726193094674034116331834788630563544042649567236),(1796,6937351691901245574968838457573383),(1797,8438495061204280295303905735229444),(1798,3800466176182080241686),(1799,4685909891720541560857),(1800,1139547610023395497),(1801,6641517000300547833908),(1802,34803212123479851980544225895492655712188349210644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x872291c1a71965 0x914120821d850e 0x103620683bc8b93 0x3844818d9f153d) (w 0x12dc25289888ec7 0x1d243c88ac891f3 0x23025dcc7111406 0x1ada6aec3071976)) (q (w 0x10d411682eb0a36 0x8b619e82c50bee 0x41c4ca8dd91781 0x17dc6ae8871045a) (w 0x36c474888b043e 0xd2c515451b9182 0x35764a28bec9457 0x12ec6bcc7f1036a))) (q (q (w 0x154460851b11d6 0x23a425687d311d2 0x21be15b886e8a37 0x28bc3ae81d7071d) (w 0x1e143c086ab102e 0x10d42bd8a9b0c0a 0x129425b85f701c2 0x1de44868ba4871f)) (q (w 0xb542bc82c90c0e 0xe3c4668a9f1422 0x8b44388ddd0032 0x17dc070888b020e) (w 0x181606d84a5096e 0x385435584d3071d 0x17dc070857b1536 0xbfa1c7c4a5096e)))) (q (q (q (w 0x83c6e586ab869a 0x7c40c48642974b 0x34245d182ff1aaa 0xb245d288d70b2e) (w 0xb6c16a84d30ba2 0x38440f888b153e 0x233421a88eb01b6 0x7c45ce891c8313)) (q (w 0xb542e882ff1a5e 0x165c6848cb105b6 0x42c0878ba511ae 0x38440f888b0312) (w 0x23ac25284b70bee 0x1d8a0c4c8cd01b6 0xe3c0c488710222 0x222c47585f70c0a))) (q (q (w 0xd44438418981b6 0x10ac51b876a871f 0x139c0d5850b084a 0x23040c484bb0fe2) (w 0x12b428d88e900aa 0x13643b5418991d2 0x146e1848de689a7 0x8b2302c18900aa)) (q (w 0x256c47a47638222 0x256e3548905175e 0x1a025cec99717a1 0x11ec4688869198e) (w 0xc4c24485f50aca 0x11ee0c4805501b6 0x1efc116852b1415 0x70c06d821f0fae))))) (q (q (q (q (w 0x11ee0e1847a8acb 0x1594116852b1781 0x87c23d87d70f7e 0x379a116c1c301b6) (w 0x62402a847b8626 0x1a062738bde8acb 0x12ec3da84f7128a 0x25142844a0b80aa)) (q (w 0x8b42b28a0a9783 0x11ec3ea422d8c0a 0x8b60c48055045a 0x11ee48389c31529) (w 0x21d43ef84850d01 0x15ec25d8d130222 0x13dc0c480550a56 0x21a2295c405027a))) (q (q (w 0x6242958b2d0bb2 0x256a295c0db080a 0x2fda2b2c111086a 0x256e24281ab09ce) (w 0x14ae11686050a55 0x6842608d8b0f61 0xcf44858797032e 0x11ec35446058222)) (q (w 0x121430288ed1206 0x8b4295851b10e6 0x8b60c4805501b6 0x2b1223dc3510bdd) (w 0x16540f888f512ae 0x189417c81070982 0x146e1a8895f0c4e 0x1544ae84ad1289)))) (q (q (q (w 0x247a295c1890612 0x6440b8d0b1a6a 0xa440838dbd13b6 0x12dc5ec82c9094a) (w 0x38421a88c50bee 0x144406d84ad10fe 0x1540c483090a36 0x36f40f08da68523)) (q (w 0x300440883091376 0x83c4b182f90766 0x15a44ae82911176 0x12b40c4830900aa) (w 0x6242ec84ad1172 0x31420f0c22d0a56 0x12b43e442918626 0x14ae0c480550522))) (q (q (w 0x219c3b185651205 0x8b406d852b095a 0x1f520f0c1e1080a 0x7840c480550522) (w 0x146c0ec88ec8a57 0x14ac447822d1186 0x15a402a830905ca 0x90a0ecc18903c2)) (q (w 0xbe41d98c01068e 0x76446c820f12c6 0x15a402a8309185a 0x228202ac18903c2) (w 0x19d41b983f70986 0x8ec31f8c831216 0x15443981111832 0x68c06d80e1111e)))))) (q (q (q (q (q (w 0x8b40f088c30a56 0x7662ec88ce80ab 0x1560c481e100aa 0x83c4b183b30485) (w 0xe441c68c868313 0x8b6343820283c3 0xbac3f88b9d0d6d 0x1edc0838d3101e6)) (q (w 0xb1419e81af1b2e 0xd1e06d8cbb10e2 0x32cc07484831119 0x120e09281a712b2) (w 0xd1e1a3860d0c71 0x30ac34f81d707c9 0x1ba43a486a50bfe 0x1c44255849f0e72))) (q (q (w 0x10d447a8ba30e1a 0x165c28882c50992 0x204c2fe8c0c8a37 0x3714374898f0e8e) (w 0x1e4c3c5878d145e 0xb142648435171e 0x146e28d81130a22 0x1112295c4210b89)) (q (w 0x258416b82ab004e 0x14d449a4565932e 0x18640f8838b0b2a 0xbc461782d48bdf) (w 0xf343518601066e 0x10d44cb8dc50dd2 0x36c16280550c06 0x2bf43d742f18a22)))) (q (q (q (w 0x1702302c29d056e 0x114419b8535107a 0x1d641758b6505da 0x130c17886b70e1a) (w 0x36c1628435098e 0x126406b80c68d47 0x92434d86010c86 0xbb46d6833703fe)) (q (w 0x28bc37482eb16ca 0x23d438a870d0d7e 0x29fc1dc86050d46 0x180c69881a70032) (w 0x1fc416281071116 0x1540928871095e 0x235c288843501b6 0x36743d740c78ac2))) (q (q (w 0xd621dcc81f056e 0x262224cc9070d92 0x2d4419b833b0956 0x181616289971b5a) (w 0xcec315883d1101 0x1d641758335066e 0x131c26186050d6e 0xb14475888b0982)) (q (w 0x72416946a381b6 0x28bc17681f10482 0x1a8c47a87150d7e 0x69c07983b9018e) (w 0x1fc408382c51a62 0x36c0928871095e 0x2332063c055011a 0x15406386e98bbe))))) (q (q (q (q (w 0x31c4af88ea818f 0x154475862f1182 0xbc46ff4763868e 0x3252178c0db058a) (w 0x10d44cb8dc51b4a 0x694544481781b6 0x2841d6805c9103 0x7c444087af12fa)) (q (w 0xeb60d3815b13fa 0x269412983731be9 0xcdc0ca883d014e 0x1adc5b283ad066a) (w 0x235c28888170d96 0x3a4446803b0b26 0x148c4ac8a2b01a2 0x130426384c3034e))) (q (q (w 0x23440f888b059e 0x1fc41628515018e 0x23043b18871095e 0x1541a388eb0c5e) (w 0x193a40bc43501b6 0x242e06d88a1858a 0x26941b9837503c1 0x127c2888435107a)) (q (w 0x23bc08983ad066e 0x1c345b288f51426 0x235c48586cb0d6e 0x344074888d0b26) (w 0x222c16789591966 0xb1428a80c7011a 0x1d8c43884af0fe2 0xd1c475862f1182)))) (q (q (q (w 0x205c21a80db00aa 0x230425787f1034e 0x1541a388eb0c5e 0x23342ef8054818f) (w 0x31e3e980c7068f 0x2f5a1d6c65506b1 0x80c638878f0eba 0x1904343833d141a)) (q (w 0x34c41dc8c1a8cab 0x38c4ca87f1020e 0x1d8e0d7808d01a2 0x25845e883290889) (w 0xdcc6d94329932e 0x11441ecc05102f 0x1adc50682eb15c6 0xb1444584350652))) (q (q (w 0x247e26684cf067a 0xb5c22280270db5 0x1adc4cb896117a2 0x1b6e162843505d6) (w 0xd6249ac2c51809 0x10c44abc7af056e 0x1b2c49a8371078a 0x1b6c08a81130aca)) (q (w 0x1d8c48f88cd0ace 0x1543018435099a 0x23406d82c51116 0x8b24bec8c1067a) (w 0x1afc4918641171e 0x268438486ff03b6 0x29c2116c33d088a 0x87c46b86550ac2))))))) (q (q (q (q (q (q (w 0x316c3c549c39116 0x144416f8b8f079a 0x280c1c58a1293b7 0x270c2b086bd0e9e) (w 0xdd432589db11ae 0x1454116837106e6 0x222c10f8435087a 0x44c08a80db058a)) (q (w 0x284a116c33d0f2e 0x1c343c58a0d0bde 0x23342b285670d6e 0x44c4ca8c57045a) (w 0x25f43cb8107022a 0x18bc475833d035e 0x15421a88c1128a 0x31c4cc82c51116))) (q (q (w 0x8b63e9808d01b6 0x26240b280a5163d 0xcd419b8191032a 0x29cc12945ef9116) (w 0xbc446b8b930656 0x207c4458a2b0bde 0x130425787f1034e 0xa9c15784c3098e)) (q (w 0x266435182b70f5e 0x132447580c70fa6 0x34c24bec055045a 0x69c046897d0772) (w 0x266435184af0fe2 0x132406380550fa6 0x2ba446b43b9845a 0x3cc2f7888d05e2)))) (q (q (q (w 0xee40a8814b01d2 0xadc15782a70f5e 0x234445843d0d46 0x266425787f1034e) (w 0x131c26080c70fa6 0x145411684c90986 0xbc61ba865a8297 0x1fdc1dccc2f0c96)) (q (w 0x10d40a581150226 0x31c4cc888b01b6 0x52e11684c70fa6 0x10ca2f7cc2f0fed) (w 0xf042c584031b3a 0x34c41c28a11078a 0x69c046881f029a 0x36ac3b5414d8ace))) (q (q (w 0x52e0a583468cb7 0x1e4c53484ab1a99 0xd1e35e86bf1406 0x2202351c77311e9) (w 0x26e23b9c1a512ca 0x23440f826d0c42 0x10843b9426d834e 0x28ac62787fc8c43)) (q (w 0x9b427a8427014a 0x1a8c08386210f5e 0x1dce0d3808d103e 0x22543fb8db10801) (w 0x10c46b8561093e 0x1a6c32181ff0092 0xbb46d681f10d42 0x1c5438886bf145e))))) (q (q (q (q (w 0x35c162888b11ea 0xcec19b80db01ca 0x2eb420885c68087 0x241439e875d1426) (w 0x15fc15786a90d5e 0x1b9c34d8dad03ae 0x10c08a8c2f0c86 0x18e43b983370676)) (q (w 0x13dc162888b00aa 0x266411684af0fe2 0x3440a580c70fa6 0x10e06d80e501ae) (w 0x29a430c85350405 0x18e2101c9051246 0x1fc416284f70ee6 0x171a200c0d1095e))) (q (q (w 0xabc169825d1a02 0x35c61786430d36 0x1d7438a8a2f01ca 0x9b45cb425d8e22) (w 0x15141cc861d0b56 0xec0ff88d70a92 0x1afc17681f104ba 0x69c44588f50e2a)) (q (w 0xcec19b83350ace 0x100419e88eb029a 0x10c46680d10296 0x266425787f1058a) (w 0x31c11684f701b6 0x17520a6c0550fa6 0xfe41b185c50eba 0x225430085ef11de)))) (q (q (q (w 0x30bc02a8603086a 0x190c34d82af000a 0x127c06d80e501ae 0x53408a825d1426) (w 0x100419b833b067a 0xb14116804300aa 0x26640a580db1116 0x80a002c7d3018e)) (q (w 0x1afc3208a0d0d0e 0x268438486ff03b6 0x45419e8435088a 0x312a021ca490226) (w 0x1c341748a1303e2 0x2234050890b0d6e 0x41c3d780e901e6 0x15435186210ee6))) (q (q (w 0xb1425787f1011a 0x140a5899901b6 0x13dc3e980c70c72 0x242c386414d845a) (w 0x6941b0420391ea 0x265c33586cb011e 0x75c2bf82af0d5e 0x190c330869b1a6e)) (q (w 0x24d41b983751496 0x36c25782030226 0x2d7438a4203886a 0xcec101811511ea) (w 0xb14445814d066e 0x140a580db1332 0x53611687d3018e 0x6943d7842704d9)))))) (q (q (q (q (q (w 0xefc0a8841509fe 0xe2c60283710782 0x1c9447a8a13020e 0x12bc3f8808d0e1a) (w 0x80e4cc82c5086a 0x53446685671142 0x13dc0a580050c72 0x1f4c0638999045a)) (q (w 0x1b2002c05501b6 0x684602837306ea 0xca433a8143028a 0x173458d406d81c2) (w 0x52e1648817018f 0x52c036810b1079 0x154301821f086a 0x512036c0db01c2))) (q (q (w 0x43c33a870d1af6 0x66467986c4829b 0x11141b98d170d4a 0x5344cb89611a6e) (w 0x180c21a806d021e 0x36c00280e11116 0x18bc47584cd099e 0x14fa116c0551182)) (q (w 0x2f4416d82c90972 0xb5212ec0e11116 0x642136c0e1153e 0xcd45688ddd1372) (w 0x24542d7837d070a 0x10c446b8c4f077e 0x17c1c587af187e 0x50c0a284510342)))) (q (q (q (w 0x1bfc33e89051246 0x159c0d588eb0e12 0x104656784448803 0x173416288710802) (w 0x2a7c12e87f104da 0x3844458603086a 0x133c06d80050982 0x230431788eb099a)) (q (w 0x97611688cd00aa 0x3012136c64919e5 0x34b4567440181c2 0x240435887070556) (w 0x10d42b286750802 0x36c070888b0c06 0x18bc47584cd099e 0x42c11680551182))) (q (q (w 0xaaa200c00504ba 0x14fe4b08445195a 0x14dc3a68745145e 0x17445d288d70b2e) (w 0x42c22588710802 0x10d412e81070222 0x36c00280e11116 0x154460862f11d6)) (q (w 0x288212ec22d119a 0x66434282db03ba 0x11141f18acf079a 0x43c0a68a9f12c2) (w 0x1334116825d0002 0x230431788eb099e 0x222c301821f086a 0x36c002805501c2))))) (q (q (q (q (w 0xdd46d1864a829b 0x1fdc4cb8961088a 0x38444581430cea 0xdd468f41dd8346) (w 0x235a116c435088a 0x26cc49d8c13041e 0x18ac2ca822d0dfe 0x444225887106a2)) (q (w 0x222c21a81dd020e 0x131c06d84c101c2 0x53426488eb000a 0x21c46e488d684bb) (w 0x24041628d0b08a2 0x19cc3fb8997120a 0x408781430cea 0x222c21a825d0006))) (q (q (w 0x68c26380db01c2 0x21c2000c14d000a 0x2fcc2ca870f1142 0x19e425584f90eba) (w 0x222c30181430cea 0x131c06d84c101c2 0x23ac00281a30986 0x402a814d0992)) (q (w 0x101c20583c28007 0x8dc104820f0b62 0x1c3c2b3895f1826 0xc083811110e2) (w 0x12344758001119a 0x13040a684f70992 0x1409e8449087a 0x16743798c7e8003)))) (q (q (q (w 0x2bda001cacf097a 0xd5c37282db0846 0xf2c2fe861719e6 0x34dc22283730006) (w 0x28bc4b0875d0f22 0x1c4450181990342 0x23d444887150e1a 0x38402a8603086a)) (q (w 0x52c41e400381b6 0x1b2c1578360829b 0x2f4450a899719e6 0x192438d84bd0332) (w 0x10d4222837519a6 0x2674087810b01c2 0x42c087814d078e 0x15430180e10006))) (q (q (w 0xa1212ec43501b6 0x33cc1fd8205054e 0x34dc22689e90d3e 0x1924517898f0d0e) (w 0xdd43c9878d0c82 0x173416380c70c26 0x5341e3859d04ba 0x36c070821f086a)) (q (w 0xc087810b0222 0x147467986ea829b 0x11141ba86491a6e 0x2414299844c840b) (w 0x334c37382050d52 0x38421a844506ea 0x8162fe810f0216 0x34dc409826d0c2d)))))))) (q (q (q (q (q (q (q (w 0x1c2437f8a2f1246 0x43c08580e1040a 0x33044db42058bfa 0x33cc153859f157a) (w 0x15fc3f1425d8d3e 0x1bf412e8d3703ae 0x31c1ba8cd30c92 0xf2410285d1058e)) (q (w 0x42c087814d0796 0x36c07084350006 0x2b3c2ce8a6a8007 0x6644b08791088a) (w 0x224454f870d1406 0x31e070843511ea 0x536002890101b5 0x2b3c4f881991479))) (q (q (w 0xe3446b420587c6 0xf8c61f8d29040a 0x1c1c22684450716 0x1aa435889050cf6) (w 0x2334070888b086a 0xaac00f820484bb 0x1e2c33e8961088a 0x22fc48e838d0f26)) (q (w 0x5342e68ba511ae 0x42c087887104ba 0x10d406381070222 0x233406d80e10c06) (w 0x230431788eb0006 0x222c002800100aa 0x235c63b8870829b 0x311448e89710b2a)))) (q (q (q (w 0x1ddc68a42058bfa 0x5240d087af0ace 0x42c087838b1a52 0x1114695844d06e2) (w 0x1e3433e8961131e 0xf2410287930f16 0x23ac00188cd029a 0x87c21a88c10c5e)) (q (w 0x14070888b00aa 0x347a0a6c00101b6 0x8b43848a2f1026 0x354c534420581c2) (w 0x13fc5ae872e845b 0x68c0708205082e 0x76c2be89e8840b 0x186c4d389a50e1a))) (q (q (w 0x235c5a780e1086a 0x8e411b820d041e 0x17342e8895f05fe 0x41c0878351040a) (w 0x127c43886391122 0x38444581a31906 0x13dc246800101b6 0x1409e8449029a)) (q (w 0x68c4484239887a 0xf0a136c0e104bb 0x17c20a8567138e 0x2414392814909fe) (w 0x1c2437f89610cfa 0x4f422484f7091a 0xa160708435087a 0xd5e087810b1a51))))) (q (q (q (q (w 0xe2c20a85670775 0x2414397844d09fe 0xd5c0a486730cfa 0x13dc246888b086a) (w 0x233421e813d0892 0xa1422283e306e2 0x233421a80e10346 0x40a6823904da)) (q (w 0x37fa000c0db000a 0x133c266833d0652 0x2f02002c2c5086a 0x1f4c000814d835e) (w 0x295a11cc8c10982 0x1ffa136c1ff0722 0x235c5c982858656 0x10d43fb8c2f04da))) (q (q (w 0x21c4162881f1116 0x1fc428a80d1162e 0x36c0008055095e 0x130426488eb098e) (w 0xcd438582ea8653 0x1fc40d383290c4e 0x2c5c43882c5095e 0x130400084c911d6)) (q (w 0x222c3fb432981b6 0xca408a81130772 0x131c4758b1710e2 0x10d426082390992) (w 0x1f4c000888b01b6 0x21c44cc8cba8473 0x23d438a86bf17d2 0x152194c0db11d6)))) (q (q (q (w 0x1f4c11c832918d6 0x251438943b99182 0x2f446bc43c99182 0xb1447a8715145e) (w 0x36c19483b910e2 0x230411c87d30002 0xca408389948653 0xee606d87d31182)) (q (w 0xf2e5b984db0ed5 0x6bc4a283c917be 0x284a1fdc8c10fa6 0x2414491864b1a9a) (w 0x3014354837306ea 0x44c1fd87f117a2 0x21c4162833d022a 0x36c21a88eb1ba2))) (q (q (w 0x8e43e980011116 0xca61dc83291182 0x35721dccc6b1181 0x1f4c0008329035e) (w 0x69c3f843299182 0x2ee446b43fb895e 0x3cc3b7888d0b26 0x26641fd880101d2)) (q (w 0x1fc435f8be910e2 0x23ac47a84af0e2a 0x100628a80db059e 0x32cc074898b1119) (w 0x112e183812512b2 0x15e4246c2b71715 0x1c443ae8125121e 0x6cc3d7881f11ea)))))) (q (q (q (q (q (w 0x15420080010896 0x12f625787f08897 0x16ac142444b8896 0x192413688d70c4a) (w 0x10d406880d701ca 0xb54162881f1116 0x28bc0d38dad0d3e 0x1c5419a83370676)) (q (w 0x12bc47a86a30fe2 0x10042258871058a 0x1454000805501b6 0x100619482390fa6) (w 0x2e3c4ed8dc50f15 0xd1c32a444b886a 0xd1e10f849f112a 0x30bc19e80e501ae))) (q (q (w 0x454617844b01b6 0x25644cc82c5067a 0x41c44580d107f6 0x802225c0db11d6) (w 0x182c34685791b86 0x1e3c195875d0fee 0x1745c78ad3052a 0x2ee41d8833511de)) (q (w 0xb942418991041a 0x222c02a821f086a 0x235c01d8001103e 0x223403a815b0b26) (w 0x1fc4659895901d2 0x36c16788eb095e 0xcf428d42958a2a 0x164c46b829510e2)))) (q (q (q (w 0x256465980e9111a 0x1fc428a888b059e 0xa5606d88eb095e 0x192c19e834701b5) (w 0x45408983750a36 0x87c4cc8043067a 0x112c475888b01b6 0xd1c0d38294868f)) (q (w 0x41c25787f10896 0x16645d088ee852b 0x12ac24f87f703c2 0xcdc6af4347886a) (w 0xd1e28883468763 0x45461780e501ae 0xa12225c0db1116 0x112c46b82859a76))) (q (q (w 0x1454000881f00aa 0x266407187f1052a 0x36c068810712b2 0x36c07187f1034e) (w 0x146e67e88708897 0x36c178864b068d 0x164c2354347886a 0x2232235c9590a46)) (q (w 0x54407480f315d2 0xcac23587ff011a 0x1fc41a388d71a76 0x146c25781150226) (w 0x15406d82cf087a 0x1454000881f1116 0xfec2258295020e 0x1f4c11c83290802))))) (q (q (q (q (w 0x133419e86da8473 0x23040a687d2852b 0x5341e483ca829b 0x23043e981af128a) (w 0x15411c86e8829b 0xca61fd89588473 0x43c0a18ae119dd 0x1ebc03681a1056e)) (q (w 0x133c266850b0862 0x444586030982 0x5ac06d823901c2 0xc46081ab00aa) (w 0x222c02a8c6b11d6 0x1a82036c8c10472 0x34dc6338cf3054a 0x19d433d89970da2))) (q (q (w 0x334a152c19901c2 0xa940a1814900ca 0x38425c83cd0d4a 0xa9626684cf0332) (w 0x1ebc1a3c1b119d9 0x1fc444584c1054a 0x15463588eb0006 0x36c46080011116)) (q (w 0x184a001c23900da 0x52c2ce8417129e 0x10d424f82050b9a 0x68c2648891021e) (w 0xc06d888b01c2 0x360a036c23910e2 0x9740838c130412 0xd4431284c109ea)))) (q (q (q (w 0x403688eb162e 0xc06d823901c2 0xe02a86e910e2 0x1b2c036c9970a7d) (w 0xfdc567420586c2 0x1dac11d863f091e 0x1ebc21584250342 0x180c2608ced0a16)) (q (w 0x23040d5816b1116 0x1c5451789028477 0x306212ec11111ea 0xb140cc8bd11472) (w 0x974070823a854b 0x19d211dc2a50fe2 0x8ec1e5cbb518ea 0x402a80030222))) (q (q (w 0x606d823901c2 0x152001c5cd1229 0xa5202ac0010bae 0xc244dd4005800a) (w 0xbc432587f68473 0x29240898115086a 0x1e243398142852b 0x13fa1fdc10f0722)) (q (w 0xf2a200c5bf146a 0x202a1e5c11101c2 0x32ac16b86a91366 0x113a225c2c503a2) (w 0x454136448f943e 0x7c41c58a5684db 0x2b2225cc5450a86 0x26cc491844f020e))))))) (q (q (q (q (q (q (w 0x78445f451b920a 0x269a28ec5cd0592 0x7444bf45238ba2 0x326c35b8a63132e) (w 0x512299c0e10222 0x1c544bf867d0446 0xb1447a8a9f091e 0x14fe07084350222)) (q (w 0x19ca2d7cca711e9 0x88c35081450c1e 0xd0c176897f0396 0x14cc5318a9f0682) (w 0x38421a8111058a 0x1cf434a43418a7e 0xd0e3848705145e 0x1e4422289170d29))) (q (q (w 0x18c51789610e72 0x1c543868a0300ce 0x38421a844f0b5e 0xc9e19382528a67) (w 0x219a29fc51f0889 0x28e40a245d5890a 0x1d3c1d0888c8bdf 0x53c079815101d2)) (q (w 0x4540fb848e829f 0x17f610b888c82a3 0x2232300c59f1311 0x2344d5460f80ee) (w 0x18862d585448c37 0x1aec52c87491015 0x102c1de462583a2 0x26cc4918cfa8cab)))) (q (q (q (w 0x1a166f185488cd7 0xc9e17f8215064d 0xb6a346cbfb10a9 0x147c16d46959472) (w 0x1c3451788790db7 0x15dc31046e58e2a 0x35344fa457784a6 0x1b9e6d383268c43)) (q (w 0x5ec0b2809d0ed5 0x248c31046eb82ee 0xb5c32586a9120a 0x44c162843505e2) (w 0x1886264833d0f2e 0x35ca307c0830c1d 0x25cc52346f38aa2 0x1c6e0d2806a8dfb))) (q (q (w 0xdcc354849f1c0d 0x10d417889a105ae 0xce42d2476f858a 0x35d230bc6170c26) (w 0x1d0c29d434b8696 0x109c05e47439412 0x1b2c085806c8fc7 0x6641b08a2107f6)) (q (w 0x2a945d643fb886a 0x7e438e876e8ffb 0x2c623b7c1d10c4a 0x32723c3cb2b0f0e) (w 0x27d469085c50b3a 0x1abc4828a590eba 0x273416d84fd0d52 0x1ffe2aa81d10566))))) (q (q (q (q (w 0x1cf4611833907c9 0x1aa43578905172a 0x7d42bf851d05ae 0x269c50387fd06ea) (w 0xacc21a85110b2e 0x12ac26485550f0e 0x56a1f2c1d1093e 0x296a28ec30b024a)) (q (w 0x1112400c0690342 0x202e1ba8b331292 0x2ca240bca2f1a6d 0x33bc68b87590e72) (w 0x20f630184cf099a 0xb1419e8ccb05ad 0xb2415048a183a2 0xa8634786a905ae))) (q (q (w 0x2414365828111e9 0xb4c4f186a9132e 0x240616281d10566 0x4540fb8605142d) (w 0x131c26187f7185e 0xacc07081c31202 0x16745c187108c0b 0x352c3fb8895089e)) (q (w 0x3840e18435185e 0x3482388c49f0992 0x1d94485c6910e1a 0xacc21a84430e22) (w 0x15540e887871202 0x205c67947118992 0x167427f8abd0e5e 0x334c32487f7112a)))) (q (q (q (w 0x2244085810f093e 0x1c0422247878346 0x68c21a878706ea 0xd9443c86ca8e03) (w 0x43c085820506c2 0xf62102c4351442 0xf6621a8367128e 0x16be08780630b5d)) (q (w 0x113c24b86470e19 0x31e164810b018e 0xd646a4833f0ed1 0xe446fd844c8f0f) (w 0x2af240bc55303f6 0x154c2cb89b709fa 0xd5c222490f8566 0x10d433986ff0292))) (q (q (w 0x291c50a43579122 0x1a8467249179246 0x81403682af0e4a 0xd5c48b8339067e) (w 0x2244255810f0216 0x132421a81a3093e 0x10d4063420587b2 0xf8435340c78c06)) (q (w 0x51a1abc4550b82 0x1e840ad43d980c6 0x35220d9c1b314fe 0x35241ab43e1945e) (w 0x1c243828a2f0eba 0x85435543578566 0x13341ab84108d57 0x33cc1d64411899e)))))) (q (q (q (q (q (w 0x1d821d6c6a50d4e 0xacc2e283ad07c2 0xf862d58c48875b 0x20fc353c5df15cd) (w 0x34e444847058bae 0x245e1e588710346 0x131c3fb8cd303b9 0xc6c52d8063122e)) (q (w 0x10d409e81a31016 0x744159888b11ba 0xf4a0eec83f10b2 0x5ec37581610132) (w 0xc9c10b8c6f02ee 0x69c092881f05fe 0x10b404b8db49017 0x168c48bc7af0112))) (q (q (w 0xcac4e68b93034a 0x202a49ac1a7103e 0x13ec1b0480b86a2 0xb5c4cb86cb1202) (w 0x24d44058871058a 0x23340e881dd0fa6 0x20fc15984af0fe2 0x177c38285d710b2)) (q (w 0x24062cc8cda9017 0x113451d853508a9 0x1abc4828a590eba 0x10d427e82db0d52) (w 0x3634387453583a2 0x273429a84c1126b 0x7743e981a7024a 0x21c425787f106a2)))) (q (q (q (w 0x235c44588dd0ede 0x202c3748859107e 0x32ba0eec5d70e0a 0x24144cb887911de) (w 0x127c1b086c90d96 0x49449a4535886a 0x25c1f6470586a2 0x162c1be842d0edf)) (q (w 0x31ac11d88708b17 0x230431788dd029a 0x23ac42c81dd0477 0x2642fe41dd8bae) (w 0x5ec0b083271826 0xc9e1a8881f02ee 0xc9c19582151825 0x34440f81a7024a))) (q (q (w 0x38c3f880e10fa6 0x23ac46e860510e2 0x175c42c883f0dd2 0xf441098c12842b) (w 0x58c0b0809b04a6 0x207c0bb817b0dd6 0x1b2c22187648427 0x69448b432786c2)) (q (w 0x168c109832b064e 0x69c092870509ea 0x1f4c06882b3103e 0x154c07187f101c2) (w 0x2374302887111ae 0x25941b0421391d6 0x72c1694327834a 0x85410986e88bfb))))) (q (q (q (q (w 0x175c42c81dd107e 0x2dcc1e484d28427 0x18bc0da82158a12 0x1fc410988c1128a) (w 0x77407080e30fa6 0x7762eb885911d6 0x10d4255849f0ffd 0x222c46e852f0dd2)) (q (w 0x13f46118bf28427 0x1abc29a89050eba 0x33dc255849f0d52 0xf9440b890f067e) (w 0x84c46b85530b2e 0x237430184350992 0x2f2109c2b31116 0x41403f82fb030a))) (q (q (w 0x2540bd817902c2 0x14cc0838ddf0662 0xacc21e816b107a 0x6c4218855503a2) (w 0x1fc40cc89cc820b 0xc6c40087af020a 0x84c460881f0fa6 0x1554450887103a2)) (q (w 0x20fc46e888b0566 0x4162eb885903ba 0x373c065827102f1 0x1741de80a70a02) (w 0x1dc1d0821706e2 0x16441a18c6f088a 0x155428a881f0af2 0xb02053c125035e)))) (q (q (q (w 0x9cc03b8187017a 0x1bac04e8c6f02f2 0x140427284db0ed6 0x5c424e4271835e) (w 0x1094139876b0dd6 0x1c8428382c10856 0x6bc40f86e704e2 0xa40f680a7024a)) (q (w 0x6bc28a883f10b2 0x230421a8609024a 0xacc45088711286 0x84c082813d029a) (w 0x175c42c883f03ba 0x1ac32e82068053 0x11141ac8375067e 0x1b2c4858a3b046a))) (q (q (w 0x1ac44cb8a590e0e 0x273416d819d0d5e 0x41409e80290fe2 0x22840e8852f086a) (w 0x77441f82b30aaa 0xb6a014c5d710b2 0xa437440a79996 0x1bf450a40298bae)) (q (w 0x146c35482da820b 0x5360e88553086a 0x52c0cc833918d9 0x133c266883d18b2) (w 0x10d43e9831b029a 0x237444588a110e2 0x15fc50381f503f6 0x165c0e887fd0afa))))))))) (q (q (q (q (q (q (q (q (w 0x20fc2a988590566 0x2de46a0414b8bae 0x26cc4918557188a 0xdd40a5813d0542) (w 0x269c0fd857f0afa 0x7442888a070ffa 0xacc44588dd086a 0x20fc2a988590426)) (q (w 0x175c01488d70b2e 0x10d4208414b83ba 0x19c66a414d8c06 0x146c34786ff0556) (w 0x21c40a680c70b5e 0x1f4c18d834107f6 0xacc44588dd086a 0x20fc2a988590426))) (q (q (w 0x175c01488d70b2e 0xd5a063c14b03ba 0x248c2268c45071a 0x165c2a986ff120a) (w 0x248c6e3844c82e3 0x1aa43c341ed920a 0x11141f181ed0d92 0x10d40a6881702e2)) (q (w 0x165c2a982b30c06 0x29c0e789f0829b 0x2243d740a785be 0xe2c20a819d077a) (w 0x1b2c226845506c2 0x1abc4cb89050eba 0x29c19f8cf70d52 0x11141b883e3094e)))) (q (q (q (w 0x180c21a881702e2 0x154c159888b11ba 0x2f341d640a78b2e 0xd5c0d7844507c6) (w 0x29c26084cf099a 0x52c0638943029a 0xa446b85530b2e 0x180c21a82131182)) (q (w 0x216441f888b11ba 0x1ba2014c5d703ba 0x77441f80290e22 0x23d2053c5d710b2) (w 0x8d43478905022e 0x10d4092815500be 0x1f4c17280e101a2 0x49432d40c781c2))) (q (q (w 0x1304283842b084a 0x6d4068881f018e 0x38c3f880e10fa6 0xc546b78c1a818f) (w 0x31a08bc85910e2 0x1ba415981d10aaa 0x77441f82b3022e 0x23040da894501a2)) (q (w 0x1fc407087d3014e 0x175c42c802901c6 0xcf466582d48053 0x11b462040a7858a) (w 0x45e0928afe818f 0x1c820a5c5510ff5 0xc4c6f0414d8372 0x7760e1865882e3))))) (q (q (q (q (w 0x34a20f6c36718a9 0xd944f8420786ce 0x9c61b38c9c8427 0x32a20c4c5610311) (w 0xd9c0f042738ada 0xa862b7890083c3 0x1ff2155c551140d 0xd9c6a642c18a9e)) (q (w 0x32e24380ca85bf 0x81a18dc9eb19dd 0x6a413342078082 0xcc6318895a84cf) (w 0x2dca16fcb2b05bd 0xb7c5094341835e 0x44c48289230c96 0xd643cb86c9022a))) (q (q (w 0x153c02a42df867a 0x184c2e682288687 0x19f451789230292 0x16dc27f872f0e46) (w 0x1c0415b82af0b7a 0x2244087810b040a 0x1bba102c4c90346 0x1435f85730ae2)) (q (w 0x10d4162825d1936 0x29241728405067a 0xf1c31040058222 0x101414a80430a3e) (w 0x292408a84c905ca 0x159429f82d68087 0x1c543868a2f12c2 0xc4c18487be8453)))) (q (q (q (w 0xa561898c6084bb 0x36821abc56311a1 0x69c53381710246 0x265c63386a0875b) (w 0x19d43fb82af054e 0x131c57981431442 0x304c08388910346 0x153c47588d7041e)) (q (w 0x68c000888b040a 0x233446e83cb10e2 0x1f4c46085d70bbe 0x8ec47542058bae) (w 0xb8626d82e08793 0x1aac08386e508a1 0x258c2a2838b153a 0x23ac0028871041e))) (q (q (w 0x153421a86030476 0x2374000854f11ae 0x13dc2ef88cd0bae 0x1f4c0148859040a) (w 0x120c25e40058bae 0x2374000854d1182 0x1401483070bae 0x81601480051ba2)) (q (w 0xcec4cb8d370d3d 0xa143b983370406 0x10c47581a7103e 0x153428a814f043e) (w 0x10f400284af0fe2 0xb1446e80290002 0x222c08a81130c92 0x2164102887105e2)))))) (q (q (q (q (q (w 0x1fda101c4350bae 0x44c3258203098e 0x10d4178888b022a 0x2374102887110b2) (w 0x1b9422742038bae 0x28ac2bb423b886a 0x8ec30484c10dd6 0x11ac0a78203050a)) (q (w 0x140d3881f087a 0x23ac2a68bcb0a2a 0xa4000821f0086 0x230425787f111ba) (w 0x175c42c820510e2 0x26c2d58dd6829f 0x41c69884b901e6 0x2f2c51b876b029e))) (q (q (w 0x87c40f804311d6 0x237401480010a9a 0x12bc3f881a7058a 0x216410288711182) (w 0x10e00285d7086a 0x4021854f11ad 0x1ba42eb88dd0052 0x271c3a740438bae)) (q (w 0x4540898c570452 0x121c48f86a3020e 0x222c21e8603011a 0x237401480010a9a) (w 0x10c00281af09ee 0x145421a8859058a 0x175c1028871067a 0x13dc2eb88590792)))) (q (q (q (w 0x178c2eb86e90086 0x369c55d8dce800b 0x53e5a1853a8087 0x80e27a85a915a1) (w 0x169a102c553045d 0x5940c842298eaa 0x230431782148477 0x416082835a842b)) (q (w 0x4440ef85d114ad 0xa62f1802883bf 0xbc627a835314dd 0x142a1e4c0a50fc5) (w 0x38c3f543cb8852 0x80e1cc820287cb 0x241c48286771c11 0xb7a1fdc6c90d9a))) (q (q (w 0x151a16fc4c90956 0x7c41c581ed1b6e 0x1afc4c789fd13ea 0x167c30c87930f1a) (w 0x1046264860d04ea 0x2a65c780a90f25 0x15bc2b88b770c29 0x207c142446b8ae6)) (q (w 0x1bac0b18576850b 0xa143048bcb02ee 0x153440f80d10bbe 0x69c46e80290002) (w 0x3843e980e30fe2 0x5de2eb800510b2 0xa1646b854f0dd1 0xa446e800102ee))))) (q (q (q (q (w 0x17fc70241778bae 0x104463889e705be 0xb142a684350a5e 0x454324833d0992) (w 0x153c05442df9492 0xcf408a82df11ae 0x5dc47584c91492 0x222c10f8999058a)) (q (w 0x230446e80290002 0x3843e980e501ae 0x2a62eb800510b2 0x1f4c06881070651) (w 0x21c216fc8c101c2 0x1c5424186bf17d2 0x23ac26482df089e 0x1fc43e980a902ee))) (q (q (w 0x10d442c80e301c2 0xa4000854d000a 0x62eb88c111ba 0x2a615782a70d41) (w 0x23aa000c5e30001 0x13dc4a282150ec6 0x407187f1036a 0x3843e980291332)) (q (w 0x6d43db85d7000a 0x38c07087f10fa6 0xa400280d110b2 0x62f180010bae) (w 0x1112002c425179d 0x2aac4fa40298db6 0x41c6cb4177920a 0x83c1a482f885bf)))) (q (q (q (w 0x91e12386828653 0x2fa21a4c1231c25 0x265c16d4411820e 0x24640a1448383a2) (w 0x42c59b82d6894f 0x42c25344b98592 0x76c3b344a78876 0x2f92269cd3705b6)) (q (w 0x176c44d451b932e 0x14ce00089868a3f 0x354229acdf109fd 0x85c1d0813500e6) (w 0x15960e382fc8a7f 0x15de23c84311a31 0x377a2c8c1f105f9 0xfdc0f645a78aca))) (q (q (w 0x60463480bc8b5f 0x2940ca418182ca 0x19ec3688cd68b6f 0xa2412945df8286) (w 0x18162ed88628bff 0x151a304c2af19e5 0x184c19a85950ca2 0x13240bb85cb04d2)) (q (w 0x7b20bbc923120a 0x6ac0c041ed8082 0x18241b041818122 0xb1c16a426986b6) (w 0xb6c12b83608a8f 0x188615780a68c13 0x5da1c0c4790701 0xda42264651841e))))))) (q (q (q (q (q (q (w 0x43c1ec465986ce 0x7440e5813287b3 0x2edc35c89bc8267 0x196e264833d17d2) (w 0xd841ad8339053d 0x10141628132853f 0x59c00a413385ca 0x114426381ec8cbb)) (q (w 0x10e422741ed889e 0x292c33680e68873 0xadc3cc46838386 0x28405e46a38566) (w 0x1b9608a8af88db7 0x1b9e3b28a8305b5 0x1bf611a89e105b5 0x232a380cccb1195))) (q (q (w 0x28e45d84711858a 0x2ec23aac1430e43 0x3644cd476381a2 0x1a540a4419b8336) (w 0x66a3b9c0d90d2b 0x173c0a7419b858a 0x174c0a7ca5705da 0x4443aa478783be)) (q (w 0x1e1e08887868f2f 0x1dca3f1c70b1935 0x1a923b9c19903a2 0xabc1d847fb988a) (w 0x12fa3fec36106b6 0x19c66944bf98e6 0x202e0338a3c8fff 0x205e2cc838d1275)))) (q (q (q (w 0x248c4828c5d09fd 0x228659588e4907b 0x1134227804704e1 0x240607b8446808f) (w 0x1ff2487c5971889 0x34c32549178d4a 0x1b8c345491981ba 0x208429884528d17)) (q (w 0x12044804821920a 0x247e09a82fe9203 0x24d6087839108a5 0x2f224a3c43b1545) (w 0xe443c44949836e 0xb1c1234789821e 0x85e10b891e848f 0x1a0a48fc20f197d))) (q (q (w 0x1b4448b494f818a 0x67c0d28794922f 0xd844b388ca8f2b 0xcf441548cb833e) (w 0x1d9452849599086 0x31c40ed82d28ecb 0x27f457182eb022a 0x256e16286bf145e)) (q (w 0x11622d8c40b0b61 0x15842a4496588da 0x12b44704971873a 0x25ce2ed889f0bae) (w 0x188c22c834f0b61 0x11bc26f86310c4e 0x25ce4b988dc8b63 0x11b44bec13908b9))))) (q (q (q (q (w 0x22bc270886d115e 0x264609c82fa9317 0x261615985531309 0x22f24cac0e10285) (w 0x150a4b9c98b12e6 0x7cc661498b8aba 0x26762bc86069333 0x1bb46aa84a90d05)) (q (w 0x2efa4d2c1c30c86 0x1aa451789230f0a 0x17dc16282d5014e 0x26ae2eb88a4814f) (w 0x22924dcc95f114d 0x17642eb889b1542 0x257c17e88a703e2 0xc240928c15113a))) (q (q (w 0x15ec2aa85c09377 0x8bc66882d2937b 0x271e3178b5e9387 0x1424601817d08b9) (w 0x5f64c380011166 0x5f24edcd990b85 0xb24036417d8bae 0xa5c1aa406d8ba6)) (q (w 0x278629988b286ab 0x2c9a4f1c39708b1 0x11b44f149e78e72 0x13745b849e389ba) (w 0x460e49e988da 0x135c0be471f8e3e 0x51c00d814293e3 0x7fc1c887868037)))) (q (q (q (w 0x2b9400d864a93eb 0x1b2436689070cee 0x12c401f8c86940f 0xbbc263801b028e) (w 0x241c61a867715ca 0x12841ad86c90d9a 0x341a505c1111413 0x8842924a1389be)) (q (w 0x1e2c3c687390e8e 0x14446718597150e 0x12841e642218af6 0x14ee020853a942f) (w 0x235250fc36f08b1 0x218a46ac33d0bee 0x162251ac8650002 0x264a2c4c6a10ea2))) (q (q (w 0x1dc44524751883a 0x17643b8889a9327 0x26ec41889ab148f 0x33624ddc5dd1096) (w 0x157c6004a518c62 0x26742964a578612 0xb6c16a81c90b9a 0x1f8e16287e2933b)) (q (w 0x2052535c1c70a91 0x208c3b88a6f8bb2 0x2a0e3a98a718bae 0x1e4c48a855319f1) (w 0x328435d86bf0e92 0x21c15f491583f2 0x3c126823d0b92 0x71612781c7038a)))))) (q (q (q (q (q (w 0x114062802318e1 0xc2c08b8564849b 0x3c00480130e5a 0xc4c2b481c4857f) (w 0xafc172852f038b 0x24543604565903e 0x165c15f833d0aca 0x2400785dd0ea6)) (q (w 0x2a0a15fc81f0026 0x24009881f0bba 0x7143fc4565801e 0x1ee429782e50aca) (w 0x11ec39641c5903e 0x207c15f8719038a 0x1ee40098009001e 0xc4c2af861a838b))) (q (q (w 0xafc53886c0857f 0x17743a981c51032 0x2400987b9103e 0x10bc42f41c5801e) (w 0x13464a584d0857f 0x23522b2c4df1039 0x39408c461b8566 0x340a08cc2c501ae)) (q (w 0x154411047b981ae 0x14e45b185369033 0x4c004888c8a6f 0x18b4409481d801e) (w 0x204e0ed89970e72 0x24560d182b314b5 0x208c25685db0de9 0x4c0078009103a)))) (q (q (q (w 0x2eba40ec81d0bae 0x5fc284494b94aa 0x18c426f862708ba 0x15142a48a9d0c4f) (w 0x2044237824f038e 0x1dc43a94a55903a 0x4c2eb85dd1046 0x2952538c00f0012)) (q (w 0x17b45354a558aba 0x20441278631153a 0x29c436045ed903a 0x2400985d90d8e) (w 0x1a043ec4a6b801e 0x2a74404872d054a 0x15242ed8c2d0ea6 0x714535855f0bba))) (q (q (w 0x20442f68a55101a 0x4c0e3824f103a 0x2044242800f0012 0x15742a2424f903a) (w 0x1702127c1c7049e 0x153c2cb85f70aea 0xcd459e45758af6 0xc246938c7d1246)) (q (w 0x9dc15780490ef2 0x15d449d8a9b0e5a 0x165c2fb8cc71542 0x153c40d880510ae) (w 0x1dc43fc824f0e62 0x17b600780090026 0x202425d83310fb1 0x1d4c2f688270bb6))))) (q (q (q (q (w 0x93c40e88110bba 0x3c00480131046 0xd82127c5d714de 0x3132198c2b70342) (w 0x93c44645ed8342 0x3e0098009001e 0x10a127c4310ca5 0x11bc22c47d98272)) (q (w 0x7c42a587308ff3 0x11c409389b08a97 0x3c1b789648e63 0x11d422f480589c2) (w 0x30c44e0800f06de 0xf5c4028c850346 0x112400783d107a6 0x182c355832a900b))) (q (q (w 0x203604583c09013 0x2baa408c2c517c1 0xf4c3b5836f08e6 0x206e00783d107ae) (w 0x2f1240ec473143d 0x208e007836f0272 0x290c5c785950a95 0x248c007836f157a)) (q (w 0x152e19e835f0d92 0x152c40ec4c11039 0x1c64402800f0566 0x209e411872d1036) (w 0x203240ec00f1039 0xadc3af84730ad2 0x209c360881d0a96 0xdbc1b688230e5a)))) (q (q (q (w 0x206c38c8805001e 0x37c324454b911a 0xa4c2d940d581aa 0x14da06fc5490a86) (w 0x1fe2149c6ed0dbe 0x2540b9453789be 0x20162ec888c8e5b 0x203640287710d8d)) (q (w 0x203437d85e10e3d 0xf5c1e883d30a96 0x176c446480d801e 0x10ce04584329037) (w 0xf441eb880513f5 0x17aa402c00f07a6 0xf441eb854b0e3e 0x32122f5c00f07a6))) (q (q (w 0x14542f58485095a 0x1bec37a82cf100a 0xf5c2a5881b0e3e 0x145600783d307a2) (w 0x38419881a114c9 0x23404587330ebe 0x1dac2b483c100be 0x1b0440d86f50a2a)) (q (w 0xf5c1b7836d101a 0xdb600783d107a6 0x22341b685dd0ea5 0xdbe318868086db) (w 0x2c021e9c4dd1601 0x172c22844dd89ae 0x5f6317817c8a2b 0x9ea2a5c0d30c81)))))))) (q (q (q (q (q (w 0xdb213dc5110506 0x30cc00a82838016 0x18c45f645eb8856 0x1cc36d46c1890a) (w 0x10d44a589028deb 0x15741cc8b5a8df7 0x1cce0d28a8a8e3f 0x12e606981d10971)) (q (w 0x20160fc851113b9 0x4444f78a39028d 0x8161598204901b 0x2a6a0b4c1690939) (w 0x1e04169881d8b9a 0x2eb43a0873d145e 0x4dc38c48238af6 0x103c22c47198262))) (q (q (w 0x103c22d48278a86 0xfdc138440f8816 0x5d4191817a9297 0x25960ce83608647) (w 0x26724d8c4d708b9 0xb624ceca2f121a 0x1cf45178781103a 0xb662bd8bad0e82)) (q (w 0x17e425b82a10eb5 0x14442bd8a9b19ba 0x10ac13545f98a9e 0x9ae1c28a11078a) (w 0x2a4e0c5d70dd1 0x1c7a4eecb3f072e 0x262c06f83cf080e 0xacc0d18534879f)))) (q (q (q (w 0x28462ed884a8e3f 0x211251cc0f317a5 0x214415988d5024a 0x1e6a521c9310bb2) (w 0xf141ae8431033a 0x21143ee8035067a 0x6bc0928a7f0f6e 0x6e40ae435d8102)) (q (w 0xadc122879b0066 0xd7252ac081053a 0x15ec30387850da6 0x20a41868a550bee) (w 0x176442884891486 0x318c3b0435d9262 0xc34159880f137a 0x18c45b785f50b2a))) (q (q (w 0x12241ae880f90ba 0xd7649885d910a2 0x4f4186861b13b1 0x290e49885d910a2) (w 0x122452181af1551 0x1224498880f06ba 0xfa21aec5d910a2 0x138c5be8d5b0106)) (q (w 0x165431184d909be 0x1c2bd82b30eb6 0x7e442985510a22 0x18c42fa830d13b2) (w 0x17644288489027a 0xb0a271c35d10a6 0x276419e877d1756 0x1764428813d061a))))) (q (q (q (q (w 0x21742fb835d10a6 0x2b34359480f89c6 0x7c40fc82b3108a 0x21442a78857158a) (w 0x7241604a438bb2 0x20a40408a550482 0x215c56281f11486 0x203c3be857b0a9e)) (q (w 0x214424484e310ba 0x24c41ae88530bb2 0x6d425d87dc86bb 0x1f742f98a7e89c7) (w 0x88426084bb0a12 0x212c27186c110ba 0x157407d882910a6 0xd742a684890ad2))) (q (q (w 0x8862ec88511262 0x1d4a1aec4e710b9 0x6d46f580e91816 0x1e8409e89d90912) (w 0x2842271c221108a 0x138e27187dd0976 0x17ce2fb8b7b152d 0xd7426085d910a2)) (q (w 0x167447c435d89c6 0x2ef41ae893089c7 0x215c2ab435d8912 0xc3428989d8901f) (w 0x1a8c2ba4513827a 0x216c4298089011a 0xd74318885d0c66 0x2db2521c5d910a2)))) (q (q (q (w 0x7e46528829053a 0x24e43d08845067a 0x2b140f885131486 0x214c3be854f10ae) (w 0x2144110863310b6 0x18c442e84890bb2 0x8841a4451386ba 0x1df60748dea8693)) (q (w 0x1b4c3cd86a312c9 0x2a6c3c28d631b2e 0xe843a9877d0fba 0xd242ae85db079e) (w 0x2174319885b0bee 0x2144110835d0c62 0x17c428984890bb2 0x103453e422186ba))) (q (w 0x14321a4c083084e 0xa4a1aec40f02fe 0x1fea149c4ab1642 0x17143c78cf3082e) (w 0x1d5c3a4857d0afe 0x19ac5698ac50eb6 0x103628885970992 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1720444883556614195),(2,123709555335328),(5,119860593524869),(7,163),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1261025489527685125),(20,841892317876440079153974648852),(23,7969880750134456926341),(33,549700692145365843807141281937),(35,6936846558568276579038940627583052),(38,127558852092039),(40,8191210140627507470471),(42,761166618121920597),(54,1032472219045741274241748336646),(55,972878684850626695),(79,1216014784571498502),(83,4686035978764199305236),(84,224857241894961),(99,127008694296791),(101,74961702850825617472168085),(103,86321730322579),(106,14942245541958624911366),(109,6235476935654773530676),(111,1144041864204763334),(125,14295441541),(130,4685896367175616430100),(139,84122774044726),(140,51509329334361160360861263421866418182),(141,25994340335139282386731012),(153,421967749017621098016838501415330152333316),(157,75263934161626724898889780),(165,13134545706772720951337),(166,123709957546129),(167,257522661221262924919569956886),(168,28412966863738020437499911),(179,122060488810643),(180,14899962003),(184,1121489226686472342),(187,1022608598670481767612419940439),(190,9408979012007554146520),(192,68007870329103000978653317),(196,8523373144340304363689),(205,3578916077418162888726),(217,4381456091638215613898853205475380),(221,41875063323312256233845407101609885820),(222,127008022667411),(223,127008022667414),(224,1616862093402497118),(225,548888),(226,1335320),(236,138555176222820),(238,885524789128048197636),(239,257522661221316976361771155481),(240,262474421489161483201370275844),(244,828761848849604741),(245,8707908163811694452869),(246,6936836653536546730996887590084612),(247,1026919682631049348),(256,10846928735012546469894),(257,140203236384913),(258,1333122117302272036),(259,3689691127350883926025),(264,99516339634323),(265,32040223973969267557703684),(266,77078356169945372502523928),(267,127006345191559),(268,8560329690579020873862),(269,1035923583082487942),(270,1035927981732978822),(272,1121520014354227252),(276,311994441502579288907440308268),(278,7140254969859233053838438837116960),(284,1121523313090568342),(285,8191340761509778399382),(291,762601289780520574314646487046),(292,1806001728584532012),(294,252559716987521837670137520149),(295,123709487841425),(297,102266259734690),(302,1121498023382663192),(303,15975366782983526973452),(307,779215654804922503),(308,1819630179841818656),(309,5111741693517754543931635992166533),(310,3800421137435417001991),(312,32040297760945562395926534),(313,37782953658532082238308398),(317,108210667240147478122979360),(318,10847144917140509089798),(319,8301863596116787011719),(320,1441182120549867543),(321,981897982155833478),(322,139104865796201),(325,4564057206446336809721012212007047),(328,140754199847065),(329,32705024216175750010263076527771788097062225592352),(330,9445854489604955381913),(332,16040902799),(335,14906410433264178503712),(336,33551491928950896100589612),(337,38387896264764402096791593),(338,3210116305033915244569),(341,33249260523574189116170278),(350,97318457409577),(351,8302034751047588880529),(352,4058770141607484588068),(353,13208364209366676987945),(360,5152348601475401448999324421103637),(364,4612149944717901332500),(367,1013411082570768407),(368,136354543165644),(371,1035923583082487951),(376,17114456239),(377,1121523314164293729),(378,218259904036963),(379,855785096552431751),(384,101717107875892),(390,101715093651496),(396,1116994424628510761),(397,911161349451803100957217521692),(399,15385134030717125541914),(401,76168968238295280820322444),(402,76774980719648480066453646),(403,436900846270545937),(404,77077544224957611994587298),(405,1139514621251829917),(408,21475041297),(409,138551150149807),(416,1153045214162182297),(417,6235476935105957257301),(418,38085074311363111413989420),(419,140752589668497),(420,65289632094028340084744325),(421,140200551743650),(426,1144045709810942134),(427,1144051210187161700),(430,5192888661883874720889247201091775),(433,224307217989731),(437,16913375373),(438,9798992004),(439,1148554809278398621),(443,1459212463857246212),(444,1459221259950268420),(448,125909182619796),(452,1026937276964839556),(455,140204377104438),(457,1468220762757849094),(458,1468229558850871302),(466,1044962121572753543),(467,1035945575865442438),(470,9187487447943157588064),(472,1819512527802261548),(476,1148557009844887648),(484,932333093527847048),(485,9445746397715132317841),(486,15053020595190753755202),(487,628948804149573897388857917638),(488,923326993851793540),(489,1013428677844263047),(491,986377388634980484),(492,10330568516987066195975),(496,1148545463831945391),(498,8412417914134711410709),(500,1044953874564694152),(501,1121523315238346888),(509,97019507005258390101475335),(512,33249445004549917436936224),(514,1491011),(518,21103644626026188297306249257223061542),(520,1396198906136027189),(537,8265082710607388811401),(540,1540282755714834454),(543,1837528577726857282),(549,3800484172986658922516),(554,1657385142991847465),(555,1121523314164293758),(560,999917878961684615),(562,1013431976379195542),(564,1121515609998917656),(565,572015982051573810),(573,140204444147865),(577,1878056573507805204),(582,1657384043480358929),(583,28412966863738020437475350),(588,20871364656),(589,9445746396066468855963),(595,3468379716618840866835),(604,30528586917451534510006291),(606,136349911621717),(607,307041169597786374370585231388),(616,262472306053458114634320543810),(617,762603104460553606615871422470),(618,311992929939422362203222278210),(622,1013430327178879111),(625,2576175538225186075801867820318764),(631,1148536666665377990),(650,1540298698364862486),(653,126034501659974902867107860),(654,9187451426842921345160),(655,136904499298388),(656,126035128930338204432113684),(657,257522056684620191652565516308),(661,13577299091390355341329),(665,2072663),(666,33249297399070480161701920),(667,1148554809278390470),(669,108202698242201282962071559),(670,1148554259522642124),(671,127005875118215),(675,169328750534676),(677,118779396986059571631013892),(683,1612358492500041798),(690,1148557009174143191),(698,572025879065829424),(699,140752589594769),(708,307042076882518952194490089516),(709,1139536613564719249),(711,138554371768492),(712,101167351906343),(713,8523422683936004055175),(721,140204377366732),(722,314470321470415540720478142508),(723,101167352086678),(727,3763563672035219521540),(728,9408961000358025027767),(729,139654017433774),(731,8191286718314249896081),(740,574473698252265855907775185030),(746,1121515616441466934),(751,29318738738110273448755220),(757,123709689569486),(758,1261030437329993745),(759,1391626030229389320),(761,572025878931554359),(764,7707625165531022586390526279647270),(766,1387137825644060713),(767,860289795288826018),(768,2576140874392338483305826174320684),(770,136901412159542),(772,11807303344999421444116),(775,136349710696585),(779,7748194942240954539450896461873196),(781,572025878931234857),(784,571987392802955284),(786,11474338740137988890665),(787,1148554809278398679),(790,13134568226422339821604),(798,1265559329550417942),(799,26297272838392927807021076),(800,1769950938648330244),(801,1787965337157812228),(802,139654687866980),(803,126033542186047456325828627),(804,1823994134176776196),(805,1842008532686258180),(806,1121479876609220632),(807,229251731570708),(808,1022608598670481769261687382103),(809,123709488234656),(810,8818516559115780128904),(811,27917795360),(812,188022797295683),(813,4685909891718528278550),(814,999912380665405587),(815,3350793),(817,3350799),(818,3481873),(819,3547409),(820,1769972931565568044),(821,15237582619218283315238),(823,2629943),(824,7932928706946014584982),(827,3449113),(829,3514649),(830,3547417),(832,1153061707440652445),(833,25388475337673277540712452),(834,1144041864204501158),(836,3252519),(837,2679079),(838,126037158072189611890327607),(841,3449129),(842,1955517018993661739016),(843,3547433),(844,14352044320389790793794),(845,1783483730447679532),(846,311992929976338370547801489474),(847,1819512527466643500),(848,1842030525603495980),(849,11275468849),(850,14942340130748496445506),(851,139104864772137),(853,127005875363990),(854,3121461),(857,38388006954236044078727216),(858,13208364209916567248966),(860,3137847),(863,3547447),(864,140204444491936),(866,279240770760917012),(867,1026900988382969956),(873,3547457),(874,3187015),(876,3252549),(877,7674566190327542120583),(878,3318085),(879,3252551),(881,3318087),(882,11437373169107428777991),(883,8458527441076799401630607490752548),(884,16980574308),(885,74961001721437225607209108),(886,14610298737421724516418),(887,1945622115810689074),(888,1544801748974714930),(889,13134568225872583925796),(890,936836693155217543),(893,3210116313280386867225),(894,31434026881047496273068040),(896,3726521555206640369705),(897,3449173),(898,9408875427564239454361),(899,3514709),(901,170977615298580),(903,140203706269879),(904,1387164214258737193),(905,1153045214162165920),(907,1013411083510292628),(908,1144032512986611838),(909,79792682911547807630409732),(910,1396163716931960851),(911,33249297399070480161644569),(912,154485075124244),(915,29319919473846178935898120),(917,3514721),(918,56825896815999337094086801),(920,123709488152729),(921,175928370339857),(922,1008886589873487968),(924,3416421),(925,3449189),(926,3481957),(929,2109625644956859334816091282415654),(931,3449191),(932,3481959),(935,70126110225840184721842312),(936,13577299091390624178253),(938,2029380556482165260308),(941,33249445004553216239992870),(942,3481969),(943,657604719426961424),(945,169334790348853),(946,31435797858557162812678176),(947,6247244621162274576897000062631940),(948,6247244621162274576897001472032774),(949,136354073264332),(950,10957852425724613115940),(951,8707800064226497896593),(952,68726255165481),(953,3726481016211514793992),(954,4686035996358532849689),(955,136348636086288),(957,3121473),(958,75263934134592488791523475),(963,31435871731111196889497625),(964,124825649627337670323806215),(970,85771571437601),(971,3209981195944173182996),(987,8301863588420205617300),(988,14647097636781151133702),(992,465527215438950560121555613528082893783062),(993,1720480069539831911),(1000,1657384043480211504),(1004,549710363957796167558135783569),(1009,3210012722242485690388),(1019,15053020599039514230850),(1020,1121520017173307590),(1022,1819630178432114720),(1023,123615875086324775648419849),(1024,31433842382078812268691473),(1025,238718271262851104),(1026,267426484357436292723076571172),(1027,238047824592932),(1028,633901773380108960964669579414),(1029,10330415394599735599109),(1030,26296165957176866208161800),(1031,572025879065829446),(1032,279253417023766550),(1033,126034501659974902866935813),(1035,13208337187768913027151),(1036,4686036001307275018281),(1037,117107787350148),(1038,208915598712883),(1040,124825465155388385798840342),(1041,563006585048571940),(1042,257522057164172478927826354196),(1043,8560329700476840435910),(1047,6493974569610130817105),(1054,1022644862607760090003017424928),(1060,1747442840008957956),(1067,197370861035621),(1071,1013431976446263453),(1072,37782843027617681242398752),(1079,144128933313519624),(1084,1878047778421514260),(1086,2150190453584585897409895756611588),(1088,175928370511889),(1090,10921224649951651635236),(1091,3456759802610970293228846808983953707041439748),(1092,1121523315238158504),(1094,136349240836228),(1096,28412966877236173258014740),(1098,15053020599039849799746),(1104,210023767433310),(1112,9150521906049991196817),(1119,38387896242240905932324934),(1125,30528955852337957577236509),(1130,572025878931234864),(1135,10330568516986596392967),(1137,794795892453346561441669709856),(1139,25703202864),(1143,12618036870511105556559),(1144,6936804533563372576901),(1145,1720444885033271358),(1146,1540282755446382614),(1147,4612235518061979672614),(1148,309517049491862665987245850668),(1149,7674638264415596716168),(1150,33249445004552116728627268),(1151,28412966809682178847457288),(1152,117111142981785),(1153,1387155418165714969),(1154,3383639),(1155,3383607),(1156,18740379517029239962648584),(1157,125732122554547016065908743),(1158,3416445),(1159,1720444883556851799),(1160,131401304367238),(1161,10330568524683647590420),(1162,31435650162998035804749832),(1163,1059708713483270558811305730080),(1164,15089733919008555704326),(1165,572025879065509936),(1166,1720444884832018526),(1167,1040435979809628329),(1168,140202229817497),(1169,3383679),(1170,3137917),(1171,6936791011218812985484),(1172,954847243776589908),(1173,10330559503190271901704),(1174,136349911851093),(1175,1387137825643929625),(1176,16711122996),(1177,12080611380),(1178,12618036868861837647879),(1179,1482876),(1181,13208364209916567396422),(1182,119309091897396),(1183,14563876948),(1184,14563311640),(1185,14563876960),(1186,14563409944),(1187,1540282755445891091),(1188,1013431976445845649),(1189,32040297783470157602545670),(1190,255044968012293734397450125334),(1191,25388475337674377253666820),(1192,9445881507353825247377),(1193,9408961001457536663736),(1194,119307280056406),(1195,175938504622142),(1196,1144014372185038888),(1197,71946534327728328598774704618162470952),(1198,1153058408301527209),(1199,140200082071702),(1200,3416405),(1201,1044962120432017577),(1202,175925081907217),(1203,2629941),(1204,127008090284182),(1205,123709555400854),(1206,1391682112235454526),(1207,140202229817479),(1208,127008022798502),(1209,7181353014),(1210,69521204589656107308613785),(1211,9408654724793481052317),(1212,119309092462644),(1213,118761551667348),(1214,122060287959223),(1215,11363577185613537116185),(1216,945882303675396962261567692846),(1217,1724939137671037008),(1218,4058770141607283441705),(1219,2072660),(1220,262470492037476332793191841836),(1221,136905171460294),(1222,101167351906367),(1223,3449175),(1224,118210252177591),(1225,9298113831801591341097),(1226,10330559516384881221654),(1227,3416373),(1228,2150098843603716459575852614696964),(1229,1955580069388444942356),(1230,1072182113098154825430533054484),(1231,25692699239112873404039188),(1232,25692699239113973116993556),(1233,14563876950),(1234,2535563667321644799294094920695812),(1235,257522057164249056065618214932),(1236,20737032224),(1237,136903425753172),(1238,140754468438125),(1239,68010047053911997807755400),(1240,1013430327178879126),(1241,3383655),(1242,886458763938104537795170590758),(1243,38387453524886736060530736),(1244,7822248250199667359828),(1245,1121512867729973332),(1246,13577366648683569217577),(1247,118761551200325),(1248,2072676),(1249,3434717672510530924721753663605627746267725828),(1250,28317776302989068642130713966038496449290116964356),(1251,9408979014756534567118),(1252,3210012722242485747737),(1253,4612235516959112183828),(1254,454892702174281748),(1255,176475173437460),(1256,972861642219094161),(1257,21475172384),(1258,3121463),(1259,2287643989510319243286),(1260,1121498015665127448),(1261,1445715960773869616),(1262,981902929958592674),(1263,571987392601571360),(1264,16980574422),(1265,15101255887),(1266,65288783422205409042309253),(1267,15385071003415039746116),(1268,1153045214095073440),(1269,202317321011248),(1270,140204444598497),(1271,169328482099236),(1272,9445872500154771898583),(1273,114861087508179586827198500),(1274,3837386685925652897799),(1275,14899962013),(1276,1441221703438303264),(1277,1026940575633997924),(1278,1396149973036736550),(1279,62871706505693199774892168),(1280,10846928735012546469897),(1281,3514711),(1282,60148745390680774917136406),(1283,8296300305348318085153005750108166),(1284,20771337609743961784376786385771896854),(1285,2535563673064448460006931931856921),(1286,1396185707164639270),(1287,139654687866964),(1288,136901277941812),(1289,1148557008301646014),(1290,279252317310812180),(1291,123315045764145495258267714),(1292,136903559659604),(1293,176480005865580),(1294,563017030878756896),(1295,67103352950414751847989380),(1296,216190375977730068),(1297,208915598884909),(1298,1711436586065715249),(1299,120411020517526),(1300,136901278072884),(1301,9408839379524223475862),(1302,15237573608719084118071),(1303,3547445),(1304,114861087508179586827198532),(1305,851279847053607069),(1306,1139528367697477686),(1307,17114554525),(1308,7969714102104837243013),(1309,1333121018595975206),(1310,10330415389651463372805),(1311,15384967400829044949012),(1312,11363577184513824161817),(1314,1121500773102297238),(1315,9187433380553473564713),(1316,4685909891720541560854),(1317,1751936540138848260),(1318,8191210140627708854419),(1319,136897519493157),(1320,140204444491959),(1321,1135032458745290793),(1323,9187518980837935972488),(1324,3481897),(1325,257506036793989633953746812936),(1326,175925081907225),(1327,140203706245310),(1328,1153058409375269017),(1329,6308091860250353609142682482032660),(1331,1121489226485145748),(1332,12618144956902162473030),(1334,117110270566547),(1337,6936754982421794029713),(1338,1540278906014556182),(1339,216190375977730056),(1340,136903425556564),(1341,1044953866242154565),(1343,7969822190145430036613),(1344,113260906021007),(1346,1121489226686472340),(1347,38388006945228844958466096),(1348,175926021455889),(1350,1013430327178879174),(1351,954848891298914388),(1352,1153058409375260825),(1353,140200082071705),(1354,140754602959038),(1355,1720444885033271351),(1356,14093884498192760496183),(1357,208915598884965),(1358,139654017376430),(1360,572025879065829414),(1363,945894393560854487196821405758),(1364,7969822190145161576581),(1366,127005942538415),(1367,936861431831044165),(1368,846777897163235461),(1369,1035944471051493460),(1370,65288783476248604302254213),(1371,828762946817564807),(1372,1040432681274491015),(1374,4685968442362444513312),(1375,131403989049519),(1376,70126184012817578937352326),(1377,15975263196342934249477),(1378,13208364209916567396390),(1379,1148541614534877334),(1381,13577375654783514107952),(1384,1071978770998018193),(1386,1720444885033402430),(1387,846816276540187612969203023894),(1388,93701196901639459355156502),(1389,9445881505701738938530),(1390,140200014946457),(1391,14698602653),(1393,1396163717401862163),(1394,1396149973036507155),(1395,136354743525417),(1398,108202698242201285109932073),(1399,140202229817551),(1400,136354408882380),(1402,108208011408953200889102437),(1405,1144034165945630846),(1408,122060287959175),(1409,7969961814377993674887),(1410,25503432811),(1411,208915733127269),(1412,14020660528483910279252),(1413,972895730905170070),(1414,136353871487108),(1415,1720550988039798831),(1416,274854728797754439354754285584),(1417,127008492945623),(1418,122060220833942),(1419,140754602934455),(1422,13208337187768711176199),(1425,11954053159750426206212),(1426,1135029716073300092),(1427,13134568226422474448964),(1431,115465402853049207104331808),(1432,65289927187903518518485139),(1433,89464348029139843910148101),(1434,127008023158934),(1436,118210252169382),(1437,972895727079120967),(1440,8560329700476840444040),(1442,563017030878871584),(1443,122408425186410819356295234),(1444,1004420928631717972),(1445,140202162454711),(1446,1135007168165748790),(1449,1044953874564259973),(1450,25568870432),(1451,70126110225840184721735812),(1452,120411020517574),(1453,70126110225840185393381574),(1455,1153061707776245966),(1456,1720444885033402462),(1458,1396172513025081391),(1459,13208337187768711651407),(1460,7674638256168252850309),(1461,175924880547857),(1463,1148554810150944999),(1466,68010157747887788702957702),(1468,210015244632123),(1470,1035950524204638342),(1471,7969822201690503454853),(1472,8302007711855222661255),(1473,1914090321751965744),(1474,15101255833),(1475,1044961020786016365),(1476,972895730301067417),(1478,7969822190145161461895),(1479,1720444883556876350),(1480,7969822190145161560199),(1481,140203236507823),(1484,6198813158030546354216),(1485,1121527164670107745),(1487,8486358059002946240680),(1491,38387896264764402701156432),(1492,1035925232349929606),(1494,1603340847884836900),(1495,12617964804669589348377),(1496,169328482099220),(1497,11437553330685045284889),(1498,1261061223655587860),(1501,38387453493361538668937248),(1505,572025876649533493),(1507,118761551274117),(1508,1013431976445870225),(1509,140203303690447),(1514,6937351691901245574964989965533191),(1516,4501446951832146821140),(1517,136904298913942),(1518,136904701575303),(1520,279253416822439958),(1521,67964043233924354043150126101660057604),(1523,1396185707164614678),(1524,1396185707164639254),(1525,1720444884832075831),(1526,1153061707440652448),(1527,14130701413602044952646),(1528,7969961801733610045576),(1530,1616862088905768998),(1532,127558852354183),(1533,15385134050509878386741),(1534,15101255815),(1535,1013431976446238880),(1539,1153061706366836926),(1540,7969822190145161576583),(1541,7969822202790015082631),(1543,68010047175511386971357332),(1544,21475344425),(1545,140200014823574),(1547,140200082071718),(1549,571987392802979862),(1551,9297920205609078169724),(1552,139654017433777),(1554,15053020597939532824642),(1555,122060287959187),(1556,2150158273491163044391430960373764),(1558,1153058408301519017),(1559,15089819494550180372486),(1562,15237433991081979469849),(1563,123709555400851),(1564,4237560836368527143661732561939059442133909510),(1565,4665409825786960047547857780129925),(1566,6789122479188201341073),(1569,1040435979876753577),(1570,1720444884026613847),(1571,136901479833663),(1577,1400689311288770615),(1580,2576128491667288936085707345477676),(1583,140204444491966),(1586,25568985136),(1587,1387155418434150425),(1589,140204712927415),(1590,3136225744847934586905),(1591,1116979029519540358),(1592,252559716987521837668862312452),(1596,8412404431376664789092),(1597,19948751844240868136501252),(1598,262460819745340580137078677510),(1600,14093884489946423287870),(1601,28412966877248818111520788),(1604,14906410421715883860000),(1605,11363649242107862130708),(1606,8560118009301034123397),(1607,954848886466486293),(1608,1067448230181314708),(1609,824258249356419222),(1610,119687567288493311217205314),(1611,9408911456361258516642),(1612,972894631460651141),(1613,11437373172956055117849),(1615,7969822190145161552008),(1617,1720444885033345086),(1618,4686036001307274756144),(1626,76774980796214072717869191),(1627,4381493223491685054086858595696774),(1628,8302007711856162185352),(1630,8560262142083107987601),(1634,29058531360),(1635,4686036001304925888565),(1636,846764701413228677),(1638,1657384043480219689),(1639,1010265462141159845005571407904),(1640,2150190453584401461496005454520324),(1641,15089828501747556081668),(1646,208915598770235),(1647,2150175605558518084890695901233196),(1648,855784546662424726),(1649,1720444885033345118),(1651,1657385142991847469),(1652,175928370511897),(1653,1013431976244936864),(1654,1153045214564450449),(1656,1013431976379195575),(1657,1819524075560099884),(1658,104465887043737),(1660,13208422760010325221414),(1663,96725502829749450922336293),(1666,1657381843852976176),(1669,8296352310013454361379438493581316),(1670,77077507516117049029140630),(1671,6125021676485269176348),(1672,115465033918169381509677135),(1677,1468229559991721990),(1678,1711436586065633325),(1681,247614304797877565876598923268),(1682,3689691126247949647876),(1683,104465954168995),(1688,136349710737540),(1689,25502392427),(1691,1387164214124453908),(1694,9408875427564709216406),(1695,9408875427564239454358),(1697,1044962120432017543),(1698,227056332455986),(1699,1657384043480211527),(1700,1387137825308483604),(1703,1720444882952634415),(1706,14610384314611207356482),(1707,12617964804669589348371),(1708,1143998428126150782),(1709,981897982156111924),(1712,981897982156128310),(1713,1013411081497002129),(1714,1135026966690889852),(1715,1135030815786934396),(1716,1144038015041675390),(1717,1035947774888738918),(1718,55617266207344130883035289),(1720,981897982156013608),(1723,6715425574331791884309),(1727,15033172020),(1728,8264952076524132671509),(1730,70126110225840185325715588),(1731,702640708921819161),(1732,13134550211474074664996),(1735,1153045214564843677),(1736,8412526029114077519893),(1737,88520954478620),(1738,65288783422205408773832849),(1740,3023169),(1744,8264848494286016135264),(1745,169328347611155),(1747,105015642783906),(1751,3136189716049103593478),(1758,1008906931979452512),(1759,15089819494548301324294),(1760,1720444884831682607),(1767,549700692219197857197966205078),(1768,123707340431513),(1773,574473093789347045242760929446),(1774,136351724003460),(1778,1015860),(1779,1153058408905506985),(1780,1148554809278136489),(1781,75263934134592488791523476),(1783,623991905946860888497117528197),(1785,1008905280966795316),(1787,8818579617206003564698),(1788,56825896815999337094086789),(1790,93701196901641104059154454),(1792,13577299093589848334373),(1797,8438495061204280295303905735229444),(1798,3800466176182080241686),(1799,4685909891720541560857),(1800,1139547610023395497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103e35f87471369 0x37a286c46d0c4d 0x144e1ce855d13c6 0x15ec2bec54f164d) (w 0x1d4e16589988e8f 0x1db60e9876d1665 0x18543c9840f0f19 0x1e861258dda881f)) (q (w 0x17d23fdc1650325 0x18aa49cc4850aba 0x100c27749b59bee 0x282e0d18a0a89df) (w 0x19405880210291 0x2c613083288043 0x6ca194c8ef1311 0x176c42c41b38112))) (q (q (w 0x248c5534a439096 0x274252ac5971366 0xe742314a65824e 0x2546218895094d7) (w 0xf224e3c4df138d 0x127c14943c98122 0xdfc04d83ec8527 0x1f660d487d894df)) (q (w 0x26ba4f3c9e70eb1 0x153c49d49af81ee 0x24345184a7190ae 0xa5c2d94a318e72) (w 0x153c4f385c0852f 0x1bda4f3c5970b67 0xadc21183930daa 0x2e9c543804907e2)))) (q (q (q (w 0x153c42b853914e2 0x15ec2fb85110b2e 0x210418987d48727 0x33cc1f386a48dab) (w 0x2d8430a8607099e 0x28bc4918785188a 0x152a37bc5f70d52 0x132441e454b81ba)) (q (w 0xc8413185fe907b 0x17fe21686f484c7 0x1bd63e380d90fcd 0x3592538c01f06ed) (w 0xfb253ec00509b6 0x3492049c3870126 0x2092541c44507c6 0xe846a148258b9e))) (q (q (w 0x2a7e14b85449517 0x2a8e15382af0689 0x2a9607780ff06d9 0x2a9e41880011065) (w 0x2aae45180011165 0x233255dc5e51199 0x1a2c13e4ac98ee2 0x9f4176468b872a)) (q (w 0x964303427d85d6 0x122428e425986b2 0x58c0c9451d835e 0x2b362eb89e082c7) (w 0x5f2567c4e119e1 0x121c1a0417d89b2 0x93e0d8824e8683 0x26ba26cc47312d1))))) (q (q (q (q (w 0x2f0c66349af88fa 0x16262b6858895a7 0x1a2a1d1c3a3104d 0x6a4021468b8092) (w 0x8564a282148087 0x2012400c2b11001 0x21413548058aa2 0x4660e1811884d7)) (q (w 0x209e04684870785 0x21b2570c37d0789 0x1a362b985710d1a 0x2ba63ea80e110b5) (w 0xc8e1b58c910645 0xdae1628a6305d9 0x11a53eca7d0a0d 0x364c28348a19142))) (q (q (w 0x363a575c4f7090e 0x5841414af389b6 0x25c2ff4af782ca 0x2be6248869c8bff) (w 0x4445d7894b089d 0x14c629880549297 0x262257ec4b704e1 0x1b4c48684b704b2)) (q (w 0x2bf45d787150e1a 0x13340f981f903ee 0xcf43ba82ef099e 0x1c6a0f9c111086a) (w 0x69c11d471b8346 0x41c6fe423b89da 0x41c5f488ed0c62 0x126c5ba4afd858a)))) (q (q (q (w 0x142224dcd670862 0x155c46c4aff89b6 0x1164467838b073a 0x1aec3a4846f0bb2) (w 0x138422e810717d2 0x189c4764b1988de 0x307a58cc46f1632 0x12240da815d023a)) (q (w 0x38457487f30daa 0x24c449b80d101c6 0x2c6e42085db114a 0x24c458c813910e5) (w 0x2c864708342963f 0x176c45285d9119e 0x2c7e4208b1f116a 0x83c6218631153d))) (q (q (w 0x2a7e2428c2d0612 0x24c4162870b15f9 0x258c1cc8a9e8e17 0x15a43858873153f) (w 0x210458d8b1f11b2 0x210257ecbdb0e17 0x22942ec88cf1642 0x36141d34b1b8bb6)) (q (w 0x2bf458d88b4963f 0x23b450283ce9637 0x24c42ec84851bd2 0x176c45284350ad2) (w 0x281645a823910e6 0x1fcc0d5849b0a1d 0x17c436a82a517ba 0x8e44398485140a)))))) (q (q (q (q (q (w 0x2bf445a8b1b11b2 0x229449888410e16 0x2f6c45a449b8bb6 0x1b5418488730222) (w 0x1c2e24d81071082 0x2362502c10717b5 0x44443982390686 0x281445a82df0faa)) (q (w 0x229424d81070e16 0x23842ec85db119e 0x238402a42df9082 0x8f614e823c8937) (w 0x56a385c1b91b29 0xadc4fc4a05824e 0x176c4524afd8342 0x2bfc6b3850e9637))) (q (q (w 0x306a590c1af0912 0x49443982df0566 0x41c31888ed1262 0x1c044674b299642) (w 0xcf416282df0566 0x1764590863111da 0xbf618582fc9643 0x28ec52c86cf1821)) (q (w 0x233c16f82fd03e2 0x21cc185898d0bb2 0xbf64988b291642 0x11441b983f715f1) (w 0x24144d08be911ea 0x1aa421a8111120e 0x233c58c897f116a 0x17644988a4f15d2)))) (q (q (q (w 0x13dc44788e1126e 0x229417e87d505be 0x1894176498d8bb6 0x148e291899e9343) (w 0x24143b0831b0899 0x1dcc11a868f0d2e 0xf141dd805f0716 0x74421a852306e2)) (q (w 0x29f218dc2b30aaa 0x121428d85790ede 0x15540e8852306e2 0x2b5a28dc43105be) (w 0x1c3411a805f027e 0x6643f9851b0d22 0x10d42918371032e 0x20043d884310566))) (q (q (w 0x1f5424281d10aaa 0x254209fc2df05fa 0x9a4476851b8c62 0x1dce24288e10d96) (w 0x134c668859b0555 0x19243b989971a6e 0x148c1ba88e10592 0xc6c2ae88d9086a)) (q (w 0x121440087b10862 0x296c031888f09ee 0x7442aa82b3027e 0xc6e16f82fd0faa) (w 0x192452089970ee5 0x296c031831b0972 0xacc40087b1027e 0x1f542918375111e))))) (q (q (q (q (w 0x15540e8843505fa 0x146a09fc8b505be 0x4fc58d431b890a 0x146e2a98aca827f) (w 0x4fe498813f03b1 0x21cc3b9c13912d5 0x4fe09f8485131a 0xbf449b8ae91635)) (q (w 0x2ffc4ee413f827e 0x1afc3698cfe85fb 0x25ae23a8a6492a3 0x19cc33e872f1079) (w 0x1c54397822c931b 0x322c42d422d8992 0x23a45418c7b148a 0x173419a8445003e))) (q (q (w 0x280c3c88b2f1902 0xfd420c86ff14d2 0x223c27f883d07e2 0x8b451784c9086a) (w 0x216c645884087eb 0x81c4748a450472 0x184c19a85cd088a 0xfc41fc88d91776)) (q (w 0x24144918a6911de 0xfd4392872312c2 0x132421a822d145e 0x8b609f88e8840f) (w 0x294c1f8c5d911d1 0x7e41b543f59082 0xfc4467436b8222 0x2634103814887f3)))) (q (q (q (w 0x22440878107094e 0x81e11688c30992 0x11c6698ac30e29 0x22442558207079a) (w 0x223c47081a3093e 0x8b446184c9086a 0x514111897e840f 0x123c38a867d145e)) (q (w 0x10d408880e111ea 0x7441fc44a7858a 0x201c38a46139082 0x28ea3c8c613058a) (w 0x265c36582b30502 0x265c169428193de 0xa0616282810d22 0x184c3c888f507f2))) (q (q (w 0x1c4446746139082 0x355a3c8c84107e2 0xdd41b9864b04e2 0xb1421a8c2f133e) (w 0x265c482890b0fee 0x233c0e887910d52 0x184c26384c307e2 0x230c21a888f11c2)) (q (w 0x216c1fa8841045a 0x189414082ec8c27 0xa0642082c503f2 0x1c74118801f1505) (w 0x1ac44838a590e0e 0x267c16b86a90d5e 0x10d4162826d03f2 0x8bc15a81dc8c4b))))))) (q (q (q (q (q (q (w 0x23bc3fb422f8462 0x30bc117868f120a 0x189407080e501ae 0xfd444788e10502) (w 0x184c136884103f2 0x8b4461885b058a 0x1264174422f886a 0xb1447082b30762)) (q (w 0x223c0e786490396 0x9b40fc81130503 0x44e4208435058a 0xa041b880d70889) (w 0x2964119805f0782 0x1adc35d82b312c2 0x44c0a782ed0716 0x9b40fc83f50916))) (q (q (w 0x23a42b18435058a 0x44e42081d1119e 0x44c3ea8ae906d5 0x2384309822f03a2) (w 0x24dc42d8841111e 0x8be0b289b48227 0x8d40eec73303b9 0x1ce436986971216)) (q (w 0x38407280d70e82 0x74421a85231b12 0x38406b81dc84db 0x197c38d89cc83bb) (w 0x8d447781dd0fee 0x10d436586910e1a 0xacc136837503a2 0x127c15082aa83bb)))) (q (q (q (w 0x265c64582c719a2 0x74439c86f30afe 0x24146d788f4846b 0x190c64a89c30d1e) (w 0x1bcc2bf823501ae 0x7440ee89970e72 0xacc136837506e6 0x7ec1c8874283bb)) (q (w 0x157446c851103ba 0x23a444788e1119e 0x8b4461811307ea 0x23a42b188410566) (w 0x23a211ac8e91262 0x7ec206426d9262 0x23841f888cf03ba 0xacc46183f5111e))) (q (q (w 0x8b42ee885b1082 0x81a0eec8e90226 0x21cc2ee87d515d2 0x77442088e90226) (w 0x44c43988e91522 0x8b43068637046a 0x81e2558c2883bb 0xfc451784d3119d)) (q (w 0x1c7c27f85a10e5e 0x223c47084c7082e 0x8b446181a307ea 0x2104031826d01c2) (w 0xf3425c864a846b 0xa0624f84ab0426 0x1c2433e82071329 0x19c11a8281088a))))) (q (q (q (q (w 0x10d444788e100c6 0x68c070849f1082 0x81e136822d1186 0x3841038a4f1229) (w 0xfd4474822d1186 0x1f52103c84104da 0x774476820708f6 0x44e474811310e6)) (q (w 0x327c0dd41dd8936 0x153c46c8593034e 0x23424585d9119e 0x8b446184af0fe6) (w 0x87c36a87d5059e 0x6ee474811303ba 0x245a0eec54d03b9 0x320c33d84c70956))) (q (q (w 0x3840d1849f1226 0x23b41a88c42840f 0x41c4ca86730ca2 0x21cc46c83090472) (w 0x1540d182070a9e 0x230c44788e107f2 0x77408988e9045a 0x44e47489310376)) (q (w 0x6ee09584751811 0x7762388121158d 0x81e0a187ff0291 0x131c26184b10799) (w 0xadc4b2422d999e 0x347462c8b60846b 0xce448684b71246 0x1acc3ac8757067e)))) (q (q (q (w 0x8e62fb8555137a 0xa0619c8c6519b9 0x21642ae88850a89 0x1d7442989bd0b2a) (w 0x1e143c085750d2e 0x17dc2aa8a23039a 0xdae34c8848856b 0xdce26f846d1625)) (q (w 0x213415184e30471 0x141c42e85130982 0x155442388550d82 0x121415989330af6) (w 0xa8e2fb82b50502 0x213c0d586c110ba 0x15ec20a82b3095a 0x290c25d87dd1266))) (q (q (w 0xdd6499885310b2 0xfc649982211be5 0x1e6c42e84310545 0x274c0cb81a10d82) (w 0xfc43de84ad109e 0xdd42e387610da6 0x155415988591486 0xa8e42989330af6)) (q (w 0x212a138c49104e1 0x6ca1bac4ad1202 0x1f720d9c84513b2 0x1641b643f1896a) (w 0xfd60ad8a7f193e 0x24cc1f8837106e9 0xfe642c8221109e 0x8cc0e9804100d5)))))) (q (q (q (q (q (w 0x14440fc880515da 0x12841e6865f0366 0x1d0439b86971366 0x1e6c4bc83f9164e) (w 0x33342468417083a 0xa8c2aa884710aa 0x213c1f882b3027a 0x24cc2bd88590442)) (q (w 0x213c1ba83f080d7 0x2c9c1b888590442 0xa8c03587590e72 0x1ae2aa89330af6) (w 0x2c8a0d9c19717d9 0xf7434f89890dba 0x1b2c48681d399ba 0x7d429c423386c2))) (q (q (w 0x33143b043758b36 0x215411983dd8b8e 0xacc499857b108e 0x14444268375102e) (w 0x1a92119c5550546 0x33cc24883f707c6 0xad42ab8ca51032 0x24cc151884710aa)) (q (w 0x166c0e942b58566 0x33344de81cd0b32 0x1ce44868757175a 0x15ec2aa87451366) (w 0x37cc49e41d38566 0x215c15a4375890a 0xa8c499857b13ce 0x27b442c42b58566)))) (q (q (q (w 0xfc615a885d0b2a 0x18c42d881b30465 0xad442e852f06ea 0xb0c42282c1039a) (w 0x14443b685b303a6 0x215442385550af6 0x1ac3de83f10546 0x6ce42c82b31266)) (q (w 0x21820e9c4ad1485 0x21540d9884f0346 0x24cc03587bd108e 0xb2c5f0406b9452) (w 0x21540d18a088367 0x21140888931108e 0xa8e08883fa8467 0x29d417542b586b6))) (q (q (w 0x3092161c907120a 0x30d4161858107ee 0x17343648a07168a 0x215415a8be106b6) (w 0x21140888931108e 0x213c2428bc8856b 0x6843cd81970466 0x21143ba84c1056a)) (q (w 0xc6c42e43759262 0x1e6c119884f06ea 0x111a119c2b50342 0x1ac41442b5870e) (w 0xe1e2a68a9e86eb 0xe1c429854f1451 0x212c035882901b6 0x1ef442a82330bb6))))) (q (q (q (q (w 0x36c508406b8442 0x214c2ec88510a9e 0x4ec422422190aa 0x176c42580db070e) (w 0x884035833510aa 0x36e55f8b9e80d7 0x2172035c06b06e9 0x2144422850d11aa)) (q (w 0xadc49885d9185a 0x138428481b10f36 0xdd4035884d08de 0x35606a869e8277) (w 0x356c26083db0725 0x203c1c58a8d0ff2 0x13dc4f185d910a2 0x214c42e893108de))) (q (q (w 0x18c4035884d0a26 0x2141e2406b8276 0x74c498413b870a 0x32da035c06b109e) (w 0x34720e9c39f0112 0x20f2110c2a916aa 0x8ce36486d10e56 0x904130803303dd)) (q (w 0x15a43a782f30486 0xdd61f9869c85e7 0xe1e27381ab19d5 0xbf21eac3d516bd) (w 0x6bc5f842fd88da 0x1ae035885887e3 0x421f9c109110d 0xdaa1e9c4dd07a6)))) (q (q (q (w 0x12bc4524025804a 0xfee0918c7887f3 0x27ea206c5db1199 0x27ea20ec4db09ca) (w 0x104a23dc4f109d6 0x10a414540b7816e 0xa6c05c84128517 0x2da05cc8d10b5a)) (q (w 0x12b4467404f809e 0x107445c80b78002 0x11ec455840d1136 0x59c363429b812e) (w 0x25c05280a113f6 0x2e224cc29b0122 0x22ac14588b91492 0x12c02c805710d2))) (q (q (w 0x27ec3638135026e 0x5940b08253020e 0x12640c98163032a 0x25c04a81a9102a) (w 0xa6c206889b0122 0x1f2c70788aa80af 0x17445c83fb026e 0x13c06084030852)) (q (w 0x94c1aa828f0512 0xd2c4688da710d2 0x7f41ca404f902a 0x1bb45d78c590dbe) (w 0x12dc4c7825905de 0x1e3436986bf121a 0x165430a87930f16 0x1dd421484cd0826)))))))) (q (q (q (q (q (q (q (w 0x383c46788b90bee 0x1f2c4558001086a 0xc9408383fb026e 0x13c128831d196a) (w 0xcd444188c907de 0xd2c4688da710d2 0x141a027c03b102a 0x383c45c88cd090a)) (q (w 0xa6c0d4843111a2 0x103444d8e0f1172 0xd2c4688da710d2 0x22ac40a809500ae) (w 0x63c1fd81370f96 0x6a402789fb02ca 0x103444d8091012e 0x13e04a80570536))) (q (q (w 0x16646685dd1b21 0x121441b85691979 0x220c46481f30862 0x233400088cf0bee) (w 0xbac1658e0f1172 0x1f2c455805914c6 0x63c08383fb0262 0x232402786c702c2)) (q (w 0xe2444d81a91106 0xa6c0488097081a 0x23446d38869066a 0x205404a80570696) (w 0x61424e89fa809f 0xa6c02b804f014a 0x37044c4404f812e 0x15e479861507fa)))) (q (q (q (w 0x1660c580a50cb9 0x94c13783b707d9 0x141c13183210186 0x5e202ec42f02f2) (w 0x22e425688cf0656 0x3c444d805900ba 0x58402781a9102a 0x27ba02cc18b0146)) (q (w 0x5d202eca2f12a2 0x58402781a900b2 0x2e60d1872680b3 0x2e445c842f0839) (w 0x2ec05f805f082a 0x3a43e5817904c6 0x63c260817501a2 0x13c0d4881500b2))) (q (q (w 0x3240ba405982c2 0x13c0d480590173 0x6a405c405982c2 0x228205cc161009e) (w 0x241449180bf9a22 0x2abc22240c1886a 0x3043bc86ff0c0e 0xbec184821b0a5e)) (q (w 0x2334252886905fe 0x10bc21a85f70eea 0x107445588d107b6 0x12b445c84e109ce) (w 0x3c4074889b0f96 0xcac467817501a2 0x6440c684c10146 0x13c0d488150172))))) (q (q (q (q (w 0x5e402c8161001a 0x13e02781a902c2 0x1b1c02cc1a90bfd 0x12b445c40b9809e) (w 0x1d9a05cc0b9083a 0x17fc23d40c18c12 0x2e446780011156 0x13e02786c70352)) (q (w 0x2e3205cc2cd0ea5 0x4741b6413780ee 0x22920bcc13702c7 0xdb20c2c8b50226) (w 0x2682078c10101e2 0x27da080c2c503f2 0x4c458a418b89b6 0x6345e3836c831b))) (q (q (w 0xdb20c6c4671602 0x1de51c815500ee 0xdb20f9c4e908b9 0x6f44ba425181d2) (w 0x6ec3388aa906da 0xf120dec12d08ea 0x3264015839d0ad6 0xe0c236842b056a)) (q (w 0x96623c897a8057 0x2a3a131ccdd1311 0x38444e426f895a 0xa2e50d83588513) (w 0xa3e23f84731469 0x61214dc9db06c1 0x26ec3e242b588e6 0x18cc23789f08597)))) (q (q (q (w 0x1b2c2e6864e859b 0x173430342ff943a 0xc8609f88c2863b 0x181a192c0011151) (w 0x2c452b43558d5a 0x62420583b31842 0x157c00789630a8a 0xa5a058c20f0612)) (q (w 0x2c4205895d0c3e 0x157c17c89630a8a 0x1aa058c20f0612 0x12b443141898bba) (w 0x2c4433887308fe 0xece5a38268852f 0xa3e058828f052d 0x2c414784f70ba9))) (q (q (w 0x21cc2568866851f 0x2c430285d70162 0x10c42f8850e852f 0x1b4c198879d0362) (w 0x21a41478b070f0a 0xa5c2eb88730bb2 0x1a043ef43b78162 0x18c42ed88630976)) (q (w 0x21cc14783b710ea 0xede05882970bae 0x1dfc51787030051 0x181c02a84350f0a) (w 0x35dc1ce85f710ca 0x218c1e7887500d6 0xedc2ed8de90bba 0xa3c436855f027a)))))) (q (q (q (q (q (w 0x21cc2ec88690af6 0xa605882970bae 0x6bc1fa84bb0fbd 0x2346f48863079e) (w 0xa43df825d0bb6 0x17642af85d710e6 0xa614b80b1051e 0x23a058c5d710e5)) (q (w 0x68434b825f1666 0x288c11081cd0f0a 0x167c34c89890cc2 0x17dc11c82810b3a) (w 0x15ec25d82b30aaa 0x408984a5096e 0x8863b88188811f 0x20ac05885d910d2))) (q (q (w 0x4946b140b18052 0xa2a11cc0b10616 0x18c442185f7188e 0x1dc4185857b1272) (w 0x2c401482390d46 0x62401487710f76 0x2aa43be836c8473 0x47c0da830b1572)) (q (w 0x6d453f8c0b06da 0x12ec3f5425f8616 0x1f2c2ed82cb04be 0x121405885d90472) (w 0x174c2e589ca8473 0xa0618e82d484bf 0x1c243838a2f0f06 0x2c1c5288842851f)))) (q (q (q (w 0x130405f42978ee2 0xdbc2838843017f 0x14341e7431d894a 0x12dc18e8833073a) (w 0xcc43cc81b70862 0x1de436989051246 0x97c2ae82970f0a 0x14bc21e80e1090a)) (q (w 0x20c212fc7710af6 0x1dc412f82978bb6 0x13c5a9841c84bf 0x6dc2ae84310a0e) (w 0x21ba027c5db1136 0x1ea20dbc1a100d2 0x226c07081b7009e 0x97c41b84850bb6))) (q (q (w 0x8e405880290bb2 0x1dc43f5404f8312 0x97e25d88308473 0x1dc418ec4bb1135) (w 0x8e43ed43b784be 0x177403585db076e 0x13e01485d9009e 0x13c1dbc5d7027d)) (q (w 0x7444cb86e6809f 0x2104256829687b7 0xfee2ed8184852f 0x8b2201c5d71169) (w 0x1b2c4e9440b8c96 0x11cc1ce83ce881b 0x264c44d43cf8aba 0x2c409c84d8883b))))) (q (q (q (q (w 0xb1c19c87008163 0x10be3b888b48853 0x176c45580b71135 0x1dc42eb8184816f) (w 0x176405880b70bb6 0x2de2eb842e8163 0xa5a217c4ad1061 0xa4058847b8bae)) (q (w 0x24344f940b18312 0x226224cc57b0e72 0x88445c449b8bb6 0x175c46144cd906a) (w 0x13c2ec8029099a 0x12b408940298162 0x2c6462804f8002 0x252a266c8b7090a))) (q (q (w 0x241c482867b17aa 0x1aa435884b7094a 0x10d408880e11206 0x1d3a26cc0010226) (w 0x2343db85d907ea 0x13643eb81b50626 0x239429784bb0fea 0x157c0008113087a)) (q (w 0x22dc03580b10052 0x26f2058c5dd099a 0x1dc432244cd8566 0x1ac45b80010226) (w 0x2c605888430bba 0x1764058843d079d 0x1a41588a768163 0x2c60588a0e80d3)))) (q (q (q (w 0x2f821e7c4c30871 0x1044a544398762 0x95c350822c8083 0x1b241698b0506c2) (w 0x241c4cb890d0e56 0x13760d186b70d7a 0x1454350843f0c0d 0x131c4868905160a)) (q (w 0x23fc33a867304ae 0x1240a3880d14ee 0x13741768c71007e 0x10144e4833b066e) (w 0xb140d1811105ca 0x87c1fd80dd01a6 0xa422485330a5e 0x95c3908bb484af))) (q (q (w 0x6ca12bc0290222 0x95c0c441b3866e 0xc9e15b8326887f 0xc4c26ec5db0f89) (w 0xadc38587a289d3 0x18dc05388d501a2 0xa419e860d0c06 0x13742ed85d91136)) (q (w 0x180c31b848909d2 0x1374530860d09ba 0x17d2275c55f09d2 0x13c62af84e91282) (w 0x2341798a6704dd 0x13c43188899059e 0x13742ed89410bb2 0x62427484eb0162))))))) (q (q (q (q (q (q (w 0x13762ed89aa85e7 0x288c13142f385e6 0xdb408e877c84c7 0x13a60da89e51702) (w 0x1b2c3c58b0f12b5 0xb942028bfb0dde 0xcf42fb8435058a 0x145c1aa89ee89d7)) (q (w 0xd562fb84eb0a32 0x1f2425d83ad0fd1 0x48c0b143ad85e6 0x13ae2ec88b882c7) (w 0x152278c94506dd 0xcf4235805586aa 0x14bc21a84f10162 0xa416282f3043e))) (q (q (w 0x1c2c3d2435580d6 0x235405382b701a2 0x122431880b1067a 0x157c3e38313052a) (w 0x154058446b8052 0x1ed43f782950c62 0x14bc25d846b06aa 0xeb4179855f043e)) (q (w 0x1faa02ac06b0052 0x2e4463c43558bb2 0x6d46f585d913ca 0x1f2a235c0d10626) (w 0xd5423584f18bb2 0x1214179806b01c6 0xd5619e80a681c7 0x1ac01480b101c6)))) (q (q (q (w 0x18c414a84f081c7 0xeb42af805501c6 0x175c19040558bba 0x61202ac05501c7) (w 0xbcc21e85d7095a 0x11408c405580aa 0xeb632682f28233 0x283435b890d160d)) (q (w 0x17643e5897103e2 0xeb402a85d70642 0x11ae01485dd00d6 0x1ed4235836f0161) (w 0x11bc2eb83210976 0x15417983ad0f92 0xbac08c82e885e7 0x41c2314119858a))) (q (q (w 0x5740cb8802875b 0x90414e81c90066 0x4841b68081191a 0x187422c845d08ae) (w 0xa416280b116de 0xe9423b83130bea 0x15043d041218abe 0x2faa1d2ca9d1842)) (q (w 0x1e4c30383590b6a 0x241c35f890d0d92 0x15140f88a0d0d6e 0x18dc16f85f7074a) (w 0x1764035821f01be 0x18342af85f50bae 0xe8c0908029067a 0x1ac179831308ee))))) (q (q (q (q (w 0x15602a855f0bba 0x8a2090c3251131 0x1f2a114c33d0676 0x1eec3ea85d90442) (w 0x2e417742f380aa 0x2e6172840505d6 0x2c2177c5d705e5 0x1422179c029067a)) (q (w 0x18c427381af0912 0x1ac3b880e2864b 0x20d42ec85dd1172 0xbbc1798325074b) (w 0x1dc427542f380aa 0xe9602a83a4864b 0x65c35f841102ad 0x15ec54d8b450f0a))) (q (q (w 0x104605380d10bee 0x28342ce81f71871 0x241c4cb8a9717d6 0x1e143c980c508af) (w 0x17460d86c90d96 0x232441b82b31822 0x1ac16280a70822 0xb9420285d90bba)) (q (w 0xc842fb80290912 0xbbc17983a50bae 0x15b422b441180aa 0x1b2c3c28793018a) (w 0x17460d828b0d92 0xb9420282b31822 0x17605382c50bee 0xc8458385d9106d)))) (q (q (q (w 0xb4c6e0824c8517 0x28bc4918be9141a 0xa2c3c287790d7e 0x1ac16280a700ba) (w 0x14bc2fb84110622 0xc8401482e5080a 0x15417782f30bae 0x6d425d87da80bb)) (q (w 0x9362ed86c11062 0x27f417580c51331 0xb1417284050bf6 0x5bc22080e68517) (w 0xd8c18f866d145a 0x31432589991496 0x10144fe82eb03ee 0xb4c0e7828b05ca))) (q (q (w 0xb144cb85fd05aa 0x1b2436588c9120e 0x1ac1268c110ee2 0x17405885d90bba) (w 0xa429785d70642 0xbbc1d2805505e6 0x3160938b0a80bb 0x39e2bd89bf1461)) (q (w 0x176402e84ad0a3d 0x1ac3b8842e82df 0x17402a85dd0bb6 0xb94444405d82de) (w 0x17402a81850052 0x64a02ac5d70bb6 0x1cb202ec0a306a6 0x58402e89771466)))))) (q (q (q (q (q (w 0x2544bb40ef81de 0xa0a0b7c05d02e6 0x29bc1e840118022 0xe8402683c08327) (w 0x9361598a5c809b 0x88e111857f0c59 0x1342008c0150021 0x11cc44b428387fa)) (q (w 0x178c035428b88fe 0xad623f82b485df 0x322a179c825133d 0x22f426c43118bde) (w 0x225a18fc8991152 0x61412b8353895a 0xc7c2eb818900aa 0x62402a80290a5e))) (q (q (w 0x1c1c4804c84af 0x2d6c2038432809b 0x176c02682191316 0x157401482e50bb2) (w 0x2c5ac825686c7 0x101c10c836316ae 0xa4172898b16b6 0x15742ec85db009a)) (q (w 0x22a437d8898809b 0x95c20e88308433 0x12b42ec85d70312 0x175c0c2821906c7) (w 0x1540c4838b073a 0x1362ed804d0052 0x8c21a9c3531151 0x187405842318aaa)))) (q (q (q (w 0x8dc48485f5067a 0xfac0f8810700be 0x25c44b4839d08b2 0xa42ed8b9b04ae) (w 0xc840d1804d0aba 0xfea1c4c0550bae 0xa417283891112 0x4c41e843898bae)) (q (w 0x25a41f581c7010a 0x176c2c9825712e2 0x1342ec8189059e 0x25c411b83ea8263) (w 0x4c402685db04ae 0x17dc6298be8809b 0x22242ed831e8263 0x15401482e50a5e))) (q (q (w 0xe2211bc04d0312 0x176c444823706c6 0x136026802905ca 0x10d42b9857117b1) (w 0x8de16280e109b2 0xcd419e8c5f0161 0x289409842578052 0xd6418d80b10bee)) (q (w 0x68448686c90f46 0x326c4e486b7120e 0x14bc088823704ae 0x4fc0c480550052) (w 0x2c2098c5d7009a 0x1e9412b831b014e 0x240c4cb86cb0662 0x624098889701c2))))) (q (q (q (q (w 0x13409f80550052 0x37a058c5db0bae 0x2c41ce83a30a6e 0x252a026c04d0aba) (w 0x124445e899f07c6 0x129c25684350dca 0x241448380e1058a 0x22a2058c97f0d52)) (q (w 0x14bc05880df895a 0x11cc24280550052 0x7442eb804d056a 0x161453840b18312) (w 0x1b5c11385270a4a 0x241c39e8a4b05da 0x1aa4357806300ce 0xb942028c8b0622))) (q (q (w 0xec2098c1d1058a 0x12c41bb85290b0e 0x1b943248a4b0dae 0x1abc483873d1936) (w 0xb1417284050d52 0x227c242889903a2 0x10ec09880dd08fe 0x2c414581110b9e)) (q (w 0xa402685d7056a 0xb1416980550312 0x4c6014818903a2 0x34c06e81ed0461) (w 0x265c52c8a0305ae 0xbb435b86bb0d7a 0x6240e882c50a5e 0x444242847f1132)))) (q (q (q (w 0x15402680b10516 0x113a0f6c1310052 0x1aa448284510b5e 0xc420fbc1f70e22) (w 0x12e2113c0dd00ce 0x7b411381f70346 0xa2c44c81110262 0xa4162852f0162)) (q (w 0x13423f848500aa 0x152c3f140b18312 0xfdc34583950dc2 0x10142978451089e) (w 0x154088818905ca 0x152c5d841318052 0x1afc517827d0d0e 0x101429781310e2a))) (q (q (w 0x2c40c482c505ca 0x4c601480550222 0x12b40f6c43f1061 0x11fc24280550432) (w 0x175c02682b508e6 0x7de01480b10312 0x4c60fb80490261 0x11cc23f848506a5)) (q (w 0x8662eb804d056a 0x1a340a284b70081 0xb3c17280e10922 0x7b444c40418222) (w 0x19ec501804103db 0xbb424786b70d7a 0x86408881f70262 0xa40c482c50a5e))))))))) (q (q (q (q (q (q (q (q (w 0xad423f848500aa 0xa605885d7009a 0xa410c843503d9 0x11fc24280550162) (w 0x12b42754029809a 0x175c02682b5090a 0x13423f8a790052 0x1e144f940298052)) (q (w 0xb4c3578a2f0e7a 0x17dc4b689028083 0x1ab45d8404d867a 0x14c417640558c0e) (w 0x1aa44838d45046e 0x44416289030df6 0xfcc56c40b1886a 0x1aa448384e716ca))) (q (q (w 0x240c0eb81db0bf6 0x153c2bd804100aa 0x22b444b88ab01c2 0x10616287c7115e) (w 0x1f343e783430f95 0xc2420280410162 0x176c2ec850d1bce 0x17740358029052a)) (q (w 0x4c62eb813f0c62 0x1e8c19a81a11021 0x1f14088831b152a 0x175c09f80410262) (w 0x1ac2ec850d080a 0xa414a85db0bba 0x1063188de70612 0x21b4434834310c9)))) (q (q (q (w 0xc24020886b10c6 0x176c6f385d90a1a 0xd72020c6310052 0x137c4e3856509de) (w 0x1062b480408263 0x2d7c31184070a09 0x7de187806a83db 0x8662ed84bb1611)) (q (w 0x8642ed84bb114d 0x1f5c19887b28433 0xdc41e2808d0116 0x30b42bd85010afa) (w 0xa446d887511a2 0x1eaa113c4850ad2 0x23404587cd0662 0x8de25d889c8463))) (q (q (w 0x89c67182578bb6 0x1dfc36989230e76 0x176410c87850ef2 0xa402084c1027e) (w 0x89e4928b068433 0x1fac3fa827d99c6 0xa42ec82190fda 0x86609f84c10082)) (q (w 0xa456982570fd9 0x8642ee813f00d6 0x24bc4b3833084af 0x23404587d70f66) (w 0x102426d80108517 0xa561e283c306f6 0xa2c14a84db1ad1 0x1ac16284bb114e))))) (q (q (q (q (w 0x1fd424285690bba 0x86409f804104ae 0x1964087806c8433 0x22aa036c0e111ea) (w 0xb5212bc5d909c2 0x2c22036c0e100da 0x95c03685db0bb2 0x28bc486898f160e)) (q (w 0x13043c9878b0f1a 0x17fc1d3406d827e 0x8c46b587ab0786 0x138427284db0662) (w 0x231c58387850da6 0xa4036891d0bb2 0x12142b482190982 0x17dc6f385030a02))) (q (q (w 0x32f2036c189027e 0xcc42be87b306e2 0x1e143bf86d30e76 0x12413b8c7c8463) (w 0x24ec56285c104af 0x1aa435789b30eba 0x173425b82d50542 0x8c454d84a519ba)) (q (w 0x15ec07082d903ae 0x2344453806b0a9e 0x23942ec85db0bba 0x140403688db1126) (w 0x10410f80291bce 0x1b62428569027e 0x10c40458ae11ac1 0x1e7443484e509b6)))) (q (q (q (w 0x1b4c4868331160e 0x21d467187930f16 0x1214036830910d6 0x10426080290ad2) (w 0xfd4413406d827e 0x9f43eb4277811a 0x9dc3e685d90f96 0x9746f385010a06)) (q (w 0xa42b4848500da 0x86409f84c10082 0x28c422182d480db 0x351c49d428b932e) (w 0x129425b88f90542 0xa562a7857b19ba 0x240c16a82d10fad 0x2d9414a8785145e))) (q (q (w 0xa2c35b87450eb2 0x15ec16282e5080a 0x208c0eb854f11ca 0x283c15ac02911b6) (w 0x140413b42d18be6 0x15a41898291036a 0xb443224277890a 0x130409f806d0312)) (q (w 0xe0444e42918082 0x231c3e680d101c2 0xa44569833d014e 0xa40c482d104ee) (w 0x86409f84c10082 0x2872036c5d700da 0xfdc26842198bee 0x10541b888fc84ef)))))) (q (q (q (q (q (w 0xa4604688270782 0x1f34168cad30311 0x248c3e142ed8052 0x2a6c0f8877905f2) (w 0x1efc2ec87cb1542 0xa43e682ed04ba 0x9762eb813f0bee 0x153c407838b0521)) (q (w 0xa462cb85110af6 0x5c2176cdd110d1 0xbb413581af022e 0x4fc24285690522) (w 0x45e09f82d10626 0x9ae189848509d1 0x227413584bb0fd9 0x175c09f825d022e))) (q (q (w 0x287a08bc0290bb6 0x6f40dd85c90066 0x327c54285690052 0x2b02019c313011a) (w 0x35640b84035806a 0x1c01a4171835e 0x6bc542803302e2 0x71408b87d7011a)) (q (w 0x15a403680410052 0x2c40c44033890a 0x26a448140358066 0x176c45385dd00d6) (w 0x10c43d981a1056e 0xcc2428569078a 0xea454640b18082 0x4ec38c41179ad2)))) (q (q (q (w 0x26c409f82b511a2 0x1ac2428569059a 0xad409f413b8bba 0xdf446885050c66) (w 0x1774035813b15f6 0xf0c1cb8485022e 0x229c2428569022e 0xd601a88b6822f)) (q (w 0x10403688a7022e 0x1172058c5db0162 0x121403680350e32 0x283c02080b1010a) (w 0x207414540358082 0x17e2058c57b121a 0x8c4120829d03e2 0x1ecc218808b048a))) (q (q (w 0x75c05886cb0662 0x15ec07082d90392 0xb7c03588a70a9e 0x177470885db11a2) (w 0xd443a83090bb2 0x87c01488db1126 0xcc24285690082 0x15d40f8823c806b)) (q (w 0x6c45e440419542 0x16fa09dc7ab022f 0x203c2a7857d14f6 0x1dfc39d813b0b2e) (w 0x17dc2bd8a9b0662 0x15a424286cb0eb2 0x17dc07085210052 0x2ffc00280108277))))) (q (q (q (q (w 0x6ac0ddc18b02e3 0x141a0dec4bb0fd6 0x4ec0de42318362 0x1b409f84850bb2) (w 0x6242eb8033006a 0x208c0e4804080db 0x226c2b48e11027e 0x2b4c43183090bb2)) (q (w 0x177403585d7027e 0xd4014806d113a 0x1060cc8d86806b 0x1b6162833d1429) (w 0x236201ac5db0069 0x75c160413b8bae 0x81209fc2af0afe 0x135c6b841bd83f2))) (q (q (w 0x11b428785090856 0x3dc4bd420593d2 0x97627a85b6847b 0x3560fe81ff01a9) (w 0x1492062c3970189 0x20fa135c57f1c02 0x1aa145c8390052 0x17a403542918bce)) (q (w 0x40e081806a856b 0x174c16382790651 0x18242508ce906c2 0x265c48286d105aa) (w 0x68c33a86730cf6 0x3d607a806a8583 0xb02168ca4500d5 0xb040a442df8962)))) (q (q (q (w 0x15ec10c42c18346 0x1aa10cc5d9106e 0x7a403542ed865a 0xc16182806a83d3) (w 0x1aa07ec0fd00d5 0x249c03542e385c6 0xc46478806a861f 0x1aa07fc0ff00d5)) (q (w 0x3e403540eb81d6 0x7960f2806a81f3 0xc5a181c30300d5 0xb3c18a4317859e) (w 0x7be16781ee862b 0x1aa16ec2dd00d5 0x28cc035431b865e 0xca6558806a863f))) (q (q (w 0x1aa196cadd00d5 0xb3c199432f96fe 0xd0e598806a8667 0x1aa1aecab500d5) (w 0x338403543639926 0xe061678d8086ef 0x1aa1c4c97700d5 0x35b403542118422)) (q (w 0xe5e48f806a872b 0x2ba21d1ccf500d5 0x2a9403543a5859e 0xb3e16783228783) (w 0x1aa077c0ef00d5 0xa444e406b82de 0xa0c479416f9146 0xfb2141c5f70c2a))))))) (q (q (q (q (q (q (w 0x1922191c09706fa 0x1b4c1d943eb8212 0xd411087ba87e7 0x1f4c1db85d90f96) (w 0x11b41b98130806b 0x17843178aab1426 0x20fa098c3b711d2 0x1b2c11a422193a6)) (q (w 0x1daa1fac7f101ce 0xe641d0836d02d2 0xf141e188d70706 0x1ebc1fa854d0a9e) (w 0x6c412c853d08f2 0x233412c853d19d6 0x1b2a0b4c1310bca 0x1ddc1108ae701ce))) (q (q (w 0x233423c80af0116 0x173449782b48117 0x1b2c4cb890d0c0e 0x15ec04587af046a) (w 0x22e3f88199119a 0x235c2a185950535 0xfd41da83a90a9e 0x10c43d78447056e)) (q (w 0x6640458169082a 0x15ec23c80350fe2 0x22e09885e5119a 0x1dac32e8bf907ad) (w 0x15f42a688d71796 0x20fc365873901ce 0x2f1c2bd87710662 0x1ebc15a844706e2)))) (q (q (q (w 0x96429e84791292 0x233401a800f0116 0x22e2ed81310bca 0x7b2057c4250bd5) (w 0x139c31884850052 0x5a60d586c081cf 0x6c607386cb0441 0x17b42668b111999)) (q (w 0x12dc22186770eba 0x88451886cd0d9e 0xd427b81b1094a 0x22c451888b11ba) (w 0x2b9c09888cd0af6 0xe220d8c0e7107e 0x77a0f6c31f14e6 0x235c438838d03f2))) (q (q (w 0x2e4c1468c9711f2 0x22cc0f6824b04ea 0x2a6c0e685cb049e 0x22c444588dd0932) (w 0x243427380ef0862 0x2b9c007890d19ba 0x20fc25d87f10ee2 0x228c09888cd0af6)) (q (w 0x6843d781970116 0x77e07380350362 0x244110c07f0179 0x294568839b111a) (w 0x1dac2ff8192814b 0x92c02e858f02ca 0x13342ca80a503da 0x3bc21881df0eb2))))) (q (q (q (q (w 0x65c0d087af09ce 0x1dc425d87f10362 0x228c01a800f107e 0x39c46686030116) (w 0x11b45a040358262 0xadc17f8330814b 0x1ab414a41318342 0x208c0eb85cd05aa)) (q (w 0x153c05887590e8a 0x504500853a8327 0x134c34d8b1d0d12 0x181c3c28a2f18ce) (w 0xd84153819300aa 0x75c28880e10af6 0x1d1433a86cb1046 0xf4202ac54f0162))) (q (q (w 0x6443b580a102c2 0x3774117825d032a 0xc7a0c9c00f06a2 0x208a02ec06b00ba) (w 0x12c22f406b83ae 0x23a20d8c39f077a 0x77e25a81d7959a 0x7b64cb890d0501)) (q (w 0x11b464c8a8d015d 0xa562ed88d68503 0x1384232429b818e 0x278c14d801085ff) (w 0xef4025836c8537 0x2cd41ce82810192 0x10ac1bd8259052a 0x30ea025c46d0536)))) (q (q (q (w 0x163c1258265062e 0x3ec018802b07da 0x2b3c2f280c906da 0x9642f0804b0a5e) (w 0xdec0d882b50bb6 0xae17f846d0856 0x1f4c3d7857b0261 0x17842ed88cd11d2)) (q (w 0x3442f2824f056a 0x11b41e9836c8063 0xc407680fb0056 0x111c1c1881a8063) (w 0x11b4015803107a6 0x1174066849c8063 0x278c018801509ae 0x44a00ac46d0056))) (q (q (w 0x6e41ae402b8002 0x3cc07483d08063 0x22ac05b88328097 0x624459813d0066) (w 0x164456240b79166 0x328a064c59710ae 0x2fd467c40cd844e 0x3b619e840f0b9a)) (q (w 0x1aec207874919f1 0x44e19e8a0d0b2e 0x2de45985d9016d 0x37a0d8ca191165) (w 0x22d205bc1b1016e 0x57205bc0b7159a 0x2ac20940df81ea 0x81c1ec89188157)))))) (q (q (q (q (q (w 0x1ad4226415d845a 0x16641c689051366 0x6c20541b1898e 0x280c49a867b0e56) (w 0x6e621380108037 0x81e41a8297107d 0x288a113c07f06d9 0x17dc51786f70f0a)) (q (w 0x9962ed883e8497 0x20d2140c0af0a09 0x176441f429588f6 0xcd459c8958852f) (w 0x165c335861903e2 0x31f20f8c8330c1a 0xcfc6a740498092 0x24407f817a8537))) (q (q (w 0xc5e270883285ff 0x171208cc0e10231 0x68410c435d854e 0x12144a48799056e) (w 0x1cc41d786528433 0x11d45cc812702aa 0x6fa1d4cbfd036a 0x11ec41f41bf824e)) (q (w 0x217a1d4c3a9106a 0x20fa1d7c4df08da 0x2bc06383d50c62 0x20fc14a84df075e) (w 0x1d441358988875f 0x9ec5bc84c50996 0x26cc49181f10eba 0x1cbc39187290da6)))) (q (q (q (w 0x153c288882d1076 0x7c62cb8297106e 0x132c27c835d1311 0xa6c66f84fe84f7) (w 0x1e3c1358b7904f6 0xa4c4d987490eae 0x1ce40f8849f0956 0x994418882d1076)) (q (w 0xa5c41b854f0a22 0x1d1414941f18b2e 0x153c2cb81f10e4a 0x20fc01488390a22) (w 0xa5c41b882d1076 0x20c41d788430892 0xea43dd81a304ca 0x20dc2a7828a83e3))) (q (q (w 0x2a6c41b426b852e 0xebc42185f7052e 0x338c260821884f7 0x248c41f80291072) (w 0xea43dd827b0ef2 0x210c42081f1106a 0x6ac102427b875e 0x7c441a827b0c66)) (q (w 0x816057865283e3 0x210a0f8c1f1107d 0x20fc26080e70432 0x20c40f888330056) (w 0x9f4015421984ca 0x65c02a818884f7 0x86413d88430d82 0xa5c41b882d1076))))) (q (q (q (q (w 0x20fc01488390056 0x7c441982651062 0xc2c09280c88433 0x9ec4ac80cc84f7) (w 0x1eec0da86c11086 0xa441c826b0432 0xac14b8837107e 0x99441881f11066)) (q (w 0x9940f88aa7040e 0x81e25d802a83e3 0x7c43ed82651062 0x1f6c132825e8433) (w 0x86418b41f183e2 0x18cc16680af0a0a 0x20cc23981f11082 0x138428241f18432))) (q (q (w 0x7c414a4219815e 0x5f414041f1907e 0x5f623684df0c5e 0x155a12fc4e50795) (w 0x268c23041c18382 0xa7a095c12b0892 0x2232132c80b0c92 0x2ec0f8807d00e2)) (q (w 0x2782038c29d0566 0x2d34431407d824e 0x9bc1fc87f284d7 0x374033869484f7) (w 0x169456283788503 0x89436e84ab133e 0x10dc19c82a90456 0xd8414f849f0592)))) (q (q (q (w 0x18c140826506b6 0x1b2c35489b30d2a 0xb6c358867b132e 0xfcc3b040638346) (w 0x89615984550a6a 0x2af467981cb00c5 0x89420b84f90d4a 0xacc2a984ab093e)) (q (w 0x18e07085970346 0x1852115c0d11399 0x4bc1b642659306 0xa2e070899a8503) (w 0x68c162833d18d9 0x91612281f08527 0x7c214ac57907d9 0xe3447c407580ea))) (q (q (w 0xcc3b881f0852f 0x90612081f08067 0xc7a14dc023129d 0xc0469382f90412) (w 0x2ee03f80ba853f 0xcb4154c1890fa5 0xd7623c8bc6862f 0x6541bb80a305cd)) (q (w 0x10468784e706a2 0x664306819705ca 0x257a020cd0d062e 0x2302020c0410602) (w 0x68c020835105a2 0x28c05d4041862e 0x24409a8ba90436 0xc1446040bb9b7a)))))))) (q (q (q (q (q (q (w 0x2ee1a880bb05f2 0x2ec180829f0621 0x1fa43d38dbd06a2 0xa7c188836c8177) (w 0x5ea10dc3510602 0xe2418f80998132 0x65c07f800905e2 0xe403f87ae8013)) (q (w 0x26c0bd82dd06fe 0x3fc18280090016 0x4d4097836d045e 0x66402080bb09ce) (w 0x65c18b81a10346 0x36c387400986a2 0x4d4097821b0012 0x10405d84e706a2))) (q (q (w 0xc5c0d081a30332 0x6243f84009832e 0x2618b81990012 0x2401481990fe1) (w 0x2e00480290fa6 0xf041cb82910069 0x4940058351042e 0x68c46040358012)) (q (w 0x1f4c00480350052 0xd619680090052 0x5e39a819f002d 0xf040b0809906d9) (w 0x71c0c88dcf063e 0x85c3558c1309ce 0x2401a819706a2 0xa43e940418016)))) (q (q (q (w 0xc3c17f87348133 0x6840d187a7012a 0x71c1c4831f0132 0xd4410b86ab1826) (w 0xd40cb800b0082 0x9fa004c32d0012 0xdb2005c303032e 0x2c38b80f901d6)) (q (w 0x6743f4400b8606 0xd8c1ca87950f4e 0x3e40a9807b005a 0x4f40e28303032e) (w 0x1cd2016c1250016 0x3d40a98ab7019e 0xc0c61e40358606 0x1fa40ce87a70083))) (q (q (w 0x65c092802d006a 0x12ec136407b8016 0x255204cc8990242 0x5c03780990892) (w 0x1e9c03d80fd01d6 0x65c01a87e9033a 0xb4092800b0606 0x1bc24587f0806b)) (q (w 0x3d40758795002e 0x67c016800b0606 0x54c04487948017 0x49401a800b032e) (w 0x33c3af40178606 0x54c00b8041156e 0x65c01a81a50016 0x2e01681250606))))) (q (q (q (q (w 0x244194818102e5 0x35fc0d182a8802f 0x10c45b4402d8016 0x4d4143836d0146) (w 0xd61a682f9025e 0xc7c1b680ff002d 0xd4007812f026a 0xaa200bc02d032e)) (q (w 0x6243d7402d8016 0x5c01ac02d0342 0x7a4108888c802f 0x10617d881f1b4e) (w 0x7c42a886b31bc9 0x25413388cd00e2 0xbec19a8da70522 0x2ae405088d70b2e))) (q (q (w 0x207c4758041001a 0x65c00b80350312 0x6643e9400d8012 0x340c480178fe2) (w 0x2c00b400d8016 0xf42005c00d060a 0x5d40b081870442 0x142c04b85ff0782)) (q (w 0x10c4579825f0022 0x18d4007800b032e 0x24177800d060a 0x68400683050f5e) (w 0x3418288c1005a 0x312004c02d0346 0x153c40b400b88ea 0xb609780ce801b)))) (q (q (q (w 0xdaa01ac4790e25 0x11d40e9404186ca 0x961b2802480e3 0x3ba03dc56f0451) (w 0x13b411740138026 0x2662fb8b0e8113 0xc9a034c1a100d1 0x6a402e40a18842)) (q (w 0x2ee0e7813280bb 0x322062c1a30bbd 0xc4c0f840c98a9e 0x7c2077c5f501b7) (w 0x15a40f840fd8576 0x5ce2ad81f08267 0x7c20bac56703e1 0xc240f8417b8ac2))) (q (q (w 0x61e15c81f08303 0x7c2043c08703e1 0x2040f8408d811a 0x1e603c81f08103) (w 0x7c20e2c1e503e1 0xc040f841c7860e 0x79610481f083a7 0x7c2104c20b03e1)) (q (w 0x78c0f8420b841e 0x79e0f381f083c7 0x7c2042c08503e1 0x7dc0f8420d841a) (w 0x83e12181f083ef 0xc520f8c23f03e1 0x15b402b4211843e 0x85e105854880af)))))) (q (q (q (q (q (w 0xb5a10dc48b16ad 0x87e06e8145003a 0x1fc400b80d90ea9 0xbb46fc42218fa6) (w 0x3fc0bf834b0306 0x7a4178838881ff 0xf400e80c082ff 0x3844ca82db0292)) (q (w 0x2374195831b04ea 0x28bc33e86d3103e 0xa4469403d897a 0xe7c5c440c191ba) (w 0x11d4096815918de 0x2320acc1c7011a 0x60e0ab81550422 0xac55589a31241))) (q (q (w 0x1ff20f4c8e9087a 0xe146f74229939e 0x138444b422f83ce 0x90e03a836c847f) (w 0x56c0ab8b0304a1 0xdb2128caa9025a 0x2ea08fc129023e 0x1c745b281bd066e)) (q (w 0x1abc4838a5905d2 0x2ee0fc82c50d52 0x152094c29d03e1 0x2cec52a40558ee2) (w 0x2f9a0dec923171e 0x1d46d041f1820e 0x90212fc15702b6 0x49410ec245043a)))) (q (q (q (w 0x1c560802f006e 0x23406d80290892 0x86a017c48b0266 0x176410685db163e) (w 0x122c099808d0052 0x2342ed821a806f 0x87402d85d90266 0x36c0148241006e)) (q (w 0x62201bc133011a 0x16c107826103de 0xa45ab8d85074e 0x122c099808d01b6) (w 0xbc2ec85db006e 0x1dc4015402f8892 0x176c0c488b91132 0x92a017c02f0bb2))) (q (q (w 0x71c54940378b2e 0x11441fb844e80b7 0x82c0b9854883df 0xbe01788c082e7) (w 0x48622485db0241 0x43c1c8863d11bd 0x19c0e786fc841f 0x154c0fc811280cf)) (q (w 0x86e0e680b88227 0x1d603a808106d9 0x22a210ec4f31a7d 0x2a41e6402f805e) (w 0x7cc02580108153 0x2c4b781270306 0x14aa025c475001e 0x6a410e41f3856e))))) (q (w 0x974008421d8272 0x8ba0d6c1ad0476 0xbf422c422f82ea 0x3c26f81ab0316) (w 0x23b88da 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1720444883556614195),(2,123709555335328),(4,12281348129),(5,14430101657),(6,1612345298226176079),(7,163),(8,14631420108),(9,77077212075463598836686900),(10,15101255893),(11,136349912072225),(13,4783680003882639405619235282971340653503627282),(16,693328631907169929454030012421),(18,32039855012066195602448405),(20,2040039),(21,8322211925),(22,100615851245715),(23,123159664861280),(24,68010047175509187411091508),(25,9187491927349770231832),(26,1153045213960839328),(27,93394205601233060422672450),(30,8782909831001425818251027334561817),(32,32039855012066195602448388),(33,67102135271651103778979985),(35,6936846558568276579038940627583052),(36,262464748901864310168371920935),(37,631424381369279742006141329461),(38,4686035991408583024665),(39,6510272597),(40,8191210140627507470471),(42,2535563674878353783833531370438681),(43,519972560685230348484112524615078029770796),(44,112710479126663),(45,140200014716968),(46,631416521395984781813470076980),(49,2576128494085509550728836196671513),(51,31434026881047495534870533),(52,22541666271249),(53,563006585048571949),(54,571987392802848788),(55,972878684850626695),(56,64987105338097116107686033),(58,84122438541352),(59,65287897924442826694885522),(60,9195020328),(61,33551454981412405790564396),(62,139104865165463),(64,84121834528808),(66,9195003944),(67,84122371432488),(68,9408875425915441774749),(69,1148541614333034644),(70,10268778536),(71,314468810239340540288091627545),(73,8707822583874506072197),(76,1720550988039823407),(79,1216014784571498502),(80,6510329873),(82,8560329705424642769032),(83,4686035978764199305236),(84,32039854985043497655418929),(85,8781650092566125265071),(87,15101280465),(88,15385147564608570695733),(91,14362550358),(92,767554863178799545422083964932),(93,93393430738892324237385769),(95,520008286304297976298655523392325186895948),(96,876646),(98,3578947599866506952724),(99,127008694296791),(100,55617339886213691215765605),(101,74961702850825617472168085),(102,572025879065829438),(103,86321730322579),(106,17614360242809067532637432951517421589),(109,136901614051368),(111,65288783381671362859958324),(113,16711123040),(115,17114800353),(117,84122639949876),(118,4685968447862754172966),(119,9445854489604351270952),(120,117108525670534),(122,86321931657268),(124,84122639835188),(125,14295441541),(126,97318390079528),(127,77076068386338228367564852),(128,3800484172986658922518),(129,117108525670452),(130,4685896367175616430100),(137,572013781216305193),(139,123709958062225),(140,93694924242954495960981525),(141,25994340335139282386731012),(143,100615582834820),(144,1139547609955565655),(148,8560036937908456136744),(149,122060220342407),(152,4612172436325879939089),(153,16712015912),(155,972878685320454279),(157,136904633712742),(159,495452590638014509),(165,13134545706772720951337),(166,123709957546129),(167,257522661221262924919569956886),(168,28412966863738020437499911),(172,9150553435095673544744),(174,479164098140097501676431540513022643798041),(177,10268893316),(179,122060488810643),(180,140204444491933),(183,14227914836),(184,1013431976580546720),(185,1040457421293019176),(186,15638241320),(187,1022608598670481767612419940439),(188,7969822190145161584772),(189,15638257704),(190,140204712927447),(191,77076658781230528057090100),(192,136901614297128),(193,614083548195143309218762883125),(194,138552828133500),(195,97318524297256),(196,2039860),(197,15101288605),(198,122060220833949),(201,5172628536712087313179506906374276),(205,3578916077418162888726),(214,77076548127784934516637841),(216,15237479035876695269455),(217,32439284269078),(219,22541666254865),(220,119860794851473),(221,1013431976445870237),(222,1022603762376758858507292041278),(223,15503909017),(224,4686022490508392906822),(225,548888),(226,90718635196456),(227,101717107744808),(233,101717106917416),(235,16644751484),(236,138555176222820),(238,1148541614467260563),(239,136353803935773),(240,262474421489161483201370275844),(241,125905692565544),(242,100617059360808),(243,125905155432488),(244,1148554254689992789),(245,8707908163811694452869),(246,1878069771338424340),(247,1540278906820091926),(248,1396198906136027186),(249,1657385142991986705),(251,136901613223976),(256,10846928735012546469894),(257,140203236384913),(258,123709689618592),(259,5839167517),(260,127005338427432),(261,127005875298344),(262,100616522227752),(263,31133049957863237821300743),(264,1116994424627699753),(265,32040223973969267557703684),(266,9408979024647776108568),(267,1044962120432017448),(268,1153045214296473815),(269,6287809450948010921296975135686660),(270,9408875423715948732561),(271,93097618525725993520513029),(272,9150287705668382531606),(273,881444743768972747298807537673),(274,21103725760616665144933849972462657568),(275,80274080735366),(276,122105418738548292989485076),(277,671091873372512288),(278,1010265462141159845005101645856),(279,9298190418837270208552),(280,1013431976446263441),(281,11843381705806361255968),(282,21475074065),(283,1035944470917201949),(284,8412417927876459175964),(285,140202833797277),(286,972894631258988697),(287,1013432525932642388),(289,689131016531509288),(290,8560118009300698333224),(291,762601289780520574314646487046),(292,1806001728584532012),(293,93394205601235259647254594),(294,175924612145177),(295,15101255825),(296,534855083523314630902953484438),(297,102266259734690),(299,262464748901864311817639362599),(300,123709353992340),(303,4543794596931436826768734006542376),(305,63140865403073974915611321311773081646),(306,38387896273773801046147134),(308,1819630179841818656),(309,1135023666544517174),(311,116558702551137),(312,32040297783463560532779014),(313,37782953658532082238308398),(315,262472306053458114634186285122),(317,138552693456993),(318,572025879065829470),(320,100615448477828),(321,63473212974266446591045718230008610878),(322,139104865796201),(324,8486457093106046279701),(325,3136185210800812793878),(327,1535796199658266644),(328,1876020),(329,4685909890619016650777),(330,936861435589394541),(331,20771337624599242956818162931229638700),(332,16040902799),(333,25388807397082652425232390),(336,33551491928950896100589612),(337,11843201538727830822919),(338,3210116305033915244569),(341,33249260523574189116170278),(346,1744948),(350,97318457409577),(351,8302034751047588880529),(352,170158797820741757707687475583432677031944),(353,15237402456538739040278),(357,1121512867729408024),(358,1139547610023682263),(359,9298226454232768348213),(364,4612149944717901332500),(367,46691668915620048241965111133295812628),(368,136354543165644),(369,846777896022474804),(375,2072628),(377,257522056684557133011378012180),(378,218259904036963),(379,855785096552431751),(385,101717107744820),(390,101715093651496),(396,1116994424628510761),(398,1026937271662444573),(399,851275997957562420),(400,138555176222816),(401,8707894641468544098449),(402,9187487423749807317033),(405,1139514621251829917),(407,7969822190145161437236),(408,21475041297),(409,138551150108725),(416,140752589545625),(417,65289927187891973176582196),(418,38085074311363111413989420),(419,140752589668497),(420,65289632094028340084744325),(421,140200551743650),(425,1008923978503266390),(426,572025875844210708),(427,1144051210187161700),(430,123709353599109),(438,9798992004),(439,1148554809278398621),(441,140203236532439),(442,311992929976338370548002816066),(448,8264825944947502260245),(451,1148541614333493405),(452,9408623198495906701364),(455,140204377104438),(457,314474552710833742515486244940),(465,104465886814260),(466,9297843628468399939605),(470,122060220710935),(472,1819512527802261548),(473,792320012448562785433919438880),(475,16711950460),(476,1148557009844887648),(480,86321663098932),(484,7637672708777528328325),(486,15053020595190753755202),(487,1540284404982276118),(493,126038486647588836002406441),(494,486445939729760288),(496,1148545463831945391),(498,8412417914134711410709),(500,1044953874564694152),(501,122406174453910658544091140),(504,8302007728896579109000),(509,138555176960124),(512,33249445004549917436936224),(513,136903559970902),(514,1491011),(517,58488567378209362856227501089109360644),(518,27917623328),(532,4685927890723740713001),(540,122105418738546643319390230),(549,3800484172986658922516),(554,1657385142991847465),(564,1121515609998917656),(577,1878056573507805204),(582,1657384043480358929),(583,28412966863738020437475350),(588,1878069771070382116),(589,136904230830164),(607,307041169597786374370585231388),(614,1657393389731881001),(618,311992929939422362203222278210),(620,32040297747438610395078681),(622,16711123028),(625,2576175538225186075801867820318764),(629,136904230862944),(632,136899399024664),(646,140204444491991),(653,13577375654783446548521),(654,1121520014555553928),(665,2072663),(666,33249297399070480161701920),(671,127005875118215),(675,169328750534676),(698,572025879065829424),(699,140752589594769),(708,37480722248663321169739820),(709,1139536613564719249),(721,140204377366732),(723,101167352086678),(766,1387137825644060713),(768,2576140874392338483305826174320684),(775,136349710696585),(779,7748194942240954539450896461873196),(781,572025878931234857),(784,571987392802955284),(787,1148554809278398679),(799,26297272838392927807021076),(800,1769950938648330244),(801,1787965337157812228),(802,139654687866980),(803,126033542186047456325828627),(804,1823994134176776196),(805,1842008532686258180),(810,8818516559115780128904),(811,27917795360),(813,4685909891718528278550),(817,3350799),(818,3481873),(819,3547409),(820,1769972931565568044),(823,2629943),(827,3449113),(829,3514649),(830,3547417),(833,25388475337673277540712452),(834,1144041864204501158),(836,3252519),(841,3449129),(843,3547433),(846,311992929976338370547801489474),(847,1819512527466643500),(848,1842030525603495980),(850,14942340130748496445506),(851,139104864772137),(860,3137847),(863,3547447),(864,140204444491936),(866,279240770760917012),(873,3547457),(874,9298280511169976664088),(876,3252549),(877,7674566190327542120583),(881,3318087),(882,11437373169107428777991),(884,16980574308),(885,74961001721437225607209108),(886,14610298737421724516418),(888,1544801748974714930),(890,7895909108658213396501),(893,3210116313280386867225),(898,9408875427564239454361),(903,140203706269879),(917,3514721),(921,175928370339857),(924,3416421),(926,3481957),(931,1603350193733673028),(938,2029380556482165260308),(941,33249445004553216239992870),(942,3481969),(945,169334790348853),(946,31435797858557162812678176),(948,6247244621162274576897001472032774),(949,136354073264332),(951,8707800064226497896593),(952,68726255165481),(953,123709555400887),(954,4686035996358532849689),(955,136348636086288),(957,3121473),(963,31435871731111196889497625),(964,124825649627337670323806215),(971,3209981195944173182996),(988,14647097636781151133702),(992,465527215438950560121555613528082893783062),(1000,1657384043480211504),(1004,67103315912816914985099409),(1019,15053020599039514230850),(1021,8191340761509778399374),(1022,1819630178432114720),(1024,3837107434709196111889),(1025,238718271262851104),(1026,32644797613767974040444964),(1028,633901773380108960964669579414),(1031,572025879065829446),(1032,279253417023766550),(1033,126034501659974902866935813),(1040,124825465155388385798840342),(1041,563006585048571940),(1047,6493974569610130817105),(1084,1878047778421514260),(1086,2150190453584585897409895756611588),(1088,175928370511889),(1098,15053020599039849799746),(1112,9150521906049991196817),(1119,38387896242240905932324934),(1125,30528955852337957577236509),(1130,572025878931234864),(1137,794795892453346561441669709856),(1139,25703202864),(1146,1540282755446382614),(1147,4612235518061979672614),(1148,309517049491862665987245850668),(1149,7674638264415596716168),(1150,33249445004552116728627268),(1151,28412966809682178847457288),(1153,1387155418165714969),(1154,3383639),(1155,3383607),(1157,125732122554547016065908743),(1158,3416445),(1159,1720444883556851799),(1160,131401304367238),(1164,15089733919008555704326),(1165,572025879065509936),(1168,140202229817497),(1169,3383679),(1172,954847243776589908),(1173,10330559503190271901704),(1174,136349911851093),(1178,12618036868861837647879),(1183,14563876948),(1184,14563311640),(1185,14563876960),(1186,14563409944),(1187,1540282755445891091),(1188,1013431976445845649),(1190,255044968012293734397450125334),(1193,9408961001457536663736),(1195,175938504622142),(1199,140200082071702),(1205,118207768854673),(1207,140202229817479),(1209,7181353014),(1214,122060287959223),(1216,945882303675396962261567692846),(1218,4058770141607283441705),(1219,2072660),(1220,262470492037476332793191841836),(1223,3449175),(1224,118210252177591),(1226,10330559516384881221654),(1227,3416373),(1229,1955580069388444942356),(1230,1072182113098154825430533054484),(1234,2535563667321644799294094920695812),(1235,257522057164249056065618214932),(1238,140754468438125),(1239,8301994186211859808392),(1241,3383655),(1243,38387453524886736060530736),(1244,7822248250199667359828),(1245,1121512867729973332),(1248,2072676),(1250,28317776302989068642130713966038496449290116964356),(1256,972861642219094161),(1257,21475172384),(1258,3121463),(1259,2287643989510319243286),(1263,571987392601571360),(1269,202317321011248),(1271,169328482099236),(1274,3837386685925652897799),(1276,1441221703438303264),(1279,62871706505693199774892168),(1281,3514711),(1282,7969961814928219381896),(1285,309517049934625056153189933081),(1286,1396185707164639270),(1290,279252317310812180),(1291,123315045764145495258267714),(1296,216190375977730068),(1297,208915598884909),(1299,120411020517526),(1301,9408839379524223475862),(1302,15237573608719084118071),(1303,3547445),(1304,15385147566807795408964),(1307,17114554525),(1309,1333121018595975206),(1310,10330415389651463372805),(1311,15384967400829044949012),(1315,9187433380553473564713),(1318,8191210140627708854419),(1325,257506036793989633953746812936),(1327,140203706245310),(1333,127008492937366),(1334,117110270566547),(1336,1459212463857246217),(1339,216190375977730056),(1340,136903425556564),(1343,7969822190145430036613),(1344,113260906021007),(1347,38388006945228844958466096),(1348,175926021455889),(1349,127558852468871),(1356,14093884498192760496183),(1357,208915598884965),(1360,572025879065829414),(1361,4649056922773817311281),(1364,7969822190145161576581),(1365,139104865665236),(1366,127005942538415),(1369,1035944471051493460),(1373,16644743268),(1380,1117018060302491689),(1384,1071978770998018193),(1385,572025879065452597),(1386,1720444885033402430),(1389,9445881505701738938530),(1391,14698602653),(1393,1396163717401862163),(1394,1396149973036507155),(1395,136354743525417),(1397,1013431975908941852),(1399,140202229817551),(1400,136354408882380),(1402,108208011408953200889102437),(1403,927853683961716870),(1406,1441221703438114833),(1407,1153045214363582624),(1411,208915733127269),(1414,136353871487108),(1419,140754602934455),(1426,1135029716073300092),(1427,13134568226422474448964),(1433,89464348029139843910148101),(1434,127008023158934),(1443,122408425186410819356295234),(1444,1004420928631717972),(1445,140202162454711),(1449,1044953874564259973),(1456,1720444885033402462),(1458,1396172513025081391),(1459,13208337187768711651407),(1461,175924880547857),(1470,1035950524204638342),(1473,1914090321751965744),(1474,15101255833),(1475,1044961020786016365),(1480,7969822190145161560199),(1481,140203236507823),(1496,169328482099220),(1497,11437553330685045284889),(1498,1261061223655587860),(1507,118761551274117),(1509,140203303690447),(1516,4501446951832146821140),(1520,279253416822439958),(1521,67964043233924354043150126101660057604),(1523,1396185707164614678),(1525,1720444884832075831),(1527,14130701413602044952646),(1534,15101255815),(1535,1013431976446238880),(1539,1153061706366836926),(1543,68010047175511386971357332),(1544,21475344425),(1547,140200082071718),(1555,122060287959187),(1562,15237433991081979469849),(1563,123709555400851),(1580,2576128491667288936085707345477676),(1587,1387155418434150425),(1589,140204712927415),(1590,3136225744847934586905),(1591,1116979029519540358),(1596,8412404431376664789092),(1597,19948751844240868136501252),(1601,28412966877248818111520788),(1604,14906410421715883860000),(1605,11363649242107862130708),(1607,954848886466486293),(1610,119687567288493311217205314),(1611,9408911456361258516642),(1615,7969822190145161552008),(1618,4686036001307274756144),(1628,8302007711856162185352),(1636,846764701413228677),(1641,15089828501747556081668),(1646,208915598770235),(1649,1720444885033345118),(1651,1657385142991847469),(1652,175928370511897),(1654,1153045214564450449),(1657,1819524075560099884),(1660,13208422760010325221414),(1666,1657381843852976176),(1669,8296352310013454361379438493581316),(1677,1468229559991721990),(1681,247614304797877565876598923268),(1688,136349710737540),(1689,25502392427),(1691,1387164214124453908),(1694,9408875427564709216406),(1695,9408875427564239454358),(1698,227056332455986),(1700,1387137825308483604),(1706,14610384314611207356482),(1740,3023169),(1745,169328347611155),(1758,1008906931979452512),(1759,15089819494548301324294),(1774,136351724003460),(1778,1015860),(1797,8438495061204280295303905735229444),(1798,3800466176182080241686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2206fc1b501bd 0xfa4008402f805e 0x47608e80748483 0x1e603c808506d9) (w 0x6a404a80fd0185 0x9761058c168187 0x9861ce817b042d 0x17042df829d105d)) (q (w 0x12e0d3804a84cf 0x25c216829504cd 0xdc42ca85a90022 0x99e5ff8010812f) (w 0x176276816500b9 0x1ee26687d100f5 0x17f2136c35110e5 0x4940d6427f858a))) (q (q (w 0x91e54d8246835b 0x2022122c1e30489 0xb1c50a4287801e 0x23b41368990852b) (w 0xa7e0c0826d90e6 0x85a154c59d0801 0x98469e4217873a 0xd4409c84f30352)) (q (w 0x22046cc81f284c3 0x165413087af0573 0x175c47584f30e1e 0x1846d1811a8577) (w 0x199c0a489950042 0x13541ff867d145e 0x10840f985350ec2 0x18ac3d78595056e)))) (q (q (q (w 0xb944b984f304c2 0x175c475888b0892 0xaec19a81a301c2 0x5643e984ab093e) (w 0x2e0c36740218bae 0x132c27c83b30152 0x165c14388d68237 0x1d742e385c50af2)) (q (w 0x13e41d980a90d9e 0x18e409c81050996 0x13dc14a85d71116 0xb944b984ab093e) (w 0x384010860d0892 0x15e415441f38346 0xf4134860b0d4a 0x68c27f872f0da6))) (q (q (w 0x162c466403d9116 0x1f644cb8af11a6e 0x1ebc13482550d96 0x105c21086a51312) (w 0x222c22482e512e6 0x2a44714261801e 0x98401e84cb0766 0xcfc2eb888b0c72)) (q (w 0x127c27b81f30672 0x112417289730956 0x68c07080210c1a 0x175c0ac87d28043) (w 0x69c50240218042 0x7ce2eb887082b3 0x9a616281a318d9 0x7c00e82f30b11))))) (q (q (q (q (w 0x192467385bf0292 0x424086875d0cf6 0xa2c11486af0d62 0x68c07082c51206) (w 0x8a2084c3370676 0x165408484170d4a 0x9a419a84f30c56 0x68c2eb88eb11ba)) (q (w 0x12ac24f860301c2 0x4260f982c5080a 0x175c475804b0fa5 0x412025c0210212) (w 0x12ac24f82950236 0x46e01382128213 0x5262eb829310e1 0x36c0f9c08702b1))) (q (q (w 0x424265860084d3 0x127c3108295020a 0x1eba084c33d0956 0x277a143c2b912d6) (w 0x1fdc3258be1008a 0x35c07282870b3a 0xb1446e810901a2 0x1646374045867a)) (q (w 0x2b7c005896b0ed6 0x1f4c02281a50f5e 0x12c0a485d710e2 0x462010c021080a) (w 0x11619e835b0cde 0x21e416d8d370235 0x262432b804b932e 0x42614a84ab093e)))) (q (q (q (w 0xa2a022c04500d9 0x235c1ce82c5075a 0x13cc3e989c10a9e 0xa1208cc60303d2) (w 0x21c4279813914d6 0x235a08cc0210232 0x46e374854f042e 0x1d7419589ad0b85)) (q (w 0x2a436782750b3e 0x132c27c83b30212 0x12ac24f8105052a 0x46c4384109801e) (w 0x112408c88eb008a 0x902022c0210a9a 0x1c423a8adf0016 0x1ddc3d787d300fa))) (q (q (w 0x153402281a50346 0x261c2eb800f0042 0x8606d81588017 0x1e8c3e2846904d1) (w 0x11622481a50346 0x1c646b854f1575 0x2c3f884af130d 0x9f446b400b8bae)) (q (w 0x13042798b3511d6 0x2f1c466818d161a 0x228c3f885e508ce 0x2c47484ad096a) (w 0x4660c08b4a80fb 0xcdc15780231389 0xd845b289ef1762 0x1b4c35f8a2f19d2)))))) (q (q (q (q (q (w 0x1d8c01c4023858a 0x200c36581c9132e 0xdfc3d182b70662 0xe61628b530136) (w 0x26e51b8aef0021 0x843e240398072 0x309c1b680850072 0x2d244b7811904d6)) (q (w 0x4cc13d8045114e 0x862ed84ad08e6 0x18dc43181810be9 0x11cc010860d15a6) (w 0x13dc256816f0266 0x86005807d0bb6 0xb1414583eb0451 0xa7c439403981c2))) (q (q (w 0xa2c0868038808b 0x309c1b68019058a 0x23844478b2512de 0x229402288ed08e6) (w 0x2340ac40398bb6 0x9ec01c86d50faa 0x1f5201cc4730bb6 0x68c3d886d503e6)) (q (w 0x9aa022c473034a 0x17d43ea81810526 0xe4306863701de 0x22940998473008a) (w 0x13dc2ed827b0042 0x2b22005c07d0016 0x291a010c8a30bca 0x2c25680210bb6)))) (q (q (q (w 0xe62f088e88043 0x98443840458042 0xa4c01e8339067e 0x13dc4758639020a) (w 0x68c01088e911ba 0x1fc407084ab093e 0xf602288a3095e 0x25a03ec4c109e6)) (q (w 0x1d743158adf0352 0x19d433c8335147e 0x2654062805f0f5e 0x7440838a5b1002) (w 0x68c01e89c108c6 0xe7425787f101c2 0x8447480451146 0x1f400582b311ae))) (q (q (w 0x4243088224807b 0x237427b88eb0c72 0x12bc3f884ab1116 0x19f44ca409789f2) (w 0x34142318761020e 0xf404b860d09aa 0x222c46e844900fa 0x384255849f0346)) (q (w 0x23a402288a3073a 0x2c15988d70042 0x2c01088e90d4e 0x21c410e87ae807b) (w 0x3840e8844b1002 0x1fc44e085530a5e 0x23ac01088e9095e 0x11401e88a300c6))))) (q (q (q (q (w 0xf646e888b0016 0x116010898711d1 0x235c01e81bf0fa5 0x154c159876480c7) (w 0x1dc016818280fb 0x1fc406881a7024e 0x1f4c23a8045095e 0x2bd422f402d807a)) (q (w 0x23ac37484830e8a 0x11d401681e9024e 0x84474800b0aa6 0x18c022803d0fa6) (w 0x11dc1858250805b 0xa4010813a807b 0x21f41554045805a 0x165c1598429027e))) (q (q (w 0xb401084dc80c7 0x49c6138076812f 0x11dc0688b25034e 0x31403181d8818b) (w 0x39406b88e1074a 0x1712031c0e10386 0x1ee427e86ed0b32 0x28ec4f581fb00fa)) (q (w 0x1d0439c86970eb2 0x110c255849f0296 0x154c15980e10386 0xf6096803c80fb) (w 0xf92031c5d700c5 0x18e031807d0bb2 0x154c400821d0f61 0x112c43988ed03a2)))) (q (q (q (w 0x1f54185826c80fb 0x112c014887300fa 0x175c0ec85d700c6 0x248c4c08c8a80fb) (w 0x11543b08757145e 0xacc5a38895136e 0xda41b289a6818b 0x1a8433486c3018a)) (q (w 0x4fc15581f50d3e 0x154c0e885110852 0x25cc0ec82b30b2e 0x12ac03184490226) (w 0x18e03e85d7093e 0x10f403185d704f5 0xb4010800b012e 0x289c0b8400b808a))) (q (q (w 0x8fc0d580218272 0x11bc2248ad310c6 0xb431388a6805b 0x176c0b7889908de) (w 0xb600585d70642 0xc82022c9211189 0x3242754063864a 0x2b4c43381810272)) (q (w 0x1f601488bb0642 0x309c1b68b530135 0x1e9c099847312de 0x2ec44cb86cb0662) (w 0x2314279811910ce 0x18c3e4838100fa 0x18e005802d0bae 0xcf450686b90505))))))) (q (q (q (q (q (q (w 0x7e4022887f117a 0x11240d3803d10ce 0xf623b80291176 0x36c0d3812704bd) (w 0x12940318477007a 0x2c2eb8321096e 0x13840dd402d805a 0xdb201ec1ab08de)) (q (w 0xf40164045993e 0x218c11f897c805b 0x112428688a700da 0x1f14647819908de) (w 0xf62ed88990fca 0x18e3f484bb01c5 0xb34319846f0431 0x1f7a03ec0630642))) (q (q (w 0x12ec237804d0ee6 0x1f425d87b50fea 0x2c01e80630a1a 0x2b4c453403d805a) (w 0x176c0b789bb10c6 0x126c28685d70642 0x12ec01987ea809b 0x18c2ec85d70642)) (q (w 0xb401e813d009a 0x54451402d8016 0x62c0d58204807b 0x2c01688c1009b) (w 0x23a425d803c80c7 0x1b44be8870807b 0x1fc43e980d9002e 0x2c460806309c2)))) (q (q (q (w 0x2c460846d005a 0x5f401e406d805a 0x2c460806d11d6 0x2e1401680630fe2) (w 0x2e005802d1182 0x138a016c59704c9 0x214117403d8b3e 0x1b6007825280c7)) (q (w 0x2b6a03ec00f063d 0x3c64b4085801e 0x26e0078388812f 0xd2a021c00f0085) (w 0x3c0bf40c5801e 0x38e00780fe8193 0x42007c00f00b9 0x5d4122405d8316))) (q (q (w 0x55c074807481ff 0xd440d640e982b6 0x4264dd8862820b 0x2b4c05382890f99) (w 0xcc27840a7867a 0x227425688d8821b 0x1e2410085388227 0x1a2413187791366)) (q (w 0x133c45f41198dda 0xf7c47e411b871a 0x133c0e0412d87c6 0x4b209cc5f7071a) (w 0x14cc474412d87ce 0x52600581d68277 0x1444487812d0231 0x222c46b80710b2e))))) (q (q (q (q (w 0x17dc00588b311ba 0x2c1c3bc89230af6 0x15dc460411991d6 0x4640bd820b02ee) (w 0x2ecc04c87af10e2 0x1b4c35f89230662 0x1dc458387850ef2 0x22cc47585e5119a)) (q (w 0x75470540998016 0xb2448d8cf30096 0x319c16a82db0152 0x1a9421a80e1006e) (w 0x1304023404b879a 0x7b43d7870d068e 0x10d407088dd0262 0x12b4460800b1166))) (q (q (w 0x15a08cc7d31146 0x2f6416380a911ce 0x15ec2c182f519e6 0x3554352804b0232) (w 0x38421a84b7094a 0x237444580991146 0x23ac30186350bee 0x5243e9800b1166)) (q (w 0x11340138d2280af 0x10d447a887905b6 0x23342f288a301c2 0x1e34486898f1536) (w 0x133c1258b610f16 0x17dc02b83c70b3a 0x1f4c46e888b0292 0x15e00588b311d6)))) (q (q (q (w 0xfb204cc0270081 0x1d1a04ec09d0b1a 0x19d439c88130082 0x98a054c57b0286) (w 0x166c15087810bf6 0x15ec59388fd0e7a 0x19d451e41198a22 0x940208a711026)) (q (w 0x1062bd806b0232 0x2c9a054ce0d0151 0x34c012801b0e7e 0x2a6706857b0152) (w 0x2e4c4c482550109 0x1dba042c4c1098e 0x1dac167842d06f6 0x2843d782030352))) (q (q (w 0x237444584b1010a 0x13dc31d800b1166 0xcec0688a3711d2 0x6cc25087551146) (w 0x23a425688110442 0x4440d180570a66 0x2c45987d310e2 0x12340698c7a810b)) (q (w 0x1d645da821f028e 0x1d0439c867d145e 0x68c1f383e3164e 0xf3a080c101058a) (w 0x12fc24a84930de2 0x27d401582c50202 0x2334088819b0a22 0x23a455580710bca)))))) (q (q (q (q (q (w 0x235c70688dd1116 0x68c4388111010a 0x40600588b30fa6 0x34c0388be30459) (w 0x1c54397874d01ba 0x12b401187551146 0x44404288d70202 0x22cc46e888b10e2)) (q (w 0x2163e981a30016 0x24a080c4c1162d 0x1dac1b682cf085a 0x29b4101853f0352) (w 0x1ebc29f80f1146e 0x12d43f881010142 0x13dc31d808500ae 0x14cc47484ad1146))) (q (q (w 0x24e46b800b1166 0x2a2078c2df0285 0x237444581010962 0x68c00588b30942) (w 0x6c425880248153 0x1c943918a3103da 0x76c0548cd3045a 0x15ec411863b0942)) (q (w 0x179446680390c06 0x2374445843d00e2 0x68c00588b309ee 0x13c45140258a5e) (w 0x214049802500e3 0x15c3e9800b1166 0x28dc0578386804b 0x21c43e981110442)))) (q (q (q (w 0x230402b800b1166 0x941dc4085804a 0x2a8a042c057010a 0x266c3628a21058e) (w 0x4c408b87ae8127 0x11e446680d10af6 0x1f4c27385e50116 0x23a401288c100ae)) (q (w 0x139c1184085810a 0x4441c781908153 0x1a7447a4101820e 0x1bec354838d120a) (w 0xa6438741179206 0x64c03f8091017a 0x68404487af015e 0x45c438809306a2))) (q (q (w 0x183446e888b11ae 0x139c25284b701c2 0xac25d87f10356 0x1fe460800b1166) (w 0x51400f81ef0425 0x7b422286750e1a 0x12dc21a80e1051e 0x377200fc02b094a)) (q (w 0xeac021852d03ce 0x1ebc0b987770186 0x7ac15e40918ab2 0x59c6ee88b1070a) (w 0xc8c57b876b0322 0xf8400f85790122 0x12ec3f888cd0ab2 0x1ebc29f820306a2))))) (q (q (q (q (w 0xac07080930342 0x14bc26c88710c1a 0x7e00588b311ba 0xe2c2e1837508a5) (w 0xdc445883bf053a 0x1c343ac8595025e 0x7b404b8043088a 0x5ec3bb80c3051e)) (q (w 0x252400f87710af6 0x24c0d087af0862 0x1fc29784d910e2 0x38430688dd1116) (w 0x139c25284b7086a 0xac25d87f10356 0x7e460800b1166 0x41c0888d3f10e1))) (q (q (w 0x1dac1c2809c80ff 0x2a2c5e5806d06da 0x10a036c55907c2 0x1e409887af0186) (w 0x1b446687710af6 0x5840b280af00fe 0x4440808a2b10e2 0x139c0d5801f020e)) (q (w 0x38401288c100ae 0xac3e984bb0fe2 0x2c45980851146 0x960d180f0803f) (w 0x191c0b6849702bd 0x1a7c33f86490876 0x7e40a740438492 0x1d40a94057858a)))) (q (q (q (w 0x15241d0891080db 0x15645e58a810a8a 0xb4c08a829a80eb 0x13c517865b1762) (w 0x52454c84b50f26 0x23ac00f813d058a 0x1b203fc00b1166 0x71c09281a714da)) (q (w 0x12d401c406d81ee 0x13c451806d0fe2 0x21c400f800b1166 0x1544023406d80fe) (w 0x12cc251890507b6 0x1b2436582330ba6 0x132415887331196 0x8ac4e84047833e))) (q (q (w 0x179446680470f5e 0x67c25788a3127e 0x2c45988eb11ba 0x21c400f812500da) (w 0x183c0aa404780fe 0x228c49f8a6d01ee 0x13c036c1a7024a 0x2c45980470fe2)) (q (w 0x11e03f8871003e 0x2ec44f7829b0871 0x241c4cb86e504fe 0xb1464486c90d96) (w 0x21600581de80ff 0xcd43148c070ca9 0x41c69888110706 0x60c31d85a30ed6)))))))) (q (q (q (q (q (q (q (w 0x178411e81a7146e 0x23404287f101ee 0x1204438804709ee 0x1dc401c4085803e) (w 0x179446680850073 0x34c41c18348810b 0x8f451b81830ed6 0x67c3d787f101ee)) (q (w 0x12040428197034a 0x22ca042c047003e 0x214451800b009e 0xe400f804700b6) (w 0x22cc03885e5119a 0xd43b540398016 0x121c0d78aff0682 0xd44c38634806b))) (q (q (w 0xe4460801f087a 0xd410388a2806b 0xd63f8800b1166 0x8d406881ed0d95) (w 0x53469887af0306 0x15ec24381af01f6 0xe446085e5119a 0x85447484e7003e)) (q (w 0xd446087f1035e 0x11e00f813d0072 0x11c027c4bb1145 0x6bc01a821511d2) (w 0x230400f813d0fe2 0x34c44d740478072 0x230400f88a306ba 0x3cc031405b8072)))) (q (q (q (w 0xd640f1812880e3 0x63c19a80c500a6 0x23ac27380cb0322 0x2ec44cb86cb06aa) (w 0x34c40c180d118de 0x121c0da817500e2 0xac00080391182 0x11c00f808d00b6)) (q (w 0x14e00588b310e2 0x6444a4833512ad 0x23ac36584e70196 0x60c068835503da) (w 0x7c24381b510e2 0x2f9a038c0391182 0x1f02042cb0713aa 0x1c3425b8091894a))) (q (q (w 0x24e015843503da 0x1af425b8a030121 0x2b2048c02b086a 0x2bdc3fd8cc90666) (w 0x2ffc00289490ed6 0x230400f8487036a 0x24417583350072 0x48c00088dd1116)) (q (w 0x21447584e71a62 0x23342bd8071020e 0x23402d802b00a6 0x2c4598047003e) (w 0xe44608871058a 0x121c0468cb8808f 0x230400f8047038e 0x15e40f640478072))))) (q (q (q (q (w 0x31bc698818280a7 0x11c108813714fe 0xe446081b5090e 0x10ac170405b803e) (w 0x431a85090a1e 0x16c0da848700da 0x7c00588b3006a 0x13a000c0391182)) (q (w 0x23a43b888cd0bca 0x7c09e81af042a 0x11c00080391182 0x1d438240358fe2) (w 0x16c0928351032a 0x11c2738771119a 0xd40da81490002 0x11e00f80391182))) (q (q (w 0x139c02d82bf0209 0x23040008035090e 0x6023801f0072 0x2c00085d707f5) (w 0x122c09980ee803f 0xe625a801e806b 0x572023c5d70fe5 0x1b3436886770e56)) (q (w 0x11c000404f93a6 0x11c2ed826e808f 0xc8201cc0390002 0x400588a90242) (w 0x11c25d849a808f 0xe600080390fd2 0x9ca023c0b70f8d 0xedc000405b899e)))) (q (q (q (w 0xd5445b406d8072 0x2c05b86f510ca 0x21a456988d080e3 0x2162ed800080eb) (w 0xe400080e700e1 0xa94453407180da 0x81c431409795a6 0xa411b80e7012e)) (q (w 0xa42ec88c6812f 0x1d43188034813b 0xcc04e85d90f96 0x40428071012e) (w 0x225a038c06d0072 0x81c44e40758976 0x15d42a38256812f 0x4fc12588f7101e))) (q (q (w 0x2acc44f88771136 0x2b606c82070bee 0x234445388e500a9 0x66404b80ad1126) (w 0x434046851c812f 0xa40058075012e 0x18c42ec85db05ca 0x121409981810bea)) (q (w 0x1b401c80710002 0x1dc42ec831c80e3 0x4038806d010a 0x2b4c07387f480e3) (w 0x12a03ac0290fda 0x1fd409c84b7094a 0x17d43f586310066 0x60424281330bb2)))))) (q (q (q (q (q (w 0x2143f280750fbe 0xa43f6800b0fce 0x1b43f787e10002 0x8e201cc0710072) (w 0x1c403680390bb2 0x18cc01a40398002 0x1ff41518918806b 0x24d4205406d8f2e)) (q (w 0x1c5439780dd01a6 0x8e0d180230f2e 0xabc1a285fb048d 0xd8449a894704f2) (w 0x28bc486890519d2 0x1cbc39287230da6 0xf32011c0230346 0x1fa036c6a500da))) (q (q (w 0x1c60e184b10d4a 0x1d60a8829b091d 0x2a8419f83390091 0x1ae035880f019a) (w 0x22fa03fc1131175 0x12dc47c8c59071a 0x26e2046c5f7086a 0x1e5c43181810992)) (q (w 0x226a04bc001010a 0x3f400e80ff05b2 0x25c05087a318f6 0x17c43181810b4e) (w 0x1e5c083810b021e 0x21dc44f80250582 0x68c2588085095a 0x1b200ec001003e)))) (q (q (q (w 0x12c40888e0d0942 0xa044af40258346 0x226c2a7804080bf 0x190c01d805f00c6) (w 0x325427c88a70db2 0x68c25884c70992 0x7406980dd01a2 0x21dc01288630302)) (q (w 0xa4301807f113e 0x12b4042800b06a6 0x9600f84a10002 0x98a020c27d14f1) (w 0x16e42dd85bd19f2 0x1d2c01f8361054e 0x6c47f86d10f06 0x13fc6698919082e))) (q (q (w 0x940208023045a 0x68c25884a103c2 0x21dc00e80d301ba 0xa4301807f113e) (w 0x12b4042800b06a6 0x21dc0278001003e 0xd4c25681a3113e 0x6e005801f010a)) (q (w 0x4f40538111022d 0x257a00ec4a5096e 0xe145c340238302 0x41c6de809303ce) (w 0x4cc45e887f0046 0x12a011c8c50002 0x12dc21a85f70236 0x341e64025894a))))) (q (q (q (q (w 0x1d140ed810b1a16 0x2c441180930e1a 0x12dc21a857b0a9e 0xdf44ce400d894a) (w 0x341400887610eb2 0x251a01fc69d07de 0x84c32188790e1a 0x10625284b71aaa)) (q (w 0x10b438680530645 0xfbc1c68011089a 0x6a4044803f0082 0x6dc10780670f4e) (w 0x158c01182b30aa6 0x23141a8800d1172 0x129400e8867004a 0x22641c08435096e))) (q (q (w 0x1fc00d887f117a 0xa4005813d06a6 0x21430180390002 0x29fc494401b803e) (w 0x760d380db01d2 0x130c26384fb00e1 0x41c1c880568047 0x1e8c21d89d10d06)) (q (w 0x1f1401180a100ea 0x3440fc8553058a 0x2ec4f781cf1762 0x2504431801d113e) (w 0xa444e82cb0f8a 0x21401c816b0002 0x760058047003e 0x8e4af813500bd)))) (q (q (q (w 0x6c01784ad0039 0x22aa00dc01f0016 0x1b042ec819700aa 0x22bc43d801f116e) (w 0x21444b8029115a 0x400580b70f8e 0x9dc1c9401d8036 0x22ac25b84a5101e)) (q (w 0x22b444b801d0bb2 0xa4005887b115e 0x6c27b80850002 0x1ac44d401d803e) (w 0xa444e8ad30bb2 0x5a4453402f913e 0x1e2c05f402f805e 0x440f68bff0e1a))) (q (q (w 0x231c002818b0af6 0x121401485d90356 0x2324012403f8c1a 0x130445f827d06ce) (w 0x17640c580af0a0e 0x12142fb803f0356 0x129425b80e1086a 0xa41b788da807f)) (q (w 0x1aa46a281168083 0xb144818111080a 0x129425b843505ca 0x12c1b788748097) (w 0x1912027c4f70082 0x17d43188893001a 0x104070804f0302 0x6044a9400d89ee))))))) (q (q (q (q (q (q (w 0x12c006886d11ca 0x13dc017803f0082 0x5e2006c133090a 0x6d406d80e914fe) (w 0x1214006803309e2 0x21401c8001003a 0x1f12006c01f0036 0x2df41dd402f8212)) (q (w 0x136c008837d00b2 0x1eac019c4311292 0x158c0d581b7000a 0x2c44e88c701c2) (w 0x1dc404280390052 0x3400d8001090a 0x15e4191403f803e 0x130426d8a870022))) (q (q (w 0x10c40d580051292 0x12e441879f0083 0x9446480410f59 0x291c07081b70096) (w 0xe400e803f0aa6 0x343b882b3010a 0x6c0008485003e 0xd5c01987b2803b)) (q (w 0x6ac1b7800511a2 0x3840db84850052 0xe4005801d14f2 0x7c0068771010a) (w 0xba00ec01b0002 0x96014889d15a6 0x2fba017c7710139 0x316430b81cf03c2)))) (q (q (q (w 0x352416d85d10592 0x154c2fb803705aa 0x246c19c833f0b2e 0x26142c084a50566) (w 0x35242e887690722 0x246c19f859705aa 0x242a019c0370566 0x26940e58a23121a)) (q (w 0x70c25b811b011a 0xcfc2a984350bee 0x35c159891b0672 0x16c28d403781ca) (w 0x248c3ae8ce3121e 0xca01fc7790f02 0xce401f8d33006e 0x94017891b067e))) (q (q (w 0x1912012c1c30566 0x9427881b50d82 0x343b8801d008e 0x7c01c80010016) (w 0xbe2000c01b010a 0x30dc03c400b83ca 0x11b406380af014a 0x10b40dc400d82f6)) (q (w 0x760c388fa8037 0x17200fc4b1142d 0x6ac23c8259000a 0x96526836c800b) (w 0xad2017c0010521 0x417740338002 0xe60008188806f 0x89a01fc02b0805))))) (q (q (q (q (w 0xa3404d404180e6 0x4404a839b15a2 0x4c02080590db6 0xb8a025c0010352) (w 0x4081404f8002 0x15600080ea80a7 0x379202bc00101f1 0x403e40598002)) (q (w 0x176000832e80b7 0x26a02fc0010685 0x41d140638002 0x1ae000830280cf) (w 0x4a036c00101e9 0x41e040138002 0xc6000803080e3 0xc32039c00103ed))) (q (q (w 0x40e240758002 0x26000800880f3 0x37a03ec00103a5 0x4064407f8002) (w 0x22600080e2810b 0x55a000c001001d 0x1740b1836d00aa 0x1560d7800f826e)) (q (w 0x6f202ec1fd11f1 0x23619e890703e2 0x24e57e824f0f5d 0x2aaa04bc32111d1) (w 0x50201fc185007e 0x1a7c06a864900ca 0xbac57285cd1446 0x7fc483890d0cee)))) (q (q (q (w 0x1b2436586cd03fa 0x6cc15b835f13ae 0xe3431f40658342 0x17601580d500ba) (w 0x12946df841b0799 0x160c51083dd096e 0x1e1a04dc2b70342 0x27d404d805d052e)) (q (w 0xcdc19d81110056 0x674544405d8342 0x62c04282668137 0x11b4613836d0356) (w 0x228a042cbfd09be 0x18404f409d8066 0x162030c0b50166 0xdc474409f895a))) (q (q (w 0x27404f88c0806f 0x3b2050c039013b 0x2332052c59703f2 0x83417b40a7805e) (w 0x12b445140ad80fa 0x1602980048163 0x17c0ad8aa90485 0x11c403a81af024e)) (q (w 0x1b4607405f8142 0x138423680208167 0x251400740218356 0x28427b81af0fa6) (w 0x3772007c7d300ea 0x1c402782fb00f2 0x2c02d40ad815a 0x11f402a40ad815a)))))) (q (q (q (q (q (w 0x1f1a05ac0a100d6 0x17a05bc46d090e 0x11c01788cd0c36 0x11e43887d300b2) (w 0x1ac05080b700a9 0x231a023c7d3008e 0x1560178869014a 0x1faa023c039008d)) (q (w 0x11a02fc02f063a 0x232049c0a10126 0x24c36489230006 0xe050846d067a) (w 0xc006c00d11ad 0x32001c8710142 0x233405080030a9e 0x13400b4003805e))) (q (q (w 0xacc09e80a113f2 0x275c1118be6801b 0x5c083892b0172 0x1384026845b0fe2) (w 0x1ce434986771666 0x1b2436586cd120e 0x541ce88a3001a 0x233409e80a108da)) (q (w 0x235c159833d11ba 0xbc4388ae7014a 0xf2001c0470006 0x243456a8a2319ba) (w 0x17dc36486cb1246 0x843f8400d8af6 0x5600a88a30976 0xe00180590142)))) (q (q (q (w 0x8643180a502dd 0x22ca001c0390005 0x152001c0030072 0x233401488c70aa6) (w 0x1d43e9403d805e 0x9c320404780e6 0x2b8c3a385250df2 0xf7c35f87390846)) (q (w 0xb43c9878b056e 0x13dc19e8beb194a 0x4e42bd85f70142 0x203c1c885110b2e) (w 0x21aa013c54f0006 0x143f8402d8aea 0x228c01a87c4800b 0x28427b802b012e))) (q (q (w 0x20463c40358006 0x6d403f80b31722 0x2843e5848900da 0x2ca026c02f008e) (w 0x284244807f023a 0x9c3e64055808e 0xa401a804d00aa 0x13402a87be809b)) (q (w 0x1360078033080a 0x21c018806f0089 0x1eac3e68489035e 0x22743f6800d0136) (w 0x28419e80270182 0x9e0148035008e 0xcfc19c82af0091 0x203c06685751542))))) (q (q (q (q (w 0x17c013886d10d6 0xd40078029009a 0x1eba013c033080a 0x2bf40d584c119da) (w 0xcf4496800d0eea 0x233431a88a3012e 0x183455588dd10e2 0xc22480a109ee)) (q (w 0xbc0138033080a 0x235443840278072 0x1554010802b0566 0x9c01e80030066) (w 0xac159802c8063 0xc01985550042 0xc40148027007a 0x1554010802b11aa))) (q (q (w 0xcc01382b3007a 0x1443fd40218006 0xa013c16509b6 0xcd4066402b8276) (w 0xac25d87f1015a 0x228c010807d119a 0x1a12016c02f0066 0x235c105817b155a)) (q (w 0x8403e860d005a 0x9343bd8b06805b 0xbc016802b119a 0x8405a87d3000a) (w 0x341af40058142 0xac466888b11ba 0x8400480051146 0x36017802d0566)))) (q (q (q (w 0xcd4033808f0fa5 0x222c46e8021001a 0x14451802d119a 0xe01c802f0006) (w 0x16061818700c5 0x36019809f1145 0x2302002c0051161 0x22cc475800d0476)) (q (w 0xcc451892d0006 0x14c045400d80b2 0x2d9c25480988043 0x26cc24c8a31083e) (w 0xadc36486cb07ba 0x15ec2a785110662 0x1ebc21880a88057 0x10644a6402b8056))) (q (q (w 0x29c4518402d898e 0xab436c86cb14ee 0x2624376858716d6 0xc619d81a30962) (w 0x13e4030825b0a51 0x208439c866514e2 0x1b2436586cf14ee 0x161c5b582ad0db2)) (q (w 0x7c4c486ed0cc6 0x282c19d85110962 0xc408881a3005a 0x68c0888a0b005a) (w 0x30c00e8062803f 0x1ebc3bb81a90036 0x12840d98a37003e 0x101401088c10346))))))))) (q (q (q (q (q (w 0x23ac46e8059014e 0x21c40078111027a 0x6e001843d001a 0x12d446084790055) (w 0x10f400d87f1002e 0x23ac46e8059014e 0x5e001800f027a 0x19200dc0590162)) (q (w 0x4c002401d80ba 0x139c3d787770862 0x1600181ab11d6 0x6c460854f003a) (w 0x5c45182070fe2 0x23740538059080a 0x34438800f0222 0x1f41a7800a802f))) (q (q (w 0x1c402d804e8017 0x23ac03e80228037 0x1fc200ec003002e 0x1c03c801b040e) (w 0x228c03e800b003a 0x3400b88eb0066 0x27c0b740078006 0x2302005c033000e)) (q (w 0x235c475800b06e6 0x3600188b3000e 0xb0c25b81ef04e1 0x1b241518905186a) (w 0x5e088843506be 0x23ac031805b0dd5 0x151200dc0030356 0x346a00ec5ab0412)))) (q (q (q (w 0x320c31f803b0dc6 0x95406880710762 0x2f2c00e80630036 0x5ec00282b7002e) (w 0x81c3f888d711ba 0x5bc01f8871001e 0x3422480070066 0xc00588c111d6)) (q (w 0x5c0d08004802f 0x81c3f8800b1182 0x1c019816f001e 0x97446b4005801a) (w 0x1c002807d11d6 0x228a002c0390006 0xa446340078072 0x1457385550aa6))) (q (q (w 0xcc003400b805e 0x3600188ea800f 0x183c1b6805707e1 0x11b426f81dd0256) (w 0x12ec04287f0801f 0x27401b800f0632 0x3e0028007001a 0x3c6358015012d)) (q (w 0x3e006809d09ee 0x166440281cd11f1 0x14440fc875b0b36 0x1c002800b0af6) (w 0x33745168778802b 0xacc21a8511002a 0x5600380050af6 0x2c1ee841515d5))))) (q (q (q (q (w 0x5ac466857b0566 0x5e017800509ce 0x1b40d780cf00ed 0x241c10d8498803b) (w 0x2c60886c90d96 0x1b94021401f800a 0x2a6c22185cd0122 0x15ec005890d1462)) (q (w 0xe0018007000a 0x2c001875900f5 0xcdc00a857b0566 0xe002801f0676) (w 0x2bc00883990155 0x95403185ab14be 0x34c400c80890006 0x2ffc00b801d020e))) (q (q (w 0x21c400a88d709ee 0x139c46e88cd1116 0x250c496802f035e 0x1c459803f09ee) (w 0x44403440038066 0x27fc0084017800a 0x6ac00d80010146 0x9c04a80c48003)) (q (w 0x4038804b0db6 0x4c10180411162 0x6ac00b87af0862 0x1f4c10387f109ce) (w 0x21c400a88d70006 0x22cc466888b11ba 0xbc0038033007e 0x2cc041811e8007)))) (q (q (q (w 0x13dc4a1806b00fe 0x566ee80248023 0x2c5188443036d 0x1400388cd0af6) (w 0x14004840d005e 0x541e48000800b 0x104218835100e2 0x60d584e70026)) (q (w 0x22c400080270095 0xd4427384310026 0x143d740018356 0xfc00887d30002) (w 0x24b400380330006 0x274006800f007e 0x1c8033000e 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h30 h32 h44 h46 h56 h58 h59 h64 h79 h100 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3986,(R u1 Z3 1),(R u1 Z3 1)⟩,Z957,Z1983,Z3129⟩,⟨⟨Z181,Z4086,Z181,Z181⟩,(R u21 Z1143 21),(R u100 Z2264 100),Z3491⟩,⟨Z503,Z1422,Z2469,Z3708⟩,⟨(R u79 Z761 79),(R u100 Z1752 100),(R u56 Z2767 56),Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4013,(R u1 Z40 1),(R u1 Z40 1)⟩,Z990,(R u56 Z2031 56),Z3247⟩,⟨⟨(R u79 Z331 79),Z4119,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1188,(R u46 Z2332 46),Z3525⟩,⟨Z542,(R u85 Z1475 85),Z2560,Z3757⟩,⟨(R u32 Z794 32),(R u100 Z1801 100),(R u56 Z2816 56),Z3905⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1039,(R u46 Z2124 46),Z3319⟩,⟨⟨Z404,(R Z4138 u60 60),Z404,Z404⟩,(R (R Z1233 u96 96) u120 120),Z2382,Z3591⟩,⟨(R Z586 u28 28),Z1566,Z2639,Z3783⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1868 100),(R (R u56 Z2881 56) u64 64),Z3926⟩⟩,⟨⟨⟨Z146,Z4052,Z146,Z146⟩,(R u85 Z1103 85),(R Z2221 u123 123),Z3372⟩,⟨⟨Z475,Z4158,Z475,Z475⟩,(R u122 Z1334 122),(R u79 Z2415 79),Z3644⟩,⟨(R u79 Z645 79),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u100 Z2683 100),Z3832⟩,⟨Z921,(R u37 Z1908 37),(R u122 (R u121 Z2978 121) 122),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,Z967,(R u101 Z1995 101),(R u122 Z3197 122)⟩,⟨⟨(R u100 Z185 100),Z4092,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1157 85),Z2268,Z3501⟩,⟨Z515,Z1429,(R Z2484 u110 110),Z3715⟩,⟨(R u79 Z766 79),Z1763,Z2778,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,Z2046,(R Z3261 u125 125)⟩,⟨⟨(R u79 Z344 79),Z4124,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 Z1193 32),(R u46 Z2339 46),Z3563⟩,⟨Z546,Z1532,(R Z2566 u58 58),Z3761⟩,⟨(R u79 Z805 79),(R u100 Z1845 100),Z2849,Z3910⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2170,Z3325⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1245 57),Z2388,Z3614⟩,⟨(R (R Z591 u28 28) u44 44),Z1592,(R (R Z2644 u113 113) u123 123),Z3789⟩,⟨Z883,(R u37 Z1875 37),(R u57 Z2923 57),Z3931⟩⟩,⟨⟨⟨Z158,Z4057,Z158,Z158⟩,(R u85 Z1108 85),Z2252,Z3403⟩,⟨⟨Z486,(R Z4165 u60 60),Z486,Z486⟩,(R (R Z1363 u28 28) u59 59),Z2420,Z3661⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1677 1) 37),(R u100 Z2693 100),Z3839⟩,⟨Z926,(R u101 Z1932 101),(R u122 (R u121 Z2982 121) 122),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,(R u101 Z2000 101),Z3231⟩,⟨⟨Z284,Z4100,Z284,Z284⟩,(R u85 Z1167 85),(R u46 (R u37 Z2278 37) 46),Z3509⟩,⟨Z522,Z1436,(R u57 Z2490 57),Z3721⟩,⟨(R u79 Z773 79),Z1785,(R Z2802 u120 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4023,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1013 u28 28),(R u100 Z2055 100),Z3296⟩,⟨⟨Z375,Z4128,Z375,Z375⟩,(R u32 Z1199 32),(R u46 Z2343 46),Z3569⟩,⟨(R u79 Z551 79),Z1546,Z2604,Z3769⟩,⟨(R u79 Z812 79),(R u100 Z1852 100),(R Z2855 u120 120),Z3916⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),Z3333⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,Z1296,(R Z2404 u15 15),Z3618⟩,⟨Z607,(R u79 Z1598 79),Z2651,Z3817⟩,⟨Z898,(R u101 Z1890 101),(R u57 Z2927 57),Z3935⟩⟩,⟨⟨⟨Z173,(R Z4062 u60 60),Z173,Z173⟩,(R u85 Z1112 85),Z2256,Z3427⟩,⟨Z492,(R Z1367 u59 59),(R u79 Z2426 79),Z3668⟩,⟨Z702,Z1712,(R u37 (R u21 Z2719 21) 37),Z3861⟩,⟨Z936,(R u37 Z1959 37),(R u122 Z3091 122),(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,Z983,Z2020,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z290,Z4115,Z290,Z290⟩,(R u85 Z1171 85),(R u37 Z2296 37),Z3519⟩,⟨(R Z534 u15 15),(R Z1445 u96 96),Z2545,Z3747⟩,⟨(R u32 Z789 32),(R u100 Z1797 100),(R u56 Z2812 56),Z3900⟩⟩,⟨⟨⟨Z87,Z4027,Z87,Z87⟩,Z1024,(R u57 Z2076 57),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z395,Z4133,Z395,Z395⟩,Z1214,(R u46 Z2347 46),Z3575⟩,⟨(R u79 Z557 79),(R u32 Z1557 32),(R Z2616 u59 59),Z3776⟩,⟨Z821,(R u100 Z1861 100),(R u56 Z2869 56),Z3921⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4047 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R (R Z2217 u105 105) u123 123),Z3351⟩,⟨⟨Z471,Z4152,Z471,Z471⟩,(R (R Z1313 u30 30) u58 58),Z2411,Z3635⟩,⟨Z615,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u100 Z2676 100),Z3827⟩,⟨Z902,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2974 121) 122),Z3942⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4082,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1131 21),(R u100 Z2260 100),Z3436⟩,⟨Z499,(R (R Z1389 u89 89) u123 123),(R u46 Z2437 46),Z3690⟩,⟨(R Z721 u110 110),(R Z1735 u36 36),Z2753,Z3873⟩,⟨Z945,(R u37 Z1970 37),(R u57 Z3111 57),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,Z959,(R u101 Z1985 101),Z3158⟩,⟨⟨(R u100 Z182 100),Z4087,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1144 21),Z2265,Z3495⟩,⟨Z504,Z1423,Z2471,Z3710⟩,⟨(R u79 Z762 79),(R u100 Z1753 100),(R u56 Z2768 56),Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,(R Z2033 u36 36),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u79 Z334 79),(R Z4121 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u56 Z1189 56),(R u46 Z2333 46),Z3531⟩,⟨(R u79 Z543 79),(R u85 Z1481 85),(R Z2562 u58 58),Z3758⟩,⟨(R u32 Z796 32),Z1808,Z2823,Z3907⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4033,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1040,(R u46 Z2135 46),Z3321⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,(R (R Z1234 u96 96) u120 120),Z2383,Z3608⟩,⟨(R (R Z588 u28 28) u44 44),Z1571,(R (R Z2641 u113 113) u123 123),Z3784⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1869 100),(R (R u56 Z2883 56) u64 64),Z3927⟩⟩,⟨⟨⟨Z149,Z4054,Z149,Z149⟩,(R u85 Z1104 85),(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨⟨Z478,Z4159,Z478,Z478⟩,(R Z1335 u89 89),Z2416,Z3645⟩,⟨(R u79 Z647 79),Z1659,(R u100 Z2687 100),Z3833⟩,⟨Z922,(R u46 (R u37 Z1910 37) 46),(R u122 (R u121 Z2979 121) 122),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R u101 Z1996 101),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u100 Z186 100),(R Z4097 u60 60),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1158 85),(R u100 Z2269 100),Z3505⟩,⟨Z516,Z1430,(R Z2485 u110 110),Z3716⟩,⟨(R u79 Z770 79),Z1765,Z2796,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1008,(R u100 Z2048 100),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u79 Z346 79),Z4125,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1194,(R u46 Z2340 46),Z3564⟩,⟨Z547,Z1536,(R Z2567 u58 58),Z3762⟩,⟨(R u79 Z807 79),(R u100 Z1846 100),Z2850,Z3911⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4039,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z2188,Z3327⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1248 57),Z2390,Z3615⟩,⟨Z594,(R u79 Z1595 79),(R (R Z2646 u113 113) u123 123),Z3791⟩,⟨Z894,(R u37 Z1879 37),(R u57 Z2924 57),Z3932⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4058,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1109 85),Z2253,Z3410⟩,⟨⟨Z488,(R Z4166 u60 60),Z488,Z488⟩,(R (R Z1364 u28 28) u59 59),(R u79 Z2421 79),Z3663⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),(R Z2695 u120 120),Z3840⟩,⟨Z928,(R u101 Z1941 101),(R u122 Z2998 122),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,Z979,Z2009,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z286,Z4101,Z286,Z286⟩,(R u85 Z1168 85),(R u46 (R u37 Z2281 37) 46),Z3510⟩,⟨Z528,Z1440,Z2511,Z3722⟩,⟨(R u79 Z774 79),(R Z1787 u36 36),(R Z2803 u120 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1014 u28 28),(R Z2061 u120 120),Z3302⟩,⟨⟨Z377,(R Z4130 u60 60),Z377,Z377⟩,(R u56 (R u32 Z1200 32) 56),(R u46 Z2344 46),Z3570⟩,⟨Z554,(R Z1548 u96 96),Z2606,Z3773⟩,⟨Z814,(R u100 Z1853 100),(R Z2856 u120 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨⟨Z462,Z4148,Z462,Z462⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2406 u15 15),Z3619⟩,⟨Z612,(R u79 Z1599 79),(R u56 Z2654 56),Z3823⟩,⟨Z899,(R u101 Z1894 101),(R u57 Z2928 57),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4063,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1128,(R u100 Z2257 100),Z3432⟩,⟨Z496,Z1372,(R u79 Z2427 79),Z3670⟩,⟨Z718,Z1729,(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨Z941,(R u37 Z1960 37),Z3096,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,Z985,(R u56 Z2021 56),(R Z3237 u59 59)⟩,⟨⟨Z291,Z4116,Z291,Z291⟩,Z1180,(R u101 Z2317 101),Z3521⟩,⟨(R Z538 u15 15),(R Z1446 u96 96),Z2548,Z3749⟩,⟨Z790,(R u100 Z1798 100),(R u56 Z2813 56),Z3901⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,Z1036,(R u57 Z2080 57),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,Z1220,(R u46 Z2348 46),Z3577⟩,⟨Z562,(R u32 Z1558 32),(R Z2618 u59 59),Z3778⟩,⟨Z830,(R u100 Z1865 100),(R u56 Z2875 56),Z3922⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1082 21),(R Z2218 u105 105),Z3353⟩,⟨⟨Z472,Z4153,Z472,Z472⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u79 Z2412 79),Z3637⟩,⟨Z616,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2677,Z3828⟩,⟨Z903,Z1905,(R u122 (R u121 Z2975 121) 122),Z3943⟩⟩,⟨⟨⟨Z178,Z4083,Z178,Z178⟩,(R u21 Z1133 21),Z2261,Z3437⟩,⟨Z500,(R (R Z1390 u89 89) u123 123),(R u46 Z2439 46),Z3694⟩,⟨(R Z723 u110 110),(R u100 Z1749 100),(R u56 Z2764 56),Z3874⟩,⟨Z946,(R u37 Z1971 37),(R u57 Z3112 57),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z960,(R u101 Z1986 101),(R u46 Z3166 46)⟩,⟨⟨(R u100 Z183 100),Z4088,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1154,(R u100 Z2266 100),Z3496⟩,⟨Z509,Z1424,(R Z2482 u110 110),Z3712⟩,⟨(R u79 Z764 79),(R u100 Z1754 100),Z2770,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z995,(R u100 Z2042 100),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u79 Z335 79),Z4122,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u32 Z1190 32),(R u46 Z2335 46),Z3534⟩,⟨(R u79 Z544 79),(R u85 Z1487 85),(R Z2563 u58 58),Z3759⟩,⟨(R u32 Z797 32),Z1811,Z2824,Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1041,(R (R Z2141 u44 44) u58 58),Z3322⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),Z2385,Z3610⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1579 u15 15),(R (R Z2642 u113 113) u123 123),Z3786⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1870 100),(R (R u56 Z2884 56) u64 64),Z3929⟩⟩,⟨⟨⟨Z152,Z4055,Z152,Z152⟩,(R u85 Z1106 85),Z2250,Z3395⟩,⟨⟨Z479,Z4160,Z479,Z479⟩,Z1341,(R u79 Z2417 79),Z3649⟩,⟨(R u79 Z648 79),(R u37 (R u1 Z1666 1) 37),Z2688,Z3835⟩,⟨Z923,(R u37 Z1911 37),(R u122 (R u121 Z2980 121) 122),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u101 Z1997 101),Z3211⟩,⟨⟨(R u100 Z187 100),(R Z4098 u60 60),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1159 85),Z2272,Z3506⟩,⟨Z520,Z1434,Z2486,Z3718⟩,⟨(R u79 Z771 79),Z1782,Z2798,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1010 u28 28),(R u100 Z2050 100),Z3291⟩,⟨⟨(R Z349 u69 69),Z4126,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1196 32),(R u46 Z2341 46),Z3566⟩,⟨Z548,Z1543,(R Z2590 u113 113),Z3763⟩,⟨(R u79 Z808 79),(R u100 Z1849 100),Z2852,Z3912⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1061 85),(R (R Z2191 u44 44) u59 59),Z3328⟩,⟨⟨(R u65 Z443 65),(R Z4145 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1251 57),Z2394,Z3616⟩,⟨Z601,(R u79 Z1596 79),Z2647,Z3792⟩,⟨Z896,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z3933⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4059,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1110 85),(R u100 Z2254 100),Z3412⟩,⟨⟨Z489,Z4167,Z489,Z489⟩,(R (R Z1365 u28 28) u59 59),(R u79 Z2424 79),Z3665⟩,⟨(R u46 Z675 46),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3841⟩,⟨Z933,(R Z1957 u110 110),(R u122 Z3089 122),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,Z2011,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z287,Z4102,Z287,Z287⟩,(R u85 Z1169 85),(R u46 (R u37 Z2284 37) 46),Z3512⟩,⟨Z532,(R Z1442 u96 96),Z2541,Z3724⟩,⟨(R u79 Z775 79),(R Z1788 u36 36),Z2806,Z3896⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1015 u28 28),(R u57 Z2067 57),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z379,Z4131,Z379,Z379⟩,(R u56 Z1201 56),(R u46 Z2345 46),Z3572⟩,⟨(R u79 Z555 79),Z1553,Z2613,Z3774⟩,⟨Z816,(R u100 Z1856 100),(R u56 Z2863 56),Z3918⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R Z2196 u59 59),Z3339⟩,⟨⟨Z463,Z4149,Z463,Z463⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2408 u15 15),Z3620⟩,⟨Z613,(R Z1601 u96 96),(R u56 Z2660 56),Z3825⟩,⟨Z900,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3938⟩⟩,⟨⟨⟨Z175,Z4064,Z175,Z175⟩,Z1129,(R u100 Z2258 100),Z3433⟩,⟨Z497,Z1373,(R u79 Z2428 79),Z3684⟩,⟨(R Z719 u110 110),Z1732,(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨Z943,(R u37 Z1961 37),(R Z3103 u123 123),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4011 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z988,(R u56 Z2025 56),Z3245⟩,⟨⟨Z293,Z4117,Z293,Z293⟩,Z1182,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3522⟩,⟨(R u79 Z539 79),Z1447,Z2551,Z3752⟩,⟨(R u32 Z791 32),(R u100 Z1799 100),(R u56 Z2814 56),Z3902⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4029,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1037,Z2117,Z3317⟩,⟨⟨Z401,Z4135,Z401,Z401⟩,(R (R Z1230 u96 96) u120 120),(R u46 Z2353 46),Z3578⟩,⟨Z565,(R u32 Z1560 32),(R Z2619 u59 59),Z3780⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1866 100),(R u56 Z2878 56),Z3923⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,(R u21 Z1083 21),(R (R Z2219 u105 105) u123 123),Z3357⟩,⟨⟨Z473,(R Z4156 u60 60),Z473,Z473⟩,Z1325,Z2413,Z3639⟩,⟨Z617,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u100 Z2681 100),Z3829⟩,⟨Z906,(R u37 Z1906 37),(R u122 (R u121 Z2976 121) 122),Z3944⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,(R u21 Z1140 21),Z2262,Z3439⟩,⟨Z501,(R (R Z1391 u89 89) u123 123),(R u46 Z2450 46),Z3696⟩,⟨(R u79 Z751 79),(R u100 Z1750 100),(R u56 Z2765 56),Z3875⟩,⟨Z954,(R u37 Z1972 37),(R u57 Z3117 57),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3995,(R u65 Z19 65),(R u65 Z19 65)⟩,Z962,(R u101 Z1987 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z184,Z4090,Z184,Z184⟩,(R u85 Z1156 85),(R u100 Z2267 100),Z3500⟩,⟨Z512,Z1428,(R Z2483 u110 110),Z3713⟩,⟨(R u79 Z765 79),Z1756,Z2771,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,Z999,(R u100 Z2044 100),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u79 Z343 79),Z4123,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u56 (R u32 Z1191 32) 56),(R u46 Z2336 46),Z3543⟩,⟨(R u79 Z545 79),(R (R Z1496 u89 89) u125 125),(R Z2565 u58 58),Z3760⟩,⟨(R u79 Z804 79),Z1817,Z2832,Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R (R Z2165 u105 105) u110 110),Z3323⟩,⟨⟨Z429,Z4141,Z429,Z429⟩,(R u57 Z1242 57),Z2387,Z3613⟩,⟨(R (R Z590 u28 28) u44 44),(R u79 Z1591 79),(R Z2643 u113 113),Z3787⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),(R (R u56 Z2885 56) u64 64),Z3930⟩⟩,⟨⟨⟨Z155,Z4056,Z155,Z155⟩,(R u85 Z1107 85),(R u100 Z2251 100),Z3399⟩,⟨⟨Z481,Z4161,Z481,Z481⟩,Z1358,(R u79 Z2418 79),Z3651⟩,⟨Z651,(R u37 (R u1 Z1672 1) 37),(R u100 Z2689 100),Z3837⟩,⟨Z925,(R u46 (R u37 Z1913 37) 46),(R u122 (R u121 Z2981 121) 122),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,Z971,(R u101 Z1998 101),Z3227⟩,⟨⟨(R Z269 u5 5),Z4099,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1166 85),Z2276,Z3508⟩,⟨Z521,Z1435,(R Z2487 u110 110),Z3719⟩,⟨(R u79 Z772 79),Z1783,(R Z2801 u120 120),Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4021,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1011 u28 28),Z2052,Z3293⟩,⟨⟨Z353,Z4127,Z353,Z353⟩,(R u56 (R u32 Z1197 32) 56),(R u46 Z2342 46),Z3568⟩,⟨(R u79 Z550 79),Z1545,Z2594,Z3764⟩,⟨(R u79 Z810 79),(R u100 Z1851 100),(R Z2854 u120 120),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),(R (R Z2193 u44 44) u59 59),Z3331⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4146,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1288,Z2399,Z3617⟩,⟨Z605,Z1597,(R u56 Z2648 56),Z3816⟩,⟨Z897,(R u101 Z1889 101),(R u57 Z2926 57),Z3934⟩⟩,⟨⟨⟨Z172,Z4060,Z172,Z172⟩,(R u85 Z1111 85),Z2255,Z3424⟩,⟨Z491,(R (R Z1366 u28 28) u59 59),Z2425,Z3666⟩,⟨(R u46 Z678 46),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨Z934,Z1958,(R u122 Z3090 122),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,(R u56 Z2019 56),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z288,Z4114,Z288,Z288⟩,(R u85 Z1170 85),(R u46 (R u37 Z2285 37) 46),Z3515⟩,⟨(R Z533 u15 15),(R Z1443 u96 96),Z2542,Z3746⟩,⟨Z777,(R u100 Z1796 100),(R u56 Z2811 56),Z3899⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u57 Z2074 57),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z392,Z4132,Z392,Z392⟩,(R u56 (R u32 Z1202 32) 56),(R u46 Z2346 46),Z3574⟩,⟨(R u79 Z556 79),(R u32 Z1554 32),(R Z2615 u59 59),Z3775⟩,⟨Z818,(R u100 Z1859 100),(R u56 Z2866 56),Z3920⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),Z2201,Z3341⟩,⟨⟨Z469,(R Z4151 u60 60),Z469,Z469⟩,(R (R Z1312 u28 28) u58 58),Z2409,Z3632⟩,⟨Z614,(R u32 Z1614 32),Z2675,Z3826⟩,⟨Z901,(R u101 Z1898 101),(R u122 (R u121 Z2973 121) 122),Z3939⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4081,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1130 21),Z2259,Z3434⟩,⟨Z498,(R Z1388 u89 89),Z2435,Z3689⟩,⟨(R Z720 u110 110),(R Z1734 u36 36),(R u101 (R u85 Z2742 85) 101),Z3870⟩,⟨Z944,(R u37 Z1969 37),(R u57 Z3106 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4012 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,(R u56 Z2027 56),Z3246⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4118,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u32 Z1187 32),(R u46 Z2330 46),Z3524⟩,⟨Z541,(R Z1470 u30 30),Z2557,Z3756⟩,⟨(R u32 Z793 32),(R u100 Z1800 100),(R u56 Z2815 56),Z3904⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4031 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,(R u46 Z2122 46),Z3318⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,(R (R Z1232 u96 96) u120 120),(R u46 Z2354 46),Z3579⟩,⟨Z570,(R u32 Z1562 32),Z2630,Z3782⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1867 100),(R (R u56 Z2880 56) u64 64),Z3924⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,(R Z1102 u30 30),(R (R Z2220 u105 105) u123 123),Z3359⟩,⟨⟨Z474,(R Z4157 u60 60),Z474,Z474⟩,(R u122 Z1332 122),Z2414,Z3642⟩,⟨(R (R Z642 u5 5) u15 15),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2682,Z3830⟩,⟨Z920,(R u46 (R u37 Z1907 37) 46),(R u122 (R u121 Z2977 121) 122),Z3945⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4085,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1142 21),(R u100 Z2263 100),Z3446⟩,⟨Z502,(R (R Z1393 u89 89) u123 123),(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨(R u79 Z756 79),(R u100 Z1751 100),(R u56 Z2766 56),Z3876⟩,⟨Z956,(R u37 Z1973 37),(R u57 Z3118 57),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

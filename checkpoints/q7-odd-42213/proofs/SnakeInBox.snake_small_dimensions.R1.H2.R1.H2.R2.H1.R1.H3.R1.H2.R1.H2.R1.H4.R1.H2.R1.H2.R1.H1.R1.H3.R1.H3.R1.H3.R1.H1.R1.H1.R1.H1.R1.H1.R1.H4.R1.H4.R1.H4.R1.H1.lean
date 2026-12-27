import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s2716672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650862661696) (lf 57349) (lf 57349)) (lf 132504104607913) (lf 9002984002601856041108) (lf 17114783975)) (node (node (lf 113811198713999) (lf 16643981419) (lf 113811198713999) (lf 113811198713999)) (lf 4362575925) (lf 8389402717) (lf 9482770506747171569856)) (node (lf 14698373275) (lf 55531042086981) (lf 8634112179769926238370) (lf 3318163)) (node (lf 127005875298439) (lf 14832738445) (lf 1957999) (lf 15436374118))) (node (node (node (lf 4630683653) (lf 16643981379) (lf 4630683653) (lf 4630683653)) (lf 103915996881045) (lf 9076798001593970114710) (lf 16980598971)) (node (lf 10403094675) (lf 864795044787683500) (lf 1135030266232471756) (lf 3244303)) (node (lf 14966595735) (lf 56630151012359) (lf 60480052543526) (lf 10201726992)) (node (lf 3288703013) (lf 16040845519) (lf 140203773255855) (lf 15436415078))) (node (node (node (lf 10134560903) (lf 123159664394326) (lf 10134560903) (lf 10134560903)) (lf 12953510041) (lf 16711950553) (lf 9335178535360133824700)) (node (lf 117110136283283) (lf 140200686117047) (lf 140202833862871) (lf 3260715)) (node (lf 15101075617) (lf 1777873) (lf 1974441) (lf 1335448)) (node (lf 1433647) (lf 15101206733) (lf 1007667) (lf 12080472116))) (node (node (node (lf 9731907717) (lf 139653010145376) (lf 9731907717) (lf 9731907717)) (lf 8254890043) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 14429659287) (lf 35738289045536) (lf 53332622934096) (lf 3293511)) (node (lf 10773132750418740527108) (lf 1794243) (lf 68727060930637) (lf 16912679036)) (node (lf 1450033) (lf 14698586323) (lf 2056371) (lf 131953610063926)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362894422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3691421747) (lf 52232641470535) (lf 16577781943)) (node (node (lf 44533509398541) (lf 17046683755) (lf 44533509398541) (lf 44533509398541)) (lf 8389140541) (lf 8389369933) (lf 3187075)) (node (lf 6241624091) (lf 11953940561512599404548) (lf 55531981545509) (lf 3309933)) (node (lf 1450153) (lf 5436465223) (lf 69826572574799) (lf 16644333688))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (lf 34638307581975) (lf 119311441764505) (lf 68727732019293)) (node (lf 7748434236364146507923) (lf 1564735) (lf 53332690001999) (lf 3277079)) (node (lf 999903581619536014) (lf 14430101703) (lf 9076870067985174806694) (lf 100065222246416)) (node (lf 3020201997) (lf 62128917192781) (lf 62129856716849) (lf 16644374648))) (node (node (node (lf 11208417415) (lf 15772336214) (lf 11208417415) (lf 11208417415)) (lf 12953493673) (lf 1794139) (lf 69827243532351)) (node (lf 117110136283269) (lf 12819325111) (lf 17114603743) (lf 3326257)) (node (lf 123708011454609) (lf 745549) (lf 893035) (lf 12886147136)) (node (lf 4228243495) (lf 16175079633) (lf 67076786634802) (lf 138550545711156))) (node (node (node (lf 10268844169) (lf 131956697071716) (lf 10268844169) (lf 10268844169)) (lf 12685107379) (lf 1810525) (lf 141304359002305)) (node (lf 14429642899) (lf 17248559281) (lf 141302345490653) (lf 3244363)) (node (lf 125905424130181) (lf 6241787981) (lf 68726792429613) (lf 12080021539)) (node (lf 35737416605713) (lf 14698569875) (lf 9224480056518695862450) (lf 12885450816)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 3691405331) (lf 47834259308566) (lf 8523849851)) (node (node (lf 7674566190327676371080) (lf 139654083887216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8389107757) (lf 123709890928845) (lf 3260675)) (node (lf 4093812749) (lf 15369674949) (lf 55531914428452) (lf 3342703)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 110620845065368920025317422) (lf 12215189558))) (node (node (node (lf 11074183301) (lf 125358553464916) (lf 11074183301) (lf 11074183301)) (lf 34088551759894) (lf 14564384921) (lf 68726725247036)) (node (lf 46732801122323) (lf 69823350956087) (lf 69825364418639) (lf 3309861)) (node (lf 6509830161) (lf 15503777927) (lf 16175128745) (lf 116557896908816)) (node (lf 11879686285) (lf 12396644407632502292496) (lf 62129789599792) (lf 105565196386356))) (node (node (node (lf 145136138895364) (lf 139652339056726) (lf 145136138895364) (lf 145136138895364)) (lf 16711590041) (lf 6376087635) (lf 69827176415294)) (node (lf 47832446984199) (lf 140200551833775) (lf 140202699579599) (lf 3326271)) (node (lf 1351843) (lf 745539) (lf 1941739) (lf 14362542166)) (node (lf 7449600047) (lf 1728595) (lf 2007251) (lf 13087719478))) (node (node (node (lf 9887797121270329483268) (lf 15435915366) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1548349) (lf 68725718605909) (lf 141304358772929)) (node (lf 118209782145159) (lf 581699) (lf 141302345441489) (lf 3178833)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 139104396091621) (lf 12886237248)) (node (lf 11216124826914795126800) (lf 50583239802900) (lf 16980549845) (lf 123158187999296)))) (node (node (node (node (lf 1597587) (lf 1925187) (lf 1597587) (lf 1597587)) (lf 32988906012708) (lf 8191327264458147414166) (lf 8523833403)) (node (lf 1543675923) (lf 106115557138605) (lf 9298167940976811344076) (lf 3211529)) (node (lf 414364153214615564) (lf 125907840311429) (lf 61029808365607) (lf 3219847)) (node (lf 1532079) (lf 16040730831) (lf 140203907735727) (lf 14228455508))) (node (node (node (lf 2617434119) (lf 131955623329876) (lf 2617434119) (lf 2617434119)) (lf 12282405033) (lf 123709622493337) (lf 9445872513900345131228)) (node (lf 46732801122309) (lf 11732417495893935570990) (lf 123710025195735) (lf 3326247)) (node (lf 12953329817) (lf 8486466157489704943750) (lf 16175112361) (lf 131951059927056)) (node (lf 12684992653) (lf 14027448465) (lf 17248952557) (lf 117659824472116))) (node (node (node (lf 92919001325703) (lf 15772418144) (lf 92919001325703) (lf 92919001325703)) (lf 16711491737) (lf 14967087323) (lf 9445881521099734106302)) (node (lf 100615582834835) (lf 35738356260913) (lf 1843297) (lf 3293509)) (node (lf 1351717) (lf 1679555) (lf 1941613) (lf 1245291)) (node (lf 12819226791) (lf 6107619411) (lf 2023635) (lf 125356540198966))) (node (node (node (lf 9731956871) (lf 138553901154406) (lf 9731956871) (lf 9731956871)) (lf 4094124085) (lf 68725987057749) (lf 141304224555201)) (node (lf 14563877013) (lf 1630403) (lf 9445746397716005126304) (lf 3277139)) (node (lf 10846928735012479320070) (lf 14832738501) (lf 139104127590573) (lf 14228414548)) (node (lf 97318390276241) (lf 121510330671253) (lf 16443416757) (lf 15772155968))))) (node (node (node (node (node (lf 548869) (lf 14227767363) (lf 548869) (lf 548869)) (lf 132504104607889) (lf 9003002017000365523092) (lf 17114783959)) (node (node (lf 11745222791) (lf 16644923512) (lf 11745222791) (lf 11745222791)) (lf 68723839311925) (lf 68725718556749) (lf 9482770504547611443392)) (node (lf 119859250946194) (lf 46734412128261) (lf 1876069) (lf 3342687)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 69826572574823) (lf 1335403))) (node (node (node (lf 4630814725) (lf 16644595832) (lf 4630814725) (lf 4630814725)) (lf 9002857884217955877012) (lf 123709622509781) (lf 17114816731)) (node (lf 10403111059) (lf 1135012671898730676) (lf 1826911) (lf 3178773)) (node (lf 999887088542466190) (lf 56630687883271) (lf 56631426072614) (lf 10939924496)) (node (lf 4094042157) (lf 16040714383) (lf 8855513644349823500462) (lf 1376363))) (node (node (node (lf 11208302727) (lf 125358687682646) (lf 11208302727) (lf 11208302727)) (lf 16711688375) (lf 15101272217) (lf 9445872510601273245884)) (node (lf 99516071190661) (lf 12953575599) (lf 15101321431) (lf 3309867)) (node (lf 106113677861009) (lf 972891882010476680) (lf 2039977) (lf 1376408)) (node (lf 3288719399) (lf 14027432081) (lf 811091) (lf 15772057652))) (node (node (node (lf 92919001325701) (lf 126459138850916) (lf 92919001325701) (lf 92919001325701)) (lf 4228341787) (lf 14698569883) (lf 141304359002361)) (node (lf 100615582834823) (lf 35738154827808) (lf 53332622934048) (lf 3342663)) (node (lf 10773348923200854310916) (lf 1053962173398220994) (lf 68727060930605) (lf 17046896766)) (node (lf 35737416622097) (lf 14295916691) (lf 1859795) (lf 136351656640566)))) (node (node (node (node (lf 1106053) (lf 15033172035) (lf 1106053) (lf 1106053)) (lf 3959857203) (lf 52232641372183) (lf 16577650871)) (node (node (lf 1771031555610981269512) (lf 17047576702) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 4094074925) (lf 123709890978005) (lf 3195139)) (node (lf 4093911061) (lf 14295867589) (lf 59930162274341) (lf 3342701)) (node (lf 1384585) (lf 6376005711) (lf 69826572574767) (lf 16912769148))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 10000375941) (lf 10000375941)) (lf 34088551858214) (lf 15101272279) (lf 68727664902236)) (node (lf 1220629) (lf 35738356244535) (lf 69825498701911) (lf 3326231)) (node (lf 999903581216882830) (lf 13893165191) (lf 1892581) (lf 105562780467216)) (node (lf 7315234853) (lf 53331750395921) (lf 62129722499121) (lf 16912810108))) (node (node (node (lf 13355901063) (lf 131955757547606) (lf 13355901063) (lf 13355901063)) (lf 12953493657) (lf 6376104027) (lf 69826438225983)) (node (lf 810731505810817156) (lf 140200551866551) (lf 140202699612375) (lf 3211583)) (node (lf 303139) (lf 647235) (lf 909419) (lf 1245251)) (node (lf 3154436111) (lf 15101206673) (lf 2023669) (lf 139650057355316))) (node (node (node (lf 11342585993) (lf 136354743648356) (lf 11342585993) (lf 11342585993)) (lf 12685107355) (lf 53332555817045) (lf 141304358969569)) (node (lf 118209782145171) (lf 9445602264933595480224) (lf 123709890961617) (lf 3260747)) (node (lf 125906229502117) (lf 7315529805) (lf 110016382146554406048989228) (lf 12080930868)) (node (lf 62126769446957) (lf 1744981) (lf 16980582645) (lf 13087801408)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 12282405043) (lf 51682885550102) (lf 8389615707)) (node (node (lf 7674638247921714299016) (lf 138555109113976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106115557187765) (lf 139103322218709) (lf 3293443)) (node (lf 6241624085) (lf 14295801989) (lf 59380406452260) (lf 3252619)) (node (lf 1433773) (lf 7449862223) (lf 110621361578709332567638062) (lf 12886278208))) (node (node (node (lf 13221666949) (lf 126458065109076) (lf 13221666949) (lf 13221666949)) (lf 105015642742935) (lf 136903762043033) (lf 141304224768221)) (node (lf 3556941829) (lf 69823350956079) (lf 12913153249393756520526) (lf 3211559)) (node (lf 6510092321) (lf 127008023109831) (lf 2040039) (lf 117657408552976)) (node (lf 15906250925) (lf 12396716465226540220432) (lf 62129655382064) (lf 12080144436))) (node (node (node (lf 84122371432583) (lf 125359358771296) (lf 84122371432583) (lf 84122371432583)) (lf 12953395353) (lf 8255168603) (lf 69826371108926)) (node (lf 1252030384766599174) (lf 17114325175) (lf 14967038159) (lf 3350935)) (node (lf 1368227) (lf 876635) (lf 1958123) (lf 15033630816)) (node (lf 4058562945784431820814) (lf 5839167571) (lf 2007219) (lf 116560447045686))) (node (node (node (lf 112161729912964) (lf 15772467302) (lf 112161729912964) (lf 112161729912964)) (lf 35738222026805) (lf 6241869909) (lf 141304224751841)) (node (lf 84122774184073) (lf 680003) (lf 9445746397716005191888) (lf 3211601)) (node (lf 1368103) (lf 14027432133) (lf 139104396091597) (lf 548899)) (node (lf 97318524493969) (lf 46734747664404) (lf 16980549813) (lf 125357211287616)))) (node (node (node (node (lf 873787397950718084) (lf 1597547) (lf 873787397950718084) (lf 873787397950718084)) (lf 32988906012692) (lf 9076798002144061571222) (lf 114248139091603012690067514)) (node (lf 5570207763) (lf 139101174472885) (lf 1008927827197329612) (lf 3178765)) (node (lf 10805797015) (lf 125908377182341) (lf 56631493189671) (lf 3277179)) (node (lf 1925307) (lf 14027448463) (lf 140203773452495) (lf 14362673238))) (node (node (node (lf 4764917767) (lf 136353669906516) (lf 4764917767) (lf 4764917767)) (lf 12282405017) (lf 16711885013) (lf 9445872513900345131196)) (node (lf 10182981059645083369476) (lf 11732696719620923932718) (lf 140202833862875) (lf 3162411)) (node (lf 15100813465) (lf 14564253893) (lf 2040037) (lf 136349106503696)) (node (lf 15906349229) (lf 132506252353743) (lf 9445818464107209818288) (lf 123157382692916))) (node (node (node (lf 10268778631) (lf 131956428636256) (lf 10268778631) (lf 10268778631)) (lf 1116998272919437480) (lf 14832853203) (lf 9445881521099733975230)) (node (lf 118207768879251) (lf 35738289143856) (lf 53332690051153) (lf 3342661)) (node (lf 29140078338053) (lf 1794253) (lf 68727060930661) (lf 1925272)) (node (lf 12819226767) (lf 5839151123) (lf 2023603) (lf 126456051843126))) (node (node (node (lf 113809185431687) (lf 139653412798566) (lf 113809185431687) (lf 113809185431687)) (lf 68723570860085) (lf 6510321749) (lf 141303956250849)) (node (lf 7969714099905612644488) (lf 1728707) (lf 9445746397715736690848) (lf 3211615)) (node (lf 10847144907794593103878) (lf 15906480325) (lf 130307497500845) (lf 14362632278)) (node (lf 106114751766673) (lf 9003002018649834406084) (lf 17114800375) (lf 131954281152576))))) (node (node (node (node (node (lf 548871) (lf 14228676692) (lf 548871) (lf 548871)) (lf 8855301943827497320616) (lf 9003002018649834291348) (lf 17114783927)) (node (node (lf 13892706439) (lf 16912449643) (lf 13892706439) (lf 13892706439)) (lf 4362575917) (lf 6241820749) (lf 9482761497348356702400)) (node (lf 4093911067) (lf 55531042021381) (lf 59930162520133) (lf 3178861)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 62129856897103) (lf 1925283))) (node (node (node (lf 9463472261) (lf 16912449603) (lf 9463472261) (lf 9463472261)) (lf 1499191) (lf 14564384981) (lf 17114816699)) (node (lf 12013723795) (lf 1135012671898730668) (lf 53332690034775) (lf 3211543)) (node (lf 999903581619568790) (lf 12027664488512300269574) (lf 60480052314150) (lf 11275468816)) (node (lf 7315267629) (lf 1712209) (lf 1974385) (lf 1925288))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 12282306713) (lf 16711884953) (lf 2089087)) (node (lf 117108257235077) (lf 140200686117039) (lf 140202833862863) (lf 3326251)) (node (lf 123705863905425) (lf 647245) (lf 1117024664420122792) (lf 12080840756)) (node (lf 4228259887) (lf 132506252353741) (lf 811059) (lf 131953475846196))) (node (node (node (lf 10268778629) (lf 15301697636) (lf 10268778629) (lf 10268778629)) (lf 8254906427) (lf 16846119067) (lf 141304359002353)) (node (lf 118207768879239) (lf 12953575601) (lf 53332622835744) (lf 3162443)) (node (lf 99517413531813) (lf 1679437) (lf 62129722466349) (lf 1376291)) (node (lf 62126769446959) (lf 14698602707) (lf 1859763) (lf 138550679928886)))) (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (lf 3557187603) (lf 51682885648454) (lf 2039929)) (node (node (lf 114908697059465) (lf 136355548954736) (lf 114908697059465) (lf 114908697059465)) (lf 68723570810925) (lf 139103322218715) (lf 3227907)) (node (lf 6241394709) (lf 15369609413) (lf 59380406698052) (lf 3244399)) (node (lf 385069) (lf 7449747535) (lf 69826438291535) (lf 17046986878))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (lf 34088551858198) (lf 136904298930391) (lf 68727664902204)) (node (lf 3556941843) (lf 69823350956091) (lf 69825498701903) (lf 3178789)) (node (lf 1318945) (lf 15503909063) (lf 15504023721) (lf 9664225296)) (node (lf 7315365933) (lf 62127843418129) (lf 62129789829200) (lf 17047027838))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 12148088985) (lf 6241869907) (lf 69827176546398)) (node (lf 1237015) (lf 17114325179) (lf 14967070935) (lf 3277119)) (node (lf 319523) (lf 745551) (lf 876643) (lf 1597592)) (node (lf 7449468967) (lf 132506252353681) (lf 2056437) (lf 105565330604086))) (node (node (node (lf 11342651529) (lf 138553766936676) (lf 11342651529) (lf 11342651529)) (lf 12819325083) (lf 68725987057755) (lf 141304358904033)) (node (lf 14429642887) (lf 1597507) (lf 141302345474257) (lf 3293515)) (node (lf 125905692565637) (lf 6241755205) (lf 110016824881924623630434348) (lf 12215148598)) (node (lf 62126769446929) (lf 51132995510293) (lf 16712114389) (lf 116561118134336)))) (node (node (node (node (lf 1597575) (lf 15436636262) (lf 1597575) (lf 1597575)) (lf 12148170899) (lf 122609976631495) (lf 8389615675)) (node (node (lf 7674638256168252850316) (lf 139654620758136) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 139101174472891) (lf 139103322218701) (lf 3326211)) (node (lf 270233571573268492) (lf 15369543813) (lf 9003074083391570215076) (lf 3162491)) (node (lf 1532077) (lf 14027448519) (lf 140203907735783) (lf 1376323))) (node (node (node (lf 7231862348606289805445) (lf 14227955796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9076653868811560468630) (lf 15101272277) (lf 141304224653501)) (node (lf 5704425477) (lf 69823216705591) (lf 12913288357932669026382) (lf 3227943)) (node (lf 53330676293649) (lf 118211393151111) (lf 1892521) (lf 126453501706256)) (node (lf 11611185293) (lf 15101206735) (lf 16175194349) (lf 13087703092))) (node (node (node (lf 92918464454791) (lf 126458870415456) (lf 92918464454791) (lf 92918464454791)) (lf 16711688361) (lf 6376087579) (lf 141304358887647)) (node (lf 1252047976952643590) (lf 17114325167) (lf 17114587351) (lf 3178821)) (node (lf 1466531) (lf 12175328519692063703106) (lf 1925347) (lf 15302066276)) (node (lf 12819243183) (lf 6107603027) (lf 2056439) (lf 117659958689846))) (node (node (node (lf 1216014781417381894) (lf 131956831289446) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 4362575931) (lf 8389369947) (lf 141304224686305)) (node (lf 10268893333) (lf 811075) (lf 8302034753247350751392) (lf 3244369)) (node (lf 56628540203047) (lf 14832771277) (lf 139104396091565) (lf 1335363)) (node (lf 106114751783057) (lf 50583239688212) (lf 16443547861) (lf 126456722931776)))) (node (node (node (node (lf 1089541) (lf 16107044931) (lf 1089541) (lf 1089541)) (lf 29140413874196) (lf 9076770979996205891734) (lf 17114833147)) (node (lf 3025491222364862709779) (lf 139101174472877) (lf 1135030266232520916) (lf 3326221)) (node (lf 12819112091) (lf 1630279) (lf 61029808136231) (lf 3309947)) (node (lf 1053944579064430754) (lf 14966972615) (lf 140203773452463) (lf 15033761888))) (node (node (node (lf 4765048839) (lf 138552693194836) (lf 4765048839) (lf 4765048839)) (lf 16711606453) (lf 14564368537) (lf 9445872513900345000124)) (node (lf 99516071190675) (lf 12953575611) (lf 15101321435) (lf 3195179)) (node (lf 12953329809) (lf 1712327) (lf 1876137) (lf 138548129792016)) (node (lf 15906218125) (lf 123709085573265) (lf 1007715) (lf 125356405981236))) (node (node (node (lf 11342520455) (lf 136354475212896) (lf 11342520455) (lf 11342520455)) (lf 1116998272919437464) (lf 16846135515) (lf 9445881521099197104318)) (node (lf 10268893319) (lf 35738289143840) (lf 53332690051105) (lf 3211591)) (node (lf 55528894341157) (lf 1695939) (lf 62129722662989) (lf 16107372656)) (node (lf 16040583343) (lf 102157552558725185994768402) (lf 2056419) (lf 12214689846))) (node (node (node (lf 11745239183) (lf 16107044971) (lf 11745239183) (lf 11745239183)) (lf 8389107771) (lf 68725987057741) (lf 141303419248833)) (node (lf 1269787) (lf 1859779) (lf 9445746396616225063072) (lf 3244383)) (node (lf 127005875364007) (lf 13758931085) (lf 8855504637150434525356) (lf 15033720928)) (node (lf 132504104607917) (lf 8117540287063797563540) (lf 16712130775) (lf 136352327729216))))) (node (node (node (node (node (lf 548883) (lf 14362001475) (lf 548883) (lf 548883)) (lf 1466419) (lf 1761367) (lf 16577781975)) (node (node (lf 927837190414786694) (lf 16913358972) (lf 927837190414786694) (lf 927837190414786694)) (lf 68723839311917) (lf 8389369941) (lf 3162371)) (node (lf 4093861909) (lf 11953868503918561476612) (lf 59930162520101) (lf 3244397)) (node (lf 1384615) (lf 1695823) (lf 62129856897071) (lf 16107462768))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (lf 34638307680279) (lf 136903762043093) (lf 2072701)) (node (lf 14161240211) (lf 1135012671898681516) (lf 69825498701915) (lf 3227927)) (node (lf 999903581619568782) (lf 12027736546106338197510) (lf 495452590436827174) (lf 98965710602256)) (node (lf 4094009381) (lf 62128917192783) (lf 62129856946257) (lf 16107503728))) (node (node (node (lf 13355835527) (lf 14362173526) (lf 13355835527) (lf 13355835527)) (lf 16711606425) (lf 9150593986187843240088) (lf 69827243663455)) (node (lf 117110136316053) (lf 17114341567) (lf 15101321423) (lf 3211569)) (node (lf 123708011454617) (lf 630851) (lf 1925227) (lf 12215058486)) (node (lf 7449485359) (lf 123709085556881) (lf 679987) (lf 136351522422836))) (node (node (node (lf 92919001391241) (lf 15772450916) (lf 92919001391241) (lf 92919001391241)) (lf 12819341499) (lf 9224371956933029675162) (lf 141304359002337)) (node (lf 118209782161559) (lf 17248559295) (lf 53332488618016) (lf 3195211)) (node (lf 125906229469349) (lf 5436448837) (lf 68726792429645) (lf 1376419)) (node (lf 62125695688721) (lf 14430134419) (lf 1728691) (lf 139650191573046)))) (node (node (node (node (lf 1597573) (lf 15301640259) (lf 1597573) (lf 1597573)) (lf 3959873587) (lf 51682885648406) (lf 2056315)) (node (node (lf 6493974569610265067656) (lf 138554572243056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8389107765) (lf 139103053766869) (lf 3252619)) (node (lf 6241624097) (lf 13758931077) (lf 59380406698020) (lf 3285391)) (node (lf 876591) (lf 6375989319) (lf 69826438291503) (lf 12080971828))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 30239925518358) (lf 123709622509721) (lf 68727664771132)) (node (lf 5704425491) (lf 35738356211759) (lf 69825364451415) (lf 3227941)) (node (lf 4362346513) (lf 14430036103) (lf 1974503) (lf 13087408144)) (node (lf 12685025453) (lf 62128917192721) (lf 62129789829168) (lf 100067638165556))) (node (node (node (lf 7305658333200028598407) (lf 138552827412566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16711590057) (lf 8255152219) (lf 69827176546366)) (node (lf 47832446984211) (lf 12819292335) (lf 17114587355) (lf 3309887)) (node (lf 417827) (lf 876623) (lf 1007723) (lf 14228324436)) (node (lf 4228243471) (lf 8855446076609906966672) (lf 2007267) (lf 12214362166))) (node (node (node (lf 3020038157) (lf 139653278580836) (lf 3020038157) (lf 3020038157)) (lf 9224227824150620029082) (lf 6510321755) (lf 141304358904001)) (node (lf 14429905047) (lf 565315) (lf 141302345474209) (lf 3342667)) (node (lf 125906229436549) (lf 7315497029) (lf 110016824868412175078228012) (lf 12885426211)) (node (lf 11215908654132681342992) (lf 50583239802948) (lf 16980549861) (lf 117660629778496)))) (node (node (node (node (lf 1335443) (lf 876611) (lf 1335443) (lf 1335443)) (lf 1482805) (lf 9076798002144061571270) (lf 8523833435)) (node (node (lf 7674638256168252850312) (lf 139654889193596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 139100906021045) (lf 139103053717709) (lf 3350935)) (node (lf 414364153214615572) (lf 125908377247941) (lf 1892455) (lf 3187075)) (node (lf 1925293) (lf 14966989007) (lf 140203907735759) (lf 1597608))) (node (node (node (lf 1105927) (lf 15772319828) (lf 1105927) (lf 1105927)) (lf 12953510069) (lf 136904298930389) (lf 139104127525053)) (node (lf 5704687637) (lf 69823216672815) (lf 12913288357382577635406) (lf 3309863)) (node (lf 10805780625) (lf 127007486173319) (lf 1974501) (lf 15771762704)) (node (lf 15906218149) (lf 16174948559) (lf 16175194321) (lf 116560312827956))) (node (node (node (lf 9731907719) (lf 15033262176) (lf 9731907719) (lf 9731907719)) (lf 16711688345) (lf 4501428942933745877018) (lf 9445881521099734106334)) (node (lf 10268893331) (lf 1581121) (lf 17114587343) (lf 3227973)) (node (lf 1859747) (lf 1695949) (lf 2056427) (lf 15436284006)) (node (lf 16040468655) (lf 5704933395) (lf 2023651) (lf 123157516910646))) (node (node (node (lf 1216014783430647814) (lf 136354877866086) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 68723839311931) (lf 53332555767885) (lf 141304224686273)) (node (lf 10805780629) (lf 1614019) (lf 9445746397716005191840) (lf 3293521)) (node (lf 56628540137479) (lf 15906513101) (lf 139104127590605) (lf 1597603)) (node (lf 132504104607919) (lf 121510330785941) (lf 16443547829) (lf 12885778496)))) (node (node (node (node (lf 2483200005) (lf 16107724912) (lf 2483200005) (lf 2483200005)) (lf 32988905898004) (lf 9076798002144061472918) (lf 16980599003)) (node (lf 10134659219) (lf 139100905971885) (lf 1135030266232520908) (lf 3211535)) (node (lf 12819112087) (lf 56630687948871) (lf 60480052543558) (lf 3342715)) (node (lf 1417261) (lf 16040714439) (lf 131407143362735) (lf 15302197348))) (node (node (node (lf 9597689991) (lf 139652204838996) (lf 9597689991) (lf 9597689991)) (lf 12953510057) (lf 136903762026649) (lf 9445872513899808129212)) (node (lf 117108257235091) (lf 140200686117051) (lf 123710025162959) (lf 3244331)) (node (lf 15100813457) (lf 1777863) (lf 2040049) (lf 1245219)) (node (lf 8707709976289488437388) (lf 132505178595473) (lf 1007699) (lf 126455917625396))) (node (node (node (lf 84122371432581) (lf 138553498501216) (lf 84122371432581) (lf 84122371432581)) (lf 4228358203) (lf 14832853147) (lf 9445881518900173848766)) (node (lf 12282175639) (lf 292768064666468384) (lf 53332689952801) (lf 3227975)) (node (lf 55528894275589) (lf 1794255) (lf 62129722662957) (lf 16644243576)) (node (lf 16040452239) (lf 14430150867) (lf 2056403) (lf 15772074038))) (node (node (node (lf 13892722831) (lf 16108052592) (lf 13892722831) (lf 13892722831)) (lf 35738221977645) (lf 6510321741) (lf 9482770506747171700928)) (node (lf 14698111123) (lf 1613893) (lf 6913040483) (lf 3293535)) (node (lf 127005338427527) (lf 15906611405) (lf 9298240007368015970476) (lf 15302156388)) (node (lf 106114751733905) (lf 9003002018649834406036) (lf 16712130743) (lf 138551351017536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x103230dc54f0c35 0x194244cc31f0952 0xf4c207489b8c22 0x18ac2df83ee913b) (w 0xafc162819c913f 0x22862df8650857f 0x18fa451c67109f9 0x105a31fc6430b9a)) (q (w 0x58a321c60309a2 0x2434386890d5a 0x229e2c1864e914b 0x22a62ec85df0cad) (w 0x103a455c5c10459 0x17441fe48ad8b8e 0x177c1ff43fd880a 0x8b2202c5f10c72))) (q (q (w 0x187431c48af8412 0xf4c1f848b18be2 0x22d6301841a9167 0x37400d48b781c2) (w 0x176420f48b981ae 0x12fc19484198832 0x22ee1898400883f 0x9643c948bd8192)) (q (w 0x19a445848bf8ffa 0x1d8c3b0874f0e92 0x230e2e1851e9183 0x231642f81410ffd) (w 0x231e126824b0f25 0xaf615e82c30339 0x2172464c4ff0a3d 0x1d4a222c4450886)))) (q (q (q (w 0x1116222875f0882 0x1ec2465c5430e85 0x1eda466c78f04a6 0x19a431e48cf887a) (w 0x31c1ff48d18c3a 0x23561e9840c91a7 0x1d0c46bc53d0ea9 0x236e12b88be91b3)) (q (w 0x1ea246ec7190dcd 0x22fe45f88db04a6 0x236e3cc84390f39 0x13da46fc61d0c79) (w 0x50426488e18ce2 0x23962a187c691c7 0x9443d448e78f1e 0xa7c31e48e9849a))) (q (q (w 0x20ba475c6670c3a 0x22d2476c443087a 0x1edc3e583df09aa 0x14f43f948ef8f72) (w 0x10f43f648f18f26 0x1e4c12287cc91e7 0x904129879091eb 0x8fc3a448f591ea)) (q (w 0x23d43a3874311ef 0x23ee196841c91f3 0x1d0c3a482550ebd 0x18443264255917e) (w 0x23fe104821c91fb 0x1932480c4c30835 0x14d43ab49038b7e 0x1d0c1248748920b))))) (q (q (q (q (w 0xc2c1fd4907918e 0x242e1e983f29213 0x1f1a486c6110c9d 0x23a6474878f04b2) (w 0x234a487c61d0c75 0xcbc20c48d38bf2 0x244e15886509223 0x150c42e49158c22)) (q (w 0x199c46f49178f3a 0x246e35280d29233 0x72e0e781cb0455 0x13f248ec30b07f9) (w 0xaa4170491f8792 0x1e64063878e9243 0x24962b8863e9247 0x249e2f585f11075))) (q (q (w 0x2332494c2530f1d 0x17c43db492b918e 0x31c41c492d8be6 0x160c2d8492f8f8a) (w 0x1b0c38086ec9263 0x672499c19106aa 0xa5414e85530b32 0x24de197801a926b)) (q (w 0x1b1249cc5f10c79 0xffa362c1910d2e 0xb1c094493b87be 0x24fe310819c927b) (w 0x1ee245bc4d5116d 0x1a9a4a0c79b049a 0x160c32946a78e26 0x1e3c12287ae9287)))) (q (q (q (w 0x93411d8790928b 0x1aaa4a2c945128f 0x208c00d46ab8d2e 0x9143ee48238f12) (w 0x9643f149498f46 0xcbc20e4259848a 0xb2e165819c9297 0x25363dd81470f61)) (q (w 0x107249bc2f9126d 0x12e4488494f8bce 0x254e261841892a3 0x185c3284955865e) (w 0x256630f846692af 0x6424adc49509e5 0x132427d46c38d86 0x15043ae495d8276))) (q (q (w 0x13fc2c1851e92bf 0x504264893c92c3 0x258e450840e927b 0x3843bd88091171) (w 0x1204147862e9173 0x259e2ad863092cb 0x3ea4b4c45d0bd1 0x11a4317496b80d2)) (q (w 0x25be308862e92db 0x1aea4b8c2b10455 0x1c40c8869b0e2e 0x25ce2e3821a8d37) (w 0x1a324bac61d0cad 0x25de00486bf0e26 0xa5e14b829f0339 0x1ba214fc2090431)))))) (q (q (q (q (q (w 0x16f428749798e26 0x25f6255840c92f7 0x8aa4bfc5c50455 0x1a5c34a49818412) (w 0x1a5e10a80a88d2b 0x260e1f785c30a19 0x26024c2c6110c55 0x187c2f449878562)) (q (w 0x262e05b83f09313 0x156c3f0498d88f6 0x18940ce498f8fb2 0x26461d784e48c4b) (w 0x1a36347868d0011 0x1a3e10e85c707e1 0x1c424c9c2830c5d 0xdbc31549958d8a))) (q (q (w 0x25de4bb8190932f 0x6424ccc5c10435 0x16f428646bf8d7e 0x1ba637483549337) (w 0x18ba149c2930339 0x1704489499d8b7e 0x26862e08650933f 0x1a1e34486870011)) (q (w 0x138a344c47b07e1 0x33420949a388f6 0x18962ab8624934b 0x269e17085a909cd) (w 0x8c24d4c61d0cb1 0x11a41ff49ab8552 0x156c31549ad8156 0x26c61698660935f)))) (q (q (q (w 0x26ce10d85c10c5d 0x1eb24dac0ab0805 0x22ca4dbc79b0956 0x26ee05b89b988f6) (w 0x26f614780b70435 0x18b24dfc3df0835 0x1bea4e0c563051a 0x237625b835511ba)) (q (w 0x10324e1c0cd0821 0xa6414949c58b7e 0xa8c0ca82a68527 0xa8e26184f48533) (w 0x22ca153c4870c5d 0x272605b89c7890e 0x25a461c8c30821 0x160c32649cb80fa))) (q (q (w 0x273e24383f0939b 0x10ac1a183c90a89 0x274e2ce819c93a3 0x105a4eac4bf082d) (w 0x10724ebc3e50972 0x276630580eb07ce 0x14824edc4c90cb5 0x184415349dd89fe)) (q (w 0x16342c7893293bf 0x278e2e1852293c3 0x13f24f2c5bd0a3d 0x27a624a89e78782) (w 0x13ea4f5c5590c75 0x12fc27d49ed8986 0x156c31649ef8776 0x27ce23483fc93e3))))) (q (q (q (q (w 0x26fa4f1c9e30821 0x1240c149bf8846 0x18ea024c1d90466 0x31c20041838ae2) (w 0x8ce2fc83df03b3 0x106234ac6950011 0x130420c49f58972 0xb2e16882ca93ef)) (q (w 0x22d2168c4870c61 0x160c2d749f98982 0xaa42c0866093f7 0x27fe27f852293fb) (w 0x672500c49307fd 0x273a501c29d052a 0xa243f249cf816e 0x8b4154865a940b))) (q (q (w 0x1b5a503c5c10c1e 0xc244bcc35512f2 0x282e2ee85149413 0xb3432d4a0d8c72) (w 0x197a507c625033a 0x12232ec65d0baa 0xbe419c404982a6 0x168e2a985a28673)) (q (w 0x107a280c2fd0a01 0x54c0c2441f8856 0x6162a8857c82a7 0x5c22bec5510afd) (w 0x10a4119417182a2 0x15be2a4856e8467 0x15aa2b6c5490ad9 0x5340bc456b8a92)))) (q (q (q (w 0x5360a6817a82f3 0xc220bdc2f307b9 0xbc4192430985de 0xc9e1788326864b) (w 0x164a0b0c14b02c1 0xbbc18343dd8a96 0x15fe2a58590860f 0x23aa0b1c14b02c5)) (q (w 0x17e40ec45918be6 0x164e2f78a0c83b3 0x229232fc54b13c1 0x1a4c00448a58296) (w 0x1a2e34580088d27 0x642004c6910011 0x1af40c846918d76 0x64636081908d77))) (q (q (w 0xd5235ec6e506a9 0x1bac1aa46c18dce 0x1b9e37683548dcb 0x5ea1aac6ef06a9) (w 0x1c6c30d417b8df2 0x1bb638f861a8dd7 0x186a377c71d0c35 0x1c5c348461b8e2a)) (q (w 0x1af638b86bc8d23 0x1a2a30dc7170c35 0x1c6435d468b8e32 0x1b0638c86c08d77) (w 0x1ad2357c7130d5d 0x1c4c36b46b58e26 0x1b7e38986de8daf 0x642004c70f0011))))))) (q (q (q (q (q (q (w 0x1c3c37241918e1e 0x1b6638086d88dcb 0x1bda370c7010dc1 0x1c0437f46f78e02) (w 0x1a4e38086928df3 0x1b42373c7010dcd 0x1b4c35c46d18da6 0x1a76369869c8d73)) (q (w 0x6a364c6d30d91 0xbec00d435d86ba 0xbde17b801a85f7 0x6a369c81b0035) (w 0xbe400d42ed85da 0xbf617e801a85f3 0x6a1acc3590035 0x1e5c00d436186c2))) (q (q (w 0x1c06408801a8dff 0x6a387c8050035 0x209c00d47138fd6 0x1c5e415801a8e2b) (w 0x6a38cc81f0035 0x1f4400d471b9012 0x1c7e40a801a8e3b 0x6a3a6c74d0035)) (q (w 0x1ed400d4797901a 0x6e397801a8f6b 0xd8a00cc01906c5 0x3c1b1472f8eee) (w 0x5600a8362801f 0x14021b1c7850e5d 0x1e0c369450182ae 0xbb63ba82ec8da7)))) (q (q (q (w 0x1bfa17ec15705f9 0x1dfc38046ff8ece 0x1c3e3bc870e8e03 0x1c52389c7710e25) (w 0x1e3438b47158f16 0x1c663c387188e2f 0x1c7238dc77b0e35 0x1e0438f471d8eda)) (q (w 0x1cbe3a0874c8e3f 0x1ed23a6c77d0f2d 0x1c8c00d47778ed6 0x18c42ac85148037) (w 0xff420084690bc6 0xc4c17d47238bea 0x124c1ff83fd07c6 0x82c4bb47978be2))) (q (q (w 0x6441147b5841a 0x1f46441800f002a 0x523f5c28105c5 0x18f2402c4bb098a) (w 0x20360c288098376 0xffc1fe837b0bbe 0x101624984050be2 0x1002408c2090435)) (q (w 0x206e1e8881585fe 0x1bfa40fc0b707e5 0x24ca413c0bf018a 0x14442a481a506de) (w 0x160c3df482b8a1e 0x7b417048838f8a 0x2036406863891d7 0xff446983e305ed))))) (q (q (q (q (w 0xfec1bd880c92ef 0x124c2f888b10c3a 0x38c06c86fe93c3 0x283636a830681b3) (w 0x284628785bd0c55 0x24fa509c1b70309 0x24fe31f863d0366 0x67250ac61d0cb5)) (q (w 0x255a50bc1fb03ea 0xea41aa4957894e 0x1c242b74a19874e 0x8441164a1b8dce) (w 0x287e05583f2943b 0x11ac510c4a709c5 0x288e3018a1488d7 0x289631d837f0309))) (q (q (w 0x288a513c07f0129 0x28a633484d5058e 0x1ca510c46f1441 0x10941ff437d86fa) (w 0x30406482ec9457 0x28be1958342945b 0x190a518c37f0c79 0x125c4844a338652)) (q (w 0x5400c8712946b 0x17041154a37801e 0x28ee3348a149473 0x16b251ec46907e1) (w 0xb1c1754a3f8ab2 0x290e1d484e69483 0x29162a4854b0b59 0x2442523c3930b59)))) (q (q (q (w 0x156c2864a4981da 0xbd440788251497 0x18444f84a4d85de 0x156c23c8a10949f) (w 0xaec0c886cc94a3 0x2ac1ff46cd84be 0x29562a7862a94a7 0x252a2d5c5ab09cd)) (q (w 0x134c20c4a5781da 0x296e30a862e94b3 0x180c3304a5d84fa 0x22f62fc88bc94bf) (w 0x29860e281c70c9d 0x298e17982ef07dd 0x7140e18a3914c1 0xecc35e86f09473))) (q (q (w 0x181c19684168de3 0x15b60d2856c94cb 0x8418386950db5 0x109420d46db85de) (w 0x19944ba4a6787be 0x29ae1698a1494d3 0x8c2536c54d0a1d 0x2952537c1c50386)) (q (w 0x13fc2e44a558a92 0x29ce0d1863094e3 0x148a52dc27714b5 0x70c4ee4a758076) (w 0x13fc2874a77838e 0xe3c1c9851e94f3 0x29d601c8a7494f7 0xb4c30184d50cb5)))))) (q (q (q (q (q (w 0xd9c1834a7d8c3a 0x2a0627f850c94ff 0xd361a683490765 0x144e1b683710a25) (w 0x1c2a515c3df1455 0x15b62a4856d0d8a 0x2a0e2a7854b0c99 0x2a1615686190ca1)) (q (w 0x2a1e33286690ff5 0x2a1c40086771121 0x2a261f686da950f 0x223c3ff866f112d) (w 0x13fc53a4a87950e 0x13941c6864c9517 0x15245364a8d895a 0x141e28385c894db))) (q (q (w 0x266c31646298c52 0x29ce0d28a729337 0x23ea547c5950cc1 0x1c52548c3df084a) (w 0x3bc11a4a938192 0x2a5e2518418952b 0x28da54cc0710231 0xdac4c14a378ff2)) (q (w 0xc7454b498386ce 0x15242a6850c952f 0x2a7630c864e9537 0x127a54fca671005) (w 0x237a550c40106f2 0x2a962f98aa38cca 0x227a553c01905f1 0x15aa44fc36706d6)))) (q (q (q (w 0x15fa384c6e70e12 0x5438d47118e22 0x2aa64248019001e 0x182c19780f10839) (w 0x41e08384569557 0x19724cfc99f0459 0xf7c5324aad858e 0x15d431d4a65884a)) (q (w 0x18ba557c19d052e 0x1b9a558c4810512 0x1ba2559c4ad094e 0xffa55ac4ad094e) (w 0x20a255bc3df084e 0x134c51b4ab989aa 0x198c4874abb899a 0x2afe24084e2957b))) (q (q (w 0x7de0fe81f70339 0x7f6194832f154d 0x21fc00c80150e31 0x2b061b3850c954f) (w 0x22f2561c0c105f1 0x184c3154ac587be 0xca42698416958f 0x5544c483629593)) (q (w 0x267a17ec2fd05f2 0x155428049898562 0x267e06084008a03 0x25d4565c1dd0b45) (w 0x28c455e4acd9446 0x2b3e02083429463 0x18418783c30685 0x2b4630888a6861f))))) (q (q (q (q (w 0x3c619780f10831 0x2b4e2b984971161 0x237256ac07d0129 0x26541ee48dd8716) (w 0x29dc1704ad782ea 0x2b66531880294ef 0x139256dc4d50cc1 0xf41924a7b94f6)) (q (w 0x2b7e2a0868495bb 0x2b8615781750455 0x147a571c177045d 0x29ee53d838d0712) (w 0x2b9604b80250129 0xc8619081770a45 0x18b2573c5410f25 0xd6c24e4ae98506))) (q (q (w 0x1aa4069449d8942 0x9403944a18012 0x268a012c095012e 0xed427d4aeb8266) (w 0x21a577c4c715db 0x21e092812303b6 0x1ca0edc58311f9 0x25c0d8802b0702)) (q (w 0x17b420043818122 0x2bce30289a895e3 0x2bd606b80dd0dfd 0x103257bc6750c71) (w 0x124c1fe4af98946 0x2bf62b8863895f7 0x240257fc55b1335 0x2bfa480c42f01c2)))) (q (q (q (w 0xa0c4b34b018506 0x2c162ac850c9607 0x26a2583c0e70835 0x16c17d4b098cd2) (w 0x2c362518a489617 0x2c3e34386d50611 0x1072588c3e10805 0x7842d74b1387be)) (q (w 0x2c5e1ef83fa962b 0xfea58cc5fb1429 0xb8a58dc4350622 0x13ea539c28714e6) (w 0x2c7e2158b1d8792 0xfc2181c30307e9 0x2092590c44b08a2 0x19c433c88290c22))) (q (q (w 0x20a2592c4f71647 0xcc1ff4b278562 0x11e45314b2987f6 0x2cb62a187949657) (w 0x1722597c0a105d9 0xbd41798b318412 0x2cd6144896e9667 0x298a59bc4ab15d5)) (q (w 0x166432e4b39890e 0x19740ef81289677 0x2cbe0628b2e967b 0xfca59fc24b0f65) (w 0x1e525a0c2ef05e6 0x2dc5a04b4384a6 0x2d1640187b31683 0x204a5a3c5f10be6)))))))) (q (q (q (q (q (q (q (w 0x16045a4c5950a3e 0x172430888290cae 0xbcc1788a4d103a 0x242a5a5c62705ea) (w 0x110c27b4b4d816e 0x2d4621c88d2969f 0x13ca5a9cb391005 0x32a5aac3c90856)) (q (w 0xffc1fd80a10066 0x1d2a5abc45f08c6 0x26343d94b599686 0xbcc2f885f31006) (w 0x11ec56c4b5b904a 0x1d2a5afc80316bb 0x2d8e1ff8b61887a 0x28b45978b6116ad))) (q (q (w 0x117c2318b5f16c6 0xa0410d4b5796b6 0x1ecc5b2c20916b7 0x28b60558a2d16cf) (w 0x6845b4c1910dd5 0xb8c15782b10556 0xa0409982dd0432 0x8241a888170ee6)) (q (w 0x2c9e59382dc96d7 0x1432516ca2d16c5 0x203c5b1c2f505de 0x19d431c85590ae2) (w 0x2c9a5b6c45f08ca 0x190431c82710cce 0x201c25a840c964f 0x20a43628a230e06)))) (q (q (q (w 0xabc15882ab03d6 0x18d416e82e30552 0xbcc1a582f104e2 0x18d61a888170ee6) (w 0x25c01584f101f5 0x3fc03e82ed011e 0x1d2c0668067028a 0x3fe17982f10822)) (q (w 0x10ac278c13f09e9 0x67407f88070796 0x7b43ca81010e5a 0x20a415882e103c2) (w 0x15e431a89190c7a 0x2c9c2ac8b63101e 0x118423288190eea 0x202c5b6881d08be))) (q (q (w 0xfca07fc82516ae 0x10e44018a63021a 0x4bc39683cb09ea 0x118417782f30e96) (w 0x13d231ac12d08be 0x2cbc1ff4a238796 0x3fa593c45f08c6 0x3fe5ab880b0c6a)) (q (w 0x3fa31ac13b169d 0x1fa43e78825168e 0x156c5b140ff96b2 0x17d44de8802968f) (w 0x11842328b4b137b 0x2d5e3e782090b96 0x19b440e89bd1499 0x1724308882916ae))))) (q (q (q (q (w 0x1f3c17a82f30412 0x2d4a4dec0ff0c4e 0x3fc4de87b30bf2 0x2d5e1268794937b) (w 0x1d2c5a98439164d 0x1a6a4dec9bd01fe 0xb8c15780898112 0x46452d8a7305ba)) (q (w 0x4cc240828909ce 0x1fa407f89bd1016 0xc40b877316b2 0x3fe07e87cf068e) (w 0x464539808905c5 0x1204099828909ce 0xd1c00188170ee6 0x204c3008a8e8113))) (q (q (w 0xbc440e83dd0a4e 0xd1e41482f50696 0x149e02f8b6101f5 0xaac15780fd0111) (w 0xbcc17889c28d37 0x1bc1428114937b 0x1bac35181910176 0x89c2e48b6b0c36)) (q (w 0x1dcc17982f10822 0xbd40038003102e 0xabc07e800386a2 0xa037c2ab0562) (w 0xe15582b1055e 0x7b40f48995068d 0x28b205dc8170ee6 0x1a6c03741158be2)))) (q (q (q (w 0x6424b811480df 0xbb208ac819014e 0x4a403f81150a4e 0xaa4037872d026e) (w 0x2cbc34d8825137a 0xbc457c81331006 0xfac5ae406f85e6 0x1eca037c06f022b)) (q (w 0xb74140834796ae 0x18042ca86568a4f 0xbcc178897c8c37 0x4cc03785268d37) (w 0x1be3e780ff0fd2 0xa0c293c13305b9 0x17240e18b688d47 0x1ecc104898104e6))) (q (q (w 0x1dcc179864516ae 0x68c1a882f5102e 0x1afa4cac2e105ba 0x22bc13980d50d4e) (w 0x1c00288170ee6 0xb840d18a39068e 0x10a445b400585ba 0xd1e401800787be)) (q (w 0x1441489951656 0x45454f4005900e 0x20a455c860301c2 0x202c09980050562) (w 0x202c03788070fd2 0xe9427a40058f9e 0x13d41e0800e80df 0x10bc07084c3083e)))))) (q (q (q (q (q (w 0x1e52353c81905da 0x28405180fb00da 0x1a9e09d842f0d4e 0x265617982f10821) (w 0x2ac062890b1005 0xbbc221806501f6 0x201c09d8995019a 0x270e07f80050d4e)) (q (w 0x12d42e486f90ddd 0xb7415882ab044e 0x2b6459c8113021a 0xbbc179834b1216) (w 0x1034401835105ea 0x136417982f10227 0x3ec036825a844f 0x284113843912ee))) (q (q (w 0x265406689c305da 0x1a9c403860d0eea 0x3fc3f480050276 0x10e456c42278f9e) (w 0x131432e435188d2 0x3c17646a78b2e 0xdd41dd86ef8032 0x19b44ae46f99032)) (q (w 0x124c59a88249387 0x1be44e1882908d2 0x3fc002822706a2 0x2dc5ad46f98fd2) (w 0x298a547c209145b 0x1be44018a9f88d2 0x5bc12d46f9844e 0x15f42f1851502d2)))) (q (q (q (w 0x40c18d81950802 0x3fe2fa80ff05da 0x29c0b4c3110801 0x2d1c40785f501fe) (w 0x200c2498491104a 0x89c1a8860d153e 0x1637c881d000a 0x200c0618a8f0f65)) (q (w 0x140508b2f05da 0x1722002c7cf0fd2 0xc4439140a78c22 0x165a1800481ff) (w 0x2b64221847b1015 0x202a0cac43d1006 0x89e401814716ba 0x2c921a8c60711f5))) (q (q (w 0xe5c37746f98982 0x13f427b83fd06e6 0x23ee40c81470872 0x2a7e40e85410f29) (w 0x197256cc4c90cb9 0x2c9e2cb8b2589ae 0x18ea597c55916c5 0x15e42f7861d053a)) (q (w 0xbcc30785c89673 0x1abc0b14b4385ea 0x2d76147821a96a7 0x13d2002c0050e95) (w 0x17c45004b698792 0x106c1ce841c96db 0x17f4213841a96df 0x25ae09b896a96e3))))) (q (q (q (q (w 0x100258cc6631631 0xffa5b9c3ff06f2 0x1b1c0f84aa19542 0x14596882096eb) (w 0x2dde14182dc800b 0x13d25bcc5810a3d 0x201a5bdc3a508d2 0x12c20d4b7d8986)) (q (w 0xdec0c24b7f882e 0x2e0e19a84189703 0x17f41ef842716fd 0x2e1e1cb8014970b) (w 0x4a25c4c4c709e5 0x196a5c5c13b01ba 0x24525c6c6571596 0x2ac3914b8f8956))) (q (q (w 0x2e4610c821b02b2 0x45a5c9c0ab0435 0x1cb4240828f0262 0x92c03c80ab0f66) (w 0xb1c09c812901f6 0x265420680cd0946 0xbc4595880316c2 0x20943a5805b05e6)) (q (w 0x1fa434d88290cd2 0xa24001411781fa 0x222001c2e305c2 0x1994412848114ba) (w 0xc0f681e3103a 0x3ec4b5812d0e5a 0x2654066869b1052 0x2263a5843d07d6)))) (q (q (q (w 0x22405580c716cd 0x45c07e8b5f0e96 0x1d2a044c7cf000a 0x226002808900b6) (w 0x138a08bc5f502d1 0xf7c1ff8469161a 0x134c00a4169884a 0x28d62f88a34961b)) (q (w 0x40a5b3c3df084a 0x5a2232c62108ca 0xb7414087b3018e 0x200c2f888030562) (w 0x5a60998807022a 0x20a426c82d70d02 0xbcc50f80fa8d03 0x10c402d813905de))) (q (q (w 0x11845864a1f81ca 0x2c361978b670832 0x206450f88030852 0x2cfa50fc7e901ca) (w 0x287c41286111666 0x20a440386810fd2 0x287e0728b0c8d03 0xcbc2188ab90831)) (q (w 0x1d2c340864501ca 0x2cb40028089100e 0x4541a340898f9e 0x184450f8824868f) (w 0x10a412587b31666 0xd1e1a388291032 0x654340c05b01f5 0x200c1f982270156))))))) (q (q (q (q (q (q (w 0x39417782f3068e 0x2dcc22f8014844f 0x31c2fc88d3066a 0x2ccc25187b30832) (w 0x39440c8611122a 0x209219ac42907be 0x5a6203833502d2 0x1fa40b480071051)) (q (w 0x1f3c0028b5f044e 0x89e02c879482d3 0x117c24b80850029 0x17c4163863d0252) (w 0xa3c14088250fd2 0x2ccc10d860f04e2 0x2ac06387b30412 0xcd606e881901f6))) (q (q (w 0xc0f68b491039 0x1fa432e872d0b02 0x4b409c811d026e 0x200c07e82f5066a) (w 0x128c4be8829044e 0xe17982f1081a 0x3f6231845f07fd 0x454401843d0005)) (q (w 0x1f3c0028169100e 0x134c52440038112 0x4563088ab08113 0x1d2a001c0030e95) (w 0x40c150846316a2 0x18f431c826b0376 0xb5c2f8849308ca 0x7b409782e0823b)))) (q (q (q (w 0x13d41e5872d02d3 0xbcc178840d0946 0xac43a584390276 0x199c33a8829103a) (w 0x1f3c0028011023a 0x476001880b0926 0x11840a089bd0251 0x280c08182c30106)) (q (w 0x1fa433c863d04d6 0x1dd424985f1023a 0x1194001880b1032 0x2bf2041c0050022) (w 0x19e45a7411d8bde 0x2145c54227828e 0x1254081801504da 0x2354251822708be))) (q (q (w 0x1d2c008881905e2 0xbc40898994810b 0x200c04287e905e6 0x1f3c00280831016) (w 0x2be427b40838006 0x21617982f1032a 0x13f427b837b170d 0x51c27b41138c72)) (q (w 0x3944aa42c38cf2 0x201c3a58335885e 0xc40580050106 0x130c2158a488107) (w 0x11861448810868f 0x242c40180c70f66 0xcd440382ef0156 0x37407d43358e96))))) (q (q (q (q (w 0x4ec02d8443066a 0x202c04188250e96 0xe3e780050006 0x2d72002c995100d) (w 0xc341a140838412 0x2d643f4430d8782 0x110c3a540038006 0x118e18883fc866b)) (q (w 0xf9c0544465818e 0x234e06d80bd042a 0x242e20f89510029 0x1bba4a8c13b0e95) (w 0x4bc17146ef802a 0x1bbe40c86ee92ab 0x242a4dec0e51705 0x16c072832f061a))) (q (q (w 0x242e29e8794861b 0x45a50fc1bd0af9 0x131c27a4ab987c6 0x256625c895895f3) (w 0x1257ecb570e95 0x60a002c0e1019a 0x2bf45a241838bde 0x2cb615882da961b)) (q (w 0x2df259fcb411005 0x19725a2c4a3081a 0x201a5a4c3970732 0x1d2c0a380850df2) (w 0x51c08988fa810b 0xff4500874b07c2 0x18f4138821b0156 0x20a430888250be2)))) (q (q (q (w 0x183c1048819010a 0x131c25e86ee810b 0x1d2c1b9813b09ee 0xa0410d80ab07fa) (w 0x2ccc10480850fd2 0x2144a884fc810b 0xbcc1788b44810b 0xe6c04680868227)) (q (w 0x1409180fb007e 0x1d2c09d811309ea 0x1fa4140821b0156 0xcd400180851646) (w 0x1ecc5998b0d0412 0x2932002c7cf15fa 0x13ec336881d01fe 0x13143a5813b076a))) (q (q (w 0x86441480ab02b2 0x1bbc14786110436 0x124c2458491104a 0xcd45868b33000a) (w 0x2bf43d987cf0412 0xbd417980a6800b 0xfec2ef8638810b 0x2362f8837306ee)) (q (w 0x13f2053c0650685 0xac411641138276 0xa0c10c43358412 0x204c3038ac88737) (w 0x28cc41482f112c2 0x23ee485880e8df3 0xf7c3a584290df2 0x254609987ea8df3)))))) (q (q (q (q (q (w 0x123c37786f9153d 0x149c3f446f9892e 0x1972500c2a9058e 0x9c4500812b0746) (w 0x1440580030c76 0xe044b5412b8c3a 0x1cb4034813700fe 0x4cc27383a5075e)) (q (w 0x156409586690fd2 0x334485880f16c6 0x10344ca88290946 0x201c54f843d12fa) (w 0x202c17982f10df2 0x17c4234874b000a 0x4ae24b848f0dde 0x106402d83970685))) (q (q (w 0x36c17646ef81ca 0xcbc17646f981ca 0xc37c841d0152 0x57456b4a9f8e96) (w 0x144430a89ff0a3e 0xd2c17880850b92 0xbbc40b877305e6 0x1f3c1048b4705ea)) (q (w 0xbd635187e8810b 0x2d2c330866f0552 0x824002880b0946 0x165430085030c1e) (w 0x2d1c40e80851026 0x1f3c59986111052 0x103400388068697 0x1d2c17982f10696)))) (q (q (q (w 0x1f3c59986111052 0xbd21a5c12b104a 0x1440582a9058e 0xd2e1a588fa85eb) (w 0x1d2c351c0e101f5 0xa402d82ec8ee7 0x10a446982330ee6 0x10342718807025a)) (q (w 0x202c00182f305e2 0x1dce3a580c7000a 0xbb240bc1370e95 0x234c45e86f91222) (w 0x128c3a5800307be 0x8a405d481d8ee6 0xb74171860f055e 0x2974144862f1402))) (q (q (w 0x205c09c872d0fd2 0x20a44ca874b025a 0xbc4002880b12fa 0x1a5a05dc7cf05e6) (w 0xfc03282ed07c6 0x33405d812301f6 0xc40e8807132a 0x1dcc251874b018e)) (q (w 0x1d2c1a587b3087a 0xfe095882508d2 0x11a401f83ef1005 0x119201fc2ef05e6) (w 0x11e41f7412b887a 0xc4c2e98a9e8697 0xf7c01f83fd07fe 0x2cac5b0880288cb))))) (q (q (q (q (w 0x174e002880b104a 0x2fc37c894b05d9 0x174c3a58465018a 0x2094595880307be) (w 0x203a232c0051016 0xfec4098311010a 0xf7c23285cb0c0e 0x1ecc5958803007e)) (q (w 0x14405882515fa 0x120405d40858ba6 0x33425182f5024a 0x18444148995081a) (w 0x1ecc04288071666 0xbcc178882515fa 0x1f3c002880b0006 0xb1c09c8124810b))) (q (q (w 0x3342518b6b0fd2 0x25f44ca840d1052 0xc17982f11666 0x214313874b0f9e) (w 0x1eca001c0051016 0x24ea001c00315fa 0x2ac4c688030be2 0x202c17982711022)) (q (w 0xc4038085000a 0x1f3c3a5803f032a 0x19042f88b3e8177 0x8245a1803f0176) (w 0x2ee59787cf010a 0x2d7c06384291275 0x203c05d87b30be6 0xfc3a580051016)))) (q (q (q (w 0xe0018807010a 0xa002c311162d 0xf9420d40039216 0x2161228794807f) (w 0x8d205dc0bf1571 0x7341ee41958c16 0xf7630289b085eb 0x119624985f107f5)) (q (w 0x174e24986671161 0x5c232bc4c10cad 0x21400141b5836a 0x1a5e456822e810b) (w 0x5400780190e1d 0xf4c20846f9906e 0xdc422583548e5b 0x1dce3038a9086e3))) (q (q (w 0x1f3e15a82b71265 0x147c29181cd02f1 0x2c405c86948a47 0x5400c872e8fd3) (w 0x2562403c75b001e 0x40a407c48d07ca 0xf0400a410384da 0xb2c579426d876a)) (q (w 0x6ec133819c902f 0x2a9a40ec63d0c72 0x86a412c87f001e 0x17d400247b58f6a) (w 0x22f63088964800b 0x1282469c28d0c5d 0x87c104820d0046 0x2422250c3ed0436))))))))) (q (q (q (q (q (q (q (q (w 0x2d4c35f48fb8922 0x242e0d586309213 0x77e0ef83a30b45 0xe8e146890b0431) (w 0x344117803d0821 0x24461c483269217 0x24ee15884ab12c5 0x104a4a5c12d01f5)) (q (w 0x11a44b74959863a 0x25962128ac492c7 0x25a4cac6df0e19 0x103a4d8c3cd028a) (w 0x9343b249039206 0x109408b4a018e7e 0x16ac1714a9187be 0x156413886408b57))) (q (q (w 0x16cc1718469153f 0x7b41d7813509ce 0x2ae60988990954f 0x2732562c6e502f5) (w 0x11e44594ad78946 0x247e221891e95e7 0x1dbe3b782810431 0x2bf61c181bd0309)) (q (w 0x280a521c4771485 0x94c3b24b0d8b32 0x7cc4e5473f8e7e 0x272e03680fa8ecb) (w 0x52c0a7873f0edd 0x13f20a5ca010ed2 0x10d427e414f872e 0x16fc4be473f8792)))) (q (q (q (w 0xd423b4ca8d0712 0xaa450a43518862 0x2806307865a8edf 0x287a042c0850e95) (w 0x17ac55e474b8706 0x2a362f68ab6943f 0x2ce255bc3df16e1 0x10940024abd8cd2)) (q (w 0x2ee21e80ba800b 0x23258bc5f51635 0x15241b8408d86ea 0x1e5e21a879686e3) (w 0xc32518c61d1461 0x199c4f0430d8862 0x25de063897693c3 0x2b3250dc5491435))) (q (q (w 0x17cc5574acd8c06 0x28c63318a30955f 0x227a4c1c3691305 0x57c10e489f8906) (w 0x2c3e0a58b0e9637 0x13e2591c66712e9 0x18145354b2b8792 0x7144bf852094d7)) (q (w 0x10d4279497f838e 0x1bec25a4b2f8792 0x3245614b338d82 0x100c19d83fe9587) (w 0x844117433b9586 0x265c1f74ac3819e 0x4c427344838906 0x156c4bd89f09673))))) (q (q (q (q (w 0x14a42a989d292f7 0x53c27b49d38c02 0x2cfe3318974829f 0x2d0e0e181cd0b61) (w 0x276a5a2c42308c9 0xe406a49db858e 0x106206ac22d0456 0x24ca022c041008a)) (q (w 0x1444287836f0abe 0xcb44eb4b478296 0x12bc3264b4b8c0e 0x22ac3274b538c2e) (w 0x2d5e37183269157 0x24ca5acca3d09e9 0x2d760a584af0962 0x138a5afc66714d5))) (q (q (w 0x197a5b0c4e506d2 0x52c415465f8296 0x1a1e0a586869057 0x1a2a004c14b0011) (w 0x52c34a468b8296 0x1a360a5868c8d2b 0x1b0a349c14b0d25 0x52c36246c38296)) (q (w 0x1afe0a586be8d8b 0x1aea348c14b0d21 0x52c0c846bb8296 0x24ce0a589328323) (w 0x1b6a544c14b1511 0x52c2b646db8296 0x1b360a586cc8adb 0x12823e7c14b0f9d)))) (q (q (q (w 0x52c3da44a18296 0x1fa60a587e88f6b 0x25ba0a5c14b1211 0x15742d949098506) (w 0x2dc6066840e96d7 0x2df634986b70299 0x58a5c1c6930d85 0x7a44994b878d5a)) (q (w 0x1fa41aa4b8b8de2 0x1ac634986b0972b 0x2e5e35f86b502f1 0x194a59fc5fb167d) (w 0x543a64b998956 0x1d3642c8019001e 0x2afa5cdc69506a9 0xb5c4834abf8266))) (q (q (w 0x182c075841a973b 0x2c3458440eb87ce 0x184c2b38932961b 0x2e7e31786310c2a) (w 0x86410d801f1149 0x19341c585ac9743 0x1a2c48d4ba38b12 0x64c0cc82a09237)) (q (w 0x12a425286e8974b 0x121c05b89b2974f 0x2eae16586609753 0x2eb61bf837709e9) (w 0x3145d7c43d07f9 0x9c1a14bb18626 0x24ca5d9c31307fa 0x1a545ab4bb58ac6)))))) (q (q (q (q (q (w 0x8d418e89a496af 0x103a4d2c6090a52 0x18045844bb7819e 0xcc05082f89613) (w 0x155c2f886388067 0x26841154bb98aa2 0x222c30086609777 0x154c2ab82a90562)) (q (w 0x2d161ef8b44977b 0x124c2f883df1651 0xac456d888a977f 0x155c260866095b7) (w 0x13243304bc18aa6 0x2f1605c8b1a9787 0x154c2ab82a915b5 0x69c0d6850e95b7))) (q (q (w 0xac4301888a978f 0x180c32b4adb95b6 0x24ca32bc5530aae 0x3444f14bc983a2) (w 0x1abc35f49e38646 0xaa456c4bcb82c2 0x150c3d24ad98aa6 0x2f3e0708418979b)) (q (w 0x24ca5e8c1890f49 0x18443164bd38b0e 0x2f5e158865297ab 0x197a5ecc2b115a1) (w 0x56410f4bdb88da 0x2f7e25584e097bb 0x24ca5f0c0670e6d 0x27ca5f1c55f0aba)))) (q (q (q (w 0xf441f849f385fe 0x2f9e0ac851497cb 0x19325f4c03102e1 0x13d25f5c4ad0b1a) (w 0x1a4a5f6c4c30846 0x1a443824bef9516 0x28ae2f88a2a8e0b 0x21fa5f8c68b0d8d)) (q (w 0xab454e4bf38a82 0xa8e21582a297eb 0x2f025e1c2d31785 0x112c3154bc18c06) (w 0x9ec3164bf78c26 0x142c10c427b8c2a 0x2ee62498bb897f3 0x86c23482710c7d))) (q (q (w 0x199c32b4bfb87e2 0x2ffe0d1893297fb 0x18142a985571785 0xa1c0f582da9787) (w 0x300e0d285ac9803 0x139a602c2b105b9 0x1aca603c3a908fe 0xaa416e4c098d76)) (q (w 0x18ac1b485ac9817 0x3bc4df43698ac2 0x3026604814c981b 0x1b0a606c60b1819) (w 0x229a607c2b3055a 0x4bc16e4c1193ca 0x9343d247378e6e 0x2a2c3964c138eb6))))) (q (q (q (q (w 0x120e1e984828e5b 0x1e92545c3c90b75 0x1d6a60ac75b048a 0x19d45454c178886) (w 0x221c5e885510aa6 0x306609d875a9517 0x3ea60bcc1710b1 0x2cb405581ed17c2)) (q (w 0x8b4066875b1022 0x305c14082090562 0x1f0c545887f1832 0x1f7c3d288591826) (w 0xb72545c7f9182a 0x1f7c1588811021a 0x2a2c141896f182a 0x2a2e60987c30ff2))) (q (q (w 0x8242a883d317f5 0x2fee12987a497c3 0x2a2e5458c1b8eb6 0x149260ec6b902f1) (w 0x2dc5f04c1f82e6 0x2ee63338bb9106e 0xe8c0d08b7b0b65 0x18544f84b7b8356)) (q (w 0x151c5bd8ba10d7e 0x2ea25f0c2191032 0x2ee44438c218506 0x2f0c3e187f90fbe) (w 0x2164545888b1826 0xe43468be09847 0xb6c4c0822d0386 0x86400f8c191032)))) (q (q (q (w 0x2f8614188110412 0x172c2ec88151601 0xaac15786610296 0x155c5bd8be10552) (w 0x306405585470aa6 0xa0c4088219003e 0x8245dc88870992 0xf3456c87368aaf)) (q (w 0x155c43f866d0b76 0x20446118837015a 0x1f7c5dc88870506 0x15442a987f91786) (w 0x2a2c445885917a2 0x2fec60b8c130f86 0x2c45f043cd8eb6 0xa0c60a87df1022))) (q (q (w 0x221c2608c130f86 0x1fe45e082a917fa 0x1c41b866d10fe 0x1d6c21786570ce2) (w 0x2a2c44583cd1092 0x16f429043cd90b2 0x155e2c189cd0aa3 0x86232bc2450eb5)) (q (w 0x1aec345827f02b6 0x73428e814d0d66 0x344450865312fa 0x26244c382b1019e) (w 0x2a1440c85470412 0x1f7a0adc3cd0956 0x222c3d2815b0cae 0x1fe20adcc130f86))))))) (q (q (q (q (q (q (w 0xf320adc15b1836 0x2ac5ad465792a2 0x8a44ac89d28e6f 0x66c3c2819702e6) (w 0x4cc1e641978aaa 0x155660987c28337 0x1a5c3c2c0d10d19 0x57436146979586)) (q (w 0xc8c29e869310ce 0x103c209887307b6 0x20642a38229032e 0x86400f87a502b6) (w 0x30543ef82090436 0x7ac32b41978aaa 0xabc0cb86970d7e 0x7c40c85470556))) (q (q (w 0x1f7c104821b0432 0xf342938555182a 0x155414087a517e6 0x65c12987f8832f) (w 0x58a0cbc7a50eb6 0x1abc37583db14e2 0x1b0c35f81910d26 0x16ca0c8c8190a8e)) (q (w 0x7ac0d582e309be 0x1a5e0bb89e28caf 0x21cc34286270322 0xaac1578bbd0cba) (w 0x191426c85530552 0x7c25284a302b6 0x86443f86570436 0x15540cb87f90412)))) (q (q (q (w 0xf3460a87df179a 0x6461e687f90a4e 0x11f43578b9f02c5 0x20642a389330d7e) (w 0x13741714547879a 0x221c2a381a10746 0xaac157865d0cca 0x128c10485530552)) (q (w 0x2fc40f844dd879a 0x68409a80d1019e 0xb744c0822d0386 0x6442d284dd05b6) (w 0x206410d8219003e 0x30543ef820902b6 0x65c25284a90aaa 0x1fe414083cd0ff2))) (q (q (w 0x744290415b8aaa 0x94c0ad41918392 0xb720adc75b0f4a 0x2435441978336) (w 0x2b6c0cb419b81aa 0x30543ef815b1092 0x15541408c1b0ff2 0x26320adcc1b0ff2)) (q (w 0x272a0cbca2d0b8e 0xe2c2d841f18862 0x13245af43cd8726 0xb8408582da89bb) (w 0xa9e14482a68a8f 0x28522a9c0d10d29 0xc8c20845558cce 0x1bae191872c8caf))))) (q (q (q (q (w 0x18ba396c52f0f41 0x2002238c4710c26 0x1d6e3f887cd09ba 0x1e96320860f0c99) (w 0x21f23e1c6150c59 0xac432747df8b5a 0x20561b68b0e8ff3 0xc8c40cc52b0f41)) (q (w 0x20de3cf8795161e 0xac4455851d0461 0x1a2c5ab86fb096a 0xd9c2734849871e) (w 0x1844241835490b3 0x87a241c4af0962 0x1d1a433c27f02ba 0x19b4595487389ba))) (q (q (w 0x1f0e13b87c290ff 0x1d12443c44312d5 0x12145cd488b973a 0x17224a8c0b508e6) (w 0x16b24acc54f0a9a 0xd524e9c3890722 0x194c32883910c2e 0x29c62c5865293c7)) (q (w 0x246a027c079009d 0x2a2e04c8085016a 0x186630c825f0ca1 0x26a440b82c10ee1) (w 0x1c9a561c15b0c0a 0x20541f949b19362 0x984376481587e2 0x73c03b4261889e)))) (q (q (q (w 0x8ac13285c880ef 0x11c43098106839f 0x164a083c48707a6 0x15c4492827117ba) (w 0x19d42218b1c84cb 0x1fc256cc13b089f 0x1c1a56dc6750cee 0xb40da47078d1a)) (q (w 0xb0451d41b58a2a 0x33c04e42c18c0a 0xe3c0698410813b 0x1fa400483550d52) (w 0x2c405c808507a6 0x1f5c33a87e081a7 0x254605789508d53 0xafa50ec0cf1439))) (q (q (w 0x56c0ce42bf82b6 0xaf60ad82bc833b 0xb2a149c15b0525 0x56c50142cb82b6) (w 0xa5e0ad82969407 0x3a507c15b141d 0x56c49f400f82b6 0x285e0ad8a16927f)) (q (w 0x6200ac15b0029 0x56c402401982b6 0x2abe0ad8aae900b 0x7f20fbc15b03ed) (w 0x56c18641fd82b6 0x20760ad881c861b 0x9b240bc15b102d 0x56c5d5426d82b6)))))) (q (q (q (q (q (w 0x56e0ad8b0c963b 0xd520e7c20f039d 0x21434a813310b2 0x295444248598042) (w 0x21404c891a961b 0x4e40a087529657 0x2dee007877696bf 0x2cca5cfc2af0d85)) (q (w 0x21cc3b14bab8f9e 0xf241e0818490e7 0x18742c884f30c72 0x1c7a5dcc5f30cce) (w 0x2ef60078019002a 0x2e5256ccad91121 0x2bcc10483011216 0xf4c3b087450696))) (q (q (w 0x242a1a5c2250006 0xe2c5234af38412 0x291e2ad8bf71666 0x1fea5cac0d10821) (w 0x2bcc3f44ae795ce 0x2f062a088908fd3 0x2f0e1778a431411 0x241c5e6c0b70e89)) (q (w 0x6400a8b7a920f 0x241e48388b297a3 0x1f2a5eec3a31741 0xd2425a4be1816e) (w 0x6437f4bf1868a 0x2fee1368bf3801e 0x2cea5fec0b71165 0x305614b8c1385aa)))) (q (q (q (w 0x24aa60bc2d50339 0x262c4954c19931a 0x1fa2483c3d3120e 0x34453747e987a6) (w 0xabc50e82e10d1a 0x306e53986c294df 0x18343a182d715bd 0x8245ee4adf89b2)) (q (w 0x1d141418af30162 0x12a43a387610696 0x298c1e988b3094a 0x2f760f486f08697) (w 0x29bc60dca5b1835 0x30963d587911847 0x104404c80d110b1 0x30a609984e6984f))) (q (q (w 0xe8c357850b02c5 0xdbc2e08ba70432 0x1e3c14186310c5e 0x71416e46af8f56) (w 0xa0c615cc1b05c6 0x1f22616c7af0fca 0x30b43f48a6f1836 0xf4c1f7802114c6)) (q (w 0xa0c3184c1b9166 0x30be3d787e5185b 0x2e9c37381331849 0x309601084a50952) (w 0x3094618c3671851 0xfbc531824d0476 0x4cc60d4c2587a6 0x12a45d383550dce))))) (q (q (q (q (w 0x30943578245094a 0xfbc53188b30042 0x30c460dc90707a6 0x241c1e983ef15be) (w 0x1d1c0998c2295bf 0x12a45d386e70ec2 0xfbc0108a63094a 0x170410c4c2387a6)) (q (w 0x30946188c229867 0x241c45983d307de 0x308c60d834a9847 0xf4c1f78c31120e) (w 0x8e43a1434b920e 0x264c3a24c1b8476 0x306c1a549938ec2 0x2b7c3028a009847))) (q (q (w 0x128c3b1899305a6 0x914611834b120e 0x841a58c230d5e 0xf4c45983ef14c6) (w 0x14bc3ae434b920e 0x2ccc14484708d5f 0xdbc14486309403 0x1aba56fc3d307de)) (q (w 0x147c3ab8309148e 0x1a1c31786d50b7a 0x104404c80d10512 0x84483838f0726) (w 0x280445983d307de 0x241c001834b0e8e 0x4bc44387248d5f 0x34414486931856)))) (q (q (q (w 0xe3c20880cd0132 0xf4c1f780210156 0x9343ce8a011166 0xc1a586af128a) (w 0x1e42357c907042e 0x1aba523c7d90a7a 0x1d82357c90715be 0x1abc611c7ab049a)) (q (w 0x212619188488d5f 0xe4c28f852d0fb5 0x142c59987d9071e 0x11c42e085bd0432) (w 0x1ebc61782830c5e 0xfbc001834b0f22 0x30961e989070d5e 0xe8c10c850b1741))) (q (q (w 0x2bcc1048c2d0506 0xf4c1f783f10162 0x19c22180fa985f 0x1a4c615812f0e4e) (w 0x264068813b0512 0xf4c1c78411019a 0x1d14500878f0156 0xd2c6128c2f0f76)) (q (w 0xfc41f780210006 0x2b7c48386af07a6 0x110c4e54a01920e 0x2e840d082da9397) (w 0x146c0a64adf8432 0x9cc13f86c2984b 0x280405b87c89857 0x1abe1e986af07e2)))))))) (q (q (q (q (q (q (q (w 0xa0c5fc4a019836 0x264c3a285c1185a 0xf4c500890707de 0x147c296875697f3) (w 0x16f4599838f0726 0x298c1a589930eaa 0x2fe43a18a01120e 0xdbc616874497f3)) (q (w 0x241c1e983ef17f2 0x114c4c94bf99402 0x264e500890717f2 0xa0c2858c330c5d) (w 0x30be3c78bf9985a 0x15043e2828912cd 0x20625fccc2f17f2 0x2ccc1c783930a3e))) (q (q (w 0xdbc31784710b7a 0x1e3c3cf8c2d0506 0xfbc5008bf914c6 0x914483834b07a6) (w 0x1f221a5c6af1326 0xf4c1a58a011316 0x1d7455387208697 0xe941a1854100d6)) (q (w 0x17cc18e813309ce 0x309c17f87630c3a 0x136425484a5088e 0x201a223c60d080e) (w 0x16742cd881d092a 0x11c63008b23142a 0x1d7414b89eb0b59 0x180459185950b3a)))) (q (q (q (w 0xe2c1c988c90eae 0x1d042f984a3071e 0xa5a2cac6670c3a 0x157c48786c30382) (w 0xec2357c5f30ab2 0x68408c85b3025e 0x143c0b081a9034e 0x83c37a86ad0d5e)) (q (w 0x172434686870d26 0x8410b84ff0dd6 0xfc405783ef0602 0x26ac50a41a987a6) (w 0x1d5c5ab8601007a 0xec40d4895e8763 0x1d043a184a30816 0x2bc33383ef0042))) (q (q (w 0x1d4c2ca83d307e2 0x18743a084708a1f 0x6a417a44718cce 0x11c43ab88c913fe) (w 0x1044068868d0e1a 0x112422984550a1e 0x199c05785951666 0x128c1f584470ea6)) (q (w 0x1d8c3a1834b0be6 0xc041f880210e82 0x1d1c1e9890707de 0x4cc5e141a98006) (w 0xfbc1f880210352 0x241c25284a907a6 0x128c42483b085eb 0xf4c1f783f10042))))) (q (q (q (q (w 0xd2c3a98667120e 0x2c3a1d8c40b0ec6 0x112423887570646 0xd2c25183b10692) (w 0xfbc1f880210ec6 0x283a1d8c75307a6 0x15e44038b230b42 0x88c31d84950bb6)) (q (w 0x18743a085f31232 0x15dc40344478cce 0x19742eb85a10a2a 0x111c14b82d5142a) (w 0x1a3437e84b50892 0x128c1d8841101a2 0x2ac3a080030be6 0x1d8c3a986670042))) (q (q (w 0x14e43ae82f5015e 0x1d540b383ef05fe 0xfc41a587430352 0x15ba0b3c3d30e8e) (w 0x16b40f580d10e0e 0xe2c1c983cd0822 0x2bc0b38345071e 0xfbc01085390eba)) (q (w 0xf4c3a3875507e2 0x1d0c1a58627120e 0x59e60d81a90006 0x2f1c17181a11055) (w 0x242c2e2820f1266 0x4cc0578a6f10b2 0x12a445980210f22 0xfbc1808ba7094a)))) (q (q (q (w 0x6a604283d3120e 0x6a2107c5350fb5 0x28220d4c167049a 0xbd609984e706ce) (w 0x8425284a9010a 0x241c45983d307de 0x2bbc5fd41a98352 0x1254221813b12ba)) (q (w 0x110c5dc83b1891a 0x128c3d6879d0cce 0x11560d481670696 0x1dc17181110115) (w 0x115203bc8eb03da 0x22e0b38503049a 0x2c3a088c4ff0a21 0x13ea22ac837172a))) (q (q (w 0x7b439281450796 0x11541b3836f0b66 0x128c22185370f4e 0x1156333879f010a) (w 0x197425ac1df0251 0x283c0ce8601059a 0x14e616a8b3c8a1f 0x1eb43ce80af08a9)) (q (w 0xfbc126802107a6 0x6a4045894707e2 0x59c1a5890707a6 0x2f341f8408b9836) (w 0x83a0b3c3d30116 0x129418080d30dd6 0xfc43d78a470f22 0x1efa0d4c3d307de)))))) (q (q (q (q (q (w 0x1e3c42c86eb0a6a 0xc041aa87e9015e 0x22c1f883ef0006 0x241c25284a907a6) (w 0x83c0cb87bc841f 0x6a6483808b0352 0x6a4281802105e9 0xfbc00184a9094a)) (q (w 0x6a61e9890707e2 0x14140a681cf0d7d 0x16b446481e503d6 0xe3c1c58393079a) (w 0x26040e685ae839f 0x9fc35f82af03ca 0x1414284821904e6 0x73c59984530b92))) (q (q (w 0x3745bd41cf8412 0x272c4f4848d01ae 0x110c09d8aef09ee 0x128c3c787bb0cce) (w 0xfc4055834b016e 0x6a40b383d30116 0xbd62c0865c841f 0x1e3a22ac5390a1d)) (q (w 0x73c56c45058a7a 0x1a4c35b868d0946 0xfc405883ef0042 0x6a45f88b0f10c2) (w 0x1fa457980b10e06 0x59c10787e70f96 0xc1f883ef0042 0x22c1a5890707a6)))) (q (q (q (w 0x6a65e688b282cf 0x1e9a0e7c2251289 0x2ff40e7420f8cca 0xc8c069434b8352) (w 0x22c1a5816681a7 0x199460a8aa48117 0xd2e23d808a82cf 0x143e04584870ec1)) (q (w 0x199c3ae8a3f0c71 0xe4c3a0875302ce 0x128c2428b330716 0xc045844b08d2) (w 0xd2c28785f30c3a 0x1656126879c8a1f 0x59c333859108a9 0x93431dc7670f56))) (q (q (w 0x165409d8411019a 0x121c2428b33071e 0x112c23484a307a6 0x143c001834b0116) (w 0x121c04544859836 0x1abe24287448a1f 0x1214045847b0f75 0x1bac33386348dd7)) (q (w 0x128c357850f0f92 0x1216242808b08d2 0x1f5a357c34b0ea5 0x1e7435786eb848a) (w 0x94c3f846f58696 0x1bd41048a2d0e07 0x1214357834b0f3a 0x1bd643987608d5f))))) (q (q (q (q (w 0x136446281410eb5 0x197430081de8e0f 0xb1c333893d1476 0x1ffa386c7e50f9a) (w 0xb043ad47e9847e 0x1c1c43f870d0fd2 0x1bd4357470789b2 0x272a386c08b090e)) (q (w 0x199c5a7475b8156 0x110c51147e98fca 0x1aba41bc7251057 0x1e42424c70d0276) (w 0x1e4a26ec7ab09ba 0xb063d587910582 0x212426e82450fd1 0x11a4251870d090e))) (q (q (w 0x1722357c6af0116 0x14240b1470d984a 0x1a1c37686ad0b92 0x424145809d0d2a) (w 0x86c1f9802304f2 0xc05b848711fe 0x1abc1128af30412 0x22c22583d3090a)) (q (w 0xb3c164819c8213 0xb26084876282c7 0x4243d687e7048a 0x42412687ac859f) (w 0x89c40044858592 0x12143e58209145a 0xb3c164834b10c2 0x11a4084850f112e)))) (q (q (q (w 0x1d22045c4a30116 0xec48d41099116 0xb2605c8b2a844f 0xb3e1e9898d0211) (w 0xb3a1a5c13309c5 0x3062167c08b15d6 0x1722167c2cf07a6 0x98634a850904c2)) (q (w 0x121626784d7146d 0x87410d8b1b04c1 0x4d44c8426187e6 0x103401d82c88a1f) (w 0x22c57582ce8d5f 0x1bb64958108859f 0x1d143f4cc1b0e8d 0xb8c0f687209093))) (q (q (w 0x1154138812d027e 0x13243a085911232 0x16463ae86670be6 0x241242cc46902ce) (w 0x18c41b786e9063e 0x2d414481070d1a 0x10343a183f107de 0x894001848707a6)) (q (w 0x212444e80d1019e 0x1c82083c08b0dda 0x1de096813f00ee 0x156453c84470ea9) (w 0x67c0b2890f02c2 0x1dc29c8455052e 0x201c3ab838700a2 0x1644246849508e2))))))) (q (q (q (q (q (q (w 0x1a64356895f0b4a 0x1a3434586870d42 0xf4c1f880ab016a 0x17cc26487410e86) (w 0x1d8442c86670e8a 0x1d041128003020e 0x34406780cd0e8a 0x1d4c376889d0992)) (q (w 0x146167808b1092 0x1de1e98a8b07e1 0xabc2a381c30455 0x2c3c2b486bf00ee) (w 0x18c4317836f0b82 0x26405a82890d1a 0x2141f883ef14b6 0x22741e9840d0076))) (q (q (w 0xec431d4077890e 0x1eac33384c90276 0x165444e80cd049a 0xb3c376805100ee) (w 0x4ec3ad40998116 0x1eec44e80cd07e2 0x1441e980990f1e 0x18d2083c08b059e)) (q (w 0x1eec3e486670992 0x1dc08384690132 0xb3c04586ed00a2 0x984011881480a3) (w 0xb3c3a94077843a 0x41e381879c8133 0x8c316850b1029 0x87c1f985c1041a)))) (q (q (q (w 0xfc20b2c3d30436 0x1e7203bc3f300ee 0x83616780990dd6 0xec613f815d0431) (w 0x2640838a8f0419 0x14204cc051059e 0x1324383420d9392 0xfc4234820d019a)) (q (w 0x2dc045889d07a6 0xb3e02880990e86 0x33c5e689cf00ed 0x8245798003113a) (w 0x22c1e982cf044a 0x592167c051042e 0xec5a082830592 0x59437a809882cb))) (q (q (w 0xf4c045889d081a 0xb3a04cc051059e 0x26604c8051151e 0x22920b2c0b700a1) (w 0xfcc01181a704c2 0x33c47f821b07e2 0x23d41048af3113a 0x22c1e98165041a)) (q (w 0x26604c808500a2 0x83604282810941 0xfcc1f882618076 0x545f942cf87a6) (w 0x103222ac9e9088f 0x594045889d059e 0x146028809907a6 0x2ac4dc40998ec6))))) (q (q (q (q (w 0x2004129809882cb 0x262167c0510f5a 0x11c602887ad049a 0xb8229cc05117c2) (w 0x1faa2a3c2af03ca 0x9143f3459183da 0x14404c87ad0b2b 0x86c14180768133)) (q (w 0x20a404c8209019e 0x22741e9840d0076 0xb3c02884710f96 0x1d0a028c5390116) (w 0x14d438f40779256 0x2660a087d68117 0x8bc32482b70e19 0x1b8419342cf845a))) (q (q (w 0xf4238c14d0d6e 0x22ac118851d039a 0xac425883d30822 0x2d44e3423180a2) (w 0x18d622186808a73 0x1e5424185390d29 0x113c3d3448380a2 0x221c392812f11d6)) (q (w 0x1d0c24187ab0276 0x144255879d0946 0x19d447587a6889f 0x20dc27b87ab025e) (w 0x3e44598469090e 0x334068844f0156 0x25141588a1d0462 0x128c255879d0276)))) (q (q (q (w 0x3e63a180510dda 0xe4428e81cd08e1 0xec15886531776 0x14444e83d3081a) (w 0x1d0c07c8945089f 0xc1446b40f98dda 0xd5418088d6860b 0xfba238c0210d2a)) (q (w 0x3e41e9847112a2 0x287404284b1095e 0x8c402880d10562 0x1a52238c7e90dda) (w 0xfcc1b68355060a 0x8c406884711166 0x1fa41588085143a 0x12bc07c86ed07a6))) (q (q (w 0x193a182c0510962 0x93407c44718b16 0x1fa2182c30501f3 0x1bb4182844f01f2) (w 0x3e44a2874481f3 0x1f140b48726860b 0x2ac5ac83c90796 0x1d14221813b1396)) (q (w 0x12ac11887bb019a 0xc14158844f0946 0xf4c37680f90f1e 0x5a65a680f980a2) (w 0xb6a0d5c1ab0431 0x219c6078b5d14c2 0x1ca409785908463 0x3e42a0882b0fc2)))))) (q (q (q (q (q (w 0x9143eb813b0946 0xc1602884ab08d2 0xc0420880d30fb5 0x272c3ec80cd0a6a) (w 0xc1445980ab0a7a 0x9143eb813b11ea 0x12bc25580f907a6 0x16ba069c16900a2)) (q (w 0x8c418443058b16 0x87c2e0820b0046 0xfb407c8281145a 0xdb435e86d50dce) (w 0xbbc02884af0962 0x113e0b488f90463 0x3e422782170351 0x8c44c540d381a6))) (q (q (w 0x5a4069874311ea 0x89a069c0f907a6 0xfcc20680b10172 0x3e41e98b41113a) (w 0x98407c416981a6 0x34c44e83d3081a 0x6a6122816911ee 0x89e0bc86b50dd1)) (q (w 0x155c27f84730322 0x1f6c3ec831f1286 0x103401d85350a7a 0xf4c2a087e1113a) (w 0xdb417780d300a2 0x22720b4c1a902d2 0xf4c1f880d30d5e 0xfca0b4c0f902d2)))) (q (q (q (w 0xec07c820d0592 0x34c44e83d3081a 0x5a60b4874311ea 0x3e40b482c907e1) (w 0x22741e9840d0076 0x146c19340d381a6 0x1adc32486e10b92 0x102c167822f045a)) (q (w 0x8c5cd41698962 0x2dc1f9821d06da 0x12c40b48411019e 0xf4c5798209095e) (w 0x3e402882250006 0xadc4f1416981a6 0x69c34a868d0d7e 0x128410e86190046))) (q (q (w 0x33c40f83ed06da 0x8240b488d5113a 0x89400183d315e6 0x262c06980f900a2) (w 0xbaa028c0f907a6 0x9343ac40d383ee 0x3e602887a30f82 0x172410489490eb1)) (q (w 0x3e42a683d30a9e 0x8244ac405180a2 0x5a602888e481f3 0x1ef20d4c66311bd) (w 0x160c4f241f78ab6 0x18e41bb8112841b 0x29841824113901a 0x9860d085ae8463))))) (q (q (q (q (w 0x161c164c1750a41 0xfce2b08bb4859f 0x193a227c0d70eed 0x23a43af4473839a) (w 0x25a127c24f00a2 0x5a20c4c18b0312 0x12545e84169849e 0x2664574418b891a)) (q (w 0x794182424f8506 0x120e18e840c860b 0x128609481df0cc1 0x277a1d9c1350765) (w 0x1c142b5451b851e 0x15ae0f682e28a73 0x1f422c3c3c509f9 0x574499463b8976))) (q (q (w 0xc8c18f8b9a8c93 0x1a1e0bb8b828d03 0x23aa34cc4ab1285 0x1fc04b46a1826a) (w 0x95454781688d5f 0x966028875f04b2 0x7ce0fc81f30339 0x7e624684950fa1)) (q (w 0x1ad642e844513d1 0x1a6235bc2a91285 0xaac5cf46998562 0x1c162bc890e8deb) (w 0x1c4a383c54304b1 0x195a386c0d701ba 0x183412a465781a2 0x1d6e2e089cc84ab)))) (q (q (q (w 0x232a3f4cabd057d 0xe8450a425784ae 0x24fa32cc61d0cb2 0x7d40fd8621144a) (w 0x283a0fdc2eb142e 0x285416a82970e0a 0x96612c87a88e0b 0x2c2212ac25500a2)) (q (w 0x280c14e82bf0b3a 0x34e15e80d28b3b 0x1ea215ec0ab12d5 0xb3460b48158a7e) (w 0x20a62d189a8903f 0x137241bc3d31479 0x137612a8627151e 0x9a411a81730a41))) (q (q (w 0x207415084f30242 0x2e940dd837713d2 0xb5c31e8639101a 0x4863cf84ff0ece) (w 0x1d6a134c3b51711 0x111c1e084f30946 0x183c30f85c904d2 0x1e442ff88370242)) (q (w 0x13fc22083d3151e 0x13743d6858304aa 0x14cc3d087a70f3e 0x4864dd85eb0f3a) (w 0x4821e9c2b11285 0x1eb2090c815016e 0x19cc331879d166e 0x111a090c2550242)))))))))) (w 0x14ec0904255899e 0x13763738c0e8243 0x1e3a2e4c0cd1295 0x1218242))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,125908847091925),(3,140202162692249),(4,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(18,62871669684270893737582734),(25,7342691439533838475398),(31,9076798003793396162710),(34,999917878961578119),(36,105014636109975),(39,7305658333200229924999),(40,8120885333),(55,8302034753247350358097),(59,11274813492),(65,68723168157716),(66,67),(67,67102983767830900373586054),(68,118761685901447),(69,761188610368110694),(70,9445872495206566863053),(76,869294794445946934),(78,26297162090371741957390355),(83,7969930297429825101957),(93,125908376821907),(105,633898145016036473604085661856),(106,10256777048639016419346),(108,824251101054427268),(117,999917878961954963),(120,999917878961954951),(124,58829375463477),(126,9002997515050206584980),(127,69218973125734253294755900),(129,119859586490514),(131,123155570753600),(132,10201071668),(136,56631627382820),(137,42540427933790804778689814218214670489),(138,69827377766465),(139,1031443076219551892),(142,9445872513900143747292),(144,76473745379914302614069333),(149,1031445275242569881),(165,32040223829836485148057604),(166,1324114368627269638),(167,9445746396616225054880),(169,1035923583082487942),(173,631425893670518123384773517474),(176,1315079681447600132),(177,105015642783906),(178,81920126541909),(179,77078356138423477673042082),(180,92914571714612),(184,810742502202318980),(188,1324087980348203014),(189,14757800630218742456338),(193,9445872513900143747260),(194,1080994217999302828),(196,936841641964216462),(197,9335065932723052249140),(200,56631426015279),(202,7932955736241568268438),(203,53332018733109),(205,212945636320753039272520499204),(206,102266259734690),(212,9408979025203170083004),(213,490925348289396781),(218,604186074244249544311061151885),(229,30239925592079),(231,12282175540),(236,7969952822025031950489),(237,572025879736934494),(239,131957436235919),(248,7932861148003331915924),(249,837766848812695697),(251,8412526014271543156788),(252,9335169517714511872120),(253,348491185511909907976733763917101919371409),(254,8043748802220791185540),(262,572024780225306694),(263,1157565308946677872),(275,2150158270771006118239628545024006),(280,572024230469533743),(281,968391031027835033),(295,563009331411722260),(298,1148540514352070824),(299,2040001),(300,136347495620693),(304,508967238280519717),(306,633901773564567414845756317716),(308,1153045214430691535),(310,123709689569415),(317,68726724976693),(329,869298644079460514),(331,1139514621721690274),(332,138551351550132),(335,32989040255012),(337,1013430876867526816),(339,68727664713793),(350,972861642219069461),(351,1148524020670759074),(352,9408839369076446330934),(353,76472860125378542650794137),(356,495452590436704303),(357,1148522920622260386),(359,508963389318815791),(360,68726725189692),(374,80273342496835),(378,1153061707239112815),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,42041825443638678169279933591151755396),(385,414377900129812485),(386,572019282331312175),(387,1459212463857246212),(388,1459221259950268420),(390,1031448024155627655),(391,972890232742617221),(400,463924642990972935),(402,1468220762757849094),(403,1468229558850871302),(410,571992890495377430),(412,1035945575865442438),(413,604181237950603219490953248902),(419,15101255815),(421,53332622934081),(422,1513271053555212304),(424,1040449725516685462),(426,15053020595190753755202),(428,923326993851793540),(430,932334193106534532),(432,986377388634980484),(433,119860593524899),(436,563017031214809165),(440,15053034108739421585474),(446,108313439215748),(448,66800826099900788803485832),(461,562985691106394148),(465,563000534513369133),(472,454899300049502253),(473,831929559901757939104627564577),(486,62128782958640),(489,4685981958111276572727),(494,1148555359906676919),(505,2535581007852476998544656895000622),(510,990910679573102740),(514,633901773527669425848832401556),(524,999917878962077846),(527,123709488226454),(546,14563606624),(547,119860593524904),(551,6641517000300547833908),(554,633901772974222062692798365856),(560,562985691240636436),(561,1031445275444158612),(562,9335065929974743187652),(565,572010485097603104),(568,572024230469156911),(569,572024227046481959),(577,109407715909714),(578,1148540514217754688),(590,138553499295956),(592,5172633493308612027649046307143830),(602,72544367756494956485935254),(622,2576128490155799620174094575067180),(632,8302034753247350751377),(640,15436906723),(642,15369404468),(643,4501496501875354517541),(647,508960090515578897),(649,55531578957860),(653,69827377668149),(657,10847149439983603335174),(659,53330676531260),(668,277331515939669825596911108140),(675,508942495712141344),(680,67627347927078),(681,123615875086332472095555588),(682,9408979023552627589310),(683,572019281996005414),(693,508942496047562769),(694,307042983687456031321362907180),(695,13429788191944442740780),(702,1135039063399170220),(703,13503521126143398363182),(707,77380144799410672119685280),(712,508942495577800721),(713,77380587570812985120686244),(714,1144007224353341494),(718,9408979015304142626978),(721,1080995317645164718),(725,34156176231221088620085280),(740,7969682571958501515287),(745,1148557009039925461),(780,69825297096763),(781,9445881521099398504670),(786,1148555905367113890),(788,37782953708079925550268453),(794,8301755493232384573575),(797,77078171598925695356076152),(799,1153060608667254972),(801,9408812373322977894598),(804,17614319690372888063741565640496234533),(811,463918595878346759),(812,9445881522749001294014),(814,1153061708313116862),(815,314470321470415540720478142508),(832,2150190460839210870385628521054212),(835,17614360195764928077432756408097587204),(836,53332018872340),(837,1769950938648330244),(838,1787965337157812228),(839,414377898519330836),(840,1751958533056086060),(841,1823994134176776196),(842,1842008532686258180),(843,56630687752199),(844,38387564200849228427698231),(845,69825498636355),(846,3350797),(848,508960088569397265),(849,7969961801733610045576),(851,9445881516150522241214),(852,9482765964655509372982),(853,3350807),(855,7674777876553801015432),(856,1319590975911280644),(858,77380587624842982482444384),(859,860257355400274014),(860,3350823),(861,1769972931565568044),(862,14352044320389790793794),(863,1783483730447679532),(864,14499618272979467206722),(865,1819512527466643500),(866,1842030525603495980),(868,3350833),(870,38085074315869460290191404),(872,3350847),(873,80273342496875),(875,3252549),(876,3318085),(877,3099395315889445421062),(879,3252551),(880,3318087),(882,14794766178158820032578),(883,14942340130748496445506),(884,14610298737421724516418),(885,1008899235531980854),(886,524340),(887,65289927291495658212761735),(888,277330608654923736974124138512),(890,14905446628856175190060),(891,3318097),(892,981901280825409620),(895,92368775725188),(896,1026900988382969956),(897,1008899235531980864),(898,5192928284428498160184473341567138),(899,11342110805),(900,2271899778577775274351287710793772),(902,864775251229179968),(903,954843394345042004),(904,15053047628335000698926),(905,864771401797632064),(906,1134987379439861884),(907,1143994578694602878),(908,1080944183911415920),(909,963850593599782998),(910,819735405523927094),(911,1035908187637710950),(913,567041827846159126976353247292),(918,16174612582),(919,83572682702980),(923,81917978779698),(927,9445818456959310536864),(933,138554573168781),(934,1008926177124515936),(946,7674633757517434462344),(948,4685909891720273322016),(951,9445881522749001416767),(953,127008023158934),(955,810728206269186100),(962,119989097627488584571437060),(971,9335065928322052685958),(978,626471413061253009550160543838),(986,2150098844208105591415719610859524),(993,68726725025851),(999,2576128490155799620174094440783916),(1000,1117012568181407864),(1007,1080924390957080656),(1012,9408979014204631015586),(1013,35737685065760),(1020,572024230267854903),(1026,1148541615004549255),(1027,119860593524888),(1028,77380587633871627382128813),(1030,633901773896676373164203933900),(1031,1139534415481462938),(1032,32989040254996),(1034,16174612600),(1035,77380661434355418943291554),(1036,15369306214),(1037,9002984002597694365765),(1038,633901773896676362166604251298),(1039,140200551743650),(1041,1116972980930379896),(1042,1080983771162443888),(1043,959359089875525766),(1044,5192928284428498142170623514230958),(1045,8302034753243592204433),(1060,10200989748),(1075,454899300049461268),(1089,8855473082259450224692),(1100,463924093772251215),(1101,69827377741886),(1103,68725181653069),(1104,69825297276990),(1105,77077323026176458423279776),(1107,572024230469492798),(1108,1153061708313116883),(1109,572017629976780822),(1110,51682885394454),(1111,34088551882774),(1112,9445881522748330311893),(1114,9408839395470833500310),(1115,1148536666665402521),(1116,84122774044758),(1117,9002984002601855647877),(1118,69827377766453),(1119,10268639296),(1120,71334740609271974425428032),(1121,495452589698629654),(1123,12147957824),(1124,60480052568134),(1126,98966314680372),(1127,977380085454241844),(1128,9408979022452780179644),(1129,563017029805056045),(1131,11342643300),(1132,1245284),(1133,977373488384573524),(1134,311992929939422362203423604802),(1136,77077323035185857238147232),(1137,1148541614803321025),(1139,12080578612),(1140,10268639284),(1141,508942496181780497),(1142,119307280056404),(1143,65288635762665729982890036),(1144,12885721152),(1145,977386682524008512),(1146,10268180534),(1148,524342),(1149,9003024536647971258573),(1150,69827377872990),(1151,30240126828564),(1152,1108009217821393049),(1153,572017632124526614),(1156,572025878327337013),(1157,391858251249369095),(1158,69827377872958),(1159,9445881522748867313852),(1160,1468229559052197894),(1161,572024229194113079),(1162,572025878461554743),(1163,15033368672),(1164,9408979022453115945148),(1165,2435213424755130548228),(1166,990910679573176468),(1167,9445818456959310102681),(1168,105007722922016),(1169,756688860037677108),(1170,9445872508951536042172),(1171,139104663568468),(1172,106114952929332),(1173,10268180532),(1174,139104663273524),(1175,8855126288044705611828),(1176,572019281995890736),(1177,262470492037476332793191841836),(1178,77078356138432821710004386),(1179,968383332164452484),(1180,9445872513898734330044),(1181,4685909891719199383574),(1183,633901773675207329297907171490),(1184,117658012532788),(1185,572019281996005438),(1186,10268098612),(1188,10268532790),(1190,6641553030194527731764),(1191,9076770979995400429718),(1193,1013428677844189334),(1194,35738154827793),(1195,69825498669118),(1197,77380587521269540660576461),(1198,9445881507353825247385),(1200,572019281996062790),(1201,121504558719036),(1202,118211795656837),(1203,563012082607030332),(1204,74357940935342691024781490),(1205,972861642219094161),(1206,121504424476732),(1207,69827377725500),(1208,571992890495352870),(1209,45633759518740),(1210,9445881522749001547998),(1211,544758907138954726934582444164),(1212,11990861078954968186946),(1213,563012082606768164),(1214,572010484829143110),(1215,463901001477644326),(1216,34088551882790),(1217,55531042119757),(1218,69827377856604),(1219,571992890495377446),(1220,572008834085085206),(1222,53332018872373),(1223,8855464076159572877366),(1224,508960090515308561),(1226,3006791),(1227,563017029805252677),(1228,67623992074260),(1229,563009333827764284),(1230,68725651431484),(1231,73752444949314404689027219),(1232,69825297104947),(1233,53332622876704),(1234,4827785482278566801817606686490711),(1235,34156250018197383458308128),(1236,9445881522749001547966),(1238,9002984002601855197205),(1239,563017031214735452),(1240,4888617841905886818996068230266896),(1241,563000534983155732),(1242,9003002017000365522965),(1243,1144031964371361887),(1246,8191327264457945718919),(1247,9076811516241478590614),(1248,563017031214342189),(1249,9408924968811622957209),(1250,67626274054214),(1253,8301796029477522948244),(1254,572024230469492830),(1256,5030607103040759261315188863074440),(1257,62129655373895),(1258,74357239914028594649227462),(1259,9076811514592278274246),(1260,972895730301067411),(1261,9445881521099733999809),(1262,60480052568102),(1263,69827377668156),(1264,631425893449098665299034153170),(1267,9445746396616225038496),(1268,9445872500154570481824),(1270,9445746394417134698656),(1271,77380144799408473029337248),(1272,563017031214735420),(1273,972894627433259077),(1274,8302021240249378193558),(1275,9408852906269715513494),(1276,9408852906269715611798),(1277,572019282331623472),(1278,9408965512753543241791),(1281,1139516821281816738),(1282,1135007166018068534),(1283,77380661402821421431185430),(1284,262473514794756239832709087236),(1285,9261364533069014925476),(1286,1747442840008957956),(1288,563009333827960868),(1289,1080994217999302821),(1290,9445881522749001416894),(1291,869296994543485073),(1292,123314603042287727034376258),(1293,307042076661112988414421516332),(1294,47832917008403),(1295,1148557009912430780),(1296,69825498669088),(1299,7674777876553801015436),(1300,140204712845505),(1301,1139531666433941652),(1302,46733606690866),(1303,7969930302377627287687),(1304,9408979025203169960124),(1305,1148536666665402575),(1306,1139529467276443853),(1307,981897982156210240),(1308,69822679752751),(1311,130299712094288),(1312,9445881489759759892640),(1313,508960089911697440),(1314,7584178256),(1315,12214632502),(1316,122060287959175),(1317,563012082607079492),(1318,138553766846531),(1319,572025879736918076),(1320,4612194980717128228900),(1321,9003002018649834405909),(1322,8389484636),(1323,1108004270019068039),(1324,972895730905170070),(1325,68725651284027),(1326,8389361723),(1327,9408965508355497582782),(1328,69827176046639),(1330,127008492937429),(1331,1108007568553975958),(1332,9408979023553701462238),(1333,1153061709319749815),(1334,7181475876),(1336,572019281391763503),(1337,563000535318634528),(1338,56631425687559),(1339,3800484178484821090336),(1340,59380540940324),(1341,463924644199129120),(1342,1153061709319692471),(1343,1459212464192790532),(1344,59380540940356),(1345,8523702366),(1346,69825297129531),(1347,1157494381789184064),(1348,3431436709216217350150),(1350,1121517267924459668),(1351,46733606707253),(1352,125908511531156),(1353,76170185763930494244798588),(1354,9076766462650871070886),(1355,972895727079120967),(1356,5435913577717680563731221784428548),(1357,7181475908),(1358,69826370846779),(1359,9335178535359059173437),(1360,623995532539951399431013286036),(1361,9408979022454189686972),(1363,76473782561602588071436305),(1364,981902380337037398),(1365,972895731106373767),(1366,1153061708313116865),(1367,633901773896662832675353378978),(1368,68727664812097),(1369,122408425186410819356295234),(1370,119688342092277903713206338),(1371,1121518367436087446),(1372,62128917299217),(1373,1004420928095387712),(1375,68725987065921),(1376,486444291670548557),(1377,77380661434355418943291456),(1378,2150158273189152981948456065581074),(1379,68726725247067),(1380,1108004270019068111),(1381,1080995317645164735),(1382,633902378470248625024578281678),(1383,7969930297429825085575),(1384,572025879736934462),(1385,9445881522748665798861),(1386,7674638264415596716172),(1387,1004372544080191591),(1389,1157564208629153856),(1390,1468220762757849127),(1391,2028404388097684947838993942331398),(1392,463906499438460975),(1393,463901001544548359),(1394,7674638256168252850309),(1395,12885819456),(1396,563017030878896181),(1397,53332622876737),(1398,9445746397715736682656),(1399,1153045214162182304),(1400,9187451443338951557268),(1402,92369245626500),(1403,76473782561672966145056988),(1404,8302025743848535875744),(1405,9335065929974743072916),(1406,131957302001805),(1407,563012082606833724),(1408,4612194980715181908021),(1409,4612194980716792520757),(1410,130298906689604),(1411,74357129233564152391721113),(1413,7785255666367503343748),(1414,16912310364),(1416,9003002020299101733012),(1417,9076770979996407218326),(1418,97314363261036),(1419,1031448024491663570),(1420,1148557009912316094),(1421,454892702778163205),(1422,631424986976139917556459077794),(1423,9445818456959444770976),(1424,52232909922324),(1425,9408979023553500029150),(1426,1153061708312993982),(1427,1153061708514320574),(1428,9003002018649834406021),(1430,571992890830938160),(1431,9445818456959444811989),(1432,549493036112338997),(1434,69827377725505),(1436,53332488618001),(1437,9445881516150320775343),(1439,1148557009912447198),(1441,62127776063527),(1442,1139534415213011140),(1443,18777495625973433720823837405930176548),(1444,1153061706366836926),(1445,1040455223679320279),(1448,8302025742199402438809),(1449,69826371084375),(1450,9445818456959444811991),(1451,30830486412040401280090116),(1453,35737685082132),(1454,2576128491667288936085707345477676),(1455,12953329760),(1456,53332622811168),(1457,7248584771),(1458,35737819324436),(1459,139102651064525),(1460,8892344075504718643360),(1461,508962288599408688),(1462,9335065929974743187604),(1463,9076770979996205965462),(1464,83019436843090),(1465,9002984002601856114836),(1466,14462751783887676211216),(1467,562985691710398496),(1468,131398552535110),(1469,65894058146388948185825332),(1470,30830043577577798159613956),(1471,9076798002144061571207),(1472,1080994217999245484),(1473,262463237744553761983627837444),(1474,1121518367436087431),(1475,1747451633954234372),(1476,9445746396616225063119),(1477,152464114477142015958780054190553332850734),(1478,633902378359595187678180262094),(1479,4686035998007800373303),(1480,567041827846159105529970335794),(1481,81917643235378),(1483,32038674285319895036256262),(1484,572017632325853246),(1486,1581237),(1488,247607957346947703477347958790),(1489,572024230469533775),(1490,105565801316527),(1491,119687567288493311217205314),(1492,68725181481013),(1493,17614218290707897049534109230584750124),(1494,8744770122914773704864),(1495,990909029164458132),(1496,120960574496901),(1497,8117540287063663362181),(1499,423386199232012307),(1501,572008833883758630),(1502,1035947774888738918),(1503,9335065929974877429893),(1504,139649319157872),(1506,454910295165779973),(1507,55531914371117),(1508,2251609936497372893390938420232236),(1509,32038674276312695781498884),(1510,98966247743509),(1511,999917878962077849),(1512,981897982156111924),(1513,18777597050402363529304283675741339692),(1514,69827377856572),(1515,572017632124346423),(1516,4686036006804967137335),(1517,21104030009139818081447655068085469228),(1518,18611342099260499994968268333807706157),(1519,572010485164728400),(1521,2292182188181463838263381710028846),(1522,116004651442196),(1523,9003074083391570214949),(1524,810742502202318997),(1525,572024229798355023),(1526,8302025743299115614368),(1527,122407539720160235898421252),(1530,69826370871355),(1531,68726725271643),(1535,2150158270771006118243477641109550),(1536,563012080190865453),(1537,508967236401504301),(1538,571992890830938144),(1539,62128917159968),(1540,32040297616812779986280454),(1541,105007723020320),(1542,1013431976379195575),(1543,14905541226988472623148),(1544,4685981961960171290686),(1545,1153061708514443439),(1548,689104075006558272),(1550,1842001937495810054),(1551,91816603738182),(1552,68725181521973),(1553,16912916604),(1556,53332488618049),(1557,14905446628856040955950),(1558,563009333223759925),(1561,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716672,get4 s2716672 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716672 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a22ffc3771019 0x99c15046598cb2 0x17fe2ff863884cf 0x2f4a3adc1e51855) (w 0x12d41ee48298b0a 0x13da25ac2d301be 0xbc1be463b8c76 0x20de2f58a3086fb)) (q (w 0x2efa42cc42b1695 0xdb454448738846 0x221e33889da90ff 0x15b2415c1451055) (w 0x181458e456d834a 0x225e042891a9117 0x27244ec2f116ad 0x17e419d409d8422))) (q (q (w 0xcee1778a088423 0x2f8a1f9c54907e5 0xbc434048a58a92 0x20a62a588288d03) (w 0x2a72459c17512fd 0x29b45a348c5856a 0x2761ed809c9197 0x201a46ac28f1751)) (q (w 0x239626b88df899e 0x13ca47bc2cd155d 0x2bba482c4bd091a 0x9443a149078276) (w 0x1ac40b041218242 0x4862a181208d63 0x44a22acaef08a9 0x115248dc61f091a)))) (q (q (q (w 0xde431c44558276 0x4860908258927b 0x18ea12cc9950afd 0x1314576457f829e) (w 0x1ad42bf81f90c77 0x1c120fcc85d0cce 0x15fe33185fb0be6 0x230c2928039112d)) (q (w 0x7560ea865c8d6b 0x12ec402801916f5 0x123425e84f68e0b 0x110c09d8455100b) (w 0x230e1da8af8912f 0x4824a3c2b10f21 0x173c31e412180a2 0x58c11a45cf8bba))) (q (q (w 0x113e06e844e82c7 0x1ed24a5c0cd0669 0x1ed6433821f02be 0x1b9c488844d0819) (w 0xef427a48678dc2 0x123c24b84469223 0x256602b804e92a3 0x23424afc1310e41)) (q (w 0x7d449f497f8b3a 0x2024458493f85d6 0x1392404c5f10c3a 0xcc44ac498b8ed2) (w 0xe445e443318302 0x104c48183d91142 0x12ac5428b61081e 0x15642d387a492b3))))) (q (q (q (q (w 0xb743ad82e08f4b 0xacc238475b981e 0x131c03f81289327 0x123424a86f8932b) (w 0x171418385109357 0x135c2678bd08a23 0x26ee0f58c0e9373 0x271e13a82850d85)) (q (w 0x26ee16e89bb05c5 0x12bc1ec861708ad 0x9e414586c288af 0x28d42ef8af6895f) (w 0x63461545738ae6 0x13a0c6c75b1376 0x684171404f80aa 0x1d0a02ac27f043e))) (q (q (w 0x27a4403475b8a6a 0x2d7c57788051393 0x104a4e7c67909b2 0x276e068822f007a) (w 0x118a4f1c3990a51 0x6417b4463886a 0xc6c18b8363002a 0xbc4179840c862f)) (q (w 0x279629a878e85e3 0x1e724f5c5430f1d 0xa404849ff8a6a 0x7945be402f805e) (w 0xcd4596898701a2 0x28060c38528930f 0x2eda2c8c5910e41 0x17044c943db87b6)))) (q (q (q (w 0x7b419887249327 0x4bc19887389413 0xaa416d82dd1412 0x1bfc0718181046a) (w 0xa04304821b040e 0x2ac05f80c5048a 0x7b439240e38eb6 0x5143f587a7040f)) (q (w 0x2b43494331825a 0x1bfc09d86348c13 0x1d6c06f82451762 0x38c5b683e30926) (w 0x27fc3ad812111da 0x1d6c120879281c7 0x23d2071c0e30a6a 0x38c4f24635844a))) (q (q (w 0x1ce65b2871c81c7 0x96a4ffcb650fc1 0x282607182d70a6a 0x1c4c507c2530dfd) (w 0x54295891a9447 0x19e427e814f011a 0x3dc511853504b6 0x2fc21c84930be2)) (q (w 0x2824071875b018a 0x10140a7831681ef 0x3ec01487130cf2 0xf841f18afb0926) (w 0x3ec02d843916da 0x282407b813b0872 0x37439c40298eb6 0x3de05580bf018a)))))) (q (q (q (q (q (w 0x282638e83350e2d 0x3c1cc8a0104b5 0xc7427a83731412 0xb5c20784110946) (w 0x2bec06684930276 0xf8c2f183d10bb2 0x10e407b8b6d07c2 0x1d6c07180dd0eb6)) (q (w 0x5cc4f140f78052 0xdcc104822f001e 0xb0c27a87cd0e1a 0x103c20884a3063a) (w 0x2bec249813b019a 0xf842f183d10bb2 0x3dc07a843916da 0x3d6014875b01c6))) (q (q (w 0x35c06e8bb10eed 0x1d6c01480f50926 0x3d60558b648053 0xa0440880b3130d) (w 0x145c07bc335019e 0x41c430885b010a 0x1d6c01487bb0fae 0x124c48f402981c6)) (q (w 0x41e09d80e38cea 0x1c42014c75b0052 0x15d406942c38d8a 0x34e31e863f0c42) (w 0xfea1b9c0b31635 0x1c462f8848f07c2 0x2342366c28b0d99 0x165c5018807091e)))) (q (q (q (w 0x16663a085f10b32 0xb1c2cc88e50cb9 0x24d432e459995a6 0x111c4a884cf11a2) (w 0xb1c5938ad30be2 0x197249ac25311cb 0x123c26788b10b6a 0xb1c593893506c6)) (q (w 0xa822cccad30b32 0x119c404863d0202 0x196c51b85d9091e 0x2b4c24285f1164e) (w 0xedc2dd41018c3a 0x15d42cb890f035e 0xb34247819d146e 0x12146098101103a))) (q (q (w 0x85c2f885990ee2 0x294a242cad30c3a 0x22b4207821b07a2 0x24d612987628b6b) (w 0x56a4c3c48f100d 0x16ea0adc29d057e 0x1f320d7c575035e 0xe5c0d742bf8502)) (q (w 0x187416a881c835f 0x20341bd83fc8aeb 0x16ee30e85f11162 0x9924f1c5df07f5) (w 0x9962f884030156 0x280628a8be90805 0x181440b81af12e9 0x135c60941af8b2e))))) (q (q (q (q (w 0x282621e8a34902f 0x124c21c80c70b75 0x5417b83fa8b77 0x31405f808d06c6) (w 0x101427e891b0bbe 0x17c421c81470226 0x51c0a741138926 0xcdc29444058872)) (q (w 0x1b6a0bfc59f02fe 0x4844088697015a 0x257219bc4ff0a1a 0x17c430e85ff0872) (w 0xed4279459f8926 0x99c2d1865c8db7 0x27c06545a3974a 0x124c20281129237))) (q (q (w 0x28961e084f29447 0x9c45c94a31886a 0x28ee2f8863d07fe 0xbea51ec3bb1711) (w 0x2e9432c4a5386c6 0x17c448c880904ce 0x131c27d4a638926 0x135c12a4a6d8776)) (q (w 0x2a26267816694df 0x1e4c3b388e50f59 0x3ec1f18b0a91cb 0x2ac0668a8b87fe) (w 0x34c13888110b6a 0x4e421e85f11762 0x80c03486ae81a7 0x138c1db81310e4a)))) (q (q (q (w 0x4e4069846912a2 0x34e25587670e86 0x34c1dbc8f50e85 0x34e3c988e50f1e) (w 0x1d0a357c2410e85 0x1e4c0698aa58496 0x10f45d88a8a81a7 0x37406b82f69517)) (q (w 0x2ec421e8a8b07fa 0x34e069879c955f 0x28ec59383e1088d 0x2b4c30e85f10aea) (w 0xaa42934abd8ece 0x2b664a88b270502 0x2af4579c43d0e85 0x2af610487ad15b2))) (q (q (w 0xb4c5358b2704a9 0x2af43d6879115a6 0x205c47b425581a6 0x2a2240bc61d164e) (w 0x2b4c40b844712a2 0x9543b387ad0f1e 0xe4412c832684ab 0x8ac4be851d039a)) (q (w 0x34445086531342 0x966255893b0562 0x13fc53c8a7b0c91 0xacc2b6852f0f42) (w 0xa0451082dd05c6 0x2a14541869b0c4e 0x4cc2558b610b4a 0x1e3c11d8742864f))))))) (q (q (q (q (q (q (w 0x169412c83270f22 0x1e743cf80d304aa 0xa6c1888a0081a7 0x24942ee85df053a) (w 0x9562b885f1023a 0x1fc1df8069012d 0x4c43a187250406 0x11a44a884e3025a)) (q (w 0x1e4c47284ab04aa 0x6e4012420381a6 0xc441324255812a 0x100a132c11d0bbe) (w 0xc442f885930442 0x4742ef85710f1e 0x2c9a08ec265124a 0x1eb44a881331816))) (q (q (w 0x1eb2110c11d04e2 0x15c42f88221121e 0x884255834a8443 0x34c101811d08d2) (w 0x11bc4bc40d38f3a 0x128c27184e514fe 0x29ec286815f0582 0x1e8427f8a79066e)) (q (w 0x1e4c3d6878f12fe 0x1e543cf87670f46 0x9c42f881210c4e 0x6ec0c283650ab2) (w 0x1c9450b8ad4823b 0x1e4c14a8a030262 0x474101c12d0ece 0x6ec0c2838306ee)))) (q (q (q (w 0x1f409e8094823b 0xa545018725142e 0x1d9c3d387931322 0x6141c183770956) (w 0xe0c101811d0376 0x2560dd818506ee 0x27343d08a090eb5 0x1eb425587a7088e)) (q (w 0x18e42ef860f0c3e 0x2562f880951162 0x34c04a829b0f25 0x2040a18024812b) (w 0x139439283a5142e 0x4763b383571322 0x285c04083b90049 0x47409681310e4a))) (q (q (w 0xa7450187a10eb6 0x1d9c3d38793139a 0x183c3d684ab06ae 0xd5c406861d0c42) (w 0x25606980950be2 0x47616285a11649 0x1c9450b80810049 0x13840968131074a)) (q (w 0x280c08e89b709c6 0x1e4c4a88295053a 0x125c23484070ece 0x290204ac0950103) (w 0x4f4513411d825a 0x139c1d283af0e4a 0x6140d981bd023a 0x23441bf846912a2))))) (q (q (q (q (w 0x6ce3d385f1121e 0x1c920a1c143127d 0x1d9c2f881431572 0x194415487430f4e) (w 0x1eb42f8863d0c1e 0x50e20381b3136e 0x1fc03482e5012d 0xe94392874303f6)) (q (w 0x138c270812d0262 0x26dc0a1846912a2 0x101c3b387930366 0x25606980950be2) (w 0x1a41e884830685 0x1d0c0a1ca09087a 0x1874458880d06f6 0x17c43d387ad040e))) (q (q (w 0x6ce27283a505c6 0x181437386f50f21 0x1294406865b06ca 0x7ac30e84a30952) (w 0x1e8c3d387ad0366 0xaa417185f10f2a 0x34c04a827105ba 0x1e420d9c0950266)) (q (w 0xea453589330556 0x1e8c3d387ad03d6 0x12940fdc1c50f2a 0x138c27384a30952) (w 0x4cc13882e305ba 0x34c04a81b308d2 0x80e5a986e68367 0x1e9c17189bb0b52)))) (q (q (q (w 0x1a6c2728b610ed2 0x6cc09984ab1506 0x6ce069809504e2 0xb8416e81e5138d) (w 0xea43c886e70dea 0x138c2738a6b094a 0xe1c0cf813309ae 0xdfc2348951030a)) (q (w 0x17c430e890f0c7a 0x6163d387a30f2a 0x219c1ec803b12f9 0x67c4ac8c0f1266) (w 0x1e444d2817d033a 0x244c15485810f42 0x1884328864d139a 0x173c18285e10c1e))) (q (q (w 0x11a43d287690c7a 0x1e5427184e516c2 0xee54287a30ece 0x6143d689b70266) (w 0x6cc2f884070f4e 0x204204ac0d3012a 0x26a43c885d9136a 0x87a0bec5f11586)) (q (w 0xf840d084030156 0x16842d7844703de 0xc44364817d0b02 0x139423783af1432) (w 0x1e8c3ca85f109c6 0x7043c987670fd2 0x5f645885770ab2 0x86405682611741)))))) (q (q (q (q (q (w 0x82440886970b02 0x5f425182c10cba 0x1e8404088b10ab2 0xa6c3f4859d0f1e) (w 0x1e4c3d68a03053a 0x189c3ca87670f4e 0x25406982710a06 0x20440558aae82fb)) (q (w 0x9043c88081030b 0x1e4c14d878f0e86 0x4b413885f10ece 0x2c54175417d82fa) (w 0x1c9432e813d0b02 0x139c27183af0946 0x16bc26b82f4833f 0x25440cf811d03c2))) (q (q (w 0x243c468855908d2 0x1e9c3c987ad0fd2 0x34c0be85f10ece 0x5c42c9411d812a) (w 0x4f412a8ae50aee 0x1c9418881f500fa 0x12ac2728991074a 0x20414e87671406)) (q (w 0x23d20b8c7930536 0x5c40968743030a 0x1e4c14d878f0102 0x9c42f887670f4e) (w 0x5c61e88b708103 0x47404a80d30101 0x10f43ad87a08103 0x177c30783fb139a)))) (q (q (q (w 0x17c427184690c7a 0x1e3a0bec4ab0622 0x5f43d3419f954a 0xc4421e83fa82fb) (w 0x254069817c8367 0x18f20bec081023a 0x25f20fac5f113c6 0xc74110c11707a2)) (q (w 0x1a403f83430702 0x13841d283af0e4a 0x10f40fa846912a2 0x7d609684ab0622) (w 0x1d0a0bfc17f0029 0x25406987a703ea 0x2060be8081023a 0x111a08ec0d30f4d))) (q (q (w 0x1c4437f83430656 0x2ec5d880690286 0x11a41d28311087a 0x22c20a1c4e309ca) (w 0x16042738469147e 0x12a4252865d03f6 0xb7415481430946 0x34c3d682e3040e)) (q (w 0x4741388081012a 0x50c103417d8e86 0x1d0c13884ab05c6 0x474040809502fa) (w 0x7520bec0810266 0x1d0a0eac20503ae 0xe940ea8025026e 0x4cc26b807f09ce))))) (q (q (q (q (w 0x15dc23489510e4a 0x243c31e8aa70af2 0xb5c2f887ad0c3a 0x5f4040809501a6) (w 0x17c401d4025823a 0x47401281330956 0x963ce808102fa 0x29c201dc7670309)) (q (w 0x2c6c34984af056e 0x4e401d8aaf0156 0x8244ed83db0e86 0x1e8c3b3879f0f2a) (w 0x101c4db87ad0f26 0xba404b403b91ea 0x1c9403f80690103 0x138c1d283af025a))) (q (q (w 0xec234895109c2 0x19a44db85f10e86 0x1e4c33b87a7080e 0xee03b84d9004a) (w 0x2ac04ac137155d 0x34e14087671022 0x82c06c82bd0435 0xe9c499843d1762)) (q (w 0x2d8427184e508de 0xa0409987a30f2a 0x1e44138a8a81b3 0x128c09b80df0252) (w 0xaa4069879101b2 0x1fac16e81e503d6 0x4cc3b3878f0502 0x1e9c2f88aa70e4a)))) (q (q (q (w 0x187426c80250cca 0xb740f586f481a7 0x1d9c04a40d985c6 0x31c2f88aa70e4a) (w 0x187433287a701a6 0xec26c80250f5a 0xb745ee8c0e812b 0x9644a2828105c6)) (q (w 0x13942d287690dce 0x12ac510868316c2 0x9430680950c8a 0xb5c3d1879509b2) (w 0x271a04ac03b0266 0xb8c1708791055e 0x25c07d81e101be 0x1a403f843d0702))) (q (q (w 0xea439286e7026e 0xe9433287a7154e 0x139c1c384a5136e 0x11a4319895109c6) (w 0x942f88407012a 0x4cc3d1879509b2 0x2a2a01dc7430076 0x25621e83ff02e2)) (q (w 0x154a040c0790101 0x276a069c2f107b6 0xbc434a80d3115a 0x11fc27040d387b6) (w 0xc7c464411d8752 0x50c3a141298b0a 0x26dc01d89910e4a 0x19dc3d384070cd2)))))))) (q (q (q (q (q (q (q (w 0x50e26c80250f26 0x111a0b8c2291205 0x8820bec3c30772 0xd0c040831d104e) (w 0x4c4392806902fa 0x1c4421e8311025a 0x19a4188843d0f5a 0xec26c80250f26)) (q (w 0x138a040c7430286 0x1c620a1c4a508de 0x1a402d801b075e 0x103429b831d0686) (w 0xe945d881b307a2 0xc4427184e508d2 0x9200dc0bb087a 0x1a0a0c2c4d9041e))) (q (q (w 0x74a0eac2d70a6e 0x1bd441481e502ea 0x1d41428275138e 0x1e843c8869701b2) (w 0x4dc34f852b096a 0x1e8c39286e70d82 0x6146038aa7010a 0x12a40ea861d0cca)) (q (w 0x17c40a1801b0946 0xec26c80250c1a 0x1a0444e401b8102 0x6e00d8742804b) (w 0x6a01dc5370f4d 0x2eba00dc0810266 0x19dc2cc40758622 0x61600d89350103)))) (q (q (q (w 0x20420eac5410035 0x2862087c10f021a 0x75e27284e308de 0x1dda0fac58316a5) (w 0x2cc28841fb818a 0x8160ae821f0432 0x2002107c2530035 0x2a6c3614221890a)) (q (w 0x68415586931742 0xb7443f801f038a 0x824408821905c6 0xb740e28b8a8453) (w 0x95651082810fd6 0x1f1212cc13311e9 0x34c0eb4261849a 0x82455780ab1636))) (q (q (w 0xebc395892b026e 0x1dc43fb87f30ff6 0x75410780850be2 0x34e271846909ca) (w 0x8244ed82810451 0x34c1ed84e3010a 0x1e1c4978aae83af 0x254126876a8453)) (q (w 0x151c4e342658be2 0x1f0414ac6e701b2 0x8a41d38265018e 0x8a604285f10242) (w 0x9841d7824d0e4d 0x6c0a18229026e 0x138c2348b6109ca 0x34e0ea80d303ae))))) (q (q (q (q (w 0x1ca20ebc2450fc1 0x33407d8245026e 0x8a621e806d0b6a 0x86c10589491265) (w 0x7140f582290156 0x21414087eb05ba 0x75c1d383af128a 0x11a406988f50286)) (q (w 0x17c427284e316c2 0x92069c1d50036 0x744ed83a707b2 0x824270840f0826) (w 0x24ac23480cd0e1a 0x1dc41ed809512d6 0xe940c4401d8fee 0x1c4c087807909c2))) (q (q (w 0x31c06280bf0f62 0x1fec395811d003a 0x4b4099813111e6 0x83c00d85f10242) (w 0x34c12c80d303aa 0xa040598810803b 0x7429e801a804b 0x19942ba8100803b)) (q (w 0x1e1204ac7710be2 0x152c3ef40cf819e 0x271c06c40d38a92 0x47612987fa8203) (w 0x1fd20c4c6691559 0x20404a41d784a6 0xdc17d4081842e 0x2b41ff869507c6)))) (q (q (q (w 0x72436688110156 0xdcc067822f045a 0x12ac23f8ba706aa 0x11a410484a50952) (w 0x23cc3f987711762 0x20408e8a4504a6 0x17c409084e708d2 0x20600e80850036)) (q (w 0x25633281850441 0xaec10282631531 0x8bc11681c90d9a 0x1a7436b8373019e) (w 0x1fdc50c8ba70da2 0xebc1d482530fe6 0x214090808109b6 0x25408e8209094a))) (q (q (w 0x20600d801d0956 0x414257809d0d25 0x7bc5b5409d9022 0x1a540ae86c706aa) (w 0x42c05682190d16 0x1a5c27f82cf013a 0x2761048373148a 0x4c404e853503ad)) (q (w 0x20426f82530fe6 0x47425284a9010a 0x6c00e84ab012a 0x206495801b0a7a) (w 0x28ec16e85d90edd 0x1994551843d04e2 0x256104861d0be2 0xabc15581a10d89)))))) (q (q (q (q (q (w 0x11fc16e821906aa 0x34c10487eb0502 0x12a42518085012a 0x11a4040801d094a) (w 0xeac5ba409589ce 0x21f404ecb8b0d76 0x2a6c21e881a81a7 0xea4499886501f2)) (q (w 0xabc15581a101a6 0x204416e82190156 0x82404287eb0502 0x17c404a81d50a7a) (w 0x7425284a90036 0x25604081330102 0xa52069c24d0f81 0x98406980f9980e))) (q (q (w 0x12a4042801b0a82 0x254040801d094a 0x2f02040c0810266 0x94c400813301f2) (w 0x21400d80811112 0x7425284a90956 0x1c423481188103 0x864055801f155e)) (q (w 0x1a7410582630436 0x1ca41aa8933026e 0x1f845538c0703d6 0x71412287dd0eda) (w 0x17c43f5828105ba 0x12a42a0861d010a 0x7404088f5094a 0x23d409989450036)))) (q (q (q (w 0x12ac04085950102 0x1d2200ec01b003a 0x189c543875d0b32 0x1d9450140718c8a) (w 0x1c84468813d00d6 0xebc23487490e82 0x20627284e3074a 0x16b423485591181)) (q (w 0x1ac04b409589ce 0xebc390813d03fe 0x16040ef8095074a 0x1d2404084a30312) (w 0x6c2f881210c4e 0x1c42d2875b0c8a 0x123c5884071803a 0xee4047880706fa))) (q (q (w 0x1d9403e80ab0786 0x9c414e8a031022 0xb1c0ff806b05d6 0x1d043a4895f0cd2) (w 0x6c038812d0be2 0x1ae00e8109003a 0xaac0d086971705 0x1d643ab80ad055e)) (q (w 0xa0440882dd0432 0xc09987eb004a 0x1ac3ad8209044a 0x205c46f4071803a) (w 0x1d043328ad302ce 0xc0a180f880fb 0x1d741d38081844a 0x1394271846900fa))))) (q (q (q (q (w 0x743a2806b0eb2 0x205c4c3407d80e2 0x1d043328ad302ce 0x23c040875c811f) (w 0x1d1403e84a30952 0x1c400e806b0eb2 0x250a035c06b0266 0x1d742ab858302e2)) (q (w 0x6c3ad87570a82 0x7403587630956 0x2852038c8f900d7 0x6bc1338807099e) (w 0x19945698aa31012 0x1f630287410be2 0x2b405986810d69 0x794361820b0436))) (q (q (w 0xa0437385a903d6 0xe9c04281430fd6 0x1d1c3ac807d0eba 0x1d6c3ab82d700d6) (w 0x13945b0801d042e 0x1f603884e308d2 0x2d84272808504a9 0x80a040ca851316)) (q (w 0x262c040818d0b06 0x1d5c5b0807d0ec6 0x743ac80850eb6 0x8e43a2407d80e2) (w 0x743a3801b00fa 0x102428f407d80d6 0x30741b840818b86 0x23e27385ad1686)))) (q (q (q (w 0x5e40f281c905c1 0x23e0478a190d72 0xc8c04789dd11ad 0x12942548759010a) (w 0x149401c808e812b 0x1d5c04080950822 0x1d64042801b0eb6 0x160425284a900e2)) (q (w 0x19943ae861d07ba 0x1ac3a384a314d6 0x7403e84ab0ec6 0xbea00dc0710266) (w 0x6c3ce401d801e 0xacc2c7864e80d7 0x1f60a0879280e3 0x10d424985f10ae5))) (q (q (w 0x28f448284468103 0x2414403408f8cea 0xf24040808e812b 0x23e0358493086a) (w 0x13f404688051779 0x124c0a384050872 0x1e7c4b087ac811b 0xc4438840d38f4e)) (q (w 0x10144f484470226 0x10d42498679028e 0x16ec2ec8a628213 0x86a089c66713c2) (w 0x248c14087b51326 0xc8c09d8aaf0156 0x1e7c08987ad01a6 0x1d9c3ca85f10242))))))) (q (q (q (q (q (q (w 0x10d424987a70f46 0x6c3ce81090f26 0x1adc3d640d3811e 0x1e442518667046a) (w 0x13d427e804b009a 0xa0419883431022 0xbec055826d00b6 0x1c443c785d90bce)) (q (w 0x4ac58b84630176 0x4243c980d30622 0x23c3d387671762 0x6c3ce84350926) (w 0x1e34557408f8e86 0x23e04787a081a7 0x6c3a9801b0e05 0x50439f4109811e))) (q (q (w 0x2b6c08387490233 0x47608484930036 0x16b209ec6791445 0x24cc452872b075a) (w 0x1c4c0ae8279009e 0x2ac05f821d0436 0x1f344e58209059e 0x5cc122813b0e1a)) (q (w 0x25844ee8b53063a 0x1fdc2498bb10252 0x1fcc3fd858309fe 0x44c495813d1002) (w 0x2140478439027a 0x273a027c11d0212 0x4240278749086a 0x42611f87d6809f)))) (q (q (q (w 0x16b45a1855d044d 0x3642e4822c823b 0x204405686930dea 0x8241d88281004a) (w 0x10f442d885701ea 0x9412687ba804b 0x2143a9854100da 0x214c34b808f009e)) (q (w 0x102c45540258036 0x1d4c01286ea827b 0x2b8a012c01b011e 0x1bd435f8693019e) (w 0x102c4a140cf8556 0x3d4069416792c2 0x59c4ff40d38be2 0xcd406689cb0156))) (q (q (w 0x124c09d80d30562 0x250a069c107044a 0x160c09ec961027a 0x5e612687ca82e3) (w 0x220c09e41858562 0x6140bc824d0f8a 0x23c083811301a6 0x9421c804f05ae)) (q (w 0x16f4205851e81a7 0xac4455864f0ca6 0x44c434886f0b06 0xb5c21c80d3020e) (w 0x252069c04f004a 0x20421a83c904d2 0x168a040c6750926 0x2024264880d06ae))))) (q (q (q (q (w 0x17c430e86671232 0x59c19a40958926 0x85c04a87630562 0x2563ae875505ae) (w 0x199c2648a311019 0x17c415887630c3a 0x8c358413d8926 0x29e454082db0342)) (q (w 0x174c48c855904e2 0x1d8a0b3c4930be2 0x4f450e816702e2 0x1d54040875d012a) (w 0x94042869701a6 0x3243974095809e 0x9408380808193 0x10e408985948103))) (q (q (w 0x9402782d7011e 0x2e92069c081012a 0x202416586590472 0x1d8c33386051232) (w 0x17c406987410e8e 0x124c02782d7011e 0x34e0408095004a 0x232c5cb81a113f5)) (q (w 0x27745a98323114a 0x1f742c189610252 0xacc12284ff0fc2 0x1bc08e4113855a) (w 0x27745a983230946 0x25844a181290276 0x9143f087dd0b06 0x1be24984390226)))) (q (q (q (w 0x1be03782450fb1 0x2e5c465815d0e89 0x21415682b30472 0x27ea089c7470eb2) (w 0x1c840f682df153e 0x128c27a812d027e 0x44c45389430c1e 0x2d4c191811d074a)) (q (w 0x17c44b0812913ba 0x13fc3ac8493010a 0x7ac4fd41138b06 0x1d7421a8112823b) (w 0x204069806f0eaa 0x214027808f012a 0x96047853d004a 0x7ac13f81ab13f5))) (q (q (w 0x1fd433c808c809f 0x943ab801b10aa 0x206333859e80df 0x2154047887b0a82) (w 0x23601287570036 0x1bc012881301ed 0x1bc12287da80df 0x2343ab810710ea)) (q (w 0x94047801b10aa 0x1bc12687be80df 0x14f40128757011e 0x14d40354025811e) (w 0x14d4012406b804a 0x41c040802880df 0x943ad801b0c1a 0x284c111401b80d6)))))) (q (q (q (q (q (w 0x5fc14b40298c82 0x41c01487670f2e 0x179c2f183e10616 0x2d4457d85d90bbe) (w 0x942f88439018e 0x1d0c035801b0926 0xc6c28a401b80de 0x14ac00d402982de)) (q (w 0x251c3d6401b804a 0x1aec1398218804b 0x5345be86b302be 0x287411680d10762) (w 0x1e8a035c2091302 0x1b8a037c8710a6a 0x148401e8325183a 0x152c0c7834f0a3e))) (q (q (w 0x105a037c06f0a9a 0x1fda040c3df0846 0x1062046c7c115d2 0x174420b408f81de) (w 0x3464b983f0812b 0x87a069c4c71221 0x199c56640f78502 0xf2458b85fe820f)) (q (w 0x1062089c48d0c3e 0x203c08d813d867a 0x53624684f309ee 0x20ec49383e10225) (w 0x4840a6884c8227 0x44e24684f30226 0x17ac1e4853b0bfd 0x13cc089861f091a)))) (q (q (q (w 0x9c41714113891a 0x1fac496414d8c7a 0xf2441c81ed029a 0x48400d87ed0e62) (w 0x212a0a6c48d0c3e 0x1fbc39981678ad6 0x44c0a683c9027a 0x9c4279813f025a)) (q (w 0x18f427b81410236 0x59a09ec61f091a 0x1fbc39981678792 0x18f4138813d101e) (w 0x504089814d0c3e 0x13cc27b813f025a 0xa040b3413d891a 0x106c3f787330f72))) (q (q (w 0x17442f984670236 0x44c0a6813d0b96 0x13cc30f8141027e 0x44e24684f7025a) (w 0x4f63f6801b0fdd 0x20720a6c603110d 0x55c2f441678ba2 0x10ac089415582aa)) (q (w 0x1ee20abc4b90cf2 0x1e620b8c7b70242 0x5fe09081798036 0x61600d81210e1d) (w 0x55e0ab823f0f35 0x1e620c4c23f0f51 0x90c0c4418d847e 0x62411f817e8313))))) (q (q (q (q (w 0x6c0c4415782ae 0xca420b417f831a 0x21cc0658b6c8313 0x1dec3bc83df0846) (w 0x276417b418d802e 0x21cc5b38aab03fa 0x55c1ef8423168a 0x8dc0c687990f36)) (q (w 0x12fc36d417f82fe 0x5fe11f817e831b 0x5fc0d5c1210f35 0x10ac0c4417f847e) (w 0xb5c03e4189897e 0x12fc57641af847e 0x27a422381d58856 0x8fc0ab8679035e))) (q (q (w 0x2ef20abc17f0856 0x1e620bfc8250a5e 0x9040ab41ab8356 0x2aa409086f882af) (w 0x105c2f18528835f 0x180c59141d78c0e 0x80e25c811283ff 0x252102c0b71021)) (q (w 0x94c22340958b96 0x754217820313d2 0x2e82105c679028e 0x1552107c5630ab6) (w 0x1a0a110c6030982 0x89e31f86410c3a 0xa92034c0690e4d 0x794378422984d6)))) (q (q (q (w 0x4843e941e383c6 0x1443f742438faa 0x1b14385856e84ab 0x48400d882e84b3) (w 0x178c5f3821e84c3 0x156403a81b30156 0x17d4317862d08d2 0x132c5e8421f8622)) (q (w 0x6c0b8426389a2 0x150c3c441718f72 0x5c00680130dfe 0x17ec331865884cb) (w 0xf7c2f8815484d3 0x9ae21784fa82ab 0x1bfa139c0070e2d 0x13040ff4297849a))) (q (q (w 0xa7615888aa83ff 0x1bfa152c2450dfd 0x4c00680170a6a 0x11a431842bb8f02) (w 0x150438c42bd87fa 0x87c38089f10ece 0x31c3bb821b0b82 0x4c00680170156)) (q (w 0x5c0098296843f 0x27cc31842c1801a 0x15043c3855b1602 0x1ddc07f87010ece) (w 0xa2421e821f0582 0x1e2c0a880510e1e 0x3400b8713030a 0x3fe13287410026))))))))) (q (q (q (q (q (q (q (q (w 0x54617f850b0579 0x5ec00483210dc9 0x1dd4314844d0136 0x9ca004c4ff0f06) (w 0x266c2b3800912de 0x82414f815f02a2 0x1c6c144870f0852 0x260098017001a)) (q (w 0x240bdc2a50e39 0x260098017001a 0x3400b881102f5 0x2ac004417b8026) (w 0x2962004c28902f6 0x123c1b183291172 0x1c6c5b384291456 0x5ee00680170026))) (q (q (w 0x5c30588110e39 0xbf210fc013001a 0x4c00680170652 0x105c269836284cb) (w 0x87c0aa861f04ca 0x17c4140817b0156 0xaec004878b16ce 0x1c3c21483df0e26)) (q (w 0x4c00b800d0e36 0x55629e86fe8013 0x3400b80090efe 0xa5c3b540098026) (w 0x4c00680170012 0x1dac14b87408013 0x5ee00b8013001a 0xa9210fc5770a29)))) (q (q (q (w 0x996009800d002e 0x82405880b90335 0x1c4c05b87388173 0x24009800d002e) (w 0x1d0407f817b04ca 0x3fe0f8825a8013 0x3520bdc0ab1021 0xf5c1f841f187ae)) (q (w 0x1d9a058c0b104cb 0x263a0800904a6 0xfc2139c49113cd 0x13041354297933a) (w 0x340aa426b8ce2 0x147a006c013002e 0x2b1a009c52115ba 0x1204318415588da))) (q (q (w 0xaee0a089ec854b 0x13da15ec37509ed 0x121c14b42c18916 0xb2e1f68630858b) (w 0x254a16fc3cb0545 0x201c172c42f01c2 0xd641ae82f906c2 0x4cc3a642f18012)) (q (w 0xd641ae836105e2 0xac438b42f18012 0xbd630586030e3a 0x108217ec431100d) (w 0x108218fc8b909aa 0xa043bb43219172 0xbe418f42338466 0x24301840705f6))))) (q (q (q (q (w 0xd6417e431f8e5e 0xbf6004836106ba 0xbec17c80e10839 0xd841ae8359100e) (w 0x1c7a191c2fd0012 0x128c19186071286 0x1c72191c31f0e2e 0x106430580cd1312)) (q (w 0xbec17c82fd082e 0xc8c18f87170012 0x10bc521874c864f 0x7ac20c89330e1e) (w 0xb84066838f0466 0x2b84116851f05ba 0x2a742e085bd08a6 0xbb43698583114e))) (q (q (w 0x201c17882f905ee 0x241b0835d06b2 0xc7c38b83270646 0xbec17c83208467) (w 0x8cc38f42f1880e 0xbc430586070e3a 0xd741ac88070646 0x1072119c00906c2)) (q (w 0x8cc17a88b905fa 0xd7417c8361100e 0x101c00482fb06b2 0x8cc5078a368467) (w 0x241ac836106ba 0x4c2e183ee85e3 0x109c57842f586de 0xc7e36f801285fb)))) (q (q (q (w 0xbc439743218dd2 0xc8e2fc83fa85e3 0x2704146815d1865 0xc9e21e872e851b) (w 0x57430984891051 0x9ec4f886310b5a 0xcc6147855b14f2 0xd0c1d285350e3e)) (q (w 0x17c438a880700da 0x14f4380832707f6 0xbec17c82f705da 0x241ac835d06c2) (w 0xa3c31843378dfe 0x1c0438a855b08d2 0xd2e19b85f50be2 0x150c4118185093d))) (q (q (w 0xd741b082f11552 0xcdc37f800906b2 0x14f41988700866f 0x32c0368343074a) (w 0x100419b84650e2a 0xbec17c82f705da 0x241a586ff042e 0x22e37f808b064e)) (q (w 0xd8417887071551 0x1bfc004835906ba 0x1a42045c08b0e1e 0x58438e86ad059e) (w 0x18540118bc70472 0x26bc54084ff0c62 0x1c0438f855b1422 0x1d34240853d0a6a)))))) (q (q (q (q (q (w 0x5a43878715086a 0x2aa42a18823030a 0xd841ac835d05e2 0x22c3bb86d30012) (w 0x6140ec872e830b 0xbec17b81690e1e 0xd741b082f11552 0x22c3bb800906b2)) (q (w 0x5a621d83fa8117 0x24ca045c08b0dfd 0x11d413e82910462 0x12fc5bf41858912) (w 0xbb625c8b7e8463 0x44a178c14711c1 0xa4431643278cce 0x1002198c6c507e6))) (q (q (w 0x6144f84337818a 0x156c30889851746 0x13fc0c88a76830b 0x2094007808a8697) (w 0xf04136801906c3 0x53c27e84bb06c7 0x53e220866b09ee 0x27c21bbc0790125)) (q (w 0xf7c17e437d8b82 0xe7c1d0841885fb 0x181c19989d48707 0xe462fc899e8667) (w 0xe421d0c4910b0d 0x158c318439187c6 0x8241cd43ab8522 0xefe1448954875b)))) (q (q (q (w 0xcda1e1c4b9007d 0x3041ff43378626 0x30121ecc5f907c6 0x227c27343db8512) (w 0xd7c24f43dd88f2 0xca400743ed86ae 0xdd45e841fd83fa 0x2f42201c459072e)) (q (w 0x1dda1e3c3c7077a 0x1e3a204c0e501b6 0x81c1df440b80da 0xe0c08f84fa881b) (w 0x2ad430b89cc8823 0x104e36e86df0d82 0x5cc18e894f0469 0xc82210c5210a3e))) (q (q (w 0x1afa190ca4314f6 0x7f420e431f863e 0xf7c5b38a67099a 0xf145e8443b81de) (w 0x68453c44418776 0x113a226c55f13f6 0x1efa232c7b7018a 0x11fe18e832d12c2)) (q (w 0x116424884c517a1 0x121620980128907 0xb5c3dd894d04d5 0x10265d8840884d7) (w 0x22d2257c4cd17a1 0x1443db426384c6 0x133e21784390f72 0x135e3a28431179d))))) (q (q (q (q (w 0x137e1ca81710806 0xe9427381331255 0x137c0c587bb08d2 0x14463058b0689bf) (w 0x2f4226fc4df0e89 0x127a294c3b510b2 0x137c1ba8bd1076a 0x16b408b81f68aa7)) (q (w 0x1984092858108ca 0x12ac3e58601058e 0x1d143d888cf09c2 0x1eec273812d0266) (w 0xf84245845d08be 0xfac53287b90aa6 0x1f242018469074a 0xd0420b41f789be))) (q (q (w 0x181c201832d08b6 0x1ee429484df0932 0x1f140fb87b700a2 0xd061e481f786ea) (w 0x135a24cc66f0c35 0x1ec226bc403065a 0x127c22e84990266 0x139c27084ab0f96)) (q (w 0x11a41d284d70f72 0x1eec0fb83750806 0x2f3a0fbc4df0682 0x1d142018431067a) (w 0x1e603c81228683 0x2d22091c8a90c85 0x13b42458bd1058e 0x1ee402887b706ea)))) (q (q (q (w 0x100224cc7b10682 0x119433083130b96 0x49c09281df089e 0x4b43a2843d058e) (w 0x139c22e845f08b6 0x1ec424c87bb093e 0xdd42018469074a 0x1ee402887b703ee)) (q (w 0x49626f85a50682 0x113e23483a51851 0x7b41df445b824a 0x122c1e3872708bb) (w 0x137c3e4845b0f76 0xd043dc80510f6e 0x122c2204125824a 0x19bc2db865c8883))) (q (q (w 0x1eec22787b1058e 0x100c09287c50882 0xd043dc80510f6e 0x16c40f38b5c824b) (w 0x297439389cd0ac2 0x11041e387c51106 0x6b45ef87bb0916 0x1f2c308896f130a)) (q (w 0x1ee402887b7024a 0x1f240fb87bf0682 0xe943e087b309be 0x48a092c8e708d2) (w 0x105a091c399072a 0x79e2fe842707be 0xd0a0fbc5831821 0x139c1d283af00d2))))))) (q (q (q (q (q (q (w 0xfbc5e682ff0862 0xa24099899d052e 0x1a602887b9090e 0xac01881f3037d) (w 0x2eb412d8087033a 0xb5408182cd01fe 0xbec25084b503fa 0x3842ef83e707ca)) (q (w 0x180c260813b116e 0xa642d2860d0ed6 0xca421582d70c4e 0xc602887b9065e) (w 0xa24018896f0f95 0x1443dc82e5090e 0x21e5e682968063 0xca4317860f1719))) (q (q (w 0x128c3e580690c06 0x1a1409984e312de 0xb5c30680310f76 0x1443dc86270b4a) (w 0xc61448487010e 0x1ee4018832d00d1 0xb943dd406980a2 0x1ee4018832d00d2)) (q (w 0xa24243808700a2 0xa242d586308063 0x12ba034c1330902 0xe5c2e583fb0616) (w 0x4942048419083a 0x1e3a043c42507be 0x29d457140ff8a82 0x13342698bd08207)))) (q (q (q (w 0x7ce010833a837f 0x147a14bc0e112d5 0xf442e18417063a 0xb3602d83428533) (w 0x27ac3e3808f02e1 0x23c14e87ae811f 0x1f1c0b88419019a 0x10c43a2408f93d6)) (q (w 0x27ac3e38171011e 0x1ef40b8847f0946 0xb564f587c70a0a 0x14143de847f02e1) (w 0x22a19dc9eb0f8e 0x143c0c08727061e 0x6fc3df85e7152a 0x2764210841d0f76))) (q (q (w 0x182c21882e5011e 0x3bc32685bd0552 0x5c416a833b0ca6 0x23e3a289eb0f8e) (w 0x1eba0c0c03d172d 0x23e16a808f17ae 0x169404789e51105 0x1f1c0708170811f)) (q (w 0x98a16ac74513d6 0x5c41ef842516ce 0x41a131c9eb0f8e 0x23243df430f8982) (w 0xd0c1bd893c8677 0x23221a0c5d1082a 0xd4420e87bf063a 0x10c430185050f7a))))) (q (q (q (q (w 0x23c3e582d502e2 0x17fa1bdc9eb0f8e 0x1945854395824a 0x19541ca8340872f) (w 0x14144f587c702e2 0xcea1a0c5d10c3a 0xd0420c831d065a 0xf9c1f28bd1072e)) (q (w 0x1dac2c0838306f6 0x10c42d285050f7a 0x23c3e582d502e2 0x269a19dc9eb0f8e) (w 0xcb43df88c908f6 0x198420c82a9063a 0x187430185050f7a 0x98c3db81710862))) (q (q (w 0x1f1c04787cb05aa 0x98e3a2833b13d6 0x98c04784d50f95 0x98e4f587c702e2) (w 0x27e40c581dd02cd 0x7fc1108667083e 0x1d1421882630f76 0x27ac3e381710ed6)) (q (w 0xb5404787cb0c3a 0x41c09987ba82cf 0x135420c8329065a 0xb540b387450862) (w 0x1f1c0b8808f0f96 0xc82047c5a513d6 0x23c495410788d6 0x180c534408f8e8a)))) (q (q (q (w 0x23c07f87c482cf 0x165c2688166811f 0x13ec09284f682cf 0x114404d8ac48317) (w 0x6fc0658b728137 0x4420e84190b96 0xf7c212832f0016 0xc2c0df400b81da)) (q (w 0x39404384190686 0x1094197800b00b6 0x21e5e38bca8017 0xfac203864511dd) (w 0x7ea076c0e10852 0x4e407d80bf0016 0x23c3e489150f62 0x38420584290946))) (q (q (w 0x2e07687cb0f5e 0xb6c09781e11361 0x2ac414487bb05ba 0x4ec24f4139808e) (w 0x3ec5b983ff01fa 0x176c2e580bf0152 0x2ca42348b348153 0x184409c80a90eee)) (q (w 0x2a615885cb0c4e 0x2a409cc08f0f91 0x1f2c3d7840b119a 0x2c20d841901da) (w 0x2e070842907be 0x1f2408a82410f61 0x3b43e5800b011e 0x23c48087ba811f)))))) (q (q (q (q (q (w 0x2e1ef800b0c16 0x1eec261813b0315 0x10a416b867f00d2 0x2c3e280ed0c1a) (w 0x239c09c88cd0c4e 0x1a62488bd08017 0xae2047c00b0e89 0x74430c8933050e)) (q (w 0x1b3c308865111fa 0x19f41d040a98dce 0xfec019846681db 0x6fe2e684668067) (w 0x2e320fdc4810271 0x7ec3dd42638c46 0x5a62f6816883f7 0x25d216ac66515a5))) (q (q (w 0x187432d881d03ba 0x1a6245806883bb 0x18c42de8103041d 0x82440880ad0c5e) (w 0x6d41c2420f851e 0xc7460f8a94836b 0x3bc20d84190bce 0xcee1f489688643)) (q (w 0x87a1a0c08b0e31 0x17dc0b7800f0632 0x5bc18c8514843f 0x6c3cd43198bee) (w 0x1d3c090875086f7 0x1e6c02887988707 0xf1e26787c6872b 0x1edc3e380510f71)))) (q (q (q (w 0x2fc062835c87d3 0x122c24884468807 0x32606080c88813 0x18c40e2836b1265) (w 0x29cc52d82e305ba 0x226c0e888fc838b 0x105624989aa8817 0xc9a20ec4c31819)) (q (w 0x31c06443278976 0x108622189068193 0x28c2220c13f1329 0x17d40d9444f8922) (w 0xa62fb80288367 0x632228c43511f5 0xf94176418d8856 0xb7e09f82de85db))) (q (q (w 0x2a52091c4d10245 0x27ac1e3445b8c16 0x9662a48258878f 0x7e2161c54b0585) (w 0x110c22a41f9888a 0x2e2c0c781e2888b 0x2e604280b8831f 0x3e2054ca830151)) (q (w 0x29540e240f98266 0xfc452a81f2838b 0x152404641e387de 0xd543088330811b) (w 0xcc61488bd483e7 0x112e309844b0c5d 0x1fb222ac1211061 0x11963fe825584aa))))) (q (q (q (q (w 0x7442d3838d0585 0x226c47e84e10cbe 0x15c450581828587 0x27b20c1c5ef0cee) (w 0x20ca15ec4c3057a 0x23f2235c1210036 0x1eaa23fc38d0716 0x12f4160417982f2)) (q (w 0x12662a187aa8583 0x20f4250c7070f55 0x12d620e87e4895f 0x133e1f0848b162d) (w 0x33a14bc431052d 0x9343d540cf95c2 0x137e09682e289af 0x10bc06d83e713f1))) (q (q (w 0xc7e5fa831e89db 0xd543e786ab01a9 0xd562e383d507ae 0x2f52287c3c91385) (w 0x25ba294c569178e 0x11b422b84e3020a 0x12ac20541058956 0x115e28287bc8817)) (q (w 0x1f1423486310ab6 0x1eec1e3818b0cda 0x11b63368b2e878f 0x117439383cb09e1) (w 0x1af450644f1886a 0x46633e81188a0b 0x299a2a4c0310271 0x154e30280ef09aa)))) (q (q (q (w 0x120414481c509cd 0x70c0e38524838b 0x14960e78744838f 0x11f4270836b0c55) (w 0x42e08583f48aab 0xc222afc2af0d21 0x171c0f843098042 0x42e1b7810a83e3)) (q (w 0x15ae1d384a909c1 0x101c0b88abf0f91 0x24a43d887bb0952 0x15b63a289eb0f8e) (w 0xa24317861301f1 0x5c43e487b30f82 0x1ebc4f587c7080e 0x1f140fd856d0a4a))) (q (q (w 0x1d1449587bb01fe 0x1e3c129874483f7 0x15b42a487b08adb 0x2c3db80ff0f8a) (w 0x1f1c0fd87b90e8a 0x188c0a641fb93d6 0xbc42028704829b 0x1ec2178c1fb0ce2)) (q (w 0x1f1417889b909e2 0x4940b887c901fe 0x1f1c3dc80510f6e 0x7ec1e081fb13d6) (w 0x120c45142f18e8a 0x7ec33881490316 0x62e26481fa8293 0x13c409f83c70e89)))))))) (q (q (q (q (q (q (w 0x5243d8818b0512 0x1ee402887b709b2 0x1f140b887c903f6 0xbc44f587c701fe) (w 0x5c422e87c88293 0x27ac3e380ff0f8a 0x1ec20a4c1490e4e 0x5c60fd814911c6)) (q (w 0x1a4262814109f5 0x5243d8867102e2 0x1ee402887b705e2 0x10d44f587c703f6) (w 0x1f1c3dc80510f6e 0x1a63e581fb13d6 0x1ec20a4c3cb03f5 0x1f2c0fd88e308ba))) (q (q (w 0x1c9c07f87c5024a 0x1a40fd842b0292 0x5261af8262824b 0x1f144f580310f8d) (w 0x1a400587b701fe 0x9ac3a2400b8e8a 0x1364092800b0f62 0x4e403487cb03f6)) (q (w 0x2d742b183308017 0x1f043db808f0f72 0xad430883690f66 0x1f1447e890d056e) (w 0x1ebc00580ff1106 0xb943a240318a4a 0x279401883eb07d2 0xc609c89eb03f6)))) (q (q (q (w 0x1a8a034c33d09e9 0x258422b408f8276 0x27943df8031063a 0x2e00580ff0f8a) (w 0x1f3a018c0af1705 0x2284326828b071a 0x16fc1ea83671022 0x138405b898d07ea)) (q (w 0x201455440af88f6 0xe3c28f40ff93d2 0x123424a8aa8824b 0x5c614d800a8273) (w 0x2aa20c5c36d132d 0x1e6a0fdc4bb098a 0x30454942638a86 0xbb4118801484d7))) (q (q (w 0xa6e33a895a8463 0x19e07d806704b5 0x1c2215ac01b08a9 0x27320f2c93303ca) (w 0x2ca4389420d841a 0x213a176c5f907b2 0x132c0a442f1895e 0xd7e1a383408663)) (q (w 0x163c0ba88b303a5 0x20e20bac2b70396 0x1e9a0e5c01b0242 0x1a1a0e9c75d04a6) (w 0x824457822f0392 0x180c265803e86cf 0xf1e4b688c2871b 0x24721f4c0ab0105))))) (q (q (q (q (w 0x110c06384058922 0x92e125800a88ab 0x139a22bc0e9083d 0x189413744838716) (w 0x10ea0cec19d058e 0x8dc005426f884a 0x1340218342846f 0xf2433e82ba8087)) (q (w 0xa3c5ea404d8856 0x10ee46a882c8577 0x1d42257c0510f35 0x14963a784f180a2) (w 0x1d9a2a4c051107d 0x10d420245638a82 0x21140288832880b 0x15be46a800a8adb))) (q (q (w 0x4144c285550585 0x18444b7829104fa 0x9c1ae41058902 0xa462358844804f) (w 0x9ba161c2611081 0x8fc357426f8c16 0x15c623e8bda88d7 0x80a2b9c4cd100d)) (q (w 0x1ed2216c673085a 0x198c53e4575806e 0x71622581c48af3 0x112e10a80c10445) (w 0x296c2ad856103c9 0x1aa0f2c1eb0c62 0xe405c406b8386 0x2e6104822d0456)))) (q (q (q (w 0x5400c8233035d 0x6be24a8493001e 0x25ea0f5c0e114b1 0x5462ad899b02a2) (w 0xf041da826d0039 0x8ae0078a52803b 0x1e4c116c2890f55 0x161e14487ee8467)) (q (w 0x25c04881b100e5 0x6400a836080e7 0x1fb409087ee8363 0x8ae00a822a86c3) (w 0x25c22c7c58907e5 0x125c0d845939812 0x28417b4595891e 0x2861fd8b2908ce))) (q (q (w 0xc3c0ff81230821 0x43410d41ff8982 0xa2410483db12de 0x266c165821a821b) (w 0xf6e33981128597 0xb2e2ad837d0595 0x721bec2b116ed 0x18ec204441187c6)) (q (w 0x157a0a7c66b029e 0x11743d3455f8556 0x16661e583c90e4a 0x13dc1e084b9088d) (w 0x16760ea842b09fa 0xffa0a4c6030291 0x187c24785f10066 0x16864a889388b3f)))))) (q (q (q (q (q (w 0x111a13ec27d0cbd 0x1f416080ed14da 0x13045c645a385ae 0x169e2e885cd1466) (w 0x25d22d5ca290f55 0x180c2688643073e 0x132c18b8b808b6b 0x77440483fb02b6)) (q (w 0x16d44a885a11162 0x17c43cd860307be 0x1d9c334861d0036 0xb320adc2570f52) (w 0xfec4138375065e 0xb3618583df1542 0x1eb418bc0070e85 0x2e842b386e88b43))) (q (q (w 0x2b4059890b0d1a 0x204431885bf0c26 0x82414783a30c5e 0x2e74005856b0b6b) (w 0x12043d187950f4e 0x22622b5c15b0f56 0xa3c2da862f0b7e 0x4443cf45b78902)) (q (w 0x88c0ce815902d6 0xbfc2db800b0526 0x176c550840101fa 0x2cec32d87a10bb2) (w 0x1e542b5866f0c36 0x1eac26c87670f46 0x2a8207ec0ab02b6 0x2ac07e85df0c46)))) (q (q (q (w 0x3f60ad82c709b2 0x20c088cb9d0015 0x20e0ad87ab01fa 0x173432d866f0ad5) (w 0x20e16380830b96 0x16d431783891389 0x1d0c49580fd851e 0x1e6c04184a309c2)) (q (w 0x56c3d584810b42 0x1eb416b87a30f2a 0x1eac46a80768107 0x67a0adc2d70242) (w 0x56c3cd85ab11aa 0x20e3d680830f32 0x56e12b84af0f51 0x56c0b5c4310e85))) (q (q (w 0x56c579879882b7 0x138407e819e82b7 0x67624087a30f2a 0x1eaa041c15b0105) (w 0x1abc3c8415b8902 0x17342ef8400833f 0x20e041819e8527 0x19c4260842b09f5)) (q (w 0xe263d680830f3a 0x20c3ce84c90f59 0x15ac21a84fa8ad7 0x1443cc87ad0ce2) (w 0x20c3ce83890f36 0x10221c4c2570f52 0x131627d84fd098a 0xdd4091814d088d))))) (q (q (q (q (w 0x1e6c1c4867109d6 0x1ea4041879d00a2 0x1e6c2ce87ad04ae 0x19c412b87a900a2) (w 0x48e3d680830f3a 0x1e6404184350f39 0x1024471414d8246 0x1e7433882c71692)) (q (w 0x1e640a683890106 0xb5c03e87ad0246 0x13da041c0830f3a 0xeec20484470976) (w 0x168a091c3a1098a 0x1e6c0288799086a 0x13412b87a90cfa 0xca421881ea809b))) (q (q (w 0x95c3d480510f36 0x7ae19481ea829b 0x1e6c4db810502f1 0x5343cc843d03d6) (w 0x1343ce86450f2a 0x1d0c04182570f52 0x1e4405786ec820b 0xb5c3d1879508d6)) (q (w 0x536026879d0106 0xc0a1c4c5370f3d 0x1a94360868b016a 0x24aa0f8c3d703e2) (w 0x5dc3a181f11662 0x1464235847b0f22 0x101c16b87a30f2a 0x1343ce84a70b1a)))) (w 0x20c0a686470c96 0xb5c4c0807682ef 0x5343258177033e 0x3bc72d0106))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,125908847091925),(3,140202162692249),(4,163),(5,1474612),(6,1876131),(7,119860593524869),(9,12027772588649064611918),(10,119860593524871),(12,119860593524883),(13,139102516093015),(14,8302016733900568805522),(18,1144014372185055295),(19,7637681711578803675270),(20,8707894651364685815941),(23,7674732831760427630725),(24,2150145887743171632728846702264324),(25,2787925302296982284059550938786404027631575174),(29,15369306224),(31,9076798003793396162710),(33,972891881876021383),(34,999917878961578119),(36,105014636109975),(38,132506252222632),(39,38387564200831633959829549),(40,8120885333),(42,292763115857379348),(51,41210449345230768672756609262206222481),(52,8302034753247350677664),(53,144296673280162957671179105701973771821095),(55,7181353014),(56,572024229798092847),(57,62871669612198455084646532),(58,1031445275242340500),(59,8892299023562035814485),(60,8191075029339883053191),(62,123706333732928),(64,9076811516241478590662),(65,12953387134),(66,67),(67,2150185511495946056326714382131204),(68,118761685901447),(69,80273342496881),(70,864790092891242603),(71,8302007728896579109000),(74,1103503968993730758),(76,869294794445946934),(77,2150170652589545835751205056823317),(78,1248986026960004440160805156375748569702187052),(80,340322912878049595222113151707322227269766),(83,7969930297429825101957),(84,2576175533086661015109635825705014),(87,314468810091798112895806922805),(88,50583239565331),(92,3173222820734921252885),(93,125908376821907),(100,117110136283270),(103,144296839149656702550584573363150118862852),(104,414377898989232148),(105,8302025743848468381841),(106,10256777048639016419346),(108,122105677222655503660146720),(113,9335137992516583030937),(117,999917878961954963),(118,72846082639509208333557920),(120,999917878961954951),(122,81917978796085),(123,35737684967444),(124,279806488991789446951831347255),(126,2535563672157938657322735419973685),(127,633901772974213054394031931478),(128,122105677222655503324528672),(129,463924641380319239),(130,132505044263080),(131,172882219972604732199567167914137847611424),(132,1008912430745255990),(133,4021804585968812400673),(134,572025876515315765),(135,51130982113313),(136,1581108),(137,9445872500154973249752),(138,69827377766465),(139,1031443076219551892),(140,1085491220020109505),(142,4685981960860659621933),(144,16979255381),(145,633902378027459205563952726176),(146,495452590437032015),(148,508963389520404559),(149,1031445275242569881),(156,9335065932723589333078),(158,9335016377178527531072),(161,53332421566496),(164,77380661375804228358594775),(165,32040223829836485148057604),(167,631424684523265534922973315232),(168,65289853238766847614820412),(169,1035923583082487942),(170,68726725288027),(171,139103321989303),(173,138549740183645),(176,1315079681447600132),(177,74355690216365974753656982),(178,81920126541909),(179,1148557009375387855),(180,1121517267790217412),(181,14564384936),(184,139101174472756),(186,572013781216280623),(188,756672915240050772),(189,81917643251765),(190,119860794556561),(191,981897982155554918),(192,32039153918684608174850087),(193,76473450452700903064961188),(194,4686036006805168758850),(196,1108009217821393103),(197,68727664648261),(198,1153045214430683343),(199,18611342099260499994968268333807779889),(200,56631426015279),(202,7932955736241568268438),(203,53332018733109),(205,212945636320753039272520499204),(206,58336869465417910133121079),(207,12953387062),(212,9408979025203170083004),(213,139102583947432),(215,76472860120873842840051777),(216,131956026753228),(217,1031445275242807449),(218,40546241087151246336802813209816236200),(223,9039904516195934159002),(226,309514329777703414546263670816),(227,56629546852399),(229,1139542655241158743),(231,12282175540),(233,16107708528),(234,1153045214095073440),(235,71939609662750368669941926),(236,7969952822025031950489),(237,572025879736934494),(238,633902378470275654318923940002),(239,131957436235919),(241,309515236361441714717917298764),(242,20771479608895620095996896432808755249),(243,1121518367436087494),(245,118761685901465),(249,21104030014092484674631916113218715694),(250,572019281995980887),(251,572019281995808830),(252,9408979024647776305248),(253,9408852910117939150934),(254,981902929958592674),(255,5192928284428276736202994618130623),(257,9445872500154771898583),(258,46733271162933),(259,756683909819277361),(261,1139534415212847257),(262,572019281996005446),(263,37783101291039163651907637),(264,66498779337645340180627590),(271,76473007717344430653874309),(272,1148557008301646014),(275,5132063721736688662495436910100668),(276,1135012671898615963),(277,981900731069595794),(278,138549739921469),(280,74357239914028594649202823),(281,138551351377981),(283,12953509940),(289,1139528367697477686),(293,12953264180),(295,563009331411722260),(298,963886881375723584),(299,2040001),(300,37480722248663321169739820),(304,1139533859148005463),(305,16711860310),(306,50583239294995),(307,864796144500637868),(308,77078356174462170967818414),(309,9298118379386046562428),(310,123709689569415),(311,1139528917520408738),(313,9445746394417000456352),(317,68726724976693),(318,2576175538225075417860921794994220),(326,563012082606710829),(328,1139537163924217958),(329,1130522268021588116),(330,2292174755704676234238833056997408),(331,118207768854673),(332,74357129233564145680179283),(333,76473450434700799750308045),(334,572017630178107414),(335,32989040255012),(337,1013430876867526816),(338,68726725287996),(339,68727664713793),(346,1139536058171293783),(349,69827377856565),(350,9445746394417134674080),(351,864791188107345973),(352,9445746396066469290144),(353,1139533865389334624),(354,68725181480980),(356,495452590436704303),(357,4612194980716322717749),(358,41875631329831173031034556847131787417),(359,508963389318815791),(360,68726725189692),(362,1148557009375371469),(367,123709823836305),(370,123709488152729),(374,544758907139085347818329653312),(376,138552828133500),(378,6612337910546116370023561327919181),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,1121514519011033236),(386,572019282331312175),(387,1459212463857246212),(388,1459221259950268437),(390,1031448024155627655),(391,77078356133924276428005582),(395,140202162692264),(396,8707894651364148945029),(399,21103725760616362950399457159796867116),(400,609133602681357525397862727783),(401,8117540287063797563573),(402,1468220762757849094),(403,1148557008301678808),(408,77380661402831324217827543),(409,8523409190731657134287),(410,571992890495377430),(411,9002984002601855688837),(412,1035945575865442438),(413,74357940935342691024519315),(416,131951194325124),(419,15101255815),(421,463926291318824992),(422,1513271053555212304),(424,1040449725516685462),(426,21103644581454906052675932435790618668),(428,923326993851793540),(430,932334193106534532),(431,1080987620056645764),(432,1139528367697559616),(433,1080987620258488526),(435,17614360195764928077464281604348329988),(436,563017031214809165),(440,15053034108739421585474),(441,55528894382085),(443,7674638247921580048519),(445,1139528367764471929),(446,4686035980413466746912),(448,66800826099900788803485832),(449,139102583947416),(452,16174612580),(454,1148538315999994006),(456,972894630655205523),(458,117661972627577),(459,950348592085876873),(461,562985691106394148),(465,563000534513369133),(469,68727060791341),(470,562985691240636452),(472,454899300049502253),(473,831929559901757939104627564577),(475,11274813494),(479,68723839205393),(481,9076811514592278274198),(483,68010047279095825789042748),(486,62128782958640),(489,4685981958111276572727),(492,990910679572979859),(493,9335174021314206458072),(494,563003285440143392),(500,81922005327925),(502,138553499295951),(505,309519165997544756919495245870),(510,990910679573102740),(513,7859245309593845407878),(514,123709353992340),(516,1013431426489106600),(517,572025878663061551),(518,6198754595839811264529),(520,8302016735000215036066),(521,6632662411320140293001569326694466),(522,1139534415615606868),(524,999917878962077846),(526,123709488275639),(527,123709488226454),(528,140752589545625),(534,1139547610023682263),(541,963886876879142965),(544,1013423728363749521),(546,9445872500154704396441),(547,119860593524904),(549,9002970478057132163219),(550,572019281996062765),(551,1153045214564884685),(552,1099002018432434381),(554,1013427027905519769),(555,123709488226451),(557,968378385771675814),(558,68727060570129),(560,562985691240636436),(561,1031448024491663508),(562,1117010369560707136),(565,1581239),(566,9408924968812025708757),(568,572024230469156911),(569,572024227046481959),(575,69827377635407),(577,436901396831920160),(578,172882219972604732199567167914137377931330),(588,16913473660),(590,138553499295956),(592,138546787311701),(599,117659019452501),(602,9298172441277567565878),(615,125909182669013),(619,138550613057660),(622,2576128490155799620174094575067180),(623,88515048603696),(630,1148541614467260563),(632,117657945710677),(640,15436906723),(642,262470492258846274375257702404),(643,4501496501875354517541),(647,1148550411231887513),(648,8191327264458147291289),(649,55531578957860),(653,69827377668149),(657,10847149439983603335174),(658,117661972496505),(659,53330676531260),(660,572025878931587117),(668,277331515939669825596911108140),(675,508942495712141344),(676,1144030862041358423),(680,67627347927078),(681,140202162692279),(682,563017030140936269),(683,572019281996005414),(687,14352044306644888641580),(689,1974435),(694,1035945576267456614),(695,12080619605),(696,2576175538225075449395465035399212),(697,1004420928229703832),(698,2738387770309116216105238545154068),(700,1148557009912258743),(702,1135039063399170220),(703,77078356174456123116920994),(707,963875881762865213),(711,2576175538829833561149505236582446),(712,5608458778880814522400),(713,21103644621062941758269227314788532230),(714,1139542661952872654),(716,1013424826398777409),(719,5131999341297973902823682334802054),(723,5192928282312841064356876314673367),(730,309517049750157622013432619061),(772,14942159966418610733060),(780,69825297096763),(794,12282175552),(799,1153060608667254972),(811,463918595878346759),(812,633902378470275652120437309614),(836,53332018872340),(837,1769950938648330244),(838,1787965337157812228),(839,414377898519330836),(840,1751958533056086060),(843,56630687752199),(844,38387564200849228427698231),(848,508960088569397265),(851,9445881516150522241214),(852,9482765964655509372982),(861,1769972931565568044),(863,1783483730447679532),(864,14499618272979467206722),(865,1819512527466643500),(866,1842030525603495980),(875,3252549),(876,3318085),(879,3252551),(880,3318087),(883,14942340130748496445506),(886,524340),(887,65289927291495658212761735),(890,14905446628856175190060),(891,3318097),(895,92368775725188),(900,2271899778577775274351287710793772),(907,1143994578694602878),(910,819735405523927094),(911,1035908187637710950),(913,567041827846159126976353247292),(923,81917978779698),(933,138554573168781),(953,127008023158934),(993,68726725025851),(999,2576128490155799620174094440783916),(1000,1117012568181407864),(1013,35737685065760),(1020,572024230267854903),(1026,9445872500154771898528),(1028,9445881522747256512685),(1032,32989040254996),(1034,16174612600),(1036,15369306214),(1039,140200551743650),(1043,959359089875525766),(1045,1013431976714248337),(1051,1148557009912176828),(1060,10200989748),(1068,127008694296791),(1093,77078245444448234050519202),(1099,1153060607928631449),(1101,69827377741886),(1104,69825297276990),(1108,1153061708313116883),(1111,34088551882774),(1115,1148536666665402521),(1117,9002984002601855647877),(1118,69827377766453),(1119,10268639296),(1122,69826370822199),(1123,12147957824),(1124,60480052568134),(1129,563017029805056045),(1130,8389304373),(1132,1245284),(1133,977373488384573524),(1134,311992929939422362203423604802),(1140,10268639284),(1141,508942496181780497),(1142,119307280056404),(1144,12885721152),(1146,10268180534),(1148,524342),(1150,69827377872990),(1151,30240126828564),(1156,572025878327337013),(1158,69827377872958),(1163,15033368672),(1164,9408979022453115945148),(1165,810731505945059460),(1167,9445818456959310102681),(1168,105007722922016),(1169,756688860037677108),(1171,139104663568468),(1173,10268180532),(1176,572019281995890736),(1177,262470492037476332793191841836),(1179,968383332164452484),(1184,117658012532788),(1185,572019281996005438),(1189,680113367083835445),(1192,1139532216055480488),(1195,69825498669118),(1198,9445881507353825247385),(1200,572019281996062790),(1201,121504558719036),(1202,118211795656837),(1203,563012082607030332),(1207,69827377725500),(1211,544758907138954726934582444164),(1214,572010484829143110),(1216,34088551882790),(1217,55531042119757),(1218,69827377856604),(1222,53332018872373),(1223,8855464076159572877366),(1228,67623992074260),(1230,68725651431484),(1233,53332622876704),(1238,9002984002601855197205),(1241,563000534983155732),(1243,1144031964371361887),(1246,8191327264457945718919),(1247,9076811516241478590614),(1249,9408924968811622957209),(1251,1819512527936528430),(1252,633901772974222062692798300312),(1254,572024230469492830),(1256,5030607103040759261315188863074440),(1257,62129655373895),(1259,9076811514592278274246),(1263,69827377668156),(1268,9445872500154570481824),(1271,77380144799408473029337248),(1272,563017031214735420),(1274,8302021240249378193558),(1275,9408852906269715513494),(1276,9408852906269715611798),(1277,572019282331623472),(1278,9408965512753543241791),(1281,1139516821281816738),(1282,1135007166018068534),(1283,77380661402821421431185430),(1284,1139527817807634585),(1285,9261364533069014925476),(1293,307042076661112988414421516332),(1294,47832917008403),(1295,1148557009912430780),(1296,69825498669088),(1298,9445746397716005191885),(1300,140204712845505),(1301,1139531666433941652),(1302,46733606690866),(1303,7969930302377627287687),(1305,1148536666665402575),(1306,1139529467276443853),(1308,69822679752751),(1313,508960089911697440),(1315,12214632502),(1316,122060287959175),(1317,563012082607079492),(1318,138553766846531),(1319,572025879736918076),(1320,4612194980717128228900),(1323,1108004270019068039),(1325,68725651284027),(1326,8389361723),(1327,9408965508355497582782),(1328,69827176046639),(1330,127008492937429),(1335,140202699489448),(1337,563000535318634528),(1340,59380540940324),(1341,463924644199129120),(1346,69825297129531),(1350,1121517267924459668),(1351,46733606707253),(1352,125908511531156),(1355,972895727079120967),(1358,69826370846779),(1367,73752592523240603670225044),(1369,122408425186410819356295234),(1370,119688342092277903713206338),(1371,1121518367436087446),(1373,1004420928095387712),(1375,68725987065921),(1376,486444291670548557),(1380,1108004270019068111),(1381,1080995317645164735),(1383,7969930297429825085575),(1384,572025879736934462),(1387,1004372544080191591),(1390,1468220762757849127),(1391,2028404388097684947838993942331398),(1392,463906499438460975),(1395,12885819456),(1397,53332622876737),(1399,1153045214162182304),(1402,92369245626500),(1406,131957302001805),(1407,563012082606833724),(1408,4612194980715181908021),(1409,4612194980716792520757),(1410,130298906689604),(1414,16912310364),(1417,9076770979996407218326),(1419,1031448024491663570),(1420,1148557009912316094),(1423,9445818456959444770976),(1424,52232909922324),(1428,9003002018649834406021),(1430,571992890830938160),(1431,9445818456959444811989),(1436,53332488618001),(1439,1148557009912447198),(1441,62127776063527),(1449,69826371084375),(1450,9445818456959444811991),(1453,35737685082132),(1454,2576128491667288936085707345477676),(1455,12953329760),(1457,7248584771),(1459,139102651064525),(1460,8892344075504718643360),(1463,9076770979996205965462),(1465,9002984002601856114836),(1467,562985691710398496),(1468,131398552535110),(1471,9076798002144061571207),(1473,262463237744553761983627837444),(1474,1121518367436087431),(1475,1747451633954234372),(1478,633902378359595187678180262094),(1479,4686035998007800373303),(1480,567041827846159105529970335794),(1483,32038674285319895036256262),(1484,572017632325853246),(1489,572024230469533775),(1490,105565801316527),(1491,119687567288493311217205314),(1493,17614218290707897049534109230584750124),(1496,120960574496901),(1497,8117540287063663362181),(1501,572008833883758630),(1506,454910295165779973),(1510,98966247743509),(1511,999917878962077849),(1514,69827377856572),(1516,4686036006804967137335),(1522,116004651442196),(1525,572024229798355023),(1526,8302025743299115614368),(1527,122407539720160235898421252),(1530,69826370871355),(1531,68726725271643),(1535,2150158270771006118243477641109550),(1536,563012080190865453),(1537,508967236401504301),(1539,62128917159968),(1541,105007723020320),(1543,14905541226988472623148),(1548,689104075006558272),(1552,68725181521973),(1553,16912916604),(1558,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716672 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c1a883d11831 0xc043cf414d81c2 0x9c43c881830f9e 0x193c17f8159034e) (w 0x1a3c10d846b17d6 0x171c2df83d507ea 0x22f44c680b70f56 0x1e540a687a10496)) (q (w 0x11ec03b80830f46 0x12bc3a1804d0f3a 0x24ca03bc2570f52 0x26dc20585550c32) (w 0x19143d187950f36 0x1844315862f035a 0x1f3c054414d8106 0x9f400941779136))) (q (q (w 0x128c53287a109fe 0x1c2436086dd02ee 0x20c2d287a30f2a 0x1dc3cc8407035a) (w 0x5dc2b3838882ef 0x1e74315862f029a 0x5360418611009a 0x1aec37981310699)) (q (w 0x138c270861903a2 0x1e8c253895711fa 0x18ac31781ad0b4a 0x20c308804d0f3a) (w 0x11fc25684e08263 0x1343ce8131029a 0x1343ce84810106 0x133452480a0809b)))) (q (q (q (w 0x2d9c51584470c3e 0x17c43cd83df084a 0x1d9c3d5817912a2 0x1dc02681318f32) (w 0x13612b87a9020a 0x92c3b9820f0f41 0x1343d3879501c2 0x1e6c4db819c820b)) (q (w 0x12040418645020a 0x4163a182d711f2 0x6140a6c52b0f3d 0x1e9c04187a30f2a) (w 0x104427a4177809a 0x60e2678435162e 0x11a4317828f046d 0x128c0c2879f0306))) (q (q (w 0x1f40bb87a1139a 0xb5c3b387a30f2a 0x20c308804d0f4e 0xaea0bbc1050f3a) (w 0x2c3cf81838ab6 0x10245d8897708c6 0x1343d380830ece 0x4143ce8827086a)) (q (w 0x2c14783c6833b 0x1e7421a80830c22 0xb5c46341f1820a 0x1e740a3819d03e2) (w 0xfa4495419d820a 0x67402d80dd01f6 0x1e7421a82d7028e 0x4160bb8791020a))))) (q (q (q (q (w 0xda425882b703e5 0x2d4c47e890d118a 0x4143a141778c22 0x1ea41f58131020b) (w 0x1094044413184ae 0x1ea408281790f36 0x1d0a0cec3eb04ae 0x4c40ce81f1904e)) (q (w 0x5e43cd87ab1456 0xfac12b87a9020a 0x3a607484188263 0x67621281eb0e85) (w 0x95c3d481790f36 0x1eac098895107d6 0xca43774105820a 0xb840e389c68263))) (q (q (w 0xda40f141c78a4e 0x192c0e341e388f2 0x7ae0288178838f 0x10241f588db16d1) (w 0x1e7a0f9c79d0276 0x14dc05588270aea 0x115420282330016 0x226c07687930566)) (q (w 0x132425e87ad088e 0x1e8c3ca81f30946 0x38c3d583eb11b6 0x532071c79d0276) (w 0x8cc4ef40ed8ab6 0x8ca0f9c627029b 0xf1414d42378c4e 0x59e2608167088e)))) (q (q (q (w 0x1eac3cc82510add 0xb3213ec74304a3 0x109c2f6835b09b2 0x1d0a14dc74304fa) (w 0xbfe30682cd91d2 0xa0c181c4811365 0x91c32b8790869b 0x1e542718ba70d1a)) (q (w 0x2cc29987a10f46 0x2dcc1e88481015a 0x10fc2f683650156 0x95c3c9834d0e86) (w 0x1eac17f81330f36 0xa6e14d82570f26 0xd6e12b81330f25 0x9463a1829b04a1))) (q (q (w 0x248a14dc2831365 0x1e4c3d58165069a 0x1e9a0b2c0ab04ae 0x1334223434d8a7e) (w 0x209c5bf80e516de 0x7ca1b2c79907be 0x13444de41f384ae 0x7cc3d6838d088e)) (q (w 0x30c05e86ff01ca 0xd9423c829b0016 0x5943cd85fd0866 0x94412b87930f56) (w 0x8f400540bd8156 0x2f605e874282cb 0x111a0f9c5610c61 0xa6e22c823d89a6)))))) (q (q (q (q (q (w 0x1bfc0fe80a50675 0x1d9c55b8b8503ce 0x140414d85ed0bfa 0xbf45468a910626) (w 0x2f4128853304fa 0x2f610a800a814b 0x1e7a0f2c1e50f4d 0x95c3c9853b1606)) (q (w 0x79e3d5815b069a 0x138c25284a90529 0x1e5411d879103e6 0x1e6c12b87930f46) (w 0xd340f387430016 0x2940ad835b0466 0x282a0adc2570f56 0x29842d841e78b9a))) (q (q (w 0x6c41a41f38b16 0x108420a4215910a 0x228428e897c8477 0x31c00542519732) (w 0x88e111800a818f 0x2a065c2170195 0x30c00540c18182 0x9f62fc800a8187)) (q (w 0x2a14dc5f70015 0x93400542498492 0x8e611c800a849b 0xa82109c2130015) (w 0x5bc00542a1842e 0x97610b825c82df 0x2a12dc21704b5 0x4ac00541d983b2)))) (q (q (q (w 0xbf64b2800a8257 0x2e92108c2110015 0x85c5e6433b842e 0xd962bf800a86b7) (w 0x2a133c21704cd 0x85c48d40298052 0xe861ec800a8713 0x2a191c3230015)) (q (w 0x85c04643918722 0xc6618c800a811b 0x6d210fc21f0015 0x32400541b5842e) (w 0xeee26b800a8193 0x2a1e2cc230015 0x85c03342ed85da 0x85e225800a80cf))) (q (q (w 0x2a135c26b0015 0x19e4577400b88aa 0x110c29241398272 0x131c27c41398272) (w 0x110c07f43c7876a 0x19e409c83c70ea2 0x160c00940ff8282 0x2354178413989fe)) (q (w 0x1e6c124882d01fe 0x97c5308bfe8493 0x2f545d185af17ee 0x18441b488fd121a) (w 0xf5e24085b4878f 0xf5c25480fd09c1 0xc240862f0a9e 0x1d7207ec28f044a))))) (q (q (q (q (w 0x7fa1ebc75515fe 0x7fe11086670856 0xd8a1ecc45d0e75 0xa0c1654363876a) (w 0xd8c42c814887d3 0x102e26084fb163e 0x1982208c4d5179d 0x166c29a81d70092)) (q (w 0x181c20b85df0832 0x8a40934049865a 0x6e440f866103be 0x14542eb85e50446) (w 0x14ac01a874b03ce 0x49e18a829b02de 0x6e61ef84251465 0xf1a0ebc4c108d9))) (q (q (w 0x275c1b141e78ab6 0x6c2114c42b1766 0x1fd20bfc17f0b4a 0x21ec33e812d06fa) (w 0xf240eb8b2f09ea 0x21643ed84b90856 0xdb4183429b883a 0xe6c5808c2d02be)) (q (w 0x19c40a4415f8ab6 0x57c3fa82bb10f6 0x9ec0e486c30db2 0x156c457822f051a) (w 0x82443c829b10ea 0xfc108859f019a 0xfac215823113ae 0x14431887107be)))) (q (q (q (w 0x21643ed84b90f02 0xd1c0504149883a 0x5242e585d507fe 0x10ac42c84b90f02) (w 0xd1c38f40a187be 0x2ecc2e583ff013e 0xed419981890652 0x5261ef842b083e)) (q (w 0xcd43fa814117d9 0x84626189be82bf 0x10743ed815f019a 0x10ac18583230782) (w 0x57e1ef84510b96 0x19c440882890fe9 0x57c43d81d70b4e 0x21e419180ab0b96))) (q (q (w 0x2d9c185840508a2 0x10743ed83df0856 0x524050817e82bf 0xd020a4c15f0143) (w 0x8a404f83430082 0x5242978773065a 0xc2c20284510b96 0xf7c21580a10782)) (q (w 0xcbc5678b128083 0x2fb40a0825c8143 0x107404f83411762 0x2841918169080a) (w 0xc2c1ef84510b96 0x172c108842b0782 0xbe20a0c3df08a2 0x5265d880bf0012))))))) (q (q (q (q (q (q (w 0x2ec405f800906b1 0xac2dc838482bf 0x130c22789bf0712 0x2840af81410646) (w 0xc2c1ef84510b96 0xae202842b0782 0x46c59481bf001d 0x10ac0c489bf0712)) (q (w 0x62050c02b07be 0x107c20c80170066 0x175459483890196 0xac1ef842b0b96) (w 0xce0508068802f 0x128c21580170102 0x1a61a380c9068e 0x10ac20f89f50029))) (q (q (w 0x5c01f40a1865e 0x27c20f80190972 0xac21580110742 0xac444d826a8023) (w 0x46459782ed0cea 0x2ca41a0871d0e2e 0x10ac2e58603002e 0xd1c034841d07be)) (q (w 0x322008c0110986 0x440408033068e 0x2742008c42b0986 0x2c4c2a0853f01e6) (w 0x8c40a4834105ee 0x145c00283df0856 0x2405f8bb10056 0x39405040058082)))) (q (q (q (w 0x142e583fb05ee 0x10ac5d880bf0012 0x16008802b07be 0xff4189800905ed) (w 0x141ff85cb0462 0x46215802b07be 0x12e401f80a308cd 0x17340c480110032)) (q (w 0xac00283ff0b96 0x62002c3df0856 0x14248848b08ae 0xd0c02280268023) (w 0x74c3fd401787f2 0x1004189835e804f 0x7f425f8095002e 0x10ac00481b106c6))) (q (q (w 0x14248848b07be 0x22ec1ae402b8022 0xca404a83df002e 0xf2425f83470ac6) (w 0xac21580050022 0x442a084088023 0x7f2002c0050056 0x1e62008c48d092a)) (q (w 0x1e6200bc8390a82 0x22a2015c7d3048a 0x27dc4fc831d16f2 0xce336842b0982) (w 0x180c454833f0835 0x90c0ab813c807f 0x10620382610036 0x20f442f84b5109d))))) (q (q (q (q (w 0x1fb420e813c808b 0x143ea406982ae 0x1a603480818fa6 0x2104417826f0fad) (w 0x11602280690efa 0x1f943ff823f02f1 0x1282020c0450082 0x8fc3d540458242)) (q (w 0x1e42034c7ff0fca 0x6c204ac79d02ae 0x10ac0ea89e90226 0x280c1758201013f) (w 0x19e43b680990986 0x25408480ff02ae 0x104034804507d6 0x6540c38152812b))) (q (q (w 0x106420d832d0bce 0x182c077842b068e 0x1f341b087f10986 0x1041f58069012a) (w 0xaa40e082b3056e 0x1e6c2a0884a8083 0xfd41b7835480d3 0x17ac0d4409587e2)) (q (w 0x286131884c8133 0x2602051c55f170d 0x52a065c1cd03a2 0xe8c31886150ab6) (w 0x18dc2be40f38c5e 0x42629e879a81ff 0x44e1ab83bd00e5 0xd208cc2c704b5)))) (q (q (q (w 0xd60b68515037a 0x466330888b0231 0x1ea208dc53d0209 0x46c12d413d86f6) (w 0x7aa08dc53d0a76 0x1e6c3c987ad1212 0x46403a87a908d2 0xbe42fa85e3006a)) (q (w 0xe7c195839d0806 0x14f418883430a76 0x177c1ef80bb072e 0x904006843d0bb2) (w 0x3fc11141198236 0xd408c816f0052 0xcac20182f900ea 0x178c2f385f506ae))) (q (q (w 0xe5c21e85370686 0xa618880bb001a 0x8cc27184a90389 0x23c401ac79b0f3a) (w 0x3ec1dd812d0496 0x31c0058469092e 0x14f404285030256 0xce402583e10456)) (q (w 0xd0c29583df0052 0x341cb843d0622 0x41412d400b8176 0x8d208cc63501ff) (w 0xb5c140825b1816 0xfdc07d812d0232 0x10c29d85e70bb2 0x14ac1ef83390096)))))) (q (q (q (q (q (w 0xe5c21e83110686 0x2ec014800b001a 0x170431641198a7a 0x17640b180fe8237) (w 0x4640da857b0bce 0xce4021804b0016 0x14ec29580290456 0xc442fa853d0686)) (q (w 0xf7c1f085e3087a 0x2e05d800d072e 0x1ea2014c375093d 0x7401440438a76) (w 0x2ec1f0800d0016 0x3fe14783028097 0x1d405587ab0f3a 0x34005801d0096))) (q (q (w 0x4f2025c0bb07c2 0x14f4025853b07be 0x1e6c00d80288097 0x12c095853b0f52) (w 0xf7c005801d0a7a 0x2e05d800d07c2 0xdd41e7837b07d9 0x1cf41d78b38801b)) (q (w 0x16543ce80ff111e 0x11a400683430656 0x9b451781b0801b 0x6cc18884cf0922) (w 0xcdc05d834100b6 0x762fa843d0016 0xe02025c3b9145d 0x1e2023c343008e)))) (q (q (q (w 0xa422c845f01ba 0x12c2ca8137008e 0x16c055843d001a 0x165422c8028801b) (w 0xcbc09884190686 0x3402d843d01ca 0x7408b81d90a7a 0x10f419b80bb0682)) (q (w 0xc4400581b30bea 0x2e29b853d0086 0x17a2006c4930585 0x15540544047817a) (w 0x15e02b83768097 0x2a4417e80c10681 0xd43d5405b8a6e 0x1e743c981330f2a))) (q (q (w 0x85c030808a806b 0x2bf40db80570126 0xa040f08a1f06ca 0xb841cc872504e2) (w 0x2b2c40f86a105ba 0x2cfc58c81df0552 0x4cc29985f10ece 0x6c3d482570f26)) (q (w 0xa0416640578b4a 0x4cc02b802505ba 0x6c3d482570f26 0x20dc150816480af) (w 0x9a453781930332 0x4840bc87a91632 0x191404182d30c4e 0x120401a40618f36))))) (q (q (q (q (w 0x29ba01ac4d90f56 0x14cc58c806105aa 0x4840d581790f52 0x1863cd82d30c4e) (w 0x1ca03ac1050f25 0x514062805300f6 0xd5c3b387430806 0x159c5d54053877a)) (q (w 0x1e7c309840f0ad2 0x18bc4ce863105b6 0xba43c982330e46 0x131c06f84fb0f22) (w 0x6c26c87950f46 0x143cd81eb070e 0x7840668145077a 0xb402983fd08d2))) (q (q (w 0x44c0488097005e 0x51402983bd01f6 0x184c4e181e4805b 0x25bc16d862f0f5a) (w 0xaa417387930466 0x34c22084fb08d2 0xb402f8af5098e 0xe1c00d87950f46)) (q (w 0xef4002879b03d6 0xb63a1807f028a 0x1372017c66d0d4d 0x1eb44b7848908ea) (w 0x1e9c0f482a9005e 0x117409783bf05ba 0x1e543d187930466 0x7ac00d8105070e)))) (q (q (q (w 0xb439280050f36 0x13640718742805b 0x1034392402f805a 0x102426487431056) (w 0xbc3d381050f26 0x143cd81eb005a 0x128c0ed87a080a7 0x19fc5ea84f301da)) (q (w 0x6c30680530f5a 0xbc3d382370812 0x1e6c0f58105005a 0x4143c98599000a) (w 0x10d4002879b03d6 0x1d416b8034805b 0xb43ce801b080e 0xbc18b879a805f))) (q (q (w 0x133411e40358f5a 0x1e7445e803480a7 0x1c3d64035805a 0x1204313823312de) (w 0xbc3cd802d0f3a 0xb63a180350496 0xb43d5819d12a1 0x7c201ac02f0f36)) (q (w 0xd451580531492 0xb43d58425146a 0xb6017879b07be 0x14c0d8859f082d) (w 0x14fc51a8ac914ae 0x17f421383df0ece 0x1e72017c02d0f52 0x1ea401780a5000a)))))))) (q (q (q (q (q (q (q (w 0xfcc316402f805a 0x193c0fa84b10566 0x1e4c3ca89cd17ea 0x1844017879b04ae) (w 0x1ea429987a10b06 0x19ec5974035805a 0x2052029c02d0f52 0x8cc01a87a7005a)) (q (w 0x189c01687a904ae 0x95c2068792806b 0xd34392802d0f52 0x17e01687a9027e) (w 0x19ac02f8123029d 0x1ea421b80350f5a 0xd8c2794035805a 0x124c1ed805300bf))) (q (q (w 0x10dc01a84990ce6 0x15a01ac02d0f52 0x25442cb87a700c2 0x198c3b385fb03ba) (w 0x1ea40ad8b3f0bda 0x1e74017879b005a 0x91c3a14053806a 0x1e8202bc02d0f52)) (q (w 0x26dc3d685331286 0x9401a879d005e 0x95c3c9805300ae 0x1ea41a6802d0f52) (w 0xf4c3d0402f805a 0x128c12b87930a66 0x1e4401687a9005e 0x14e01682cc806b)))) (q (q (q (w 0x186017849714dd 0x202419d826704d1 0x198c02980610132 0x95c29980350f5a) (w 0x15c01687a90b4a 0xd601687a9069a 0x56c3ce84c9005d 0x14e01a802d0f52)) (q (w 0x14c3d681db0699 0xbc25185330f42 0xb43d480350f56 0xbe1058742805b) (w 0x274c1d484130649 0x5c201ac5830b5a 0xd42ac8641131a 0x16fc01e802f0f3a))) (q (q (w 0x155c4e6820d0c1e 0xb43cc87950f46 0x13c10940358f36 0xac401e845b172e) (w 0x7242e082a9004a 0x2734329820d02e6 0x19143d18557150a 0x1e4c3cd803d8b06)) (q (w 0x1143d585ef006a 0xec0ed802d0f32 0x13e03b8792806b 0x1e4c0168aeb0f31) (w 0x772029c0350106 0x17bc33386030982 0x15e01687670356 0x186260842b1449))))) (q (q (q (q (w 0x111a039c4c116a9 0x1840398331031a 0x20aa030c6030a2e 0x117439287430982) (w 0x1e9c039c7ab0f26 0x1e7402b80610cda 0xd43d6808300a6 0x14e0288042806b)) (q (w 0xb43cc80350f36 0x15e0d0829e806b 0x9201ac0351031 0x19140fb82a90642) (w 0x2d0c2a840618b06 0x1e6203ac58303e6 0xeda03cc02d090e 0x1bb203dc2b3056e))) (q (q (w 0x1b2c3ca82b9041e 0xc8203fc7a30d76 0x128c03f80250c16 0x2acc3ce842b0552) (w 0x2b4412f807b0d86 0x1e543d1858306d2 0x184431781ad0c8a 0xa5c392407b930a)) (q (w 0x4d43a1807f8156 0x1bec25983dd07ea 0x1aec1a2834906de 0x296c20387a30a72) (w 0x1e643d3804d0f26 0x1343c98071005a 0x26140d6807b0f4e 0x140c30880790c5e)))) (q (q (q (w 0x1c629587a1006a 0x10ac20b831d00c1 0x190411385d50bbe 0x1542030c2d70f4e) (w 0x193c0fb86dd15ba 0x47416c838b0d76 0x15644fd85ad060a 0x128c3d18bf500c2)) (q (w 0x160c138860d080e 0x1b7400940618f4e 0x2a7432786bb0b7a 0x29840e1855080f3) (w 0xebc017879c80f7 0x97c35d86c703de 0x68c1c5807b00f2 0x101c3d189fb0b5a))) (q (q (w 0xbe3c985830f56 0x286c52184770215 0x19e43ce84a7095a 0xbc2ac81ad0c7e) (w 0x14dc3d380610f26 0xd4281879504e2 0x14ac3d0802d0f32 0x18603887ab0bde)) (q (w 0x96436e837105e9 0x67a045c6bb0d8a 0x1f41514091918a 0xe941d7879d00fb) (w 0x1b1c4fd85ad03de 0x1e4c04886bb0116 0xb43cc85830f2a 0x2aca049c7a3080e)))))) (q (q (q (q (q (w 0x16b4215879d0752 0x303c045860b0642 0xaa40498bf5004a 0x128c3ca87a300f2) (w 0xb43cc8645080e 0x2443c9408b8b06 0x16b416f8259040e 0x12b41c583cd0f3a)) (q (w 0x22e2c1808b068a 0x2461c58c030799 0x170c1f7830907e1 0x136c55a84850dae) (w 0x137c03e40938b06 0xe94049879d0546 0x1e8c2b281a50b62 0x160c04884070f2a))) (q (q (w 0x24a04bc02d0f32 0xe9403e879d0752 0x24404b85ad023a 0x1e6420387950f46) (w 0x193a03ec583005a 0x286c04984530082 0x1ec1c589fb06d6 0x160c03e808b00ea)) (q (w 0x1e6420387950f46 0x140c030803b005a 0x1c429587a1006a 0x27f4170403b8086) (w 0x81c3ce81350b62 0xe940be83630e4a 0x6d410f40418f4e 0x1cc34240618aee)))) (q (q (q (w 0xca40fe8b8d00c2 0x1043d383150bc6 0x174429d87670a6e 0x20c3c985df07ca) (w 0x14ac01d87ad0c06 0x1d0a030c0350946 0x104030834300ca 0xd425183150a6e)) (q (w 0x20c3c987ad0c06 0x10601d83e50bbe 0xf9c0208a4905f5 0xd601a84a30ece) (w 0x1eb401a88b70e85 0xb41ca816b0076 0xe445740358086 0x17041d140399302))) (q (q (w 0x10615885268077 0xa1413a8a390139 0x9402080f905c2 0x19143ca87a30f22) (w 0x1e644d184ad1442 0x73c021c133005a 0x65c038c4e700c3 0xb43cc87430266)) (q (w 0x3da039c03508d2 0xc6428a80b702b2 0x126c37f837f06f2 0xe3407880eb0bc6) (w 0x1e6421880e70a22 0xd424e85ef0356 0x268c2518743005a 0x13643cc80730f5a))))) (q (q (q (q (w 0x2c82039c133005a 0x1e9c07c83af00fe 0xe2c3c887430a6e 0x6ac4d184e700e6) (w 0x1e543d1849d0266 0x1e6426c803508d2 0x2b5c14c4073805a 0x1e9c4c685830b7e)) (q (w 0xb43cc808300ee 0x92c21880730f26 0x1cc3c9852b0f42 0x25401740758e86) (w 0x814057828b095a 0x1e843c8824b016e 0x1d0c03a86070c16 0x11a43ca87a30c4e))) (q (q (w 0x20c03b87a7006a 0x1e4c3cd802d0f32 0x170c0f1402f80e6 0x76c5f58485094e) (w 0x158429587a10b06 0xbc3d58611130a 0x11a428187950f46 0x20c03b87a7006a)) (q (w 0xb43cc80730f26 0x1e4c12b87a900a2 0xbe016879900e6 0x14e01680530f31) (w 0x49a039c9630069 0x19b437f80650186 0x96c03987ad09da 0x1e6c3a1830d0ece)))) (q (q (q (w 0x8cc3d5853b00a6 0xbc3ce84ef09d2 0x23540e74065806a 0xb43cc874300ca) (w 0x4ec20540658f56 0x1d0c21580730f5a 0x14c3cd802f0f3a 0x19603282330f56)) (q (w 0x36c37f8315014d 0x4422383b5083e 0xd43b38495091a 0x1e743a1830d0856) (w 0xbe029879b005e 0x1e6403288d50495 0xbc3d58743005a 0xcb42188410805f))) (q (q (w 0x14e0178544806b 0x12601780490a89 0x1902032c583020d 0x1ce30785bd160a) (w 0xb43cc80511029 0x95c119863080eb 0x1e9c2ad83950f52 0x484022848700ea)) (q (w 0x1e64017879f080e 0x8cc4b34075805a 0x95c017879f0f56 0x19cc216844480ef) (w 0x1da03dc0750f36 0x1e6403d87ab090e 0x1de3a187a7005a 0x1e643c88a8f05fd))))))) (q (q (q (q (q (q (w 0x1ee12b8793005a 0x1e8c2bc80650f59 0x13fc03a879b0f2a 0xbc3cf85330f42) (w 0xb43cc815b0f4e 0x1e4c03b879d0266 0x19629f807b04ae 0x1eaa03bc8970e85)) (q (w 0xb43cc8077029a 0x281c3c84077809a 0x8cc3a1862f01ce 0x1d43cd86030f56) (w 0x80c0b3407b819a 0x11a427f803300f6 0x13042978b550f42 0x13421580770f5a))) (q (q (w 0x1d43cd802f0f3e 0x22dc03887ac8067 0xfbc3a183d10862 0x1e6423d80750f36) (w 0x71a026c133005a 0x160401f87ad1566 0xc7419687a11192 0x1d0c21880e10832)) (q (w 0x1e543d18aeb0946 0x1d43cd802f0f3e 0x1e74099802d0f32 0x1e7c02683010066) (w 0x1e740168799005e 0xcc3ce81970066 0x1e64027802d0f32 0x13c3cc4033805a)))) (q (q (q (w 0x277c3d6403f805a 0x19d433687ab045a 0xfc019802d0f32 0x139c0308742809f) (w 0x1e740cb813308f6 0xfc0168799009e 0x139c30988dc80c3 0x1eac116862f15d6)) (q (w 0xc0403087ad0cca 0x11ec0998197009a 0xcc01f804f0f3a 0xbc3cf87950f46) (w 0xce03a802d0f32 0xfe019806500a5 0x10643d680e70085 0x128c01f832d006a))) (q (q (w 0x139c3a18aeb0862 0xb43cc847b0266 0xc7a01ac0750f36 0xd2c4b08583071e) (w 0x1e8c27f803d089a 0x1d43cd802f0f3e 0xb9201ec0330f4e 0xf43d0803f865a)) (q (w 0x1d43cd80350f3a 0xb9400882de8087 0x1d9c021812f0e4a 0xd43ce80750f36) (w 0xbc3cf81850f56 0xcc3d387a30f2a 0x8b44b340438e86 0x1e9c017879f0f56))))) (q (q (q (q (w 0x1243cd404d8066 0x126019806500ea 0x1241b181af09e5 0x13040268667064e) (w 0x10ac3d380430f5a 0x1d43cd80350f3a 0xc9c02f40438066 0x12621584c10cce)) (q (w 0x2164097803d0f41 0x1eb41e583630e4a 0x1e6424387ab0092 0x1e740218469005a) (w 0x1d43cd8033006a 0x23ac0778024809b 0x1e9c03a879b0e4a 0x5143a140258066))) (q (q (w 0x1e841968419004a 0x10ac27a812d007a 0x121c3d580490f5a 0x10c234802d0f32) (w 0x1e6c01980350f3a 0x1e6c261804d00ea 0x9601a879d00ea 0x11ec1fa80b70495)) (q (w 0xb43cc820b0f3a 0x6143d580750f36 0x1e8c3ca802f0f3e 0x1e9c01287930106) (w 0x11c201ac7430066 0xd4449987a10322 0x16fc1e883d51746 0x9e414585090a16)))) (q (q (q (w 0x2dc068868f131a 0x1e7423d824b01c2 0x1eac03a879b0416 0x20c3d18795030a) (w 0xcc3d380250f26 0xb401a87990602 0x963a1802f0f3e 0x2841f581210491)) (q (w 0x20141b1402d8242 0x110c33c891f09fa 0xb433c823b028e 0x6c12b875e805b) (w 0xb601687510706 0x10ac10181d51391 0x1364016820b16be 0x94c012402d8cf2))) (q (q (w 0xce1ad874e805f 0x187432c833b0c79 0xadc2398980806b 0x10e4d6862e807b) (w 0x92026c2390049 0x484428404f8a62 0x1443ea4053907e 0x150c012405f8fa6)) (q (w 0x196296802480c3 0x1c630e86670c71 0x9203ac5410049 0x14f4012405980b2) (w 0xeac52e803080ef 0xb5c2a080268063 0x14d40124027804a 0x10e021881080f7)))))) (q (q (q (q (q (w 0xa9203ec00b0fb1 0x15041a0407f851e 0x1ae03589808107 0xf7c5b3859f03f9) (w 0x4cc3a9408b865e 0x1cec02887308123 0x6c12140938e66 0x13440d840958faa)) (q (w 0x20c01240978996 0x26602282148107 0x7ea04ec3c906c5 0x153c04640a18982) (w 0x296221850e811b 0x9ca053c6030661 0x10ac20540a9886a 0x27e58f809e8177))) (q (q (w 0x141204dc2f30135 0x162c2c740bd85de 0x34e28d80448187 0x92036c06d0049) (w 0x174012406380c6 0x36e122802480bb 0x1fb2012c24d0049 0xb2206fc7f30016)) (q (w 0x1ec43b40cb8196 0x136c0f9893281c7 0x396308847d095a 0x1d3a036c06d01f5) (w 0x20a073c7610036 0x216a06bc0dd01ae 0x266406340dd80ea 0x31e0a889f10156)))) (q (q (q (w 0x3ae40880ab02a1 0x3b64a18a9703ed 0x2174028800b105d 0x1ac56f40f180c2) (w 0xe416d8a1d15c2 0x23fa035c2af0412 0x214a010c0230042 0x23b406340f181e2)) (q (w 0x216c0788051105e 0x101c161885f00ea 0x1fc4144806110ba 0x101c161885f005e) (w 0x342063c06110ba 0x32c35f40f188f6 0x34413282790d1a 0x82447f8bc502ba))) (q (q (w 0x20a065c0b709fe 0x3e00780150032 0x44215811f13ed 0x2ec11080090092) (w 0xb044f7800e802b 0x3a00cc423057a 0x27205dc2c1098e 0x10d427d84f70916)) (q (w 0x164031808281a3 0x18e063884080b3 0xd9a046c08d1109 0x1bd4051c0a317de) (w 0x36c3f240f78556 0x1f8416587d881f3 0x2b84081803081ff 0xc605a85c10b7a))))) (q (q (q (q (w 0x1f4c40880ab011d 0x13b4217805901b6 0x2d65148760811f 0x1f32082ca2910bd) (w 0x41e06d87d7032e 0x8416781031705 0xfd42e1828b04f2 0x11ec4c6820504ca)) (q (w 0x1fdc3fa87fb016e 0x41c0428a8f0412 0x42c54787f08217 0xd9a083c075020e) (w 0x65c3a4410b819a 0x41e0838753020e 0x3fa00ac6670029 0x3e414180db00ee))) (q (q (w 0x41c5478075002a 0x11a41ad8be481f3 0x180c18780490312 0x1d841f488d88093) (w 0x3e403a80490eba 0x23543ff4049820e 0x1240838075002a 0x3e6141883c8093)) (q (w 0x3da07fc2810fd9 0x1fac29380ad0342 0x204414f801f0266 0x20d406d87d301fe) (w 0x20bc3a787ed1006 0x23a07bc0491066 0x3dc3a7801501f2 0x5603a80490fda)))) (q (q (q (w 0x2102024c0771085 0x23e00a8051032e 0x2572024c0510091 0x199c2218327013a) (w 0xfa4178875101ef 0x1d4028884b0092 0x5412a8015011e 0x23e03b88308093)) (q (w 0x4045ad83730c11 0x82457086970266 0x20bc40188350056 0xdcc30486f48057) (w 0x3e6140852716b6 0x20cc047802b002d 0x12400a87ed105a 0xfca015c0490e9e))) (q (q (w 0x7b42d885b30b0a 0xe9404e80930892 0x11a415584f51056 0x20e406680f3115e) (w 0x4ec26480a500da 0x1184570801f0156 0x36c3e98209075a 0x110c07b883d0506)) (q (w 0x20cc40188350c1a 0xac00a80490fda 0x212200ac0490e9e 0x92015c015004a) (w 0x248452f4049802a 0x1b8400985810b52 0x14423d810109ce 0x13540488a7b0a8e))))))))) (q (q (q (q (q (q (q (w 0x187402488d909fe 0x12dc575408f8056 0x153400986df0dfa 0x1441a783530a96) (w 0x4c04783c48027 0x1243a980150c8a 0x2362009c0490eae 0xb3c043408f804a)) (q (w 0x21e27f8a4b0046 0x29442ad86310eae 0x2c3452d8025011e 0xb42047c62708f2) (w 0x156c3e18a79010e 0x215c42a807710a6 0xac00a8013011e 0x1d4012875c8027))) (q (q (w 0x1bb400a80130057 0x943a84013802a 0x4e0098051002a 0x21e42481cf148d) (w 0x21240e78a0505a1 0x21e1e280870ab6 0xa9c14480310589 0x943ab8759090e)) (q (w 0x7fc1e28085010e 0xc600a80130b4a 0xc601880150dd9 0x5601880150055) (w 0xbc42ad858705a1 0x144084884301ee 0x54278805100d2 0x1243a740138026)))) (q (q (q (w 0x4cc0a140138026 0xae0178012802b 0x11ec27f81030195 0xc10487590eaa) (w 0xc601587570056 0x1d1c01888d50209 0x13c4015801300ee 0x23543b040318056)) (q (w 0xc4028824903fe 0x4a018c0130056 0x4c088803108d6 0xc62ad807e8027) (w 0x1d4009802b0e9d 0xa52015c07b0027 0xc23d8aeb0906 0x1392024ca43044a))) (q (q (w 0x301c14a83a70952 0xaa00ac133002a 0x22c20b4087800e 0xf7c3018b67012e) (w 0x322047c4250012 0x2e3414980ab08c2 0x13541ef860316fe 0x24e01587470ec2)) (q (w 0x24dc1a0805d0685 0xbf419183910052 0xc2c212800907be 0x109404940298362) (w 0x1a1405381b10616 0xac0dc860d011e 0xac2a980870e92 0x21e247800e80bb))))) (q (q (q (q (w 0x1d1c005898f00fd 0x1204107407f8056 0xc0e9807f0eae 0xac002805d016a) (w 0xac00280070ea6 0x11a02ec02b0aa6 0x16c49b86230a02 0x17413e82fd0052)) (q (w 0x6e40478b7f082e 0xf7c3018005084a 0xac53280090056 0x314041402980ea) (w 0xa626a8028808f 0x1ba02dcb670ec1 0x1762a7854b0ff2 0x1a941fa80210d15))) (q (q (w 0x21401c80d50172 0x3b203fc0b10412 0x3a047c2b11296 0x3e215841f0786) (w 0x2aba049c00903f9 0x2413740978012 0x460048010814f 0x52a004c0090115)) (q (w 0x87401e828b04f2 0xf610480b7040a 0x2252045c8bf0ebd 0x10c4446808f000e) (w 0x20ea003c8770ebe 0x1f8a003c007151e 0x1d7c045800701b6 0x2cc0cd400780f6)))) (q (q (q (w 0x1a047c209015a 0x11a003c06100ea 0x4cc14a4047817e 0x362058c4a9094a) (w 0x301c05840b38dce 0x1c42688811042 0x2ca058c08b0fc6 0x301c272846f074e)) (q (w 0x2084058828109c6 0x223404587e31102 0x2c6045813300ea 0x2c605880db0ebd) (w 0xb0421080a90fa1 0x25a059c4430276 0x19fc493849302f6 0x4ec14083eb0166))) (q (q (w 0x2c442e875f05ae 0x25c069883a812f 0x22c003884d112a 0x20ac1ec40078fc6) (w 0x22343af80b110ba 0x25c2348c2c812f 0x223400e886b0ab6 0x4ec0fc88930992)) (q (w 0x2c4003885d0116 0x28b441d40078ebe 0x22c3f18209000e 0x1843af80db00ea) (w 0x1d84005886c800f 0x2b40678526803b 0x138c1d984e08117 0x1624256864c812f)))))) (q (q (q (q (q (w 0x2ce14888788163 0x2d628f81810a41 0x1d8205cc11b0435 0xa442240bf805a) (w 0xa43f340c590f6 0x13c42a40cb8faa 0x200401487ee81a7 0x366130885e81ab)) (q (w 0x23fa04ac0950fc9 0x2cb2079c811034e 0x21a02bc27f00ae 0x141c10c4087892e) (w 0x157456085ac81ef 0x21bc014884281ff 0x212c01488908203 0x41e03a81ca820b))) (q (q (w 0x14a04cc099108d 0x16f4092402b8056 0x1743fc80790ca6 0x163419240538562) (w 0x1b0c37080b50a46 0x20fa03cc6bb0d66 0x2d60148861000a 0x11442ec82670069)) (q (w 0x27427980a105aa 0x246419386670376 0x3421a885100e2 0xac161801b0be2) (w 0x2ea006c007016a 0xae21a80d10152 0xae01580750cfd 0x255c06180e51309)))) (q (q (q (w 0x234a01ac90d1136 0x1ec42a403b8076 0x27623587f280e3 0x3c2050c0750eb9) (w 0x1642054c74f0066 0xf0415182df025a 0x3bc305800f092a 0x23543b080bf0e92)) (q (w 0x1d3c01988110e8e 0x60c46c400f800a 0x1c3a880290ec6 0x3a404140bb8142) (w 0xc4c04984d30112 0x28ac200848f010e 0x24e2f883df084a 0x16c053874702f6))) (q (q (w 0x1d4c05480bb0ec2 0x3e0508751001e 0xe1c5f5808700e5 0x13fc07f8139060e) (w 0x160c2f883eb06e6 0x1aec36a86dd11b2 0x1ec3ab81750d22 0x1d6405387470412)) (q (w 0x1c3a880290ec6 0x2fc3a987610142 0x192c07f405b8e92 0x1fc057803d06aa) (w 0x8c058846b0e8e 0x1a241fa85bf0b86 0x1d3c019847b0d1e 0x1d2405f875300b6))))) (q (q (q (q (w 0xa3c13c82810516 0x1d64042800f04e2 0x1c3a880290ec6 0x2ac127400f8142) (w 0xce141855b02a2 0x156c0a880ab0171 0x1d7403b8755051e 0x101c292843500ea)) (q (w 0x3c003805101ce 0xc43ae405b8ea6 0xc603a805b11b2 0xc402dc04501cd) (w 0x1fea007c007001e 0x13c4224031805e 0x23c5ad40739096 0xac401c8209010a))) (q (q (w 0x1fe06d800e8073 0x41403f80390fc1 0x3c0278031000e 0x1fc01c87da8063) (w 0x20ca043c007018a 0x21e400c828f13be 0x1fd410581470cfa 0xc40628875010e)) (q (w 0x66039800f000e 0x6600c80d310b5 0x21a018c07b1089 0x1ce018800f007e) (w 0x23e018803f001d 0x3c105818310f1 0x1cc04788630fea 0x31200cc0310032)))) (q (q (q (w 0xc40078019007e 0x3a00cc071000e 0x19400c4031805e 0x21c01887f48033) (w 0xcc3ec40198032 0xfe0038407012a 0x21d2032c13b001d 0x1fc3ed807501d6)) (q (w 0x3c063856d0872 0x6420380b30506 0x1c603d8863000e 0x18540978a730295) (w 0xf8c1ff804308d2 0x3ec03380590e6a 0x2ac18d813b01ae 0x1ac2308b91003e))) (q (q (w 0x1fc3ed8209075a 0xa0c03885030bea 0x21c4042860d05ae 0x1ec2b684390166) (w 0x640638407000e 0xbc3fa4043801e 0x10e007807b0086 0x166394813700cd)) (q (w 0x1ec43c80fd0085 0xa3c07587fa8087 0x37c400843d014a 0x42a033c00f07d6) (w 0x43c036803b14b6 0x2b40078085025a 0x33a01dc2831022 0xec1718b770342))))))) (q (q (q (q (q (q (w 0xa7c046801f015a 0x82404280f51022 0x19c141800f087a 0x18c003801b0086) (w 0x22a01dc00f01fa 0x2141408b5b06e6 0x19e3ff82090762 0xdcc05680cf115d)) (q (w 0xa040368811019a 0xec403380630276 0x2643ff801d01ea 0x82404280430076) (w 0x1c00d800f087a 0x41201dc00f005e 0x1fbc21e803300ea 0xec007800b0202))) (q (q (w 0x21407c4033800e 0x213c00682090762 0x211c1f587ef0066 0x2c08084ff0206) (w 0xec0628209001e 0x3c017800700f6 0xce00788f5001b 0xfc01dc0750fc1)) (q (w 0x3c005843d001a 0xce00780db0066 0x1f5201fc0db0129 0x34019804381b6) (w 0x4ec015400d801e 0x3c00d86450c1a 0x3445e8063000e 0xae007802f001e)))) (q (q (q (w 0x334031813b00d9 0x1ffc07a833500ce 0x3c00e8099087a 0xbc003801b012a) (w 0x1ec007802b0166 0x3c06d8007001a 0x3dc1c9809a803b 0x204444d890d0ace)) (q (w 0xac4005884317aa 0x211c1f5800f0412 0x3c02182830c22 0x1fba005c01d001a) (w 0x74005802b805e 0x160c034400b801e 0x8240ba805700a6 0x74422800d0067))) (q (q (w 0x74007802b00f6 0x1c007800b007e 0x2c00985488017 0x1192006c00700f6) (w 0x2c306805f021a 0x2eea00ec007001a 0xae15884ab04a2 0xcd4066873700d9)) (q (w 0x19400788ed0412 0xd84003802b0586 0xbc40598045012a 0x2c003807b003a) (w 0x36c007802f001a 0x2c21d400d801e 0xcc422401d801a 0x1c03d801310a2))))) (q (q (q (q (w 0x7401f800b001a 0xd82006c00f000e 0x3400e82f10062 0x28c361400b8016) (w 0x2b417182ab0342 0x222404281330a4e 0x7c43d820915c2 0x354140829f1022)) (q (w 0x101c065807b0052 0xfac05a80070016 0x22f4006c0070016 0x2aec00484188027) (w 0x3c21480e11412 0x4c3ff800b07be 0x101c00680390013 0x2ac02c401d8016))) (q (q (w 0x1834007805503d2 0xdc03c401f800e 0x282404984ff008e 0xacc156801f00fa) (w 0xafc099852705c6 0x743ed87e501c2 0x101c004805d0026 0xf7c007842900f6)) (q (w 0x1fc2004c00d0016 0x2043eb4005800a 0x2c20380388027 0x240028013003b) (w 0x341f5800b080e 0x740cb87d2800b 0x2a3c0654009800a 0xa42038009107e)))) (q (q (q (w 0x2600380050016 0xd5401083010079 0x3cc25683f50b7e 0x2dc057847b131a) (w 0x20043fb8407010a 0x1fb43e6800b0052 0x2600380050012 0x1aa41d281ed1261)) (q (w 0x20ac04f84f50e52 0xb9409d84c30022 0x1f5c21784070032 0x743f2800f0016) (w 0xcf4151400d8012 0x3c172813b0022 0x2400687f10ffe 0x2a3c06a40098016))) (q (q (w 0x24006c83f0196 0x101c00280070052 0x30843e940098016 0x23543f64011821a) (w 0x3400480050022 0x2c0148407000a 0x3c06d8031000e 0x1e5b38092800b)) (q (w 0xac414e80cd01d9 0x160c0bb40098b06 0x122005c2250006 0x442006c7590266) (w 0x14060400f800a 0x4e00281608023 0x250200cc0050dd9 0x1417e401d800a)))))) (q (q (q (q (q (w 0x8600280c8803f 0x92015c0050789 0x140264025800a 0xbe012875e800b) (w 0x7c2128a490105 0xc608a802a803f 0x8400f80890ae5 0x1c2128b670022)) (q (w 0xc4008c025000f 0x1d2200bc069002e 0x5e00b801f804a 0xa24417801110bd) (w 0x9404882b105ba 0x5c3eb88410fe2 0x1f0c01a4017800a 0xaa010c55b1802))) (q (q (w 0x1d541588021000e 0x1dc00187470eb2 0x1d3a003c017004a 0x1d42003c007004a) (w 0x1d4a003c007003a 0x1e003801d804a 0x1fcc00881850ffd 0x1fb43f780770fee)) (q (w 0x1400b8003000e 0x12b44c1818e800f 0x9d457584e705c2 0x255c23d81330082) (w 0xc03a88690562 0xec03b800700ba 0x94006401181ba 0x1c00882b112ae)))) (q (q (q (w 0x360128746800f 0x1400c801d000e 0x2e3c0154007801e 0x21ac3f982b50023) (w 0x72c008401780ee 0x1c03a888d0ff6 0x76083802a8023 0x1c00e80050fc5)) (q (w 0x1bdc04b401d8022 0x14a42aa8c0f0ae2 0x23f4156854b0b1a 0x184425584ff1136) (w 0x8403a88688043 0x1f6a010c077010a 0x1f82018c005009e 0x1d1a018c03101b6))) (q (q (w 0x2b9c0108031000a 0x1840088007003a 0x1ff400d87fe8023 0x8602d875e803b) (w 0x42018c0950fc5 0x1a640714011804e 0xac00d8011003a 0x20d400a401b800e)) (q (w 0x894001801b0fda 0x5600380450022 0x101c00a80050061 0x1fdc0c24015800e) (w 0x5c1128003171e 0x5e00a8011000e 0x2e8c52781550095 0x12ac55f87f28037))))) (q (q (q (q (w 0x293400d401d80ee 0x156c30886270956 0x1c00b801d00ee 0x3c03080150022) (w 0x1c06c89168023 0x4406e40078022 0x215c4058184802b 0x444298007002a)) (q (w 0x943aa400780ee 0x94050401180ee 0x10ac2218750802b 0x6e03d8756802f) (w 0x5c01287510012 0x140068015000e 0x1c016801e8013 0x4a003c0090056))) (q (q (w 0x79a006c6910d5a 0x542c187f30fee 0xc004800f00ee 0x1ec4314013800e) (w 0x7603b8013002f 0x1ec00a88710309 0x1c009801d0006 0x4c004809c8027)) (q (w 0x2d8c0c2400980ee 0x5400380090ab6 0x1e009822500de 0x1834004c0250041) (w 0x42c94013800e 0x144c286800d0b8a 0x152c2c58b5d0316 0x243444d8277050e)))) (q (q (q (w 0x1c2ad898517aa 0x4c00a8bd90c22 0x545ec80170562 0x2f52000c0770026) (w 0xc000898f140a 0x4c31380150b4a 0x5a000c00500ee 0x1c00a88650016)) (q (w 0x1dc3ec80770026 0x540c28012800f 0x2c00787f68017 0x140018001000e) (w 0xe030802e8003 0xa43b140018002 0x9400180058ea2 0x400240038002))) (q (q (w 0xe00480028003 0x601780250001 0x184c24487590179 0x29e44f886310046) (w 0xf5c3ae855b0252 0x144012828900ea 0x44000800300ee 0x184012801b005e)) (w 0x32 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h20 h28 h44 h58 h59 h64 h79 h92 h100 h116 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4078,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1226,Z2167,(R u121 Z3036 121)⟩,⟨⟨Z336,Z4156,Z336,Z336⟩,(R u14 Z1512 14),(R u14 Z2345 14),Z3313⟩,⟨(R u79 Z660 79),Z1729,Z2537,Z3756⟩,⟨Z982,(R u101 Z1940 101),Z2806,Z4004⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4097,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1331,Z2222,(R u121 Z3138 121)⟩,⟨(R u65 Z437 65),(R Z1547 u78 78),(R Z2381 u78 78),Z3385⟩,⟨(R u79 Z757 79),Z1784,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3895 u12 12)⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),Z2852,(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1426 92),(R u100 Z2266 100),Z3209⟩,⟨Z495,Z1586,Z2414,Z3522⟩,⟨(R u79 Z813 79),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z2692 100) 116),(R Z3921 u12 12)⟩,⟨Z1129,(R u100 Z2048 100),(R u57 Z2925 57),Z4044⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4140,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1456 21),(R u101 Z2317 101),Z3263⟩,⟨(R u79 Z545 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3649⟩,⟨(R Z904 u20 20),(R u101 Z1898 101),Z2767,(R Z3938 u12 12)⟩,⟨Z1182,(R u121 Z2096 121),(R u121 Z2941 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4084,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1239 57),Z2181,(R u121 Z3040 121)⟩,⟨⟨Z369,Z4160,Z369,Z369⟩,(R u14 Z1516 14),(R u14 Z2349 14),Z3318⟩,⟨(R u14 Z681 14),(R Z1735 u36 36),Z2551,Z3816⟩,⟨(R u116 (R u92 Z1033 92) 116),(R u37 Z1959 37),Z2814,Z4012⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4101,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1358,Z2253,Z3166⟩,⟨Z455,Z1553,Z2387,Z3427⟩,⟨(R u79 Z775 79),(R u100 Z1796 100),Z2646,Z3902⟩,⟨(R u21 Z1082 21),Z2025,Z2869,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1431 92),Z2276,Z3227⟩,⟨Z505,(R u79 Z1591 79),(R u79 Z2418 79),Z3551⟩,⟨Z823,(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37),(R Z3925 u12 12)⟩,⟨(R u21 Z1140 21),(R u100 Z2054 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4048⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4144,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1478 85),Z2329,Z3294⟩,⟨(R u79 Z551 79),(R u92 Z1650 92),Z2464,Z3665⟩,⟨Z925,(R u37 Z1907 37),Z2771,Z3983⟩,⟨Z1196,(R u121 Z2109 121),(R u121 Z2945 121),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1251 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨⟨Z401,Z4164,Z401,Z401⟩,(R u14 Z1520 14),Z2366,Z3323⟩,⟨(R u14 Z688 14),(R u100 Z1752 100),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3825⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z2829,(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u100 Z2258 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z469,Z1560,Z2399,Z3495⟩,⟨(R u14 Z792 14),(R u100 Z1801 100),(R u116 Z2680 116),Z3907⟩,⟨(R u85 Z1105 85),(R Z2033 u36 36),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4035⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4132,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,(R u92 Z1436 92),(R u37 Z2287 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z532,Z1597,Z2425,Z3612⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1882 37),(R u101 (R u85 Z2736 85) 101),(R Z3930 u12 12)⟩,⟨(R u21 Z1144 21),Z2064,(R u121 Z2933 121),Z4052⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4148,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1500,Z2335,Z3300⟩,⟨Z558,(R u37 (R u1 Z1672 1) 37),Z2478,Z3689⟩,⟨Z930,(R u37 Z1913 37),Z2790,Z3988⟩,⟨(R Z1205 u20 20),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2978 121),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2218,(R u57 Z3118 57)⟩,⟨(R u1 Z408 1),Z1537,Z2376,Z3352⟩,⟨(R (R u14 Z695 14) u142 142),Z1757,Z2607,Z3868⟩,⟨(R u85 Z1066 85),(R u101 Z1987 101),Z2841,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4120,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1422 92),Z2262,Z3205⟩,⟨Z479,(R Z1574 u15 15),Z2409,Z3506⟩,⟨(R u79 Z809 79),Z1817,(R u116 Z2686 116),Z3914⟩,⟨(R u85 Z1110 85),(R u100 Z2044 100),(R u116 Z2896 116),Z4040⟩⟩,⟨⟨⟨Z175,Z4136,Z175,Z175⟩,(R u92 Z1440 92),(R u101 Z2304 101),Z3259⟩,⟨Z541,Z1608,Z2435,Z3639⟩,⟨Z883,(R u101 Z1890 101),Z2753,(R Z3934 u12 12)⟩,⟨(R u85 Z1166 85),(R u57 Z2076 57),(R u121 Z2937 121),Z4057⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4152,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u14 Z1506 14),Z2341,Z3306⟩,⟨(R u92 Z607 92),(R u101 (R u65 Z1698 65) 101),Z2485,Z3703⟩,⟨(R Z957 u20 20),(R u101 Z1936 101),Z2797,Z3996⟩,⟨Z1220,Z2161,(R u121 Z2982 121),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4081,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1228,Z2168,(R u121 Z3037 121)⟩,⟨⟨(R u79 Z343 79),Z4157,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1513,Z2346,Z3315⟩,⟨(R (R Z669 u69 69) u78 78),Z1730,Z2541,Z3757⟩,⟨Z983,(R u101 Z1941 101),Z2811,Z4007⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1339,Z2250,(R u121 Z3143 121)⟩,⟨(R u65 Z443 65),(R Z1549 u78 78),Z2382,Z3412⟩,⟨(R u79 Z772 79),Z1785,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3899⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),Z2855,(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1427 92),(R u100 Z2267 100),Z3210⟩,⟨Z499,(R u79 Z1587 79),(R u79 Z2415 79),Z3524⟩,⟨Z820,(R u100 Z1866 100),(R u116 (R u100 Z2693 100) 116),(R (R Z3922 u12 12) u20 20)⟩,⟨(R u21 Z1130 21),(R u100 Z2050 100),(R u57 Z2926 57),Z4045⟩⟩,⟨⟨⟨Z181,Z4141,Z181,Z181⟩,(R u21 Z1461 21),(R u101 Z2320 101),Z3291⟩,⟨Z546,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩,⟨(R Z906 u20 20),(R u101 (R Z1904 u69 69) 101),Z2768,(R Z3939 u12 12)⟩,⟨Z1190,(R u121 Z2100 121),(R u121 Z2942 121),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4085,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1242 57),Z2188,(R u121 Z3041 121)⟩,⟨⟨(R Z374 u136 136),Z4161,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u14 Z1517 14),Z2356,Z3319⟩,⟨(R u14 Z683 14),(R u100 Z1749 100),Z2560,Z3817⟩,⟨(R u116 (R u92 Z1035 92) 116),(R u37 Z1960 37),Z2815,Z4014⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u100 Z2254 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z459,Z1554,Z2388,Z3430⟩,⟨(R u79 Z776 79),(R u100 Z1798 100),(R u116 (R u100 Z2676 100) 116),Z3903⟩,⟨(R u21 Z1083 21),Z2026,Z2875,(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1432 92),(R u37 Z2278 37),Z3231⟩,⟨(R Z506 u78 78),Z1592,Z2420,Z3608⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1878 37),(R u37 (R u21 Z2716 21) 37),(R Z3926 u12 12)⟩,⟨(R u21 Z1141 21),(R u100 Z2055 100),(R u121 Z2930 121),Z4049⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4145,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1481 85),Z2330,Z3296⟩,⟨Z554,Z1656,Z2472,Z3666⟩,⟨Z927,(R u37 Z1908 37),Z2776,Z3984⟩,⟨Z1197,Z2117,(R u121 Z2973 121),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1265 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨⟨Z402,Z4165,Z402,Z402⟩,Z1527,Z2367,Z3325⟩,⟨(R u14 Z690 14),(R u100 Z1753 100),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3854⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),Z2830,(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4117,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1384,Z2259,Z3187⟩,⟨(R u14 Z476 14),Z1562,(R Z2404 u15 15),Z3500⟩,⟨(R u14 Z793 14),Z1808,(R u116 (R u100 Z2681 100) 116),Z3908⟩,⟨(R u85 Z1106 85),(R Z2034 u36 36),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4036⟩⟩,⟨⟨⟨Z172,Z4133,Z172,Z172⟩,(R u92 Z1437 92),(R u37 Z2290 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z533 u12 12) u15 15),(R u79 Z1598 79),(R u79 Z2426 79),Z3613⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101),(R Z3931 u12 12)⟩,⟨(R Z1154 u151 151),(R u57 Z2067 57),(R u121 Z2934 121),Z4054⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4149,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1501,(R u14 Z2336 14),Z3302⟩,⟨Z593,(R u37 (R u1 Z1677 1) 37),Z2482,Z3690⟩,⟨Z936,(R u101 Z1932 101),Z2793,Z3989⟩,⟨Z1214,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2979 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4093,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2219,Z3129⟩,⟨(R u1 Z415 1),Z1539,(R Z2377 u78 78),Z3372⟩,⟨(R u79 Z751 79),Z1758,Z2610,Z3870⟩,⟨(R u85 Z1073 85),(R u101 Z1988 101),Z2849,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4121,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1423 92),(R u100 Z2263 100),Z3206⟩,⟨(R Z483 u12 12),(R Z1577 u15 15),Z2411,Z3517⟩,⟨(R u79 Z810 79),(R u100 Z1846 100),(R u116 (R u100 Z2687 100) 116),Z3915⟩,⟨(R u85 Z1111 85),Z2045,Z2909,Z4041⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4137,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u92 Z1442 92),(R u101 Z2307 101),Z3260⟩,⟨Z542,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2437,Z3641⟩,⟨Z900,(R u101 Z1891 101),Z2764,(R Z3935 u12 12)⟩,⟨(R u85 Z1169 85),(R u57 Z2080 57),(R u121 Z2938 121),Z4058⟩⟩,⟨⟨⟨Z333,Z4153,Z333,Z333⟩,Z1507,(R u14 Z2342 14),Z3307⟩,⟨Z613,(R u101 (R u65 Z1703 65) 101),Z2486,Z3752⟩,⟨(R Z959 u20 20),(R u101 Z1937 101),Z2798,Z3998⟩,⟨Z1222,Z2164,(R u121 Z3026 121),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4082,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1230,Z2169,(R u121 Z3038 121)⟩,⟨⟨(R u79 Z344 79),Z4158,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u14 Z1514 14),(R u14 Z2347 14),Z3316⟩,⟨(R u14 Z674 14),Z1732,Z2547,Z3810⟩,⟨Z985,Z1957,Z2812,Z4008⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1341,(R u100 Z2251 100),(R u121 Z3144 121)⟩,⟨(R u65 Z446 65),(R Z1550 u78 78),Z2383,Z3424⟩,⟨(R u79 Z773 79),(R Z1787 u36 36),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3900 u20 20)⟩,⟨(R u21 Z1080 21),Z2011,Z2859,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1428 92),(R u100 Z2269 100),Z3211⟩,⟨Z500,Z1588,Z2416,Z3525⟩,⟨Z821,(R u37 Z1873 37),(R u116 Z2695 116),(R Z3923 u12 12)⟩,⟨(R u21 Z1131 21),Z2051,(R u57 Z2927 57),Z4046⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4142,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1462 21),(R u101 Z2322 101),Z3292⟩,⟨Z547,(R u92 Z1637 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨Z920,Z1905,Z2769,(R Z3981 u20 20)⟩,⟨Z1191,(R u121 Z2102 121),(R u121 Z2943 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4086,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨Z386,Z4162,Z386,Z386⟩,Z1518,Z2358,Z3321⟩,⟨(R u14 Z684 14),(R u100 Z1750 100),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3821⟩,⟨(R u21 Z1044 21),(R u37 Z1961 37),Z2823,Z4016⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2255,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z465 14),Z1557,Z2390,Z3488⟩,⟨Z777,(R u100 Z1799 100),(R u116 Z2677 116),Z3904⟩,⟨(R u21 Z1085 21),Z2027,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1434 92),(R u37 Z2281 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u79 Z1595 79),(R u79 Z2421 79),Z3610⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),(R u37 (R u21 Z2719 21) 37),(R Z3927 u12 12)⟩,⟨(R u21 Z1142 21),Z2057,(R u121 Z2931 121),Z4050⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4146,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1487 85),Z2332,Z3298⟩,⟨(R u79 Z556 79),Z1659,Z2475,Z3668⟩,⟨Z928,(R u37 Z1910 37),Z2777,Z3986⟩,⟨Z1202,Z2135,(R u121 Z2975 121),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1271 121),Z2207,(R u57 Z3112 57)⟩,⟨⟨Z403,Z4166,Z403,Z403⟩,Z1530,Z2369,Z3327⟩,⟨(R (R u14 Z692 14) u142 142),(R u100 Z1754 100),Z2592,Z3865⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),Z2837,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z87,Z4118,Z87,Z87⟩,Z1393,(R u100 Z2260 100),Z3199⟩,⟨(R u14 Z477 14),Z1566,(R Z2406 u15 15),Z3501⟩,⟨Z797,Z1809,(R u116 (R u100 Z2683 100) 116),Z3911⟩,⟨(R u85 Z1108 85),(R u100 Z2042 100),(R u116 Z2886 116),Z4037⟩⟩,⟨⟨⟨Z173,Z4134,Z173,Z173⟩,(R u92 Z1438 92),(R u37 Z2291 37),Z3245⟩,⟨(R (R Z534 u12 12) u15 15),(R u79 Z1599 79),(R u79 Z2427 79),Z3632⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),(R Z3932 u12 12)⟩,⟨(R u85 Z1157 85),(R u57 Z2070 57),(R u121 Z2935 121),Z4055⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u15 15),Z4150,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u14 Z1503 14),(R u14 Z2339 14),Z3304⟩,⟨(R u92 Z594 92),(R u37 (R u1 Z1678 1) 37),Z2483,Z3691⟩,⟨Z954,(R u101 Z1933 101),Z2794,Z3991⟩,⟨Z1216,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2980 121),Z4072⟩⟩⟩,⟨⟨⟨⟨Z35,Z4095,Z35,Z35⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2220,(R u121 Z3132 121)⟩,⟨(R Z429 u137 137),Z1541,(R Z2378 u78 78),Z3380⟩,⟨(R u79 Z753 79),Z1765,Z2613,Z3871⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z2850,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1424 92),(R u100 Z2264 100),Z3207⟩,⟨Z488,(R u79 Z1582 79),(R u79 Z2412 79),Z3519⟩,⟨(R u79 Z811 79),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z2689 100) 116),Z3916⟩,⟨(R u85 Z1112 85),Z2046,(R u57 Z2923 57),Z4042⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4138,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u92 Z1443 92),(R u101 Z2310 101),Z3261⟩,⟨(R u79 Z543 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2439,Z3644⟩,⟨Z901,(R u101 Z1894 101),Z2765,(R Z3936 u12 12)⟩,⟨(R u85 Z1170 85),Z2086,(R u121 Z2939 121),Z4059⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4154,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u14 Z1510 14),Z2343,Z3310⟩,⟨Z618,(R u101 (R u65 Z1704 65) 101),Z2487,Z3753⟩,⟨Z980,(R u101 Z1938 101),Z2802,Z4000⟩,⟨Z1223,Z2165,(R u121 Z3028 121),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4083,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1235,Z2170,(R u121 Z3039 121)⟩,⟨⟨(R Z349 u69 69),Z4159,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1515,(R u14 Z2348 14),Z3317⟩,⟨(R u14 Z677 14),(R Z1734 u36 36),Z2548,Z3813⟩,⟨(R u116 (R u92 Z1024 92) 116),Z1958,Z2813,Z4010⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1353,Z2252,Z3158⟩,⟨(R u65 Z450 65),(R Z1552 u78 78),Z2385,Z3425⟩,⟨(R u79 Z774 79),(R Z1788 u36 36),(R (R Z2620 u59 59) u179 179),Z3901⟩,⟨(R u21 Z1081 21),Z2019,Z2862,(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1430 92),Z2272,Z3225⟩,⟨Z501,(R u79 Z1589 79),(R u79 Z2417 79),Z3546⟩,⟨Z822,(R u37 Z1874 37),Z2700,(R Z3924 u12 12)⟩,⟨(R u21 Z1133 21),Z2052,(R u57 Z2928 57),Z4047⟩⟩,⟨⟨⟨Z184,Z4143,Z184,Z184⟩,(R u85 Z1475 85),Z2325,Z3293⟩,⟨Z548,(R u92 Z1639 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩,⟨Z924,(R u37 Z1906 37),Z2770,(R Z3982 u20 20)⟩,⟨Z1192,(R u121 Z2106 121),(R u121 Z2944 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1248 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨Z400,Z4163,Z400,Z400⟩,(R u14 Z1519 14),Z2361,Z3322⟩,⟨(R u14 Z687 14),(R u100 Z1751 100),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3823⟩,⟨(R u21 Z1052 21),(R u37 Z1969 37),Z2824,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2256,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z466 14),Z1558,Z2394,Z3491⟩,⟨(R u14 Z791 14),(R u100 Z1800 100),(R u116 (R u100 Z2679 100) 116),Z3905⟩,⟨(R u85 Z1104 85),Z2031,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4034⟩⟩,⟨⟨⟨Z139,Z4131,Z139,Z139⟩,(R u92 Z1435 92),(R u37 Z2284 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z528,(R u79 Z1596 79),(R u79 Z2424 79),Z3611⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1880 37),(R u37 (R u21 Z2720 21) 37),(R Z3929 u12 12)⟩,⟨(R u21 Z1143 21),Z2061,(R u121 Z2932 121),Z4051⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4147,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1496,(R u14 Z2333 14),Z3299⟩,⟨(R u79 Z557 79),(R u37 (R u1 Z1666 1) 37),Z2477,Z3670⟩,⟨Z929,(R u37 Z1911 37),Z2778,Z3987⟩,⟨(R Z1203 u20 20),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2977 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1288,Z2217,(R u57 Z3117 57)⟩,⟨⟨Z404,Z4167,Z404,Z404⟩,Z1533,Z2372,Z3328⟩,⟨(R (R u14 Z694 14) u142 142),Z1755,Z2594,Z3866⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),Z2840,(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z88,Z4119,Z88,Z88⟩,(R u92 Z1421 92),Z2261,Z3204⟩,⟨(R u14 Z478 14),Z1571,(R Z2408 u15 15),Z3505⟩,⟨(R u79 Z808 79),Z1810,(R u116 (R u100 Z2685 100) 116),Z3913⟩,⟨(R u85 Z1109 85),(R u100 Z2043 100),(R u116 Z2891 116),Z4039⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4135,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u92 Z1439 92),(R Z2299 u173 173),Z3258⟩,⟨(R u79 Z539 79),Z1606,(R u79 Z2428 79),Z3635⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),(R Z3933 u12 12)⟩,⟨(R u85 Z1159 85),(R u57 Z2074 57),(R u121 Z2936 121),Z4056⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4151,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1504,Z2340,Z3305⟩,⟨(R u92 Z603 92),(R u101 (R u65 Z1692 65) 101),Z2484,Z3694⟩,⟨Z956,(R u101 Z1934 101),Z2796,Z3992⟩,⟨Z1217,Z2150,(R u121 Z2981 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4096,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2221,(R u121 Z3137 121)⟩,⟨(R u65 Z434 65),Z1544,(R Z2379 u78 78),Z3384⟩,⟨(R u79 Z756 79),Z1782,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3872⟩,⟨Z1076,(R u101 Z1996 101),Z2851,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4123,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1425 92),Z2265,Z3208⟩,⟨Z489,Z1583,Z2413,Z3521⟩,⟨(R u79 Z812 79),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z2690 100) 116),(R Z3920 u12 12)⟩,⟨Z1128,Z2047,(R u57 Z2924 57),Z4043⟩⟩,⟨⟨⟨Z178,Z4139,Z178,Z178⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3262⟩,⟨(R u79 Z544 79),(R (R Z1630 u64 64) u160 160),Z2444,Z3645⟩,⟨Z903,(R u101 Z1895 101),Z2766,(R Z3937 u12 12)⟩,⟨(R u85 Z1171 85),(R u121 Z2093 121),(R u121 Z2940 121),Z4060⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4155,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1511,(R u14 Z2344 14),Z3312⟩,⟨(R u79 Z657 79),Z1712,(R u57 Z2490 57),Z3755⟩,⟨Z981,(R u101 Z1939 101),Z2803,Z4002⟩,⟨Z1225,Z2166,(R u121 Z3029 121),Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2614024 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 106114751733905) (lf 14967070931) (lf 3260747)) (node (lf 14161191059) (lf 139101174472861) (lf 1585320401457348640) (lf 116558433779736)) (node (lf 972865490711117960) (lf 127007083520135) (lf 1007715) (lf 972865490711117960)) (node (lf 11745435815) (lf 1728595) (lf 141304358772929) (lf 11745435815))) (node (node (lf 1105927) (lf 1387141674136010772) (lf 51132995575837) (lf 3277149)) (node (lf 46732801155093) (lf 140200686117051) (lf 15906709669) (lf 139648446742556)) (node (lf 8117414157133615890572) (lf 110514274869385) (lf 1900760) (lf 8117414157133615890572)) (node (lf 1044928033423917192) (lf 1531274456545771540) (lf 3449251) (lf 1044928033423917192))) (node (node (lf 40133852209157) (lf 12819341499) (lf 139103053717661) (lf 3342701)) (node (lf 117108525670533) (lf 141300197728433) (lf 131407143297191) (lf 116561118134336)) (node (lf 53328528777241) (lf 7315529805) (lf 1711436586065690716) (lf 53328528777241)) (node (lf 11879686309) (lf 119311441748119) (lf 3522847) (lf 11879686309))) (node (node (lf 110512261243017) (lf 33538661785629) (lf 8523604059) (lf 3441023)) (node (lf 14429642887) (lf 13490495621) (lf 1941613) (lf 1736788)) (node (lf 1351717) (lf 14027448519) (lf 14093884496544365527102) (lf 1351717)) (node (lf 12819243183) (lf 14564384921) (lf 3350935) (lf 12819243183)))) (node (node (node (lf 9798992004) (lf 3959857203) (lf 53332555817045) (lf 3391829)) (node (lf 14161240211) (lf 139100905906333) (lf 123710025179297) (lf 1245208)) (node (lf 102265051635858) (lf 1035941177416278150) (lf 811059) (lf 102265051635858)) (node (lf 11745419399) (lf 6107619411) (lf 17248821441) (lf 11745419399))) (node (node (lf 10134560903) (lf 99517749035156) (lf 139103322218715) (lf 3408225)) (node (lf 86321931657363) (lf 17114325179) (lf 129757943185572) (lf 117659019165736)) (node (lf 10551960982613844508686) (lf 119310502109321) (lf 8389615707) (lf 10551960982613844508686)) (node (lf 163831125229612) (lf 117112149942421) (lf 3293453) (lf 163831125229612))) (node (node (lf 40134926016521) (lf 16845889723) (lf 1826911) (lf 3252619)) (node (lf 1237015) (lf 9445602264933595480224) (lf 1908841) (lf 1572928)) (node (lf 53330676293657) (lf 14832771277) (lf 141304224768237) (lf 53330676293657)) (node (lf 11611185293) (lf 999917878962176150) (lf 3506473) (lf 11611185293))) (node (node (lf 86321394720901) (lf 95509714816837451367415836) (lf 123710025195735) (lf 85771570872336)) (node (lf 10330320810210796666888) (lf 954875284611965060) (lf 15906480301) (lf 1753174)) (node (lf 99517413531813) (lf 16040714439) (lf 140204578824415) (lf 99517413531813)) (node (lf 16040452263) (lf 14564368537) (lf 3506497) (lf 16040452263)))) (node (node (node (lf 78582687194285503361908741) (lf 12148170899) (lf 51133398294557) (lf 3359063)) (node (lf 46730922074131) (lf 4362592315) (lf 141302345441441) (lf 98966515908636)) (node (lf 85837127663781805736280084) (lf 40136939708425) (lf 2056371) (lf 85837127663781805736280084)) (node (lf 1384489) (lf 14295916691) (lf 3227907) (lf 1384489))) (node (node (lf 11208417415) (lf 12013854871) (lf 139103053766813) (lf 3539297)) (node (lf 117110136283283) (lf 35738356260897) (lf 1892455) (lf 139649252048936)) (node (lf 4362346525) (lf 8560262142083443753096) (lf 17114833147) (lf 4362346525)) (node (lf 12483674284) (lf 990909030104334484) (lf 3473689) (lf 12483674284))) (node (node (lf 110511187370119) (lf 68723839311931) (lf 53332690001999) (lf 3391869)) (node (lf 5838675991) (lf 46734412161093) (lf 15638257833) (lf 123158724870216)) (node (lf 106113677893777) (lf 15906611405) (lf 1153060609606910140) (lf 106113677893777)) (node (lf 1433647) (lf 123709622509781) (lf 3309867) (lf 1433647))) (node (node (lf 113809185431687) (lf 103916399665309) (lf 140202699612375) (lf 117657408552976)) (node (lf 1261025489527668744) (lf 56630687899719) (lf 69826438291535) (lf 1835104)) (node (lf 11342749829) (lf 53331750412361) (lf 1153061709118423230) (lf 11342749829)) (node (lf 35737416622121) (lf 8265118743802991411352) (lf 3342661) (lf 35737416622121)))) (node (node (node (lf 13221601413) (lf 1482805) (lf 68725987057741) (lf 3490135)) (node (lf 29139004497941) (lf 8523358271) (lf 9445746397715736690848) (lf 117658213859356)) (node (lf 103914654638229) (lf 12101532526851584983048) (lf 137454121795762) (lf 103914654638229)) (node (lf 10920940892388331913224) (lf 981902380739747986) (lf 3326211) (lf 10920940892388331913224))) (node (node (lf 22541666164743) (lf 12752044182) (lf 139103322218701) (lf 3457383)) (node (lf 99516071190661) (lf 1441187618913386528) (lf 13208364209916567142438) (lf 123157382692916)) (node (lf 6509830169) (lf 1794255) (lf 17114816699) (lf 6509830169)) (node (lf 7315267629) (lf 1540282755446358038) (lf 3277083) (lf 7315267629))) (node (node (lf 92919001325701) (lf 68723839311925) (lf 6510338127) (lf 3539325)) (node (lf 10268893331) (lf 117111747322053) (lf 1908937) (lf 139651399532616)) (node (lf 123708011454617) (lf 7449747535) (lf 1720444884832075870) (lf 123708011454617)) (node (lf 7449485359) (lf 123709622509769) (lf 3424565) (lf 7449485359))) (node (node (lf 7674638256168252833928) (lf 106115557138589) (lf 1843297) (lf 92369177608216)) (node (lf 720660063086346376) (lf 127007486189767) (lf 140203773452463) (lf 139653412798566)) (node (lf 810742502202318980) (lf 123709085556937) (lf 141304359002337) (lf 810742502202318980)) (node (lf 106114751783057) (lf 6376087635) (lf 3457353) (lf 106114751783057))))) (node (node (node (node (lf 1106053) (lf 864788446912544936) (lf 14698569883) (lf 3293515)) (node (lf 10403111059) (lf 103915996946589) (lf 12986944728738600452128) (lf 117657945423896)) (node (lf 1946378259) (lf 127008023109831) (lf 1007699) (lf 1946378259)) (node (lf 127005338443943) (lf 5839167571) (lf 17249050849) (lf 127005338443943))) (node (node (lf 4764803079) (lf 103915996881045) (lf 68725718556701) (lf 3293533)) (node (lf 29139004465157) (lf 12953575599) (lf 15637979301) (lf 98967321215016)) (node (lf 4228128791) (lf 119311039013063) (lf 17181769944) (lf 4228128791)) (node (lf 1044931881915957384) (lf 1531270608053633044) (lf 3514795) (lf 1044931881915957384))) (node (node (lf 40134925950981) (lf 12685107379) (lf 139103053652125) (lf 3285391)) (node (lf 117110136283269) (lf 869299194305052832) (lf 1071984270166999238) (lf 117660629778496)) (node (lf 53330676293661) (lf 6241755205) (lf 1711436586065690684) (lf 53330676293661)) (node (lf 12685025453) (lf 122610110881943) (lf 3227941) (lf 12685025453))) (node (node (lf 7379382255801213173892) (lf 68723570810925) (lf 69825364418639) (lf 3506559)) (node (lf 963853893275631750) (lf 14295867589) (lf 200118431744044) (lf 138552693194836)) (node (lf 29140078370853) (lf 14966989007) (lf 141304358985919) (lf 29140078370853)) (node (lf 16040468655) (lf 15101272277) (lf 3375425) (lf 16040468655)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 68725987057755) (lf 3424597)) (node (lf 1220629) (lf 7084401006900703232156) (lf 141302345490593) (lf 138548666662936)) (node (lf 119859250946194) (lf 1035945575865442438) (lf 679987) (lf 119859250946194)) (node (lf 15503581351) (lf 5839151123) (lf 1157564759124213952) (lf 15503581351))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 123709890977949) (lf 3440993)) (node (lf 99516071190675) (lf 17114325167) (lf 127558517031076) (lf 123156577386536)) (node (lf 10551960982613844475918) (lf 8560226109437932765320) (lf 8389615675) (lf 10551960982613844475918)) (node (lf 1433773) (lf 990910679573217476) (lf 3375385) (lf 1433773))) (node (node (lf 40134926082057) (lf 1548349) (lf 53332690034775) (lf 3449251)) (node (lf 1677910035) (lf 1153027620231053472) (lf 57731273269289) (lf 138551351017536)) (node (lf 53330676293649) (lf 15906513101) (lf 141304224653533) (lf 53330676293649)) (node (lf 15906218149) (lf 972895731106496662) (lf 3162411) (lf 15906218149))) (node (node (lf 95118293082253) (lf 106115557187765) (lf 140202833862875) (lf 92368640737296)) (node (lf 1261025489527685140) (lf 1630279) (lf 139104127393965) (lf 138552827412566)) (node (lf 11611218085) (lf 16040845519) (lf 140204578824383) (lf 11611218085)) (node (lf 16040583343) (lf 15101272265) (lf 3522881) (lf 16040583343)))) (node (node (node (lf 10000343173) (lf 1532083) (lf 53332555767885) (lf 3408215)) (node (lf 29139004465171) (lf 69823350956091) (lf 9445746397716005191888) (lf 105563585773596)) (node (lf 85837127663781805736230924) (lf 57729796874309) (lf 1859795) (lf 85837127663781805736230924)) (node (lf 10920688686960707141640) (lf 14698602707) (lf 3252619) (lf 10920688686960707141640))) (node (node (lf 13355901063) (lf 12752142502) (lf 123709890928845) (lf 3359079)) (node (lf 86321931657349) (lf 1441187619047702560) (lf 13208364209916567371846) (lf 105565196386356)) (node (lf 6509830173) (lf 181425459019852) (lf 16980599003) (lf 6509830173)) (node (lf 1417261) (lf 990910679573102740) (lf 3490073) (lf 1417261))) (node (node (lf 110512261111943) (lf 68723570860085) (lf 69825498701911) (lf 3416479)) (node (lf 47830433718279) (lf 46734143692805) (lf 15638257865) (lf 126457259802696)) (node (lf 123705863938193) (lf 15906480269) (lf 1153060609606779068) (lf 123705863938193)) (node (lf 3288719399) (lf 119311441764553) (lf 3326251) (lf 3288719399))) (node (node (lf 113261375774854) (lf 139100906021045) (lf 140202699579599) (lf 123154966773776)) (node (lf 119307817394327) (lf 47833655336967) (lf 69826438291503) (lf 138553498501216)) (node (lf 12148121765) (lf 53331750395977) (lf 1153061708313116862) (lf 12148121765)) (node (lf 35737416605737) (lf 1794139) (lf 3375433) (lf 35737416605737)))) (node (node (node (lf 11074183301) (lf 1387141674136125476) (lf 53332555702301) (lf 3539287)) (node (lf 46731190542357) (lf 8523341883) (lf 9445746396616225063072) (lf 123155772080156)) (node (lf 8117288054694580748428) (lf 12101532530700077023240) (lf 17181769944) (lf 8117288054694580748428)) (node (lf 128104447402121) (lf 1744981) (lf 3350935) (lf 128104447402121))) (node (node (lf 40133852209159) (lf 104465551376534) (lf 139103322218653) (lf 3539303)) (node (lf 117108257235077) (lf 106115691421873) (lf 131407277777063) (lf 1474612)) (node (lf 6509830161) (lf 14631420108) (lf 1144052860663316666) (lf 6509830161)) (node (lf 7315234853) (lf 1540278906820018198) (lf 3326235) (lf 7315234853))) (node (node (lf 110511187370117) (lf 35738221912093) (lf 8523620447) (lf 3359103)) (node (lf 10268893319) (lf 13758963909) (lf 1908905) (lf 117661971955796)) (node (lf 123708011454609) (lf 5436465167) (lf 1720444884832075838) (lf 123708011454609)) (node (lf 7449600047) (lf 15101272279) (lf 3506485) (lf 7449600047))) (node (node (lf 1812127763) (lf 139101174472885) (lf 53332689952801) (lf 98966247473176)) (node (lf 972865490711134356) (lf 113812943986823) (lf 131407143362735) (lf 2064508)) (node (lf 1368103) (lf 123709085556881) (lf 141304359002305) (lf 1368103)) (node (lf 106114751766697) (lf 6376087579) (lf 3539273) (lf 106114751766697))))) (node (node (node (node (lf 1204357) (lf 797232803100295312) (lf 9224371956933029675162) (lf 3342667)) (node (lf 14161207443) (lf 139100905971885) (lf 1585320401457250336) (lf 123155503644696)) (node (lf 10404369013426366930962) (lf 127008023044231) (lf 1007667) (lf 10404369013426366930962)) (node (lf 11342766215) (lf 6107603027) (lf 17249050817) (lf 11342766215))) (node (node (lf 1543626759) (lf 103366241173668) (lf 105181121531399715726917660) (lf 3318163)) (node (lf 46732801187861) (lf 17114341567) (lf 15906414757) (lf 105564391079976)) (node (lf 6375563287) (lf 119310502125705) (lf 2056315) (lf 6375563287)) (node (lf 1044931881915941000) (lf 1531274456545656852) (lf 3547567) (lf 1044931881915941000))) (node (node (lf 22541666230281) (lf 12685107355) (lf 9298167940976811344076) (lf 3342703)) (node (lf 6641530511650192507012) (lf 1153027620231151792) (lf 1071984270166999206) (lf 123158187999296)) (node (lf 35736342700049) (lf 7315497029) (lf 1711436586065559612) (lf 35736342700049)) (node (lf 15906250925) (lf 119311441649815) (lf 3424553) (lf 15906250925))) (node (node (lf 7379454317793297612932) (lf 68723570810909) (lf 6376054863) (lf 3539327)) (node (lf 1253401) (lf 13758931077) (lf 16980484301) (lf 139652204838996)) (node (lf 29139809902597) (lf 16040730831) (lf 141304358887615) (lf 29139809902597)) (node (lf 12819226791) (lf 123709622493337) (lf 3408193) (lf 12819226791)))) (node (node (node (lf 4630683653) (lf 1482931) (lf 53332555816989) (lf 3490133)) (node (lf 15944596496403) (lf 9298023808194401632412) (lf 141302345474265) (lf 139648178307096)) (node (lf 1286173) (lf 1646665) (lf 2056419) (lf 1286173)) (node (lf 15503515783) (lf 14430150867) (lf 3162371) (lf 15503515783))) (node (node (lf 13355786375) (lf 103366241058964) (lf 139103053766869) (lf 3490145)) (node (lf 99516339626131) (lf 1144019871287689390) (lf 129757540286628) (lf 126455112319016)) (node (lf 1318945) (lf 8560262138234951729288) (lf 8523833435) (lf 1318945)) (node (lf 1532077) (lf 990910679573217428) (lf 3408153) (lf 1532077))) (node (node (lf 84122371432583) (lf 35738222026805) (lf 69825498701915) (lf 3187075)) (node (lf 47830433718291) (lf 1153027620096835744) (lf 1908967) (lf 139650862661696)) (node (lf 106113677893785) (lf 15906480325) (lf 141304224653501) (lf 106113677893785)) (node (lf 15906349229) (lf 999917878962077846) (lf 3244331) (lf 15906349229))) (node (node (lf 918828892453707908) (lf 106115557187741) (lf 123710025162959) (lf 105562780467216)) (node (lf 1261021641035644936) (lf 47834058006599) (lf 138554371571884) (lf 139652339056726)) (node (lf 99517145063557) (lf 16040714383) (lf 1153061709118554334) (lf 99517145063557)) (node (lf 16040452239) (lf 15101272217) (lf 3547567) (lf 16040452239)))) (node (node (node (lf 11074084997) (lf 1466515) (lf 68725987057749) (lf 3424599)) (node (lf 46732801122323) (lf 4362592303) (lf 8302034753247350751392) (lf 109961632350236)) (node (lf 88521223397525) (lf 44535120437257) (lf 1859763) (lf 88521223397525)) (node (lf 10920940888539839889416) (lf 14430134419) (lf 3260675) (lf 10920940888539839889416))) (node (node (lf 13356032135) (lf 12752142486) (lf 139103322218709) (lf 3408231)) (node (lf 99516339658901) (lf 11806208975238779502624) (lf 13208364209916567371814) (lf 109963242962996)) (node (lf 2214797329) (lf 1695949) (lf 16980598971) (lf 2214797329)) (node (lf 3288703013) (lf 1761367) (lf 3522841) (lf 3288703013))) (node (node (lf 84122371432581) (lf 35738221977645) (lf 6510338135) (lf 3441021)) (node (lf 5838659603) (lf 1459208065542299652) (lf 15638257833) (lf 1638472)) (node (lf 123708011454621) (lf 5436465223) (lf 1153060608667254972) (lf 123708011454621)) (node (lf 4228259887) (lf 14564384981) (lf 3375413) (lf 4228259887))) (node (node (lf 7674638247921714299016) (lf 139100906021021) (lf 1008928926708973774) (lf 1179664)) (node (lf 119307817394325) (lf 56629748359175) (lf 1648378493358686254) (lf 139653010145376)) (node (lf 11611185285) (lf 53331750363153) (lf 1148555359906676926) (lf 11611185285)) (node (lf 35737416572945) (lf 6376104027) (lf 3408201) (lf 35737416572945)))) (node (node (node (lf 13221666949) (lf 1387141674136125460) (lf 68725987057693) (lf 3178845)) (node (lf 29138736029701) (lf 8523341871) (lf 1892579) (lf 1277980)) (node (lf 8117414157133615939732) (lf 12101532530700077006856) (lf 2097384) (lf 8117414157133615939732)) (node (lf 792726454291169416) (lf 51132995510293) (lf 3375365) (lf 792726454291169416))) (node (node (lf 40134925950983) (lf 1531963) (lf 139103053717709) (lf 3178861)) (node (lf 117110136316053) (lf 141300197744817) (lf 128108608413863) (lf 139650057355316)) (node (lf 6510092321) (lf 5436448837) (lf 2072701) (lf 6510092321)) (node (lf 7315365933) (lf 1540282755446259734) (lf 3522845) (lf 7315365933))) (node (node (lf 110512261111941) (lf 68723839311917) (lf 69825364451415) (lf 3383707)) (node (lf 14429659287) (lf 14295834821) (lf 15638012073) (lf 123159530176596)) (node (lf 1008894837687255184) (lf 6375989319) (lf 1720444884831944766) (lf 1008894837687255184)) (node (lf 7449468943) (lf 123709622509721) (lf 3522869) (lf 7449468943))) (node (node (lf 10134659219) (lf 106115557073053) (lf 1585320401457348688) (lf 105563317338136)) (node (lf 972861642219094152) (lf 127008023060679) (lf 131407076245678) (lf 2080894)) (node (lf 56628003282983) (lf 123709085524113) (lf 17249067233) (lf 56628003282983)) (node (lf 97318390276241) (lf 14967087323) (lf 3162443) (lf 97318390276241))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 1810525) (lf 3375445)) (node (lf 12013756563) (lf 139100905971869) (lf 1585320401323032608) (lf 126454038577176)) (node (lf 120409073868947) (lf 963883583378350214) (lf 811091) (lf 120409073868947)) (node (lf 15503532199) (lf 5704933395) (lf 141304224555201) (lf 15503532199))) (node (node (lf 4764917767) (lf 103366241173652) (lf 105181121517887267174711324) (lf 3375457)) (node (lf 46732801122309) (lf 140200686117039) (lf 129757943185604) (lf 109962437656616)) (node (lf 10551960982613844508694) (lf 128106595147913) (lf 8523849851) (lf 10551960982613844508694)) (node (lf 385069) (lf 119311307530437) (lf 3383707) (lf 385069))) (node (node (lf 40133852274697) (lf 16845873339) (lf 8265136760400524181660) (lf 3482023)) (node (lf 7822122132367603810436) (lf 1153027620231151776) (lf 1044962122311188646) (lf 126456722931776)) (node (lf 53328528744465) (lf 14027432133) (lf 1711436585126035516) (lf 53328528744465)) (node (lf 12684992677) (lf 999917878962176198) (lf 3457321) (lf 12684992677))) (node (node (lf 9887797121271134814221) (lf 68723570745373) (lf 8523604055) (lf 83572547584016)) (node (lf 13745439023113) (lf 14295801989) (lf 16980484269) (lf 123159664394326)) (node (lf 1315079681447600132) (lf 14966972615) (lf 141304358756543) (lf 1315079681447600132)) (node (lf 11745419407) (lf 14564368585) (lf 3440961) (lf 11745419407)))) (node (node (node (lf 4630814725) (lf 12550840499) (lf 68725718605909) (lf 3539285)) (node (lf 29138736029715) (lf 1564735) (lf 123709890961569) (lf 92369446043676)) (node (lf 51129237069845) (lf 44535120453701) (lf 2056403) (lf 51129237069845)) (node (lf 1035923583082487942) (lf 14698586323) (lf 3187075) (lf 1035923583082487942))) (node (node (lf 11208351879) (lf 12819259559) (lf 121510733455517) (lf 3514795)) (node (lf 117108525670547) (lf 1581121) (lf 129757942939812) (lf 1376296)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 8523833403) (lf 2214830105)) (node (lf 1532079) (lf 972894631594852500) (lf 3424537) (lf 1532079))) (node (node (lf 92919001325703) (lf 35738222026781) (lf 6510338139) (lf 3375485)) (node (lf 1677910023) (lf 1613893) (lf 15638257865) (lf 116561655005256)) (node (lf 123705863938201) (lf 13758931085) (lf 1153060609606910172) (lf 123705863938201)) (node (lf 15906218125) (lf 999917328870719638) (lf 3260715) (lf 15906218125))) (node (node (lf 96216999387271) (lf 139101174472891) (lf 140202833862871) (lf 109960827043856)) (node (lf 1261025489527685128) (lf 56630151028807) (lf 1957999) (lf 126458870415456)) (node (lf 12148088997) (lf 1712209) (lf 1153061709118554302) (lf 12148088997)) (node (lf 8781505959783715618958) (lf 14564270233) (lf 3178821) (lf 8781505959783715618958)))) (node (node (node (lf 13221568645) (lf 12550824083) (lf 53332555767837) (lf 3473751)) (node (lf 15944596496389) (lf 69823350956079) (lf 9445746397716005191840) (lf 116558702215196)) (node (lf 103914654638235) (lf 12101532530700077023300) (lf 1728691) (lf 103914654638235)) (node (lf 10920940892388331929608) (lf 14698569875) (lf 3293443) (lf 10920940892388331929608))) (node (node (lf 1122313) (lf 11946737814) (lf 123709890928797) (lf 3424615)) (node (lf 117108525703317) (lf 1441187619047604256) (lf 13208337187768711561254) (lf 117659824472116)) (node (lf 4362346521) (lf 1794253) (lf 17114816731) (lf 4362346521)) (node (lf 4094042157) (lf 1540282755446358086) (lf 3244315) (lf 4094042157))) (node (node (lf 92918464454789) (lf 35738221977629) (lf 69825498701903) (lf 3506557)) (node (lf 5838659591) (lf 1459212463857246212) (lf 128108608430249) (lf 138551887888456)) (node (lf 106113677861009) (lf 6376005711) (lf 2089087) (lf 106113677861009)) (node (lf 3288719375) (lf 119311441764505) (lf 3391797) (lf 3288719375))) (node (node (lf 7674638256168252850312) (lf 106115557138605) (lf 1144037465621479630) (lf 85772107743256)) (node (lf 119307280490633) (lf 56630687948871) (lf 140203773452495) (lf 1884262)) (node (lf 12148056197) (lf 123709085573265) (lf 17249067261) (lf 12148056197)) (node (lf 106114751783081) (lf 6241869851) (lf 3424585) (lf 106114751783081)))) (node (node (node (lf 13221798021) (lf 1387137825643986964) (lf 68725718556749) (lf 3244381)) (node (lf 46730922074117) (lf 12953575611) (lf 15906709701) (lf 138548935098396)) (node (lf 8117414155484147122316) (lf 119310502125765) (lf 2097368) (lf 8117414155484147122316)) (node (lf 1044931881915957412) (lf 1531274456545771588) (lf 3416479) (lf 1044931881915957412))) (node (node (lf 22541666164741) (lf 4228358203) (lf 121510330736797) (lf 3244397)) (node (lf 99516339626117) (lf 141300197744801) (lf 127008828350631) (lf 109964048269376)) (node (lf 35736342732825) (lf 6241787981) (lf 68727732019293) (lf 35736342732825)) (node (lf 7315234829) (lf 119311441748167) (lf 3359007) (lf 7315234829))) (node (node (lf 92919001391241) (lf 68723839311901) (lf 6376087639) (lf 3408255)) (node (lf 14429642899) (lf 117111478853765) (lf 15638012073) (lf 126458065109076)) (node (lf 1008911880453062800) (lf 7449862223) (lf 1720444884026638398) (lf 1008911880453062800)) (node (lf 11879702695) (lf 14564384969) (lf 3277117) (lf 11879702695))) (node (node (lf 10403094675) (lf 139101174472877) (lf 12986944728738600452128) (lf 109961363914776)) (node (lf 972865490711134344) (lf 118210990497927) (lf 139654017433774) (lf 139654889193596)) (node (lf 56627600613383) (lf 1008921229322191048) (lf 17249067201) (lf 56627600613383)) (node (lf 106114751766673) (lf 16846135515) (lf 3244363) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeda380c2f1076d 0x18aa381c2f708a2 0x1c1e2d787058c96 0x83411a47098902) (w 0x1c36293855c8e17 0xe7a387c3830771 0x6c2388c5410a06 0x1572150c2a1054e)) (q (w 0x18441de47138a06 0x3bc38ac5ab0b4e 0xef238cc4550e2f 0x28410e471b88aa) (w 0x1c7e23983c68e3b 0x17cc390c65d0c21 0x1c9632986508e47 0x1ca62a087278c52))) (q (q (w 0x1454262472b8902 0x1b403880748e5b 0x143c2b640718676 0x45403f81088e5f) (w 0x484122810a80ff 0x1c842d541158236 0xee2090c3b90237 0x2bc00447318a16)) (q (w 0xeac1d6801d0e67 0x153c28783ac8e6b 0x1ce6298854e8e6f 0x2239dc3830741) (w 0x196a39ec0ab0172 0x1574327873f8cba 0x1d0629384670a8a 0x142c12b80990439)))) (q (q (q (w 0x1c6e068871a8e87 0x1b3a3a2c5770e71 0x1a023a3c3e907de 0x1a063a3867f07ce) (w 0x1d1e1f783ed0da1 0x1d1c33f83eb0d09 0x14c42bd85528e93 0x184432e86068e97)) (q (w 0x1d3e32985e48e9b 0x1d462bf85770d95 0x1d4437f85850d99 0x1d4e29885528ea3) (w 0x189a3aac27b0e95 0x1d6632d87578cba 0x15dc28d475b890a 0x1d7e32986088ebb))) (q (q (w 0x136433f47618c52 0x1d5e3ab86108ec7 0x18bc3164765876e 0x12143b3c5e90c5b) (w 0x1dae3a785d68ed3 0x15623b6c64b0c15 0x14c42a8476f8a06 0x1dce32e85e28ee3)) (q (w 0x6c23bac5790ea5 0x1894301477783f6 0x1de60d483330ba2 0x1482058c0b10011) (w 0x92c2a9477b89be 0x6a42cd85d28efb 0x1dfe14385528ba7 0xeb23c0c5350361))))) (q (q (q (q (w 0x10fc19d47838882 0x7040d8442f885e 0x1e1e32985d68f0b 0x1e26306862f0bb5) (w 0x89a3c5c2150011 0x60411c478d850e 0xaa615481b08f1f 0xadc32dc7730cb5)) (q (w 0x1e46317860c8ee7 0x1aca3c9c5770a39 0x18ca359c6b902b2 0x14b42ae46338cba) (w 0x1e5e28b82368f2b 0xe8a3ccc5330809 0x17440d4479b8a16 0x1dfe21d877e8ba3))) (q (q (w 0x223c6c20d0f19 0xb323cec0db01b2 0x1cd23cfc14d0502 0x30c0584735885e) (w 0x1e86171833a8163 0xeca3d1c41d0a89 0x2421f82d90182 0x1cd41c783910676)) (q (w 0x1e9e16e83ae8f4b 0xd1c3d4c34b094d 0xb8c1d547ab86fe 0x15fc37247ad8676) (w 0x1d3c32847af8d82 0x2cc080474f8566 0x171432585e68167 0x1ece1a684ec8f63)))) (q (q (q (w 0x8723dac2dd0955 0x1f400447b78a16 0x1eee09e84808f73 0xd4183838d0e69) (w 0x1ef632586148e6b 0xa6415b47bf8cc2 0x17da3e1c13d0f83 0xc6c2fbc62b0c96)) (q (w 0x14c42b6462b890a 0x199e02486668f8b 0x17343e3c6490b21 0x72c27647c98002) (w 0x6923e5c4a70956 0x1f3627681c50396 0x9ce13982850361 0xccc00087c70bfd))) (q (q (w 0x8d4124853a8f8f 0x11f23e7c2150a32 0x1c9c2a247298e52 0x1f2a3e9c4870fa3) (w 0x83411447d585ce 0x1f6622983b68faf 0x17d630486530be9 0x14623edc4e50951)) (q (w 0x89210bc2170a6a 0xa240d847dd82e6 0x79c039427584ea 0x1f863ac855c8fbf) (w 0xa6409e845b090a 0x16662cd85988fc7 0x69425581c50f65 0x222cdc16f0952)))))) (q (q (q (q (q (w 0x84c28c47b3815a 0x186631786188fcb 0xb562c785ef05a9 0x1e322f7c3330bfa) (w 0x84c0d847e7815a 0x1fae05f878c8fd3 0x12042a282b10e19 0x1684313864f0cc2)) (q (w 0xedc30886150b4e 0xac620a85270706 0x1fb620b80a50741 0xcea3f7c2cf0955) (w 0x149c2a247f189ca 0x12043b382b28fe7 0x1d963b284808feb 0x182c2d086550a81))) (q (q (w 0x1dac15947f78742 0x1f44240476b843a 0x1fee3ab84808ff3 0x14723fec1390e36) (w 0xf5428d47ff897a 0x200e29c81b09003 0x4e438cc0d10e31 0x1c62403c04b100b)) (q (w 0x202635187198096 0x16d2405c7190d5d 0x1cc03b45b58b4a 0x203e04d8690901b) (w 0xe94408c76d0ca9 0x12ac27082cf0a82 0x140c1d048138952 0x195430688158a8a)))) (q (q (q (w 0x17642ed85a10b46 0x164c2c880008b47 0x164e0b088128b23 0x142c2d0860b0741) (w 0x168c2a2821d0caa 0x205e16784a68c1b 0x129a40cc5ad01e1 0x164c10f481b89c2)) (q (w 0x150432a85a10bb2 0x164e29384151036 0xe0c1d0874d0fb1 0x7940ef82c48bb3) (w 0x87c28583a0858b 0xb2240ec5d70c12 0x3c240fc1e503be 0xabc2c547098e12))) (q (q (w 0x28412c860c9043 0x19162e986449047 0x1502412c0c901d5 0x18f42714827868a) (w 0x163e19985fd0b1e 0x20a60c587e90469 0x2417483370f9d 0x1f3e25384a9003e)) (q (w 0x1712415c20d0449 0x14622e2c4870e0a 0x6c441482130492 0x84400447058316) (w 0x20be0c181b0905b 0x204c418c0a10d75 0xf143e787050396 0x12f401a83810a42))))) (q (q (q (q (w 0x149c2ab853d097e 0x1f3a409c39b05fa 0x1f3e29083c5077e 0x168432a854109c2) (w 0xd4409839f0c16 0x155c29e84bf097a 0x204e1cd82fd0a4e 0x72c1e283bf0e09)) (q (w 0xb3c25384ab0a42 0x105425f84bd1026 0x16962d285dc9027 0x1a222eec7c90351) (w 0x5dc41647c99026 0x1502409c22d044e 0x20aa416c4a709c2 0xd34174483382e6))) (q (q (w 0x12a42558017106b 0x1f3a2cdc16f0b36 0x37c38247cf806a 0x5cc0bb8009072a) (w 0x22c3eb48378956 0x20dc16784a5074a 0x150432a85a10c16 0x12fc25e803509c2)) (q (w 0x1f3c3e48527082a 0xe6c25f84bd0aae 0x64a252c53d05fa 0x19d40fa83750b8a) (w 0x1abc36a81490096 0x79c0ef80750d92 0x14e42bf81b103cf 0xd1c1a785190f9e)))) (q (q (q (w 0xba403283950422 0x5840b781730012 0x5ec25384a9003e 0xd2c0f34347806a) (w 0x14e427681b106a6 0x146437e817b0afe 0x2403283950422 0xd40b0817302ee)) (q (w 0x743eb40658a7a 0x194255834d05d2 0x19629e83470b36 0x1fba0f3c0a11039) (w 0x18240f383a502c2 0x52436441e78142 0x79c2cf85ad01e2 0x105402586bb0142))) (q (q (w 0xd1e2d1821c83cf 0x96405085398a0a 0x1a94351859b9046 0x1ad42cd86be8b43) (w 0x1bf42bf85a103ce 0x12940328187082a 0xe6c34484bf097a 0x1963ff841505fa)) (q (w 0x1fda0f3c5cd0351 0x1a9a252c5050a16 0x17fc19945a1830e 0x9ae13581b08b47) (w 0xa0e14182710361 0xe7c2e2c5030a89 0x17362cf86090ca2 0x1bea2ffc04b0d5d))))))) (q (q (q (q (q (q (w 0x1f2637e860b8aee 0x240d88395042d 0x16b210bc17102d6 0x87a3e7c5d70ca6) (w 0x167c2eb86090f36 0x1aec05080f10b5a 0x26c34a421f8096 0x1fde04d869c8fdf)) (q (w 0x89a40ec01b044d 0x5cc3824823838e 0x20e60ba8704906f 0x5e410f81cb102d) (w 0x52441c883702c2 0x12fc36a86c90d5e 0x1ffc2c282fd0d12 0x12f429083bf078a))) (q (q (w 0x12fc01a8216843f 0x17e20c1c21f0306 0x87e2d882178c8e 0xcea1dfc0a1101d) (w 0x17d41d145f98fb6 0x12c023866a8fb7 0x205e2c2851c901f 0x1c1441bc4e70951)) (q (w 0x17e241cc4bf097a 0xf1441c45f98726 0x12fc25e85f90a42 0x14142ae45f98606) (w 0x60e0c185f89073 0xe7a2fcc75f0b59 0x60c37d483b8826 0x6c3d9406580ca)))) (q (q (q (w 0x834141882b044e 0x171e32385c68307 0xb542c6483d8b62 0x105c24042d58002) (w 0xac622982b08b1b 0x3aa3fec4550ff9 0x1ff241fc3a10bf2 0x164a420c41505d6)) (q (w 0xfc418f881b094a 0x12fc25e84790a42 0x15fc37680a10736 0x210420a859b0d86) (w 0x129634480650ffe 0x164e15f82bd1019 0x164c361825f0565 0x1143858671051e))) (q (q (w 0x179407580f10192 0x140c41645938b5a 0x167c30486510742 0x50417c831f0b26) (w 0x1a641f88323064a 0x62c0c186a90a42 0x12f401a8479030e 0x1adc20a839b097e)) (q (w 0x1bec3ff8841094a 0x60a191c68900ca 0xc8c04d86990316 0xd442084a50d6e) (w 0x60e37d80650d12 0x60c191c5850d91 0xbac2ec86e8894b 0x1ff437645938142))))) (q (q (q (q (w 0x164e2bb82eb0b26 0xb52304c53d0f91 0x104c07580cd01a6 0x5242d580f10016) (w 0xe0c05086070746 0x3c41d18485062a 0x169c2d586070c4e 0x182422987d90c22)) (q (w 0x2840a482eb0706 0x192c2d743158b26 0x3ac2d7c5e70b27 0xc5618a86e88ce3) (w 0x1a743f387eb0011 0x129418a86bb006a 0x60e34480650306 0xc5622987fb0fb1))) (q (q (w 0xbac0c184170ff9 0x19603286e90d12 0x1f620c1c5310add 0x19428e44a58706) (w 0x202c36a4065897a 0x1aa61ea86e88d33 0x1f923f3c0650dc1 0x1a623f5c1b10a92)) (q (w 0xf9c37483230292 0x1ffc3f382eb07aa 0x12f429081870d12 0x1bb622a86ec8d33) (w 0x14641c881770011 0x203617384aa9017 0x202a0c9c7b10325 0x89c0e381b1048e)))) (q (q (q (w 0x2c40c5820d0fae 0x1ff2405c4bf006a 0x202c37047fd883a 0x274078406580ca) (w 0xc1c1f387a49017 0x115424247a5806a 0x87428285449037 0x20b62cf85d70ca2)) (q (w 0x1e9417e83d50e69 0x1cd6025871685fb 0x1bf435786d508a6 0x1d5c24247a58dd2) (w 0x87c0774841877a 0x1ba406887a49087 0xf541f3813905d6 0x1a2425e857f0a42))) (q (q (w 0x1afa3d2c1870fce 0x1a2238cc2f90e32 0xbac38c48458272 0x1ff434946a58d4a) (w 0x1b0c42286a505fa 0x1e943f3868905d6 0xf5429042fd830e 0x1f9c25e82fd0d4b)) (q (w 0xeca17ec6990df6 0x1a6437d471985ce 0x1f9c25e86a48f4b 0xdc2cf88188ffb) (w 0x22c2a283310ca2 0xeac1d784070692 0xb66292850f05b2 0xcec1ff82dd0755)))))) (q (q (q (q (q (w 0xd418383e705b2 0xb6628782590292 0x8d40d685630a75 0xd26288850f0e0a) (w 0x87428583bb0dd1 0x169c2cf86110bae 0x32407585ab0b5a 0x52425f82eb0692)) (q (w 0x1ff416c833904b2 0x1a643f382fd0f4a 0x1ba21ffc4bd0d12 0x158e2d386110e36) (w 0x1a522cfc2eb0b56 0x71c041811f0bfe 0xb9c25480090392 0x138423c858b1006))) (q (q (w 0x167c077850f0762 0xabc2a28543080e 0xec606485250292 0xbac1d885630c9d) (w 0xffc045834904b2 0xd416c833905f2 0x1f9c34c84bf097a 0x1e94344818b030e)) (q (w 0x1f2a16cc7fd05fa 0x8bc2908519074e 0xabc23c858b0aea 0xd242d68824845f) (w 0x10742a286510ca6 0x8bc29282d90132 0x1a6426084bf097a 0xd9c19c83350fce)))) (q (q (q (w 0x1e9412c86890292 0xe4410a8518845f 0x1adc40486b485b3 0x1a241758149045e) (w 0xbf417c830300ca 0x19625e851d030e 0x1f9c03286a5060d 0x1482032c035097a)) (q (w 0x12f4032822f87ce 0xfa429040658fce 0xbf603284bd05f3 0x1c2c28c80d90731) (w 0x71c0d88241048e 0x8340c587d7044e 0xc1c19c86bb0e7a 0xd429083e107de))) (q (q (w 0xbf403284bf097a 0x29420b85d885fb 0xe9e1f085208693 0x1faa1d8c065097a) (w 0x1425488370732 0x14621ffc2e9003e 0x5e410980050732 0x12ac2a484e70362)) (q (w 0x86437d83ff094e 0xc1c19c83350316 0x61c25f83b1006a 0x12f428e84bd05fa) (w 0x1941f7852085fb 0x12f417c82fd097a 0x2941a342fd80ca 0x4cc3fc434784ca))))) (q (q (q (q (w 0x191427a43ff84ca 0x6f4129835903b6 0x151423e85590e1a 0x193c31386610a82) (w 0x184430a865d0c96 0x129620a8527094a 0x129437044f588a6 0x116c17e82eb0962)) (q (w 0x1ba403284bd05f2 0x129603284bd074e 0x1d922b1c7bd076d 0x1bf22cfc455027a) (w 0x167c36444a5894a 0x12942bf82eb0706 0xbf637482fd082a 0x12961f780610201))) (q (q (w 0x1a4a2cfc1f50571 0xbe437045a784ca 0xe9c17e8065097a 0xbf635d8065097a) (w 0xa32135c27704d5 0x5dc114428d838e 0x184604283988baf 0x91c12085191052)) (q (w 0x8343eb81c70362 0xce4409818b097e 0x1cf429083ef060e 0xd41d882f905fa) (w 0x1963ff8065097a 0x1ffc37e857d0de2 0xec609b80ee85fb 0xeba25ec6710571)))) (q (q (q (w 0x108c1a344bf871a 0x119c14c855c868f 0x191640885448c2b 0x99405284230e76) (w 0x194602581968c9f 0x1482329c4d90a45 0x1a661f5867189b2 0x158625985010ac1)) (q (w 0x1cea35ac5070965 0x89235bc09b0846 0xa82382c5510942 0x9ec2a882c709ce) (w 0xf6c28f471b8a62 0x14440e082248e7b 0xe823d2c1c50aa2 0x149c322c4230c8a))) (q (q (w 0x1fae21183a08fcf 0xab23fec3e30a3d 0x131a3ffc1ab035a 0x6c2404c4cd093a) (w 0x38a409c29f0546 0x812412c0050006 0xb2c16381e30386 0x211e2fa831c908b)) (q (w 0x6c2424c5890e79 0xb2c16381c304da 0x83440e882a9097 0xe4c23483c6903b) (w 0x213e06f8008909b 0x2146387874d0741 0x19be02580450cdd 0x6c2429c4cd0a39)))))))) (q (q (q (q (q (q (q (w 0x12b2136c26d04fa 0xd411b4855859e 0xda427f48578066 0x13c4279877890b3) (w 0x1c8e391831890b7 0x3fa42ec49d0989 0x1d341dd485f8056 0x1d361c182f10e76)) (q (w 0xb2c16682a304d9 0x18e6323863890c3 0x10ae234842b092d 0xeba02dc05b0165) (w 0x12ec11940b38946 0x1bfa251c2a50ade 0x3ea25dc6eb08ce 0x1482323c0ff0026))) (q (q (w 0x90414646eb899a 0xb2a146c229044e 0x1444113486383be 0x219e14f81b090cb) (w 0x1b52434c2a50465 0x1e12435c6e905e2 0x1454112478583c2 0x21be28a822890db)) (q (w 0xa8416581e30add 0x1b61a9806c90e3 0x8ca2ccc5990001 0xab2439c2a310c6) (w 0xa643a042ad8482 0xaa615582a890eb 0x15bc43bc1e90465 0x8da43cc5310556)))) (q (q (q (w 0x21ee106870b03ca 0xab243ec65b0abd 0x8a2156c70b10f6 0x1f6c18c48239046) (w 0x21fe0fa86748fb7 0xee22f5c5ed0bd5 0x149c23386150f7e 0x7060e082028f7f)) (q (w 0xab610682ad044d 0x2206106887904e5 0x1f9a441c5890a3d 0x1a1a3f3c09b0706) (w 0xc41194885899a 0x18de3258636910f 0x6c2325c4350759 0x1faa137c27f04de))) (q (q (w 0x78c0c14889814a 0x14442b7488b84de 0x21461c18850911b 0x158a447c5270c9d) (w 0x17022b1c66108ce 0x127c2a745c18bda 0x224e293855a9123 0x1dca44ac5270c29)) (q (w 0x1f7a3b9c8950532 0xa143d2402f805e 0xffe20e83fe850b 0x2160c2c11115) (w 0x165400045978b2e 0x462ce80108003 0x6a22cac5cb0351 0x17f419941a98b9e))))) (q (q (q (q (w 0x172e30083328b3b 0xcca2e7c6030665 0x19742df43338c0a 0x16ce31785b28b7f) (w 0x16522dec5ed0b79 0x19342ce45958c9a 0x170e32485c28b3b 0x6a2000c6430001)) (q (w 0x190c2e541a98c86 0x16a631285a88b97 0x165a2f6c6250c45 0x18942e745978c4a) (w 0x16ee2f085ba8b9f 0xb022f0c8290471 0x15ec38d42bb8576 0x1c600180708583))) (q (q (w 0x17f61c882df0011 0x180610582090bb9 0x180e110821d02ca 0x154a302c187098d) (w 0xaa411a4623839a 0x18be0c280088c4b 0xb2a321c3910011 0xa9e13782bb054e)) (q (w 0xb1c0fc81ff10cd 0xa8c16542bb859a 0x192615d826f03f2 0x1f1a153c2a7058d) (w 0xe92326c387070a 0x8722fcc0f10bf2 0x19763c3875f0f36 0x15542a981c50f01)))) (q (q (q (w 0x14e629c860c8e37 0x18360be817f0bb9 0x6c23c0c5310ae1 0x1e520ffc1ff03f2) (w 0x25c0784795889a 0x1e9622784808f37 0x12023efc4090665 0x102422687950eb2)) (q (w 0x219e22684809053 0x10243d2488b8812 0x24406580ea8f4b 0x1cfc38983a0912f) (w 0x120431486270ebe 0x2266238833a8e27 0x6a613481a90bbd 0x154a134c40d10cd))) (q (q (w 0x2342cb45df86a2 0x1a6034807890cf 0x157244dc57b0f01 0x33c077429b8536) (w 0x12c077489d8072 0x228639f85aa913f 0x228e33285c1024d 0x1512452c415090d)) (q (w 0x38442748a78a56 0x7540ec855a909f 0x22ae10682269153 0x229a0dbc1b70a8d) (w 0x27c07848ad84a2 0xd7c25948af807e 0x9ec455435f86ba 0x22ce08281289163)))))) (q (q (q (q (q (w 0x154a45ac27b1055 0x14bc2ae48b78a22 0x12c18d48b98526 0x12141ac85589177) (w 0x7c00448bd88ae 0x94414882b2917f 0x22ce0eb88b29183 0x6da461c18b0475)) (q (w 0x20f40cc41b78372 0x140445e41b981e2 0x231614a82b6907b 0x231e0f881f30ba1) (w 0x12142fbc5f70639 0x232e42783c89193 0x12da466c5eb0565 0x22e43bc48cf82fe))) (q (q (w 0x164c2f382b29173 0x234e2d780f091a3 0xada46ac73f0abd 0x13bc2ac487d90fa) (w 0x1d3e3a787f291af 0x16423f9c45b0dfd 0x227644e8897115e 0x116c46cc5270ff1)) (q (w 0x115c22685ce91b7 0x115c22685a291bb 0x105c04d871291bf 0x235646a86268e27) (w 0x23861c683d50759 0x1dc23b3c7670901 0x105424048e38aee 0x1c1e383848491cb)))) (q (q (q (w 0x17dc23e48e781e2 0x1d863b083a08bef 0x7ac27e48e98902 0x177e2ef88e291d7) (w 0xbfe17f80e10799 0x23b624087590ab1 0x21f2477c5270ab1 0x13fa478c45b0532)) (q (w 0xbac1e348f386ca 0xd7e1af848491eb 0xd7c1ac83550965 0x23de22c848486bf) (w 0x131247cc471078d 0x155c17ec4c305fa 0x150e12c854291f7 0x163247ec3e10a3d))) (q (q (w 0x160c28f458d8286 0x24062be851e91ff 0xeca481c3ed11fd 0xa941534905886a) (w 0x241e27084ae854f 0x147a484c3ed1201 0x1c9c241490b8afe 0x8dc01580fc8907)) (q (w 0x12043ab83b8921b 0x24461788764921f 0xffa489c0dd0791 0x1fe248ac45b0a4e) (w 0x222413289178a06 0x105424086290ebe 0xa9e2bd82a69233 0xd40f484c1031d))))) (q (q (q (q (w 0x246e2bd81828983 0x1c0248ec5850a3d 0x1e5c1e5491f8e42 0x21c4136479781ba) (w 0xd9c184427d84fa 0xe541e588718792 0x3ec01481009243 0x1fe4281890e9247)) (q (w 0x249e2508550924b 0x24a626180650989 0xee240dc13d1035 0xc4c25b492b8e42) (w 0x189c2a2847d0a02 0x1c8439285cd0c72 0xe0c38086130c2e 0x129a496c2f1082a))) (q (q (w 0x21da497c4cd093a 0x30c2eb487783d6 0x24c61c683ca8187 0x24ce1f382dd0765) (w 0x1c2a49ac18d1011 0x24aa443c20d110e 0x12143f186270a06 0x13e444688688fc7)) (q (w 0xc40c7488d8316 0x1f401880089257 0x120249bc2350466 0x127449447e18fc2) (w 0x34c2cc4939899a 0x136428e493b819a 0x24fe26c822e927b 0x14824a0c38d0755)))) (q (q (q (w 0x251626c894387be 0x15cc2b888771005 0x2fc2eb49478552 0x1f7613b87dc9293) (w 0x19224a5c4350aa9 0x384498464982b6 0x1ece05f87b2929b 0x6de12e81b70571)) (q (w 0xfe61fa83f90741 0xeb24a7c49d0a31 0x121a4a8c3ab003a 0x26407549538282) (w 0x255e1f7865292ab 0x16324acc4ef1271 0x1e2410e458d88a6 0x30416f83b28f13))) (q (q (w 0x256e052821c85bf 0x15524aec1cb02f1 0xa042a9495f8502 0x14c413f855092c3) (w 0x160c3bf496389ce 0xdde1bb84988eff 0xf2a24cc4db0a45 0xf224b2c3c906ce)) (q (w 0x15dc3c0496787aa 0x25ae239896692d3 0x146a4b6c1390901 0xcc1e4496f899a) (w 0xe341ea8971878e 0x25d601883ca92e7 0x25de1b784490925 0x24144bcc49f0a35))))))) (q (q (q (q (q (q (w 0x23ac2b849058e6e 0xfbc3bd456d8ada 0x1e0e05b87828ef7 0x154a1ebc38d07ae) (w 0x143c4b848eb848a 0x25f609b82b292f7 0x1e9a4bfc1cf09d9 0x127425549818722)) (q (w 0x1e6623487989307 0x25c24c2c50f0a9d 0x1d6c2af49878726 0x262605b88e08eb7) (w 0x12024c5c1430565 0xb744a0498d88aa 0x263e147823a9283 0x144c255895d094d))) (q (q (w 0x264e0c381a09323 0x14606d805101fd 0x8e2486c0db1219 0x10d41d54995854a) (w 0x26660c38236932f 0x1e5a4cdc0bd0451 0x19c23cbc02b005a 0x18407f467187de)) (q (w 0x267e0b787d6933b 0x8924d0c2590565 0x1dda4d1c16f041e 0xf8c28d477783ee) (w 0x1054293872a934b 0x269e00f81788e57 0x23b24d4c49d0c09 0x16624d5c4150a4e)))) (q (q (q (w 0x17324d6c095014e 0xe4c3cc45cd882a 0xaa40c147998852 0x73412081b0935f) (w 0x1b824d8c5530a9e 0x264050869d0882 0x255609789549367 0x23e2300c6010439)) (q (w 0x9943d148f98726 0x98c2a247a38a4e 0xdd409d8484936b 0x3741ee83cc936f) (w 0x26a626889a887bb 0x26e628682810aa1 0x26ee0f6836d09f9 0x9f44dec51110e5))) (q (q (w 0xa942c082c704da 0x107412f87f884fb 0x26fe1b780748b03 0x2012468c8d101d5) (w 0x6924e0c04b05e2 0xee2009c01309b6 0x21724e1c7210892 0x1dbc1dc485d8316)) (q (w 0x271602280f08edf 0x14724e3c4db0a39 0x114c2ac49c98afa 0x15fc28e49cb8a4e) (w 0x273e20a873a939b 0x27462628369060d 0x148a4c6c1391319 0x10ec2a9452387d6))))) (q (q (q (q (w 0x27561b1849a93a7 0x1f624ebc33f084d 0x22f645e83550a06 0x25fa48dc2a51235) (w 0xe344b3497f86a6 0x258e2bd896292cf 0x25aa1e9c3d31281 0x1c4904941871a)) (q (w 0x177e29885de9243 0x1922478c13d11e1 0x50438946498b0e 0x1f8e22987e28e27) (w 0x22322efc5770bbd 0x1f7c1cf488d8556 0xdc401e864d135a 0x29c18b831906e6))) (q (q (w 0x10242098332807b 0x25e04b8866862f 0x193633786670cfd 0x199e0bf80390329) (w 0x147a3efc5790f89 0x46c387486787d2 0x2e43ce496b81d6 0x151440887ea93b3)) (q (w 0x12ca408c5050a16 0x3341dc49db85e2 0x13c0c281a093bb 0x277e17883ba809f) (w 0xb54199840f073d 0x209c1cf49e18b32 0x209e392875f083e 0x8e2376c45b0dd9)))) (q (q (q (w 0x4ec33449e381e6 0xdd436a46698266 0x27564ea849686eb 0x1c3a4f2c5770f89) (w 0x279e20a847d0eae 0xf324f4c25d0a89 0x15624f5c031006a 0x1c724f6c52d08ba)) (q (w 0x139c2a7471d8412 0xec606883b093df 0x27c6242833f0901 0x25f24f9c3710ef1) (w 0xfa4370497d8532 0x4f43b549f58d12 0x27de14c845b1072 0x275c4fcc5cb0c41))) (q (q (w 0x4a4012859893f7 0x28c0878093024e 0x49c01281288127 0x275c04a89ad020a) (w 0x16742dd861d0126 0x12144f883590666 0x18b42f185bf0902 0x157c09e82b30bd2)) (q (w 0x157429787950e1a 0x964fb829908b6 0x1312049c72d046d 0x28e24e818709a2) (w 0x94087c8cd0cc9 0x22ca012c13d0532 0x165c2c885d10b6e 0x16761ed88fe824f)))))) (q (q (q (q (q (w 0x16de225840911d1 0x18761ca80df0791 0xd1a459c0990d2d 0x12ba327c64f0a0a) (w 0x3444b5417582ea 0xa2a47fc137119b 0x16424d6c1ab035e 0x112c2d149d7819e)) (q (w 0x6043f449f788a2 0x27f611c82350fd3 0x1fa611c87e90c49 0x15d24ffc0b90bad) (w 0x95c4ad4a018552 0x280e16887c692b7 0xee2502c4150f75 0xc1a1dcc46701a2))) (q (q (w 0x37411b402d805a 0x1c34230885a940f 0x28407644618ab6 0x28262da80ec8ab7) (w 0x15ba291c4d90a45 0x24ac11a4a0b8afe 0x74174492b8466 0x12a44d384a6941b)) (q (w 0xc6018885e934f 0xc1a42fc0a90011 0x2542507c3db07d6 0x23fa508c435071a) (w 0x9542e94a138142 0x82c3064a15849a 0x10542cd4a178412 0x237e2c888de9433)))) (q (q (q (w 0x1502101c1910405 0xec250dc529081e 0x34438b43b18096 0xd44ba4a1d826e) (w 0xd601a830892eb 0x216a50fc2590049 0x5841104a218816 0x1c0428389da9447)) (q (w 0x272c33087bd0c6e 0x114c23e463788a6 0x289e050865c944b 0xae2514c0b701f5) (w 0x234c15c47678ece 0x13602680fe9457 0x66615c87b10331 0x15623d8c85b0ab1))) (q (q (w 0x18f2516c45709e2 0x183425b45958b2a 0x28be2cb88c68c7b 0x28c6066809101d9) (w 0x164422e84630b45 0xdf61be84949467 0x121a24ac1491341 0x22c4cf49a18826)) (q (w 0xa5c14985d0946b 0x28e60608718946f 0xc861938321095d 0x28a2193c5010969) (w 0x29c2c84a29829a 0x172c31084249477 0x188613c88aa8b97 0xd7400583110bdd))))) (q (q (q (q (w 0x1c3c1fc83bb01da 0xe0c1d083a30686 0x8ea188c0d10017 0x161c164871b103e) (w 0xd7627c89ae8593 0x1e321fcc46b0675 0x83411b45ef816a 0xb4c17687c6903f)) (q (w 0x28f615282348f8f 0x8d251fc18d098d 0x9541104a419026 0x14bc14d4a4382c6) (w 0xb2645b82c88537 0x157245bc2810d39 0x121211fc52f047e 0x103c2d1435586aa))) (q (q (w 0xa540f34a45883e 0x22c435d4a478522 0xe8c1a182d49493 0xd142a342d58742) (w 0x164452289e1073e 0x139c1548780868b 0x1bc24f0c5310a9e 0x1f1a525c9e10af2)) (q (w 0x226a3e3c2d105e6 0x984110489b854a 0xa942b8426182c6 0x1f7e27c87de8ae3) (w 0x59a526c4e702f1 0x21cc49541678376 0x1a6a0ddc20d054a 0xcea0acc14d02b2)))) (q (q (q (w 0x9b221cc4290872 0x9dc1504a4f83ee 0xb1a528c2cb059a 0x7ec1358a538542) (w 0x562528ca5103ee 0x1bb20acc6b3014a 0xa7c3bb46b3876a 0x151a52ac2cd058e)) (q (w 0x8c1dd4a5784b2 0x2966282821a8047 0x17424c1c4d11305 0x1ae252dc24d04aa) (w 0x151235cc6850142 0x20c43444a5994b2 0x19dc052867a9063 0x9d43a9467b877e))) (q (q (w 0x20aa2bcc5790876 0x61411b4a5d82de 0x298615589b094bf 0x29024aac0d112a9) (w 0x2d44cf416982d2 0x60c1b584749483 0xaa43f444758f02 0x3e00782d48fd3)) (q (w 0x297a531c1c70aa9 0xa40ce4a5f841a 0x299e050868894cb 0x882534c2151331) (w 0x105c350400f801e 0x29b6106899894d7 0x1662501c2d31405 0x28a537c091013e))))))))) (q (q (q (q (q (q (q (q (w 0x2912538c9a910b2 0xe7c04a80a70b22 0x1c8c1db4a458746 0x293c430472385e2) (w 0x27442634a4f94aa 0xfac29049d189aa 0x136c4e44a5589be 0x53c1f680fa94e7)) (q (w 0x1a6c04d868494eb 0x28d651a86ba94ef 0x1efa53cc1eb10b1 0xd0c2e54a7b81a2) (w 0x163420b87608b97 0x19123b0c3830b1b 0x31a12fc52704be 0x299407140c7904a))) (q (q (w 0xa0c0c0823303c2 0x2b41da8223041a 0x18bc11b464594ba 0x2b405f86450c5f) (w 0x2b61068a41133e 0x267c03e89d9018d 0x2b405fc3b50736 0xe0c12f869c818f)) (q (w 0x89c139828c84bf 0x191615787fe851b 0x14840d2832907e1 0x191426d8a73095e) (w 0x19161da839b0156 0x73432280130c5d 0x88c12081b10386 0xabc385887b051a)))) (q (q (q (w 0x2b40638a5d041a 0x9ac409878e8027 0x5a441540c784ee 0x263436240c7818e) (w 0x1afc3bd8a550cfa 0x151428084b705e2 0x1e4431986290cae 0x108c3f586070ebe)) (q (w 0xe0c12582730d96 0x29b434986c714ba 0x83411b817b10f6 0x4c05680bf018e) (w 0x4e35d8a35041a 0x274a056c5770ea5 0x29e430240bf8b06 0x145411c84d50e5a))) (q (q (w 0x158c44a40c7846e 0x88e1f7899c82d3 0xe843af86291319 0x15fc4e3428d882a) (w 0x18be1bd833a8ac7 0x191622a813d121d 0x6c233ec139121d 0x20dc0d8475389ce)) (q (w 0x77c13989a310da 0x13743c7c1a1034a 0xb0a26ec16f00c2 0x153425447eb82a2) (w 0x1e3a2a6c22d10de 0x108c34e478f82de 0x2676504861a931b 0x12ac254801d1069))))) (q (q (q (q (w 0x19f622a867c906b 0x12662c183ed0931 0x1f2a4d1c57d0a35 0x242437e49d385d2) (w 0x1be24ecc6f11213 0x137c1f84a0994e6 0x1b141f8890a946b 0x1e441884a418dea)) (q (w 0x17542ed87210b66 0x4dc0754311843a 0x29b632c85b514cb 0x29b42a185050621) (w 0xc4600980a104b2 0xcb419883610615 0xed425d88fe8617 0x29b60c380c68977))) (q (q (w 0x289c2a182cf120d 0x169451182590e4a 0x28412c861b0c26 0x1cc6398821c920f) (w 0x2a231c4631405 0x176c39085b30f22 0x61c4e8400b8baa 0x28224e8c49d0bb7)) (q (w 0x5844ef84a9093a 0x138429f8221120e 0x136c1c183110016 0x4c2cd80a104b2) (w 0x26a401989d08017 0xe0c53d86888623 0x1a34068800a8a7f 0x29541f6853f0db2)))) (q (q (q (w 0x2e26d857d0a42 0xfb434580a10975 0x2c00984db0a42 0x324322400b8afa) (w 0x14fe20a83830977 0x266411c85650e59 0x11543dd4907830e 0xd640ee87788f77)) (q (w 0x10243f1812b0abe 0x198c12a824d0826 0x191409e82990b82 0x1c3c30d8619004a) (w 0xd6622983830192 0x1d824e8c8570011 0x13544834761814a 0x282600586f0920f))) (q (q (w 0x241a680590f99 0x145410a84ab0952 0x3409347cd809e 0x1d7c2e682b50742) (w 0x14a429585eb0b82 0x18c431480d501ae 0x281432289190ff2 0x8d41478455027a)) (q (w 0x1fa40d9816b0f9a 0x96426d83831042 0x2824005853f082a 0x341a241278026) (w 0x1d7c39285cd0742 0x18a406a80d705ee 0x115450286450eca 0xc344838687027a)))))) (q (q (q (q (q (w 0x287c09383f10d1a 0x9641c183b50736 0x286420a84db0a42 0x4c0058a090a7e) (w 0x27c412a885a801b 0x2c3058820824f 0x1624364400b801a 0x6ce33886d0801b)) (q (w 0x36005800d0de1 0x1de215ac4d11325 0x148217bc41f081e 0x1654271434589b6) (w 0x236c09187408a57 0x2e00586c88247 0x1a7433a820100d1 0x4b409d836f00b2))) (q (q (w 0x243c4f38009014a 0x32406d80d910a2 0x19d2034c4150706 0x129407c837500be) (w 0x243c4f3808b025a 0x17e20a838310a2 0x1b540f384f30c6d 0x22c05384a50b22)) (q (w 0x88c43544a58026 0x98c0a684a50bb2 0x35c091869d04a6 0x1bdc02f891501aa) (w 0x1bf4229806914da 0x15fc00983b50d12 0x1bec006800b082a 0x2841c1828c8017)))) (q (q (q (w 0x4c006800b0df6 0xbb43e38a448017 0x103c3af87bd076e 0x35406b865f0cc2) (w 0x1efc44a846710ea 0x17e2c88a46801b 0x271a034c8d30565 0xc940d1400b8016)) (q (w 0x1d32091c1870c0a 0x77445c422381a2 0x198c095855f06b6 0xcfc30d86190b82) (w 0xe0c3f186450e1e 0xa6409e882908a6 0x184c01180ec851b 0xa32011c0d30b5a))) (q (q (w 0x4a2146c02504aa 0xc9608285e30b7e 0x139c21882a908e9 0x23fa1adc7710aa6) (w 0x3c32e44a588ce 0x1794007c7870ebe 0x160c378453f8572 0x1aca2dfc00b0b2b)) (q (w 0x18de00585bf0aee 0x1b24009828d0b7d 0x1582322c00b0b0a 0xa6c4f8825510b6) (w 0x4f401282990f4a 0x186431c86270cc6 0x21ac1db86170e42 0x1a2453686f70ef6))))) (q (q (q (q (w 0x2c2bb8383076a 0x32400986370b7e 0x2c2c286c90c8a 0x1586005853d0f92) (w 0x158405081491199 0x1b2400985bf0c6e 0x2e4e3800b0b0a 0x3ac1d1813f0b95)) (q (w 0x186c30985b50ebe 0x11941c189df0e9a 0x4e05080d108be 0x154a22fc0d114c9) (w 0x136c3c9446584ea 0x147451a851e8ac3 0x172e46b89288b7f 0x18de16381e10e35))) (q (q (w 0xe841258407059a 0xa0405f4645843a 0x1ace442851c8cc3 0x1d0628e84cd0ded) (w 0x14743a6c4d90da9 0x139c4dc84ac8ee3 0xb1c14f88130f0a 0x1a74140879f029a)) (q (w 0x1d7c10b803d059e 0x1c0435786130c2e 0xe0c229877105e2 0x2943a0800b0d12) (w 0x26e442a8722895b 0x1e14273804908ce 0xaec14f88130ce6 0x1a6c140879f058e)))) (q (q (q (w 0x247448187470d56 0xe0c05284ad02b2 0x1d0400586890432 0x1e7c0a6863682b3) (w 0x1764203869d0502 0x1a243b882f10692 0x12ca0acc1590e82 0x1d7c31c86450a12)) (q (w 0x186c30986170b4a 0x56448186f0853f 0x11d20acc6c90d12 0x14c405f89630542) (w 0xed4140874b0862 0x1e4a1a4c2190cf6 0xa7c1db44ad8ec6 0x1e0427784490912))) (q (q (w 0xbc44b182a10ade 0xc3448583f10d66 0x1a342988349095a 0x5641c183b50736) (w 0xd260a68a52853f 0x1b6434a89630502 0x1e02256c91d07de 0xd2422382a107fa)) (q (w 0x240c2ef874b12c6 0xe6c37e88b70693 0x133436944b3814a 0x18de48e83ef0a3a) (w 0x111c19c83fd0ad9 0xff629885df0e96 0x7a40f189e30595 0x111e13782a10ade))))))) (q (q (q (q (q (q (w 0x18dc25883fd04fe 0x240c1f786d90a62 0x12b4086839b123a 0x1c8422a870087fb) (w 0x1c6c20383a10c0e 0x1e7c0a682c703c2 0x1bb438044ad8706 0x1a843f686070e42)) (q (w 0xe0c1da84ad0c6f 0x12b41408636895b 0xed437a84cd0df2 0x240c28e83fd0706) (w 0x9fc298844687fb 0xff41cd8349123a 0x5660ac829f0966 0x14c42b7836b0f01))) (q (q (w 0x5660ac86c8853f 0x8b41138511124d 0xff628e86bb0693 0xff4223c27b0d75) (w 0x14d4107870487fb 0x78435d82850362 0x111c28e82c7059a 0xff4344891d01ea)) (q (w 0x3d619186c902b2 0x566068813912d5 0xfc20a3c1471389 0xa1628f851d09b2) (w 0x3941da839b08f2 0x1c3a166c58501ea 0x19243374323933a 0x111e4ce89de87fb)))) (q (q (q (w 0xc8a256c5851279 0xff4191c0d108ce 0xe6c25683f10967 0x147c05080e5076a) (w 0x11c19144ad8b0a 0x19241f5866b0d4e 0x28428f84ad0d56 0x161414243238b0a)) (q (w 0x1444439871a895b 0x2fc21d815510c2 0x26c45886910502 0x12ca31bc5850116) (w 0x18dc2c2851f07d6 0x24dc0b988128967 0x83445888b5103a 0x12b425986a304f6))) (q (q (w 0xed41cd82cd0646 0xc8e07a80e50016 0x8e20acc45502b1 0x98430144b383d2) (w 0x1af413d822684c3 0xefa31bc5110a62 0xcea13dc28104f6 0xefc1508431053e)) (q (w 0x128411642a18d7a 0xd4427382a10a3a 0x18dc2c285530aa2 0x111a116c27b0116) (w 0x1b641fe86f901a2 0x1bd428e8523099a 0x1224153427b8b0a 0x136452082a19136))))) (q (q (q (q (w 0x28413d851f0a3a 0x3941c183b50736 0xb34191858501ea 0xb0624782c086a3) (w 0x12b411682a104f5 0xe0c1da839b0a3e 0xc8c2c280f501ca 0x21e2116c351059a)) (q (w 0x92c137821d040e 0xe0c1d084070eea 0x3ac2d6875f0f0e 0x1984347809b025e) (w 0x1614355853101a2 0x1d54160851e84df 0x1ac4355826f0d46 0x161419182cd045a))) (q (q (w 0x3d636480f50016 0x13f2116c4e70551 0x132440b426f83d2 0x36c2ed40f581ea) (w 0x1b2213dc49d14da 0x293425540f581ea 0x5dc25542a1894e 0x1ddc0d142c185c2)) (q (w 0xb3627c84c48347 0xc8e17081711305 0x8821a8c8130465 0x20bc16643fd8f9e) (w 0x77419242cd8362 0x17442dc88f10f86 0x35c2cb8001118e 0xa3412a824d1052)))) (q (q (q (w 0x114c14c8025027a 0x604a80a70ec2 0x776050814911d1 0x18f2192c65b1071) (w 0x10c6284820b0412 0xa4c42d448f843a 0x276a256c55d0ab2 0x12b4280852f10b6)) (q (w 0x169431c86631486 0x185c30c84130812 0xeda280c5d90c36 0x1c840118a311466) (w 0x183c303875f0b6a 0x34c23140238706 0x1f1c1c183bb076e 0x1e1c390821d0416))) (q (q (w 0x104407885ad0b56 0x102445c420b827e 0x114c2ec8a430826 0x8742828a2c88c7) (w 0x290c301446388c6 0x1b544ab86888a5f 0x1d7c45782d48aa3 0xb56332865f0b6a)) (q (w 0x16e628685250b95 0x23320c1c4fd0305 0x6e22e5c3b50dda 0x1a22022c045028a) (w 0x148c1f786f102b2 0x56636a84d90a36 0x1a320dcc5350ea5 0x240c33f46038ce2)))))) (q (q (q (q (q (w 0x33429f46378da2 0x12f61c184bd01a6 0x15dc37a81490b95 0x1b6430180f50b06) (w 0x1b620acc1590aee 0x255c418453f8c06 0x14c41ad45cb8daa 0x1394221854e86b7)) (q (w 0x27541fc84968887 0x172e2e581588c07 0x2842e585770a7d 0x12b437b453f82b2) (w 0x9542a985250b72 0xd543ec45b98496 0x7cc30986291172 0x16e425e800f03e2))) (q (q (w 0x104c20385b705aa 0x334069838303ba 0x114c07a814912d6 0x7762e78a36801f) (w 0xb562a7850d134d 0x3e26c800f0aa1 0x1aba1aac6710cf1 0x3d2007c6d5001e)) (q (w 0x194c31b44bd894a 0x3c25e850d8e92 0x407a400f8a7e 0x153c1aa86a68a9f) (w 0x3c050850d0142 0x1294344400f8a7e 0xd5636a80f50ce2 0xd5407a80010d5d)))) (q (q (q (w 0x12940d986b8894b 0x14fc007858306aa 0xe4077400f8d76 0x154c125848e8073) (w 0x1cec1d1840705a6 0x16943af86391486 0x1c0430d86130c2e 0x214c37b84cb05e2)) (q (w 0xe0c07a86fd0a62 0x52402588e68367 0x12e40bf8a02891f 0xdc423a84ef07e6) (w 0xa2423f82ab135e 0xe741ad813d04ea 0x85c31c8627007a 0x184c30b87210ebe))) (q (q (w 0x1bdc26582f10e02 0xed437e869d10a6 0x29423c80f50706 0x1abc22a81b3012a) (w 0x6ce47f8688807b 0xd6e07a896f07da 0x20c41cec3ed12dd 0x13dc21c89b087e7)) (q (w 0x11244f289690fbe 0x1bc429883f306b6 0x15521adc03d0dfa 0x6e613a85530372) (w 0x292c48184490365 0x6ce07a86f10876 0x10c2116c22d11c5 0x18e4521895b05a6))))) (q (q (q (q (w 0x184c30b85a50cba 0x1a2213ac2570c36 0x183c48185b508be 0x7ac4d884070e76) (w 0xedc22489e512d2 0x1a7426582f104ea 0xe0c29880f50dee 0x60e14f818284eb)) (q (w 0xa2a1dbc4071361 0x9d4378428b8482 0xa7c1fc41b38366 0xa2422182a912d2) (w 0x9d63788531017e 0x9d433d89030d35 0xd6c37e81b3014a 0x6ac1ae41b3807a))) (q (q (w 0x1f7c1db42758af2 0x344224883f12d2 0x14c41c1813f1426 0x3d435582750d1e) (w 0x9d41ce867884eb 0x4c50942758d56 0x3d429e89030cf2 0xa2648186788027)) (q (w 0x1aac13a80130d59 0x4e0d986b1007a 0x1aac00980a10511 0x1df2009c03d0366) (w 0x74425684630a4a 0x169433181b91486 0x186420384130812 0xbc438085d90c36)))) (q (q (q (w 0x3d422983830dee 0x3d43b088530d3a 0xa8201ec0130de2 0x1394183800305d2) (w 0x217416a880909f6 0x12740dc81ab0316 0xc341da839b099a 0x28aa0d9c03d0876)) (q (w 0x1cea13ac04b027e 0x16b43af865d0416 0x95c025813f01e2 0x20da105c69d0d12) (w 0x82a144c4e714c6 0x4c0d9896f07da 0x247a0d9c03d01ea 0x14bc21285d508ba))) (q (q (w 0x8c52d861f0e76 0xb4416985970b22 0x111c3ed80d3019a 0x132c178804b03a2) (w 0xe0c37b86890372 0x10ec08680f50a7a 0x3d2011c90308f2 0x6cc01189030416)) (q (w 0x1bc2011c013007a 0x8c00980f50002 0x4c48188308027 0x42009c6af0046) (w 0x19c021816505a6 0x104c39f85a90b2e 0x7d40f8855f0ba2 0x35412a824d11d2)))))))) (q (q (q (q (q (q (q (w 0xa34478829901ae 0x24e42778025027a 0x1bc41c1876108a6 0x1404380401181ea) (w 0x4437b84cb05e2 0x1bc422980f50706 0x160c07a86f10002 0x157a000c0130c12)) (q (w 0x198c30a40118532 0x600086ae8027 0x1aea011c43b0371 0x2172000c00f0002) (w 0x58c10d400f89f2 0x10e192876a807b 0x19e04484030731 0x284206ac20d13fd))) (q (q (w 0x108c40840d787a2 0x48e26b81228367 0x19f2105c5830ff9 0x1f2428e421b81a2) (w 0x8b2146c53d099a 0x15dc43c892b1102 0xa3400086fd041a 0xa361c188e8845b)) (q (w 0x8b216ac6710da9 0x163434e432586aa 0xfc42f783830de2 0xc341da839b0dd6) (w 0x105c488435b81ea 0x1a7437b84530286 0x1a242f783830de2 0xd6e07a84bd06b6)))) (q (q (q (w 0xd6c25e89030d11 0xe7626586f686b7 0x4116835b0649 0xc96264800a845b) (w 0x5621adc5830a39 0x158437e415986aa 0x3c21dbc22d06ab 0xfc2023c145008e)) (q (w 0xc4c40d41458b06 0x1c843af86270746 0x9ec37b87010c26 0xe0c1da86f108a6) (w 0xfc407a8557061a 0xc341da84db0a42 0x2c26d835b0736 0x2e1168159076e))) (q (q (w 0x153429080f70289 0x3de3c7816f138e 0xaca0a2c13f01d5 0x1e343fb40438086) (w 0x243a116c08b02b3 0x1a3433b8453082e 0x22c3c68383045a 0x50c0a48676845b)) (q (w 0xab40648a77045a 0x3d4157808b0f1a 0x22116c00b0002 0x9ee06c80db01aa) (w 0x3d400082af055a 0x8b6116800b0116 0x22c28e88810691 0x8b42bb80010016))))) (q (q (q (q (w 0x133427b88fa845b 0x1fbc33f4313893a 0x1dfc14388648693 0xd6e3fb8688850f) (w 0x8b4005808b050e 0x611689030002 0x1dec116c8310015 0xd5400042878002)) (q (w 0xa1e14386d486ab 0x1bc437b835914d9 0xd5407a80010aae 0xa6c093855e86b3) (w 0xa6409e80250f4a 0x1c8430c86270cc6 0xbc437884530fb2 0xd5407a838306b2))) (q (q (w 0x8b424c86bb050e 0x56434440f58002 0x2e07a800b0116 0xed419284dd01ed) (w 0x2c07a80010736 0x2e068883e8003 0x8cc28a82130599 0x29c207ac1870552)) (q (w 0xf9c28d40f783d6 0x33409080ea824f 0x1c5407541218716 0x8b62c189a482b3) (w 0x24ca143c6e10de2 0x129c150854b0036 0x49e16e87b5024e 0x133424e80010dc2)))) (q (q (q (w 0x27c41b881dc8543 0x114c4f6848f0abe 0x16d431885ab0e7e 0x7760a4804b01e2) (w 0x9d411e81f10ef1 0x1a7412581b1081a 0x101c0dc85530512 0x123c24089f106e2)) (q (w 0x1bf4298800f08aa 0x18c452181dd0f92 0x3c42d685b50f0e 0x127429e86d50096) (w 0x24e42778149099a 0x133400082870542 0x10b421e833a83bb 0x1aec0ee86ae847b))) (q (q (w 0xa9414f41dd8d12 0x82e10586e084eb 0x77426688170d91 0xa1e220895e83bb) (w 0xb9c406801b0765 0x14c431187388037 0xa7e45e84848513 0x1472150c0010dc1)) (q (w 0x241c06342cd89aa 0xcc30240c7830e 0xc42192c4d50bb6 0xed426a80c7045e) (w 0x774188c2a1059a 0x7860f081b083bb 0x28a021c2990085 0x96c2e840a381ee)))))) (q (q (q (q (q (w 0x82410e40f7849e 0x8840da82b8849f 0x134c11741b584aa 0x160c1f1896e845f) (w 0xd66220846486ab 0x1c5a1dbc0330471 0xe2179c03b05e6 0x34c179403981a6)) (q (w 0x1354063851c85e7 0xd561aa86f0818f 0x1c8422989590edd 0x17f21f9c0d10e7e) (w 0xcbc19883ad0602 0xdbc36a84d307ce 0x121401b85ff080e 0x22c0a480ef0902))) (q (q (w 0x114c36486270b56 0xc440ee80d107e6 0x1614429403786aa 0x2201bc2a1006e) (w 0xa4c4634311947e 0xd62197c2b90566 0x14c4220828906ba 0xde01b86fc8513)) (q (w 0x1a721aac70701dd 0xdc2bb80990512 0x1a2435d82a103ba 0x77606c8a68806f) (w 0xa26216838f0755 0x16ac3c387210e61 0x264075c0eb0b5a 0xd661fe80f08543)))) (q (q (q (w 0xc6a1aec2570132 0x1f406243f39086 0xff6287899687f3 0x24120acc2f102b1) (w 0xa22201c3e3086a 0xff2144c5331122 0x10d44a58553093e 0x1fc44c2899687fb)) (q (w 0x8b2212c4350f42 0x1b521fec3e307fa 0x10c6357839d873a 0x287221cc50b13bd) (w 0xdc4199443d88ce 0x106c243444786e6 0x7c415b445f86e6 0x4cc3494463852e))) (q (q (w 0x11d6486800888cb 0x1e6a24cc9f9084d 0xfc40544a5807e 0x1cfc390829e895b) (w 0x96c0f982b8853f 0xa7614e855e84b7 0x12e604e808f0b31 0xdf21c5c38b13b9)) (q (w 0xa4c3bc437d82a6 0x135e1b484fc897b 0x135626a89070a39 0x1cb411c85650a39) (w 0x13de1ed890089bb 0x220441584a111c5 0x160c29144a18a3a 0x13f63db83a089f3))))) (q (q (q (q (w 0x2222280c4e10a85 0x218a286c0a50f12 0x45c084452583ca 0x45e2a98083048a) (w 0xf22297c0010dd1 0xe4c3cc8497022e 0x45e21485330a5e 0x192c202824500fd)) (q (w 0x1b842148533071e 0x10a424b85330aa6 0x4d4336407f822e 0x23ac0844117826e) (w 0x6c21c7c533026b 0x154a202c8131186 0xf3c184840504fe 0x1c0418107010e))) (q (q (w 0x10a419c8155071e 0xf641c985330f32 0x20e2c3846900fe 0x41c04384050611) (w 0xb22043c339000e 0x204c0438109048a 0xf6429983c513de 0x10a42c3879900fe)) (q (w 0x37c09a408788d2 0x1e642998087079e 0x161c23484290726 0x10a42c3853312c2) (w 0x82a041c6e90106 0x20e04180878002 0x1092083c2c50465 0xf4406b88cb08da)))) (q (q (q (w 0x161c04186e9071a 0x167429780870dc2 0x12a40e489a68107 0x42629786e0810f) (w 0xdda09ac3610675 0x11a403f41c988da 0xf2c200847680ff 0xd941bf420b879a)) (q (w 0x7cc12e8198848b 0x98c01e41998292 0x9fe12b8024807b 0x128a164c4cd0955) (w 0x70c0d888030486 0xa9444682cb058e 0x17840f580928487 0x9ba1bbc1ab0316))) (q (q (w 0x220a1bfca0b06d6 0x84c0ff438f87da 0xf460aa884a83ff 0x1c02200c07d01c5) (w 0x12ba202c38908ba 0x8740b085050a02 0x22214c2590442 0x61c0d0804f00b2)) (q (w 0x1d0c4ef404f83ba 0x16b42d587870e42 0x20fa02cc099028a 0x77621181458706) (w 0xd1222ec4731131 0x15dc0c1447787c2 0x128e17184ec892f 0x23d2280c0951475))))))) (q (q (q (q (q (q (w 0x10dc1d945058892 0x14ce1ed83c68a5f 0x200229fc40f0a89 0x27c2cb45438aee) (w 0x7a427f40918122 0x156a0f4c4c70986 0x144411a454d8096 0x1f2a2a7c2a50ae2)) (q (w 0xf9c1d5455189b2 0x156e1f189008aaf 0x25c2297c3e50a5d 0x1ea43e5455f88d2) (w 0x5e400a832a8ac3 0x1f2c25381cb0696 0xd2e06d8a5e8657 0x29620a5c14b0b3d))) (q (q (w 0x14322bcc7870e4a 0x105437f450d84ca 0x1cda2c6c0010b0f 0x121a1d9c3b312f2) (w 0xd522cfc3730832 0x4fc1ae43558096 0x52412c835886bb 0x16de2bc86288b53)) (q (w 0x21020fcc1f904d9 0x5622dcc45106e2 0xdac1e3415981a2 0xcf416b45cb8986) (w 0xb2624e82c885af 0x14ba2eac0b70d41 0x127417e452f816e 0xeb400b864285fb)))) (q (q (q (w 0x10dc29789230202 0x231c462452f829e 0xdcc1b885cf0ef2 0x22b40db84870f4a) (w 0x16d439285e90c62 0x176620a85ad0b66 0x14a42a089e909c5 0x10541b983710b46)) (q (w 0xada2edc7250c7e 0x18c42f581b7148e 0x22b446385db090e 0x111a15bc4150e4a) (w 0xadc31484870f4a 0x227c06785970b32 0x176444e8897115e 0x174215bc4150292))) (q (q (w 0x2362223c46311ba 0x7b4039459988a6 0x7b614c874e80e7 0x29d22ecc8450add) (w 0x216404940a98152 0x312049c3c506ee 0x127c14340c58006 0x4dc3e042879002)) (q (w 0x176e2298850893f 0x86a146c4150519 0x11f22f0c383082a 0x7722fec4150fa2) (w 0xe0c10d45ff81a2 0x21840fc82ba8437 0x23e44c3830883f3 0x1ce1b680728577))))) (q (q (q (q (w 0xee020803b0b21 0xbbe17a82ef1405 0xd941b0872f0e3d 0xd96381877886c3) (w 0x1e9c16e85130aa1 0x116c008460987ce 0x9d62bd82748023 0x15ee28b8231079d)) (q (w 0x11f230ac2d11075 0x8da23ec45706e2 0x18aa30bc21501be 0xf2c1e482eb0892) (w 0x113e22787788793 0x259a30fc0c10e65 0xcea311c9730f72 0x116c4b644338866))) (q (q (w 0x31600380c48c6f 0xb5e18d82d70631 0x472161c26d0585 0x11c43f8411d84da) (w 0x18e629b856c8637 0xf544a8862311c1 0xdc447b463d871a 0x190e0f584fe8c7f)) (q (w 0x6600c834f05d1 0xa7a322c5110465 0x70c0f0429f88a6 0x50c2c041e18482) (w 0x32c067805e8b03 0x192606589d680bf 0x8ea180c301147d 0x19760c5885d03d6)))) (q (q (q (w 0x1c2a120c2411155 0x9060408241010a 0x924455807d0e15 0x12741208519048e) (w 0x7344154241841a 0x62c0d881730952 0x190a123c241093a 0x20411d85190ad6)) (q (w 0x131c1b4820d00fa 0x1f624e8247098a 0x5cc25481cd0455 0x8ac43b81b08457) (w 0x90412384c500fa 0x175a03ec20d093a 0x9060bb82c1106a 0x127412089d10621))) (q (q (w 0x22120c07d041a 0x91e0048177101a 0x1f424e84c5031a 0xea425542498482) (w 0xaa428c81730456 0x197411d88590ad6 0x91c0c684c70066 0x90403e820d093a)) (q (w 0xc1451f407d8492 0x14ec19c84fe82e7 0x204c13588328457 0x208c31282ac8483) (w 0x133403e4247841a 0x14642b5823a80fb 0xd1c05281b28477 0x1ba41c1850c814b)))))) (q (q (q (q (q (w 0x6ce37086fb0d3a 0x1e84164895d125d 0x133426e88568493 0x1ba2156c033031a) (w 0xd3c49742c1806e 0x6bc29d430586a6 0xd043bc41af90b2 0xae4159854703aa)) (q (w 0x16420dbc1b7115a 0xbf2188c4a50072 0x102c4f942fd899a 0xd1e4f88481090a) (w 0xd3e38681db11dd 0x100a1a9c58511f9 0x160c1fe43a98b06 0xe4e1c9855e87fb))) (q (q (w 0xd82201c57f0a9d 0xa8c120436188e6 0xa2621682888483 0x172a216c5770941) (w 0x99405243038606 0x128617685b8814b 0x27ea022c1f50089 0x26c0ee41f5867e)) (q (w 0x77619180088137 0x1bea191c07d0d75 0x8540ee433f8002 0x14a41fa854483bb) (w 0x225432d897c87eb 0x153e1b989a089bb 0x133e26782e10955 0x43421183490289)))) (q (q (q (w 0x1b5c068812f0cfe 0x126a097c0e50002 0x51621581c90c5e 0x11b424981350a65) (w 0x155428784e50676 0xde418440bf817e 0xcd4249897b078e 0x63c43441c98a1e)) (q (w 0x36e06d824310e6 0x1532121c27b0d75 0x3441c189df0236 0xd2618381e884f7) (w 0x154400283370731 0xde626c85131322 0xda409180930059 0x148430287770346))) (q (q (w 0x273428a82130e5a 0x18c414f402d830e 0x472091c5ab0b6a 0xcd419c84fb088a) (w 0x17644de8204823b 0xa9416582c70386 0x8162da889c8347 0x83405c80ab13a1)) (q (w 0xe141c38a02858f 0xdfa215c3a50742 0x100c51e89950a22 0x7fc06d437f854a) (w 0xdfc07982cb0346 0x271c429890b0a3a 0x1c2206dc57f054a 0x114c1a740f38096))))) (q (q (q (q (w 0x7fe0a488a48347 0x1f821bfc8771255 0x100e14c813d08b6 0x178c2f4862d053d) (w 0x13541e289a8853f 0xdc4176862a878b 0x112c1c4876489ab 0xccc2718a1a8713)) (q (w 0x5ac02744e38c82 0x5c0ba404f89a2 0x7f40e2832100c6 0x5ac027819f056a) (w 0x26a4268803301ea 0x10744a94033830e 0x6c440187e4809f 0x3bc0678a6e80c7))) (q (q (w 0xccc2d1803b01e2 0xdc424240f5912e 0x153c31f80f482eb 0x138a07ac1390f4a) (w 0x73c03641fd8ba6 0x106020831c80db 0x1c2a0e7c3390c71 0x1aea15ac0d50f3a)) (q (w 0x105c371426b84d6 0x266401980a2863b 0x266a019c1870466 0x251437440a3841a) (w 0x12163a685208643 0xd6e045862106b5 0x176a0ddc57f0375 0x437d841506b6)))) (q (q (q (w 0x1bc437486e10dfa 0x273426981ba89a3 0x344268857f14a2 0xf7c1f386890dd2) (w 0xb5424286d507d6 0x138e2f083208377 0x148a0ddc1bb0d75 0x1bf2272c6d50b12)) (q (w 0x293c4e6869d0f46 0x34404d451589be 0x1bec0fc869d0282 0x1b8437486f10002) (w 0x145435781470cea 0x183c3c885b50cae 0x1bec1c184150742 0x1ba437080a10002))) (q (q (w 0x1a2432983df07ce 0x10541d0409b8de2 0x1ba44e786e0828f 0x1b8228ac3df07ce) (w 0x138c299c6d5127e 0x161437d86f10d12 0xb5436a84e50136 0x284428409b8376)) (q (w 0x138e229828c8377 0x94c0ed80270bb9 0x25405387e104c6 0x149c2cc89ab121e) (w 0xe0c22984e3062a 0x270c3034027882a 0x134c1bf85150ae6 0x15fc4e682a50b7e)))))))))) (q (q (q (q (w 0xe0c1ad84d10df6 0x1ba437080d10002 0xfac1ef83e70de2 0x1a2436a820d090a) (w 0x105400541db85aa 0x28400083830df6 0x1a2404d8533025a 0x2e0ed86bb05aa)) (q (w 0x1bec37080990bfd 0x55404187fd0d3a 0x4b400586f10b12 0x1aec16a86890136) (w 0xe1442d400b83b6 0x1b5400583208137 0x1aec12082b48017 0x101c1e986e083b7))) (q (q (w 0x1aec1df88b2856b 0xac0148238862b 0x62403781ee8643 0x105420e869680df) (w 0x7be20c8a208313 0x13fa1bfc6290f75 0x128c25443bf8afe 0x5e4266849d0592)) (q (w 0x128e2fa83a4890b 0x111c3bc8371091d 0x1c72223c14908c6 0x222c223848f849a) (w 0x17a43188a430a9e 0x16b42d985b50f0e 0x12c0a480a101e2 0x118c52d832e888f)))) (q (q (q (w 0x6341db8934865f 0x1cfc4e586da876f 0xfa450f868c89a3 0x5cc37444d38d76) (w 0x1b82271c4cd093a 0x201c36a44e59432 0x214a28ac2eb0d5e 0x11e449a82ad0b16)) (q (w 0x15942c542ad855e 0x11e406c8853046a 0x854266849d1252 0x14dc18982488a67) (w 0xfc416c84d30493 0x1f415680090a66 0x1bac157849d08f2 0x31e19280c6855b))) (q (q (w 0x127406382ad0df5 0xb64124822a855b 0x12140d681ab093a 0x1454271424980fa) (w 0xfc41248009126a 0x11e406382ad01ca 0x1bac266849d1252 0x14dc1cb894e855b)) (q (w 0x5e404289fc864b 0xb2427482a900c6 0xc9419d82db125e 0x133424e8313001e) (w 0x269a189c21500fa 0x1c9c240432589da 0x73408f818914ae 0x1cbc4e112fe))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(5,1581128),(6,2576175530970856381356046849376309),(7,140203303690415),(8,1720444884026662977),(9,1927610467690930241),(12,116561655931021),(13,8560307184677793996933),(17,1153060607928680605),(18,572010483352567861),(19,38388006895679902000259104),(22,1044962120096440489),(23,13825794191),(24,972869339471618183),(25,15503605929),(26,1035941177416278183),(27,1139537711398584407),(28,10330568516987066195975),(29,1787969185918369801),(30,11363757328498919055401),(32,99135754491495030840303621),(33,38386863053417298377572372),(34,31434469571377318393446417),(35,10330505479785952739345),(38,7969714099905612619911),(39,12987070831176628543513),(40,972888031169290375),(44,255041944922882352690147565590),(45,7969898751339095335045),(47,2398360480549699772420),(49,1148542163887702188),(50,127006949040225),(51,117661972979867),(52,19647332235236435579535368),(54,130302598029444),(55,8781505959783715446919),(56,4422080338314117699579800034803847),(57,16040190086),(62,1892533),(63,9445872500154771898583),(65,16980385985),(67,8707908162161353228429),(72,1824004580007124998),(73,76775349875229979190026406),(75,1823973793681547270),(77,314470321470393026571303075884),(81,117110136406169),(82,68725181423645),(84,1013396238090027155),(86,140204712886460),(88,117110136283270),(89,8597155632980245651604),(95,5192923324204900933568399018524829),(97,117110136520837),(98,810733705035423879),(99,1040455773099458729),(106,12147957893),(107,1139534415213011077),(109,17114341529),(117,232759023736076107084845989908),(121,240188780772654411993527296020),(122,12987768889119206875161),(123,1819489987679600669),(131,9445602264933595496623),(132,16980295892),(135,1724914395572043808),(138,66498963579883003948712076),(139,105562780213273),(141,2810137),(142,343044341228471325194626584726679651041428),(144,3468379716618840866835),(145,10367642179909597126688),(147,76473118397806123796562088),(151,7379089489385478135833),(154,119860794851527),(162,633893310309008311799382253713),(163,12544348973407935283220),(165,11806353092076122742801),(172,31133308234815860547723284),(179,1315111018065862660),(180,4686035992509906731073),(185,1044962122311327879),(186,12986944728737727979552),(193,9445881522747927412910),(196,954848891298914397),(201,11843025890646184722440),(204,2535558721303479567159450793091080),(209,14093884498192760496175),(212,37478951172067865758367772),(215,9372081034555299676359),(217,9298122900028573261874),(218,96725429056282854917668884),(219,63144820480369490933441471402379542560),(220,1153060607593136285),(221,28413151353713248545480726),(224,864788446912512165),(228,5192918373956085552022920585994445),(231,1153061707776245979),(237,12953264180),(238,1040442026855047302),(240,12819341489),(243,217707194990636),(244,9371990951566763475142),(246,4686035995257544867872),(247,314474553005990655443782287404),(250,37480131907821365780660252),(252,1153027618217631889),(254,940872211925049781171937198124),(255,106390084249001693230407705),(257,864788446912544809),(258,15976668343616533692441),(261,76775054659769705311027350),(267,3481929),(269,436899747228983321),(271,2695449),(273,31133234447846165530746900),(277,9372081034555299414190),(278,139103792013525),(279,15503892681),(285,77077839562028819506577558),(286,139103053717710),(287,1720444882952626235),(288,12953575605),(289,10268893236),(290,1076483470271283400),(291,105565264199828),(292,76171145219837494358597764),(295,1387141674538803220),(301,11806208965891655467037),(303,47152793000963047921557524),(304,762589200042650528713487319046),(308,12987079838376621506589),(309,106115557081140),(310,106115557081245),(311,131407076245671),(313,139100905971886),(314,140204712779969),(317,31133049971391630768676889),(318,1148541612990922909),(319,572010483352510493),(321,103915996954781),(322,1153044664272191640),(323,77380587476228595309355165),(324,9445872504552818409685),(325,7084410015749225414812),(326,37782510954693660795731988),(333,210015244501051),(334,1720444884026638383),(335,11843381705806361255968),(336,232759023736076107085114449942),(339,140204712665248),(340,17114325164),(342,76170849995363972098564161),(344,38388006895679902000398401),(346,118210989629524),(347,37782510914153566225899545),(349,631418941461512557183219908808),(352,1139537713680515224),(353,7121298993149788815517),(354,1153027620096827559),(355,109413554921621),(356,15503753380),(358,17181761705),(362,1253448),(363,812186592599899355134134648836),(364,137454121820307),(367,8117540287063193264261),(375,31133160651856074234175506),(377,3468379739159299039239),(379,37782363340203724858834988),(380,15571001497),(382,15973802110),(383,999917878962102407),(384,1044962122311213191),(385,70126220951342823417462991),(386,15503827085),(389,574473699433001609407595872390),(392,983009019209883096316450643986),(393,1148544912062570628),(394,954862087518232597),(395,1837521980522930254),(397,9408979018604690989262),(398,9298113844446847803421),(400,12751806599),(401,1892404),(402,76170886942897517291208872),(403,13208422760010325221414),(405,5111741692610174654446930568216741),(407,122113314269277611119419424),(409,224306412503116),(415,8322211925),(418,1769641),(419,7139717694815128776633433838682144),(420,628943666177924521372056879238),(421,99517144965255),(423,1720444885033271343),(424,106114818867366),(425,139102650900633),(426,240188780329932554224498057238),(428,18135842811238431282331656),(429,869294244086063125),(430,2398315440155648008200),(431,886471457437845056170932953120),(432,9445881502405955821775),(434,56826586148181901351099326660969087020),(442,109957673000977),(443,127558852403350),(444,623986465153550898498303852712),(446,68010268698602296885616785),(447,1873550777474801729),(452,3579082731498989207584),(453,1540282755445891091),(455,15101075609),(457,1013430327178879111),(459,23021293725751457782102647915004700945568370171936),(462,126457259827241),(467,15571017881),(468,139103322153108),(472,10330568534581466963993),(473,9445872497405791477908),(475,15503704199),(476,1540300897388216345),(479,1157556509699743918),(482,1148544913136869545),(484,35893517124237668732998863819085447176),(488,9445746381771072979101),(489,120960709206217),(491,1139528917520195737),(494,1013431976379072665),(505,257515709381291294091886379016),(506,1711436584253612092),(508,6641530511650326749316),(510,139103322153148),(511,4612235510914549719069),(512,963853893275656326),(513,572024229395660865),(514,12618144960200965808201),(530,77380587521267341637361870),(532,940927525705171359821822599188),(533,102762089251001896586608646),(534,17114833077),(535,121510330744989),(536,126457260343401),(537,1013431426824708302),(540,12618036865012607639574),(542,4685864846377076596744),(545,1153060609606656157),(547,314466089565887535622971007001),(551,29319956358351318570876972),(558,140202699579596),(559,12986944719391476154397),(560,7748194943148349920961368431214636),(561,11806488200064071442464),(562,864776896872185889),(570,7969795164698771079300),(571,14429790361),(574,12987079838376689000521),(577,14056855885013754445856),(583,11363577191111498047513),(586,96718677692073663508422681),(587,1148557008636985518),(588,37480131907821365579317276),(591,1441221704109391897),(592,3579060206902842753046),(593,1481734860644581396),(594,10330361346456203501573),(598,10330415394599735599109),(601,131404391637142),(604,1842001386330562566),(605,5571353610007513546817),(606,314463973687462303789534789676),(607,972895731307806868),(608,131404995559591),(615,1040455772226748549),(616,1022603157803065002859908833364),(618,257520848090864494397089906696),(619,131407076188334),(622,4686035992508765798425),(626,7821982490536947654681),(634,314474552673922235021151223861),(635,17114603735),(636,16980385993),(638,102770058275970783923052564),(640,1787975784867209222),(642,972895731105652807),(646,4612068869479248314397),(657,17181712585),(658,1153027619224346784),(661,490934144717930540),(663,8302007727797335957652),(668,4612100396326377136148),(671,14020088513048997437500),(673,1148557008771408085),(678,84627943648308485461057558),(683,990909030104375492),(685,17114603733),(688,1135034664614502596),(689,17114341545),(694,9445881521098660233422),(696,1153061709118423233),(700,15385147558008749203492),(701,999917328065257639),(704,4612235510914549817373),(707,9372080965826292457557),(710,9371513496330056687701),(711,490941842641748012),(712,218254266122244),(713,3449113),(714,17249050720),(715,222652312633348),(717,4612100396326712680473),(718,16980386007),(719,12987070831176427577376),(720,1040441476293132328),(721,217709342736460),(722,3547445),(723,7084252354570109820981),(724,309514328670786163637647212552),(727,2629913),(729,3514649),(730,3547417),(731,13023964316573926596644),(733,3350811),(734,3547421),(736,3547423),(737,3252517),(738,1711436584052219964),(739,3481897),(742,15385147560759206117436),(743,222657145061452),(744,222105241501740),(745,224854020571180),(746,9371905340287721914396),(747,99517748904069),(751,140204712763580),(752,563003285574426649),(757,3547457),(758,3318109),(759,139100368904345),(763,257520848090887012944982867976),(764,27808430103891370167140360),(766,37783433305411993446514748),(768,762589200042650530362150666244),(769,77380661308244735987122336),(772,1135024217777578132),(773,17249067132),(774,31131979875570177766735876),(776,981902380739747991),(778,12544222866021097775177),(779,14429765779),(780,3514711),(782,122060287959187),(783,117108525670534),(785,999917329071644804),(786,140199679328406),(789,257520848090832965900962103304),(790,3514721),(793,3383655),(795,1585336894333091865),(798,122060556394709),(799,1585320400450560032),(802,16845881510),(803,972865490711134341),(804,218254736023556),(805,9335065929974743187604),(806,900803498021822473),(807,562997787881807901),(808,89464347903039054343880729),(809,17181638857),(814,1044962119089774742),(819,89464348038143194538647559),(820,85771571437601),(824,1646745),(829,810733705034899477),(832,119302649348120),(844,1843401),(850,15571017941),(852,14564368470),(858,13208364209916567248966),(859,12544348967910376710169),(885,1892568),(886,139652338819167),(896,12618036868861838114889),(901,12752167062),(902,1720444885033271358),(904,114860497212369227316109380),(905,38386973864499874327928857),(907,28412966809682178847457288),(908,990910679572709509),(911,9408812373322977894598),(912,3383639),(914,3416445),(916,37783433354953239219109968),(917,38388006945224996063715360),(922,232759024215768019143231741974),(926,17181712599),(927,3383679),(930,140204713017564),(936,141295700901952),(939,2892119),(940,3137889),(941,38387453493361538668937248),(942,140204712984792),(943,3416405),(946,29319919527919614859722784),(947,29319919527907518755242016),(948,1445708813008764960),(950,3449173),(953,4686035992508765700128),(956,3320765255823988736044),(961,9335025395928627650713),(963,3416373),(965,12013584516),(968,3514709),(970,1720444883154198590),(971,972895727280791687),(974,10268893316),(976,119861063303365),(977,14020097521897922011165),(981,8560307186876347433160),(982,8117549295912521187534),(983,1157541660923166784),(984,7748194942240954539450896461807660),(985,99516339626118),(993,1441221706257014832),(994,1153061709319880926),(996,17248010364),(997,1135034664614461636),(1001,37783433305410893599178784),(1002,9298203972522273767557),(1003,12148048020),(1004,12618144956902162448454),(1006,106115020243117),(1011,38388006850642804537008153),(1013,7121298999746992775313),(1017,1144052852139499615),(1018,29319919527907518889558048),(1020,37783433305411993916112928),(1021,1544788004811014176),(1023,139650863194285),(1024,140753059373269),(1026,436896997308571656),(1028,15503769766),(1029,10330415389651463372805),(1031,756683907134595081),(1033,12953575596),(1034,114860497212360430753120276),(1036,1873515038850056200),(1039,12148064406),(1042,117657945956485),(1043,15385147574503101579341),(1044,4685909893919564873760),(1046,15385147558008749203476),(1051,1139538264241578148),(1052,1720444882952634419),(1054,115465402853036562720612384),(1056,29319919505397767626555414),(1059,12581147876616525348872),(1060,15101255873),(1062,1013430327178879174),(1063,14429642884),(1065,2097383),(1068,139654017376430),(1069,38387490413869084560539692),(1071,707149264137011332),(1072,1153027619291398301),(1075,17181614233),(1076,140200686010534),(1077,117661166788679),(1078,124807187701924),(1079,124806717800596),(1080,569517707998579934010404946054),(1083,16040476847),(1084,1153061709319389359),(1085,12148138134),(1086,38387453479834795660148768),(1087,79169199677481),(1089,15101264065),(1091,12752167047),(1093,12987079838376621940768),(1095,4686035992510107918365),(1097,1720444885033402430),(1098,1720444885033214017),(1102,14647975849153043628057),(1103,10330505466592283009046),(1104,3137817),(1105,14130629332913497522198),(1106,12987070831176964505632),(1107,1711436584052031547),(1108,1720444884831576111),(1109,12617949332),(1114,139101174407332),(1117,99135754491495030974652441),(1119,108312969494662),(1120,1441220604597854240),(1123,1819489987478298665),(1124,257520848090832965900827885576),(1127,108202698242201285109817351),(1128,19647332235236435579551764),(1129,1445673074249859080),(1130,1589840494832894014),(1133,4686035998008135876640),(1134,1824027674583752780),(1135,38386973868998523199995908),(1136,120960709206164),(1137,140204713017532),(1138,12987070831177568526368),(1140,29319919527918515347783700),(1142,38387896273767753061204000),(1143,1720444885033402462),(1144,572017632325673008),(1145,139654017458350),(1150,17181630617),(1153,16980385945),(1156,15100747902),(1157,17114529985),(1161,999917878962176153),(1163,37782510954696409440813088),(1164,37782510954692559136620573),(1165,140204713033921),(1166,16980312257),(1168,8486475169636828758163),(1169,972865490711117959),(1170,309514329740872988338164072470),(1172,1071984270166999137),(1174,2535556245424471096730552237522982),(1175,15839584452),(1176,972895731307823254),(1178,15503769735),(1181,1842020078028251140),(1183,1745097),(1184,1148536116775346326),(1185,15571017929),(1186,1761481),(1187,1153061707239014572),(1188,99517748977797),(1190,972895731307823239),(1191,137454457340082),(1192,990910679573217413),(1194,1261055727976554521),(1195,17181515929),(1197,11363577191111095369757),(1202,972895731106570390),(1210,972895731106242695),(1211,9445746396616224137297),(1214,1441221704109490201),(1216,972894630990479507),(1220,990910129816969369),(1221,11806353092076257116189),(1222,85770296336469),(1223,97867676172351),(1231,12148088980),(1233,140203303641304),(1235,8707908162161353261224),(1236,15503769769),(1238,864795044384989340),(1241,1139532205316579349),(1242,14020088513049064284205),(1243,1585320401457192977),(1245,16040902799),(1247,6493907013966452818001),(1248,3800466176181677662233),(1252,17114661089),(1255,12544348973408069525524),(1256,109413353537668),(1257,76170886942901916948562052),(1258,9445746396616225054880),(1260,10268688480),(1264,1153061709319749852),(1269,999917878961823879),(1274,14563311640),(1275,1783478785128718412),(1280,1148555359906676908),(1283,118209446723737),(1286,954875284611965077),(1287,1013429226996031622),(1290,1842007985816510510),(1291,31131795439656287464644612),(1295,572025878662881333),(1298,12987079838376689066064),(1300,7969952812676565639318),(1302,14093884496543895789647),(1303,19647184611749197334495236),(1307,1819524072808636460),(1308,990910679572783237),(1316,139101174136884),(1323,14020088505352482988085),(1326,12617949353),(1328,9445881522749269835967),(1331,83568588398613),(1333,9371648620262064889941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614024,get4 s2614024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c0c485b70901 0x12a40438161038e 0x1bb409e8325072e 0xde404082db088a) (w 0x964266849d0112 0xb3437583e70df6 0x1aec15784790b16 0xcd4192408780fa)) (q (w 0x14ec0d781ad03d2 0x24a403e80870a32 0xb3410a84cd093a 0x21e15784790b16) (w 0xcdc0f4831f0f95 0x2418980870672 0x133424e82ad0602 0x1941e740878dd6))) (q (q (w 0xcd427f823b0ad2 0xe5432e851913a6 0x5cc4278009042a 0x24a404383df07aa) (w 0x19637584cd093a 0xaa428b83c10469 0x133424e800f00c6 0x1a2427286fa801f)) (q (w 0x1bac1f083d5010f 0x52a0d7c07d0d76 0x964326887f0326 0x58437d86af0cea) (w 0x1f435d82c902e2 0x18c1cc83e902f6 0xb9449784e903d2 0xcd418384c70316)))) (q (q (q (w 0xcdc24e84cd0006 0x1bac0328005035e 0x18c017807480c7 0xc1c263818b0382) (w 0xb240b88015035e 0xcd418282e50f56 0xabc23c84cd093a 0x24a200ac0650006)) (q (w 0xc266849d00e6 0x1274494824500ea 0x21a017c479099a 0x133424e80150faa) (w 0x18e03e86bb00ca 0x1db41cf83830dd1 0x1b8420a8a570caa 0x138403183e10df6))) (q (q (w 0x1f5416788bf0952 0x1f435d80150f96 0x1437584cd093a 0x21a00ac0650006) (w 0x1bac00a83ef07ce 0x24a00ac07d0d76 0xd144d480c7078a 0x18e266849d030e)) (q (w 0x238a032c4c10125 0x3c41b84e7038e 0x3e266849d0eba 0x18c36a84470d5d) (w 0x1bf44a2807d0d76 0x1ba434486e1001e 0x3e00a807d006e 0x3c29083e10211))))) (q (q (q (q (w 0x49a007c015099a 0x2201bc3e7068a 0x15242a582d90036 0xc0c27f81ab134e) (w 0xf544008173071a 0x133403e803700c6 0xb0400a401b893a 0x150c00d403780fa)) (q (w 0x24a400782f9006e 0x3e00a84cd093a 0x22fc10a8395129d 0x56266849d02e6) (w 0x2200dc00f0d91 0xcd449a87d50492 0x133424e83bf10b2 0xde429857f0b0a))) (q (q (w 0x7ac40483b7060d 0x8bc01b818b09f6 0x2a01bc6eb07aa 0xedc0498307061a) (w 0x62c27d81eb1012 0x24a4429857f0dd6 0x1eba039c4cd093a 0x1204474862709a2)) (q (w 0x1dc3348189062a 0xafc15e86ed023a 0x2140448081046a 0x2410a85190702) (w 0xfc437d82e10652 0x1bac277847900fa 0x394429857f0b0a 0x133424e892906da)))) (q (q (q (w 0x203c32685a080eb 0xe8c30785b501e2 0x47c33483150dc2 0xe040e681c5005e) (w 0x12a400280170216 0x274c00c8a0d0a32 0x1d44a2857b002a 0x11140d682cf0456)) (q (w 0x131c49a83250f96 0x23cc19a833906d6 0xdc03983bf10b2 0x1274494847900fa) (w 0x15fc2c2800f099a 0x3e072801b10a6 0x56266802d0065 0xb626683a70d11))) (q (q (w 0x1a343418669004d 0xca408e80770d02 0xafc15e830d0ce2 0x14040823513a6) (w 0xb41cc861100ce 0x1f2c0d6822b0a32 0xcd419c836d064a 0x1aec43b83bf11e6)) (q (w 0x15fc375847900fa 0x12744948015006e 0x133442985850df6 0x133c175832a804f) (w 0x1a0c00484f505c2 0x12c433883010d1a 0x1bec03e86bb093a 0xc1a4402d899a)))))) (q (q (q (q (q (w 0x1f2c0e58179066a 0x133424e892f0592 0x1cac48c86a08007 0x3e4096814d0dda) (w 0x138442c84c70462 0x5c19284a90356 0x1aec172801f003a 0x133424e892900fa)) (q (w 0x54429857f0b0a 0xcd41bb84fe802f 0xc00b89d30f3a 0x11e403e802d07e2) (w 0x5401b857f0dd6 0x161437d849d1252 0x9c10a84cd10a6 0x7a41b5857a802f))) (q (q (w 0x1b8400b8065098e 0x5401b800f004e 0x6c37588530afe 0x3e266849d1252) (w 0x214c00ac5890de1 0x6e1ed86f0802f 0x762c183db00fd 0x6e007801b0dd5)) (q (w 0x1a4c12c84dd0d11 0x12343708115014a 0x6400288530922 0xcd419c82e9141a) (w 0xf8c1f58a0f0006 0xbf4261807d0d76 0x127426684c5031a 0x5e00b86eb0de2)))) (q (q (q (w 0x124424681150365 0xe644a7820710a6 0x28340d680050456 0xcd419c832513a6) (w 0x127426381e90316 0xc00c86bb099a 0x161f583e300fa 0x6ac4d3834d0649)) (q (w 0xfac001800510b2 0x1bc403e84cd093a 0xe37d86eb002e 0x133400189c90de1) (w 0x6c374800f0036 0xc1f686f08007 0x1b9a001c00f0dd6 0xfb417c86e10002))) (q (q (w 0x6c37580030582 0xe007807d099a 0x772002c25909b9 0xc03180330602) (w 0xef2001c49d099a 0xe2c188400f8ff6 0x661bd849a802f 0x220a00dc15504f9)) (q (w 0x7c41a3401f87c6 0x4f446082b903e6 0x12842d1402788aa 0xb604780e70076) (w 0x3241aa850507e5 0x1f0a017c04b0792 0x10a019c45b0ed2 0x178437d4037826e))))) (q (q (q (q (w 0x273c37d40438002 0x18b407a40638002 0x19e23487a080cb 0x1ce1c683d50755) (w 0x2782019c13d0065 0x54c00c40758aee 0x1de0a981448033 0x1f636283db0d85)) (q (w 0x120203fc3750ce9 0x23c01d408191aa 0xec077408581de 0x6600c86028113) (w 0x1aea047c5830a35 0x11ac0e7409384f2 0x1e8403940a58006 0x140c47640c7847a))) (q (q (w 0x1c7c1b487c481cf 0xfd40db410988e6 0x45620583888217 0xd9208ec03b1015) (w 0xae4285820903aa 0x8740da840b092a 0x1e1c41687210bd2 0x9642d685ab0b66)) (q (w 0x2d435d411f8292 0x49e12c8538816b 0xaea0a2c70b0d75 0x1aea0a5c33908e2) (w 0x245c3b241738422 0x34401680ea830f 0x47c078402d900a 0x1064016411f8292)))) (q (q (q (w 0x102c3fc402d830e 0x1d7c30a418b8a52 0x183c32c8814831b 0x64c2de81128327) (w 0x89435d41138846 0x6be11486ba835b 0x1aea0d9c2270d75 0x2f435d41b584ee)) (q (w 0x2ae05586ba817b 0x1aea05cc0b90d75 0x83435d416d82da 0x70610786ba836f) (w 0x1aea0e3c2710d75 0x5dc35d416f82de 0x5e610c817882ef 0x1aea0e6c2830d75))) (q (q (w 0x9cc35d41cf8fae 0x7762eb86ba83ab 0x1aea0f4c86d0d75 0x22d435d41eb90de) (w 0x83645586ba8413 0x1aea058c0b10d75 0x1ecc35d420f910e 0x8964a486ba8423)) (q (w 0x1aea113c99f0d75 0x35435d422990f6 0x8ae10c89ac81ab 0x1aea117c5ef0d75) (w 0x86433d4231903e 0x91652e86ba8477 0x1aea124c2190515 0x8641fc4271885a))))))) (q (q (q (q (q (q (w 0x9de1a586ba84e7 0x1aea120c2410d75 0x8640624247848e 0x30e06186ba818b) (w 0x1aea10cc2c70d75 0xd6c35d40a38146 0x9f63ee86ba84f3 0x882141c0030dbd)) (q (w 0x66c0c7422182c6 0x66e07f82370062 0x14ba0f5c1eb0955 0x120c3d1428b87ca) (w 0x2ec38c42ad883a 0x1c842c980168177 0x28da00bc5e30bce 0x168c00b898b04b6))) (q (q (w 0x103422981430b9e 0x25c09040178836 0x28dc0f380390b22 0x96c23184a50526) (w 0x5c14f81231316 0x48200bc4530286 0x140c2c04039811a 0x25e2938460811b)) (q (w 0x13f2090c00b0d91 0x12f2091c7870ebe 0x50c4c5846304b6 0x99420e882c84b7) (w 0x2be0578980853f 0x98215dc84f0289 0x159c530426182fa 0x116c14d42bd8a62)))) (q (q (q (w 0xafe23987a08537 0x43a084c109018d 0xc6a087c8950532 0x28402342c188e6) (w 0x21341c98308808f 0x72409a42c787b6 0x4d628783c70926 0x72645481d3064d)) (q (w 0xb1a0e9c64f067d 0x42a163c0030672 0x23a085c35704b2 0x154a164c3d909b2) (w 0x60e29881830456 0x8ae2568597065d 0x1aba166c2e7109d 0x14a429f4245848a))) (q (q (w 0xd1c31f844e85b3 0x62418e869e85b7 0xb9604386c88313 0xb9e3af87250e21) (w 0x361c182590019 0xfe04e803f06b1 0x23a20b7c16f0d5d 0x10040a240e781ce)) (q (w 0x228c2ae42e9841e 0x6960d286ae85f3 0x6ba15dc2410575 0x5120b9c0ab02e6) (w 0x37411441af8482 0x1360ab804c85fb 0x1aba180c3450d5d 0xfb428f43038ac6))))) (q (q (q (q (w 0x1d5c51243058de2 0x7e437b807f0e02 0xe0c00186fd08a6 0xb54182841501b6) (w 0x7e64ab869d029a 0x11f40d1823f03f9 0x189c3318545136a 0x1c8430c8725104e)) (q (w 0x149c22987d90c26 0xb5437e86f705e2 0xe0c0ed8003082a 0x7e400a81a381b6) (w 0x1bd200ac1db111e 0x68c06d8015071e 0xf8448586fc802b 0x2206dc0150dd2))) (q (q (w 0xc4908647009a 0x1bd2026c15707c2 0x14aa0d1c5890afe 0x6f412982d109e6) (w 0x1ca42fe85f711da 0x19d403f80490276 0x116c20a8527061a 0x12406e804c8093)) (q (w 0x1abc37b80db03b6 0xc3423b80030862 0x1ba442486f105aa 0xd4c37d4015802a) (w 0x5600a833f0dd2 0x12637d858510cd 0x12400ac0150dc1 0x13600186f68093)))) (q (q (q (w 0x55c34e807f0559 0x36e0ed812d029a 0x116c29383ff03b5 0x189c4db413b8092) (w 0xef402a87210cea 0x364374886b0012 0x248c064830d01ba 0x1a7451480b70202)) (q (w 0xfa422d80db0276 0x13416a830d002a 0x2dc14540498092 0x12400f86f080ab) (w 0x136c3574049802a 0x242c02486fc81b7 0x1aba00ac01507d2 0x7cc2e940498342))) (q (q (w 0x285415982b90526 0x5b40e7410188c6 0x2ac123413b8172 0xabc09d800901b2) (w 0x1a2206cc68904ee 0xfb434d413b8486 0xac01880f9016a 0x4ec1148231031e)) (q (w 0x4f434480d90262 0x19da018c137025a 0x1a1205ac131026e 0xc206cc13d026e) (w 0x89c35740318646 0x2962be80a481f3 0xcfa09dc6b7067d 0xc24b414d8562)))))) (q (q (q (q (q (w 0x5b63f3833e82af 0xcfa0d0c0030ad9 0x6dc1a841bd851a 0x7e6533827883b7) (w 0x620fec45109a9 0x7640e4401982a6 0x726496833e82a7 0x1aba0ecc1fb0d5d)) (q (w 0x80435741f783ee 0x80626f86ae83f7 0x1aba030c0610d5d 0x14c357405780ae) (w 0x6060c086ae80a7 0x1aba0b5c16b0d5d 0x174357417182e2 0x6160c286ae80bb))) (q (q (w 0x1aba0cfc19f0d5d 0x6440c7419d833a 0x72c0c88178831f 0xb0a0bcc4ab094e) (w 0x105452b41919026 0x8a60688058844f 0x1e40c0806b0321 0x217a035c1fb033a)) (q (w 0x37407f80fb0f2e 0x159c28f40798c8e 0x244c1e580350472 0xd64b2800301ba) (w 0xaac2b389eb031d 0xe9c11b823501b6 0x3ee00180dd0a3e 0x1eb207fc0db074d)))) (q (q (q (w 0x25040c8c33b087e 0x6761c680030296 0x6461c684730321 0x12fa060c0c10c45) (w 0x52c0c880c1059a 0x1a92060c19d0006 0xe4423a419181b6 0xe34084419d8a2e)) (q (w 0x8de43889308213 0x2ca11fc2010a41 0x148405e80a3033a 0x27444a680088147) (w 0x2f628981788167 0x63a0bcc38d046d 0x37c30b823503ca 0x35405140df842a))) (q (q (w 0x8e40c081b08147 0x79631282a90426 0x672109c0db0a39 0x93a11bc3ad1472) (w 0x7840cf424384a6 0x13cc449424f8466 0xf9c11f4277852e 0xb7405e8556847f)) (q (w 0x6040ed40bd89b2 0x6920dac1b504d6 0x8c20e2c1c50396 0x51a0e5c18501c2) (w 0x10543af87250b8a 0x76e0fd87ea828f 0x55416581f707a1 0x6b60e081ac83ef))))) (q (q (q (q (w 0x6ac15584b31401 0x15d426b857a8383 0x14440e08239046a 0x9ae28086008383) (w 0x229a0a2c0dd0289 0xa4416d427984a6 0x7060e082348517 0x1192146c2590b4d)) (q (w 0x1ec0824297827a 0x1b9203dc12b0252 0x84004410594d6 0x263c41c40218856) (w 0x4041994129840e 0x406226837308f6 0x4ae42d829d0ef1 0x6ae0f281ab02ad))) (q (q (w 0x179c2f4859300c9 0xaf41e181aa80cb 0x101c03a87c90a3e 0x11720d5c6fd082a) (w 0x15dc103c5310886 0x6ac37d429d80ea 0x3fc34441ab882a 0x198c2da862d01ea)) (q (w 0x93442d80110cca 0xc37b802504aa 0x3d60d584130812 0x3d436a82011285) (w 0x75c2e0807a81eb 0x13cc095887d0cca 0x1d6a03dc45b034e 0x3fe22b837109e2)))) (q (q (q (w 0x18ec332883d06bd 0xb0403a412b8c62 0x3d437041a78e8a 0x1bf43e4820681eb) (w 0x3d20d5c63d0a7a 0xf4c36a40f58322 0x60c275824883af 0x1d4056857708ba)) (q (w 0x5e20c1c0030e8a 0x31613980c507a6 0x1922042c08511a1 0x168c04280cb023a) (w 0x17a42c9862d0c7e 0x52412c84950bce 0x4760a582be810b 0x1ea0bcc4150dc1))) (q (q (w 0x3fc18b87790b76 0x9414c8255049a 0x17a03dc4130812 0x11642da8355095a) (w 0xa2c3bc863106e2 0x21414882950292 0x2160b1819880bf 0x12c2d4816300bd)) (q (w 0x66408e86d88333 0x22c1ea8003143e 0x47631e807311c2 0x132c025808500bd) (w 0x102c08e82830d9e 0x101c07a84150832 0x17c20a82b480bf 0x287c2ea868c80bf)))))))) (q (q (q (q (q (q (q (w 0x1cc47082e308ba 0x107402f86e10c7a 0xca02fc407082a 0x109c1b885ed118e) (w 0xd0c46440338932 0x8aa019c03303ea 0x32c042c5eb0b6a 0x1e5417c8665019e)) (q (w 0x3fc019852d07ee 0x5240128299049a 0xce22d84cb0096 0x7c4332820503cd) (w 0x93442d88f10022 0x460a4802504aa 0x1b9203cc3e100f1 0x75a065c1ab053a))) (q (q (w 0x4341eb86890066 0x1b8420386fb0196 0x32e13f869c8067 0x101c15781830dfa) (w 0x17c07a80330df6 0x37403c4033809a 0x47614e86fc819f 0x37407d85170069)) (q (w 0x1bea01ac3e10ce2 0x4207dc407023a 0x1b52008c4130812 0x33c338812d00f6) (w 0x3ec0088689082e 0x3d401984170d3a 0x312008c04d00be 0xe341ea88e112a2)))) (q (q (q (w 0xd9c4a640338006 0xf544008289018e 0x18f4470861f0b2a 0x2624370405f8dc2) (w 0x44203805e80f7 0x96401b868480bf 0x30437a40c58892 0x19a060c0c507a6)) (q (w 0x18f4060806788da 0xf54470808b00e6 0x4d40d040c18df6 0x294237849306c2) (w 0x30437040a58afa 0x44203805f00f6 0x1ee00886f080bf 0x5fc135824b017d))) (q (q (w 0x171c247865103ce 0x16c40b181650f0e 0x74402380450b5a 0x7416480230daa) (w 0x19d443f808f0992 0x762c183db00ee 0x37a011c59d00f5 0xda003c003000e)) (q (w 0x96422486890142 0x25f402588d2806f 0x10a2022c6d5026e 0x243c3872505c2) (w 0xae430e82ff0bca 0xdf426c887f026e 0x96434480a1008a 0x29201bc03707b6))))) (q (q (q (q (w 0xdc37e83db0006 0x17c01186fb080e 0x53c067402380f6 0xc02011c07b0046) (w 0x1ec011803787b6 0x11601986e08047 0x142450b885b0969 0x1e1c319895b091e)) (q (w 0x58c0b285ad0b56 0x11e025835d01e2 0x108402382c90da9 0x1bdc344869d0822) (w 0x23c264823b0006 0x60c37e80b507b6 0x1bc415784070df6 0x1bc41ed8301131a))) (q (q (w 0x8c0088407008a 0x11e0338072808b 0x17e37886e10c7a 0x1bc4481898d0df5) (w 0x1de48186fa80cf 0x8c022806700bd 0x7ba008c011080e 0x90c0948559007a)) (q (w 0x17ec2f985a50e7e 0x149c02584cb0632 0x1b1420a86ca8047 0x1614143403d8d82) (w 0x101c03980330d92 0xb1432240458022 0xa040dc82a30aa6 0x19e2c2869d00bf)))) (q (q (q (w 0x19a03dc2a3020d 0x1b2420386e1082e 0x17a022c011008a 0x1ec0d8405f8b0a) (w 0x1554288853509ce 0x1bc2033c5850aa6 0x8c37b4045808a 0x253417581210df6)) (q (w 0x11244a88003109e 0x22c03982cf0c7a 0x101c470861f12ea 0x101c019838d07aa) (w 0x1bc402280110d12 0x1bea011c3d50602 0x98c110407b82f2 0x8c03d86f0811f))) (q (q (w 0xa740c14023808a 0xa1c01940458d9a 0x17c082403380e6 0x1140198407034e) (w 0x4429e8751080e 0x1cc23882be8067 0x101c366803d0c7a 0xb8c22e86fc807b)) (q (w 0x11620380730c7a 0x21a202fc5870dc9 0x3842888877031e 0xc0e085710ae6) (w 0x15ba039c2a50afe 0x8d411c851104de 0x2941e1851e814b 0xc152807308e6)))))) (q (q (q (q (q (w 0x11402f80738afe 0x644181805e808b 0x44019803d008a 0x1cc10940338046) (w 0xcc36286f50346 0x1aa011c0110046 0x102019c17100ae 0x764409403d85a6)) (q (w 0x2124011404190c2 0x1b22011c0110d92 0x460088023002a 0x8e1c3838505dd) (w 0x116129826303cd 0x18c4240810b090d 0x16cc2da87250bd2 0x167c2c740578b5a))) (q (q (w 0x1c94318808f0a82 0x115c2d685b50f0e 0x12c07980f1089a 0xd3c022405f8a4e) (w 0x16d439f889f0c92 0x18dc46d86310c4e 0x11609c809d08b6 0x15041c282d10b1d)) (q (w 0x1d7c39283a1074a 0xcf422b858e80d7 0x150447284871116 0x1d7c3928631074a) (w 0x27629385ad0b6a 0xf616984a30079 0x2d6516875908f9 0x18a4279818d0ef1)))) (q (q (q (w 0x95412680ff0a06 0x100c41484810102 0x4f422d80250532 0x206045882c804b) (w 0x39a05fc5850425 0x1b22060c45b0272 0xf5437040bf817e 0x1bdc01286d4818b)) (q (w 0x1bc40018011018a 0x2fe05f86fd07b6 0x1f4c314826300d5 0x98c04d406b914a) (w 0x236c06088e904a6 0x4e4035837308b6 0x299c37d8527016a 0x1a2437b86c90016))) (q (q (w 0xf5400180110dc2 0xabc2c5821280d7 0x1bc405f83db00d6 0x65a035c6fd07b6) (w 0x40204dc17d02a6 0x3cc07883710b5e 0xe1c17a88de816b 0x18c41d088bb08fe)) (q (w 0x16c42da875f042e 0x17e407882d10b5a 0x233a01ec03d0096 0x18cc1d0842b0a0e) (w 0x16b42d583710ebe 0x17e4078803d061e 0x299c01ec1390096 0x1b8434486f70daa))))) (q (q (q (q (w 0x2fe001839d07aa 0xe82060c8470749 0x16ac3af86330d6a 0x17e4078830f0b5a) (w 0xe8401188ba818b 0x16b42d8875f042e 0x1bc2011c04b0182 0x1ac37e83db017e)) (q (w 0x15dc109406b8022 0xb92060c06b017f 0x1ac1ea80c10606 0xc0c2cd807c8183) (w 0x1a1436e80bf0de6 0xf5400883b50182 0x8a05fc06b07b6 0x11743e284ef018a))) (q (q (w 0x16b4091824b0bbe 0x284025857701e2 0x1b8437b81390047 0x1a24060c003073a) (w 0x1cc17240c587aa 0x31636a83d5018a 0x1bca011c0d90045 0x1cc03e80230b36)) (q (w 0x1a1436886dd0dde 0x1ac05f839d018a 0x441da83d507b6 0x1ae18080238006) (w 0x1f604589b311c1 0xba05fc5770211 0x24743648149016a 0x1f437e838d0096)))) (q (q (q (w 0xbc0a580be805f 0x1bda017c003073a 0x1f60508003007a 0x1b8403e80c10df9) (w 0xbe001839d005e 0x116022813900bd 0x3c402b80730d91 0x15e09c86fb0096)) (q (w 0x32418c821f113d 0x1e8438f894105d6 0x15c04583af059e 0x11437e814b0272) (w 0x1bec0258003073a 0xf437e4045871a 0x11437080a100ae 0xc1ce802f0dee))) (q (q (w 0x8c008806b0d12 0x1040fb402f8daa 0x166c364403d82aa 0x10d402386228083) (w 0xe34378864b01ae 0x11b42198046808b 0x1b2409f81ec808f 0x212414686fd0d3a)) (q (w 0xb1c023863d086e 0x4402286fb0de2 0x8e344802f0046 0x95c09f81231031) (w 0x10ec00e40458142 0x212436480450d3a 0xc37b86e10142 0x1ac01186f10096))))))) (q (q (q (q (q (q (w 0x10200ec011005e 0x7437d86e11092 0x8c01780110de2 0x1bc200ec6d50d12) (w 0x7600e84f7005e 0x8e1c687830195 0x1b2400180250ded 0x8c2c54025802a)) (q (w 0x1bc401286e110ce 0x5436486fd07c2 0x4c403c869c8047 0x1bec12c81ed025a) (w 0x1b2401180dd1206 0x7400a80110dfa 0x251436a801d006a 0x7618681208023))) (q (q (w 0x47a011c0d10a99 0x27dc199803b0972 0xbc40a4811508a2 0x52412b82a0804b) (w 0x169413084b6805f 0x48c30785090c6a 0x994211813b0a1a 0xee19f83830142)) (q (w 0x198c04782430f61 0x103c30d86190b4a 0x119c0dd83b9083e 0x2841c180d10a4e) (w 0xccc25c80f28083 0x186a022c37303ea 0x3340228405010a 0x114c17987170c56)))) (q (q (q (w 0x132c0fe82f1067e 0x872022c1490096 0x16ac3c387210872 0x28ba023c0ed0b5a) (w 0x2343b240578526 0x43a02fc143083a 0x564026406b8262 0x1a2436a804d8132)) (q (w 0x5413f86c880f3 0x114c026868880fb 0x1a22026c0110dd2 0x13634e804d0282) (w 0x19fc0a0845300f1 0x44374869d009a 0x1bf2026c6f10dfa 0x134378869d00fa))) (q (q (w 0x57401489be809b 0x2094071806d1082 0x78c10a87450192 0x21e411e80a51376) (w 0x246c22a8157054e 0x1ba400182a504ea 0x8a436440298aee 0x1a2443586e10052)) (q (w 0x402680030dee 0x1a7409980110dd2 0x219c37040298daa 0x402685770052) (w 0x637880110dd2 0x2062014c0110dd1 0x50404c804b053e 0x18a422f802480db))))) (q (q (q (q (w 0x17c14f80cd01a6 0x1b418186c900b2 0xc37b801110d6 0x1bec34481410132) (w 0x960008029009a 0x21ac364845500bd 0x9400a86f70df6 0x400180110052)) (q (w 0x637886d50d3a 0x1a32012c165007d 0x1b2a01fc6cd002a 0x1b92026c68b002a) (w 0x7419f823f04fe 0x1d9c069805680bf 0x5c01780390fea 0x17c01286fd08a6))) (q (q (w 0x1a2200bc01d04ae 0x5e00b802f8ce2 0x182c37083e70ca5 0xa5a00bc017067e) (w 0x50c340804d123a 0xc3419f80170282 0x255200bc0290002 0xbc04c829f0b5a)) (q (w 0x1a7400b80290002 0x20c36440018de2 0x162410940178df6 0xe61f18300805f) (w 0x1b34026c57d0425 0xbc01c86c102da 0xbe014801704ca 0x108c09185ad0045)))) (q (q (q (w 0x8e13280990dbe 0x8c023c0d1008d 0x99404c80030096 0x4bc3674023803e) (w 0x8e00b801f0046 0x1afc363804b008d 0x994001802f0046 0x404c8029002e)) (q (w 0x1b2400a8688802f 0x1b8200bc0170047 0xb5a014c1d30072 0x24ec2d885f1042e) (w 0x12c012803b01e2 0x1640698029073a 0x1bdc37486d510d6 0xc0088099027e))) (q (q (w 0x9600b82570002 0x95c23c806b13b1 0x94374868900ee 0x5e0008011002e) (w 0x5c00084f90df5 0x7600e8016804b 0x1bf2014c57d0a45 0x1ba4014826500d6)) (q (w 0x4400b8025003a 0x19a000c69d0002 0x1bec37082810882 0x1ba419f80010d92) (w 0x144c2b040178022 0xf9c16e83310aae 0x9616f80bc803b 0x2ec0ce402987ce)))))) (q (q (q (q (q (w 0x18642968012805f 0x3c42083bd03ea 0x128419f810d08a6 0x84a007c1490daa) (w 0x1b8411f800f0f92 0x8fc43580d1067e 0xcfc37080030dee 0x1ba400b86f10002)) (q (w 0xa436a400f8022 0xc37b810d008a 0xcfc37086fb0882 0x21ac39a86d48027) (w 0x3ac04583b307ce 0x2b403a824b0892 0x1bdc00986fd0f92 0x1b8437d84410006))) (q (q (w 0x443748001067e 0x3c37880170292 0x3e00886e901a2 0x27d43c180b7005d) (w 0x1b84220800f0d12 0x1ba419f80010df6 0x2754212400f8022 0x10ec1fe82890232)) (q (w 0xea411683e30b06 0xcfc00786e10df6 0x3e00080110dd2 0x4e02e80530011) (w 0xcb418582fb085d 0xb740578013003a 0x4e1f382010006 0x604037878b0465)))) (q (q (q (w 0xa3c0ed803304da 0x198c477870d09de 0x1fc30c815103f6 0x34442083bd06de) (w 0x1b2422a83030dfa 0x115437440178272 0x454016801d8022 0x1b5400b82590292)) (q (w 0x1bdc007800110d6 0x1bc400886e90006 0x14f400080110026 0x270436a4013801e) (w 0x4437480030dee 0x18240408628802f 0x94203843f0902 0x52400e83e70a7a))) (q (q (w 0x5c186812104b2 0x3c00080130de2 0x61c20382368027 0x1bdc435813d08aa) (w 0x8c12c86e90006 0x2dc00886f1001e 0xe6c00989f50d12 0x4c34486710002)) (q (w 0x1b2200bc0390027 0x25dc38b401d803e 0x6408b80d107e6 0x6621b83e30afa) (w 0x6400fc0050df9 0x1a2200cc2af0096 0x5c1ce801900aa 0x3c43586d5003a))))) (q (q (q (q (w 0xc37b80010026 0x1a2200bc0110dd2 0x80402a89a3003e 0x94186812107c6) (w 0xf8c21b86e9002e 0x3c00080110026 0x8c05082228027 0x1ba400186f70242)) (q (w 0x1bc403d86e10022 0x5e009800f0a7a 0x5c40b5879d03c9 0xb3c27080db095e) (w 0xdfc39285cd044e 0x1bdc435814d0dfa 0x1ba4370807b0006 0x5c04382590022))) (q (q (w 0x4c007853d0de2 0x22c25d80fc8033 0x641f78061024e 0x1ba4370838300f6) (w 0x1bc400b80870022 0x66009800f0a7a 0x163c30684510391 0x89c13c82d902c6)) (q (w 0x1d7c39285790c2a 0x29c04a82590706 0x18a4013401f824e 0x1bdc36a801f0bca) (w 0x1ba4370807b0006 0x14f437882590022 0x5c00c8013001e 0x1bc400b80870ce2)))) (q (q (q (w 0x5e009800f0a7a 0x1bdc02085890079 0x1bf200cc6c90006 0x1436480190036) (w 0x4437480130dc2 0x16000800f002e 0x5c002804d0df9 0x148c13d86d48033)) (q (w 0x1437e857d0032 0x1bdc00986e1002e 0x1600886e90006 0x36011800d0da9) (w 0x16c004879d0151 0x340a783ed00a2 0x4c37080050d12 0x400780110dd2))) (q (q (w 0x143448909002e 0x112c0c54001802e 0x23740ba85ce800b 0x360a1845f04d2) (w 0x3600680f704b5 0x3e00083e90145 0x32008c0070165 0x4ac04d826908be)) (q (w 0x1cfc2e385e90c62 0x16c42d985b50c66 0xaea006c4cb0b56 0x4e000820902ee) (w 0x3e412781850161 0x36c0b781b7048a 0x270437b40178002 0x292412082e88033))))))))) (q (q (q (q (q (q (w 0x7a4254401b8002 0x1240f08320803f 0x42012c185033e 0x5c3748001036e) (w 0x1aa400081b70186 0x1b5400c8688804f 0x24fc01380170006 0xf540084019801e)) (q (w 0x1bf2008c001036e 0x21ac025855b087a 0x1a2437b86d50de2 0x24fc00c800f0006) (w 0x6dc06180170022 0x1bc2007c001004e 0x3e00c800f003a 0x22c05c80ab0041))) (q (q (w 0x71400f40118002 0x40b781a50386 0x2741338146802f 0x660a084170b5a) (w 0x7600081c70359 0x14c194821103d5 0x6c200fc00102de 0x69400b804903be)) (q (w 0x40b7801d003e 0x7600081b2802f 0x73200fc001036d 0x40e740218002) (w 0xa600081d4804f 0x832016c00103b9 0x40d4402f8002 0xe6000820e8067)))) (q (q (q (w 0x35201dc0010449 0x4117403d8002 0x11600081668083 0x902023c00104e1) (w 0x412340498002 0x1460008230809b 0x9f2029c0010431 0x404940558002)) (q (w 0x166000821080af 0x6ba02dc00102dd 0x4018405d8002 0x17e00082fc8063) (w 0x912030c00102e5 0x407c40678002 0x1b600082ba80d7 0x6d2037c0010395))) (q (q (w 0x40a240758002 0x3c1f883008003 0x1e600786e080ef 0xcfc3748a070d11) (w 0x1bec014818100f2 0x1c4a03ec067003e 0x1bcc34f87f30532 0x1f240c080290042)) (q (w 0x36c28e824f0c16 0x19c02d801f006e 0xcfc374807900fa 0x184004402180f2) (w 0x94344805b007a 0xa6033805b01b6 0x49408180890b45 0x167c1b8811107f6))))) (q (q (q (q (w 0x1b542de804f11ca 0x1a740c985ad0c52 0x16403d8147128a 0x19c125800f0de2) (w 0x14f4018806b0116 0x1bc01080790052 0x6fc2c74037806e 0x1a742a381130682)) (q (w 0x5c22881ff0cae 0x1dc0de86290f22 0x18c002830101b6 0x1bc4374807b028e) (w 0x22c033824b001e 0x39429e803100d6 0xdc01080790052 0x1bf402c825e800b))) (q (q (w 0x36c4e480250dd2 0x8403c8037000a 0x1ac045806700b6 0x19c03a86c8800b) (w 0x213c0264005800a 0xf7200bc01f005a 0x8600f803d13a2 0x79c04b88a11139)) (q (w 0x2440228666804b 0x17e417385c7013e 0x227416885ad0b62 0x170c002804b004a) (w 0xd8c038402583ce 0x57c19a83390406 0x82c3ff83cd0056 0x14c004819b00a2)))) (q (q (q (w 0x1041f0800100be 0x5c01e83a70f3a 0xc00f80470d12 0x23f2000c005000e) (w 0x434480350b16 0xa6c0194001855e 0x16ac00681f30e7e 0x3c4231897d093e)) (q (w 0x22c02580650dfa 0x1bc400b86d5008e 0xabc00186f70df6 0x403c89450062) (w 0xadc36a4009800a 0x1e400280090de2 0x66a000c001128a 0x1e7402f80210916))) (q (q (w 0x26001801f007a 0x25c20f80250ba1 0xa64034825d04a2 0x16ac39f8277073a) (w 0x1e4018804b01e2 0x2434489450daa 0x1c1ed873d0a42 0xabc00b808b000a)) (q (w 0x13dc37e80030dee 0x6000859d0df6 0x13412580c91249 0x1054474808b003a) (w 0x1154370833f0706 0xabc00f800f0de2 0x1e00086e90062 0x7434382f70021)))))) (q (q (q (q (w 0x7c417882ed0ebe 0x197c125825d04a2 0x2254087877302d2 0x140188003003e) (w 0x1a6436a833f0706 0x1b8400086e9000e 0x24243444009801e 0xec2003c0070012)) (q (w 0x21ac36a83bb0236 0x1402186f10d32 0x1ba41c1800701a2 0xc37b80790002) (w 0x236a003c6c90003 0x6434e40098312 0x4e401d86fb01d2 0x7e403680130096))) (q (q (w 0x1ba400580230de2 0x1400f800f0dc2 0x17406480150002 0x4e4004400b800e) (w 0x212437440098a7a 0x1bf2005c0070016 0x1c00286e900e6 0x24378400b8016)) (q (w 0x15c12580010046 0x12401c8401005e 0x5400d86fb00ba 0x3c00583b5000e) (w 0x16cc07780228013 0x56c32681950b92 0x16241ce8525025a 0x9c0b080090d32)))) (q (q (q (w 0x32400a80010802 0x8cc0c7817b00ba 0xe40028003003e 0x2c1da80070092) (w 0x5400782848013 0x3600583b5000e 0x1ebc2c6821b007d 0x400681a30afe)) (q (w 0x24007800b000e 0x12244a386fc8003 0x444185890a4a 0xe4119818f0012) (w 0x14003804900aa 0x1f0006 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h56 h58 h59 h64 h91 h92 h114 h120 h122 h123 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2614024 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1225,(R u101 Z2313 101),Z3666⟩,⟨(R u65 Z441 65),Z1542,(R (R Z2458 u44 44) u64 64),Z3929⟩,⟨(R Z617 u92 92),Z1801,(R u57 Z2923 57),(R Z617 u92 92)⟩,⟨(R u91 Z967 91),Z2064,Z3300,(R u91 Z967 91)⟩⟩,⟨⟨Z88,(R (R Z1314 u28 28) u58 58),Z2347,Z3746⟩,⟨Z475,Z1583,(R u114 Z2580 114),Z3960⟩,⟨Z723,Z1848,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z723⟩,⟨(R Z1039 u92 92),(R (R Z2140 u44 44) u58 58),Z3333,(R Z1039 u92 92)⟩⟩,⟨⟨Z156,(R u85 Z1475 85),Z2374,Z3817⟩,⟨Z503,Z1647,Z2639,Z4068⟩,⟨Z790,(R u37 Z1908 37),(R (R Z3179 u58 58) u64 64),Z790⟩,⟨(R u85 Z1103 85),Z2200,Z3467,(R u85 Z1103 85)⟩⟩,⟨⟨Z187,Z1517,(R u15 Z2398 15),Z3883⟩,⟨(R u91 Z558 91),(R u114 Z1754 114),Z2753,(R (R Z4120 u56 56) u120 120)⟩,⟨Z883,(R u101 Z1985 101),(R Z3237 u59 59),Z883⟩,⟨(R u85 Z1157 85),(R u124 Z2259 124),Z3613,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1242 57),Z2330,Z3708⟩,⟨(R u65 Z450 65),Z1546,Z2468,(R (R Z3936 u56 56) u120 120)⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1814 u97 97),(R u57 Z2927 57),(R (R Z665 u69 69) u79 79)⟩,⟨(R u91 Z979 91),(R u57 Z2076 57),(R u124 Z3309 124),(R u91 Z979 91)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1338 u92 92) u122 122),Z2358,Z3759⟩,⟨Z486,(R u91 Z1592 91),(R (R u114 Z2589 114) u122 122),Z4024⟩,⟨(R u15 Z748 15),Z1859,(R u57 Z3111 57),(R u15 Z748 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2152,Z3378,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z160,(R u85 Z1488 85),Z2382,Z3854⟩,⟨Z512,Z1656,Z2647,(R (R Z4075 u56 56) u120 120)⟩,⟨Z796,(R u101 Z1933 101),Z3186,Z796⟩,⟨(R u85 Z1108 85),(R Z2219 u123 123),Z3514,(R u85 Z1108 85)⟩⟩,⟨⟨Z284,Z1525,Z2409,Z3896⟩,⟨(R Z587 u44 44),(R Z1760 u97 97),(R u114 Z2798 114),(R (R Z4129 u56 56) u120 120)⟩,⟨Z920,(R u101 Z1996 101),Z3251,Z920⟩,⟨(R u85 Z1168 85),(R u124 Z2265 124),Z3618,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨Z61,(R u121 Z1271 121),Z2336,Z3716⟩,⟨Z463,(R u15 Z1556 15),Z2480,Z3944⟩,⟨Z694,Z1822,(R u121 Z2941 121),Z694⟩,⟨Z989,(R u121 Z2100 121),Z3321,Z989⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1381 91),Z2365,Z3764⟩,⟨Z495,Z1609,Z2594,Z4033⟩,⟨(R u15 Z780 15),Z1870,(R u121 Z3132 121),(R u15 Z780 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2168 u122 122),Z3436,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z176,Z1504,Z2387,Z3874⟩,⟨(R u15 Z519 15),Z1723,(R u114 Z2677 114),Z4105⟩,⟨Z817,(R u101 Z1939 101),(R Z3206 u122 122),Z817⟩,⟨Z1129,Z2250,Z3524,Z1129⟩⟩,⟨⟨Z333,Z1532,Z2420,Z3908⟩,⟨(R (R Z591 u28 28) u44 44),Z1773,Z2823,(R (R Z4137 u56 56) u120 120)⟩,⟨(R u114 Z925 114),Z2016,(R Z3260 u123 123),(R u114 Z925 114)⟩,⟨Z1187,Z2271,Z3641,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1288,Z2343,Z3722⟩,⟨Z471,(R u15 Z1563 15),Z2486,Z3951⟩,⟨Z709,(R Z1842 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),Z709⟩,⟨(R Z1015 u28 28),(R Z2112 u97 97),Z3327,(R Z1015 u28 28)⟩⟩,⟨⟨Z149,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2369,Z3789⟩,⟨Z499,(R (R Z1632 u28 28) u64 64),(R Z2619 u59 59),Z4041⟩,⟨(R u15 Z784 15),(R u101 Z1895 101),(R u121 Z3144 121),(R u15 Z784 15)⟩,⟨(R u21 Z1080 21),(R (R Z2193 u44 44) u59 59),Z3446,(R u21 Z1080 21)⟩⟩,⟨⟨Z181,Z1513,(R u15 Z2391 15),Z3879⟩,⟨(R u91 Z541 91),Z1749,(R u124 (R u114 Z2687 114) 124),Z4113⟩,⟨Z822,(R u37 Z1961 37),(R (R Z3232 u59 59) u64 64),Z822⟩,⟨(R u21 Z1133 21),Z2254,Z3566,(R u21 Z1133 21)⟩⟩,⟨⟨Z405,Z1538,Z2435,Z3922⟩,⟨(R Z612 u92 92),Z1797,Z2850,Z4153⟩,⟨(R Z930 u81 81),Z2048,Z3293,(R Z930 u81 81)⟩,⟨Z1216,(R u37 Z2287 37),Z3656,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1230 u120 120),(R u101 Z2320 101),Z3668⟩,⟨(R u65 Z443 65),Z1543,(R Z2459 u64 64),Z3930⟩,⟨(R u15 Z619 15),Z1808,(R u57 Z2924 57),(R u15 Z619 15)⟩,⟨Z969,(R u57 Z2067 57),(R u124 Z3302 124),Z969⟩⟩,⟨⟨(R u1 Z92 1),Z1331,Z2348,Z3747⟩,⟨Z476,(R u91 Z1584 91),(R u114 Z2583 114),Z4017⟩,⟨(R u15 Z730 15),Z1849,(R u124 (R (R Z3103 u92 92) u123 123) 124),(R u15 Z730 15)⟩,⟨(R Z1040 u92 92),(R (R Z2141 u44 44) u58 58),Z3337,(R Z1040 u92 92)⟩⟩,⟨⟨Z157,(R u85 Z1478 85),Z2375,Z3823⟩,⟨Z505,(R Z1653 u92 92),(R Z2641 u123 123),Z4069⟩,⟨Z793,(R u37 Z1910 37),(R (R Z3180 u58 58) u64 64),Z793⟩,⟨(R u85 Z1104 85),Z2203,Z3491,(R u85 Z1104 85)⟩⟩,⟨⟨Z189,Z1518,Z2399,Z3885⟩,⟨(R Z560 u79 79),(R u114 Z1755 114),(R (R (R Z2776 u50 50) u53 53) u56 56),Z4122⟩,⟨Z894,(R u101 Z1986 101),Z3241,Z894⟩,⟨(R u85 Z1159 85),(R u124 Z2261 124),Z3614,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),Z2332,Z3710⟩,⟨Z459,Z1547,Z2471,Z3938⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1817 u97 97),(R u57 Z2928 57),(R (R Z670 u69 69) u79 79)⟩,⟨(R u91 Z980 91),(R u57 Z2080 57),(R Z3314 u120 120),(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),Z2359,Z3760⟩,⟨Z488,(R u91 Z1597 91),(R (R u114 Z2591 114) u122 122),Z4025⟩,⟨(R u15 Z749 15),Z1867,(R u57 Z3112 57),(R u15 Z749 15)⟩,⟨(R u85 Z1060 85),(R Z2164 u122 122),Z3432,(R u85 Z1060 85)⟩⟩,⟨⟨Z161,Z1500,Z2383,Z3861⟩,⟨(R u15 Z513 15),(R Z1657 u92 92),Z2657,Z4077⟩,⟨Z797,(R u101 Z1934 101),Z3198,Z797⟩,⟨(R u85 Z1109 85),(R Z2220 u123 123),Z3517,(R u85 Z1109 85)⟩⟩,⟨⟨Z287,Z1527,Z2411,Z3900⟩,⟨(R (R Z588 u28 28) u44 44),Z1765,Z2799,Z4131⟩,⟨(R u114 Z922 114),(R u101 Z1998 101),Z3252,(R u114 Z922 114)⟩,⟨(R u85 Z1170 85),(R u124 Z2266 124),Z3619,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 (R u91 Z1274 91) 121),Z2340,Z3718⟩,⟨Z465,Z1557,Z2482,Z3946⟩,⟨Z697,Z1830,(R u121 Z2942 121),Z697⟩,⟨(R Z1010 u28 28),(R u121 Z2102 121),Z3322,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2366,Z3784⟩,⟨Z496,(R (R Z1629 u28 28) u64 64),(R Z2615 u59 59),Z4035⟩,⟨(R u15 Z781 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3137 121),(R u15 Z781 15)⟩,⟨Z1076,(R Z2169 u122 122),Z3437,Z1076⟩⟩,⟨⟨Z177,Z1507,Z2388,Z3875⟩,⟨Z521,Z1727,(R u124 Z2681 124),Z4107⟩,⟨Z818,(R u101 Z1941 101),(R Z3207 u122 122),Z818⟩,⟨(R u21 Z1130 21),Z2251,Z3525,(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1533,Z2425,Z3909⟩,⟨Z598,Z1774,Z2824,Z4139⟩,⟨(R u114 Z927 114),Z2022,(R Z3262 u123 123),(R u114 Z927 114)⟩,⟨Z1193,Z2276,Z3652,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1310 u28 28) u58 58),Z2344,Z3724⟩,⟨Z472,(R u15 Z1569 15),Z2487,Z3952⟩,⟨Z719,(R Z1843 u44 44),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z719⟩,⟨Z1025,Z2117,Z3328,Z1025⟩⟩,⟨⟨Z150,(R (R u91 Z1393 91) u123 123),Z2371,Z3792⟩,⟨Z500,Z1634,Z2627,(R (R Z4046 u56 56) u120 120)⟩,⟨(R u15 Z786 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3155 u117 117),(R u15 Z786 15)⟩,⟨(R u21 Z1083 21),(R (R Z2194 u44 44) u59 59),Z3449,(R u21 Z1083 21)⟩⟩,⟨⟨Z182,Z1514,(R u15 Z2392 15),Z3880⟩,⟨(R u91 Z546 91),(R u114 Z1750 114),(R u124 (R u114 Z2688 114) 124),Z4114⟩,⟨Z823,(R u37 Z1962 37),(R (R Z3233 u59 59) u64 64),Z823⟩,⟨(R u21 Z1144 21),(R u124 Z2255 124),Z3569,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z417 1),Z1539,Z2444,Z3923⟩,⟨(R Z614 u92 92),Z1798,Z2851,(R (R Z4163 u56 56) u120 120)⟩,⟨Z936,Z2052,Z3294,Z936⟩,⟨Z1219,(R u37 Z2291 37),Z3660,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1231 u120 120),Z2325,Z3670⟩,⟨(R u65 Z447 65),Z1544,(R (R Z2460 u44 44) u64 64),Z3931⟩,⟨(R Z643 u5 5),Z1811,(R u57 Z2925 57),(R Z643 u5 5)⟩,⟨(R u91 Z970 91),(R u57 Z2070 57),(R u124 Z3303 124),(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1336 u92 92) u122 122),Z2353,Z3756⟩,⟨Z478,(R u91 Z1586 91),(R u114 Z2586 114),Z4019⟩,⟨(R u15 Z737 15),Z1853,Z3105,(R u15 Z737 15)⟩,⟨(R Z1041 u92 92),(R (R Z2143 u44 44) u58 58),Z3339,(R Z1041 u92 92)⟩⟩,⟨⟨Z158,(R u85 Z1481 85),Z2376,Z3825⟩,⟨Z506,(R Z1654 u92 92),(R Z2642 u123 123),Z4070⟩,⟨Z794,(R u37 Z1911 37),(R (R Z3181 u58 58) u64 64),Z794⟩,⟨(R u85 Z1106 85),Z2205,Z3510,(R u85 Z1106 85)⟩⟩,⟨⟨Z191,Z1519,(R u15 Z2400 15),Z3886⟩,⟨Z565,(R u114 Z1757 114),(R u114 Z2796 114),Z4123⟩,⟨Z897,(R u101 Z1987 101),Z3246,Z897⟩,⟨(R u85 Z1166 85),Z2262,Z3615,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 (R u91 Z1265 91) 121),Z2333,Z3713⟩,⟨Z460,Z1550,Z2473,Z3939⟩,⟨Z671,Z1818,(R u121 Z2939 121),Z671⟩,⟨(R u91 Z982 91),(R u121 Z2093 121),Z3317,(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1340 u92 92) u122 122),Z2361,Z3762⟩,⟨Z491,(R Z1603 u79 79),(R (R u114 Z2592 114) u122 122),Z4027⟩,⟨Z777,Z1868,(R u57 Z3117 57),Z777⟩,⟨(R u85 Z1062 85),(R Z2166 u122 122),Z3433,(R u85 Z1062 85)⟩⟩,⟨⟨Z172,Z1501,Z2385,Z3866⟩,⟨Z516,(R Z1658 u92 92),(R u124 (R u114 Z2675 114) 124),Z4078⟩,⟨Z815,(R u101 Z1937 101),Z3199,Z815⟩,⟨(R u85 Z1111 85),(R Z2221 u123 123),Z3521,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1529,Z2413,Z3903⟩,⟨(R (R Z589 u28 28) u44 44),Z1770,(R (R Z2803 u117 117) u120 120),Z4132⟩,⟨Z923,(R u101 Z2000 101),(R Z3258 u123 123),Z923⟩,⟨(R u85 Z1171 85),(R u124 Z2268 124),Z3620,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 (R u91 Z1277 91) 121),Z2341,Z3719⟩,⟨Z469,(R u15 Z1561 15),Z2483,Z3949⟩,⟨Z698,Z1831,(R u121 Z2943 121),Z698⟩,⟨(R Z1013 u28 28),(R u121 Z2106 121),Z3323,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u91 Z1390 91) u92 92) u123 123),Z2367,Z3786⟩,⟨Z497,(R Z1630 u64 64),(R Z2616 u59 59),Z4038⟩,⟨(R u15 Z782 15),(R u101 Z1889 101),(R u121 Z3138 121),(R u15 Z782 15)⟩,⟨(R u21 Z1077 21),Z2170,Z3439,(R u21 Z1077 21)⟩⟩,⟨⟨Z178,Z1511,(R u15 Z2389 15),Z3876⟩,⟨(R u15 Z525 15),(R (R Z1735 u33 33) u50 50),(R u124 Z2682 124),(R (R Z4110 u56 56) u120 120)⟩,⟨Z819,(R u37 Z1959 37),(R Z3210 u122 122),Z819⟩,⟨(R u21 Z1131 21),(R u124 Z2252 124),Z3563,(R u21 Z1131 21)⟩⟩,⟨⟨Z402,Z1536,(R Z2430 u79 79),(R (R Z3914 u56 56) u120 120)⟩,⟨Z604,Z1775,(R (R Z2829 u53 53) u56 56),Z4140⟩,⟨(R u114 Z928 114),Z2029,(R Z3263 u123 123),(R u114 Z928 114)⟩,⟨Z1199,(R u37 Z2278 37),Z3653,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1311 u28 28) u58 58),Z2345,Z3742⟩,⟨Z473,(R u15 Z1573 15),(R u121 (R u114 Z2516 114) 121),(R (R Z3957 u56 56) u120 120)⟩,⟨Z720,(R Z1844 u44 44),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z720⟩,⟨(R Z1036 u92 92),Z2135,Z3329,(R Z1036 u92 92)⟩⟩,⟨⟨Z151,Z1447,Z2372,Z3810⟩,⟨Z501,Z1641,Z2630,Z4049⟩,⟨(R u15 Z787 15),(R u37 Z1906 37),Z3158,(R u15 Z787 15)⟩,⟨(R u21 Z1085 21),(R (R Z2195 u44 44) u59 59),Z3458,(R u21 Z1085 21)⟩⟩,⟨⟨Z183,Z1515,Z2394,Z3881⟩,⟨(R u91 Z548 91),(R u114 Z1752 114),(R u114 Z2689 114),Z4115⟩,⟨(R Z825 u79 79),(R u37 Z1969 37),(R (R Z3234 u59 59) u64 64),(R Z825 u79 79)⟩,⟨(R u21 Z1145 21),Z2256,Z3570,(R u21 Z1145 21)⟩⟩,⟨⟨(R u65 Z434 65),Z1540,(R (R Z2456 u44 44) u64 64),Z3925⟩,⟨(R Z615 u92 92),Z1799,(R (R Z2855 u117 117) u120 120),(R (R Z4164 u56 56) u120 120)⟩,⟨Z943,Z2055,(R u124 Z3296 124),Z943⟩,⟨Z1220,(R u101 Z2304 101),Z3661,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,Z2329,Z3707⟩,⟨(R u65 Z449 65),Z1545,(R (R Z2461 u44 44) u64 64),Z3933⟩,⟨Z663,(R Z1813 u97 97),(R u57 Z2926 57),Z663⟩,⟨(R u91 Z971 91),(R u57 Z2074 57),Z3306,(R u91 Z971 91)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1337 u92 92) u122 122),Z2354,Z3758⟩,⟨Z479,Z1588,(R (R u114 Z2588 114) u122 122),Z4022⟩,⟨(R u15 Z747 15),Z1854,(R u57 Z3106 57),(R u15 Z747 15)⟩,⟨(R u21 Z1044 21),Z2145,Z3341,(R u21 Z1044 21)⟩⟩,⟨⟨Z159,(R u85 Z1482 85),Z2377,Z3830⟩,⟨Z507,(R Z1655 u92 92),(R Z2644 u123 123),Z4072⟩,⟨Z795,(R u101 Z1932 101),(R (R Z3184 u58 58) u64 64),Z795⟩,⟨(R u85 Z1107 85),(R Z2217 u123 123),Z3512,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z271 u5 5),Z1520,(R u15 Z2401 15),Z3895⟩,⟨Z567,(R u114 Z1758 114),(R u114 Z2797 114),Z4124⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1995 101),Z3247,(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1167 85),(R u124 Z2263 124),Z3616,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1268 121),Z2335,Z3715⟩,⟨Z462,Z1553,Z2474,Z3943⟩,⟨Z678,Z1819,(R u121 Z2940 121),Z678⟩,⟨(R Z985 u81 81),(R u121 Z2096 121),Z3318,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1378 91),Z2362,Z3763⟩,⟨Z492,Z1606,(R (R u114 Z2593 114) u122 122),(R (R Z4030 u56 56) u120 120)⟩,⟨(R u15 Z778 15),Z1869,(R u57 Z3118 57),(R u15 Z778 15)⟩,⟨(R u85 Z1066 85),(R Z2167 u122 122),Z3434,(R u85 Z1066 85)⟩⟩,⟨⟨Z175,Z1503,(R u15 Z2386 15),Z3873⟩,⟨(R u15 Z517 15),Z1712,(R u114 Z2676 114),Z4103⟩,⟨Z816,(R u101 Z1938 101),(R Z3205 u122 122),Z816⟩,⟨(R u85 Z1112 85),(R Z2222 u123 123),Z3522,(R u85 Z1112 85)⟩⟩,⟨⟨Z332,Z1530,Z2414,Z3906⟩,⟨(R (R Z590 u28 28) u44 44),Z1771,Z2806,Z4134⟩,⟨(R u114 Z924 114),Z2011,(R Z3259 u123 123),(R u114 Z924 114)⟩,⟨Z1180,(R u124 Z2269 124),Z3632,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1280 121),Z2342,Z3721⟩,⟨Z470,Z1562,Z2484,Z3950⟩,⟨Z700,(R Z1839 u44 44),(R u121 Z2944 121),Z700⟩,⟨(R Z1014 u28 28),(R u121 Z2109 121),Z3325,(R Z1014 u28 28)⟩⟩,⟨⟨Z141,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2368,Z3787⟩,⟨Z498,(R (R Z1631 u28 28) u64 64),(R Z2618 u59 59),Z4040⟩,⟨(R u15 Z783 15),(R u101 Z1891 101),(R u121 Z3143 121),(R u15 Z783 15)⟩,⟨(R u21 Z1078 21),(R (R Z2191 u44 44) u59 59),Z3445,(R u21 Z1078 21)⟩⟩,⟨⟨Z179,Z1512,Z2390,Z3878⟩,⟨(R u15 Z530 15),(R (R Z1737 u33 33) u50 50),Z2683,Z4112⟩,⟨Z820,(R u37 Z1960 37),Z3211,Z820⟩,⟨(R u21 Z1132 21),Z2253,Z3564,(R u21 Z1132 21)⟩⟩,⟨⟨Z404,Z1537,(R Z2432 u79 79),Z3918⟩,⟨Z606,Z1782,Z2849,(R (R Z4150 u56 56) u120 120)⟩,⟨(R u114 Z929 114),Z2046,(R u124 Z3291 124),(R u114 Z929 114)⟩,⟨Z1213,(R u37 Z2285 37),Z3654,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1312 u28 28) u58 58),Z2346,Z3745⟩,⟨Z474,(R u91 Z1580 91),(R u114 Z2579 114),Z3959⟩,⟨Z722,Z1846,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z722⟩,⟨(R Z1037 u92 92),(R (R Z2138 u44 44) u58 58),Z3331,(R Z1037 u92 92)⟩⟩,⟨⟨Z155,(R u21 Z1449 21),Z2373,Z3813⟩,⟨Z502,Z1642,Z2636,Z4067⟩,⟨Z789,(R u37 Z1907 37),Z3166,Z789⟩,⟨(R u21 Z1086 21),Z2198,Z3460,(R u21 Z1086 21)⟩⟩,⟨⟨Z184,Z1516,(R u15 Z2395 15),Z3882⟩,⟨(R u91 Z554 91),Z1753,(R u124 Z2693 124),Z4117⟩,⟨(R Z827 u79 79),(R u37 Z1972 37),(R (R Z3236 u59 59) u64 64),(R Z827 u79 79)⟩,⟨(R u85 Z1156 85),(R u124 Z2257 124),Z3602,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1541,(R Z2457 u44 44),Z3928⟩,⟨(R Z616 u92 92),Z1800,(R (R Z2856 u117 117) u120 120),Z4167⟩,⟨Z946,(R Z2058 u120 120),(R u124 Z3297 124),Z946⟩,⟨Z1222,(R u101 Z2310 101),Z3665,Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

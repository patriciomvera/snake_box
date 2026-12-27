import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2742721 : Store4 := (node (node (node (node (node (lf 57349) (lf 483373) (lf 123709085556937) (lf 68726725247036)) (node (lf 110510650499205) (lf 33538661720085) (lf 8389402717) (lf 3162411)) (node (lf 10268893331) (lf 12819325111) (lf 130307497435301) (lf 126453501706256)) (node (lf 29140078370853) (lf 1794253) (lf 69826438291535) (lf 136354475212896))) (node (node (lf 9463472261) (lf 15906250925) (lf 14832836757) (lf 1153061708313116862)) (node (lf 11745239183) (lf 30239992635415) (lf 69825364451415) (lf 3350935)) (node (lf 144128933447761928) (lf 13490495621) (lf 128108608659657) (lf 100066832859176)) (node (lf 125906229502117) (lf 15906480325) (lf 62129856946257) (lf 139654889193596))) (node (node (lf 2617434119) (lf 4058562945784431820814) (lf 999917878962077846) (lf 3187075)) (node (lf 5570207763) (lf 1116994424628740264) (lf 17114587343) (lf 3178833)) (node (lf 7969822190145161560200) (lf 12027736550504854511622) (lf 9150666052579048063144) (lf 123157516910646)) (node (lf 96218610196615) (lf 14966989007) (lf 1007715) (lf 96218610196615))) (node (node (lf 40133852209157) (lf 97318524493969) (lf 1794139) (lf 3162391)) (node (lf 12147925139) (lf 68723570860085) (lf 8302034753247350751392) (lf 3342701)) (node (lf 414364153214615564) (lf 44535120437257) (lf 139104396091621) (lf 117661166649416)) (node (lf 26391030841352) (lf 62128917192781) (lf 1761463) (lf 26391030841352)))) (node (node (node (lf 1106053) (lf 1532079) (lf 123709085556881) (lf 140754468831420)) (node (lf 92919001391241) (lf 32988905898004) (lf 16980353243) (lf 3309867)) (node (lf 12282175639) (lf 140200551833775) (lf 129757741613220) (lf 92369177608216)) (node (lf 55528088969221) (lf 5436448837) (lf 13503584176538181550126) (lf 136354743648356))) (node (node (lf 10000375941) (lf 12684992653) (lf 14497120404) (lf 141304358969569)) (node (lf 13892968591) (lf 30239925518358) (lf 12913288357382577635406) (lf 3293509)) (node (lf 17593863929864) (lf 1026932878649892996) (lf 132506789404841) (lf 126455112319016)) (node (lf 1368103) (lf 15906480269) (lf 62129789829200) (lf 1368103))) (node (node (lf 11208302727) (lf 11745419407) (lf 123709622509769) (lf 3260675)) (node (lf 10403094675) (lf 4228358203) (lf 53332689952801) (lf 3162451)) (node (lf 119859250946194) (lf 118210990497927) (lf 1941613) (lf 136351656640566)) (node (lf 127004935774343) (lf 16040714439) (lf 811059) (lf 127004935774343))) (node (node (lf 40134926016521) (lf 132503030833321) (lf 8255168603) (lf 3326231)) (node (lf 12147925125) (lf 8389107765) (lf 9445746396616225063072) (lf 3260783)) (node (lf 999903581619568790) (lf 43985364615176) (lf 139104396091565) (lf 136352864600136)) (node (lf 97318121808009) (lf 53331750363153) (lf 1153058409375531192) (lf 97318121808009)))) (node (node (node (lf 1089541) (lf 4094042157) (lf 132506252353681) (lf 2089087)) (node (lf 1155085) (lf 103915996881045) (lf 16980353229) (lf 3326257)) (node (lf 12282159251) (lf 1613893) (lf 56631493189671) (lf 117657945423896)) (node (lf 10773132750418941878276) (lf 7315497029) (lf 140203907735727) (lf 136354877866086))) (node (node (lf 13221666949) (lf 3288719399) (lf 52232641470535) (lf 141304224686305)) (node (lf 6493974569610265067656) (lf 101717107974297) (lf 123710025162959) (lf 3293511)) (node (lf 101715631349909) (lf 43435608825863) (lf 132506789388457) (lf 100067638165556)) (node (lf 56628540153895) (lf 7449747535) (lf 141303419363565) (lf 56628540153895))) (node (node (lf 13356032135) (lf 26941189333009) (lf 15101272217) (lf 3350935)) (node (lf 3556941843) (lf 8254906427) (lf 53332622934048) (lf 3318163)) (node (lf 4093911061) (lf 963883583378350214) (lf 68727060930637) (lf 1753174)) (node (lf 1035927981531652230) (lf 8781650092566125265038) (lf 2040039) (lf 1035927981531652230))) (node (node (lf 84122371432583) (lf 1080961229026328720) (lf 14832853147) (lf 3309861)) (node (lf 47830433718291) (lf 139100905971885) (lf 59930162520101) (lf 3252619)) (node (lf 6509830169) (lf 7969930299079227113608) (lf 1135039063399170220) (lf 125358687682646)) (node (lf 128105521160329) (lf 101553901283135817486237712) (lf 8523833435) (lf 128105521160329)))) (node (node (node (lf 2483200005) (lf 7315365933) (lf 5839151123) (lf 69827176546398)) (node (lf 112161729937549) (lf 103366241058964) (lf 69825498701915) (lf 3309885)) (node (lf 1253401) (lf 1459208065542299652) (lf 56631426072614) (lf 131951596797976)) (node (lf 125905692598437) (lf 14027432133) (lf 1080995317645164718) (lf 138554572243056))) (node (node (lf 1543577607) (lf 3154436111) (lf 51682885648454) (lf 1157564759124345056)) (node (lf 7674638256168252850312) (lf 136901614280873) (lf 17114603743) (lf 3244363)) (node (lf 7969714099905612644488) (lf 56630687948871) (lf 136905372803273) (lf 136351522422836)) (node (lf 10846928735012546469894) (lf 7449862223) (lf 8892402629997261095088) (lf 10846928735012546469894))) (node (node (lf 40133852209159) (lf 62125695672361) (lf 136904298930377) (lf 3244301)) (node (lf 3556941829) (lf 12819325083) (lf 141302345474257) (lf 3342691)) (node (lf 6241624097) (lf 1646665) (lf 68726792429613) (lf 1966192)) (node (lf 26940786663433) (lf 62128917192783) (lf 2089175) (lf 26940786663433))) (node (node (lf 110511187370119) (lf 3959873587) (lf 6510321755) (lf 3227943)) (node (lf 47832446984211) (lf 69823216705591) (lf 55531914428452) (lf 1179664)) (node (lf 15100813465) (lf 8560262142083443753096) (lf 62129856897103) (lf 139652339056726)) (node (lf 8560118005452542083208) (lf 114912858284177) (lf 68726792364093) (lf 8560118005452542083208))))) (node (node (node (node (lf 155653) (lf 483375) (lf 132505178579145) (lf 141304224522429)) (node (lf 92919001325701) (lf 32988906012708) (lf 8389369933) (lf 3195179)) (node (lf 100615582834835) (lf 140200551866551) (lf 129757943210180) (lf 131951059927056)) (node (lf 55528357437477) (lf 1794255) (lf 69826438291503) (lf 138553498501216))) (node (node (lf 10000343173) (lf 12684992677) (lf 14832672917) (lf 141304359002361)) (node (lf 13892722831) (lf 34638307581975) (lf 69825364418639) (lf 3178821)) (node (lf 17593863946260) (lf 125907571875973) (lf 128108608659625) (lf 1376296)) (node (lf 125906229436549) (lf 13758931085) (lf 62129856946225) (lf 125906229436549))) (node (node (lf 4764917767) (lf 11879702695) (lf 15101272279) (lf 3195139)) (node (lf 3422740499) (lf 1116994424628641944) (lf 1843297) (lf 3211601)) (node (lf 6107389979) (lf 118211393167559) (lf 9150634525732254580904) (lf 125356540198966)) (node (lf 127005338443943) (lf 16040730831) (lf 1007699) (lf 127005338443943))) (node (node (lf 40134925950981) (lf 132503030849705) (lf 6376104027) (lf 3211543)) (node (lf 99516071190661) (lf 8389107771) (lf 9445746397716005191840) (lf 3162479)) (node (lf 414364152811913228) (lf 43985364631620) (lf 132507057823949) (lf 123158724870216)) (node (lf 26391030824968) (lf 53331750395921) (lf 2039929) (lf 26391030824968)))) (node (node (node (lf 1204357) (lf 12483674284) (lf 132506252353737) (lf 140754468700348)) (node (lf 110511187435657) (lf 103916265447589) (lf 15101305037) (lf 3326251)) (node (lf 14429659287) (lf 17114325175) (lf 1062977070777794724) (lf 100065759117336)) (node (lf 29140078338053) (lf 6241787981) (lf 132507192058063) (lf 138553766936676))) (node (node (lf 11074117765) (lf 15906349229) (lf 14765555860) (lf 141304358904033)) (node (lf 26940249612297) (lf 34088551759894) (lf 123710025195735) (lf 3342661)) (node (lf 88520954929289) (lf 1630279) (lf 128108608430249) (lf 131952670539816)) (node (lf 30239724216359) (lf 1695823) (lf 62129789829168) (lf 30239724216359))) (node (node (lf 13355786375) (lf 16040452239) (lf 123709622509721) (lf 3293443)) (node (lf 1220629) (lf 4094124083) (lf 53332555735073) (lf 3277139)) (node (lf 2214813717) (lf 127007083520135) (lf 68727060930661) (lf 138550679928886)) (node (lf 127005875364007) (lf 13893165199) (lf 679987) (lf 127005875364007))) (node (node (lf 40134926082057) (lf 132503030833297) (lf 6376087579) (lf 3178789)) (node (lf 810731505810817156) (lf 8389107757) (lf 6913040483) (lf 3285391)) (node (lf 999903581619536014) (lf 110514274869385) (lf 139104127590605) (lf 138551887888456)) (node (lf 101716168319113) (lf 62127843385361) (lf 8523849851) (lf 101716168319113)))) (node (node (node (lf 1409359877) (lf 7315267629) (lf 8855378520966094717072) (lf 69827243663455)) (node (lf 3020038157) (lf 103366442524836) (lf 1135030266232520908) (lf 3195187)) (node (lf 14429642899) (lf 55530505183301) (lf 61029808136231) (lf 123155503644696)) (node (lf 10773348923201055662084) (lf 5167947789) (lf 140203773452495) (lf 138553901154406))) (node (node (lf 13221798021) (lf 4228259887) (lf 52232641470487) (lf 141303956250849)) (node (lf 7674566190327676371080) (lf 136901614297269) (lf 15101321431) (lf 3342663)) (node (lf 101715094446217) (lf 56630687899719) (lf 136904835899593) (lf 1474612)) (node (lf 56627600613383) (lf 6375989319) (lf 141303419347177) (lf 56627600613383))) (node (node (lf 7305658333200028598407) (lf 62125695688745) (lf 16711885001) (lf 3178761)) (node (lf 1677893637) (lf 4501284810151336230938) (lf 53332622835744) (lf 3195235)) (node (lf 6241394709) (lf 1035941177416278150) (lf 68727060930605) (lf 1835104)) (node (lf 1384489) (lf 1712209) (lf 2040023) (lf 1384489))) (node (node (lf 92918464454791) (lf 3691421747) (lf 122060556427418) (lf 3326245)) (node (lf 30238247673863) (lf 103916332548268) (lf 59930162274341) (lf 3187075)) (node (lf 6509830161) (lf 8560226109437932765320) (lf 1135037413527748780) (lf 126458199326806)) (node (lf 6789194545579406164104) (lf 101553901350691461298487312) (lf 8523833403) (lf 6789194545579406164104)))) (node (node (node (lf 4630683653) (lf 3984766962290204639244) (lf 6107586579) (lf 69827176546366)) (node (lf 112161729912964) (lf 846777897163456660) (lf 53332690001999) (lf 3211583)) (node (lf 18143619768341) (lf 1459221259950268420) (lf 60480052314150) (lf 136349643374616)) (node (lf 99517145063557) (lf 14832771277) (lf 1144046262788145326) (lf 139654083887216))) (node (node (lf 2617319431) (lf 7449468967) (lf 51682885648406) (lf 1157564758855909600)) (node (lf 7674638256168252833928) (lf 136901614280857) (lf 14967070935) (lf 3260747)) (node (lf 7969822190145161576596) (lf 56630687883271) (lf 136905372803241) (lf 1490998)) (node (lf 10847144907794660253702) (lf 7449731087) (lf 9445818464107209818288) (lf 10847144907794660253702))) (node (node (lf 40134925950983) (lf 62125695639569) (lf 123709622395033) (lf 3326221)) (node (lf 10182836929063844724740) (lf 104466222637210) (lf 141302345474209) (lf 3178861)) (node (lf 6241296397) (lf 44535120453701) (lf 13429734148748914294828) (lf 2031736)) (node (lf 26940786647049) (lf 53331750412305) (lf 2089143) (lf 26940786647049))) (node (node (lf 110512261111943) (lf 3691405331) (lf 8389369947) (lf 3260711)) (node (lf 47832446984199) (lf 69823216672815) (lf 59380406452260) (lf 117657408552976)) (node (lf 15100813457) (lf 745551) (lf 62129856897071) (lf 125359358771296)) (node (lf 8560118009301034123400) (lf 132506252353743) (lf 68727664902236) (lf 8560118009301034123400))))) (node (node (node (node (lf 155655) (lf 163831125229612) (lf 114912724066449) (lf 139104127525053)) (node (lf 110511187370117) (lf 32988906012692) (lf 15101305051) (lf 3244331)) (node (lf 118207768879251) (lf 17114325179) (lf 129757943210148) (lf 138548129792016)) (node (lf 29139809902597) (lf 14631420108) (lf 13503521126143398363182) (lf 139653010145376))) (node (node (lf 11074084997) (lf 11611185293) (lf 14765719748) (lf 141304359002353)) (node (lf 11745222791) (lf 34088551858214) (lf 12913153249393756520526) (lf 3195205)) (node (lf 13745371906056) (lf 15369609413) (lf 136905372803303) (lf 117659019165736)) (node (lf 810742502202318980) (lf 15906611405) (lf 62129856716849) (lf 810742502202318980))) (node (node (lf 4765048839) (lf 12819243183) (lf 14564384969) (lf 3227907)) (node (lf 3025491222364862709779) (lf 1116994424494424216) (lf 53332690051153) (lf 3244369)) (node (lf 14698111123) (lf 127007486189767) (lf 9150666052579047833768) (lf 126456051843126)) (node (lf 100616656707719) (lf 14027448463) (lf 1007667) (lf 100616656707719))) (node (node (lf 22541666230281) (lf 132503030849681) (lf 6241869907) (lf 3277079)) (node (lf 10268876933) (lf 4094074925) (lf 9445746397716005126304) (lf 3211631)) (node (lf 855771900466610318) (lf 40136872591368) (lf 132507057823917) (lf 126457259802696)) (node (lf 92919941079177) (lf 62127843418129) (lf 17249018041) (lf 92919941079177)))) (node (node (node (lf 1204359) (lf 1417261) (lf 123709085524113) (lf 139104060407996)) (node (lf 110512261177481) (lf 103916265447573) (lf 16980386013) (lf 3178801)) (node (lf 100615582834823) (lf 17114325167) (lf 1892455) (lf 1245208)) (node (lf 55528894341157) (lf 7315529805) (lf 132507192058031) (lf 139653278580836))) (node (node (lf 13221601413) (lf 15906218125) (lf 120960776175764) (lf 141304224751857)) (node (lf 2951623176328392572936) (lf 855785096552431766) (lf 140202833862875) (lf 3211591)) (node (lf 101715094462601) (lf 47834058006599) (lf 136905372803301) (lf 136350717116456)) (node (lf 56628003282983) (lf 5436465223) (lf 62129789599792) (lf 56628003282983))) (node (node (lf 13355835527) (lf 8781505959783715618958) (lf 15101272265) (lf 3318163)) (node (lf 1677893651) (lf 4228341811) (lf 53332622934096) (lf 3211615)) (node (lf 4093911067) (lf 127008023109831) (lf 62129722662989) (lf 139650191573046)) (node (lf 127005875298439) (lf 16040845519) (lf 67076786634802) (lf 127005875298439))) (node (node (lf 79790579942186610048679940) (lf 132503030800529) (lf 4501428942933745877018) (lf 3195173)) (node (lf 1237015) (lf 11658900734477227950124) (lf 194620404039779) (lf 3309935)) (node (lf 1318945) (lf 114912455614601) (lf 139104127590573) (lf 139651399532616)) (node (lf 101716705222793) (lf 62128917192721) (lf 8389615707) (lf 101716705222793)))) (node (node (node (lf 2483101701) (lf 4094009381) (lf 8855446076609906966672) (lf 69827243532351)) (node (lf 9887797121270329483268) (lf 103366442524820) (lf 1826911) (lf 3227955)) (node (lf 12282159239) (lf 42336097181701) (lf 60480052543558) (lf 125354526933016)) (node (lf 10773348927599370608644) (lf 7315628109) (lf 140203773452463) (lf 139653412798566))) (node (node (lf 7231862348606289805445) (lf 7449485359) (lf 47834326425623) (lf 1157564759124410608)) (node (lf 7674638247921714299016) (lf 101717107875993) (lf 140202833862863) (lf 3162443)) (node (lf 119309428007049) (lf 47833655336967) (lf 136904835899561) (lf 123157382692916)) (node (lf 56628540203047) (lf 7449731143) (lf 141303419347121) (lf 56628540203047))) (node (node (lf 1122313) (lf 62125695688721) (lf 14564270233) (lf 3211529)) (node (lf 3556974613) (lf 12819341499) (lf 53332488618016) (lf 3228003)) (node (lf 4093911053) (lf 1035945575462789254) (lf 62129722466349) (lf 1867876)) (node (lf 26940786663461) (lf 53331750412361) (lf 2039991) (lf 26940786663461))) (node (node (lf 110510650499207) (lf 3959857203) (lf 1810525) (lf 3162407)) (node (lf 47830433718279) (lf 138551150198956) (lf 59380406698052) (lf 3219847)) (node (lf 53328528744465) (lf 8560262138234951729288) (lf 1957999) (lf 131955757547606)) (node (lf 8560118009301034123428) (lf 123709085573321) (lf 8255135803) (lf 8560118009301034123428)))) (node (node (node (lf 4630814725) (lf 12685025453) (lf 1522266157846519826) (lf 69827176415294)) (node (lf 1216014783430647814) (lf 1499191) (lf 69825498701911) (lf 3277119)) (node (lf 13745439023113) (lf 13758963909) (lf 1071984270166769830) (lf 138548666662936)) (node (lf 125906229469349) (lf 15906513101) (lf 1144045712428351662) (lf 138555109113976))) (node (node (lf 4764803079) (lf 4228243471) (lf 47834259308566) (lf 1157563659344281824)) (node (lf 1543675923) (lf 136901614182553) (lf 17114587355) (lf 3293515)) (node (lf 7969822186296669536392) (lf 12027664488512367419398) (lf 132506789159081) (lf 109963377180726)) (node (lf 10847144912193109417990) (lf 4058707078566841466894) (lf 9445818464106941382832) (lf 10847144912193109417990))) (node (node (lf 13745036271621) (lf 11215841098488869093392) (lf 136904298930329) (lf 3211535)) (node (lf 99516071190675) (lf 1548349) (lf 141302345441489) (lf 3195245)) (node (lf 6241624085) (lf 40136939708425) (lf 13429788193594314162220) (lf 2064508)) (node (lf 26391030841380) (lf 53331750395977) (lf 1892567) (lf 26391030841380))) (node (node (lf 84122371432581) (lf 11289668611578937106450) (lf 68725987057741) (lf 3309863)) (node (lf 10256632912558071889926) (lf 1432179320012849198) (lf 130307766132933) (lf 123154966773776)) (node (lf 123705863905425) (lf 181425459019852) (lf 69826572574799) (lf 126458870415456)) (node (lf 8560118009301034107016) (lf 123709085573265) (lf 68727664902204) (lf 8560118009301034107016))))) (node (node (node (node (lf 141838207991812) (lf 1433773) (lf 132506252353741) (lf 140754468831452)) (node (lf 110512261111941) (lf 29140413874196) (lf 139103322218715) (lf 3260715)) (node (lf 10268893319) (lf 12819292335) (lf 127558718357668) (lf 139647641436176)) (node (lf 55528894308389) (lf 1679437) (lf 13503584177088541343790) (lf 131956697071716))) (node (node (lf 13221568645) (lf 15906218149) (lf 14765719700) (lf 141304359002337)) (node (lf 13892706439) (lf 34088551858198) (lf 12913288357932669026382) (lf 3227973)) (node (lf 17593863946248) (lf 15369543813) (lf 132506789404873) (lf 123156577386536)) (node (lf 1026915284316102788) (lf 14832738445) (lf 62129722499121) (lf 1026915284316102788))) (node (node (lf 10134560903) (lf 16040468655) (lf 14564384921) (lf 3252619)) (node (lf 10134659219) (lf 1531963) (lf 53332690051105) (lf 3293521)) (node (lf 14698373275) (lf 113812943986823) (lf 9150666052578913616040) (lf 131953610063926)) (node (lf 127005875314855) (lf 14966972615) (lf 811091) (lf 127005875314855))) (node (node (lf 40133852274697) (lf 97318390276241) (lf 6376087635) (lf 3293463)) (node (lf 12147957909) (lf 68723570810925) (lf 9445746397715736690848) (lf 3244399)) (node (lf 999887088542466190) (lf 43985364631560) (lf 139104396091597) (lf 131954818023496)) (node (lf 101716705222823) (lf 62128917192777) (lf 16711884985) (lf 101716705222823)))) (node (node (node (lf 9798992004) (lf 3288703013) (lf 132505178546321) (lf 1153060608667254972)) (node (lf 110512261243017) (lf 101716973625493) (lf 139103322218701) (lf 3211569)) (node (lf 118207768879239) (lf 1144019321196298414) (lf 61029808365607) (lf 109961363914776)) (node (lf 55528894275589) (lf 6241755205) (lf 140203907735759) (lf 131956831289446))) (node (node (lf 11074183301) (lf 1433647) (lf 1761367) (lf 141304224751841)) (node (lf 114910844690577) (lf 101717107974313) (lf 15101321435) (lf 3227975)) (node (lf 119307280507017) (lf 56630151028807) (lf 132506789388489) (lf 139649252048936)) (node (lf 30239321546759) (lf 6376005711) (lf 62129655382064) (lf 30239321546759))) (node (node (lf 13355901063) (lf 1450033) (lf 16711950553) (lf 3326211)) (node (lf 29138736029715) (lf 4228341787) (lf 436900847076114464) (lf 3293535)) (node (lf 2214764557) (lf 118211393151111) (lf 62129722662957) (lf 1638472)) (node (lf 819750800968704134) (lf 16040714383) (lf 2089209) (lf 819750800968704134))) (node (node (lf 79791760605864921497911300) (lf 1080961229026328744) (lf 14967087323) (lf 3227941)) (node (lf 30238247673875) (lf 139100906021045) (lf 1876069) (lf 3342703)) (node (lf 2214797329) (lf 8560262142083443769540) (lf 1080994217999302828) (lf 123159664394326)) (node (lf 128105521225897) (lf 101553310987325458780586000) (lf 8389615675) (lf 128105521225897)))) (node (node (node (lf 4630585349) (lf 7315234853) (lf 6107619411) (lf 69826438225983)) (node (lf 95117487743109) (lf 101167217803412) (lf 53332690034775) (lf 3277107)) (node (lf 14429642887) (lf 55530236715013) (lf 60480052543526) (lf 126454038577176)) (node (lf 99517413531813) (lf 3984911095072614285324) (lf 140203773255855) (lf 136355548954736))) (node (node (lf 1105927) (lf 4228243495) (lf 52232641372183) (lf 1157564759124410592)) (node (lf 7674638256168252850316) (lf 101716973658265) (lf 15101321423) (lf 3195211)) (node (lf 6789122479188201341064) (lf 56629748359175) (lf 128108474212521) (lf 131953475846196)) (node (lf 56628540137479) (lf 5302181903) (lf 9445818464107210014928) (lf 56628540137479))) (node (node (lf 22541666164743) (lf 26941055115281) (lf 16711884953) (lf 3195149)) (node (lf 29138736029701) (lf 12685107355) (lf 141302345490653) (lf 3309923)) (node (lf 6241394701) (lf 1035945575865442438) (lf 68726792429645) (lf 1884262)) (node (lf 22542605918217) (lf 62127843434569) (lf 2089191) (lf 22542605918217))) (node (node (lf 92919001325703) (lf 3557187603) (lf 68725987057755) (lf 3211559)) (node (lf 47832447000599) (lf 1564735) (lf 59380406698020) (lf 83572547584016)) (node (lf 10805780625) (lf 8560262142083443769480) (lf 69826572574823) (lf 138552827412566)) (node (lf 8560081976655523119240) (lf 132505178595529) (lf 2072701) (lf 8560081976655523119240)))) (node (node (node (lf 2508919334607006007301) (lf 11879686285) (lf 14832836805) (lf 69826371108926)) (node (lf 9731956871) (lf 34638307680295) (lf 69825498701903) (lf 3326271)) (node (lf 18143619751945) (lf 15369576645) (lf 132506789404901) (lf 98967321215016)) (node (lf 125905424130181) (lf 14832738501) (lf 1974385) (lf 139654620758136))) (node (node (lf 1543626759) (lf 7449600047) (lf 51682885550102) (lf 3162371)) (node (lf 3422724115) (lf 833265998702641304) (lf 14967038159) (lf 3342667)) (node (lf 7969822190145161576584) (lf 12027736546106405347334) (lf 136904835670185) (lf 117659958689846)) (node (lf 100617059377319) (lf 14027448519) (lf 9445818463007429755056) (lf 100617059377319))) (node (node (lf 22541666164741) (lf 11216124826914795126800) (lf 136903761928345) (lf 3178773)) (node (lf 10268876947) (lf 4094124085) (lf 9445746397716005191888) (lf 3309933)) (node (lf 414348759649124364) (lf 44535120453641) (lf 13429788191944442740780) (lf 2080894)) (node (lf 22542538801160) (lf 62127843418185) (lf 1892535) (lf 22542538801160))) (node (node (lf 92918464454789) (lf 1482805) (lf 6510321741) (lf 3326247)) (node (lf 10256777044238822162438) (lf 1432213954964701230) (lf 128108474179749) (lf 125353990062096)) (node (lf 1351717) (lf 1695949) (lf 69826572574767) (lf 131956428636256)) (node (lf 385069) (lf 132505178595473) (lf 68727664771132) (lf 385069))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10e23d1c3330871 0x18723d2c3390936 0x170c30e47a78bd6 0x1eae199843e8f53) (w 0x81417d81ab0549 0x191c33586850326 0x1c31f86450c82 0x1ebe2bb861a8f5b)) (q (w 0x109c2b080310651 0x49a3d8c607084a 0x171415347b380ce 0x1ede2e5843a8f6b) (w 0x11023dcc273054d 0x10a23ddc4b10686 0x19ea3dec0e90642 0xaf4391467b8dd6))) (q (q (w 0x1d4a3e0c75b0f7f 0x1f163ae87c38c5e 0x1c8a3e3c179027d 0x13ac28a47c9856e) (w 0x1d6c229874e8f97 0x115c22a87688f9b 0x1c6c229870e8f9f 0x39c21347cf8f9e)) (q (w 0x1d7c311875c8fa3 0x1f4e3e085e88c47 0x1d543eac5610c0d 0x1ada3ebc75d0eb2) (w 0x5e409c47d98dea 0x1f76311875a8fb7 0x17a23efc30b0559 0x11543a747e18a7e)))) (q (q (q (w 0x1c8c15a873a8fc7 0x1cea3f3c70d0fcb 0x1fae3af87e98bb6 0x18623e0c7c10e19) (w 0x1fbe21c87ed8b86 0x10923f8c7c90e19 0xd2422047f3863a 0x1fde15c87e08feb)) (q (w 0x3f23fcc6270c15 0x14e42f446638cc6 0x8f411c82a48ff7 0x8f618e842c8473) (w 0xa1a3fec40b09d1 0x193433347ff84e6 0x199e3e487328c9b 0x1af23e4c0e70e6d))) (q (q (w 0x8141be86890da2 0x200e07082949003 0x1fba402c0e1001d 0x1a2a1dbc3b70776) (w 0xab21ddc2050ca2 0x172427c468b838a 0x1c7c15a87308fdf 0xadc15887208e3f)) (q (w 0x1944334471f8e3e 0x1c860df82ac8cd3 0x183a181c3030415 0x12cc22047318a92) (w 0x20262f8861c900f 0x812247c48f09bd 0x12e427346898d12 0x15dc30f480b82f2))))) (q (q (q (q (w 0x14ac0e481fa901b 0x20461d085b6901f 0x204e24082e90bfd 0xa12402c0e91009) (w 0x37c007481584e6 0x22c09c481781ca 0xf4c02a83789033 0x20762f585fe9037)) (q (w 0x141a40fc1870505 0x17142ff4821863e 0x209624e84389047 0x1b92413c3e709a5) (w 0x1614414c37d0fb2 0x20b623a84cc9057 0xa92417c31106c5 0x1bc4322483184e6))) (q (q (w 0x20d600386851067 0x140c28382270ae1 0x20e6178820a906f 0x10aa41dc18703b9) (w 0xbbc41c483d88ea 0x20fe19583629073 0xdf400388330d71 0x21062a585ae9067)) (q (w 0x13da421c2730505 0x61c27c48458b82 0x59c16c830e908f 0x1944327430f82d6) (w 0x19461f384d48c9f 0x15cc2de82210b6d 0x79c0e748498b6e 0xf9c1b341e78486)))) (q (q (q (w 0xd9a426c06b1097 0x3dc21f484f80d6 0x214e13982a890a3 0x1d1c428c49d10a1) (w 0x215e2a985fc90ab 0x134a42cc0d50251 0x1914003485b87da 0x19409346458c8e)) (q (w 0x217603583648c8f 0x82a42fc3910bf5 0x20d410241c38386 0x1a163428204906b) (w 0x13d2430c5c90549 0x1ae41be48638b82 0x219611182948d73 0x1872433c56d0a09))) (q (q (w 0x18fc00348698b8a 0x5c4268463f8c82 0x21ae07b843c8c83 0x48a436c0f3024d) (w 0x35c094486f8196 0x21ce030812890e3 0x21d60658475084d 0x21de24884890709)) (q (w 0x21e621e85cb0551 0xc9c283487b81ee 0x21fe035812690fb 0xa12440c18703bd) (w 0xba414248839046 0x9cc443c0d5110b 0x222e24e84cc9113 0x2092446c0d50245)))))) (q (q (q (q (q (w 0x17ac409488f8b96 0x224e24e84d09123 0x225637c83e909a5 0x216244bc1710e19) (w 0x10b242cc06b02e2 0x1ac0944899864e 0x220603588809137 0x1c96392849d0e5d)) (q (w 0x1c8a44ec4171049 0xa120e3c73b038e 0xaec399489f8b8a 0x228e03e80b29143) (w 0x26a452c0890171 0x5dc05c80b700fa 0x22a62a585fa914f 0x22ae2a982e70bf9))) (q (q (w 0x1f661be87d90d99 0x170c21c48ad8952 0x229613688a4915f 0x10b2458c0d50509) (w 0x152428248b38622 0x22de2e484f6916b 0x171c28a48b9850e 0x28405c48bb887a)) (q (w 0x22fe2bb8618917b 0x145a460c4430851 0x1bd435248c389d6 0x23160bf829a8d4b) (w 0x231e2c085831001 0x146a464c5c70a31 0x23362bb88cb8362 0x38c0a08025052d)))) (q (q (q (w 0x23460738296919f 0x1862469c40109d1 0xfec27348d58bd6 0x23662a585fc91af) (w 0x236e09f80230275 0xa5246ec4750859 0xfac1b448df81ce 0x238e050824c91c3)) (q (w 0x13e2472c8c90879 0x158430448e78622 0x23ae073842891d3 0xda2476c57711a9) (w 0x193c00348ef8622 0x23c625584408c9f 0xda2479c5eb0bf5 0x96c38348f580d2))) (q (q (w 0xccc28d48f78f36 0xc0e184830291f3 0xa5a17ac20905e9 0x219414b43098346) (w 0x23ee17b82ac90cb 0x15dc2d548fd8352 0x231616e88c491ff 0x1462480c3eb0b5d)) (q (w 0x2416199890389d6 0x69a483c0a307a1 0x149c1bb4909863e 0x15dc28d490b8816) (w 0x1234213490d8666 0x1be412d8758921f 0x244e2f5861a9223 0x242a48ac4590ff5))))) (q (q (q (q (w 0x8940d3490b8696 0x11243dd402b8056 0x1eee22388ea844b 0x203a48ac6331229) (w 0x178c3e9480f80f6 0x245e07b87ea8fa7 0x1a1dbc4a3076d 0x190c003464b8c96)) (q (w 0x1e32480068c87 0x812324c6810409 0x1a1c10246818d06 0x1a0e34a827c840b) (w 0x9f2343c69704f9 0x1ad41be427d8d26 0x1a5635b837c8d27 0xdf234bc6bb06f9))) (q (q (w 0x1afc1be46b58d7a 0x1ade365841c86fb 0x13b220ec6c90839 0x1b6427646bb8daa) (w 0x1afe36984ec8d7b 0x1982276c6d709d9 0x1bcc33a46618de6 0x1b2637986e28ceb)) (q (w 0x1a4a324c6f30c91 0x1bcc20e46938de6 0x195e37a8656883b 0x1b72336c6f50cd9) (w 0x1bd432146cb8dea 0x1a0637a86808c87 0x1a5213ec6f504f9 0x1bd435f46958dea)))) (q (q (q (w 0x19be378866e8d7f 0x1a9a33cc6f10cf1 0x1bc435746a78de2 0x1a0e37886828d5f) (w 0x1ba235dc6f10d75 0x1bac00346d38dd6 0x8163758204800f 0x1aa234bc6eb0d2d)) (q (w 0x1b4435846a98da2 0x1b1e36886c68d63 0x192a367c6d10d9d 0x1b4435a464b8da2) (w 0x1a7e350869e8d6b 0x19fa339c6a10ce5 0x1a8432d467f8d42 0x1a4635086908cb7))) (q (q (w 0x22e2350c3810f61 0x40c00746d1830e 0x152428446d5821a 0x1b660c384fa8daf) (w 0x1b760c387ef0505 0x242a371c4b50709 0x9d441a46e980f2 0xa24142818504ee)) (q (w 0x14bc18f83788dd7 0x940d346f18816 0xa0a379c29710ca 0x12b437146f5916e) (w 0x1ec6115860a8dc7 0x14f41bb48b78ade 0xe4440048b98816 0x242e27b84f90426))))))) (q (q (q (q (q (q (w 0x10fc20c83350c89 0x66c14b49198876 0x22de45b86069237 0x22da48ec3fb09bd) (w 0x123430384250742 0x248618884f4923f 0x248e12d806503c5 0x207a492c3110855)) (q (w 0x10a2493c8d90b8a 0xbc1494929888a 0x13dc2e085fa9257 0x24be1f38368925b) (w 0x24c60d681b31069 0x145a499c0ef0c89 0x24d627585770362 0xdf2404c4991011))) (q (q (w 0x11b249bc3d907c2 0x34c09449398be2 0x24f60d888c29277 0x199249fc0ef1065) (w 0x157a003c0ff000e 0x193a4a0c6b50dbe 0x9ec153494380ae 0x13424a3c0ef128b)) (q (w 0x172c15349498932 0x45c089800e9297 0x252623c8948929b 0xc624a7c3a30135) (w 0x254627a84f70312 0x48a0afc0cd02bd 0x14624a9c0ef019a 0x255e27589558362)))) (q (q (q (w 0xd1c1b849598eae 0x257624887f292b7 0x257e25f84bb0709 0x14524b0c0cd0c95) (w 0x1cea4b1c4eb0aee 0x17643af49658bc2 0x25a62e282a492cf 0xbf24b5c1af0551)) (q (w 0x24ca4b6c69f0be6 0x32c41e493381e6 0x25be2ee8756907b 0x1d444b28967126a) (w 0x45c3fa49718eaa 0x25ce2a584f48feb 0x1a724bac5eb11b1 0x25e617f8977840a))) (q (q (w 0x1114213497b8592 0x17fc2f688ac92fb 0x12042fd497f903a 0x260e13c85cc9303) (w 0x17fa4c2c4bf0881 0x262617189878bde 0x145a4c5c64b0ce1 0x186a4c6c57b035a)) (q (w 0x187a4c7c233046a 0x77a4c8c233046a 0x264e02b81270082 0x97c2ae86cb0d1d) (w 0x1572365c213071a 0x77a4cac6930db6 0x1ad436f499780be 0x266e10989949333))))) (q (q (q (q (w 0x8cc1188969131d 0x13ac022834092d3 0x804107890b03be 0x1a3c356896904be) (w 0x242e1d984990d2a 0x13ac4cec5850c31 0x1924346499f8b82 0x13ea4d1c25f1343)) (q (w 0x1a4c36049a58036 0xa924d3c3f10d83 0x84c2ae49a985f2 0x26b61a183849357) (w 0x257421384410912 0x9e44d449af888a 0x26c632786aa9353 0x26d600d89b38632))) (q (q (w 0x26ba471c30711c5 0x4a409380cb01da 0xe3427d81db135f 0x26de1ac89a70712) (w 0x12644db8065135d 0xaa24d7c3af092a 0x4a24dbc12703b2 0x26bc4b349b98036)) (q (w 0x5c426884d512e2 0x193c18b885c935f 0x2f4079837d1216 0x269c0358129024e) (w 0x1cf2485c499075e 0x19a41be49bb8bc2 0x97a4dec99301fe 0x1a4c105868d045e)))) (q (q (q (w 0x83c14c82f105de 0x32c05e89bd02fe 0x1ac1ee8129024e 0x12641d789711376) (w 0x1d3c1ee890a9377 0x1d3a485c9711376 0x1a0c34249bb87d2 0x242c4b34683859a)) (q (w 0x135426889af1376 0xaaa485c75d02e2 0xa924d7c2330462 0xb8c40049bf8466) (w 0x263c24c84d5075e 0x17ec2ab881d0422 0x13ac2e649c18bd6 0x84430049c38b0a))) (q (q (w 0x26244d149c58ab2 0x9f42e649c7938a 0x10c42e83f10d86 0x62427984f1000e) (w 0x4a409381df017a 0x2540af427d84fe 0xfc436186570c86 0x57e035805f00ae)) (q (w 0x1acc1f8834110b9 0x24f4322864f0d8a 0x3bc0c484f301e6 0x57c09381df04fa) (w 0x17b4233846b0bf6 0x9f626a83af115a 0x155c1c488630bf5 0x8d4118827c8caf)))))) (q (q (q (q (q (w 0x195c4e289c70406 0x173213ec17109aa 0x3cc4c9868709e2 0x119c2fd80d30c8a) (w 0x1a1436784a90bda 0x9fc4c48689040a 0x9440948127017a 0xebc4e0827d00ca)) (q (w 0x27144b8817109aa 0x5fc14c42519216 0x946128864084fb 0x13da254c0430a31) (w 0xee428a44f189d6 0x26e2343c3b30c83 0x2f432746c580be 0x76c0c48129024e))) (q (q (w 0x12a602084a8915b 0x76c2e486cb09ed 0x242e09389b7135e 0x26aa4dcc3890631) (w 0x13ac27a49ab871a 0x6f403581de9383 0x26960c489a4938b 0x1b8431f88ad132d)) (q (w 0x20e414c49978db6 0xf5435c49c78eba 0x4a406589c69393 0x1a3c23f86949397) (w 0x76c4e5822f04be 0x13ea4e5c17f041e 0x19124e6c38f072a 0x186a4e7c6b9019a)))) (q (q (q (w 0x97c2c2820105fa 0x1a7434886ed131e 0x1a5c1be86b50b82 0x27344cd84f109ee) (w 0x127c23184c71396 0x2b60ad80ac9397 0x2f40c48007007e 0xfc4e689bc807f)) (q (w 0x1940938129017a 0x1314231849f1396 0x30420e403f898e 0xec44e1415b88ca) (w 0x56c30e86190d06 0x1a342f980bd0d92 0x97c4d181270252 0x264413f820f03b6))) (q (q (w 0x19fc4e289b882b7 0x161437286ef0d4a 0x170436286190762 0x264c27884f709f6) (w 0x134c4c886cb02b6 0x32c4be89ba82b7 0x134c0ad80650252 0x94423a803f02e2)) (q (w 0x3bc321403f92e2 0x97c093868f01e6 0x56e10781db0312 0x1724362893f136d) (w 0x27344cd84f709f6 0x274056441d9326 0x3cc07786430cba 0x6240ad81270252))))) (q (q (q (q (w 0x118c24f841d03b6 0x161204ec4c7098a 0x191430c86e70762 0x264c07785c10d8a) (w 0x242c27884f709f6 0x2b64b486cb02b6 0x1bbc4d5899f12a1 0x75445689970d56)) (q (w 0xa8c404415b8716 0x3bc0ad81df083a 0xfa41ed812701e6 0x5c426980ad00ca) (w 0x25c401f8969013a 0x17cc30e403f84a2 0x1d7c3128758813b 0xe5427a40ad8eba))) (q (q (w 0xf6e2ba893c82b7 0x181a01fc03f12cd 0xec430c441d8a92 0x197624f84d308cb) (w 0x1a0e2ac82110bf9 0x1a0a352c8630bf9 0xfa341c559108a 0x21b201fc2510902)) (q (w 0xfc3aa425180ae 0x1b1600c81de807f 0x1b260c4805f03c5 0x1102365c1d70551) (w 0xd241c280ed0976 0x32c070800f0246 0x11143de895d084e 0x242e0658924915b)))) (q (q (q (w 0x1ac1ea812906d2 0x1ae41d588ad0e9e 0x254c128875d0c8a 0x1b24240847908fe) (w 0x22b623a803f12ca 0x4a40f180cb04f9 0x22b60b888ac84fb 0xd2408b895f0881)) (q (w 0x1094070831d001e 0x1d3c22287bd084e 0x25604a8160927f 0x193c1be865908d6) (w 0xf741ea83e90c8a 0x134402080bd0306 0x1b240f181e109aa 0xb7403581270252))) (q (q (w 0x24fc0b0c06b04fa 0x161232cc8ad007e 0x5c432c493f8dce 0x254613585ba8cb3) (w 0x1a54175846b02bd 0x1941f886c312fe 0x135426883af0cae 0x9f20afc971115a)) (q (w 0x13441d7897f05ba 0x57a13ec4d50cae 0x22b401f827d00d6 0xd0c4a6844082bf) (w 0x122422283850f7a 0x12543a7875d0922 0x57c456865909a2 0xfe01f88ad02c2)))))))) (q (q (q (q (q (q (q (w 0x18220afc5f30c35 0x9f617881618ad2 0x2da01fc171007d 0x182a1f8c0a307fe) (w 0xfc3aa46598c4a 0x1ad436f855a807f 0x254e3778584915b 0x13e24b4c5ed0bfd)) (q (w 0x189413e49718312 0xfe01f875084fb 0xc444bfc06b06d1 0x264e18b83649323) (w 0x77a4cbc4eb09f1 0xe342fd499b8362 0x10a41cf8328933f 0x2c07089ab884e))) (q (q (w 0x26de1c184928017 0x586105883902c1 0x13424ddc31106c9 0x126435a49bd8902) (w 0x126435c49c3893e 0xf5426949c5893e 0x27461f184d49397 0xdba4e9c5ed0bf5)) (q (w 0x10a24eac377004e 0x24ac14a49d781c2 0x276607682aa9257 0x13dc46181d50b55) (w 0x27762c7884893b7 0x277e2b384910c0d 0x278613280a1016d 0x276a058c09f0161)))) (q (q (q (w 0x19024edc4eb0aee 0x155c27a4641865e 0xe8419449e38626 0x279e1d9836293cb) (w 0xcf2343c68709a5 0x6dc15449e9808a 0x1a24342864b1266 0xec41d6851493d7)) (q (w 0x161a343c68713db 0x85c0c849ef8dca 0x27ce2e185fe93e3 0x27d624584850709) (w 0x1fea4fbc1711379 0x8404d47fb88a6 0xab2010c0b70172 0xe9c04d49f981da))) (q (q (w 0x2cc05c821f0052 0xe9e1e383568053 0x5024fdc54b0b55 0x181a042c08501c6) (w 0x123421649fd8c62 0x280602882ac93ff 0x3a501c07d0281 0x41c09f4a0580f2)) (q (w 0x1452503c07102ee 0x69a504c579065e 0x2422505c03309fe 0x21940d349098642) (w 0x232646487a2941b 0xbdc07682ad0352 0xccc3d38a0f8f56 0x284e16e881c9423))))) (q (q (q (q (w 0x10b250ac54b11e5 0x15f430c49099212 0x3c407a864e942f 0x1ae41be89191433) (w 0xede1db83bc9437 0x25ca1dec57d065a 0x21945054a1d89d6 0x282e18f842490cb)) (q (w 0x11344844a1f889a 0x238603388e09213 0x109a510c40b0b7d 0x1352511c4250062) (w 0x5c44464a2582e2 0x28a60bc84e2944f 0x5aa2c8c5910c41 0x1f42515c6210496))) (q (q (w 0x10442724a2d88a2 0x68c14c4a2f8c62 0x28ce02a83649463 0x4e251ac62b1015) (w 0xc7c2144a339466 0x24a618f8928946f 0x188251cc4b90c41 0x142a51dc58f0982)) (q (w 0x5dc40c4a3d863e 0x28fe227890e9033 0x29060bb8089026d 0xe7e213839f0851) (w 0x139a521c48b0859 0xd3c2204a4582f6 0x141208bc117069f 0xa344874a478ac2)))) (q (q (q (w 0x292624685e90c16 0xa9a525c4b709bd 0x3dc0934a4d81ee 0xa140658428949f) (w 0x294e065828494a3 0xdd252ac44512b9 0x12cc3fa4a578696 0x2216139888494b3)) (q (w 0x296e073831f0859 0x11ca1a7c10f069d 0xf0c3104a5d895a 0xe6421243c38782) (w 0x29860bc84e894bf 0x15c2522c4b91489 0xe6c52f4a638456 0x299604786f294bf))) (q (q (w 0x1352533c0cb1029 0xdba40dc1291036 0xfdc2978a69863e 0xd141bb4a6b8686) (w 0x28c014881894db 0x1e41e0837094df 0x502538c10f0882 0x296a539c08f08aa)) (q (w 0x111c2134a5b88aa 0x102c1bc4a7581ce 0x29e606f8a3694ef 0x29ee0868079027d) (w 0xde253ec23b0b0d 0x12342124a7f811e 0x123431386069503 0x2a160bc813a9507)))))) (q (q (q (q (q (w 0x2a1e01380310279 0x2a260ce80dd052d 0xa52532ca650279 0x67414b4a8b855e) (w 0x2041b84a8d855e 0x1cec07b87c08103 0xdfc1fd89dc951f 0x1edc15449dd8c56)) (q (w 0x2a4e123859a9523 0xdf254ac19d0525 0x200254bc39508c6 0x69254cc2f905f6) (w 0x2a6e28182230066 0x145428c823b0371 0x17ec1c78362953b 0x241a54fc55107be))) (q (q (w 0xd643e6490787f2 0x52616c81489543 0xb661fa84010709 0x2a8e07b87b7054d) (w 0x181c11582d50415 0x193c54b4aa58c16 0x17fc14285fd0032 0x4241564aa78506)) (q (w 0x5260a481669553 0x1fca555c2e70bfd 0x85c30047f38916 0x92c1e78598955b) (w 0xb9c55682828497 0xaa4022843c879f 0xeb419f459981f6 0x2abe074891a955b)))) (q (q (q (w 0x24b2558c4450f79 0x239c2154ab38a96 0x2ad61578aae91cf 0x10ea55bc4550f79) (w 0x19409447ed8fda 0x2aee2468a749573 0x24da55ec4570bd1 0xb743064abf8cd2)) (q (w 0x2b0e0738a409583 0x1ada562c39106c5 0x127445f4ac78d2e 0x127430c4ac98bd6) (w 0xadc5204acb8bd6 0x2b3e0b78128959b 0x16a2414c8290b0d 0x46c21f4ad18aea))) (q (q (w 0x2b5618f842a95a7 0x2a4256bc39d0a05 0x116c3fe4ad981ee 0x1cc616e87308ffb) (w 0x22f256dc0cb1165 0x23c09c48bd84c2 0xf061e084e895bb 0x19741d685c31049)) (q (w 0x159c20385be95bf 0x29662248a5895c3 0x29e2571c4451415 0x11343784a7988aa) (w 0x246e157891a8de3 0x1f52374c45b0dd1 0x11145354ae58c5a 0x2a2615b8a8894d7))))) (q (q (q (q (w 0x1a82573c2bb11a1 0x18bc52446a18912 0x1f5e05687d69493 0x1a0a48fc627123d) (w 0xdfc4db4683841e 0xef625183bc86ff 0x195a4dbc44f1491 0xf5c1de46578716)) (q (w 0x29260c387fe877b 0x2582423c4eb108d 0x12a441a496181a6 0xa0c11982c9017a) (w 0x20c415481dd050e 0xa0a574c1b104e6 0x9cc57481dd0422 0x4c1434ae98362))) (q (q (w 0x6c40ef827315d2 0xc62574c18709d6 0x2bb635c8aeb8d4e 0x77a577c18f050d) (w 0x1d7a578c1b300ae 0x2bd624e8af38b9e 0x1d4257bc2650df1 0x6c44824af98ba6)) (q (w 0x2bf62ea873a95f7 0x2be43aa8aff95f6 0x1d3c29287570a5a 0x149629d87230a72) (w 0x39c475886511a1 0x21fa296c4570576 0x6c4548486582e2 0x1c8c2e8875715f3)))) (q (q (q (w 0x3dc4db875315ea 0x1cec38685d30ea2 0x1d5a580c5250baa 0x1fec2e8874f0f56) (w 0x2bd407b8b010572 0x26dc2e987530ea2 0x18b429285d50e76 0xaec55e49b78e1a)) (q (w 0x14963168525136e 0x26de20c80f10879 0xb2c1524abd8666 0x218428b4af58592) (w 0x8ce11a823310c3 0x13fe01984ff0651 0x13ac580c3330a29 0x2c1649283629607))) (q (q (w 0x183a583c0f70249 0x137a584c56905e2 0x10ea585c40b089a 0x1b342534b0d81e2) (w 0xccc21e4b0f8d2a 0xc4c2a684f49623 0x9ec1544b138b8e 0x8ec2c44b1581f2)) (q (w 0x2c661078194962f 0x2342071c0e31405 0x1352501c0e7141a 0x12041f48a0d82e6) (w 0x2c7624086009637 0x21162a5884511b1 0x13e427a82170ab9 0xf042714b1f8b8e))))))) (q (q (q (q (q (q (w 0x8c411d85ac8783 0x2a062218a809643 0x16a42d682131281 0x1ade23386b69647) (w 0x2c96023804b0881 0x1862040c3210101 0x186a593c5f10942 0x1acc19f4b298f6a)) (q (w 0x128425188009657 0x10241fe8384965b 0x134c1c584d08813 0x200418984f4965f) (w 0x2cce2a685ae9663 0x6ea59ac18d118d 0xca259bc64b0cfa 0x18fc3294b398ac2))) (q (q (w 0x262c0c94b3b80de 0x17542e7874c9317 0x1a1433c81b8967b 0x2d061f385ac967f) (w 0x2d0e2e785d10f29 0x2d1615485c90a2d 0x2d1e0da82fb1061 0x262a5a4c187050d)) (q (w 0x262e14182850032 0x15f430c83af0b51 0x128c19684389697 0x198e3218662969b) (w 0x2d3e103820905e5 0x1ae25a8c2af0525 0x10b25a9c49b092e 0x2d5619080e508aa)))) (q (q (q (w 0xc84216802306e1 0x1ebe2f587ae96af 0x1e9a526c2731499 0x1ac5834b59893a) (w 0x1ae4357833e96b7 0x9cc0d882a496bb 0x4fc063814096bf 0x3e407d883296c3)) (q (w 0x2d960d881e096c7 0x20025b3c6c107dd 0x6c44294b698aa6 0x2db60d88ad896d7) (w 0x41606f81050275 0x17a25b7c32b12c5 0x1940f0452d8a5a 0x2dce199836296e3))) (q (q (w 0x2caa5bac32b0a39 0x172c4354b2b8c9e 0x10642e64b778552 0x2dee07c843a96f3) (w 0xc601880c9001d 0x280a5bec2b111a1 0x21a41524a038562 0x3dc4a5886a96ff)) (q (w 0x116c08487c69703 0xad45544b83811e 0x2e1600c81909553 0x2e1e10a821909ed) (w 0x7e25c4c7a90f45 0x24c25c5c0830336 0x2322498c27504ee 0x3ec47248c98666))))) (q (q (q (q (w 0x6c446448e58676 0x2e3e3378684971b 0xbdc51c4b918322 0x202e228880a9473) (w 0x1ea25c9c5cb0871 0x78a47dc0ed11f6 0xbdc4fc4b9580d6 0x2e5e1dd86ee93f3)) (q (w 0x22e25ccc4310b99 0x61c27848b9889a 0x2e762f585fc9737 0xccc2bb80f71175) (w 0x2a74325867c973f 0x2e8e19989629743 0x222a486c1b11219 0xc5c27c488b87ce))) (q (q (w 0x1ae43228ba58312 0x153c2a68800974f 0x19460b886509753 0x14221a9c04d06a5) (w 0x24cc3424bab82fe 0x2ebe0778122975b 0x13d2508c49d1421 0xa0a4f8c4f913e2)) (q (w 0x26a44d14bb184ea 0x127c2c086189767 0x12cc22184e0976b 0x105c2508438976f) (w 0x192436d4bb98666 0x2ef613b80069777 0x240a360c6c107e5 0x13525dfc1b30676)))) (q (q (q (w 0x2f061ee8369071e 0xf74189815b09a9 0x2f0e22484e082b7 0x75646181d509e1) (w 0x19125e2c23703c1 0x17ea5e3c685035e 0x24da5e4c5ed08c6 0x2f2e26884d308ee)) (q (w 0x2f362f782e10bf9 0x20025e7c57f0d09 0x84c2d44bd18422 0xec5bb4bd38b5a) (w 0x19da5bbc0f7007a 0xe2c2d44bd58d02 0x279a5ebc5510bf6 0x6ea4f3c311075e))) (q (q (w 0x543224bd597aa 0x2f6e0d482aa97b3 0x145a379c6f3026d 0x15dc45f8bdd8b82) (w 0x274623e89d097bf 0x19125f0c23f0b59 0x6dc4724be381f6 0x8dc11f851691cb)) (q (w 0x2f9e02a89ba97cb 0x13325f4c17f03e5 0x1340b34beb87ce 0x15c07a812497db) (w 0x2fc602281e097df 0x16b25f9c33f007a 0x193a5fac3b9075e 0xcec21e4bf781f6)))))) (q (q (q (q (q (w 0x23525fcca190c9e 0x2ab421c4bfb876a 0x2ff62ed875e955b 0x77c0f182310379) (w 0x2ffe02281de837b 0x17f2600c69b05fd 0x2c640f04c038bde 0xac14c4b1983be)) (q (w 0xce40d68800980b 0x2f7c47e880c980f 0x1b1600986c491fb 0xdf2604c6770379) (w 0x84c0f14c0b8be2 0xa2410c855c981b 0x1eb22aec1870da2 0x1eb60c382730302))) (q (q (w 0x1872607c09f00a5 0x13b2608c5f30592 0x13b42e64c138d6a 0x964129868489db) (w 0x2ec61708bb0982b 0x17ea284c6050a11 0x271c39946058b8a 0x305e2978502938f)) (q (w 0xf45ff4c198ac2 0x10401c81de97ff 0x1d4a5ffcbff087a 0x189c3a94c1b8c62) (w 0xa1260fc75f183b 0xb941444ac19582 0x9dc3274c218302 0x31607c80c49847)))) (q (q (q (w 0xd92612c0f90879 0x13b2613c33500b6 0x140a276c6130aee 0x3e44a246138a3e) (w 0x7400b81de928b 0x692614cb150c9e 0x6c419f4c2b8ada 0x2eae2a48baa985b)) (q (w 0x65214fc29f0b99 0x2f43314195842e 0x162412985ae985f 0x4040074c318b52) (w 0x17be2f789829867 0x18024c1c1150559 0x244a462c92d118a 0x3a61ac23b046e))) (q (q (w 0x152c46240dd81ba 0x6642b2850a918b 0xc342c84c378a62 0xa5461cc8390b23) (w 0x29c0a4816a9877 0x12a454e40a7820e 0x30f62e282828293 0x2b7261fc5230a0d)) (q (w 0x30f42ff4add88b6 0x30ee3128c3a987b 0x5aa620c3350879 0x175c18286210496) (w 0xc34515424b8416 0x310e18686209457 0x92a622c5750c41 0x3ec620424b9456))))) (q (q (q (q (w 0x310629e8a209457 0x19663128c390cb1 0x30fa61cc54b09f5 0x4343454c3f833a) (w 0x98c134820a821b 0x311e0ce8b508d17 0xc0618383010415 0x2a7633b84eb1539)) (q (w 0xe12624c3ed0df1 0x14a625c4bd0982 0xda2052c1c1014a 0x14f42de41c187a6) (w 0x8dc0dd4c4d8816 0x3a0ddcb15128a 0xc1c15681150222 0x246c5458839037e))) (q (q (w 0x246e0e289828223 0x6fc06482db0415 0xc0448d82ad001e 0x4445a8892b032e) (w 0x20e4180872085b7 0x193a390c2db05e2 0x15fc30d492b8022 0x20e412281f29307)) (q (w 0x2d4610b828283e7 0x313e31883fb09c9 0x25b2628c57f0b55 0x64c143496d846e) (w 0x6e433c86b898a7 0xe2e1c5836298ab 0x1f82542c1091509 0xa440f947e188b2)))) (q (q (q (w 0xa46008864a83e7 0x3a433c19910cd 0x4060808c57820e 0xe1262cc0f70245) (w 0xe742724c5b896e 0x189c25c88b70c0e 0x317e1c6836298bb 0x2a52630c6310fa9)) (q (w 0x7e40fe82431072 0x14ec31985e8952b 0x218e43188a898c7 0x2a52632c64516a5) (w 0x263c6284a95833a 0x1842bf8b3698cf 0xce421f4c698c36 0x6d428b4c6b8936))) (q (q (w 0x2da2637c57b18db 0x18bc3f04b698aa2 0x2fb60278bec8fc3 0x31c62d783b10b55) (w 0x7be0f881ef0171 0x186c02285131655 0x117463141f190d6 0x20fe1e9883e98c7)) (q (w 0x2a540418077001d 0xd5a544ca890a62 0x2a561ba8379077e 0x16ba639c5750a39) (w 0x20ca63ac3d3049e 0x8dc4bd4c77866a 0x156a63dc2a918f3 0xfec1c24bbb9776))))))))) (q (q (q (q (q (q (q (q (w 0x2ab655684cc98fb 0x318a63fc40709d1 0xcac1b942bd857a 0xce44194c6380aa) (w 0x6dc41a4c818676 0x31ce1958c729907 0x2862642cb8f0325 0xcec45d4c8780ba)) (q (w 0x6143d64c8981ea 0x183c2a486d88f5b 0x10ec07688fc8c1f 0x322e1f488f491fb) (w 0x1d0e39e85330e85 0x4fc09d807901b9 0x191a042c0850202 0x5d455c40dd82ea))) (q (q (w 0x323661086ea9573 0x1cc614487310da1 0x1cca647c58b0a39 0x30ac2834c918a4a) (w 0x68c2834c2b8a06 0x19456743238646 0x323e1a28c8e9927 0xe1264ac3050415)) (q (w 0x6a46394c978ace 0x326628f850498e7 0xa0a64dc109027d 0x10c6174c9d8f5a) (w 0x327e02b8126985f 0xbca1cec39d116d 0xe743034ca185aa 0x328e0c08282873b)))) (q (q (q (w 0x3a652c05b03c1 0xb44a74ca780e2 0x43615a810c805b 0x2b824a7c527191d) (w 0xadc5c54ae18c62 0x2e0e15a8b829717 0x2a22062c27b0189 0x34053427b856e)) (q (w 0x8ce0da8232814f 0x7ca16dc2af05b5 0x140dd41f3851a 0x8ac3fd856e800b) (w 0x13f451183290c16 0x113c21283a10bd2 0x6ee317848d0c0e 0x442062c4190189))) (q (q (w 0xe0c0534111855e 0xc44195836e814f 0xaec22f85e88457 0x12bc24384de8653) (w 0xf7c031883288bf 0x1fee033812889fb 0x166a544c2f716bd 0x2941bb851d078a)) (q (w 0x14e1a581c900a6 0xd92052c2190b55 0x19621e2c36309fa 0x164c48344fd8972) (w 0x2e5c2c445938982 0x323e0c282868b37 0x1bca03ec07d0271 0x1db2379c2b10212))))) (q (q (q (q (w 0x6fc0fd4ca98b9e 0x2a2c17788390d16 0x32b641c82949957 0x20945bf8c730c3d) (w 0x2a6c64c4b7f893a 0x32be1a5800e9537 0x1d9a658c8390c15 0x238a659c719011e)) (q (w 0x61c39848e384ca 0x32d613b82868e63 0x48a078c0f10245 0x15243684cb781ea) (w 0x26ee19589ba9973 0x303a65dc31d0709 0x12743f54cbd80ea 0x1bde0b986f6997f))) (q (q (w 0x10b2660c58d0b79 0x330e193887d005e 0x24da3d8c7b10c0d 0x227450d4cc58c9e) (w 0x227603083d506be 0x134a663c5df0e75 0x105c49b4cc995be 0x32f2556c4cd155a)) (q (w 0x198a0e6c1cd0696 0x6140de466397fe 0x12dc051816a837b 0x172418c84f8997b) (w 0x333629088209997 0x16a2122c2450415 0x67c43e4ccf87be 0xc4c1ef8396833f)))) (q (q (q (w 0x105c49c4cd18a9a 0x153466749398942 0x1a22667cb2706fa 0x1fba669c2df05ca) (w 0x63e0c78aef062e 0x246420b8b130d71 0x1cc60747ef8876 0x303e13a82849627)) (q (w 0xaac4a28c69160d 0x3dc3da8b81066a 0x15d45ba8b8098d3 0x3dc5ed80f71652) (w 0x3356206837897b7 0x2f5266bc419166d 0x8dc5bb82150592 0x29341548b07102a))) (q (q (w 0x336607b82730ffe 0x2a44639cc730fd9 0x123450f4cdb90a2 0x1ffc3658cd899bb) (w 0x2c1c39980f704e6 0x335a365ccc70a1a 0x2a8c548843b05f6 0x5c40914cd781ee)) (q (w 0x127407b8cda99bf 0x1b2e365870c99b7 0x2dfe24e87a916fd 0xaa4022c045087d) (w 0x61c37a4ce181f6 0x338e19283848deb 0xda2365c0d50d95 0x13761e984dd1166)))))) (q (q (q (q (q (w 0xda41b3831318ed 0x31de49283649167 0x1fb448c83b5127d 0xf4595493f887e) (w 0x10ac1ef899099cb 0x10ec48c84170d72 0x26463218c089233 0xd92604c6a30635)) (q (w 0x3d464f4ce78712 0x1b2e3658732993f 0x1fb41da8417134d 0x127421f80dd0876) (w 0x10ec11f87a899d3 0x2cda49fc93f0fda 0xaac25181f11456 0x3dc5c08aa30862))) (q (q (w 0x335a0f8c0f70f6a 0x11607b8a91008a 0x31da3dac3d5139d 0x11344874aa3866a) (w 0x10f424d8ce498ef 0xb5c1794cd78876 0x33ae20b843a99cb 0x1b2c3864ced8942)) (q (w 0x24fc61784388d97 0x2f3a617c4a1082e 0xf7c2d785ad0aaa 0xa0a2aac6b9182a) (w 0x10645bd4bcf8032 0x134c4a489c896f7 0x6ac41849c9965e 0x11444874cef85f6)))) (q (q (q (w 0x104c1958b1299e3 0x13841e9839906c6 0xe661888359014e 0x2b02679c09f0165) (w 0x14ac029486990d2 0x2b063258cd280a7 0x1d544348aef05f6 0x2dec1c28ce30742)) (q (w 0xe6424a84b7095e 0x9cc01b8451091a 0x1d3c21280cb102a 0x7243f2875f00a6) (w 0x3c098813303a6 0x123422880df01ca 0x2dea029c2c10d96 0x1eb42d689450c2e))) (q (q (w 0x1d3c16f825b07d6 0x20543ac86f90e46 0x1e439d875f0ffe 0xdc09f807100ee) (w 0x177c029800f02f2 0x39406f80cb08a2 0x1ccc3658cf10d96 0x37c0728c5680a7)) (q (w 0x14e02986cb19e2 0x1d4a038c0fb12d5 0xb7436e405380a6 0x1a84203838481f7) (w 0x12343fe84e90782 0x4ce0bc863108a2 0x1b72029c6cb00a6 0x20ca1ccc7311216))))) (q (q (q (q (w 0xc4c6178b4d17fe 0xa242e582770036 0xf060c3881f0dba 0x61c36e8adb0511) (w 0x242e1dd89528ffb 0x254e06880d90c95 0x25ae2e880530ea5 0x2bba4a9c95319a5)) (q (w 0x9dc4da4adb81b2 0x12242124c2f8512 0x1f7e08487de98af 0x3162678c2e512f5) (w 0x3dc5134cf581aa 0x182c0a382f299ef 0xe1424484730f62 0x51e4ef8c4b1476))) (q (q (w 0xf4c1fb8b730e9d 0x10a410e85bb0622 0x182416e88150196 0x82c1c285690b1e) (w 0x51c55283050912 0x9fc3ab8c4b0b22 0xc2c0a3458f93be 0x163e13f858f0e76)) (q (w 0x147c54d4b738bae 0x11e44594a9b8ac2 0xd9c2678317065a 0x133e03483e91916) (w 0x316267cc5c70871 0x171c4734cfb82e2 0x37607b80dc91cf 0x5841c283051475)))) (q (q (q (w 0xc361868aa482c3 0x181c51189e50849 0x2b9420f850293cb 0x179c4f24ae58ac2) (w 0xaa42e58b108bcf 0xaec29649e58362 0x2e6c3be42bb88ae 0x14b639a87270ef6)) (q (w 0x182a39ac3110db1 0x33f61cc8b9b85ba 0x33bc3ff807112a5 0x12341cc4cff84e6) (w 0x16421ccc48d1736 0x5b443744c18982 0x27fc01988d090df 0x39c22882b11406))) (q (q (w 0x1d7c24684fc8067 0x27fe2ef875689fb 0x1d3c42e8b9b8666 0x243c215844d0622) (w 0x105c3d14d01891a 0x1ece0b787b29a07 0x325e3508c970c0d 0x15a42578ce508e5)) (q (w 0x341624689fd0c16 0x325e2468451192d 0x13ac59bcb370551 0x10ac18884f50b92) (w 0x32c06980cd16ee 0x341e07b8123024e 0x1d5a684c45f0709 0x16ec29485751606))))))) (q (q (q (q (q (q (w 0x159c4fe4ae195c2 0x34162468d05070a 0x117e22f895d0709 0x5b40b78a2f0df1) (w 0x342e48d800e945f 0x2ad41578d0d8602 0x5145178d070e76 0x27f42a484af08e6)) (q (w 0x2c24658822f03a6 0x2b820a2c755091a 0x5141c28567080e 0x1d5464b874f0e1a) (w 0x12346828cb104c6 0x27f62468a2c828b 0x5ec06a87fb0df1 0x1c3425b8c4f02da))) (q (q (w 0x1d3c24687330266 0x2b8622a895c8ff7 0x239463782791069 0x13c40c482a9162a) (w 0x1fac07b81b109d6 0x313e30884f10306 0x339264bc1b110f5 0x12343fc8a5d145a)) (q (w 0x6c4199887a94bb 0xf0c5168ca099cb 0x341e25a845109be 0x2af450484171065) (w 0xe7440548339622 0xe84215480b891a 0x343e541848d116e 0x32c091816d18b9)))) (q (q (q (w 0x311262ec48d1a1e 0x3dc5c088bb05ee 0x11341fa84de9a1f 0x344e06380ea9a23) (w 0x1006226840109bd 0x182a68ac3990e65 0x12342f34d17851a 0xfec5254d198376)) (q (w 0x345e2468d169497 0x182a68dc48d0739 0x2e1c4ca4d1d891a 0x211c40f84f10626) (w 0x10fa68fc4eb030e 0x343e07b8d0f092a 0x1d5a690c2f90d11 0x130464a4d238bae))) (q (q (w 0x19042c344c19476 0x2c0c3d186e5035a 0x6c4da8643120a 0x207c14485cb017e) (w 0xe442a4860905ba 0x61c5df884709e2 0x348a05fc4eb0c22 0x1c8c3f48a3b95f6)) (q (w 0x58264ac7550e9e 0x312c32c85910912 0x1e8c15187a882c3 0xdf22c8c8c90f56) (w 0x24e426683dd07aa 0x19144e4814b02a6 0x205414180190c9e 0x661398ce116f6))))) (q (q (q (q (w 0x61c40f8cff0ebd 0x347a692c2730e46 0x2c0c2e584170b02 0x12743a78d278f46) (w 0x1c8c2cf85f70ebe 0x1b4449c89949a53 0xf540a8814d05ca 0x11d426684d107ba)) (q (w 0x4641e082dd0c16 0x167c2fb87570d96 0x9fc3af849d0e46 0x347a694cd290e9e) (w 0xc5c250837d1846 0x211c5df8d270722 0x25ac1d5877d0a5a 0x1d8c67e88770f0a))) (q (q (w 0x17dc6928d290e4e 0x1d5413f8c950b3e 0x308e57d874e8a5b 0x27842dd83a90041) (w 0x5dc13280a10753 0x134c26783d30df2 0xc5c031801e899f 0xcd435c86450312)) (q (w 0x55c0a98479065a 0x7e2668b0508fe 0x28400f83d30751 0x5b40b986f904ca) (w 0x2c24658858d099e 0x994010415781ce 0x228c0d343a9840e 0x2542267c9c70056)))) (q (q (q (w 0x28c1d484cf0ad2 0xfa40b6858b0df2 0x1334268838507a6 0x55c23a84890922) (w 0x55e2fb80e70eae 0x293a2ddc1710e2d 0x55c386806b02e2 0x1c8c6118b7b0e66)) (q (w 0x14b464a875f093a 0xfa437c41578e9e 0x5b40bb88949147 0x2256073873b0de6) (w 0x252406980f50f69 0x4a409384d3165e 0x2254386806b02e2 0x12740ab87230e66))) (q (q (w 0x1d3c64a852d0ebe 0x11fc26a41578ea6 0x1bca3dac3dd0a5b 0x2862379c0e702ee) (w 0x55c3aa495181a6 0x269c02e864e82af 0x4a40788cb706fa 0x134c597894901aa)) (q (w 0x11d4307405d893a 0x3c659784d1136a 0x348a307cd230ebd 0x3ea05fc59f017e) (w 0x2ffc05e80f1136a 0x1cc406588e70876 0x61c59784d108ea 0x1ccc05f875e81e3)))))) (q (q (q (q (q (w 0x277c0b040bf8e46 0x2fc0b0c75f01f7 0x9cc67f881e817f 0x115421349c7830e) (w 0x325605180209613 0x10ec08d8b090e19 0x61c39880cb11ce 0x4240458a6e91cf)) (q (w 0x5cc38686f908aa 0x13340b8838507a6 0x239c23a84890922 0x3c40b689c70e76) (w 0x33a2078c49d06b2 0x11543e848e781ee 0x239c23a870d138f 0xd6459784d309a2))) (q (q (w 0xcac04048e7893a 0x20640768101087e 0x1be422a80e7081e 0x239c0b881730e1a) (w 0x3c424e859f0e66 0x254455c48e78e46 0x1a1c4d3837d12a3 0x280e5aa8a0294df)) (q (w 0x177c3ab84eb14dd 0x11d4501870d19d2 0x2cbc26984d11292 0x1cec24e83590b3e) (w 0x1c8c078873311ce 0x1c3437986f89407 0x1cec501817102e6 0x1c8c07888e70e66)))) (q (q (q (w 0x1d4c3aa8157017e 0x167c2fb87d6817f 0x5fc28440f189de 0x182416e82730506) (w 0x175c2c7841f0ac2 0x1ccc078875f0fd2 0xbe464e40f182c2 0x55e139807116f6)) (q (w 0xa0c038809d0f59 0x2761398b7b02ae 0x55e05b82290041 0xbcc65082d702c9) (w 0x1cec084815704d6 0x23a413f82dd013a 0x5cc38686f90146 0x122424e838502e2))) (q (q (w 0x23a20b0c16d0922 0x1be405183a91072 0x584399838502e6 0x1344266816d07a6) (w 0x1f5423a84890922 0x2fc39180f1093a 0x1d3c3f18a36817f 0x58612780b881e3)) (q (w 0x1d5205fc0bf0ea5 0x1ccc2a482dd0dea 0x10b20b2c6070e46 0x273a114c0e70fc6) (w 0x944091850981a6 0x7543ab425181ee 0x7562ba85950b56 0xf6411482510e19))))) (q (q (q (q (w 0x1344269882708f2 0x165624a8c428b1f 0x39c11483e7003d 0x2dec2c781710e1a) (w 0x7542ed873b0b2a 0x22dc2a483870742 0x32c43ac875f0c0e 0x94466341d58eaa)) (q (w 0x209c56f82290e1a 0x1d5c24e894909a6 0x2dec00f458f93b6 0x39c114889507ce) (w 0xe842c781710e1a 0x1d642a4856f070e 0x1c8c0ea849d0eaa 0x2fc0b2860705e2))) (q (q (w 0x207c13987e882cb 0x12743aa87330ebe 0x36433141d585ba 0x172c13982770f6e) (w 0x5c40c3881f0512 0x198a114c7550e66 0x9dc3db811b0036 0x61c40f82890b96)) (q (w 0x13422c7c09d0dba 0x75616e81d50452 0x165e2cb8c4b1885 0x198e40c87bd0201) (w 0x1be407388958fc6 0x1d3c0b881730e1a 0x1d7c24e888b09a2 0x1d641c288390b2e)))) (q (q (q (w 0x1224248872303aa 0x59605f816508ea 0xdf45ff80d10c9d 0x13dc4d283890b8e) (w 0x126c0c386d10db2 0x54426884d5092e 0x1c320eac6f50da2 0x2d40bb8055149e)) (q (w 0xfb437c80a3016e 0xa6205ac4d507a6 0x2d40b8870d01ce 0xe140ea87330fd2) (w 0x8b423a84890442 0x15241d2856f044e 0x1d643af86090c16 0x1bda116c7230eaa))) (q (q (w 0xb4214456f82e2 0x2cc05c8029043e 0x1be422a808b0146 0x5cc1e9874f0e1a) (w 0x222c1c2816d02e2 0x122424884d1099a 0x12743ac860b08ea 0x59605f8165045a)) (q (w 0x193a116c0bf0eb1 0x9cc40a807101b2 0x24dc39d86d996f6 0x11e426982dd0bb6) (w 0x1b6449b46f589a2 0xbcc16388008db3 0x1bd637a873291cf 0x296c38682510fd1)))))))) (q (q (q (q (q (q (q (w 0x134437a874f08f2 0x134c1ec8827165e 0x96447346f58ebe 0x16a42d7847f046a) (w 0x34466248e789aa 0x9cc40a807101b2 0xb74473873b11d3 0x239e2ed84970936)) (q (w 0x269646584371689 0x2692473c8e70e65 0x16543ab85750362 0xbbc3f4820b0bae) (w 0x1ec4303854911ce 0x1c8c11686f50ebe 0xb74474459582ca 0x1bd6268849709aa))) (q (q (w 0x1ccc1c285971071 0x1d7c3f486f511cf 0x165423a84890922 0x1a222cac723045a) (w 0x17042fa8b5f17ca 0x1b6420b846d155a 0x52c0a984cd07ce 0x193c3258181102a)) (q (w 0x6145bd86430d5a 0x17d613980710506 0x8d42c48a890c41 0x1bb42d485af0aea) (w 0x192c24a849b0992 0x1c440a80d10bea 0xb741398283030a 0x10e22fac6070a92)))) (q (q (q (w 0x172c3db86eb0086 0x16bc1428c21046a 0x132e26581530b52 0x2b422fac5f50fd1) (w 0xc343a7862107ce 0x1c343998a5b1896 0x15242b585f502e2 0x9ba186c75f0c0e)) (q (w 0x2d7c69145f5843a 0x17d40ab83c305ee 0x5cc37c80a30fd2 0x2fc13f8b4f070a) (w 0x239c248848902da 0xc343af84910912 0x1c8c116859502ca 0x1c3413788a682af))) (q (q (w 0x1cec67a85970146 0x1d641f683850df2 0xc3626a83d30bb6 0x28c01083050785) (w 0x165c37c826f0416 0xc340b6838502e6 0x18242b5856d017e 0x182c244847502ca)) (q (w 0x3a4518430582ae 0x165c13780b50136 0x1ccc1c285db0e76 0x11d4304856b0ada) (w 0x8b4182860b0912 0x2d605f816502ae 0x312c1258a310201 0x1ccc0b8870d01ce))))) (q (q (q (q (w 0x15ac18280b502da 0x59405f86090ada 0xde205ac75f02ae 0xbf20abc4550116) (w 0x8b640688bf05a2 0x20345ef896d117d 0x25042e28a168497 0x132c23c8c21050a)) (q (w 0x9be24e847f02a6 0xdc400783470709 0x29e45708b5518ae 0x1d3c18f87e30116) (w 0x22fc2e188fc85a3 0x1b2c1628757060b 0x178c13f809d0e76 0x1a7c11689fe813b))) (q (q (w 0x20e449b873b045e 0x274399894904a2 0xf6437c82d10e1a 0x2cbc42d847507a6) (w 0x127441384d109a6 0xf2c1c2422f85ba 0x315c57083710172 0x1f8c1e9831f0116)) (q (w 0x1be444584cd0e9e 0x2d3c2fa817304de 0x13bc2fb827f013a 0x8bc0b682dd093a) (w 0x59405a87230eb2 0x24941b4409d817e 0x1ae419a864500c6 0x296c3a783bd160a)))) (q (q (q (w 0x133423a847f08f2 0x94624e8b7b01ce 0x11d439d8b9b1609 0x3c41f3888b04a2) (w 0x1ccc0b8870d01ce 0x1c8c3ac822f013a 0x2760b280b5017e 0x8be45f85c30f45)) (q (w 0x94618f84550849 0x2f7a137c5490a05 0x11d430542c58362 0xa4078430d89a2) (w 0x1d3c37c808b0146 0x222c1c283d307da 0x11d42448491099a 0x1274186816d0c16))) (q (q (w 0x1d6424e830d112e 0x59405f80b5013a 0x2d60d88b44813b 0x2d20b2c41d11fd) (w 0x2743a9430d8aee 0x23f421a87ec813b 0x1a7219ac57712c6 0x3dc11681b90cf6)) (q (w 0x20343f6833b046e 0xf0e2bb89631186 0x107644e893b1435 0xf0221ac3e10a59) (w 0xf0624e80191a4e 0x2e414b81350859 0x2784050802b005a 0x39c178883904ca)))))) (q (q (q (q (q (w 0x73c28e402b82ee 0x28c050809f06a2 0x16d42b385690042 0x183409ac5b10b66) (w 0x1cec57d87570056 0xf0439981770de6 0x10bc1ac83e90df2 0x134423a81190e46)) (q (w 0x1d5424e84d307a6 0x2742fb859f015a 0x3644dc42658986 0xf062ae86dd06a3) (w 0xf04265c7d10e65 0x11d439182650fc6 0x1a9c35a86df09a2 0x25242698adf0d72))) (q (q (w 0x167c056849d165e 0x130c04e87550bee 0x13c42e0899c84cb 0x7fc0c18219170e) (w 0x30440ae855d05da 0x1a6436f86ed04ca 0x13442698adf0d6a 0x2b424e8949165e)) (q (w 0x1d5439185f70b3e 0x7a132c4c3013a 0xac30642ed905a 0x9ac60280b68057) (w 0xe1405183a9099e 0xac24484910c06 0x1d5c17683d3026a 0x1d54217835915f6)))) (q (q (q (w 0x1cec5bd80e702da 0x12740b986f90de6 0xae2fb859f015a 0x1d3a09acab70201) (w 0x163c073802b112a 0x167c056849d0452 0x1be43aa87230bee 0x130c04e826502e6)) (q (w 0x1574015873284d7 0xf741ea86b50dbe 0xae3aa85f70b3e 0x17141c684651329) (w 0xbb61728b490da2 0xbb439980e70cc5 0x24e4015874f0fc6 0x5640a8814d099a))) (q (q (w 0x9940b986f904d6 0x17dc2cf80ad093a 0x130c04e87550e46 0x33a44a889a68057) (w 0x134c56f841d06fa 0x12740b88949165e 0xac135c70d04cb 0x2742fb859f015a)) (q (w 0xa22015c7230986 0xbb60c386dd06a2 0xb740ae8cb90c19 0x1cca176c47505da) (w 0x1ae435382ed138e 0x1d6441383d90e9e 0x134c23a84790eaa 0xac3918b2f09a2))))) (q (q (q (q (w 0xd46015875885db 0xf060ac81530511 0x61c40f8c2f0db9 0x3f42368abe883b) (w 0x17142e582770f6e 0x5440a68b491492 0x20ec0f1803b083a 0x7541f083e70b4e)) (q (w 0x11960c383c1099a 0x2c245bd801f0e9d 0x8a430880e70fd6 0x133423a81590c76) (w 0x1c8c261809d0bc6 0x4e200fc2ed0056 0x1f8c04580e7026a 0xf9c37c87330e9e))) (q (q (w 0x4643918465003e 0xd44176817302da 0x1c4322401f8eaa 0x292413980d101b2) (w 0x4d43f4863a826b 0x126c26185e30d72 0x25c46404135892e 0x6c428c8c29162a)) (q (w 0x1fac69184eb177e 0x178c21a863b06fa 0x2b424b849b0986 0x752114c5f7093a) (w 0x127405681350a9a 0x27411484c70bee 0xd142a041358986 0xc841fc837106f2)))) (q (q (q (w 0x12242488101070a 0x1f8c584808b1032 0x39c3f58a3b0e9e 0x4d431d87330df2) (w 0x1c8c2f1822902e6 0x27400f849d0056 0x1c6200fc7550986 0x286209ac0ad04ca)) (q (w 0x2dec5fb41d580be 0x8a43db8ce08453 0x1332114cb7b0c9e 0x273a132c3e108fe) (w 0x2864091812700ae 0xd4602f893a85db 0x11e41ec893705da 0x1c340b884d109a6))) (q (q (w 0xbb62fb813504ca 0x250a232c05f10e1 0x28640918127019a 0x10d4236c37d06a2) (w 0x17dc056870d02e2 0x127424d8497099f 0x1f2a176c2ed0abb 0xbb22b3c5790672)) (q (w 0x130c04e8723003e 0x2841d4401f8056 0xbb620c843c8057 0x8b21d4c49d1991) (w 0x8b65ef880d046e 0x334c3228bcf1919 0x6b402085cb0832 0x15a646487a30f56))))))) (q (q (q (q (q (q (w 0x163e2b08a9b0c19 0x15a43a787e31415 0x7c399858f0eae 0x17dc2cf80ad093a) (w 0xab22c7c4c3013a 0x1cec17b80ed0562 0x6a40d887a9087e 0x127446487a30666)) (q (w 0xa8c3f64595815a 0xbec031858503be 0x331c24e8b7f0452 0x1d5c28f8c9902fe) (w 0x163c52d874f0b2a 0x1ae41be86b50dca 0x158439189490d2a 0x134423a8cc9003e))) (q (q (w 0x17dc2cf80ad093a 0x2b413584c3013a 0x130c04e85f70b3e 0x8fc2c2426b8e46) (w 0x170c3d4858f8c32 0xb4616886f88b2f 0x1a5c34e82c50459 0x134423c84d307b2)) (q (w 0x10ec0218b5c8b63 0xfb416845b38872 0x11d41e98759104e 0xc6a2fac4d109a6) (w 0xf9c425836300c6 0x16240ff89408c0f 0x181c19981ff9862 0x1a4c34a86a30dca)))) (q (q (q (w 0x20522c4c3e71646 0x10b439980cb19a6 0x1f8c3f4831f14b6 0x11d42bd863b0e9e) (w 0x130c2f184d51646 0x13bc24e80ad0b12 0x126c24b86b50bee 0x2f640ee46218bea)) (q (w 0x6c42d28b1516ca 0xcac39d88cb11ca 0xc7c04583710bb6 0x18ec3a787e30df2) (w 0x178c31083d307da 0x127405685890986 0x125c35c85f709de 0x2c8a310c5f50936))) (q (q (w 0x14841bc41ff83fe 0x1be43ab831f0116 0xf4c1f6874f0fc6 0x1a54372862103fe) (w 0x126c24b80ad0b12 0x17dc27785f5093a 0x134423c84ce8117 0x774151870a83ff)) (q (w 0x1c5c666817f0bbe 0x2fcc21f846d0e1e 0x170c3d486190b4a 0x16c434a85b30d5a) (w 0x11e41f383d903fe 0x17dc26884d3026a 0x9ac045855d0116 0x130c04e801f0e46))))) (q (q (q (q (w 0x127421a80ac8117 0x2742fb808b165e 0xc445d5408b8986 0x1a447a85af03c6) (w 0x1464618413584b6 0x190c2d786e503b2 0xd8c031805b0722 0x171c20c84311096)) (q (w 0x58a0ffc49b093a 0xa94167828301b6 0x197c60a827915ea 0x16bc07c863f0c8a) (w 0x1ad4376859681b7 0x39c2ca8b05065a 0x54c23f82850e66 0x2b4266847502b2))) (q (q (w 0x1cca0b1c4170b96 0x1bb42cb85950ad2 0xf741ea86b50d72 0x58e056841702c6) (w 0x39c39d82b1026d 0x18c1be87330452 0x11e423f83c100aa 0x9ae0b684cd06d2)) (q (w 0x177c39d82a316fd 0xc44135835f03be 0x147c64c850302fe 0x1e8c21d875701da) (w 0x2b40b18b4d0872 0x17dc3ac85610eb2 0x22c00f84c3013a 0x16c4d841638e46)))) (q (q (q (w 0x212c303841900c6 0x11e42c4832d0872 0x18441f384cd04ca 0x17dc0b1859f0c76) (w 0x13bc261809d0bc6 0x36a0b1c723003e 0xe440d885af03b6 0x1cec031805b0726)) (q (w 0x2c442ed884b06c6 0x36e3af81190666 0x183a0edc5d70ebd 0x125c2c481ff01b6) (w 0x1c8c24d84c709de 0x2742fb849d015a 0x58c04584c90986 0x36e0458897003e))) (q (q (w 0x30620b1c5610a05 0x1d3c3ac81ff863e 0xe12135c0db003e 0xb021c9c40507f2) (w 0x3940078a070bb6 0x1f8c2f180f101ce 0x5cc37c874f14f2 0x130c04e85e30c76)) (q (w 0x22c00f826b0b3e 0x31d4679401f81b6 0x22c00f889681b7 0x171c0a4843e803f) (w 0x1342045c7a30666 0x2caa078c49708f2 0x20a458041499902 0x1e8c0da85c7082e)))))) (q (q (q (q (q (w 0x54c40a426b9192 0x101626683c182b2 0x24da236c82707ce 0x131e26984d108f2) (w 0x2c9a267c0d9031d 0x364665455d8aee 0x15a60c682890506 0x199421c804301f9)) (q (w 0x1a5c2e582770f6e 0x5640a98479050a 0x8a41be458984ca 0x11e426983d5165e) (w 0x133c3aa459589a2 0x1f8c5b945958b2a 0xadc65645978ebe 0x182c6508146856f))) (q (q (w 0x348a2d2c27f0f62 0x13341ee83d504d6 0x18942cf85a508ea 0x3ec399426b8ebe) (w 0x9ae13580fb8ebe 0x9ac2d2c6250ebd 0x3ee2d280fb0b2e 0x1ccc37c81011585)) (q (w 0x44135c1d30cce 0x25242ca837d0452 0x2cbc664801f07d2 0x266458f45a589a6) (w 0xc441958439082e 0x23c29e837906ee 0x16943aa874f0fc6 0x33242698b2f07a6)))) (q (q (q (w 0x3ec2cf801f0bee 0x133c56080188b4b 0xbec1398ce116f6 0x1d543ab852916fe) (w 0x16c607d8591003e 0x70c2948b8b04d5 0x81c104875702e6 0x1ccc0738cad0b22)) (q (w 0x16c400f81d30cce 0x2c2207dc5a501f6 0x3c1c280df0912 0x28c04f8321063a) (w 0x1be420788a506f2 0x1f8c047853d02e6 0x16940b680fb0e9e 0x193407e40fb803e))) (q (q (w 0x1eac02084190cfa 0x1d5c46487a30116 0x7c0e9875f0bae 0x23ea07ec0fb0232) (w 0x23243d187ab0352 0x1f9439d85df0eae 0x2ed435c420983a6 0x22c2e184170cf2)) (q (w 0x82407e45918f46 0x1cca07ec0fb003e 0x3ec3f5427d84fa 0x13e420b8b348b4b) (w 0xc4427584390f96 0xddc1bc87570656 0x1cec047853d0bbe 0x2cbc3aa874f0fc6))))) (q (q (q (q (w 0x4f22d8c4d307a6 0x424608827514a6 0x1f8c39d85b1011e 0x16c60e987e50e9e) (w 0x23c29e80e71955 0x1c7c3a7873b0e66 0x3ec07e85b103a6 0x3a2d2c5a5003e)) (q (w 0x29cc53d8b6101ca 0x1d3c3f1873b011e 0x5b42d8c1d30fca 0x3ec07e85a50b67) (w 0x1f2415b40fb803e 0x5dc45e85950e6e 0x209c1f487030112 0x134c1e980fb003e))) (q (q (w 0x2bbc11484c681fb 0x9ac1398b090196 0x1d3c3ac8b5507da 0x134c07d801f0eaa) (w 0x3f607e84d108ea 0x19e404585df0f1d 0x1d1c07882b78d72 0x7c0e9882707aa)) (q (w 0x3f42698b2f01f6 0x99c5f484f881e3 0x10943af83030622 0xcd427581c5021a) (w 0x177c06f8757001e 0xfb436a86f9027a 0x1cec3ac808f16aa 0x1f943aa874f0fc6)))) (q (q (q (w 0x11d407e80f103a6 0x3ec00f84d309a2 0x3f619687ee81e3 0x2b340088b0501da) (w 0x1ccc135847501ce 0x1be41f3846d099a 0x7c0b987550eb2 0x2e4a086c0f101f6)) (q (w 0xc0e2c48285065a 0x54c0ac80e70e66 0x42404484cd026e 0x1f9439d86f907ce) (w 0x4640e981730eb2 0x3ec00f810d02da 0x105c0a4410d81e2 0x10fc0088ce107b2))) (q (q (w 0x40413984cd0876 0x2064333847501da 0x2dec0e98a731612 0xb41bc40118e9e) (w 0x33cc05c81ef04ce 0x4fc04f84cd07a6 0x1ccc080800f0782 0x4407380e501be)) (q (w 0x1d6437c808f04ca 0x5b40b9874f0fc6 0x3c407d801f0023 0x5b408685b1021a) (w 0x334a078c01f01e2 0x6406c886905f6 0xdf411487d70e66 0x17dc2b0827b0d6a)))))))))) (q (q (w 0xf544138b2f09de 0x134423c847509a6 0x3c400f88270eb2 0x2c9c1728a9881f7) (w 0x2b42ba80190c3e 0xf741ea85bf0b72 0x9b41e084cd07a6 0x158413d86f90e66)) (q (w 0x7c2fb859f0a62 0x6607d817301e2 0x199c3998aaf04d5 0x5cc00c875908da) (w 0x6600f81d301f6 0x19fc04589ff0e75 0x2cbc1ea847906fa 0x22e0e984d309a2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,3173083187703512612868),(5,1026939475719528595),(8,4868196774854671052276320359079969),(12,626443905755551645349341372471),(15,1139503072822435927),(16,62871669684270893737582734),(20,66800826099900788803485832),(21,8892267504412428337297),(22,13221855373),(24,108312298430598),(25,76472970819333440476086425),(31,8412530502476195242009),(34,314467601055266492132563820548),(41,628950013665689320725053964375),(46,2576143347552223279466818176286745),(56,391843407506776071),(62,65287897906426778783719557),(64,7969930299079226695813),(66,7969898764534845538457),(69,51080694970454580912373792),(74,5435913577717680563731221784428548),(78,9445872499601592754263),(82,508967235126427693),(83,999912927468396679),(86,141295700902000),(88,6493974569610130817159),(90,495452587550908438),(95,9445872508951200071767),(98,391843405895991315),(109,438279136289995562580731371628),(110,3579060193706555678737),(113,65288783476248604302254213),(120,76472970495040176807198807),(126,279804977723820950675779665924),(128,10268893316),(130,7969961814928219381907),(136,1139511323186765972),(139,999917878962151559),(153,139104395993241),(154,8449117736502231900177),(162,5192923329040899391451793896841303),(163,9445881522748665610420),(171,8560226109437798195345),(173,3726683708984293662752),(175,69826370846779),(176,7674566190327676338225),(177,1139543212447015108),(178,77380587498699308808331312),(199,454903698095767557),(202,10773389486384832880644),(207,127558718136453),(221,139104932864184),(222,727939572700690847966047551493),(224,114903864606728),(225,1040433780048076967),(227,127004800630824),(230,8523301086194295775367),(234,15089828488003660734473),(237,1892478),(243,833265998501306502),(248,21103563454285419167940409969057349636),(249,626455393059973521956687487112),(255,139104396026057),(258,220455974060076),(260,51082761154413473315758134),(274,1013428127551529110),(277,8560262142083442729029),(278,11732701250161270833206),(279,4685981958111276752969),(281,56628540219439),(284,30239925592079),(286,990910679036272788),(290,105015844151468),(293,15090008671576409227318),(296,125908846977177),(311,127558718357613),(317,9335137994713458876569),(318,1148557009375043636),(328,222660030251014),(335,4501446951832817950759),(347,326701480606367140415846062815313744281640),(349,1153058405952585881),(350,1121528813467279513),(354,4685981958111276490793),(360,76473007690317331773849616),(364,123709689569481),(365,9334899278644440801430),(374,47833453608979),(378,138551150108844),(384,12819292332),(385,1260124148895660961610124929438123183000715284),(386,55617339782623201728381015),(388,1031425481885515909),(390,4685981958108659130390),(391,76774980719648480066453646),(401,1044961021121699973),(404,9445854489603344867481),(423,8191327264457945718919),(424,22542136057861),(425,1035941177416278159),(446,224306412503116),(447,138553499295951),(453,418877101442646084),(457,119860794826897),(460,9445872500146851717161),(462,9445872508401713119441),(463,14497194132),(467,1035950524204638342),(468,572010484829118496),(475,38387453479846891496267846),(477,224854020571180),(478,572019280922140745),(481,314470925933374897527980359705),(482,2292135137996457148764911801876486),(487,563000534513369133),(493,1076416942568824873),(504,8892262985418631422092),(512,9445746397716005101769),(514,3579091732648782372897),(516,123709689569425),(526,30528181174660752589791238),(538,62128917159968),(559,77380587521266241588805833),(562,238713322386694149),(583,77380587521269540660576461),(596,56631425687559),(608,1153061708514320556),(611,1837530776884461600),(613,120960775823412),(615,55530236583941),(622,77681785935979920692420616),(630,1000293939306824141793743487026),(632,59380540940324),(638,1139543211976859774),(639,1049450876786745509),(644,3320765255821773938694),(658,139104932995253),(662,53331683287072),(682,980486898678163469707078221865),(686,572019281995980887),(691,508963389520404559),(692,97926717973401010606350381),(695,83572548182049),(711,906210496653181138927253831743),(712,2576121064631774437573498937720872),(713,9408879922918737887377),(715,633901773564225089589714944053),(716,391858251249369095),(717,38085258954455229361668140),(729,761192454497419297),(733,1035911484024823841),(755,77380587629359230520721593),(759,563003834994483255),(770,68726725247027),(775,1032294),(777,1085497268072390852),(785,141303955308668),(799,213856219611140),(800,463924644064911433),(801,216055242866692),(802,218254266122244),(803,184665178586136593),(804,213858904293420),(805,222652312633348),(807,224851335888900),(808,508960090381426713),(811,68726255394893),(812,9408979020803647176885),(813,3350797),(814,572024229395554336),(816,3186967),(819,101715093651496),(820,3350807),(822,3219749),(823,3252517),(825,3350821),(826,3186983),(828,3252519),(831,3350823),(832,216057927548972),(833,68726255132717),(834,217707194990636),(835,463924644199129120),(836,222105241501740),(837,132503634845865),(840,3350833),(841,213861052039244),(842,216060075294796),(847,3350847),(848,9445872508950864920776),(850,563009333827764284),(851,3252549),(852,3318085),(855,3252551),(856,3318087),(858,222657145061452),(859,1801492083522560018),(860,217709342736460),(861,218259904036963),(862,224307217989731),(863,216060880781411),(864,33853465129440271045066768),(866,22542538678277),(867,3318097),(868,454889953395154949),(869,127005673848919),(871,3318111),(872,486444288650321940),(873,3285359),(875,125907236061293),(881,140202833862860),(884,8892371098750474723463),(885,18135842856281025699545094),(888,1085493419378811016),(891,684626314707345432),(912,9334881264245931319446),(914,9371909852130196578344),(920,77380587498685011130130452),(922,887268506998317097),(929,9187527987482803634230),(977,463922444504809545),(978,463924093772251215),(979,69827377741886),(981,463922444504735766),(982,314454301432251563378183651334),(983,572025879736934462),(984,140754468700333),(985,40133852315665),(986,53331481927712),(988,34088551882774),(989,118210654806169),(990,118760746164357),(991,136901614051368),(992,101712878960664),(993,141304224751712),(994,141303955292256),(995,8302007711854148894856),(997,60480052568134),(998,14563606600),(999,119305065267224),(1001,9445854489604351270952),(1002,1153060609002873052),(1003,990861195576475748),(1004,192970331111500),(1005,8302007694811517321352),(1006,141295700902008),(1007,1148519072331514009),(1008,9335174021312796885161),(1009,14563876936),(1010,101715093667880),(1011,101708449775640),(1012,2089014),(1013,1032246),(1014,572017632124526614),(1016,101716972601368),(1017,123709555318985),(1018,999917878962102407),(1019,9445854480807251845289),(1020,1148557008301686972),(1021,9335137992516180705460),(1022,8117540225481078906921),(1023,30240126828564),(1024,3320765255823988736044),(1025,103366442524819),(1026,12147925126),(1027,1013428677844189334),(1028,69825498669118),(1029,77380661434356521475252377),(1030,572019281996005438),(1031,8523301086745796616327),(1032,77380144857964063808397509),(1033,68727664812085),(1034,32989040254996),(1035,10268876934),(1036,7969898747490334834833),(1037,4706053878899912818846272430743572),(1038,69827377725500),(1039,454896551270432809),(1040,127558718398628),(1041,68725651243059),(1042,572010484829143110),(1043,508960090515644448),(1044,38085295888482371839295534),(1045,33854018585810625662386222),(1047,108307264643142),(1048,34088551882790),(1049,18777434771313657467564969080142217220),(1050,2140029502323630850052),(1051,9298240004618901356740),(1052,139100905971886),(1053,454892702644117542),(1054,13154099221),(1055,114912320364612),(1056,563012082606932016),(1057,32989040255012),(1058,563012082606768164),(1059,463926291520200745),(1060,633901471333153050184327495884),(1062,4169401049959085973529),(1063,360328107062009881),(1064,4685909891719534927897),(1065,30240126844950),(1066,594266229667752448791673356313),(1067,563017031214399533),(1068,436889299586457625),(1070,328801260268757017),(1071,563017029805252677),(1072,495452588020785190),(1073,4612194984565687418948),(1074,436889298781020182),(1075,1139538264442904745),(1077,391858252256043033),(1078,247715573369208839),(1079,88520685461526),(1080,238708374114467845),(1081,328780366661976069),(1082,14496276501),(1083,16980353230),(1084,391851654179504150),(1085,391851654179504153),(1086,127558718095493),(1087,328785314934104086),(1088,3726571094801937383449),(1089,563000534983155732),(1090,68723168157716),(1091,68723033915417),(1092,68723168157721),(1094,29139205824534),(1095,572010484829044787),(1096,69827377766453),(1097,572010485164728352),(1100,1031445275443626117),(1101,328785314934104084),(1103,67623992074260),(1104,136901614051380),(1105,79171347423305),(1108,563017031214735452),(1109,563017031214342189),(1110,33853944789827131569438764),(1111,67626274054214),(1112,32988906012697),(1113,2048746225472978488259036617703428),(1114,127558718095469),(1115,9445872508401713119436),(1116,8892344063958369771656),(1117,495452589698629654),(1119,572024230469492830),(1120,123709488136340),(1121,60480052568102),(1122,55617266090229096805867612),(1123,38387490413869084560539692),(1124,463922444504735782),(1125,495452588557656105),(1126,4685981958109665878057),(1127,7969822201690503454853),(1128,101167217803417),(1129,77379554481080115515695264),(1130,69827377872990),(1131,77380144799411771631329440),(1132,563017031214735420),(1133,7969822190145161576581),(1134,118760410349661),(1135,103366442524825),(1136,508946894630887441),(1137,8892402600856377409681),(1138,56630687752199),(1141,118760410620057),(1142,572025879736934494),(1143,108307264643080),(1144,8302021240249378193558),(1145,69827377856604),(1147,9372026932528314458153),(1148,495452589698654246),(1151,572019282331623472),(1152,508966136420106257),(1153,56631627399206),(1154,463926292795432998),(1155,8781650092015966797969),(1156,68010194826033417657032852),(1157,33854018585804027250196524),(1158,38387564200843729929953321),(1159,139103322177684),(1160,131951059410985),(1161,69827377872958),(1162,1121528813467541688),(1163,69275071225879),(1164,299473075900492913028457381847289347358724),(1165,855785096552456327),(1166,77380144799411771899838671),(1167,9408979020254294057176),(1168,108309143920738),(1169,508929300297359377),(1170,14765162565),(1171,4612194980714644938793),(1172,125908511432852),(1173,224859053506566),(1174,563009333827960868),(1175,508960089106317320),(1176,31131795439656287464644612),(1177,1787959290313760772),(1178,4685981958111746252841),(1179,1837530776884428881),(1180,572007736318550042),(1182,495452590638030889),(1183,314470623664994976676645617668),(1184,37480722248671019093557292),(1186,47832917008403),(1187,34088551653395),(1188,69825498669088),(1189,45633893752854),(1190,14429642884),(1191,1085494517682479270),(1193,274748717414916102),(1194,463924642386993193),(1195,463926291654434857),(1196,1035883444330487849),(1197,65289669037080275546341511),(1198,139102718107849),(1199,14967038156),(1200,222652782518278),(1201,572019281996062790),(1202,1761334),(1203,1761406),(1204,68725651497020),(1205,9372085527155850346583),(1207,1761382),(1209,563012082607079492),(1210,572025879736918076),(1211,175375997321260),(1212,567488191557648428),(1213,567488191758975020),(1214,120960709107860),(1215,360328106927792153),(1216,68727664902241),(1217,572024230469156911),(1218,972895730905170070),(1219,68725651243067),(1220,8389361723),(1221,247606143699950350403966746630),(1222,508963389318750249),(1223,69827176046639),(1224,252556090025577527100190015492),(1225,454903699236519941),(1226,37480832969667857997201452),(1227,56631627382820),(1229,463901000940683272),(1231,563017029805285453),(1232,167679415926828),(1233,4132331908230449299472),(1236,69822948237350),(1237,1026939475719258244),(1238,981902929958609095),(1239,30239858483222),(1241,2804229396311381688324),(1242,2804229396311583113222),(1243,47833453633555),(1245,109414628007944),(1246,68725987065888),(1247,247725470584791078),(1248,59380540940356),(1249,1824027674583752780),(1250,1783495277937418316),(1252,14610393316863263711264),(1253,436900846203641888),(1254,55531578957860),(1255,27203708975691972105781252),(1256,563003284902903825),(1257,68726725247067),(1258,8560262142083443769477),(1259,118760410620051),(1260,83017289097254),(1261,4685981960860659916841),(1262,77078319244940828349309135),(1263,140754468872397),(1265,563005485335814217),(1266,3800421132487614603286),(1267,108308271325257),(1268,12027664488512367419431),(1269,2089231806845254059076751080964100),(1270,56631426162767),(1271,14462814868921438027822),(1272,88255311515560969450618884),(1273,68725651431484),(1274,15101305038),(1275,68725987065881),(1276,828762947890700311),(1277,563012083211083824),(1278,139103321890969),(1279,1499238),(1280,7342659926432953843847),(1282,905307647540011140),(1283,972878684850626695),(1284,508963389319012425),(1286,53332488618001),(1287,455617246613719975830416310335),(1288,455617247499303311754627047497),(1289,103912372674652),(1290,572025879736918108),(1292,1842020078028251140),(1293,232759931426677612220204130308),(1294,563012082741321796),(1295,125909182677193),(1296,77380144848956865694474416),(1297,14765719685),(1298,53332488618009),(1299,53329870921750),(1300,9445746397716005191833),(1301,391858252457369607),(1302,123709823557785),(1303,76473450434700800017309721),(1305,534838459649448171791398256708),(1306,9408924968811622957209),(1307,125908578541716),(1308,1153061708313141311),(1309,9408294388987890950185),(1310,1062977070777835684),(1311,139104932864148),(1312,6789163011584847675537),(1313,1013428677173084308),(1314,9445881507353825247377),(1315,1139543212447015076),(1317,9445818456959310561487),(1318,391847256133115929),(1319,391843406298685448),(1320,972885275678515250),(1322,139102650998985),(1323,70126220906298579530875015),(1324,123709488177287),(1326,9408979012007352434841),(1327,14497226957),(1328,9445746396616225063065),(1329,1135039063399170237),(1330,564565947324812474808181899412),(1331,81917643251765),(1332,8560320693277115883718),(1333,1085493418707771593),(1334,70126220906302428560302216),(1336,534855084371945943980223701127),(1338,120960708944025),(1339,72846340934460285912645768),(1340,125907571515539),(1342,13503584177088541343783),(1343,70125667467947571225632921),(1344,139103322169540),(1345,140204713017569),(1346,8302007711856162185364),(1347,7969880750134456926341),(1349,846777347407683732),(1350,1031424932129874068),(1351,6826115028381251993623),(1352,423386197419933718),(1353,1144046262788145329),(1354,574473699433001609407595872390),(1355,1837528577726980174),(1356,38386715538020300621275180),(1358,118478530806414892184436742),(1359,4612235519709502054470),(1360,14564270200),(1361,8117233973010708365319),(1362,1153060607593275566),(1363,2535603286540910613948541442342918),(1364,855784545857093785),(1365,563017029805056045),(1367,101167217844357),(1368,118210990350469),(1369,563012082607030308),(1370,100617462030469),(1372,436871705521192977),(1373,1139534415212748953),(1374,463918595274121235),(1378,490936345016475718),(1379,3320801288470640820242),(1380,4686036006804967399511),(1381,572025879535558743),(1383,13745237663752),(1385,3468379737510098706453),(1386,125908846977172),(1387,1044961021658767556),(1388,423386197419933721),(1389,55528894382085),(1390,68009493705636830541693076),(1392,139101979877529),(1393,125908847091913),(1394,9335174030110970650841),(1395,136901345706137),(1396,463926290647785513),(1397,1787970838340345860),(1398,3320765255824928448516),(1399,454892702778163205),(1400,463893304023654407),(1401,2039934),(1402,33539064520742),(1403,132503030849552),(1404,3800452665381587591190),(1405,3800484190580187258921),(1406,2039862),(1407,9186942475000152137769),(1408,495452590436966473),(1409,495452590638293065),(1411,391843405828882440),(1412,120959769190548),(1413,9445818456959444811977),(1414,423386199231766547),(1415,4649011904371877331020),(1416,463918595878494230),(1417,7305671852795540676743),(1418,47832447107091),(1419,13503584176538181550119),(1420,88255274414892394825711620),(1421,68725986893841),(1422,68726725287996),(1424,62127776063527),(1425,307043285955912527111399260236),(1426,999917878961578119),(1427,69826371084375),(1428,572017629976780822),(1430,38386900045993434027507756),(1431,53332622811168),(1432,2190750330704319398414422263578668),(1433,508962288599408688),(1435,2068941968090061800866585428148228),(1436,76473450488734098600272004),(1437,21762140573662811898560516),(1438,16711139382),(1439,17531416839961858464342022),(1440,508967237542551600),(1441,16711139430),(1443,572013781216305199),(1444,454892702778335252),(1445,572024230469533775),(1447,12685050031),(1448,490925348289396781),(1449,1783478785128718412),(1450,120959769190533),(1451,8117540284314414530693),(1452,572025878663061566),(1453,3210062261837581459476),(1454,30830929165428868883472390),(1455,463904850171043881),(1457,27204041026120537960800260),(1458,463901001410486280),(1459,29017540449518823783596048),(1460,37783101318059662709833774),(1461,463901001746030614),(1462,3800452665381587591193),(1463,896286152419237989),(1464,216195324652494865),(1465,77380661434357070424629301),(1466,1071984270166507591),(1467,391843405828792327),(1468,549493036447842323),(1469,51682885427219),(1470,100617461989529),(1472,391851654649405465),(1473,1013420429359259801),(1474,10773132750418941878293),(1475,55531914371117),(1476,4685936917166730846270),(1478,3800452665382795665449),(1479,161082346160172),(1480,17531343052985563626119172),(1482,328789163828871193),(1483,201764276387884),(1484,4501446958981254275122),(1486,69827377856572),(1487,38387564200843729929953305),(1488,255045269358156281734655688708),(1489,4685981958111746515017),(1490,454917443333464069),(1491,2048766033420227623070914335358982),(1492,34156176249234388490338350),(1493,125907235610661),(1494,17531453733450004876681220),(1495,247715573369307155),(1496,68723436593188),(1497,314470621930798349222781698064),(1498,572024229798355023),(1499,1013430876867526816),(1500,572013783632502857),(1501,33853944789819433645621292),(1502,25993897608793307228454916),(1503,463926292795170823),(1504,436891499951816712),(1505,68010268698601747599925408),(1506,283753167957860360),(1507,143617668984422448746939432964),(1508,68726725271643),(1509,15053106176229332729888),(1510,68726724976693),(1512,27203708975711765798461486),(1513,62129789599789),(1514,30829748429675369062522886),(1515,563017031214809165),(1517,70126220505415531538866201),(1518,67627347927078),(1519,572019281996005414),(1520,508950742586228783),(1521,14647106637931078631428),(1522,56631426015279),(1523,108311089848390),(1525,508960090515800137),(1526,999908529421893767),(1527,391835709247488007),(1528,319781964573900807),(1530,62128782958640),(1532,123616465476733266517180420),(1533,572025878461669447),(1534,1499262),(1535,391858250309730311),(1536,1765480327390117934),(1537,68726724984891),(1539,2089311044680134223620899460161575),(1540,1747451636101980164),(1541,1837538475210555468),(1542,490917101146767368),(1543,32989308690452),(1544,69825297096763),(1545,3763586205431351590988),(1546,1783487578738401321),(1547,1085497267937943748),(1549,141304224686176),(1550,141304359002208),(1551,141304223744096),(1552,29140078370836),(1553,7379161555776615931945),(1554,391858252256043027),(1555,391853304319385607),(1557,76473118411307575420452996),(1558,807160482324201356930176049158),(1561,84122774061188),(1562,69827377356839),(1563,1085493417432424617),(1564,563012082606833700),(1565,77078356138423475257122964),(1566,563000534983155748),(1567,1040457421158785193),(1568,77380144848953015792959657),(1570,1153061707239112815),(1571,1031427681043259561),(1572,79172421296209),(1574,77380144857960215047700649),(1575,631383576174908699686797123609),(1576,572019282331172911),(1577,722987208043732522256977526788),(1578,222852783928999253625931096070),(1579,139102919524548),(1580,391843406298685460),(1581,123710025187532),(1582,633902378470248623925266423830),(1583,490934695480574020),(1584,1139543212245655772),(1585,8560226109437797523465),(1586,29319956398883712532529156),(1587,572024230469533743),(1588,21103786597936816965403925563062820884),(1589,463924093772226582),(1590,495452590436704303),(1591,508963389318815791),(1592,62129655373872),(1593,574473998380395573308752715798),(1595,139103322054804),(1596,567488191758958631),(1597,38083487882363923601915926),(1598,1085491219885859020),(1599,77380144799410672119685280),(1600,31133160660864922755940356),(1601,255033179546521786635035754500),(1602,30225285519868054475153412),(1603,15089828479207433445385),(1604,495452589698260999),(1605,436889300593090577),(1607,238718270792957957),(1608,139104932995124),(1609,22541666254865),(1610,62871780490838325389951121),(1611,3800421130838347161625),(1612,1085497268072390820),(1613,7969822202790015082632),(1615,391835709717291015),(1616,105016045502636),(1617,270245118056177705),(1618,328789163828887559),(1619,689131017068421252),(1620,136902620463176),(1623,1040442028197036164),(1624,1153060607593193646),(1625,8855198339041673674776),(1626,29139474219027),(1629,119860593500357),(1630,8301967182756507205777),(1631,53332690001974),(1632,77380144830941916288123055),(1633,1044961022397055109),(1635,1892406),(1636,4685909895568966672416),(1638,127008962584740),(1639,1010197459621102680942528020553),(1640,4169419074803425943564),(1641,222105442885678),(1642,70125999545369695016329352),(1643,2069045966237253913933491984211972),(1644,30830818381368988665061396),(1645,70126220505421030774726681),(1646,139103590686921),(1647,53327991848980),(1649,125908712800453),(1650,3800421132487614603289),(1651,364833905914200072),(1653,51683154124822),(1654,69825095983126),(1655,571987392802971689),(1656,567488191759032366),(1658,391843407708028953),(1659,436896996302168089),(1660,54432134520902),(1661,436896996301938708),(1664,76472859949698566106456089),(1665,463922444773285961),(1666,9445872508951267492020),(1667,633902377437140872257697317017),(1668,77380587521266241588805836),(1669,7010591510957722321028),(1670,6789226072426266378372),(1671,77380660758732454125559833),(1672,9445746397716005118153),(1673,810731505945059460),(1674,9445872500152153710633),(1675,9445872500152489910421),(1676,9445872513349515485384),(1677,9445872508401713160401),(1678,140754468741308),(1680,14905541203348301398060),(1681,2089062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742721,get4 s2742721 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742721 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290409f84210fad 0x1be408480890412 0x5b40b987e50e76 0x74c2fb859f0116) (w 0x6407884ef003e 0x11e415b87468117 0x1344597882707aa 0xc0a07dc1d309a6)) (q (w 0xf9c266815902a6 0x1ccc0738a8c8213 0x3ec3ac81090e76 0x3c408c801f0116) (w 0xc7c53f40198032 0x22e298874f0fc6 0x115407dc53706f1 0x4646598767063e))) (q (q (w 0x134423a82d08213 0x6407884d307a6 0x115404780fa821b 0xfb408640fb863e) (w 0xf4c00c808b0212 0x42600f80f109a6 0x22c1e984050e65 0x64078801f04f6)) (q (w 0x7c08480110212 0x16cc08440118032 0x4600f80190022 0x2d5407381010279) (w 0x1d3c3f18733011e 0x22e07c8be28033 0x344459803b0c89 0xa9c11b8cf1102a)))) (q (q (q (w 0x1ed45a9808b0552 0x9cc24b849b093a 0x3c63ac83e7099e 0x7c3aa81d30cce) (w 0x56c41441098022 0x241458184eb036a 0x424086c59f1a46 0x126c24e87550ebe)) (q (w 0x432084c011092e 0x12743af84970936 0x443aa80f10022 0xd8c23a892481e3) (w 0x1d5c1f3833309aa 0x39c61d85d70eb2 0x42407887330ebe 0x3c6008849d092a))) (q (q (w 0x241434a823b13dd 0x107c61b41099606 0x51c3048b731942 0x17dc3eb80ad0ebe) (w 0x9fc277849d003e 0x44056c5610b3e 0x5c18d410d81e2 0xaa209bc36706c6)) (q (w 0x4dc21b8333162e 0x1a5435386e51646 0x125c24d849d16a6 0xccc691414787ce) (w 0x13540a3838f06c6 0x13bc2fb875907ce 0x1e6c3da81468293 0x13bc24e85f70292))))) (q (q (q (q (w 0x3c40088273021a 0x1ccc0ce88d0821b 0x4340a4c1d30cce 0x42078c01f01e2) (w 0x3c6078810d997e 0x56e09b86a716a5 0x2d4c322808b05d9 0x23941b183170626)) (q (w 0x3c42648d230666 0x30920f7c7550022 0x1b432a86430832 0xe442d780ab00db) (w 0x5c0568759028e 0xccc472836306ce 0x46400f81d30bee 0x13bc00880f10992))) (q (q (w 0x2ae691827303de 0xd8c1b3801700d9 0x522036c33311ca 0x1d7c00f81ef0156) (w 0x2ae0868011093a 0x33c440a80cb084d 0x22c15482a7046e 0x127423f8b5315b6)) (q (w 0x1f8c3aa847504e6 0x2b6055801109aa 0x252078c6250b2d 0x33c417f8569059e) (w 0x22c15482a7046e 0x1a7c32d86a715b6 0xf843aa893716a6 0x125c05684c507da)))) (q (q (q (w 0x2ac078875904e6 0x192a04ac011093a 0x20540a68cd3018a 0xdf412e8b32815b) (w 0x190c327818d0d1e 0x2b40a880d10506 0x2b6c47284eb18de 0xd2c58940ad84e6)) (q (w 0x40406f800f0392 0x29b2062cb551612 0x12441c2810d87f2 0x1d5c29580c50912) (w 0x23c0b986f9015a 0x13243a787e30eaa 0x125c24d81d3012a 0x127405580f10eb2))) (q (q (w 0x94204ac01f0022 0x3ec1e984d508ea 0x2b600f80ab0e9e 0xc7c37c8c570725) (w 0x1d3c3f1817301f6 0x2ac00f8095015a 0x5dc62484d4812b 0x21423a875902da)) (q (w 0x115400c80e71876 0x2543a786670e66 0x4424a801f03a6 0x4424e875f0156) (w 0x4424e875f0fd2 0x2561998d0e8023 0x2ae06b80cf0c9d 0x2d4c269835f087d)))))) (q (q (q (q (q (w 0x11e44e740ad8f6a 0x1344597843f075a 0xf8c29640c589a6 0x2b403780c516a6) (w 0x33432286430caa 0x48c0938b770026 0x1c340b880f703a6 0x1c32056c011003e)) (q (w 0x2b43f440c58022 0x74c2c8875e81e3 0x1720a3c0ad003e 0x2cbc0a3875f1992) (w 0x1a5202ec0c501e2 0x8b42bb869b164e 0x1741ec875f028f 0x3c405684d3165e))) (q (q (w 0x4436587570e66 0x1274078875e8023 0x2b439d40118022 0xabc076872080bb) (w 0x15406981208293 0x14f421f81fb1902 0x1eac21d874f0832 0x20e434581bf0243)) (q (w 0x6fe0a482af05de 0x48430585b50c19 0x2a2c070800f038a 0x1d7c4a48149037e) (w 0x4455a82af018a 0x134423a8b2f003e 0x131a090c05d0eb2 0x484056874d0496)))) (q (q (q (w 0xc143af414981e2 0x7c15780f10242 0x342a078c0110292 0x2ad4088830b01c2) (w 0x12743af873b055e 0x44056801f01e2 0x5400b84fa8023 0x177c0088756803f)) (q (w 0x46062817100ba 0x29e418f8caf06e9 0x1760cf8455011e 0xdd41df8ae10709) (w 0x115404780fb18ae 0x98c66040ad863e 0x67436540c59962 0x1c3202ecccd00ba))) (q (q (w 0x306c05f80f18266 0x34543aa41218022 0x1d5c672874e8293 0x48609087230e76) (w 0x6fe38483990e29 0x1c2c38b8afb0e29 0x3c20f7c70f0e12 0x1c8c39d875716da)) (q (w 0x2fc2468b0b092a 0x2fe09080111836 0x2760088c1b0139 0x522090c33310b9) (w 0x318404e87230c62 0x2bda104c09d091a 0x15d444d85bd02de 0xd9c58180cb07a6))))) (q (q (q (q (w 0x1d3c680833300d6 0x150c38687550e46 0x12343188cb10bc6 0x27405f820913fa) (w 0x1d5c04e848d18c2 0x1234525845e817f 0x2fc104c44d0816 0x1d4a04ec09d0c62)) (q (w 0x1c8c0a480bf8022 0xdf44958c2a8293 0xe241de851b0366 0x48455e884f0622) (w 0x6ce2bb8b270666 0x6b42f9825912ed 0x2f7c45f8165045a 0x341c52e83848453))) (q (q (w 0x2a0c3fc87b10ad6 0x1254514422d891a 0x1144116875f045e 0x6cc3f5424b891a) (w 0x1d3c125870d19ca 0x15140a487570eb2 0x1c8c05f85e3013a 0xf4c4178c2a8293)) (q (w 0x11440bc84e11986 0x2e8c3aa81b30e1a 0x1d3c199822f092a 0x52460f87570eb2) (w 0x2742a280110e46 0x52605f848d0bc6 0x6ce5d18afb0fd5 0x8bc24a817b09c9)))) (q (q (q (w 0xfac37c85db0ebe 0x3394427873b07a6 0x6cc3aa824b0e1a 0x1d5c3ac874f0666) (w 0x2fc246809d0e46 0x141c147842a8367 0xac438681210622 0x6a430d82f7055a)) (q (w 0x146c07687550b82 0x1cec45d8ba31602 0x1d3c2bb83331196 0x307c39187570eb2) (w 0x151400881490366 0x2fc24685e3013a 0x6ce2ba8a388293 0x17cc0af82cd1731))) (q (q (w 0x153c2a68c07028e 0x258c49a88c3164e 0x13ac60f857713b6 0x27f439941478ace) (w 0x32c3aa87310e1a 0x92e226848d121e 0x57c164841d0e65 0x2c9c39d8c070066)) (q (w 0x2efc4b189351186 0x15dc4ed854f0a9a 0x92c60f870d0eaa 0x1c8c1ac80110eb2) (w 0xce04e8149017e 0x1d645418549189d 0x49421b82288497 0x24d4461816503b2))))))) (q (q (q (q (q (q (w 0x92c3af857712c6 0x243c065848d0e46 0xcc3ac8149089a 0xce3aa809d017e) (w 0xcc3ac81470ea9 0xce391809d0022 0x2761bc804b06dd 0xe120a3c22d0e19)) (q (w 0x337401941659a22 0xce3ab8149017e 0x4460d87fb1a09 0x3c607880be8293) (w 0x247c3a78ba30ebd 0x114407887590eaa 0xf942d441d9817e 0x2c4c4008ba90df2))) (q (q (w 0xa14007818d05be 0x31bc06580df050e 0x40439d8add04e6 0xcac0d48b8302f2) (w 0x159c4b188c3164e 0x15dc275848d16aa 0x8a63af87550eb2 0x247c11486670031)) (q (w 0x74c22881d906b2 0x3c405f848d0066 0x185c3af40198e1a 0x3dc5c08d0f0f56) (w 0xc1c12640f18666 0x3c439d81450152 0x6a40a48cb104c6 0x1d3c58189050aea)))) (q (q (q (w 0x12340088c1b0066 0x2a63aa8019017e 0x2a40088c1b0411 0x185414f40a9817e) (w 0x5bc37e40f19652 0x1cec07b8c5c8293 0x76600887530bb6 0x12543a78401116d)) (q (w 0x7643af83c31746 0x1d4c246875903a6 0x3152104c7550022 0x8a62d48b210a9a) (w 0x246c08a81f305b5 0xabc070800f00f6 0x5b444687330222 0x8a41e984e116ae))) (q (q (w 0x6a4078844d0e76 0x10c43a7832b0676 0x230c5938495086e 0x15dc1e18ba312c6) (w 0x13ac2b38209183e 0x1d4c3ac8755091a 0x74c00880190152 0x252c58840198066)) (q (w 0x3c603089928153 0x7ce07a833b087d 0x2e82104c4191619 0x3182114c333157a) (w 0x51c3af422d891a 0x92e0088c1f017e 0x62126c5370159 0xa8c28d424b8496))))) (q (q (q (q (w 0x1d642bb82659176 0x8b4126874f0666 0x92c38680330032 0x6a45544267817e) (w 0x1d6439d85770a36 0x8b4126874f0666 0x99c38680330032 0x99e05f824b05ee)) (q (w 0x186c2e08b010e9d 0x8b412687590aee 0x99c38680330032 0x1d7a125c24b017e) (w 0x307c3f5824d9a1e 0x185c45d42678022 0xccc07b8a4d0f56 0xf7c030836684d7))) (q (q (w 0x6e433b86950c86 0x146c2e0861b046e 0xef46448b271602 0x99c13587590aee) (w 0x8b40e98333157a 0x287c3a741b9817e 0x2fc24681b904cf 0x1d3c199824c8373)) (q (w 0x1d7c2ed8a1f0e76 0x2fc2468011183e 0x10fa126c0190496 0x3dc5c088bb0c2e) (w 0x3841788d0c84d7 0x2a3455a8c47055e 0xccc13587330e76 0x123412682670372)))) (q (q (q (w 0xcc00c824b017e 0xc5403083648033 0x129c58786cd0c86 0x22ec21f84170772) (w 0xccc07b88e510d6 0x643ab4033957a 0x6e6313880a8033 0x14a07ec0fd087d)) (q (w 0x442f181330372 0x14e05f80190d96 0x14a0dcc0bf13fa 0x28ba125c0bf09fa) (w 0x1ac49f8127092a 0x9362cf87230e9e 0x1d3c12680d316b5 0x64286824b0e46))) (q (q (w 0x6e438680f7091a 0x3404391424b817e 0x6e4386824b0e76 0x2d6c3a7424b817e) (w 0x238c37c427b8e46 0x16340e5889b02de 0x1cec65887230e9e 0x6e400c870d04f6)) (q (w 0x2fc24680530c62 0x1d7a0e5c24b0196 0x307c38680f718ba 0x92e0dc80bf0022) (w 0x200412c81830435 0x52c49c8cd11752 0x49c0a88153029e 0x2d6c1de82fb05f2)))))) (q (q (q (q (q (w 0x1d6407b8bdb00d6 0x1c3439187550e9e 0x151c0dc80190496 0x620e5c5e30396) (w 0x72c125c73b0bbe 0x2584439864a8397 0xa7e0dc870c84f7 0x2cc1b8821f0059)) (q (w 0xd2c206809f0172 0x1c8c032800f0df2 0x2c1c62c805502da 0x31dc06580e101d2) (w 0xade05f844d0032 0x4540e68c930df1 0x3a4391800f0e76 0xadc63b80cb01c2))) (q (q (w 0x6e402980190e1a 0x3120dcc0bf0396 0x14c246814507f6 0x18c400c81b90a52) (w 0x7643af4145817e 0x4460f8145053e 0x185c2bf81f08397 0x2ddc022864f199e)) (q (w 0x48c0938013019a 0x6428680f7077a 0x5143aa874f0eb2 0x6e40e9829f0396) (w 0xdf4551864e839b 0x52c066893919a2 0x47c0698153029e 0x19fc002864e829f)))) (q (q (q (w 0x1840228617199e 0xef4634812516ee 0x7340a7804581ee 0x53c088873a829f) (w 0x1d543a78759077a 0x2fc24680190a1a 0xa7c0dc81d300a6 0x331a088c1cb028a)) (q (w 0x1d543a78759008a 0x5140e581110196 0x74c00c850d053e 0x102c06240458372) (w 0x1832062c52b0c62 0x2a4c2a4880f051a 0x15d41e983f50b52 0x1ec28e8377123e))) (q (q (w 0x3a4007834b0392 0x31463b875901c2 0x64022852b089a 0x6e402980bf091a) (w 0x7dc14581fa808b 0x1834280829880a7 0x46460e8146818b 0x6400886cb12d6)) (q (w 0x24944bf4111808a 0x246424a84e507a6 0x1d7c1268759077a 0x49c069816d0bae) (w 0x1c3403580f716b6 0x27f4246850d0e46 0x51600c80bf0222 0x8432283870d71))))) (q (q (q (q (w 0x78c0ef824f035e 0x20e4050829702fe 0x1be449c829505e2 0x34c0b681530296) (w 0x49c3d984dd019a 0x1ac07b83bd16b6 0x1c8c38682c30eb2 0x178c0a28631183e)) (q (w 0x4444fe848d0022 0x1c32008c29d017e 0x44065872316b6 0x92c05f811113fa) (w 0x44405f40118e9e 0x2dc02a81c08043 0x9840bd80a100a6 0x70c01687b30df2))) (q (q (w 0x3dc18882ef1072 0x219c54680c50e76 0x7da029cc3f0a46 0x1be402a816d01b6) (w 0x3dc3d98b0718b2 0xb40e485df0e76 0x14c06580e1001e 0x67c11687590e1a)) (q (w 0x15242468c3f10ce 0x27f4291819d0a0a 0x11405f80110042 0x2fc24682670032) (w 0xd2c1b74011808a 0x315c070800f05b2 0x2fc246844d1212 0x1742b680210346)))) (q (q (q (w 0x333418f85210a06 0x4600c80450022 0x1d6200cc62d0eb5 0x2bec3c84021845e) (w 0xb600887890e5a 0x1f4c3ab8afb0ea9 0xb63a7802d08ae 0x12743ab80210e9d)) (q (w 0x1f743ad87c30043 0xb400cc0190bee 0x254c40f402d8022 0x2bf43ad40459692) (w 0x1cba016c011005a 0x1ca4392872b045e 0x1d52029c42f0e4e 0x2bf439187571846))) (q (q (w 0x1c32016c02d0a86 0x1274117405d90b2 0x1c8c016805c8143 0xb6399874f0ea6) (w 0x1763188133037d 0x11442468d1b14c1 0x1e7c5d18796816f 0x18bc062c789017f)) (q (w 0x44228891f016e 0x36e2f381ba816f 0x2dc38d81118c5e 0xb4246801100ba) (w 0x2de68c872c80bb 0x1e22099c6310022 0x51631880110732 0x4cc0a286311a31)))))))) (q (q (q (q (q (q (q (w 0x2e8c3cf4133805a 0x4467287490bb6 0x36c00887890f2e 0x2de2468011016e) (w 0x2dc31786270189 0xb4008805d0266 0x174088879080bb 0x176016848d0022)) (q (w 0x4402e81110ed1 0x1ce202ec02d091a 0xb4246805d0222 0x443ad402d8022) (w 0x2de016852500bb 0xb42ea82bb03dd 0x14e2e78052818b 0x325c3a0884d0e8d))) (q (q (w 0x1742ea80c500a6 0x4400c8333016e 0x1754527874480a7 0xaec2dd871700d6) (w 0x1df40088791005a 0x4400c80530e52 0x345c48740198e9e 0xb402e844f0376)) (q (w 0x2fc3c8402d8032 0x18c431387690f12 0x4400c802d0c5e 0xfa40b984d28033) (w 0x14e0b884d2805b 0x6600c85d100b9 0x2de2f982f90c39 0x191205fc0e90611)))) (q (q (q (w 0x6ac5e340c581ae 0x191423d86b881b7 0x12bc24284e08223 0x1e2c378876a8267) (w 0xe442ad41458f06 0x27b41d78cf8828f 0x36c49982a88297 0x53e13980cf01ae)) (q (w 0x104a0cfc1b51185 0x6e61c083830d42 0x6e42058a1f0739 0x138c0bd84df090e) (w 0x443a841b9890e 0x1841398bbc837f 0x48c09482850072 0x70e25581b88383))) (q (q (w 0x48a0e5c2eb12f5 0x21ea0e6c1270026 0x328a0ecc1b70676 0x5cc4de41ef85ce) (w 0x4d61f5813483e3 0x8b61dd86e10abd 0x26242ff85ed16d1 0x84c0ee424b8902)) (q (w 0x17ea126c18309e2 0xe3c1c5424f88fa 0x99e3ec84a484c3 0xa2e21684750c01) (w 0xa2a14fc05516c9 0x2002145c31109e6 0xcdc28d42b78766 0x122c46942bb836e))))) (q (q (q (q (w 0x1ebc4fc88ba859b 0x268412e42cf8aee 0x57e17c815e85a3 0xb6e28b89e90a29) (w 0x2eda176c47713a5 0x121427142ef87a6 0x112c085880685e3 0xc0e23a882285ff)) (q (w 0x237216dc6af05b5 0x14cc41b43078196 0xc2e2a586d08613 0xc4c07b81d91065) (w 0x152c27584f5062e 0xcd6240865083b3 0xcee17480d51105 0xb8c1758c671001))) (q (q (w 0xe0646c848308f6 0xe0e20b8bc90871 0xe1e1f384970999 0x29e25b8179014d) (w 0x20da1c5c5c30879 0xbac2fe439995ae 0x10a21cec3bb16d2 0x2d2c1c043c181ca)) (q (w 0xe062a585eb11e6 0x1d321e1c0cf0c85 0x13fc21443e399ca 0x208c40f43e5873e) (w 0x11ec241880087d7 0x8a2202c2e305d6 0x1352114c06100b2 0x107e1ee841388fa)))) (q (q (q (w 0x108606a82e90511 0x1102215c2e91879 0x266a218c3c9079a 0x33c062445f80d6) (w 0x11b62458c7e818b 0xdca23cc05910d9 0x2d7203ac34b00ea 0x154c300434b8766)) (q (w 0x155c4da447f85d6 0x133e63d82a6890f 0x137635c811112d1 0x338a279c3890635) (w 0xc841e044bb8976 0x13d607084268783 0x13e6108820f0511 0x29a227ec1bb0eb9))) (q (q (w 0xc9452144ff8a66 0x1fcc18f83088a03 0x14560bf84f08613 0x1a1228ec48b0709) (w 0x12745ef42db85b6 0x2600480ea8a4b 0x153c47f820f09e1 0x14b612d8b708a53)) (q (w 0x224a2a1c2590b5d 0x26022a3c48102e2 0x153e2a4854d8bd6 0x157e03080590c89) (w 0x4da2b4c09f02cd 0x1034522456b8d4e 0x16362c7861c8b13 0xf5430c83b506c5)))))) (q (q (q (q (q (w 0x18944ef458f893e 0xda401e83408b23 0x304563434186c6 0x85427d40c188ce) (w 0x26006800889f7 0xc6212803108e5 0xf0a239c9c51391 0xeb40a543c381ae)) (q (w 0xb5410e82448297 0x105c20c83c4843b 0x35c00a87fe848b 0x35438842d590e2) (w 0x304411f8b96878b 0x128459387a70b1a 0x5c18c45958bd6 0x165e07082988633))) (q (q (w 0x3c0d1887d001d 0x1696248860c8347 0xc7618e840306f1 0xee01e803b10f1) (w 0x19122d8c0d5159d 0x28aa2d9c351193e 0x29f43e545bf8b96 0xc5462f45f59206)) (q (w 0x1a24130864b11e6 0xa9218ac583118e 0x10cc13c85ef0a1e 0x251405484a1062a) (w 0x10ce47283330f4e 0x2dec3d184170629 0x239421982f90c2e 0xe3456243158666)))) (q (q (q (w 0x23521c6c26111e6 0x32f2219c7a7047e 0x122c200450f82f6 0x17be3178d1c8803) (w 0x13fa303c44d0fe5 0x17942f344ff88a6 0xc2622983088bcb 0x8a22f3c0cf1969)) (q (w 0x2044424422980d6 0x18561fd83d08c13 0x163230ccc130b99 0x302c377837d0942) (w 0x2e7410b88428c3b 0x17ac1ce462185ce 0x81c17a439d86fa 0x17b423185fe85eb))) (q (q (w 0x18ee4df81dc8c4f 0x8fc2d083b11215 0x1e9c46a84cd118e 0xb2c16482a68c9b) (w 0x21ac1a5843a8597 0xecc5fd434b81ee 0x5440a9881c8ca3 0xec41d788d48cab)) (q (w 0x8dc11f851a8763 0xd9c27983648cb7 0xbc625782f089e7 0xf342b982070b39) (w 0x13fc0f688491882 0x181c20585d11172 0x17843a543cd8a76 0x197e2428a1e895f))))) (q (q (q (q (w 0x9ac24e85130fd9 0x127457c466381ee 0x614327466581ee 0x19ee29383568cef) (w 0x1ffa01dc0390075 0x131a33ec84312a6 0x19fe322864f16a6 0x2e22345c4851459)) (q (w 0x1a5e199849d141e 0x4a234cc961175d 0x104a0eac12303aa 0x126c24b837d126e) (w 0x102c51a44139796 0x15645c38b9c8d43 0x13440a6881c8d47 0x53624e84771272))) (q (q (w 0x146236ac49d0865 0x339c1b346d9835a 0x1b9437386950abe 0x18ac58546dd8b0e) (w 0xc4c32b83688de7 0x1c0e2e489548deb 0xd2385c55f024d 0x120451240358642)) (q (w 0x1c6e0a5837c8e33 0x1c7e23e899f0999 0x5e00b801d03c5 0x2a420f1c5530a85) (w 0x126c26645438cc6 0x1240e8466387b2 0xec0308b368e43 0x213c1b389af0b96)))) (q (q (q (w 0xcb45fa843d136e 0x84c168472581ee 0xd4a109c5a90b5a 0x6ac31d42d18796) (w 0x18ee25a88d686a7 0x60c12b80930435 0x217a049c559170e 0x5b40b44183871e)) (q (w 0x86e5e0847282d3 0x17cc13c82f905a5 0x17ce00d8aec84af 0x21fa2dfc5bf00e1) (w 0x86c44d80d31266 0x123a10dc06b02e2 0x4ac467448f8c62 0x288c007412b825e))) (q (q (w 0x1c02394c4f5025f 0x24cc4e240dd81ba 0x1ffc08e81de8e03 0xbe407780f30f5a) (w 0x1cae0d8883116d6 0x160c0da82330481 0x24ca396c2fb0472 0xb844c3472f85aa)) (q (w 0x1cde328843e8e63 0x10b239cc47507d5 0x10b623a85f90e6a 0x1ee415482371905) (w 0x122c11e45f984e6 0x1cd60898224847b 0x31923a4c34706dd 0x12044114769819a))))))) (q (q (q (q (q (q (w 0x1e623b5c88705d2 0x9dc5bc47898022 0x1e461748b9c8f17 0x11e02480470559) (w 0x1e42024c44d0479 0x1a6c17e423d8a92 0x1ea610b82888d37 0x19323d6c2e7173a)) (q (w 0xb8c0a688f30e3e 0x12042f5881d05d6 0x8e011800e829b 0x1dba326c0110ee5) (w 0x3fc09247b18022 0x1ee603285b08f6f 0x1e9c34dc6810d35 0xa14067898a8f87))) (q (q (w 0x1f462ee87508f93 0x10b23ecc44f0ea5 0x61c49686d10196 0x1f762a58927085b) (w 0x104a39cc7390ff9 0x12043ae47e383aa 0xfe01f87328fcb 0x1d423f7c06b0249)) (q (w 0x125c67540198032 0x1fe62a588628fe7 0x2cc23fdcc330275 0x346c27447fd970e) (w 0x11ac1694807891a 0xb4e1dc890b1056 0x9cc1a980710089 0x23ac3994045830e)))) (q (q (q (w 0xd34085898488d7 0x164e1a28592869b 0x152c352828b1089 0x281c07187fa8517) (w 0x39c39940e382ee 0x2cc10f809a81cf 0x17c4133409b8172 0x23642028a148167)) (q (w 0x15f45b440b98bd6 0x10163498c08843f 0x17f2349c2e90bf9 0x1a123fdc2e716a2) (w 0xae4399480b829e 0x20464768756901f 0x20a63ae88238ba2 0x1d7c3ae84951045))) (q (q (w 0x22da411c7590b9e 0x11642468a1f12ba 0x208c317874f105b 0x313425b859c9047) (w 0x2d3c1d388b903da 0x1234213860b0012 0x245415e85d10ba6 0x182e31984590fee)) (q (w 0x91c10385731441 0x18240f68a76840f 0x16720f6c40b0b7a 0x1ec37881ed040e) (w 0xf341d383c70c0e 0x116448a860b0ba6 0x18cc29d85cf0ba2 0xdd20f6c74f1046))))) (q (q (q (q (w 0x152c5b7808f1242 0x1f14184875509d6 0x1c343e087d30fc2 0x17442f1859f0eae) (w 0x116429f84c303a6 0xaf438642078e9e 0x173c3af82070eb2 0x6e631781b8840f)) (q (w 0x91e15c80e1052d 0xaf6349854b0ea9 0x29342a985511531 0x1d6441486930942) (w 0x81c39987510e76 0x17ac2fb85d30baa 0x12141c283ab15e6 0x9c40fd43a78916))) (q (q (w 0xbd4111809b03a2 0x10a414a824706d6 0xae45578805001e 0x175429f85d1074e) (w 0xd1c1fa85f708b2 0x12141c283cb0e9e 0xaf43ac409b8916 0x1fdc399830903a3)) (q (w 0x17dc22c809b09b6 0x26e3a78af30bd6 0x200a123c5eb03a1 0x91c39982b91426) (w 0x13fc4ea807b001e 0x26c23a853f06ee 0x122c242838507ea 0x26e3a78af308b2)))) (q (q (q (w 0x13d43998a1f03a1 0x17ac043807b001e 0x197c16c837883a3 0x67c05c4247863e) (w 0x1d5440885770946 0x1d5c3a8873b0eb2 0x17542e881d1048e 0x26c29f85d308b2)) (q (w 0x1cea04dc74f15e6 0x1fdc39980b99112 0x1754103809b0c66 0x59204dc74f08b2) (w 0x18bc24681b90802 0x11640f6809b0eba 0xc4213409b8e9e 0x106c32241658912))) (q (q (w 0x338c21241b98b9a 0x7b65f6835683a3 0x1ae2123c8df0e65 0x1664322898b0aae) (w 0x170c2f680d101b2 0xf3c2ff88150c02 0x22ba138c27305d2 0xba413885ff075a)) (q (w 0xaf61e78c788573 0x492184c9af17c1 0x1cca1b5c06101ae 0xbec1ce43a78fe2) (w 0x244c0af8bd70946 0xf362f58b2711aa 0x29c21fac1130881 0x101c24743438686)))))) (q (q (q (q (q (w 0x101e23a88828803 0x1fea03ec17700f9 0x263c2d6441b8b96 0x25d43e444598afe) (w 0x17ac45582e104ea 0x9ae199826a891f 0xda210bc21711fd 0x10f227fc18307be)) (q (w 0x196c12286190186 0x27ec1af83610c8a 0x260c22c855517ae 0xef42f5857f131e) (w 0xe72061c06300b6 0x30c5b488f30906 0x1a7417e40c3877a 0x78c34282050116))) (q (q (w 0x1e9c219843b06be 0x30c20b84a10872 0x65c39940c380c6 0x81614b8732832f) (w 0x1cca122c2b30e65 0xa6c39942978532 0x3ae13f80ea8533 0x1cca070c0e10e65)) (q (w 0x3a4399428d851a 0xa3e147873281d3 0x1cca0cdc19b0e65 0xac4399429b855e) (w 0xac613f82f2855f 0x1cca0cec19d0e65 0x9fc15f41a18342 0xafe13f82c08567)))) (q (q (q (w 0x1cca0d2c27f0349 0x2c39942c18f76 0xbce3de87328017 0x1cca1b0ca2d0e65) (w 0x299439945559576 0x167655887328ae7 0x1cca304ca750e65 0x2014399460b95ce)) (q (w 0xa4e14987328c33 0x1cca349c27f169d 0x1964399469d918a 0x1eee62387328cb3) (w 0x1cca14ac2950e65 0xca43994085810a 0xc8e19187328653 0x344a365c27f0d95))) (q (q (w 0x13d439947bd84fe 0x1f264eb873289eb 0x220d1c1a30e65 0x2fc399400984fe) (w 0x9fe3458732817f 0x1cca345cb7d0e65 0x165c39947298e52 0x4ae09587328b2f)) (q (w 0x99a071c0e30e65 0x17ac30d87a70772 0xec432883668e67 0x1f8649981248fa7) (w 0x49a3f8c0670b61 0x33bc5d647f78caa 0x323a401c2730552 0xbe4401480581ae))))) (q (q (q (q (w 0x200e0c281811062 0x2f42408c5e50bd1 0x16ac5e482c9131e 0x23544898b9d1696) (w 0x9c2411c5eb17ae 0xae426642718902 0x9c624082710936 0x74215cc5cf0eb5)) (q (w 0x12c0d141d18886 0x20a63e4836f06f2 0x20be06d8ca50c95 0x152c2a98b8f0329) (w 0x20ce0728898832b 0x1ef241cc54b1045 0xc41c248459446 0x112451187bd044a))) (q (q (w 0x23c41c240318c0e 0x212e1a48449044a 0x8941c284ab0061 0x112400684f5018e) (w 0x1124097400d8c0e 0x212a006c00d14b2 0x2d5406f800f021e 0x1124213800d0c0e)) (q (w 0xc61748882801b 0x122c24287350709 0x2c94011412f801a 0x3a011c42306e2) (w 0x8c214832114b2 0xe1416c89ad0962 0x3424584850892 0x31cc21f400d825e)))) (q (q (q (w 0x3dc5ed86171522 0x4be38182a48047 0x1fe44c4801d1721 0x244a112c54b125a) (w 0x12bc3bb42a59532 0x1cec2f081be8847 0x443ae44238846 0x108e17d84230893)) (q (w 0x232a097c1b1025d 0x12be09782f7188a 0x692381c1811819 0x140c214802f044e) (w 0xe542ad47358a0e 0x213645082049097 0x8fc41843e587ca 0x94c2d688318476))) (q (q (w 0x2f340c3884a90b7 0x2eb2425c2011762 0x17f242fc2df05ca 0x120401848638b8a) (w 0x124e1cd849290cf 0xa1437585c91319 0x1df43bf82e91842 0x6fc1bf48698e4e)) (q (w 0x2832436c39b082a 0x219c3cc870507da 0x1e6443487828f33 0x21b41b8834710ee) (w 0xe1201bc03708ea 0x197c24582d912b6 0x3c03c8251063e 0x1e6622a83c114f2))))))))) (q (q (q (q (q (q (q (q (w 0xa21fcc3f912b5 0x15a2014c371009a 0x124c2378471020e 0xfe443b81770052) (w 0x1e40658455006e 0xde2908a568053 0xdc443b846f0925 0x43c1a483430882)) (q (w 0xa6014807908aa 0x2be09f80af03f5 0x2bc087c13102cd 0x13420a846f08e2) (w 0xe6c249804f00a2 0x2b407d837506fe 0x28dc23580290a6e 0x3c3cc8079006e))) (q (q (w 0x94422a83c114f2 0x43c5034029863e 0x10541c2846f08e2 0x28dc1df804f009a) (w 0xf0453c800f0f32 0x136128839b08aa 0x1341ba85330eb5 0x29e4007802900f2)) (q (w 0x13618f84550782 0x1e74027c0cb10cd 0x14cc1a3878110ee 0xa4026837906e2) (w 0x29e400780790f32 0x28dc1e0831f08d6 0xde2014c25108aa 0x5b40f6404d940a)))) (q (q (q (w 0xc40a2405189aa 0x11c4244834900a2 0xe1401b837508de 0x32c1ac84ef00f2) (w 0xe6c1e98475146e 0x14bc02683f704a2 0x11ac0148a790782 0xf04007831f08aa)) (q (w 0x1c42014ca7908aa 0x1c72018c7770ed6 0x1c4a01bc7050b62 0x1352026c6fd0b62) (w 0xa43b580518dee 0x13402a8029006e 0x103c1fb83850912 0x1541e9839b0816))) (q (q (w 0xa418f837506de 0x1d2a01bc4750a5e 0x32c2ef87ff10ce 0xd5c666817f146e) (w 0xdc217801106fe 0x315c1c2404d8986 0x1e6535831f14aa 0x1c74056c1711035)) (q (w 0x24a4065804f00f2 0x11d42978029063e 0xf140568710809f 0xa418f804d009e) (w 0x1ec2026c4750a5e 0x5fc210404f891a 0x1c4c1bf8357199a 0x13c01b80290f06))))) (q (q (q (q (w 0x136c0b3404f809a 0xf1c1e583c90b7a 0x694064838503d2 0x9411380eb0f7a) (w 0xc7c2838503146e 0x197c205852f0052 0xdc02786f10916 0x1e1411e8502804b)) (q (w 0x14bc006831f0bb2 0x9400680790f06 0x22443cf4025809a 0x174c2ec879d0f02) (w 0x1360128079001a 0x1cd2012c0250eb5 0x14bc18f83590136 0x158431685b6809f))) (q (q (w 0xdb41e4804f06fe 0x942e88a9506ae 0x14bc18f8037009a 0x940048a36804b) (w 0x2618f84250052 0x961c283f70e91 0xc7c00487c9001d 0x94201809c806f)) (q (w 0x24191831f006e 0x14438940258a5e 0x1bf46498726806f 0x20840ce8037144a) (w 0x11d404e83d3081e 0x3c51b84250196 0x1f2419180250cbe 0x14bc014831f0012)))) (q (q (q (w 0xa42b784d48013 0x58c20783d30fca 0x11343a9852f063e 0x11343a940258012) (w 0x68428540378012 0x15343bb404d8aca 0x152401b8009088a 0x153c01b404f8ac2)) (q (w 0x1fb4289879280a3 0x3dc66d8ad910a2 0x13c24e80510e3a 0xdc29780290ac2) (w 0x77c6318518809f 0x13c28140518362 0x1c5a027c52f063e 0x335a03cc70900a2))) (q (q (w 0x2c54154805f0b96 0x36a04dc0f703be 0x17fc2fd82cb0432 0xe2c3228b5308fa) (w 0xdcc195843f136e 0x6bc07b805500be 0x2742dd8126813b 0xd6402887930136)) (q (w 0x942978029063e 0x1c8c07b8011006e 0xa4297802500f2 0x93c3c94051863e) (w 0xaa43f985110696 0x17042e480f710d6 0x2bd45e840798b8e 0x17f40ee847d08ee)))))) (q (q (q (q (q (w 0x6c43d283530bf6 0x1e438487170e3a 0x171c2cc85030a92 0xd6402885c90b82) (w 0xa401b852f063e 0x5fc28340518022 0x76c297831f00a2 0x11143a84051809e)) (q (w 0x14602880798012 0x9cc0bf82bd0505 0x9c438e409b833a 0x6dc1e18c00813b) (w 0x2b5423a809b0f26 0xa0c11b82c90bae 0x1ffc0658a4d10a6 0x13c3af817f0022))) (q (q (w 0x14bc410819d04e6 0x27403c80f700a2 0x1e40088821033a 0x14bc014805103a6) (w 0x11140df404f806e 0xc7c60b40518012 0x1d7c479875c80f3 0x11d4027873b0bb6)) (q (w 0x1e603c854900a2 0xda027c04f0e75 0x13bc3eb409b8ed6 0x26c30880790b3e) (w 0x26c433871c8137 0x7fc06580370052 0x27644782868137 0xab2018c0310656)))) (q (q (q (w 0xdcc0f581e50602 0x9401480c70062 0x5fc00484450196 0xdc04d875f0ac2) (w 0xc7c2818565034a 0x14bc0278821005e 0x14bc410802f001e 0xcac04e87508063)) (q (w 0x694018807b06e6 0x5fc017875f0aca 0x14bc18f88210a06 0x26c0658037004a) (w 0x1e456a8009088a 0xc603c8ad4805f 0x1541478a0106e5 0xc0408a81290a0e))) (q (q (w 0xc7c297804d004a 0x13c01b81710196 0x1c7430c802f0062 0x96018802f0052) (w 0x176c281854f0ebd 0x13c01b831f0a5e 0x245508051004a 0x962bb87ec8013)) (q (w 0x24a42ce80e1001d 0x16cc06681d4805f 0x75464f80aa8063 0x127401240378826) (w 0x13624e814c804b 0xa2a027c4b90de5 0x3dc17e405185ba 0x187420b869f0876))))) (q (q (q (q (w 0xf432740799056 0x11645908bdc8137 0x8c45ee409d8aee 0x17141e740ad931e) (w 0x31e10c84fa815f 0x186c30f84690949 0x3ae41786888193 0x14ec487886f100d)) (q (w 0x6ec40887c1151e 0x1d44246844f0c5e 0xa740e983590eb6 0xd6400c40fb837e) (w 0xccc257401981f6 0x1ae4360856a81f7 0x160425183b6821f 0x272c1be41158762))) (q (q (w 0xeec4a487b51386 0x21d42ff41458d12 0x58e3dd8722829b 0xda41b180130135) (w 0x3bc079863e8137 0xbec3108d2082cf 0x18449984728343 0x6be09481230f6a)) (q (w 0x1c8a0dbc45b0d41 0x67439141d583fa 0x1804331824a833b 0x1dc39141e58902) (w 0x6c424e88c880ef 0x5360a6881483d3 0x7ae10389270e45 0x1c8a0f6c2e91639)))) (q (q (q (w 0x5944d641f983f2 0x242a0b2c34914aa 0x108c4c141fd8772 0x155c0c189c083ff) (w 0x1b2410486448307 0x89e008873e840f 0x8c65a9803106f9 0x1c8a11bc32b025d)) (q (w 0x17443ab423d8a7a 0x45e25f8116849f 0xb32095c12d0255 0x160c0cf412d889a) (w 0x2b611a80ac833f 0x45210fc57f043d 0xdec2ca41158672 0xa3e216873884a3))) (q (q (w 0x1c8a156c53b0e45 0x65c391426984d2 0xaf629a8722832f 0x1c8a164c53f0e45) (w 0x148c39142cb8a62 0xbf629b8722859b 0x1c8a180c52b0e45 0x98c391426d84da)) (q (w 0x226044872284c7 0x1c8a046c08d0e45 0x20c391408f811e 0x1fe03f87228107) (w 0x1c8a039c0730e45 0x66c391407b80f6 0xad615a87228337 0x1c8a14dc29b0e45))))))) (q (q (q (q (q (q (w 0x66439141c98392 0x21e04387228333 0x1c8a0e2c1c50e45 0x7d43914323901e) (w 0x7ee0fd872283eb 0x73a0fbc1f70e45 0x74c0d341cf83a6 0x6960e981a4834f)) (q (w 0x1512161c1d30585 0x74c2a0433983a6 0xace0e982b28687 0x2e720e9c1d3057d) (w 0x141a15fc2e70e06 0xa43a74347833a 0x3a1a5c7550693 0x31b21abc73b038a))) (q (q (w 0x25ec55343699062 0x170458a88310936 0x232c5c68b5f03de 0x239419989550362) (w 0xabc12341ef84e6 0xdbe174840686db 0xa0c20e85cb17fd 0xdce3d6869a8507)) (q (w 0x17d420b8bf90ddd 0xdd655e83330212 0x1b041be8a190f65 0xede5dc8ba68737) (w 0x1c7c05b83b500f1 0x2d6436a8acb10a2 0x23ca03cc5eb093a 0xefe2ab83b58906)))) (q (q (q (w 0x35c0928015050d 0x131422c88008783 0xf162f5847d093e 0x82e13482630415) (w 0x4ec09c81d3011d 0xdde11e837684c7 0xf1e2b183250a15 0x214a1e4c6ab09e5)) (q (w 0x171c07b886b0a22 0xfde03b800e8797 0x9dc49880411321 0x61c5a4818f024a) (w 0x26ca0c7c88100d6 0x4921fccb950d92 0x39a01ec03d0086 0xa2c46c80cb113e))) (q (q (w 0x2054065828a8087 0x101e1cc88288807 0x5aa193c3270851 0x17a20b5c44105a2) (w 0xb4645080e707ca 0x20ea134c26903a9 0xf9612989fb0476 0x104e00e801b0ffd)) (q (w 0x10ea20ac2e1181d 0xdf2216c43d0766 0x2da42a88bb10cee 0x78c2cd85a8887b) (w 0x309c353831a88b7 0x154421e86b90002 0x279c58744698a96 0x2c603980b088d7))))) (q (q (q (q (w 0x1f2c46a8be5056d 0x17ac27588c70c36 0x15640c684f6856f 0x7ce24e81f2831b) (w 0x2e32237c0090e9d 0x11c619984af092a 0xfa61f488ef0851 0x2472249c1b110c1)) (q (w 0x52c1ba44af8962 0x8a44f180f106ce 0x1392262c4eb0666 0x286a256c485095a) (w 0x1e8c2e58417100a 0x13961788c5a89b7 0x139c271848505b1 0x4b43718485889a))) (q (q (w 0x15b40cc850489ef 0x1dc041800e8333 0x13ee0d488f880ef 0x1ffa285c23b167d) (w 0x104c49780150026 0x14460b781268027 0x129a291c72f0245 0x10ee2f6843b085a)) (q (w 0x2bb20cbc19704d1 0x85430042698906 0x48c6438128894f 0x10541738c848a57) (w 0x10d2297c8150ffe 0x14322453182e2 0xe8453145358cf2 0x16c19883668a6f)))) (q (q (q (w 0x75c3ff405b87ae 0x3ac0ca84a68663 0xd4c33e40eb972a 0x19ac58c419584e6) (w 0x59e3628167023a 0xaac154827912f1 0x10ee366843a86a7 0xfba253c0cd0b65)) (q (w 0x8642fd43ef8cae 0x1f8434242198bfe 0xa0e0c382828a77 0xe8440a82dd0b49) (w 0x12441cf84250196 0x1cc03f800e8923 0x1fe2af836480e7 0x11e413dc69904f5))) (q (q (w 0x8044568bcc8a7b 0x1a2402d864a8a7f 0x7b44c4824b01a2 0x16e174848110ce) (w 0x92e22380e7073d 0xc7611e808f0639 0x6922a0c9c3104d 0xc6c2c741a5841a)) (q (w 0x1b7c0c288ad0d52 0xb844258bb1103e 0x17ac1008275179a 0x1c2a100c47708fa) (w 0xb34282420d9266 0x12ee25f84ba8a8b 0x10040e184af0709 0x211421341c38c62)))))) (q (q (q (q (q (w 0x95612a85ac8803 0x1d6a18dc01d0635 0x12c40e844af8ba6 0x31bc16d41d18956) (w 0xb84173868485b7 0xde626c83788957 0x110c24681d10385 0x153606f807689b3)) (q (w 0x6b60d680ad03c1 0x7422afc2e914cd 0x5aa258c4b10a3a 0x205c0a0451d85ee) (w 0x158e0468cd48ac3 0x7522b2c0f30679 0xb3a2b4c1f50e42 0xb3e199857709f6))) (q (q (w 0x108413b831b00fd 0x120c35c86a7110e 0x13ee06a87ee80ff 0x13ec50c81850841) (w 0x11ec241837d09f7 0x15f425188d48ad7 0x1e9c219869a8adb 0x1e2c4f5456f8942)) (q (w 0x16061ff8c948afb 0x55a2b0ca070ac1 0xc84040837f0cf6 0x206207845516aa) (w 0x28d423682f118f9 0x55e0bc84510c56 0x5e4542854d1935 0x1da1bfc451056a)))) (q (q (q (w 0x1b5c47941038206 0x163e010875e881f 0x16563be8b9f0e81 0x12bc3a8858f0ea5) (w 0x1d4a2c7c75b0ba2 0x173c2c740218042 0x12bc3a8458f8eb6 0x1efc22b85608b33)) (q (w 0x12743af45618112 0x16ce67b873a8b4b 0x20322f6c24f0eb5 0x188c01285250546) (w 0xd643e787c10bd2 0x14962f6875b0592 0x17b429282c50ebd 0x16642d9873b0b4a))) (q (q (w 0x1be2292c7590b1e 0xae429245618ac2 0x163e2ea875a8a4b 0x2b243af45258a4a) (w 0x1d6c3ac85cf049e 0x14963a985990a4a 0xb5c24a816919e9 0x1d7c55282b1045e)) (q (w 0x173c34981990802 0x1d5c00c85ef057a 0x4642e8874f0e76 0x113c24684af0f8a) (w 0x1494261875d0b32 0x6ec08c82b30eb6 0x1d643ad85250eba 0x1d6200cc58f0172))))) (q (q (q (q (w 0x297c371875f058a 0x4c427184e9092a 0x28fc3e0873b0e1a 0x1f14227848d0376) (w 0x1d6c12784c30eba 0x4ec04181008263 0x32c0bc80838282 0x117417487c1102a)) (q (w 0x232a0b4c75b0e1a 0x1d7c3148b5f0366 0x1d3c1998169121a 0x6412784af0ea2) (w 0x4c439d85250eb6 0x1d642c785250032 0x1d74317882c8033 0x4c600c85250eb6))) (q (q (w 0x222438681eb0695 0x1d643ad873b05d2 0xdbc50f416986b2 0x163c0b4419981aa) (w 0x6609885250032 0x21441e087f31901 0x1274104827301ee 0x21c03d800e8263)) (q (w 0x24b4140860080f7 0x5a6316875c810f 0x1d4c39d8cf70b31 0x150a0d9c75b0baa) (w 0xa063af81eb893a 0x25742058a4b1a11 0x113c24687d50bca 0x5a40d9875d0376)))) (q (q (q (w 0x2e20d9c75b0032 0x2e63ad81b30baa 0xbc427288d70709 0x1dea0d9c44f08da) (w 0x243c642b18012 0x61c21042b38eda 0xbc650c83c885af 0x17a211dc23b0a31)) (q (w 0x5b42b0436f95ca 0x5a438689bd03e2 0x1d4424e80190eb6 0x1c320b4c4af0172) (w 0x5a42f481f188ae 0x6415687c10ebe 0x1c320b4c0b90eb6 0x2e3439d43c98172))) (q (q (w 0x1d7c24e824f0baa 0x5a425787510eb6 0x126c08444018572 0x173c0b4445d892e) (w 0x2ba41a541698eb6 0x2bf43ad83c9049e 0x5a60b484010eb6 0x2e40d981790e19)) (q (w 0x1d4c00c875b0c66 0x9cc458401982d2 0x5a60b881ae8173 0x54426a41b381aa) (w 0x1ed42a043c982ba 0x2fac66889c28803 0x334c200815902aa 0x20c41198b4082ab)))))))) (q (q (q (q (q (q (q (w 0x13ac2f881b88803 0x16ac116880115de 0x84c12e83d707be 0x1a3434282bb0fe2) (w 0x57c139872d0c92 0x1a1406288890aee 0x57c15d82730e5a 0x84405240c58aee)) (q (w 0x9cc0688284814b 0xa1c0aa81928373 0x1a14337801304e6 0xf9c5e981b90792) (w 0x57c342864502be 0x15dc2008bd30576 0x620aac3e70026 0x7449741b98892))) (q (q (w 0x2f144c1421180c2 0x17640df422d84a6 0x26c35943c98032 0x19343c9409b8682) (w 0x105418387308683 0x100624d86dc860f 0x213a271c417161d 0xcea196c32d07ae)) (q (w 0x11ec03f44e98ad6 0x216c02d407f8676 0x4e1f381e30026 0x1d4202dc477070d) (w 0x2fd413341e392de 0x87c34d88d5131e 0x10542a8847b0e66 0x17ac06a87910676)))) (q (q (q (w 0xcee20a853a84cf 0xf5c1ef80b31019 0x2ce04e842303fe 0x35427c82170511) (w 0x2592052c577014a 0x78c3a880a5018a 0x25943a840a58ebe 0x78c3af872b018b)) (q (w 0x17643a840a5814a 0x6422480a5814a 0x19e40de864483ff 0x85e00887a0837b) (w 0x1a6a1c3c32d09d1 0x10543d787ad0cb6 0x1d5c2a2875487bf 0x5fc46c85fd0a92))) (q (q (w 0xba414282890b8a 0x13a643182848847 0x16a42d583d302c1 0x35421181fe82c3) (w 0xe1e0ff80a5070e 0x1fa08ec11d05e1 0x13a42e4854b1412 0xba419980d5110e)) (q (w 0x1fe1c381ff014a 0x1a6c3d381fd1225 0x1fe03f8758814b 0x231c400865b1225) (w 0x4545dc838d0f5a 0x3540fec4150666 0x1fe03f870c83ff 0x13fc1168b2d0f85))))) (q (q (q (q (w 0x30e2f588ab0186 0x22ec32d80bd08d1 0x7f42bb87af1046 0x7f619983bd1772) (w 0xbc63ca85d90ee5 0x1d321c3c9670ea1 0x78a1dec73f0bb2 0x149644480190892)) (q (w 0x14ee17385591739 0x150637389c50b19 0x1cc2292c5250e75 0x105405242018402) (w 0x27fc29245438f5a 0x1dbc2ec87848a4b 0x6ce0d987528ac3 0x1a1c1ae89951381))) (q (q (w 0x27222b5c4eb0f96 0x64c338866f1386 0x1c46385e70ad6 0x16403082e505be) (w 0x1ed44a481290382 0x167c0b880d5144e 0x1d4c0d9852500fe 0x110c24681c28367)) (q (w 0x1d440e0c75d0966 0x6ce1c3807f0366 0x1d420e1c2e10171 0x222406242e58bc2) (w 0x7fc0dc41b38366 0x89e113874a83ff 0x64259c1bf0eb9 0x1aa402c84f28ad7)))) (q (q (q (w 0x16633586710c7e 0x146458880410a15 0xa1c2e485cb1602 0x17e2020c3330326) (w 0x1ffc40a836b042a 0xdae20a8abd01ee 0x1724580850b0a31 0x74144828705ce)) (q (w 0xccc000806106ca 0x1ea4274450b882a 0x164020851985ce 0x10541b584c50a16) (w 0x167c0dc8abd0666 0x190436e404183fe 0x1eac45d865b082e 0x3dc52683cb10d6))) (q (q (w 0x1b7202ccabd0666 0x171c20b83b90476 0xccc3d58b111176 0xf0c54e423b957a) (w 0x16411d80f5023a 0x167c0ff804101ae 0x149403f81b30666 0x60427c8b948083)) (q (w 0x6ce2f884a480b3 0x1b3c0f085130191 0xb7c66989a30d36 0x1bac19788590fe2) (w 0x1ac0d68059066e 0x172425440c98e56 0x2e520f0c6eb050a 0x334c4d186a90636)))))) (q (q (q (q (q (w 0x1640f087f105be 0x213c1c4806b024a 0x1cac0d6818f10ba 0xe1c064806b00b2) (w 0x104292807f0b3e 0x78635b85cc8193 0x1b02064c0d50191 0x167c5dc849d0b62)) (q (w 0x4841c484db00d6 0x7fe199884f0296 0x10bc11385db042d 0x51c27d86e0842f) (w 0x642cf82170706 0x13240c78b0f00b2 0x136c672889b00b2 0x213c0a581210712))) (q (q (w 0x47202cc1ff0666 0x8ec02c80d706ea 0x213c0a5838903fe 0x10406483330242) (w 0x10603f859f0a4a 0x25244e189cb0d69 0x8543ff40598f6a 0x104386407f902a)) (q (w 0x326275818c8083 0xe3408a83150549 0x23e20a3cbb90666 0xee43d1414b8aea) (w 0x17042e181111602 0xf3c3fd818b04c2 0x9cc472884301f2 0x180207cc2e70666)))) (q (q (q (w 0xf7423e83630722 0x17ac20d88248223 0x3e41c587fa8317 0x20ea07cc33304e6) (w 0x6362f5898f186a 0xc4432883b106c5 0xe5423d8613115a 0xba43c8881d0a92)) (q (w 0x804344418f8b3e 0x6b440041ff8daa 0xe34087853f00d2 0x61c5d882b68403) (w 0xe3435a81ff0402 0x7fe1998bb9022a 0x2eec09b83830e35 0x4de1dd86ab0666))) (q (q (w 0xccc09b82e90221 0x62c034810e826f 0xe340ff80c9057e 0x3261998bb9022a) (w 0x9dc00080150f6d 0x35414482850326 0x78635f81e08317 0x5613b8015000d)) (q (w 0x205207fc0ff0781 0x3545138adb10be 0xb7c14241ff84e6 0x270c263420184ea) (w 0x14c410083bb0d12 0x4a210ac0d502e2 0x85e06a888d0072 0x1dc2113c3ed04a9))))) (q (q (q (q (w 0x3fa11dc78d0bb2 0x343b340038006 0xd04365875081ff 0x9dc5a4894084ab) (w 0x31442d6800707b2 0x252423282530afe 0x5c410a8435042e 0x95400c4007944e)) (q (w 0xcc4583421592de 0x89a12ac0f710a6 0xb5459d86850af6 0x1fc094852301de) (w 0x289c0b882170402 0xb5441a421781aa 0x80403f80f301de 0x1cb406a8a2702e2))) (q (q (w 0xda40ff407f84e6 0x1d6403f82b309d6 0x8544b285d9042e 0x17841de407f8082) (w 0x4403f875081e7 0x241c383407f8032 0x2ae44d684bf0862 0x2b8c065848910ee)) (q (w 0x8ec2228a551252 0x3b4395876d0ef2 0x640088b6b15d2 0x354610800683ff) (w 0x85403f83c903fe 0x1e00c80110082 0x2d2405682751345 0x26d41fc8b871572)))) (q (q (q (w 0x179c2788391083a 0x61c42384eb15e2 0x1d643a780090eaa 0x10410a807f000e) (w 0x7fc00c801101e6 0x10410a807f0792 0x1e00c80110ea2 0x315c1c981491119)) (q (w 0x1ec007832106e2 0x1fd422080ed0226 0x2954222895f02ca 0x640df874f001a) (w 0x1cac2f0874080ff 0x1fc0df874f001a 0x6fc21783870032 0x85402080070032))) (q (q (w 0x4b427240078eba 0x23ca03fc44d090a 0x1e9c404821f078a 0x10541b940ad9226) (w 0x194456983a881e7 0x17643b64113893a 0x1dac003412d8ec2 0x7fe17e8a3c8293)) (q (w 0xdf425584771039 0x3cc06b80ab0c8a 0x8243d3871f0262 0x7cc5da86d5093a) (w 0x2bc55541318bd6 0x7ce4448266815f 0x222444380150841 0x1c09181290072))))))) (q (q (q (q (w 0xe1c28c81f2802b 0x62a01cc0070292 0x1b6c37086610ce6 0x102c5e1418b8ab6) (w 0x235424a874f0ea6 0x11d423d8733047e 0x2e7440e8543072a 0x1d641c382e91112)) (q (w 0x540b680390ea2 0x3540208149000e 0x146c328833c802b 0x41e086b10546) (w 0x9cc396852f0342 0x19a400181928003 0x1ab435982870cda 0xf45f2833d0b92))) (q (q (w 0x41ef80f30ca2 0x208c2a587af0a32 0x62a000c3870aee 0x2e7423d8483056e) (w 0x14641748885103a 0x3541c38001082a 0x60038041002a 0x20745ce852b152d)) (q (w 0x5b40bd82e90df2 0x253c22689f509c2 0x1d3c2058757038e 0x10cc24a84a30ea6) (w 0x108c3ac8cd90a86 0x52400080d50c1e 0x15f2001c041000e 0x2d1c31082f90782)))) (q (q (q (w 0x9cc52680f70796 0xf0462940158bd6 0xf7c5f284370b92 0x123c33780ab0776) (w 0x32242a586b906fa 0x23b4455882317ae 0x17ac3d7855d0aee 0x1d5201cc015022a)) (q (w 0x1d3c3ac8009056e 0xf40c18754807b 0x10542b7874f0012 0x1d6400a85eb0a32) (w 0x1d5200ac0d50072 0x15242a5874f03fe 0xba421084e902fe 0x1d4c027875e8073))) (q (q (w 0x1d3c174888308ea 0x35400a80390eb2 0x1c02080010006 0x3d419f40018292) (w 0x128420b8ced0872 0x205439e400386f6 0x27744fa40158bc2 0xe611e80090de6)) (q (w 0x52027c00d0ea1 0x13c3b080d505d2 0x12aa00ac041000e 0x75c401404f829e) (w 0xb5c3bd40ab8676 0x3d63ac80090ed6 0x146407a876b04cd 0x1eb))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,83566440808473),(1,98532140231004195574579225),(2,10847144930335655264275),(3,83571205644313),(4,16175112393),(5,1026939475719249972),(6,15101255881),(8,16979533911),(9,37783101264007119789006889),(10,1013393484813869081),(11,37936372719621),(12,983093),(15,59380405968901),(16,8855473106453605113943),(17,70126220505428727356121113),(18,4685981958111478079510),(20,15369576601),(21,8892267504412428337297),(22,53332622778385),(23,1031442525657808948),(24,15091224629177986842649),(25,38084963779533401053650969),(26,7416329789343385321605),(27,309519165554809374606010613785),(28,77078319244936979655761960),(29,47832446869511),(30,2576175538527306872764579491299372),(31,8412152194057900466201),(32,10201145397),(33,7969682559312574849084),(34,454911394811650089),(35,855785096552194183),(36,123708817088660),(38,69827377766487),(39,20770424804742802508703720726738444309),(40,7969844701544349311077),(41,53332622835737),(44,1824027674583572512),(45,4612194978517702336585),(46,16980574295),(54,255041945181172799619350069264),(56,391843407506776071),(57,80274080735272),(58,70126220870269782511984775),(59,84122438541352),(60,314474553042879639991171342361),(61,110510717607976),(62,7969682573058819367045),(63,140752589496480),(64,5111763974926898510317637646467205),(65,7969822190145161560104),(66,7969898764533436194868),(67,4612172462718655569941),(68,84122371432488),(69,1787976884513071108),(70,110510650499112),(71,110511187370024),(73,4612140935868842319889),(74,77380660758732454326886425),(77,252565762871169663307878670354),(78,572019281995890735),(80,4685981958111478079561),(82,314474553042879618548479934508),(83,123708950913159),(84,3800421132488084480022),(85,172884212698934642499184969901542574555140),(86,38388006967742992052863020),(87,68725651185709),(88,6493974569610130808872),(89,2576173065367680389576210738913327),(90,495452587550908438),(91,69825297080375),(92,32989040255001),(95,125906430500916),(96,3505268729207736336405),(97,2576175538828947955286787601375273),(98,704566),(99,55529901105197),(100,314474553042884138092301033513),(109,17531453724441157293981700),(110,569495943164353741136937164825),(112,10000425012),(113,7969822186296535294004),(115,10268876852),(116,10000310324),(117,11419241658987437437556622569465494526362212515844),(120,454903699236659205),(121,38388006742539370580262932),(122,37222460960782530510494562269175947284),(124,37782732284089649324269613),(125,633902377325933420680554405929),(126,34155881069802362142638084),(127,1080987620056367176),(128,10268893316),(129,824242854582886440),(130,7969961814928219381907),(132,2555860939762476901350322098241609),(134,70126220906301878401376392),(135,2271877492634384599543997157392400),(136,4612122909927340032060),(137,38388006895679901597376533),(138,572025879065714767),(139,118761685901447),(142,247614304687192573645324197892),(144,3800421132488487018521),(149,689133765310586932),(150,109959619199048),(151,463909248687333417),(152,38388006922706997456838681),(153,1013430327178821792),(154,1031386441974095889),(155,170159794741746027057548274654519878860844),(162,38386973769909437672554528),(163,38388006922701498959192108),(165,1076416941629448230),(166,7969556456870183886901),(170,314470925933356871582451408936),(171,140203907621017),(173,247617327813474940895273492550),(175,69826370822199),(176,48362382979952464219717740),(177,1031427681042202664),(178,9335052419175995220167),(179,247604632505741808273891450901),(180,4685909884021946654740),(181,569519521424225362099119063190),(193,563017030543646797),(198,4686036000204541780009),(199,4888632711993891626795467335442476),(202,247727119315271686),(203,72846340749789057327202344),(204,8449622206184440635417),(205,90718635196456),(206,125905154768936),(207,572013784303329327),(209,1044961017430327348),(210,743166509840703529),(211,1026915284114505769),(214,572013780679335944),(215,38386973769907787465433108),(217,105785695243270312113651790),(219,1148550411231764633),(220,8322211893),(221,139104932864184),(222,982955220793479184595938246662),(223,16980295801),(224,132506252402812),(225,562982392705753113),(226,100616522227752),(227,127004800630824),(228,127004801294376),(229,567522276753776686),(230,17593863946245),(231,819750800901324841),(232,1031448024693047511),(233,1116994424627699753),(234,8560118009300698333224),(236,309519165776233372579153764377),(237,1892478),(240,8113936899207547562924393114255378),(241,835670),(242,4612194978517433679918),(243,833265998501306502),(244,38387195238940657974698025),(245,38387195238940656766492694),(246,68726725287989),(247,2555893126203350733766382791860265),(248,16711884824),(250,8560118009300832780328),(251,8560081975006121230376),(252,8560118003803140194344),(253,8560118009300832550952),(254,314474553079777626239720136745),(256,3959857172),(258,101166076821556),(259,982954920037916933072573636614),(260,51682885181459),(261,132503634845736),(262,119988581069102280553414660),(264,4169401049956871249925),(265,34156213048129349400985616),(268,68727664771117),(269,4685909884021946785817),(270,12819341489),(274,309519165702405844644403707944),(276,31133455808768451700531209),(277,8560262142083442729029),(278,4686022496002326732808),(279,4685981958111276752969),(280,1967628967365717279495651229696025),(281,56628540219439),(283,896272954856759337),(284,30239925592079),(286,132506789158952),(290,136901614297140),(291,103366442295348),(293,118211258556468),(294,463926289976598566),(295,2039910),(296,314474553042879636692636508204),(298,3209981195944777162772),(299,571990141984759834),(305,5030572432557823320555684132716597),(306,4058747614811174461495),(308,37782363362721723935399940),(309,4685936913317500477465),(310,132503030603816),(311,127558718357613),(312,4612122915423690072104),(317,14942191492716252307462),(318,1148557009375043636),(319,123709756219444),(320,76770590011705133063413782),(321,30528587021051370249035817),(325,7969660041314437996604),(326,103916265185332),(327,7969556449176353939497),(328,222660030251014),(329,103366442385460),(330,103366442254388),(331,103365100077108),(332,846777896022474804),(333,101717106917416),(335,617049777489969193),(342,136905372803112),(343,101717107744820),(344,1085490668988301408),(346,101717107744808),(347,314474552710833739215743172652),(348,2089080),(349,495452588758982663),(350,136904835899432),(352,118210654576692),(353,1116994424628510761),(354,4685981958111276490793),(356,136904835670056),(357,132506789388328),(358,128108608659496),(359,455617247499303317252587839561),(360,9445854480807184506932),(361,166076406500958993480489496562583478845484),(363,563005482315620377),(364,123709689569481),(365,18777576760563608337073105003390361644),(370,1499222),(374,68726725288027),(375,1013430876867133521),(376,126452293746774),(377,118760745771060),(378,16912982191),(382,128108474212392),(383,123709488152729),(384,128108608430120),(385,121504423968819),(386,55617339782623201728381015),(387,972885280040640565),(388,4169324483266855952406),(389,4612194980714175078420),(390,4685981958108659130390),(391,76774980719648480066453646),(394,314474553005990649944881946668),(396,1459208065542299657),(398,8892303533760947888168),(401,136901613223976),(403,125908578107525),(404,9445854489603344638004),(406,4169356017261548478489),(410,563012082338439193),(412,9150666052579047833641),(417,9150666052579048063017),(419,1044961020785098792),(420,15369183304),(421,10268475464),(422,1040450275608486041),(423,8191327264457945718919),(424,22542136057861),(425,4648827229846032924694),(427,752181410978512936),(432,123709823328308),(438,103366375186484),(439,77380587629366378151846072),(443,72845750562080487002669096),(444,636371306192253357237976203400),(446,224306412503116),(447,123707340300328),(448,69827377897573),(451,1032278),(453,67625804152854),(454,572025877320769606),(457,119860794826897),(460,9298240004618901397700),(461,18611139275166276977682927944663769092),(462,314474553079719074496963362862),(463,14497194132),(467,101708315557912),(474,69827377856589),(475,172880558255048502744791195451181815185414),(477,224854020571180),(479,69827377799245),(483,1085495068914720932),(486,4686036006805437079607),(493,1076416942568824873),(497,628928550730809070446285496345),(498,4612194980714175127593),(500,7969660025918590165000),(501,4612140932571314167849),(503,831933489058313194882934046736),(504,8892262985418631422092),(506,999917878962077843),(507,689131016531509288),(512,1405099412452815908831455296798273523318726674),(513,65286606454170690079088693),(514,3689754181594427990020),(515,623994323909329229576287060020),(516,123709689569425),(519,8449491581454416584796),(521,37936842579973),(522,68723436593172),(527,563003284903239712),(533,68725651185700),(534,47834259382294),(537,69827377741871),(541,970583076575296010303868387350),(542,20771479616322655425964912011175411718),(548,8322490455),(556,572024230469304367),(557,20937876514619975096159613612529664041),(558,2555860939762476932879918140325961),(559,3800358072196287201305),(564,170159961016915195970510112135938981568530),(565,59544245627924858731593801),(566,9445818456959042035872),(567,16175112264),(568,77380660758732454326886441),(569,14610393316862055751712),(572,328793011515498503),(575,68727060791341),(579,309517956776496167366852493318),(584,1139529466738303029),(585,495452588020785193),(595,14647106630235101274133),(597,1783494176009527342),(598,9445881507354026573984),(599,1761400),(600,1031448024693031127),(601,14362312825),(605,125909048418501),(608,1153061708514320556),(613,120960775823412),(615,4648854256392002174998),(620,1139543212245655767),(622,980486292923918516938743005188),(625,38084705520612770163834956),(628,563009331076177940),(630,1000293939306824141793743487026),(632,59380540940324),(633,11953940559863398596612),(634,120960775774260),(635,1153061707440529568),(638,136904298659964),(639,4612235519709502054408),(640,1031448024223162516),(644,3320765255821773938694),(647,1013423728363749521),(648,13745371881480),(650,90716957892709),(652,68723033874452),(654,569519521424225362097105715263),(660,572019281996062765),(662,508929300431577105),(664,62128917159961),(666,119989651124386389173518340),(667,1135039063399112893),(669,572025878931218477),(670,1823997984950714393),(672,980486899010303955421402611788),(673,314474553042879616349389570068),(674,1062976521021718568),(675,572025878663061529),(678,84122639867944),(679,130300651741281),(682,1139534415212519476),(686,572019281995980887),(687,81922005327925),(688,123153758814294),(689,70125999545369695016329256),(690,807162900397206027469699883031),(691,508963389520404559),(692,574473698252265859756737200168),(693,14362312757),(694,572025879736803407),(695,38388006868658302424105004),(697,564565947324812459414817767476),(704,72845418502659016081277073),(708,9445881507353825190033),(710,110621398517234025747955790),(712,140204713058509),(713,1148544912465666193),(714,4665508860988294822290912568746009),(715,103365100068916),(717,38085258954455229361668140),(718,118210989957172),(733,1035911484024823841),(735,391853303446970375),(759,139104932864188),(761,3320765255824928448533),(770,68726725247027),(771,15101173961),(772,120960708714548),(773,136900204765236),(778,72846562295392469364818062),(784,572025875844210733),(785,141303955308668),(787,68725852823612),(797,77380661380305078804144288),(799,213856219611140),(801,216055242866692),(802,218254266122244),(803,184665178586136593),(804,213858904293420),(805,222652312633348),(808,69827377619015),(810,69827377242133),(811,68726255394893),(812,9408979020803647176756),(813,56629546967087),(814,572024229395554336),(815,125909182669001),(817,508960090381541455),(818,38387195238940656766623769),(819,101715093651496),(823,3252517),(826,3186983),(831,279803768539697356875224891396),(832,216057927548972),(833,68726255132717),(834,217707194990636),(836,222105241501740),(837,100616321048628),(840,3350833),(842,216060075294796),(843,55617339782617703767531593),(845,283758665985802284),(846,55616048501530842670792756),(849,572025878931587117),(850,563009333827764284),(852,3318085),(855,3252551),(858,222657145061452),(860,217709342736460),(861,218259904036963),(862,224307217989731),(867,3318097),(871,3318111),(872,486444288650321940),(873,3285359),(874,572025878663061551),(876,463924642386927657),(884,8892371098750474723463),(890,563005483926495240),(896,314466089934835922396606816260),(908,68725986951193),(911,563017030140936269),(914,2292164853695851285129792976248857),(916,120960775667764),(920,68725651234869),(921,38388006891177951707627582),(923,4686035996358533046294),(924,7969556445325311778857),(929,9187527987482803634230),(948,240189082819655376915776192516),(949,68725986730009),(964,1080932088410931287),(965,549493036447866899),(968,69827377856565),(977,463922444504809545),(979,69827377741886),(981,463922444504735766),(983,572025879736934462),(985,40133852315665),(986,53331481927712),(988,29139809804305),(995,8302007711854148894856),(998,14563606600),(999,119305065267224),(1000,1892438),(1001,572025877454987272),(1004,16711884896),(1005,8302007694811517321352),(1006,7969556451925133008937),(1007,1148519072331514009),(1009,309519165554809368008336810004),(1011,101708449775640),(1012,2089014),(1013,1032246),(1017,53332421566486),(1018,999917878962102407),(1019,4686035958421019336712),(1020,563012082607030340),(1022,2190750330704319398414422465003566),(1023,30240126828564),(1024,3320765255823988736044),(1026,238718270792998917),(1029,143617669242685874627529613333),(1030,572019281996005438),(1033,68727664812085),(1034,32989040254996),(1035,10268876934),(1036,7969898747490334834833),(1038,69827377725500),(1040,127558718398628),(1041,572025879736991852),(1043,508960090515644448),(1044,70126147119326133319401524),(1045,33854018585810625662386222),(1048,61026586763311),(1049,1031445275443667077),(1051,9298240004618901356740),(1052,572025879736991845),(1054,13154099221),(1055,114912320364612),(1056,563012082606932016),(1060,633901471333153050184327495884),(1062,1121486477437599796),(1063,360328107062009881),(1066,594266229667752448791673356313),(1067,563017031214399533),(1074,436889298781020182),(1075,68725986730004),(1077,391858252256043033),(1083,16980353230),(1085,391851654179504153),(1087,328785314934104086),(1092,68723168157721),(1096,69827377766453),(1097,572010485164728352),(1101,328785314934104084),(1104,136901614051380),(1105,79171347423305),(1108,563017031214735452),(1109,563017031214342189),(1110,33853944789827131569438764),(1114,127558718095469),(1120,123709488136340),(1121,60480052568102),(1125,495452588557656105),(1126,4685981958109665878057),(1130,69827377872990),(1133,7969822190145161576581),(1136,508946894630887441),(1138,56630687752199),(1142,572025879736934494),(1145,69827377856604),(1147,9372026932528314458153),(1148,495452589698654246),(1152,508966136420106257),(1157,33854018585804027250196524),(1160,131951059410985),(1161,69827377872958),(1163,69275071225879),(1169,508929300297359377),(1171,4612194980714644938793),(1174,563009333827960868),(1177,1787959290313760772),(1178,4685981958111746252841),(1182,495452590638030889),(1186,47832917008403),(1187,34088551653395),(1188,69825498669088),(1190,14429642884),(1191,1085494517682479270),(1194,463924642386993193),(1195,463926291654434857),(1196,1035883444330487849),(1199,14967038156),(1200,222652782518278),(1201,572019281996062790),(1202,1761334),(1203,1761406),(1207,1761382),(1209,563012082607079492),(1210,572025879736918076),(1212,567488191557648428),(1214,120960709107860),(1215,360328106927792153),(1220,8389361723),(1223,69827176046639),(1227,56631627382820),(1236,69822948237350),(1237,1026939475719258244),(1238,981902929958609095),(1243,47833453633555),(1245,109414628007944),(1246,68725987065888),(1248,59380540940356),(1254,55531578957860),(1256,563003284902903825),(1260,83017289097254),(1265,563005485335814217),(1266,3800421132487614603286),(1272,88255311515560969450618884),(1273,68725651431484),(1274,15101305038),(1275,68725987065881),(1277,563012083211083824),(1279,1499238),(1288,455617247499303311754627047497),(1294,563012082741321796),(1305,534838459649448171791398256708),(1309,9408294388987890950185),(1311,139104932864148),(1315,1139543212447015076),(1318,391847256133115929),(1320,972885275678515250),(1322,139102650998985),(1329,1135039063399170237),(1344,139103322169540),(1347,7969880750134456926341),(1356,38386715538020300621275180),(1359,4612235519709502054470),(1369,563012082607030308),(1374,463918595274121235),(1381,572025879535558743),(1386,125908846977172),(1392,139101979877529),(1393,125908847091913),(1396,463926290647785513),(1397,1787970838340345860),(1398,3320765255824928448516),(1401,2039934),(1405,3800484190580187258921),(1407,9186942475000152137769),(1411,391843405828882440),(1412,120959769190548),(1415,4649011904371877331020),(1416,463918595878494230),(1418,47832447107091),(1420,88255274414892394825711620),(1421,68725986893841),(1424,62127776063527),(1426,999917878961578119),(1430,38386900045993434027507756),(1436,76473450488734098600272004),(1437,21762140573662811898560516),(1438,16711139382),(1441,16711139430),(1449,1783478785128718412),(1450,120959769190533),(1452,572025878663061566),(1453,3210062261837581459476),(1455,463904850171043881),(1457,27204041026120537960800260),(1458,463901001410486280),(1459,29017540449518823783596048),(1460,37783101318059662709833774),(1464,216195324652494865),(1466,1071984270166507591),(1467,391843405828792327),(1469,51682885427219),(1472,391851654649405465),(1474,10773132750418941878293),(1478,3800452665382795665449),(1486,69827377856572),(1490,454917443333464069),(1493,125907235610661),(1496,68723436593188),(1497,314470621930798349222781698064),(1498,572024229798355023),(1499,1013430876867526816),(1500,572013783632502857),(1503,463926292795170823),(1508,68726725271643),(1510,68726724976693),(1513,62129789599789),(1514,30829748429675369062522886),(1515,563017031214809165),(1522,56631426015279),(1523,108311089848390),(1525,508960090515800137),(1527,391835709247488007),(1528,319781964573900807),(1534,1499262),(1537,68726724984891),(1546,1783487578738401321),(1552,29140078370836),(1558,807160482324201356930176049158),(1564,563012082606833700),(1579,139102919524548),(1580,391843406298685460),(1586,29319956398883712532529156),(1589,463924093772226582),(1591,508963389318815791),(1592,62129655373872),(1605,436889300593090577),(1608,139104932995124),(1612,1085497268072390820),(1613,7969822202790015082632),(1615,391835709717291015),(1618,328789163828887559),(1619,689131017068421252),(1620,136902620463176),(1629,119860593500357),(1638,127008962584740),(1647,53327991848980),(1649,125908712800453),(1650,3800421132487614603289),(1654,69825095983126),(1655,571987392802971689),(1661,436896996301938708),(1665,463922444773285961),(1681,2089062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742721 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d2056c69b0159 0x70c02740f581aa 0x2ac3ff404f8172 0x9cc402862119de) (w 0x13e3108cef009e 0x1c00a800101ea 0x2e63b587628157 0x1c02080150156)) (q (w 0x15bc2ab82b6802b 0x14ec1478bb1014a 0x1d52055c187031a 0x113405587590012) (w 0x192c02f81bc8157 0x1a143d786bd0f16 0x105407986890776 0x3d62f588ab17de))) (q (q (w 0x128c0328bd716cd 0x10cc116857f08b2 0x22ac20a856f01ea 0x1f7406a80f58bd6) (w 0x2ae22684c30156 0x33bc31082f91015 0x2ae0558a4d04aa 0x1d3a07ac30b01e9)) (q (w 0x1c00080150156 0x95407a40ab8082 0x155c15b80a481eb 0x105428c818d0da2) (w 0x1b5409885428293 0x15bc3ac81490562 0x52612a8519082a 0x2943428bbf0c89)))) (q (q (q (w 0x61c0c6853b1762 0x35c3bf80090ef6 0x1abc00140a5819e 0x44c38f85411056) (w 0x1b54565849d0262 0x222405240038bd6 0x3d2001c1490006 0x2fc2052c00301aa)) (q (w 0x1fcc21f843d0b46 0x82408d811f179a 0x13c5ac80f3015a 0xdc36a8acb093a) (w 0x15b42f588ab014a 0x5405580b90006 0xe00080070082 0x21c06b838f15d5))) (q (q (w 0x152c1858c390956 0x56493818707ca 0x18ac2c487b90dfd 0xde226878d0f0e) (w 0xb5c01b80090eb1 0x400380410e9e 0x6643aa40038006 0x4003844d0fba)) (q (w 0x2eac27440038006 0xc3a740378512 0x273414140038082 0x1a027c18707d6) (w 0x1dea043c00105ae 0x1d6400480870ed6 0x10405c8003000e 0xda043c003000e))))) (q (q (q (q (w 0x1dec174831f01aa 0xc04380150ed6 0x2e402080070002 0x602080070006) (w 0x12fc08b83f5001d 0x122443b8321135a 0xe222897d0852 0xa000c0010e19)) (q (w 0xdfc000400394aa 0x42c00040078ea6 0x2d541908378802b 0xba40a6403788a2) (w 0x1cec3ae80418bd6 0x114400c80110bbe 0x21e00081e30ea6 0x409d854d027d))) (q (q (w 0x1d5c04381da814b 0x642248386810f 0xe1c13880868157 0x1cea055c0ab0a1a) (w 0x1f9c3af81c70fbe 0x2ae00081190156 0x2b600882710eb9 0x2e62868019010e)) (q (w 0x143404388910155 0x2ac2ef874a8157 0x1f4400c80110172 0x6205cc7570157) (w 0x196c12040ad815a 0x6d411c82331062 0x104c51940cf84e6 0xa9c4a2864b01da)))) (q (q (q (w 0x9cc00089790d12 0x189c1ca846a81ab 0xb846018731060e 0x4228817901aa) (w 0x33c07c88e50abe 0x2f9c18340d78666 0x3b40bc80d50272 0xccc06780d70f56)) (q (w 0x157c3a788e501f2 0x1d74043800108a2 0x2b43a980190022 0x100c3ac40ad8ea2) (w 0x1d7c22a81b705d2 0x1d4c00083590696 0x443ae80ad04e2 0x292056c7510032))) (q (q (w 0x2960008c9b0206 0x2244056c0ad0fd5 0x1d3c07c8146819f 0x2b406780870e76) (w 0x21e00c80110eba 0x40431a823d006d 0x5e42af826300fe 0x115400886110bc6)) (q (w 0x1d4c00c8001011e 0x1cec05680871122 0x28443a740378372 0x2e40038001056a) (w 0x26f2043c037015a 0x1154052816d093a 0x21c0038001056a 0x443ae8037015a)))))) (q (q (q (q (q (w 0x5cc02c40078032 0x57c5e986890426 0x1e0038750806f 0x21e448805992ce) (w 0x22406f83e90df1 0x1c223805500ee 0x228c1b140778002 0x10a409c831102ee)) (q (w 0x1832044c10b088e 0xb7443b8c571672 0x205c40a834f070a 0x124404480cb01ca) (w 0x42c22384410656 0x2c2044c3590002 0x205c13681770746 0x21dc1cf86f9084a))) (q (q (w 0x125425f895f005a 0x5543ac80770112 0x1d740558757088e 0x1102016c001000e) (w 0x2b8403bc95f02ca 0x111c085802d0e9e 0x21c3ae80070002 0x102016c0590e76)) (q (w 0x2eda020c001088e 0xc4417f8179107e 0x1043ae848d1502 0x1cec3a9800d0e9e) (w 0x164003802d0002 0x111c0858076805b 0x1784016404195c2 0x1043ae4007800e)))) (q (q (q (w 0x10bc1c380011122 0x33bc0a2402d8ea6 0x3084100873b0e9e 0x4fc09e816d0196) (w 0x642f181d30002 0x12444af4041800e 0xcac44884410eba 0x61434486a909e6)) (q (w 0x2ba40ef82f90302 0x1d3c0d681b116be 0x10402a87570e76 0xb42ee8007002a) (w 0x1d4c223842f070e 0x205a00ac5e10002 0x74c3e3813b0096 0x42c17f844b0bc6))) (q (q (w 0x1c000801502f2 0x15ac00ac5e10032 0x1d62020c891005b 0x7bc00987571932) (w 0x1d541a5854902fe 0x1c402281ed032a 0x41398041070e 0x4e39d802d000e)) (q (w 0x10a200ac0150ea1 0x4ec0a08101004e 0x178c0e9855f02f2 0x114400c802d000e) (w 0x1cec00080130ea6 0x9e17481e48027 0x1f4a020c64509b9 0x12b41c2404580c6))))) (q (q (q (q (w 0x12e315863b08da 0xb4174804f0695 0x13e00a80070002 0x1d5c19986d9026d) (w 0x2bc02787591932 0x17040f685490e62 0x1d54215817f1026 0xba43a9848107d6)) (q (w 0x54008875d000e 0x329402040598032 0x198c2a88b2104a6 0x34402c83e7004e) (w 0x120443381ed01b2 0x44003875d05d2 0x13c00c80150ea6 0x5f4208804a8033))) (q (q (w 0x69464c402788a2 0x11d44198757031e 0x1e44064881d0a92 0x642288739009e) (w 0x1c01682e90002 0xc445284041802a 0xccc3d183650b96 0x13c000801908a2)) (q (w 0x1d7a025c2e9002a 0x114439c87550082 0xb417480010032 0xc0c26f4041800e) (w 0xc441e9849514a2 0x1a41b283670096 0x1c3ab86f90666 0x13c000801908a2)))) (q (q (q (w 0x9c2eb82e9002a 0x400c80410c56 0x11a2013c759005a 0x30c35d82030f16) (w 0x7f42a8847b0d72 0x17ac3c8881d0ada 0x9c0278013053a 0x400c84510e72)) (q (w 0x54003802d05d2 0x45fe80128003 0x6741658a468003 0xac18740078002) (w 0xffc25d81770146 0x1d3c64586f90216 0x21dc1258029000e 0xb04188875d0c12))) (q (q (w 0x812009c0010bb2 0x4073819d0cce 0x15540098752802b 0x1472009c0010eba) (w 0x3b4249849502da 0xc342bb84cd09aa 0x1d643af875707ce 0x11d4223873b0e9e)) (q (w 0x1d4c00085d90c12 0x542aa80290026 0x1784000875d0bba 0x188a00cc4b30027) (w 0x93c3ac87530142 0x115c6488a3f05a2 0x643a8875b0e9e 0x39c3ae80290026))))))) (q (q (q (q (q (q (w 0x148420340138002 0x66000831f089a 0xccc093801b0239 0x6e03581211136) (w 0x67418f82fd0a0d 0x27401b40278002 0x1c32016c3e70aee 0x9c3a740378026)) (q (w 0x127c202809a8083 0x252441380d3019a 0x5c42988169005a 0x13bc008875907ce) (w 0x5ec1778212805b 0x23840af86f90166 0x25bc3ac83110aee 0xb43a9848d1502))) (q (q (w 0x1043ae80070022 0x1d740088387006e 0x1e3ae81bf12ca 0xbc222811710ed) (w 0xb12016c00115c6 0x1d3a017c30d0e02 0x21fa016c75d005a 0x5c4000889b02ce)) (q (w 0x13bc10d87950362 0xdc2ec85dd12ca 0x1d4a025c02d000e 0x13e3ae804b09b2) (w 0x27c4bf85a702c1 0xc442bb8b6502f6 0x1be40e88729164a 0x12342218a8112de)))) (q (q (q (w 0x1ac3ac8753026a 0xb401b875d0002 0x2594027804b000e 0x12cc3ae8011070e) (w 0xb60748326800f 0x1d6a025c007095d 0x1540fc4007800e 0x13e43d83670352)) (q (w 0xaf4191862d06dd 0xa342f740598002 0x18e0008a3f0376 0x415e819d1041) (w 0x8bc199885480d3 0x209c3c74071893a 0x1c624e817100e2 0x1d3c03885950efd))) (q (q (w 0x174402c80690baa 0x18c0258751006e 0x3242038c75d000e 0xf4c02940778002) (w 0x1cf4229831f1052 0xc143b340538002 0x12742ea8052810f 0x91404340538cca)) (q (w 0x199402987430a66 0x14e000849d09de 0x315c3a2839301b9 0xc7c29988290baa) (w 0x1744029876508a6 0x14b437e40538002 0x315c3a083930362 0xc7c29988290baa))))) (q (q (q (q (w 0x1dfc3b1877d08a6 0x403185d100a6 0x33942ea874680a7 0x134a043c49d045e) (w 0x21c3c783e70b76 0x1d02043c5d1093a 0x21c3be8ce50baa 0x4c038807700a6)) (q (w 0x12c3a880370ba2 0x4e3ae800700c6 0x1db42ea83e30f29 0x174400480590b9e) (w 0x1660348ca880a7 0xe4c47b8b710e0d 0x14cc4148c570b9e 0x1d3c0008453063e))) (q (q (w 0x2d0c02c80530362 0xf9c0274059967a 0xc8c15e85cf0f36 0xccc0298ce5033a) (w 0x4c02c8b3d0002 0x12c3a8875d006e 0x173c3c24037800e 0x1d740098063006e)) (q (w 0x1c0098b43000e 0x4e00a870c800f 0x197c22682d91051 0xde000831f05fa) (w 0x1d5c025c2f7046d 0x5dc2ee816b0882 0x322c08586f912be 0x111c160824b0622)))) (q (q (q (w 0x4c277834b0ea2 0x5aa027c0010052 0x42c22081790096 0x177413f84b10eae) (w 0x13c3a88753088e 0x12e00080290026 0x232a027c04d000d 0x2dd2029c333062a)) (q (w 0x22b42dc838d03ce 0x1d5c128858b0a3e 0x152416e824700a6 0x23cc40e8219014e) (w 0x167c1fd84e108ea 0x1c1d585eb053a 0x13bc1a584b702f2 0x39c280827f070a))) (q (q (w 0x1be2029c00108a2 0x1d64273813507fa 0x5e425b80530c6a 0x9fc28083850696) (w 0x12c027875308a2 0x1c2fb84ef01ce 0x1c3400080130c22 0x151429b85068097)) (q (w 0x67400385f7059a 0x72c088404f8002 0x196c2c386e50d2a 0x23e424d8497025e) (w 0x348c0d88b8d0666 0x1c1c3859f0ebe 0x16bc129845a80a7 0x10dc18482aa80b3)))))) (q (q (q (q (q (w 0x15445b4815b0356 0x26243318beb00b2 0x11c41f3805b0902 0x14c31e875f0eb2) (w 0x17dc27784c30692 0x12c00a8387000e 0x18ac07d875680a7 0xe143af84b50bae)) (q (w 0x9fc07384510a02 0x52c1e840598002 0x10bc3ab83550362 0x102405180a70bae) (w 0x1d6425a81350df2 0xe141a480590ebe 0x1d4c228827f0a02 0x39c025838700a6))) (q (q (w 0x1c3400080150052 0x11e428481ae802b 0x1c0b88949083e 0x812014c0150082) (w 0x2ed4014404181c2 0x12e3a980070bd6 0x177401485bb0cb9 0x1c2f580150232)) (q (w 0x17743be40298096 0x1512014c04b0052 0xa43b787730a9e 0x4003819d0096) (w 0x7ac03c4029870e 0x12e003875301ee 0x1002029c46f0eb1 0x2a43d582650cb6)))) (q (q (q (w 0x175c3ab8333157a 0x12c07b87f30ebe 0x16600a802900a6 0x1d8c2eb80330ef9) (w 0x1643c2877f0012 0xce01480150096 0x49c0668b770cfd 0x5c42988cfb01a6)) (q (w 0x54014804b81ee 0x1dd2014c7530066 0x43a019c46f01fe 0x26ec4604059871a) (w 0x4a407680cb0882 0x16e22180670f66 0x160404b894d061d 0x4cc1c283f10146))) (q (q (w 0x9b4208817b0056 0x16a015c95f0886 0x257c01586f902de 0x1d6430882cb078e) (w 0x67414e83870ea2 0x400a80290066 0xb6000802c8067 0x16e23780370ecd)) (q (w 0xa5c065815918b1 0x15244798b9d05ba 0x1c13587570a8a 0x1d5a031c001033a) (w 0x1d7c2eb862b012a 0xcc3ac805b00c6 0x1d3a019c029002a 0x5b413d405b806e))))) (q (q (q (q (w 0x154c4a6868902d6 0x1d442218823005a 0xbec15d8495000e 0x15dc47682f705f2) (w 0xdc003850d0f5e 0xb61c381e300b6 0xf343ab82cd0045 0x1c016805b04d6)) (q (w 0x7dc03986f88047 0x68c47082210392 0xe842cb83110ae2 0xb342a2804f068e) (w 0x167c0ce80070bee 0x15e4587404f8002 0x9941c58a9f082e 0xccc3d580a91622))) (q (q (w 0x1d3c027875701ee 0xcc01b802d0046 0x5400380290986 0xa600080408047) (w 0x2c544db842d1859 0x3dc35786450832 0x1b9436981e0805b 0x1f4c48987a70b0a)) (q (w 0x6c40d582f10bd6 0x2f40b382a30542 0x4035889b024e 0x6b41078bb28067) (w 0x1ac0d8845f16ca 0x5bc3ab8387006f 0x14c00384ef0066 0x86440040338fa2)))) (q (q (q (w 0x146c5eb83b30932 0x1d4c23a82f905f6 0x6c43d7857711da 0x1d3c3ab800d15c6) (w 0x10601980070bd6 0x1a0415486ad0ac9 0x145c2a986510b92 0xbe417d88230a36)) (q (w 0x1dcc0d887af0aee 0xe1c00380330082 0x140a027c5dd0083 0x64290876f0a9e) (w 0x167c2fb8761063e 0x8c02080070066 0x54011804f002a 0x68c0708ad4809f))) (q (q (w 0x17641d286fb00ea 0x20dc28183991246 0x3334290817f0ebe 0x104027812d063e) (w 0x54019859f0bee 0x1060008023000e 0x304027c27b09d9 0xa8c15089130f4e)) (q (w 0x11e444d812702ce 0x1ac2f584ff0fa6 0x844017405b8002 0x13fc08c85bb08be) (w 0xcc02d806b0bd6 0x5aa017c4ef000e 0x110c17b849501da 0x1d4c3d788ed061a)))))))) (q (q (q (q (q (q (q (w 0x22d441140638eae 0x19e22f857702fe 0x16c0b6802f00c5 0x1c019835909de) (w 0x167c19c80670ee6 0xcc020800706b2 0x13a017c0150046 0x244c3d3873308ce)) (q (w 0x49c0b382a30542 0x17ac27f84791136 0x25fa027c00100d6 0x16842d180eb002e) (w 0x189c5e4846305c6 0x8b448987a70e66 0x403585eb09fe 0x5fc671840e802f))) (q (q (w 0xe740ef846108f6 0xbdc17c82a30a1e 0x49407680ef002e 0x86c3b7804f0caa) (w 0x13fc01785dd0df6 0x13bc2f587d3045a 0x104003813500d6 0xe1c00a80230066)) (q (w 0x3dc3fb8b06802f 0x14c019c06b005f 0x15441da4041800e 0x17c01686b9009f) (w 0x3dc676802f00ae 0xcc00380410ada 0x1c00a80170046 0x8c43280528067)))) (q (q (q (w 0x10600a801701ee 0x190c2ff89f30875 0x334069815302a2 0x16fc5ad81270082) (w 0x3dc011805300d6 0xcc0038015002e 0x5402580168083 0x215c1a940538082)) (q (w 0xaa42bd85c50396 0x3dc0d880b50556 0x18e2eb878480b7 0x1d5c03180190e9d) (w 0x5c2fb805300b6 0x167c0198007002a 0x2c6200cc0230082 0x11fc4c4867101b6))) (q (q (w 0x334069815312c2 0x1ac2df8b5b024e 0x5c07b80410032 0x8c00a800709de) (w 0x5e06280158002 0x1c3200cc0150e75 0x1a5c3ab40238692 0x177c5fe8001055e)) (q (w 0x643a980230e1a 0x20743af4033802e 0xb741b085db08ea 0xcc386800106da) (w 0x1f8a019c0070032 0x14c41a88c9f0ed2 0x162020c17113ee 0x6c1998bb902de))))) (q (q (q (q (w 0x208a00dc06b0fa6 0x15dc19c831104de 0x14e1ac850d0242 0x1a6a02cc4a71135) (w 0x11a031c9890432 0xa6c0fa81f9043a 0x1faa023c001038a 0xb943ac8757059e)) (q (w 0x1c2ef80270e9e 0xa400780470596 0x6740b1829b017e 0x343a740278002) (w 0x1c02080268053 0x5c3a9846f0eb2 0x11e00a80330032 0x1ae41be816d0061))) (q (q (w 0x1d5c31a855d00fe 0x177c02785f70c22 0x11bc3ac856d004e 0x5c00380150032) (w 0x1fac3a780470066 0x1ed45a94047802a 0x11c4fb817100b2 0xcc00c8027002e)) (q (w 0x1d5a027c007002a 0x13bc2ef8bfd0036 0x14c3ab401b800e 0x177c027801b0b3e) (w 0x540138017008e 0x14e00380330032 0x245c3d584e31621 0xccc090884f0712)))) (q (q (q (w 0x6c19680530eae 0x177c00b8047009e 0x540198019004e 0x5e3a885d3002b) (w 0xbd453185b50ad1 0x17a42838505064a 0x67419182bd0526 0x542e880070bee)) (q (w 0x197c16c40078002 0x5418f85331052 0x2bcc00a40198002 0x243a7801303d2) (w 0x6e00a824f002e 0x38c09e8911053d 0x93c38680e71142 0x279407681f10002))) (q (q (w 0x93c00d80130046 0x1d5a009c015002e 0x3dc2e885cf0502 0x4e00a80170026) (w 0x1a00dcce50ead 0x1c32013c0150fb2 0x1d4c227863305a2 0x6c0008009002a)) (q (w 0x1744004874f004e 0x23343af4009802a 0x93c19987590b9e 0x113c00380150046) (w 0x1e00480150ea6 0x1d3c3e680190ea5 0x1c67280150bc6 0x1d5c0098027002e)))))) (q (q (q (q (q (w 0x175439d80150ba2 0x135c2de4007802a 0x73c12482430c2a 0xfec3748345129e) (w 0x410240098b16 0x5600082968027 0x38200bc0010531 0x407440198002)) (q (w 0x9e00081908047 0xe9a019c0010995 0x416040478002 0x14e000827c809f) (w 0xbca005c0010015 0x401f40598002 0x19e0008572807f 0x1822034c0010b39))) (q (q (w 0x430540718002 0x1d6000829280e7 0x196203cc0010d39 0x414a407f8002) (w 0x2160008084810f 0x91a044c0010651 0x427a40978002 0x27600089f08137)) (q (w 0x4aa04fc0010d15 0x42aa40a38002 0x29e000827e814b 0xaba054c00101cd) (w 0x412240ab8002 0x2be00088a0815b 0x2132058c0010449 0x419140b38002)))) (q (q (q (w 0x2e60008666816b 0xa6a05ec0010335 0x416840bf8002 0x30e00081968183) (w 0x92a062c0011709 0x5fc00a40018002 0x9641298688802b 0x1ee03d81fa8193)) (q (w 0x1a422287f5001d 0x2a1c03389aa801f 0x2a402784470216 0x2f401a4067800e) (w 0x30c0bb81010132 0x8f418e8085027a 0xd60548455011e 0x1a62ee832b12b1))) (q (q (w 0x19c4af84410172 0x1c3400084470216 0x1c3aa873b0ea2 0x644af800e8003) (w 0x11ca001c00314aa 0x5a43da80d3041a 0x1d3c0b480cd001f 0x8f42db40198006)) (q (w 0x244c00785750e9e 0x15242ab8a99128e 0x1c6410c88f307a6 0x17ac32e84811292) (w 0x1d5400c86370eba 0xfc0b880070c22 0x439d87510eb2 0x4a000c753000e))))) (q (q (q (q (w 0x2007c023017a 0x24d43ab400185ca 0x21dc033834d0172 0x111c3aa87f90eba) (w 0x13c188807108ea 0x4e39d80070e1a 0x1d5400183810eb9 0xcd43a94003800e)) (q (w 0x5c400c40238e9e 0x4c00180230eba 0x439d87530ea2 0x212000c7510bc2) (w 0xbec485400382da 0x95a009c7a711aa 0x1a2435c82e30286 0x5bc3d9827b1266))) (q (q (w 0xdc2c189e3174a 0x6c449e824d09d6 0xcdc03587d30702 0x200cc4eb12aa) (w 0x1d52000c7510ba6 0x24d438b4023800e 0x1d5201bc0070e2a 0x2027c007126a)) (q (w 0x2033c75d00ba 0xca026c067009a 0xb2404480870c06 0x1d7403b87588067) (w 0xc4494067809a 0x1cc05e89ab0902 0x438684570152 0x19c0268007016a)))) (q (q (q (w 0xe03380010a8e 0x21a02ec05d0eb9 0x1640d34071815e 0x1cc03880598446) (w 0x1c600380a908a6 0x1d5c0388aff0e9d 0x1ce00387550ba2 0x19c03985470e19)) (q (w 0xe02680030002 0x8a033c7890f2d 0x2d401940738702 0x13c3ab40338152) (w 0x8422b8032809f 0x167c000875d0e1a 0xce02685d10006 0xcc07b80250ead))) (q (q (w 0x1342e880030002 0x17440278002804b 0xc12012c025009a 0x1d5c24e873b015a) (w 0xc00080250ba2 0x3043874025809a 0x178c3e785e90592 0x115c0604033816a)) (q (w 0x17441ac80a10e2e 0x2cc02c8086809f 0xdc05780a90182 0x174402787cf0066) (w 0x17a2019c0070bc6 0x199422982c9016a 0x401987570042 0x17dc31c804d0ba2))))))) (q (q (q (q (q (q (w 0x1844001859f004a 0x1d4c02685d50e76 0x13ac55e83b68003 0x340004003977e) (w 0x2d415685e88043 0x236c1fb4025889e 0x5e40858105027e 0xce000844b0172)) (q (w 0x8c019806905fd 0x1d444b280010ea2 0x70400040338e1a 0x1ccc17c82b6806f) (w 0x17ac0c180010986 0x2eda026c4eb0d46 0x1be401584110916 0x4308816d02de))) (q (q (w 0x1a2423d89888057 0x1a8c015853d009a 0xa740f184eb033e 0xac00c81e28057) (w 0x8c01980210e9e 0x1d643a88965006e 0x8603b875a8033 0x1c32012c6330049)) (q (w 0xae000875d014a 0x5e422880a90105 0x11c38680010067 0x1a8c1328bd4806f) (w 0x172c2e386170552 0x21ac21f82fb05f2 0x6407b80231702 0x102c2268376809b)))) (q (q (q (w 0x155c2418396809f 0x5ec05d86b90122 0x1be429a841104da 0x1ecc030835d06be) (w 0x1944027874f04d6 0x15401d804d0656 0x13607b8ced005e 0x64000873b00ba)) (q (w 0x13e01b80bf0046 0x8c00c804d0001 0x26c1ab807a809b 0xb1c4c4820b08ea) (w 0xf2007c23d001e 0x1d3c226800f0ade 0xe6a007c0190002 0xccc5dc836701e2))) (q (q (w 0x454351800f0452 0x6426184eb0306 0x402685eb0046 0x174026873b13fe) (w 0x3e01b8019009e 0x21409d80a31355 0x114405481790282 0x17400c4037800e)) (q (w 0x77c18c8996807b 0x1a24355864b0312 0x1a8c58a89a90776 0x2efc0cf81830362) (w 0x6401184eb15f6 0x241c2404d8bd6 0x1d5c02485271612 0x2605480a70e9e))))) (q (q (q (q (w 0x2dec00980450c95 0x4e00c8689165a 0x2dc0af82e305a5 0x17ac00982f904f2) (w 0x1f6a009c023077e 0x2d8a022c4510152 0x77425184a10312 0x6ac4c784330556)) (q (w 0x17ac2df801305f6 0x8c00c83bf009a 0x26004870c8027 0x4c2ac82eb1739) (w 0x439d804d0012 0x2601e8023001e 0x4e27586a3056d 0x2438680ab006d))) (q (q (w 0x128c39b40098002 0x15c02f802d0d72 0x33b401783bf00d6 0xb600c802301ee) (w 0xe00c80030045 0xfcc0928437109d 0x1b0c2c6816f0caa 0x1ae434a86ed0062)) (q (w 0x4261837d0d6a 0x1bd43e980030bd6 0xe00c802300d6 0x11ec3d3843300c5) (w 0x1cea001c0030942 0x1254103402d805a 0x5b40b784e104be 0x2624348803108ea)))) (q (q (q (w 0x4c1be86b90406 0x4545df83bf0002 0x8c00c84eb0d46 0x11ec4c4856e8027) (w 0x8c27586a30026 0x102c22689ff0032 0xb414e80010e9e 0x17ac016829d0006)) (q (w 0x3c01e80090032 0x2600080250007 0x1c32007c0710e19 0x18cc227800f0182) (w 0x3e00480030002 0x1cec30383db1091 0x102c29c80210eae 0x18cc2f185d10046))) (q (q (w 0x1c00080030012 0x1cec2e8801a8027 0xc00c80130e9e 0xc2ea800f0012) (w 0x2605c80328007 0x6ca001c0030eb1 0x130c406861b0766 0x3e00185770002)) (q (w 0x974014816f0a79 0x4e340868f0d12 0xd7c4cb80c50249 0x16b41d682db06b6) (w 0x15dc3a8802b0026 0x31bc324866b12c6 0x8c001852909d6 0x1b3c00782a30002)))))) (q (q (q (q (q (w 0x13ac637815f0d12 0x8c46189630a52 0x78c39d80030aee 0x1cea007c7510bc2) (w 0x8c001800f126a 0x1d52007c2e503c6 0x4e00185771072 0xa00cc9350005)) (q (w 0x1124007801b80e6 0x2d40dd400f8036 0x3c000875d0eb6 0x3e007875a8037) (w 0x1d542a5851500e9 0x3c05a801b0006 0x25d40014021800e 0xc16e80208007))) (q (q (w 0x1d5c003801b0eaa 0x1d5a001c00f0ba2 0x174400187550032 0xe39d8007001e) (w 0x3c05684fd0001 0x1d5c00380130006 0x25a000c00f0ba2 0x12f403f40038172)) (q (w 0x14c2608877070a 0xe2007c5910c4a 0x117468140138972 0x4cc65d40198212) (w 0x865e48b0e8037 0x272012c0010ebd 0x73435c85f30cde 0x5d44e88c6b18b2)))) (q (q (q (w 0x3192014c4eb01ee 0x27dc0e680cd0cae 0x23940b88cdf0e32 0x11c07b85d70eae) (w 0x1d3a015c0070eaa 0x2c54243402d806a 0x6a466f84f1132e 0x9b40ea81fb02fe)) (q (w 0x239401486f9011a 0x3dc2eb87570fe6 0x8f4015802d0e1a 0x1cec3aa805d0e9e) (w 0x17643a88007004a 0x11a014c759004a 0xae2ec87510096 0x1d54054848100f1))) (q (q (w 0x12c386402d800e 0x1cec02e802b005a 0x942ec80290ea2 0x1d5c1ee845c8053) (w 0xae2eb871913ee 0x1b44f183d50031 0x1d44691800109d6 0xac00387550bb2)) (q (w 0x1cec3aa805d1636 0x401285d90ea2 0x12040584019800e 0x21042d482350d06) (w 0x1d443aa805d0a96 0x1764014801907ce 0x1d3a00cc007004a 0x643ac87530026))))) (q (q (q (q (w 0x942ec87510022 0x1c3404a8d228027 0x1d6431580090e76 0x942ec87510ea6) (w 0x263ad80190026 0x9a2009c47f0161 0x13c400e801308f6 0x13ac2b38a1d18de)) (q (w 0x9c49640138a96 0x18fc175815d0cd6 0x32c066803b0516 0x152c62c8127039a) (w 0x6a00ec04701ee 0x2342068563021a 0x740b6816f0df2 0x11c00987570602))) (q (q (w 0x1c3a7844d0eaa 0xb740bf80168037 0x1e40ae828a802f 0x19d4002401d8196) (w 0x7c0378b3b0ca6 0x3164583816f0076 0xcc3868013003a 0x1d3c2a5844d0036)) (q (w 0x1d4439d875500ba 0x176400480190ea6 0x133a002c007004a 0x1a944b980c70b92) (w 0x1c92009c0010a96 0xc4c010401b87ae 0x4c18b80fd0036 0xa00dc0f703b2)))) (q (q (q (w 0xe054845100a2 0x152c001801b0e19 0x1d4439d875500ba 0x942ec80190ea6) (w 0x1c0008009000a 0x161718c028007 0x20f449680170c01 0xa004c0cb0a96)) (q (w 0x457980250bb6 0x5e00787748007 0x176400b800f00cd 0x942e780250eba) (w 0xaac5f28352801f 0x5e00180010362 0x20200cc001070d 0x10dc00b401b820e))) (q (q (w 0xc27589570126 0x12040b984d11a46 0x206400d8100802f 0x17dc22a80170df2) (w 0x1d3c3ac80a9085e 0x6401287530046 0x176c39d800f0e1a 0x6dc3ac400f804a)) (q (w 0x1d9a00bc025001e 0x94007801702ae 0x125c118400f8e1a 0x1c644fb8657075e) (w 0x178c02e875502e2 0x1c001800f007e 0x5e01282b90ea6 0x1cec37c80f70c8d))))))))) (q (q (q (q (q (w 0x18ac27b816d02f6 0x3c3ac87510006 0x3600b800d004a 0x3e22689f5084d) (w 0x1d3c01285db0019 0x176451d8750801b 0x1c00187550e76 0x45fe8025001a)) (q (w 0x11403e8ca6801b 0xfc2b0401788a2 0xc00380010037 0x22c60a8840803f) (w 0x62457684cf07c2 0x1fe423f86010c0a 0x12040028ab30cc6 0xc006854b05da))) (q (q (w 0x1d743aa873b0002 0x942ec87510022 0x8600387530eb6 0x24b40bf809f0e19) (w 0x1d742a580210902 0x1d5400687530022 0x1d6c01285d90ea2 0x17043fe4021800e)) (q (w 0x140f288a90cc6 0xf9c42082530902 0x152c3a982ed0042 0x17643a880110eba) (w 0x1d54006875b004a 0x8aa010c0070006 0x14344e089570686 0x9e00380030b3e)))) (q (q (q (w 0x166c36383ef0b51 0x152c129825b0192 0x772014c0030002 0x27ec2cd81ab002a) (w 0xbac1d580270052 0x10c00782d905ba 0x113426180a9014e 0x152c010874f000a)) (q (w 0x443ae8755001a 0x1d6c01285d90ea2 0x1c3400380010006 0x25141488100801f) (w 0x3244888979002e 0x2a4006859f04a6 0x5a00ac0030002 0x1be40d5823f13b2))) (q (q (w 0x27ec63889010b36 0x10c00582eb002a 0x16fc1ac80a908a2 0x3457d854b000a) (w 0x1c3400380010006 0x84008875d001e 0x1d6c01285d90ea2 0x943f480070eaa)) (q (w 0x1402e801e800b 0x400d80048017 0x1442003c003000e 0x12007c00300ca) (w 0x1d4c001800d0082 0xe1a003c0070016 0x1382005c00100ba 0x12e40b6840d13ea))))) (q (q (w 0x1d5c09186f90b26 0x3dc02d801d001e 0x1d3c39d82c3089a 0x1400381190ebe) (w 0x8c00c800b001a 0x22003c0030002 0x3dc5ad80130622 0x3408c873b0586)) (q (w 0x1400c80070016 0x2ff2001c0030046 0x457980030002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h78 h79 h96 h106 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742721 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1046 21),Z2048,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z180,Z1305,(R u14 Z2345 14),Z3517⟩,⟨(R u79 Z539 79),(R u79 Z1591 79),Z2586,Z3911⟩,⟨Z894,(R u101 Z1891 101),Z2823,Z4138⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1106 85),(R u106 Z2156 106),(R Z3261 u125 125)⟩,⟨(R u79 Z334 79),Z1355,Z2394,Z3613⟩,⟨(R (R Z587 u44 44) u140 140),(R u106 Z1753 106),Z2676,Z4018⟩,⟨Z927,(R u101 Z1937 101),Z2862,Z4167⟩⟩,⟨⟨(R u1 Z102 1),(R Z1154 u151 151),(R Z2218 u105 105),Z3318⟩,⟨(R u1 Z415 1),(R Z1442 u96 96),(R u79 Z2428 79),Z3689⟩,⟨Z617,(R Z1791 u33 33),Z2695,Z4056⟩,⟨Z968,(R u101 Z1986 101),(R u57 Z2923 57),Z968⟩⟩,⟨⟨Z156,Z1214,Z2276,Z3422⟩,⟨(R u106 Z495 106),Z1507,Z2483,Z3817⟩,⟨(R (R u14 Z695 14) u142 142),Z1831,Z2790,Z4104⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2025,(R u123 (R u121 Z3041 121) 123),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),Z2052,(R (R Z3206 u122 122) u125 125)⟩,⟨Z184,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2361 106),Z3524⟩,⟨(R u79 Z544 79),Z1597,(R (R Z2592 u113 113) u122 122),Z3922⟩,⟨Z899,(R u37 Z1906 37),(R Z2832 u53 53),Z4145⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1110 85),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3296⟩,⟨(R u79 Z346 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2408 u15 15),Z3639⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1761 u97 97),Z2680,Z4027⟩,⟨Z936,(R u101 Z1941 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z936⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),Z2254,Z3323⟩,⟨(R u65 Z437 65),(R u21 Z1449 21),Z2444,Z3697⟩,⟨(R (R Z669 u69 69) u78 78),Z1800,Z2753,Z4062⟩,⟨Z972,(R u101 Z1996 101),(R u57 Z2927 57),Z972⟩⟩,⟨⟨Z160,Z1221,(R u37 Z2290 37),Z3430⟩,⟨(R u106 Z505 106),(R u14 Z1519 14),Z2487,Z3822⟩,⟨(R u79 Z773 79),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2794,Z4111⟩,⟨Z1027,Z2029,(R Z3104 u122 122),Z1027⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1078 21),Z2057,Z3211⟩,⟨Z247,Z1331,(R u106 Z2372 106),Z3551⟩,⟨(R u79 Z550 79),Z1712,Z2610,Z3930⟩,⟨(R Z904 u17 17),(R u37 Z1911 37),Z2841,Z4151⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1130 21),Z2181,Z3304⟩,⟨Z400,Z1423,Z2413,Z3649⟩,⟨Z603,Z1772,Z2686,Z4034⟩,⟨Z945,(R u37 Z1961 37),Z2887,Z945⟩⟩,⟨⟨(R u65 Z130 65),Z1188,(R u106 Z2262 106),Z3328⟩,⟨(R u14 Z465 14),(R u21 Z1462 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u14 Z683 14),(R Z1813 u97 97),Z2767,(R (R Z4069 u32 32) u96 96)⟩,⟨(R Z988 u81 81),Z2009,(R u123 (R u121 Z3027 121) 123),(R Z988 u81 81)⟩⟩,⟨⟨Z172,(R Z1232 u96 96),(R u101 Z2311 101),Z3495⟩,⟨Z516,Z1544,Z2548,Z3854⟩,⟨(R u14 Z790 14),Z1866,(R Z2803 u117 117),Z4125⟩,⟨Z1035,Z2034,(R u57 Z3117 57),Z1035⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1085 21),(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z297 u69 69) u78 78),(R (R Z1339 u89 89) u122 122),Z2385,Z3603⟩,⟨Z565,(R (R Z1734 u33 33) u42 42),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3936⟩,⟨Z922,(R u101 Z1932 101),(R Z2855 u117 117),Z4163⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1141 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3314 u96 96)⟩,⟨Z404,Z1435,(R u79 Z2418 79),Z3665⟩,⟨Z613,Z1782,Z2690,Z4047⟩,⟨(R Z957 u17 17),(R u37 Z1972 37),Z2908,(R Z957 u17 17)⟩⟩,⟨⟨Z150,Z1195,Z2266,Z3375⟩,⟨(R u14 Z476 14),(R u85 Z1487 85),Z2475,Z3774⟩,⟨(R u14 Z687 14),Z1818,Z2771,(R (R Z4075 u32 32) u96 96)⟩,⟨Z995,Z2019,(R u123 (R u121 Z3037 121) 123),Z995⟩⟩,⟨⟨Z176,(R u57 Z1248 57),(R u14 Z2333 14),Z3501⟩,⟨Z528,Z1566,(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3903 u32 32) u96 96)⟩,⟨(R u79 Z810 79),Z1870,Z2812,Z4132⟩,⟨Z1039,Z2044,Z3178,Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1050 21),Z2049,Z3200⟩,⟨Z181,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u14 Z2349 14),Z3519⟩,⟨Z541,Z1592,(R (R Z2588 u113 113) u122 122),Z3914⟩,⟨Z896,(R u101 Z1895 101),Z2824,Z4139⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1107 85),(R u106 Z2161 106),Z3291⟩,⟨(R u79 Z335 79),Z1358,Z2399,Z3632⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1754,Z2677,(R (R Z4019 u32 32) u96 96)⟩,⟨Z929,(R u101 Z1938 101),Z2863,Z929⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1156 85),(R u106 Z2250 106),Z3319⟩,⟨(R u1 Z420 1),(R Z1445 u96 96),Z2435,Z3690⟩,⟨(R u14 Z628 14),Z1796,Z2697,Z4057⟩,⟨Z969,(R u101 Z1987 101),(R u57 Z2924 57),Z969⟩⟩,⟨⟨Z157,Z1215,(R u37 Z2278 37),Z3424⟩,⟨Z499,(R u14 Z1510 14),Z2484,Z3818⟩,⟨(R (R u14 Z696 14) u142 142),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2791,Z4105⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2026,Z3052,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2054,(R (R Z3207 u122 122) u125 125)⟩,⟨Z185,Z1325,(R u106 Z2366 106),Z3525⟩,⟨(R u79 Z545 79),(R u79 Z1598 79),(R Z2593 u122 122),Z3924⟩,⟨Z900,(R u37 Z1907 37),Z2838,Z4146⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1111 85),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3298⟩,⟨Z370,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2409,Z3641⟩,⟨Z596,Z1765,Z2683,Z4030⟩,⟨Z941,Z1958,(R (R (R Z2881 u52 52) u64 64) u184 184),Z941⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1171 85),Z2256,Z3325⟩,⟨Z459,(R u21 Z1452 21),Z2450,Z3703⟩,⟨(R u14 Z672 14),Z1801,Z2764,Z4063⟩,⟨Z980,(R u101 Z1997 101),(R u57 Z2928 57),Z980⟩⟩,⟨⟨Z161,Z1224,(R u37 Z2291 37),Z3488⟩,⟨(R Z506 u78 78),(R u14 Z1520 14),(R u57 Z2490 57),Z3823⟩,⟨(R u79 Z775 79),Z1848,Z2796,Z4112⟩,⟨Z1029,Z2030,(R u57 Z3106 57),Z1029⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1080 21),Z2060,Z3225⟩,⟨(R u14 Z261 14),(R (R Z1336 u89 89) u122 122),(R Z2379 u78 78),Z3555⟩,⟨(R u79 Z551 79),Z1724,Z2613,Z3931⟩,⟨(R Z906 u17 17),(R u37 Z1912 37),Z2849,Z4152⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1131 21),Z2183,Z3307⟩,⟨Z401,Z1424,(R u79 Z2415 79),Z3651⟩,⟨Z605,Z1773,Z2687,(R (R Z4035 u32 32) u96 96)⟩,⟨Z946,(R u37 Z1969 37),Z2896,Z946⟩⟩,⟨⟨Z139,Z1189,(R u106 Z2263 106),Z3351⟩,⟨(R u14 Z470 14),(R Z1470 u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3767⟩,⟨(R u14 Z684 14),(R Z1814 u97 97),Z2768,(R (R Z4070 u32 32) u96 96)⟩,⟨Z989,Z2011,(R u123 (R u121 Z3028 121) 123),Z989⟩⟩,⟨⟨Z173,(R u57 Z1239 57),(R (R Z2325 u105 105) u125 125),Z3496⟩,⟨Z520,(R (R Z1547 u78 78) u96 96),Z2560,Z3866⟩,⟨(R u14 Z792 14),Z1867,(R Z2804 u117 117),Z4126⟩,⟨Z1036,Z2035,(R u57 Z3118 57),Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1102 u150 150),(R u57 Z2083 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1340 u122 122),Z2387,Z3608⟩,⟨Z566,(R (R Z1737 u33 33) u42 42),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3937⟩,⟨Z923,(R u101 Z1933 101),(R Z2856 u117 117),Z4164⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1142 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3315 u96 96)⟩,⟨Z405,Z1436,(R u79 Z2421 79),Z3666⟩,⟨Z614,Z1785,Z2691,(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z959 u17 17),(R u37 Z1974 37),Z2909,(R Z959 u17 17)⟩⟩,⟨⟨Z151,Z1201,Z2267,Z3380⟩,⟨(R Z483 u42 42),(R (R Z1496 u89 89) u125 125),Z2477,Z3810⟩,⟨(R u14 Z689 14),Z1819,(R Z2776 u53 53),(R (R Z4076 u32 32) u96 96)⟩,⟨Z1001,Z2020,(R u123 (R u121 Z3038 121) 123),Z1001⟩⟩,⟨⟨Z177,(R u57 Z1251 57),(R u14 Z2339 14),Z3503⟩,⟨Z532,Z1571,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩,⟨(R u79 Z812 79),(R u37 Z1879 37),Z2813,Z4133⟩,⟨Z1040,Z2045,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1040⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2050,Z3204⟩,⟨Z182,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2356 106),Z3521⟩,⟨Z542,(R u79 Z1595 79),(R (R Z2589 u113 113) u122 122),Z3916⟩,⟨Z897,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2829 u53 53),Z4140⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1108 85),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3292⟩,⟨(R u79 Z343 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3633⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u106 Z1755 106),Z2678,Z4024⟩,⟨(R Z930 u81 81),(R u101 Z1939 101),Z2869,(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1157 85),(R u106 Z2251 106),Z3321⟩,⟨(R Z429 u137 137),(R Z1446 u96 96),Z2437,Z3691⟩,⟨(R u79 Z657 79),Z1797,Z2698,Z4058⟩,⟨Z970,(R u101 Z1988 101),(R u57 Z2925 57),Z970⟩⟩,⟨⟨Z158,Z1218,(R u37 Z2281 37),Z3427⟩,⟨(R u106 Z500 106),(R u14 Z1517 14),Z2485,Z3820⟩,⟨(R u79 Z771 79),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2792,Z4107⟩,⟨Z1018,Z2027,(R u123 Z3085 123),Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,Z2055,(R (R Z3209 u122 122) u125 125)⟩,⟨Z186,Z1326,(R u106 Z2367 106),Z3545⟩,⟨Z546,(R u79 Z1599 79),Z2594,(R (R Z3925 u32 32) u96 96)⟩,⟨Z901,(R u37 Z1908 37),Z2839,Z4147⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1112 85),(R (R u106 Z2169 106) u122 122),Z3301⟩,⟨(R Z375 u136 136),(R Z1388 u89 89),Z2411,Z3644⟩,⟨Z599,Z1770,Z2684,Z4031⟩,⟨Z943,(R u37 Z1959 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z943⟩⟩,⟨⟨(R u65 Z127 65),Z1180,(R u106 Z2260 106),Z3326⟩,⟨(R u14 Z460 14),(R u21 Z1458 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u14 Z674 14),Z1808,Z2765,Z4064⟩,⟨Z982,(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z982⟩⟩,⟨⟨Z162,Z1227,(R Z2299 u173 173),Z3489⟩,⟨Z512,(R Z1522 u32 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3824⟩,⟨Z777,Z1851,Z2797,Z4113⟩,⟨Z1032,Z2031,(R u57 Z3111 57),Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1081 21),Z2061,Z3227⟩,⟨(R Z270 u5 5),(R (R Z1337 u89 89) u122 122),Z2382,Z3557⟩,⟨(R u79 Z555 79),Z1725,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3932⟩,⟨(R Z908 u17 17),(R u37 Z1913 37),Z2850,Z4153⟩⟩,⟨⟨Z87,(R u21 Z1133 21),Z2185,(R Z3312 u96 96)⟩,⟨Z402,Z1428,Z2416,Z3661⟩,⟨Z611,Z1774,Z2688,Z4041⟩,⟨Z954,(R u37 Z1970 37),Z2900,Z954⟩⟩,⟨⟨Z141,Z1192,(R u106 Z2264 106),Z3352⟩,⟨(R u14 Z471 14),(R u85 Z1475 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3769⟩,⟨(R u14 Z685 14),(R Z1815 u97 97),Z2769,(R (R Z4071 u32 32) u96 96)⟩,⟨Z990,Z2016,(R u123 (R u121 Z3029 121) 123),Z990⟩⟩,⟨⟨Z174,(R u57 Z1242 57),Z2329,Z3498⟩,⟨Z521,(R (R Z1550 u78 78) u96 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨Z795,Z1868,Z2806,Z4129⟩,⟨Z1037,Z2042,(R u57 Z3124 57),Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1104 85),(R (R Z2086 u33 33) u42 42),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z326 u5 5) u15 15),Z1341,Z2388,Z3610⟩,⟨Z567,(R u106 Z1749 106),(R Z2643 u113 113),Z3938⟩,⟨Z924,(R u101 Z1934 101),(R Z2858 u117 117),Z4165⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1143 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3316 u96 96)⟩,⟨(R u1 Z408 1),Z1440,(R u79 Z2424 79),Z3668⟩,⟨Z615,(R Z1787 u33 33),Z2692,Z4053⟩,⟨(R Z962 u17 17),(R Z1983 u167 167),Z2910,(R Z962 u17 17)⟩⟩,⟨⟨Z152,(R Z1203 u32 32),Z2268,Z3384⟩,⟨Z488,Z1500,Z2478,Z3811⟩,⟨(R u14 Z690 14),Z1822,(R Z2777 u53 53),(R (R Z4077 u32 32) u96 96)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2022,(R u123 (R u121 Z3039 121) 123),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z178,(R Z1256 u17 17),Z2343,Z3505⟩,⟨(R Z533 u15 15),(R (R Z1574 u15 15) u32 32),Z2579,Z3909⟩,⟨Z821,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2814,Z4134⟩,⟨Z1041,Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1041⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1060 85),Z2051,(R (R Z3205 u122 122) u125 125)⟩,⟨Z183,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2358,Z3522⟩,⟨(R u79 Z543 79),(R u79 Z1596 79),(R (R Z2591 u113 113) u122 122),Z3917⟩,⟨Z898,Z1905,(R Z2830 u53 53),Z4144⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1109 85),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3293⟩,⟨(R u79 Z344 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2406 u15 15),Z3635⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u106 Z1758 106),Z2679,Z4025⟩,⟨(R Z932 u81 81),(R u101 Z1940 101),Z2875,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1159 85),(R u106 Z2253 106),Z3322⟩,⟨(R u65 Z434 65),Z1447,Z2439,Z3694⟩,⟨(R u79 Z660 79),Z1798,Z2699,Z4061⟩,⟨Z971,(R u101 Z1995 101),(R u57 Z2926 57),Z971⟩⟩,⟨⟨Z159,Z1220,(R u37 Z2287 37),Z3428⟩,⟨(R u106 Z501 106),Z1518,Z2486,Z3821⟩,⟨(R u79 Z772 79),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2793,Z4110⟩,⟨Z1020,Z2028,(R u123 Z3088 123),Z1020⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1077 21),Z2056,(R Z3210 u122 122)⟩,⟨Z187,Z1328,Z2369,Z3546⟩,⟨Z547,(R Z1601 u96 96),Z2607,Z3928⟩,⟨Z903,(R u37 Z1910 37),Z2840,Z4150⟩⟩,⟨⟨(R u65 Z69 65),Z1129,Z2170,Z3302⟩,⟨Z399,Z1422,(R u79 Z2412 79),Z3645⟩,⟨Z600,Z1771,Z2685,Z4033⟩,⟨Z944,(R u37 Z1960 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z944⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R u106 Z2261 106),Z3327⟩,⟨Z462,(R u21 Z1461 21),(R (R Z2457 u44 44) u176 176),Z3755⟩,⟨(R u14 Z682 14),Z1809,Z2766,(R (R Z4067 u32 32) u96 96)⟩,⟨(R Z983 u81 81),(R u101 Z2000 101),(R u123 (R u121 Z3026 121) 123),(R Z983 u81 81)⟩⟩,⟨⟨Z164,(R Z1230 u96 96),(R u101 Z2304 101),Z3491⟩,⟨Z515,Z1533,Z2541,Z3825⟩,⟨(R u14 Z788 14),Z1865,(R Z2802 u117 117),Z4124⟩,⟨Z1033,Z2033,(R u57 Z3112 57),Z1033⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1083 21),(R u57 Z2076 57),Z3231⟩,⟨Z285,(R (R Z1338 u89 89) u122 122),Z2383,Z3559⟩,⟨(R u79 Z556 79),Z1728,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3933⟩,⟨Z920,(R Z1931 u166 166),Z2852,Z4162⟩⟩,⟨⟨Z88,(R u21 Z1140 21),Z2188,(R Z3313 u96 96)⟩,⟨Z403,Z1434,(R u79 Z2417 79),Z3663⟩,⟨Z612,Z1775,Z2689,Z4046⟩,⟨Z956,(R u37 Z1971 37),Z2906,Z956⟩⟩,⟨⟨Z149,Z1194,(R u106 Z2265 106),Z3373⟩,⟨Z473,(R u85 Z1481 85),Z2464,Z3773⟩,⟨(R u14 Z686 14),(R Z1817 u97 97),Z2770,(R (R Z4072 u32 32) u96 96)⟩,⟨Z992,Z2017,(R u123 (R u121 Z3036 121) 123),Z992⟩⟩,⟨⟨Z175,(R u57 Z1245 57),Z2332,Z3500⟩,⟨Z522,Z1553,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3895⟩,⟨(R u79 Z808 79),Z1869,Z2811,Z4131⟩,⟨Z1038,Z2043,Z3158,Z1038⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u85 Z1105 85),(R u106 Z2154 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z331 79),Z1352,Z2390,Z3612⟩,⟨Z576,(R u106 Z1752 106),Z2674,Z4017⟩,⟨Z925,(R u101 Z1936 101),Z2859,Z4166⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u1 Z414 1),(R Z1441 u96 96),(R u79 Z2426 79),Z3670⟩,⟨Z616,(R Z1788 u33 33),Z2693,Z4055⟩,⟨Z967,(R u101 Z1985 101),Z2911,Z967⟩⟩,⟨⟨Z155,(R Z1206 u32 32),Z2269,Z3412⟩,⟨(R u106 Z489 106),(R u14 Z1506 14),Z2482,Z3816⟩,⟨(R (R u14 Z693 14) u142 142),Z1825,(R Z2778 u53 53),(R (R Z4078 u32 32) u96 96)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2023,(R u123 (R u121 Z3040 121) 123),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z179,Z1288,(R u14 Z2344 14),Z3506⟩,⟨(R Z538 u15 15),(R (R Z1577 u15 15) u32 32),Z2583,Z3910⟩,⟨Z883,(R u101 Z1889 101),Z2815,Z4137⟩,⟨(R u21 Z1044 21),Z2047,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1044 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

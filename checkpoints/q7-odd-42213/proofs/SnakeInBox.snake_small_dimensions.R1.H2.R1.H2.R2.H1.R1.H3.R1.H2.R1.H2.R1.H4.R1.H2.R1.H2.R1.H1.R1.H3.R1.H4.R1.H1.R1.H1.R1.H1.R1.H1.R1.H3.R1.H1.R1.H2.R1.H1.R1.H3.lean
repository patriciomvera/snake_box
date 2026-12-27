import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2756114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (lf 122608365592727) (lf 105015642808479) (lf 130307497435301)) (node (node (lf 110511187370119) (lf 125354526933016) (lf 110511187370119) (lf 110511187370119)) (lf 127005338427527) (lf 44535120453701) (lf 15906676909)) (node (node (lf 29138736029715) (lf 15771959336) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 16040845519) (lf 139104999932092)) (node (node (lf 100615985488007) (lf 136353669906516) (lf 100615985488007) (lf 100615985488007)) (lf 1531963) (lf 14564270233) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (lf 10625612834976808796176) (lf 1630403) (lf 9076870068535266394278)) (node (node (lf 42333143965709) (lf 117658213859356) (lf 42333143965709) (lf 42333143965709)) (lf 128104984289417) (lf 7969930299079227113608) (lf 131407143362735)) (node (node (lf 117108257235091) (lf 12080627764) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783081) (lf 14027432081) (lf 3227907)) (node (node (lf 84122774184073) (lf 15435915366) (lf 84122774184073) (lf 84122774184073)) (lf 35738221977645) (lf 68725718491165) (lf 3506487))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (lf 95119098552453) (lf 125908377215173) (lf 15638257893)) (node (node (lf 25840603766799) (lf 117658348077086) (lf 25840603766799) (lf 25840603766799)) (lf 1417261) (lf 1679437) (lf 2023651)) (node (node (lf 7822230220957683957892) (lf 117660629778496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282405043) (lf 120960776315076) (lf 3277077)) (node (lf 120407194837147) (lf 106115557138589) (lf 9298154428528259072156) (lf 3293509))) (node (node (node (lf 1122313) (lf 126453501706256) (lf 1122313) (lf 1122313)) (lf 30239321546759) (lf 56630687948871) (lf 16712016041)) (node (node (lf 792713258540826760) (lf 15301640227) (lf 792713258540826760) (lf 792713258540826760)) (lf 12684992653) (lf 15906480269) (lf 16712122584)) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 119311441764553) (lf 3522847)) (node (lf 990878240020267148) (lf 69823350956087) (lf 122060556402896) (lf 3211601)))) (node (node (node (node (lf 1161947396767268868) (lf 3408231) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 999903581552459918) (lf 4362592317) (lf 1062975421309026468)) (node (node (lf 110510650499205) (lf 136349643374616) (lf 110510650499205) (lf 110510650499205)) (lf 1035927981531652230) (lf 12101532530700077023300) (lf 139104127590605)) (node (node (lf 15944596496389) (lf 100067638165556) (lf 15944596496389) (lf 15944596496389)) (lf 11745419407) (lf 1712209) (lf 8523735103)) (node (node (lf 6715326495144419672198) (lf 126458199326806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685107355) (lf 1794139) (lf 3457327))) (node (node (node (lf 78582687194285503361908741) (lf 3449251) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29140078370853) (lf 55530505183301) (lf 9076870067985174806694)) (node (node (lf 95117487743109) (lf 15771861020) (lf 95117487743109) (lf 95117487743109)) (lf 1044928033423917192) (lf 8560262142083443753096) (lf 16040960177)) (node (node (lf 86321931657349) (lf 116560447045686) (lf 86321931657349) (lf 86321931657349)) (lf 11879702673) (lf 1712273) (lf 3326211)) (node (node (lf 972861642219094152) (lf 15436071014) (lf 972861642219094152) (lf 972861642219094152)) (lf 33538661785629) (lf 139103053766869) (lf 3277117))) (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (lf 125905424130181) (lf 117111747289221) (lf 16712016103)) (node (node (lf 96217938927759) (lf 15771877406) (lf 96217938927759) (lf 96217938927759)) (lf 7315267629) (lf 7315497029) (lf 1859763)) (node (node (lf 47830433718291) (lf 15772155968) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 990910679573102740) (lf 3424537)) (node (lf 837756402579759250) (lf 139101174472861) (lf 14967070935) (lf 3342663))) (node (node (node (lf 40134925950983) (lf 9664708624) (lf 40134925950983) (lf 40134925950983)) (lf 56628540137479) (lf 127007486189767) (lf 893035)) (node (node (lf 936845489248256136) (lf 16912449571) (lf 936845489248256136) (lf 936845489248256136)) (lf 1433647) (lf 6376005711) (lf 16980598971)) (node (node (lf 87421443301523) (lf 125357748158536) (lf 87421443301523) (lf 87421443301523)) (lf 170428463505430) (lf 16711885015) (lf 3309861)) (node (lf 990895282651824268) (lf 69823216705591) (lf 14765719760) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 35736342749213) (lf 106115691421873) (lf 1612349146718330950)) (node (node (lf 110511187435657) (lf 10469269532) (lf 110511187435657) (lf 110511187435657)) (lf 57727112224777) (lf 12101532530700077023240) (lf 1957999)) (node (node (lf 46730922074117) (lf 116560312827956) (lf 46730922074117) (lf 46730922074117)) (lf 16040452239) (lf 14027448521) (lf 8523849849)) (node (node (lf 18143619768341) (lf 138552827412566) (lf 18143619768341) (lf 18143619768341)) (lf 12550824091) (lf 14832853147) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 55528894308389) (lf 55531042086981) (lf 57731273498665)) (node (node (lf 112711552868493) (lf 10603487262) (lf 112711552868493) (lf 112711552868493)) (lf 10994736881380318609442) (lf 1794253) (lf 15638077617)) (node (node (lf 117108257235077) (lf 12214689846) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766673) (lf 745559) (lf 3514795)) (node (node (lf 118757524668552) (lf 16913358972) (lf 118757524668552) (lf 118757524668552)) (lf 95509714830349899919622172) (lf 16980353237) (lf 3408193))) (node (node (node (lf 11208302727) (lf 98965710602256) (lf 11208302727) (lf 11208302727)) (lf 810742502202318980) (lf 8412634141899923931268) (lf 136904835915945)) (node (node (lf 113810124955783) (lf 11274616867) (lf 113810124955783) (lf 113810124955783)) (lf 7315234829) (lf 14832771277) (lf 16712130743)) (node (node (lf 30238247673863) (lf 13423370312) (lf 30238247673863) (lf 30238247673863)) (lf 169328817643540) (lf 122610110881943) (lf 3244315)) (node (lf 1286173) (lf 139100905906333) (lf 14966972575) (lf 3490121))) (node (node (node (lf 40134925950981) (lf 92369177608216) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 127007083520135) (lf 1925347)) (node (node (lf 188435) (lf 105564391079976) (lf 188435) (lf 188435)) (lf 4228243495) (lf 7449862223) (lf 8389501021)) (node (node (lf 100615985504407) (lf 136352864600136) (lf 100615985504407) (lf 100615985504407)) (lf 100617327796375) (lf 136903762043033) (lf 3309863)) (node (lf 52231030448159) (lf 69823216607263) (lf 1603340847951945796) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 18143888220177) (lf 106115624304816) (lf 131407277777095)) (node (node (lf 7379382255801213173892) (lf 105563585773596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10920940892388331913224) (lf 119310502125705) (lf 13503584176538449985582)) (node (node (lf 46732801187861) (lf 12080472116) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 14027432137) (lf 211114689265728)) (node (node (lf 1261025489527685140) (lf 15772450916) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35738222026805) (lf 51133398294557) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (lf 88253503491431971867082756) (lf 11953940565911115702276) (lf 66527500738633)) (node (node (lf 918828891648401540) (lf 105563719991326) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532079) (lf 1925327) (lf 130857723101360)) (node (node (lf 117110136348821) (lf 12214845494) (lf 117110136348821) (lf 117110136348821)) (lf 12953460905) (lf 6241820693) (lf 3244301)) (node (node (lf 50029859676187) (lf 16644030584) (lf 50029859676187) (lf 50029859676187)) (lf 103916399665309) (lf 16980353181) (lf 3547567))) (node (node (node (lf 13355835527) (lf 109960827043856) (lf 13355835527) (lf 13355835527)) (lf 1026919682631049348) (lf 56630151028807) (lf 15638241449)) (node (node (lf 927837191354310790) (lf 1597475) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906250925) (lf 15906480325) (lf 2039929)) (node (node (lf 47830836371475) (lf 15436636262) (lf 47830836371475) (lf 47830836371475)) (lf 103915996881045) (lf 1108007568621101206) (lf 3359007)) (node (lf 85837127663781805736230924) (lf 1564735) (lf 14967087313) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 13087473688) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 7896134315035445444742) (lf 68726792429613)) (node (node (lf 12013723795) (lf 117659019165736) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 14027448463) (lf 139105067180253)) (node (node (lf 118209782161559) (lf 125358553464916) (lf 118209782161559) (lf 118209782161559)) (lf 1107989974220161174) (lf 136903762026697) (lf 3457321)) (node (lf 86441664369572614550765582) (lf 106115691372719) (lf 125909316706469) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 286725) (lf 286725)) (lf 855771350710796430) (lf 864796144299262110) (lf 1062977070778040516)) (node (node (lf 110512261111943) (lf 126454038577176) (lf 110512261111943) (lf 110512261111943)) (lf 127005875298439) (lf 40136939708425) (lf 16980484301)) (node (node (lf 46730922074131) (lf 136350717116456) (lf 46730922074131) (lf 46730922074131)) (lf 11879702671) (lf 14966972559) (lf 1139548160517701820)) (node (node (lf 118208171532423) (lf 138552693194836) (lf 118208171532423) (lf 118208171532423)) (lf 4228358203) (lf 16711884953) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (lf 303139) (lf 1859779) (lf 8781695141208057757862)) (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 792726454291169416) (lf 8560226109437932765320) (lf 1076488969238724782)) (node (node (lf 99516339626131) (lf 105565330604086) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 1712329) (lf 3252619)) (node (node (lf 119307280507017) (lf 15772467302) (lf 119307280507017) (lf 119307280507017)) (lf 35738221977629) (lf 14832853205) (lf 3522871))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (lf 125905692598437) (lf 117111478853765) (lf 136904835916005)) (node (node (lf 43432789811215) (lf 125354929586206) (lf 43432789811215) (lf 43432789811215)) (lf 3288703013) (lf 5436448837) (lf 2023603)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 120960776315028) (lf 3277079)) (node (lf 102815008776339) (lf 139101174472885) (lf 1826911) (lf 3342661))) (node (node (node (lf 22541129293831) (lf 15771762704) (lf 22541129293831) (lf 22541129293831)) (lf 56628540153895) (lf 56630687883271) (lf 15638012073)) (node (node (lf 936828446616682632) (lf 15435874339) (lf 936828446616682632) (lf 936828446616682632)) (lf 15906349229) (lf 8707854109071898083468) (lf 136905708339416)) (node (node (lf 47832446984199) (lf 1597566) (lf 47832446984199) (lf 47832446984199)) (lf 103366241058964) (lf 136903762043093) (lf 3326241)) (node (lf 990895282651873428) (lf 69823350956079) (lf 14899970264) (lf 3293521)))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (lf 999903581552427150) (lf 4362575921) (lf 1062977070777794724)) (node (node (lf 92919001325701) (lf 138548666662936) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 12101424440460528091144) (lf 139104127590573)) (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 44535523123217) (lf 8523604031)) (node (node (lf 7895918115861830975622) (lf 14362173526) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845873339) (lf 778331) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (lf 24741763391493) (lf 55531042054213) (lf 1908841)) (node (node (lf 112709673787525) (lf 136349911810076) (lf 112709673787525) (lf 112709673787525)) (lf 1044931881915957384) (lf 1486246157188972620) (lf 16040730801)) (node (node (lf 99516339658901) (lf 117659958689846) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 712789) (lf 3350935)) (node (node (lf 118757524684948) (lf 16643981419) (lf 118757524684948) (lf 118757524684948)) (lf 68723570810925) (lf 121510733455517) (lf 3277119))) (node (node (node (lf 4765048839) (lf 86871082516496) (lf 4765048839) (lf 4765048839)) (lf 99517413499013) (lf 125907840311429) (lf 15638257865)) (node (node (lf 113810124972175) (lf 136350046027806) (lf 113810124972175) (lf 113810124972175)) (lf 4094009381) (lf 5167947789) (lf 137455464104114)) (node (node (lf 17044108140551) (lf 136352327729216) (lf 17044108140551) (lf 17044108140551)) (lf 1482805) (lf 1761367) (lf 3473689)) (node (lf 981886983952629915) (lf 103915996946589) (lf 14967070879) (lf 3375433))) (node (node (node (lf 22541129293829) (lf 85772107743256) (lf 22541129293829) (lf 22541129293829)) (lf 88858040197222780681601030) (lf 113812943986823) (lf 909419)) (node (node (lf 936845489248239752) (lf 1032227) (lf 936845489248239752) (lf 936845489248239752)) (lf 3288719399) (lf 7449747535) (lf 16846119099)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 170427993604118) (lf 14564384921) (lf 3162407)) (node (lf 1302559) (lf 34638307647519) (lf 15504023779) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (lf 18144022437905) (lf 106115624304816) (lf 1612349146718330918)) (node (node (lf 110512261177481) (lf 92369446043676) (lf 110512261177481) (lf 110512261177481)) (lf 10920940892388331929636) (lf 12101532530700077006856) (lf 69826438291535)) (node (node (lf 46732801155093) (lf 117659824472116) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715618958) (lf 1712335) (lf 8523849793)) (node (node (lf 13745439023113) (lf 14362329174) (lf 13745439023113) (lf 13745439023113)) (lf 16845856923) (lf 14967070875) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 55528088969221) (lf 55531042021381) (lf 66527500755017)) (node (node (lf 112710479093893) (lf 92369580261406) (lf 112710479093893) (lf 112710479093893)) (lf 1433773) (lf 1925325) (lf 130857723298000)) (node (node (lf 117110136316053) (lf 15772074038) (lf 117110136316053) (lf 117110136316053)) (lf 12953460909) (lf 712723) (lf 3522821)) (node (node (lf 1269787) (lf 1032299) (lf 1269787) (lf 1269787)) (lf 106115557187765) (lf 14832803997) (lf 3440961))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (lf 1026919682631073957) (lf 8412670172895966150788) (lf 128108608430249)) (node (node (lf 113811198828687) (lf 12080021539) (lf 113811198828687) (lf 113811198828687)) (lf 11879686309) (lf 15906513101) (lf 16577781975)) (node (node (lf 47830433718279) (lf 14228676692) (lf 47830433718279) (lf 47830433718279)) (lf 169328347742228) (lf 135804653068439) (lf 3391773)) (node (lf 51129237069837) (lf 7084401006900703232156) (lf 122610245099679) (lf 3539273))) (node (node (node (lf 22541666230281) (lf 98966247473176) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196615) (lf 127008023109831) (lf 2056427)) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (lf 3154436111) (lf 14027448519) (lf 8389500989)) (node (node (lf 118208171548823) (lf 138551887888456) (lf 118208171548823) (lf 118208171548823)) (lf 135802505322647) (lf 14564368585) (lf 3375401)) (node (lf 34636696870935) (lf 96114251527134608856825886) (lf 1603340847951945764) (lf 3490135)))) (node (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (lf 35736342732825) (lf 12953567408) (lf 128108608413863)) (node (node (lf 7379454313395251101828) (lf 13087506460) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318121808009) (lf 119311039013061) (lf 16040911055)) (node (node (lf 46732801122309) (lf 15772057652) (lf 46732801122309) (lf 46732801122309)) (lf 26941055115281) (lf 14027432137) (lf 3162371)) (node (node (lf 1261021641035644936) (lf 136354743648356) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738222026781) (lf 68725718556749) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (lf 88255274378863047984037892) (lf 117111747322053) (lf 66527500738601)) (node (node (lf 918828892453707908) (lf 13087522846) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925295) (lf 1794243) (lf 130857454665904)) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (lf 11879653521) (lf 1531274456545656852) (lf 3326221)) (node (node (lf 10404369013426366930962) (lf 16912466044) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100906021045) (lf 139103053717709) (lf 3178821))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 56630687899719) (lf 136904835899593)) (node (node (lf 1187857) (lf 13422362659) (lf 1187857) (lf 1187857)) (lf 12684992677) (lf 13758931085) (lf 25233924200)) (node (node (lf 47832446984211) (lf 1597547) (lf 47832446984211) (lf 47832446984211)) (lf 103366241173668) (lf 1108004270018969750) (lf 3408159)) (node (lf 86322065875085) (lf 69823350956091) (lf 14967054545) (lf 3293515))) (node (node (node (lf 84122371432583) (lf 109961363914776) (lf 84122371432583) (lf 84122371432583)) (lf 127004935774343) (lf 8486430125394151096454) (lf 13429788191944845393964)) (node (node (lf 801725406134829203) (lf 125355600674856) (lf 801725406134829203) (lf 801725406134829203)) (lf 7449468943) (lf 14966972615) (lf 139104127525053)) (node (node (lf 100615985488019) (lf 126458065109076) (lf 100615985488019) (lf 100615985488019)) (lf 1107986125593821334) (lf 119311307448473) (lf 3506473)) (node (lf 86441664369572064459407374) (lf 106115691372703) (lf 130307766132933) (lf 3375461))))) (node (node (node (node (node (lf 155655) (lf 3539301) (lf 155655) (lf 155655)) (lf 999886538786652302) (lf 860289795624386718) (lf 1062977070778040484)) (node (node (lf 84122371432581) (lf 10201423896) (lf 84122371432581) (lf 84122371432581)) (lf 819750800968704134) (lf 57729259986953) (lf 16980484269)) (node (node (lf 29139004465171) (lf 138549740404776) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 16040714383) (lf 139104060407996)) (node (node (lf 118209782210711) (lf 14228111444) (lf 118209782210711) (lf 118209782210711)) (lf 1414164371881811994) (lf 136903761928345) (lf 3260715))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (lf 319523) (lf 1613893) (lf 9076843046387410583718)) (node (node (lf 9887797121271134814221) (lf 126454307012636) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1044931881915957412) (lf 8560262138234951729288) (lf 16040960233)) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783057) (lf 14027399313) (lf 3260675)) (node (node (lf 119307280490633) (lf 136354877866086) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311925) (lf 16980353243) (lf 3391803))) (node (node (node (lf 2617368583) (lf 3178881) (lf 2617368583) (lf 2617368583)) (lf 99517145063557) (lf 125907571875973) (lf 128108608659657)) (node (node (lf 9961593105863934074886) (lf 126454441230366) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094042157) (lf 6241787981) (lf 2056419)) (node (node (lf 17044108140563) (lf 126456722931776) (lf 17044108140563) (lf 17044108140563)) (lf 12148170899) (lf 118761551593620) (lf 3375385)) (node (lf 120407194820755) (lf 106115557073053) (lf 69825364418639) (lf 3211591))) (node (node (node (lf 22541666164743) (lf 136349106503696) (lf 22541666164743) (lf 22541666164743)) (lf 56627600613383) (lf 12027736550504854511622) (lf 136904835670185)) (node (node (lf 7674638247921714299016) (lf 1925155) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218125) (lf 1695823) (lf 16712007896)) (node (node (lf 84023517438318590189256710) (lf 116561655005256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499191) (lf 119311441764505) (lf 3178789)) (node (lf 990895282651873420) (lf 69823350956063) (lf 14899970256) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (lf 18144022470681) (lf 4362477601) (lf 1892455)) (node (node (lf 110511187370117) (lf 10201579544) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663461) (lf 99135754491495030974873608) (lf 139104127393965)) (node (node (lf 46731190542357) (lf 13087703092) (lf 46731190542357) (lf 46731190542357)) (lf 12819226767) (lf 1513254010252525584) (lf 69826438225983)) (node (node (lf 7896026205551422750854) (lf 15772336214) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819325083) (lf 14967087323) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (lf 55528357437477) (lf 46734143692805) (lf 66527500755045)) (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915941000) (lf 1695949) (lf 15906709713)) (node (node (lf 117108525703317) (lf 125356540198966) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 745557) (lf 3416479)) (node (node (lf 972861642219094152) (lf 16644923512) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723570810909) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 9597689991) (lf 9663963152) (lf 9597689991) (lf 9597689991)) (lf 125906229502117) (lf 125908377182341) (lf 15638257833)) (node (node (lf 113811198713999) (lf 138549069316126) (lf 113811198713999) (lf 113811198713999)) (lf 7315234853) (lf 7315628109) (lf 16712130791)) (node (node (lf 30238650343447) (lf 138551351017536) (lf 30238650343447) (lf 30238650343447)) (lf 33538661720085) (lf 1540282755446259734) (lf 3490073)) (node (lf 981886983818403986) (lf 139100905971885) (lf 14967038159) (lf 3408201))) (node (node (node (lf 22541666164741) (lf 86871619387416) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 127008023060679) (lf 1941739)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 7449731143) (lf 1135045110511911098)) (node (node (lf 118207768879251) (lf 13422649416) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036613654) (lf 136903762043081) (lf 3211559)) (node (lf 18144022454295) (lf 69823216672815) (lf 1053968771944571074) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 35736342749209) (lf 106115624304816) (lf 1612345848116068390)) (node (node (lf 110512261243017) (lf 98966515908636) (lf 110512261243017) (lf 110512261243017)) (lf 10920940888539839889416) (lf 114912455614661) (lf 69826438291503)) (node (node (lf 29139004465157) (lf 125356405981236) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 14027448465) (lf 8523817025)) (node (node (lf 10330320810210796666888) (lf 126459138850916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9224227824150620029082) (lf 1126021967399051418) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (lf 55528894341157) (lf 11953868503918762827780) (lf 66527500754985)) (node (node (lf 112711552966797) (lf 98966650126366) (lf 112711552966797) (lf 112711552966797)) (lf 1532077) (lf 1695939) (lf 130857723297968)) (node (node (lf 99516339626117) (lf 136351656640566) (lf 99516339626117) (lf 99516339626117)) (lf 11879686289) (lf 745491) (lf 3547567)) (node (node (lf 17044376608787) (lf 1925246) (lf 17044376608787) (lf 17044376608787)) (lf 106115557187741) (lf 16980353229) (lf 3506497))) (node (node (node (lf 10134610055) (lf 105562780467216) (lf 10134610055) (lf 10134610055)) (lf 1026915284316102788) (lf 1630279) (lf 16712016101)) (node (node (lf 927828394321764486) (lf 12214255651) (lf 927828394321764486) (lf 927828394321764486)) (lf 12685025453) (lf 14027432077) (lf 16577781943)) (node (node (lf 47832447000599) (lf 14362894422) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136010772) (lf 1108007568621101254) (lf 3440925)) (node (lf 85837127663781805736280084) (lf 9298023808194401632412) (lf 1004422578034032798) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 100065759117336) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 118211393151111) (lf 1941613)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 14966989007) (lf 8389369917)) (node (node (lf 100615582834823) (lf 13422805064) (lf 100615582834823) (lf 100615582834823)) (lf 855784546461073558) (lf 16711885013) (lf 3408169)) (node (lf 86441664369572614550798358) (lf 106115691405495) (lf 1603338648727093284) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 35736342732817) (lf 12953551024) (lf 131407143297191)) (node (node (lf 7379454317793297612932) (lf 109961632350236) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 128104984289445) (lf 128106595131529) (lf 16040911023)) (node (node (lf 83418980732527781374738436) (lf 136351522422836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416572945) (lf 1712333) (lf 3187075)) (node (node (lf 1261025489527685128) (lf 138553766936676) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33539064504349) (lf 51132995575837) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (lf 88255274414894044026257412) (lf 125907840344261) (lf 57731139051561)) (node (node (lf 1171471) (lf 109961766567966) (lf 1171471) (lf 1171471)) (lf 1925307) (lf 1925339) (lf 129757943038128)) (node (node (lf 6641530511650192507012) (lf 109964048269376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460881) (lf 119311307415701) (lf 3211535)) (node (lf 87421711769747) (lf 139100906021021) (lf 139103053717661) (lf 3227973))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 30239724216359) (lf 47833655336967) (lf 136904835899561)) (node (node (lf 44533509529617) (lf 14227767331) (lf 44533509529617) (lf 44533509529617)) (lf 11611185293) (lf 15906611405) (lf 136905708339416)) (node (node (lf 30238650327047) (lf 1925315) (lf 30238650327047) (lf 30238650327047)) (lf 103366241173652) (lf 1108007568553853078) (lf 3440927)) (node (lf 103914386137229) (lf 35738356211759) (lf 14832836817) (lf 3342667))) (node (node (node (lf 110510650499207) (lf 116558433779736) (lf 110510650499207) (lf 110510650499207)) (lf 100617059360903) (lf 8486466157489704943750) (lf 16980484325)) (node (node (lf 1220629) (lf 126455112319016) (lf 1220629) (lf 1220629)) (lf 91277957943850287122137102) (lf 16040714439) (lf 139105000063196)) (node (node (lf 118208171532435) (lf 14227955796) (lf 118208171532435) (lf 118208171532435)) (lf 1107989974220062870) (lf 136903762026649) (lf 3522857)) (node (lf 87421577519247) (lf 106115691307167) (lf 130307766132901) (lf 3391845))))) (node (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (lf 999903581552459926) (lf 1581121) (lf 1044961022799544484)) (node (node (lf 92918464454789) (lf 15771828248) (lf 92918464454789) (lf 92918464454789)) (lf 1035923583082487942) (lf 57729259970569) (lf 15906480301)) (node (node (lf 46731190509587) (lf 11275321384) (lf 46731190509587) (lf 46731190509587)) (lf 12819226791) (lf 8781650092566125265038) (lf 8523735135)) (node (node (lf 118209782145159) (lf 125358687682646) (lf 118209782145159) (lf 118209782145159)) (lf 12819341499) (lf 9150562459341049888920) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 46734412161093) (lf 9076870068535266164902)) (node (node (lf 86321394720901) (lf 10469859356) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 16040960209)) (node (node (lf 117110136283283) (lf 109963377180726) (lf 117110136283283) (lf 117110136283283)) (lf 12953460911) (lf 14027399313) (lf 3293443)) (node (node (lf 84122707067016) (lf 138553901154406) (lf 84122707067016) (lf 84122707067016)) (lf 35738221912093) (lf 14832853149) (lf 3506491))) (node (node (node (lf 2617434119) (lf 83572547584016) (lf 2617434119) (lf 2617434119)) (lf 125906229469349) (lf 125908377247941) (lf 128108608659625)) (node (node (lf 87420906365063) (lf 10604077086) (lf 87420906365063) (lf 87420906365063)) (lf 3288702989) (lf 7315529805) (lf 2056371)) (node (node (lf 30238247673875) (lf 12885778496) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 120960574849172) (lf 3408153)) (node (lf 120409073901723) (lf 139101174472877) (lf 69825364418591) (lf 3227975))) (node (node (node (lf 40133852209159) (lf 138548129792016) (lf 40133852209159) (lf 40133852209159)) (lf 56628540203047) (lf 118211393167559) (lf 9150634525732254580904)) (node (node (lf 936845489248256140) (lf 16643981347) (lf 936845489248256140) (lf 936845489248256140)) (lf 8707709976289488437388) (lf 5436465223) (lf 16980599003)) (node (node (lf 84023517546408279781031942) (lf 117661166649416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 170428463505446) (lf 14564384969) (lf 3227941)) (node (lf 8117414155484147122316) (lf 34638576148511) (lf 14899937488) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 18144022470673) (lf 11806208975238779502624) (lf 57731273252903)) (node (node (lf 110512261111941) (lf 86871887822876) (lf 110512261111941) (lf 110512261111941)) (lf 22542605918217) (lf 12101532526851584983048) (lf 9298226494919463764140)) (node (node (lf 29138736029701) (lf 109963242962996) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 14027448521) (lf 1720444884026638398)) (node (node (lf 1253401) (lf 136353804124246) (lf 1253401) (lf 1253401)) (lf 16845889723) (lf 16846135515) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (lf 29139809902597) (lf 55530236715013) (lf 57731273498697)) (node (node (lf 112710479126669) (lf 10470015004) (lf 112710479126669) (lf 112710479126669)) (lf 483375) (lf 1679555) (lf 15906513073)) (node (node (lf 99516071190661) (lf 126456051843126) (lf 99516071190661) (lf 99516071190661)) (lf 11879686313) (lf 696339) (lf 3482023)) (node (node (lf 118757524684936) (lf 16912449643) (lf 118757524684936) (lf 118757524684936)) (lf 68723570745373) (lf 14832804045) (lf 3375425))) (node (node (node (lf 10134560903) (lf 92368640737296) (lf 10134560903) (lf 10134560903)) (lf 125906229436549) (lf 7822338331541218279556) (lf 136904835915977)) (node (node (lf 96217938911367) (lf 10604232734) (lf 96217938911367) (lf 96217938911367)) (lf 7315365933) (lf 14027432133) (lf 16712130775)) (node (node (lf 47830836387863) (lf 12885934144) (lf 47830836387863) (lf 47830836387863)) (lf 169328817643556) (lf 135804653084887) (lf 3522841)) (node (lf 981886983952621714) (lf 139100905971869) (lf 14967038111) (lf 3457353))) (node (node (node (lf 40133852209157) (lf 10200834072) (lf 40133852209157) (lf 40133852209157)) (lf 88859811120685952352403462) (lf 118210990497927) (lf 1958123)) (node (node (lf 1543675923) (lf 100066832859176) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 5302181903) (lf 2072701)) (node (node (lf 87421443301511) (lf 15772221512) (lf 87421443301511) (lf 87421443301511)) (lf 1396149973036613654) (lf 119311441666201) (lf 3227943)) (node (lf 34636831121435) (lf 69823216672799) (lf 1876069) (lf 3408215)))) (node (node (node (node (lf 106662426886276) (lf 3162479) (lf 106662426886276) (lf 106662426886276)) (lf 35736342749201) (lf 12953567420) (lf 13208364209916567142438)) (node (node (lf 6198790635083801870468) (lf 100066027552796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331929608) (lf 110514274869385) (lf 13503516619794991923246)) (node (node (lf 46731190509573) (lf 126455917625396) (lf 46731190509573) (lf 46731190509573)) (lf 35737416622121) (lf 14027448465) (lf 8389599297)) (node (node (lf 10330320810210796666888) (lf 15301697636) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 1810525) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (lf 55528894275589) (lf 11953940561512800755716) (lf 57731273269289)) (node (node (lf 774704907479523460) (lf 100066161770526) (lf 774704907479523460) (lf 774704907479523460)) (lf 1925293) (lf 1794255) (lf 1071986469257216176)) (node (node (lf 117108525670533) (lf 138550679928886) (lf 117108525670533) (lf 117108525670533)) (lf 106114751733905) (lf 1744981) (lf 3383707)) (node (node (lf 32437673631771) (lf 138555109113976) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472891) (lf 14832738461) (lf 3522881))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 11208351879) (lf 11208351879)) (lf 1026919682362613892) (lf 47834058006599) (lf 15638241481)) (node (node (lf 927837190414786694) (lf 12885426211) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686285) (lf 14832738501) (lf 16577650871)) (node (node (lf 30238650327059) (lf 15302418532) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136010772) (lf 999917878962077846) (lf 3490077)) (node (lf 85837127663780156267462668) (lf 9298010295745849426076) (lf 14967087321) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 105563317338136) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707719) (lf 127008023044231) (lf 68726792429645)) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (lf 4228243471) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 118207768879239) (lf 117661971955796) (lf 118207768879239) (lf 118207768879239)) (lf 1107989974220161190) (lf 14564368537) (lf 3424553)) (node (lf 86441664369572614550798350) (lf 106115691405471) (lf 13134568226422339960868) (lf 3318163)))) (node (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 35736342700049) (lf 1614019) (lf 9076870068535266394310)) (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (lf 128104447385737) (lf 8560262142083443769540) (lf 16040714415)) (node (node (lf 99516071190675) (lf 138550545711156) (lf 99516071190675) (lf 99516071190675)) (lf 11215908654132681342992) (lf 14027432081) (lf 3195139)) (node (node (lf 1261025489527668744) (lf 15301853284) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570860085) (lf 68725718556701) (lf 3473719))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 99517413531813) (lf 112713432342661) (lf 66527500509225)) (node (node (lf 17043571204103) (lf 116558836432926) (lf 17043571204103) (lf 17043571204103)) (lf 128655344124076) (lf 1053962173398220994) (lf 2056439)) (node (node (lf 7822122132367603810436) (lf 116561118134336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7084346957107568115856) (lf 121510330671253) (lf 3522833)) (node (lf 102815008792731) (lf 106115557138605) (lf 139103053652125) (lf 3260741))) (node (node (node (lf 13356032135) (lf 125353990062096) (lf 13356032135) (lf 13356032135)) (lf 56628003282983) (lf 56629748359175) (lf 16712016073)) (node (node (lf 82209907356971112272592904) (lf 14362001443) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906218149) (lf 14832738445) (lf 16712122600)) (node (node (lf 47830836371463) (lf 16644595832) (lf 47830836371463) (lf 47830836371463)) (lf 99517749035156) (lf 14564384981) (lf 3490079)) (node (lf 846763051944411276) (lf 35738356211743) (lf 122060556402896) (lf 3178833))) (node (node (node (lf 92919001325703) (lf 117657945423896) (lf 92919001325703) (lf 92919001325703)) (lf 127005875364007) (lf 1646665) (lf 15906676941)) (node (node (lf 15944596496403) (lf 11275165736) (lf 15944596496403) (lf 15944596496403)) (lf 11879702695) (lf 13893165199) (lf 139105000063164)) (node (node (lf 118209782145171) (lf 15772319828) (lf 118209782145171) (lf 118209782145171)) (lf 9076653868811560468630) (lf 16711885001) (lf 3162411)) (node (lf 122606218076311) (lf 105015911309471) (lf 128108474179749) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdf24dec5bd1155 0xd8a1bac3750d86 0xdf609a824b0796 0x1ff24dfc34106f1) (w 0x1fb42a649c1906e 0x27163a289c38e6e 0x44c1a849c7833a 0x272e1e0835c9393)) (q (w 0x18523f6c83f0fd9 0x1fc4397c72f101a 0x116c31b82630a9a 0x273e41f879a939b) (w 0x274e1b489d18e8a 0x275e08989d58332 0xd9a41ac8371069 0xac44ecc3ed04ba))) (q (q (w 0x1c8c3b287830476 0x2438d87210e3a 0x27760aa819893b7 0x150c33e803b08a1) (w 0x277e37386fd0a82 0xda24f0c7ed0e89 0x20fc41e49e382c2 0x6f409181de907b)) (q (w 0x1734233855693cb 0x27a6221854493cf 0x42c1a849eb8276 0x7324f7c3a313db) (w 0x25e24f8c349068e 0x1bf24f9c9830cfa 0xff415f49f58d7e 0x16044b849f787ee)))) (q (q (q (w 0x15fc43d49f98b06 0x1d4a4fdc9f91112 0x4cc2a14753906e 0x1b9432f897493fb) (w 0x280629185de93ff 0x1fc23c9c8290f25 0x1e3a3f8c80d1042 0x28161b38a03939e)) (q (w 0x1f92503c6650dc9 0x19f43014a09906e 0x283636b83789417 0x283e396879106a5) (w 0x1562508c46d0ab5 0x10ec2a04a138b9e 0x285e2c08974942b 0x1eba50cc46f0aad))) (q (q (w 0x197c3724a1b939e 0x2254099889e943b 0x2886361835c943f 0xd9a511c32b057d) (w 0x1072179c2f705e6 0x1e6c1b342f78672 0x289e29185e8944b 0x2602514c6cf1325)) (q (w 0x1c12515c91d0266 0x1cc43ab4a2d8cfa 0x260c099891e8e63 0x248409989848eaf) (w 0x1e1c3fb87da945f 0x1b823edc2b10956 0x25c44b38a318d9e 0x28d613b837a9467))))) (q (q (q (q (w 0xd7251bc6d10dc1 0x28ee0938a39868a 0x1c0251ec3390829 0x28141a94a3f8786) (w 0x1e4441b8826940b 0xfec13b83749483 0x29161e787009487 0x2442523c6e9057d)) (q (w 0x287e50f812b025a 0x1e42524c2d3057d 0x257c00b4a4b906e 0x2936341870492bf) (w 0x1fe43cb4a4f8b7e 0x20843f34a518fd2 0x1b5431347e79002 0xf3c1ae4a5384f2))) (q (q (w 0x295e138837494ab 0x209a3f4c7f90fd1 0x172450c4a599412 0x29762e7855694b7) (w 0x1fec52fc83f100d 0x298e33e86b294c3 0x80a532ca610c29 0x16d42ef4a6781ea)) (q (w 0x1e1e3c382b094d3 0x29ae1c383070809 0x29b6329827b0555 0x1a8a537c5b91489) (w 0x13643594a7189fa 0x163426b84be94e7 0x29d62f385e909f6 0x1af253bc3390835)))) (q (q (q (w 0x1e7253cc685065e 0xd4c3c883690e5a 0x22ee45d801694f7 0x29f60b9817702da) (w 0x295253fc6d706f5 0x5ac00b4a558682 0xce41554a8182ea 0x2a0449c4a838cc6)) (q (w 0xf2420e4a8192c6 0x1e4e3c98838950b 0x6ba41cc8291071 0xf841b34a878122) (w 0xc1c17f84129513 0x1e4441b87749517 0x1eca547c293151b 0x181a3bbc7771052))) (q (q (w 0x1bac36547b38882 0x2a4e2bc86e29523 0x211a54ac2ff0d75 0x208c3904a9780ee) (w 0x2a6e00487831533 0x2a761dd83cd057d 0x12ac0048a990fb1 0x2a7e1a0835e9533)) (q (w 0x186c550c6cd0dbd 0x1f9441b87cc9547 0x7042d685948fcb 0xef41e882be954b) (w 0x2aa611885f4954f 0x3ea394c72b0e51 0x1ff42f8472b868a 0xb6c15f472d8e5a)))))) (q (q (q (q (q (w 0x26fc1af835d07fe 0xd1c36547fd8682 0x1fce3fc87f29557 0x48c51c4aad8f42) (w 0x2abe11882929473 0x1b2a558c347057d 0x18f42fa4ab38dce 0xfd420b4ab58462)) (q (w 0x250c215893c956f 0x2aee1cb84189573 0x2af635d82d90d65 0x153255fc5630db9) (w 0x2af43474aad955a 0x1fe43e84abd8d66 0x1d3a3bdc77b1583 0xf144fb474f8e6a))) (q (q (w 0x2252561c41d0836 0x1c840044ac5821a 0x1cdc51247218e46 0x1aec269868e8e47) (w 0x18f42474a258d6a 0x2b260df8206958f 0x2452563c079158d 0x249a565c90f0856)) (q (w 0xde2566c92d0856 0xd6a558c27f1562 0x1cd43be4acf8682 0x1e8e39a87a28efb) (w 0xd4a568c275057d 0x1cd43cc4ad38226 0x1e6619b84128e6b 0x2b3a54dca9b0561)))) (q (q (q (w 0x1e0c1584ad5849a 0x2b5e03c848e8f07 0xafa3ecc7d90955 0xee415f4ad98766) (w 0x7042ca4adb8796 0x2b7e030819e95bb 0x1d1a570c67d0c09 0x1f323c8c791106e)) (q (w 0x43444e4ae39382 0x2b9e4e0877495cb 0x272574c03906b9 0xb6c1ae4aeb805e) (w 0x5341f789d695db 0x1f3e41087ce95df 0x44c5624af18e96 0x1e403a884e958b))) (q (q (w 0x2bce3458604909f 0x67257ac14d06d9 0x28243a34af793a2 0x1c7438d800895f3) (w 0x1c761f78af48e37 0x1d2c3bcc8210ef1 0x2bf61118ad295f7 0x1d2257fc1510339)) (q (w 0x53c45b47499052 0x2c0e22686069603 0x2c16118863d0529 0x1cde39b879b06d5) (w 0x1d1a583c0ad01cd 0x672584c1d50ea6 0xcd40734af195e2 0x2c2e0de80fa866b))))) (q (q (q (q (w 0x9e44784125824a 0x15f436e4b0d9246 0x2c4641f8772961f 0x7040f14b138f36) (w 0x2c5e0a1836a962b 0xdba58cc0fd0355 0xe443654b1b8f46 0xc2406b43918726)) (q (w 0x2c7604a81b08727 0xf5256cc3bf15b1 0x160c3724b1f85b6 0x2c8e50183509643) (w 0x1fea592c5b3115d 0x1ad23cdc79b107e 0x362593c6bb09a6 0x2bec0cf4b298612))) (q (q (w 0x2cb603c82969657 0x1532597c2d304a9 0x2b62598c45b0b8e 0x2cce20d8417064a) (w 0x150259ac10d112d 0x2ce62ba8b378b62 0x1b0c37f85fd06b5 0x17f637286e10d7e)) (q (w 0x28c259dc6550dbd 0xb4c1ad4a318ad2 0x2cf616c86ff0d8e 0x278659889e1032d) (w 0x1f6a59fc3270835 0x1b825a0c1b70372 0x192436f4b438aea 0x100a5a3c6cd168b)))) (q (q (q (w 0x62a5a4c2b3056a 0x124a0c5c00d0016 0x20e43ff47e58fca 0x20e62e685548fff) (w 0x2ba61a08ae9159d 0x15525a5c55f0a89 0x5fc2ad4b4d8b92 0x10ac2fa4b4f8dae)) (q (w 0x2d4e0bf895e96a3 0x2d5603c807310b1 0x2d5e1e189b115b1 0xed61da83c5057d) (w 0x10725acc333057d 0x196c3714b5b8666 0x9541ad4b5d8afe 0xdea5afc2b50686))) (q (q (w 0x257a5b0c05d00be 0xd7456780f30072 0x2b8c2474b638682 0x1a4c34a87da96cb) (w 0x2da629184a896cf 0x1b925b5c57f1439 0x17ac3104b6d8c92 0x2dc602881ae96df)) (q (w 0x4bc0d8802f06bd 0xdbe3cf836e96e7 0x202c41488410e1d 0x2dd61d683549083) (w 0xfe41da4b778232 0x2ada5bcc41b083a 0xccc19382bf076a 0xc9c56c4ab796f2))))))) (q (q (q (q (q (q (w 0x2d6e1df8b5a96f7 0xdbe1f7816106dd 0x2df62da85190bd1 0x17ca420c8410c25) (w 0x19e411686f70ffe 0x2e0632f896e96ff 0x7525c1c7f91005 0x19d437f4b858372)) (q (w 0x2e2632a892c970f 0x105c20e833313ed 0x2036410880c9717 0x179a5c6c5130bcd) (w 0xebc5bf4b8f8b9e 0x144c2e685e696ff 0x2e4e2d385e29723 0x2c444034b958b92))) (q (q (w 0xbfc0ba8286900f 0x2a6a588c37706f2 0x6dc0da80bf0182 0x2fe10781f503f2) (w 0x26444dd85c71199 0x2dde3ca8b76972f 0x2e6612d814306f5 0x6aa400c8211001)) (q (w 0x1b725cdc1af005a 0x2c7a5cec6cd0c86 0x2c7e1af835d070e 0x106a5cfc58316d9) (w 0x2b644fb8ba185fe 0xcc44fb4ba3877e 0xc4a5d2c417083a 0x2e8c4fb83250192)))) (q (q (q (w 0x2e8e5d283bf15b2 0x2d625d3c6c706b9 0x105c20e83f507f2 0x2ea613f837696b3) (w 0x3a25d5c3f5057d 0x157c2ac4bad8662 0x2ec621285f4975f 0x2ece016802f06c5)) (q (w 0x25aa5dac1bf03c5 0x1bfa5dbc63f0c6a 0x1bfc4d84bb98cfa 0x260a5ddc6730cda) (w 0xc045244bbd8e22 0x2efe02986249493 0xd741b183431491 0x1f442484bc1883a))) (q (q (w 0x4cc2a247d18ff2 0x2f1620284129787 0xd7a5e3c6c906b5 0x134c2f44bc98d92) (w 0x195c29186ba9797 0x2f3e27080ba979b 0x2d02394c7290011 0x83c0ea81d9013e)) (q (w 0x2f462e48556813f 0xc9c20d830f0d71 0x2d041d7809e97a7 0x7e40fa80c30182) (w 0x30610787550eba 0x17ac32086d30c49 0xebe03b84928187 0x24e23aac3d9082d))))) (q (q (q (q (w 0x1441bd475d8e22 0x106c1fc8ad897ab 0x3241054bd7883a 0x100e1c3840297b3) (w 0xd7a1eac2b907a9 0xc2c1bb4bdb849e 0x26fc183837a97bb 0x144c35d4bdf8682)) (q (w 0x1ba45ef82be97c3 0x1b545d44be38d7e 0x2f9636a89be9753 0x100e4df8bdf0805) (w 0x632576caed06bd 0x1eda5f3c00d0016 0xbfc1ba47b78f72 0x2fae29480ea97d3))) (q (q (w 0x100a5f6c45b0c29 0xd041ae8bdf0ffa 0x2fc629480e697df 0x15145f9c44104a9) (w 0x192c2534bf586be 0x2e0c3a64bf78a46 0x2fe64fb841a9707 0x2fee008800b027d)) (q (w 0x202a5fec05b06ed 0x16c42a1480b9052 0xafc1fc8b3e9053 0xafa59fc3c7076e) (w 0xf5a5ffc3c7076e 0x187a600c2b30572 0x2fa420d4c038bd6 0xc9c5ff4be987f2)))) (q (q (q (w 0x301e0188544980b 0x302e0988c098362 0x1d82606c3fb06e9 0x5c40d547618f72) (w 0x2fde2388bf6981f 0x1b6c38b863f12e5 0x15dc2d889fc9823 0x23340b089369827)) (q (w 0x2f5c5bd8b58982b 0x2f5e362860896f7 0x19b437f4c178dfa 0x105c1ae8bc10d8e) (w 0x10ac4ce4bc18786 0xd140c64c1992e6 0xb7412a4c1b8682 0x15c5944c1d806a))) (q (q (w 0xe4e02b83929653 0x1a8a376c6730dd9 0x108423e46a38cde 0x11ee210847a88fb) (w 0x11e22f6c4230bd9 0x107c22944798842 0x113e20f844e88a7 0x279a228c41f08a1)) (q (w 0x19b434749e78ace 0x29c63378a708d1f 0x2afa60fc6d1137d 0x1b4436f4abf8d9e) (w 0x308e2b28bc29843 0x19ea4e5c12b1395 0x894135467b8cd2 0x9be112826e84d7)))))) (q (q (q (q (q (w 0x8e2136c22504d9 0x19ac34c42398446 0x1a5e33586968d33 0x8f211dc2230475) (w 0x604521423d8446 0x29b60418a6c9487 0x2cc2612c62f17d9 0xf3459e4b31829e)) (q (w 0x29d620f8a74967b 0x277a558c6d51561 0x19ac5b349df8976 0x1ff65ef87fc96cf) (w 0x224edc22313b5 0x1c7c00447278e4e 0x2639280088e3f 0xac2014c7330051))) (q (q (w 0x1e0415847258efe 0xac63c282b08e67 0xe1217ec78905f9 0x1e9c1c2477f8f4a) (w 0x1e063ea84aa870b 0x12aa3c2c7d70955 0x20fc3ac44ab8fba 0x1dfe41b877e8eb3)) (q (w 0x1d3217ec82105f9 0x1fe43af474d8ff2 0x1cfe3dc873e8ebf 0x1daa014c7b90051) (w 0x20c440b476b9062 0x1c9641887248f13 0x1c7a3c0c8310f01 0x20cc399471f9066)))) (q (q (q (w 0x1e1641987848e67 0x1dba3b3c8230ecd 0x208c3de476f9046 0x1e9e41187c68f4b) (w 0x223dcc81d0f7d 0x20741584009903a 0x1ef63fb87c08563 0x1c9a3dfc7f70fc5)) (q (w 0x1eb439d47278fee 0x1d8e3d687628e77 0x5a3d6c95d002d 0x107c00b44b5896a) (w 0x1f0646c8016883f 0x5a3e3c95b002d 0x108c00b44218842 0x12be25780168847))) (q (q (w 0x5a25dc4bb002d 0x255c00b47d591e6 0x1f764a880168faf 0x5a3f1c953002d) (w 0x258400b47f79276 0x205e4b180168ff3 0x5a40ec955002d 0x256400b4821924a)) (q (w 0x20c643c80169047 0x5a419c90d002d 0x226c00b483790ae 0x5600a84be802f) (w 0x12fa007c00f097d 0x2ac41ba40138026 0x20fe25889de897f 0x17da42bc23106a5))))) (q (q (q (q (w 0x8c41a748798462 0x23660408bf69137 0x23ce31f863b12d1 0x148c32b84410951) (w 0x2bb40178254921b 0x292c44d492586be 0x4c00a895e9277 0x12a24a8c9ad001e)) (q (w 0x254e32b8523088a 0x25560ba816b083d 0x255e0ba816b12bd 0x18924acc3df13c5) (w 0x257613c895b8daa 0x278a4b0c7a306d1 0x29041a8496387de 0x91c1a2835e93bf))) (q (q (w 0x148c33184a69483 0x14cc22e87209563 0x10ac4ba4bf78a9a 0xf7c49c4c27933e) (w 0x9141af4c2987ca 0x267a616c3411857 0x249a617c9750c72 0x2592618c92d0c72)) (q (w 0x26ea619c9790c72 0x30de38b8c358e2a 0x245261cc5130bbd 0x25ca61dc90f0c72) (w 0x278a61ec99d0c72 0x31061ef8c3f9646 0x310e3ca88010be5 0x105c19283311755)))) (q (q (q (w 0xfe420d4bab883a 0x31165d58bff064a 0x311e180830d01c1 0xd0c624c03906b5) (w 0xc0415f8b5f96be 0x2f0420e8417167a 0x31363dd84349897 0x2a62627cc1d03d1)) (q (w 0x14ea54cc52f0a5a 0x2be429d4c51821a 0xd42629c19f15f3 0xb645234c559496) (w 0x1b8216cc7050e02 0x2a6a523c6cf0ac6 0x312a62bc25f04ca 0xb7c12a4c4b8786))) (q (q (w 0x1b1c1ad835d0072 0xd7262cc7050e02 0xafa5afc34316be 0x1c82198c331064a) (w 0x48c3f14c5b828e 0x317e084819e98bb 0xa4a630c2630c25 0x2a92631c2250446)) (q (w 0x3ea552c6e70ba6 0x48c0de834502fa 0x59c0048742837b 0x31960c8836882cf) (w 0xde2633c14706d1 0x1b5c1a0818507f6 0x20aa634c9351196 0x9c29d4c6b8ef2)))))))) (q (q (q (q (q (q (q (w 0x24e41fd88ce98db 0x31c64e7836898df 0x1c02639c14d13a9 0x136c05d4c758dd2) (w 0x31e60a6819c98ef 0x285263dc2630c29 0x3fc39345bb8b76 0x4c00a87f698fb)) (q (w 0x10ac2494c7f801e 0x9841b54c8180f2 0x3c00988169907 0xfec2094c85936a) (w 0x88c2f988e0990f 0x316e0a88c5a9913 0x2862645c14d06d1 0xac43d54a198306))) (q (q (w 0x11421f9c38307e6 0x151c26d87ab806e 0x257a646c13903d2 0x2d4a647c17d0306) (w 0x204c33d4b53830e 0xb2426388138f02 0x19a44094c918cd2 0x324e4fb84189027)) (q (w 0x1e2e18f87250f15 0x15523c0c7810fbd 0x1f0a3efc6d308da 0x325601284350e52) (w 0xc7a64bc34106b9 0xc2c54e431f85d2 0x5fc3fc4c998cde 0xbb41b34c9b830e)))) (q (q (q (w 0x8941118294993b 0x19dc218872c993f 0x328e02486149943 0x329617782eb0c25) (w 0x17cc653c8011055 0x10c454c4ca98db6 0xf044564cab8a76 0x11c6514cad8786)) (q (w 0x32be3a7882e9947 0x233a658c6db033a 0xa52659c9b51926 0xf0c5674cb580f2) (w 0x32e62668812996f 0x32ee1b086c70e01 0x13342f84cbd8786 0x330603c8490997f))) (q (q (w 0x107a661c6690be5 0x1e40cf4cc5807a 0x33263428254998f 0xa5257fc06515fd) (w 0x4344514ccb8046 0x5400987d6999b 0x1b414c4ccf801e 0x1b5c4df4cd18466)) (q (w 0x335609d87f899a7 0x335e0cf8afb0531 0xdfa66cc327057d 0x252463f4cdb830a) (w 0x130c263872c98ff 0x337e41586da99bb 0x17c2670c33d10d1 0x5341b54ce38cd2))))) (q (q (q (q (w 0x1b6c406882a99cb 0x32c28b80e699cf 0x33a600a84208a2f 0x33ae18b83190f0d) (w 0x33b634e827f0c41 0x5400780131039 0xfe420a4cef931a 0x49c5768bf499e3)) (q (w 0x156a5fac9eb068a 0x33ce36b846f030e 0x124a67ac807052d 0x123a67bc74b0f9e) (w 0x2b9c14a4cf9885e 0x325a573c2630bea 0xa5267dc3c10272 0x2bdc1b64cfd84c6))) (q (q (w 0x33fe19e841295ef 0x18c463084ed0c29 0x274438e4d0184c6 0xc2c15f4d03833a) (w 0x1b1437486250c3e 0x341638287010d0a 0x129a681c14d1a05 0x34263258d0788da)) (q (w 0x1142685c51b12a1 0x34362a1854509ae 0x1bfa687c00d024e 0x2ba412a4d118dd2) (w 0x1a743134d13959e 0x2a7434286fe9a2b 0x2d246894d17857e 0x3312201cc1f0806)))) (q (q (q (w 0x3c2284d198026 0x150c2a284d71a37 0x347e3d188109a3b 0x1c8c3b94d2186ce) (w 0x1dde3bb840e9a47 0x3212692c3cf1975 0x293a642c9b5002a 0x33d430a4d27879e)) (q (w 0x65267ac63104c6 0x2bec0ce4d298e9a 0x652695c29715f7 0xc3c56c4d2d8e92) (w 0x2e8e5d28ba31666 0x107266cc33319b1 0xcf44314d2f867a 0x119c2378ce89a63))) (q (q (w 0x34ce19480e699d3 0x12a269ac1270841 0xc2c142443f887e 0x17b269bc6250c3e) (w 0xc424f45ed8ce2 0x114c24f4d39894e 0x34f609385449a77 0xdb2624cc4906b9)) (q (w 0xe5c5c34d3f8286 0x1b3c32f86dc970f 0x163c376456d8ada 0x1bb63a788108b1f) (w 0x350619480c901cd 0x350e09c8adb06b9 0x2302549c65f1525 0x33241ad4d45829a)))))) (q (q (q (q (q (w 0x1afc36186ff1892 0x1f263e484649993 0x351e21486770be1 0x35260a683df06d1) (w 0x11426a5c4550aa9 0x11542454d4d89b2 0xf7413383669a9f 0x3546134836a87bb)) (q (w 0x1e1c3c1872718b6 0x13ac27386109aa7 0x355640c869889d7 0x355e074802b01cd) (w 0x14ea11cc2cd0471 0x18826acc4330222 0x13f423d4aa39546 0x3dc0e746198c32))) (q (q (w 0x1b3c2b886e081ef 0x356e2bc8a1c8ae3 0x39c074802b0175 0x357e28785e69abb) (w 0x13ec23e4d618ba2 0x23409781b09ac7 0x359e2c18a369acb 0x1b9c6b4c67d0df9)) (q (w 0x504008809a9ad7 0x35b65cd81ab035e 0x6c259fcb3f16b1 0x160c3704d6f924a) (w 0x35ce0bc81aa9ae3 0x284a6bac42b091d 0x26a6bbc56b02e6 0x14a428e8013001e)))) (q (q (q (w 0x2efe0288bbe9af3 0x17c26bdc67f0d79 0x9f41ba4d7d8cea 0x360634287049aff) (w 0x1b8a6c1c0850361 0x5e42ad46e38c92 0x361e27d847a9b0b 0x6ba6c4c55b0ab2)) (q (w 0x1b926c5c07b02de 0x18cc47e4d8d8caa 0x17fc12a4d8f91ea 0x13c0d84d91807a) (w 0x110c5f94d938356 0x1c6c3dd843697e7 0xd7c5768254886f 0x1a0412686048f77))) (q (q (w 0x2a8e551861e9b2b 0x2f726cbc5eb0c09 0x2fcc2a44bdd861e 0x1b445fe8c1e97e7) (w 0x142435c4bfd8682 0x10ac6284d998cea 0x366e22d854c98a3 0xdd26cec05b050d)) (q (w 0xb344094d9f84b6 0x5240a987289b43 0x368e3ec84ab17ee 0x36962a687f10c21) (w 0x369e33e89f51675 0x36426d4c7670fb1 0x11042a04dab95da 0x2fca6d7c5731b5b))))) (q (q (q (q (w 0x157c2a14bf38ae6 0x2fce5f9835e9b63 0x9526d9ca5f0c21 0x15d451b4db58caa) (w 0x36e62d887049b6f 0x2f6a6ddc5230d79 0x7fc0f04dbd826a 0x173428785de83ff)) (q (w 0x370629185e69b7f 0x8941b34dc38ace 0x105c1c68a489b8b 0x273c4124dc7883a) (w 0x372e2f586ca9b93 0x37362a0803b0a85 0x33126e7caf90331 0x37461b1835d068a))) (q (q (w 0x151a6e9c10b0331 0x4e41e08dd59ba2 0x376628485e49baf 0x31ca6edc57713f9) (w 0x209436d4ddd841a 0x148c2b385de9bbf 0x4dc22185489bc3 0x379629485e49bc7)) (q (w 0x187a4a9c08d12a5 0x91c1b14de788d2 0x179c27c820a9bd3 0x371e6e3836289f3) (w 0x6aa6f5c11906a1 0x1b4c2ad4ded8aee 0x37c641386da9bdf 0xb7c1284df39382)))) (q (q (q (w 0x37de1e487049beb 0x1c02508c6d31421 0x15942a14df98792 0x37f622085449bf7) (w 0x34e26ffc4731a6d 0x34ea700c46d0a46 0x159c3418d3b9a72 0x6a2701cdbb0a46)) (q (w 0xae09481e90056 0x2012702c5150bcd 0x13ec2ad4e078e6a 0x160c0d54e098ab2) (w 0x1b3c2b48a129c17 0x150c26b85449427 0x383e2be86e09c1b 0x106a708c7cf091d))) (q (q (w 0x2b045634e1387b2 0xfbc6454e15901e 0x38662d785489c2f 0x386e2aa805d0ab1) (w 0x1b7a23ac4750aad 0x60c2ae4e1d8d9e 0x388602d855a9c3f 0x1b7a711c51d0bd1)) (q (w 0x136437e464f8c9e 0x1142712c6bf08a2 0x672713c67d0d06 0x17445c64e2980ea) (w 0x38b62b085ba9c57 0x1b6a717c3ad06a1 0x1afc70d4e318c7e 0x2f2e5e587049c67))))))) (q (q (q (q (q (q (w 0x128250cc5cf1431 0x78a71ac519087a 0xf0c17b4e378782 0x38ee07e835e9c73) (w 0x1caa71ec5090bd1 0x4a71fc16d023e 0x1b6a52dc9e714b6 0xc1c20d4e418c76)) (q (w 0x3442721c323054a 0x5dc23a4d118cfa 0x296a722c5cd08eb 0x2040bb846f1c6a) (w 0x296652c86da94b7 0x127a71ac5b903c5 0x133c2a04e4788d2 0x392e33086e49c93))) (q (q (w 0xd3a726c3e106d1 0x198436f4e4f874a 0x394e05780ea9ca3 0xf3c5164e558a42) (w 0x39663678e509caf 0x396e35e84f70d69 0x144432b8441093d 0x1a7c35a4e5d88ce)) (q (w 0x398614586669cbf 0xa5a6fdc1331bf5 0x37d43014e6384b6 0x4846fe4e658c0e) (w 0x39a604081ae9ccf 0x1b4459d4e6b82ea 0x39be2e18dd89cdb 0xdea738c6d706fd)))) (q (q (q (w 0x4cc1af4e7384f2 0x1b5c0298d849ceb 0x39e6364837a9cef 0x383a73dc6d70ab1) (w 0x195436e4e0f8da2 0x39fe18e840e9cfb 0x1812740c2dd04a1 0x91c54f4e838d02)) (q (w 0x3a1e19c8a6c9d0b 0x114a044c0890941 0x3a2624f8d3909b2 0x19f45dc8c050d69) (w 0x3c00a87e2980b 0x1f8a745c97f0026 0x1562746c11f025e 0xd0c1ad4e8f8da6))) (q (q (w 0xc845114e91848e 0x1a7419186b49447 0xaaa749c705154e 0xdda74ac2750646) (w 0x14c23e4e978daa 0x3a6624f84a909fa 0x3a6e01d853f08a5 0x188431186d308f1)) (q (w 0x2aae36a8aaa9d3b 0x3a7e1f483ed0fb5 0x942750c5750db9 0x180c16d8ea3807a) (w 0x2262753c6051d4b 0xbfc1544ea9879e 0xaa654e8359055a 0x3c00980151061))))) (q (q (q (q (w 0x49c3954eab910e 0x3ab61c681cc8e57 0x3abe28785190025 0x273c758c15506d1) (w 0x374e1068dd29d67 0xdd402a817101a9 0xb415140d58726 0x3ab41024eb58072)) (q (w 0x15f409085449d6f 0x2542bd81b09d73 0x5e42b585569d77 0x28562d78a149d7b) (w 0x1d9c0b18c830475 0x3afe3c387830e4e 0x3b062ba852b11b9 0x1b6a727c2231c9d))) (q (q (w 0x3b160cc8ec3995e 0x116c61287f10a99 0x3b1e0978bda8fe3 0x28c446e852b11bd) (w 0x3b2636886e10aea 0x28da765c38f0d95 0x1b447284ecd8ad2 0x3b4632f88da9d9f)) (q (w 0x32d25f6c22517d9 0x30aa65ac223044a 0x61c51a4c2b8276 0x3b4e38888e6946b) (w 0x15844f54ed59d92 0x3b661118b509daf 0x2cfa76aced511d5 0x1de466f4edb91ca)))) (q (q (q (w 0x3b5476d88e899bf 0x3b7638a88ea9dab 0x235c7648edf91ce 0x4bc3e04ec99daa) (w 0x1c444754ed5823e 0x67a771c8e91dc3 0xfe452b4ee5995e 0x3ba638a88e69dcf)) (q (w 0x3a25b7c27f16dd 0x17d44704eeb8a52 0x1c5c5ac88d69ddb 0x1cc0cf4eef91ca) (w 0x1c5476d88d69de3 0x3b844734ef391d6 0x3bde73b81ae9deb 0x1fc5af838f1771))) (q (q (w 0xc040bb81af057e 0x107420b8ed5167a 0x3be647283c31782 0x23ac38a857111cd) (w 0x34da77ccef911ae 0x19f46cb4efb8da6 0x18cc47088e3048e 0x23aa77ec62b0c72)) (q (w 0x377a77fc2251512 0x3c0677f8ddf939e 0x3b463158bed1da1 0x238446d8ed911b9) (w 0x18ac32a865f1826 0x238c76888091382 0x237c37086e50d9a 0x50c0d74ed99df2)))))) (q (q (q (q (q (w 0x3c166e4836a9e07 0x3c261128f078db6 0x236c4718ce717d9 0x3c2e31586630c9a) (w 0x3c0c3be8061193d 0x234436d8f09105e 0x237c3158f0b1e1b 0x239c76488d51df2)) (q (w 0x3c3446a4ef99db2 0x3c2e76c88e71d92 0x3c0c03f8ed50355 0x3c2446a4f038286) (w 0x3c0c76c88e71d92 0x38e446b4f039e16 0x2a7476a8dd09e17 0x25474a88d90952))) (q (q (w 0x18b446d88e30a46 0x3b6447388e50c72 0xaa2786cf031df2 0x236c5e48bc7012a) (w 0x239433e8efd0c0a 0x239c78688e1048e 0xaa67818ef91db2 0x180c34e8a9d1ba1)) (q (w 0x236433e86b31daa 0x238c47085230bd6 0x18fc31a863b11b6 0x3be478182a911a2) (w 0xaa676c88e711ca 0x3b6600980150f81 0x31c7754ef9801e 0xc540d3884d1daa)))) (q (q (q (w 0x327c631806100ee 0x58441788b10efa 0x18fc78486db0286 0x3c2a426cec911aa) (w 0x21344688efd1e02 0x160c4738ec911aa 0x15ac46f858111b6 0x18fc46842a98552)) (q (w 0x1d546e2484d9dfa 0x235436d882f0f46 0x3b7446b83c31d92 0xafc1938dba8eab) (w 0x1b143748605049a 0xf0c472867d0dfe 0x236c3158edd11ae 0x2342426c755109a))) (q (q (w 0x238431d8ed585ee 0x235c1e18755109a 0x3b0446f47559dba 0x213636f86cf0dca) (w 0x2132760c75511ce 0x3b763aa88e70c56 0x3b043aa865f11cd 0x3c060aa836a9dfb)) (q (w 0x1dcc4e78a3111be 0x3bf446d8079052a 0x3b2446a8223044a 0x1d5447382a910de) (w 0x109459c42a99dba 0x270429585f511ba 0x238c46f8c251012 0x194451888db11c2))))) (q (q (q (q (w 0xaa446886650cba 0x1d544738edd1d82 0x2bca154c223044a 0x5547844755849a) (w 0x3b063248e1c9673 0x106a76ec4d9089d 0x318c1ec8efd862a 0x20443d1877d1b8a)) (q (w 0x18ac3308bed11a2 0x2d1c46d88e3109a 0x237c76488d516d6 0x3bfc46a4dc59462) (w 0x37166e288d71d92 0x21343248ed111c5 0x21366e2879f101a 0x3c026e2ca3111be))) (q (q (w 0x1b0c73a4ec9844a 0xaa47714ed1961e 0x3452154cdc511ce 0x13cc74e4d1584ea) (w 0xecc7484e9d8c46 0x3b8e10c819e9d23 0x4b41aa83ad1121 0xaa4469822301fa)) (q (w 0x17cc33b843486ab 0x3bfe11180030bea 0x238c47386cd161d 0x3c0631586310c76) (w 0x3bfc7808ebb11a1 0xd4c08e87410f72 0x88c0038003075a 0x63c4e082a911a6)))) (q (q (q (w 0x236c46e8a4b06aa 0x15ec6fe88e1069e 0xaa4469822311b6 0xe46e8a4b06aa) (w 0x1e0ba807f034d 0x15f408ec5b30a85 0x3c2431f8ed48e83 0x1ee40a18dec8f73)) (q (w 0x1d0646b874111ce 0x23547778e0f11cd 0xe5c1d688910e82 0xd540018e4f069e) (w 0x234c52588dd0446 0x195464440038552 0xd3c36f862b0de6 0x234c4e08a4b0446))) (q (q (w 0xd5677a86d10552 0x15146fe84251dd9 0x23423a0c2230af2 0x238c3668cb51ca2) (w 0x239c3a088db17da 0x1e7c40687791672 0x1d06112815506d6 0x18ac3dcc5750dc9)) (q (w 0x16cc2f44b399dea 0x37b62918573196b 0xd4c07e8b390e81 0xc437835511aa) (w 0x237415488d30446 0xab2001c9c11496 0xdac46a42418482 0x2fb45a388e286ab))))))))) (q (q (q (q (q (q (q (q (w 0xc4048d5b11b6 0x1d0646e8ee111ce 0x1e747648c2111a9 0x18ac77088e70006) (w 0x15f437240038e82 0x18ac001886f1673 0x237477088e70e82 0x1d062bf86e48007)) (q (w 0x23a2001c52b0005 0x289a5f6c0031de6 0x160458e4e4f8b02 0x3b562dc8700963b) (w 0xd3c08c83971122 0xaa4469822306a6 0x283e50787749dc3 0x318a776c4250a89))) (q (q (w 0xe5c18a834f151a 0x234c11184170836 0x292c6f84a8d8552 0x17442e58ef898c7) (w 0x16c42f485e31c92 0x58445888e50aee 0x14ac46e822506d6 0x22c6437800311d2)) (q (w 0x3f4777c5771051 0x22c43ce8a4b06a6 0x23a429588dd0446 0x21bc15488d30006) (w 0x178c27a85e89163 0x2cdc26c80131de7 0x4c409086e70f82 0xe5c7778db90e02)))) (q (q (q (w 0x3bbe2d8857711ca 0x23544268bed11cd 0x213477448b19162 0x148c2b985e8909b) (w 0x3b2459f88d497db 0x23a4472878f139e 0x151a764c8b10006 0x28b452781e90f56)) (q (w 0x3f408583971122 0x2fb47648353069e 0x22c415488d30446 0x23a429588dd0b62) (w 0xe42688d70006 0x23aa426c6d516dd 0x198455f40038006 0x2dbe6e28ede9163))) (q (q (w 0x16e42e4802b1db1 0xae00188df11ca 0x3be2764c08b0361 0x5e41aa4ed991ca) (w 0x23425243558286 0x5b45084edf888a 0x1f040bb8a109dd3 0x237c2368edf1dd2)) (q (w 0x8941aa4edf8006 0xaa1aac00311be 0x15642dc85cd1796 0x3b8408c86bf1122) (w 0xc46f8eef11ba 0x88c1a7839706a6 0x1a8a015c2a911a6 0x13de35a86bd09ee))))) (q (q (q (q (w 0x18fc4708edf11b5 0x3b7e6e288e70c76 0xa52546c3d91519 0x1e7c0d6877900c2) (w 0x2a34502836701fa 0xaa44698223044a 0x2a3676d88d51dbe 0x3a3c2ad84fb0029)) (q (w 0x150c70685a90f82 0x6b446e807f0116 0x384c50280fd0232 0x234419c8a851122) (w 0x239411286d3151a 0x237c15488d30446 0x6b676d88d50006 0xce458c8e131409))) (q (q (w 0xaa44698223044a 0x23aa3e0cedb11aa 0x1e3c52f86130e12 0x88c1128353140a) (w 0x184a502c2a911a6 0x327c3b98a5f0e12 0x18d411281a900c2 0x3f44758dc511ce)) (q (w 0x37144738635140a 0x1e74525802a940b 0x1f044688a0506ce 0x3b6c46a81ad11c6) (w 0x2dbc46b402b844a 0x3dc71a402b8056 0x46437486e71122 0xe5c77788dd1dc2)))) (q (q (q (w 0x292c1a9834f01fa 0xac0b983550f3a 0x234c00188df0446 0xc46f856b0552) (w 0x3de01e844e8057 0x1af434f84cf1db1 0xf412883230d6a 0xf4455386050c06)) (q (w 0x35a451686c50dce 0x6b615488e50cfa 0x11b45f683391c05 0x18ec46d88e311a2) (w 0x238464486390c5a 0x16e46fb81ad0cea 0xc46f871511ae 0x6b64758dc511ce))) (q (q (w 0x3f446e85bd1b61 0x201439a835315fa 0xc46f8223035a 0xaa4469802b10de) (w 0x1a0c28e86bc835b 0x1a1434f82be844b 0x3b6428986bd0d76 0x1c5446b8cd9044a)) (q (w 0x1ba46e288e711ca 0x159c51343558dce 0x238431c88db0f83 0xd5400188df1ad2) (w 0xd4c52588270db6 0x6b4448810b0446 0xaa4469802b10de 0x237a468cdc511ce)))))) (q (q (q (q (q (w 0x301246ac0031722 0x18e447188e10d36 0x23542b388db0c66 0x23442da85a51db2) (w 0xd5436d871511ae 0x209c00188df11ca 0x224408583531496 0x239c015886f035a)) (q (w 0x88c15488d31b8a 0x16d45e5402b91d6 0xd5629485e6835b 0x2e442da85a51db1) (w 0xc46f856b0bc6 0x23742af88289123 0x88c1a98afd01fa 0xaa4469800311be))) (q (q (w 0x318c448886f0447 0xac3158dc511ce 0x239c63182228553 0xae015862b1b8a) (w 0x388a111c3c9149d 0x172476c88918b6a 0xac437856b0b9a 0xc46f88e90552)) (q (w 0xc6e28ed28007 0xe5c20e400391d6 0xaa626b8e9a8057 0x3a32437c5671431) (w 0x15ec73348d18266 0x23562b78ee891a7 0x236246bc5731219 0x18b430948d98b02)))) (q (q (q (w 0x23763668aa291b7 0x254a46fc4d11c91 0x1b5c51a48e18b02 0x23963268e9491c7) (w 0x34522b0c5611cb9 0x16a441f48e78c9a 0x23a63168ca8907f 0x36fa475c56f14b5)) (q (w 0x18f4640490d8ace 0x28162898d7892a7 0x2fca50cc63115cd 0x19347494a2795da) (w 0x188c3608626946b 0x189e3188c608c47 0x100a502c5231409 0x18ec4ca44038da2))) (q (q (w 0x3cc2ad4a5b8c6a 0x135c26d81e4951b 0xc0848c7c9547 0x2bf62dc8e5695cf) (w 0x291258cc0151a31 0x16f409c83cf174e 0x2f2e5db8d8e96df 0x2a5e5aa8a9710f5)) (q (w 0x2d563168df31551 0x2a6a5f9c9df0db5 0xbb41c180ef1946 0xdac1498353069e) (w 0x1e8c3be873506ce 0xd3a54dc00304c6 0x1cd454d8293058a 0xa4a54dc2630efa))))) (q (q (q (q (w 0x18c465282f91a46 0x1c9a17cc62704c6 0xdac0128ca301de 0x27044e783530bea) (w 0x8c43ba87731496 0x9600182630c62 0x1cd454d801b06a5 0x1c9c297843481df)) (q (w 0x17cc00f84830992 0x10c07788050bea 0x1e1c3de8025052a 0xbe413186310c2a) (w 0xc313866b0462 0x1e9454c8434804b 0xbe600184c90fb2 0x14d438d852d1899))) (q (q (w 0x17cc24184c905f2 0x340407788050bea 0xa5402186270cd6 0xc13186310c2a) (w 0x3be11b83528087 0xbe613280650529 0x35ba21ac003086d 0x16e444c44378d86)) (q (w 0x1b9c2d68a448907 0x2ee436286048a6b 0x2a6e2f686ca8f7b 0x31fa602c52b1281) (w 0x1a4c3084c4d8b6a 0x14ac518894098c3 0x13643824c7d927e 0x322652389409903)))) (q (q (q (w 0x2b042ef85090921 0x30944e6880f0b86 0x1e422d826302aa 0x273451b8922939b) (w 0x250c31585750b62 0x251432a8c7d1912 0x23c432f893d0c92 0x39d24e6c8770cc2)) (q (w 0x1b843618bc31b56 0x2734644c57d0266 0x1ee44e6c66118fa 0x1b7c3678c0498fb) (w 0x273663e893f139a 0x24fa63ec5250bd1 0x135c07b4c9f8a56 0x369c3018605194b))) (q (q (w 0xc546cc4ca98cfa 0xd4c70385f49a2b 0x179429185869a33 0xe0c1b34d798bc6) (w 0xbbe17786129b1f 0x366601e85ff08a1 0x66a6d5c45b0c21 0x26646674dc582aa)) (q (w 0x1a141e68704999f 0x148c2b985de9be7 0x392632584a49c6b 0x50272bc63b120d) (w 0xdaa72ec0110016 0x3a366128e679a3e 0xdaa69ac13b1a69 0xb0c11e4e9382b6))))))) (q (q (q (q (q (q (w 0x360e0978d829d2b 0x3a6e0b6811f0355 0x3b4e0aa8f051c81 0x321276cc5770361) (w 0x11442a34edb8e22 0x3b8638888ce9dbf 0x4c0078015106d 0x16dc2f24ee990c6)) (q (w 0x157c59b4eef8a3a 0x49c5208d0e9deb 0x13c02985569a1f 0x1b4c2368b4c9df3) (w 0xfbc0b0836c9dff 0x22622180889e03 0x3c0e28f8515001d 0x3c160a782150339))) (q (q (w 0x2d0205fc003017d 0xc0604b418006 0x27e001809e8183 0x315a5b3c00316cd) (w 0xc38d4c578006 0x2600180088e37 0x2a6238fc0030e3d 0xc3944a998006)) (q (w 0x1c8600187208e53 0x1e1a393c0030e4d 0xc3c147878006 0x1c9600187248f07) (w 0xac2399c0030e65 0xc5fb42b18006 0x32ae0018caa97ef 0x1f6a0b3c00302cd)))) (q (q (q (w 0xc67547db8006 0x1e2e001878a99d7 0xfca64ac0031929 0xc62d43f38006) (w 0x354e0018d5298b7 0x3a7a6d1c0031b45 0xc75f4e9f8006 0x3afe28486bc8007)) (q (w 0x1dc41364f09862a 0x19345294f0b8e4e 0x1c9c3b8826a94a7 0x9e432386209e1b) (w 0x8c447c4f0f8bd6 0x120430a4f11930e 0x3c4e35186b68903 0xe401a81cf03cd))) (q (q (w 0xb4c35b41cf801a 0x1b344d441e785be 0x3c5e39484aa9e2b 0x1af278cc3b50839) (w 0x135c6404f1b8cfa 0xaac01782a49903 0x3c7e36386fc9e3b 0x2594790c20d15dd)) (q (w 0x243c45e889d12ea 0x8644474f23924e 0x42c44f4f258426 0x3ca65f98f278226) (w 0x188a795c56b0bd1 0x2d942f84f2d95a2 0x39ee0bc8e7a96cb 0x3cbe747847b0aad))))) (q (q (q (q (w 0x3cc615982b907a5 0x3c5a799c3a31bd5 0x1b547394f35884e 0x4c42bd85489ce7) (w 0xb42504f378886 0xe5279cc4430a92 0x237279dc6c50d92 0x19c433788dd8c92)) (q (w 0x3cfe19c89009e7b 0x3d06417873506a5 0x26d47a1c7111361 0x3d1633686730dfe) (w 0x10445a38f47935a 0x19bc29186b29e93 0x19cc37f4f4b8cda 0x3dc3024f4d8cda))) (q (q (w 0x19c433684b30c06 0x124c3bd82989e9f 0x3d4631f8f3e8ef7 0x11e2787c6d51e1d) (w 0x377c4f14f5380a6 0x3d1e2088f469eab 0x2f0a7abc2310531 0x2f0e0998d931ba2)) (q (w 0x3d66310805f0c3d 0xd9a7adc6710cde 0x11dc70f4f5d9bbe 0x3d7e295897e9c3f) (w 0x25bc49982631d19 0x914480857b192e 0x12cc25e824f199e 0x3d8609783630972)))) (q (q (q (w 0x3d7a7b1c6c31891 0x5e42024f619ec2 0x50c7b08cef02e6 0x2ecc09781a70362) (w 0x12e425982bd0576 0x5e41bd4f61897a 0x3d9e0998f5e9ecb 0x3d1a7a2c4111e89)) (q (w 0x3e43d64f478b06 0x3d9c6c981ab06ba 0x268c2088f471ec2 0xa746da4f699e92) (w 0x1b9437086c306b6 0x3d244d18f61056e 0xa5a14ecf470822 0x98c635c6db18d6))) (q (q (w 0x1fc49989011796 0x6bc0308e770102 0x33bc74d87ad02ee 0x3d1c14e89ad1ed2) (w 0x12e425983151ec2 0x3d244d18411097a 0x3d861318f5c853b 0x6c25ddc7111775)) (q (w 0xa5a7b4c1af01e6 0x3db61b38f6b9626 0xa847b7c90104c6 0x3dc6315831500c2) (w 0x3dae1318f6b06d1 0x3da43d6816f0809 0xaec1b28f71035e 0x3d244d183d9057a)))))) (q (q (q (q (q (w 0xaf67a289ad0dca 0x26b415e8a371265 0x2eec4d642bd9e8a 0x10441b989b50dc2) (w 0x26c21b9c2bd1736 0x4a44548f4d1c5e 0x292c7b881b101fa 0x2e6c0a183690f3a)) (q (w 0x266401d860a9777 0x18411382310362 0x26b431a8f6b0526 0x1e7c3bc8bbb0dca) (w 0xce4480826306d2 0x2e6c0a183731266 0xf643368315057a 0x246c7a489a30822))) (q (q (w 0x2a3c1a9429d853a 0x98c1b342bd84c6 0x2a3e31a8f3e86e7 0x2bd214ecf470539) (w 0x1cc6984af584c6 0x2bde1318af69777 0x10ac6778a4712fd 0x27043f68aa91662)) (q (w 0x8c414c87750ee6 0x232436f891b1702 0x24cc1fd86d11a26 0x12cc15b89b51ede) (w 0x17bc1ec84bd0972 0xce4774890100e6 0xa747558315067a 0x268c25984b9097a)))) (q (q (q (w 0x10447a289ad1e92 0xa743188f3e853b 0x3d3a14ecf491346 0x1b94301849b0aea) (w 0x266424dc6550d66 0x19bc7a289ad053a 0x126a14ec6710cda 0x126e338866d0cde)) (q (w 0xc544b780770ef5 0x12f425c833d1dd2 0x89c30184250966 0x1acc28486710c0a) (w 0x24047a5866f0cda 0x34c6109819c8ef7 0x6140bc88c91d56 0x123c0a1845b19de))) (q (q (w 0x1824499842506ea 0xa5c113825b04c6 0x1d3c3be8ac10532 0x12cc36d882f105a) (w 0x19c433684bd0972 0x1dec32b896f00ee 0x3ba4480829d062a 0x12cc25e84b9067a)) (q (w 0x126e24d89ad151e 0x50c3bdc1130335 0x98c1bb8932951f 0x5dc3d64f3f84b6) (w 0x26627a2cf69035e 0x196c3a0449b8936 0x3b4e1318ed28e83 0xa5a7a3c28706ed))))) (q (q (q (q (w 0x2eec14c4f4984c6 0x1b5c1a08f3e9e9f 0x3cfc7a489329e7f 0xa6414b82311236) (w 0x2eec4804f3f8c62 0x246c11882bc9777 0x5e407e812f1266 0x15ac0d781b11e8a)) (q (w 0xc540308bbb110e 0xaf624d89010c62 0xc5415e8cdf1e7d 0x33bc4808631053a) (w 0x126c25984b9097a 0xfa41678024857b 0x273c5258373069e 0x27042f9877314be))) (q (q (w 0x9631882310eea 0x3cfe1bb8d9d06f1 0x12e425e8a3119dd 0xaf44d68f458966) (w 0x2ff41a08f46857b 0x1ac42f44f478da2 0x272c20b83c30b82 0x1b9425e84b31912)) (q (w 0x1ac614e86e10d86 0xaec4d88b571e99 0x116c03c8cf49e9b 0x1b943588eab1702) (w 0xaf425e84b90966 0xa743068f471266 0x126c18a89010576 0xa5c39b87728d63)))) (q (q (q (w 0x98c318815500e6 0x3dac2c188869ed7 0x24cc19e8ee90d62 0x12cc15d83151e8e) (w 0x183414e84bd0972 0x1ac615e849b1202 0x30944b7857b1ebd 0x98c720882514be)) (q (w 0xd047b3835e9e8f 0x3d8c3888b569ecf 0x2c447b382551ec7 0xadc7a389330682) (w 0x17bc306829d0576 0xaf44da89010936 0x3d3a588c6b1135a 0x1b6c417877d062a))) (q (q (w 0x3d1e480849b0c62 0xd044df8d9d06ed 0x1c4465b89b09b3b 0x3aac7a382271363) (w 0x12cc25c84bd1622 0x32de35889ad136a 0x3aac65b8ed31265 0x12f425c84b31622)) (q (w 0x1ac44d682bd1202 0x5bc3d64b118936 0x1840d78f691aca 0x1df47808f491192) (w 0x3dac41788870f46 0x3ba413186311c82 0xc54612896f067a 0x126c25e84b90966)))))))) (q (q (q (q (q (q (q (w 0x2c444d682bd136a 0x240449982630d62 0x26b4480863119ce 0x3d8a3d6c49b0d62) (w 0x9544d84b118576 0x26b43d68d9d1622 0xa7415d82b70d62 0x26d424d85ef0c1a)) (q (w 0xd4c2998c948d63 0x171c295854d08b6 0x2eec44381711192 0x96c13283750286) (w 0x1cd43f682930532 0x132441788250efa 0xc545aa86db11d2 0xaf44da8631053a))) (q (q (w 0x246c480849b0462 0x4c476c429d8d62 0x23265a18f5e8f5b 0x1e5c4d8c74d1ba5) (w 0x232636888c89623 0xa7615e829d135a 0x98c15ec0250525 0x246c118829d1266)) (q (w 0x126c31883150d62 0x6c214ec9b51202 0xce414e449b8262 0x1ac622a8622853b) (w 0x55439b4bbb84b6 0x32de03c8c6a992b 0x1bf26cec03b089d 0x25ba7a3c66d0ce6)))) (q (q (q (w 0x1b6c3158f511e96 0x3d3c46e89ac9e9f 0xa744d186710cde 0x333c03b8f5691bb) (w 0x18ac325864112de 0x3d3e25e84b90966 0x1dc14b8bbb0921 0x3d2c284896f1ea2)) (q (w 0x3d3448d8f4f0d66 0xcf419c8ee91202 0x26d479e89ad0e22 0x12e4259866f062a) (w 0xa744d1866d097a 0x20b4560882f0efa 0x3a8c301429d91ba 0x4a40d344b38c0a))) (q (q (w 0x237609081aa897b 0x2dc24b7c5c10bc5 0x14a4359405b80b6 0xadc19f866d0cde) (w 0x108215bc29d0576 0x26d207ac03b01ea 0xa7415dc9490e2a 0x192415d89ac867f)) (q (w 0x179215bc29d056e 0x1e8c75842bb8b66 0x15fc23c4b71905e 0x3d6c30f8b6d0ad2) (w 0xcfc4d686cd0ca2 0xadc33884b90cde 0x12e62d88dcc856f 0x6ba338c7151359))))) (q (q (q (q (w 0x2ec42a34bbb82e2 0xd361a6853a9e7b 0x3d2e16582cf0be5 0x15a44bf852b1319) (w 0xcfc4d68f4f8aea 0xcfe19f89ad0dca 0x18c413182310579 0x3d462158aa8857b)) (q (w 0x3d6e10a814f138d 0x1e8c2c18d3f035d 0x18403c8811110e 0x98c1f08cf5184a) (w 0x252418a88c91266 0x19544cc8901136a 0xcfc14e8b8108b6 0x19847a282b71346))) (q (q (w 0x1b0c1ad42b7867e 0x221e03c8298867f 0xa744a482b70ce1 0x17c710429d936a) (w 0x19c638a8948856f 0xa74336866f0d69 0x252611383569193 0x203a4cccf4f0dc1)) (q (w 0x218c30a80770fa2 0x2404284852904c6 0x2e0433086b908b6 0x18ac14e866d0cde) (w 0x268c499898d1192 0x266436686d10d9e 0x19be0898c54853b 0x1f462f88ae30911)))) (q (q (q (w 0x11ea431c1731d1d 0xf64632490180b2 0x316c3c149338832 0x266601c8250931b) (w 0x6624d1c39706a1 0x8e42f84ae3828e 0xc6414c42398bea 0x1e042864b81845a)) (q (w 0xd240bd81248f03 0x8cc21985f4824b 0x31960898bf298b7 0x1c8267ac0790925) (w 0x1ca269fc78304c2 0x3d1a710c14902a6 0xe5c3824f458b62 0x554020836a9e8f))) (q (q (w 0xf8c1ed87869e9f 0x3d8e1fd841a9ebf 0xa744d68f4d0ce1 0x3d3614e89ad0e22) (w 0x26b27b3c0310a91 0x37da338c29d0ce2 0x2fcc4d64df78b72 0x3dae7a6891b053a)) (q (w 0x3dac7b7c3970dfd 0x25fc6fb88a90232 0x246c33686731e8a 0x26b43388f431e9a) (w 0x254558429d853a 0x19c629486b88cdb 0x232214ec29d1369 0x12f214ec29d0c56)))))) (q (q (q (q (q (w 0x32442f844bd8116 0x22a632c82588ce7 0xa9a464c3491615 0x53c762491b84b2) (w 0x16e4692497f842a 0x26d638a89a8935b 0x3aa2585c5290bd1 0xf0c62c4c918786)) (q (w 0x3aa6388894e9a4b 0xa5414c82eb04dd 0x3d0e6f2885485d7 0x77a7a2c0650335) (w 0xf041b18c1d1b8e 0x35e26e3c29d0bde 0x1c444834f4d8b72 0x3c6e32b8f1a9ed7))) (q (q (w 0x10727b8c7111299 0x30344664f738786 0x8647a14f75926e 0x28b41e788ae9e87) (w 0x3d2474a82949eef 0x1c444904f7984c6 0x8c41d183569ef7 0x3dfe38a88ae9efb)) (q (w 0xac61d882b10f51 0x242c1d8c7151241 0x3dee7bd891e8f53 0x192c7c0c523093d) (w 0x3e1604087f89f07 0x29527c3c7151119 0xa745f14f898256 0x3e2e141862497c7)))) (q (q (q (w 0xde41fa83f9057d 0x6c6654f8d853a 0x6c01182989997 0x3e3e3b682ea8047) (w 0x26ba7c8c7151ee1 0x195c24f4f938e22 0x3e5e2c085231f2b 0x18227ccc22913b5)) (q (w 0x8c47cc4f9b8d16 0x3e76388891e9f33 0x3e7e44b83c91245 0x285e4468a170355) (w 0x24e23dfc7bf0a19 0x3e8614e88af156e 0x28b41cb8949182d 0x16046e049498cfa))) (q (q (w 0x3e962dc8e4e9f47 0x184a740c0351d01 0x18414b461398ae 0x185e131861698af) (w 0x180a7d3c1750ff1 0x19043014fa98d8a 0x3eb628e85e49f57 0xafa7d5c5eb1f55)) (q (w 0xa7453a42bf853a 0x27de14e89f694eb 0x1ff225fc29d097d 0xa7456147fd853a) (w 0x289614e8a249587 0x2b6a553c29d154d 0xa7456c4adb853a 0xed614e83b495b3))))) (q (q (q (q (w 0x2de255ec29d1579 0xa745c54b79853a 0x2dee14e8b7a9717 0x2d62524c29d1491) (w 0xa745d24b59853a 0x2fe614e8bf8974b 0x2a725ffc29d17fd 0xa745f74a9d853a)) (q (w 0x2cce14e8b3297df 0x312a007c29d001d 0xa745d54c4b853a 0xb6614e82d89757) (w 0x4a198c29d0661 0xa7400a4013853a 0x341614e8d04802b 0x347268bc29d1a2d))) (q (q (w 0xa7468d4d1d853a 0x350e14e8d429a37 0x2e8a502c29d1409 0xa7466c4ba3853a) (w 0x2cfe14e8b3e99b3 0x33a255bc29d156d 0xa744754ce9853a 0x311614e8c4491d7)) (q (w 0x28d2511c29d1445 0xa747574a35853a 0x3c0e14e8f029d5f 0x2c62649c29d1925) (w 0xa7478c4b19853a 0x3cb614e8f2c9e33 0x1fe214ec29d15a1 0xf0420b4ad182d2)))) (q (q (q (w 0x367e6cf82949f5f 0xdd27d8c00f1065 0x2ffc20b4fb38302 0x3c00a88209f6b) (w 0x3ee600a87f89f6f 0x14642878eaf001e 0x5400988228a1f 0xce47b14fbb801e)) (q (w 0x3efe19083b49f7b 0x3f0619c8b5b17f1 0x3f0e04a866316d1 0x3ec600a80131f61) (w 0x3a0e32c82431d05 0x1f527e2c3b71445 0x288a3eac00f002a 0x3f1e20e841707ea))) (q (q (w 0x5bc0688eb70415 0x3c0098fb881a3 0xe641d087869d6f 0xe862c0866c8733) (w 0x3f0a336c21f1091 0x4644394fb98b02 0x36ea7e1cac510d6 0x3240704fc98cc6)) (q (w 0xc8c19782be81c3 0x3f360a78dd29f97 0x53c7e7c20d1d89 0x3f4e1238ace9fa3) (w 0x3f5620083ff057d 0x2e2a7b1cfc51ec5 0x198c2524fc5872e 0x5400980169faf))))))) (q (q (q (q (q (q (w 0xb6c3824fd9801e 0x2cd659a88749fb7 0x21ac09181351061 0x148c33186ba9fbb) (w 0x3e9e7d389369fbf 0x3eda3eac0130fa9 0xfd415f4fb78026 0x3f8e20a8cf11fc3)) (q (w 0x39cc364864d12b9 0x9b6178826c92bb 0x3f7a7f2c2791d2d 0x3f9e19c86631d32) (w 0x3f1a7d9c2771f65 0x2e9c51f4f639ec6 0x3f5452b4ba78786 0xa8a7f4c3cd153a))) (q (q (w 0x3f045cb4feb80c2 0x27da7f6c54b1c72 0x3fbe20b841d0656 0xf1c1db8a2317f1) (w 0xfe47f04fef9fde 0xa8c45482aa9fc3 0x39ae2c08e6a9153 0x1ca279ac42d1e69)) (q (w 0x295a7f8c1030222 0x17447d84ff38802 0x1a9c3114ff58b96 0x3fe628985e49fef) (w 0x2b267ea8ac9057d 0x22b27fdc3391585 0x19f47d44ffd956e 0x23327d4cd690cb2)))) (q (q (q (w 0x9641524fff9f7a 0x25744a250019e3a 0x400e165823a92bb 0x2de2802ccd90831) (w 0x6c27dfcfc71f7e 0x5ec4af5007853e 0x2dac48750098302 0x22ac0868888a017)) (q (w 0x403e5b08624a01b 0x2232503c57f140d 0x5a808c8af021a 0x434436501382f6) (w 0x3e345f75015911e 0x4fa80bc34115da 0x4066079800b02ea 0x406e1ae8a9d163d))) (q (q (w 0x2bca328c6511541 0x5bc4af4aa18486 0x1a74310501d82d2 0x40862d38950a03f) (w 0x408e28a851f12a1 0x3fe2812c5d112a1 0x134c2f250278ba2 0x40ae34f86b8a053)) (q (w 0xafa816c05112bd 0x135c227502f8d16 0x40ce25885d4a063 0x392a81ac1691041) (w 0x1fc40b50378b06 0x22c03f87f8a073 0x40f67f884aaa077 0x3b7281fc6bf1ca1))))) (q (q (q (q (w 0x3b7630386050076 0x410636086c306be 0xd8c1a1823f057d 0xb6c20e504386ba) (w 0x962823cbf9208b 0x16dc00a50498016 0xf24485504b8b4e 0x7044a8504d912a)) (q (w 0x414631189a4a09f 0x113a67bccf70339 0x1c4c4a550538492 0x415e38989b8a0ab) (w 0x3fa446550599296 0x1b7a82dc143029e 0x417632e82472082 0x3ee41d0852314e9))) (q (q (w 0x40862db90208743 0x417e33f843d0c15 0x37a66f48bc71db9 0x1242378c6f10be1) (w 0xa7480f506180ea 0x418e36286e9057e 0x3ec2832c0611e09 0x27da833c5a50b6a)) (q (w 0x41a637f84170d16 0x2b42835c0670335 0x11846d24ad182de 0x1b0430345c58b8a) (w 0x40d60b79034a0db 0x41be0b78169102d 0x3cca5b0cb610841 0x6043fc4a5194a2)))) (q (q (q (w 0x197436e507182f6 0x41d638989b6a0e7 0x2542708c45b1c21 0x3bcc2e590778a3a) (w 0xdfa83cc5e90bc6 0x146c35e507b8802 0x41fe389888ca0fb 0x3cca840c7131271)) (q (w 0x7040f050839496 0x8541ef89d6a10b 0x275e1878a2487bf 0x1b7a843c6751d7d) (w 0x3c7412c50899e2a 0x423632e86e4a117 0x3c5a847c3b51159 0x1e72230c46308c2))) (q (q (w 0x413c1035091a106 0x16942da8950a09f 0x425623c8628a127 0x1c1484bc685057d) (w 0x426e19082d8a133 0xef45538fcb1cbd 0x34447e58e5aa13b 0x396e32c867d213a)) (q (w 0xd1c84ed01f057d 0x1b547ea837f0d92 0x2aee1ec8abaa13f 0x3f8a158c2cb0561) (w 0x7ea7f1c3390d0a 0x160c2f341bb8376 0x428608c88ae83f7 0x24e2851c9f7082d)))))) (q (q (q (q (q (w 0x161450e50a5946e 0x429e52f8042943b 0xb627ccc22f1f31 0xb6620e84170602) (w 0x2652854c9f7040d 0x249a855c6490caa 0x1df485350ad96d6 0x8c42f988050ff6)) (q (w 0x161432d86e4a14f 0x105c59e89f68b0b 0x2734485465b9ee6 0x42be079837a939b) (w 0xf0c66450b1850e 0xddc5458f3ea167 0x17f62fe8c4aa16b 0x42de1e185831c72))) (q (q (w 0x39a85cc69b0c45 0x1e440cd50bb85ba 0x42fe1e38258a17b 0x3a8a4fdc9fb0dc9) (w 0x180c30283c70786 0x430e34d86baa183 0x3a8c22783c71901 0x19043018605007a)) (q (w 0x24d2751c5eb0cfa 0x2044af50c5967e 0x11141278606a18f 0x2c6428886bc888b) (w 0x180c3738cd9087a 0x1a745ff4b198c0a 0x432e51182aaa193 0x2ee468886c51631)))) (q (q (q (w 0x395c4cf4b198cfa 0x245431d88ec9caf 0x203462d8042a19b 0x1e743cf89c10ef2) (w 0x28404f50cf8462 0xfec46540a183b2 0x434e62a8746a1a3 0x3c6a58cc6571631)) (q (w 0x27dc8024f1b8a46 0x435e0278098a1ab 0x5400780130fb9 0x426e84d8418a1b3) (w 0x272286dc62d1351 0x3f7a801cad32006 0x9c480050dd8d3a 0x437e3c88356a003))) (q (q (w 0x1ad227cc5d109f1 0x344466c50c9a192 0x37a61238de8a1c3 0x1ad4373869b18fd) (w 0xb6c1698c811772 0x17ac30284b30c06 0x18d44a189450cfa 0x12ce315828b0c76)) (q (w 0x313285cc4692171 0xcec35e4c4d8b4a 0x430e28890c2a1c7 0x3412872c6830d79) (w 0x1b9c37c895108d2 0x193e366864e9a0b 0xafa682c6bf1a09 0x1a6c64250e78d3a))))) (q (q (q (q (w 0x1ba46769098a1d3 0x25c284cc7010d8a 0x11e2875c6490c96 0x409c311909f0302) (w 0x431a84fcaa704fe 0x1a6c6f350c7811a 0x43b617f86b49bcf 0x25d2877c6831909)) (q (w 0xc2c54a50f196d6 0x2a5615f8fd506fe 0x1aca879c6310be5 0xc2c87650f58d3e) (w 0x1b047538bb8a1db 0x3a9e32a867d0d7e 0x16b637385ad0e05 0x142433a84550fa1))) (q (q (w 0x1f4667682be8e07 0x427a87bc6c50dd2 0x427e55383d10d3a 0x180c3028c8101ed) (w 0x195433e8bb90d8a 0x365e3208d96a1f3 0xe5c33a8c43069d 0x1cc10f8cd69887)) (q (w 0xe66393839899af 0x672817c6e9205d 0x40bc38250fb80ca 0x315a817caa70e02) (w 0xe1c1e94c578efa 0x41ee13f907aa1fb 0x2bce3458fdb15e5 0x40ba7edceb30e89)))) (q (q (q (w 0x8a41a7502f8b72 0x41ee36a907aa1ff 0x4252034c069052d 0x425606980cf0622) (w 0x3bfa63bc03718ed 0xd046154eff8ace 0x44062b28e7a9857 0x12e2763c3411d8d)) (q (w 0x5c481a44b98abe 0x417e32b905ea06b 0x2aa285cc64b2171 0x1b546764aa98c62) (w 0x379e3258de699db 0x3d427a4c6351e91 0x1b4c2ae4f518c7a 0xe862c083a0a207))) (q (q (w 0x342431c5cf10c5 0x5341ef40d18022 0x32a632a8ca887bf 0x380a84ac3092129) (w 0x99c1774e039e36 0x44160858fd085df 0x10a853c631214d 0x356c22840438462)) (q (w 0x136437285fb1b9a 0x16c437e85750a82 0x36aa2fdcb430d7e 0x15ac43151078c5e) (w 0x34625b80d090c7 0x3712867c631219d 0x1b04654510980f2 0x16e462c4ca99676)))))))))) (q (q (q (q (q (q (q (w 0x448584c59879e 0xd74689813f0566 0x4fe1a086d115d2 0x177a689c305057d) (w 0x27ea858c5cb0b4a 0x1ba484b49fb8cbe 0x2a9c84bc7010e0a 0x293c3738fb6954f)) (q (w 0x1d40cf510b8e02 0x14a4871510d843e 0x297c3bc8042a1c7 0x44463d7840ea21f) (w 0xdfa889c51510b1 0x409288ac6bf0d8e 0x195c50550258b96 0xc8c78e9008a22f))) (q (q (w 0x3fa654e8fe904e2 0x2b2288cccc71205 0x2a72564cfd517b2 0x147464086b30d3a) (w 0x365c301824f089e 0x2f6633e86410bd6 0x298a88dcd1f0c29 0x86c0cc511d8cae)) (q (w 0x448639b8744a23f 0x1282891c22f06a5 0xafa892c1b10552 0x313c65d51278d3e) (w 0x1b82627c5b9079e 0x21ea21bc583086e 0x4344494ae595ca 0x14542f24cbb90e2)))) (q (q (q (w 0x245408c88a2a253 0x424c8128b8ca257 0x1792896d0790b6a 0x1e8c1b3512fa04a) (w 0x220c08688a4a263 0x28d63418a34a267 0x23ea89ac8f311e9 0x44d647991350c72)) (q (w 0x44de48386351351 0x44e631c863f11f5 0x125624a84cf089d 0x44ee2d285cb0bc5) (w 0x3a962f58ea51b2d 0x220a86dd0db133d 0x295289ec8810c5a 0xafa52ac86b1fba))) (q (q (w 0x25aa63aca9d18ea 0x265289fc6390c5a 0x44fe89f89690c66 0x3cb28a0c0151175) (w 0xae434e88e51ea6 0x45163628700a287 0x451e4b88ea112c9 0x16e484cd09f2131)) (q (w 0x427e36a88bf113e 0x16c446590991155 0x85410d909f1d42 0x292c42b50998daa) (w 0x27164e28198a293 0x1dd2327c64f1301 0x259403c82992292 0x1b9c37e514b8462))))) (q (q (q (q (w 0x19f47528a2ca29b 0x1a7435d514f8c82 0x454e01c8548a2a3 0x1cc2b98c7d10c9) (w 0x240c88c819f12e2 0x2df481285e298fb 0x16c463e51559196 0x106263ec52b1302)) (q (w 0x455e1e48aa7064e 0x38a8acc33101cd 0x7f60e081fd1e06 0x456e2e880cb0415) (w 0x45762d285b51d15 0x457e2f586450f65 0x182227ac4f501d1 0x9628b0c689088e))) (q (q (w 0x458e1528f1d05be 0x25428b2c301057d 0x227a2ddc6e70b76 0x35e28b3c5b10b72) (w 0x45426bcce8b0b96 0x4546553833b0a52 0x1e1a0fec0a703f9 0x1e1a1cdc39b074e)) (q (w 0x11421d3c39d0752 0x14cc7855169899e 0x3acc39b83ed22d7 0xedc66c516d82aa) (w 0x45c6025854ca2df 0x188a8b9c6a10c51 0x1abc35382a71ea6 0x45d632685e51ff2)))) (q (q (q (w 0x3fe48ba904908f1 0x3fde32685e51fee 0x20a2819c4ad2065 0x5420f50498ae6) (w 0x45d622684470026 0x2a9a8bbcd1b0a8d 0x11744e3517984fe 0x1c7c7c7517b80ce)) (q (w 0x45f6261848e9f1f 0x2b7287dc15321f5 0x426a56ec5bd0dce 0x1094245889d0792) (w 0x227a245c5470ae6 0x178c284848b1e9a 0x15342e191670bca 0xa2c78580410096))) (q (q (w 0x20943f6852b0a96 0x5541b5882d1582 0x1e8c75883ed07b2 0x8a4001448b905e) (w 0xf2416c40038462 0x1cdc8b8916c9e9b 0x2fe284dc7ed02aa 0x45b61e383b719b2)) (q (w 0x171c4e3869d0d61 0x1e45539179029e 0x42648a39167213e 0x14ac44f854b0c9e) (w 0x426610f8e288d63 0x241c434864d22a1 0x2c0284fc07900ea 0xff48ab4b0182aa)))))) (q (q (q (q (q (w 0x57c5fb5147954e 0x1a1463b415f8e42 0x175437386fd0a8e 0x179407580e90a06) (w 0x18454b8529067a 0x31c07151518b62 0x320e0b18c82a2e3 0x3c00a841f166d)) (q (w 0x3bcc41f851d0026 0x15dc2d88e4f0bd2 0x12fe7f084bea2f3 0x1c14374868521a9) (w 0x45439350d58e02 0x114459b517f820a 0x46060e08e8a966f 0x78a1d3d17f074d))) (q (q (w 0x227c81382232302 0x25f407e83a722ce 0x4354465517f872e 0xe8c4de8700a303) (w 0x1a147f049bd872e 0x1b928c1c4150d7a 0x4540774c899912 0x16a62d48540a30b)) (q (w 0x10a8c3c3a907e5 0x1de44068857022a 0x46263ce879f1496 0x27be3a38a4b13dd) (w 0x434c0cc518b9f9a 0x463e1318f06a31b 0x116c4e151918c6a 0x3f41a849c3904a)))) (q (q (q (w 0x374e8698dd2a327 0x465e0a791958216 0x3a9633e86411d49 0x458a8ccc25b22c5) (w 0x193414e86b50cfa 0x3ac44d887a0853b 0x2ab44f149b182c2 0x25628cdc3ef02c2)) (q (w 0x20ba556c161155a 0xf644b0c6db12c2 0x467e31d8960a33b 0x25c28d0c23f06b5) (w 0x10128d1c86500ea 0x1ae28d2c2b3056a 0x21b28d3c68505aa 0x26c28d4c16102aa))) (q (q (w 0x332c42b49b187de 0x43cc402877d0e6a 0x98c3188231214e 0x1e2c0358720a14f) (w 0x276416483e90f06 0xd9c14a8e931906 0xaf43189189214e 0x1ae1188263004a)) (q (w 0x2e1e8538b871135 0x1cd41b984091135 0x310c38044098f46 0x310e1bf91151e3e) (w 0x201e61288071609 0x42c749d0df033d 0x42fc37f50df8746 0x3c768b182a51e3a))))) (q (q (q (q (w 0x392a2dec5bd1bf1 0x2bc424850bf8afa 0x3ea4373917495e3 0x446c1b551ab9ad2) (w 0x1bc0808f0ca237 0x27168bd89c7138a 0x2d12644c57d1911 0x189a5a2c9a91e2a)) (q (w 0xf0c2fe4f0d9a3e 0x22bc88288ce8bfb 0x46b60859148a2f7 0x21e28d7d1791119) (w 0x36e433a8547084a 0x452407e893b072e 0x22ca8d8c9c10b62 0xedc66c8bf9232e))) (q (q (w 0x224c16c8397078e 0x45e42d888711e9a 0x46d68d88826a367 0x21e4703ce0706ad) (w 0x20a4212867501fa 0x16c437385a90dfa 0x46d436d45a98462 0x228a8dbc63b236b)) (q (w 0x46dc44088c3232e 0xe5c8bc8cd917f2 0xb641db83c70792 0x83463e51b78b62) (w 0x1e5c5fc874d1196 0xf1c1db835719b2 0x22ac16c810b072e 0x266c4448f4d0462)))) (q (q (q (w 0x45e42d891b3236e 0x3f4824915085b3 0x53c1068ec5033a 0x1d3c44a854b116a) (w 0x45e443986db105e 0x31f68b68b8a912b 0x23b48668f4d112a 0xb662d882d9123a)) (q (w 0x22562a380fd1291 0x3fe44a4c5010d71 0x26642a350498a26 0x336481549998c12) (w 0x144c866c3b717fe 0x1b9c4cc917522a3 0x36e437e83c70d8a 0xb6616c867d0b62))) (q (q (w 0x395c48391b5133d 0x46ce28091a6a2db 0x23c44a184b32369 0xb648b687150967) (w 0x22aa8dac2d90f52 0x10348128add21be 0x1e478282991196 0x1d1c3ba888912e2)) (q (w 0x16a449d85770ae6 0x2fb44b845a98462 0x16a48dcc63d236f 0x252c48183970b62) (w 0x16a6341891d05b2 0x2f4432906501d1 0x103c0fc8315063a 0x171c1f28215029e))))))) (q (q (q (w 0x45e4444912f1196 0x46c43d887470eb6 0x247448183970b62 0x25448dc85131296) (w 0x16c416c86830b52 0x1a7433345a99206 0xa6418a86b90d7a 0x1d6e481897100f2)) (q (w 0x14743ad85730b75 0x16c437e86e712a2 0x144c5f6875aa0cb 0x1ba411882bf20ca) (w 0x22243ba85b10dfa 0x24744cd91b122f2 0x44644b850659206 0x38d48d985baa233))) (q (q (w 0x86c88c85730a46 0x41941e888ab0216 0x46c43a391791112 0x252c4cd891d1206) (w 0x16ea1e8c5b10dfa 0x25c44d285731bce 0x1b141e8863d0c62 0x26e42d486fd0d7e)) (w 0xb648da89031336 0x3d18b62 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(3,824251650810216583),(4,220453289377796),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(17,10920940892388331790341),(18,89767428043307229095829545),(20,130868728892618215167950853),(21,12953452605),(33,886454532439467932373360123908),(45,118758464233607),(52,89464347903039054343880711),(53,21103644623549703239168210948208271389),(68,65289853509024612403519621),(79,386578382959305069783596116961495485677585),(80,386578382959305064947376266618520136220689),(95,47522051017480196892684665266186100740),(96,4683326650489069047411050204173707599283388433),(97,1040457422433992870),(104,8191286701271551254663),(106,7600914342913118437519),(112,6494042131301458346120),(119,1387164214124249093),(122,896324638145159302),(123,954875284611965093),(142,118761551274132),(146,959367336615452819),(159,41376886887579084347701513282959671448),(175,983027757818548728223573884932),(179,25993897505195122300600324),(197,963857191877664901),(214,139102718107836),(221,389329884951174371177438964367626783047694),(222,968373436358566035),(231,544759510679549850211432243333),(243,1071984268623061157),(253,136904097530009),(254,48060594305461619596001413),(255,67405731727066671241920652),(273,139101979811997),(274,139103791849648),(284,881501563393400291938766487556),(285,10773348923201055662084),(286,10773348927599370608644),(288,8560081978854747472005),(309,10846928735012546469894),(310,10847144917140509089798),(311,10847144912193109417990),(334,626469599487903020087214702761),(340,125359158239381),(344,307041168638452088749129244700),(347,1108004270018715783),(349,122060086575261),(350,38387195256937462955900969),(351,12483674284),(364,76473708635058690820735063),(373,6004321182859828938078344638955526),(375,13208337187765825708079),(377,170427993677839),(379,12953551017),(380,89464348038143194538647559),(382,128452426897000134244352014),(399,11216408561937858002960),(408,106115355779217),(410,936843839980814476),(415,135802303979684),(422,102762089250996398223433765),(426,14899937425),(439,15643410979490822930463),(441,1396172513494884393),(442,104465886920854),(446,99517413433477),(450,1927574729402048538),(456,135255098351771),(457,113260906021007),(460,262462935623810849065494691844),(461,14905446628856040898589),(464,13490266265),(467,32038784961280736659415046),(471,99135754491495030840434705),(472,98964167204916),(474,106115557081245),(488,626472621691893194355903889495),(490,9298023808193663434908),(494,1396172513696210991),(495,3136239256746529644569),(505,311992928795602618697247981598),(513,616563055420211393316076634262),(516,130870020457462092513321001),(527,108311694327940),(528,109411205955716),(529,124804368744580),(538,30225949719762040749342724),(539,9187505468939475034260),(543,70125667467949770584162437),(546,8560320698774204096645),(551,954875284611965060),(552,1026932878649892996),(553,1026937276964839556),(560,262474421489161483201370275844),(570,8191327264457945718919),(572,963883583378350214),(573,1035941177416278150),(574,1035945575865442438),(576,108202698242191939462537254),(577,1139532214645030940),(581,2311192615357281324841591559336833733320487765965008945156),(586,954878033323925636),(589,972894627769155717),(597,1837526928123871308),(599,112709740839044),(601,5132014194764171005607616621051957),(602,113809252466820),(604,139102651064453),(605,120406322233476),(606,761194658957279365),(607,1040437629076996246),(629,1612345848116158543),(634,8228180198764080906376),(635,1062977070844739758),(636,972891331717488790),(647,1135026966892191868),(651,932341890560434316),(666,139102919237789),(688,1031442526463713481),(694,16711868617),(696,16711868569),(706,136904567234713),(711,138555311235258),(726,1139540462795194525),(734,1139548158973976733),(738,38387453524891684332757014),(758,15436906723),(765,16980582613),(766,9335174016364457664680),(777,59485184138906111196293110936906121220),(779,108202919607636518030991401),(780,1076488417469587590),(785,1071984270166769830),(787,13208364209366676987945),(807,1040448075644993620),(808,16711999657),(813,1139516821214765215),(822,5756032705080064180249),(823,1878047777884643353),(824,130857722839185),(825,7220844859465535402885146231734321),(829,1639378441399271468),(839,1135037413527748780),(843,1648378493358686254),(844,1648386740299874350),(849,131407076245678),(856,23112737947774743922075319266870456370822566346777),(881,136905708331224),(886,2941209),(888,13134644787616005464132),(897,71636566447463096423882820),(909,213856219611140),(910,11437553313091718209561),(911,216055242866692),(912,218254266122244),(913,227053312335910),(914,1751958533056086060),(915,222652312633348),(916,224851335888900),(917,959366236768223379),(918,1878060425221546052),(919,1914087023149891622),(920,3514653),(921,1769972931565568044),(922,3547445),(923,227052842434582),(925,3350797),(927,3547409),(928,16711983305),(932,3449113),(934,3514649),(935,3547417),(937,3416349),(938,9335097462319832539309),(939,9297848145814540156980),(940,3383583),(941,3300847888707368575991201894297520398703820825),(942,100063947726902),(943,3514655),(944,3547423),(945,3350817),(947,3252517),(949,3186983),(951,3252519),(955,10957658747848140128288),(956,3481897),(957,10330559516384411435016),(958,3547433),(959,1878035133500973082),(960,3911115112128344326160),(961,1783483730447679532),(962,1769972933713313868),(963,1819512527466643500),(964,3187055),(965,32038895664264827462058000),(968,2531609),(969,3121461),(972,869299194304995473),(973,2924855),(977,3547447),(978,3252549),(979,3252551),(980,105565196853300),(981,1026932878649893005),(982,117108257128581),(985,8560320698775009566884),(987,3547457),(988,16712007893),(989,8412530547011919970436),(990,9335115478367810846884),(991,1824002384541089808),(992,14765711561),(995,80273342496875),(996,15053002578593220976646),(999,3481929),(1000,74357498236005666696650924),(1002,981897982156013608),(1003,1026900988382969956),(1004,1783483732595425356),(1005,32039854985043497118449708),(1006,900800198816596040),(1007,1040453574210543817),(1009,954843394345042004),(1010,12581147876616525348872),(1011,2924885),(1012,3514709),(1014,3383639),(1016,31133566520765789206003734),(1017,3514711),(1019,864771401797632064),(1020,1134987379439861884),(1022,9076622342513382047892),(1023,3121509),(1024,3481957),(1027,255046176679795866753950859272),(1029,3449191),(1030,3481959),(1033,4575283472122610548780),(1035,80273342496894),(1038,963850593599782998),(1040,819735405523927094),(1041,1035908187637710950),(1044,139102718173332),(1048,684627416702812184),(1049,810728206269186100),(1050,3416445),(1051,657604719426961424),(1052,1108004270019043526),(1054,3383679),(1055,1139531116745236680),(1056,38387453524891684802379814),(1062,8781695141208258961583),(1063,756683907134595081),(1067,1387164214124421140),(1073,127008022716569),(1079,118210990170247),(1084,107598382910851808959569961),(1091,89464347903039054343864345),(1096,16980312269),(1098,93096623194273018728185909),(1101,1387164214594281513),(1108,54408155911284314405404804),(1112,136903627808937),(1117,711649014467035166),(1124,6752224489640178122899),(1128,815235655193903188),(1129,1031441426146336915),(1130,1040449724912705683),(1131,125908377215112),(1132,127007083143303),(1133,13208413752811003355174),(1134,972894627769270419),(1135,118761551700173),(1136,125907571515525),(1137,968374537145360519),(1138,127005338443912),(1139,1108012515215138985),(1140,544994935452770340),(1141,1031442525657964679),(1145,1026930674324283433),(1152,1035941177416278159),(1158,120960709157065),(1165,4706083583113257583045430704406660),(1170,8412530547011919970441),(1177,767581161964500611783129767957),(1181,1878056573977665577),(1188,1062972121566273712),(1192,1117012568181407864),(1193,99135643833552435346219033),(1194,887309742174822532),(1195,9150409303414520447096),(1196,1396163717603188767),(1197,8560329705973257527462),(1198,59848912444900099224289344),(1199,1116972980930379896),(1200,544992733677674518),(1201,1396185709312139295),(1207,76170517971993845298725020),(1215,36573843357958767911313428),(1222,262460819782234068283491016708),(1228,4787215711312213259210920526446760),(1233,169337474686996),(1238,1139510222534189204),(1240,38386604753960420403027993),(1242,126451958202433),(1246,626473226892672726678003753013),(1247,1107989974220185750),(1248,3416421),(1249,13909308954021506654230),(1250,1048253454725253138160621177566358713435103254),(1251,28412966809682178847457288),(1252,1387155418501259289),(1253,869294245831483545),(1254,1139547607807819828),(1255,3383607),(1256,2547993),(1257,154485544902678),(1258,2287643980713353723924),(1259,76170886951897569451958444),(1260,1396185707164590121),(1261,421971238626579803760454726584819855179780),(1262,10330568524683647590420),(1263,207261968801812),(1264,21103583736698346516996984514950627336),(1265,1396163717401862175),(1266,6936791010669057171596),(1267,118211393167510),(1268,972894630990479493),(1269,972894630990749829),(1270,1387141674135953433),(1271,1265547232976019481),(1272,981885336094474395),(1273,1067469668241670228),(1274,139104798736604),(1275,106115691282591),(1276,119307280253000),(1277,1121506816187498520),(1278,990910679572979865),(1279,136903694205000),(1280,122060556402889),(1281,2548021),(1282,119860794556553),(1283,16711753897),(1284,3416405),(1285,1139538264443338948),(1286,968378385771675798),(1287,163281033789460),(1288,1040450275608436886),(1289,136903627366550),(1290,118761551667401),(1291,675621316422336536),(1292,31133566403654604560826376),(1293,2629943),(1294,16711753881),(1295,689132662241525788),(1296,135802303979668),(1297,106115355779241),(1298,9298230997419579277484),(1299,66498779297103047728365716),(1300,136905774579798),(1301,9150274193224595308596),(1302,139103590645948),(1303,689132665060360244),(1304,2040023),(1305,972887478728573000),(1306,9335092953770993459357),(1307,16711876791),(1308,103366241001619),(1309,117110606307475),(1310,106115624304809),(1311,1139548159443738805),(1312,1031423831812767891),(1313,869295344739147911),(1314,1139548159443640477),(1315,16711868629),(1316,105015844151461),(1317,3416373),(1318,139102986543292),(1319,139101979771037),(1320,1535774206540029981),(1321,1071983718196240553),(1322,76471310414191377426645016),(1323,855784546259771542),(1324,22885113960),(1325,1035953266741813289),(1326,972895730300870806),(1327,3383655),(1328,2941285),(1329,1139541563179573456),(1330,1607842248488697894),(1331,7010478902823754031246),(1332,1139532766012637389),(1333,860291444891771038),(1334,1040442026653720711),(1335,139104999612573),(1336,131407076188334),(1337,1071984268623323333),(1338,118761216073925),(1339,12953567401),(1340,1139538263033618601),(1341,2287643992258964013076),(1342,968358042658701342),(1343,968374537145335958),(1344,689133764974985270),(1345,905329639316308104),(1346,139101174366365),(1347,972888030699503761),(1348,1396185707835744294),(1349,106115489980583),(1350,9076770979995400183955),(1351,10330856771553883004936),(1352,1108009767845454002),(1353,136905708183753),(1354,4990047229547544973751313935622294),(1355,900803498021822473),(1356,3911092592480805240836),(1357,1126035162209747122),(1358,139100905971886),(1359,100617461989524),(1360,9335097462319832473769),(1361,923346238124040346),(1362,1139531116677685405),(1363,139102986289309),(1364,13134545706772720951337),(1365,1126026915603767479),(1366,3468379737512246435871),(1367,89464348029142593159110694),(1368,972888033719558280),(1369,1139545960823349426),(1370,13134536684180303421481),(1371,12953510045),(1372,8412616123095850721344),(1373,106114683756605),(1374,9298230997419579539660),(1375,136904768676053),(1376,3514697),(1377,106114684543133),(1378,810733700538114069),(1379,99135643779503741924089881),(1380,67102135271649454511538321),(1381,8412616116498780954676),(1382,8412616117598292582454),(1383,103366375415972),(1384,9297875169613139968124),(1385,1387155418031357977),(1386,1031427681043259565),(1387,99135754459968184181399577),(1388,106115557138606),(1389,103915996954781),(1390,9335052420825128099997),(1391,1261083214357930004),(1392,1139538264443338916),(1393,10330424396850718212115),(1394,7379400274594278998037),(1395,1823973793681547270),(1396,103366375415941),(1397,7379454324941129851014),(1398,99517749108884),(1399,38386530966984125631946777),(1400,257515709381291294091886379016),(1401,9335097462319832858797),(1402,93695551328666361425813529),(1403,255034388472318876668064350216),(1404,1265562078530797588),(1405,1337586683192983560),(1406,139103590326429),(1407,10330424401798990340103),(1408,819741999438700567),(1409,8560320698775009263749),(1410,89464237222577360865640456),(1411,7674638263315883761806),(1412,84930433299070833855250452),(1413,14765719697),(1414,8523260544995784310824),(1415,1121531562716471449),(1416,11400326545377130127382),(1417,2548009),(1418,8117553784115361456276),(1419,170434436194342),(1420,1139536613296578748),(1421,1950092727203184662),(1422,110512261243028),(1423,76169411045732989051043988),(1424,16712007833),(1425,170978085085204),(1426,121510330089500),(1427,130857454641328),(1428,113260906135695),(1429,1337586683192967176),(1430,89464347903039054343880729),(1431,1026918033095172228),(1432,103367843513964111937658905),(1433,106115624247441),(1434,6715317487940734992405),(1435,76472970778817538047934596),(1436,136904768659609),(1437,16712122597),(1438,139100369068205),(1439,16980123831),(1440,262466865186095392525568417819),(1441,16712122581),(1442,16711139430),(1443,2040039),(1444,105565935476894),(1445,118211795779732),(1446,1108005919353659590),(1447,972895730301067411),(1448,13134550210373489336356),(1449,9150553435095270719608),(1450,4464575992129231691817),(1451,869298644079460476),(1452,12953551031),(1453,12953493677),(1454,136905708314825),(1455,1026924081684324520),(1456,9076694401208206639236),(1457,74960337616136971368841336),(1458,32644834507266018540814344),(1459,38387490413869084560539692),(1460,1044953874296242312),(1461,2040009),(1462,16711999704),(1463,139102516584605),(1464,1697904892435685401),(1465,972877037260972165),(1466,11363757328497979400212),(1467,15643401971191922327581),(1468,106115154444445),(1469,12953510069),(1470,139102718107849),(1471,37782769240638636215836701),(1472,89464348029149190027550728),(1473,2924825),(1474,703177750965524787600768081940),(1475,762647537981720837778584281129),(1476,1121524412534521910),(1477,12953551007),(1478,14899937487),(1479,118761685909663),(1480,14497276111),(1481,122060489293981),(1482,120411020517533),(1483,1135024764445753439),(1484,1107986125592780823),(1485,118757524684933),(1486,136904701681880),(1487,16711999641),(1488,106115624198311),(1489,106115020087441),(1490,106115489849489),(1491,1139531664957284500),(1492,1040435979809603759),(1493,106115490046097),(1494,7674714824508743729288),(1495,1108007568553975958),(1496,1603389776219381796),(1497,103366240837765),(1498,8117414171977157157012),(1499,1035937873579024425),(1500,139105000005820),(1501,972878135497531528),(1502,1135023662853726292),(1503,9076843046387410083975),(1504,139101174407316),(1505,972894630118334617),(1506,58337607609947170532606110),(1507,124807187701924),(1508,124806717800596),(1509,1035937876733272169),(1510,130857253281968),(1511,1067447680156934276),(1512,986407080079966358),(1513,129756332302511),(1514,9076622340863510519943),(1515,1130533264211607716),(1516,9335092958719265800373),(1517,1031423832416747653),(1518,1108016912255041711),(1519,1107986125795221654),(1520,130857454657712),(1521,9335183005420965167254),(1522,1040435979809628310),(1523,963870386419851397),(1524,106115154436246),(1525,96766755176584),(1526,14765695177),(1527,9076662876011016405140),(1528,96766755192972),(1529,544992733543440404),(1530,7969952817076222886035),(1531,119998505593084561550655492),(1532,106114684649631),(1533,954848893111279751),(1534,1121500773102297223),(1535,139101174472878),(1536,1135011022027219100),(1537,9076870068535266418886),(1538,117660629770304),(1539,972894627433619589),(1540,972894627769254021),(1541,118761551241349),(1542,869295344537821334),(1543,972878135497531540),(1544,13873086560494963662889),(1545,139102516584601),(1546,9297978755151536250903),(1547,9335115476717939490980),(1548,9298185943824139460677),(1549,7896021713497137275014),(1550,125355601207437),(1551,1121500773102297238),(1552,16712007863),(1553,968391031027835033),(1554,13208332683068834390054),(1555,1026930674659663941),(1556,100059920719903),(1557,959367338091946117),(1558,824258248953725061),(1559,1026930674659958889),(1560,8412616117600708796470),(1561,8412670170691841892436),(1562,138546787590209),(1563,16912425025),(1564,122060556402895),(1565,8412616116501197168692),(1566,9298185943824139755625),(1567,26296424243129542303277076),(1568,26296534923593984560586772),(1569,344406633547460696520804074559791803310116),(1570,139101174423697),(1571,860283745827127432),(1572,103366241173637),(1573,1139536063003795624),(1574,1139532215585603648),(1575,9335079421529151479956),(1576,102762421323924269040902169),(1577,27808430103891370167140360),(1578,229252201357332),(1579,15975497418159247663142),(1580,1139536062198382749),(1581,13134550210373489074181),(1582,64079746868077093224218708),(1583,10330320812410021150725),(1584,13208440771110232514630),(1585,20737630312),(1586,4464580486932229169177),(1587,1396149973036507155),(1588,74961333785352945877303326),(1589,4464580466589988864008),(1590,12544200348019940556805),(1591,869299739899117598),(1592,227053312335894),(1593,2287643980713756401684),(1594,1139531664151920812),(1595,108313439338637),(1596,10330424396851120906248),(1597,13208337187766832390185),(1598,16980123807),(1599,981897982156210240),(1600,139101979844796),(1601,1396163716931985415),(1602,119860593524862),(1603,869298094457880735),(1604,1121513417351692441),(1605,1396149973036556313),(1606,68916889244802979571605661),(1607,9150553421901131186296),(1608,1139514621720789020),(1609,869298093988085919),(1610,1860034478551121945),(1611,103366375415956),(1612,1139542110049312935),(1613,9298127387684947132540),(1614,1396146124343336998),(1615,116561118158912),(1616,15385147564608570695757),(1617,1612345848115683335),(1618,995412079304810661),(1619,3088741),(1620,1139547610292060360),(1621,6896281739058667973788143892611076),(1622,869298644079050780),(1623,3088665),(1624,4464580457792821968904),(1625,7121289985950399578142),(1626,118761551691933),(1627,36573843294899027950485529),(1628,4575283473772683313196),(1629,6198808653876867432469),(1630,9335043399330074755220),(1631,13134550210374026240068),(1632,99135754491495030974652441),(1633,1603340298196131876),(1634,108312969494662),(1635,10330505466592283009044),(1636,9335165015761937146024),(1637,10920940888539839766533),(1638,8412417914134711181333),(1639,1026940575633997924),(1640,89464348029139843910148101),(1641,968378385771700374),(1642,76170185763930494244798588),(1643,257511174986999933356833144849),(1644,12953534641),(1645,74356870862035935812698271),(1646,1878058225996800077),(1647,19932323944),(1648,106114751381520),(1649,1603340298196131908),(1650,1396146123605008409),(1651,24093073512),(1652,8043748802220925706372),(1653,14905446628855839596585),(1654,1044962122311065775),(1655,981902380337037398),(1656,869298094457880751),(1657,972895730502393991),(1658,99135754491495030840434713),(1659,257515709381282286892631638024),(1660,99135754586070623149162501),(1661,959372835784401053),(1662,89464348038150891455676424),(1663,106115624304785),(1664,13208332683068297371689),(1665,38385424085766964454301704),(1666,42041926865598377950549786048836632696),(1667,70126220906306276918108296),(1668,8523368657784785150088),(1669,9150566960191495544952),(1670,8412688192242478907524),(1671,7969952816526467080339),(1672,139103590383803),(1673,131404123218092),(1674,130849199235121),(1675,1139548157161939118),(1676,3837377668280903565332),(1677,8412697195593711812805),(1678,68916815471344631649206420),(1679,2941239),(1680,197366498385958),(1681,163281637924902),(1682,9335079442971306139816),(1683,139101979713693),(1684,15827450544176243048456),(1685,257506036793998641153001570312),(1686,15532302638996890222600),(1687,12953550993),(1688,10330316306611169271816),(1689,936844939492442252),(1690,959376134184804486),(1691,609136625549358428175966994566),(1692,8560262142083443769477),(1693,574473094970082798742581878982),(1694,972894630655205523),(1695,2150079035656061487387155575750660),(1696,936844940431990924),(1697,959366238379032733),(1698,7895918079571503816727),(1699,13134644787616005333065),(1700,1396151622303997977),(1701,1108007568621101127),(1702,1067478469435760772),(1703,12101960372664677203976),(1704,1396172513024851975),(1705,51509735027116656698609248628595900420),(1706,1765480330611507246),(1707,936845489248256133),(1708,12544240884268098854917),(1709,16711852233),(1710,62871669684270893469147278),(1711,122060287893705),(1712,118761148981407),(1713,1035950524204638342),(1714,972888032578576517),(1715,16711606425),(1716,139105000005852),(1717,139103590645979),(1718,4381525421418350378097667254435984),(1719,68916741526723105849024660),(1720,16712122521),(1721,972895729294188692),(1722,99135754586077220420763656),(1723,135254359924889),(1724,5030582340008253529183471726166100),(1725,1044961021591658672),(1726,1603411766451937348),(1727,855784546259615879),(1728,139102986404013),(1729,972877035583185029),(1730,9076770979995400462489),(1731,1035950523265114246),(1732,74357424381469331073187974),(1733,972864940955279495),(1734,16711983320),(1735,1396149423549374502),(1736,1049447026616762533),(1737,118757524668551),(1738,1044961022799421613),(1739,129757876101284),(1740,1049450876786745509),(1741,12618036868861838041110),(1742,954875284611965077),(1743,732917933985560745725237952520),(1744,4575283472122610548773),(1745,56826646987983072070380302455825178628),(1746,33249297426092078395867158),(1747,139104932896988),(1748,1319612970976264268),(1749,13208364209916567281737),(1750,1031445275444158665),(1751,125908847075529),(1752,120960709206164),(1753,1860047126223708230),(1754,9187527981989809660036),(1755,16711852215),(1756,139104060350652),(1757,129757942980784),(1758,1031423832416821381),(1759,990910679707410633),(1760,14899937481),(1761,14899929289),(1762,10330568524683177787400),(1763,7121258456353955020901),(1764,3088695),(1765,1126035162276864178),(1766,120960776315013),(1767,27808430103891370167156756),(1768,887312492832915590),(1769,18135842788718783878053908),(1770,8117526762519073554566),(1771,8117526765267852697734),(1772,14899970129),(1773,120960574726297),(1774,2287643980163866370068),(1775,20871848040),(1776,122060556394697),(1777,8117540287063193264261),(1778,14899970193),(1779,1108012517094449353),(1780,70126147101307335890870441),(1781,1387155418501259293),(1782,14295834781),(1783,1040450275608412310),(1784,27918278760),(1785,139102986346669),(1786,1067452079008948356),(1787,139104060186781),(1788,1139548159443738781),(1789,990910129817165977),(1790,1031443076219478164),(1791,4990047236500344320192460119933062),(1792,8560329700476840386693),(1793,76473118348265978139820208),(1794,122060287893649),(1795,1607818055877165076),(1796,1108004270019043478),(1797,136899466543252),(1798,118761551667348),(1799,136903493345433),(1800,128452205720740276673740808),(1801,12953452607),(1802,108504818881517118028062745),(1803,1396185707164459033),(1804,972894631259308180),(1805,1108007568621101191),(1806,16712007895),(1807,9076838537839242371207),(1808,1842020078028251140),(1809,14765719757),(1810,76473671809139382561579140),(1811,1139541011276013700),(1812,10330505461644010897425),(1813,14497210527),(1814,1139528917520589001),(1815,1387177408263856148),(1816,206716306792489),(1817,1130525566757953671),(1818,122060556378313),(1819,8117436686676624883860),(1820,139101174407337),(1821,99517749035029),(1822,14765719633),(1823,968373436022988947),(1824,206716307021865),(1825,1044941228167471268),(1826,972895730904801415),(1827,70126220906302428560302276),(1828,8523368650087532626056),(1829,16711876777),(1830,1396185707835744278),(1831,14765596825),(1832,16712122537),(1833,7674768869354344947848),(1834,923334691171475592),(1835,1026913082473914473),(1836,16711868585),(1837,1139536613699035293),(1838,954862087519248519),(1839,1062977069301235887),(1840,9150634525732254580777),(1841,10921224649951651635208),(1842,70126147164355531113824388),(1843,197366028484630),(1844,972888030699503751),(1845,110513200767111),(1846,16711983287),(1847,14764728401),(1848,7932955736241568268438),(1849,1040432131183288470),(1850,959366238378950809),(1851,7969961814377993674887),(1852,1108010315185176726),(1853,999917878961954969),(1854,136905708314840),(1855,96716463925156081215733777),(1856,98967322140813),(1857,125909249401001),(1858,1031424932129874068),(1859,1040442027794571399),(1860,586853704731496090487578239174),(1861,981901280825409620),(1862,31133566489232894025056278),(1863,1040453574210543766),(1864,1031430430090764457),(1865,18135842811238431282331656),(1866,10773348927599706152964),(1867,1040435979809603750),(1868,591805464962424588981524570308),(1869,972895729159970963),(1870,589329584920792349826102902918),(1871,314468809833471633321831620652),(1872,136905708339413),(1873,626467483794048822777889587368),(1874,9335092958717722132648),(1875,9335174033409303806120),(1876,105561505865792),(1877,981897982155882520),(1878,981889732597473426),(1879,119860794826887),(1880,1396163717401862169),(1881,1860034479021023257),(1882,792726454291046533),(1883,1135026966690889852),(1884,1121513418358202515),(1885,959377232891158676),(1886,999917328065290393),(1887,129757942775889),(1888,16711999703),(1889,18858582120),(1890,4464580457792821968916),(1891,1031424932129742981),(1892,972870438513442949),(1893,1108009765966405810),(1894,16711868599),(1895,16711606441),(1896,9187523500931043066009),(1897,36573806527533111514046489),(1898,139104999669917),(1899,968391031363379333),(1900,117108257226888),(1901,981897982155661433),(1902,70126147164364328548991125),(1903,68916889244805179399897220),(1904,86869808193566),(1905,10330307299411780313096),(1906,1697874653382606856),(1907,869295345141883030),(1908,981897982155816976),(1909,96766755192968),(1910,118761551200325),(1911,14899847325),(1912,10330361346455935025169),(1913,14765719759),(1914,139102651064516),(1915,7969961814377993781383),(1916,999917878961578119),(1917,574474002033395896488501248134),(1918,12953567281),(1919,127008291610825),(1920,11437553330685045162015),(1921,119860794368133),(1922,10330568530181138620424),(1923,544992733207773206),(1924,129757941997617),(1925,30829305680793252013326340),(1926,11474370266437979136041),(1927,1071983720276615337),(1928,8412679160296561352741),(1929,71335183682455599869984942),(1930,136905774579814),(1931,32039854985043494433767428),(1932,106114684666013),(1933,139103590490288),(1934,5132068669869625429635903767519398),(1935,139104060407987),(1936,38386530966984125564821529),(1937,524947029663407545651055624217),(1938,711654505246302225),(1939,954848886466486293),(1940,64078824368719077182971929),(1941,120960709165209),(1942,71939646596761015184359593),(1943,67103352950438944727810182),(1944,864795044384989340),(1945,1387155418836803613),(1946,262470492295739760873408970758),(1947,990909029500002437),(1948,66498890031625530464845957),(1949,1022421581635739802),(1950,107602515472442520222081060),(1951,74357424264358147099312296),(1952,207261498900500),(1953,67103500420730666440957977),(1954,10330361342607443001351),(1955,139104060407869),(1956,89464975227449398050234376),(1957,1603338648727035949),(1958,139102986444957),(1959,11437373169105750794247),(1960,13134536690777708732457),(1961,963883583378350217),(1962,4464580488031875031071),(1963,89464348029142593159110664),(1964,9076870068535266394247),(1965,28412966809700321191993352),(1966,544992733677674534),(1967,14905541226988472623148),(1968,4464580496827968053289),(1969,1139516820879122591),(1970,9076766458802244731033),(1971,8117540287059636330629),(1972,118757524660360),(1973,92367366332456),(1974,31434358953969869062979592),(1975,139105000063037),(1976,1135012667737448512),(1977,139101174407344),(1978,76169447826614099730939934),(1979,9335083946570127753244),(1980,49187358565168815286015369019484340228),(1981,138550545686580),(1982,93091014645392451370721300),(1983,85770027671580),(1984,1044953874296258756),(1985,1040450274668888260),(1986,76169742915970285777748092),(1987,83571004416024),(1988,1139511323186667673),(1989,74357498236005667501957255),(1990,9076667379610442629270),(1991,49183545467196757096742478844696510468),(1992,138551351042169),(1993,138546988916843),(1994,8449581677641186459844),(1995,1031434828875595929),(1996,51510160965145973619431956719197110278),(1997,9335083949869669654692),(1998,1135006070667681844),(1999,9334903781686459678748),(2000,106111328239644),(2001,14899814553),(2002,139101711081625),(2003,76167972019532010070442038),(2004,1139536614571671721),(2005,129757876101316),(2006,14899970253),(2007,106115624247453),(2008,981897982156111924),(2009,855784545857036423),(2010,139101174481070),(2011,981897982156128310),(2012,110514073313433),(2013,1035947774888738918),(2014,106115154387103),(2015,106115154387101),(2016,106115020169375),(2017,810733705034899477),(2018,12953313341),(2019,106115490046121),(2020,129755862401193),(2021,12483698857),(2022,10330568523584068886553),(2023,36573843105737397166587924),(2024,36573843357940076079423508),(2025,1031427681043259561),(2026,105015642783903),(2027,7969898772232433639560),(2028,981897982155915292),(2029,1265559328208117785),(2030,6678405983748827086872),(2031,130855374028969),(2032,106115691372716),(2033,9335119960524209971369),(2034,1040435979809603753),(2035,569517707961677439213285941417),(2036,5132063718108029397041607838261368),(2037,792726454291169289),(2038,7121258456901495808087),(2039,139101174309023),(2040,1842018978516606982),(2041,824254950418931862),(2042,1004414879170551860),(2043,322626069924367054317948976863255725416614),(2044,14899970255),(2045,106114214781085),(2046,1135013221251383324),(2047,9298028308494352875550),(2048,574473093752453557095543177385),(2049,762659319474357767117593583620),(2050,106115624304826),(2051,8597155608787969843348),(2052,9150409306713055330424),(2053,136901277843508),(2054,9150287705672744869909),(2055,609136625549358419929361334407),(2056,702645113209921557),(2057,55314223014629288371585052),(2058,5829873772402676318229),(2059,1107986125795016852),(2060,7822243731756700311687),(2061,58035486812987758201766036),(2062,9150301217023463555192),(2063,9076843046387410395302),(2064,1117014217448464504),(2065,1117012568382251128),(2066,1117015316825890936),(2067,14765645983),(2068,130307027861709),(2069,1062963875161702575),(2070,9150337241971252297848),(2071,139103590269085),(2072,995412079304810628),(2073,122609909473438),(2074,716156463525953590),(2075,16711491737),(2076,6235688627930359955582),(2077,9297920205609078169724),(2078,262470492295739762519723646982),(2079,16846364841),(2080,74659729681894429093699748),(2081,846776247426293908),(2082,106114684657829),(2083,106114684592287),(2084,129757137723568),(2085,121509860581523),(2086,9334903780586948034588),(2087,5030587289350263811487800436637816),(2088,74962182511230070920511590),(2089,69218825511269061470003365),(2090,1116998269227999352),(2091,136347831435329),(2092,136352327770232),(2093,42041865872276319979451679392716234775),(2094,9187509989583680348329),(2095,125907840344228),(2096,99135754491495030974521361),(2097,76473819464163364680597673),(2099,1139532215585505332),(2100,9335178527110910673055),(2101,10330505457795518857223),(2102,1112516666678870180),(2103,716156463525953662),(2104,9297983259302731743356),(2105,1121531562515169449),(2106,1135043454063018049),(2107,1117012568382750840),(2108,1117013668363755640),(2109,8523220018653901873302),(2110,1062977069167222960),(2111,83571272851480),(2112,100063947268150),(2113,1878047778220187677),(2114,8117553768172308562060),(2115,127555160875089),(2116,136904767946854),(2117,574473093641755076055350427813),(2118,136904567357609),(2119,9298028311793223303196),(2120,1400666217718915101),(2121,1139547059999326328),(2122,609136323133382041685091147919),(2123,139102986404014),(2124,10330505479785952755729),(2125,8376949633909195151582347344945156),(2126,74357498236005666696560806),(2127,626467483461759690781627719689),(2128,702630816807034901),(2129,106115489955999),(2130,136903694204982),(2131,3984960646211910934569),(2132,8191223658023794983062),(2133,136904834859108),(2134,136901412061238),(2135,9076622340864584360083),(2136,1139531116745195679),(2137,9335165015762272690344),(2138,609136019684333936175377432744),(2139,1139547607875887257),(2140,127007486189734),(2141,7674638263316420632718),(2142,1391626030229389320),(2143,136903493230745),(2144,626468995062080380993931813032),(2145,1044962121036144816),(2146,1139547058119573558),(2147,9150490368207477612664),(2148,76473265998790206305050800),(2149,8560158547195238596744),(2150,9335115465172194959549),(2151,93997782959226897801060393),(2152,9150454360303662465054),(2153,154485410668564),(2154,1139531664957341855),(2155,7379382259649973657732),(2156,981897982156275784),(2157,1035953267077488745),(2158,1040442026653769897),(2159,19647000085756718019190792),(2160,1139536612759666865),(2161,129757942718609),(2162,1139538263033880752),(2163,131407143190700),(2164,1076487319165960318),(2165,128108607766600),(2166,129757942767783),(2167,1139541012484046974),(2168,16711139400),(2169,13134568225872583925796),(2170,1062977069368598703),(2171,76473819464163364680687788),(2172,9335174023512558469308),(2173,10330568516987066195975),(2174,7084410015749225414812),(2175,1387141674136084521),(2176,999917329071923353),(2177,1040453574143295638),(2178,36573843357952170841579545),(2179,13208364209366677250121),(2180,84628017435285879810891796),(2181,76472675585862617049309238),(2182,10330505479785952739345),(2183,1052373858783932617113202925572),(2184,15200409884801336999968),(2185,941366134996271120),(2186,1130507972356915350),(2187,1139536614974365892),(2188,693321382780083361146405593108),(2189,3837386676579804168214),(2190,1139541562978074825),(2191,10330469431197724491796),(2192,154485075001366),(2193,1387137825039876101),(2194,564567459035597412695129923720),(2195,131405532577964),(2196,122060556329105),(2197,8412526031313100775445),(2198,1139547059663396984),(2199,9150575966840859910264),(2200,238048428613670),(2201,8486204919017993052181),(2202,1026930677478531177),(2203,1035920281728655465),(2204,1026913082138239049),(2205,139102919524511),(2206,8486529178192438960152),(2207,1035953272043544681),(2208,65894058146376852752597022),(2209,574474001590633507421867573417),(2210,139103456428220),(2211,1139531664957104285),(2212,1878056573507805204),(2213,35228598627743057613631764667851546644),(2214,139104060408027),(2215,9335092958719802507432),(2216,1139540461989929149),(2217,8117540287062857785477),(2218,76473708666596534004940830),(2219,1139531664957358237),(2220,7674714831655569309836),(2221,932349587141869713),(2222,1139532215988371540),(2223,1040457422299799716),(2224,9335083949870810767524),(2225,71637415128336662732808358),(2226,105015844151468),(2227,139103052660764),(2228,1026935627428962436),(2229,30830818340829445125881860),(2230,76472970765281994919059509),(2231,139101174472881),(2232,7674561686727914750087),(2233,74357461319989076585472166),(2234,1031444175731146949),(2235,564567156877952006079993413780),(2236,16980287641),(2237,391236205170269636716099182617),(2238,99135754496000829826842632),(2239,42041135715426851699526995820014641158),(2240,76473708666583888748806174),(2241,76473118316730334515224752),(2242,1387164214124322821),(2243,2555846072693576652371703890165789),(2244,93997782959210404992327709),(2245,3210026231940379811865),(2246,2213847997219260776468),(2247,4464580496827498176534),(2248,544992183451983894),(2249,169334790389813),(2250,2213847996669773422614),(2251,3210003713942242959385),(2252,71637415128336662732808231),(2253,4685896380920652816415),(2254,860254056261017622),(2255,4464566963488627695638),(2256,846776247694762153),(2257,9150485859658302169097),(2258,105015575683230),(2259,1139541561568633005),(2260,711652309847171095),(2261,9335083946572275892393),(2262,15385039450175940304921),(2263,139102516133912),(2264,126039851706650290509226025),(2267,1117013668162109512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756114,get4 s2756114 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756114 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242a2d4d16d1241 0x12ce2d487150966 0x16a64b880791e09 0x222489788cb17da) (w 0x240c2d8874722f2 0x34144b845bb8a26 0x43cc315863d134a 0x8c42dd89c12362)) (q (w 0x24744cd894b12a2 0x1a0c37384b31206 0xf446dc87010cea 0x46ba1e8c5b105b2) (w 0x2254212848f00f2 0x20bc41687351582 0x26a44ba845b0db6 0x453c5e58921120e))) (q (q (w 0x21da259c5b11b5e 0x123c03c85bba2f2 0x1cd45608895084a 0x116c36d882f105a) (w 0x242c4788945127a 0x453c5e584b30e2a 0xdca259c5b11b5e 0x85c49a840f1436)) (q (w 0x232c432837707ca 0xc5417f83290602 0x1a7c28986b9225e 0x266415f9175088e) (w 0xca64a58903072e 0xb548b0904912a1 0x26e44d2832905b6 0x1b1437486e70966)))) (q (q (q (w 0x28b48a78f1f0d7e 0x16c41e8867d1ad2 0x98c61242d985b2 0xf461f789608653) (w 0x409c43644b382c2 0x26662d88d24912b 0x3c00a90d51175 0x16c45f64a1b8026)) (q (w 0x26664cc82d89a0b 0x26648d787150b75 0x1e468289748b77 0x20bc3a7819d1a4b) (w 0x267c457821b1c82 0x2dbc0aa8907129e 0x50c83d89a8a093 0x3c140ce845b119e))) (q (q (w 0x10944ba8079158e 0x16c441485470ae6 0x3f4692819ea0cb 0x20b43a78ac120ca) (w 0x31d436d8341105e 0x395c45789390436 0x41244cf894f120e 0x34962d88df316de)) (q (w 0x142410c8d4110a9 0x31dc03c8cf5033a 0x34142a3893d084a 0x20bc3a788990b62) (w 0x2dbc36d882d1582 0x5542d88df318ea 0x1c5431d84b31172 0x44245f6893ca093))))) (q (q (q (q (w 0xb64491904901fa 0x1b6c417874f0b62 0x412638a88f10c76 0x18a43628d7d0df9) (w 0x251413f869d0daa 0x24f4563845b08aa 0x20a42a38573084a 0x3f541ba50658b62)) (q (w 0x1fdc45c827d0302 0x3f4093813b1fa2 0x2704560904920ca 0x31d436d8827105a) (w 0x23c44a188990c76 0x2dbc2dd8d250e2a 0x266416c85b11be6 0x1e47ed819c8b77))) (q (q (w 0xf840aa857312e2 0x5547ed911e9a4b 0x349441480fd07c2 0x222410d8903126a) (w 0x45e44dc8b6f1156 0x6dc3c14d259296 0x1de40fa8bf71702 0x1d143a587590fda)) (q (w 0x171c1f2814f0b52 0x1e431e821b1356 0x376467b475992e2 0x3cf2824c0790c7a) (w 0x30947af840f051a 0x1df44e08a5f1702 0x1f4c3e687cb0f6e 0x1c9c4d2845b158e)))) (q (q (q (w 0x50c0a4815320f6 0x1d6446590252092 0x6401e8363072e 0x86c17489ab08a2) (w 0x18f421283411296 0x240c4b880791336 0x1de43ad428d9112 0x16a43ac874b0466)) (q (w 0x240c4b8863d05d2 0x199c54a45a99336 0x16a4465900920f6 0x147422486fd0d7e) (w 0x151c2b9828d0d06 0xae45b788ab1052 0x22242d88df318ea 0xd044a591791372))) (q (q (w 0xb644cc85bb1a4a 0x8cc21785f4851b 0x25c43ac863d0b53 0x3f5480483748ccf) (w 0x1d1c4e086668eb3 0x2fb410d89032232 0x257c13e87591196 0xa3407e81270276)) (q (w 0x45e444489b91a4a 0x252c4558c7505d2 0x2dbc4cc85bb1336 0x9f616c85b11be6) (w 0x1a7c3598d9106bd 0xa362a391750a26 0x1d2c4d484251c21 0xd640cf8d97182e)))))) (q (q (q (q (q (w 0x18fc03c828d01fa 0x22344ba8c750436 0x37cc7bb894f120e 0xf0c373867d1e3e) (w 0x35a46d78ddb145a 0x14f477945bb8b62 0xd648b08c1718fe 0x16ec38a8c75051a)) (q (w 0x1b1433e8f1f1be6 0x35a451683c30dce 0x16ee2d882d904fa 0x2694212862b1c21) (w 0x365c60b86050e96 0xa3407e83592232 0x25c463a821b00f2 0x240c4a588ab1112))) (q (q (w 0xf0c6ed8daf0b76 0x28b478f86c50dce 0x37cc13e867d1ad2 0x9f616c8b6f0b62) (w 0x3092146cbff212d 0x1fb452f854d1732 0x1c2475842d988b6 0x199e0aa918c8b77)) (q (w 0x2a847e58e5f057d 0x196433e86c50dd2 0xce472f8bfe8eb3 0xe5c0858bf28eb7) (w 0x26662de8701115e 0x42c882918717e5 0x1b9c6428223115e 0x20bc3d18eb11332)))) (q (q (q (w 0x26cc20385b10db6 0x30ba4ccd179111a 0x45ea54ad0db21ba 0x266449c8f631f7e) (w 0x22342d8828d05d2 0x1b9c8774999a2f2 0x24841e18a3f1b72 0xa3419c8a951332)) (q (w 0x339c88349998b62 0x267c4ba89a91543 0x3f7c35d862b0c9a 0x1394289869f0d32) (w 0x1c6442287891332 0xba419c84070dde 0x17c238cc5b1051a 0x1e2607e8547084a))) (q (q (w 0x1c0433a839706a2 0x21162d886e70dfa 0x5450d83c90279 0x45e42d89177001e) (w 0x1a0c28e86b89333 0xce47ef88451332 0x1bf43529162908b 0x2662352c5b10dce)) (q (w 0x441c43d49999a0a 0x354c2454b999106 0x3ac4080810b07d2 0x151c2128ce31732) (w 0xd3c07e8237046a 0x36e4331839706a2 0x1a944cc8683044a 0x2114348869d0616))))) (q (q (q (q (w 0x1e8c39a89c114be 0x1b6c4178827104a 0xba48bc83390966 0x38a2245c5b1051a) (w 0x3fbc45a48458432 0xe5c4f649998966 0xff48ab90d51146 0x20bc44088c30e6a)) (q (w 0x266425986db0916 0x122e2d8828d22f2 0x266644b8f9f2215 0x441445b89a321a9) (w 0x20bc39a89990216 0x45e420388750db6 0x435c45449998b62 0x9c452b86630316))) (q (q (w 0x3d8c6228fe12002 0x242252bc2b30672 0xa3452b848b1332 0x122e2a591790b62) (w 0x18ac1599143227d 0x122c2d8854b17da 0x9f438c85b1051a 0x12cc473913e8917)) (q (w 0x4c50d8fdf0842 0xc3c093813b1f6e 0x2e9c35f86e70d06 0x28fc6dc8a3d19e2) (w 0xa3419c848b0786 0x122e13e87190b62 0x34c45e8dab1189 0xf64384825b0626)))) (q (q (q (w 0x1e8c52f8eb106d6 0x2254417882502aa 0x3f7c8bc84b30db6 0x144c35d864d0c56) (w 0x16c4146869f0672 0x2cc481388b6912b 0x24bc36d88250fda 0x295c44a8875124e)) (q (w 0x193431587190a96 0x1a7c7ef85130d76 0x45e419c85b1051a 0x122e13e848b1c72) (w 0x211238cc5c72335 0xd4443287970e9a 0x22ac189810b0192 0x46048a383fd072e))) (q (q (w 0x116c12d87191196 0x22560aa828d1d1a 0x11e47a9800b1235 0x269432682750c46) (w 0x266c19c854b112a 0x25c448e828d0566 0x25442e18fac9237 0x2694352845b1b4a)) (q (w 0x246c348869d0616 0x24d40aa833912e2 0x152c2d8828d14ae 0x1a964dc91791112) (w 0x37b48aa89b11155 0x247444486a50ae6 0x16c41468a57126a 0x1a964dc854b22f2))))))) (q (q (q (q (q (q (w 0x246c4ccc6a70bc9 0x26c44658bed204a 0x1b9c2de86fd1156 0x1a94315822512a2) (w 0x24d444483391372 0x45e42d8828d14ae 0x2692352c91d0a96 0x25c44dc864d112a)) (q (w 0x144c34f8fdf0d76 0x295c48e89350d4a 0x22244cd83390a96 0x38e42d8828d22f2) (w 0x177a245c27d0916 0x1d478246a58a3a 0x427c22d89a8912b 0x246e78288af0a9a))) (q (q (w 0x172c4679105029e 0x1fb4417874f0b86 0x21a250dc6db104a 0x7046f288cf112a) (w 0x286c2ca838907a6 0x1b9c37e87010d0a 0x1d3c490894f0b62 0x26a244ac6db105e)) (q (w 0x1ae43268691220e 0x1ba47e58a1b844a 0x3214341851d0dfa 0x1b6c4128a5f112a) (w 0x16c44cf8975185e 0x22562d88bed235e 0x72400681271dbd 0x5543c48ec48393)))) (q (q (q (w 0x1e2636d88271382 0x3f41ac8feb033d 0x30ac13884510a8e 0x1c0433a87891272) (w 0x16c425886e70dfa 0x1b6c417874f0646 0x286a52bc99f185e 0x295c64286830a3a)) (q (w 0x86c36d882514be 0x30bc4578c13111a 0x2dbc4cf894f12ea 0x16c46f98c750646) (w 0x223407e897e9437 0x42c46ed8543119e 0x894642894f152a 0x286c2b985230cc6))) (q (q (w 0x16c46f98c750646 0x2b7444c4895912a 0xd4445c810b0b96 0x1b6c41787350966) (w 0x239e36a88e692ff 0x22644a28455154e 0x53c8cb8b310a9a 0xe5c2e185cb1172)) (q (w 0x251250dc6e70e02 0x7047fb88b91662 0xe2415f83d304e2 0x25fc4918a1b0b2a) (w 0x1bf43808685072e 0x1fb42d8854b0dce 0x18e448586db104a 0x25124bfc943127a))))) (q (q (q (q (w 0x1ae43268691220e 0x1bf43748fcb044a 0x25fc63f86830a3a 0x21dc36d882514be) (w 0x16c449e863922f2 0x25fe2d88bed1286 0x18402789e112b9 0xd643fb82a300a6)) (q (w 0x11442a380fd024e 0x12cc4918c2b04e2 0x24f431c814f041a 0x3ecc3fb43599286) (w 0x1e244918c2b1faa 0x172c2ca81c51e86 0x1c0433a83591172 0x226425886e70dfa))) (q (q (w 0x37cc63a832316de 0x250c49e86390b62 0x1a44550894486b3 0x147411286b90c9a) (w 0x18e41ac8c7f0d06 0x250c609893d10ee 0x25fc6f98c750646 0x225438a8bed0b62)) (q (w 0x462c48d43598b62 0x170c2e888cf029e 0x20943a787ed1ff2 0x30bc49086db105e) (w 0x22342d8894f12ea 0x162c5fb4789a2f2 0x207c40d87851c42 0x10bc21486991032)))) (q (q (q (w 0x1fb452f85f10c22 0x1b6c41388251382 0x25d444689a908b6 0x18ac326899f1366) (w 0x1a7c35c86bb0cea 0x139463a82e90646 0x1e246098df30a26 0x1e262d88bed0b62)) (q (w 0x207e2d88dcd166d 0x2cc44918a531289 0x140427d88b90966 0x1b6c41287ed0ba2) (w 0x16c48bc88771ff2 0x250c49e86390f12 0x6e40da8f16912b 0x7d42178429008a))) (q (q (w 0x270438485f103f2 0x1fbc3f88da50ec2 0x2cc40a7820d0fea 0x2252022c45b0b8e) (w 0x2fb41ac87890e2a 0x1a944a843598b62 0x15dc896883f0baa 0x1eac0f046a58b62)) (q (w 0x26f48c680fd0a8e 0x12c437385931156 0x175410a814f2316 0x1a9444485b11196) (w 0x445449a41e18a96 0xc2c6d2814302aa 0x2694351845b061e 0x1af4348862b0c9a)))))) (q (q (q (q (q (w 0x1bf43748fcb0d72 0x78481286830a3a 0x22244b885b10b86 0x24d20f0c54b0d4a) (w 0x116c75989a511ce 0x3c144e3874508aa 0x2a9c6f2886500ea 0xf940a7918b1156)) (q (w 0xf4a185c2150b8e 0x1bf438083890d0a 0xf4e2d886e70b2a 0x29e48d3864d0d45) (w 0x1bf479886e9057e 0x2544341851d1b72 0x25421e9c5b107a6 0x232c1e98add1dde))) (q (q (w 0x16c448e81e10616 0x22244dc89711296 0x1120f0c54b0d4a 0x269422d8da50d26) (w 0x22ac4d5862b0c9a 0x116c6d2430b829e 0x1a744d2862f07a7 0x19d418586bb0d22)) (q (w 0x1b9c41f86fd0bb6 0x266c46585d5029e 0x1a9444489b912e2 0x31d41918b6f0a96) (w 0x122c1ac81e11be6 0xc2e2e1827d0b62 0x36940aa905b1269 0x193434889a508b6)))) (q (q (q (w 0x8946dc86b90c56 0xc2c81286830a3a 0x1a9444489710b86 0x37cc63a83230a96) (w 0x16c4245835903c2 0x7242ca430b84fa 0x26920e4c9510dce 0x18ac326869107a6)) (q (w 0x1a0c28e82250d72 0x232c2e3814f0392 0xc8c15c8b6f12e2 0x7262d88df318ea) (w 0x1d449a815515e1 0x14a435688651fd2 0x3cb44d243d38a12 0x26922edc45508b6))) (q (q (w 0x176c1e9862f2286 0x25c42a585e50d5a 0x26646f98c750572 0x16c437386fd0e02) (w 0xf4e5b788ab0436 0x7241e98fad12a1 0x1a9444481e10616 0x266c2d8854b1372)) (q (w 0x122c13e83591296 0x27120e4c5b117da 0x269422d87f1155a 0xba419186bb0c9a) (w 0x8548c588ab154e 0x232c8bc8889029e 0xa2c2e185d10a02 0x144c4a5899b0b62))))) (q (q (q (q (w 0x16c47fc891d12e2 0x9f424583590392 0x174402288ca83c3 0x222445584e51356) (w 0x11632689a50c56 0x271c3a287071b65 0x1147fc430b833a 0x1aec35c86751372)) (q (w 0x304c63a83230d3e 0x25c40f08b6f1be6 0x9f41ac899b0b62 0x2fb40e485130916) (w 0x1d648d540458b62 0x16c402281c99ad2 0x55488d404584fa 0x9f6131845b03c3))) (q (q (w 0x4f21acc5771de5 0x2c8c75843d381e6 0x102440883288917 0x441c383854c8813) (w 0x1fcc3cf880d08b6 0x8c486f45db8f42 0x20341b746a58436 0x1e2613183290eb3)) (q (w 0x3a823d5c6a30d71 0x16c432a8d690d7e 0x20fe8ba85408fdf 0x17ec02248958b62) (w 0x204439a8b86808b 0x24a44bd89110652 0x1afc36886cd2166 0x14ac47b898112f2)))) (q (q (q (w 0x320c8bf48e7808a 0x8c44ec8353069e 0x312c488491b8a56 0x12cc45f891b12bb) (w 0x20bc39a87a311ee 0x26044c286390db6 0x114295896512f2 0x266607e819a92ff)) (q (w 0x25fc4decb3f1251 0x22fa4bfc0450a56 0x14ac47b84b31236 0x1b6c41787350f46) (w 0x271638a89849237 0x26044bf89e1927e 0x22fa4bfc0450a56 0x24fc2598a1b9fde))) (q (q (w 0x14ac02289850e2a 0x14747454a538c72 0x1c5459f893e94af 0x1145298929130a) (w 0x25944c0897f0a56 0x25fe295804512f2 0x9f4529cb4712f5 0x114295863d10fa)) (q (w 0x1b644bc88e71ae2 0x239e022852b11ee 0x24fc47b840914a5 0x39fa204c0450a56) (w 0x332442d8397043a 0x35c445f8a1f1b16 0xdbc2c1843711a2 0x2044406887d0f6e)))))))) (q (q (q (q (q (q (q (w 0x18f4194826304fa 0x102448883e111ee 0x1144bc88e7127e 0x274c0ce44098a56) (w 0x37cc63a443782aa 0x1a6c34e915d0f6f 0x26142048a5291cf 0x114295897f12ca)) (q (w 0x14ac02289bd0813 0x2a562e38f5a943f 0x2a864e38e6f15e1 0x3f46f280a703fd) (w 0x103410f914b10b6 0x5ec0c087e31542 0x22fc7ea8c430286 0x116c403825b152a))) (q (q (w 0x261411886d10c7a 0x227c8b38aa70566 0x24fc47b80790d4a 0x24a46b3887d143e) (w 0x1144bc89650812 0x1ac2206c97f0a56 0x2614206897b0c92 0x1e435286d10db2)) (q (w 0x21f450f893f11ee 0x25fc20489291ace 0x14ac022897912ca 0x2f7c0a1830a881b) (w 0x25ec09f845b153a 0x261444f821b168e 0x24fc206891118b2 0x1b4443e8079143e)))) (q (q (q (w 0x18f420489291ace 0x1144bc896511ee 0x3c7209fc97f0a56 0x198419c8e510d7e) (w 0x24fc2ed8e4c8617 0x25e4746825b0616 0x14ac76789290696 0x5544c28a53008a)) (q (w 0x3b3c81b892910fa 0x24fa185c52b008a 0x5542ed8e391c9a 0x40dc494887d130a) (w 0x14ac328897b1d9e 0x25e41858911008a 0x25fc09f852b008a 0x4fe295804512ca))) (q (q (w 0x260213ec63704f9 0x297c30a430b9952 0x116c31f8e31104a 0x14ac47b896504c6) (w 0x2f647514409808a 0x25ec20489bc881b 0x1144c0813f081a 0x1144c089e10a56)) (q (w 0x45448ae44098a56 0x4fc33e8da721f2 0x176e20480450a56 0x82403c8a95117d) (w 0xe2436e858310fa 0xafc22d8ea721fa 0x1414280897b153a 0x1acc16a869b060a))))) (q (q (q (q (w 0x45744c285130d7a 0x19546d390f90b72 0x23dc09f89650cfa 0x14ac2ed893f0812) (w 0x45347454209808a 0x89435e851322ba 0x102633e86590672 0x114104813f0a56)) (q (w 0xc2c022852b13c2 0x4fe022852b027e 0x88c2d685111d15 0x19d444f86bd0792) (w 0xaf4853806b062a 0x101c47b813f12fa 0x1b7a035c0450a56 0x246c4c24209a166))) (q (q (w 0x14ac47b89790c76 0x114295895d008a 0x25ec03589108617 0x2604327865f0412) (w 0x26144bc813f0616 0x14ac4de80450a56 0x45bc78d406b808a 0x4fc03582099632)) (q (w 0x1ae295804513c2 0x4fc0358b6b1301 0x2602035c52b008a 0x236a185c9c50e82) (w 0x1b6c4128a5f2332 0x18b433183390696 0x12cc49445ad92f2 0xf0c7e09183117e)))) (q (q (q (w 0x25e431685ad1222 0x1a443318dbb0a46 0x1c5449f83391fbe 0x11409f806b130a) (w 0x3c6444f45ad8a56 0x24a46bc88bf1362 0x24448ae8bff1fc6 0x25ec47390c30d3a)) (q (w 0x8941d0887d0b5a 0xce43318dbb1fbe 0x1b644c28715127e 0x4fc29580450a96) (w 0x281c4c045ad80d6 0x4fc022852b0b5a 0xc2c49f45ad80d6 0x4fc03585ad0812))) (q (q (w 0x3572022c52b008a 0x4302035c0e705c2 0x19f46b48a2d0d8a 0xc2e0668d5c827f) (w 0x57a204cc912099 0x38820accbf702b2 0x1b462f415f80da 0x176e87486ba8b5b)) (q (w 0x193e33591071341 0x30943c282f51aa9 0x1ca217ac64f220e 0x1532327c10f0202) (w 0x183e3f687370c1e 0x19464d4863312e9 0x1ac648b8633121d 0xe6a46dc45b15ad)))))) (q (q (q (q (q (w 0x14c24f439b95ce 0x28bc44648e78952 0x257626388129237 0x40e24bfc13b1061) (w 0x2e6c0d789a18242 0x287e0378cf8940f 0x6720e4c5b10391 0x1eda550c14f041a)) (q (w 0x542104aad8572 0x18f42158d1895af 0x4ec5ed4add8462 0x3c00a87c69647) (w 0x50c73847c78026 0x2e1e2af8554966f 0x3e4c38a8b3f128d 0x2e9e5ee86b89733))) (q (q (w 0x26aa5eccee50db5 0x338a5cccecd1732 0x1a6c6014c138856 0x16942da87c69807) (w 0x262c5cc89b28f8f 0x292c4d149319262 0x18445308cc29733 0x19ae33586310462)) (q (w 0x12b428d86a303cd 0x97469f41e78566 0x267446b897294c3 0x17c1424c439306) (w 0x1bda622c6210c3e 0x4642cf83510f26 0xecc66c4793875a 0x2d6c5c58bf918bf)))) (q (q (q (w 0xc1e1838ba098eb 0x3b125d0c5a50bc5 0x1c544c94c91829a 0x24d48488e4c9987) (w 0x33c6022897699cf 0x278267cc0451281 0x1b9c2d287010792 0x34966b48c3293c3)) (q (w 0x157c2de8cc319f1 0x2e8437389e1008a 0x18e46b489868b7b 0x1c044b3839717e6) (w 0x21fc48985730216 0x169437389771142 0x278602285bd1742 0x28fc67c80451985))) (q (q (w 0x27862d286e713c2 0x1d4661cde510b5 0x28fc488810b17b2 0x34944b289c5127e) (w 0x271410c8cc2938b 0x159c2af887d113e 0x169437385bd13c2 0x15ac67845bd9742)) (q (w 0x16f65d085bd0aee 0x212a4e2c21917b1 0x21524f0c21f042a 0x330e4f088b90426) (w 0x360202fc05f06fd 0xf1c3824d25878e 0x34fe31f8bd8878f 0x15526aac52b1225))))) (q (q (q (q (w 0x17347fc4d7188ce 0x360621585f09af3 0x35c26c5c4fd0d71 0x17a26b8c5cd0ace) (w 0x1b5c6b84d918ace 0x384652c8c509be7 0x1c12710c5cf0bc9 0x38a64e08d7d9afa)) (q (w 0x7940f180330171 0x213c54b88f483cb 0x2f2a72fcbd91c9b 0x17346af440d881a) (w 0x1cc6984d5f8ace 0x107c6748f829a63 0x4c00a800f1f76 0x159c5be4e6f8ace))) (q (q (w 0x263c31d89869ce3 0x1b5c6c24e7f91f2 0x33bc2958e8a9b0b 0x50404d81b09d47) (w 0x3b9636985549dbf 0x5b476f8b91001d 0x16d42b58d6d02ee 0x11ea6b6c5a50b72)) (q (w 0x2c6a76fc4f30026 0x29f4131882f07de 0x1f547dd8fb71c62 0x424c86c800f190a) (w 0x29f60a185a50b6a 0x17247798a571e55 0x44aa52bc56b0bc6 0x226c26984cf182e)))) (q (q (q (w 0x46411388931fb2 0xe5c1e48351069e 0xebc2158cce89a7 0x43643ea8ee90cfa) (w 0x2b042698705035a 0x1b6c417882d0e6a 0x44d2269c5091de6 0x15c483b84d3081a)) (q (w 0x178c2e48ef31e56 0x3ec2206ca570ad6 0x172420684d38a3a 0x35b479585e31de6) (w 0x3ec428f8b1b8ad6 0x178c2e48ef31e56 0x2c2c2064c178ad6 0x103629b856b182e))) (q (q (w 0x3cbc2aa86d314f9 0x3c0c00980150842 0x16d42b585150bb2 0xe744ed4a7d8b4a) (w 0xda41a8826102ae 0x8bc118822906ce 0x20bc7a087a30e6a 0x18fc08c83ef0db6)) (q (w 0x3edc7ec8c851176 0x4c00a800f0faa 0x173484987c721b2 0x15ac59f85e7171e) (w 0x16942dc85b50ae2 0x2cfc53e8b1a93b7 0x29f620685370ae2 0x179c4ed85cd20cd))))))) (q (q (q (q (q (q (w 0x10362b5840d14fa 0x45742e68e051635 0x276e206856b0b62 0x295a53ec41f1de9) (w 0x103620689db22f2 0x43824edc5cd1c09 0x10347b98c4b0786 0x11ec5e88014881b)) (q (w 0xa7472e81410342 0x38e42b591791152 0x2a1418382b90566 0x1034190841b061e) (w 0xa7628e8f2a8343 0x31520d0c1a10b6a 0xda43f1879d0232 0x208400b88331052))) (q (q (w 0x6ac6c9814302da 0x38e42b58b3f0342 0xf6420e8397150a 0x68620683210836) (w 0xc1c0d08eb51d91 0x686206856b0642 0xbda419c5c91741 0x2e4420681a117fe)) (q (w 0xfbc1b341a18ad6 0x98c45d8fb12312 0x1f542e78c4b199e 0x3e8c7cb8e6f1fb2) (w 0x107c6428fa50742 0x540098fb719d2 0x6845be8d5f001e 0x68659f856b1066)))) (q (q (q (w 0x22ec206c5cf1b85 0x20840d088311c2e 0x173c0c44a57967e 0x1b6c3158f80950b) (w 0x159c52b89cf104a 0x1554542855a94af 0x12d452b89510d9e 0x68459f841f102e)) (q (w 0x295e2b3883319d2 0x1284253865708a5 0x36fc2e685b11df2 0x33a452b8eaf0026) (w 0x156a52bc5671066 0x2e8637e8b1b8d7e 0x540078e7114ad 0x61c0bf841e94af))) (q (q (w 0x27b61d689ec982f 0x15026b6c3fb1419 0x36fe86c91750b5e 0x418a702c3ab21fd) (w 0x2f245814e5d8c9a 0x4e46d84e71849e 0x3abe36185549b63 0x205a75ac4210aa9)) (q (w 0x14ac4944f058e2a 0x16f278ec92b1e2f 0x39e45df4f2d8b96 0x1dc3bb82989cf3) (w 0xd1c66c4777863a 0x3cf679f841b1e63 0xbd27a1c78f1135 0x270452f8d470b16))))) (q (q (q (q (w 0x2bc43a3874509d2 0x18bc30689c7033a 0xed420b42f588b6 0x43cc3488d1489d3) (w 0x200488382991982 0x1e5452f87790f9e 0x42c1d683570f1e 0x116c31e80790462)) (q (w 0x162c5bd89108b17 0x25ec43e8979113e 0x359c59f8983168e 0x14c4255458b956e) (w 0x10a439486931a2b 0x2aa42d48533220e 0x1dd43b989c114be 0x14cc1cc44298c7a))) (q (q (w 0x201439a889b0733 0x18f45b290f3085e 0x97c132823108b6 0xe625b2c079100e) (w 0x297c4e08f430b52 0x1ae434891071012 0x216c2948b650cea 0x10a414c8315063a)) (q (w 0x8c4403826504be 0x99631e807912fa 0x6040bd837d0fc5 0xd041bb837b1faa) (w 0x2b6c2948d408733 0x216c54f8acf03ba 0x2cb414a831d044e 0x96c6b3887d00f2)))) (q (q (q (w 0x20443be86d10732 0x1b441cc825b184a 0x3f43fe43998c7a 0x10a60ce819f0286) (w 0x297c16c8707220d 0x227c10d84290e8a 0x99448883410732 0x162c49f8a95117e)) (q (w 0x1e45a3897b08b6 0x359c43e89790da2 0x3b3c47b4265930a 0x133c789426584ca) (w 0x27bc88f42d9895a 0x2b6482143998216 0x162e02289128853 0xca22d4c6551cc9))) (q (q (w 0x19f46cb47079a3e 0x27be8ba84509013 0x7a254ac7150fed 0x361c2ad4b658b66) (w 0x159436b81792202 0x13ac22c84889a3f 0x1a2634486089b0f 0x82a732c6350db5)) (q (w 0x13cc23d4f1389fe 0x3d4e0898adc9e87 0x3d6e3c7910f0f29 0x178a7afc5b30a91) (w 0x168c2f14f6389a2 0x3bc27c9c5c91eef 0x16cc6d84ef1843e 0x14ec2cb8d7c9b63)))))) (q (q (q (q (q (w 0x5cc52e4f97872e 0x158c2a24a5d8ad6 0x3e9603c877a9f3f 0x3eb620b8a490839) (w 0x15027dfc55f0a81 0x15e42a04fc18b66 0x3d7e2bb8f5e9fbf 0x386a068c5d101a1)) (q (w 0x172470d4fe38b9a 0x3fae02289b69fd3 0x15127fbc2770545 0x4bc40e50018262) (w 0x5d440e5039823e 0x4ac0d3504382d6 0x21403d881ca093 0x1fc045881ca09b))) (q (q (w 0x38346cc8544a0b7 0x145428f8c849b33 0x41964e08b50a0c7 0x24844c290bf1911) (w 0x392c2ba8984a0ef 0x2bec14c50919372 0x425e2398c0295f7 0x1cc254852710d1)) (q (w 0xb7c27b509f80c2 0x25d227bc2b305a6 0x3c5437150b184fa 0x9f44ff46e39352) (w 0x42ce32a8abe93ff 0x264c49c89ff1e29 0x241c5188a371686 0x28a413e8f1493ff)))) (q (q (q (w 0x42442ba89fe9e2b 0x26144dc9077111a 0x15d46cc8ea093ff 0x41de4838f1508fe) (w 0x26a41318a0f0529 0x3f401c82570c86 0x3c5475090770c56 0x241c03c834b044e)) (q (w 0x22348788575214a 0x283e131836a8c87 0x13da83bc03d22a5 0x190c4dc50918caa) (w 0x94416990448c87 0x2ce42c28d990262 0xd2c12b857d0696 0x4c401e8544a08b))) (q (q (w 0x41162be9045214b 0x95c2be8b9d2121 0x156212bc34b04a2 0x116c88d45d38ba6) (w 0x41dc12b4b9d84c6 0x42462be85b104af 0x7ea12bc57d04ad 0x168c64285d10a26)) (q (w 0x256446782570b5e 0xe941a7878f139e 0x253c11390911376 0x383c49c4257a08a) (w 0x273c1b986e2a17f 0xd3c467878f1852 0x264c51483a51aee 0xd9484882571376))))) (q (q (q (q (w 0x15f4822894f217e 0x26e411389070c86 0x6bc4d081aa84af 0x2f12321d0a520de) (w 0x1b8e15982b505b6 0x411a4d0c735069d 0x15d47254bc5866e 0x5f40c188169853)) (q (w 0x95c61489b8a08b 0xafa12bc98513fe 0x2c424ffcf8d068e 0x2c460858353029a) (w 0x33f2848cc6306a5 0xdcc4d44cfd80f2 0x1b4c2398838a14b 0x16bc2d1800e9073))) (q (q (w 0x1e45ec5077a0ee 0x3f22860c975217f 0x16bc71150d58d1e 0x435c7c98c84a1af) (w 0x43e64c290df9722 0x32c287fcc37129d 0x43e2880c06702a2 0x6aa87cc9850abe)) (q (w 0x17ac4ad4a07940e 0x3e607c8816a20f 0x20ba5bac10b16e9 0x235c4ba8e311342) (w 0x241c1298251005e 0xe5c16d8fe114ee 0x25a129c921044e 0x1b542f5802f177e)))) (q (q (q (w 0x44dc67f8e5711ae 0x1b6c63789750c56 0x1d344138fcd1c62 0x89c5ba87971496) (w 0xd940c780451376 0x53c63749a1920e 0xb4c3a784190336 0x1e47188251105e)) (q (w 0x7a44ba80fd0072 0x268445785b31bda 0x24841b289071d02 0x2dec4c982531f8e) (w 0x94e87c8257130a 0x436a4d0c15512c1 0xf644d08c2f1d0e 0x95c51d8817147a))) (q (q (w 0x94c49c90f91326 0x26861228247130a 0xc3c4b0862b1449 0xc8420d815507b2) (w 0x91c11f89a115b2 0x264c02282531272 0x41da4d0c25721f2 0x3a0619c90c30ae6)) (q (w 0x3a0412c82df1f91 0x18ac61790db0672 0x2c9c29480b89d03 0xe3415f869d0d76) (w 0x29ec07e81e903c6 0x22bc2d9841907b2 0x1aea743c397075a 0xfc34e8fc79d3a))))))))) (q (q (q (q (q (q (q (q (w 0x43c4578f0b076a 0x3f2612d810b0202 0x66c7a7806f22d5 0xf6417884191f92) (w 0x273c3a68eb106d6 0x3a1c1a7878f0f2e 0x25d432886330bd6 0x18ac0aa80451376)) (q (w 0x2fe458888ce9d0f 0xce47438ded115e 0x90c124828b044e 0x1532740c9211d02) (w 0x3d3c0258cb103e2 0xe7c1f98d531e16 0xbc4080810f0756 0x3ac41b58353069e))) (q (q (w 0x20943d187350fda 0x248474086db105e 0x89c4d9828b1342 0x101c4c280451376) (w 0x24e487c899302aa 0x29820f8c25704a6 0x3814080810f073e 0x1cd41b58353069e)) (q (w 0xbc6fa41018f46 0x395c22088d71f56 0x20bc71886db12ea 0x24848c889a90202) (w 0x1144dd82271366 0x151a080c90702aa 0x321469a83f38b46 0x3e0c33f846908e2)))) (q (q (q (w 0x17ac2b984410c06 0x44dc31f8e5712ea 0x268648386db0c56 0x233c64285cb0bcd) (w 0x427c7c18aa108d2 0x37b42b98523115e 0x11043018df58cfe 0x18fc72b89750bd6)) (q (w 0x1d3c483862b226e 0x3a0608089a1105e 0x463a743c5731a79 0x37d47d54f4f82aa) (w 0x195c2208f4f1352 0x15cc7c14df59326 0x267c1138bb108e2 0x2ec61138bb09f93))) (q (q (w 0x92e1258e87102d 0x954017857316d1 0x192c7e48bb10496 0x3a046fa899f1382) (w 0x2684417874f104e 0x92e48389930202 0x241c1258f4f1351 0x3232125c9931d02)) (q (w 0x211445783c10b66 0x1345f84bb192ea 0x21a45f58c1d15d6 0x2bae0c78c1d1762) (w 0x10943008ebf19e9 0x14a42ed4bb18c82 0x19fc320886907e6 0xf045b243f39f56))))) (q (q (q (q (w 0x36c42280b9115e 0x2ec47d5867f07e6 0x3f4575824d049e 0x221c88489a9062a) (w 0x89c125897504fa 0x1df43a7890702aa 0x26844168ac1105e 0x7c44c98e810202)) (q (w 0x43e44c282531272 0x11047d5410184ae 0xa2c89b863f12ea 0x92e31f888683e3) (w 0x7c648381f11cad 0x264c022810121fd 0x246a080c25721f2 0x40411380fd06ae))) (q (q (w 0x235c040881684a7 0x31da1f9c8d311c2 0x11461b45db85ba 0x268612b90f91326) (w 0x281a575c0391d91 0x384c4f14a079502 0xeb41a7878f139e 0x24842a185b3115e)) (q (w 0x364c14d818d1a1e 0x26ec1138ed91d76 0x190c4678993008a 0x15dc5758a0706ca) (w 0x90c19c88a896cb 0x1b8a454c57715d6 0x2d940d546e385a6 0x22a412c4b658aee)))) (q (q (q (w 0x205c03f805b0266 0xd943718b650242 0x15dc3218aeb140e 0x26844a790f9130a) (w 0x336212cc101111a 0xc94185464396be 0x168c04d8c8520c6 0x27f412a88d30b5e)) (q (w 0x2b641e0802f102e 0x2f0c76c8d9305b6 0x15dc12c89211236 0x22344d0894f130a) (w 0xd94202430b8202 0x6ac209906f1502 0x22a61f989748dc7 0xad416982db0dc5))) (q (q (w 0xd2c2bb82510566 0x1b8c0178ed88dc7 0x7c463182528dc7 0x94445782df075a) (w 0xd2c3718039025a 0x26844a782590616 0x1144dd8101111a 0x261412b90f91326)) (q (w 0x7c639a83508203 0x241c36d863f1151 0x94c72b86da84a7 0x22bc1d689df04a7) (w 0x63c07e891b025a 0x95e4c280451376 0x261444d83f3133d 0x2c5c0d44259920e)))))) (q (q (q (q (q (w 0x124a0d4c061051e 0x2614483863f1dda 0xc2e2618438851f 0xeb42d084c70ded) (w 0xc2c24784571a2a 0x1ca43e181a9051e 0x226c641822f020a 0xeb44d9834f06a2)) (q (w 0x18fc41a80451376 0x2a040d541a9920e 0x6a408e88ae851f 0x20b43d187351582) (w 0x18fc36d882f104e 0x15dc12b828f120e 0x1cd412c41a9930a 0x22bc1d68253105e))) (q (q (w 0x26ec0d489751bda 0x3e20d4c985008a 0x248473a81ab1b26 0x15dc08082570352) (w 0x437c4c940f9930a 0x3e64c2857701f2 0x35f20d4c2311a31 0x94e4e0866f072e)) (q (w 0x95e40490531f55 0xa9212cc5c90ab1 0x11b47c1428f8672 0x10e6221900087e7) (w 0x2992263c5ab0a85 0x16863188aa904c6 0x226c2d0842f1eb5 0x1b8e0968f5e8b43)))) (q (q (q (w 0x10d23e1c1270a85 0x3c403280790996 0x16b40cf81d90a76 0x1d3439887e90332) (w 0x173c7974065821a 0x26142fd89ba81e3 0x18dc397836e886b 0xdbe22d890504c6)) (q (w 0x2672265ca37126d 0x269c13188071b1a 0x24144b986e10d9a 0x1d5c3fc903b0102) (w 0x6ac5cd80610242 0x14dc2fd8583035e 0x46242c2899c8b5b 0x24141b7836912e6))) (q (q (w 0x233481b836f87de 0x16b44d3814302de 0x15c437089910d9a 0x14dc3ab84350b06) (w 0x22b409881210ff2 0x247a0b7c5fb025a 0x19741af88cd06de 0x107c6868d9902d2)) (q (w 0x364c0a188ad093a 0x15144d3811d1db2 0x1b0c366816f0b5a 0x1b844c889371816) (w 0x10d42b88a371642 0x5a62c185370bf6 0x1af20b7c68720f9 0x3a1b7c67f0cb2))))) (q (q (q (q (w 0x386221acce908ce 0x168c7d8449d888e 0x7ec2f185130b0b 0x16b62c190d71fea) (w 0x16b448885711aa9 0x1cbe32a8b208b5b 0x1012188c31101b1 0x1c1c8054757870e)) (q (w 0x242449082631e02 0x245c2b88913146e 0x1cbc48a8583173e 0x16b445a903711da) (w 0x1c1e18782be8b5b 0x4392454c4350ab5 0x5f475a49158a42 0x4f20bece8f0306))) (q (q (w 0xf4c68641838016 0x419c7118fb09343 0x134a4efc8331722 0x83468144d38a26) (w 0x17a42e484d2940f 0x83463c4a658bc6 0x2bae1f78c729503 0x39f258bcf0d15e9)) (q (w 0x24425b2c5690d9e 0x1b445a18b9f8a56 0x23b4487827d1212 0x16b443986610cbe) (w 0x16b65188913122e 0x244c3728575173d 0x1c1a2d6c5ad1462 0xe1c35e86bb05c6)))) (q (q (q (w 0x2ec62c58f9c8e0f 0x318e36b8185175d 0x29945c890d70b09 0x117c24745858abe) (w 0x1acc19386a294cb 0x2c4e589871c98e7 0x105263cc3b50831 0x9848904c839e62)) (q (w 0x2a6257fcaff02a2 0x31cc35e4ce99a02 0x185e22a861698e7 0xed2680c1850ab1) (w 0x2e2e5618b8b064e 0x1b343248ea1173d 0x16b2366c91d0b5a 0x244a2d6c91d1d82))) (q (q (w 0x43822d6c5ad0d9a 0x425a366c32717fe 0x19fc7d54b9f8da6 0x15726bed1751aab) (w 0xc426fac1850dae 0x19c39043118a0a 0x95c4764e1980de 0x1ac461d863f0cfa)) (q (w 0x29841b54e57921e 0x116479a4e7d8a5e 0x1a047d54e8188be 0x35466518d509d0f) (w 0x1aa1d8c3b11239 0x1572747c3250192 0x159c4ef437186e2 0x19045cf4ebb8b16))))))) (q (q (q (q (q (q (w 0x3afe17080ba973f 0x37ba760c1111531 0x5fc1bd4def88ee 0x19c2776c6d70692) (w 0x1c442d64671867a 0x3e72780cebb123e 0x4c46034ebb9d76 0x3c360988f66980f)) (q (w 0x60a165c2cb0bed 0x3d42ca41838022 0x16ac84240f58a82 0x9e4789847a8bef) (w 0x290e60683fb1486 0x3c4e01b84db089d 0x3cc60ba816b0fc5 0x3d3e1c382d522c9))) (q (q (w 0x80a7afc33101d1 0xd1c0df837f0726 0x3936726819a9ecf 0x3ec643f810b1141) (w 0x172c75b4fc99226 0x112405584e29feb 0x1b542388f8a8157 0x2134187837ea003)) (q (w 0x2f92426c6d504fe 0xe2c1c78c9701e6 0xd042f586d50d96 0x9fc6ca82bea017) (w 0x42ba829d00b0bd6 0x418e36a90530682 0x93430282e306c1 0x414c831909d0c0b)))) (q (q (q (w 0xd042f586d52016 0x111476e8bdaa017 0x3e444dd5053849e 0x41be3888992a0c7) (w 0x43dc38090310c05 0x1744268a9d0cfa 0x1b54800828312b6 0x1d562f587550682)) (q (w 0x1d5433e841f0c05 0x402c1a085eb20a6 0x213638889848eab 0x2532818c711102d) (w 0x400420f50778e2a 0x1814303803b1dba 0x402c1a085eb049a 0x1b54141900e8077))) (q (q (w 0x257a302c3410bd6 0x1fe46108edd8e22 0x402c3028817201f 0xd042f590530eaa) (w 0x174765837e8c0b 0xafc1a0861d08f2 0x1b542f58ced1b2a 0x3b743fc461d8d36)) (q (w 0x1d56141824f0202 0x3b2e3038b03083d 0x14dc33e8c210ea9 0x187431282831d96) (w 0x1b5430285eb2016 0xa0c7658cc50c06 0x402c2f5861d0c4a 0x3b2a30ec6d50c0a))))) (q (q (q (q (w 0x187c1418421049e 0x181480585eb0c42 0x15cc24f47558daa 0x110421086030d4e) (w 0x1d5430e9001088a 0x111680585eb0c0a 0x43dc30f900f21d1 0x93421084af0976)) (q (w 0x1b2c8058ecb049e 0x181636a85eb0682 0x187636a84771f15 0x107c225869b001d) (w 0x43a433e900e8d4f 0x181c301824f095e 0xec15f8a910d4e 0x1b54312861f04fe))) (q (q (w 0x1874302900b0682 0x1f42353c5eb088a 0x181c225800f1522 0x1b5401d8421049e) (w 0x1874302900b0682 0x111435384730bd6 0x3c22586888077 0x190401d4445849e)) (q (w 0x9341e683608077 0x3f8456c8ad48c0b 0x1a9e10a888e8d13 0x21f4365c52b10fd) (w 0x1f4629588f88eab 0x180a56ac24d1f35 0x14ac4c74ecba2ea 0x12d27c5c9811dbb)))) (q (q (q (w 0x1f527cdc1210262 0x25fa800c5a30b5e 0x1104743497f824e 0x108420f8e489d0f) (w 0x196e1e1865a9c93 0xf1a771c10b1dc5 0x329440443c78d1a 0xdaa346c67d1f56)) (q (w 0x1c6a652c36904da 0x19c03787650a5e 0x39cc23d855aa017 0x1e12471c8e30dae) (w 0x14ea3e2c7c50a5a 0x160c5dd4e739d82 0x168c2d789509777 0x403e0bc90429d83))) (q (q (w 0x25fa631c5cf18c5 0xefc8d0497f8266 0x414e2dc8de4a087 0x2852738c13b1ce1) (w 0x6146b64a158ae6 0x300e3208c029adb 0xfca7e0c5751f81 0x1b5c66d43f38ace)) (q (w 0x1a261fc868899b7 0x3d327ffcb3f1ffd 0x18e46ba4f4d8b72 0x397635f8e5c9aeb) (w 0x236a0bec6d302f9 0x3d3c38348db8c6e 0x3bde0ba8ef68e0f 0x43da2e2c6930b89)))))) (q (q (q (q (q (w 0x136416c50858d7e 0x95e33e825685b3 0x6a267ec63719f9 0xc7466b41a98c62) (w 0x2e7631b8b9c99af 0x282726c18f1c99 0x63c72f40a1841e 0x38c18180d89cbf)) (q (w 0x18cc4d3430381d6 0x18b44ce509792e6 0x18cc497509d934e 0x44c48f509f924e) (w 0x3e4487f491f9116 0x222c388888ca15f 0x436e3888936a187 0x2aaa7f2cfe11fc9))) (q (q (w 0x10f46aa4aab8dd6 0x188417f8c44a1bf 0x163472746b78d6e 0x18d44d34c459f46) (w 0xa3e123828ea1c3 0x26a2872c5a70bc9 0x12b42e050f78e22 0x267431d8904a1f3)) (q (w 0x29ce5398abca1ff 0x141a885c7171279 0x18fc49e510f8a26 0x18fc482511591e2) (w 0x1c4484b511992e6 0xce489a511b8ca2 0x3bfc21e8e6ea257 0x44b630683f3173e)))) (q (q (q (w 0x20821eac2b307a9 0x267a6c2c4211b0a 0x44de4d489071552 0x261c8a1c52b12f1) (w 0x6740a88ff0a28f 0x3fc4571514b833e 0x452c03780670e52 0x16e41e781e880cf)) (q (w 0x452e7f0837695c7 0x3600680110139 0xa4a602cc05127d 0xe0c1b44c9d993a) (w 0x45365eb8bb88707 0x147c86c514f8cfa 0x6c68c51518a2a 0xd3c14a8f5b003e))) (q (q (w 0x6e1188263004a 0x28cc8a9c52b12c9 0x160c36c8e4b1912 0x125435b5155921e) (w 0x1b4c30f824f048e 0x19047d58d970bd6 0x1b4088819a892b 0x173c7b18b8e80db)) (q (w 0x6bc02980f08d6f 0x3c60b98a5d0ad6 0x2c2a699c5291a65 0x26d44d24f638b72) (w 0x14ac4c48f630ad2 0x26d41118944936b 0x3eec2e69052936b 0x26d62958989136a))))) (q (q (q (q (w 0x26244da85c920a5 0x157c7b149b58a56 0x26224dac9b512f6 0x26d64da9157808a) (w 0x17a4779851d1f75 0x15a48aec8330b72 0x173461c5161a2ae 0x155428c847a9873)) (q (w 0x1afc25685df1c66 0xf2438a89448a33 0x455a719c9a9149e 0x3fe47dd515da2ba) (w 0x2a948b1c5b90a3a 0x94c3a35165a2ae 0x265489f910d0856 0x14d448b8d690226))) (q (q (w 0x17944b591630dce 0x157c4bd856b1106 0x26948ae91570ace 0x16e44da886122c2) (w 0x32c4516913e922f 0x2cfc1e4892f029a 0x23141098917128a 0x1d42dc85e522ca)) (q (w 0x159c2b5888312d6 0x45844d2915d22ae 0x3eea430c9b510c2 0x21842e685c91c66) (w 0x21868ab9161134a 0x22b207cc0f91119 0x1144824917808a 0x38ce2958990936b)))) (q (q (q (w 0x15dc2b5915d9306 0x3dde2e58f76a2c3 0x1e5a8b1cb6d134d 0x13442f34d299a52) (w 0x386453244d18bc6 0x14bc6c387d91532 0x30a48ae4a658a5a 0x39664828e59120a)) (q (w 0x3d5a8b2c07510cd 0x86c4564f578c7a 0x45b62d985e2a2d7 0x17528b7c5af1d6d) (w 0x7ec2f4858d21f2 0x28c471950f98b06 0x45ba0b4c1691306 0x2dac4b94e338b46))) (q (q (w 0x127c26b8d3aa2df 0x1f163e28464a2ef 0x222c13e8a311321 0x10a0b4ce5902d2) (w 0x1e745258857021e 0x10e3cf880d0ef2 0x5a48b74e5986d6 0x15d48ae4169a2c6)) (q (w 0x5a60b491638ad2 0x32d2265d1630996 0x29d45b44cb58a52 0x378e2d98de294eb) (w 0x7048b1c5a70b29 0x15cc07e8dfc8383 0x45be4c8852b1306 0x260a8bdc5a31b5d)))))))) (q (q (q (q (q (q (w 0x26ea8bfc52b11ae 0x1fb42a683690e16 0x1846e28745139e 0x26440aa916f22fe) (w 0x1c344dd516f88aa 0x2dc43f68db30a9a 0x45bc84e86db104a 0x26dc0aa860d08aa)) (q (w 0x23328b7c9910996 0x3acc4dd917f87de 0x15cc2d185e10b96 0x1b6c412852b1306) (w 0x132c4db860d213a 0x15cc2f345e18a46 0x4606291852b1306 0x10ec53985011d6d))) (q (q (w 0x3b4c4828663093e 0x267429185e12302 0x26dc29589830ae6 0x143c7ca45e18996) (w 0x45bc2f0844122f6 0x264429589830ae6 0x178632c828e8a1f 0x26dc83183370835)) (q (w 0x45727cac3770da2 0x25481d8d0f1d36 0x23c120516fa2c2 0x4bc08f87f88483) (w 0x460e12482aca303 0x219a8c3cc011515 0x10cc7ad4ba39746 0x3e160468f84a317)))) (q (q (q (w 0xaac20e83070769 0x3e9e0b58fa6a31f 0x14ac4c1916f1db1 0x46668b081aaa2df) (w 0xa0431180590625 0x137c07340598c82 0x145406680e68503 0xc9463b85a322ea)) (q (w 0x1fe404d89fd1a7a 0x7ac60d892516e6 0x364c8b791990a96 0x260c5e183bf16ae) (w 0x2b4226fc1b10a56 0x6c426f88cd180e 0x45848cc852b1306 0x27f67d3893689bf))) (q (q (w 0x2fd46b28d930ff1 0x14ac4c184df0af6 0x32244c144dfa2de 0x30dc4db4ad18a56) (w 0xd4a568d16f15a2 0x1fe21d3c34f074e 0x26425b9c08500f6 0xe46fe4c77a25a)) (q (w 0x3e1425284710ff2 0x11048af857b11a6 0x11c629191188073 0x3adc1a386eb1b95) (w 0x1b546768de7057e 0x129686f8e870bd6 0x45ec2b98e471d6d 0x260c22090df08e2))))) (q (q (q (q (w 0x446487f862b0a56 0x31dc4828635134e 0x43fc88c8635134e 0x14ac63b4471920a) (w 0xa52252c4a51306 0x128c03087370ee6 0x1cde85c851104b6 0x1cdc63bd17b1d6d)) (q (w 0x437c113888b02aa 0x260c8af84410072 0x24dc89689910a56 0xe62388905094a) (w 0x14ac4c190df18ed 0xe423684691322 0x12965ab8ace8073 0x5b60bb816d0ff1))) (q (q (w 0x253239bc5a31bb5 0x47426fc4df15a2 0x37ec4c885770266 0x5b426f899095a3) (w 0x4cc0d581b1180e 0x137e56885b30aee 0xd04097811f16c1 0x6c474d903a95a3)) (q (w 0x137c4c1852b1322 0x260c29589910ad6 0x14bc79a4c7789be 0x15ac0d74ddb8a5a) (w 0x47c0b6903b1c8f 0x14ac4c88c77025e 0x14ea0b6c4df1306 0x13b42484c779bb6)))) (q (q (q (w 0x31dc1f7850b0e1e 0x282441e8ac1119a 0x24dc2e185cf10ce 0x3f44138825105a) (w 0x18473b8ef916e6 0x15ac0d781ab0db6 0x5b423889af12e6 0x5dc01f80111376)) (q (w 0x137c4c1852b1322 0x5dc2b78e6889db 0x14ac72389908a17 0x29fa6edc4df1306) (w 0x3de42324a7f8682 0xebc248842b085a 0xebe3ec87670f4e 0x13bc06f81d303ed))) (q (q (w 0x83c71e8491075e 0xfbc456859d0b32 0x3be4466812b0b86 0x1d8439f8ac10356) (w 0x20b42b58a5d0efa 0x29fc49b86db105e 0x2dcc029805110ce 0x13b42cb8ddb00c2)) (q (w 0xd2c4d7850b12e6 0x26ec0b68471120a 0x26440bb803f0022 0xfe26f89830a56) (w 0x4664466814307a1 0x5b42388f9118ea 0x37e01f91811376 0x24dc0bc856b0355)))))) (q (q (q (q (w 0x264401f918101be 0xfe26f89830a56 0x264401f8571136d 0xfe26f89830a56) (w 0x3b9c3fc804f1fed 0x14ec2628a6481bf 0x297c56087e912a6 0x74e21587fb1006)) (q (w 0x10ac29d84cd1531 0xebe389894083ef 0x18421e8c98b1531 0x18f434984591c2a) (w 0x74c6a383d088cb 0x10ac232863d1316 0x139c40985f087a3 0x1f3c5c08953158e))) (q (q (w 0x16742cc89c10ef2 0x67c62987470e96 0x264462589410436 0x1e4215863d0bde) (w 0x11961458f531226 0x2504262cc751181 0x167c629821b041a 0x244c03c842b08ca)) (q (w 0x336420e44659ea6 0x13362f783c116be 0x18f462d83d11325 0xf462158ac708be) (w 0x335c163873b0149 0x166c255877d19a2 0x8cc29d852d0052 0x201440181d30fd2)))) (q (q (q (w 0x254c56384e707a2 0x74403c842b0c7a 0x161c4c58b471312 0xa623f8537031e) (w 0x14bc6518ce902cd 0x67c0cd8c5b042a 0x1d3c4e08ca114be 0xa43e987cd0f96)) (q (w 0x18f44c58b471312 0x14dc0c7858700f2 0x13344a0402988fe 0xa2c7a989130052) (w 0xa462c89908053 0xa2c7a989130bde 0xa423288a08053 0x29662d8a988053))) (q (q (w 0x254c5638aff09ce 0x1d2c2ce89c10f9e 0x86c0cf8c530e8e 0x59e03c842b0c7a) (w 0x371a0e9c6f10a75 0x44c48980fd0516 0xb1e4a0810d1142 0x33ba1e8c7131325)) (w 0x22820d6cef3035a 0x3bc410d885d1ec6 0x1d3c03c8029033e 0x232c3d11322)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(3,824251650810216583),(4,220453289377796),(6,900812294652584073),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,314468205850280745918492221481),(17,10920940892388331790341),(18,89767428043307229095829545),(20,4401812752857776792850378311016468),(21,12953452605),(28,623991906020796503921966153849),(29,127008962437301),(31,138550613057660),(33,93997782959210404992327705),(34,2072663),(44,71939609694261269792940167),(45,118758464233607),(47,74356280566225577106915463),(50,8701401335782853755795872046882841),(51,123622995615123214654767129),(52,89464347903039054343880711),(53,62871669742819887648219278),(54,10330559509787341668357),(68,65289853509024612403519621),(79,386578382959305069783596116961495485677585),(80,47189744013587044060959016371315965969),(82,7220800293624121106675602324529158),(85,71334740884036637108084869),(95,47522051017480196892684665266186100740),(96,4683326650489069047411050204173707599283388433),(97,1040457422433992870),(104,932332544510337159),(106,7600914342913118437519),(111,41874596825417608340495592820216725628),(112,6494042131301458346120),(119,1387164214124249093),(120,968387183005393049),(122,5071152112789361040432388281376902),(123,954875284611965093),(124,6198700553194575659032),(128,11073994836),(142,118761551274132),(146,959367336615452819),(159,9335097462319429984424),(172,119998505593084561550729220),(175,15089828488003660734473),(179,17614319677991976107735326040065777684),(180,138555176222775),(182,1135006623242330236),(183,1044947826982125741),(190,8523395679932774604932),(193,810733705035423879),(197,963857191877664901),(208,139102650900633),(212,3800484180133484503060),(214,76472675639921207888281686),(221,389329884951174371177438964367626783047694),(222,968373436358566035),(224,1126021967331451037),(228,139103590588585),(231,544759510679549850211432243333),(233,881516071278012447527702921236),(240,31435871731111196889497625),(242,66498447197157976588894352),(243,8560325190828959309989),(248,238048294379540),(251,56494400865979539472231711412655800324),(253,136904097530009),(254,48060594305461619596001413),(255,67405731727066671241920652),(260,139103590490305),(273,139101979811997),(274,139103791849648),(284,881501563393400291938766487556),(285,10773348923201055662084),(286,10773348927599370608644),(288,8560194570494967881861),(293,89464975092337560468619289),(297,8458391268877382425687335111139353),(299,76473081517828225705246889),(300,1108005919353659542),(306,75264044941172009836642377),(309,10846928735012546469894),(310,10847144917140509089798),(311,10847144912193109417990),(318,3800421132487614603289),(320,8154397742013869072526),(326,139102986444974),(327,8560320680630919962790),(334,120960709140633),(340,125359158239381),(344,307041168638452088749129244700),(347,1108004270018715783),(349,122060086575261),(350,38387195256937462955900969),(351,12483674284),(355,529868865364310848876979626005),(357,107598382910851808959635501),(364,8560325190828690899118),(373,6004321182859828938078344638955526),(375,13208337187765825708079),(377,170427993677839),(378,20937876489859058136833809813831073800),(379,12953551017),(380,89464348038143194538647559),(382,128452426897000134244352014),(385,62871743390167550533894278),(387,12953444519),(389,11953940565911451246596),(392,131402243891334),(399,11216408561937858002960),(404,108202661339699891323461673),(408,106115355779217),(410,936843839980814476),(415,135802303979684),(422,102762089250996398223433765),(426,14899937425),(428,120960574939289),(439,1031438677635891369),(440,74357129229051205103542439),(441,1396172513494884393),(442,104465886920854),(446,99517413433477),(449,1396149423549374486),(450,1927574729402048538),(456,135255098351771),(457,113260906021007),(460,292763114783580182),(461,262462935623779314522724147206),(464,13490266265),(467,93091199058786144311549958),(471,963875881897402454),(472,136351521972276),(474,106115557081245),(483,1139531665762689197),(488,117656133484609),(489,6641530511650326749316),(490,1135012671898640540),(494,1396172513696210991),(495,3136239256746529644569),(505,127008023060676),(513,616563055420211393316076634262),(516,1139514613868953628),(518,14430052511),(527,108311694327940),(528,109411205955716),(529,124804368744580),(532,869294245563146388),(538,981902929958609095),(539,3210012722241076404232),(540,972894630990520453),(543,70125667467949770584162437),(546,76473007717344430653874309),(551,954875284611965060),(552,1026932878649892996),(553,1026937276964839556),(560,262474421489161483201370275844),(562,71948805957603636055433102946629525524),(568,1134999473396588649),(570,8191327264457945718919),(572,963883583378350214),(573,1035941177416278150),(574,1035945575865442438),(576,108202698242191939462537254),(577,1139532214645030940),(581,26296424243129542303227924),(586,589330793846625478553500041397),(589,972894627769155717),(590,1031443076219510932),(594,7121267470701176324220),(597,1837526928123871308),(599,112709740839044),(601,4686017987457581506591),(602,113809252466820),(604,139102651064453),(605,120406322233476),(606,761194658957279365),(607,1040437629076996246),(610,963876435276775454),(611,986407079945412756),(613,16913473660),(614,869294245160394853),(616,14899937485),(617,119860794654772),(628,106115624190109),(629,1612345848116158543),(634,8228180198764080906376),(635,127558785278117),(636,972891331717488790),(645,118210990121095),(647,76170222747476887429636121),(651,932341890560434316),(652,75868581683011965159137485),(666,139102919237789),(688,1031442526463713481),(694,16711868617),(696,16711868569),(706,118211795648564),(709,139102583685172),(711,138555311235258),(720,255046176163273525740431646761),(724,75264081897717705106325636),(726,12080578612),(733,11437553343881332318233),(734,1139532766213251156),(738,4685941425714160590870),(745,9076784491345179041942),(749,108312969576589),(752,1031430429688012966),(758,15436906723),(763,8080633258427125235852),(765,16980582613),(766,9335174016364457664680),(770,9335083925129450070164),(775,124825465155388385798840342),(777,59485184138906111196293110936906121220),(779,108206203155103788065808425),(780,1076488417469587590),(782,8560329705974398378119),(785,1071984270166769830),(787,13208364209366676987945),(801,8412584595705879208104),(807,1842001386330562566),(808,1035937873914699881),(813,139101174407327),(819,26296350433634148407255060),(821,3948067158065498464297),(822,5756032705080064180249),(823,1878047777884643353),(824,130857722978449),(825,7220844859465535402885146231734321),(829,1639378441399271468),(836,1031430430359216309),(838,9335092958719869878472),(839,1135037413527748780),(843,1648378493358686254),(844,1648386740299874350),(849,131407076245678),(850,30527775260712291088408584),(851,5829873724570430832665),(856,8486403092796035375156),(859,118761685885087),(869,117657945415704),(870,139103590424753),(881,117111142981785),(886,2941209),(897,71636566447463096423882820),(899,127557309030589),(908,572004986129932319),(909,213856219611140),(910,11437553313091718209561),(911,216055242866692),(912,218254266122244),(913,227053312335910),(914,1751958533056086060),(915,222652312633348),(916,224851335888900),(917,959366236768223379),(918,1878060425221546052),(919,16711983257),(920,3514653),(921,1769972931565568044),(922,3547445),(923,120410818912409),(928,16711983305),(932,3449113),(934,3514649),(935,3547417),(937,3416349),(938,117661972496408),(939,860291444891828382),(940,13245334249908581220383),(941,76473265998777012165517481),(942,100063947726902),(943,3514655),(944,3547423),(945,3350817),(947,3252517),(949,3186983),(951,3252519),(955,2109551357672841624852033526038545),(956,3481897),(957,10330559516384411435016),(958,3547433),(959,1878035133500973082),(960,3911115112128344326160),(961,1783483730447679532),(962,1769972933713313868),(963,1819512527466643500),(964,314467903544975822718402633759),(965,32038895664264827462058000),(968,2531609),(969,563009332753899549),(972,869299194304995473),(973,2924855),(977,3547447),(978,3252549),(980,105565196853300),(981,8707899145068238733486),(982,117108257128581),(985,8560320698775009566884),(987,139102986346670),(988,16712007893),(989,8412530547011919970436),(990,9335115478367810846884),(991,1824002384541089808),(992,14765711561),(993,990910679572979859),(994,262474119110123620854993051654),(995,139103053660267),(996,15053002578593220976646),(999,3481929),(1000,117659019157544),(1002,981897982156013608),(1003,1026900988382969956),(1004,1783483732595425356),(1005,32039854985043497118449708),(1006,900800198816596040),(1007,1040453574210543817),(1009,954843394345042004),(1010,12581147876616525348872),(1011,2924885),(1012,3514709),(1014,3383639),(1015,139104932896981),(1016,31133566520765789206003734),(1017,3514711),(1019,864771401797632064),(1020,1134987379439861884),(1022,9076622342513382047892),(1023,3121509),(1024,3481957),(1027,255046176679795866753950859272),(1028,139103724937380),(1029,3449191),(1030,3481959),(1035,80273342496894),(1038,963850593599782998),(1039,9335079440773625249992),(1040,819735405523927094),(1041,1035908187637710950),(1044,139102718173332),(1048,684627416702812184),(1049,139102919524567),(1050,3416445),(1051,657604719426961424),(1052,127008090284239),(1054,3383679),(1055,8449599697538260836558),(1056,38387453524891684802379814),(1058,10330505459994743455761),(1062,116556622143572),(1063,756683907134595081),(1067,1387164214124421140),(1072,139103657238630),(1073,127008022716569),(1079,118210990170247),(1084,107598382910851808959569961),(1091,89464347903039054343864345),(1096,16980312269),(1098,9335083945472965648590),(1101,1387164214594281513),(1108,74356981659611562312802454),(1112,136903627808937),(1117,711649014467035166),(1124,6752224489640178122899),(1128,815235655193903188),(1129,1031441426146336915),(1130,1040449724912705683),(1131,125908377215112),(1132,127007083143303),(1133,99135717629532080812924953),(1134,972894627769270419),(1135,118761551700173),(1136,125907571515525),(1137,534855084335047943985632190614),(1138,127005338443912),(1139,8560262142083443753095),(1140,544994935452770340),(1141,1031442525657964679),(1145,1026930674324283433),(1152,1035941177416278159),(1158,120960709157065),(1162,1139538262832316561),(1163,85770229178396),(1165,671105619348324376),(1167,9297969744653746610197),(1170,8412530547011919970441),(1176,7181353014),(1177,767581161964500611783129767957),(1181,1878056573977665577),(1188,1062972121566273712),(1192,1117012568181407864),(1193,99135643833552435346219033),(1194,887309742174822532),(1195,9150409303414520447096),(1196,1396163717603188767),(1197,8560329705973257527462),(1198,4575283472122811891756),(1199,1116972980930379896),(1200,544992733677674518),(1201,1396185709312139295),(1207,76170517971993845298725020),(1215,959366236432547864),(1222,262460819782234068283491016708),(1228,1261089810957910024),(1232,4624924244112231543780922124066948),(1233,169337474686996),(1238,1139510222534189204),(1240,38386604753960420403027993),(1242,92367298945064),(1246,1139527266909978678),(1247,1107989974220185750),(1248,3416421),(1249,13909308954021506654230),(1250,36573843096727998553006088),(1251,28412966809682178847457288),(1252,1387155418501259289),(1253,869294245831483545),(1254,1139547607807819828),(1255,3383607),(1256,2547993),(1257,154485544902678),(1258,2287643980713353723924),(1259,76170886951897569451958444),(1260,1396185707164590121),(1261,118761685901457),(1262,10330568524683647590420),(1263,1139529467410415668),(1264,711647910324084761),(1265,1396163717401862175),(1266,6936791010669057171596),(1267,118211393167510),(1268,972894630990479493),(1269,972894630990749829),(1270,1387177408263856153),(1271,65894316409826377138217092),(1272,981885336094474395),(1273,1067469668241670228),(1274,139104798736604),(1275,106115691282591),(1276,119307280253000),(1277,1121506816187498520),(1278,9297848146914588983350),(1279,9076667379610174193814),(1280,122060556402889),(1281,2548021),(1282,119860794556553),(1283,38385424085766414564270088),(1284,3416405),(1285,1139538264443338948),(1286,968378385771675798),(1287,1396172513025007638),(1288,1040450275608436886),(1289,136903627366550),(1290,14295867593),(1291,675621316422336536),(1292,31133566403654604560826376),(1293,9335007370532249829406),(1294,16711753881),(1295,99135754586070623149301765),(1296,135802303979668),(1297,106115355779241),(1298,9298230997419579277484),(1299,66498779297103047728365716),(1300,136905774579798),(1301,9150274193224595308596),(1302,139103590645948),(1303,689132665060360244),(1304,2040023),(1305,972887478728573000),(1306,9335092953770993459357),(1307,16711876791),(1308,103366241001619),(1309,117110606307475),(1310,106115624304809),(1311,1139548159443738805),(1312,1031423831812767891),(1313,549705831076363010195087155350),(1314,1139548159443640477),(1315,16711868629),(1316,105015844151461),(1317,3416373),(1318,139102986543292),(1319,139101979771037),(1320,1535774206540029981),(1321,136903425572948),(1322,76471310414191377426645016),(1323,76472601839428615938842817),(1324,22885113960),(1325,1035953266741813289),(1326,118210788843673),(1327,3383655),(1328,262460819782225059435908317188),(1329,1139541563179573456),(1330,487338849928804001878566061850291517726724),(1331,7010478902823754031246),(1332,1139532766012637389),(1333,860291444891771038),(1334,1040442026653720711),(1335,139104999612573),(1336,131407076188334),(1337,9298230997419579539653),(1338,8560262142083443777672),(1339,12953567401),(1340,1139538263033618601),(1341,2287643992258964013076),(1342,9335020892324705124484),(1343,968374537346662550),(1344,10330424396301230874632),(1345,905329639316308104),(1346,67405547363205976796840070),(1347,972888030699503761),(1348,1396185707835744294),(1349,106115489980583),(1350,9076770979995400183955),(1351,10330856771553883004936),(1352,1108009767845454002),(1353,136905708183753),(1354,7084207323526202384505),(1355,900803498021822473),(1356,3911092592480805240836),(1357,1126035162209747122),(1358,139100905971886),(1359,100617461989524),(1360,10330568511489306730504),(1361,923346238124040346),(1362,1139531116677685405),(1363,139102986289309),(1364,13134545706772720951337),(1365,1040455773434896567),(1366,139102986395829),(1367,89464348029142593159110694),(1368,972888033719558280),(1369,1139545960823349426),(1370,13134536684180303421481),(1371,12953510045),(1372,8412616123095850721344),(1373,106114683756605),(1374,9298230997419579539660),(1375,136904768676053),(1376,3514697),(1377,106114684543133),(1378,810733700538114069),(1379,99135643779503741924089881),(1380,67102135271649454511538321),(1381,8412616116498780954676),(1382,8412616117598292582454),(1383,103366375415972),(1384,9076694401208408023189),(1385,1387155418031357977),(1386,9335083949869669720237),(1387,8043708269824144621700),(1388,106115557138606),(1389,103915996954781),(1390,3726625148993387438100),(1391,1261083214357930004),(1392,1139538264443338916),(1393,1139510222064353420),(1394,7379400274594278998037),(1395,1823973793681547270),(1396,103366375415941),(1397,4685720710295998111764),(1398,99517749108884),(1399,38386530966984125631946777),(1400,257515709381291294091886379016),(1401,9335097462319832858797),(1402,93695551328666361425813529),(1403,255034388472318876668064350216),(1404,1265562078530797588),(1405,257506036793989633953746829320),(1406,139103590326429),(1408,819741999438700567),(1409,8560320698775009263749),(1410,89464237222577360865640456),(1411,7674638263315883761806),(1412,84930433299070833855250452),(1413,14765719697),(1414,8523260544995784310824),(1415,1121531562716471449),(1416,2029380558681591226393),(1417,10957937967175269867545),(1418,8117553784115361456276),(1419,272377942209160293484603891737),(1420,1139536613296578748),(1421,1130522268155822230),(1422,110512261243028),(1423,76169411045732989051043988),(1424,16712007833),(1425,1031441424804364421),(1426,121510330089500),(1427,130857454641328),(1428,113260906135695),(1429,1337586683192967176),(1430,89464347903039054343880729),(1431,1026918033095172228),(1432,103367843513964111937658905),(1433,106115624247441),(1434,6715317487940734992405),(1435,7932955736241568268311),(1436,136904768659609),(1437,16712122597),(1438,139100369068205),(1439,16980123831),(1440,262466865186095392525568417819),(1441,16712122581),(1442,16711139430),(1443,2040039),(1444,105565935476894),(1445,118211795779732),(1446,1108005919353659590),(1447,972895730301067411),(1448,13134550210373489336356),(1449,9150553435095270719608),(1450,4464575992129231691817),(1451,869298644079460476),(1452,12953551031),(1453,12953493677),(1454,136905708314825),(1455,1026924081684324520),(1456,9076694401208206639236),(1457,74960337616136971368841336),(1458,16711983319),(1459,38387490413869084560539692),(1460,1044953874296242312),(1461,2040009),(1462,16711999704),(1463,139102516584605),(1464,1697904892435685401),(1466,11363757328497979400217),(1467,15643401971191922327581),(1468,106115154444445),(1469,12953510069),(1470,139102718107849),(1471,37782769240638636215836701),(1473,2924825),(1474,703177750965524787600768081940),(1475,1108007568553976006),(1476,1121524412534521910),(1477,12953313437),(1478,14899937487),(1479,118761685909663),(1480,14497276111),(1481,122060489293981),(1482,120411020517533),(1483,1135024764445753439),(1484,229260858400788),(1485,118757524684933),(1486,3800421132487614603286),(1487,127008962699471),(1488,76473265944738765915865238),(1489,9298028307394170159120),(1490,106115489849489),(1491,74357645706351824906617007),(1492,1040435979809603759),(1493,106115490046097),(1494,7674714824508743729288),(1495,1108007568553975958),(1496,963869284827602996),(1497,103366240837765),(1498,8117414171977157157012),(1499,1035937873579024425),(1500,139105000005820),(1501,1121496923200757896),(1502,1135023662853726292),(1503,9076843046387410083975),(1504,139101174407316),(1505,972894630118334617),(1506,869287647889318033),(1507,124807187701924),(1508,124806717800596),(1509,1035937876733272169),(1510,130857253281968),(1511,1067447680156934276),(1512,986407080079966358),(1513,129756332302511),(1514,9076622340863510519943),(1515,1130533264211607716),(1516,4464580457792821952520),(1517,1031423832416747653),(1518,1108016912255041711),(1519,1107986125795221654),(1520,130857454657712),(1521,9335183005420965167254),(1522,1040435979809628310),(1523,963870386419851397),(1524,106115154436246),(1525,96766755176584),(1526,14765695177),(1527,9076662876011016405140),(1528,96766755192972),(1529,544992733543440404),(1530,7969952817076222886035),(1531,119998505593084561550655492),(1532,106114684649631),(1533,954848893111279751),(1534,1121500773102297223),(1535,139101174472878),(1536,1135011022027219100),(1537,1108012517295775942),(1538,117661972824128),(1539,972894627769163909),(1540,972894627769254021),(1541,118761551241349),(1542,869295344537821334),(1543,972878135497531540),(1544,13873086560494963662889),(1545,13134563722822712729673),(1546,9297978755151536250903),(1547,968382234062151812),(1548,9298185943824139460677),(1549,7896021713497137275014),(1550,125355601207437),(1551,1121500773102297238),(1552,16712007863),(1553,968391031027835033),(1554,13208332683068834390054),(1555,1026930674659663941),(1556,16711852201),(1557,959367338091946117),(1558,824258248953725061),(1559,1026930674659958889),(1560,8412616117600708796470),(1561,8412670170691841892436),(1562,138546787590209),(1563,16912425025),(1564,120960776331471),(1565,8412616116501197168692),(1566,9298185943824139755625),(1567,26296424243129542303277076),(1568,26296534923593984560586772),(1569,9297771570875368898632),(1570,14698487961),(1571,860283745827127432),(1572,103366241173637),(1573,1139536063003795624),(1574,1139532215585603648),(1575,9335079421529151479956),(1576,102762421323924269040902169),(1577,27808430103891370167140360),(1578,229252201357332),(1579,15975497418159247663142),(1582,64079746868077093224218708),(1583,106115557138609),(1584,13208440771110232514630),(1585,118211795673247),(1586,4464580486932229169177),(1587,1396149973036507155),(1588,74961333785352945877303326),(1589,4464580466589988864008),(1590,12544200348019940556805),(1591,869299739899117598),(1592,227053312335894),(1593,8707908164362255843521),(1594,12953493663),(1595,841831266642862133021270769670),(1596,869299193499730077),(1597,13208337187766832390185),(1598,16980123807),(1599,981897982156210240),(1600,139101979844796),(1601,869299194305110195),(1602,119860593524862),(1603,869298094457880735),(1604,1121513417351692441),(1605,1396149973036556313),(1606,68916889244802979571605661),(1607,9150553421901131186296),(1608,36573843213825437893599252),(1609,869298093988085919),(1610,1860034478551121945),(1611,103366375415956),(1612,1139542110049312935),(1613,9298127387684947132540),(1614,767612288704757744148752416804),(1615,116561118158912),(1616,15385147564608570695757),(1617,1612345848115683335),(1618,93702598165046503502168070),(1619,3088741),(1620,1139547610292060360),(1621,6896281739058667973788143892611076),(1622,869298644079050780),(1623,3088665),(1624,4464580457792821968904),(1625,7121289985950399578142),(1626,118761551274129),(1627,36573843294899027950485529),(1628,4575283473772683313196),(1629,6198808653876867432469),(1630,9335043399330074755220),(1631,13134550210374026240068),(1632,99135754491495030974652441),(1633,864777999537676313),(1634,108312969494662),(1635,10330505466592283009044),(1636,9335165015761937146024),(1637,10920940888539839766533),(1638,8412417914134711181333),(1639,1026940575633997924),(1641,968378385771700374),(1642,76170185763930494244798588),(1644,12953534641),(1645,7932955736241568268447),(1646,1878058225996800077),(1647,19932323944),(1648,106114751381520),(1649,1603340298196131908),(1650,1396146123605008409),(1651,5030488230267736517742854200860694),(1653,14905446628855839596585),(1654,1044962122311065775),(1655,981902380337037398),(1656,139102583947348),(1657,972895730502393991),(1658,99135754491495030840434713),(1659,257515709381282286892631638024),(1660,139102583783488),(1661,959372835784401053),(1662,89464311009554755215458329),(1663,106115624304785),(1664,9076798002144061350047),(1665,38385424085766964454301704),(1666,16980287689),(1667,70126220906306276918108296),(1668,8523368657784785150088),(1669,9150566960191495544952),(1670,8412688192242478907524),(1671,7969952816526467080339),(1672,139103590383803),(1673,131404123218092),(1674,1837526927922544716),(1675,1139548157161939118),(1676,3837377668280903565332),(1677,8412697195593711812805),(1678,68916815471344631649206420),(1679,69521167687169556727668870),(1680,197366498385958),(1681,163281637924902),(1682,139102986444973),(1683,139101979713693),(1684,11400231966485950660616),(1685,257506036793998641153001570312),(1686,15532302638996890222600),(1687,12953550993),(1688,10330361345906179227665),(1689,96216999379084),(1690,959376134184804486),(1691,609136625549358428175966994566),(1692,8560262142083443769477),(1693,574473094970082798742581878982),(1694,972894630655205523),(1695,36572699452642472715517960),(1696,936844940431990924),(1697,959366238379032733),(1698,7895918079571503816727),(1699,13134644787616005333065),(1700,1396151622303997977),(1701,1108007568621101127),(1702,1067478469435760772),(1703,12101960372664677203976),(1704,13209264929842041118727),(1705,51509735027116656698609248628595900420),(1706,127008962617540),(1707,936845489248256133),(1708,12544240884268098854917),(1709,16711852233),(1710,62871669684270893469147278),(1711,14430101705),(1712,118761148981407),(1713,1035950524204638342),(1714,972888032578576517),(1715,16711606425),(1716,139105000005852),(1717,139103590645979),(1718,968380035039117471),(1719,68916741526723105849024660),(1720,135254360318153),(1721,972895729294188692),(1722,99136381775375726545518600),(1723,135254359924889),(1724,14765711567),(1725,1044961021591658672),(1726,8523427206229543993549),(1727,855784546259615879),(1728,13134568226422340100169),(1729,972877035583185029),(1730,65289927048272686871511094),(1731,108210962388052655999623236),(1732,74357424381469331073187974),(1733,1062963875161890992),(1734,16711983320),(1735,1396149423549374502),(1736,120960709165257),(1737,118757524668551),(1738,1044961022799421613),(1739,129757876101284),(1740,8597155632979574562964),(1741,12618036868861838041110),(1742,954875284611965077),(1743,732917933985560745725237952520),(1744,4575283472122610548773),(1745,56826646987983072070380302455825178628),(1746,33249297426092078395867158),(1747,139104932896988),(1748,1319612970976264268),(1749,13208364209916567281737),(1750,1031445275444158665),(1751,125908847075529),(1752,118211795656861),(1753,1860047126223708230),(1754,9187527981989809660036),(1755,16711852215),(1756,139104060350652),(1757,129757942980784),(1758,1031423832416821381),(1759,69219046926248288942882888),(1760,14899937481),(1761,14899929289),(1762,10330568524683177787400),(1764,3088695),(1765,1126035162276864178),(1766,120960776315013),(1767,27808430103891370167156756),(1768,887312492832915590),(1769,18135842788718783878053908),(1770,8117526762519073554566),(1771,8117526765267852697734),(1772,14899970129),(1774,2287643980163866370068),(1775,20871848040),(1776,122060556394697),(1777,972894630990553221),(1778,14899970193),(1779,1108012517094449353),(1780,70126147101307335890870441),(1781,1387155418501259293),(1782,14295834781),(1783,1040450275608019079),(1784,27918278760),(1785,118211393167543),(1786,999917328065290399),(1787,139104060186781),(1788,1139548159443738781),(1789,990910129817165977),(1790,1031443076219478164),(1791,4990047236500344320192460119933062),(1792,8560329700476840386693),(1793,76473118348265978139820208),(1794,1387177408263987241),(1795,1607818055877165076),(1796,1108004270019043478),(1797,136899466543252),(1798,118761551667348),(1799,136903493345433),(1800,299612925305028687673321299993),(1801,12953452607),(1803,1396185707164459033),(1804,1787969185918369801),(1805,1108007568621101191),(1806,16712007895),(1807,9076838537839242371207),(1808,120960709165215),(1809,14765719757),(1810,76473671809139382561579140),(1811,1139541011276013700),(1812,126039851738221667590905924),(1813,14497210527),(1814,1139528917520589001),(1815,1387177408263856148),(1816,206716306792489),(1817,1135028616428109948),(1818,122060556378313),(1819,8117436686676624883860),(1820,139101174407337),(1821,99517749035029),(1823,968373436022988947),(1824,206716307021865),(1825,1044941228167471268),(1826,972895730904801415),(1828,69823435981488475943780484),(1829,16711876777),(1830,84632186827337429963423764),(1831,14765596825),(1832,16712122537),(1833,7674768869354344947848),(1834,923334691171475592),(1835,626461740474014395408354975796),(1836,255046175499114167446720946198),(1837,1139536613699035293),(1838,1139548709937578153),(1839,495226795911783210345002377236),(1840,9150634525732254580777),(1841,10921224649951651635208),(1842,206716307038249),(1843,197366028484630),(1845,110513200767111),(1846,16711983287),(1847,8043748803320638677094),(1848,1044961021927006341),(1849,6896281736338326593711902633959430),(1850,959366238378950809),(1852,609136625549164755797656281223),(1853,999917878961954969),(1854,6287809446112160068887518296326148),(1855,9150611998933997396054),(1856,262474421489152474352848510994),(1857,125909249401001),(1858,1031424932129874068),(1860,586853704731496090487578239174),(1861,981901280825409620),(1862,31133566489232894025056278),(1863,515044718680813029445344657553),(1864,1031430430090764457),(1865,18135842811238431282331656),(1866,10773348927599706152964),(1867,1040435979809603750),(1868,591805464962424588981524570308),(1869,972895729159970963),(1870,589329584920792349826102902918),(1871,314468809833471633321831620652),(1872,136905708339413),(1873,981902380739707084),(1874,9335092958717722132648),(1875,9335174033409303806120),(1876,105561505865792),(1877,981897982155882520),(1878,981889732597473426),(1879,999917878962077875),(1880,1396163717401862169),(1881,1860034479021023257),(1882,74357129233564148096352388),(1883,1135026966690889852),(1884,1121513418358202515),(1885,905322489671786548),(1886,999917328065290393),(1887,918838238302544004),(1888,1117014217918627960),(1889,18858582120),(1890,4464580457792821968916),(1891,1031424932129742981),(1892,972870438513442949),(1893,71335183677961896652873934),(1894,16711868599),(1895,16711606441),(1896,9187523500931043066009),(1897,36573806527533111514046489),(1898,139104999669917),(1899,968391031363379333),(1900,117108257226888),(1901,981897982155661433),(1902,136353804124245),(1903,8486484173537817460935),(1904,86869808193566),(1905,10330415388002196004872),(1906,1040453574210543814),(1908,981897982155816976),(1909,96766755192968),(1910,118209782268051),(1911,14899847325),(1913,14765719759),(1914,139102651064516),(1915,972895729294188679),(1916,999917878961578119),(1917,574474002033395896488501248134),(1918,12953567281),(1919,127008291610825),(1920,110512999227444),(1921,119860794368133),(1922,657599221734514753),(1923,544992733207773206),(1924,129757941997617),(1925,30829305680793252013326340),(1926,8117540287059971874949),(1927,1071983720276615337),(1928,8412679160296561352741),(1929,116561655931021),(1930,75264745530076767558377497),(1931,116560447070262),(1932,106114684666013),(1933,139103590490288),(1934,117661972742198),(1935,139104060407987),(1936,38386530966984125564821529),(1937,524947029663407545651055624217),(1938,711654505246302225),(1939,954848886466486293),(1940,64078824368719077182971929),(1941,120960709165209),(1942,1139531112919277652),(1943,67103352950438944727810182),(1944,7822243730107432730708),(1945,1387155418836803613),(1947,990909029500002437),(1948,66498890031625530464845957),(1949,1022421581635739802),(1950,74357424277872794607665320),(1951,74357424264358147099312296),(1952,207261498900500),(1953,1035942826683719814),(1954,10330361342607443001351),(1955,139104060407869),(1956,89464975227449398050234376),(1957,1603338648727035949),(1958,16980123805),(1959,12819341489),(1960,13134536690777708732457),(1961,3726625148993387438105),(1962,4464580488031875031071),(1963,89464237222577361335427080),(1964,9076870068535266394247),(1965,93393320049403090404974596),(1966,544992733677674534),(1967,7674714831655569309832),(1968,4464580496827968053289),(1970,9076766458802244731033),(1971,4989982851225372839188888946917520),(1972,118757524660360),(1973,92367366332456),(1974,31434358953969869062979592),(1975,139105000063037),(1976,1135012667737448512),(1977,139101174407344),(1978,76169447826614099730939934),(1979,120411020501151),(1980,49187358565168815286015369019484340228),(1981,138550545686580),(1982,93091014645392451370721300),(1983,85770027671580),(1984,1044953874296258756),(1985,1040450274668888260),(1987,83571004416024),(1988,1139511323186667673),(1989,136353804877944),(1990,9076667379610442629270),(1991,49183545467196757096742478844696510468),(1992,138551351042169),(1993,120411020517589),(1994,623979210528573418066198798460),(1995,7221379694595104197815075921698836),(1996,51510160965145973619431956719197110278),(1997,959380530352267398),(1998,1135006070667681844),(1999,1121514519011033236),(2000,106111328239644),(2001,14899814553),(2002,84627943648308485461057558),(2004,1139536614571671721),(2005,129757876101316),(2006,106115490070693),(2007,106115624247453),(2008,7895909108658213396501),(2009,855784545857036423),(2010,139101174481070),(2011,981897982156128310),(2012,110514073313433),(2013,1035947774888738918),(2014,106115154387103),(2015,120960709206212),(2016,136903493451933),(2017,810733705034899477),(2018,12953313341),(2019,589329584920792344876689965190),(2020,7896017197252722999317),(2021,12483698857),(2022,10330568523584068886553),(2023,36573843105737397166587924),(2024,36573843357940076079423508),(2025,1031427681043259561),(2026,105015642783903),(2027,7969898772232433639560),(2028,981897982155915292),(2029,1265559328208117785),(2030,6678405983748827086872),(2031,1121517267790143684),(2032,106115691372716),(2033,1108004270019043463),(2034,8523265057399156080809),(2035,569517707961677439213285941417),(2036,1108005919353659527),(2037,136347764326487),(2038,7121258456901495808087),(2039,139101174309023),(2040,1842018978516606982),(2041,824254950418931862),(2042,9298163429129906806908),(2044,14899970255),(2045,106114214781085),(2046,1135013221251383324),(2047,869295344738861086),(2048,995412629463040040),(2049,762659319474357767117593583620),(2050,106115624304826),(2051,8597155608787969843348),(2052,9150409306713055330424),(2053,1319601424962887689),(2054,9150287705672744869909),(2055,824242854582845526),(2056,702645113209921557),(2057,55314223014629288371585052),(2058,5829873772402676318229),(2059,1107986125795016852),(2060,7822243731756700311687),(2061,58035486812987758201766036),(2062,9150301217023463555192),(2063,9076843046387410395302),(2064,1117014217448464504),(2065,1117012568382251128),(2066,1117015316825890936),(2067,14765645983),(2068,130307027861709),(2069,1062963875161702575),(2070,9150337241971252297848),(2071,139103590269085),(2072,657599221734547577),(2073,122609909473438),(2074,716156463525953590),(2075,16711491737),(2076,7896021699202881994838),(2078,262470492295739762519723646982),(2079,16846364841),(2080,74659729681894429093699748),(2081,869294245831614633),(2082,968361341193584766),(2083,106114684592287),(2084,815237854485725320),(2085,121509860581523),(2086,7895895594564756512854),(2087,5030587289350263811487800436637816),(2088,74962182511230070920511590),(2089,139103120367761),(2090,1116998269227999352),(2091,136347831435329),(2092,136352327770232),(2093,7895967656007152246870),(2094,9187509989583680348329),(2095,125907840344228),(2096,99135754491495030974521361),(2097,138551351017593),(2098,15385052987366054633508),(2099,1139532215585505332),(2100,9335178527110910673055),(2101,10330505457795518857223),(2102,1112516666678870180),(2103,117656133771350),(2104,9297983259302731743356),(2105,1121531562515169449),(2106,1135043454063018049),(2107,1135012667737473145),(2108,1117013668363755640),(2109,8523220018653901873302),(2110,1062977069167222960),(2111,83571272851480),(2112,100063947268150),(2113,1878047778220187677),(2114,9335183032362355581100),(2115,127555160875089),(2116,136904767946854),(2117,574473093641755076055350427813),(2118,136904567357609),(2119,9298028311793223303196),(2120,544992733073539092),(2121,1139547059999326328),(2122,609136323133382041685091147919),(2123,9298194951023394496617),(2124,10330505479785952755729),(2125,8376949633909195151582347344945156),(2126,9298194966416557285481),(2127,8486403093895547002934),(2128,702630816807034901),(2129,106115489955999),(2130,11438017222887610966057),(2131,3984960646211910934569),(2132,8191223658023794983062),(2133,136904834859108),(2134,136901412061238),(2135,16913006713),(2136,60450940024156627608608793),(2137,136904567349461),(2138,609136019684333936175377432744),(2139,1139547607875887257),(2141,7674638263316420632718),(2142,1391626030229389320),(2143,36573843294895179055702036),(2144,495214101342050433519747014676),(2145,138548666638360),(2146,1139547058119573558),(2147,9150490368207477612664),(2148,76473265998790206305050800),(2149,8560158547195238596744),(2150,9335115465172194959549),(2151,93997782959226897801060393),(2152,9150454360303662465054),(2153,154485410668564),(2154,76170739269864086276767913),(2155,14497259725),(2156,981897982156275784),(2157,1135007170179309622),(2158,1040442026653769897),(2160,9298194909241751183401),(2161,129757942718609),(2162,122060489228445),(2163,131407143190700),(2164,1076487319165960318),(2165,128108607766600),(2166,129757942767783),(2167,1139541012484046974),(2168,16711139400),(2169,13134568225872583925796),(2170,1062977069368598703),(2171,126452226793574),(2172,623997043328264010243788472473),(2173,10330568516987066195975),(2174,7084410015749225414812),(2176,36573843294902875637096455),(2177,1040453574143295638),(2178,36573843357952170841579545),(2179,8560329707622524969126),(2180,84628017435285879810891796),(2181,900825486979965000),(2182,10330505479785952739345),(2183,1071978770998018190),(2184,15200409884801336999968),(2185,941366134996271120),(2186,7379562412979373547584),(2187,1139536614974365892),(2189,1135033563357323369),(2190,1139541562978074825),(2191,10330469431197724491796),(2192,154485075001366),(2193,1387137825039876101),(2194,564567459035597412695129923720),(2195,131405532577964),(2196,122060556329105),(2197,8412616123651780976745),(2198,127008962699465),(2199,9150575966840859910264),(2200,238048428613670),(2201,8486204919017993052181),(2202,1026930677478531177),(2203,107602884474888985416073269),(2204,1026913082138239049),(2205,139102919524511),(2206,8486529178192438960152),(2207,1035953272043544681),(2208,65894058146376852752597022),(2209,125358553464919),(2210,139103456428220),(2211,125358688600164),(2212,1878056573507805204),(2213,9076667379610442629286),(2214,9335115476716328812708),(2215,1139536612960993444),(2216,981899631154831432),(2217,116561655029832),(2218,1121506268646277172),(2219,139103657705574),(2220,7674714831655569309836),(2221,932349587141869713),(2222,138552828133500),(2223,1040457422299799716),(2224,138553028976764),(2225,1126021967331434650),(2226,9297807599670575439881),(2227,139103052660764),(2228,1026935627428962436),(2229,9297861642865567080473),(2230,122060287942813),(2232,7674561686727914750087),(2233,74357461319989076585472166),(2234,1031444175731146949),(2235,574473095154568256077478568134),(2236,16980287641),(2237,125908779966665),(2238,99135754496000829826842632),(2239,9297870651718048931895),(2241,8560320671284265549957),(2242,1387164214124322821),(2243,9298028306845488439452),(2244,93997782959210404992327709),(2245,765078077844845233383405953065),(2246,2213847997219260776468),(2247,8560158541697680384136),(2248,544992183451983894),(2249,169334790389813),(2250,2213847996669773422614),(2251,3210003713942242959385),(2252,1134991228804431996),(2254,860254056261017622),(2255,4464566963488627695638),(2257,9150485859658302169097),(2258,105015575683230),(2260,711652309847171095),(2261,9335083946572275892393),(2262,15385039450175940304921),(2267,1117013668162109512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756114 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43426fcc4f1141 0xf444c8846501fa 0x17bc7a989130516 0x43426f891287a3) (w 0x17bc14580fd0226 0x29bc37381ac88cb 0xf3c2dc84650052 0x137e4c88f531226)) (q (w 0x14ec89d85970359 0x209c1068a091182 0x17f44c78e4117b2 0x1e4215863d0786) (w 0x244c26f88a10516 0x264423280291ea6 0x1b6c51b898e835b 0xf440b3882f1256))) (q (q (w 0x137c45081ad1282 0x262c4c884650052 0x20140e940298c7a 0x10ac31e83d10fd6) (w 0x133445041678052 0x10ac145853b0b3e 0x25047a989130052 0x351c05241ad82ce)) (q (w 0x53426240a58c7a 0x1d3c0cd8b7b1256 0x59c4a081ad0fd6 0x59e7a9891300f2) (w 0x2b1c27380490149 0xf443e9880512a6 0xa4215898b058e 0x117c6a3903c8093)))) (q (q (q (w 0x74e7f887c8835b 0x143410f831d1a55 0x12c6a387850fc2 0x14b427381ad03a6) (w 0x1f4c4028953158e 0x59c163804907a2 0x18f44c580790052 0x195c89240298856)) (q (w 0x6640af819e8093 0xb94270868e82bf 0x3ac026831082cf 0x45f424841ad81ce) (w 0x206440d87851c32 0x1b642d642c78d32 0x10fe047843e87a3 0x3302232c0611a59))) (q (q (w 0x2b419a44c58c7e 0x13362e68ebc866b 0x67c037900b0471 0xec61e883b08473) (w 0x942173cf1305cd 0x10f447081e71f72 0x460a0f3c65720be 0x2cfc7bd408f811e)) (q (w 0xec448583d1123a 0x10f61728bce8763 0x137e2c5856b13bd 0xa2211cc21b0471) (w 0x1ea448e428980a2 0x385c45a44ed87a2 0x20bc3d185e50b9e 0x24841d889090db6))))) (q (q (q (q (w 0x24845d883d1123a 0x2ec2277c3d1123a 0x14361e8891d0b92 0x16f43738d691595) (w 0x124c7ce83d1123a 0x143436d882d1582 0x14a4269885100ea 0x247448784ef0a12)) (q (w 0x247475d892107a2 0x2482269c92107a2 0x14741b744ef9e02 0x24745d8892086df) (w 0x95c7ce450d87a2 0xce41b7850d0b0a 0x1ac461d863f11da 0xf4448e84ed121e))) (q (q (w 0x134e27784d31242 0x31dc276c15120d5 0x209c3a78a090a1b 0x2b1472b86db105e) (w 0x419c2dc85b509ca 0x165c1d889091232 0x2444277890f09a6 0x24847ce83d1123a)) (q (w 0x3e721d8c3d1123a 0x248426983b10b62 0x3e721d8c3d1123a 0x24841e8891d09be) (w 0x32c21d8c3b110e6 0x24021e8c0750426 0x1bac1ca44d389fe 0x3a426a80ba872b)))) (q (q (q (w 0xefc7a7830d188e 0x413469784d595b2 0x2ccc095812f023e 0x105c62f841a89bf) (w 0x38e4366864289df 0x263a2c2c3c31ee6 0x161401f903720de 0x1e8c3be8c9c8b0f)) (q (w 0x464717425d84ba 0x166e56c83b08b17 0x16b657a8dc91cc9 0x33bc2dec5a51ad5) (w 0x19f432c836f0eb6 0x25da1b7c3b719b2 0xd2c7e4811922f2 0x43744b346439142))) (q (q (w 0x261c31686391312 0xedc66c8bff06de 0x3a941048bb686df 0x1b6c1b78e7f11f2) (w 0x190c1a88a4b104e 0xd2c36c83970792 0x18fc7b0898886df 0x10644b3868d07b2)) (q (w 0x1b341048a2d1b72 0xdbc59f892b0cfa 0x259c727887e8c5b 0x151c4bb842b15a6) (w 0x37dc33a8879084a 0x215c07e86430b72 0x20bc41387351382 0x261c73f8f111c82)))))) (q (q (q (q (q (w 0xbdc36c88f90c5a 0x16141d842f786de 0x1c444a0899105ee 0x3f9a17bc9930e2a) (w 0x16d4677436f8a46 0x329c6c045858b4a 0xf0c1d8462d8db6 0xa601489768c87)) (q (w 0x30ac252812701bd 0x37e7488a231d0a 0x1784412825b1929 0x11436d816d1116) (w 0x1fe40938a408bc3 0x39c414782ad00a2 0x3a4451185e10c56 0x33522f0c045048e))) (q (q (w 0x1a6656c84291476 0x34d424c84970a89 0x239413a869d0c46 0x30f419c8a6d0d32) (w 0x219a24bc62b213a 0x1840498cb10432 0x143a24cc6532196 0x1140b6888b0a96)) (q (w 0xa3c50a90d48ca7 0xd0482186630672 0x1144d38653126e 0x178406f89368ca7) (w 0xc4a06fc045048e 0xce40fc8b57017a 0x1a443848761147a 0x8645988da50fea)))) (q (q (q (w 0x41c443388cd172e 0x3f841ba8f950286 0x33ec82189171376 0x222c2a583411856) (w 0x25cc22d909702da 0x2f602289a70ca6 0x13c43868531058d 0x36cc560854d0a66)) (q (w 0x20944168b710fda 0x5540f086db04ce 0x425c22d80bd126e 0x26bc4d3865312e6) (w 0x2f6022816d1116 0x1b6a0b6c647051d 0x5b405e428f892e 0x9ec13a869882db))) (q (q (w 0xd048218fe4858f 0x219c8ce879889e3 0x4e44568ec50432 0x125c56c842901fa) (w 0x24dc0aa82c702da 0x11401f888b09e2 0x25cc0378dc48853 0x104c65684990212)) (q (w 0x14cc1ec804b1e16 0xa2c4b0854d192a 0xfc44581550c1a 0xba41908fed0fda) (w 0x20943a784290572 0x13c449b828f105e 0x114163816d092e 0x96c24b8f0682db))))) (q (q (q (q (w 0x11401f888b02aa 0x37e06f816d017a 0x24dc13882770d31 0x1140b680bd01be) (w 0x2b643448416817b 0xb4c64388cc81bf 0x22b406f82551fa2 0xfc445847119f6)) (q (w 0x312464b80fd094a 0x3dd206fcad90682 0x5b649b88cd20e2 0x2e8a06fc0df126d) (w 0x3f444668ec50432 0xfc4458cfb115a 0x132468a428f926e 0x270417c85f50e52))) (q (q (w 0x171441788270efa 0x26bc4ce88e90db6 0x18403c8c42858f 0x17bc29b8cb105f3) (w 0xb1c591816d041a 0x3fc084835f044e 0x26ec0a1828f01fa 0x33ec456834106ea)) (q (w 0x5b601f888b126e 0x3352147c57317e9 0xc1c0b642c7824e 0x37c1fc8ba9134e) (w 0x24dc1a0890508e2 0x5b626589b681bf 0xf45a540df81be 0x61c64d82c706be)))) (q (q (q (w 0xada209c9910682 0xdec80b82c70abe 0x37c4c886d70826 0x442206fc9370682) (w 0x26442b989731d86 0x3f401f888b0abe 0x14945d689f68827 0x25cc43388cd018e)) (q (w 0x442410c820d00c2 0x10a676189dd1b8a 0x8344b9886f1199 0x125e0cd819900f2) (w 0x21bc3be8cfd12e5 0x9344ce8e41105e 0x27dc56c835b044e 0x264401f888b07fa))) (q (q (w 0x23340a68fce87fb 0xfc445842907fa 0x10a44c88def134e 0x4e416388ad0826) (w 0xff601f888b01fa 0x184623803509a9 0x3b0c698819d10ce 0x8340a68b570782)) (q (w 0x233401f888b195a 0xd741af8aed13ee 0x104e23880df120a 0x264424bcec3092d) (w 0xff445684290286 0x104c07e8139058e 0xfc445890501be 0x173c5d743fd88e2))))))) (q (q (q (q (q (q (w 0x50c0aa88cd1322 0xfc44583691916 0x1b0c6ef83d90827 0xff606f847107fa) (w 0x3c24785cd1a95 0x150c2a285a3084a 0x25cc03c855f1c1a 0x1b0c01f888b1dae)) (q (w 0x2d5c22a91728853 0x10946e88973158e 0xfc445854513d6 0x21144334499858e) (w 0x12642b989731666 0x168c2d9800f115a 0x233224cc03f1116 0x142455088671d1e))) (q (q (w 0x25cc67a8079108a 0x15cc2128cad16ae 0x37342a38dd51bae 0xb1c01f888b0932) (w 0x16bc22485468933 0x98c4d382c70932 0x26440aa836b04b6 0x1d3c3d1899d0852)) (q (w 0x1b6c4168ac1105e 0x1b0c36483450ff2 0x10a601f888b058e 0xb0c1f481471aa5) (w 0x33f47a489bb06d6 0x25cc4d3807904c6 0x2d5c17486570c82 0x10a41278e7106c6)))) (q (q (q (w 0x20bc3d1877d0826 0xd143fc80190db6 0xfc44589af0d86 0x3bf41254413858e) (w 0x15cc01f888b12e6 0x1514720882f0efa 0x89c591803d133a 0x10a6163841306be)) (q (w 0x33f201cc6450071 0x163c6e5449999be 0x12961ae83b30da6 0x86426acb3310cd) (w 0x32c4656803f1116 0x269c252899102aa 0xa3c4b980790932 0x222c21487f90f76))) (q (q (w 0xd741af8227007e 0x37c23883fd0826 0x33da214c2c7120a 0x382252cafb1e12) (w 0x83443388cd0662 0x37fc8ba40e18432 0x264446681c50da6 0x50c0aa814d0e56)) (q (w 0x12644d380e1094a 0x18042ff85f90bb6 0x151c4b9800d084a 0xd9459187f9051e) (w 0xecc656803f1116 0x2d5c1af82270782 0x11c41fe841306ba 0x10a4163890501be))))) (q (q (q (q (w 0x1eec01e854681c3 0xff4209835f01c2 0xb1c48280df08e2 0x289c4b940e18852) (w 0xfc44580e100f2 0x37c23883fd0826 0x38621482c7120a 0xa3e7f48fe30025)) (q (w 0x18407e88d70f75 0x5341068d03092e 0xfc445886f119a 0x36c4456800b08e2) (w 0x269c13186c31376 0x82a209c9050da6 0x53446680cf0b9e 0x2d5c07e84970286))) (q (q (w 0x1264113835b06be 0x1b4c4d3841312e6 0xfc44589050d86 0x22b41fe847101be) (w 0x125a209c0e11b62 0x383446680fd029a 0x104c70d828f0b9e 0x24142af8db1115a)) (q (w 0x11c406f803f1116 0x1cc26a441381c2 0x3d7a214c03f1116 0x31c292807d0686) (w 0x3f446688670f76 0x6746e28aa10432 0x3904417874f0852 0x143c4d38039133a)))) (q (q (q (w 0x222c0aa83fd120a 0x2c2098991007e 0x233201cc0df01c2 0x554658820d18ea) (w 0x25cc01f888b00f2 0x264423889050072 0x401201cc0df0826 0x22b409c835d0686)) (q (w 0xe61fe8039195a 0x1f62f586411b29 0xfc4458b711321 0x3866d886db07b2) (w 0x219a1fec1bf19b1 0x23346988413867a 0x16cc0f1841907fa 0x26440aa80e11d86))) (q (q (w 0x32b445681391b62 0x11c401f888b120a 0x467c17c40e181be 0x26ec1f7814d1962) (w 0xff62af8f9285f3 0x14dc466820d05f1 0x11c401f888b120a 0x1dfa070c0e101be)) (q (w 0x5a44db42f987d2 0x155206fc0df0072 0x5a6369846d0ace 0x150c2a3857908a1) (w 0x125e2d58b148853 0x3a0a24cc3011dd5 0x35f463f44a58bd6 0x17ac15f8aab09ab)))))) (q (q (q (q (q (w 0x191c2f58ced094a 0x301a252cf0f09fa 0x28744ba41a38346 0x143e36c89f889e3) (w 0xac00d458f946e 0x45542d5c2bd062a 0x23d43158b6d12d6 0x1b9432a89690cc2)) (q (w 0x143c2c7892709e2 0x14ac4b344f1943a 0x15d44b28a310a1f 0x6541138e3a8b1f) (w 0x216454b8213052a 0x259486b868f0ce2 0x1de43a686910a56 0x98c3cf87a11082))) (q (q (w 0x171c47a85fd15ea 0x1b0c31586610caa 0x163c37086e51466 0x25ac4ba88bd029a) (w 0x2d1c36c887b124e 0x2d6c27789f707b2 0x13c41d88b7b16d6 0x215c8c581a88b8b)) (q (w 0x176e039878a8353 0x176a2f0c2631cb1 0x19a416489d91b1e 0x94021801b052a) (w 0x8c431890a7057a 0x10c1b9402584c6 0x27b43c88ee28087 0x25ac0128968857b)))) (q (q (q (w 0x21ea164c6490caa 0x6522edc6d913f6 0x143c4b245f98426 0x172c10988bc8bfb) (w 0x2a5c6df80fd032a 0x2c2c779854310b2 0x27b444e85b30bc6 0x1e844b48a4b0e9a)) (q (w 0x98c1b580250f3a 0x2db4022896b12e6 0x23d40aa852b12ca 0x2dac878858f1c96) (w 0x101c2e284f10bb6 0x17fc70e89668bff 0x163c72588f50592 0x13c42e285db080e))) (q (q (w 0x143a164cb6b21e2 0x259451b850f8ad2 0xb2449386d11686 0x2d1c4c442c996d6) (w 0x171629589848b1f 0x6a2ffce511452 0x180685386310de6 0x3e641a981930529)) (q (w 0x5443d1877d0e6a 0x464441783e9028e 0x64e13186db1eba 0xbf20e0c5cb0381) (w 0xbcc34a826705de 0xbc415842ef87da 0xac61b583690706 0x80a179c46b093d))))) (q (q (q (q (w 0x1a3a101c2070a06 0x36ec047843f0482 0x148c59f83390cc6 0xdd48c389fe811f) (w 0x9067f086d719a6 0x1a3a17ecc832169 0x11b469c443f89ba 0x2e1c2e0446b8c96)) (q (w 0x12b425b85cd121a 0xb8c35c86a314e2 0x2cfc7f083f90822 0x3cf2208c6d70a46) (w 0x1b5c208841b064e 0x11ac36b82fd156e 0x23e2b3808f0a46 0x2adc047841116b1))) (q (q (w 0x23e291856708d6 0x21320b7c33302dd 0x104617b82fd8a56 0x192659f8645a2ba) (w 0x2da2329ca15011e 0x152423e802d0c96 0x148c00785a31e72 0x152622185730016)) (q (w 0x2332234c4691f05 0x358c2f346698e22 0x11a400586998a46 0x11a62b984430a92) (w 0x1ac64458711142d 0x2a840ce8f251091 0x19a446746eb829e 0x1b6c417874f0dd6)))) (q (q (q (w 0xb40c586b100c2 0x2346b08b3f05ee 0x34e404484a10c56 0x378c221854908d2) (w 0x17a2044c5230ae6 0x3d02234c5e70b1a 0x17144c945498226 0x194c04486488b1b)) (q (w 0x14ac44f4089811e 0x3f341d8408f9142 0x19a676d8eb68ca7 0x2a8477046b1967e) (w 0x1bc638888ae8dd7 0x1bc2379cb7b0761 0x1b6c417874f0dd6 0x233432988ac8dd7))) (q (q (w 0x20bc3a786eb01c2 0xdbc31580610db6 0x2cfc7c1849f0942 0xdbe6f685730a46) (w 0x269c4ce8b550761 0x44da070c0e1120a 0x270407086f30e22 0x198c32586db104e)) (q (w 0x10942208a730c56 0x358428084fb06de 0x15cc2918b3f0bce 0x144027837481c3) (w 0x192407086b086df 0x39ac7cd81aa81c3 0x3e4388888b13fa 0x15cc29b8b3f06ca)))))))) (q (q (q (q (q (q (q (w 0x3e41d090c281f3 0x192459f86b101c2 0x19242b9852308d2 0x127a070c08905ee) (w 0x61c0bf8c170842 0xe8681887f881f3 0x5fc5a782590869 0x4a329c6d70ace)) (q (w 0x159c0c38fe913ce 0x194c1d046b18dae 0x22407086b1167e 0xe862b38cf281c3) (w 0xfe466c86870f55 0xde425683f51fc2 0xe84257834902fe 0xe8636b85230c1a))) (q (q (w 0x284459f90f7134d 0x5fc25746878ace 0xe861d08687030e 0x1922343c33d01d1) (w 0x22407083a1142a 0x38638889748113 0x22459f83a192e6 0x192616d8fe08113)) (q (w 0xec2358ccfb0761 0x1b3435e46eb9a2e 0x290a386c6410cfa 0xed45da4729830a) (w 0xe2395c32719b2 0xe64c8915d017a 0xbda05ec03f1115 0xb425a473b808a)))) (q (q (q (w 0x1d6e02289868e7f 0x20ca3b0cd6710f9 0x112c007477f8ad2 0x1e1638989848897) (w 0x17c2132c26512c9 0x17a23c8c92d159a 0x16e438247998a3e 0x1d1c2cb8e288f4f)) (q (w 0x35ba3d4c19f18a6 0x3d4c49e47ab8256 0x314a3e4c943127e 0x3d4c4ce47cb8436) (w 0x1fae38984ca8fc3 0x7fa3e4c7c910ed 0x3c77785b70166 0x9944bb40b38382))) (q (q (w 0x16dc2d3800e83ff 0x2ddc4008ab484cb 0x148c53a45a78462 0x227c09a8c5c9027) (w 0x3e607c8a109033 0xa92426c2e30d1d 0x1532428c2750642 0x21fa0b1c16308ba)) (q (w 0xd741d8445d9642 0x21ce3ad899c86bb 0x21e647a842b11ed 0x996132904b0841) (w 0x2ea45ac1551a89 0x2ee07480e305ae 0x259c014c029130d 0xe561c8839485af))))) (q (q (q (q (w 0xdaa2dfc5bf1469 0x292c4e788570322 0x1e458287750ee6 0x385c4e88fa48323) (w 0xb2449e48e5829a 0xc84845885091d3 0x4432428c2b304ea 0x27b2476c1130e8e)) (q (w 0x36ea480c10b217a 0x29c418282b30d1e 0x24262918d3b157a 0x30a44b2850f1c95) (w 0x168c2a0450f96d6 0x19b610d866c9217 0x1e62486c6cf1699 0xf041d8490f8b6e))) (q (q (w 0x435c71587d48783 0x213a459c8b31eee 0x8344e380610d0e 0xeb407e8c3e909f) (w 0x322460583b11a1a 0x140c449884f10e2 0x144c77985e70b66 0xb2422d83ef08fe)) (q (w 0x241c2e38b4711fa 0x23bc52388f902c2 0x15d46c688b31b6e 0x1502427c5fb120a) (w 0x17a46e68893a2d2 0xb2423f884f2002 0x1f42427c5751b1a 0x1f4642788f71462)))) (q (q (q (w 0xec2427cb9101e1 0x2f0c1d848b39912 0x10cc11b8d1891fb 0x24460b981aa8867) (w 0xec2489c33d1ca5 0x43c0cd49179892 0x5341e8491980de 0x17dc1e280b8923b)) (q (w 0x27b21e2c4b1092e 0x44d224bcc8b1406 0x272490cbcb173e 0xec24b5c0e91aae) (w 0x4e41d849d19b62 0x2e4444887d48273 0x1dfe3bf85691123 0x27764828713120d))) (q (q (w 0x1dfe3e888f10efe 0x23c447c804513b9 0x29a23bfc77f0fa2 0x20cc44847d18a3a) (w 0x240c4838711120a 0x18ac11248918efe 0xedc1d88cd917e6 0x32ec38283970786)) (q (w 0xede11185b50d06 0x13b463b85971ff1 0x21c447f8cbb0787 0x16e42f248ff89ca) (w 0x209c3a78a0911fe 0x248428986db105e 0x2cfc47788f50b9a 0x209c1cb8e2891df)))))) (q (q (q (q (q (w 0x44c36d887917e6 0x35a41d888fb2272 0x1f5437385a5147e 0x1c5447883b711de) (w 0x15ac438856711ea 0x240c448855f11ee 0x11447c89070efe 0x1dfc4818f6b120a)) (q (w 0x4ae09583b0876f 0xec23bfcc1f0761 0x2ba41d84345868a 0x21e632086bc8fab) (w 0x23f2448c1611739 0xf2c1d848ef875a 0x8fe11f83b08797 0xec247ac9cb0761))) (q (q (w 0xd7c1d8435b86b6 0xdf61be83b086bf 0xec247bc9bf0761 0xefc1d843b38766) (w 0x4ce09983b0877f 0xec21b0c3610761 0x27941d8436386c6 0x4f61a5813c91f7)) (q (w 0x50209ac1350761 0x48c1d841418696 0x47e08f83b08247 0xec2093c1270761) (w 0x4ec1d8412f825e 0x91612283b08277 0xf5a1a0c3410761 0xd0c1d843d78696)))) (q (q (q (w 0xee61dc83b08687 0xec21ddc3bb0761 0x9341d84247848e 0x93e12783b0849b) (w 0xec2128c34b04a1 0xf341d843cf879e 0x23f652283b0879b 0xec247fcacf0761)) (q (w 0x2b6c1d847fd8ffa 0x272e54f83b0937f 0xec24eecb5b0761 0x308c1d849df9766) (w 0x27e659e83b093cb 0xec24fdcaed0761 0x2a741d849fd963e 0x28465b183b093ff))) (q (q (w 0xec250bcbdf0761 0x2ccc1d84a2397b6 0x28ce5e383b0944f 0x300251acbc90761) (w 0x31a41d84a3b8696 0x6f60de83b0947b 0xec2520cc2d0761 0x2f041d84a4396be)) (q (w 0x29a660d83b0948b 0xec2492c9250761 0x349c1d84a6d991a 0x29d65fa83b094e3) (w 0xec24f5c9eb0761 0x32f41d84a9d995a 0x2aae64c83b0953f 0xec255acd430761))))) (q (q (q (q (w 0x100c1d84ac597fa 0x2b1e66483b08807 0xec2565ce370761 0x37441d84a6f94de) (w 0x28fe51f83b0959f 0xec256cce3f0761 0x23441d84adb9b7a 0x2ba673a83b091a3)) (q (w 0xec2576cdfb0761 0x2bf41d84a219442 0x14d629a83b095f7 0xec257eced10761) (w 0x360c1d84aff9d36 0x2c565b783b0960b 0xec258fcd0f0761 0xd2c7914b239aca))) (q (q (w 0xcfe19f83b09667 0xec259ecec70761 0x3e241d84b4b97c6 0x26b64d683b0969f) (w 0xec25abcf730761 0x2f941d84b5ba02e 0x2d8e1a58fc296bf 0xec25b6cfdd0761)) (q (w 0x28e41d84b6fa036 0x2dce7e983b09473 0xec25bbce390761 0x41041d84b7b9896) (w 0x2e1e82e83b09703 0xec25cbd0b70761 0x37a41d84ba3989e 0x2eb61a58ea69753)))) (q (q (q (w 0x43f252aca550761 0x2ab41d84bb18696 0x1ede3db83b0955b 0xec25d9ce710761) (w 0xd2c2d44bb598ea 0xf4e1a583d28b53 0xec25e0d0490761 0x1eec1d847c38f86)) (q (w 0x2f0e69e83b08f77 0xec24d0c34b1341 0x1a241d8403b8076 0x196e32d83b08d13) (w 0xec248fc34b123d 0x11141d84bc797de 0x181630283b0888b 0x60a4bfc97f0761))) (q (q (w 0x2b541d841838696 0x1cde39b83b095ab 0x79a5e4cfaf0761 0x12541d841e78696) (w 0x2b8e57183b0892b 0xec253fca7f0761 0x2b441d8403f807e 0x2f605e83b095a3)) (q (w 0xec2277c4ef0761 0x137c1d84bcfa072 0x161e2c383b089bf 0xec201cc0390761) (w 0x20641d842c7858e 0x37e06f83b09033 0xec203ec07d0761 0xd2c42843b18f56))))))) (q (q (q (q (q (q (w 0x1eae17b898e8697 0x129a428ca531301 0x1262918e4f0092 0x1e1a529c1511e89) (w 0x1d0c0b283e707d6 0x2072004c0090e4e 0x3b8a0b2c18102f6 0x27644c6474380ea)) (q (w 0x89c8a7498d86d6 0x1af4267860a93b3 0x43c89144cf8cfe 0xd9c1f4898c97b7) (w 0x25da4c6c22f0452 0x23044728bdf8aea 0x26444f688a11716 0x19544c98bad0dca))) (q (q (w 0xa2c78882c91676 0x261c5d68b3a97c7 0x3ec44f688571322 0x33944608b8b1142) (w 0xb2467e8773139e 0x2624131828b031e 0x31425d6cbe3168e 0x19d42cb8d810fce)) (q (w 0x2302380c6ff0e02 0x33f23f3cfef1e42 0x1e544e78779131a 0x98c5d6898d8f1e) (w 0x2d1c4c4898b17c7 0xd9c1ec8a7697cb 0x273c4b38be511f2 0x21725f7ca290f1e)))) (q (q (q (w 0x96c3a182a5178a 0xce43cb8bef0e9a 0x28a45f288f90cc2 0x3fbc4c84bc592ce) (w 0x2f9447c8bc513da 0x2f1645089671452 0x22d41f7820d13a9 0x22847d88bc51182)) (q (w 0x463a4eaca29031e 0x2f7a5e2c19b00c2 0x1e843a68bc50226 0x230445a86e51c2e) (w 0x23e45c586610672 0xb2423f8be513aa 0x1f9c47c4bc59452 0x264c7a688a117ca))) (q (q (w 0x25dc370857f12ce 0x2cec4c347e79686 0x359c4c74bdf978a 0x3c8a04be585ee) (w 0x14ac4604bef8026 0x189a5fec8bf17eb 0x2622600c2631a42 0x306e4288c178a56)) (q (w 0xd8260fc5671a0d 0x72a611c3430772 0x342c2f441cb8b22 0x357c2b39021172a) (w 0x20fe2af883e9853 0x472615ce8f0b35 0x331c4b8411d8aee 0x17d43cd8368985b))))) (q (q (q (q (w 0x1a4393479b8462 0x1ffc37b4c3b94c2 0x3aa44a547ff8be2 0x38b44a6843b1fbe) (w 0x311e23f80889887 0x257a624cdb71371 0x159c6798c471b9a 0x28543294c479b6e)) (q (w 0x41d44dc4c47988e 0x310c7ef8c371897 0x311c3298e2d0876 0x310c7168c348ca7) (w 0x311c6218717188e 0x10ec6218fdf1896 0x280221dcc471c5a 0x35c42b3800f0b92))) (q (q (w 0x20c221dc43b0dae 0x29f43fc4a019b0a 0x15b44af871114fb 0x159c679843b102e) (w 0x1d7449b443b8ca6 0x155c07a80148ca7 0x37341e9813d13ce 0x3d650a85670d7e)) (q (w 0xa3c0c482591151 0x2f4400945578ace 0x1d76237856713ce 0x107c3ae85531c69) (w 0x159c2ab8dcd0a82 0x156221dca150876 0x279c00a85c901ea 0x159c00887c301e6)))) (q (q (q (w 0x173c71a40f5942a 0x1d7207ac0f50876 0x4842a0841f02ee 0x10ee50a85671e6e) (w 0xfbc3cd8ab110e1 0x220443a886d111a 0x154e3068889227a 0x150c21d8ded01e9)) (q (w 0x357c00a40f58ace 0x10ee07a85af0b46 0x26922abc713134d 0x1cfa3aec9a721ee) (w 0x14fe29f84a11df2 0x1d7239fc7111339 0x20e42b680f50b62 0x37c7c8475d8ace))) (q (q (w 0x1cfc38889050bc2 0x17843dd40dfa1b6 0x1cfe49c899f120e 0x232c48183ef162d) (w 0x1cfc06f89351336 0x154c38880bc81bf 0x109406f8889111a 0x13c29f84a11562)) (q (w 0x3d42d881890016 0x15842b685230876 0x119c2e689e70286 0x35c436b86c30ace) (w 0x27a425a40df8eba 0x21bc250c4670a7e 0x10ec07a856701be 0x128206fc5cd0a46)))))) (q (q (q (q (q (w 0x37c348910f00aa 0x279c291843b01ea 0x37e23385670b9a 0x173406f84750941) (w 0x148c21d80f50ace 0x37c3348ec081bf 0x16c42d185af0ada 0x16d421a40df81ea)) (q (w 0x15c467840f58b4a 0x44c4417443b9302 0x11438b898288cf 0x12e47138ef488eb) (w 0x1fe2250c0df1b72 0xdd48cc82830242 0x16c1438937206a 0x15dc0b883751736))) (q (q (w 0x260c46689371116 0x318c49b453f808a 0x154e4c188cd1322 0x24fc45c8c6319f1) (w 0x32044f74561967e 0x12e45ff88331de6 0x157c77a80df0b62 0x1584494892b1246)) (q (w 0x3ffc23845538aa6 0x14fc65b89b48ac3 0x24dc4a68fff0112 0x11c229fc553008a) (w 0x233449b853f1f7a 0x11c62a98045129a 0xdc42ac85670e51 0x61436b8c0d1ada)))) (q (q (q (w 0x1e44b943718b9e 0x1564445856718d6 0x24148ae85cf1aee 0x1b5c0c2856106e2) (w 0x45744a688cd126e 0x11c47da83718a6e 0xafc1a383788a7f 0x154e60281850dae)) (q (w 0x31322b0ca0d1245 0x158478f855d09fe 0x82c36b85530d0a 0x248c60281850b9e) (w 0x14fc45c853706e2 0xfb417682f108e2 0xf6417483e307e2 0x3cc4148f9085db))) (q (q (w 0x157c70d8baf1d6a 0xdc65a3894b0da6 0x252c1b884b91f21 0x21521b8c94f168e) (w 0x31fc49e83d10f32 0xf465a3894b1172 0x10941f8cef51ee1 0x38c44168ac1091e)) (q (w 0x24f4478911500f2 0x2d1c4a5894f01be 0x157c0a1855b08aa 0xfc44a544718da6) (w 0x21521f8c94f168e 0x123c03080750606 0x1094224916909b6 0x1b6c4168ac107e2))))) (q (q (q (q (w 0x11c425289430c72 0x156c6f7892308aa 0x24f43698143029a 0x31fc2e788b901be) (w 0x252c2af88390b92 0x37c1e84303968e 0x172463f85af0b9e 0xc0e181855f1072)) (q (w 0x252c31c84d51285 0x24f42e48303168e 0xdc42af883901be 0xcec1128f908607) (w 0x19345a3894b1986 0x2ec459b8dd286e3 0x1c1444c8f1f072e 0x3e4453c85bf0d06))) (q (q (w 0x248c089851d0c9a 0x31fc1b88aef161a 0x173c45c85cd0b92 0x252c181893f129e) (w 0x3e421b8c28b168e 0x2d1c4a583710b6a 0x17342e48c7f129e 0x252c2da8f7086e3)) (q (w 0x172463f894f168e 0xc8c3db43d18b9a 0xf44388894d044a 0x2d1c4a5864d06e2) (w 0x17342e48c7f129e 0xf460a6896086e3 0x250a1f8c94f07de 0x252c31d9115225a)))) (q (q (q (w 0x3e2224c8f1168e 0x3e6325856708d6 0x1c4418a82251299 0x252c4ad825b18d6) (w 0x52c7c74471968e 0x19fc3058fa5044e 0x250c212842d0076 0x11c422a8d75091e)) (q (w 0x183430e87f701da 0x2b04417877d0e9e 0x1e44a786db105a 0x248c28e80f9127a) (w 0x172463f844907e2 0x24fc2e685cf1172 0x23c45a3894b0606 0x313437e40ed86e2))) (q (q (w 0x1c442f8894d0cea 0x1b142f589431572 0x252c36d88271382 0x5147c744a5968e) (w 0x182c7d282270296 0x250c212803b0cfe 0x115400c8d75091e 0x1d3c306847101da)) (q (w 0x20b4560882f0efa 0x129449e80790db6 0xfc4491851d01f2 0x173c45c85c918fe) (w 0x23c42248b471296 0x24fc2e6894f06e2 0x4340cd40198606 0x1a0c382814b0812))))))))) (q (q (q (q (q (q (q (q (w 0x253427387c5189a 0x1f244a987111aea 0x1e400c86411286 0x251c28e80f9127a) (w 0x13040c7860d0a96 0x31fc47883f11246 0x1d3c2e788b90b92 0x1b6c4168ac1105e)) (q (w 0x253c1b885cd0892 0x2d1c4a58303127e 0x3b6757835e8033 0x119a07cc6c306bd) (w 0x148c5c7414584c6 0x98c4a7871d1172 0x1b6c41787a30ace 0x45620a5c8770c6a))) (q (q (w 0x254404d851f0162 0x6bc70480d911c6 0xad4159856b04b2 0x1b5c4af83491f1a) (w 0xc0e0f5847f02f2 0xc0e181856b1ded 0xc0c0bc856b1735 0xdc6294896a8607)) (q (w 0x14ac49a8303131d 0x39f40f983668607 0xb4401081b714c2 0x1cc408c81d903aa) (w 0x7ce2978deb0f2e 0x7b60f681ef06d1 0x7be130815d06d5 0xb4405187210e71)))) (q (q (q (w 0x83c0f681d703de 0x14ec0f9842d084e 0x31543ce852f0dee 0x1fa4398859f0232) (w 0x37ac39a883b0f2e 0x12dc2e08ef28147 0x424c2f441d7895a 0x3e437041ed9722)) (q (w 0xeb4834899083e7 0x1e745258351072e 0x23e435f826306d6 0x2d1c4c4908d0dc2) (w 0x6a481b88f887e3 0x2d1c4c483f1130e 0x25dc5f2892b0b06 0x4a40988bcf1142))) (q (q (w 0x6c40a18be701fa 0x160c4a08be51736 0x10ac2d343f18016 0x119e2c181b08893) (w 0xe9445087a71321 0x259a238c3970746 0x20047a884a596d6 0x1cbc4c38f7d0f2a)) (q (w 0x4c45e788a112ee 0x23e423380fd0252 0x4a600583f1206e 0x25dc788842b1431) (w 0x359c495854503e6 0x1842c18b471312 0x23e4018802f005a 0x261c04689670116))))) (q (q (q (q (w 0x2aa2094c1290e5e 0x1de44008295003e 0x11c444d87951eb6 0x18c413190a70cea) (w 0xfc66b3892a803f 0x262447c8f11003e 0x263c81b8987168e 0x160c36186e0803f)) (q (w 0x13561f08c0088cf 0x136e35686fb0bd1 0x273c18a82112221 0x34454486b91182) (w 0x136c37e85850a26 0x98c1f08ac7072e 0x1afc26a86911142 0x264226ac98711f2))) (q (q (w 0x1b9437084d50e26 0x119c1d887bb179e 0x160c5a38989206e 0x7c1f889930252) (w 0x1cc41c2401f931e 0x1a4c5b38b410142 0xba433b85891802 0x166c3ff8b7f19de)) (q (w 0x167c28e885d072e 0x3f426f835b0856 0xf644bb81d721f2 0x22cc3dd88c104aa) (w 0x2ed44ee84ef11f2 0x23d416488a10b0e 0x2e5c37089910d86 0x261c09485831316)))) (q (q (q (w 0x2f944958b471312 0x2860c7845d0c56 0x28481b85ab11f1 0x24ac4c38b471312) (w 0x250422e862b17ca 0x264c4c7818f003e 0x7ca00fc98f0e5e 0xb6422940a19b32)) (q (w 0xb661a18fac8253 0xd721c2c2f7003d 0x2d0c01443b1868a 0x1eac47c82c91676) (w 0x225c1d6893687e3 0x127c040842088bb 0x10e432b85230952 0x20622088d30af6))) (q (q (w 0x10e632b84411f01 0x5414d84fd0d75 0xbc16f813d04a2 0x1b0483686031bfa) (w 0x148c32b80810882 0x119e46b85af22f6 0x457c6f3802f15ad 0x16bc23386990bd6)) (q (w 0x37c21c88d722f6 0x10e40c18dfc8873 0x10e622085410102 0xbce009851105e5) (w 0x10e621c85b31b59 0x195c233c4211f01 0x135622084391786 0x1354179851b11cd)))))) (q (q (q (q (q (w 0x195c21c89eb0882 0x2c0445a892a85e7 0x15cc8bd82f28873 0x17602e805e85e7) (w 0x39202fc12706bd 0x98c82840e5887a 0x43d44ff443d84b6 0x1356022898e8883)) (q (w 0xa0226dcfa9027d 0x166c61583250192 0x57c87d864e8503 0xc961cb88ee82bf) (w 0x443226fc6d11525 0xec24a44ef8226 0x14462b58e7a89ff 0x11ea28dc24f153d))) (q (q (w 0x1b3c2b4890d1fd2 0x177c28c8ede8a7f 0x12dc29f45198aaa 0x109c6d444b7968e) (w 0x14ec013823b0a5a 0x209c50481130a92 0xd9c0238368804f 0x3be08d80ee808f)) (q (w 0x4192165c2cf0595 0x2992167ca09069a 0x35d21a6c19b003a 0x1c1229fc49309ce) (w 0x1cd46f54553879e 0x8e608682388aab 0x3edc42985b51615 0x8340cf8c9100e6)))) (q (q (q (w 0x159c4198b3f1abe 0x15861f781448ab7 0x1d3c2ad88751106 0xfcc52d86db105e) (w 0x2cfc21283b70412 0x3eac0a288828ab7 0x10ac36d88810cfa 0x21d443d83ef0c7e)) (q (w 0x1e469f4145884a 0x5141068aeb124e 0x1e44934145876e 0x161e1068bd91922) (w 0x11c1ce81571f31 0xfbc6f5835306d2 0x2cfc2ad8144808f 0x2cfc1b38874828b))) (q (q (w 0x1a631f80688ab7 0x5142c4cc7d10d9 0xb4c5eb90688b4f 0x428c20e885f0d16) (w 0x45322d5c9a3174a 0x3de22dfc68b049a 0x1c6c46287650326 0x14a452981470e1a)) (q (w 0x212c45b88c71186 0x27da2f8c19b167e 0x14322dfc6430b7e 0x2b344cb8ccf09ca) (w 0x165c2da85a50b7e 0x2cfc2128de519fe 0x193e321842b08fe 0x217c36685bf0831))))) (q (q (q (q (w 0x10ac21286430c9e 0x1cd42f885cf0b56 0x864417874f0efa 0x10ac2168bd90db6) (w 0x10941db80790c7e 0x21622d5c5a7028a 0x29322dfce5f0432 0x357c5f785f18b6a)) (q (w 0x230c46280250c86 0x159c10483f31066 0xedc63e88b7117a 0x51459f8407084a) (w 0xac2012c5ab0b4e 0x2fcc417820d0f46 0x53436d90911922 0x357c5be8c84828b))) (q (q (w 0xbda104c5671066 0x14ac00f82b18a56 0x19a640586108b4f 0x2df42b3883314ad) (w 0x1cec349c5671abe 0x1ab61648f8a8d33 0x1a4e23f86930d32 0x1a4a34ccbc50fcd)) (q (w 0x16c477946939a0a 0x1c342af873a8e1b 0x1c342ba855f09aa 0x25c46cd898e8e1b) (w 0x1ce60d0873a8e53 0x15722c4c3ef0b11 0x220c39fc6d308e6 0x16241b4814306e6)))) (q (q (q (w 0x1e8c38687550b9a 0x223439c83b7105e 0x37dc5b145898e72 0x36046a8867503ee) (w 0x16743ed40ef81de 0x8ec0008c770b32 0xe741d487250eca 0x21ac5b18deb2122)) (q (w 0x28244178735110a 0x396c0fbc6db104e 0x139417780ef1102 0x20bc39a87a3110a) (w 0x297c41389c11412 0x1624145882b104a 0x1c3443e86db111a 0x3be39c869310f6))) (q (q (w 0x40bc1b382ed03ed 0x187c31286a104b6 0x1bbc44085eb0c8e 0x1b6c41787a309ca) (w 0x3e5c6f541f78516 0x8ee215886b16c6 0x7dc11d85b91ff1 0x3bc44186d308e6)) (q (w 0x28244e08589111a 0x1b6c41788270e6a 0x173443e869310f6 0x3be38687390eaa) (w 0x18cc4408b9f1105 0x21ec3aa80ef0c72 0x3be38686930e72 0x1d540fbca311111))))))) (q (q (q (q (q (q (w 0x33c2077c0ef0e1a 0x1c3407781a10b4e 0x3bc0228bde81df 0x44a2176c70d1f16) (w 0x84c45588650b72 0x232a177caef041a 0x26e4177858998fa 0x1734518898105df)) (q (w 0xbb6077870d05da 0xbba312ca311335 0x1c347c589810b9a 0x28c434c42ef81de) (w 0x26c44c246478a56 0x25dc04780ef0e1a 0x1c343238a311e9a 0x13e234cc0ef05de))) (q (q (w 0x10c2b4814307b2 0x3fbc1db8cf10bc2 0x191c34c8851117e 0x3bc38682ed05de) (w 0xbbe3868a1a85db 0x215c18a8ac31e4d 0xbbc1db80791eae 0x1cd43be870d117e)) (q (w 0xbb431c86db105e 0x385c4c242ef81de 0x20bc3d182ef09f3 0xbb407786390db6) (w 0x27cc6fb42ef8e1a 0x191e38682ef0dde 0x18cc113880912f5 0x3c9c44f81451622)))) (q (q (q (w 0x3bc20386ef0c8e 0xbbc4bc897d05da 0x31f445f42ef8e1a 0x1072177c70d05de) (w 0x144c33e86cd219a 0x338c65f8a988c8f 0x27042158237059e 0x265c1e14237904e)) (q (w 0x1d3c50484ed046e 0x2fcc848882f104e 0x191c2e681130db6 0xbbc15884e501de) (w 0x1a6c5f042ef85da 0xf0e315913f2256 0xbb4349864705de 0x84c88985e485df))) (q (q (w 0x22f45998aef0b72 0xac42e6897518fa 0x3bc17682ef12ca 0x3be34983650e1a) (w 0xa9c2948b290d0d 0x18414883b7066e 0x21643a682270ef6 0xfbc10987a114f6)) (q (w 0x44c3158aef1c2e 0x3bc4ba88bd029a 0x892148cc7d0d26 0x36fc86c82eda256) (w 0x1144b3855f1066 0x17ec4b842ef8c56 0xa4443d42ef85de 0x259429589670342))))) (q (q (q (q (w 0xa46077869305de 0x1694177c34b0519 0xce41128639199e 0x18ac148863f076e) (w 0x894349825701de 0x18ac31f83b70672 0x16f47dd42578522 0xce41128257227e)) (q (w 0x18cc31580ef0d26 0x95e148863f076e 0x346a1a5c1c90eb5 0x157c419889505da) (w 0xedc12b834b1dea 0x3bc349863f0c72 0xeda12bc2910c56 0x18f437e89a51cba))) (q (q (w 0x266c6a683c70c5e 0x2afc419889512a2 0x16c477a84b90abe 0x2d1c7dd42ed8c56) (w 0xbbc4d2434b92a2 0x18bc1a585a5096e 0x1a4c077829104ae 0xbbe3158339044a)) (q (w 0xeda1e3ce1d1335 0x18ac1e3863d05de 0x113a177c2570522 0x136c37382250896) (w 0x19f484986fd0d9a 0xbb431582ef16ca 0x1a4c077829104ae 0x424c8d5813e85db)))) (q (q (q (w 0x16941a542ef9f16 0xedc09f86370b6a 0x724654413f8c56 0xbbe31582ef027e) (w 0x17fc5fe89b113a9 0x3d347288755011e 0x1a4c59085fb1fde 0xbb426a82ed0c56)) (q (w 0x18f43ad444b84ae 0xbb4177844b076e 0x3bc349829104ae 0x21fc5e283f084af) (w 0xa46022898f003e 0x7c43f8bc51ca1 0xa460228291131e 0x2542176d1791f15))) (q (q (w 0x88c82982ef8b92 0x83410988ab10ca 0x22244c080ef15de 0x26e42c482910342) (w 0x1ae430c8ba087e3 0xf4c46f8683044a 0xf2419389510306 0x128414688331052)) (q (w 0x424c1f884b90abe 0xa440d080ef0d26 0x21aa146c2911462 0x3ca4417887d0aaa) (w 0x2d8c43e42918db6 0x1c141cb83511e4e 0x1cd42da86830446 0xa3412b86db105e)))))) (q (q (q (q (q (w 0x3cb427c88be8447 0x230a1f8ce8b10fa 0x209c4e088bd1b02 0x25b460989968897) (w 0x19d4225814509b7 0x101c3778705145a 0x44c41389c10d26 0x20bc39a89c9072e)) (q (w 0x112e14682570db6 0x16943e3814517dd 0x3bc20386ef0896 0x516089828d04ae) (w 0x1094215914f0fad 0x436400780150026 0x112e2cb85a50a76 0x1c142f286af1925))) (q (q (w 0x5142e7844b1a4a 0x44c5698397044e 0x1cd407786931392 0x1b6c4138a09105e) (w 0x8ea0a2c28d04ae 0x1b9c6b488811bf2 0x51443d8eab0b4a 0x20bc39a80ef0d26)) (q (w 0x1b6c41389c11412 0xfc4158828d04ae 0x1b6c41787a30446 0x1ce4146825701de) (w 0x5409e4145851a 0xff441490d70792 0x45e425c855f0942 0xa340a2804505ee)))) (q (q (q (w 0x10ac4cd40ef81de 0x16d48148704828b 0x29140998cf08447 0x8ee07781a10b4e) (w 0xedc3158ba91865 0x291212bc9650c7e 0xedc03c819b01fa 0x3b0c5bb887d12ca)) (q (w 0x28c44c082570476 0x1a4c077864319e2 0x53432d88be84af 0x3bc11d887d04ae) (w 0xa3602287aa84af 0x1a0c516881f0aea 0x190c6dc86930942 0x95e12b80ef0b62))) (q (q (w 0x1afc2e688390a31 0x25c421587a88793 0x2c6a1f8c99b1112 0x542108eb5150a) (w 0xf24341828f001e 0xd9451f87050d7e 0x3bc11d86430d26 0x834575428f9066)) (q (w 0x2fbc225c10d0793 0x17347ec8eab190a 0x16e4419823b04ae 0x3cba250c28f0b6a) (w 0x2e4400980150312 0x20cc14785b50942 0x6261b286930476 0x2a5c086863f1389))))) (q (q (q (q (w 0x3f6475590d91dd2 0x2e4429483b72126 0x28c40c48b8f16ee 0x1a4c11d825701de) (w 0xa3c2da85b91066 0xa3e21588808313 0x26e4250d00d0791 0x13e644488ab1196)) (q (w 0x403228cc0ef16ed 0x15722aac0fd1746 0x4d44a884f3191e 0x14d411185e50d7e) (w 0x173c2dc88fd1746 0x84c10c88cb1156 0x1e4321855507e2 0xedc51889711112))) (q (q (w 0x15560778afa87e3 0x162607786431459 0x18241278c8f09f1 0x1afc36286f90aba) (w 0x276467e44f99772 0x109427c8473134a 0x165c2eb90930a76 0x1d2c50487790b12)) (q (w 0x22ac10c819f0e8e 0x1e40c486430aaa 0xfc41db89711112 0x95c28c8a3110ca) (w 0x13e634980ef0476 0x1384172851b0171 0x403457185b91bee 0x21941f884f901fa)))) (q (q (q (w 0x8ec12b85191462 0x4fa172c69301de 0x18f41e389a5173e 0x25c41db862b0c6e) (w 0x357406682be827f 0xb9c56a40cd895a 0x1ba419880cd049a 0x93632186ff0d8a)) (q (w 0xf644fb8ddd1195 0x4034126868b082e 0x14542f285b91156 0x95c29b86430b9a) (w 0x4fc172823b1112 0x1a4c0778a310a32 0x4fc8498a2c827f 0x2dec0778a310c86))) (q (q (w 0x81209fc51901de 0x25ac006804f039a 0xfdc065833101d2 0x14b44ae8492801b) (w 0x14320e6c42b0e5a 0x73444088a3021a 0x209c504882f0e9e 0xb9636d882d1582)) (q (w 0x21ec57285bf1139 0x27dc16082e505cf 0xedc377800d152e 0x17742eb85a50b2e) (w 0x136c2dc84e50312 0x8ec36d88271382 0x95c09f8519226a 0x3334440400d8d26)))))))) (q (q (q (q (q (q (w 0xf1e39f913285cb 0x50c131826118ee 0xfc6272836906ce 0x2b9445e85871139) (w 0xf6400683f110f6 0x16e42cb83b706ca 0x20bc3d181890bae 0x209c4e084db1412)) (q (w 0x146489a823b0db6 0x363498257027e 0x2b946ac8a531955 0xa3a1fbc96910f6) (w 0x1e1a147c53b0a1a 0x8b483244e19876 0xfb41f484e105ca 0x14bc14790110046))) (q (q (w 0x106418a83f707e2 0x28244e084db001a 0x209c3d1874f0efa 0x190c89a86db105e) (w 0xedc349823b01de 0x165c12b813f0a32 0x13940c485d70b72 0x1012011c6cd001b)) (q (w 0x19f468886b9061e 0xd94011841913ee 0x190c00681890bba 0x1a2011c2c101de) (w 0x9842ad406984c2 0x165c11d850d18ee 0x2824417874f0f46 0x18fc12b86db104e)))) (q (q (q (w 0xa3e09f8519076e 0x31dc081810710d5 0xcc40664005800a 0x298412683810d16) (w 0x33614c8293152e 0x8f43b280690e35 0x177429b8023019a 0x1df400685ef0312)) (q (w 0x209c5048005105e 0x14641db863f0db6 0x4fc2cb85b909ca 0x8ec12b869301de) (w 0xd9c13183c6800b 0xf6414783690286 0x175c00283150832 0x20bc3d186430312))) (q (q (w 0x14641db863f0db6 0x3bc09f85b909ca 0x21aa002c23b04ae 0x463b8111022e) (w 0x16e42cb823b000a 0x1b6c4138a0909ca 0x14641db863f04ae 0x16ac29d4001827e)) (q (w 0x22144d988a7021a 0x1b6c4138a090002 0x4fc28c83b70c7e 0x8ec12b85b90b2e) (w 0x165c012853a8003 0x16e44ba889d15ca 0x209c49086da800b 0x1a4c00080051412))))) (q (q (q (q (w 0x4fc28c82570476 0x3ba4327853a8003 0x8645f7874f1412 0x2f642c3882f104e) (w 0x1e431f86db021a 0x475590d91fb2 0x16e42da85a50bae 0x8ec07783650b2e)) (q (w 0x14641db81890d26 0x333a000c257027e 0x1b9c51686831b02 0x190c3828675147e) (w 0x209c4e080ef0002 0xedc31f82570db6 0x35e2002c13f0a32 0x4a002c0050002))) (q (q (w 0x88c2f2855d09e6 0x84c0a188bd0b9e 0x48c0cf8e4d0fba 0x21645d180fd026a) (w 0x21ec1db8a9705ce 0x44d436d882f0e9e 0x173434190d8801b 0x1c1400691510bca)) (q (w 0x28fc37386bf0c86 0x438280050cfa 0x190c3498519027e 0x612b823b01de) (w 0xedc1f7807915ed 0x1a4c4b38b871326 0xd9421c8b471312 0x1d547a6808f041a)))) (q (q (q (w 0x3e2c32d8bfd0476 0x14dc29580ef0562 0xeda002c00104ae 0x259c002802916ee) (w 0x14dc29580010eaa 0x1a4c077823b04ae 0x161f089928003 0x18bc76a8701011d)) (q (w 0x40fc5a386d91836 0x362fd804512ee 0x451c00690370ea9 0x2992006c28d0bf6) (w 0x67c628806f0b3a 0x1d3c52f8ac10fd2 0x18bc40287fb1006 0xa92011c10d0856))) (q (q (w 0x89c7e5866121da 0x8c6c08b510cea 0x17ec4c489770c5e 0x250410d898b168e) (w 0x21fc4ff87ab0002 0xeec02289871142 0x1141c2800d079e 0x30142fd894a801b)) (q (w 0x1142fd898e804b 0x409c2e58cee80d3 0x21747e58de5122a 0x319c6a984ef0702) (w 0x94c3ce874707ba 0xf7c46084331316 0x18bc2158d19046a 0x294445040cd8226)))))) (q (q (q (q (w 0x3342cb85b90a76 0x25dc2158113000a 0x40dc3308755008a 0x451c7c58b471836) (w 0x34000802500d2 0x2b4c6c38236800b 0x1cd4413842b0cde 0x1e8c6a8882d1582)) (q (w 0x364128a5f105e 0x1602282f70009 0xa45a3827d1835 0xedc0348f8b0eaa) (w 0x11400f4025800a 0x1cec012c02500d3 0x40e1f389e2819b 0x2d1c3308b391105))) (q (q (w 0x28e448b895e820f 0x3ecc1a08ff3137e 0x402409a8a408223 0x3e1c43b41118222) (w 0x48e5b983b6822f 0x1c6a09fc62f1b01 0x32920a3c14702a2 0x51c1b5877b0082)) (q (w 0x10680187650ed6 0x24aa0a3c173040d 0x15ac76441518a56 0x39fc5a38c1a8313) (w 0x451c14586310c76 0x19f432a87bc8447 0x451c3a08ca8846f 0x144c22040438086)))) (q (q (q (w 0x8dc32a8da70b0a 0x11042c242378cfa 0x114c473423d8df6 0x1a0c7448d630016) (w 0x148c5a386fd0bbe 0x197c2bf86dd0d7e 0xc5462b84a8849b 0x185435d82a91022)) (q (w 0x8f422a84fd06c2 0x1b0c126858522ee 0x197c2bf85230dba 0x8dc012822312ce) (w 0x21fc5a389890086 0x259a111c6d9003e 0x1b6432a865f004a 0x1b6401284a4846f))) (q (w 0x298c6889126804b 0x88c289844109ee 0x369c2d885850086 0x21fc1f080250cfa) (w 0x250411b86d9003e 0x2d1c4c482630002 0x259326 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980123703),(1,421967749017621098016838501415330152333316),(2,9335079439671159758903),(3,824251650810216583),(4,17614015387373118663031096323856187396),(6,7646725943238417589150987523104793),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(12,8523400182981101879321),(13,314468205850280745918492221481),(15,117658012811350),(17,7241082702925541322193140550180889),(18,9335174015257764356137),(19,513163423616188120063032123494243206758425),(20,68916667879307815548166169),(21,12953452605),(28,9298122889581065871412),(29,127008962437172),(31,138548733771828),(32,422001315939128672972454930653902396399620),(34,2072663),(35,422001312835929902599485001619093235933204),(36,972888033719427208),(44,71939609694261269792940167),(45,118758464233607),(46,9076694405056833142919),(47,959364588171845684),(50,8701401335782853755795872046882841),(51,123622995615123214654767129),(52,139102583464056),(53,62871669742819887648219278),(54,10330559509787341668357),(62,127008962355252),(64,125908377215129),(68,106115153993800),(71,117661972529180),(79,386578382959305069783596116961495485677585),(80,75264229426643645699883060),(81,20771337580029169379766553405267632157),(82,7220847335950076860933362877276166),(85,71334740884036637108084869),(89,75565464500631354303742085),(93,62871669594184056575164548),(94,138546787024920),(95,47522051017480196892684665266186100740),(96,4683326650489069047411050204173707599283388433),(97,1040457422433992870),(102,1139536064412196919),(104,932332544510337159),(106,7600914342913118437519),(111,14430150857),(112,109959552376904),(114,586846449257846766231025156228),(118,67103352950434544265363508),(119,139101173375029),(120,968387183005393049),(122,1139532216189657287),(123,954875284611965093),(124,135800693096500),(128,11073994836),(129,1396163717200535583),(131,1121513416545845272),(136,614075690214249837972197146676),(139,105563317805080),(142,117108525703316),(143,84122639949876),(145,1031427681042202664),(146,959367336615452819),(147,117107988783156),(148,574473699875714457777005248644),(149,86321931657268),(151,84122639835188),(153,117108257234996),(154,86321663090740),(156,117108525670452),(157,117107988668468),(158,5756068780064155664437),(159,13134568225872584286281),(160,7822122130718134927413),(162,9150611947251380592709),(163,8191322747111201783961),(165,4361215774714949560711960620097577),(168,117659958681654),(172,119998505593084561550729220),(175,123622995624119417853706265),(177,12617996332615961337863),(178,7896030709700805820502),(179,138554371768461),(180,127008492937417),(182,16912449656),(183,1044947826982265005),(190,8523395679932774604932),(193,702645114753835061),(196,968366838886072453),(197,963857191877664901),(200,250085952861235343942901571609),(201,2576165633193640812323832963866649),(208,139102650900633),(209,959350843404001413),(212,31133566480215799031472148),(214,8818480512723286368396),(221,389329884951174371177438964367626783047694),(222,968361341596360756),(224,137453651615901),(228,139103590588585),(229,995397782834741403),(230,69292662217679303163719437992568651784),(231,544759510679549850211432243333),(233,252565763055637102942576877574),(235,1135025867581939868),(240,31435871731111196889497625),(242,66498447197157976588894352),(243,8486533710934493569077),(246,9335169512766306910328),(247,1396146123806334983),(248,238048294379540),(249,1121515065478119476),(251,118207701516312),(253,136904097530009),(254,48060594305461619596001413),(255,75264044950195159594098772),(257,932349587141902486),(260,139102650966142),(274,139103791849648),(283,9335174025711715008567),(284,3969913778871415049318184082326612690040234009),(285,139101174177847),(287,95119098552372),(288,76170259604968678054133910),(290,92919806599220),(291,125905424130100),(293,89464975092337560468619289),(295,125905155432500),(296,774711505958502453),(297,8458391268877382425687335111139353),(300,1108005919353659542),(302,15975348772433442447396),(306,995408780702490758),(309,10846928735012546469894),(310,10847144917140509089798),(311,10847144912193109417990),(318,3800421132487614603289),(320,547232368628052522425602154548),(324,1035927981531652233),(328,64078824508340014433140789),(334,120960709140633),(347,1108004270018715783),(349,122060086575261),(350,4611924725152235003912),(351,12483674284),(355,9298118361792853803060),(356,16711688264),(357,13134550210372348387373),(359,8458022326779689454908237087744053),(363,68916667879370488583364633),(364,869298094189355060),(373,6004321182859828938078344638955526),(374,1139547059529130104),(375,9150589481488167305336),(377,15369674953),(378,20937876489859058136833809813831073800),(379,14362288214),(380,15385156547615750807578),(382,116556622143575),(385,614076595801589187452196012063),(387,12953444519),(389,11953940565911451246596),(392,131402243891334),(399,11216408561937858002960),(402,7969952790684184846365),(404,108202661339699891323461673),(408,106115355779217),(410,936843840786145422),(415,135802303840308),(416,12282388532),(417,12550823988),(418,12013690932),(421,981897982155620454),(422,267917368022019089604800752226004957598461355169595412),(426,14899937425),(428,120960574939289),(429,103366039732276),(430,103366039601204),(431,97867541938228),(432,846774597487591476),(433,103365100077108),(439,104465886683271),(440,60452784991333714511380614),(441,1396172513494884393),(442,104465886920854),(446,95118292983860),(449,1396149423549374486),(450,14362550358),(456,135255098351771),(457,113260906021007),(458,74357276821013795578536114),(460,292763114783580182),(461,262462935623779314522724147206),(464,138551887863880),(467,93091199058786144311549958),(471,963875881897402454),(472,103364026327092),(473,106115557187636),(474,106115557081245),(475,1376296),(476,103916399468596),(477,139100906020916),(479,106115557072948),(480,106115556941876),(481,8412647652698537009257),(482,542282119628050410523604418692),(484,4685720709746108080148),(485,103915459944500),(486,139100905906228),(487,139100905775156),(488,4464580474287509725209),(489,5756068781163868618805),(490,1135012671898640540),(491,9298010295745312423989),(505,127008023060676),(510,14698602709),(513,616563055420211386168579899444),(516,1139514613868953628),(518,14430052511),(520,117661972275321),(521,1135013220848730128),(527,108311694327940),(528,109411205955716),(529,124804368744580),(532,75264044977217307382284420),(537,3837377677626752270341),(538,981902929958609095),(539,3210012722241076404232),(540,963870386418819095),(541,1139527264225919060),(542,614090199131996715687700930599),(543,1135037413527888044),(544,76473265998777562860855348),(546,76473007717344430653481012),(548,37782658488106155097006109),(549,4685855830929202978841),(551,954875284611965060),(552,1026932878649892996),(553,1026937276964839556),(558,9297978754047796494389),(560,262474421489161483201370275844),(562,15532775520806256164884),(563,70125667436419621699240068),(564,14698610896),(565,8523368657784785150085),(568,8707827020394528219189),(570,954829647295184961),(572,963883583378350214),(573,1035941177416278150),(574,1035945575865442438),(576,108202698242191939462537254),(577,1139532214645030940),(581,26296424243129542303227924),(586,589330793846625478553500041268),(587,37781219506949420338094105),(588,860283745827143816),(589,972894627769155717),(590,1031443076219510932),(592,41209232301602721485733936582791241753),(594,136903559659592),(597,1837526928123871308),(599,112709740839044),(601,4686017987457581506591),(602,113809252466820),(603,136903896260808),(604,139102651064453),(605,120406322233476),(606,761194658957279365),(607,1040437629076996246),(610,99136381680793537099407385),(611,986407079945412756),(613,16913473660),(614,968387732627185817),(615,1044961021390094500),(616,14899937485),(617,126457260597391),(618,139104865665144),(621,13135108711154585501781),(623,136903493492919),(624,3300654586387551407578436753094382396029157380),(628,106115624190109),(629,1612345848116158543),(630,10330505474288394600455),(631,84627943648315083336130577),(632,136902150922312),(634,8228180198764080906376),(639,71939794170730649237487668),(645,118210990121095),(647,16711491656),(648,122060220588185),(651,932341890560434316),(666,139102919041076),(671,6652929962923052896213875816955912),(676,1697903792319922201),(681,1139540462862049332),(683,1135033558458220609),(688,13909417045358218125343),(694,16711868617),(696,16711868569),(709,1387177410411536413),(710,14363033726),(711,136903559790678),(717,106115557081140),(720,255046176163273525740431646761),(723,14362550357),(724,75264081897717704300724277),(726,36573806351875132920946713),(733,11437553343881332318233),(738,14228111447),(745,9076784491345179041942),(749,136899398795288),(752,31133566345106709893292054),(758,15436906723),(760,16980222140),(763,8080633258427125235852),(764,84625951183758698876117000),(765,16980582613),(766,117661972889672),(768,38388006922709194332610601),(770,9335083923479846879284),(775,124825465155388385798840342),(777,59485184138906111196293110936906121220),(779,108206203155103788065808425),(782,8560329705974398378119),(785,1071984270166769830),(786,125358754955364),(787,13208364209366676987945),(790,4464598511778850840649),(801,139101174472756),(802,138552828133497),(804,869299744128032933),(808,1035937873914699881),(809,138550679904310),(819,26296350433634148407255060),(820,1896075923242672198),(821,3948067158065498464297),(822,702640711069343769),(823,1878047777884643353),(824,130857722978449),(825,7220844859465535402885146231734321),(829,1639378441399271468),(835,936854835097092232),(836,1031430430359216180),(838,9335092958719869878472),(839,1135037413527748780),(843,1648378493358686254),(849,131407076245678),(850,30527775260712291088408584),(851,5829873724570430832665),(854,963886881442824264),(856,959372835784204340),(859,118761685885087),(869,117657945415704),(870,139103590424753),(881,117111142981785),(885,1139548157161881652),(886,2941209),(888,85770296565788),(889,12953509940),(897,71636566447463096423882820),(899,127557309030589),(908,572004986129932319),(910,11437553313091718209561),(911,216055242866692),(912,218254266122244),(913,227053312335910),(915,222652312633348),(916,846825948168123464490605592598),(917,8117436684477735870612),(918,1878060425221546052),(919,16711983257),(920,3514653),(921,1769972931565568044),(922,3547445),(923,120410818682932),(929,10330505473189151449105),(932,3449113),(934,3514649),(935,3547417),(937,3416349),(938,117661972496408),(939,860291444891828382),(940,13245334249908581220383),(943,3514655),(944,1121512867729408024),(945,3350817),(947,3252517),(951,3252519),(955,2109551357672841624852033526038545),(956,3481897),(958,3547433),(959,1121500773102043188),(960,3911115112128344326160),(961,1783483730447679532),(962,116556621840449),(963,1819512527466643500),(964,314467903544975822718402633759),(965,32038895664264827462058000),(968,881482224122426133587744694326),(969,563009332753899549),(977,3547447),(978,3252549),(980,42040648717225507679179721829435736072),(981,16644751446),(982,117108257128581),(985,8560320698775009566884),(987,139102986289204),(988,16712007893),(989,8412517030714137411636),(991,1824002384541089808),(992,14765711561),(993,990910679572701236),(997,227806659411226725396275953672),(999,3481929),(1000,139103120851149),(1002,103366375022644),(1003,1026900988382969956),(1004,1783483732595425356),(1005,32039854985043497118449708),(1006,900800198816596040),(1007,1040453574210543817),(1008,623990693146725068796143673369),(1009,954843394345042004),(1010,12581147876616525348872),(1012,3514709),(1013,138555176247361),(1014,3383639),(1015,139104932896981),(1016,31133566520765789206003734),(1017,3514711),(1019,864771401797632064),(1020,1134987379439861884),(1022,9076622330418150146100),(1023,37782916828106975731023932),(1024,3481957),(1027,255046176679795866753950859272),(1028,139103724937380),(1030,3481959),(1033,1044953874296266888),(1035,80273342496894),(1036,7822090597270244720668),(1038,963850593599782998),(1039,9335079440773625249992),(1040,819735405523927094),(1041,1035908187637710950),(1048,684627416702812184),(1049,139102919524567),(1050,3416445),(1051,657604719426961424),(1052,127008090284239),(1054,3383679),(1055,8449599697538193727694),(1056,38387453524891684802379814),(1058,10330505459994743455761),(1062,1135037413527748797),(1063,972895730435088537),(1064,116556286443604),(1067,1387164214124421140),(1072,139103657238630),(1073,127008022716569),(1081,125358687879268),(1084,1062976521022079152),(1091,89464347903039054343864345),(1096,3800421132487614603295),(1097,68916889258320926688739460),(1101,1387164214594281513),(1112,136903627808937),(1117,711649014467035166),(1124,6752224489640178122899),(1128,689132665597231156),(1130,1040449724912705683),(1132,127007083143303),(1133,99135717629532080812924953),(1134,972894627769270419),(1136,125907571515525),(1138,314462462345625762575249825817),(1139,8560262142083443753095),(1140,136902620020800),(1141,1031442525657964679),(1142,125731421515212475276140561),(1145,1026930674324283433),(1147,1107989974219931700),(1149,6936691930377072246836),(1151,103366375276596),(1152,4611924725152235044872),(1156,623991905983898520424210333897),(1157,120411020501188),(1159,118761014403217),(1160,972895727683575956),(1161,7674768878700193783944),(1163,103366039478324),(1164,10330505473188882989061),(1165,671105619348324376),(1166,36573843294902875569987601),(1167,9297843628468399939605),(1170,8412517030714137452596),(1176,7181353014),(1177,767581161964500611783129767957),(1181,1878056573977665577),(1188,1062972121566273712),(1192,1117012568181407864),(1193,99135643833552435346219033),(1194,887309742174822532),(1195,9150409303414520447096),(1196,1396163717603188767),(1199,1116972980930379896),(1200,544992733677674518),(1201,1396185709312139295),(1205,515043509127709528072547057798),(1207,76170517971993845298725020),(1215,959348643239198744),(1222,51344007465686460214881445865014476825),(1228,1261089810957910024),(1232,4624924244112231435692331976654901),(1233,169337474686996),(1238,1139500876215517236),(1246,1139527266909978678),(1247,103915527053364),(1248,3416421),(1249,13909308954021506654230),(1250,36573843096727998553006088),(1251,28412966809682178847457288),(1252,1387155418501259289),(1253,100616321007668),(1254,1139547607807819828),(1255,3383607),(1256,118211795460148),(1257,154485544902678),(1259,76170886951897569451958444),(1261,118761685901457),(1262,12953428020),(1263,103363288014900),(1264,711647910324084761),(1265,1396163717401862175),(1266,968391031027605556),(1267,118211393167510),(1269,972894630990356532),(1270,1387177408263856153),(1272,981885336094474395),(1274,139104798736604),(1275,106115691282591),(1276,139100100599860),(1277,97868145918004),(1278,76169411045731338307141684),(1279,139100905914420),(1280,65289927016740892275294232),(1281,2548021),(1282,119860794556553),(1283,38385424085766414564270088),(1284,3416405),(1285,1139538264443338948),(1287,1396172513025007638),(1288,74960337616120477553459252),(1289,136903627366550),(1290,14295867593),(1291,1107986125392363572),(1294,16711753881),(1295,99135754586070623149301765),(1296,135802303709236),(1297,1031422181135917108),(1298,9298230997419579277484),(1299,106115623952436),(1300,136905774579798),(1301,9150274193224595308596),(1302,139103590645948),(1303,689132665060360244),(1304,2040023),(1305,124807187562548),(1306,124805576818740),(1307,16711876791),(1308,103364630306868),(1309,1135011021691519029),(1310,74961333785319406343454750),(1311,1139548159443738676),(1312,824251650474549300),(1313,1026924081684217908),(1314,139101174136884),(1315,16711868629),(1316,105015844151461),(1317,3416373),(1319,139101979771037),(1320,1535774206540029981),(1321,10330424401798520537095),(1322,76471310283577087125323800),(1324,22885113960),(1326,118210788843673),(1327,3383655),(1328,262460819782225059435908317188),(1331,7010478902823754031246),(1332,7896012694752540540980),(1333,860291444891771038),(1334,68916889244802979571408948),(1335,139104999415860),(1336,139101979516980),(1337,9298230997419579539653),(1338,7969952817075350298676),(1339,12953567401),(1342,7933059298689079607420),(1343,968374536339898420),(1344,10330424396301230874632),(1345,905329639316308104),(1347,972888030699503761),(1349,106115489980583),(1350,9076770979995400183955),(1351,10330856771553883004936),(1352,1108009767845454002),(1354,7084207323526202384505),(1356,3911092592480805240836),(1357,1126035162209747122),(1358,869298640253255708),(1360,10330568511489306730504),(1361,923346238124040346),(1362,1139531116677685405),(1363,139102986289309),(1364,13134545706772720951337),(1365,1139542110049198132),(1366,139102986395700),(1367,89464348029142593159110694),(1369,1139545960823349426),(1370,959364588843016244),(1371,12953510045),(1372,8412616123095850721344),(1373,106114683756605),(1374,9298230997419579539660),(1375,136904768676053),(1376,3514697),(1377,106114684543133),(1378,1121500773101920308),(1380,67102135271649454511538321),(1381,8117436673482283974708),(1382,8412616117598292582454),(1383,887312490618208308),(1384,9076694401206528942132),(1385,1387155418031357977),(1388,968358592548855860),(1389,1031422181739896884),(1390,3726625148993387438100),(1391,1261083214357930004),(1392,1139538264443338916),(1395,1823973793681547270),(1396,959364588171894836),(1398,990910129816936500),(1399,38386530966984125631946777),(1400,257515709381291294091886379016),(1401,9335097462319832858797),(1402,93695551328666361425813529),(1404,1265562078530797588),(1405,139103590129716),(1406,9187523500929902125108),(1407,972895727280873524),(1408,819741999438700567),(1409,8560320698775009263749),(1410,972861641883426868),(1411,7674638263315883761806),(1412,84930433299070833855250452),(1413,14765719697),(1415,1121531562716471449),(1417,10957937967175269867545),(1418,139102516387892),(1420,1139536613296578748),(1421,1130522268155822230),(1422,110512261243028),(1423,7969952816525661593652),(1424,16712007833),(1425,972888030699364404),(1426,121510330089500),(1427,130857454641328),(1429,1337586683192967176),(1430,89464347903039054343880729),(1431,1026918033095172228),(1432,103367843513964111937658905),(1434,6715317487940734992405),(1436,136904768659609),(1437,16712122597),(1438,1031424930250530868),(1439,16980123831),(1440,262466865186095392525568417819),(1441,16712122581),(1442,16711139430),(1443,2040039),(1444,105565935476894),(1445,9335183005420361007156),(1446,1108005919353659590),(1447,1139511321576022068),(1448,13134550210373489336356),(1449,9150553435095270719608),(1450,4464575992129231691817),(1451,139101174366260),(1452,12953551031),(1453,1107986123714625588),(1454,136905708314825),(1455,1040435979809374260),(1456,9076694401208206639236),(1457,702645110458195989),(1458,16711983319),(1459,38387490413869084560539692),(1460,1044953874296242312),(1461,2040009),(1462,5608481308422950846488),(1463,58035486799474759088373812),(1464,1697904892435685401),(1466,11363757328497979400217),(1468,106115154444445),(1471,37782769240638636215836701),(1472,74659729681894429093560372),(1473,2924825),(1474,703177750965524787600768081940),(1475,9187509989583680249908),(1476,1121524412534521910),(1477,12953313437),(1478,14899937487),(1479,118761685909663),(1480,14497276111),(1481,122060489293981),(1482,120411020517533),(1484,229260858400788),(1485,118757524684933),(1486,3800421132487614603286),(1487,127008962699471),(1490,106115489849489),(1491,74357645706351824906617007),(1493,106115490046097),(1494,6247598716748930789887573974392857),(1496,7084410015748688412725),(1497,1044961021926613044),(1498,12953313332),(1499,1035937873579024425),(1500,139105000005820),(1501,1121496923200757896),(1502,1135023662853726292),(1503,9076843046387410083975),(1504,707149264204136500),(1507,9076662876008936013876),(1508,106115624050740),(1509,1035937876733272169),(1510,130857253281968),(1511,7895895596213285339188),(1513,129756332302511),(1514,9076622340863510519943),(1515,1130533264211607716),(1516,4464580457792821952520),(1517,1387137825039917061),(1518,1108016912255041711),(1521,2776734090993348431251102111081337902091018265),(1524,106115154436246),(1525,96766755176584),(1526,14765695177),(1528,96766755192972),(1529,544992733543440404),(1530,117658348068894),(1531,119998505593084561550655492),(1532,106114684649631),(1533,954848893111279751),(1534,117661972545566),(1537,1108012517295775942),(1538,117661972824128),(1539,972894627769163909),(1540,972894627769254021),(1541,118761551241349),(1543,972878135497531540),(1544,13873086560494963662889),(1546,9297978755151536250903),(1547,126458199326805),(1548,9298185943824139460677),(1550,125355601207437),(1551,8560329699926614810760),(1552,16712007863),(1553,842263300809064500),(1554,13208332683068834390054),(1555,1026930674659663941),(1556,1117010918578036856),(1557,515044718680813020649050218548),(1558,693321382779867144933582512148),(1559,1026930674659958889),(1560,8412616117600708796470),(1563,16912425025),(1564,120960776331471),(1566,9298185943824139755625),(1567,26296424243129542303277076),(1568,26296534923593984560586772),(1570,14698487961),(1572,117110270312568),(1573,138555109081153),(1576,102762421323924269040902169),(1577,27808430103891370167140360),(1578,229252201357332),(1584,13208440771110232514630),(1586,4464580486932229169177),(1587,1396149973036507155),(1590,12544200348019940556805),(1591,869299739899117598),(1592,227053312335894),(1593,8707908164362255843521),(1595,841831266642862133021270769670),(1596,869299193499730077),(1597,13208337187766832390185),(1599,981897982156210240),(1602,119860593524862),(1605,1396149973036556313),(1610,1860034478551121945),(1613,9298127387684947132540),(1615,116561118158912),(1616,15385147564608570695757),(1617,1612345848115683335),(1620,1139547610292060360),(1623,3088665),(1624,4464580457792821968904),(1625,7121289985950399578142),(1626,118761551274129),(1628,4575283473772683313196),(1632,99135754491495030974652441),(1634,108312969494662),(1637,10920940888539839766533),(1644,12953534641),(1645,7932955736241568268447),(1646,1878058225996800077),(1647,19932323944),(1648,106114751381520),(1650,1396146123605008409),(1651,5030488230267736517742854200860694),(1653,14905446628855839596585),(1654,1044962122311065775),(1658,99135754491495030840434713),(1662,89464311009554755215458329),(1663,106115624304785),(1664,9076798002144061350047),(1665,38385424085766964454301704),(1668,8523368657784785150088),(1670,8412688192242478907524),(1672,139103590383803),(1673,131404123218092),(1678,68916815471344631649206420),(1679,69521167687169556727668870),(1681,163281637924902),(1684,11400231966485950660616),(1689,96216999379084),(1691,609136625549358428175966994566),(1693,574473094970082798742581878982),(1696,936844940431990924),(1699,13134644787616005333065),(1700,1396151622303997977),(1703,12101960372664677203976),(1704,13209264929842041118727),(1705,51509735027116656698609248628595900420),(1706,127008962617540),(1707,936845489248256133),(1709,16711852233),(1710,62871669684270893469147278),(1711,14430101705),(1712,118761148981407),(1715,16711606425),(1716,139105000005852),(1721,972895729294188692),(1722,99136381775375726545518600),(1724,14765711567),(1725,1044961021591658672),(1726,8523427206229543993549),(1727,855784546259615879),(1730,65289927048272686871511094),(1731,108210962388052655999623236),(1732,74357424381469331073187974),(1733,1062963875161890992),(1734,16711983320),(1736,120960709165257),(1737,118757524668551),(1739,129757876101284),(1742,954875284611965077),(1743,732917933985560745725237952520),(1744,4575283472122610548773),(1745,56826646987983072070380302455825178628),(1746,33249297426092078395867158),(1749,13208364209916567281737),(1751,125908847075529),(1753,1860047126223708230),(1754,9187527981989809660036),(1755,16711852215),(1757,129757942980784),(1760,14899937481),(1761,14899929289),(1766,120960776315013),(1767,27808430103891370167156756),(1769,18135842788718783878053908),(1772,14899970129),(1776,122060556394697),(1778,14899970193),(1781,1387155418501259293),(1782,14295834781),(1783,1040450275608019079),(1784,27918278760),(1785,118211393167543),(1786,999917328065290399),(1792,8560329700476840386693),(1793,76473118348265978139820208),(1794,1387177408263987241),(1795,1607818055877165076),(1797,136899466543252),(1798,118761551667348),(1799,136903493345433),(1800,299612925305028687673321299993),(1801,12953452607),(1803,1396185707164459033),(1804,1787969185918369801),(1806,16712007895),(1807,9076838537839242371207),(1808,120960709165215),(1809,14765719757),(1810,76473671809139382561579140),(1816,206716306792489),(1817,1135028616428109948),(1818,122060556378313),(1824,206716307021865),(1825,1044941228167471268),(1826,972895730904801415),(1828,69823435981488475943780484),(1829,16711876777),(1831,14765596825),(1832,16712122537),(1834,923334691171475592),(1840,9150634525732254580777),(1841,10921224649951651635208),(1842,206716307038249),(1843,197366028484630),(1845,110513200767111),(1846,16711983287),(1847,8043748803320638677094),(1849,6896281736338326593711902633959430),(1852,609136625549164755797656281223),(1856,262474421489152474352848510994),(1860,586853704731496090487578239174),(1862,31133566489232894025056278),(1865,18135842811238431282331656),(1866,10773348927599706152964),(1867,1040435979809603750),(1868,591805464962424588981524570308),(1870,589329584920792349826102902918),(1871,314468809833471633321831620652),(1872,136905708339413),(1873,981902380739707084),(1878,981889732597473426),(1880,1396163717401862169),(1881,1860034479021023257),(1883,1135026966690889852),(1884,1121513418358202515),(1887,918838238302544004),(1888,1117014217918627960),(1889,18858582120),(1893,71335183677961896652873934),(1894,16711868599),(1895,16711606441),(1897,36573806527533111514046489),(1900,117108257226888),(1902,136353804124245),(1906,1040453574210543814),(1909,96766755192968),(1910,118209782268051),(1911,14899847325),(1914,139102651064516),(1915,972895729294188679),(1916,999917878961578119),(1917,574474002033395896488501248134),(1919,127008291610825),(1921,119860794368133),(1922,657599221734514753),(1925,30829305680793252013326340),(1926,8117540287059971874949),(1930,75264745530076767558377497),(1931,116560447070262),(1932,106114684666013),(1933,139103590490288),(1934,117661972742198),(1935,139104060407987),(1939,954848886466486293),(1941,120960709165209),(1943,67103352950438944727810182),(1944,7822243730107432730708),(1945,1387155418836803613),(1949,1022421581635739802),(1951,74357424264358147099312296),(1953,1035942826683719814),(1955,139104060407869),(1956,89464975227449398050234376),(1957,1603338648727035949),(1959,12819341489),(1961,3726625148993387438105),(1962,4464580488031875031071),(1963,89464237222577361335427080),(1964,9076870068535266394247),(1965,93393320049403090404974596),(1966,544992733677674534),(1970,9076766458802244731033),(1971,4989982851225372839188888946917520),(1972,118757524660360),(1974,31434358953969869062979592),(1975,139105000063037),(1979,120411020501151),(1983,85770027671580),(1987,83571004416024),(1989,136353804877944),(1991,49183545467196757096742478844696510468),(1992,138551351042169),(1999,1121514519011033236),(2000,106111328239644),(2001,14899814553),(2002,84627943648308485461057558),(2005,129757876101316),(2011,981897982156128310),(2013,1035947774888738918),(2015,120960709206212),(2016,136903493451933),(2018,12953313341),(2019,589329584920792344876689965190),(2026,105015642783903),(2027,7969898772232433639560),(2028,981897982155915292),(2029,1265559328208117785),(2032,106115691372716),(2037,136347764326487),(2040,1842018978516606982),(2042,9298163429129906806908),(2044,14899970255),(2045,106114214781085),(2046,1135013221251383324),(2049,762659319474357767117593583620),(2050,106115624304826),(2051,8597155608787969843348),(2052,9150409306713055330424),(2054,9150287705672744869909),(2055,824242854582845526),(2056,702645113209921557),(2057,55314223014629288371585052),(2058,5829873772402676318229),(2060,7822243731756700311687),(2062,9150301217023463555192),(2063,9076843046387410395302),(2064,1117014217448464504),(2065,1117012568382251128),(2066,1117015316825890936),(2069,1062963875161702575),(2070,9150337241971252297848),(2072,657599221734547577),(2073,122609909473438),(2075,16711491737),(2082,968361341193584766),(2083,106114684592287),(2087,5030587289350263811487800436637816),(2089,139103120367761),(2090,1116998269227999352),(2091,136347831435329),(2092,136352327770232),(2093,7895967656007152246870),(2096,99135754491495030974521361),(2097,138551351017593),(2098,15385052987366054633508),(2104,9297983259302731743356),(2105,1121531562515169449),(2106,1135043454063018049),(2107,1135012667737473145),(2108,1117013668363755640),(2109,8523220018653901873302),(2110,1062977069167222960),(2111,83571272851480),(2112,100063947268150),(2113,1878047778220187677),(2114,9335183032362355581100),(2115,127555160875089),(2116,136904767946854),(2119,9298028311793223303196),(2120,544992733073539092),(2121,1139547059999326328),(2122,609136323133382041685091147919),(2123,9298194951023394496617),(2124,10330505479785952755729),(2125,8376949633909195151582347344945156),(2126,9298194966416557285481),(2127,8486403093895547002934),(2128,702630816807034901),(2130,11438017222887610966057),(2131,3984960646211910934569),(2132,8191223658023794983062),(2133,136904834859108),(2134,136901412061238),(2135,16913006713),(2136,60450940024156627608608793),(2137,136904567349461),(2141,7674638263316420632718),(2143,36573843294895179055702036),(2144,495214101342050433519747014676),(2145,138548666638360),(2146,1139547058119573558),(2147,9150490368207477612664),(2148,76473265998790206305050800),(2151,93997782959226897801060393),(2152,9150454360303662465054),(2153,154485410668564),(2155,14497259725),(2156,981897982156275784),(2160,9298194909241751183401),(2161,129757942718609),(2162,122060489228445),(2163,131407143190700),(2164,1076487319165960318),(2165,128108607766600),(2167,1139541012484046974),(2168,16711139400),(2169,13134568225872583925796),(2170,1062977069368598703),(2176,36573843294902875637096455),(2177,1040453574143295638),(2178,36573843357952170841579545),(2179,8560329707622524969126),(2180,84628017435285879810891796),(2181,900825486979965000),(2182,10330505479785952739345),(2187,1139536614974365892),(2189,1135033563357323369),(2190,1139541562978074825),(2191,10330469431197724491796),(2192,154485075001366),(2198,127008962699465),(2199,9150575966840859910264),(2209,125358553464919),(2210,139103456428220),(2212,1878056573507805204),(2213,9076667379610442629286),(2217,116561655029832),(2218,1121506268646277172),(2219,139103657705574),(2221,932349587141869713),(2222,138552828133500),(2224,138553028976764),(2225,1126021967331434650),(2226,9297807599670575439881),(2227,139103052660764),(2229,9297861642865567080473),(2230,122060287942813),(2232,7674561686727914750087),(2234,1031444175731146949),(2235,574473095154568256077478568134),(2236,16980287641),(2239,9297870651718048931895),(2242,1387164214124322821),(2244,93997782959210404992327709),(2246,2213847997219260776468),(2248,544992183451983894),(2249,169334790389813),(2250,2213847996669773422614),(2251,3210003713942242959385),(2257,9150485859658302169097),(2258,105015575683230),(2260,711652309847171095),(2262,15385039450175940304921),(2267,1117013668162109512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756114 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3427790e310b9 0x2e1c23889c90f2e 0x1433e81c912ee 0x941db850f08fe) (w 0x21fc00082371282 0x24aa002c6d9003e 0xa2012c0051842 0x195432f89670bf6)) (q (w 0x24ac76783b7004a 0x1b6400f887f000a 0x967ad834e800b 0x10e03c8b2b19f9) (w 0x1eaa0e4c3310835 0x30246864223800a 0x37c2b28133046f 0x72c56c423d870a))) (q (q (w 0x2b3c20f83c10766 0x159448889e515da 0x4cc6c941cb8266 0x113411e424d8aca) (w 0xe144f2824d0396 0x8f615683b68397 0x1b6c41388350ded 0x267c29f80a4849b)) (q (w 0x18244d9863f184e 0x233c126867503de 0x1e8c51a87111272 0x2b0441389c1105e) (w 0x29631f86db105a 0x296052859f0de1 0x18ac31e86071335 0x1234320814483df)))) (q (q (q (w 0x2d3435a84551e86 0x106c2848a05061e 0x1bdc33a8cd917a6 0x1e743cf88350f9e) (w 0xfbc2cf81ef06d2 0x26e446588ab126a 0x1841db8a31014a 0xf041cb8a350062)) (q (w 0x3e44ef859b0766 0x3844b840a5805e 0x2602052ca31014a 0x7be4c281458e22) (w 0xfc4888143014a 0x2c8c6b981ab0362 0x28c40c48a450ad6 0x2960e58385025e))) (q (q (w 0x257a0c4c711007d 0x2bfc01f81cba062 0x29451881a10ad6 0x6946f740a5870a) (w 0xce41db424d82ee 0xa3612383b684af 0x28142f484dd17a5 0xc9c20e428f8b36)) (q (w 0x31cc061899a8553 0xa62156c62b0c7a 0x269411382631a46 0xab452180c306b6) (w 0xafc18a84dd0686 0xaa44ee841d0bd2 0x232c4dc83ef140a 0x16c5188971126a))))) (q (q (q (q (w 0xa3c1db805300c2 0x173c2e485cd0026 0x6bc77b807f1df2 0xa662b5850b02ee) (w 0x337c7a4824d1351 0x1fc1db80610e22 0x23cc0618bb6849b 0x1c441268938855b)) (q (w 0x16c20e8315055a 0x4c14783b700a6 0x1fc77c85c90b9a 0x364c0bb81af1dee) (w 0x6842b5850b007e 0x2961c280a50532 0x285a0bbc11f0761 0x41cc1db424d82f2))) (q (q (w 0xd8c16c835c851f 0x29d40eb85d48533 0x190c052854b031a 0x31147d185810782) (w 0x364c14c81ab176a 0x36d2156c581163a 0x160c0d881f3005e 0xac614c83bf1642)) (q (w 0xb660808ae91309 0x38348ba851500d5 0x1cdc57482550a8a 0x51416c406b960a) (w 0x14ac321803f05b3 0xcc4513830d00d6 0x2942a58a690b36 0xa641d983bf0782)))) (q (q (q (w 0x1ae0d58d930562 0xd5419e82010835 0x292035c1ab00d6 0x5142c642018a56) (w 0x152c03585770402 0xa64321803f014a 0x7bc01f406b8562 0x51615882990c86)) (q (w 0x15dc6038d930135 0x14ac0a242b19db2 0xab403582b1014a 0x160c80381f280d7) (w 0x275c20d41459642 0x91c14f829b0b36 0x166a123c3bf0c86 0x2c7c16c429b9c86))) (q (q (w 0x2942a5818d14d2 0x106c4fb8643007e 0x6ac123829b0542 0x8041df8d930362) (w 0xa64156806b028a 0x6342bb81ee831b 0xa64321803f0402 0x2602035c06b028a)) (q (w 0x1bcc03541458ec2 0x24a411d818880d7 0x4cc052852b0de6 0x4cc2a5858d00d6) (w 0x28ba0c4c0a500d6 0x636052806b0a56 0x24a445f878912f1 0x392c6c683b70a56)))))) (q (q (q (q (q (w 0x359c2c182c9176a 0x6340358133014a 0x6342958a2a831b 0x6260c4806b014a) (w 0xfa03fc07f076d 0x2144052804505fa 0x62403581330402 0x29633083b680d7)) (q (w 0xeda0c4cb9d076d 0xeb4051418da06e 0x7be2b8801e8147 0xa72100c6d90a56) (w 0x3f1460a423b8b6e 0xedc0c4899d0b42 0x25cc22d8e4b0caa 0x383c59c8937143a))) (q (q (w 0x1ac8ae89a70afa 0x1b642b8801f168e 0x1b642b880688313 0x1e2c27040698312) (w 0x1dc1cf877d04ba 0x1684408815b00e2 0x116c1948e8d100e 0x19e411882630c5e)) (q (w 0x1b640f74071a14e 0x40dc03883b682b7 0x25f4034806b080e 0x359c49486d910a2) (w 0x56e100815b09e2 0x8040ad872f12f1 0x23144e7896282b7 0x208c42b80d10f1e)))) (q (q (q (w 0x242c75c80fd1f76 0x302c2288d0d0dc6 0xedc278847f21ae 0x291c00f818f020e) (w 0x2ce485586550db2 0x56c2be8a37125e 0x8da083c06b168e 0x2ce432a857d025a)) (q (w 0x3bdc68f418982b6 0x225c2d088a28403 0x20842d087d6846f 0x214c2d0885e848f) (w 0x3ddc06880128533 0xfbc61f429ba1ae 0xa6214ecb891186 0x97c33a809f0ce2))) (q (q (w 0x1cc461290f31a8e 0x1e543cb8a5f1002 0x19ac45b83570f1e 0x140414e801b0462) (w 0x4c272851303f6 0x3f412385970536 0x34344858eb90a82 0x8dc86b8c0b08a2)) (q (w 0x62451b806b00d2 0x15f472583b708fe 0x116c59c86550c56 0x1b640ad8a47003e) (w 0x1c204fc4f1020e 0xeb422e88a3114e 0xedc00f8655013e 0x392c0c48a471672))))) (q (q (q (q (w 0x1b640358407146e 0x56c2be80690dde 0x27e08384f108fe 0x3092083c12d0239) (w 0x1c44cf411d8eb2 0x2ce449c83b70caa 0x101c2788a371c96 0x26a44d9806900d6)) (q (w 0x56c2be8b47013e 0x1ae2034c6d903de 0x2a0c1db40718d02 0x15bc46a8e48813f) (w 0x107c2108fd682b7 0x7be53b83b68313 0x209c29c82cf1275 0x18ec36d842b15ba))) (q (q (w 0x9c44df41fb876e 0x3cfa11bc34106ee 0x91e1a0891707aa 0x97e10e82111095) (w 0x3cc214cc52b117d 0x5d400b89550dc6 0x844436429b82d6 0x1a9c435429d8436)) (q (w 0x84445d429d853a 0xa7e097811f002e 0x15ac047821117f9 0x21442542a18aee) (w 0xab644788bb043a 0x85c00b80851091 0x6c40b582ad0422 0x23a00bc1ab1b26)))) (q (q (q (w 0x6bc53f807b04be 0x4cc14f901900b6 0x216a00bc2a1002e 0x87402dc85d0a56) (w 0x10045b78133011e 0x3c41a0807b06de 0x5c06884071cd6 0x25dc23a8a2a80f7)) (q (w 0x69c5dd81330b4e 0x34473580f100f6 0x2f3a03dc01702e2 0x23442b580d18a56) (w 0x69e0b881a7035e 0x6944688a0101a1 0x63c1b2812f023e 0x69638a858c81a3))) (q (q (w 0x15dc7c5856b0aee 0x367a108c5830ad6 0x272c4fd82271faa 0x844607421d8682) (w 0x5c03d81a701a2 0x4ac1a08924802f 0xec5e5821c80f7 0x3044417877d00f6)) (q (w 0x4ac6078581076e 0x2d3c0b88bc100c2 0x14ac00387e280f7 0x2f0403d905b097a) (w 0x2324607856b0aee 0x1e00b81710256 0xd041b789fb1fa9 0x3f5407c88f680f7))))))) (q (q (q (q (q (q (w 0x1ec4af837d005e 0x382c5e088c9000e 0x1e00b812b02e2 0x15ac2bb841120ad) (w 0xfc0958e0b0356 0xa6a03dc017169e 0x2ff2068d00f0a56 0x2140d1805b042e)) (q (w 0x74403d817901a2 0x30da003c007002e 0x160c82b8017169e 0x4ac01f80070362) (w 0x2d6a003c017169e 0x1c7c340178da2 0x1c54467403f842a 0x6046bf403f807e))) (q (q (w 0x151c07c8401198a 0x16cc09c8ab5024a 0x1b5c01f81a50682 0x6045ea917080f7) (w 0xf2c05688fb0fc6 0x77a042c34106fa 0x34605389df03fa 0x4ae0688d41137d)) (q (w 0x5ec40c87e3014e 0x2147ea88f70302 0x4ac47b408583a2 0x4d41be80a71faa) (w 0x68e02891708257 0x26fc0568a39103a 0x23dc1bd8a171faa 0x214295812b02ca)))) (q (q (q (w 0xfc02d85290682 0x1c08b821f00f6 0x2c5461b405b880e 0x2d846fa405b80b6) (w 0x6f447b8fd506fa 0x1ec02d81850b9e 0x34ca01fc341007e 0xdc202dc0c9014e)) (q (w 0xbfc02d900916d6 0x16e064818104e2 0x288c053892501c5 0x40248118111026a) (w 0xddc35f86d10382 0xd0420080c900b6 0x1ee09a80d080b7 0x12ec25784b51d45))) (q (q (w 0xd0455a89bf00f6 0x16c0bd8181030a 0x22ec0c38bf480b7 0x2ad410a88bf1472) (w 0x1b2a03dc9bf0682 0x5141ae8b6d030e 0xd0455a81d100f6 0x1c01f805b137e)) (q (w 0x232c10a8888810b 0x2b145248eea814f 0x22ec15c8055009e 0x1f5447f8a3900f6) (w 0xfc02d80a7042a 0x13c4b5407b800e 0x3b3c2948b6b01d2 0x2b6003830d0602))))) (q (q (q (q (w 0x3cc3dd8b5d06e1 0x34636883411176 0x62c29284b71e05 0xbfc18480d11aae) (w 0x2b45628377046e 0xd0410a807b137e 0xfc02d80a70da2 0x29543f5407b800e)) (q (w 0x126404240ad83a2 0x2c02a804f158a 0x1ec44680a7015a 0x156003803f00b6) (w 0x2dac52f8c2510f5 0xc7412d82930ee6 0x22041db83770c62 0x288c5208fd5044e))) (q (q (w 0x2db441889fb1396 0x6140c0817b10fe 0x1b4410b888310da 0xd044448847168e) (w 0x15401f81d1000e 0x2d0c29581fe80b7 0x4d4511807b96d6 0x5ec368885d106e)) (q (w 0x278443281850302 0xd0402a805b043e 0x14ac42e4055807e 0x5c09c885b1d9a) (w 0x15401f821f10ca 0x1d8476686ca80b7 0x16c44480170272 0x16e02a803f000e)))) (q (q (q (w 0x14a40748b3b165d 0x14402b827711fe 0x285c09a8b6d137e 0x2224368801706f6) (w 0xfc0e880070682 0x68a02bc05b00aa 0x2cec1438403183a 0x26fc47f85291d9e)) (q (w 0x2d1c368837b142e 0x16c02a84070682 0x40940579170810b 0xcd47ea8ac906de) (w 0x2542056c529018e 0xa1c0e08d41015e 0xdd48ad81110d7e 0x2b429488f716be))) (q (q (w 0xdf451c895e81a3 0x3442008fd5137e 0x85404288cb015a 0xfc02a805b00ae) (w 0x22ac10d8888807f 0x39c52488fe80ab 0x8142e88fd90162 0x3f540c080111d5a)) (q (w 0x42ea008c0c707fe 0x1441bd833f05a6 0xd0400884b10176 0x31c7ea81810016) (w 0xb5417080e68023 0x19b406385290022 0xfc14e8fd50436 0x1c2038117000e)))))) (q (q (q (q (q (w 0x5c5a18bfa8023 0x60400880550da2 0x46003803f053a 0x45c00bc21b1efd) (w 0x604008877f00aa 0x1c01f829d080e 0x45c01f80168023 0x284a00bc007080e)) (q (w 0x3b3c1434057830a 0x1b441a0837b142e 0x27f4123405b968e 0x2d1c1a0897f0bf6) (w 0x20c476787550da2 0x101c02b805b02f6 0x5c02a8011053a 0x2faa02bc007007e))) (q (q (w 0x2dbc7a780a9005a 0x245c12383d51faa 0xa1a02dc4070682 0x2161a0837b142e) (w 0x16e3688b4700b5 0x404a047c5fb011d 0x1b445a3808500b6 0x21202dc08f1d9e)) (q (w 0x16c0c285691c96 0x1b4402b821b0cda 0x4400b8055168e 0x1e003803f053a) (w 0x462dc86850aa5 0x24e200bc5232239 0x3fec1db403f87a2 0x16e29486ba80af)))) (q (q (q (w 0x2162bb8f772349 0x622047c6591415 0x3bea056c0950ade 0x7ec3ee40bb8c96) (w 0x1f5c022881d0ade 0x9458d8f6e81a3 0xdac33a811b0286 0x98c86790a70352)) (q (w 0x7ec86c80bb1f76 0x108c0688d8506ca 0x12d42108045103a 0x1f5c11884af0976) (w 0x3f48484025876e 0x943f185650a8a 0x107c022881d0462 0x961db87d70c76))) (q (q (w 0x1ac05dcf050fed 0x15b44af802501a3 0x4782814a804b 0x208c1db856d12be) (w 0x1b4c2368d3681c7 0x108c1b280e30c96 0x2cfc000882081c7 0x44645883b681e7)) (q (w 0x207208bc0450ff1 0x2ea08bc11714fa 0x2b401240f381e6 0x12bc25d81171d46) (w 0x107c3fc9117096a 0x107c23340258846 0x45c75180e30cc6 0x1fe425a84af0976))))) (q (q (q (q (w 0x45c7518567004a 0x9625a84af0976 0x2a52056c663076d 0x9441088170112) (w 0x45c751856d12be 0x12ec25784b521b2 0x38e2158252804b 0x16a2079c0f30ff1)) (q (w 0x39441db408f811e 0x15c44188f530257 0x2544367808f0fae 0x107c211802501e6) (w 0x12ec08b8ea30fc6 0x9625a84af0ff2 0x12ec08b8a311d45 0x12047c4b5095e))) (q (q (w 0x14a434340f3808a 0x52e2568d7c828b 0x154a0b2c5211225 0xd048a5417b8b72) (w 0x16634e80588303 0x10ca0c4c0df1c05 0xf04140411b8236 0x68e1e08c2a8317)) (q (w 0x6a0d2c3ff1ecd 0x1bec220401b8c62 0x6c631c853e834f 0x92001c22f0005) (w 0xcac1db41bd8e22 0x77e19683b68383 0xeda0fdc32f076d 0xc841db41fd847e)))) (q (q (q (w 0x87619b83b68423 0xeda11bc65d076d 0x19641db423f8cca 0x97e32683b6848f) (w 0xeda140c33b076d 0x24c1db42938646 0x25604a83b68127 0xeda045c08b076d)) (q (w 0x20c1db4087810e 0x91612283b68107 0xeda138c271076d 0x9d41db427384e6) (w 0x9ee13d83b684eb 0xeda13cc279076d 0x9241db42438486 0x9de13b83b68493))) (q (q (w 0xeda14dc2a5076d 0xaac1db429f8546 0xa8e15383b68543 0xa1a142c28b0509) (w 0xa2c12a42878516 0x946145825084ab 0x25a04dc28b0135 0xa2c04e40978516)) (q (w 0x1fe400080ba813b 0x257a05dc08f12be 0x1fda047c08f1e0a 0x2ec410808f0de6) (w 0x23e8188025804a 0xa2e32a80bb92be 0x1b6c41787a319c9 0xa9e3888024854b)))))))) (q (q (q (q (q (q (q (w 0xa2c0478e1d12bd 0x181c16f82508517 0x95c15042ab8c06 0x24f4040893e855b) (w 0xe1c1eb40819286 0x3440de88168563 0x1fdc389802481a3 0x205c068895f00d2)) (q (w 0x6f62b687dc81a3 0x209c0de86db12bd 0x152436d41bd9496 0xe943fb82c912be) (w 0x8c47a981bd06ae 0x20c408980250c62 0x195415541bd81a2 0xa2e14587d68557))) (q (q (w 0xfcc3ee41bd837a 0x6f4411841f1ea6 0x6f614580d11062 0x257c0de80a51c39) (w 0x4443f141bd811e 0x2afc3f14111837a 0x644021428b837a 0x1f7451b882104c6)) (q (w 0x1f5c118828b0cbe 0x208c07e81110556 0x107c5a385631f3e 0x1f8c06888310846) (w 0xa9c4af4043837a 0x72a021c8170086 0x96012841f1f82 0x9409e841f0a89)))) (q (q (q (w 0x15d405d402581a2 0x3d5c12b4025804a 0x14ac40e40bb862a 0x9601287e30086) (w 0x1ad451282df0535 0x1b92021c69104b6 0x1f7413e8111814a 0x344418857516d6)) (q (w 0x14ac3f18b471046 0x4f46db8820827b 0x4f64af852b0fc6 0x257c09e8a311039) (w 0x39ca047c08f027b 0x3742cb829704c2 0x6c428487810bca 0x10ac650852d12a6))) (q (q (w 0x2824417877d00f2 0x1b6c4168ac1104e 0x6f60b386b88323 0x1aea0e5c5d11fe9) (w 0x144c34d88450826 0x168c2d98eb7115a 0x16cc8b5894d0b5e 0x42418d822084c3)) (q (w 0x1d3c3be819b0496 0x18fc65886db105e 0xfbc74f826d0456 0x2fdc70c845b07c2) (w 0x58c1b5854d1d66 0x1d8c3ec876f0a66 0x273c0aa85310956 0x55438583688213))))) (q (q (q (q (w 0x145a084c109139e 0x219c34d833d037a 0x9844228eb70c82 0x179445685af0b46) (w 0xdc2a341bd8576 0x22b407e83c50bee 0x168c03a88450336 0x14742948eb710ce)) (q (w 0x23344a681bd0a26 0x26da0decbbd134e 0x32c2110c4cb0072 0x3b0c0de422b82aa) (w 0x26dc29585c30b8e 0x9864c881550996 0x264429581cb0379 0x42426081bd919a))) (q (q (w 0x15341f783e108ae 0x1b6c41287ed1d66 0x264476189af04fa 0x246484d88248213) (w 0x1b6c4e18ec30db6 0x26440848f910072 0x116c48c8f0a8213 0x741a9404b8096)) (q (w 0x26ea00ec10f0336 0x1c9c4d7878707d2 0x1b6c4178735003a 0x72e1798972821f) (w 0x8d4025826d933a 0x12e8ae89910452 0x14cc025810f12c1 0x1b6c41287ed0a9a)))) (q (q (q (w 0x9b2025c9911d86 0x9ac137823108b6 0x1db42a6915d0096 0x1fb400e85330e3e) (w 0x1b6c4178735104a 0x17ca025c9911d86 0xbcc4ce85f50992 0x26bc22d846112e6)) (q (w 0x72a087d15d1322 0x3d2c162899d110e 0x3c2c13783830f06 0x45744d7834f021e) (w 0x209c4e0877d0f46 0x1db439085310a9a 0x1fb400e85330e3e 0x1b6c4178735104a))) (q (q (w 0x7602589911d86 0x12e61e9107212d 0x20c150825720c5 0x43e88389a70c6a) (w 0xa840e5c25720ed 0x18ec04189bb04f2 0x4382114c99d213a 0x457211ac2770506)) (q (w 0x8a4179810f08de 0x90c151410f846a 0x3f8483b422983f6 0x8a415f834700ba) (w 0x17ac02989bb203e 0x425c025863f0daa 0x8d40878973187a 0xafc1a3837a80bb)))))) (q (q (q (q (q (w 0x1b542f5901f0452 0x9240e582a2821f 0x43e4dd810f1936 0xc430586a90535) (w 0xa6a0e5cc9b005e 0x8a612b84bf0486 0x8d60178eed011d 0x43c0e58229215d)) (q (w 0x17ac31084fd08f2 0x425c025863f0daa 0x42ba025c973187a 0x12e025847f0112) (w 0x2712087c523183d 0x21c07541cb821a 0x42ba054c0a903be 0x7244a641df87f6))) (q (q (w 0x26dc0858bd90436 0x3e43fe41c98996 0x77c0e482c703fa 0x41c408b8125115a) (w 0xad407380a9018e 0x2a68ae84cb136e 0x2f6410d841b1299 0xafc0e180fb01fa)) (q (w 0x4940ef88ad0152 0x21c83887f90692 0x32426589b722ba 0x3ac03080e7018e) (w 0x2a68a48826810f 0x4574018802d0a8d 0x46b4413402d81d6 0x36bc45686db133a)))) (q (q (q (w 0x1fe42b981250f86 0x63c8ae802d013a 0x132c4db80eb010e 0x32c71980e7018e) (w 0x12a016d15d01ce 0x14bc393404b80ba 0x22ac8068b8480bb 0x220c0348944810f)) (q (w 0xa4c15f409d968e 0x10ac3ff40c783f6 0x173417740c98b3e 0x4c007813c81f7) (w 0x2e446e184b7002a 0x45e2b486d909a2 0x182a09ec5691871 0x442a0e1c67f088e))) (q (q (w 0x19fc5db86bd04ae 0x1144b9851d0296 0x111c7df84b112ce 0x72631585730b5e) (w 0x25140efc2570d79 0x19fc8ab90970e2e 0x3efc258851d0296 0x18ac2b985af088e)) (q (w 0x7260e4863f0c66 0x1af2114c4b10295 0x4434124c8650502 0xe941ab87970e9a) (w 0x3f428e88891296 0x151c37e89b703be 0x89c1468ecb0d8a 0x18dc28e81c30cfe))))) (q (q (q (q (w 0x7244b88229134a 0x111c25884ad0c56 0x15d42b985770b5e 0x95c12386bc8393) (w 0x1fb459889b883bf 0x147433f81de84d7 0x94435880b684db 0x3cec8024035806a)) (q (w 0xcc05b81dd03b6 0x3f8401a86090a8e 0x1d0c37686108067 0x1ae445588ff0d22) (w 0xccc05a82dd05c2 0x219428e84e30066 0x9f449a845b0392 0x25c42bb888904da))) (q (q (w 0x3efc4c789a50ae6 0x19fc2ba85af088e 0xdfc51d82868067 0x1bcc1e984190306) (w 0x1b043648547067a 0xd659f85770c12 0x3f8401a82510de5 0x2ac27180af0162)) (q (w 0x24d433f80330a3e 0x3efc4c7826d04fa 0x15dc44485af088e 0x15d44d2857312e2) (w 0x263c0228c4a8067 0x252c2d784471f7e 0x18a2019c5750066 0x13407340358612)))) (q (q (q (w 0x8a4019404d81d6 0x2ae09b90088067 0x42a2058ce211199 0x22c3d640b58b9e) (w 0x6bc0ba808e8117 0x5ac46e40b79ed2 0x2dc1b7808e82eb 0x2dc03f808e8393)) (q (w 0xdd415b8d8883b7 0x24da0eec1790dae 0x8a644589830402 0x1782137cdcd07a5) (w 0x1fc0d7428382aa 0x2de24d80b680ff 0x28609980a10dc9 0x4be097824506c5))) (q (q (w 0xa8211bc2370dbd 0xd42145c27904be 0x3d3c14d42a7873e 0x13cc6c542ab86ee) (w 0xade4a4855c856b 0x2abc14a80630f15 0xe741d3810514c2 0x8c442b825d0752)) (q (w 0x1cd48c2877d1136 0x8bc665909080c7 0x98c1b98e050012 0x20bc39a877d0f46) (w 0x260ab815d0db6 0xefc2cd82710301 0x17d46c38da0820b 0x7f411e4181827e))))))) (q (q (q (q (q (q (w 0x1461398051057e 0x43245168b190d19 0x18c417425d8cfa 0x972031c63b1c82) (w 0x187a12ec6cd0c82 0xae664290e908e6 0x407a15ac2b5056d 0x41f215bc25f04ea)) (q (w 0x5404742c5815a 0x1694007c00f0026 0x89407b40138b6a 0x1b14063860315c2) (w 0x19f45168d690716 0x194436d4015848e 0x428462a88270d1a 0x31c68883bb072e))) (q (q (w 0x16e400985130d7a 0x19f438a8985002a 0x11417b8209048e 0xc747a440f78e2a) (w 0x44c0bd42c780ee 0x233a167c88d2022 0x42fc10a85e50b9e 0x1474795888d059e)) (q (w 0x18fc02282f7190a 0x35e4169c71512ea 0x11417b8d690dce 0xd047b242d58cfa) (w 0xa5c49c825b0dae 0x21a403b831d058e 0x18fc38a856b06aa 0xb3c10d90be858f)))) (q (q (q (w 0x173479982c7111a 0xb542dc8013115e 0x3994417877d0e6a 0x19f402282f71352) (w 0xb1e38a89750c7e 0x9444ff869d0929 0xf45168d69210a 0x20247d5868d15e6)) (q (w 0xbdc16386410bd6 0x19f438a8985008a 0x11417b820901ee 0x14b40c040f78e2a) (w 0x20b44e08a5f1582 0x3212163c827104a 0xbdc2b588331c46 0x5ea167c715008a))) (q (q (w 0x8e409f88af0cea 0x209c3a789c104a6 0x1c544d486db105e 0x15ac61c82ce8473) (w 0xbdc11c82d5911a 0x3b211cc715008a 0x89c24480fd08aa 0x420c5608cdd0a76)) (q (w 0x20b41638a0920ca 0x1bbc2b586db104e 0x16e445785971352 0xbdc00985cd0e2a) (w 0x384444640ed808a 0x165c2dc88af01da 0x144c87a40ed8e2a 0x27d478f8ab305a6))))) (q (q (q (q (w 0x209c4e0813f0cea 0x39845aa8e650f6e 0x26a42f680ed0472 0x30bc613899f0db2) (w 0x37c2076c71512ea 0x1c0c35d423984a6 0x1a7414986230d6a 0xb52169c25f04ea)) (q (w 0x1c5416987b70472 0x43ba16ac04505ee 0x430216cc17b0a6a 0xb6445790110436) (w 0x25d4167888d1ea6 0xbdc16a8d790e2a 0x86e38a8975008a 0x1acc33a872d1be1))) (q (q (w 0x15ac77242cf84be 0x1f2a16ac5cd08e6 0xb54446901100f2 0x22bc8748513059e) (w 0x16d42dc85a50026 0x30bc076821b0b2e 0x11417b8975184e 0x3dc1048715133e)) (q (w 0x11417b8715130a 0x31dc6518fa481db 0x44de40f7804e 0x388c63f4209927e) (w 0x684419821b9722 0x3b402282f70ad6 0x28b41cb8c64859f 0x361c1658cb885b3)))) (q (q (q (w 0x19bc09f853b0a5a 0x2b0416c89431572 0x20b450489c114be 0x44c36d8827104a) (w 0xb2e49e86330dde 0x8346f285cf1171 0x4340e58bd910aa 0x28b400a840900f2)) (q (w 0x24f4104804505ee 0x2acc63f42dd81da 0x19ec4fa8f1f0982 0x2d4440a8675059a) (w 0x1d3c4e08067027e 0x248c36d882f104e 0x2e9a033c6330dde 0x102408690bf0526))) (q (q (w 0x2acc63f85f10d06 0xbdc03386d70682 0x18cc0768209008a 0x10242f840678f6e) (w 0x172445c8c7f041a 0xbdc03385e50b9e 0x4fa033c0ed008a 0x124c33a87cd1382)) (q (w 0x215437380750dfa 0x142428e852918fe 0x18cc076820900ce 0x1ae473080c680cf) (w 0x19d431642cd8d66 0x19c289869f059a 0xb742f689431572 0x18cc16587b7155a)))))) (q (q (q (q (q (w 0x1b6449e894510ee 0x19e16780ed0412 0x1e4433a8f470cdd 0x1b6c41389c105b2) (w 0x35e47db42cb90ea 0x28fc32186e70be2 0x459f909f0596 0x11417b82cf00ce)) (q (w 0x2b82033c0ed0412 0x91c14681a71466 0x4c2b58b90834f 0xb3e02282f700ce) (w 0x282452f8c5101ed 0x209c41283a90e9e 0x18cc36d8bf3105e 0x328c63b40f7821a))) (q (q (w 0x1d3c5048a5f0336 0x39944178827104a 0x250a16cc63300f2 0x3dc16c81a71c22) (w 0x18cc1678877021a 0x251c49e89450906 0x13942cb80ed0412 0x3de03380130a26)) (q (w 0x315462883a9004d 0x2d5c36d88271412 0x225c59a82d904ae 0x21d4493909f125e) (w 0x40d08b3f1262 0x16e400984e501ee 0x11417b80670b2e 0x86a013c0ed0412)))) (q (q (q (w 0xbdc2b5883301da 0xf41284067808a 0x17ac4048fab15e6 0xf633e80150c82) (w 0x250c55c86390471 0x82449e8027007a 0xf6076806710ee 0x33d207bc67d09fd)) (q (w 0x1b6c4168ac11bb2 0x250c55c863905a6 0xf43db869d01ee 0x24f403388770032) (w 0xbdc01380ed0412 0xd42834019808a 0x3edc2e6851308e6 0x1b14373869d0be2))) (q (q (w 0xb2c51f87b70c86 0x68459f825d1862 0x3b410480190002 0x11417b80270da6) (w 0x314431c8a588033 0x24f4241894310ee 0x384449640358b2e 0xf0c43a8927112e)) (q (w 0xb5401a8001167e 0x165c2dc80130d1a 0x11417b80270032 0xbda00cc0ed0412) (w 0x6429180451b22 0xd62e68168804f 0x640138d5f0025 0x207a00cc04505ee))))) (q (q (q (q (w 0x16c461c917521ae 0x157c4198ef501be 0x6602282f70032 0x91c34081fb0d79) (w 0x2384475808e804f 0x14a48b28490807b 0x14a443340678a12 0x3de00c90ae81db)) (q (w 0x23320b4c4d70bc9 0x269c44589370b5a 0x260c3f0888a83f7 0x24dc1e888cc8437) (w 0x32bc7d242399116 0x269c4c1888b1cca 0x269c13e893684a3 0x1fb40b1801c84bb))) (q (q (w 0xdac75882f1104a 0x1b6c41787a302aa 0x35446c38a98803b 0x20b43d18a5f1582) (w 0x10ac08d882f104a 0x220c43a88810db6 0xa6a08dc88510fa 0x15dc2f3405180a2)) (q (w 0xb3e00c911a8597 0x642b5841122c1 0x24dc2b088cc85ab 0x233a16ec9bb134e) (w 0x24e44c288af0146 0x6416e87111366 0xb7407080a38db6 0x51c16786db0032)))) (q (q (q (w 0x51e00c864481c3 0xb7600c8bbd1309 0x38216fc0190741 0x13440078b930b22) (w 0x38616a8b910bc6 0x51a172c41b01ed 0x3dc172825701c2 0x2d8c5cc841681c3)) (q (w 0x38c441380e109d2 0x3dc1728257064e 0x3da070c2df05ba 0xfbc1b942e783de) (w 0x26ec4d38937119a 0x283c672800885df 0x24e44d488cf04c6 0x1e8c17787111366))) (q (q (w 0x173c1738e31105e 0x152c167801901c2 0xf5a004c2df028e 0xe1c00791a51726) (w 0x10745c884d1109e 0x95c0a3801905aa 0x2e2c11c40e181ee 0xf6416780f70032)) (q (w 0x31b46a942f18012 0x99c15383ab0dea 0x319c0898ad31392 0x24e44d4888d1eba) (w 0xa42133c7111366 0x99c11c82f11f8a 0x209c3d187351412 0x6407086db105e))))))))) (q (q (q (q (q (q (q (q (w 0xf6416e82cf01ee 0x134c10242918012 0x16440518a5d02e6 0x178c268800f1726) (w 0x51c16782d51722 0x222a051c29105be 0x26bc4d389370326 0x282405182671376)) (q (w 0x20bc41387a30e6a 0xb3c00c82911c62 0x241ec82df05ba 0xe1c2db83d68147) (w 0x267a0c9c41d1e56 0x46c49c89a9001a 0x64c11c86db0e22 0x3dc00c825704da))) (q (q (w 0xf6416f82dd059e 0x130400485cf234a 0x17342e4800f0a3a 0x24e2006c1470146) (w 0x1e8c1778711214a 0x173c0068e31105e 0x51c00483d90146 0x219a004c2df0032)) (q (w 0x2fcc3a1839719fe 0x6444588ad0216 0x20bc3a782df01ee 0x22ba006c2cf0db6) (w 0x1c4444680a393da 0x1b6c4178735001a 0x116c033400d859e 0x418208dc9a71116)))) (q (q (q (w 0x26a4446886908b6 0x142417b811b0e22 0x45b42f28de50abe 0x20b4560800d0b66) (w 0xb3c16f80190db6 0x64861400d8012 0x64e86b800e8237 0x8162af85cd0b92)) (q (w 0x144c133c5a3001d 0x15dc16590d70bc6 0xa9e5c8800e8523 0xb2e2af86b71eee) (w 0x8e4388803f119d 0x8e608d82cf0032 0x3ac449b871118dd 0x8e40f582cb05ee))) (q (q (w 0x46c36d882f0f46 0x2416780f70032 0x464c0d5423987b2 0x20bc0a1873505e3) (w 0x194a17ec6db12c2 0x8e400643018032 0x36aa006c0090522 0x26ec4d383730e12)) (q (w 0x26a422d8c7a8613 0x1e8c52f83090e22 0x6436d882f104a 0xbda184c2cf05be) (w 0xc041738309040a 0xbf218dc00d0012 0xc2412b841d072e 0x8e42bb820505ee))))) (q (q (q (q (w 0x24006831b07b2 0x2618082cf01ee 0x36466891d10cd 0x219c294818b1bc9) (w 0x233420c8a9d0396 0x98c7a4871d062a 0x1e8c16e89bb134e 0x6436d882f0efa)) (q (w 0xb3c18082e700f2 0x24035811b05be 0x116463d420581ee 0x4044457859f05b2) (w 0x3d2418a84190782 0x81438889b31352 0x1df416e82e700f2 0x1b6c4128a5f105e))) (q (q (w 0x1ac08d82cf05be 0x81618080f70012 0x1e8c5da8c8b1199 0xb3c00c86db105e) (w 0xf64180806b0236 0x8e600480f7040a 0x2ed416ccc8b119d 0x20bc3d182390e22)) (q (w 0x1ac08d82cf0db6 0xf6418080f70012 0x45fc0fd4205840a 0x98c15241fb9376) (w 0x7ec38889a9119e 0x1ac08d82cf0032 0x173c18080f70012 0xb1a11cc147040a)))) (q (q (q (w 0xb744d3899d1832 0xb3c16f80190db6 0x3dc11c826d0982 0x8142e685c9001e) (w 0x9a47f842c7828e 0x361c1b6834d0956 0x309c0a6852d0bea 0x1c444d488cf133e)) (q (w 0x9b41ec84db058e 0x3c260823905ce 0x8142e685c90b9e 0x1d3c4e08a5f1582) (w 0x209c412882d0f46 0x51c16e86db105e 0x1ac08d82df059e 0x81618080f70012))) (q (q (w 0xb2c4568a071199 0x97413182f713a2 0xc0400c89bb134e 0x46c16f8079040a) (w 0x8e607b800900d6 0xbdc16582a5119d 0x1c444d4827d04c6 0x46c16f82cf0472)) (q (w 0xc0407b800900d6 0x276c1334239840a 0x3f44338e0d0a86 0x8347618199108a) (w 0x274446688ad029a 0x6401c8bb50abe 0x3dc035811b05be 0x2ed43d182d88073)))))) (q (q (q (q (q (w 0xe438886db105e 0x81411c82e707b2 0xc04004806b0236 0x502004c2cf01ee) (w 0x35cc5cd847b151a 0xb540bc8ef71722 0x3dc55b81470dae 0xb8407540398012)) (q (w 0x1d443385291756 0x4641068bd900c2 0xb3c00c88ad119a 0x2407b8ab705be) (w 0x22bc1d68c5481d7 0x209c0758b630e22 0xfec01c811b0db6 0x95c55b82e51fc2))) (q (q (w 0xb7400482cf01ee 0x2416a81dc8283 0x268c67f41dd828e 0x8e61098867040b) (w 0x82c133c4d31be9 0x2334152c5cf04d3 0x94485f81430472 0xb3c07b8019123e)) (q (w 0x20bc39a8009028e 0x77408d82dd1c62 0x21a2128c14105be 0x233a102c213040a) (w 0x1c440a18205054a 0x9440898fa517b2 0x3dc0ee811b00f2 0x1d3c0048147059e)))) (q (q (q (w 0x504718882f0e6a 0x1a8a0eec2df05ba 0x14a43388b070a0a 0x3f8407582dc840b) (w 0x7741fa8cd907f6 0xe408d80f70012 0x21a410288ae81d7 0x31bc3408213041a)) (q (w 0x3d4c5ec8711133e 0x46c03c80eb0226 0xfd47f08cd90072 0xb740a081dd07f2) (w 0xd9416782df01ee 0x302c0e440398012 0x22c0ed40eb82ea 0xbc20a0c57702ea))) (q (q (w 0x1cd43f6854d0286 0x76e718882f104a 0xbdc1cb845b0282 0xa441148b590b86) (w 0xb7c07b888b0aee 0xe429b800906ca 0xb320eec019134e 0x91c17182e1035a)) (q (w 0x1c1c1fa8fe107f6 0x219c2948bab0836 0x95c55b88ad0e86 0x2e441fe8192835b) (w 0x8bc18541938abe 0x1e9406e824b1eae 0x12ac3ec878102be 0x236c26284c309d6))))) (q (q (q (q (w 0x64c17b845b0a62 0x297c56081ad00f2 0x2094416874f0efa 0x269c0ee86db105e) (w 0x3dc00c86d9135e 0x14dc00482cf05be 0x116c0ed40dd8072 0x50410085c305ee)) (q (w 0x3e842bb8291064a 0xd9416f80f7111a 0x1c444d480390012 0x4414637415f81ba) (w 0x22bc0c9841b05ee 0xd9407b8257156e 0x37438880390012 0x368a0d6c15f059e))) (q (q (w 0x28a0edc53117b6 0x13ac0ed85c30576 0x236c26284c30a12 0xe40c982f708b6) (w 0x37438889a91366 0x297c3f6882f0e6a 0x1b6c4168ac1104a 0x6b416f815f059e)) (q (w 0xe437980088073 0x1444070400981ee 0x1c1c28e800f0b92 0x97c12b841d0836) (w 0xe60a3800901ee 0xe5c1938deb211d 0x20bc39a84170836 0xe416f82dd1c62)))) (q (q (q (w 0x648b081471722 0x11a06ec11b01ee 0x23342db88ad0232 0x3c28e86b71e56) (w 0xf641b4814304b2 0x1b4c4d7830101ba 0x20bc39a87a30012 0x51c5c880391c62)) (q (w 0xb7c16e811b22c2 0x2fc2023c0191376 0x36404d833305c2 0x6bc5cd84bf17d2) (w 0x5e477b886316b2 0x51c5c88039008e 0x648b080f70012 0x41c1eb40478236))) (q (q (w 0x1c1c289800f010a 0x10740a0841b070e 0x435c004825f04ae 0x21607b801922c2) (w 0x26e7bb85d1001d 0xd1c0308e631d2d 0x72418a8cd90f5a 0x267206cc1750836)) (q (w 0xb8c16d8d971276 0x2d641cb80d91fc2 0x26c46684b3126e 0x38c441788270efa) (w 0x435c17b80850c7e 0x458402382910326 0x2416f80191376 0x3a023c0f70236))))))) (q (q (q (q (q (q (w 0x2165c88b950476 0x22bc85083ad17e5 0x2e4401c863f010a 0xb7c0a382dd05aa) (w 0xe602387110236 0x50414d8a6b0835 0x26c12f8257083a 0x3762bb829121ae)) (q (w 0xc1d38107115d 0x40c0b1853307d6 0x1e8c31f89b31eaa 0x20943f6882f0e6a) (w 0x24ec4cf40039c62 0x2d647f082e31b2e 0x24e47d080d9075a 0x20bc413877d0006))) (q (q (w 0x233c06e863f1c62 0x4042e182f70136 0x15dc148819321ae 0x11c38880390a6e) (w 0x2416f80f70236 0x35d4013899c8007 0x440c030845500ce 0x27dc12d81430546)) (q (w 0x23347ae83690b9e 0x2b0420c8e1707b2 0x20b41cb82270f46 0x1b6c5f99091105e) (w 0x247c0a389bb05be 0xc0c7801905ba 0x3dc12b800904be 0x81c2438a8e804f)))) (q (q (q (w 0x37942cb85910a76 0x385c3a188cd10ce 0x1e5c4e7874d0fd2 0xe5c45689c90f1e) (w 0xb7c07b841918f2 0x63c00c891f1376 0x14a487240398006 0x84c1068867115a)) (q (w 0xc411e404795de 0x90c340860b089e 0x11c466803193ee 0x3c15b85c90072) (w 0x30f413685eb173e 0x644dd8003004e 0x97c0a386d305ba 0x9e07b82570012))) (q (q (w 0x2d6420d86490535 0x64013893704f2 0x3dc12b800904be 0x27247e288cc804f) (w 0xb7407b830111ca 0x9c718882f0e6a 0x644dd82df0006 0x35c5cc8cfe8073)) (q (w 0x8e446685cf0416 0x11e0a1818f123e 0x1a0410980ed0d79 0xfd47f088cd19b2) (w 0x33b430e804707f6 0x1d3c39a8fa50072 0x17ac5cf882f104e 0x86c71890bf0c82))))) (q (q (q (q (w 0xb7448f80270c7e 0x63c00480f7028e 0x9e00c800305be 0x7436d870b16e1) (w 0xbdc00c89bb05be 0x9d4311401d8006 0x22b422a8c790d3a 0x26ec00191970e32)) (q (w 0x95c004825f0032 0x1647e3403981ee 0x17ac12f869d04ea 0x1e5c3a681bc808f) (w 0x22b40858351231a 0xe5c01c804718f2 0x2430684070832 0x55412b89bb05be))) (q (q (w 0x30f4136800305ee 0x640138193003a 0x16c433403981ee 0x67438782130d22) (w 0x55438c85c7090a 0x1e8c42187a10e9a 0x1a046cb405b9d62 0x16c46689f70486)) (q (w 0x7461e803907b2 0xc16f819305ee 0x97c01380191376 0xe607b82570012) (w 0x42c466820d17b1 0x12c03088ad208e 0x9e41458ab70536 0x97c12b8039126e)))) (q (q (q (w 0x64001800901ee 0x3dc8828ffc8073 0x64c00e893705ee 0xe431f80270006) (w 0x2ca025c01905be 0x1b24012837f026e 0x425406980cf0d8a 0x31e434e827f0626)) (q (w 0x961fd86d5024a 0x17ac0e18b031d7d 0x89c294802d0c82 0x2a41ab8867133a) (w 0x94456810b0e86 0x1d3c0c98419072e 0x24dc1fd882f0e6a 0x365c3548620805b))) (q (q (w 0x89c12d86410bd6 0x2ec1258297133a 0x12c466802d062a 0x743be89370daa) (w 0x1e47188193105e 0x6401380390c7e 0xc16f800901ee 0x10ac2168040803b)) (q (w 0x1d3c39a8a090a76 0x20bc41386f50f46 0x2430686db17e6 0x44c180801d05be) (w 0x374c45740278006 0x53420c8c79072e 0xe348b188ae805b 0xf642028497071e)))))) (q (q (q (q (q (w 0x1c4407b81eb005a 0x14a4434402d8602 0x19d43a681df0e86 0x22bc4e487930f2e) (w 0xb7c20c8c79072e 0x95c00e87110006 0xb4467803101ee 0x17ac15c82b70b92)) (q (w 0x44c0138c2f04da 0xc0a382dd0da6 0x2412f801d0e22 0x3ac2013c0f704ae) (w 0xb612b87a31c26 0x273c151825b06d5 0x27b4480878f00c2 0x95c0238c788063))) (q (q (w 0x188c029829e8073 0x1a7413a86bb1d3a 0x3dc12b800904be 0x79429e8b0a8083) (w 0xafc1da838d03c6 0x22bc2d980390082 0x365c30386810062 0x1b6c617826d0bd6)) (q (w 0xbdc0aa802d105e 0x9c29b81930202 0x97c00e87110006 0xc0407b82570012) (w 0x233c1068e92804f 0x89c82383ad0216 0x2adc14d8061115e 0x95c0138279055a)))) (q (q (q (w 0xc00480f704be 0x384a013c01d0e22 0x233c48e803f19c2 0x1cd44f688af1716) (w 0x3dc1808e31105e 0x18fc00e87110006 0x3da016c2df004e 0x1cd4051802d156e)) (q (w 0x743888e31105e 0xe00182df004e 0x1a7415b85eb1449 0x97c4ee841d0b36) (w 0x14c150401d84ae 0x1a7413a8e9d0c46 0x742cd87070d82 0x95c12f841b083a))) (q (q (w 0xc0048019003b 0x385c180402781ee 0x1b6c41787a30de6 0x9c31f80191376) (w 0x3dc001806b0236 0x6c40e6402d85be 0x1e416582dd1832 0x20b45608827133a)) (q (w 0x46c013863f0db6 0xb0416f800300d6 0x3dc00c88cd13ee 0xc475982f68063) (w 0x18fc36d882507b2 0xc035811b004e 0x2a62018c2df01ee 0x41940d88cdd0466))))) (q (q (q (q (w 0x43460c895314a6 0x26744d780790c7e 0x8ac13081088073 0x183420382f702aa) (w 0x9c03c863f0012 0xc035811b05be 0xfe00c89bb01ee 0xe40188a9d0831)) (q (w 0x1d3c41382dd005a 0x1b6c4168ac1105e 0x1bcc180803f0326 0x46c013863f0032) (w 0xb7c07b800300d6 0x10141c68aca805b 0x30c80f847704ca 0x53438e899904b6))) (q (q (w 0x2a7420c89f7119a 0x1b4c37989bb115a 0x2e7c03e85eb0c82 0x19fc2c885c08063) (w 0x233405a86bd0162 0x219c10681430a52 0x4340e58bd90336 0x190403e803103a2)) (q (w 0xb7403c8009005a 0x1b6c417874f0f46 0x1bcc180803f0326 0x46c013863f0032) (w 0xb7c07b800300d6 0x26640a180b4805b 0x72c4568c23037e 0x92c433800d044e)))) (q (q (q (w 0xc5419e833319b2 0x20bc3a7877d005a 0xfc0c982dd0db6 0x1e431f86f30602) (w 0x1ac08d82df004e 0x3600c80f70006 0x74a016c3d91915 0x6440d890bf2202)) (q (w 0x1f44cf8c271aea 0xb446785cf13ee 0x18342a5819305ba 0xc044d980790012) (w 0x20b4560882f0f46 0x3438886f30db6 0x1ac08d80270c7e 0xb616f80f70006))) (q (q (w 0xf640168b7105ed 0xc0445783c10832 0x3438886f30db6 0x1ac08d80270c7e) (w 0xb616f80f70006 0x2f641068bb5119d 0x3438880792022 0x1ac08d80270c7e)) (q (w 0x74416f80f70006 0x70c0d18cb28063 0x21a4467864100fa 0x35040b386708073) (w 0xe4499859b0d3a 0x67446788690a52 0x5545509109108a 0x2614080819305ee)))))))) (q (q (q (q (w 0x2400c802d0062 0x1d3c3d1830100f2 0x1c4437986db105e 0x46c013863f001a) (w 0xb7c07b800300d6 0x51c82280b48013 0x6fc6118139026a 0xc54125822719b2)) (q (w 0x233c36d882f0efa 0x1ac08d8ce1123a 0xc0416f80270c7e 0x2419980030de6) (w 0xb6006871101ee 0x86485f80fd06c1 0xd0c113802d115e 0x3364670824b0b36))) (q (q (w 0x1df40048315064e 0x9c31f86db105e 0xc035811b05be 0xe006871101ee) (w 0x3a004c5731b81 0x357c23485e909ba 0x1404007400d8ace 0x15cc50a800908d2)) (q (w 0x1aec6dd800d028e 0x148c07b80ad04ae 0x433c4ce40278006 0x26a2016c2ef134e) (w 0x1c44850899f0352 0xfcc6398657005a 0x17a400785b709ae 0x10346af800d08d2)))) (q (q (q (w 0x148c0a382dd0ace 0x11fc00c80890602 0xb601380f70006 0xbbc4d391891339) (w 0x18c4cf4031915a 0xc438886f11366 0x3c2808abd0c96 0x37b417984690136)) (q (w 0xb42b98a150012 0x148c0448301004e 0x11fc07b84070032 0x5348c8402d8006) (w 0x7ec38888cf1352 0x2241808147081a 0x46c001847f0032 0x9c07b802d00d6))) (q (q (w 0x166c5198bbe8063 0x2c2c34e8255012e 0x39bc8bb8a7302de 0xfcc236810f006a) (w 0x192c23586d3225a 0x9c018860d1dfe 0x640a385230ace 0x3dc016806b0006)) (w 0x63 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980123703),(1,1638521),(2,139104932773974),(3,100609676443681),(4,14899912905),(6,130306558001353),(7,14631420108),(8,139099832033332),(9,16980353230),(10,9335083946572208734248),(11,139104194699465),(12,2072697),(13,38387195256940211869229097),(14,9298199454627651813416),(15,117658012811350),(17,7241082702925541322193140550180889),(18,38385799341367537435388350094522949685),(19,991272),(20,68916667879307815548166169),(21,12953452605),(22,991285),(24,1736825),(25,1031443625975324792),(29,127008962437172),(30,1031442525657964690),(33,76170886951889318751567911),(34,2072663),(36,972888033719427208),(38,936845489248239751),(40,70124560519167615516966952),(42,9150287705672744706081),(43,106113543675944),(44,8523427190833897922695),(46,222656808927236),(47,959364588171845684),(50,8701401335782853755795872046882841),(52,16711688345),(53,12953264180),(54,10330559509787341668357),(56,1071982619355644077),(61,9187586559574378209367),(62,127008962355252),(63,972861642218987560),(64,7084238830028674629696),(65,110510113611816),(66,118761685491865),(67,386601978054487695099226113023435073650719),(68,106115153993800),(69,117108257103912),(71,9798992004),(73,110510650499112),(74,110511187370024),(77,1004421478455279775),(78,136896043286552),(79,905329639114735656),(80,9187451443338280116276),(82,16712015912),(83,9150296712871999447073),(85,614082641537667584993763958904),(86,15638011944),(91,972894629782560904),(93,89467631891887675096342536),(94,138546787024920),(95,47522051017480196892684665266186100740),(96,4683326650489069047411050204173707599283388433),(99,12483698728),(100,309517654655852341340592898077),(102,1139536064412196919),(104,84122438516868),(106,7600914342913118437519),(111,14430150857),(113,8458391268877382425687335446683673),(114,586846449257846766231025156228),(117,972894630252568729),(119,139101173375029),(120,968387183005393049),(121,16980582614),(122,1139532216189657287),(123,1572985),(124,135800693096500),(125,1117015317564457080),(128,11073994836),(130,9076667382909312073768),(131,14295474329),(135,1044962121573015688),(136,16711876648),(139,16711925975),(141,10201538584),(142,314467903544975822718402609183),(143,84122639949876),(145,1031427681042202664),(147,117107988783156),(148,574473699875714457777005248644),(149,16712122408),(151,846760851511083048),(153,117108257234996),(156,117108525670452),(157,117107988668468),(158,136903963369679),(159,13134568225872584286281),(160,117110270533672),(162,106112604029064),(165,1040457422635442381),(168,117659958681654),(172,119998505593084561550729220),(173,69823399088004176815374468),(178,923344037020311688),(180,122059751006405),(182,16912449656),(183,1044947826982265005),(186,972894629782560915),(187,103364361871412),(189,139104059891764),(190,8523395679932774604932),(192,3992318007128340062201930750295545948561547332),(193,702645114753835061),(196,9335097454621573562544),(197,66800826248541567678816308),(198,16711360552),(201,1761493),(208,139102650900633),(209,62871669760841433184608308),(210,609128765908023778373759320208),(211,76473007694820935024934952),(212,31133566480215799031472148),(221,389329884951174371177438964367626783047694),(224,106114751766568),(228,7969849224387309486212),(231,544759510679549850211432243333),(235,1135025867581939868),(237,465557455375849714290480586975960029798425),(239,1062975420101042216),(240,31435871731111196889497625),(243,8486533710934493569077),(246,9335169512766306910328),(247,12953567272),(248,238048294379540),(249,1121515065478119476),(251,118207701516312),(254,95118829191208),(255,75264044950195159594098772),(257,932349587141902486),(260,139102448681024),(264,106114751782952),(270,106114751537192),(272,1135024766794563636),(273,16980295766),(274,139103791849648),(282,7932924201697455186054),(283,136905708314664),(286,1044931881580167208),(287,136904835670056),(288,76170259604968678054133910),(290,90718635196456),(291,15638241320),(292,74962108724259270552780816),(294,9076766458802043297844),(295,125905155432500),(297,8458391268877382425687335111139353),(298,1026915284114505769),(299,12953460776),(300,1108005919353659542),(302,623991299749632836744430034969),(303,15638257704),(307,69521425950593787916181647),(308,569519521387264314459261493398),(309,1022613430278222710361074950169),(310,125907840278568),(311,544758907138842131446205947957),(312,100617059360808),(313,96218475716648),(314,127005338427432),(315,100616522227752),(316,127005875298344),(317,127004801294376),(318,3800421132487614603289),(320,11879456808),(321,31133566489222998286213145),(322,819750800901324841),(323,1035923583015108649),(324,1035927981531652233),(325,1040432131048800296),(326,125905154768936),(327,1121531562515169320),(328,14899912857),(329,11879702568),(332,116558836457502),(333,1044931881714614312),(334,711654513232584737),(336,1044931881714384936),(339,119861264703692),(340,12953551023),(341,609136623999638260204197675048),(344,9298019304593834606645),(346,74357645737890768139714710),(347,1108012517094187048),(350,4611924725152235003912),(351,12483674284),(354,1062962225491607592),(356,16711688264),(361,69821922911600524665585704),(363,68916667879370488583364633),(373,6004321182859828938078344638955526),(374,1139547059529130104),(377,15369674953),(378,20937876489859058136833809813831073800),(379,14362288214),(380,15385156547615750807578),(384,12214804534),(385,614076595801589187452196012063),(387,12953444519),(392,131402243891334),(399,11216408561937858002960),(415,135802303840308),(416,12282388532),(417,12550823988),(418,12013690932),(421,981897982155620454),(428,120960574939289),(429,103366039732276),(431,97867541938228),(432,846774597487591476),(441,1396172513494884393),(450,14362550358),(456,135255098351771),(457,113260906021007),(458,74357276821013795578536114),(460,292763114783580182),(461,262462935623779314522724147206),(471,963875881897402454),(476,103916399468596),(477,139100906020916),(479,106115557072948),(480,106115556941876),(482,542282119628050410523604418692),(484,4685720709746108080148),(486,139100905906228),(487,139100905775156),(491,9298010295745312423989),(505,127008023060676),(518,14430052511),(532,75264044977217307382284420),(538,981902929958609095),(539,3210012722241076404232),(540,963870386418819095),(541,1139527264225919060),(542,614090199131996715687700930599),(543,1135037413527888044),(546,76473007717344430653481012),(548,37782658488106155097006109),(549,4685855830929202978841),(553,1026937276964839556),(562,15532775520806256164884),(564,14698610896),(565,8523368657784785150085),(574,1035945575865442438),(576,108202698242191939462537254),(581,26296424243129542303227924),(586,589330793846625478553500041268),(590,1031443076219510932),(592,41209232301602721485733936582791241753),(594,136903559659592),(603,136903896260808),(604,139102651064453),(607,1040437629076996246),(611,986407079945412756),(613,16913473660),(614,968387732627185817),(615,1044961021390094500),(616,14899937485),(618,139104865665144),(623,136903493492919),(628,106115624190109),(630,10330505474288394600455),(631,84627943648315083336130577),(634,8228180198764080906376),(666,139102919041076),(683,1135033558458220609),(694,16711868617),(696,16711868569),(709,1387177410411536413),(711,136903559790678),(717,106115557081140),(733,11437553343881332318233),(738,14228111447),(745,9076784491345179041942),(749,136899398795288),(760,16980222140),(763,8080633258427125235852),(764,84625951183758698876117000),(765,16980582613),(766,117661972889672),(768,38388006922709194332610601),(770,9335083923479846879284),(775,124825465155388385798840342),(777,59485184138906111196293110936906121220),(779,108206203155103788065808425),(785,1071984270166769830),(786,125358754955364),(787,13208364209366676987945),(819,26296350433634148407255060),(820,1896075923242672198),(823,1878047777884643353),(824,130857722978449),(825,7220844859465535402885146231734321),(836,1031430430359216180),(839,1135037413527748780),(843,1648378493358686254),(849,131407076245678),(850,30527775260712291088408584),(854,963886881442824264),(859,118761685885087),(869,117657945415704),(885,1139548157161881652),(889,12953509940),(908,572004986129932319),(910,11437553313091718209561),(912,218254266122244),(913,227053312335910),(915,222652312633348),(916,846825948168123464490605592598),(917,8117436684477735870612),(919,16711983257),(920,3514653),(921,1769972931565568044),(922,3547445),(929,10330505473189151449105),(932,3449113),(934,3514649),(937,3416349),(938,117661972496408),(939,860291444891828382),(943,3514655),(947,3252517),(955,2109551357672841624852033526038545),(956,3481897),(960,3911115112128344326160),(961,1783483730447679532),(962,116556621840449),(963,1819512527466643500),(969,563009332753899549),(977,3547447),(980,42040648717225507679179721829435736072),(981,16644751446),(985,8560320698775009566884),(987,139102986289204),(988,16712007893),(991,1824002384541089808),(992,14765711561),(999,3481929),(1000,139103120851149),(1005,32039854985043497118449708),(1007,1040453574210543817),(1010,12581147876616525348872),(1012,3514709),(1013,138555176247361),(1014,3383639),(1015,139104932896981),(1016,31133566520765789206003734),(1017,3514711),(1024,3481957),(1030,3481959),(1033,1044953874296266888),(1049,139102919524567),(1052,127008090284239),(1054,3383679),(1055,8449599697538193727694),(1056,38387453524891684802379814),(1058,10330505459994743455761),(1062,1135037413527748797),(1064,116556286443604),(1072,139103657238630),(1081,125358687879268),(1084,1062976521022079152),(1091,89464347903039054343864345),(1096,3800421132487614603295),(1097,68916889258320926688739460),(1101,1387164214594281513),(1130,1040449724912705683),(1132,127007083143303),(1138,314462462345625762575249825817),(1139,8560262142083443753095),(1140,136902620020800),(1142,125731421515212475276140561),(1147,1107989974219931700),(1151,103366375276596),(1152,4611924725152235044872),(1156,623991905983898520424210333897),(1159,118761014403217),(1163,103366039478324),(1164,10330505473188882989061),(1165,671105619348324376),(1176,7181353014),(1181,1878056573977665577),(1188,1062972121566273712),(1192,1117012568181407864),(1193,99135643833552435346219033),(1195,9150409303414520447096),(1196,1396163717603188767),(1199,1116972980930379896),(1207,76170517971993845298725020),(1222,51344007465686460214881445865014476825),(1228,1261089810957910024),(1232,4624924244112231435692331976654901),(1238,1139500876215517236),(1248,3416421),(1251,28412966809682178847457288),(1252,1387155418501259289),(1254,1139547607807819828),(1255,3383607),(1257,154485544902678),(1262,12953428020),(1265,1396163717401862175),(1267,118211393167510),(1269,972894630990356532),(1270,1387177408263856153),(1272,981885336094474395),(1274,139104798736604),(1275,106115691282591),(1276,139100100599860),(1279,139100905914420),(1281,2548021),(1284,3416405),(1287,1396172513025007638),(1288,74960337616120477553459252),(1290,14295867593),(1291,1107986125392363572),(1295,99135754586070623149301765),(1296,135802303709236),(1300,136905774579798),(1302,139103590645948),(1304,2040023),(1307,16711876791),(1309,1135011021691519029),(1310,74961333785319406343454750),(1317,3416373),(1319,139101979771037),(1320,1535774206540029981),(1326,118210788843673),(1327,3383655),(1331,7010478902823754031246),(1334,68916889244802979571408948),(1335,139104999415860),(1336,139101979516980),(1337,9298230997419579539653),(1343,968374536339898420),(1344,10330424396301230874632),(1347,972888030699503761),(1349,106115489980583),(1352,1108009767845454002),(1357,1126035162209747122),(1361,923346238124040346),(1362,1139531116677685405),(1363,139102986289309),(1364,13134545706772720951337),(1365,1139542110049198132),(1366,139102986395700),(1371,12953510045),(1373,106114683756605),(1374,9298230997419579539660),(1375,136904768676053),(1377,106114684543133),(1381,8117436673482283974708),(1382,8412616117598292582454),(1384,9076694401206528942132),(1389,1031422181739896884),(1391,1261083214357930004),(1392,1139538264443338916),(1395,1823973793681547270),(1399,38386530966984125631946777),(1400,257515709381291294091886379016),(1402,93695551328666361425813529),(1404,1265562078530797588),(1405,139103590129716),(1406,9187523500929902125108),(1408,819741999438700567),(1409,8560320698775009263749),(1412,84930433299070833855250452),(1413,14765719697),(1415,1121531562716471449),(1417,10957937967175269867545),(1421,1130522268155822230),(1426,121510330089500),(1427,130857454641328),(1430,89464347903039054343880729),(1434,6715317487940734992405),(1437,16712122597),(1438,1031424930250530868),(1440,262466865186095392525568417819),(1441,16712122581),(1442,16711139430),(1443,2040039),(1444,105565935476894),(1445,9335183005420361007156),(1449,9150553435095270719608),(1452,12953551031),(1453,1107986123714625588),(1454,136905708314825),(1456,9076694401208206639236),(1458,16711983319),(1459,38387490413869084560539692),(1460,1044953874296242312),(1461,2040009),(1466,11363757328497979400217),(1468,106115154444445),(1471,37782769240638636215836701),(1472,74659729681894429093560372),(1473,2924825),(1477,12953313437),(1478,14899937487),(1479,118761685909663),(1480,14497276111),(1484,229260858400788),(1485,118757524684933),(1486,3800421132487614603286),(1487,127008962699471),(1490,106115489849489),(1493,106115490046097),(1494,6247598716748930789887573974392857),(1496,7084410015748688412725),(1497,1044961021926613044),(1498,12953313332),(1500,139105000005820),(1507,9076662876008936013876),(1508,106115624050740),(1510,130857253281968),(1515,1130533264211607716),(1518,1108016912255041711),(1521,2776734090993348431251102111081337902091018265),(1526,14765695177),(1532,106114684649631),(1537,1108012517295775942),(1538,117661972824128),(1547,126458199326805),(1552,16712007863),(1553,842263300809064500),(1556,1117010918578036856),(1558,693321382779867144933582512148),(1564,120960776331471),(1567,26296424243129542303277076),(1568,26296534923593984560586772),(1570,14698487961),(1572,117110270312568),(1573,138555109081153),(1576,102762421323924269040902169),(1577,27808430103891370167140360),(1578,229252201357332),(1584,13208440771110232514630),(1592,227053312335894),(1593,8707908164362255843521),(1597,13208337187766832390185),(1610,1860034478551121945),(1615,116561118158912),(1620,1139547610292060360),(1626,118761551274129),(1632,99135754491495030974652441),(1644,12953534641),(1645,7932955736241568268447),(1651,5030488230267736517742854200860694),(1653,14905446628855839596585),(1662,89464311009554755215458329),(1663,106115624304785),(1664,9076798002144061350047),(1665,38385424085766964454301704),(1668,8523368657784785150088),(1672,139103590383803),(1673,131404123218092),(1678,68916815471344631649206420),(1684,11400231966485950660616),(1693,574473094970082798742581878982),(1700,1396151622303997977),(1703,12101960372664677203976),(1706,127008962617540),(1709,16711852233),(1710,62871669684270893469147278),(1712,118761148981407),(1715,16711606425),(1716,139105000005852),(1725,1044961021591658672),(1734,16711983320),(1739,129757876101284),(1742,954875284611965077),(1746,33249297426092078395867158),(1753,1860047126223708230),(1755,16711852215),(1757,129757942980784),(1766,120960776315013),(1767,27808430103891370167156756),(1776,122060556394697),(1778,14899970193),(1781,1387155418501259293),(1782,14295834781),(1785,118211393167543),(1786,999917328065290399),(1792,8560329700476840386693),(1794,1387177408263987241),(1795,1607818055877165076),(1799,136903493345433),(1801,12953452607),(1803,1396185707164459033),(1806,16712007895),(1807,9076838537839242371207),(1810,76473671809139382561579140),(1818,122060556378313),(1826,972895730904801415),(1831,14765596825),(1834,923334691171475592),(1840,9150634525732254580777),(1843,197366028484630),(1846,16711983287),(1852,609136625549164755797656281223),(1856,262474421489152474352848510994),(1860,586853704731496090487578239174),(1866,10773348927599706152964),(1868,591805464962424588981524570308),(1872,136905708339413),(1881,1860034479021023257),(1888,1117014217918627960),(1897,36573806527533111514046489),(1902,136353804124245),(1910,118209782268051),(1911,14899847325),(1914,139102651064516),(1926,8117540287059971874949),(1930,75264745530076767558377497),(1931,116560447070262),(1932,106114684666013),(1933,139103590490288),(1934,117661972742198),(1935,139104060407987),(1939,954848886466486293),(1943,67103352950438944727810182),(1959,12819341489),(1961,3726625148993387438105),(1964,9076870068535266394247),(1974,31434358953969869062979592),(1979,120411020501151),(1989,136353804877944),(1991,49183545467196757096742478844696510468),(2001,14899814553),(2002,84627943648308485461057558),(2005,129757876101316),(2026,105015642783903),(2029,1265559328208117785),(2032,106115691372716),(2037,136347764326487),(2044,14899970255),(2049,762659319474357767117593583620),(2054,9150287705672744869909),(2055,824242854582845526),(2058,5829873772402676318229),(2062,9150301217023463555192),(2063,9076843046387410395302),(2064,1117014217448464504),(2066,1117015316825890936),(2069,1062963875161702575),(2070,9150337241971252297848),(2073,122609909473438),(2083,106114684592287),(2087,5030587289350263811487800436637816),(2089,139103120367761),(2090,1116998269227999352),(2091,136347831435329),(2092,136352327770232),(2098,15385052987366054633508),(2106,1135043454063018049),(2108,1117013668363755640),(2109,8523220018653901873302),(2111,83571272851480),(2112,100063947268150),(2115,127555160875089),(2116,136904767946854),(2121,1139547059999326328),(2124,10330505479785952755729),(2125,8376949633909195151582347344945156),(2134,136901412061238),(2136,60450940024156627608608793),(2137,136904567349461),(2146,1139547058119573558),(2147,9150490368207477612664),(2152,9150454360303662465054),(2153,154485410668564),(2155,14497259725),(2163,131407143190700),(2165,128108607766600),(2168,16711139400),(2169,13134568225872583925796),(2191,10330469431197724491796),(2192,154485075001366),(2198,127008962699465),(2199,9150575966840859910264),(2209,125358553464919),(2210,139103456428220),(2217,116561655029832),(2218,1121506268646277172),(2221,932349587141869713),(2222,138552828133500),(2227,139103052660764),(2230,122060287942813),(2235,574473095154568256077478568134),(2236,16980287641),(2250,2213847996669773422614),(2257,9150485859658302169097),(2258,105015575683230),(2260,711652309847171095),(2267,1117013668162109512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756114 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8843888ed3133d 0x64044830105e6 0xb4035811b08fe 0xc406f82f701ee) (w 0x1752013c0270006 0x11a455e809b0a02 0x192c01ad0d70bce 0x88438880271352)) (q (w 0x37c2b9852305e6 0x3dc001802d0062 0x7f447f40038032 0x5ac08f8bc68033) (w 0x9dc0c38a7e804f 0x661e68018805b 0xc610e80930479 0xe620d821109d1))) (q (q (w 0x2542c088130091 0xd0c1ad403f815a 0xa4c13a82a08083 0xd0c548404784be) (w 0x12e5cd81c88093 0x14e491806b10e9 0x16e4a1806b1101 0x35ea031c13101a1)) (q (w 0x381c5544067848e 0x64c4c040898462 0x7b204bca31012b 0x20cc61c89510a3a) (w 0x3bbc7fc800e8147 0x19bc3a340a98b9e 0x1b9c05480a7033e 0x266c5168d69072e)))) (q (q (q (w 0x159c4b880791ea6 0x2c644481130146 0x266c4b880e311d9 0x89403382c50c56) (w 0x243c1de8865018e 0x254452786830a3a 0x2b7a033c8331872 0x173c07d8e55014e)) (q (w 0x13bc43290530502 0x2a9a059c8890226 0x45144d286d3056e 0x19bc12983970c5e) (w 0x266c21580b30e8e 0x19c2b38971002a 0x19e29b88890162 0x41d451880970b2e))) (q (q (w 0x25e51889b91462 0x25c2b580a31895 0x2ec204bca310b2e 0x2bbc49a83791692) (w 0x153c2a88f1f1302 0x28c34185f10326 0x173c46589b901f6 0x101c4448c4b00aa)) (q (w 0x20cc61c800e8163 0x2c462580b58fa2 0x30e2cb8a31012e 0x1d1c2778de510c9) (w 0x159c4c089710cde 0x22241d180c30abe 0x28c404b80b11156 0x9bc2a140978b2e))))) (q (q (q (q (w 0x50c0bc8ce68187 0x3462b580a2819f 0x41d451880970b2e 0x25e51889b91462) (w 0x1b92069c2631319 0x1b4c70f40d7847e 0x37628184f481b3 0x38603081652345)) (q (w 0x20fa071c0012189 0x3cba076c5c90b9a 0x30e42a180c30306 0x22ac2cf89810abe) (w 0x252c07189b70b2e 0x84c57740c3812e 0x3dc56188ca81ef 0x21944c08ab7126a))) (q (q (w 0x165c0618de50326 0x25c4a582571112 0x2192061c9b908fe 0x2c2c8d180f7857a) (w 0x22ac2cf89810abe 0x11fc2cb80e3136e 0x40e04b894b1112 0x44c3ce86f518a9)) (q (w 0x64c49a89811c2e 0x173c4658103156e 0x26dc44489b90186 0x30e04b894b01c6) (w 0x252081c5970f81 0x26dc45580958b3e 0x42604b894b01c6 0x232c4728ab71269)))) (q (q (q (w 0x64c4c089b91716 0x30c08489711112 0x25c4a5810312e2 0x2de40e08fe08187) (w 0x30e51880c28207 0x30c0d08095136d 0x21204ac0971296 0x25445580858ad6)) (q (w 0x25606185710186 0x25e297852d1d01 0xeb40858d2906a1 0x37d430d8cda8187) (w 0x3e941ec89d28213 0x222449a814d082e 0x5347d287471732 0x46e4448113126a))) (q (q (w 0x49636b85cf1a01 0x30a039c0730bf1 0x14a40ef40c3829a 0x31443a1899b10ca) (w 0x1bdc33a81931302 0x1fa43a683ad012a 0x27b439a883b0f2e 0x22244a580e3136e)) (q (w 0x4c402b88aa8263 0x400a098c94b12e2 0x17429d87690856 0x24645258a0909da) (w 0x5341f7879d13a6 0x26e409888cb1c2e 0x64c4c08113012a 0x19c202ec88912e2)))))) (q (q (q (q (q (w 0xb8c02680e70622 0x106c1fd8fe105c2 0x1d0a026c5291756 0x42c4b88c550e8e) (w 0x2adc45583ad1112 0x13443280e3136e 0x252c12b805d126a 0x39e0b7824080bb)) (q (w 0x148c056800d1b75 0x1764a5825700ba 0x14a419e88791349 0x1e4c43280d30cea) (w 0x26e445582bd13da 0x46c4cd88cb1716 0x24d40c989811ea6 0x252c07189b71356))) (q (q (w 0x46e444805d00f2 0x3c08482db099d 0x16444f88267057e 0x81c1058a3b0712) (w 0xfec5d285e522b6 0x232c294833d0b9e 0x1d0c0a1820d10ca 0x31543a38fa5185a)) (q (w 0x38c4db81d1075a 0x266c089811b1296 0x25c40c989811ea6 0x22aa084c05d1112) (w 0x2adc08d41319716 0x252c08488ab12e2 0x162c5018a0e8213 0x34639411b829a)))) (q (q (q (w 0x46c49a8df30a46 0x1034465912d134a 0x26dc02e80df1302 0x195c444894b01c6) (w 0x34244d241358212 0x834061811b00c2 0x2d9c01086128187 0x39a010caa90c62)) (q (w 0x43ac2358d3b16a6 0x19dc01089a508da 0x26ac04a86f70cf2 0x148c2b380df08fe) (w 0x38c4db88ab075a 0x30c49a89b91336 0x76404381b7036a 0x2004398883b03aa))) (q (q (w 0x1e543cb873514be 0x266c1188b750f1e 0x22ac1d6820d026a 0x17407189b7012a) (w 0x103446585230ace 0x37c4c081131296 0x42461488890212 0x2684058855880bb)) (q (w 0x26042af84b90b62 0x3b405a408780ba 0x922058c55f0b62 0x424c3a3851309de) (w 0x2c44c080150cde 0x25c4444805d0cfa 0x1c4c02e40c3848e 0x30c62540e79372))))) (q (q (q (q (w 0x30e02e88ab0746 0x12e477a85b11c49 0x3142043c981010e 0x3b6444897114a2) (w 0x21c073c0e7136d 0x22ac061899b01da 0x52043c05d012a 0x17462585b90326)) (q (w 0x2be405940c3810e 0x64c4c081130856 0x312c02e8889012a 0x17404380c31336) (w 0x434c616408792e2 0x22ac02a810b0746 0x21e444808700ba 0x16e40c980671301))) (q (q (w 0x174625808700ba 0x89421a818880bb 0x45da033c5671066 0x7b2043cde101ea) (w 0x30e2b380b38a46 0x297202ec0e700ba 0x469415840e78c2e 0x95c20d80f1083a)) (q (w 0x3b62b58b910342 0xfbc38480e71195 0x1e3c4e78a5f06e6 0x24d407686371bd6) (w 0x260445583ad12e2 0x26dc4dc89a50326 0x39e4a5805d0342 0x494078c3031195)))) (q (q (q (w 0x3d602e856b06ca 0x5cc35b85d312dd 0x4260d0856b0b9e 0x3c38785c309a1) (w 0x50c31082590d22 0xfbc1b3836904b6 0x19044dc81091196 0x266c4e7883d0bd6)) (q (w 0x3b46f584490f1e 0x3d449a80e70da6 0x2e440c983ad1302 0x252c2b581a1136e) (w 0x39e4b888ab00ba 0x15ac0688b912125 0x39e0738c4b00ba 0x82068d09301a1))) (q (q (w 0xb440dc81b7036a 0x1cc487981d503b2 0x1e5c2188a5f1002 0xd5c044878f0f2a) (w 0x2192010c2310232 0x24d41078179150e 0xeb44cd81a90042 0x254401f89b703ce)) (q (w 0x31140d08b911196 0x15bc4d58095081a 0x37c4c0811900ba 0x26e44d288ab01ce) (w 0x33c4f380d08043 0x37c4c088ab00ba 0x844a5907501ce 0x11ac4af40219372))))))) (q (q (q (q (q (q (w 0x148c01088d511b2 0x8602e80e70ade 0x1c82044c0f11301 0x391204ac15d02ae) (w 0x21401040cf8ad6 0x614134402180ba 0x2163f2853a80bb 0x1d2c3e780971981)) (q (w 0xe204bc079010a 0x155c4d440398206 0xa6c144823c81a3 0x86518802081cf) (w 0x265443086a51149 0x468c10c819681db 0xcc24e40f190ca 0x847f5898e81eb))) (q (q (w 0x426071894a8207 0x292c6388abb06a1 0x4660cd87470e8a 0x46e2568513225d) (w 0x132092d1a31201 0x22240928135867a 0x49455b88aa824b 0x183c6d94125926a)) (q (w 0x122c3c787090e16 0x4de08583ad13da 0x468c07090251bc9 0x1e8c2dd8da481c3) (w 0x1ca44cd87f50c5e 0x179489785c304da 0x25c4444827d08b6 0xf120a3c021131e)))) (q (q (q (w 0x17dc2a38529006e 0x3f40a3851d12a2 0x16cc08d80e10232 0x9f412b81371156) (w 0x263c4b8845b1112 0x252c4dc81250042 0xde4d28109136e 0x1e3c037870b2135)) (q (w 0xeb44f689010916 0x16cc070811880df 0x25c412b806f1156 0x263c02289b70c1a) (w 0x1be44489350042 0x25c403c89010261 0x42c09840e19112 0x1bc4dc41099112))) (q (q (w 0x1144db80e10212 0x2222037c021131e 0x263c02289b713da 0x3863a38a4b0042) (w 0x1cac08d80ab0349 0x942d9833d19b2 0x66a012c6d50042 0x94455810b01c2)) (q (w 0x1bc1fd81ef00f2 0x22244b8894b006e 0x1be2958980806f 0xde010898f006e) (w 0x2c9a055c0790579 0x33fc7308a3b0d46 0x2c2c8128033067a 0x21948ad8ec11bca))))) (q (q (q (q (w 0x26dc44488ab0156 0x413a055c97101c6 0x31840ed40e19dde 0x1fec39a87ed14be) (w 0x31cc33a85f3100a 0xcc4cd8e610462 0x26e4260851d21ae 0x46c07085c3204a)) (q (w 0x116c31b80ab0b66 0x25c44c789ab134a 0x1d0a055c8890042 0x6cc2cb82191612) (w 0x456c10185e510ca 0x222408585130ba2 0x3de07b888881c3 0x1dc424984570f7d))) (q (q (w 0x3e3c175842f143e 0x2dd43ca87790f9e 0xcc4cd82310c7a 0x379458590250982) (w 0x38476080f701b6 0x183401288ab075a 0x26dc0f780790156 0x54c0a1897101c6)) (q (w 0x55449a83fb0292 0x844c78889006e 0x960108f8b1296 0xd201bc0211f15) (w 0xd629182f30ae6 0x2fb42b98d611d81 0x26e2012c025006e 0x116c01288cb0e32)))) (q (q (q (w 0x465201bc021131e 0xdc4b840ab875a 0x3c41358744806f 0x2adc02688ab0216) (w 0x53c4d28037126a 0x844c780251196 0x252c12b89711112 0xabc17d81ba806f)) (q (w 0x5643a8881b0d2e 0x246429885330e1e 0x1d143af87f31086 0x115c75987a10f46) (w 0x1c6405583ef1c2e 0x39e206dc5c7029e 0xa6c0178099009e 0x1b5413c828b009a))) (q (q (w 0x97c4dc80db126a 0x263c12b80370c1a 0x9446588890042 0x25c44a580e3136e) (w 0x9f406d89b8805f 0x263c01288cb126a 0x38c4db88890042 0xbe01789711296)) (q (w 0x94465814f0155 0x38c4db8021131e 0x252a01bc8891296 0xdc455802f156e) (w 0xde6f6806e805f 0x232c0a780ab1156 0x2224010898f004a 0xbc4a580e3136e)))))) (q (q (q (q (q (w 0xbe2818ec0804b 0x40a027c02109a9 0x960128099a0ae 0x15ec0ba90c7016d) (w 0x6ac09080628157 0x22c2bb901d00fe 0x844c791a500de 0x38c20d838707ae)) (q (w 0x252c0128257083a 0x18c083806e80c7 0x2640128021131e 0x7bc18190d080c7) (w 0xd9401281411302 0x13c4db905900c6 0xfc012406392e2 0xbc6ae403f80c6))) (q (q (w 0xcf42948b0b00e2 0x1c3c4cd88650d22 0x210c44d8e05017e 0x1e8c08a8a4b0ebe) (w 0x278c61f879d0f42 0x4094465816107de 0x26dc14883ad0b86 0x263c4d580e321ae)) (q (w 0x942bb803f0042 0x45e483a402f9156 0x9401780639296 0xd64263895080e3) (w 0x4b42d9857721ae 0x26e4012893500e2 0x1fe010898f00de 0x844c7857700dd)))) (q (q (q (w 0x1c4c7f5408b804a 0x7c43e940999296 0x3f42a08425091a 0x142418189810a86) (w 0xd9483c85e91196 0x844c7845b0116 0xfc43280770c6e 0x25c44d2807f004a)) (q (w 0x263c075806e817f 0x386012807f0042 0xa4476085d91291 0x232c17183031302) (w 0x3841fd8fe11e9e 0x1c4c4a58b59017e 0x263c02289b7075a 0x1fc1b280250042))) (q (q (w 0x25c445589b90116 0x2fc09a8098817f 0x26e403f8021131e 0xb8c6cb8892817f) (w 0x3c344ab84bf05b6 0x2245ac80b70bd2 0x1fc1b2897120f2 0x24ec3ba4089804a)) (q (w 0x266c42686b90176 0x176428084fb1806 0xfc14890d71d82 0x1fc5ac86d512e2) (w 0x22c044806f004a 0x263c02289b7075a 0xfc43280770042 0x1144db905512e2))))) (q (q (q (q (w 0xfe4dc8021131e 0xfc044c13520a9 0x26e405f8045136e 0x22ac03f8021131e) (w 0x22e2d88f8a807f 0x1fc01f8ab700c5 0x844c7806f004a 0x299c025403f9372)) (q (w 0x5c41fd81ab01aa 0x252c017806e8097 0xbb44db898f0e26 0x18e4dc8021004a) (w 0x3e8c2e8804b20a9 0xbb44db8063126a 0x9401f85810042 0xbc49a404b9372))) (q (q (w 0x31142ea81d70156 0x13c4db87131296 0xfc2c0804b1f46 0xdc01089b9004a) (w 0xbe010898f007e 0x26e449a807100dd 0x26dc0448021131e 0x84012802f05da)) (q (w 0x37481040379372 0x252c7d18e4f067a 0x26dc01f80910e26 0xdc012802f05da) (w 0x24ba012c0211372 0xbe5a3809d02aa 0xde4a780691119 0xfe43e8069127d)))) (q (q (q (w 0x35a00fc01f10fd 0x144c8404b8afe 0x2eb40698992809f 0x262c4c489671282) (w 0x18e0128b470042 0x24aa038d0b11351 0x1a445c407f9b6e 0x2265ce88912352)) (q (w 0x24645c806910d9 0x1a60348db710e9 0x2ae4c38a2916b9 0x2de01285750221) (w 0x25da05dc713009d 0x1fa05fc021016e 0x844bb8d5b00c6 0x9405d80bf004a))) (q (q (w 0x18e01089930042 0x411c5fc82b301cd 0x1e3c4e78e171182 0x2945a383651392) (w 0x944a082571326 0x24ac01580630042 0x1fe010894104ae 0x167c03a90870109)) (q (w 0x10ac31783ad0192 0x1344c388a110ba 0x95c03f8e6d0072 0x2d1c4c489410592) (w 0x18c0898021009e 0x13c3898025014a 0x844c980250042 0x39b45f1892a8073)))))))) (q (q (q (q (q (q (q (w 0x25044c982c90052 0x945a389891316 0xe403185370042 0x94010804f0e26) (w 0x3ca014c0211326 0x122a01cc0250042 0x15c793404d9c26 0x1c6401588bf009a)) (q (w 0x2d1c4bd845b04ae 0xae01282c90052 0x2612026ce6d03fd 0x15d402689290056) (w 0x9401081110096 0x12e40984a68057 0x29401587b9127d 0xae014852b004a))) (q (q (w 0x15e6b486c515c1 0x18e75085b113e9 0x18c00a839922cd 0x29401080cd0cfa) (w 0xa40aa802b004a 0x2c2c434401588fe 0x150c07e8667043e 0x1c4c1cc88af0b66)) (q (w 0xa40aa80250aea 0x132c3c2802b074a 0x56012802b002a 0x84031c0f30995) (w 0x2c94214407f804a 0x22042c0fd0216 0x21462088cf0136 0x285455e8e990886)))) (q (q (q (w 0x4044ba87b30a46 0x15d475086c10e26 0x2940148b470042 0xac1d286ef004a) (w 0x243c2802a8013 0x1faa004c01500fe 0x24e401580158072 0x2946108009004a)) (q (w 0x14ac0144009804a 0x24ba004c0090057 0x945a3894501de 0x9f42fd8f1c810b) (w 0xa40128021010a 0x26c8b640858012 0x2314452857521ae 0x14ac06d890112f6))) (q (q (w 0x97403c892f005e 0x945a38029010a 0x15d42f3402f8012 0x2bc449485c30a12) (w 0x18dc03c852b138e 0x3a042c27d08b6 0x435c7bb809b171a 0x10e478b809b8aea)) (q (w 0x2413e8021010a 0x214a042c0250052 0x8341098897196a 0x2ee2ba809b116e) (w 0xbc13e80851e2e 0xbe01280290012 0xbc1648b6b1279 0x17ec654402f804a))))) (q (q (q (q (w 0x1e423f855701da 0x945a38009005e 0x132c2fd8928810b 0x9f438980bf8a56) (w 0xbc0148025010a 0x2dac4b240858012 0x32629584cb0bf6 0xa401780850e26)) (q (w 0x2d14012402f804a 0x9f449c4085805e 0xbc0048029010a 0x25d4179899e81a7) (w 0x354141893881ab 0x24069802f0052 0x2dac8a94009810a 0xa401280d30012))) (q (q (w 0xbe2e389c68013 0x2160128db70011 0x132069c52b0411 0x24012847f0a56) (w 0x2604280210052 0x9400482c9193d 0x4572004c0850052 0x21401080390e26)) (q (w 0x2144c240098012 0x342004c02b0012 0x222014c025168e 0x2400f809d0136) (w 0x233a015c0250042 0xa444887130136 0x84004801f0056 0x21da015c6ef004a)))) (q (q (q (w 0x41fc01cc9231c1e 0x136012800900d2 0xe40268d672101 0x9403f802b00d2) (w 0x2562015c009016e 0x5444640399406 0xb24004818d10ee 0x32400f4015804a)) (q (w 0x13601280210012 0x1a601280090bb5 0x27401b86010101 0x2403480250592) (w 0x1a638980d4806f 0x6c44d8039119d 0xdc01483a500d2 0x5402686ef0136))) (q (q (w 0x84004801f004a 0x137c43a40158056 0x359c856401b90f6 0x2401580150036) (w 0x1e142654015804a 0x5401f887d0876 0x7c2958009004a 0x242004c0090042)) (q (w 0x1fbc06640158136 0x127c473847c8037 0x2600180088043 0x2a2012c2810535) (w 0x52c0074029954a 0x96c01288688057 0x157c2d880b4804b 0xe62e7805c806f)))))) (q (q (q (q (q (w 0x1364d388611149 0x1aea02ecfd519b5 0xc14351406984ae 0xa2040cdf300ff) (w 0x32c00940298b72 0x23446a808e810b 0x224700815a8113 0x24024408991b2)) (q (w 0xc85989b68093 0x91c02b408d8162 0x135202bc009051a 0x24600189b7011a) (w 0xeec688409b8996 0x23407940a98012 0x1c4c046c09b0122 0x26e00188888123))) (q (q (w 0xc4a540b180d6 0x353a048c091016b 0xaa05bc6230a12 0x242015c5d10b96) (w 0x2c0a048c0090162 0x26e2058c009049e 0x24604880cb8006 0x17e004834500bd)) (q (w 0x2ecc11e902d0535 0xa3402f824704ae 0x23202fc94b0012 0x17c068c00320ae) (w 0x64c4c7405f8006 0x1a6c00740d58006 0x14a46f286bb0b26 0x2b2c0f480b9067a)))) (q (q (q (w 0x2c4068894b0782 0x26942f5807d0c82 0x17c04880d504fa 0x3d42d982f312e2) (w 0x2e600481390006 0x257c15f8cd900b1 0x25442ca81c5038e 0x17ac32080b11d82)) (q (w 0x1afc03e89f70056 0x68c67f402b8012 0x435a02cc8650a52 0x3f6c54040338066) (w 0x115421e40b187de 0x10dc38589c7192a 0xd0c1ca40d782aa 0x166c15f89510056))) (q (q (w 0x27dc2f5869d0d36 0x1d12015c00900fa 0x1e410c884501ae 0x27dc015805902aa) (w 0x252c03e80b11196 0x2e445586410e26 0x1e406a827d134a 0x24402f82f312e2)) (q (w 0xcc0048003011a 0xae00189b90006 0x252c019c0090de5 0xc49a80d100b3) (w 0x19543dc402b8056 0x1ac4a0402b8056 0x66202fc00910fe 0xee4020408da242))))) (q (q (q (q (w 0x14ac02740418012 0xac397887c809f 0x2e600189808123 0x69a048c02b0122) (w 0x2402b80130a26 0x346004835a80af 0x23da06ac00906bd 0x241df40d78012)) (q (w 0x376004836081b7 0x49a070c009023d 0x2409d40eb8012 0x3be004834481db) (w 0xd0a078c0090681 0x241dd40f58012 0x40e00483ce81ef 0x23fa083c0090799))) (q (q (w 0x242cd41098012 0x44e00489dc8217 0x27fa08ac00913f1 0x2450841198012) (w 0x47e0048a168237 0x29b2090c0091479 0x2437541258012 0x4b60048a70824f)) (q (w 0x2aaa098c00913d5 0x2448b41358012 0x4e60048ada826f 0x14d209dc00915f5) (w 0x2457e41418012 0x5260048e94828f 0xcfa0a5c0091399 0x2459e414f8012)))) (q (q (q (w 0x55e0048b4a82a7 0x26b20acc00914dd 0x245ad415b8012 0x57e0048a2082bb) (w 0x246a0b0c0091701 0x2455641638012 0x59e00487b682cb 0x2f1a0b5c0090d11)) (q (w 0x24222416f8012 0x5ce004860482e3 0x2f2201dc0090075 0x248aa41758012) (w 0x62600484948307 0x2f20c8c00915a1 0x2403e40bd8012 0x4ce004813280fb))) (q (q (w 0x2ed20cbc0090781 0x240c541998012 0x68600481f28317 0x3e20d1c0091845) (w 0x2414640f98012 0x1ae004806a834b 0x5ea0bbc00902ed 0x24008417b8012)) (q (w 0x69e00482448023 0x282003c009000d 0x2412640a18012 0x48e00481228353) (w 0x9a097c009025d 0x2400c40278012 0x76004801c8033 0xb2028c00900a1))))))) (q (q (q (q (q (q (w 0x24082402d8012 0x16e004805a820b 0x2f2004c00900a5 0x5cc15f405380ae) (w 0x2a418280ef01c2 0xf678d8017007a 0x15ac2b8852903d9 0xc7403b8f6c81c3)) (q (w 0x25c431b80e110ca 0x98c1f0803d0006 0x24429583850ae2 0x15c405a8053017a) (w 0x244295806b070a 0x14e5b2809a807b 0xf6015803d0eaa 0x14ac1c285710195))) (q (q (w 0xf601e8091111a 0x15c4035800320b1 0x3be6c689b880ef 0x3be07785831371) (w 0x3ba0d5c2630e45 0x301401e80030e26 0xf4015806b00ee 0xf43658053007b)) (q (w 0x439c0c4403d8122 0x2692029c02b00fa 0x2a45b280530006 0x2f4295867d0446) (w 0xf44dc80910e26 0x1cbc4a580030e5e 0xa1203bc06b0006 0x2463108f591516)))) (q (q (q (w 0x1dc4418b470135 0x2541b4403d807a 0x15c00189b680ef 0x32c389805796ca) (w 0x1241a5409596ca 0xadc6cb82bf0cfe 0x17ac03e8b9f0da6 0x344a077c1a5134a)) (q (w 0x2a400b8f1b022a 0x30b40d58744822b 0x4ec8068055022a 0xac0018981136e) (w 0x4561f0818f16ca 0x26dc33e80a900a5 0x2d9408a8003134a 0x2543898b650196))) (q (q (w 0x14e5b280cb007a 0xac8ae80f31f15 0xac0b08236812b 0x252079c247034a) (w 0x25602980030e26 0x26e208acb6b1371 0x2aa08ac11501e6 0xac2f789b90b8a)) (q (w 0x2d1c03889928157 0x25408a80ab1372 0x14e01e80530006 0x183414d830701cd) (w 0xc4a580ef04ae 0x2d9402981a5048e 0x33fc0c58de480e3 0x5a47d540958a52))))) (q (q (q (q (w 0x654030804a8157 0x30a4455900d041a 0x53438e87a10e9a 0x10344d288cb04c6) (w 0x44b432b85230ace 0x2d940158981031e 0x10143c6831e8097 0xb0c67f81a30ece)) (q (w 0x65c4cc82270292 0x219467e829700da 0x84c3bc874d1156 0x340c3cf87a1041a) (w 0x17bc0f5814d0e3a 0x98c03c802b1302 0x252c02589710c6e 0x2d94001803d00a6))) (q (q (w 0x664465404b80e2 0xc029894b0096 0xe44551404b96ca 0xafc024834b1aaa) (w 0x17ac0cb80910d3a 0x1b4c5cf864100fa 0xd2a036cb65134a 0x12435486ab0156)) (q (w 0x188408582bf0832 0x190403e85eb203e 0x2d944d286d3173e 0x82c0a1808c8093) (w 0x25443283930432 0x173c4fb804904b6 0x22ac80683c91196 0x269403e8b9f00da)))) (q (q (q (w 0xf4038818f0096 0xc4c080531296 0xc4dc8b650056 0x2dac079404996ca) (w 0x1b60158c048097 0x1c6015804b1f15 0xac001847f0d59 0x263c13e897080fb)) (q (w 0x33f458988c0811b 0x58413e82270332 0x23432a86df0592 0x1b4038826300fa) (w 0x14c02480030056 0x3b74428407d807a 0x2d1c60b408d8056 0xac03e8851011a))) (q (q (w 0x26e203ec0490006 0x253c038827d0592 0x1f44c9803d0006 0x422201ec04900a6) (w 0x1f401e89b90caa 0x15a4147403d8006 0xc49a40498d9e 0x24a40a8803d16ca)) (q (w 0x25c201ec03d0056 0xbe2029c87b0306 0x28c44d24071836e 0x13e0278f8a80fb) (w 0xaaa046c58f131d 0x2b8408c86c104e2 0x3c40158983048e 0x24601e8123034a)))))) (q (q (q (q (q (w 0x24402b8003009d 0x12c00190570056 0x42c138829a8097 0x12405a404f84ae) (w 0xf409186d7020a 0x13c60240498096 0x48c0d2802b048e 0x126024804b007a)) (q (w 0x6a45b08b1b024d 0x54c80780270ad6 0xf436b854b01e2 0x2cec4c040278152) (w 0xac01e86d70006 0xe67ea80388097 0xec00b80811e35 0x144c15a4017807a))) (q (q (w 0xf436b8a2d0026 0x2d4c1bf404f8cfa 0x4d4187869f02e2 0x28b40b386c50dce) (w 0xf436b80f11ad2 0x13942138b4080af 0x165c009853b03aa 0x14a435c840b00ae)) (q (w 0xc5c18c831d10ca 0xd942a58931062a 0x1d4c4b888ab0cfa 0x403461687471412) (w 0x101c01388890276 0xf400380170096 0x36745eb40578092 0x17c45dc80dd0103)))) (q (q (q (w 0x103c4438397044e 0x3c401583e500ae 0x26944b886370cfa 0x1ed43a587790076) (w 0x4ec8068c2d0e9a 0x12c20380271112 0x12401e8007002e 0x13c083803880af)) (q (w 0xf40c2803b062a 0x49c2f880808073 0x174159810702e6 0x2cb4443825b044e) (w 0x1de402b88cb0072 0x25c461686370e96 0x5c80680a91112 0x26dc09d867d004e))) (q (q (w 0x3c40158003134a 0xf400384070076 0x1c4c06580490096 0x5e5b280031372) (w 0xac013c52b0171 0x12e01580b88073 0x39b400b80390f55 0x1ac04d4017807a)) (q (w 0x120201cc017016a 0x1946e78097101e 0x2f344b88c2d0c6e 0x269402480390bde) (w 0x26dc2cf803d0076 0x83400b894b01c6 0x2f7417f900d1156 0x46c1438139072e))))) (q (q (q (q (w 0x50c0c38b5304b6 0x5ac36b80d706ee 0xc4a5898f1196 0x3c41b289310096) (w 0x5c024803d0076 0xac0138039031e 0x252c090898e804f 0x7ac00b803d06ca)) (q (w 0x1b2015c003004e 0x5e015854b002e 0x39b400b8199004d 0x4dc12a4017807a) (w 0x3ac076808e804f 0x3b40d380d48057 0x3ac0bf816e8073 0x3c40168039011e))) (q (q (w 0x9c02040398dae 0x27a013c01701ea 0x398201dc08304e6 0x9ec04f403d8d36) (w 0x4a425140418106 0x20c23780410076 0x5c05682570016 0x1f3c31781808017)) (q (w 0xc44072403b94be 0x1aec00586bd034e 0x2b404985270062 0x1c4c05e400b84ae) (w 0x1060bc815c8063 0x1d2c2cc859d0075 0x340a024cc530e8a 0x57c587404b84c6)))) (q (q (q (w 0xb6c0988254809f 0x4cc2bc8147009e 0x3692027c65f002e 0x116c31787f10086) (w 0x5c4394043802e 0x148c056808680af 0x17600b80370ace 0x31c2e6801302c9)) (q (w 0x189202ec06700ba 0x4a032c9870006 0x1040b38191099a 0x952020c6d70352) (w 0x192033c15b039e 0x152c02b4065802e 0x192c044405780ca 0x1c4c02d406d8ad6))) (q (q (w 0x1c4c02b405b802e 0x44413e892c8103 0x2d1c4ca85751b6e 0x250c1649143002e) (w 0x19402b805b0102 0x15e00b80031336 0x5dc00780cf011d 0x15ac41985f1025e)) (q (w 0x19641982a680b7 0x2062b58103149e 0x40aa03bc0770f05 0x46400986fb0a26) (w 0x16c08c82930146 0x2ca02dc56b1462 0x192041c5710ad6 0x1da043c56b0fa2))))))))) (q (q (q (q (q (q (q (w 0x1ebc3d889cf00e2 0x1ddc207822d0466 0x17c40b3839705d2 0x21c2e680fb0026) (w 0x85c18e808312e2 0x2044d588651156 0x4e1f0857101c2 0x1962b586b700c9)) (q (w 0x18c4029806d1349 0x232c49a80130c7a 0x16c51880650082 0x4e3898057017a) (w 0x16e4096813d001d 0x7da020c56d096e 0x4e001801f0026 0x7e29180ad00d1))) (q (q (w 0x16e06d91a50829 0x7dc03585711295 0x4e009805f0006 0x3bb40ab82791535) (w 0x6409b808f02fe 0x5c07886d7005a 0x65c1548f188033 0x168c68e405f84ae)) (q (w 0x5f441c802b1b9a 0x5c2af85cf01b2 0x176056805c80cb 0x219409f8b832131) (w 0x3ec15b9053134a 0x2a9c8a286bf0cea 0x40c0ac817b149e 0x28c402e89710b72)))) (q (q (q (w 0x273c6a4406982da 0x22ac806911f0e8a 0x5340c9898100d2 0x3a2034ca31031e) (w 0x14a41408de5010a 0x17451880612346 0x139c339406d8b9e 0x1ed42078493091e)) (q (w 0xe5c2cc89c10f9e 0x314c3a3874b0e9a 0x10ac036819f0f52 0x22ac02a8981021a) (w 0x232c2e78029006e 0x28c402e897100d2 0x30a03bc16d031e 0x342040c16d0ada))) (q (q (w 0x564363813704aa 0x20e00b81030022 0x1c9c1cd807119d5 0x8cc18b845f01fe) (w 0x33f45968c7b032a 0x1e843bc880d0e9a 0x98c03c879d0f3e 0x25f44b2889f15ea)) (q (w 0x53410a83e110a2 0x1e4025804c80e3 0x12e455889d168e 0x12c08689d3223d) (w 0x534040819300e2 0xf8403b8083042a 0x2e3c465404b82da 0x1362b685670a46))))) (q (q (q (q (w 0x1260cf80230091 0x1e421588c5202a 0x64c45e8b47117e 0x232c447829d118e) (w 0x45c4c04071831e 0xc743c040858b9e 0x123c4a9840f09ce 0x1ed41cb85990b3a)) (q (w 0x1d343d48c530f9e 0x30b403c842b0e96 0x25c4455900d00aa 0x45c043c18f1356) (w 0x1c42e78037010a 0x1dc041804b009a 0x5b4009805707c2 0x52c4a5404b8006))) (q (q (w 0x5b4000804b009b 0x8c01d40018006 0x1d143a585990b3a 0xb4c88f8dcf134a) (w 0x22ac806842b0286 0x4640818981023e 0x1b5c00380190072 0x28c402e8971126a)) (q (w 0x101c0b6818f00ae 0x1ea407e8066800f 0x25c4053842b00f2 0x1040a0898102ca) (w 0x64c2dc81030022 0x21a008c017031e 0x15c465898107ca 0x1e456680488047)))) (q (q (q (w 0x249c4948897166a 0x2d1c2b48a37125e 0x4414e81930046 0x204003816d00ae) (w 0x1f6a008c017031e 0x8b424789a508b2 0x46483287cf20f6 0x16642ce83e307b6)) (q (w 0x21c3d487470e96 0x434215819f18a6 0x260403c80f1030a 0x25c449a88ab00aa) (w 0xdc08b818f00ae 0x20400885cf0052 0x38a003c16d000e 0x24c4003804d1462))) (q (q (w 0xc0b680130002 0x16002898e8003 0x5b43158e1d0185 0x9d405b86ba800f) (w 0x1f3c0b382930d3a 0x67c629874b0b2e 0x260402a900d0856 0x232c032802900da)) (q (w 0x18f43178069134a 0x252c0c7800712e2 0x18ac70e816d01c6 0x9e411a82aa800f) (w 0xb44d28119008e 0x1b5c31e862f0032 0x20449a897101e2 0x43158e1d000e)))))) (q (q (q (q (q (w 0x4c02b816d000a 0x19a406040018006 0x115423685c3134a 0x1a3c7448de10982) (w 0x36ec3488865087e 0x2b400f800b00b6 0x26ac1b286ef04ae 0x22ac2cf85230ace)) (q (w 0xfbc06f89811852 0x1600b840d1196 0x1a44432800d0ce1 0x20343a6862700e6) (w 0x148c57a879f0f42 0x37c4c08c29201a 0x1034465814d031e 0x21943a480c0800f))) (q (q (w 0x130458581950b86 0x45dc03087df001b 0x43ac236810f1a76 0xfbc002800700fa) (w 0x232c2cf820d029a 0x30a420688ab201a 0x148c4c087131296 0x63c23f80df0ace)) (q (w 0x2002c0171356 0x12844c040078e26 0x17c46588ab0326 0x385a008c18f0332) (w 0x67400cc745139e 0x66a00fc14d00f2 0x3ea00cc14d0032 0x14a42f281e9015e)))) (q (q (q (w 0xf435e4023832e 0x8c810843f0ce2 0x14a40cb8cff234a 0x3f48068017067a) (w 0x7c10988650032 0x63c46581931302 0x4403c83650dde 0x144b880071296)) (q (w 0xc02b80130002 0xc003894b0332 0x1c4c02c40059462 0x400189350023) (w 0x25c2002ca31000a 0x415402f8c290c7a 0xc00280570002 0x2da423280c08033))) (q (q (w 0x177c26084d90b86 0x1a3c806859f10ca 0x36ec4c0800b087e 0x63c06f85670a46) (w 0x232c10689ab0dde 0x2e00b82571156 0x25c4317801d00f9 0x1bbc12b805b0016)) (q (w 0x252c1f7814d0c56 0x2e46589350e26 0x1f7c806859f0019 0x2604229917700c2) (w 0x3804236810f07e6 0x1f406f85670a46 0x2c31e863112e2 0x63c49a814d07de))))) (q (q (q (q (w 0x232c10689ab0c56 0x2e00880171156 0x64005819920a9 0x15c00080030026) (w 0x143158e1d000a 0x44c0138404800b 0x65c02f81750552 0x1e00280071282)) (q (w 0x2d0c5b582d70149 0x2e00b86d11842 0x1c006c199075d 0xc4c7800b0002) (w 0x25da003c013000a 0x352008c5750896 0xa540ca822701fa 0x1e7c3d087790e9a))) (q (q (w 0x98c57a80790d86 0xb2400881110dc2 0x8341f787131282 0x23400088c10872) (w 0xc4c7800b1256 0x1400388a10026 0x60028001001a 0x234000862f0949)) (q (w 0xc02b8005131e 0x15dc04585428003 0x252c2a580310266 0xc037888900d6) (w 0x1140b640058002 0x40018713000f 0x1a3c8198e348017 0x148c05686bd087e)))) (q (q (q (w 0xc343ab400d802e 0x468c0a2841b083a 0x16c00680b100c2 0x1c377854b06ca) (w 0x232c295898104ae 0x1e02f88ab0332 0x252c00380331269 0x400280030016)) (q (w 0x3e2c06691b6800f 0x152c83a80170116 0x2e0008003126a 0x65c6f685b30249) (w 0x1cc062400d802e 0x1ccc3c3873d15ce 0x7d40fc8463036e 0x20343a6875f18f6))) (q (q (w 0x21043cf87a10d2a 0x13941318af516fe 0x192c0078597134a 0x28542348bed0c56) (w 0x26ac2a58057006a 0x171c07189b702aa 0x83449a83ef0002 0x2c4a5800d1156)) (q (w 0x148c0028003000e 0x3e00188cb0ae6 0x3c4b880790161 0x1c000800d1156) (w 0x2c4a58935000a 0x403780031196 0x2c4a581990006 0xcc04c40058006))))))) (q (q (q (q (q (w 0x1600280030002 0x634000852b10f9 0x1e00281110aea 0x2fc26580cd0191) (w 0x5c0528c210a96 0x24fc12b80428017 0xa642e3852b10a2 0x15c580871311d2)) (q (w 0x4442ba8b6b0db2 0x1bbc00380a51842 0x1e00080050016 0x400287130015) (w 0x15d40038199180a 0x14000854b0222 0x2e6ad8004800f 0x28443a801b0fd5))) (q (q (w 0x152c2ba800b00a6 0x2e00286d90002 0x3c72007cb6b0009 0x1fac008c017019a) (w 0x152c005800f00a6 0x2e00286d90002 0x11fc02782c910ed 0x14c08e8014801f)) (q (w 0x1b640008057001e 0x1c002809d04c6 0x3c295803e801f 0x14000800b0012) (w 0x142fd87ea8013 0x42a580628017 0x1fc6dd400f800a 0x12b401084d914e6)))) (q (q (q (w 0x3c37780139212 0x152c2bf85230cbe 0x2c0028b470002 0x442fe400f802e) (w 0x2c00787130996 0x2e00280010a96 0x2af43488e670c4d 0x248c50a826302aa)) (q (w 0x197c164804d128a 0x402b847f0a46 0x2400386d9168e 0x3e00b80050016) (w 0x66445280b11189 0x2d1c13e8945001a 0xbc45b400d80f2 0x24bc22d81991602))) (q (q (w 0x1e400689230176 0x2d1c000800f11d2 0x2c0048007000a 0x148c32f8012801b) (w 0x3e00b8b470afe 0x1b6413e852b10a1 0x34c00788e9000e 0x14005854b001a)) (q (w 0x3478b80090002 0x1b4403d40078002 0x42a58005000e 0x2946104001802e) (w 0x1e00080ca800b 0x410f807505e9 0x22340c680068013 0xa4c028400b8002))))) (q (q (q (w 0x53c015811901ee 0x26ec052812b01f2 0x1a006c001000e 0x92007c00121e2) (w 0x18bc22d81e10012 0x2afc4c98155001e 0x1c5a389a9014a 0x340058939133e)) (q (w 0x5c00089850202 0x28c429589928013 0x1c004800b8002 0x44a78007000a) (w 0xa6c139802a800b 0x4ac12b80f901ce 0x140038b47014a 0x2600089850202))) (q (q (w 0x2436881050211 0x400280070202 0x140058006800b 0xc0d089b8800b) (w 0x40444681630aee 0x3122004c001130a 0x3c545a1400b8006 0x261449c80031372)) (q (w 0x40028009001e 0xc00589848007 0x1a001c52b0002 0xc4c940059462) (w 0x50002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h41 h44 h58 h59 h64 h80 h81 h92 h112 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2756114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,Z769,Z1596,Z2586⟩,⟨⟨Z176,Z3932,Z176,Z176⟩,Z981,Z1819,(R u120 Z2792 120)⟩,⟨⟨Z462,Z4029,Z462,Z462⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z555,Z4121,Z555,Z555⟩,Z1447,(R u112 Z2267 112),Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z801 u48 48),(R u101 (R u65 Z1698 65) 101),Z2642⟩,⟨⟨Z262,Z3951,Z262,Z262⟩,Z1034,Z1866,Z2851⟩,⟨⟨Z489,(R Z4049 u127 127),Z489,Z489⟩,Z1213,(R u120 Z2053 120),Z3321⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,Z1511,Z2349,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,Z921,Z1752,(R u120 Z2674 120)⟩,⟨⟨Z308,Z3971,Z308,Z308⟩,Z1076,Z1905,(R u121 Z2936 121)⟩,⟨⟨Z510,Z4069,Z510,Z510⟩,(R u121 Z1265 121),(R (R Z2164 u105 105) u122 122),Z3417⟩,⟨Z648,Z1538,Z2380,Z3639⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,Z944,Z1782,(R u120 Z2691 120)⟩,⟨⟨(R Z400 u80 80),Z4001,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1110 85),(R u101 Z1941 101),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,(R Z1339 u122 122),Z2251,Z3467⟩,⟨(R Z719 u80 80),Z1560,(R u112 (R Z2483 u80 80) 112),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3786,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R Z774 u80 80),(R u64 Z1610 64),(R Z2592 u122 122)⟩,⟨⟨Z180,Z3937,Z180,Z180⟩,(R Z988 u81 81),(R Z1839 u44 44),Z2796⟩,⟨⟨Z470,Z4034,Z470,Z470⟩,(R u85 Z1167 85),Z2011,(R u64 Z3220 64)⟩,⟨⟨Z559,Z4126,Z559,Z559⟩,(R u85 Z1481 85),Z2276,Z3540⟩⟩,⟨⟨⟨Z61,Z3861,Z61,Z61⟩,Z894,Z1724,Z2646⟩,⟨⟨Z285,Z3956,Z285,Z285⟩,(R Z1039 u92 92),Z1870,(R u120 Z2889 120)⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,(R u120 Z1218 120),(R u120 (R u112 Z2057 112) 120),Z3327⟩,⟨⟨(R Z613 u80 80),(R Z4153 u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1517,Z2361,Z3602⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3896,(R u1 Z103 1),(R u1 Z103 1)⟩,Z925,Z1756,(R u120 Z2678 120)⟩,⟨⟨Z334,Z3976,Z334,Z334⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R u121 Z2943 121)⟩,⟨⟨Z516,Z4074,Z516,Z516⟩,(R u121 Z1277 121),(R Z2169 u122 122),Z3434⟩,⟨(R Z665 u69 69),Z1542,(R u112 Z2409 112),Z3651⟩⟩,⟨⟨⟨Z151,(R Z3917 u127 127),Z151,Z151⟩,Z956,Z1797,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z404 u80 80),Z4013,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1129,(R u37 Z1960 37),(R u121 Z3138 121)⟩,⟨⟨Z539,Z4106,Z539,Z539⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u112 Z2255 112),Z3495⟩,⟨(R Z723 u80 80),Z1566,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z780,Z1634,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z185,Z3941,Z185,Z185⟩,Z1005,(R Z1843 u44 44),Z2806⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,(R u85 Z1171 85),(R u120 Z2043 120),(R u64 Z3265 64)⟩,⟨⟨Z566,Z4131,Z566,Z566⟩,(R u85 Z1490 85),(R u101 Z2311 101),Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z898,Z1729,Z2651⟩,⟨⟨Z289,Z3961,Z289,Z289⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u120 Z2904 120)⟩,⟨⟨Z500,Z4059,Z500,Z500⟩,Z1222,(R u57 (R u41 Z2076 41) 57),Z3337⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4159,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1524,(R u112 Z2367 112),Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3901,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z930 u81 81),Z1761,Z2682⟩,⟨⟨Z344,Z3981,Z344,Z344⟩,(R u21 Z1086 21),(R u101 Z1933 101),(R u121 Z3029 121)⟩,⟨⟨Z520,Z4080,Z520,Z520⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2203,Z3445⟩,⟨Z671,Z1546,(R u112 Z2417 112),Z3658⟩⟩,⟨⟨⟨Z157,Z3922,Z157,Z157⟩,Z967,Z1801,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u41 (R u1 Z421 1) 41),Z4019,(R u41 (R u1 Z421 1) 41),(R u41 (R u1 Z421 1) 41)⟩,(R u21 Z1140 21),(R u37 Z1972 37),(R u64 Z3172 64)⟩,⟨⟨Z544,Z4111,Z544,Z544⟩,Z1381,Z2259,Z3505⟩,⟨Z734,Z1573,(R (R Z2562 u49 49) u58 58),Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,Z788,(R (R Z1656 u80 80) u128 128),Z2626⟩,⟨⟨Z189,Z3946,Z189,Z189⟩,(R Z1015 u28 28),Z1853,(R Z2830 u56 56)⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,Z1193,(R u112 Z2048 112),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4143,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1501,Z2336,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,Z904,(R Z1737 u33 33),Z2661⟩,⟨⟨(R Z296 u69 69),Z3966,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z504,(R Z4064 u127 127),Z504,Z504⟩,(R u120 Z1226 120),(R u41 Z2124 41),Z3375⟩,⟨⟨Z622,(R Z4166 u127 127),Z622,Z622⟩,Z1532,(R u112 Z2371 112),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3906,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z934 u81 81),Z1771,(R u120 Z2686 120)⟩,⟨⟨(R Z352 u69 69),Z3990,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1937 101),Z3052⟩,⟨⟨Z525,Z4090,Z525,Z525⟩,Z1331,(R Z2219 u105 105),Z3460⟩,⟨Z697,Z1553,(R u112 Z2463 112),Z3665⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,Z971,Z1813,Z2771⟩,⟨⟨(R u65 Z446 65),Z4024,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1144 21),(R u101 Z1988 101),Z3192⟩,⟨⟨Z548,Z4116,Z548,Z548⟩,(R Z1390 u92 92),Z2263,Z3512⟩,⟨Z749,Z1584,Z2577,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z771 u80 80),(R Z1603 u127 127),(R Z2588 u122 122)⟩,⟨⟨Z177,Z3933,Z177,Z177⟩,Z982,Z1822,(R u120 Z2793 120)⟩,⟨⟨Z463,Z4031,Z463,Z463⟩,(R u85 Z1158 85),(R u101 Z1999 101),(R Z3209 u122 122)⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,(R u21 Z1449 21),(R u112 Z2268 112),Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),Z2643⟩,⟨⟨(R Z270 u5 5),Z3953,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1036 u92 92),Z1867,(R Z2858 u127 127)⟩,⟨⟨Z491,Z4050,Z491,Z491⟩,(R u120 Z1215 120),(R u120 (R u112 Z2054 112) 120),Z3322⟩,⟨⟨Z600,Z4149,Z600,Z600⟩,Z1512,(R u112 Z2356 112),Z3579⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,Z922,Z1753,Z2675⟩,⟨⟨Z309,Z3973,Z309,Z309⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,(R u121 Z1268 121),(R (R Z2166 u105 105) u122 122),Z3427⟩,⟨Z656,Z1539,Z2382,Z3641⟩⟩,⟨⟨⟨Z147,Z3913,Z147,Z147⟩,Z945,Z1785,(R u120 Z2692 120)⟩,⟨⟨(R Z401 u80 80),Z4003,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1111 85),Z1957,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z532,(R Z4102 u127 127),Z532,Z532⟩,(R (R Z1340 u92 92) u122 122),Z2252,Z3475⟩,⟨(R Z720 u80 80),Z1562,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z775 u80 80),(R u64 Z1621 64),(R Z2593 u122 122)⟩,⟨⟨Z181,Z3938,Z181,Z181⟩,Z989,(R Z1840 u44 44),Z2797⟩,⟨⟨Z471,Z4035,Z471,Z471⟩,(R u85 Z1168 85),Z2018,(R u64 Z3221 64)⟩,⟨⟨Z560,Z4127,Z560,Z560⟩,(R u85 Z1482 85),(R u41 (R u37 Z2287 37) 41),Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,Z895,Z1726,Z2647⟩,⟨⟨Z286,Z3958,Z286,Z286⟩,(R Z1040 u92 92),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2895 120)⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,Z1219,(R u57 (R u41 Z2067 41) 57),Z3328⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4156,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1518,Z2362,Z3610⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3897,(R u1 Z104 1),(R u1 Z104 1)⟩,Z926,Z1757,(R u120 Z2679 120)⟩,⟨⟨Z335,Z3978,Z335,Z335⟩,(R u21 Z1081 21),(R u37 Z1912 37),(R (R u121 (R Z2945 u105 105) 121) u122 122)⟩,⟨⟨Z517,Z4076,Z517,Z517⟩,Z1288,Z2170,Z3436⟩,⟨(R Z668 u69 69),Z1543,(R u112 Z2412 112),Z3652⟩⟩,⟨⟨⟨Z153,Z3918,Z153,Z153⟩,Z957,Z1798,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z405 u80 80),(R Z4015 u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R u121 Z3150 121)⟩,⟨⟨Z541,Z4107,Z541,Z541⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u112 Z2256 112),Z3498⟩,⟨Z724,Z1570,(R u121 Z2516 121),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,Z782,(R (R Z1653 u80 80) u92 92),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z186,Z3943,Z186,Z186⟩,(R Z1011 u28 28),(R Z1844 u44 44),Z2823⟩,⟨⟨Z475,Z4040,Z475,Z475⟩,Z1180,(R u120 (R u112 Z2045 112) 120),(R u64 Z3268 64)⟩,⟨⟨Z567,(R Z4132 u127 127),Z567,Z567⟩,(R u85 Z1493 85),(R u101 Z2317 101),Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,Z899,Z1732,Z2655⟩,⟨⟨Z291,Z3963,Z291,Z291⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z501,Z4060,Z501,Z501⟩,(R u120 Z1223 120),(R u57 (R u41 Z2080 41) 57),Z3338⟩,⟨⟨Z618,(R Z4160 u127 127),Z618,Z618⟩,Z1527,(R u112 Z2368 112),Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3902,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z931 u81 81),Z1763,Z2683⟩,⟨⟨Z346,Z3983,Z346,Z346⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R u121 Z3039 121)⟩,⟨⟨Z521,Z4082,Z521,Z521⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2215,Z3452⟩,⟨Z680,Z1547,Z2421,Z3660⟩⟩,⟨⟨⟨Z158,Z3923,Z158,Z158⟩,Z968,Z1808,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z434 65),Z4021,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1141 21),(R u101 Z1985 101),(R u64 Z3173 64)⟩,⟨⟨Z545,Z4112,Z545,Z545⟩,Z1386,(R u112 Z2260 112),Z3508⟩,⟨Z736,Z1577,(R (R Z2563 u49 49) u58 58),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,Z789,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2630⟩,⟨⟨Z190,Z3948,Z190,Z190⟩,Z1027,Z1855,(R u120 Z2838 120)⟩,⟨⟨Z479,Z4045,Z479,Z479⟩,Z1194,(R u120 Z2049 120),Z3317⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4145,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1503,Z2346,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,Z906,Z1749,Z2662⟩,⟨⟨(R Z298 u69 69),Z3968,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1068 85),(R u101 Z1898 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z505,Z4066,Z505,Z505⟩,(R u120 Z1227 120),(R (R Z2143 u44 44) u58 58),Z3380⟩,⟨⟨(R Z643 u5 5),(R Z4167 u127 127),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1533,Z2372,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,Z936,Z1773,Z2687⟩,⟨⟨Z353,Z3993,Z353,Z353⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z528,Z4093,Z528,Z528⟩,(R (R Z1336 u92 92) u122 122),(R Z2220 u105 105),Z3462⟩,⟨Z702,Z1557,(R u112 Z2466 112),Z3668⟩⟩,⟨⟨⟨Z172,Z3928,Z172,Z172⟩,Z972,Z1814,(R Z2777 u56 56)⟩,⟨⟨(R Z455 u105 105),Z4026,(R Z455 u105 105),(R Z455 u105 105)⟩,(R u21 Z1145 21),(R u101 Z1995 101),Z3204⟩,⟨⟨Z550,Z4117,Z550,Z550⟩,(R Z1391 u92 92),Z2264,Z3514⟩,⟨Z750,Z1585,Z2579,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z772 u80 80),(R Z1605 u127 127),(R Z2589 u122 122)⟩,⟨⟨Z178,Z3934,Z178,Z178⟩,(R Z983 u81 81),Z1828,(R u120 Z2794 120)⟩,⟨⟨Z465,Z4032,Z465,Z465⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z557,(R Z4123 u127 127),Z557,Z557⟩,(R (R Z1470 u25 25) u61 61),Z2269,Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z842 1) 21),Z1712,Z2644⟩,⟨⟨(R Z271 u5 5),Z3954,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1037 u92 92),Z1868,(R u120 Z2886 120)⟩,⟨⟨Z492,Z4052,Z492,Z492⟩,Z1216,(R u112 Z2055 112),Z3323⟩,⟨⟨Z606,Z4151,Z606,Z606⟩,Z1513,(R u112 Z2358 112),Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3887,(R u1 Z100 1),(R u1 Z100 1)⟩,Z923,Z1754,Z2676⟩,⟨⟨(R Z323 u5 5),Z3974,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨Z513,Z4072,Z513,Z513⟩,(R u121 Z1271 121),(R (R Z2167 u105 105) u122 122),Z3432⟩,⟨Z657,Z1540,Z2399,Z3644⟩⟩,⟨⟨⟨Z149,Z3915,Z149,Z149⟩,Z946,(R Z1791 u33 33),Z2693⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,(R u85 Z1112 85),Z1958,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z534,Z4103,Z534,Z534⟩,Z1341,Z2253,Z3488⟩,⟨(R Z721 u80 80),Z1563,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,Z778,(R u64 Z1626 64),Z2594⟩,⟨⟨Z182,(R Z3939 u127 127),Z182,Z182⟩,Z990,Z1841,Z2799⟩,⟨⟨Z472,Z4037,Z472,Z472⟩,(R u85 Z1169 85),(R (R Z2035 u48 48) u56 56),Z3231⟩,⟨⟨Z564,Z4128,Z564,Z564⟩,(R u85 Z1487 85),(R u101 Z2304 101),Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,Z896,Z1727,Z2649⟩,⟨⟨Z287,Z3959,Z287,Z287⟩,(R Z1041 u92 92),(R u101 Z1889 101),(R u120 Z2897 120)⟩,⟨⟨Z498,Z4057,Z498,Z498⟩,Z1220,(R u57 (R u41 Z2070 41) 57),Z3331⟩,⟨⟨(R Z615 u92 92),Z4157,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1519,Z2365,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3898,(R u65 Z115 65),(R u65 Z115 65)⟩,Z927,Z1758,(R u120 Z2680 120)⟩,⟨⟨Z336,Z3979,Z336,Z336⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u121 Z3027 121)⟩,⟨⟨Z518,Z4077,Z518,Z518⟩,Z1305,(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨(R Z669 u69 69),Z1544,(R u112 Z2413 112),Z3653⟩⟩,⟨⟨⟨Z155,Z3919,Z155,Z155⟩,Z959,Z1799,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,(R u21 Z1131 21),(R u37 Z1970 37),(R Z3155 u127 127)⟩,⟨⟨Z542,Z4108,Z542,Z542⟩,(R (R Z1366 u28 28) u59 59),Z2257,Z3500⟩,⟨Z725,Z1571,(R Z2537 u81 81),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,Z783,(R (R Z1654 u92 92) u128 128),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z187,Z3944,Z187,Z187⟩,(R Z1013 u28 28),Z1845,Z2824⟩,⟨⟨Z476,Z4042,Z476,Z476⟩,Z1182,(R u112 Z2046 112),(R u64 Z3271 64)⟩,⟨⟨(R Z586 u28 28),Z4141,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1496,(R Z2325 u105 105),Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,Z901,(R Z1734 u33 33),Z2656⟩,⟨⟨Z293,Z3964,Z293,Z293⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z502,Z4062,Z502,Z502⟩,(R u120 Z1224 120),(R u57 (R u41 Z2083 41) 57),Z3339⟩,⟨⟨Z619,(R Z4161 u127 127),Z619,Z619⟩,Z1529,(R u112 Z2369 112),Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3903,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z932 u81 81),Z1765,(R u120 Z2684 120)⟩,⟨⟨(R Z348 u69 69),Z3985,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1104 85),(R u101 Z1935 101),(R u121 Z3040 121)⟩,⟨⟨Z522,Z4084,Z522,Z522⟩,(R (R Z1313 u25 25) u58 58),(R Z2217 u105 105),Z3454⟩,⟨Z694,Z1550,(R Z2434 u127 127),Z3661⟩⟩,⟨⟨⟨Z159,Z3924,Z159,Z159⟩,Z969,Z1809,Z2753⟩,⟨⟨(R u65 Z437 65),Z4022,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R u64 Z3174 64)⟩,⟨⟨Z546,(R Z4113 u127 127),Z546,Z546⟩,(R Z1388 u92 92),(R u112 Z2261 112),Z3509⟩,⟨Z747,Z1580,(R (R Z2565 u49 49) u58 58),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,Z791,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2639⟩,⟨⟨Z191,Z3949,Z191,Z191⟩,Z1028,Z1860,(R u120 Z2839 120)⟩,⟨⟨Z481,Z4047,Z481,Z481⟩,Z1199,(R u120 (R u112 Z2051 112) 120),Z3318⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4146,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1506,Z2347,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,Z1750,Z2663⟩,⟨⟨Z300,Z3969,Z300,Z300⟩,(R u85 Z1073 85),(R u101 Z1901 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z506,Z4067,Z506,Z506⟩,(R u120 Z1228 120),Z2158,Z3384⟩,⟨Z645,Z1536,Z2374,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,Z941,Z1774,Z2688⟩,⟨⟨Z373,Z3995,Z373,Z373⟩,(R u85 Z1108 85),(R u101 Z1939 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z529,Z4094,Z529,Z529⟩,(R (R Z1337 u92 92) u122 122),(R Z2222 u105 105),Z3463⟩,⟨Z714,Z1558,(R u112 Z2472 112),Z3670⟩⟩,⟨⟨⟨Z174,Z3929,Z174,Z174⟩,Z979,Z1817,(R u120 Z2790 120)⟩,⟨⟨Z459,Z4027,Z459,Z459⟩,Z1154,(R u101 Z1996 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z551,Z4118,Z551,Z551⟩,(R Z1392 u92 92),Z2265,Z3515⟩,⟨Z761,Z1587,Z2580,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z773 u80 80),Z1606,(R Z2591 u122 122)⟩,⟨⟨Z179,Z3935,Z179,Z179⟩,(R Z985 u81 81),Z1834,(R u120 Z2795 120)⟩,⟨⟨Z466,(R Z4033 u127 127),Z466,Z466⟩,(R u85 Z1166 85),Z2009,(R u64 Z3219 64)⟩,⟨⟨Z558,Z4125,Z558,Z558⟩,(R u85 Z1475 85),Z2273,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,Z1723,Z2645⟩,⟨⟨Z284,Z3955,Z284,Z284⟩,Z1038,Z1869,(R u120 Z2888 120)⟩,⟨⟨Z495,Z4053,Z495,Z495⟩,(R u120 Z1217 120),(R u120 Z2056 120),Z3325⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4152,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1514,(R u112 Z2359 112),Z3595⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3895,(R u1 Z102 1),(R u1 Z102 1)⟩,Z924,Z1755,Z2677⟩,⟨⟨Z331,Z3975,Z331,Z331⟩,(R u21 Z1079 21),(R u37 Z1908 37),(R u121 Z2941 121)⟩,⟨⟨Z515,Z4073,Z515,Z515⟩,(R u121 Z1274 121),(R (R Z2168 u105 105) u122 122),Z3433⟩,⟨Z660,Z1541,Z2401,Z3645⟩⟩,⟨⟨⟨Z150,Z3916,Z150,Z150⟩,Z954,Z1796,Z2697⟩,⟨⟨(R Z403 u80 80),Z4011,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1128,(R u37 Z1959 37),(R u121 Z3137 121)⟩,⟨⟨Z538,Z4104,Z538,Z538⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u112 Z2254 112),Z3491⟩,⟨Z722,Z1565,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,Z779,(R Z1627 u28 28),Z2604⟩,⟨⟨Z183,Z3940,Z183,Z183⟩,Z992,(R Z1842 u44 44),Z2804⟩,⟨⟨Z473,Z4038,Z473,Z473⟩,(R u85 Z1170 85),(R u112 Z2042 112),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,(R u85 Z1488 85),(R u101 Z2310 101),Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1728,Z2650⟩,⟨⟨Z288,(R Z3960 u127 127),Z288,Z288⟩,(R u21 Z1050 21),(R u101 Z1890 101),(R u120 Z2901 120)⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,(R u120 Z1221 120),(R u57 (R u41 Z2074 41) 57),Z3335⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4158,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1520,(R u112 Z2366 112),Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3900,(R u65 Z116 65),(R u65 Z116 65)⟩,Z929,Z1760,Z2681⟩,⟨⟨Z343,(R Z3980 u127 127),Z343,Z343⟩,(R u21 Z1085 21),(R u101 Z1932 101),(R u121 Z3028 121)⟩,⟨⟨Z519,(R Z4078 u127 127),Z519,Z519⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2202,Z3439⟩,⟨(R Z670 u69 69),Z1545,(R u112 Z2415 112),Z3656⟩⟩,⟨⟨⟨Z156,Z3920,Z156,Z156⟩,Z962,Z1800,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4018,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1133 21),(R u37 Z1971 37),Z3158⟩,⟨⟨Z543,Z4109,Z543,Z543⟩,(R (R Z1367 u25 25) u59 59),Z2258,Z3501⟩,⟨Z727,Z1572,Z2541,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3818,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z785,(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z2619 u59 59)⟩,⟨⟨Z188,Z3945,Z188,Z188⟩,(R Z1014 u28 28),Z1848,(R Z2829 u56 56)⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,Z1187,(R u120 Z2047 120),(R u64 Z3277 64)⟩,⟨⟨(R Z587 u44 44),Z4142,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1500,Z2329,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,Z903,(R Z1735 u33 33),Z2657⟩,⟨⟨(R Z294 u69 69),Z3965,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R u120 Z2908 120)⟩,⟨⟨Z503,Z4063,Z503,Z503⟩,Z1225,Z2117,Z3341⟩,⟨⟨Z621,Z4165,Z621,Z621⟩,Z1530,(R u112 Z2370 112),Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3905,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z933 u81 81),Z1770,(R u120 Z2685 120)⟩,⟨⟨(R Z349 u69 69),Z3987,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1105 85),(R u101 Z1936 101),(R u121 Z3041 121)⟩,⟨⟨Z524,Z4088,Z524,Z524⟩,(R (R Z1314 u28 28) u58 58),(R Z2218 u105 105),Z3456⟩,⟨Z696,Z1551,(R u112 Z2462 112),Z3663⟩⟩,⟨⟨⟨Z160,Z3925,Z160,Z160⟩,Z970,Z1811,Z2770⟩,⟨⟨(R u65 Z443 65),Z4023,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1143 21),(R u101 Z1987 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z547,Z4114,Z547,Z547⟩,(R Z1389 u92 92),(R u112 Z2262 112),Z3510⟩,⟨Z748,Z1582,(R Z2567 u58 58),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,Z794,(R u101 (R u65 Z1692 65) 101),Z2641⟩,⟨⟨Z261,Z3950,Z261,Z261⟩,Z1031,Z1865,(R u120 Z2842 120)⟩,⟨⟨Z488,Z4048,Z488,Z488⟩,(R Z1206 u56 56),(R u112 Z2052 112),Z3319⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4147 u127 127),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1507,Z2348,Z3577⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,Z920,Z1751,Z2667⟩,⟨⟨Z305,Z3970,Z305,Z305⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121)⟩,⟨⟨Z507,Z4068,Z507,Z507⟩,Z1229,Z2161,Z3399⟩,⟨Z647,Z1537,Z2375,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3910,(R u65 Z130 65),(R u65 Z130 65)⟩,Z943,Z1775,(R u120 Z2690 120)⟩,⟨⟨Z375,Z3997,Z375,Z375⟩,(R u85 Z1109 85),(R u101 Z1940 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z530,Z4098,Z530,Z530⟩,(R (R Z1338 u92 92) u122 122),(R u112 Z2250 112),Z3465⟩,⟨(R Z718 u80 80),Z1559,(R (R u112 Z2482 112) u128 128),Z3689⟩⟩,⟨⟨⟨Z175,Z3930,Z175,Z175⟩,Z980,Z1818,(R u120 Z2791 120)⟩,⟨⟨Z460,Z4028,Z460,Z460⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z554,Z4119,Z554,Z554⟩,Z1393,(R u112 Z2266 112),Z3517⟩,⟨Z763,Z1591,Z2583,Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

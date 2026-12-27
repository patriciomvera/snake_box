import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2693017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 57349) (lf 57349)) (lf 53328528793629) (lf 4228309023) (lf 1062975421309026468)) (node (node (lf 9887797121270329483268) (lf 3375485) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540203047) (lf 5167947789) (lf 1974385)) (node (node (lf 46732801187861) (lf 138549069316126) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 1531274456545656852) (lf 1711436585126035516)) (node (node (lf 10330320810210796666888) (lf 126459138850916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148162708) (lf 105181121531399715726917660) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (lf 53330676293649) (lf 1441187619047702576) (lf 1108012517094375590)) (node (node (lf 96217938927759) (lf 98965710602256) (lf 96217938927759) (lf 96217938927759)) (lf 1384489) (lf 663631) (lf 1085498367919390896)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 62126769446957) (lf 1108004270019068102) (lf 141304224686305)) (node (lf 972865490711117960) (lf 855784546461073558) (lf 139103053652125) (lf 3227943))) (node (node (node (lf 4764852231) (lf 3473761) (lf 4764852231) (lf 4764852231)) (lf 106113677893777) (lf 55531042086981) (lf 68727060930661)) (node (node (lf 6493974569610265067656) (lf 123155503644696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96768365985928) (lf 62128917192721) (lf 1859795)) (node (node (lf 30238247673863) (lf 123158187999296) (lf 30238247673863) (lf 30238247673863)) (lf 132504104607917) (lf 1117015867454570708) (lf 3260675)) (node (lf 33537319477269) (lf 12550824091) (lf 12913153246644708950046) (lf 3391797))) (node (node (node (lf 22541666164743) (lf 3309935) (lf 22541666164743) (lf 22541666164743)) (lf 99517145063557) (lf 127008023044231) (lf 1080994217999302828)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (lf 7315234829) (lf 6107603027) (lf 17181909208)) (node (node (lf 100615582834823) (lf 125358553464916) (lf 100615582834823) (lf 100615582834823)) (lf 12550840499) (lf 53332555817045) (lf 3293453)) (node (lf 88521357615255) (lf 68723570745373) (lf 194620404039779) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (lf 35736342749201) (lf 106115691372719) (lf 7449927719)) (node (node (lf 95118293082253) (lf 3506557) (lf 95118293082253) (lf 95118293082253)) (lf 96218610196615) (lf 14027432133) (lf 62129856716849)) (node (node (lf 86321931657363) (lf 116559507521576) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 121510330671253) (lf 1153060609606910172)) (node (node (lf 1261025489527668744) (lf 136354877866086) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1499191) (lf 139103053766869) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (lf 88521357631633) (lf 1441187618913386528) (lf 8121016421)) (node (node (lf 783713206245908614) (lf 123154966773776) (lf 783713206245908614) (lf 783713206245908614)) (lf 3288670247) (lf 14027448519) (lf 1007667)) (node (node (lf 6641530511650192507012) (lf 1490998) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91882494649641645491191848) (lf 1108004270018969750) (lf 141303956250817)) (node (lf 87421711769747) (lf 1107989974220062870) (lf 9298167940976811278492) (lf 3522857))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (lf 123708011454609) (lf 125907840311429) (lf 68726792429645)) (node (node (lf 7674638256168252850312) (lf 136349643374616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 163831125229612) (lf 123709085573265) (lf 16712130791)) (node (node (lf 47832446984211) (lf 136352327729216) (lf 47832446984211) (lf 47832446984211)) (lf 132503030800529) (lf 1117015867454554264) (lf 3350935)) (node (lf 86322065875085) (lf 35738222026781) (lf 1585320401323032608) (lf 3359031))) (node (node (node (lf 9740061023700435124228) (lf 3359091) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125906229502117) (lf 745549) (lf 7584211047)) (node (node (lf 15944596496403) (lf 92369580261406) (lf 15944596496403) (lf 15944596496403)) (lf 15906218149) (lf 14430150867) (lf 8389615675)) (node (node (lf 118208171532435) (lf 138552693194836) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 53332555767885) (lf 3358995)) (node (lf 87421577519247) (lf 1564735) (lf 7315693667) (lf 3473729)))) (node (node (node (node (lf 1089541) (lf 3162451) (lf 1089541) (lf 1089541)) (lf 35736342732825) (lf 105015642808479) (lf 61029808136231)) (node (node (lf 112710479093893) (lf 3408255) (lf 112710479093893) (lf 112710479093893)) (lf 127004935774343) (lf 14832738501) (lf 132507192107185)) (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 16040452239) (lf 990909030104334484) (lf 140754468831452)) (node (node (lf 119307280507017) (lf 138555109113976) (lf 119307280507017) (lf 119307280507017)) (lf 1396146124410372118) (lf 139103322218709) (lf 3293473))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 106113677910169) (lf 141300197630113) (lf 8121016361)) (node (node (lf 44533509398537) (lf 136349106503696) (lf 44533509398537) (lf 44533509398537)) (lf 10920688686960707141640) (lf 13893165199) (lf 1666398938913718322)) (node (node (lf 7822230220957885309060) (lf 125356540198966) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030849705) (lf 119311441764505) (lf 1157563659344281792)) (node (lf 120407060603027) (lf 4094124083) (lf 794711) (lf 3260715))) (node (node (node (lf 11208351879) (lf 3391845) (lf 11208351879) (lf 11208351879)) (lf 55528894308389) (lf 1630279) (lf 132507057823949)) (node (node (lf 3422740499) (lf 98966515908636) (lf 3422740499) (lf 3422740499)) (lf 12483674284) (lf 132505178579089) (lf 16577781943)) (node (node (lf 84023517438318590189256710) (lf 1835104) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855301943827497320592) (lf 745499) (lf 3514795)) (node (lf 990879889489084564) (lf 35738221977645) (lf 1153045214430691536) (lf 3522871))) (node (node (node (lf 84122371432581) (lf 3408249) (lf 84122371432581) (lf 84122371432581)) (lf 1026919682631073957) (lf 1794253) (lf 7449731119)) (node (node (lf 46732801122323) (lf 1294366) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 14430134419) (lf 16846119099)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 33538661720085) (lf 53332555702301) (lf 3162391)) (node (lf 720663361889681550) (lf 35738356211759) (lf 7315693605) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (lf 53330676293661) (lf 1581121) (lf 131407143297191)) (node (node (lf 9961593105864873607183) (lf 83572547584016) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 127005875298439) (lf 14832738445) (lf 141303419347153)) (node (node (lf 117108525703317) (lf 105565196386356) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622097) (lf 119311441748167) (lf 210014909087806)) (node (lf 7969714099905612644488) (lf 105015642841239) (lf 139103322218653) (lf 3309861))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 123708011454623) (lf 1153027620231053472) (lf 8121098281)) (node (node (lf 97317584773263) (lf 100065759117336) (lf 97317584773263) (lf 97317584773263)) (lf 96768366002340) (lf 62128917192783) (lf 2023603)) (node (node (lf 47830433718291) (lf 138550679928886) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766697) (lf 136904298930389) (lf 3187075)) (node (lf 981886983952629915) (lf 94905178124558541550665754) (lf 745503) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (lf 10773348923201055662084) (lf 1468229558850871302) (lf 139104127590605)) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (lf 7315267629) (lf 1080987069898670224) (lf 140754200477912)) (node (node (lf 118207768879251) (lf 2031736) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 14698569883) (lf 3178761)) (node (lf 1302559) (lf 68723839311917) (lf 1153045214162190496) (lf 3178813))) (node (node (node (lf 684626317392527492) (lf 3506553) (lf 684626317392527492) (lf 684626317392527492)) (lf 30239724216359) (lf 5436448837) (lf 132507191861423)) (node (node (lf 29138736029701) (lf 125354929586206) (lf 29138736029701) (lf 29138736029701)) (lf 3154436111) (lf 51132995510293) (lf 1711436586065690684)) (node (node (lf 7896026205551422750854) (lf 126458870415456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363464594523139899412) (lf 68725718556701) (lf 3375385)) (node (lf 855771350710796430) (lf 4362592303) (lf 130307497435301) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (lf 18144022437905) (lf 96111964126363120197550110) (lf 129757741613220)) (node (node (lf 9887797121271134814221) (lf 3391869) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 56628540137479) (lf 7315628109) (lf 7584211053)) (node (node (lf 46732801122309) (lf 100066832859176) (lf 46732801122309) (lf 46732801122309)) (lf 12819243183) (lf 121510599237829) (lf 141304224768237)) (node (node (lf 1261025489527685140) (lf 131956697071716) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 99517749035156) (lf 123709890978005) (lf 3195163))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (lf 87046201075363972919820312) (lf 1441187619047702560) (lf 1108016365720617126)) (node (node (lf 113810124972175) (lf 1179664) (lf 113810124972175) (lf 113810124972175)) (lf 26940786663461) (lf 647239) (lf 1153054011731607728)) (node (node (lf 117108525670533) (lf 125356405981236) (lf 117108525670533) (lf 117108525670533)) (lf 35737416572945) (lf 972895731106496662) (lf 141304224686273)) (node (lf 10404368998033204142098) (lf 1107989974220161190) (lf 9298167940976811344076) (lf 3309863))) (node (node (node (lf 2617434119) (lf 3490145) (lf 2617434119) (lf 2617434119)) (lf 123708011454621) (lf 55531042021381) (lf 62129722662989)) (node (node (lf 7674566190327676371080) (lf 125354526933016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 385069) (lf 12396716473473078771788) (lf 1859763)) (node (node (lf 47830433718279) (lf 125357211287616) (lf 47830433718279) (lf 47830433718279)) (lf 132503030833297) (lf 1008925627905638552) (lf 3293443)) (node (lf 51129505521685) (lf 16845856923) (lf 1843297) (lf 3424565))) (node (node (node (lf 13745036271621) (lf 3342703) (lf 13745036271621) (lf 13745036271621)) (lf 125906229469349) (lf 126458200178887) (lf 1135039063399170220)) (node (node (lf 14161240211) (lf 131951865233436) (lf 14161240211) (lf 14161240211)) (lf 11879686309) (lf 5704933395) (lf 2056315)) (node (node (lf 118207768879239) (lf 126458065109076) (lf 118207768879239) (lf 118207768879239)) (lf 12148170899) (lf 68725987057755) (lf 3211535)) (node (lf 105014166282395) (lf 95507501207548606221221916) (lf 15504023779) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (lf 53328528793617) (lf 106115691372703) (lf 6912794663)) (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (lf 127005338443943) (lf 14832771277) (lf 7584194609)) (node (node (lf 99516071190675) (lf 117659019165736) (lf 99516071190675) (lf 99516071190675)) (lf 11745419407) (lf 990910679573217476) (lf 140754468946156)) (node (node (lf 88520954929301) (lf 138553901154406) (lf 88520954929301) (lf 88520954929301)) (lf 30239992635415) (lf 121510733455517) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (lf 106113677910173) (lf 106115691323553) (lf 6913040425)) (node (node (lf 927837190414786694) (lf 125353990062096) (lf 927837190414786694) (lf 927837190414786694)) (lf 2751782921) (lf 16040730831) (lf 811091)) (node (node (lf 7822122132367603810436) (lf 116560447045686) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494582086001678942224) (lf 1108003719927611542) (lf 141303956119745)) (node (lf 102815008792731) (lf 9076653868811560468630) (lf 6510305367) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (lf 1351717) (lf 125908377182341) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 138548666662936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433773) (lf 132505178595473) (lf 16712130775)) (node (node (lf 30238650327047) (lf 138551351017536) (lf 30238650327047) (lf 30238650327047)) (lf 132504104607889) (lf 1794139) (lf 3416479)) (node (lf 121506572230797) (lf 68723839311931) (lf 141302345474265) (lf 3408183))) (node (node (node (lf 84122371432583) (lf 3391859) (lf 84122371432583) (lf 84122371432583)) (lf 125905692565637) (lf 745551) (lf 7584210991)) (node (node (lf 29138736029715) (lf 98966650126366) (lf 29138736029715) (lf 29138736029715)) (lf 15906218125) (lf 14698586323) (lf 1007675)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 837769598330101906) (lf 68725987057749) (lf 3490067)) (node (lf 105014032031895) (lf 35738356244535) (lf 6778806341) (lf 3506497)))) (node (node (node (node (lf 872488965) (lf 3227987) (lf 872488965) (lf 872488965)) (lf 53328528777241) (lf 864796144299327662) (lf 131407143526599)) (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (lf 100617059360903) (lf 15906480325) (lf 141303419363537)) (node (node (lf 117110136283283) (lf 131952670539816) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715618958) (lf 990910679573102740) (lf 1007727)) (node (lf 88520954912905) (lf 1396149973036613654) (lf 123709890928797) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3293533) (lf 11074183301) (lf 11074183301)) (lf 123705863954585) (lf 106115624206496) (lf 8121098341)) (node (node (lf 82209907356971112272592904) (lf 85772107743256) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 97318121824421) (lf 16040714383) (lf 2056439)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 106114751783057) (lf 136904298930391) (lf 1157563658807279808)) (node (lf 102815008776339) (lf 8254890043) (lf 794703) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (lf 29140078338053) (lf 56630687948871) (lf 132507057823917)) (node (node (lf 5570224147) (lf 100066027552796) (lf 5570224147) (lf 5570224147)) (lf 1417261) (lf 132506252353681) (lf 16577650871)) (node (node (lf 84023517546408279781031942) (lf 1867876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466419) (lf 8255135771) (lf 3547567)) (node (lf 990879889489084556) (lf 35738221977629) (lf 1013430876934635680) (lf 3359035))) (node (node (node (lf 92918464454789) (lf 3424633) (lf 92918464454789) (lf 92918464454789)) (lf 1026915284316102788) (lf 1794255) (lf 13503521126143398363182)) (node (node (lf 15944596496389) (lf 116558836432926) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 14698569875) (lf 138555311210682)) (node (node (lf 118209782145159) (lf 136353804124246) (lf 118209782145159) (lf 118209782145159)) (lf 1387141674136125476) (lf 68725987057693) (lf 3211543)) (node (lf 855771900802187414) (lf 35738356211743) (lf 6778560549) (lf 3195205)))) (node (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (lf 35736342700049) (lf 35738356260897) (lf 1108016365720846534)) (node (node (lf 9961593105864873598982) (lf 85771570872336) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 819750800968704134) (lf 15906480269) (lf 141303419347121)) (node (node (lf 99516071190661) (lf 1474612) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446959) (lf 119311441748119) (lf 141304224751857)) (node (lf 972865490711134356) (lf 100617327796375) (lf 139103053717709) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (lf 88521223381137) (lf 1153027620231053472) (lf 1621357445350457384)) (node (node (lf 114910844559503) (lf 1245208) (lf 114910844559503) (lf 114910844559503)) (lf 792726454291169416) (lf 53331750412305) (lf 2056419)) (node (node (lf 17044108140551) (lf 1572928) (lf 17044108140551) (lf 17044108140551)) (lf 97318390276241) (lf 123709622493337) (lf 3195139)) (node (lf 981886983818403986) (lf 12819325107) (lf 712783) (lf 3211569))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 99517413531813) (lf 127008023109831) (lf 139104127590573)) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (lf 4094009381) (lf 1080987069898653840) (lf 17181909238)) (node (node (lf 87421443301511) (lf 2064508) (lf 87421443301511) (lf 87421443301511)) (lf 3959873587) (lf 16846119067) (lf 3293449)) (node (lf 18144022454295) (lf 68723839311901) (lf 9445746396616225063072) (lf 3277117))) (node (node (node (lf 756683911430455428) (lf 3539321) (lf 756683911430455428) (lf 756683911430455428)) (lf 30239321546759) (lf 7315529805) (lf 131407143362735)) (node (node (lf 46730922074117) (lf 126454441230366) (lf 46730922074117) (lf 46730922074117)) (lf 7449468967) (lf 1531274456545771588) (lf 1711436586065559612)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 1387141674136010772) (lf 68725718491165) (lf 3408153)) (node (lf 1318945) (lf 4362592287) (lf 129757741859012) (lf 3227975))))) (node (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (lf 35736342749209) (lf 106115691405495) (lf 1892455)) (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (lf 10847144907794660253702) (lf 7315496973) (lf 62129856946225)) (node (node (lf 83417800140907063963435012) (lf 105564391079976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702671) (lf 121510599237781) (lf 139105067180253)) (node (node (lf 1261021641035644936) (lf 136354743648356) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 99517749035156) (lf 139103322218715) (lf 3244315))) (node (node (node (lf 78582687194285503361908741) (lf 3359063) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 87046201075363972919820304) (lf 11806208975238779502624) (lf 9076870067985174806694)) (node (node (lf 113810124955783) (lf 116557896908816) (lf 113810124955783) (lf 113810124955783)) (lf 22542605918217) (lf 909391) (lf 1153054011597390000)) (node (node (lf 117110136348821) (lf 136351522422836) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446953) (lf 1108004270019068054) (lf 141304224555201)) (node (lf 10404369013426501156891) (lf 1107989974220161174) (lf 8265136760400524181660) (lf 3408169))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (lf 123705863905425) (lf 1459221259950268420) (lf 68727060930637)) (node (node (lf 7674638247921714299016) (lf 126454038577176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 483373) (lf 12396716465226540220432) (lf 1728691)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 106114751733905) (lf 1117012018962530456) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 1126004372998078618) (lf 6510321745) (lf 3506485))) (node (node (node (lf 22541666164741) (lf 3457393) (lf 22541666164741) (lf 22541666164741)) (lf 125905424130181) (lf 117661570228358) (lf 1135037413527748780)) (node (node (lf 7748434236364146507923) (lf 136349911810076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906250925) (lf 5839151123) (lf 1024123)) (node (node (lf 118209782161559) (lf 131955623329876) (lf 118209782161559) (lf 118209782161559)) (lf 12550856883) (lf 68725718605909) (lf 3244303)) (node (lf 105014166282391) (lf 95509714830349899919622172) (lf 15436906723) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (lf 53330676293663) (lf 106115691307167) (lf 61029808365607)) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (lf 100616656707719) (lf 15906513101) (lf 13577312605488510795824)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 990910679573217428) (lf 140754468946140)) (node (node (lf 88520954929289) (lf 136355548954736) (lf 88520954929289) (lf 88520954929289)) (lf 1396149973036711974) (lf 139103053766813) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (lf 123705863954589) (lf 141300197744817) (lf 8121098343)) (node (node (lf 927837191354310790) (lf 126453501706256) (lf 927837191354310790) (lf 927837191354310790)) (lf 26940786647049) (lf 14027448463) (lf 811059)) (node (node (lf 7822230220957885309074) (lf 117659958689846) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751783081) (lf 123709622509781) (lf 141303419248833)) (node (lf 120407194837147) (lf 1531963) (lf 794715) (lf 3195179))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (lf 29140078370853) (lf 116561924366468) (lf 13429734148748914294828)) (node (node (lf 1543675923) (lf 86871887822876) (lf 1543675923) (lf 1543675923)) (lf 1532077) (lf 132506252353741) (lf 16712130743)) (node (node (lf 47832447049751) (lf 1736788) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827497320616) (lf 761947) (lf 3449251)) (node (lf 720662262378037388) (lf 33539064504349) (lf 123709890961569) (lf 3424567))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (lf 125906229436549) (lf 181425459019852) (lf 7449927759)) (node (node (lf 46730922074131) (lf 100066161770526) (lf 46730922074131) (lf 46730922074131)) (lf 1062946280693858444) (lf 14295916691) (lf 16980599003)) (node (node (lf 100615985488007) (lf 125358687682646) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 53332555767837) (lf 3178773)) (node (lf 105014032031887) (lf 35738356244511) (lf 6778806309) (lf 3522881)))) (node (node (node (node (lf 1409359877) (lf 3277139) (lf 1409359877) (lf 1409359877)) (lf 35736342732817) (lf 864796144299262110) (lf 131407143526567)) (node (node (lf 918828891648401540) (lf 3506559) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875364007) (lf 13758931085) (lf 141303419363505)) (node (node (lf 86321931657349) (lf 136350717116456) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 1761367) (lf 1007679)) (node (lf 119307817394313) (lf 11437260579116744491030) (lf 139103322218701) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (lf 106113677910161) (lf 140750441922736) (lf 7584129065)) (node (node (lf 82209907429028706310520840) (lf 86871619387416) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 97318121824393) (lf 1071971074416623758) (lf 2023651)) (node (node (lf 17044108140563) (lf 131953610063926) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607919) (lf 123709622509721) (lf 1157561459784024256)) (node (lf 120409073901723) (lf 4228341787) (lf 794655) (lf 3326251))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (lf 55528894341157) (lf 47834057990151) (lf 139104396091597)) (node (node (lf 82814444134824463330082835) (lf 105563585773596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288703013) (lf 1080987069898670284) (lf 2039929)) (node (node (lf 87421443301523) (lf 1884262) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 16846135515) (lf 3383707)) (node (lf 990878240020267148) (lf 68723839311925) (lf 1153045214430691488) (lf 3391803))) (node (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (lf 1026919682631049348) (lf 14631420108) (lf 132507192058063)) (node (node (lf 29139004497941) (lf 117658348077086) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 981902380739747986) (lf 2072701)) (node (node (lf 6715326495144419672198) (lf 138552827412566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387141674136125460) (lf 68725718556749) (lf 3277079)) (node (lf 855771900802187406) (lf 4362592311) (lf 59930162274341) (lf 3227973)))) (node (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (lf 53328528744465) (lf 35738221944865) (lf 1108016365720846502)) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (lf 1035923583082487942) (lf 8707854109071898083468) (lf 1153054011731837136)) (node (node (lf 117108257235077) (lf 116560312827956) (lf 117108257235077) (lf 117108257235077)) (lf 35737416605737) (lf 119311441649815) (lf 141304224751841)) (node (lf 972861642219094152) (lf 105015642742935) (lf 121510330736797) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (lf 106113677893785) (lf 140750441808032) (lf 1621361844068073512)) (node (node (lf 97316510998665) (lf 116558433779736) (lf 97316510998665) (lf 97316510998665)) (lf 92919873962120) (lf 62128917192781) (lf 2056403)) (node (node (lf 30238650343447) (lf 116561118134336) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 136903762026649) (lf 3227907)) (node (lf 981886983952621714) (lf 12819325083) (lf 712735) (lf 3309873))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 118211393151111) (lf 139104127393965)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 7315234853) (lf 1728595) (lf 140754200477912)) (node (node (lf 100615985504407) (lf 117661971955796) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 1126020867820241050) (lf 3326217)) (node (lf 34636831121431) (lf 68723570810925) (lf 1859683) (lf 3309885))) (node (node (node (lf 756688309476966532) (lf 3187075) (lf 756688309476966532) (lf 756688309476966532)) (lf 56628540153895) (lf 6241755205) (lf 131957436039342)) (node (node (lf 46732801155093) (lf 131951999451166) (lf 46732801155093) (lf 46732801155093)) (lf 4228243471) (lf 1531274456545771540) (lf 14020088513050138345532)) (node (node (lf 18143619768341) (lf 136354475212896) (lf 18143619768341) (lf 18143619768341)) (lf 99517816152213) (lf 105180088500219139439820828) (lf 3424537)) (node (lf 18144022470681) (lf 4228341815) (lf 129757741858980) (lf 3342663))))) (node (node (node (node (node (lf 141838207991812) (lf 3293515) (lf 141838207991812) (lf 141838207991812)) (lf 53328528793625) (lf 106115691405471) (lf 7449927751)) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (lf 100617059377319) (lf 100344827939109294114897932) (lf 7584210993)) (node (node (lf 83418980732527781374738436) (lf 1376296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040468655) (lf 119311307415701) (lf 141304224653533)) (node (node (lf 1261025489527685128) (lf 131956831289446) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148048020) (lf 123709890977949) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (lf 88521357631641) (lf 1441187619047604256) (lf 7584145509)) (node (node (lf 113811198828687) (lf 117657408552976) (lf 113811198828687) (lf 113811198828687)) (lf 2751782949) (lf 647183) (lf 1007699)) (node (node (lf 117110136283269) (lf 105565330604086) (lf 117110136283269) (lf 117110136283269)) (lf 62126769446929) (lf 9076770979996205891734) (lf 141303956250849)) (node (lf 10404369013426501148690) (lf 1107986125593821334) (lf 9298167940976811344028) (lf 3424553))) (node (node (node (lf 79187223900077411688054791) (lf 3539297) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 123708011454617) (lf 125908377247941) (lf 68727060930605)) (node (node (lf 7674638256168252850316) (lf 131951596797976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 483375) (lf 132506252353743) (lf 1126035161941164210)) (node (node (lf 30238650327059) (lf 131954281152576) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607913) (lf 1117015867454570648) (lf 3326211)) (node (lf 85837127663781805736230924) (lf 35738222026805) (lf 6510321697) (lf 3522869))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499013) (lf 126457663250566) (lf 1957999)) (node (node (lf 1220629) (lf 138548935098396) (lf 1220629) (lf 1220629)) (lf 11611185293) (lf 12470404365078758055954) (lf 8389615707)) (node (node (lf 100615985488019) (lf 136353669906516) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 68725718605853) (lf 3522833)) (node (lf 105014166282383) (lf 95509714816837451367415836) (lf 1876069) (lf 3440961)))) (node (node (node (node (lf 9798992004) (lf 3211601) (lf 9798992004) (lf 9798992004)) (lf 18143888220177) (lf 105015911309471) (lf 56631493189671)) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (lf 127005875314855) (lf 14027432077) (lf 141303419363565)) (node (node (lf 99516339626131) (lf 125355600674856) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 972894631594852500) (lf 139105000063196)) (node (node (lf 119307817394327) (lf 138554572243056) (lf 119307817394327) (lf 119307817394327)) (lf 1396149973036711958) (lf 123709890928845) (lf 3211553))) (node (node (node (lf 11074117765) (lf 3178845) (lf 11074117765) (lf 11074117765)) (lf 88521357598865) (lf 141300197744801) (lf 7584145449)) (node (node (lf 44533509398541) (lf 131951059927056) (lf 44533509398541) (lf 44533509398541)) (lf 3288670217) (lf 16040714439) (lf 679987)) (node (node (lf 7822230220957683957892) (lf 123157516910646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318524493969) (lf 136903762043093) (lf 1157563659344281824)) (node (lf 102814874558611) (lf 4228358203) (lf 6510272591) (lf 3244331))) (node (node (node (lf 10134610055) (lf 3342691) (lf 10134610055) (lf 10134610055)) (lf 29139809902597) (lf 125358017388676) (lf 139104396091621)) (node (node (lf 5570207763) (lf 92369446043676) (lf 5570207763) (lf 5570207763)) (lf 1532079) (lf 123709085556881) (lf 16577781975)) (node (node (lf 47832446984199) (lf 1753174) (lf 47832446984199) (lf 47832446984199)) (lf 8855234388183685070992) (lf 745555) (lf 3457285)) (node (lf 8117288054694580748428) (lf 68723570860085) (lf 141302345441441) (lf 3506487))) (node (node (node (lf 92919001325703) (lf 3375481) (lf 92919001325703) (lf 92919001325703)) (lf 810742502202318980) (lf 1695949) (lf 7449927727)) (node (node (lf 29139004465171) (lf 105563719991326) (lf 29139004465171) (lf 29139004465171)) (lf 1433647) (lf 14698602707) (lf 16980598971)) (node (node (lf 118208171532423) (lf 126458199326806) (lf 118208171532423) (lf 118208171532423)) (lf 33538661834773) (lf 68725987057741) (lf 3326229)) (node (lf 7010483411371519295630) (lf 4362592315) (lf 7315693637) (lf 3547567)))) (node (node (node (node (lf 2483101701) (lf 3342675) (lf 2483101701) (lf 2483101701)) (lf 53328528777233) (lf 860289795624386718) (lf 127008828350631)) (node (node (lf 918828892453707908) (lf 3539327) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005338427527) (lf 15906611405) (lf 132507191877809)) (node (node (lf 99516339658901) (lf 100067638165556) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 1540278906820018198) (lf 909375)) (node (lf 720660063086346376) (lf 105015642841255) (lf 123709890863261) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (lf 123705863954577) (lf 140750441922720) (lf 8120999977)) (node (node (lf 88520417992841) (lf 98966247473176) (lf 88520417992841) (lf 88520417992841)) (lf 792726454291169416) (lf 1712209) (lf 2023635)) (node (node (lf 30238247673875) (lf 136351656640566) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849681) (lf 136903762043033) (lf 3162371)) (node (lf 981871590655615122) (lf 8254873627) (lf 745559) (lf 3457327))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (lf 55528894275589) (lf 56630687883271) (lf 139104396091565)) (node (node (lf 10134659219) (lf 1277980) (lf 10134659219) (lf 10134659219)) (lf 4094042157) (lf 1080978823360118928) (lf 3080313)) (node (node (lf 100615582834835) (lf 1966192) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 14832853147) (lf 3408135)) (node (lf 990879889489035404) (lf 35738221912093) (lf 1153045214430625952) (lf 3522875))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 1679437) (lf 132507192058031)) (node (node (lf 46731190542357) (lf 123155906297886) (lf 46731190542357) (lf 46731190542357)) (lf 4228243495) (lf 1744981) (lf 1711436586065690716)) (node (node (lf 7895918115861830975622) (lf 125359358771296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387137825643986964) (lf 51132995575837) (lf 3293463)) (node (lf 855771900802154638) (lf 35738356146207) (lf 13134568224772871192612) (lf 3260741)))) (node (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (lf 53330676293657) (lf 11806208975238779502624) (lf 1071983720075411622)) (node (node (lf 113809185431687) (lf 92368640737296) (lf 113809185431687) (lf 113809185431687)) (lf 1035927981531652230) (lf 1695823) (lf 1153054011731837104)) (node (node (lf 117110136316053) (lf 117659824472116) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605713) (lf 118211661586583) (lf 141304224751809)) (node (lf 972865490711134344) (lf 135802505322663) (lf 139103053717661) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (lf 123705863938201) (lf 1613893) (lf 1941613)) (node (node (lf 97317584773257) (lf 117657945423896) (lf 97317584773257) (lf 97317584773257)) (lf 96768366002312) (lf 53331750395921) (lf 2056371)) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 136904298930329) (lf 3252619)) (node (lf 1286173) (lf 16845889723) (lf 647199) (lf 3375413))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 13745036271623) (lf 13745036271623)) (lf 125905692598437) (lf 127007486173319) (lf 1135039063399366860)) (node (node (lf 12013723795) (lf 125354795368476) (lf 12013723795) (lf 12013723795)) (lf 7315365933) (lf 5839167571) (lf 16712122584)) (node (node (lf 118208171548823) (lf 123159530176596) (lf 118208171548823) (lf 118208171548823)) (lf 12282405043) (lf 1810525) (lf 3244301)) (node (lf 2214846487) (lf 68723570810909) (lf 6913040483) (lf 3211583))) (node (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (lf 30239724199943) (lf 7315497029) (lf 131407076245678)) (node (node (lf 29139004465157) (lf 136350046027806) (lf 29139004465157) (lf 29139004465157)) (lf 91277957943850287122137102) (lf 1531270608053633044) (lf 14020088513050138345532)) (node (node (lf 18143619768329) (lf 138553498501216) (lf 18143619768329) (lf 18143619768329)) (lf 12148162724) (lf 105181121531399715726983196) (lf 3490073)) (node (lf 35736342749213) (lf 4228309039) (lf 125909249589412) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x264e0ff83f30845 0x2656499862d1269 0xe861d086b90751 0xea63be8875107d) (w 0x20fe0908267070d 0xe1a4cbc35f0749 0x266e090899984c2 0x13ea4cec2e70399)) (q (w 0x268637b899f8d4e 0x252428c88510a1 0x3f41ba49a3892a 0x20924d3c355134b) (w 0x223c3e44825911e 0xe3c4d5c7791353 0x3f44d6c3550306 0x26c64428882935f))) (q (q (w 0x9e41c649b3907a 0x1ebc12c82c907fe 0x1cf439c873f0f26 0x18724dac0070e6e) (w 0x60a4dbc6b90d86 0x19a438c49b9828a 0x193c01a844e9377 0x1bb4384850b0a1a)) (q (w 0x20943bc49bd89d6 0x2706354838e937f 0x1bc45883231229 0x44400749c380d6) (w 0x271e1aa838e938b 0xd9c20949c9829a 0x137c27e49cb86d2 0x42c08d800e939b)))) (q (q (q (w 0x14943678466939f 0x223c44649d18a46 0x5540ad800e93a7 0x148c35b852893ab) (w 0x14a607a83748a47 0x275e38f871d1281 0x275c4bf872b1295 0x2766119819e93af)) (q (w 0x1036203840d05a1 0x25424edc231033d 0x22ec4eec9590a7e 0x2234447886e93bf) (w 0x47c28649e18dae 0x279644287e493c7 0x23da4f3c87f1001 0x27a60cf82470462))) (q (q (w 0x21a63aa88690d61 0x27ae4a8853b1299 0x253a4f6c8750f85 0x25024f7c9510a6a) (w 0x8cc47749e993d2 0x27a60cf89e9048e 0x206a4f8c9a90f7d 0x21cc36b49f3910a)) (q (w 0x1d543df49f58e9a 0x27e6422884293ef 0x27943e049fb8fd6 0x154c1db81a693fb) (w 0x154e36983a4876f 0x17224ffc8751039 0x280640d874b107a 0x16a501c6e50e31))))) (q (q (q (q (w 0x223c3f14a058522 0x282643886d6940f 0x283640d8a0b8e96 0x109c4fac9f50fcd) (w 0x28463148976941f 0x109a3c1c87f0f05 0x1c6444687550fc6 0x285611e88cc9427)) (q (w 0xe3450bc9a90fc5 0x96c1684a19884e 0x287635c83809437 0xb4250fc77302a1) (w 0x282c3e04a218672 0x288e1aa83771417 0xbe617e82f90719 0x10f2512c3f5084d))) (q (q (w 0xd541bb4a27868e 0x28ae08f891a9453 0x1b3436f4a2d929a 0x249408f8966945f) (w 0x28ce32787109463 0x1c2a3a2c7450eed 0x1d443c547778d7e 0x28d6131837e8f17)) (q (w 0x11b43d98839100d 0x1b2c36e4a378592 0x28ee4ac894f1473 0xe0251ec6cd0db9) (w 0x29060898a3f86c6 0x1ed2521c113001d 0x21c23dac2c90e92 0x1432522c7c1110a)))) (q (q (q (w 0xa341d04a4789d2 0x292e146805a9493 0x1432526c6ef05a1 0x167423a4a4f8b3e) (w 0xd7c1c04a518b16 0x295617182d094a7 0x1c4252bc8850f81 0x296e2d08a598caa)) (q (w 0x297641088450f89 0x297e4ac8537129d 0x298614786d10c45 0x2232531c2870741) (w 0x27f42144a07940e 0x2806500850094cb 0x299e19c825b0581 0x232a534c8451041))) (q (q (w 0x89c47b48cb8ad6 0x21d44394a6b847e 0x27cc4384a6d8fce 0x29be26f86d709fe) (w 0x1b82538c23f0331 0x1b141d34a738e3a 0x1bb42ae4a758d6e 0x29e62ca85d094ef)) (q (w 0x13fa53dc58d08e9 0x1ecc1644a7d8d5e 0x29fe2cc870c8f67 0x6c627981b10ab9) (w 0x1a92540c3470d45 0x3a541c657067a 0x71a542c16302b2 0x1b4c1d34a878ae6)))))) (q (q (q (q (q (w 0x5840ab800e9513 0x2a361a382be9517 0x253a547c23d0879 0x285c2114a9188b6) (w 0x27b64f688869527 0x15cc1ef86fb06ea 0x21d44434a9581ea 0x2a664f686fa952f)) (q (w 0xdea521c1271485 0x2996128832514ca 0x1f9454dc3f50845 0xdd454ec7c10e96) (w 0x15cc37d4a9f86aa 0x1b9444386fa9543 0x1bea551c7c30e9a 0x1b9437c4aa58dca))) (q (q (w 0x2a7654e8372954f 0xe34554c9a91101 0x2aae37283f50df6 0x1f241c9813313a1) (w 0xfd421387e30eaa 0x2ab61fa838c93a3 0x1efc557c7550f92 0x2ace084800e9563)) (q (w 0x2a4c1c64ab5822a 0x27944414a9387ea 0x68255cc423156f 0x124c3314abb822a) (w 0x2abe55787e2957b 0x1bc43634abf944a 0x2b063a9888a8de3 0x3a561ca9906e5)))) (q (q (q (w 0x83445a4ac581ae 0x11b44f3885a958f 0x21d44144ac98ce6 0x2b2e36486de9053) (w 0x2b063e88ac10df1 0x1f3644988750f99 0x198a566c86d0e79 0x2b3e2fd85ff05d2)) (q (w 0x198c17282e90581 0x1c566880295a3 0xefc3794acd88da 0x2b4e1b386c7074a) (w 0x26ce2e489b30df5 0xdca56ac44b159d 0x21b44014ad786aa 0x2b6e1af838295b3))) (q (q (w 0x2b760d6858d0ab9 0x1b1a56fc6590bf9 0xb441b48ae18dde 0x17f4224825f001e) (w 0xe32571c6590bf6 0x8a40fb4ae586aa 0x29ee2d08a7a95cf 0x3c32e80350939)) (q (w 0x6ac06c847505a2 0x29ec0eb81d3035a 0x3c37681b095d3 0x2ba4045808508ea) (w 0xcc1764ae994f6 0x1bbc06c82d1001e 0x2ec38781d703a6 0x2ba426a848d091e))))) (q (q (q (q (w 0x29ec18580ab015a 0x7c41de84128177 0x1d243a340d983ee 0xb9434d8abc891f) (w 0x98c2fe82c10bfe 0x1d1e1b0837e8d37 0x1d26160833d05a2 0x29ee27d86af0719)) (q (w 0x7dc55ec51d0dbd 0x2bae21f85fa95d3 0x21144154aed89f6 0x28fa577c7cf1057) (w 0x2bc60078a3f821e 0xd941684af39336 0x2bde0908a5295eb 0x2b9257cc6e50ded))) (q (q (w 0x1bb43634afb87ea 0x15b408084fc95fb 0x2ba61158ae895ff 0x10da580c6c90db5) (w 0x27f42114b03880a 0x2b92583c375160b 0x2c2644087550f92 0x109a585c52f0db1)) (q (w 0x2adc37c4b0d864a 0x2c4632386f8961f 0x10f23c0c7530f01 0x4cc0c34b138456) (w 0x2c5e07b88d0962b 0x140458cc9ff110d 0x17fc31f843f0dee 0x1a9c27e4b1b8bfa)))) (q (q (q (w 0x208458fc6fb163b 0x1f143a68751110e 0x1ebc16448218f86 0x1c39e873f0f5f) (w 0xe441ff81411643 0xf3c01189291612 0x138c1ba837707ba 0x207428084fd0d5e)) (q (w 0x1d543a687c90f86 0x2c2607e8881110e 0x2c8e39f873d000d 0x1abc3a6881d09f9) (w 0x208437d8375110e 0xc241808434964b 0xddc35784fc964f 0x2cae3e0881b1653))) (q (q (w 0x2cb618483010871 0x1992597c63512a5 0x199634f86a3091a 0x1bda598c1ab03e5) (w 0x255a599c4fb0bde 0x2c3259ac9530c82 0x24a44ab821f07ea 0x61a586c9071276)) (q (w 0x16d447a4b3780ce 0x29ea59dc5b11673 0x1d543a687c9103a 0x113253dc881110e) (w 0x1a8401b8b3d8912 0x13bc3784b3f8bfa 0x194416884751683 0xf545924b438ca6))))))) (q (q (q (q (q (q (w 0x1ed44314b4581fa 0x12dc31f86a090c7 0x221c5a3c5c90dee 0x20743a5874d107a) (w 0x2d1a5a4c56b1036 0x20ee2b5883b1102 0x1c42d887f0e75 0x5042d98b4b8ce6)) (q (w 0x1bda5a6c3930e32 0x11b44418b4f88fe 0x1cfc3f288030e96 0x19c439e85ad084e) (w 0x2d34003871905ea 0x13f43aa80fb111a 0x15ac3728b491076 0x4dc0a08681043e))) (q (q (w 0x19c61c686af0726 0x13f45a6c0e70701 0x1f943a5881b1236 0x1abc3388315084e) (w 0x87c13b838d06a6 0x170c37a84190e66 0x19c6372856b168a 0x1f8c41d8315084d)) (q (w 0x21542f7864c96a3 0x16cc23687ff0e72 0x1bdc1ec847f0b5a 0x1f943a588830df6) (w 0x2d4e2b586e5084e 0x1d444418843168d 0x15ac3f287eb0e96 0x3c08788d68ea3)))) (q (q (q (w 0xd7c1c0837f0066 0x108c1ed891b1252 0x19c45a983150ea2 0x18145a887550f92) (w 0x10643998681043e 0x15ac5a285c30dea 0x2bd41d246718dca 0x265a421c2950ea3)) (q (w 0xfd448d8929157a 0x1b245a2867107d2 0x15ac372861900b2 0x2af614789068ce3) (w 0xe5c5a14b479252 0x2d0e32982951086 0xa6a59fcb3f0bf5 0x17f459f83010566))) (q (q (w 0xfd453d86f70c7e 0x186402c82771252 0x15ac27b86e50c2e 0x170c37a84190e66) (w 0x11342388ad2967f 0x17ec2fe8037001e 0x146459f8b4315a7 0x16436486df0a3a)) (q (w 0x1ccc27b845b0c2e 0x19c42e186f50832 0x2d0e529891a967f 0x15ac5a4850101fa) (w 0x265c1df82d096a7 0x9c6138835f0d8e 0x2d4c5aac0e70a01 0x9c25a9c56b1692))))) (q (q (q (q (w 0xd7c1bf427185c6 0x1bec1ea891a96af 0x140440e874d110e 0x3f448d4b598ad6) (w 0x2d665ab8b5916b7 0x210c1b283bf0d8d 0x2d625aec29505a2 0x147428c8b5304e2)) (q (w 0x87c30b86190d92 0x1ea2138c295051e 0x1d4c3e847a98ea6 0x15ac5a2891a8fa3) (w 0xad43a44b538dca 0xd8c00742b58566 0x234c1c0899b0e93 0x2d2428080e701ee))) (q (q (w 0x2d2215ac56b056a 0x1abc1bf84fb0566 0x1d543e4838d06a6 0xa2c15a83f516a2) (w 0x87c2b586e504ee 0x1f2455689288567 0x20ec27d87550d5e 0xacc14d83011692)) (q (w 0x1b245a986df04e2 0x1b9430c805904ee 0x1064399821f0ad6 0x2cfc33885c30dea) (w 0xace14582d084e3 0x9c658082711175 0x1d3440e8b5b0a01 0x24ea15ac6f7110e)))) (q (q (q (w 0x19044ab86718e52 0x2c6a15ac2b512a6 0x2b4c5ae82e916b6 0x137415a86df0a3a) (w 0x1bd430b80590d92 0x2b4a41dc4f70dca 0x2b4e36f851d0a32 0x221c37b863f056a)) (q (w 0x20ec27d881d0e9a 0x1bd430b80590d92 0x1c6215ac4f70dca 0x9444a9483b87d2) (w 0x207427e86af06ee 0x1bdc443874d0f86 0x3f449d8729166a 0x15ac372891b168e))) (q (q (w 0x147428c8b5c967f 0x17ec2ff86df05d2 0xe2415a843f167e 0xad62b586170d92) (w 0x246c59fc0fd1451 0x221c3a687c31252 0x17fc31f824b0dee 0x1f0e2b586e50bf6)) (q (w 0x2cfc3a9c7530f8d 0x2c6c280824b1046 0x15ac372891b01fa 0x1f0e49487c3087e) (w 0x1bda3e3c44312a5 0x254c4ab86411612 0x15ac39486e504ee 0xad43e1891b1276)))))) (q (q (q (q (q (w 0x9c458088bb0c2e 0x1f0e1348b56856b 0xb4584c4930899 0x98c34d85fd0bfe) (w 0xb3c569829a9693 0xd8c23886c70de6 0xdc007844d09e2 0x2b4e02c85fb0bfa)) (q (w 0x16d4477816903f1 0x11c42ad8acf0e52 0xb3c18583090de6 0x2d725a8c6f50536) (w 0xd8c3638b5102d6 0x9a4136800f09e2 0x198a5a8c6c90bfe 0x2b6c14d82cb0ce2))) (q (q (w 0x17e4249850101ce 0x1d3440e8b51087e 0x18fc5a486f7110e 0x1bd427b861700b2) (w 0x9c43728b010ad6 0x98c5694b49856a 0x1b2415a8b490bfa 0x2b4e37a84f70c2e)) (q (w 0x17fa595c0fd1655 0x14045a4c24b087e 0x2cae07e881b1656 0x1aa45a8c82106e9) (w 0x2d141ea80fd16a7 0x1bdc58c84fc968b 0x13f435386f696b3 0x2d8640c888116bf)))) (q (q (q (w 0x2d8e35486af16b1 0x221c5b2cb350ded 0x11b25b3c81d0e9a 0x18d44ab4b699006) (w 0x2db64838b6b92a6 0xe545b7c3e90865 0x1cfc39e80070282 0x228c4018345046a)) (q (w 0x13042d684e308da 0x23c42e484fd0972 0x1d342da883d103a 0x220c44387c90e96) (w 0x2d845b186f70eaa 0x255c59a82130882 0x9dc3e388d712a6 0x1ccc57986e50ad6))) (q (q (w 0x14021cac5c30dea 0xa3c494839516ce 0x9c415a867116da 0x15ac45d80590dca) (w 0x23c21cacad31602 0xc24574873d8b6a 0xe041af829b0616 0x170c39988d715e6)) (q (w 0xad433886f500b2 0x39c58086c904e2 0x9c645d839501ee 0xe1c1c082610e91) (w 0xe5655b8700856b 0x220c27d86a70df5 0x219239fc74b1036 0x22143bd474990ce))))) (q (q (q (q (w 0xc944e847c18f82 0x200e48389571252 0x122424a807d0189 0x3dc46b481d806e) (w 0x24a45578b0c90cb 0x1b1c5ae835313a3 0x24ec13b870305d2 0x27464e8893a955f)) (q (w 0xd9c007826b16d9 0x9dc1a989d116ba 0x20740f380ca95a7 0x228c4a985fb0912) (w 0xac402e80670c6a 0x109c3f3874d0f4e 0xb8c17383e9082a 0x1b2414a8b5d074a))) (q (q (w 0x241c192824b04ee 0x2bac13941e79276 0xe04073803309fe 0xd543a5891b1036) (w 0x274416587e50d5e 0x79c14d8929161a 0x1b1c37686ef08ea 0x24ec10f8aaf15a6)) (q (w 0x1c6c38f82770d92 0x1d36019838083cf 0x1b7c28e851903cd 0x22ec22d8b010d92) (w 0x1c6c4ab80590c2e 0x2b8416841e79602 0x2cfa3d3c25b06c6 0x24a448d83551562)))) (q (q (q (w 0x1e9c40ec2771276 0x185c02c86c9001e 0x1e9e145828f0496 0xa3c3d382611039) (w 0x1c7c36f851903ce 0x22ec364824b1602 0x1e9e07e837683cf 0x207609e8401135d)) (q (w 0x1b6a557c71b0db5 0x1c6c4ab4ab18e3e 0x24a2569c6c90db6 0x2ba613b8ae1957e) (w 0xad418a80290581 0xad602c893b15d2 0x84c46a883f05a1 0xd8400782b5043e))) (q (q (w 0x1641bf835306c6 0x2ba605d80d8856b 0x84c10388d511de 0x2bae2e181fb043e) (w 0xb02574c22915d1 0x246a05bc0b9016e 0x1d543e4892915f6 0x3f458b40b98ef2)) (q (w 0x1d5405c81888eab 0xf041dd81f28173 0xcec16886ef0d8e 0x2dc05c805d0582) (w 0x9dc2e180ab15d2 0x1643408aeb1276 0xf041dd81f8816f 0xdaa1ddc6ef0d8e)))))))) (q (q (q (q (q (q (q (w 0x23417640e181c2 0x1bb423a88a30676 0x7e407086c70e06 0x2dc1dd841305a2) (w 0x224176408d856a 0xcec160805d0172 0xfd418a8a18816f 0x3c03989290582)) (q (w 0x1bbc363835306d2 0x2b8205bc0b705a2 0x123403980c5062a 0xda4330800f0936) (w 0x1a041478277059a 0x157423a40b986a6 0x2e416880e10cba 0x2dc38387030d8e))) (q (q (w 0x2b4147861704ee 0xb4205bc0590516 0x196c2ae86c70782 0x17f423a87070e06) (w 0x2dc45140b995c6 0x2bac49d808d0172 0xa2c15a80590d02 0x246a046c617051e)) (q (w 0xc9c4948abf06aa 0xad4575893b011a 0x9dc36f851d0a32 0xa2c147845b00b2) (w 0x23634086c91562 0x23205bc4c11145 0x1b6c45d8ad303ce 0x2140eb408d8d92)))) (q (q (q (w 0xad63f384268173 0x13bc23a8adf16d9 0x2b7c597436b8d02 0xd4c36386ed08ea) (w 0x104e483868113a2 0x2db43e4c65b0bf9 0x104c14a89d185a2 0x1a0413b86c90776)) (q (w 0x79c22d861706d6 0x1b2445d808d1562 0x2ac11480ba86d7 0x221459540bb8616) (w 0x299421489530fca 0x2ec46b856d07a6 0xa6c4cb891b01fa 0x1642e1836b0616))) (q (q (w 0x87c340845b0c2e 0x22ec558893b064a 0x2ee04689070d92 0x147428f81711005) (w 0x27421b5c05904ee 0x164184829b081e 0x116c30b836b0176 0x24ec10f868103ce)) (q (w 0x23436488bb1562 0x2ee09e8392811b 0x61a046c08d0e79 0x2b4a0f3c3931356) (w 0x27cc3bd408d811a 0x1ce439b800686d7 0x2ee20080ba8777 0x256a209c40b0865))))) (q (q (q (q (w 0x13f2046c271011a 0x13f2138c74b1036 0x26fc28b451f8ada 0x1cde26f81451372) (w 0x1ce636485430dbd 0x23427b88038b86 0x13f41b58182811b 0x1d2c4418aa4937f)) (q (w 0x2a6c441c7e50e97 0x286621f84fa93a3 0x10ca532c141030d 0x6b423a4ab1846a) (w 0x1df643a877c95c3 0x2b8e0c188758fce 0x23b240dc9e51035 0xd541c849e5827e))) (q (q (w 0x236046894c95d3 0x1432575c5b1129d 0x11d2586c0e70abe 0x253a58bc59b0b12) (w 0x1c7c49d4b2b8a5e 0x2d9e2978aea965f 0x3a5b6c02d001d 0x112c2ff4b7189da)) (q (w 0x2dd6357851696e7 0x1b245bbc52f0dbd 0x2dee07c818896f3 0x2325bec22b0865) (w 0x164232408d96f2 0x2e060d481d096ff 0x2342d88a9116fd 0x2e0e04480c6811b)))) (q (q (q (w 0x144a5c2c7e50845 0xd9c3634b878896 0x6a40724b8989da 0xd9c5c6c1111717) (w 0x1b9437e4b8f89da 0x14f629e86de8dfb 0x27ec2e44b918d92 0x297a5c9c42713f7)) (q (w 0x1b2436f86d50b62 0x14dc36f408d811a 0x2e5e03880c2972b 0x6be0d481af0829) (w 0x742597cb2f0db5 0x4045a84b99835a 0xfcc5724b5187be 0x2c1658283729737))) (q (q (w 0x14925cec8630ce5 0xf043634b9f89d2 0xf7437c43c38786 0x279c41b4ba18c8e) (w 0x4cc28b483788da 0x2e8e191842893cf 0x109a577caef0a2d 0x27c41ba481b9036)) (q (w 0x109c50b8392974b 0x2ea624985fc974f 0x143a5d5cb1909f5 0x8442144bad89d2) (w 0x15e45a84baf87b6 0xf7c2bc8b2496a3 0x2ece58c86fa9763 0x150a5dac30b0159)))))) (q (q (q (q (q (w 0x15e44e64bb788b6 0x35c09549cd81ee 0x28e62998a389773 0x1c2c35f82e306fd) (w 0x2ecc27e4bbb85ca 0x1b945dec5791767 0x2f062bc84fc977f 0x1b6a5e1c5390db9)) (q (w 0x2f1e3648bc58e4e 0x2f2616582cd0829 0x2f2e36485e30c41 0x2f36005800902ed) (w 0x2d5a5e7c72b1471 0x3a3a6c35f0e9a 0x19c4514bd182d6 0x2f5621f860097a7))) (q (q (w 0xdfa3f9c87f0fe5 0x2f5e166836104e6 0x2f6602b8059074d 0x28da5edc4af0cf9) (w 0x18725eec66d0cde 0x12c0cf4bdf8bc6 0xcd458182d097c3 0x2232581c43d0682)) (q (w 0xd04206488d93ee 0x17624fbc437087a 0x161c2ea4be3898e 0x2f9e32086f897cb) (w 0x66a5f4c133074d 0x1b825f5c19f0052 0x45c1c34bed8e4e 0x10f419f840c97df)))) (q (q (q (w 0x2841894bf1886e 0x2fd635f838097e7 0xa541d14bf78e1a 0x21ce54b887297f3) (w 0x20944374a978df6 0x2ff620282d097f7 0x14925ffc1ab0789 0x14b45cf4c018b9a)) (q (w 0xa401583869807 0x301e0d581d0980b 0x1c2a604c63112a9 0xc0c52a4c0b8c9e) (w 0x3036026862094ab 0xe041c3836114a9 0x47c2874c0f887a 0x304e58c86f69823))) (q (q (w 0x1b0c1bf4c1589f6 0x30663618382982f 0x176a608c4e91821 0x123c0034c1b891a) (w 0x178c3678620891f 0x307e1f48436983b 0x308631c86371305 0x23fa611c299074d)) (q (w 0x2840fb4c258b7a 0x30a61368382984f 0xe9a615c30d0745 0x30b61af89970612) (w 0xb42617c4c70d45 0x30c635986ef185a 0x1fb2619c6d1132d 0x1b8c38747ed8fde))))) (q (q (q (q (w 0x30de171834c986b 0x30251ec72b1479 0x2efa61cc04b00a2 0x10ea61dc0f709be) (w 0x4aa61ec239081a 0x143261fc00d0012 0x4045e04c418b22 0x310e2f1861a9783)) (q (w 0x283a622c40b0741 0xf6c46b4c4787f6 0x2b643fa4c4992b6 0x255a56cc44508da) (w 0xd0421e4c4b8c72 0x303e6078436989b 0x313e1af836302f1 0x2ed24d1c0311345))) (q (q (w 0x1b344cb4bb580a2 0x2c2e3658b0a98a3 0x1b6a070c3c101c1 0x1b2c5bb43c18d9a) (w 0x30462988c1096ef 0x2ec2421c6d11085 0x8d45f84bb18202 0x2d763688b5c97e3)) (q (w 0x1a3a1c743000d 0x1d04003473b8e76 0x963a78024800f 0x352023c757008d) (w 0x1dac06a47418ed2 0x1d3e3d582c881ab 0xb223abc7ad0591 0x1edc17f42c98f62)))) (q (q (q (w 0x1da63e983b885ff 0xee23b5c7d50771 0x1ffc23643b98fae 0x1eb6400846c8f57) (w 0x11b23d8c80508d9 0x202423647b7900e 0x121e405848688db 0x139a3e9c81309cd)) (q (w 0x205c27347d5902a 0x139e40884e68faf 0x17823ffc84b0bc1 0x21242f04801909e) (w 0x178642685e0900b 0x1d02358c86b0d61 0x223c3b44741911e 0x1dae442876a8ed3))) (q (q (w 0x92358c8850d61 0x219c17f402590ce 0x1dfe422877e85ff 0x121a06ac84501a9) (w 0x1fbc3c64487908a 0x1d9e3f787668f1b 0x1dc21dcc7ef0771 0x21f43ce477190fa)) (q (w 0x1d3e43e874e8f3b 0x139a3d5c87d0f55 0x21fc3ca44e790fa 0x1cee43f873a8f2b) (w 0x1eb23abc87f0ead 0x21fc40247ad90fe 0x1e5e43687968fdf 0x1fd23d0c86d0f41))))))) (q (q (q (q (q (q (w 0x21b43fd47f590da 0x201643688528ff7 0x1ffa3e9c86d0fa5 0x217c3fb47ff90da) (w 0x1e42f80068fef 0x1ec2164c85f0591 0x20e43ad47b190be 0x1d8641c87608eb7)) (q (w 0x1fe23c8c8390f21 0x20e441947f99072 0x1d0e41c8742900f 0x1e6a3dbc8390f6d) (w 0x1f843c4479b8fc2 0x1d763f0875c8f13 0xe823b7c7e10edd 0x11c44de47e19086))) (q (q (w 0x1c0431f86009013 0x144c287855f0d82 0x272450b841e8c03 0xf54473441f87e6) (w 0x18dc4a9480b87a6 0xd641ab8b209023 0xdec1ba824f1027 0xfcc0a6838e902b)) (q (w 0x205e3688620829b 0x1af43864833851e 0x1644421c50d1073 0xd461818350908b) (w 0xe0a424c4011391 0x108a425c26306c6 0xfec426c6d714da 0x532429c3d3109f)))) (q (q (q (w 0x9841c1485f86aa 0x18cc49a486786be 0x18cc4a9486b9262 0x18a4319898690db) (w 0x29d4146800e90fb 0x221626385d090ff 0x264a20fc3d3083d 0x1872447c3db13ea)) (q (w 0x167c38849bd851e 0xccc19f8bfc94db 0xe9a19fc43d086e 0x2ff636981731872) (w 0xdfa629c6670e31 0x2f5c1b08c558066 0x2eec18182d117af 0x315e607843d086e))) (q (q (w 0x316627184e11599 0x316e0c4836b0a01 0x198262ec56d01ee 0x1c341bf849705d2) (w 0x317e35986b90e16 0x295c4f98a7d06e9 0x1c341728a4c98c3 0x2d4c5924a4d8e22)) (q (w 0xd845eb8380964b 0x2f5e09b8b2296a7 0x12e625c84bd08d9 0x2b72631c0f30311) (w 0x39256ec6ed09de 0x6a41b184f102d2 0x1c3ba4c65821e 0xe3a633c1530eeb))))) (q (q (q (q (w 0x11fc2804c6982fa 0x3b40a0848e98d7 0x31b60c4818701f6 0x31be09b80ed0305) (w 0x31b40328061091d 0x16cc2364c6f98de 0x31bc25c85c90ad2 0x31ce1ae838e98e3)) (q (w 0x102c1d24c75826e 0x1b4c1af8c7782e2 0x31ee2b084fa98f3 0x31f607681350305) (w 0x13f463fc6af071d 0x1dec3bc89f31352 0x1c32640c13d0306 0xb243ed4c838dde))) (q (q (w 0x9ca1f3c3e70fb7 0x4942864c8585c6 0x3a60748742990f 0x13f2644c6a90719) (w 0x2240604c8b8abe 0x31e44944c8d813a 0x324625e85c8991f 0x23ba5ebc14117ad)) (q (w 0x4f41c74c9382e2 0x325e2b585c8992b 0xf8a64cc6e517cd 0x1ba437d47d98fb2) (w 0x32764d88af89937 0x327e0b4816f001d 0x1c625e8c17317a1 0x3224650c2f305ea)))) (q (q (q (w 0x2032644c2f305e2 0x2fca262c4c50f56 0xbc41c9480d8822 0xb5c3804bf385e6) (w 0x326e1e58c9a9947 0x329603280fb0311 0x13f4280844118b1 0x32a63c0887a994f)) (q (w 0x32ae1c286bf0e19 0x108a656c4e90a21 0xdc0074caf87de 0xf2c1f684229963) (w 0x9ce32b82729967 0x13f2532c06114c9 0x328a069c0ed01a6 0xfe42134ca385b2))) (q (q (w 0x32de1528390996b 0x32e627481250a21 0x1bda65dc1710755 0x323c4784cbd8bea) (w 0x32fe1fb8426991f 0x31a660c6eb0e31 0x20ea661c0a30996 0x116c25a483b8cce)) (q (w 0x331605184cb0cea 0x331e3db88570c99 0x1724664c47b146d 0x15ac1ec85b30dee) (w 0x32ba665c5ad0dca 0xc743d94caf8796 0xa5430e4ccd862e 0x1b0430d4ccf8cee)))))) (q (q (q (q (q (w 0x2adc6574cd18a56 0x20444ac4cd39936 0x1b4c5e8852499ab 0x33663f6842299af) (w 0x108a66dc4e109f5 0x62266ec77d0fce 0x1bbc3874cdf90ea 0xf243a18ccc99c3)) (q (w 0x1fb43e8842318ea 0x1940308ca71046 0x4945294ce381ee 0xd2c11a843899cb) (w 0x61c4d580ba99cf 0x186c18682d099d3 0x195c35d86ef0c42 0x11d2675c7110e1a))) (q (q (w 0x4f46744ced8cea 0x1a4c2d3849c99d3 0xd423a80870c7e 0x3c5ac861b0242) (w 0x137436084f109de 0x23414c82d10a56 0x294c1d3840f01ce 0x5c46628c51185a)) (q (w 0x1b942b585b511e2 0x2ddc38d894d12b6 0x2f4c36585c30782 0x1d34007408786be) (w 0x14bc292817302d6 0x2ff224ec6cb09d2 0xd0c09582290112 0xa74168800d0012)))) (q (q (q (w 0x30b452983a7081e 0x127439e817118a2 0x1b2c150817b010e 0x113a043c35f17a6) (w 0x1276286850f0922 0x30a2d3c00b0226 0x28c26585a90452 0x2ae455245a988e6)) (q (w 0x162c62489d09573 0x170c37a85a908ea 0x1bbc38545a98abe 0x256c38d8b0a96b3) (w 0x143c24880310b52 0x5d400781270a1a 0x149429080570b4e 0x24a436584e90a5e))) (q (q (w 0x1bb422d84748a1f 0x1c443868ceb0caa 0x27cc4d88b328b53 0x109c55f87e50d5e) (w 0x1b941fa82af0556 0x26ac63a42ab8ad6 0x2da42368b2318de 0x2cce56e84749357)) (q (w 0x3dc671881b194d 0x255240dc06100ca 0x2ccc6628bfd8c56 0x11dc2b4881b11ae) (w 0x1942d985ad1356 0x256c1fa8bd300c2 0x143c4a6873d0556 0x2f4c02e8cd502f6))))) (q (q (q (q (w 0x1c32155c92912a6 0x21c155450f8abe 0x3a043c93b19aa 0x1c6c14c8c4918ca) (w 0x1d3431583c112aa 0x6243be87e70846 0x294c1d383e901ce 0xd7c365817118a2)) (q (w 0x254c49d89290e7a 0x206e33b86228557 0x1c2a616ccdf084d 0x3352637c2d10cae) (w 0x109a155c0870556 0x26a41fa83930552 0x61c3be87e70ef2 0x1b2c29785250266))) (q (q (w 0x2c3c2114cdf89d2 0x16cc2d687b6961f 0x16cc2d68b6899c7 0x335466f894c99d7) (w 0x337e15580871276 0x33be22184411355 0x1bdc07d86491355 0x15ac3728c5b14f6)) (q (w 0x16b40f3814119de 0x16a42af8c5a94f7 0x2a4466845a981f6 0x11dc4d54c5b8cea) (w 0x1c6c2d4cb330b52 0x29ec62e895b11ae 0x23c42d686cb19de 0x16cc0f3814119d2)))) (q (q (q (w 0x4cc315895518b6 0x79e1fa86cb03ce 0x26ae33a8a910c45 0x33bc62e85a911ad) (w 0x1c6c2da85b311e2 0x16a61fa85ad0d96 0x26c44fc8ccb0df5 0xaa421387e50fd6)) (q (w 0x256c2b586e519a6 0x9ec4aa89ab0b52 0x79c13b827d04f2 0x31ea0f3c6cb07ea) (w 0x1b0429542a989c2 0x33540f389528b53 0xaac0438cdf1276 0x13a4297850c810f))) (q (q (w 0x21e0438b6a83cf 0xb42155c4bf0b91 0x1b6a4d5c341066a 0x1b2c0438a7b8e52) (w 0x16d46474a9199aa 0x1e044fc85ad18e2 0x15ac37b888b1112 0x25344ad86e5166a)) (q (w 0x1b043104b3392ae 0x2ddc5994c5b8a56 0x2a440438cd50e3e 0x21e66a86cb0db6) (w 0x2daa548c21f1275 0x21c66a8a910e52 0x23cc5f888a4810f 0x1b2c04386da9523))))))))) (q (q (q (q (q (q (q (q (w 0xcdc063408799aa 0x1f8c4d4838e9667 0x31c637386f698bb 0xf6432383950851) (w 0x186c186829a872b 0x1df415a4c7b8c42 0x315662a8380856b 0x75a647c4f1001d)) (q (w 0x2840634ccb8116 0x10445fc4cd1866e 0x334e092838097f3 0x23d2043c087129d) (w 0x9cc1bf4cd5827a 0x1acc35c870b18aa 0x337e255867c84e7 0x113a65fc319197d))) (q (q (w 0x1fe442b4ce98926 0x84677c64d088a 0x2682678c4fd05be 0x26c44f986490882) (w 0x33ce02e82ba9343 0x33d61f882810719 0x1d0c5eb82830721 0x31a67bc7b30f5e)) (q (w 0x10a267cc0c9004e 0x3ec2804cfb863e 0xf5437c4cfd8886 0x163c2c1847499ff) (w 0x340e39486e09a03 0x31c0648027012d 0x341638e86d8812f 0x3412607c725181d)))) (q (q (q (w 0x144a683c53f0d9a 0x193c3844d098b22 0x4bc006807a8e13 0x4be5f5819b033e) (w 0x1c62611c6d11845 0x180a685c82b112a 0x12c6064d0d8c7e 0x343e3288602981b)) (q (w 0x244a688c02b16e5 0xa72689c90f0c66 0x345602c830d0c32 0x1b7268bc7231605) (w 0x56c0cf46dd8e36 0x317a68cc06b045e 0x1240d0427384e6 0x30642ff4d1b8336))) (q (q (w 0xeec3f884449a3b 0x347e32d870e8fe3 0x348632982690bf9 0x348e30d808d0c39) (w 0x17ea692c5e30bf9 0x34a631f8d278bc6 0x3a615c30f1855 0x34b60b38d2b82da)) (q (w 0x2f2a697c4e90a4d 0x178c6914d318532 0xbc0604d338d92 0x34de2968a469a6b) (w 0x1c4269cc3010539 0x92419f4d3b8b22 0xf646518428867f 0x1b944f087189947))))) (q (q (q (q (w 0x15342a784fc9a7b 0x35060a285169a7f 0x13ea5fdcbfb0dad 0x26a44374d43941a) (w 0xe3c6a3c6d71a8b 0x1b1a6a5c3551a93 0xd541ba4d4d8bc6 0x35461fa838e9a9f)) (q (w 0x354e28580350a19 0x7fc1f983db1571 0x1d455d4ab98af2 0x355e10985c89aab) (w 0xe1c1c083631961 0x356e10f81829ab3 0x14026aec0f70e6d 0x2a926afc0f70ada))) (q (q (w 0x2eae2bc83db1756 0xdd26b0c71f0e19 0xc440fb4d6394ba 0x359e43786d69acb) (w 0x2a6a4f1c53b13c5 0x35ae1e98d698432 0x1b5a6b6c263070d 0x1d2c4384d6f90f6)) (q (w 0x35c625681f68e97 0x1b5a6b9c10106e9 0x2fec28b4d7590f2 0x35de367852697f7) (w 0x14426bcc2310335 0x1d2c36b4d7b8bf2 0x35f62cf870e8e97 0x29fa686cd0d0e01)))) (q (q (q (w 0x1acc36d4a7f8e3a 0x360626485d89aff 0x360e365852f0a49 0x361643487bf06e9) (w 0x32526c3c5330a49 0x1b2436c4c9586aa 0x362e35b86de9b13 0x1b826c6cc5d0845)) (q (w 0x364629f8d8f8e56 0x32526c9c3550d61 0x163c2894c958802 0x365e3a983769b2b) (w 0x366629080570a49 0x1b6a6cdc45d0a45 0x14bc6cc4d9d8d96 0x14aa6cfc6cb09d2))) (q (q (w 0x1c9c36c4da182de 0x17f236cc6cb0a66 0x19542274da38c9e 0x39c3004da58c9e) (w 0x18061b983750496 0x35226d3c06f057d 0x11742954d498d52 0x14c408c8a4e9b53)) (q (w 0x10342194dab89d2 0x36be1ef83749b5b 0x36626d8c401071d 0x1c426d9c6b30d7a) (w 0x91c2ea4c1b9836 0x108a6dbc7251b6b 0xd546d74db98422 0x35d63bf8d749b5f)))))) (q (q (q (q (q (w 0x8142114dbb830e 0x1a926dfc3f31b7b 0x13c40724dc1868e 0x370e0ac810b06c6) (w 0x10a26e2c4ed0a19 0x193c5ac49f593ea 0x366e0b18d9a96b3 0x1c326e3c5e30bfd)) (q (w 0xfd42104dc98e4a 0x373612385d89b97 0x3542588c3d91621 0x373e0a28d5186aa) (w 0x1a325d8c6e51761 0xd41c34dd18e92 0x2ddc2ff8adf089a 0x22c0654dd384c6))) (q (q (w 0x92c3014dd589a2 0x376633c869e9baf 0x291a6edc4670a41 0x1492523c11f0a62) (w 0xa3c15e4ddd89de 0x37863908a329bbf 0xe9a6f1c5910a15 0xd40ce4de5851e)) (q (w 0x1b3429e4de7805a 0x37ae3698b9e9bd3 0x214a6f6c35306e9 0x157c387485383fe) (w 0x98c08583829bdf 0x37ce173826e9be3 0x2b6a0d9c1b30789 0x141c2ff4df584c6)))) (q (q (q (w 0x37e61ea84229bef 0x148c2928461191d 0x2745024c8f8d9e 0x1b4c5ca4a0588c2) (w 0x2a4c2e38aaa9bf7 0x37fe183867c9bfb 0x28823a3c2630e8d 0xcc415f4a21865a)) (q (w 0x1b441d14e018516 0x2fee26f8bfa9c07 0x38161fe83ff146d 0x28ca703c03704dd) (w 0x178c4194e098e36 0x2b1e10f8ac69c17 0x123a670cce105a1 0x1cfa706c0f10206))) (q (q (w 0x13bc53b4e0f8ad6 0xef40dd4a778b0a 0xbc01382b69c23 0x204e40983749c27) (w 0x2a82708ce1103e1 0x66a550c6e507be 0xcec15d4e158a82 0x1c0270bc07304ba)) (q (w 0x295c1ee837305ba 0x11428b4e199362 0x21bc3e888250722 0x19ca70dc14f10f6) (w 0x46c6144e1d90b6 0x337666e81829c3f 0x30b603383231859 0x32a636b8ca90311))))) (q (q (q (q (w 0x388613080290579 0x298a711cd750305 0x7fc2114e258812 0x2f7e14a8bde9c4f) (w 0x38a626982450191 0x1c2a715c0670311 0x10da716c5950cc2 0x1b45024e2f8462)) (q (w 0x38c6259867c940b 0x1c62719c7b10fa9 0x38de1fa8e358f9a 0x2c6a71cc5330dbd) (w 0x14e43704e3b81ce 0x38fe32686f89c7b 0x36b240dc28b1035 0x83c0c44e418462))) (q (q (w 0x391625784649c87 0x39264198e478c3a 0x279a71ec72b1c79 0xd941d149e788a2) (w 0x393629f86e09c97 0x393e24d82eb0cc1 0x28ba648c5691921 0x1af42884e518a86)) (q (w 0x395650583729ca7 0x2ffa5efc6d117bd 0xb943304e5786ca 0x396e2b58b249cb3) (w 0x19fa72ec0750341 0x397e34f86a50956 0x1a92730c0370899 0x306a731c655099a)))) (q (q (q (w 0x134c2ec4c1b8b2a 0x14b46204e65848a 0x12542274e6789d2 0x39ae2c9850c9cd3) (w 0x296a6c1c4e91b05 0x1b246914e6d8e46 0x2fe63688bf89a47 0x35326c3c6cb1b0d)) (q (w 0x5bc5024d4d8d92 0x20262c48808940b 0x268220fc1ff083d 0x82465f49a18aea) (w 0xcfe392833e997f 0xe52616c21b1859 0x11bc26c43958642 0x2c09844d989b6))) (q (q (w 0x1ad4311412d825a 0xd8c6f841318c3e 0x169e27685a689b7 0x288a30fc53914e5) (w 0x96c5ab462384a2 0x15842b4846c94e7 0x3a607980e89be3 0x35ea079c5991465)) (q (w 0x1c343888cab0d7a 0x33a26bdc1250b3e 0x1c4435e8511006e 0x167c092870d1956) (w 0x39c660489069cdf 0x249a739cbd31175 0x393c0eb4c939926 0x21a273ac7111c9f))))))) (q (q (q (q (q (q (w 0x95c1bb4e779002 0x297652e837a84af 0x1636376858d0e19 0x1c422f2c5e50d8d) (w 0x1b2c5574e798926 0x39862488e609cf7 0xe3273ec5450ba9 0x3a73fc3af0762)) (q (w 0x5140c24e8180de 0x3a1632b87109d07 0x3a1e037828d0579 0x7dc0fc82270375) (w 0x11b42b284fa9d13 0xe42745c48f0fe2 0x13ea746c14906ba 0x26c44f98575169e))) (q (q (w 0xeec3b681049d1f 0x564085819a9d23 0x14ec12381a09d27 0x266608f89989d2b) (w 0x3a74bc86d12ad 0x47c1c083631b4e 0xa240074da7865a 0x369c08f838106c6)) (q (w 0xe041b082d11332 0x266608f838704b6 0x23326d3c155001d 0x226a74cc89d042e) (w 0x80674c82010416 0x82e1aa83d51bf9 0x37f626685970bad 0x1f5274cc52d1bc5)))) (q (q (q (w 0x2a5c36b4e9b8a9e 0x3a761ec86fa952f 0x108267dc21b19f5 0x31761fa835518ba) (w 0xe3c1c6804302a1 0x3a8611b81f09d3f 0x11626a4cd490e31 0x283427e47fd8ffa)) (q (w 0x16ec51b4ea38abe 0xd5c4d24ea58b6e 0x3a9e2648474934b 0x1b2c36e4ea9899e) (w 0x36f61fd8dbc8dbb 0x3aae037828d057d 0x1e8e3a187a30509 0xc7e262831f146d))) (q (q (w 0x2c1a756c9b7074d 0x178c4de4eaf81fa 0x336666c8896937b 0x1d6603483bb0eb1) (w 0x3ac61bb825704a2 0x3ace12c87430f31 0x1e9c75882ad002e 0x14cc6824eb181fa)) (q (w 0xffc71a8ae49d6b 0x149271ac2810cde 0x3ade27886d302d6 0x169273cc4911cf1) (w 0x3ae638587110dda 0xae275dc25106ed 0x207275ec2bf0056 0x23c446b894d03fa))))) (q (q (q (q (w 0x236275fc9291236 0x3b0e07e8ec181ea 0x3b1612385350bb5 0x4c2763c2eb03ad) (w 0x5946f54ec98566 0x1eac417857c9bd7 0x323c2338522905f 0xdd400f8eb29d97)) (q (w 0xbec5724ecd86e6 0x15947028a371a7a 0x3b3e1ee83cf0aea 0x1b3c14884610c41) (w 0x3a460668e909da3 0x16ae2d785ab16d1 0x264a2d7c2f50ce5 0x3b4e1f9838f142e))) (q (q (w 0x6826b9c3d31ae5 0x3b56226802d006a 0xf126f2c6d11bc9 0xe3a76bc6bb0d86) (w 0x2ca276cc355028a 0x21ec438875313e6 0x3b6e36889bc9653 0x4c276ec04d08c9)) (q (w 0x16430d4edf88a2 0x1fec22c4ee18c3a 0x11846d0445996d2 0x36860b283a68ff7) (w 0x3b8e0cf80d70341 0x622772c27d15c9 0x26ea773ce730406 0x3ba64e989bb8dca)))) (q (q (q (w 0x16e638c85b917b9 0x612775c203030d 0x191c51b4eed81fa 0x1c5e38b83929ddf) (w 0x68274ac11d1d29 0x9242ed4ef1823a 0x1ff624787fc9de7 0x350277ac0350899)) (q (w 0x17ea77bc3910d5e 0x1ac2703c5fd1c0e 0x1545f044e589ca 0x3be60b2819e97c3) (w 0x3bee02b805301b1 0x2b320d7c1af01c9 0x31fc6a04efd8942 0x209443d87d1028a))) (q (q (w 0x14cc2324eff90de 0x3a662748e989e03 0x3c0e2c884e91aa5 0x3c161fd8205084d) (w 0xe82783c15d13b1 0x5c41d04f0982ba 0xf1c1e887b49e17 0x27f64fe84209e1b)) (q (w 0x3c3e03a82610579 0x287a788c56b1689 0x4cc1d54a1f8e76 0x87c2134f1387d2) (w 0x3c5e3cb87ae9e2b 0x3c6637385650ded 0x14aa78dc1650741 0xdfa53ac17114ea)))))) (q (q (q (q (q (w 0xc545124f1d8d72 0x3c861908a369e3f 0xdd41c780cd1d99 0x2f9c14183551dca) (w 0x1b941ea8afb1622 0x26c444b87530fa2 0x2c461fa89bb1122 0x3c2a5f3c24b06f5)) (q (w 0x4640cd4ee58816 0x57c5f58c8e9e17 0x9441b94f238466 0x1f363e689ba9e4b) (w 0x1082793c4dd09f9 0x119a794c9bb140e 0x2f5c3d7446780a6 0x3cb61ab83729e57))) (q (q (w 0x174a797c35b0719 0x2152798c5930a5a 0x59c5c64f338e9e 0x33025c6c4ed06ce) (w 0x34c6334f3587de 0x1ebc13d8b229e6f 0x4e40a1848e9e73 0x3cf602b84649e77)) (q (w 0x37e279fc43f14dd 0xf477b4f41843e 0x69277bc145007e 0x1d5c3cf41a5876a) (w 0xfbc3d94f43850a 0x102c21d4f4587f2 0x3d1e26f8e8e8877 0x3d2639285990e21)))) (q (q (q (w 0xe4a5c3c123170d 0xc40eb4f4b84ee 0xaae2b782aa9e9b 0x108457282a306e5) (w 0x3d3e3f687d10ea6 0x11323bac7751d3d 0x8f47854f51805a 0x3d4e1b38b8a9e17)) (q (w 0x3d566b986af15fd 0x6127abc2750575 0x10827acc0610286 0x145a7adca0f0382) (w 0x3d7679d848f08ae 0x16027afc21b00d1 0x2a5a3d8c7b11062 0x3d8e2b28f618dce))) (q (q (w 0x11d27b2c64b0df1 0x4aa7b3c5870b2e 0x3da65298b570066 0x3527b5c0610309) (w 0xd741078203034a 0x1d74247806918ea 0x110c77b846d0f12 0x26e47418d3f08fa)) (q (w 0x350425184fd09fe 0x39f206ac14509be 0x69612187250b32 0x38fa079c72101e5) (w 0x1be23c4c8550dd2 0x18344344e3f8dd2 0x8ac12188f68c1b 0x3dbe1fa87189edb))))) (q (q (q (q (w 0x2b627b8c0190fe1 0x145c0c284a30032 0x3dd600c81889ee7 0x13fc23e8d3f1ee5) (w 0xe4a7bbc4df09fa 0xf927bccd490c22 0x9541bd43e58fb6 0xfc7af425587a2)) (q (w 0x3d7e1ec8f648fb7 0x38fa7b2c11714a5 0x1c9421e4e3f8796 0xece1d988689ef7) (w 0xb427bec2990c41 0xe947bfc4050812 0x9341e8837a9f03 0x3e1620584369f07))) (q (q (w 0x111202dc09d00b5 0x11f42c088310fee 0x1fde3db85e08b03 0x2da2418c5e110d1) (w 0x237a7c3c5750aca 0x235a7c4c9770b32 0x3cb27c5c9510b32 0xfdc3d74f2d879e)) (q (w 0x76c3b44f8d87da 0x8cc46641db83ba 0x1c84391894083bb 0x37ce0178df28ed3) (w 0xe3c13e87151ced 0x19a441847158722 0x1fe43cc47138e26 0x5840074799888a)))) (q (q (q (w 0x20c635d85fa8ff3 0x9ba0a4c14918e5 0xd6c4344c738cb6 0xece1ad83b29cef) (w 0x237273bc6e91ced 0x2c0a7c7c23d048e 0x5b41d04f918e5a 0x3e561f887b29f27)) (q (w 0x20323ecc74f0fb1 0x203614a83370cee 0x10ea7cbc6570e69 0xd5470d443b868e) (w 0x30f27ccce0d1c37 0x30f63968347189a 0x233268ec2631a39 0x3db67b688dd0472))) (q (q (w 0x3e6e0738d6d12ed 0x3e7612f86530bf9 0x3e7e12f86530c05 0x13dc49081a50ea9) (w 0x3e8e51084329f43 0x8c450a4fa5881a 0x1d1c3778e2c942b 0xcb45dd8a21149a)) (q (w 0x2882716cf7b144e 0x3e9e21e8437080a 0x56c0528e1103ed 0x245c07e88b89c23) (w 0x3e6626f8f98922f 0xdca7d4c3d50e01 0xb542104fab8d52 0x1eca7d6c3731d9a)))))))) (q (q (q (q (q (q (q (w 0x24827d7c3c707a2 0x1bea7d8c8c101fa 0x86c44d4fb39f56 0x22cc08088b69f6b) (w 0x77446e4fb78eaa 0x98c6e341dd94d6 0x3ee602f818694d7 0xb42524c1611491)) (q (w 0x3dda7ddc331067a 0xb4206ac0d5028a 0x75c0e880890356 0x8b412188ee9f7b) (w 0x3f0611c88ec9f7f 0xb427e1c26316ad 0x3e9a7e2c411081e 0x6ac7d14fc78486))) (q (q (w 0x43c090800e9f47 0x37927e5c8b31f93 0xd7c6f24fcd86ce 0x3f4660382d09f9f) (w 0x1b0c4194fd385de 0xbdc1424fd59bca 0x3f661478e029faf 0xce40e881ab1f49)) (q (w 0x3f044974fa58866 0x38b63928e2c9f83 0x1e044f9882501a9 0x21bc43c8fdb8fa2) (w 0x3e4a7eec87b10e2 0x3e8445b4f93851a 0x1c9411c8fa6916f 0x1bc0ad81969f43)))) (q (q (q (w 0x3f8619c840c9fbf 0x1c94717ce2f087a 0x3b407d848e9fc7 0x3f9e33587189fcb) (w 0x3c227f4c075001d 0x10445314f099f8a 0x382c5ed89bc94c7 0x8cc7f149bd8da2)) (q (w 0x3fae16e83729fc7 0x3d1438c86850841 0x1b941ea86f91742 0x3fbe7a28d3c9fdb) (w 0x3fc639084c70bad 0x2cc67e28b3105a1 0x2c4a7f9cca10841 0x35927fac72d068e))) (q (q (w 0x20cc30e8bdb0822 0x1c2432788309acb 0x3af413a82b89063 0x3fe616d82589fef) (w 0x66a7fdc9ab0871 0x18827fec15d0466 0x2f6c30e4e479c8e 0xe841878bda9fff)) (q (w 0xa3c7ea8de5136e 0x400e23e87b0a003 0x2ef637283db1779 0x4aa802c7270781) (w 0x401e06b800902c2 0xcf4804cedd057d 0xc3c5ed84af05a2 0x1b0c1d089b71066))))) (q (q (q (q (w 0x402e36683a706ca 0x1872806c25f0f91 0xdac4dc500f8cee 0x1ec21b5c4df09fe) (w 0x20ac7bb50118882 0x1f2c3e789f30efe 0x32360368c8ca027 0xb4280ac7210e11)) (q (w 0xc0c0fb50178cb6 0x305c3e482d0a033 0xaf416083010e8e 0x40761208432a037) (w 0x17f2740c0751d01 0x2c8c2d5501f9612 0x408629f8d048b57 0x406a811c6670c39))) (q (q (w 0xcbc15c501b84c6 0x86c45150258516 0x40a602287fca04f 0x3502815c7cb071d) (w 0x20ac0c181850fb6 0x1b823edc1450efe 0x8441b5502d8e36 0x2fd453f436b81ee)) (q (w 0x2fd607380f711ae 0x17fc2fe80351611 0x1ad435c83831613 0x40c617782d0a05f) (w 0xe041c383611435 0x1f6c3e78c749437 0xcec6465033891e 0x1c7c6bf8d60991b)))) (q (q (q (w 0x35fe3228eee9ac3 0xe4a777c2fb0e31 0x1f6c81980450f9e 0x1ec43ae82111aba) (w 0x110422184f908da 0x6123aec14509be 0x1141c947b19dee 0x40ce2268ace8fb7)) (q (w 0x1b6a81ac53f17d9 0x406a81bc263205e 0x2c22740c4db1d02 0x40e61318d6d182e) (w 0x40b23aec5b70eb9 0xacc807502d8a86 0x165423a503b85a2 0x3eec804503d8b0a))) (q (q (w 0x3f541b289b7095e 0x3fca7eac28f1bca 0x27c476c4ff387f2 0x402a4f8c3f5134e) (w 0x404c76c5009851e 0x1d4c7d6500b828a 0x29a47bb503f8fda 0x1efc3e288250efe)) (q (w 0x391e1478e46a083 0x17fa821c02318c1 0x128c81450458d6a 0x40a626f85170722) (w 0xa7a823cbd9001d 0xb0415e90498602 0x3e940f581d0a097 0x15d42b28a36a09b)))))) (q (q (q (q (q (w 0x102c7d181f2a09f 0x3ccc32650518486 0x34a621f8d289e67 0x414e10e84c10b91) (w 0x392e510842d1c95 0xeaa82ac4c708e9 0xa3c4de90578822 0x416e2638edca0b3)) (q (w 0x391a2edc4cd0bb5 0x8140c14e478d9a 0x8141f989aea0bb 0x418675e8274a0bf) (w 0x10da831c9df0dc1 0x114c56650659eda 0x10b4755445388ae 0xc9c2134a499492))) (q (q (w 0xf4412c4eab8442 0x13f2833c37506ee 0x27cc6b984ff2022 0x8c2c0501194ae) (w 0x35cc1bb84ff09fa 0xe3c3e58a5713e6 0xb422c0c35509be 0x3c5c12c5069865e)) (q (w 0x416636890589e2f 0x40aa801c5bb2005 0x16ec2db83f52022 0x3e52808c35509be) (w 0x8c47174f9587d6 0x16dc1fa85809c5f 0x40ae1968a4c8b03 0x1b0c1b2900f05a1)))) (q (q (q (w 0x41ae3688fc50756 0xf92836c01706f5 0x3dfc21a506f85b6 0x1602838c3470cae) (w 0x4fc82e4581a022 0x41762068436a023 0x2c4c7f0cfe1086d 0x2fc445450738456)) (q (w 0x143c07e89bf041e 0x51426f88f711ba 0x3f8421e420f8b7a 0x3f86478850f8472) (w 0x3f8447b9073041d 0x83e2de86db0d66 0x25e2181c3031499 0x1b3449450739602))) (q (q (w 0x2eec20650758db6 0x31ea7bdcf7b086e 0x87459b4e459c8a 0x41de10e8e2a966f) (w 0x404c52b8251167d 0x3f40a28ed90f96 0x114413b8bcaa0f3 0x61438a8778a0f7)) (q (w 0x2cfc12682a50f6a 0x41041fe83ff0722 0x5141aa90792026 0x9ca38ac0fd09be) (w 0x1d4c1bd50418e3e 0x41f62f984fea0f3 0x255283fc62b120d 0xfa421a50818d92))))) (q (q (q (q (w 0x1b542d89062a107 0x40b462f50638e3e 0x42168408b2ea05b 0x41fa816c71f2059) (w 0x40b2107c71f041e 0x358462f8a270b9a 0x24a4107891b18bf 0x421437085b120fe)) (q (w 0x1b3428a84f70bce 0x418c0bd871f165e 0x24c46058934841f 0x255a38ac71f0e2a) (w 0x1acc48d90411816 0x18bc38a82a10e3e 0x1c5684086cd0d66 0x182c21b81fb0e6d))) (q (q (w 0x404c76c839107d2 0x24a407e814506aa 0x83c38f90810d9a 0x248a39bcb2f20c6) (w 0x248e38f86e118be 0x241c4918a351235 0x5ec35c851509ee 0x418c10787150e6e)) (q (w 0x1132107c93b165e 0x17ec2fe80371cf2 0x1cde2f1864f0e2b 0x17fa491c2311f09) (w 0x256251ac5fb18e6 0x1543104c5f841e 0x35862de88b498e7 0x3e1648387371021)))) (q (q (q (w 0x2434816c63712ed 0x317c27b8f84a083 0x30866108d12a0c7 0x418c689cc4b120d) (w 0x18e4471506398be 0xd947015081919e 0x421e2de88f0a10b 0x22ec8318e2f9c5e)) (q (w 0x422651082bea0c7 0x25da831d06312a9 0x2542845c97b0c66 0xacc15c508d8b62) (w 0x1d1c131900d1442 0x18e44c3508f8bc6 0x1c9484649119222 0x38bc4835063a0c6))) (q (q (w 0x1c8c4ab4e2f9176 0x317c318862d1c5e 0x1aec5764e2fa0c6 0x193c5198c0b0abe) (w 0x418e1838bde95db 0x39f27ffcfff0c41 0x3dfc70150918abe 0x424e1af828f14e6)) (q (w 0x312a84ac6610e1d 0x18c415089551f0a 0x10347fd4f8589ee 0x40ae8158438a12f) (w 0x3f060a2813f1f81 0x21ec3f887811ee9 0x9c27bac6d714de 0x1b5c7ba88710aee))))))) (q (q (q (q (q (q (w 0x423c435427189be 0x3fe44d34577932a 0x3f445b486b967e 0x17cc53748b782f6) (w 0x415454149959446 0x39f421c8585081a 0x23c41a38e630472 0x1ff2541c90712a2)) (q (w 0x13dc54147db8fb6 0x16f47c2817b0a2a 0x1e4c4354a838b62 0x25ec28788fc9eeb) (w 0x16f47c28a831226 0x3f7436b49138b62 0x418c6458a4c9507 0x102c438843913e6))) (q (q (w 0x240c47486d70472 0x240e4878911121a 0x2446476850f125d 0x322e4bb8fa111f1) (w 0x60c0a1813904e1 0x3db436b887b0f02 0x240c4888fa703f6 0x137c28a88b71506)) (q (w 0x1a042d885bd1f0a 0x9c648986330c5a 0x3ddc07b81a5119d 0x5ec28a84f7121a) (w 0x35b47c48bf6916f 0x22dc06a80e701ee 0x1f443c089f3104a 0x21ec438886f10f2)))) (q (q (q (w 0x322a06ac1450dae 0x35448385771f86 0x244c340863304e2 0x317c2d885bd1f0a) (w 0x25ea06ac20f1c5e 0x9c631c820f8b62 0x22de13885b11219 0x3ec2107c633041d)) (q (w 0x240e0bd8a830b62 0x18b4099900112f1 0x16dc497897b1ee6 0x209427e847d0b62) (w 0x21c4437878113e6 0x137c36b8a6f10f6 0x9c448188b716b6 0x1c8c62f8e2f041e))) (q (q (w 0x317a45bc0d50e4a 0x3543928723041e 0x24347cd8fda841f 0x21ec438886f10f2) (w 0x2602481c6d70b62 0x424c488c9830c5a 0x240c48385771f86 0x38bc45b8271041e)) (q (w 0x354392872318be 0x83e5ac89aa81ab 0x302c34f86ed19d9 0x381c2fd82e31cf2) (w 0x251432785e30bfa 0x18e43188943128e 0x2652138c2a10c6e 0x35449d457781fa))))) (q (q (q (q (w 0x22de0998bfa81ab 0x1c44481c65705a1 0x1c3435d86ef199e 0x260658089589227) (w 0xb42541c6d11d59 0x18ac4614c5f9cae 0x25e2676c8c51917 0x254a717c9770c56)) (q (w 0xb8c2fe4e5797fa 0x1aec38a4e799c0e 0x1c56327871b1816 0x1f82175c2eb0399) (w 0x5740cf4ead9f8a 0x3e163a18fae9ee7 0x317a7c4c6ef202d 0x317e387865b1f8a))) (q (q (w 0x255c7cdc62f12a9 0x61a7edc9071f63 0x247224ff980c2 0x1c347c487109c8b) (w 0x405e14a90569f13 0x1c4282bc44d1469 0xd546b9508f8cb6 0x426618d8faea127)) (q (w 0xdca84dc5991f11 0x45405c509d849a 0x405e3689016a13f 0x38e071855909e9) (w 0xd541fa89fd06e9 0x428622f86208ab3 0x37aa75ac6cb1d69 0xd7c70f4deb8a62)))) (q (q (q (w 0x3c0e2968f029c3f 0x3cc2731c7211cc5 0x1b446674f31845a 0x316e3678c5a999f) (w 0x384253ac6d314e9 0x1c8c8384e11801a 0x417e09e905ea0e3 0x3e927d1c22b1f45)) (q (w 0x8ac8264fa58456 0x3a2e62c8e8aa09b 0x3dc26bdcd7b1cdd 0x8a46464e6f807e) (w 0x3c8e29a8f22991b 0x30f2708c4731c21 0x4245c04c3d8472 0x143e392850e9ee3))) (q (q (w 0x2aba05cc2290171 0x2f6469850a38d92 0x429e38e8950a14b 0x231a854c5b10782) (w 0x1c741e050ab8c5e 0x42be4ef8a2ea15b 0x228c2eb848d1d4d 0x16341168711185a)) (q (w 0x23c41fa88d71f16 0x16c44a8871d0b7a 0x11f422c458d81aa 0xdac4df827d04f6) (w 0x1de42db89a90726 0x8446ae89b90946 0xfd426f81450b1a 0x395a2c6c0d51252)))))) (q (q (q (q (q (w 0x30b627b90a30e2a 0x3e6c36490212119 0x30b44ab858d1176 0x1c2a2c6c9072152) (w 0x1bbc4814c2d85d2 0x24a2481c70d0e22 0x5ec28a84f71ca2 0x395e38e90749ca3)) (q (w 0x42bc4974e519ca2 0x394672b8e510b62 0x246c0a285b10b01 0x1b822c0c0d50dea) (w 0x395e2d889df214e 0x1d722c0ce510b02 0xdac6ae89bf0946 0x1acc53f88d70422))) (q (q (w 0x1c7436d903712a6 0x1bd40a285b112a2 0xfd415084df09ee 0x189c4ab436b81aa) (w 0x395a3aecaaf12aa 0x16342c08e5106d6 0x1c2c72c843c86d7 0x163626488a28b03)) (q (w 0x26fe14786d11ac9 0x29fe35986bf0755 0x3cf26aec6bb0e1d 0x382c7ea8d65895e) (w 0x309c5984e519db6 0x2b7c7a84c279f8a 0x178c1318a6b2036 0xdae1b5895895bf)))) (q (q (q (w 0x7ca72bc2110305 0x93c1bb4e59835a 0x13044fd8eaa9d4f 0x1c40cc49fb8442) (w 0x219643288ba9d57 0x175a79ec22d0bad 0x40448d4f518992 0x406406c501b91ae)) (q (w 0x315e1238c56a033 0x3ec0a287db1a81 0x22ea3edc14909be 0x36225adc36b16b6) (w 0x2e2c00750218e36 0x423438e8e4c9717 0x393445d4b5b96b6 0x1c745ad836b17ea))) (q (q (w 0xc6c3da436ba11a 0xdac4ac4b5b8642 0x295c3f18fac86d7 0x3ebc57d87cb1352) (w 0x1d0c1fa83550f46 0x3936408890697eb 0x23a47d6c63711f1 0x24343188978a0eb)) (q (w 0x243431c897aa147 0x42a6726836aa14f 0x42c647e863911d1 0xf4c5378b4906f5) (w 0x1b5c43d87530202 0x1ad436183a4a167 0x21c44f98aec8d6b 0x42343908aed8dae))))) (q (q (q (q (w 0x42a61b584df2152 0xc3c22888b70fc1 0x1b4414a8bdf0c42 0x16ec3ed48b78bc6) (w 0x1e043e881451eee 0x209443889f310f6 0x344a7bbc6d710de 0x2552854c36b2152)) (q (w 0x42de1b590b58c52 0x2482508ca1112f1 0x157c48950b98b62 0x27cc36884df09fa) (w 0x42ee1b586d710e2 0x22ec38886571e11 0x42ec08080fd1f16 0x42a414787210b86))) (q (q (w 0x3f4a784d08d1236 0x195c7e84fd3845a 0x8cc7c5871105de 0x404081901b0f46) (w 0x386c0a488bb01ce 0xfd42bb8afb132a 0x42a415084df1252 0x423439085c30c0a)) (q (w 0x3c2436b887b0fa2 0x254c48d836b01aa 0x16f44754577a10e 0x254c2bb90b6932b) (w 0x3c261778bf48aef 0x16c485bc5bd11ed 0xdac26f8aeca177 0x15de84687210aee)))) (q (q (q (w 0x254a576cc8305a1 0x416c3514c83a16a 0xcc433b8e011d92 0x3a145768e01859e) (w 0x137c28a8ea31d93 0xdac854908d0e42 0x286c1658e009d47 0x14546418ea301ce)) (q (w 0x1c842bb90a906d6 0x1aec6054e01a11a 0x38041318ea39b46 0x42a42bb908d0e42) (w 0x21f643e89108aef 0x1ff2488c6bb0e19 0xfd43ed4e018b76 0x238a3edcd410946))) (q (q (w 0xdaa82dc8df0c66 0x26f285ec5771d2e 0x22dc4de50bf861e 0x15dc1b585e3201a) (w 0x3b3245bd0a9217a 0x255a162c2c5078e 0x18b44aa49bd8aee 0x22dc4dec9bd1d9b)) (q (w 0x3b344ab48b786d6 0x13f42db90029d9b 0x170c26f86f514de 0x1b5c43889f3211a) (w 0x35485e85e32166 0x3c247e8500386d6 0x2fd47e98d609e13 0x245c7db8e1b0b32)))))))))) (q (q (q (q (q (q (w 0x42342f382a109be 0x181406a88b70dae 0x42f485485e3201a 0x3c407e80e706d6) (w 0x3c2248bd0030206 0x406c7c588f103ba 0x24a41aa8e1b029a 0x179c15084df122e)) (q (w 0x21ec3e8908d0b86 0x42a480686050dae 0x42f42f188b72166 0x40c07880e701aa) (w 0x3b3448d836b2006 0x29aa2bbc36b0aee 0x42f42bb836b1e7e 0x37d449448b7a152))) (q (q (w 0x137c3ed491781ce 0x21bc41289170c0a 0x35436b887b0fa2 0x22dc85490bd0aee) (w 0x42a474088bb06d6 0xdac4de8577217a 0x25345e1895081ab 0x2034481436b92b2)) (q (w 0x23dc45488dd0b3e 0x1f6e7a284228aef 0xdaa406c71d1785 0x16c41b5c9510e3a) (w 0x2fe245bc6c901aa 0x48c2888fd10d8a 0x245e7568d2d0896 0x25624dec4c90ba5)))) (q (q (q (w 0x1c7c58048b7916e 0x4442768a4e97eb 0x3a0630f89649beb 0x144a1d4c3a90305) (w 0x3c262258b730066 0x3f4e21c83331499 0x1d4c4fa82ad06f5 0x283a156c6d710f6)) (q (w 0xf1c6668faf07f2 0x240c19a8438a007 0x1afc7cb8d7ca153 0x1b5436887e1074a) (w 0x3ab432b870e9f2f 0x42f631c8964a167 0x24f43a190030559 0x23741e982aca007))) (q (q (w 0x43062c8859f1282 0xe941f482af084d 0x9c4368870d0d7e 0x35403290032182) (w 0x1fb40a181390266 0x1b5c43d87810312 0x195c32d8c20855f 0x24347568d3b2007)) (q (w 0x354157890911d2 0x109a157c133027e 0x1d0c1e38f45199a 0x1fb43b48f83055a) (w 0xab636b887b0ea6 0x312a7c1c639128d 0x50c09c8065055a 0x1b5c43d87810312))))) (q (q (q (q (w 0x426421342ad855e 0x42667a282af8846 0x22dc2d882ad120d 0x1e040c189291236) (w 0xab645b86d710f6 0x16647c4863712c1 0x84475688d90596 0x3e264af893d11e6)) (q (w 0x2d72860c577214d 0x1af435f83a72006 0x1b4469d89110e1a 0x86c10890c10b22) (w 0x42f2138cf8904e2 0x30325aec95f0e42 0xd0c00780c10d76 0x1cd409181ed2166))) (q (q (w 0x2e3c04481d703a6 0x2374756859f1f2e 0x1b4436a88f71152 0x317c128898283db) (w 0xe9c1a986bf06ee 0x75c091800f0532 0x3ab416588af0112 0x18e44c1cb8f0da2)) (q (w 0x42c4840887b0ea6 0x8440f685910e42 0x3e0a7c4c1fb0436 0x9c45ae8f890ed2) (w 0x4fc06a86d70b62 0x9c645b8133055a 0x1c3c1728c0d0181 0x2741d386bf0d86)))) (q (q (q (w 0x75c091800f0532 0x2344060cb8f0112 0x8442c88ead1142 0x246449088eb0436) (w 0x4cc09f8271123a 0xab40fd80d50b62 0x3544a642718da2 0x2286808893a8ed3)) (q (w 0x2fe416886571895 0x34ec38686bf0dde 0x380428b48d18b22 0x2542475c6af06b2) (w 0x1da445088f111a2 0x1b5c43d87810b62 0xa6400748a1916e 0x75c35f8123074e))) (q (q (w 0x2f4c4a9808918be 0x1d4c5c789830c6a 0xb2c2c886d100ce 0x1c8446b88f11d5a) (w 0x7ec43d821103da 0x48c0eb41ed80ce 0x2f4c00788d1810a 0x23c40b681670b22)) (q (w 0x8440f6895111ae 0x22843b4893b2022 0x61415681fb0b62 0x1b5c43d878104e2) (w 0x3ab20f6c91b116e 0x3062c886d10182 0x6b40f48ea90185 0x48c02e81cf04e3)))))) (q (q (q (q (w 0x4cc6968185010a 0x23a444f88cf0182 0x404410d82110b22 0x7b44848905121a) (w 0x1b5c43d87810b62 0xab40fd88b701aa 0x28c0fb40c19252 0x293414a8a7e83db)) (q (w 0x3eb2156c4390e1a 0x10141688d3b0cb6 0x4fc156840b0812 0xab639285910266) (w 0x102639285911fa5 0x10244a9865b1efd 0xddc1288d3b1ce6 0xab40c2806511d6))) (q (q (w 0x246c7ac87250c0a 0x21ec3a98781120e 0xab636b886f104a 0x4fc47480671139) (w 0x8e412481890306 0x1da484682ad03f6 0x22dc36b887b0f02 0xc0c21e413f8182)) (q (w 0x3f040c142ad886e 0x164439282ad03f6 0x30409f892b125e 0x35436b887b0f02) (w 0x30645d85b1116e 0x4fe72380571065 0xae475e82e904e9 0x10266ff82ba8607)))) (q (q (w 0x3542d8836b12f9 0x2f6a450c9290da2 0x1afc30e8833202e 0xa3c368870d1222) (w 0x23ae8568958916f 0x241614786d11c91 0x18724c1c6d11225 0xc47294a4d99be)) (w 0x48c72781d70e1e 0x5aec591045a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(18,128450877253388956818538501),(35,125730867955240634914242567),(45,59847953106111429574983815),(67,8412530502476195242009),(70,1121523314164293729),(75,515044718053547161499015979150),(91,79172421296209),(92,8117283551094550700165),(93,1396146123605008409),(96,626467481986069718775355588628),(105,12544200348019135275027),(106,16979255381),(108,58035154740059337426911374),(112,100067639189659),(113,117661972979867),(116,1823973793681547270),(121,1139543212245655709),(150,954862087519273109),(151,4381525415373278522137955332702352),(152,130857387475110),(159,75264155684703895750516887),(164,1396163717401862163),(166,11437373174605322534943),(210,626472621581217246158529994904),(215,4259781443474712086255924619149459),(216,1126020867819806867),(217,9224227823600260079763),(237,1022575346901097381969671741463),(238,725163659088871452),(243,1121517267924459668),(246,7637807818416556523665),(256,711654512695975969),(261,4612122903329062166566),(263,9445872508951535820977),(298,11363649248705133256724),(299,11363649242107861958661),(312,4563938349694791472537718855139464),(313,9445872512250003497128),(340,1531277205727518788),(341,12987070831176427241489),(342,1153060607593291936),(343,122113314206227216940310560),(345,1040433780048076967),(346,1265547233580154912),(354,6247229765579793089887425762836486),(356,220455974060076),(373,8744535901645330137236),(380,1396146124410445839),(383,128452426897000134244352014),(385,8744783610621226983590),(399,2271852729299684337512623165022254),(415,1139534413736370321),(424,8855301951524280041616),(437,9335174032852232437844),(458,4612194975767178092576),(464,104465886920854),(468,1589788262325731348),(473,15237452002731642806327),(475,1270082716897075218),(476,130870721258093759498174490),(477,213856219611140),(480,17181909175),(481,1108009767241474203),(498,37479061866046405432672284),(499,37478951172067865758367772),(516,72544367648379426760327304),(518,106115691282591),(521,869295345208918175),(527,26296534901074886576562205),(541,77380144655275139924230303),(553,31133160660864922755940356),(556,3763541157889266212870),(563,126457663250575),(566,224306412503116),(579,129661279064764051601522700),(583,224851335888900),(590,8412688192243149996164),(604,1837530776884428881),(610,4132476041012858945552),(620,131956429430928),(621,1031423831812808851),(626,15385134050510213890067),(627,14351972260597132320786),(647,1139534413736255647),(655,12544222866021097381908),(657,118761685827734),(660,11363464594523139842073),(670,136905708183705),(681,968378385771675798),(684,2398346975800010866708),(699,348491185451040395036883634372847402713104),(704,633901773896658352167013851296),(710,123709085573136),(723,1026939476591943827),(724,1108010317332922518),(725,3579060205249884110852),(727,13503521126143398363185),(732,945823066051900363057360371743),(749,77380144799410672119685280),(752,222108194734179),(754,9224480048822248685746),(768,63144577348983256523580516646682796082),(774,124826092380720636409298983),(783,139104932864213),(785,4464566959640202780692),(818,77380550699847784177467564),(824,141303956250688),(845,77682782100701645718757512),(856,1878068121400131634),(858,124807321936022),(876,136905372737751),(878,1139547611097399511),(888,9076816018191502762162),(894,1711436585126035516),(900,9445872513900143747292),(905,124836496353389807105884210),(906,1139547611097506004),(907,1396176911071494166),(923,9445872508951670333652),(924,9187519003380944634008),(925,216055242866692),(926,1294433),(927,15385147558010427047996),(928,124824616366432827151122451),(929,222652312633348),(930,3318039),(931,125906632220841),(932,3481969),(933,68727597662268),(934,12282404997),(935,213858904293420),(936,9076653868811292082326),(937,3547445),(938,810733700538114069),(939,216057927548972),(940,1475820599486753849348),(941,3318025),(942,1139547611433058405),(944,3318029),(947,3547409),(948,16980279383),(949,126035017979635242799349786),(951,3350805),(952,3186967),(954,51509329277412593564895366843241381892),(955,140754468831411),(958,3449113),(959,3514649),(960,3547417),(961,3219739),(964,7870515798429769397531877688434732),(965,3514653),(966,3547421),(968,3318049),(970,3219749),(971,3252517),(972,1319609671501783044),(973,3350821),(974,3186983),(976,3252519),(977,30829305680793252013326340),(979,11363577184513824161817),(980,3547433),(981,213861052039244),(982,216060075294796),(983,217707194990636),(984,6937351691901245574964989965533191),(985,222105241501740),(986,224854020571180),(987,222657145061452),(992,2531609),(993,125906363785389),(995,125350030385157),(996,1139536614974136484),(998,1400688211173105726),(1000,3547447),(1001,14647120165776485146642),(1002,14757800630218742456338),(1003,15052948535398095282194),(1004,19345063877848428137775132),(1005,14906410399176231059488),(1008,1040435979809554582),(1014,3547457),(1015,216060880781411),(1016,3689691126247949647876),(1017,3219781),(1018,3252549),(1019,3763586205431351590988),(1020,824242854582960260),(1021,9076838533990616129671),(1022,3763487110841554223108),(1023,218259904036963),(1024,224307217989731),(1025,9187518997883251785825),(1026,3252585),(1027,3318109),(1028,9445872508950864920789),(1029,1134992872366907445),(1030,1139547611433017557),(1032,15301812265),(1033,762589200042650530362150666244),(1034,762589200042650530363560067078),(1035,1040455772025577638),(1037,9076883578782177681577),(1038,3136194219649335025689),(1040,11400650838089163833364),(1042,3383639),(1044,3449175),(1045,3514711),(1047,29017651170518961356374044),(1048,9445872508951536042180),(1049,1040455772025577641),(1051,192970331111500),(1052,140754468700371),(1053,210022761488506),(1055,99517413433477),(1057,9445872497405791477908),(1058,9445872500154570547348),(1060,1396163716932083743),(1061,1031423831812767891),(1062,544971293200973856),(1063,544971293066526751),(1064,3416421),(1065,544971292596756509),(1071,11437373174605322559519),(1073,201764276387884),(1074,85772108210197),(1075,824258248953725061),(1076,1860053722890649650),(1077,6247705145133938837241673724141572),(1078,15301812337),(1081,3121529),(1082,2629913),(1086,131956832239737),(1087,7785350250756039655556),(1089,176480005619772),(1090,9445818456959310561487),(1094,3137845),(1095,4612230989720118878237),(1104,9335092955964311789622),(1115,5192923328738778594481934259445910),(1125,9297843613625530097688),(1128,8117526747124300128389),(1141,139103321907320),(1153,1153060609002799278),(1154,8523413693229625057414),(1160,140754468757724),(1161,77380587615855579202551991),(1163,4685803661480307788131024271302813),(1169,1153027619761152153),(1216,17181761656),(1217,9445872508951670259895),(1225,11806208974138932191261),(1226,98966650413108),(1227,1107989974220185750),(1228,959372835650085017),(1229,99517144998021),(1230,6383316631413488566420),(1231,1531291499445788740),(1232,1878069770868924493),(1233,108313439240333),(1234,11363577188362718978073),(1235,11363577188362450542617),(1236,3383607),(1237,132504104681649),(1238,18740379584583234373206036),(1239,25691961310803128658108438),(1240,3416445),(1241,37783433305410893599178784),(1242,51509613221243524374061317447175159812),(1243,130857387319462),(1244,10330568524683647590420),(1245,1720443784716410942),(1246,8302025743848468381841),(1247,594281042661817849754416308374),(1248,1396183508611162134),(1249,74959046136860937992806449),(1250,959353042293014660),(1251,1396149973036736534),(1252,11437373172956055117855),(1253,864796143829500051),(1254,12544348967910376710169),(1255,99516071190662),(1256,4612100385331260874784),(1257,3383679),(1258,87421443301508),(1259,1157562001754161216),(1260,8302007698110253547656),(1261,7969862721992052097160),(1262,119307280253024),(1263,119305065463832),(1264,3137657),(1265,8302025742199402438809),(1266,6715326459403781218327),(1267,1540340484101824594),(1268,65287639638491247896166430),(1269,119307280056404),(1270,3121461),(1271,119307280056406),(1272,26297272815877679992971289),(1273,3416405),(1274,544971293066657824),(1275,1153054008711315615),(1276,3514721),(1277,4169401060404111065105),(1278,1391648023146627120),(1279,3449173),(1280,29319845709414273399390228),(1281,210015110414398),(1282,8523364128893101547655),(1283,3137857),(1284,3407993),(1285,2531449),(1286,2793593),(1287,544971293200875552),(1288,1035953273654157408),(1289,4501500985682430394400),(1290,869283249036443676),(1291,2629943),(1292,1531332181376016466),(1293,99517480640660),(1294,16577372308),(1295,25993012034457986477899780),(1296,106115355779241),(1297,544965795038658580),(1298,1441187618577842208),(1299,1153054008711389344),(1300,1387138925356941332),(1301,117108257234996),(1302,84122639433780),(1303,16711876791),(1304,9150274193224595308596),(1305,1153060609002873052),(1306,76473007717332334281031812),(1307,3320765255823988736044),(1308,140754200305879),(1309,140751984853078),(1310,1121520016770474167),(1311,12147990675),(1312,14295670931),(1313,117110136283270),(1314,3088693),(1315,990910129817165977),(1316,9482495749231448629383),(1317,59848580340445931772117127),(1318,74357793383910847592906918),(1319,9335025395928627650708),(1320,121510330744989),(1321,12282405012),(1322,105015844151461),(1323,3416373),(1324,1153060609002799309),(1325,1153060609002676381),(1326,1535760461839237140),(1327,119307280253014),(1328,1071983718196240553),(1329,824254950418931862),(1330,10330424401798990340103),(1331,869294245496037512),(1332,3514709),(1333,1040457421158785193),(1334,1153060608667197597),(1335,544983389372448788),(1336,68010047053911997807755400),(1337,100617462063273),(1338,968382783818088607),(1339,1139534415481462938),(1340,9445872500154570506445),(1341,136905708413121),(1342,1531270607113969684),(1343,1130507972356915350),(1344,9445818464105330647209),(1345,1071983717189468310),(1346,118207768879236),(1347,703187724824897537175839735820),(1348,968374537145335958),(1349,100615582834820),(1350,1085473624411127944),(1351,1153027619291373721),(1352,9445687834968802443280),(1353,2398346975799809458208),(1354,37783433305389451108917273),(1355,563017031751532604),(1356,1391681012522254396),(1357,1441187618913443872),(1358,19647258425753689154420768),(1359,2398346975800010735636),(1360,1711436584387518493),(1361,169882935853116),(1362,208915598639164),(1363,208915598770236),(1364,3121463),(1365,37782326356633689086378022),(1366,1396151622304153638),(1367,139104933036273),(1368,869299193499607185),(1369,707149264137011332),(1370,86321931657350),(1371,3121473),(1372,4612068860133533540381),(1373,7969714102104837128325),(1374,127005875298344),(1375,2398324455052759318560),(1376,1400688211777126460),(1377,37783433282875301464260644),(1378,83023128215684),(1379,711652310518341665),(1380,33854018585810625662386222),(1381,16711999704),(1382,3320765255821304053764),(1383,9298240002969432588484),(1384,9298240007366002417800),(1385,139104932913264),(1386,76171182104325592368906373),(1387,1387141674270367780),(1388,3689754181594427990020),(1389,100617461989524),(1390,1139531116677685405),(1391,9335092958719265644713),(1392,927853684095951003),(1393,1445673074249875476),(1394,1396149973036736550),(1395,7010478906672111820942),(1396,1396146124611698710),(1397,1753185),(1398,1153060607593136300),(1399,1400667318371532822),(1400,99516339503236),(1401,99517144998022),(1402,100617327853740),(1403,100617461932165),(1404,208915598770268),(1405,1396151622304178214),(1406,9335160511064878760114),(1407,12544222866021097578525),(1408,17181909223),(1409,1153054008711504032),(1410,19647332235247982129479712),(1411,19647332235247982129446932),(1412,1031448573710205077),(1413,140754200223957),(1414,972894631594008597),(1415,37783433354935644885319712),(1416,4612194981814492127285),(1417,1153027619291390109),(1418,1261090910939324424),(1419,139103053717710),(1420,3121493),(1421,567044848352607465658708041748),(1422,1531291499445788692),(1423,114860497212360430753120276),(1424,2140029502323630850052),(1425,218254266122244),(1426,4612100396326377136148),(1427,140750441799847),(1428,13909259409475521249300),(1429,136903762026582),(1430,1153027619224346784),(1431,139104933036096),(1432,55314776489014043176312982),(1433,72845455265533976401526924),(1434,131956697178221),(1435,10330613552982870114321),(1436,117658348167254),(1437,14362591329),(1438,116562259910788),(1439,11363577185613537116185),(1440,9076816018191838306482),(1441,12282134580),(1442,4612100396326712680473),(1443,127004800630824),(1444,125909248548901),(1445,277332120254906584634660798468),(1446,12148162581),(1447,14020088513049064480837),(1448,562996686222671901),(1449,125356876406952),(1450,1531305793096949828),(1451,12282405028),(1452,1153060609002873019),(1453,1842034374364053553),(1454,626470203840308021485813080197),(1455,114860497212369227316109332),(1456,15200680126069894455316),(1457,4612172457770383466516),(1458,14020606485282543321180),(1459,136903762026593),(1460,217709342736460),(1461,16107995177),(1462,108311694352518),(1463,106114684551231),(1464,117112149426308),(1465,1031448573777313925),(1466,1540278906014556182),(1467,16711868629),(1468,136904701567189),(1469,10330415389651463372805),(1470,869299193499607197),(1471,117661570228391),(1472,8117288055794293702803),(1473,62870636653085369849487502),(1474,1873533183275270176),(1475,8449599696438547423365),(1476,9224480046622218576019),(1477,519988619565604329510346473604),(1478,959367336615452819),(1480,136904701550745),(1481,29319845686888028522807328),(1482,136905708200089),(1483,62870046267194771252543621),(1484,8117553768722198667412),(1485,11437274089915827929119),(1486,33854018585804027250196524),(1487,1108004270019092630),(1488,14020088513050473570349),(1489,11806208974137992675345),(1490,1400652473018236948),(1491,19647332212727234408218646),(1492,1031448573240713380),(1493,4612068869480255070237),(1494,972895731307806868),(1495,11806479192864883712025),(1496,68725181423645),(1497,37783433282889047305846804),(1498,113260906135695),(1499,69823731201487537983512728),(1500,7822122132367738052740),(1501,1153060604975915181),(1502,4612068869480053448724),(1503,4612068869479717904404),(1504,12544348966810663952413),(1505,1153058410315129045),(1506,136905708413153),(1507,136905372786913),(1508,105565935476894),(1509,1121523316177813670),(1510,963857191877664901),(1511,136904298913985),(1512,118209782145156),(1513,79167588868105),(1514,1062975421308764229),(1515,1787959290313760772),(1516,1107994922022486151),(1517,131957435981998),(1518,4095641104608263618604),(1519,1071983720276615343),(1520,972869339471618183),(1521,9445818456959042052256),(1522,9445746396066468855965),(1523,1387199398966370324),(1524,1107986125593821207),(1525,972865490711134341),(1526,136905372737752),(1527,99516809453721),(1528,140750441668753),(1529,1396146124343336982),(1530,139104932913345),(1531,1153060607593193620),(1532,1040432131183337631),(1533,544983389372465174),(1534,15435866153),(1535,9224227823600260079773),(1536,74357239936546592785703062),(1537,1108009217821417622),(1538,12147826821),(1539,8117409653534122811540),(1540,15436029993),(1541,1153060609606951141),(1542,1108012517093875847),(1543,9335065917328211574932),(1544,968391031027835033),(1545,1535796200598241372),(1546,37783433354950489835978820),(1547,15235195044),(1548,124806717800596),(1549,9445872500154570481824),(1550,1040457422433992870),(1551,140750441676863),(1552,131956697530489),(1553,1040432131183132807),(1554,136350046027863),(1555,55314702647994002919571601),(1556,1031423832416747653),(1557,1108016912255041711),(1558,1153060609606394021),(1559,9445818464106471612592),(1560,9335183005420965167254),(1561,1040435979809628310),(1562,139104060407931),(1563,8855301943827497287845),(1564,6494006103054195196039),(1565,4612077878328240087065),(1566,1085491218207809695),(1567,954848893111279751),(1568,9335065929974743187604),(1569,1108016365720871110),(1570,869295344537821334),(1571,544971292261220383),(1572,138548934615101),(1573,16107118633),(1574,1153054008711422112),(1575,7896021713497137275014),(1576,1121500773102297238),(1577,210022760923198),(1578,12148162693),(1579,633901773084934039686385827993),(1580,3136320334185749331972),(1581,1040449724711485590),(1582,2398346975800010866710),(1583,626473226191728011716364329117),(1584,15384967400829514850324),(1585,10330320812410021150725),(1586,968373436358566035),(1587,25993897505195122300600324),(1588,93694038664124370534998037),(1589,12544276913065118244884),(1590,123622995615113317506555912),(1591,9445872513900143394990),(1592,1711436585126035547),(1593,9076838540037124710535),(1594,1396149973036507155),(1595,9076766464300138512543),(1596,968380035039142047),(1597,74357461319984127709347974),(1598,10330559504839942021139),(1599,1396161518378606614),(1600,227806659189820762165157765140),(1601,15436906617),(1602,1026918033095172228),(1603,8117540287063797440669),(1604,1720545485649223727),(1605,1026904284836732952),(1606,6383334645262242160775),(1607,1040450275608019076),(1608,12987016787981436035104),(1609,7932964725840985636894),(1610,1396146124611641369),(1611,12987070831176964505632),(1612,1711436585461653564),(1613,1711436584052072507),(1614,229256563884124),(1615,118208171532420),(1616,210014908588079),(1617,114859759342597481028755488),(1618,10330559509787811454981),(1619,841829755485587614731245502468),(1620,544953148775759880),(1621,9445872497403442266260),(1622,990910129817288852),(1623,1441220604597854240),(1624,108312969494662),(1625,11806479192865621934111),(1626,1441187618108071968),(1627,93693780387184392930508809),(1628,8117535783463230546077),(1629,74356870862035935812698271),(1630,114852565098902885035974693),(1631,1441187618040832017),(1632,210014103388219),(1633,72845418376549429549342860),(1634,8892371093253319286929),(1635,33853944789827131569438764),(1636,32946549363266367393218604),(1637,8117490718327281189009),(1638,1819489987478298665),(1639,1085494518957400239),(1640,72845455265533977341075596),(1641,117110136520861),(1642,7895918079571503816727),(1643,972895731106373764),(1644,1724914395572043808),(1645,1531274456948449348),(1646,19647332235236435579551764),(1647,131957436063918),(1648,1139540462862188716),(1649,27179884620),(1650,117110270763165),(1651,9445818439365110784145),(1652,130307430326404),(1653,26575904844),(1654,1035953268821663768),(1655,33853944789819434383802372),(1656,56494461720635688689786308427396980797),(1657,792726454291169289),(1658,11437445232199360462895),(1659,51509674068472335329081600336944316420),(1660,7674638256168252850309),(1661,11806208974138261053457),(1662,12544240884268098854917),(1663,14020088513050138124341),(1664,123709890928846),(1665,136905372664001),(1666,1139547611433017560),(1667,1139547610023387289),(1668,9335065929974743072916),(1669,188574432346174),(1670,114856402354971225879183420),(1671,1085493418036592804),(1672,1031448573777092741),(1673,16107503737),(1674,131404995559591),(1675,1139543209829392544),(1676,972864940955279495),(1677,972865490711117959),(1678,1031432078955454612),(1679,1139548160047939757),(1680,1085493419445756077),(1681,1121527164602957921),(1682,129757876101284),(1683,129757876101316),(1684,127008961830981),(1685,824246153117843588),(1686,100615985488004),(1687,9076770979996407218326),(1688,9187519006128649724039),(1689,1121527164602982497),(1690,53198824209243672341971077),(1691,1013430876867567764),(1692,1035925232349929606),(1693,1153060608667295957),(1694,68727597809726),(1695,186923084324884),(1696,12617964804669589348377),(1697,544986138151632964),(1698,3088695),(1699,2547833),(1700,14093857468346309992470),(1701,544969643463712790),(1702,9224493560170953719986),(1703,1387141674270367764),(1704,1396151622304178198),(1705,990910679573217413),(1706,7969754636151019479173),(1707,12986944727638283100185),(1708,108314043252870),(1709,10330613566177009647636),(1710,139104060465372),(1711,12544222866020157857817),(1712,86871619854360),(1713,1535760461839351828),(1714,131406002446487),(1715,3375225),(1716,11806353092076122857501),(1717,11806353092075787296797),(1718,125906229469332),(1719,3539065),(1720,7711671372397801627798),(1721,11363577191111095369757),(1722,2302073),(1723,8523368657784919343254),(1724,7969862721992052097172),(1725,1153060607123431581),(1726,1139548160517644445),(1727,37783101318059662709833774),(1728,9445746394416597434513),(1729,136903627808918),(1730,36875853429412795251048468),(1731,1121520016703504534),(1732,140754200355032),(1733,16711876819),(1734,19647332235249081641074710),(1735,136904298922177),(1736,136904298733721),(1737,15385134050509878386741),(1738,8302007727800557535380),(1739,1950087779065298964),(1740,1108004270019068039),(1741,972895730904801415),(1742,17181909207),(1743,136903627808903),(1744,9076766458802244731033),(1745,1139543212245663908),(1746,1139543212782297220),(1747,716156463525970052),(1748,9076766473647597731975),(1749,1139528917520195737),(1750,869291496649785503),(1751,11363757329598631878676),(1752,1396146124410314774),(1753,138003206561927),(1754,9445746396616224940185),(1755,9335065932173967630489),(1756,11806208975238779346969),(1757,544953148775776264),(1758,1441187618913247257),(1759,11806208974138932191257),(1760,9445818463005819019433),(1761,968373436022988947),(1762,990910679572709523),(1763,127008962543780),(1764,1139548159779504321),(1765,1441187618913443888),(1766,9445746394416664813721),(1767,11437373174605322559513),(1768,15680241429891399680048),(1769,76473745600622576568541353),(1770,72845344589573134576918664),(1771,129757741613093),(1772,9445818463005751771311),(1773,74357424381469331744735366),(1774,1108005919353659542),(1775,1040432130579267720),(1776,1139543212245655772),(1777,9335065929974743187652),(1778,1040432131183288470),(1779,972885831676248197),(1780,136903493345433),(1781,118211795673241),(1782,1387207095547764756),(1783,139105000063069),(1784,1837521980522930254),(1785,98967322140813),(1786,1139529467276009619),(1787,8449626718586067517589),(1788,11806479192865823432736),(1789,136903627563161),(1790,9445818456958303469725),(1791,131957436039345),(1793,1040435979809603750),(1794,3320765255824324354092),(1795,8707894651362471149736),(1796,1139547611097506012),(1797,1040457421293019305),(1798,1842018980395655174),(1799,15385147560759206117436),(1800,7637672709877778292871),(1801,792726454290980997),(1802,614085967227608350223638904980),(1803,779215655408902277),(1804,15385147558008279416877),(1805,13909236889828251312135),(1806,14462751817976295047214),(1807,1031424932129742981),(1808,815244452427899013),(1809,544953148775776276),(1810,869295345141883030),(1811,11806208975238779363357),(1812,72846082459332233862955144),(1813,10330361346455935025169),(1814,9335065917328211648672),(1815,1035953273653952553),(1816,131957435777167),(1817,27204004159657838140555282),(1818,549495783079452719),(1819,1400686561704026167),(1820,136905708282071),(1821,567044848352715553701045698645),(1822,136904298897601),(1823,1711436585125814331),(1824,869291496649777305),(1825,10330307299411780313096),(1826,609138741169542762573115752581),(1829,77682560577619534850367654),(1830,15302197369),(1831,72544293960510360868069524),(1832,8892371100950370640041),(1833,1130524467044843668),(1834,544968543817842724),(1835,10330469431197724491796),(1836,8080529676185585819798),(1837,4612122914324513988628),(1838,7969754636150751002757),(1839,9445818463007295275182),(1840,121510263562405),(1841,1139543211977056432),(1842,9445818456959041609873),(1843,1139534415213011092),(1844,125357547167876),(1845,8302007727800892760212),(1846,1139543210634780829),(1847,3689691127350883926025),(1848,15436415097),(1849,83572547723273),(1850,633901773527669423096294776980),(1851,15237573608719084118071),(1852,8707894651362471190696),(1853,139104932995287),(1854,633900261816956550506475683992),(1855,1396149423549374502),(1856,9335174029560744116308),(1857,10330568524683177787400),(1858,1153060609002799277),(1859,824251651548455047),(1860,539799287967762446625228865678),(1861,6896328780477671077391603794493444),(1862,1396163716931960851),(1863,15385147574503101579341),(1864,15717068780757343856017412),(1865,7969961813278951940243),(1866,8301994206003068993669),(1867,16107995257),(1868,1139534415213011140),(1869,1801487135586017298),(1870,14020088513049064382509),(1871,6288235297788053268561628361850898),(1872,8301750990182512992398),(1873,1153060609002872996),(1874,391854952915779628),(1875,11363433067675876753413),(1876,123709689569425),(1877,65287897906426778783719557),(1878,1040432130780553366),(1879,210469454010749894714980565017),(1880,419242000169142919526458906160229339176966),(1881,30224768984008543076139012),(1882,139104932864215),(1883,118761685704851),(1884,77380587570810235804811420),(1885,11363649242107862130708),(1886,96768366002309),(1887,7822239241351682293785),(1888,7822122094977765023765),(1889,954848886466486293),(1890,77379554481079565961142425),(1891,8744747577974843482260),(1892,633901773564576424795402059945),(1893,7969961827022176043140),(1894,16108011641),(1895,6287856498715276697081468565250101),(1896,1040455773166313607),(1897,19647258425752038611853334),(1898,7969948315126936633497),(1899,124807321968794),(1900,11437373172956055117849),(1901,1071983720276615337),(1902,117661570228361),(1903,130857387212871),(1904,1108016365720846471),(1905,972865490711109768),(1906,968380035039019167),(1907,693292366493805267709329571857),(1908,1860055373164896318),(1909,10330316306611169271816),(1910,10330559516384411435016),(1911,1720442132025958439),(1912,7969952794534355206277),(1913,77379554481080115716956305),(1914,116561924366485),(1915,103374594950219900188172295),(1916,7969961814378463568008),(1917,60151143895302906341220487),(1918,3320778766620186165252),(1919,13909236883231651323929),(1920,9187491977934352736390),(1921,1139534415213011077),(1922,1441187618107940889),(1923,8302007711304795758728),(1924,8449626720235536687237),(1925,7969952812676565639318),(1926,1842007985816510510),(1927,815244452427931781),(1928,4612122914324849532953),(1929,9076622340864583655447),(1930,11806353092076257017881),(1931,30225285519868054475153412),(1932,1711436585126027349),(1933,968378385771577497),(1934,16577372324),(1935,1441249191900143648),(1936,279801652587471656092023791662),(1937,1040455223410417817),(1938,11363649245956354228265),(1939,1531339877957410836),(1940,37783101291024319976538160),(1941,17531453733450004876681220),(1942,1387177408666705956),(1943,1396149973305188390),(1944,8302003224201131188381),(1945,33853944789819433645621292),(1946,210014103412795),(1947,56494056015493838975226503056536420356),(1948,143617668984422448746939432964),(1949,1842020078028251140),(1950,9445746396615687790749),(1951,887275652884635668),(1952,96718677692073663508422681),(1953,30829748429675369062522886),(1954,222105711403052),(1955,15385147574503235821645),(1956,1139540463197888669),(1957,1396207697866973206),(1958,8117454689530262225029),(1959,1072075721353374567144484126761),(1960,9445746396615620690065),(1961,63475357754257671850197139),(1962,102770058298488782395449373),(1963,564555066070044689668406050948),(1964,10330568516986596392967),(1965,96718529974004235548991509),(1966,1012738319093439253095324467204),(1967,14020088513049668362285),(1968,563016480049553468),(1969,563016479982395452),(1970,100617461932185),(1971,123709890871453),(1972,7822243745500931227794),(1973,10330361342607443001351),(1974,869283245211238428),(1975,1720442135247331383),(1976,8117288055794293743763),(1977,7969817686545936883848),(1978,7870337527507329603326250598998020),(1979,299612320805202874212440006681),(1980,945879886229626639420125274134),(1981,77380587521253595392770207),(1982,9076838540037124972679),(1983,106115691372716),(1984,9076667379610442629270),(1986,19647295310230786880356356),(1987,1783494178157273166),(1989,139103052759068),(1990,1783461190794838047),(1991,869283249036984348),(1992,1085491218207924384),(1993,855784545857036423),(1994,1819489987813892140),(1996,123626574292487310632460309),(1997,15435964457),(1998,1085493419445690537),(1999,1085493417432424617),(2000,9335065917328345866399),(2001,7121298989300491460763),(2002,66498041377793905100300436),(2003,1153027619761234080),(2004,14020088505352482988085),(2005,1387176309222187044),(2007,1819489987679658030),(2008,16108011561),(2009,114859316620739711664037924),(2010,5756032705080064180249),(2011,810733705034899477),(2012,10330320810210796642311),(2013,132503634845865),(2014,66497340266405617623793809),(2015,1013398437381013534),(2017,125906363785385),(2018,105015642783903),(2019,9445746381770603176093),(2020,99516339626118),(2021,6678405983748827086872),(2022,1040432130579153043),(2023,1040432131384615062),(2024,66497340320449363042345108),(2025,77380587498735597859897489),(2026,8892371092701952942230),(2027,10847144917140509089798),(2028,1040435979809603753),(2029,16108011688),(2030,113944468614983832758853652),(2031,6235720160275651002503),(2032,1153045212618367006),(2033,9335065917327406260377),(2034,1842018978516606982),(2035,1720442135448633391),(2036,761192459464155270),(2037,11363685274753373192237),(2038,1000371018179327175831755169845),(2039,14905532228038575005740),(2040,9335137992517053178016),(2041,14094753691269427855407),(2042,8892344059558377021597),(2043,8412526042313049579686),(2044,10330361346455935041543),(2045,9445818439365111005344),(2046,8302007711304795758740),(2047,9076879075184429351078),(2048,1080990916444233878),(2050,136905372737719),(2051,7822243731756700311687),(2052,9187518997881305768086),(2053,247614305129878419112022188052),(2054,1139536614974136489),(2055,9076883578784056729766),(2056,10330568530181138620436),(2057,93997672215712058747043860),(2058,9335178533710396661980),(2060,58035154753570136309022862),(2061,98966516178965),(2062,869299193499590801),(2063,8449626715836214706308),(2064,1139547611097522392),(2065,1108012517094113391),(2066,1040427732532756625),(2067,79169199546393),(2068,56830784619348350871457587738250985476),(2069,77380587498735597859971232),(2070,1026943868463743017),(2071,1112515016270454948),(2072,12483657775),(2073,76171182104325592301797508),(2074,136905372737689),(2075,9445854487954815623337),(2076,125908309942441),(2077,74357830277398993468489897),(2078,139103322218702),(2079,71946493673769882459112421467768373254),(2080,1026943871618064480),(2081,126033652911562739270451205),(2082,135805055565988),(2083,9076694401208206639236),(2084,1035927981732978822),(2085,8486322021958314688646),(2086,66498041283212815233114260),(2087,37782363340203724858834988),(2088,68009198620786994177089686),(2089,12987016787981905371153),(2090,1085491219885859020),(2091,626466879220458553219195666564),(2092,594281042772498319145079922838),(2093,1080989265364459548),(2094,1153027619022962847),(2095,3136239256746529644569),(2096,68915413338628502156787877),(2097,1040457420286337199),(2098,9445602264927420268572),(2099,6247705145133200958469876819853316),(2100,837766849014079633),(2101,72846303851796762539057302),(2102,11363464594521126412293),(2103,37479061866046405432614940),(2104,9335137999112310808745),(2105,1153058408837726304),(2106,1026913084621398046),(2107,10330613552982870097937),(2108,1950091627557322772),(2109,1121523316176773159),(2110,12544240880419606929428),(2111,11275133029),(2112,1080956280015626268),(2113,140750441807935),(2114,1040435980078080166),(2115,1294423),(2116,869296994006646920),(2117,1080989269927862368),(2118,1835095),(2119,1153060608197492909),(2120,633900261816929527805710106717),(2121,11363577191111229612061),(2122,76473782543651419736080556),(2123,77380144655276789392998559),(2124,122113314206227216336257056),(2125,9445872502354197463197),(2126,11363464594523139973161),(2127,8117288054694513614981),(2128,9076838540037728813191),(2129,1035951070872805472),(2130,75264709109552351511199879),(2131,1080987067146510432),(2132,77380587593326033643225248),(2133,1080947480365178904),(2135,1121496920583045144),(2138,15436030053),(2139,123155906297943),(2140,123157382619188),(2141,15033679959),(2142,1080980466922324009),(2143,72544367761002404471300265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693017,get4 s2693017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ac5c7c6c91019 0x35445088eb126e 0x23ae17482b89143 0x1afc2158f7f0e16) (w 0x3e9c1478de50742 0x391e2d8895e9c03 0x16c446e4e4981aa 0x3e264898f838b3e)) (q (w 0x108a7cbc6d107a6 0x3c4e1088e571e26 0x1d4c1ba83531f12 0x3e5c43d87ed0f02) (w 0xa3c36890b90dae 0x3e5e2d889409f13 0x33ca7c4ce491f12 0x33ce2148189062a))) (q (q (w 0x4cc0c1841b0e31 0x199c5ed830f14fe 0x2444371861d1066 0xa3c3688f830e1a) (w 0x21bc4e9887b0f02 0x106e36b8e4907a6 0x244441989e7116d 0x87c46e88f70b3e)) (q (w 0x1abc1258f1319e6 0x106c1ba837b06a6 0x1fb41478e490da2 0x404443788250ea6) (w 0x106e36b887b0f02 0x42e245bc3211e89 0x106e7cb8f890836 0x18724f3cbe719e5)))) (q (q (q (w 0x1aec3718a7f1076 0x1b4483586570e1e 0x86c05c88a89077 0x4cc69681830246) (w 0x274c7c188dd1076 0x23dc1478e4910de 0x21ec3c090110b62 0x37b4789483b8dae)) (q (w 0x1d4c41d8be787a6 0x1b5c43d87ed0f02 0x20ee85c86d1051e 0x33ce2f1826516e5) (w 0x106c36a883b0e69 0x106e7cb80c11142 0x3fc441dc6ed08e9 0x37b61168a5b0e1a))) (q (q (w 0x244a724c8d90b32 0x1b447248f138b22 0x16442cc88d89c93 0x10547248bda9f07) (w 0x29fc30e8833061e 0x1b4438689110dde 0x26fa724cf83051e 0x9d4174870f0d76)) (q (w 0x2d7421383150576 0x1b441d5905907d2 0x10227c4c22d051e 0xddc419824b095e) (w 0xa3c1a986c3136e 0x41647c4905a8813 0x1742048f83129a 0x1a142bf84869f13))))) (q (q (q (q (w 0x16dc00c80130d12 0x201c3a187191d4a 0xddc84c831b0d52 0xaec7c4824b11fa) (w 0xeac1f48427062a 0xf1c72487210812 0x50c02e89e707a2 0x60c0c481330272)) (q (w 0x21e42e180d50dea 0x2f9c808886f13a6 0x21ec3a987ed0f02 0x4e6368828f0dae) (w 0x244441980571209 0x3547c185151c92 0x121e368828f17ce 0x1c3c06586bb1499))) (q (q (w 0x1b4415d82e905ce 0x3a5a065c33b051e 0x3034482433ba0b2 0x102636886c30812) (w 0x1b5c43d87530676 0x6ac834433b8a2a 0x21401981d30576 0x22940078e170172)) (q (w 0x126c06140b991b2 0x6d40f486611d52 0x6d637783c50e1e 0xcbc0508d350575) (w 0x226c70b81b505a2 0xa3c0078cf316ba 0x377a0dac16702da 0x59c0078fc504ba)))) (q (q (q (w 0x6d405c41d382da 0x59c0b68f83051e 0x4cc0c2805d03a6 0x1e045f380d50676) (w 0x1024368828f0fda 0x145436b887b0ea6 0x6d685f8eda8173 0x23f40da863311f1)) (q (w 0x1b5c43d87812022 0x5dc02780c28677 0x198406e81c9091a 0x338437783c51c9e) (w 0xa3c1d580cb05a2 0xcbc7ab404f8da2 0xeac5e6804f0596 0x3b6a027c6d1051e))) (q (q (w 0x1740278e0b1aca 0xcec1d58133030a 0x102405c88cd113a 0x7ec10d84870e42) (w 0x3e0c80885150272 0x1d4c3f6878117ce 0x1b4414786d710f6 0x244a027c91b01aa)) (q (w 0x250a05cc6d10e42 0x251c82c80cb8c66 0x24f42c880b90812 0x1b5c43d875301aa) (w 0x33cc06541398a2a 0x4e40b68167001e 0x24f42c880b9128e 0x16f447740b981aa)))))) (q (q (q (q (q (w 0x13c48c80b90197 0x13e20d80c11142 0x2e6042822d04e1 0x4e61e483d70f65) (w 0x9c621188b70851 0x1e040c181331c01 0x3e9c0fd86d710f6 0x61219dc725065f)) (q (w 0x1d4c02e840917d2 0x392c43d82bf0f02 0x1b4419786d70e46 0xcec28a90b9051e) (w 0x13e45080c1009e 0x426413882c31f5d 0x13e02789288183 0x22ea138c35706e9))) (q (q (w 0x3b7c77f404f809e 0x274c6a486d70cce 0x5144d48f4b028a 0xfd419dcd67065f) (w 0xebc7a144099232 0x353c17b8ef705b6 0x209476c83911d06 0x21bc3e887810ea6)) (q (w 0xd5451186d710f6 0x288c65b841b828a 0x3a0c48d814506aa 0x1b5c43d87d10f02) (w 0x2e02243c04f0c0a 0x2e3c49e457f8222 0xb5421448a19292 0xdaa45bc3d106f6)))) (q (q (q (w 0x121c06a89590d92 0x244e02781451ab6 0x244c3bc89a91aa1 0x3e5a027c04f028a) (w 0x354243804f1142 0x22863928980809f 0x2284489c5b112f9 0x13e243804f17ea)) (q (w 0x2474364880d2171 0x354243804f124a 0xf441908558809f 0x13e02788ba890f) (w 0x398a406c28b1205 0x187433a84751f76 0x1acc35d86ef0dda 0x246625586249143))) (q (q (w 0x23c411685911ce9 0x2284386491d91ae 0x179c48e880d901a 0x16442de80f501ce) (w 0x241402b89be9143 0x11d24c0c5e31c16 0x111c310861d095e 0x1bbc37685110566)) (q (w 0x26fe2f186b30d7a 0x26024c1c9831261 0x24a446b88f1045a 0x3cc46b491d923a) (w 0x1644450891d1306 0x13c07a80e70a2a 0x20e452748a18b7a 0x145448ec5470b3e))))) (q (q (q (q (w 0x3d407388a111ba 0x16444df48a1809e 0x3d484088e49307 0x23fc1168e7493cf) (w 0x245a526c5911842 0x23fc84d822d0596 0x279c5268d13126e 0x245e2de859101ce)) (q (w 0x378483a85911bd9 0x26dc5fc49e78b22 0x23fc48182950cee 0x245c46b89e7126e) (w 0x164402780f50b7a 0x279e2238474922f 0x25f2526cd1312b1 0x2c547564b5da14e))) (q (q (w 0x15dc16580670436 0x23dc3c08b5d1206 0x1b5c2cf85bd10f6 0x25f448688dd1282) (w 0x3d44508917125e 0x8b473e4577809e 0x23647c185bd11e6 0x35428a857712be)) (q (w 0x15de2d8804f01ea 0x3a5a450c0f511ad 0x228411685151302 0x243602b83a09143) (w 0x1cd449488a1210d 0x29344ac804f0aee 0x228439089509143 0x151c52745778aee)))) (q (q (q (w 0x15de2d885769143 0x245e7d385bd1ed9 0x1c3473a865b1305 0x24bc2cf8f490486) (w 0x2606689891711a6 0x26024c1c2430559 0x15dc02780f501ce 0x24bc2cf880c9303)) (q (w 0x2042406c91711a6 0x233c46e8f831bc2 0x3efc7f848cf81aa 0x1af452785bd0a8e) (w 0x167c736870d1076 0x203420c8515119e 0x39c07a85771302 0x247446b480d809e))) (q (q (w 0x39c28a880d0b86 0x2362406c04f01ea 0x14544068e47034a 0x15dc02780f501aa) (w 0x268c7bf8fd2834b 0x151a406c1d71d8e 0x1444527880d0486 0x167c536870d0d7a)) (q (w 0x69449b896711ca 0x3d407380d50a2a 0x31120d2c577009e 0x429c14790b7209a) (w 0x257c49788dd0b3e 0x13c07a80e701aa 0x15dc0d287230e4a 0x15de0d4800e834b))))))) (q (q (q (q (q (q (w 0x246c4ac85b10349 0x20360a18ff8834b 0x21ec3e88d511275 0x20ee4ac81450dae) (w 0x69441d84091249 0x3e0c392902a8813 0x2374450895e9077 0x61c2d881fb1076)) (q (w 0x1e8c70d803d09ba 0x1e0406a85150542 0xfa41aa81450722 0x21ec3e88ed907fe) (w 0x170c39290649077 0xfa441d85b1214e 0x21ec3e88ed91092 0x3e407a80e70dae))) (q (q (w 0x1c944c1483b81d6 0x259c472859f1226 0x102430280d51076 0x20ee02780f5034a) (w 0xfa421b85b11ed9 0x21ec3e88ed91092 0x13c07a81a50dae 0x696204883b0e46)) (q (w 0x151c67482431e99 0x1c3435e85110a1a 0x23942cf8a6d1466 0x20ec39181a512ce) (w 0x39c06a851501ea 0x13e48d8409009e 0x1b2436a80d506d5 0x14e44a8404f809e)))) (q (q (q (w 0x13e2d8804e834b 0x10a421183ef1999 0x10260a289e486d7 0xa1241dc04f1175) (w 0x3d6c1b98c890546 0x1db43cf810707a6 0x1d4c3f683bb0e76 0xfd41aa886f13a6)) (q (w 0x1b5c43d87d115f6 0xeec3b681068547 0x1e7e1148fbc820f 0x22861ff827915c9) (w 0x227e1928327113d 0x421a467c1571f99 0x4004689491782ba 0x245e4ac883b122e))) (q (q (w 0x32a156c7250559 0x2f241a8491d9b6e 0x24961e98d4e86a3 0x23b24c0c09d0185) (w 0x344a492c8cd124a 0x24944ec898380de 0x21ec3a9800f0b7a 0x276461249e58dae)) (q (w 0xc942ac49d980de 0x23941e989d9122a 0x27944c68937001e 0x39c086811d0232) (w 0x3bc15149d98a76 0x2334476803901fe 0x3544f285bd001e 0x23fa07fc17b0c0a))))) (q (q (q (q (w 0x3c47289c3083e 0x8cc11f80ff126e 0x66c0ce84ed1bce 0x245c4ec8c411a12) (w 0x67a07fc83b0a76 0x212447742a39306 0xa8c1238233124e 0x1b5c43d87d1001e)) (q (w 0x43407f853b122e 0x1752151c83b023a 0x36dc4a4441f8e4a 0x20ec29d85910546) (w 0x2db40cc42a381fe 0x14ec62084ed1a12 0x91c11980ca9093 0x66460688489307))) (q (q (w 0x14ec62086c10d6e 0x20ec07f82a31306 0x16f449240ff9236 0xa8e36b887b0ea6) (w 0x23fc1aa83d31da5 0x56c151893711ca 0x43408e8119001e 0x186a151c13301ce)) (q (w 0x122423a88498956 0x209428b84510ba6 0x1b5c4ac492590de 0x14540bc8233124a) (w 0x1adc68481330b22 0x13ac27686c109ba 0x20ec29d82a31882 0x249402b8c72924b)))) (q (q (q (w 0xa8c62086b70d82 0x3fc41d853b122e 0x56c15680ca8547 0x43408e818b001e) (w 0x9dc48c418b8b22 0x12241aa839108ea 0x11446db85d3124e 0x21bc3e888250a2e)) (q (w 0xab6119813310f6 0x1b5c4a487251089 0x164428a8179055a 0x1b0426e86b71a12) (w 0x14ec62084eb09da 0x5e40ad891c82f3 0x164448b82a30316 0x246c07f883b0a76))) (q (q (w 0x16442ea40ff92a2 0x3c4a0bcc7210a76 0x3fc0c5c6d10e42 0xab61238d168547) (w 0x8cc28bc5bd11d9 0xf4c54d484582f2 0x1f441aa814d119a 0x21ec42289830fda)) (q (w 0x8cc0fd86d70546 0x20ec07f8179047e 0x27240c58936829b 0xf4c21187e31352) (w 0x252447f88e507f6 0x8cc12381fb029a 0x20ec07f8179047e 0x62e7bf87e0829b)))))) (q (q (q (q (q (w 0x1c443778657212d 0x5344a842a38e1a 0x5e41198994829b 0x3fc0a689211076) (w 0x5362278de281ff 0x1da441d8b9101fd 0x5e631f8bd481ff 0x3a227c9fd1e49)) (q (w 0x19e41894845821a 0x245e1a384348cf3 0xa8e2cf822b0545 0x105a48cc25b06fd) (w 0x228a20bc2cb059a 0x196423a491d966e 0x20c437689e69243 0x1bb438448318e12))) (q (q (w 0x349c33a850313ce 0x140e810864f1a66 0x40347dd8dd905a1 0x249632786bb0dde) (w 0x217249bc0f51a9d 0x354c0a6485d8f42 0x2494418414d8b22 0x260e29d8db4924b)) (q (w 0x7dc0fa80dd0375 0xa5c22f86248377 0x1afc1bf49958cf6 0x4a24e1c70d04c6) (w 0x2e9476c412981ae 0x28d4237844c9393 0xb2c19b809693b3 0x15c62b885c893cb)))) (q (q (q (w 0x25a4fec317084d 0xfe44fe40978146 0xcde19b82d093fb 0x294a51ac639120d) (w 0x12f42b84a4f823e 0x167c7278d7c8ae3 0x2a6e0328c6294db 0x279258ac06516f5)) (q (w 0x34435849e58142 0x211608e884496bb 0x17ea5b6c7231b81 0x3aca246c48d0912) (w 0x22dc1bd83590286 0xf4c07a83750306 0x21ec3a987810fda 0x41b40c44b818dae))) (q (q (w 0x1e041e980f51702 0x2e0636b887b0ea6 0x2e4684484052109 0x4e25d2c2370bad) (w 0x5b41d540e981d2 0x2f9e1e98e2697ab 0x2e025f4cf791dfd 0x249480a4b818422)) (q (w 0x3b344a887210b22 0x270e39289c2924b 0x320c73885b11249 0xb161ab82c4924b) (w 0x1872558c3451561 0x24925bfc61b16fe 0xcba07fc5b101fe 0x30340cc432f87ea))))) (q (q (q (q (w 0x2f5614c8bd497f3 0x3b22610c2cf1205 0x249428a87210b22 0x31167268e97211a) (w 0x26e64dc832f0ef1 0xe12631c0cd020d 0x344a2fcc70f0bf2 0x311484685911bc2)) (q (w 0x279c14890a098e7 0x1adc27684eb001e 0x33cc2f18c411a12 0xaea620c53b023e) (w 0xb4460689b7060e 0xd8c1b0800f0566 0x26fc2fc42bb8d72 0x98c2c88cf30576))) (q (q (w 0x3fc535900d211a 0x249462285e318e6 0x3f0c4dc89288577 0x39c09288d70422) (w 0x310445d893b0576 0x164463980ff1386 0x3fe4928c45211a 0xaee1e982191609)) (q (w 0x17e64aa907f12a5 0x2496195874f0f71 0x24564c2862b1229 0x25624dccbfd120d) (w 0x88444d49bf81fe 0x1c46d349c38432 0x346442281a10336 0x2e3c2fc4bfd845e)))) (q (q (q (w 0x17e607f8959211a 0x2e3e274852d0a41 0x1492503ca070e31 0x19d46214c4189e2) (w 0x140e38d85029887 0x2742622c0fd0305 0x31ce1ed82190ae6 0x33fa65bc2791e71)) (q (w 0x159c0834ce98c7e 0x41e5918b691f0e 0x174a679c5830ba5 0x12140404d099ae2) (w 0x10ee396843a8103 0x19d428e8bd908c9 0x121630e8621074e 0x3e465b8bd70721))) (q (q (w 0xa6a68cc35501d6 0x34d630e861b00b2 0x15e41ba89ed0dfd 0x2f0237fc3df0202) (w 0x25325e0c1011ac6 0x16143864d6381fe 0x18cc4b84d658dda 0x35c606a894e9acf)) (q (w 0x11b409a813b091d 0x213e102884e9b6b 0x370610d82051139 0x35926ecce9712b1) (w 0x18c44844de18e4a 0x187c4ac4de392c6 0x242415690bc9bdb 0x9a47bf84369213)))))))) (q (q (q (q (q (q (q (w 0x187c4df4e0196ae 0x385e5108434937f 0x25ca4dfc9bf1299 0x335a70dc96d0c6e) (w 0x253c274852d1e06 0x5ac7c049bf937e 0x29ce1af8a731ed2 0x29ca4dfc9bf1299)) (q (w 0x10140dc4a738da6 0x13c40b583a501ca 0x26320dcc6d306ce 0x21f44c289890c4e) (w 0x1c44202c65b20e2 0x3ad436985250b9a 0x1c2a43ec7251f4e 0x3e0443e86bd080a))) (q (q (w 0x1c9475a86d31bca 0x1b14600870c880b 0x3e9c36984050d7e 0xe6470b44058e4a) (w 0xf14510439986ca 0xe7447543c5886a 0x1c2c1e28f7f0856 0x3e847e381b71f4e)) (q (w 0x6de39283991bc2 0x3c12e8e1305d9 0x196c18143998e0a 0x3dfc1ce83990e22) (w 0x6dc3778a21086a 0x3f1c0dc81730e4a 0x10146f08fa10e4a 0x3af403c82be836f)))) (q (q (q (w 0x29cc09681b68373 0x26fc27b87251f8e 0x6de6b889be825b 0x1c9451c412d825a) (w 0x39340dbc1b712b2 0x1cdc7384399825a 0xe641cec7251a26 0x26fc0db812d09ee)) (q (w 0x6de0338eea825b 0x4b4683890912cd 0x18e415689708733 0x4b4683890b12e6) (w 0xf166db812c855b 0xf141cc80d513dd 0x91c39285c31f4e 0x14ec1e24399825a))) (q (q (w 0xab21ccc12d0732 0x91c3928fa701aa 0x380462b42ad825a 0x4b412387251f4e) (w 0x1da4156895c878b 0x4ba156c3990b22 0xf14156853502ca 0x16442cc8fa7067e)) (q (w 0x1c9409682470732 0x14843608624825b 0x1b04290412f8d9e 0x11d2156c5ff208a) (w 0xe74726433f8952 0xe646c889588733 0x91c39285d50b22 0x14d460d43998a6a))))) (q (q (q (q (w 0x359423a82470e4a 0x3b54156439d8e4a 0x11bc2c085d50b22 0x91c2ec84a917c6) (w 0xefc3928535073a 0x10dc72e80331442 0x58c1cc800f087a 0x1764254852302b2)) (q (w 0x14d41ce82470e4a 0xe660998db0855b 0x14020bac00902e9 0x1e0407d81890032) (w 0xe7641e89f3108e 0x35e21e2c3df126d 0x253c4f7840582be 0x39746d38d788857))) (q (q (w 0x20046c945819fbe 0x18cc36b88711f32 0x24a4312c6e50c5a 0x406c7fa905112ae) (w 0x23c47f1895b06da 0x30f474b470589be 0x554382891b09b6 0x1d1c159470591e2)) (q (w 0x30f47878e971d9a 0x255a385c07514ce 0x246c80d8ff50c4a 0x65c0ae89290e16) (w 0x137c382800f00ea 0x256c2c089eb13be 0x39c7f18fdf0856 0x22ec4a888f10466)))) (q (q (q (w 0xa3c7878a8a8857 0x3a1c00745819f9e 0x320c26d82631c3e 0x540c144db8b02) (w 0xf2c7524581830e 0x924064462587b2 0x154e20585528e0b 0x1c2e16682cf069d)) (q (w 0x11d44f3858f0a15 0x1d1e1ee909c8a17 0x1da61368c1916e5 0x13f401d801918b1) (w 0x21f60c181890a02 0x23ae18c831b0989 0x2fca484c1251a6d 0x242e50786d71a8a))) (q (q (w 0x61c1ad803d1641 0x242c1c783930b02 0x21ec3e88c750f02 0x87c50745818dae) (w 0x24de4f08c889217 0x261635c86c50a41 0x26fe49680d51255 0xa543f0830f1505)) (q (w 0xf5421049e18596 0x29ce12184369473 0x10ea600c21b1745 0xb4568443b8472) (w 0x1aa4674860295a3 0xf541bd83750496 0x27261aa89c89837 0xa3c15e8e871fd1)))))) (q (q (q (q (q (w 0x3fc4af4c57919e 0xf5472a4cd781aa 0x341e3278d2499d3 0x1702417c483105d) (w 0x40c3ba45c1906e 0x13f23bac35501e2 0x330241bc0f109c6 0x158c6384d1387fa)) (q (w 0x327664e887098e3 0x21c44f989b116bd 0x34de2b58b5f8dae 0x17526a2c5930a25) (w 0x160c2ea448b8916 0x36c610d8e2a9af3 0x15f2484c5931211 0x3f407a8db78b6e))) (q (q (w 0x5c46134de1900e 0x1b2c29985209c03 0x14d40af85229c27 0x389e2b286fa9c2f) (w 0x38ae1aa83d51b19 0x391e07680fb0e85 0x188430d830d0cf9 0x10dc52a843c861b)) (q (w 0x393e3548a969c93 0x38426a2c53b1a89 0x134c7794e118466 0x1abc5d94e558e5a) (w 0xde641083790d52 0x3eca410c2211745 0x2f025d1ca571362 0x116c6214bb387be)))) (q (q (q (w 0xb8c1748e5e9783 0x1b3453d4e5d8596 0x39b632885fa9cbf 0x3e02582c3d51609) (w 0x12bc2914af595ea 0x1b3c22d85209ceb 0x163e2c785da9d0f 0x176e16f82d913e9)) (q (w 0x3f62759c5e3102d 0x3b26147908906ca 0x37606b80dd0399 0x3b4e07a83df06f5) (w 0x32da2abc5570379 0x128c22c4ed5879e 0x3b6e1138f708947 0x306a76fc9ab0e5d))) (q (q (w 0x21ec43887531362 0x3bce016904a9dd7 0x351277bc58b0a19 0x44c2864d458232) (w 0x12043f84f0f89da 0x71c28080d300c2 0x29a40c18a9b0312 0x120607b877f0f16)) (q (w 0xd5410880f5160d 0x41c25287188fe3 0x7c077804313a6 0x2c1c6c6857b0fc6) (w 0x2a4c4e88423160a 0xfd43f886e506aa 0xb45b8410787b6 0x351468d81a10a1a))))) (q (q (q (q (w 0x3c523f8c23f0b26 0x5642934a9b862e 0x2dc62238d948a4f 0x2b26cac3f51e51) (w 0x2f6c54140ad8622 0x323a789c51d13c2 0xce413a4c9f993e 0x1b4c0b88c029e4b)) (q (w 0x77e0ef85c09807 0x17f42ff849315a1 0x38c1e14ad184ca 0x32de1ad8cb681c7) (w 0x3ce61fe83ff0fb1 0x3fda63bc6cd18ed 0x8ac4fb4f498596 0x1b1c2ad86f29e97))) (q (q (w 0x35c29243c38786 0x323c06f86c68ab7 0x13a42ad850d0aaa 0x2f0206fc5e30d9e) (w 0x194469345558d9e 0x37e00580de8ab7 0x2f060b886d30a55 0x1482056c4b30159)) (q (w 0x3d5e36784e90a62 0x62279cc3f51e71 0x6e03180b30036 0x3d6e27d85ef15f1) (w 0x2b62107c723041d 0xe6c2954f698042 0x27047b746c58d8a 0x3db605184749383)))) (q (q (q (w 0xaf2700c2291c01 0x38ca792c2bf1e4a 0x28da2a7c54f019e 0x11846bb4e339a26) (w 0xd9c0b583a69aef 0x4645384f718da6 0x3de6367852494e3 0x2b166cf8ac51b05)) (q (w 0x32b26c1cbd716d1 0x2b140f34d9f8896 0x2b16274852f1aa6 0x38527c1c30f0cf9) (w 0x12542264f878462 0x45c45d4f898062 0x1eda7cbc91b11ae 0x1bec2dd8f450906))) (q (q (w 0x222c2db87190df2 0x1b943df875313a6 0xa3c7108ada9f43 0x5c5114adb84c2) (w 0x408a5bdcb7b01f2 0x3d446d4e2184ee 0x379248fc91f117e 0x4ec5914fa782e2)) (q (w 0xfb43a74135826a 0x13cc37843ed87ee 0x2f7c18783aa87ef 0x294a279c6d1052a) (w 0x5ac23240db81b6 0x294c06b8c328de3 0x1b4406d86c7077e 0x2c2206dc35f0bc6))))))) (q (q (q (q (q (q (w 0xb4413483850226 0x36c1af85e3052a 0xd7c06b83a697bf 0xe127d6c6d117be) (w 0x1bc42794fb384d2 0x12bc7d68fb305a2 0x36c5ef88170c3a 0xd7c2f186d1001a)) (q (w 0x9b45848c2881b7 0xa645ec88168de3 0x3c1af85e30da2 0xd7c2f186f101b6) (w 0x279c73684748de3 0xeac1df86c709d6 0xd7c30c846500ae 0x178c6678d2105a2))) (q (q (w 0xeae33a86d10de2 0xa641dfc26d001d 0x2f7e5b9800e97b3 0x18845ecc29917b2) (w 0x1bc42f180db0756 0x9b45ef43ab8da2 0x2f6430e4bdf801e 0x1b4437880db0bc6)) (q (w 0x15c2798bda97b3 0x178c5ef8299102e 0x2f6437880db06be 0x3df21d5cbd90756) (w 0xe12279c6d108c2 0x1bc600780351962 0x17fa40bcc9d0dad 0x36c1af86f1077e)))) (q (q (q (w 0x36e2f183ab09e6 0x3a821d5c4ef15f9 0x11cc33e43bf835a 0x1b445ea44ef8de6) (w 0x2bf60b98c228de3 0x2f5645e80d5117d 0x235a5ecc9e70bf5 0x2d464a6895b16a2)) (q (w 0x238c4b884df1765 0x25ca5efc965131e 0x349a64ec96701aa 0x1bca24dc49b092a) (w 0x1892736cbdb059e 0x3d1c44a84211fce 0x20b4413882b0fda 0x1534564482b8dca))) (q (q (w 0x1c6417a8685094a 0x274c43d87ed0842 0x1b9467f848310de 0x21c44d883d5154a) (w 0x22561b28a54905b 0x108c38082f31991 0x1c066518c9b0852 0x3602651c5bd11e5)) (q (w 0x1c947bd4cc98492 0xc140dd4d818472 0x390a0ddc70b069e 0x3984683430581ea) (w 0xe4a1a7c64f1a4e 0x1f440a28eff0c16 0x3f5c1c8470b90f6 0x24dc4314e43871e))))) (q (q (q (q (w 0xb6437c48638b5e 0x3dca730c3d90842 0x13fa750c2330a7e 0x220c2104a5d94ba) (w 0xe4a210c3f507b6 0x137c0a2888395de 0x206170808095df 0x427a170c6cb1729)) (q (w 0x8dc0f64b958476 0x3dce1188fde83db 0x154a3b4c1270ed1 0x13c4293455382e2) (w 0x32ee3698cba8a4f 0x240a538c53b14e1 0x1c8c1514f7b8e46 0x309e1148c268547))) (q (q (w 0x27da7bec7231465 0x1c8c8544fad8e5a 0xd601a8f4c9f67 0xc7a242c6d10909) (w 0x136c48d431f91d6 0x6147378bfa89b7 0x13f423e887b0f02 0x137c36b887113e6)) (q (w 0x3cfc77548eb94de 0x3bae36b80fd1cdf 0x375a737ce6f0dad 0x13e47d48ba30c7e) (w 0x13e61ea89b1087e 0x11126ebc9a303ad 0x3da427e4f3f8046 0x33c466d44fb89f6)))) (q (q (q (w 0x11a42b28f631e32 0x21c44d889f309be 0xc0469a4cf18dae 0x3cf2180c6a10c3a) (w 0x1c2c7bb4f3d8b0e 0x1aa4747470b87ea 0x3da61ec85809ec7 0x1e2239fc73f10e1)) (q (w 0x19bc3d58bdd0c4a 0x1b5c43889b11fde 0x3d8c22946258f6e 0x1f4407d80ed0722) (w 0x21ec4388fdd0c16 0x137c36b8cf117f6 0xf6467d4453828a 0x33c42f78cda8f13))) (q (q (w 0x26c44f985651e32 0x3d1266dc6d710e2 0x26c44168cff0c96 0x3d6a7b1c6e510e2) (w 0x27cc27d89b113e6 0x3f942218a6e9eb7 0x286a79dc1431e76 0x12d240dc6d11036)) (q (w 0x28645354f77898e 0x2ec4438891b13e6 0x3a5c36a8a4d0dae 0xe1250cc5791d9a) (w 0xd5448d82631f92 0x3a5c36a8a4d06a6 0x3eee2db87b69f53 0x3ea67d486b10bc2)))))) (q (q (q (q (q (w 0x24a23fbc7f70d61 0x293428a89051f52 0x181474b85e30bce 0x1b5450c88d71d9a) (w 0x16ec37288711e8e 0x137c06a895b0dae 0x29ac131901e920b 0x5b482c4a198bc6)) (q (w 0x1fdc1a983551252 0x16dc4788a191236 0x16ec48280090b7a 0x1b9436b88711e8e) (w 0x3b344ad85e70c0a 0x35427b8a4d1d2e 0x3942482c4df0daa 0x394648289290a2a))) (q (q (w 0x1ac42f085bb1f75 0x1b9436b88711e8e 0x256a2f0c60509be 0x179c2f08fa981aa) (w 0x286448d8e5106aa 0x23a22f0c00909ee 0x7c00a8efb0562 0xbec2138b2303f6)) (q (w 0x218c0988b6905de 0x3dbc7308667173a 0xe2401c860507ea 0x16dc3fb835b0dca) (w 0x137c37285bb1e8e 0x1ea43f685bd0c0a 0x21bc4e988711362 0x21ec3e883f50292)))) (q (q (q (w 0x2414340893b0dae 0x3eb2728c0d512b6 0x24144788efb8472 0x16f42f38e511f77) (w 0x16f47dd4e518bc2 0xac406c88e89f7b 0x109c00f801503f6 0xd6c5b488631646)) (q (w 0x3dbc7308aad0b6e 0x3a347de893b07ea 0x9dc02a8051052e 0x181448286811ca2) (w 0x1ea43e887ed0072 0x21c47a389b110f6 0x21bc4e985bb0dca 0x256c2de83890dae))) (q (q (w 0xac200ac0d50bc2 0x8c00c8ccd0716 0x3a2c49d87b717f6 0xd744838fbb08b2) (w 0x13f42b287f706b6 0x18142de801514de 0x21ec3d485e70072 0x1b944388f4713e6)) (q (w 0x17844ad86d70b76 0x246a00ac4df01aa 0x366494805181b6 0x24a4478840b0de1) (w 0xd4c737893b0b7a 0x181427e85650fee 0x21c47a389f30bce 0x256c36b85bb0dca))))) (q (q (q (q (w 0xe2e06c84df01aa 0x38342f0c5b708d9 0x16ec00a80d90716 0x1b9436b88711e8e) (w 0x5606a895b0072 0xe2e72680e71fbd 0x1f1c2f58b5d1645 0x22ec116838b14de)) (q (w 0x2fec2bc8f3b11ae 0x11647ad8b6908da 0x16f42db88f112a6 0x1b5c4388f470b76) (w 0xe400a895b0dca 0x5630284df01aa 0x116459180d117f5 0x3f54494438b96d2))) (q (q (w 0x393428a8133029e 0x2cc20e8222829f 0x75c451807f016a 0x3b6c0078115172a) (w 0x10401f81851176 0x1ac41c5814f17f6 0x1f1c2f785eb154e 0x1d9c3c0860514de)) (q (w 0x157c4a989b110f6 0x3d6c2bc88d70f1e 0x1eb440784c311e2 0x1b944388f4719b6) (w 0x256c36b85bb0d02 0x24ea020c4df01aa 0x1421581051ec6 0xcbc494407f8002)))) (q (q (q (w 0x246c396881b1276 0x1fc0bd80fd1cfa 0x14540a78bfb08a2 0x1edc4a98e4d09ee) (w 0x39c3d5876d0abe 0x15e446b822d0082 0x16f447886d51eb6 0x1b944388f470c0a)) (q (w 0x21bc2dd868119b6 0x137c06a895b0dae 0x1fe2e18905002a 0x2ce76d8011001d) (w 0x3f945fd88bb1d22 0x10403f84591c1a 0x16f446b88f1045a 0x3d6c236855f0af2))) (q (q (w 0x241434085c319b6 0x21c47a380150c0a 0x256c36b85bb0dca 0x2cc2020c4df01aa) (w 0x574667807f85a6 0x364c55389290c9a 0x4140ee88f106de 0x29bc356885511ae)) (q (w 0x1eac3b785790b7a 0x178427d8ad90fee 0x22ec37285bb1e8e 0x21c44f989b119e2) (w 0x1a0426f85c30dae 0x178c2f38605120a 0x41600080050082 0x24ec7ad872d2121))))))))) (q (q (q (q (q (q (q (q (w 0x7ec372870b1e8e 0x3f46dd8cf101b2 0x23ac438803f08aa 0x5ec0a186d717f6) (w 0x13dc28a8005020a 0x241434084df0daa 0x175201fc0410bce 0x39bc49d8fbf0e5a)) (q (w 0x157c7f285bd01b2 0x11647ad846d1a82 0x235c37285bb1e8e 0x241434084df19e2) (w 0xfc02085e70c0a 0x145427b817b0a8a 0x27cc4e6886f104a 0x41636a86d710e2))) (q (q (w 0xe2c46b80b311e1 0x1fdc2af85790b7a 0x1b942dd8f471eb6 0x1b5c4388cf11176) (w 0x1a0426f803f020a 0x179c00a8605120a 0x5606a895b0082 0x3f0c48d8eeb1275)) (q (w 0x114c73e89290e5a 0x39c427b851502f6 0x8b42af8c831812 0x235c4aa85bd11e2) (w 0x1b947a38f5b0af2 0x1a0485a8cf10b76 0x137c36b8871120a 0x5406a895b0daa)))) (q (q (q (w 0x298c03f8624807f 0x39c421d815d1276 0x25542de88f1045a 0x3d1c7ad857911ae) (w 0x42d467885bb0dca 0x1b5c43889050d02 0x5406a895b09be 0xdd2020c03f1176)) (q (w 0x1f441aa8f991d9e 0x1b5c2dd887b0ea6 0x3f7c779800e80ff 0x246c7cb82631a3a) (w 0x3b6c020892900fe 0x23c4116803f1176 0x157c2bc85bd11ae 0x16ec6788f5b08da))) (q (q (w 0x1b9436b88711e8e 0x39c464190b512b6 0x137c4828681002a 0xb7456b401581aa) (w 0x21ec3a983dd154e 0x393201fc8711362 0x2a5a020ce97068e 0x153437d407f8ad6)) (q (w 0x5449f40b38dce 0x2d7a082c949127a 0x6fc43285010bde 0x1cb45134143941a) (w 0x7761ef8528829f 0xe3a111c163001d 0xe1a1c5c3b1075e 0x98c81743b18236))))) (q (q (q (q (w 0x255c31386df12a6 0x246c56589550e4e 0x189c4a9441d8a7e 0x255420e811f1ada) (w 0x1c9c4ab853f1596 0xac007411f9236 0x8fc1c38d1b0342 0xf6c6248a3f1f2e)) (q (w 0x24ec48d853f02f6 0x107638e895b0e56 0x31444788e1f13a9 0xfa41fd892912a6) (w 0x25547948d950c4e 0x241c192841d1596 0x24ec4ad8957023e 0x14fc395871d0e4e))) (q (q (w 0x47e29f86e11236 0x1a8220ec7211a75 0x33647b7442b98a6 0x371221dc21107ea) (w 0x2cf418041118222 0x178c367826d04c6 0x3502180cd271a4a 0x1cac58044538946)) (q (w 0x25541c783f51276 0x25640a2839104fa 0x145427b89590e72 0xe4413e895502f6) (w 0x548464455828a 0x182c814445588aa 0x2fec41280fb01da 0xe4436b886f1fba)))) (q (q (q (w 0x3f82251c455028a 0xfd449d872b0b7a 0x241c2518959211a 0x11560a2838f08aa) (w 0x189c4ab8c3d210d 0x2c0481b895512a6 0x544ac84f70e56 0x18246858d408947)) (q (w 0x2fcc79044c38c16 0x514413882b1e8e 0x14a62db85bb07ea 0x19142ba80fb16c5) (w 0x350402284590ffa 0x25545e389570a52 0xe4c2dd85b70986 0x137c251893b07ea))) (q (q (w 0x1aa40a280d512b6 0x256448d835d06b6 0x11622a8355002a 0x115603280fb0309) (w 0x8e47d68b011fb5 0x544ac893b0e56 0x122c2ec4459a10e 0x67c0268eca8917)) (q (w 0x385c29a823317d6 0x134c59944a382be 0x35407f89628a53 0x11bc6d98dda8a8b) (w 0x1b5a2f0c6bd0d66 0x3e74168403f807e 0xf54104884c8bd7 0x182e1ea89f48bdf)))))) (q (q (q (q (q (w 0x17ae36183650bd5 0x1a7c2558b171061 0x320c3278b6d0e46 0x18967668e71068e) (w 0xcce4d183330865 0x38e234fc2271cb1 0x119418646ad8d96 0x6b42c3855c8de3)) (q (w 0xafc53382b28abb 0x121614784848b0f 0x42242578f131db9 0xd944db8a2f1066) (w 0x3852385c28f0d86 0x171434647399566 0x11bc00490328b8b 0x1db62f1830d18f6))) (q (q (w 0x150a3b7c72913ed 0x2b4450c478f82f6 0x160c4f147ab8bc6 0xd7c54447ad89d6) (w 0x1fde2cf8cb88f8f 0x325a3fec28f1721 0x2dd41c7480f843e 0x3dba415c9a9104a)) (q (w 0x2bbc3e88607112e 0x51426f84c30726 0xd0c19b44c387ea 0xd0e2bc8420866f) (w 0x66a303c6cb0dbd 0x176c553483193aa 0x218e2b98d56909b 0x1722474cf8905d9)))) (q (q (q (w 0x1c8c7fd47018e02 0x97c4748f9e91d7 0x3da2482c3470ca6 0x268e6df813d040a) (w 0x34f2506c04b053d 0x1f4438b4a279c42 0x119a38bc14510f6 0x42c1c044678962)) (q (w 0x1ca421b4a6386c6 0x83c5a989aa94df 0x4046d7420f868e 0x11d41878c2e9513) (w 0x1954376833511d6 0x34ec6e489031842 0x11f45a743358b22 0x21ec3f689a288fb))) (q (q (w 0x160c82a48eb8dae 0x103413483868b07 0x2ace09b8cf69347 0x35e2598c5e31a41) (w 0x37dc1c34b338a5a 0x15b44b44b3d982e 0x29e63908a78969f 0x2a8e54485791545)) (q (w 0x2e62505ca0b134d 0x1b942614b5d8b16 0x2db61c3891a96c7 0x380a5bac0ff129d) (w 0x3a0dac28f036a 0x5646ee4b919aee 0x2e660b18d76972b 0x27da5f9c35d196d))))) (q (q (q (q (w 0x1ca42de88f10462 0x340c36a8a5f12ae 0x1b2c53d4c2192ae 0x53c22c4c3d8a86) (w 0x253461e8bcf129e 0x2cec4a8414f8832 0x10340a785390a5e 0x1b843948c4d14de)) (q (w 0x53e61089570e52 0x11662b58cfd194d 0x2712537c56b09f9 0x3f472d49c58246) (w 0x7743e08304989b 0x314e5eb8cea8f83 0xa7a1b8c3710561 0x14e48464cb78612))) (q (q (w 0x336e11c908699b3 0x14546818cd90a86 0x30f20a7cc21029e 0x253c51d8bcf1616) (w 0x30840a787290daa 0xbfa51dc957029f 0xbe433782811912 0x164c2ea42f987fe)) (q (w 0x351c64a42ff8486 0xe2c17b906e9843 0x33ba61ec391071e 0x1bf42fa8cf188fe) (w 0x350c4d88e191746 0x2c9435388710206 0xd542b5807f0dae 0x8c2fa8cee8dfb)))) (q (q (q (w 0x27cc5118b5f0a02 0x2b925d1c6d710e2 0x2a62681c27f07fe 0x2a2654483df0af2) (w 0x369a63fc7d118fd 0xe1c1308f871ee6 0x11e40a08efc9a17 0x62427184e10032)) (q (w 0x147c6af81830b92 0x1e04109856d01ee 0x27e443889f310f6 0x2eb228fc6d710f2) (w 0x15cc7274d1d9ab2 0x25926a1c1dd07be 0x29146a14d479762 0x11f46774d438dae))) (q (q (w 0x2ca42808ebb049e 0x1abc3538e190dee 0x21ec3a98a6f0ad6 0x2ca643889b113e6) (w 0x41dc40680cd0b55 0x33610e8b370556 0x3b02272c35909c9 0x23622d5c91b0eaa)) (q (w 0xe823aac8db002a 0x258a59bc04b0092 0x1c12677c96f002a 0x336c4a747058696) (w 0x355e205908699b7 0x336e4ab8cdb1f21 0x2f8c2c78b3308e9 0x354c0074b338a5a))))))) (q (q (q (q (q (q (w 0x1b4c6cc8d011d6e 0x39c26c9c4e90a5a 0x3a1c5c784af1502 0x14b43698d93098e) (w 0x255c66d872d09d2 0x50e2bc8142971f 0x228a66dcf9112ad 0x336a6c9c8bb1dce)) (q (w 0x2ec44ad4cdb8486 0x364a6cac94d025a 0x31e412488f11aea 0x241c6ca891b1f22) (w 0x35d64a68015129e 0x256c7e1814312a5 0x2ec448d4143825a 0x235c4328d750286))) (q (q (w 0x4b44ad895719b6 0x2c0a0a1cb8f129a 0x255c3968143048e 0x248e491873c8287) (w 0x2e3e0b2815d1675 0xe245d880d91c99 0x1ff45248fe881b3 0x1c8c4ad80d9119e)) (q (w 0x320a06cc8d71246 0x2bd427b8905920a 0x39c406c86d31c4a 0x2c645504cdb81b2) (w 0x137c73884db15fe 0x1c8c4ad8cdb129e 0x235c5c780d91246 0x3554545873881b3)))) (q (q (q (w 0x13dc2a08e711492 0x241457a44db847a 0x1b4c0b28e711c4a 0x8f458184f709b6) (w 0x10ca26dc95101b2 0x102c0ae8ead0682 0x36411e873d0e73 0x255c0a184db12a2)) (q (w 0x355c4a740d99476 0xe8436184f309b7 0x2a2c00782991846 0x75c39c8556920b) (w 0x155e166808f039a 0x235c2ab8b8f0315 0x1b5c43889b11542 0x345c4ad814312a2))) (q (q (w 0x255c06c894d023a 0x155e527891a8317 0x3644a689050316 0xe9429884da8317) (w 0xd9c0ab810d0336 0x1b4406c894d0316 0x62e118873c81b3 0x3660a1895101b2)) (q (w 0x23c426dc5b512a1 0x39c2491c231120b 0xd1c21940d981b2 0x293e205873c9493) (w 0x255c49180d91492 0x246a06cc14312a2 0x339c451492399ca 0x1c8c103821d11e2))))) (q (q (q (q (w 0x241c6738e729493 0x17439186251d92 0xa8c46b80f50312 0x2bfe63c891b1176) (w 0x152407e8f270a49 0x31e448d8aff129a 0x16c44a786d302e2 0x1e044f985b511e2)) (q (w 0x292436b887b10e2 0x29264a888bb149e 0x1c8c4838a331021 0x157c5278723122e) (w 0x19e248bc9511492 0xdea04fc293013e 0xa4e1ee8aa705ba 0x23c445180631b69))) (q (q (w 0x9040c481830b66 0x241a16ec1fb0456 0xd2c1a388a320ee 0xb7452784328cf3) (w 0x15bc2b1857311ae 0x1b5c43d87810cf2 0x22ec51d891712b6 0x255c0a1895101b2)) (q (w 0x29260fd843285bb 0x228c09d805f1b75 0x10cc7d2824111e2 0x29242d9846d091e) (w 0x15bc2af8a4f068e 0x256c2b988d70ac6 0x254451d8957122e 0x3ac07c80e70286)))) (q (q (q (w 0x90606c88bb05ba 0x2e340078d9f1c99 0x36ec4a7813b11e2 0x123c01c8061101a) (w 0x171c48385b308da 0x39c07c80eb0482 0x1b5c43d878105ba 0x15cc2b1894d11ae)) (q (w 0x256c2af856f0ad6 0x254451d8957122e 0x90606c88bb0286 0xb4463380891239) (w 0x1e043d982ef0b62 0x2a5c43d83cf07ba 0x7440d586d70dca 0x1d0c478822b03ae))) (q (q (w 0xb7601c89070712 0x20361158c071355 0x151c053817103ed 0x6ac168851308ea) (w 0x2d7404780310122 0x3c048c1d703a2 0x3ac4a68b8d05ba 0x254445d8a4f01fa)) (q (w 0x23c4115891712b6 0xb4404f8474814f 0x228c00780890116 0x1e044a690770122) (w 0x6a436b887b1652 0x75c0e881ab035a 0x23c4115880d014e 0x255c48b895b149e)))))) (q (q (q (q (q (w 0x22ec0a189511476 0x16d4483824101b2 0x309a048c14312a2 0x1e0483b88a30112) (w 0x3c36b816d10f6 0x8ac0eb81d10352 0x4407c85b511e2 0x22ec0a189510122)) (q (w 0x7da048c90701b2 0x228c007809d02da 0x253483b8b8d0246 0x1b5c43d8b290f02) (w 0x39c2da88f10456 0x255c48b895b149e 0x22ec0a189511476 0x7ca04fc90701b2))) (q (q (w 0x33e40e5807d02da 0x132c0518cc30192 0x2d742ce847500fb 0x19e483b894d1146) (w 0x241c45d89571652 0x29e43d87810456 0x16b435885e9198d 0x87406682ab0a9e)) (q (w 0x33637288bb1146 0x127c066834b00f9 0x25345ae859d08ea 0x29c07e80f906de) (w 0x26c44fc83dd15f2 0x21c443c8a970f02 0x293c36b86e510f6 0x28ec4ab891712b6)))) (q (q (q (w 0x36445d814312a2 0x27c04889070482 0x25442da88f10456 0x2df4478407d8286) (w 0x235c03e83470b6a 0x256c45d8a4f1a86 0x28ec4ab80d9122e 0x2baa03ec14312a2)) (q (w 0x246c2da88f118f2 0x1f60a1895100fa 0x2362048c2670761 0x25ba04fc56b0ae6) (w 0x335c4b540a78a8a 0x1d5c3ef8402819b 0x72e394867c81b3 0x371c2fe84470cc5))) (q (q (w 0x17f2120c26f0bc6 0x1faa133c99d05d6 0x2adc67f42dd8902 0xd3c70442eb9472) (w 0x17f41368e068697 0x11bc5678663089a 0x186c165829708ca 0xa5e2f18d350c3a)) (q (w 0x12240e586a50cf9 0xdc165844d08de 0xdbe2fd8e791c0e 0x26921a5c5030695) (w 0x3ebc1b54403878e 0x17ac242436b93fa 0x34c2240c5e3199e 0xfa4242c299121a))))) (q (q (q (q (w 0xd4c1b38b051962 0x122612580db1236 0x2cea281c6c92149 0x3d02289c16b02ce) (w 0x144c1d283e9140e 0x1b942448503001e 0x1a3c2fd85fd006e 0x178c69186670d92)) (q (w 0x122606d891b043e 0x2c021fbc3f708e9 0x297c4ad88bb0912 0x122651786d50b62) (w 0x170c281c7331601 0x4022244c4890832 0x13bc5c4413f827e 0xb3416585e30d92))) (q (q (w 0x381a120c0db0482 0x38c469145138cc6 0x12ac26a45458bc6 0x13542a280c489ab) (w 0x3162e185e31a46 0x28bc7058f13027d 0x3c4a26ac5e3051e 0x2dc34645459a2a)) (q (w 0xfa421387e90e92 0x227c75687e1158e 0x2de6a680c50a36 0x1f2431f8703069a) (w 0x32c401680310bfa 0x2c0420c8d230cce 0x170c565854309e6 0x135406d90570016)))) (q (q (q (w 0x2da1a6c5e30912 0x1c0c6f9802b186e 0x349c6e3863f0cb6 0x11bc82b86c5069a) (w 0x1514310830d052a 0x1b245658b010a86 0x178c69186670b86 0x36c26a84890832)) (q (w 0x276205bc92912ae 0x27843e4867d04d6 0x16d447a815d1d5a 0x14dc4a684d501aa) (w 0x348c06d80b7145e 0x2de49484890bc6 0x1c1c5c48f09001d 0x19f41658e070e06))) (q (q (w 0x2c2c27984e91d0e 0x178c06d84d50a5e 0x20ec4a7426b8d92 0x9ac06d8489069b) (w 0x178c69180b71bd2 0x12241a589290912 0x13c46a640b79252 0x178c2798cb106ce)) (q (w 0xd2e2408a2e84d7 0x397c05bc0b71275 0x90400744819252 0x2f6c2378d3115aa) (w 0x2c0438f85e30396 0x2f2c24284648483 0x90414a867b061e 0x1192120cacb0a5e)))))))) (q (q (q (q (q (q (w 0xc3c5e584851e26 0x348c56582950cf6 0x5ec40144858bc6 0x6247398b468913) (w 0x253427f88230f02 0x3140ea82010b56 0xb40de84dd05ca 0x31dc36385fd0016)) (q (w 0x9ac8198f891dea 0x10fc27784890d8a 0x144c56785a3059a 0x2f6c23784730c42) (w 0x1b2412084850396 0x178c69185c301b6 0x24a4580871f0902 0x6d2062c17b016e))) (q (q (w 0x37ec45d41b58e16 0x13d40059032837b 0xb3427786c7037a 0x72c23784730a26) (w 0x90406d86c91856 0x1c7c2f18d23036a 0x2437841bd9602 0x2b3c174826f08de)) (q (w 0x178c3648d271b8e 0xe5c7448b3a8013 0x11cc25986210736 0x144c16581cb17b6) (w 0x348c06d86c90892 0x6d4580871f0bc6 0x19f2100c36506ce 0x40cc545846f13c2)))) (q (q (q (w 0x36c2a180090402 0x6d41208acb0b86 0x2c0438f85e31a46 0x1b143104201837a) (w 0x3140de82010a8a 0x120405b8acb036a 0x24a42f186c91a46 0x2c043958950816f)) (q (w 0x6d62998950818b 0x1b941bd89ed0df1 0x24ec4a683d501fa 0x8060da8aca837b) (w 0x802120c44908e9 0x20ec399426b816e 0x1aa467f42e592d6 0x17f41ba863f0893))) (q (q (w 0x29a412587531112 0x137c27f8a5d1046 0x328c240c3d501fa 0x75c5d888d51ac2) (w 0x173c2e5894d03ee 0x1b1c1cd83971602 0x2c16684f50de6 0x113477a8f890a26)) (q (w 0x11bc23984b1087e 0x246c29c8f010012 0x187414c861b01b6 0x41ca242c5e30d92) (w 0x181424284898e66 0x3c02242c0c51596 0x7dc843451b895e 0xe6c1cb8b010b9e))))) (q (q (q (q (w 0x2c27784f51a9a 0x12cc2899033059a 0xc3414a846f08e6 0x36c2f186c90c42) (w 0x124c28942958a72 0xa545ed82cb1c0e 0x122406d85e30012 0x256c5658605090a)) (q (w 0x24a405b826b018a 0x140a004c26b129e 0x2b2c06280090a7e 0x3544b54009816e) (w 0xd3429f8de9129a 0x36c1358acb0012 0x24fa004c929016e 0x254206dc8ef0b7a))) (q (q (w 0x2605b8009178e 0x24a4004834b09a9 0x20cc28e813e8013 0x1b241d183a10d86) (w 0x3c5205bca2f051e 0x16d4649413f95c6 0x9ae09980fd027e 0x9ac14ac5b511e5)) (q (w 0x7340fd89511176 0x377c2d2802f0066 0x1cc1de86610e1e 0xd4420a8bc90e66) (w 0x3af448d83151c96 0x384c53a8bd115b6 0xa3c3648dfb0a5e 0x11bc1f483c1145e)))) (q (q (q (w 0x1b0435d8f8308e6 0x2f6c41986c31bca 0xce00480b7061e 0x4252135c34d0e65) (w 0x286c1bf850505c6 0x9ae2a1873304d6 0xb8c7e29087129d 0x20cc361803306fe)) (q (w 0xb8e05b830f17b6 0x33721a5cbbf1165 0x3edc1a58bb11f6a 0x3c014807303a2) (w 0x5b40b381eb03a6 0x4cc1f484df210e 0x173c05b86c31bca 0x246c1ea8a2f0b96))) (q (q (w 0x25341e0871d12b6 0xbaa1a5ca2f0a72 0xd2c4b886410dca 0x256c18a80b707d2) (w 0x254c48d83c10e3a 0x9ac171893b05d7 0xf0414786c91c96 0x1aec7c1846f145e)) (q (w 0xc3c5ed88330d86 0xce0198009016e 0x2f24173842f018d 0x9ac50d827484d7) (w 0x1e4007816701ae 0x3af415c82bf0092 0x337c1e0828f0066 0x1b0c6f28f830966)))))) (q (q (q (q (q (w 0x2dc1878bdb1066 0xbc5cb40338012 0x1ff415f800f06a2 0x5740c7819102c2) (w 0x37940198c57119e 0x337c25988330d86 0xa3c1878f8317b6 0xd42019c0b7145e)) (q (w 0x1ff415f802f0186 0x5740c78191208e 0xbe1478c57119e 0x30e45f891f027d) (w 0x1ccc172883b158e 0xc5405b83e905d6 0x1b2414783c11c96 0x2fc05e80dd1276))) (q (q (w 0x35c52982751bbe 0x2f340bb83511792 0xa3c1e08e4b0266 0x30a05ec0b70d92) (w 0x1ccc172883b1386 0xe040e6893b05d6 0x411c0148073004e 0x59c0f581e503a6)) (q (w 0xa3c18a8e4b017a 0xbc09983e90782 0x147423284a90962 0x1b2451780b700ae) (w 0x9ac1c08274817b 0x6e4007816701ae 0xbc05e8ebd0572 0x2dc1e0828f0d92)))) (q (q (q (w 0x147423284b10952 0x2a0c4db8057145e 0xa3c0198a610c3a 0xbe49480090d92) (w 0x35da019c6e5161d 0x18d448340b782de 0x1ed205fc02f017b 0x2dac48740c387b2)) (q (w 0xbe0178009017e 0x222405fc44906e9 0xf544118a690ea6 0x5de29c8a3c81bb) (w 0x63e4578bfd11f9 0x2e42017c02f12ad 0x21c48d419197a2 0x7965e3802e83a7))) (q (q (w 0x25420f5caaf12b5 0x1a040a741e583ca 0x9d61a6895a84d7 0xb8e33a845b0261) (w 0x13cc34a8ebd001d 0x2c040f2802f1a46 0x2c02172c9291ee2 0x24a2173c02f0ce2)) (q (w 0x74a175c94f1bf6 0x2bf4007430f9e22 0xa3c7b8835f15b6 0x1b0c172434b9252) (w 0x16d478888b51f4e 0x794147834b1236 0x241a147c2e71252 0x253c14788bb061e))))) (q (q (q (q (w 0xb9c0f2800905d6 0xa3e5bb894c8013 0x256a004c009129e 0x240178b010e36) (w 0x242d881e48013 0xbe7e488d88013 0x20943bf87b108a5 0x1f142ba85651352)) (q (w 0x3f44d38b450f7e 0x256c1ea84df028a 0x1b2453d41e581aa 0x374c016869a85cb) (w 0x1b2436d8a1914d6 0x44c1c242e78bc6 0xcb415c42eb86c6 0x4941c3430f8516))) (q (q (w 0x78c0ea434b9236 0x24e2ce809303ae 0x2c1c00f80ef143d 0x2a4c6c680430576) (w 0x1b544ef8aca81df 0x1b5452f85b103ab 0x10c3ba41e39596 0x354457d83770577)) (q (w 0xd541fa87d10ea6 0x78c2d888be869b 0xa4462d41d583aa 0x22ea0f1c46102de) (w 0x7560ea835185c2 0x222c3e882bb1aa1 0xfd410585b5154a 0xaec1c6438587aa)))) (w 0x316a15dc355071e 0x354457d813304ee 0x72f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,16711999542),(10,123703179010133),(13,693328631907169929454030012421),(18,128450877253388956818538501),(23,7822234720708013490204),(25,4612172442925433061408),(26,990900230655549573),(31,563016477566214189),(32,125357279027321),(34,93700052816123101824081945),(35,125730867955240634914242567),(39,9335092931777203462169),(40,127008962437172),(45,59847953106111429574983815),(62,106115153993840),(63,4612235524108890841148),(64,1207024624592855044),(67,8412530502476195242009),(70,1121523314164293729),(72,99517413400709),(73,64382863919831871724429460),(75,4219253766397522424581977686638737),(79,954848891298914397),(83,1139537163924217958),(86,131402243891334),(89,208915598630972),(91,8523368657784919023751),(92,557121078272726585324201902213),(93,1396146123605008409),(94,11275214949),(95,940927521757171778295085572116),(96,14906410425564845744160),(97,15089999637986056552494),(98,136904701386848),(101,105563720179776),(102,1139533865389334624),(105,12544200348019135275027),(106,16979255381),(108,19345137664825822487609374),(109,117660630368320),(110,12581242467601325924372),(111,69823915677937673894011027),(112,100067639189659),(113,9076816015442857910427),(116,19647295278696244109811718),(119,1081703210064191148913211007843522683489984536),(121,1139543212245655709),(127,139102516093015),(130,9150598488138068787264),(131,4611978782643293782045),(136,990910679572783251),(143,136904298405940),(148,6641530511650326749316),(150,139103321989303),(151,8781690629361354981542),(152,130857387475110),(154,1787946096174227460),(156,1819489987679600669),(159,240180014953544966570481205268),(161,1013416031312355440),(164,1396163717401862163),(166,76472970819351584565772492),(167,136905372475504),(186,6715326495144419672197),(187,1121520016569147575),(188,1031448570488528965),(197,106113677860961),(199,72543519129668433794547728),(200,69823436044574058253271172),(210,136903762026592),(215,4259781443474712086255924619149459),(216,1126020867819806867),(217,9224227823600260079763),(218,136903762042976),(219,10330361345906179227665),(220,6494015113552454615174),(221,39881261909311788493665738176924450960),(222,64080152552308981333524505),(229,9482747981599390310574),(233,8412152194057900466201),(234,16711999512),(237,1022575346901097381969671741463),(238,11363757328498918924313),(239,29017540472036821920129047),(241,1040449722765271175),(242,30830818516483575562805273),(243,1121517267924459668),(245,136905708413052),(246,8301967182756440096913),(256,136904701567072),(261,4612122903329062166566),(263,1139543209829376177),(273,968358042658816132),(288,1031444175261311109),(298,11363649248705133256724),(299,11363649242107861958661),(307,69219341880469543971930260),(309,16712081601),(312,1387141674538803220),(313,9445872512250003497128),(314,1040449173747597436),(327,16711868500),(329,14020912673427523215380),(330,116558836539476),(331,41875671934270506774071019840575291560),(337,9335137985918171078813),(340,1531277205727518788),(341,12987070831176427241489),(342,1139534415212847257),(343,122113314206227216940310560),(345,1040433780048076967),(346,1265547233580154912),(349,6287759928510736227634059071914005),(354,762601289743627086167227383814),(356,220455974060076),(366,6510901098588473350009568907993113),(368,16711868569),(369,1085494518219399334),(370,136905372786881),(371,75264155698215246334697641),(373,117110136406163),(380,128462463042699176935047215),(383,9445746394417000358045),(384,4888650045273899197649841059971253),(385,8744783610621226983590),(386,10330415388002196004872),(390,9076879075184429613254),(391,1040437628540100772),(399,277325772619590373231521382449),(407,124830113815955904131424281),(409,59546717915013086753063053),(410,77380587593328783764496544),(411,132503634845841),(413,8522940745441641685017),(415,119860794851527),(417,4612068860133533679645),(421,117108995498036),(422,8782496309760002370244013640106008),(423,9335137995816192155860),(424,16711868440),(437,14906410399175761272864),(439,41377069449077697178117935969594572965),(440,732878941331265312973060743176),(444,37782326446705681499455508),(450,20771155055677826996024050055479754773),(453,1396149423549374486),(458,4612194975767178092576),(459,93700274384278590750908469),(460,1396198901304147999),(462,13023815693936053395461),(464,104465886920854),(468,1589788262325731348),(469,9335160511064878801074),(472,99516809420933),(473,15237452002731642806327),(475,1270082716897075218),(476,130870721258093759498174490),(477,213856219611140),(479,68010157743385838343037070),(480,17181909175),(481,9298267022916855414939),(482,11363757329598631878681),(498,37479061866046405432672284),(499,37478951172067865758367772),(502,1751935993403244575),(507,74357276762474696936931475),(513,11363577191111498047513),(514,7969961819875954598036),(516,819741999438700567),(518,106115691282591),(521,869295345208918175),(523,105015575683230),(525,299612320325443395514253123604),(526,1139543212715417813),(527,9335065932173967630496),(528,4612100385330925273117),(533,115461308166804487269204030),(541,36876296074709370749034521),(551,250083535267882063511752671273),(554,10330559509787341668357),(556,6896328780780345285679327490506758),(563,15436669071),(566,224306412503116),(574,1711436586065436741),(576,4645231385916131498237518204543001),(579,4169256924874264649748),(581,1153045214162165920),(582,125909249695949),(583,224851335888900),(589,127008962617485),(590,8412688192243149996164),(593,1013428127484076185),(604,1837530776884428881),(609,36876037919385275184111641),(610,4132476041012858945552),(620,131956429430928),(621,1835039),(626,15385134050510213914643),(627,14351972260597132320786),(633,1040455773166428295),(636,1032511208379248949119349596181),(637,841829453254155232924540715084),(645,69219305189674169868632270),(647,1139534413736255647),(651,100066162040886),(653,9187555032727920631942),(655,4464548961734501834777),(657,118761685827734),(659,9076770979995400216723),(660,72846082454832482526281868),(670,136905708183705),(681,968380035039117471),(682,1085494519158989007),(683,117110270533684),(684,2398346975800010866708),(685,1085494519158907076),(686,9224385467181551575197),(696,12987016787980898795549),(699,716158662817661060),(703,8117526747124434444435),(704,299601136839274751560570314774),(705,8892344074954493010124),(707,69822587363726335031976072),(710,123709085573136),(711,77380144799408472895103136),(723,1026939476591943827),(724,1108010317332922518),(727,13503521126143398363185),(732,945823066051900363057360371743),(736,3542180233402932363294),(738,111225344864161881580609584),(749,544995482657988640),(752,1130529964804464845),(754,9224480048822248685746),(759,37783396267791063617626129),(764,1139536064345866327),(768,63144577348983256523580516646682796082),(771,16711876823),(773,4612230989719984799776),(774,124826092380720636409298983),(783,139104932864213),(785,4464566959640202780692),(786,1139537163857698937),(818,77380550699847784177467564),(847,8080529675635695755414),(854,16711950551),(856,1878068121400131634),(858,124807321936022),(876,136905372737751),(878,1139547611097399511),(894,309521583959895979665381580853),(895,37783433354946639397535773),(896,517287690242321588260938783469957032673312),(898,72846082603469412171366536),(900,9445872513900143747292),(905,124836496353389807105884210),(906,1139547611097506004),(907,13909344978968087150617),(923,9445872508951670333652),(924,72846303896838805724061849),(925,216055242866692),(926,1294433),(927,13909408032113662918716),(928,124824616366432827151122451),(929,222652312633348),(930,3318039),(931,11363757328498919055401),(932,3481969),(933,68727597662268),(934,12282404997),(935,213858904293420),(936,9076653868811292082326),(937,3547445),(938,8301998720048258031644),(939,216057927548972),(940,1475820599486753849348),(941,3318025),(942,1139547611433058405),(944,3318029),(947,3547409),(948,125908377051269),(949,126035017979635242799349786),(950,5111776359163621958010638177845416),(951,1121528811319722143),(952,3186967),(955,140754468831411),(958,3449113),(959,3514649),(960,3547417),(961,3219739),(964,11806479192864682352657),(965,3514653),(966,3547421),(967,1008925627905638425),(968,3318049),(970,3219749),(971,3252517),(972,1319609671501783044),(973,3350821),(974,3186983),(975,8117351106189076889745),(976,3252519),(977,30829305680793252013326340),(979,11363577184513824161817),(980,3547433),(981,76171182113334440823791785),(982,1013430326977274009),(983,217707194990636),(985,222105241501740),(986,224854020571180),(987,222657145061452),(992,37780887443024900887027720),(993,125906363785389),(995,968374537346662550),(998,1400688211173105726),(1000,3547447),(1001,14647120165776485146642),(1002,14757800630218742456338),(1003,15052948535398095282194),(1004,19345063877848428137775132),(1005,14906410399176231059488),(1008,1040435979809554582),(1014,3547457),(1015,216060880781411),(1016,8302007727797335957652),(1017,3219781),(1018,3252549),(1019,9335020892328060952733),(1020,824242854582960260),(1021,9076838533990616129671),(1023,218259904036963),(1024,224307217989731),(1026,3252585),(1027,3318109),(1028,9445872508950864920789),(1029,1134992872366907445),(1030,72845898068465885511917716),(1031,106390084249001693230407705),(1032,15301812265),(1033,762589200042650530362150666244),(1034,762589200042650530363560067078),(1035,68727597793372),(1037,72846303919356805270282388),(1038,3136194219649335025689),(1040,11806353092076122742801),(1042,3383639),(1044,3449175),(1045,15237402456538739040278),(1046,13909408037609878831157),(1047,32946770778245046251143196),(1048,7969714103204348854404),(1051,1531274456545533971),(1052,140754468700371),(1055,99517413433477),(1057,9445872497405791477908),(1058,117108257235078),(1060,9076838540037863366854),(1061,1031423831812767891),(1062,114852565094379492051623968),(1063,544971293066518553),(1064,3416421),(1065,544971292596756509),(1070,3006759),(1071,11437373174605322559519),(1073,12987070831176628543513),(1074,85772108210197),(1075,824258248953725061),(1076,1860053722890649650),(1077,6247705145133938837241673724141572),(1078,15301812337),(1081,3121529),(1082,2629913),(1086,6896712539471997906047565113270292),(1087,7785350250756039655556),(1089,26297162157932335384018966),(1090,9445818456959310561487),(1094,3137845),(1095,4612230989720118878237),(1098,860288146155643045),(1104,1396146124611772457),(1115,96725429056282854917668884),(1125,9297843613625530097688),(1128,8117526747124300128389),(1140,8707818074225618821284),(1141,37783396267791063751843865),(1153,1153060609002799278),(1154,1835166),(1156,1013428127954018461),(1157,4464548950739855474713),(1160,140754468757724),(1161,136354475212887),(1162,1117018063188721767),(1164,99517749108905),(1168,1139541013222342862),(1169,117110270566452),(1170,33852062992223840661471248),(1179,1396182408629723183),(1216,62870046294216368882516103),(1217,9445746396616023613593),(1218,118761685827763),(1225,11806208974138932191261),(1226,9076838540037728886919),(1227,1107989974220185750),(1228,959372835650085017),(1229,99517144998021),(1231,1531291499445788740),(1232,1878069770868924493),(1233,8449478085502565605524),(1234,11363577188362718978073),(1236,3383607),(1237,132504104681649),(1238,18740379584583234373206036),(1239,25691961310803128658108438),(1240,3416445),(1241,37783433305410893599178784),(1242,51509613221243524374061317447175159812),(1243,130857387319462),(1244,15436415077),(1245,1720443784716410942),(1246,8302025743848468381841),(1247,1139528367697477686),(1248,115463853249954483406299158),(1250,117108525670534),(1251,1396149973036736534),(1252,26296424243129542303227924),(1253,864796143829500051),(1254,12544348967910376710169),(1255,99516071190662),(1256,4612100385331260874784),(1257,3383679),(1258,87421443301508),(1259,1157562001754161216),(1261,7969862721992052097160),(1262,119307280253024),(1263,119305065463832),(1265,8302025742199402438809),(1266,596749970605233053198351302801),(1267,1031444175731146949),(1268,65287639638491247896166430),(1269,119307280056404),(1271,119307280056406),(1272,26297272815877679992971289),(1273,3416405),(1274,544971293066657824),(1275,1153054008711315615),(1276,3514721),(1277,4169401060404111065105),(1278,1441187618040913952),(1279,3449173),(1280,29319845709414273399390228),(1281,210015110414398),(1282,8523364128893101547655),(1284,3407993),(1285,4464494904795078238233),(1286,1035927981531652233),(1287,544971293200875552),(1288,1035953273654157408),(1289,4501500985682430394400),(1290,869283249036443676),(1291,2629943),(1293,99517480640660),(1294,16577372308),(1296,106115355779241),(1297,544965795038658580),(1298,1441187618577842208),(1299,74357461319943991440424999),(1300,1387138925356941332),(1301,117108257234996),(1302,84122639433780),(1303,16711876791),(1304,9150274193224595308596),(1305,1153060609002873052),(1306,11275280497),(1307,3320765255823988736044),(1309,16711688304),(1311,12147990675),(1312,14295670931),(1313,117110136283270),(1314,3088693),(1315,990910129817165977),(1317,59848580340445931772117127),(1318,16644964520),(1319,106115691372641),(1320,121510330744989),(1322,105015844151461),(1323,3416373),(1324,1153060609002799309),(1325,1153060609002676381),(1329,12147957907),(1330,10330424401798990340103),(1331,869294245496037512),(1332,3514709),(1334,626473226597592426626728304788),(1335,12544348973407935283220),(1336,8301994186211859808392),(1337,1153045212618539165),(1339,1139534415481462938),(1340,9335137992516784750797),(1342,1531270607113969684),(1343,1130507972356915350),(1344,9445818464105330647209),(1346,118207768879236),(1347,703187724824897537175839735820),(1348,4612235504314862706717),(1349,100615582834820),(1350,1085473624411127944),(1351,1153027619291373721),(1352,9445687834968802443280),(1354,37783433305389451108917273),(1355,563017031751532604),(1356,1391681012522254396),(1357,96717644530288697423503385),(1358,19647258425753689154420768),(1359,2398346975800010735636),(1360,1711436584387518493),(1361,4612068857384754651165),(1362,208915598639164),(1363,208915598770236),(1364,3121463),(1365,37782326356633689086378022),(1366,1396151622304153638),(1368,869299193029845137),(1369,51509674068472335329081600336944357380),(1370,86321931657350),(1372,4612068860133533540381),(1373,7969714102104837128325),(1374,127005875298344),(1375,2398324455052759318560),(1376,1400688211777126460),(1377,37783433282875301464260644),(1378,136903963369685),(1379,711652310518341665),(1380,33854018585810625662386222),(1381,16711999704),(1382,3320765255821304053764),(1384,9298240002969432301701),(1385,139104932913264),(1387,1387141674270367780),(1388,3689754181594427990020),(1390,1139531116677685405),(1391,9335092958719265644713),(1392,927853684095951003),(1394,1396149973036736550),(1395,7010478906672111820942),(1396,1396146124611698710),(1397,1753185),(1398,1153060607593136300),(1399,26297272838396777641328665),(1400,99516339503236),(1401,99517144998022),(1402,9076667379610174193814),(1403,100617461932165),(1404,208915598770268),(1405,1396151622304178214),(1406,1040449723704950919),(1408,17181909223),(1410,37781330218939061262123040),(1411,19647332235247982129446932),(1412,1031448573710205077),(1414,972894631594008597),(1415,37783433354935644885319712),(1416,4612194981814492127285),(1417,1153027619291390109),(1418,10330415394599735599109),(1419,139103053717710),(1421,567044848352607465658708041748),(1422,1531291499445788692),(1423,114860497212360430753120276),(1424,2140029502323630850052),(1425,218254266122244),(1426,4612100396326377136148),(1427,140750441799847),(1429,136903762026582),(1430,1153027619224346784),(1431,139104933036096),(1432,1085494519158710445),(1433,9445818456958974992544),(1434,131956697178221),(1435,104465886683271),(1436,117658348167254),(1437,14362591329),(1438,1031443625975128228),(1439,11363577185613537116185),(1440,9076816018191838306482),(1441,12282134580),(1442,4612100396326712680473),(1443,127004800630824),(1444,125909248548901),(1445,277332120254906584634660798468),(1446,12148162581),(1447,9298113844446847803421),(1448,1135023664799326258),(1449,125356876406952),(1450,1531305793096949828),(1451,12282405028),(1452,1153060609002873019),(1453,1842034374364053553),(1454,8080633258977015341204),(1455,4612231013362102345748),(1456,15200680126069894455316),(1457,37782732284096247065141273),(1458,14020606485282543321180),(1459,136903762026593),(1460,217709342736460),(1462,11007066164),(1463,106114684551231),(1464,8449622214436684669076),(1465,1031448573777313925),(1466,139102583955577),(1467,16711868629),(1468,136904701567189),(1469,84629271732816998652125189),(1470,869299193499607197),(1471,9076870067985174937806),(1472,299611715862578624195939508249),(1473,62870636653085369849487502),(1474,1873533183275270176),(1475,8449599696438547423365),(1477,519988619565604329510346473604),(1478,959367336615452819),(1481,29319845686888028522807328),(1482,9076784491345178992787),(1484,8523368657784918974599),(1485,11437274089915827929119),(1486,33854018585804027250196524),(1487,1108004270019092630),(1488,14020088513050473570349),(1489,20771641883027729596308397325138886676),(1490,9445746396615687790737),(1491,19647332212727234408218646),(1492,1031448573240713380),(1493,4612068869480255070237),(1494,972895731307806868),(1495,11806479192864883712025),(1496,68725181423645),(1497,4612068869479248314397),(1498,113260906135695),(1499,69823731201487537983512728),(1500,7822122132367738052740),(1501,1153060604975915181),(1502,4612068869480053448724),(1504,968389381894627487),(1505,1153058410315129045),(1506,136905708413153),(1507,136905372786913),(1511,136904298913985),(1513,79167588868105),(1514,1139528367697231896),(1515,1787959290313760772),(1516,8707894651365021622478),(1517,131957435981998),(1518,4095641104608263618604),(1519,623994323245169848737755209778),(1520,972869339471618183),(1521,9445818456959042052256),(1522,9445746396066468855965),(1523,11806208975238309601309),(1524,63478284034709707774306854652413681686),(1525,972865490711134341),(1526,136905372737752),(1527,99516809453721),(1528,140750441668753),(1529,2029371555881054167044),(1530,139104932913345),(1531,1153060607593193620),(1532,4990044759108739292304481195294855),(1533,544983389372465174),(1534,972894628171948177),(1535,9224227823600260079773),(1536,11806208974137992618001),(1537,1013428127954034847),(1538,12147826821),(1540,15436029993),(1541,1153060609606951141),(1542,1108012517093875847),(1543,9335065917328211574932),(1544,968391031027835033),(1545,1535796200598241372),(1546,37783433354950489835978820),(1547,15235195044),(1548,124806717800596),(1549,940927525594490895379565289492),(1550,1040457422433992870),(1551,140750441676863),(1552,544965795038617625),(1553,1040432131183132807),(1554,136350046027863),(1556,1031423832416747653),(1558,1153060609606394021),(1559,9445818464106471612592),(1560,9335183005420965167254),(1561,1040435979809628310),(1562,139104060407931),(1564,6494006103054195196039),(1565,4612077878328240087065),(1566,6287854005606824470068352021397526),(1567,954848893111279751),(1568,1108004270018576531),(1569,9076883578784258318534),(1570,10330559516384881221654),(1571,544971292261220383),(1572,138548934615101),(1573,16107118633),(1574,4612122914324513988633),(1575,7896021713497137275014),(1576,1121500773102297238),(1577,3579010654109580845060),(1578,12148162693),(1580,3136320334185749331972),(1581,1040449724711485590),(1582,2398346975800010866710),(1583,626473226191728011716364329117),(1584,15384967400829514850324),(1585,25388475337674377253666820),(1586,968373436358566035),(1587,25993897505195122300600324),(1588,93694038664124370534998037),(1589,12544276913065118244884),(1590,123622995615113317506555912),(1591,9445872513900143394990),(1592,1711436585126076507),(1593,563003284097785885),(1594,1396149973036507155),(1596,968380035039142047),(1597,74357461319984127709347974),(1598,10330559504839942021139),(1599,1950104272545177622),(1600,227806659189820762165157765140),(1601,15436906617),(1602,1026918033095172228),(1603,8117540287063797440669),(1604,1720545485649223727),(1605,1026904284836732952),(1606,6383334645262242160775),(1607,1040450275608019076),(1608,12987016787981436035104),(1610,1396146124611641369),(1611,12987070831176964505632),(1612,1711436585461653564),(1613,1711436584052072507),(1614,1139547059529613432),(1615,1040450275608092804),(1616,210014908588079),(1617,116558836457556),(1618,10330559509787811454981),(1619,841829755485587614731245502468),(1620,544953148775759880),(1621,9445872497403442266260),(1622,990910129817288852),(1623,1441220604597854240),(1624,108312969494662),(1625,11806479192865621934111),(1626,1441187618108071968),(1627,1035932929870848134),(1628,8117535783463230546077),(1629,7932955736241568268447),(1630,114852565098902885035974693),(1631,1441187618040832017),(1632,210014103388219),(1634,8892371093253319286929),(1635,33853944789827131569438764),(1636,9445746394416597704849),(1637,8117490718327281189009),(1638,1819489987478298665),(1640,72845455265533977341075596),(1641,117110136520861),(1642,7895918079571503816727),(1644,136903762026583),(1648,1139540462862188716),(1649,27179884620),(1652,4612230989719984816164),(1653,26575904844),(1654,1035953268821663768),(1655,8486515701484524347494),(1656,4132561619850535206916),(1657,8302021240249244057760),(1658,11437445232199360462895),(1659,51509674068472335329081600336944316420),(1660,7674638256168252850309),(1661,11806208974138261053457),(1662,12544240884268098854917),(1663,14020088513050138124341),(1664,123709890928846),(1665,1396146124611772423),(1666,1139547611433017560),(1667,1139543212379906212),(1668,557139516568425717738950090902),(1669,41210611658986027038033772959908438164),(1670,114856402354971225879183420),(1671,1085493418036592804),(1672,1031448573777092741),(1673,210014103363639),(1675,1139543209829392544),(1676,8052884153005523859052699559600149),(1677,972865490711117959),(1678,7969961830872547229830),(1679,1139548160047939757),(1680,1085493419445756077),(1681,1121527164602957921),(1682,129757876101284),(1683,129757876101316),(1684,127008961830981),(1685,824246153117843588),(1686,100615985488004),(1687,9076770979996407218326),(1689,1121527164602982497),(1690,74357719596934550942761128),(1691,4612231013362437890068),(1692,1035925232349929606),(1693,1153060608667295957),(1694,68727597809726),(1695,186923084324884),(1696,12617964804669589348377),(1697,4612231007312170688537),(1698,1013427027301343385),(1699,8855391987228580683805),(1700,14093857468346309992470),(1701,544969643463712790),(1702,9224493560170953719986),(1703,1387141674270367764),(1704,1396151622304178198),(1705,990910679573217413),(1708,108314043252870),(1709,10330613566177009647636),(1710,139104060465372),(1711,12544222866020157857817),(1713,139096341798996),(1714,140754468741339),(1715,1080981566434091094),(1716,11806353092076122857501),(1717,11806353092075787296797),(1718,125906229469332),(1719,3539065),(1720,16980295765),(1721,11363577191111095369757),(1723,8523368657784918950023),(1724,9445746396066469290144),(1725,1153060607123431581),(1726,1139548160517644445),(1727,37783101318059662709833774),(1728,1139534413736353951),(1729,27203708975708465048772612),(1730,36875853429412795251048468),(1731,1121520016703504534),(1732,140754200355032),(1733,16711876819),(1734,19647332235249081641074710),(1735,136904298922177),(1736,136904298733721),(1739,1950087779065298964),(1740,1108004270019068039),(1741,972895730904801415),(1742,17181909207),(1743,8449599695888791535749),(1744,9076766458802244731033),(1745,1139543212245663908),(1746,1139543212782297220),(1748,9076766473647597731975),(1749,1139528917520195737),(1750,869291496649785503),(1751,11363757329598631878676),(1752,10330469437794794242065),(1755,105180088500217490172379164),(1756,11806208975238779346969),(1757,544953148775776264),(1758,1441187618913247257),(1760,711647910324084761),(1761,968373436022988947),(1763,127008962543780),(1765,1441187618913443888),(1766,9445746394416664813721),(1767,11437373174605322559513),(1768,15680241429891399680048),(1770,72845344589573134576918664),(1771,66498188870676753547427984),(1772,16644964580),(1774,1108005919353659542),(1776,1002760449472315026431040233493),(1777,1035944473803038804),(1779,972885831676248197),(1781,118211795673241),(1782,139103322153080),(1783,139105000063069),(1784,1837521980522930254),(1786,1139529467276009619),(1788,11806479192865823432736),(1789,136903627563161),(1790,9445818456958303469725),(1791,131957436039345),(1792,7932924204995587580049),(1794,3320765255824324354092),(1799,15385147560759206117436),(1800,8301967165713808564359),(1802,614085967227608350223638904980),(1803,1013428126947205273),(1804,15385147558008279416877),(1805,1117018066275450921),(1806,14462751817976295047214),(1809,544953148775776276),(1811,14020088513048997437500),(1812,72846082459332233862955144),(1813,37781330218940160975044630),(1814,9335065917328211648672),(1815,1035953273653952553),(1817,945819438794835188149022736428),(1818,549495783079452719),(1819,1400686561704026167),(1821,567044848352715553701045698645),(1822,136904298897601),(1823,1711436585125814331),(1824,869291496649777305),(1825,767611684168060962188527058950),(1826,609138741169542762573115752581),(1827,1824004580007124998),(1828,1153027619962527904),(1830,15302197369),(1833,1130524467044843668),(1834,8892344074404938391697),(1835,10330469431197724491796),(1838,1153054011194450085),(1839,136905372475575),(1840,114859759342613973703311405),(1841,1139543211977056432),(1842,9445818456959041609873),(1843,1139534415213011092),(1844,125357547167876),(1845,8302007727800892760212),(1846,9298289548613520146631),(1848,15436415097),(1850,1076479072627450006),(1851,15237573608719084118071),(1853,139104932995287),(1855,1396149423549374502),(1856,9335174029560744116308),(1857,10330568524683177787400),(1858,1153060609002799277),(1859,1040450275608510671),(1861,6896328780477671077391603794493444),(1863,15385147574503101579341),(1865,7969961813278951940243),(1866,8301994206003068993669),(1867,16107995257),(1868,1139534415213011140),(1869,1801487135586017298),(1870,14020088513049064382509),(1871,6288235297788053268561628361850898),(1872,9187491959239500570760),(1873,1153060609002872996),(1874,391854952915779628),(1875,11363433067675876753413),(1876,123709689569425),(1877,65287897906426778783719557),(1878,1040432130780553366),(1879,210469454010749894714980565017),(1880,419242000169142919526458906160229339176966),(1881,1040457421293019302),(1882,139104932864215),(1883,118761685704851),(1884,77380587570810235804811420),(1886,96768366002309),(1887,7822239241351682293785),(1889,954848886466486293),(1890,77379554481079565961142425),(1891,8744747577974843482260),(1894,16108011641),(1895,6287856498715276697081468565250101),(1896,1040455773166313607),(1897,11363757328497979400217),(1898,2535452245765937192140834678652932),(1899,124807321968794),(1900,11437373172956055117849),(1902,117661570228361),(1903,77682782186268939932614833),(1904,1108016365720846471),(1905,972865490711109768),(1906,968380035039019167),(1908,1860055373164896318),(1910,10330559516384411435016),(1911,1720442132025958439),(1912,7969952794534355206277),(1915,8080646798916378140820),(1916,7969961814378463568008),(1917,132506252222623),(1919,13909236883231651323929),(1921,1139534415213011077),(1922,1441187618107940889),(1923,8302007711304795758728),(1925,7969952812676565639318),(1926,1842007985816510510),(1927,990910679572979859),(1928,4612122914324849532953),(1930,11806353092076257017881),(1931,30225285519868054475153412),(1932,1711436585126027349),(1933,968378385771577497),(1934,16577372324),(1935,1441249191900143648),(1937,1040455223410417817),(1938,68915892971987167645597828),(1940,37783101291024319976538160),(1941,17531453733450004876681220),(1942,1387177408666705956),(1943,1396149973305188390),(1944,8302003224201131188381),(1945,33853944789819433645621292),(1946,210014103412795),(1947,56494056015493838975226503056536420356),(1948,2324564503104732889116),(1950,9445746396065931976861),(1951,1459221259950268453),(1953,30829748429675369062522886),(1954,222105711403052),(1955,15385147574503235821645),(1956,8412526042313250906278),(1957,1153054008711307421),(1958,8117454689530262225029),(1959,1072075721353374567144484126761),(1960,9445746396615620690065),(1961,63475357754257671850197139),(1962,102770058298488782395449373),(1963,1040449725718380697),(1964,10330568516986596392967),(1966,1012738319093439253095324467204),(1967,14020088513049668362285),(1968,563016480049553468),(1970,100617461932185),(1971,123709890871453),(1973,10330361342607443001351),(1974,981896879624298639),(1975,1720442135247331383),(1976,118209782268051),(1977,7121204408210355814535),(1978,7870337527507329603326250598998020),(1979,8892402623948269338766),(1980,1040450275608510614),(1981,1139543211641413806),(1982,1139543212245614785),(1983,106115691372716),(1984,9076667379610442629270),(1985,131957436039359),(1986,19647295310230786880356356),(1989,139103052759068),(1990,1783461190794838047),(1991,869283249036984348),(1993,855784545857036423),(1994,1819489987813892140),(1995,81917106159640),(1997,15435964457),(2000,93394131746692323263086636),(2001,7121298989300491460763),(2004,8322211925),(2005,1387176309222187044),(2007,1819489987679658030),(2008,16108011561),(2009,9335137989766462029984),(2011,810733705034899477),(2012,10330320810210796642311),(2017,125906363785385),(2018,105015642783903),(2020,99516339626118),(2021,6678405983748827086872),(2024,66497340320449363042345108),(2025,77380587498735597859897489),(2029,16108011688),(2034,1842018978516606982),(2035,1720442135448633391),(2037,11363685274753373192237),(2038,1000371018179327175831755169845),(2040,9335137992517053178016),(2041,14094753691269427855407),(2046,8302007711304795758740),(2047,9076879075184429351078),(2050,136905372737719),(2051,7822243731756700311687),(2053,247614305129878419112022188052),(2055,9076883578784056729766),(2057,93997672215712058747043860),(2060,58035154753570136309022862),(2062,869299193499590801),(2066,1040427732532756625),(2067,79169199546393),(2070,1026943868463743017),(2071,1112515016270454948),(2072,12483657775),(2073,76171182104325592301797508),(2074,136905372737689),(2075,9445854487954815623337),(2076,125908309942441),(2077,74357830277398993468489897),(2078,139103322218702),(2079,71946493673769882459112421467768373254),(2080,1026943871618064480),(2081,126033652911562739270451205),(2083,9076694401208206639236),(2084,1035927981732978822),(2087,37782363340203724858834988),(2089,12987016787981905371153),(2094,1153027619022962847),(2095,3136239256746529644569),(2096,68915413338628502156787877),(2097,1040457420286337199),(2099,6247705145133200958469876819853316),(2101,72846303851796762539057302),(2108,1950091627557322772),(2109,1121523316176773159),(2110,12544240880419606929428),(2111,11275133029),(2113,140750441807935),(2115,1294423),(2117,1080989269927862368),(2118,1835095),(2119,1153060608197492909),(2121,11363577191111229612061),(2129,1035951070872805472),(2133,1080947480365178904),(2135,1121496920583045144),(2138,15436030053),(2141,15033679959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693017 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f6c6ff86191e91 0xe4a186c30d0737 0x3d3a20ac38f17e6 0x113c326442f86aa) (w 0x2b2442b82c3062e 0x153424184a50f6e 0x225c55286f90e32 0xd54372842f1116)) (q (w 0x88c64742c387aa 0x112668e891a8447 0x323a227c3dd1da9 0x113a111c22302b2) (w 0x3bda078c0f10206 0xfd4161444f89d6 0x114e34787328587 0x246a239cba91b8d))) (q (q (w 0xfd400444858702 0x1bb42c4870e8913 0x13be6b8895a89ab 0x10ea281c14519a9) (w 0x1b9446d893f07b6 0x151623081308a27 0x40ca2a3c4a91091 0x15362f182971c8a)) (q (w 0x39b437982cf1a69 0x40cc1b184711a9a 0xe243b685e3001e 0x135a2a7c6c90012) (w 0x135e57081cf010a 0x32945328c911599 0x1df44fc85b318ea 0x1f8c3f387eb1352)))) (q (q (q (w 0x87c19285ad1e2a 0x255c4a6895107ea 0x240ea893b120e 0xe4c83d8d408b47) (w 0x225c44987d11052 0x7540a283f51ede 0x31fc44b45a58012 0x5141fa8f6f0b4a)) (q (w 0x150a2d2c00903aa 0x2b2c0ea817b178e 0x11ce2f184728b57 0x17a649e80d5127d) (w 0x75c28985a501b5 0x39b427a8d4d06fa 0x126c239800d03ee 0x14c3338f8308e2))) (q (q (w 0x153428d8057095e 0x1eac372876d052e 0x1c742e785cb12b6 0x1b242a185ab1602) (w 0x7540bd80090712 0x2b2c0da8acb1236 0x1a9c71b838e801b 0x2c82029c3f50d5e)) (q (w 0x27f463a8a65194a 0x1fb43e88781195e 0x98481240db87ea 0x28147e4800f1436) (w 0x1e3c0ea429798ca 0x28da1bec2011596 0x16dc71f8fe71ebe 0x225c37283f50b76))))) (q (q (q (q (w 0x1f2c3e889b11342 0x2cd431a8907008a 0x2f1c00481d512ae 0x1b6a238c94f1276) (w 0x1b24238895b0e3a 0x804006837d12a6 0x3656581a5129a 0x49c0898291001d)) (q (w 0xc3c60b8a1b1ffe 0x9b45848386834b 0x1db428c84610a9e 0x36062800c86fb) (w 0xe24364837d0a85 0x2b2c0ea817b0012 0x178c172800d0b86 0x31648d8b010e3e))) (q (q (w 0x10342198bff1441 0x30342c3437d8456 0x3c167832d0d86 0x49451f8a1b0702) (w 0x1b2417281a504c2 0x3c1488544834b 0xafc0248c5a859f 0x150a172c29108c2)) (q (w 0xe060928fc91da2 0xafc76e846115e1 0xc1c33d8ebd0c42 0xc1e1c08a1b0516) (w 0x2b2c1318b3d0f55 0x2d9c56543819236 0x241a1c3c94d001a 0x3448d81d5010e)))) (q (q (q (w 0xf6406d8896810f 0xfd437289d10e32 0x126e2d8800c88e3 0x241c699866708e1) (w 0x87c004856b010e 0xe1c569895b03aa 0x3a238c49b001a 0x23c44cd8a3f03c6)) (q (w 0x11c44e885b51892 0x5ec004821f0a86 0x15ac2e1891b03aa 0x2b2c27b8ad312b6) (w 0x28ec49d800d070e 0x5ec0d2854283c7 0x342e18acb03aa 0x101c55841a59236))) (q (q (w 0x6041a2805d0b0e 0x116482981411146 0x22243c089ff13f2 0x3dc478888b110e) (w 0x84c2da86f70b66 0x235c59a8953129a 0xe040ea8009013e 0x246c36d87330dca)) (q (w 0x1a0400685c30d92 0x1cf207bc6f503c6 0x1aec361891906fa 0x6944cd800f1da2) (w 0x170c07b8733147e 0x2b2c24d8b2b001a 0x1bd4364891b0db6 0x2eba07bc1e30d02)))))) (q (q (q (q (q (w 0x24ec1928c4905ba 0x235c4a680c50426 0x7540f186f5120e 0x27c07b80870bce) (w 0x34565849b1656 0x29946528c588303 0x3c543f3877d09f6 0x69610f87b71f2a)) (q (w 0x12f43228dd11081 0x1fb478a42dd9922 0x1edc0d28f951046 0x87c192839505ba) (w 0x78c48380c51276 0x179c00481d51656 0x3dc0438d330cce 0x696565849b001a))) (q (q (w 0x1fcc34584451829 0x26412587630562 0x11c23a82fd08e6 0xe4c1038451095e) (w 0x18413d8a6518f6 0x1b2401c80010282 0x178c2f380090712 0x3dc48380871a66)) (q (w 0x13842a584690936 0x1dec3e581a50dce 0x75441e90530f4a 0x3a2a023c00d03c6) (w 0x29bc030c0ed01f6 0xf8c1f88a9a8133 0x1d02076c7dd0f66 0x1d0c1ae81370aa2)))) (q (q (q (w 0x344c00442b181da 0x19401242dd8cce 0x3b43b080830562 0x391c125846920a6) (w 0x17f421f82dd01da 0x1bec31f86471a4e 0x207c53488891e32 0x224402380991032)) (q (w 0x7540f187e5107a 0x34cc2f185e70012 0x6040df800d010e 0x11a424d80f7120e) (w 0x960d286e709c2 0x26c41548d291e31 0x340d2802513e6 0x16cc24d80f7010e))) (q (q (w 0x2cac4a64025801a 0x11c2b58024808f 0x960068acb0936 0xc8418d86891c65) (w 0x32442e48a250b66 0x20f43f2821f0b5a 0x243648b2f1122 0x256c0f1800d03aa)) (q (w 0x3142d14065804a 0x1a0400685c3010e 0x13dc4ad80d503c6 0x314c0294083804a) (w 0x219428084fd0882 0x5ec6918667060e 0x24ec00686c90b86 0x33f448d800917ea))))) (q (q (q (q (w 0x256c03289f303aa 0x13f2043cacb004a 0x2f5c14b805310ca 0x5ec2da8ceb11e2) (w 0x39c1258c1880a7 0x190c2208a010bee 0x363204cc5dd097a 0x19ac5eb88d70272)) (q (w 0x14c6758ce3052e 0x13f464086af11e2 0x21c3618099169a 0xfd467e89fb1146) (w 0xb9c49d8953043e 0x27cc428808317ea 0x246c0ea800900ca 0x13dc4ad81e3001a))) (q (q (w 0x942774053804a 0x16c4023405380a6 0x14e0068acb00a6 0x2b2c2d88083008d) (w 0x11bc6ff4065801a 0x96c17286610107 0xb3c35d8c170e1e 0x28fc579899b1da2)) (q (w 0x7540bd854311ae 0x78c2af86810b86 0x14c00680470ada 0x2b2c0328b2b15be) (w 0x256c00685b11236 0x16a4691400d804a 0x296c23a8bb70cea 0x4cc1e988d715ba)))) (q (q (q (w 0x417c4d78b0711e2 0x1c6c49d821f0912 0xd543648681029e 0x13c02380fd1656) (w 0x340ea817b06da 0x9629989510012 0x1dfc1938eb10311 0x1f2c3e78abf14ae)) (q (w 0xd5462d839704ee 0x4dc09980fd090e 0x14e1fa89af0282 0x329a032cb2b0b45) (w 0x19ac2d982570b8a 0x3d0c52b89f30e92 0x289455f87e50fd2 0x1c3c31f8303062a))) (q (q (w 0x254c1cd8d230d76 0x3f4243836d0c0a 0x255c1aa8eaf078e 0x87c1fa89af0282) (w 0x2340ea8009001a 0x2b9c0dc40878542 0x3ffc6ff8f830622 0x19404385e31a66)) (q (w 0x2edc23084750b42 0x235c56e8053011a 0x26bc47883d30266 0x87c1fa905f1d5e) (w 0x2cac1aa86c91276 0x341b6804f008e 0x255c00481d502f6 0x2fd42998951004a))))))) (q (q (q (q (q (q (w 0x341b686f504ea 0x2c1a012c1d502f6 0xbbc7ff404f878e 0x14e30282771e86) (w 0xfda012c0251595 0x844083406586d2 0x1b9471b8d50810f 0x26651d893a811b)) (q (w 0x1c3c383b71529 0x4f409b81410026 0x6240c18a87038a 0x15cc3e2877f0f16) (w 0x241aa81dd07be 0x754109800d01ea 0x4e012895a800f 0x316012800712b5))) (q (q (w 0x1cac2458cc908e9 0x257445285331bba 0x2542076c93d12be 0x2ecc26e894f1b0e) (w 0x4cc0fd821101da 0x1b243e081850312 0x7743e2877f01ea 0xd5401280c512b6)) (q (w 0x3b60ea8009001a 0xed403387a315c9 0x1e140d38081058e 0x2f5c0e281c70ebe) (w 0x3d409e814102fe 0x1e2c3df89a907be 0x19e1aa81dd0f8a 0x24ec4a986411475)))) (q (q (q (w 0x18fc69380671cae 0x138c21f80190dfe 0x2ecc28086a709c2 0x1dfc07a86050af2) (w 0xd540ee87c514d2 0x19e0ea8009001a 0x25745e780871279 0x256c076806712be)) (q (w 0x240068025018a 0x3404562406783aa 0x24fa040c4e91d0e 0x2046c4872b010e) (w 0x19c00681d50012 0x206012895b12a2 0x20429c852f12d5 0x1c4ba408180ce))) (q (q (w 0x19c5bc8081004a 0x19e1d48c96800f 0x340ea8f111275 0x2de449e40818026) (w 0x92c54e40878102 0x341aa84530bfa 0x2c0401285e30012 0xf540ea821f0b86)) (q (w 0x34cc009800d010e 0x2c142f88032818b 0x75410f800906aa 0x2584244800d07aa) (w 0x79c2af89d08067 0xcc2448b0701ce 0x21c10f83d5018a 0x75400483550102))))) (q (q (q (q (w 0x28ea019c00d0026 0x2d82040c953017a 0x21e07e856b166a 0x23cc7d1822b03e9) (w 0xfa404380bd91b2 0x26a43e888970e32 0x7e2043c5b50dca 0x31646c88f31f46)) (q (w 0x3134076c3dd0f5d 0x3c0088bd7018a 0xffc1fe852b09e2 0xe44572813307d2) (w 0x12cc3108277010e 0x5ec768830d176e 0x16d42e1835506da 0x32f428040c58cce))) (q (q (w 0x27cc4d8886b167e 0xf40c2877b14ae 0x1ebc7a187970002 0x15ac62683dd01fa) (w 0xffc1fe80bd0dca 0x4cc1c7839107d2 0x18142598c5b010e 0x199c15085b506aa)) (q (w 0x2f6830830e810f 0x21c0e58dff0596 0x1b2406286130c2a 0x341b681d50012) (w 0x21e5658b790026 0xb2c145832d0179 0x1d4c4458b64817b 0x92c4a6856b0f4e)))) (q (q (q (w 0x3c9403c83450572 0x1b941aa836d02f6 0x2ac0fb88f0818b 0x3af41a2842d0862) (w 0x4c428e8461018a 0x2ae1b680bd0b6a 0xa432f84971d8d 0x97404782c105da)) (q (w 0xce45b78ae48053 0x2d84115837d1352 0x15ac5a88b3511e2 0x1aec2da835501fa) (w 0x5a4295408f8d86 0xdf419c8029001e 0x23c46c88f30456 0x2ac13b86170522))) (q (q (w 0x1b0436186bb0b6a 0xb0401382ec8053 0x78476b402784ba 0x9c159840d0866) (w 0x1b042958169001e 0x7a425a40278522 0x10b451084d91dae 0x4c4013852b068a)) (q (w 0xa42378bb70cbe 0x1b240438d230d82 0x23c456585c302f6 0x4c004800d0b6a) (w 0x2c040128b7903aa 0x17f2013c08104d6 0x178c006836d06de 0x92c6cb888a8053)))))) (q (q (q (q (q (w 0x1b9431f8b1b0dee 0x178c00483550052 0x340ea80fd1a66 0x20c21940298ad6) (w 0x97c1159033081a 0x16d458d88f115a2 0x178c01280290dca 0x75407e86811a66)) (q (w 0x25342b5800d1476 0xcc5bc802711ae 0x253c10080070026 0xe4417b8f42800f) (w 0x26b40c187791352 0x4e1aa800501d6 0x1b6a013c5b1000d 0x1a1456040298e56))) (q (q (w 0xf5462e8dcf011a 0xa449d86e5028a 0x24364802712a2 0x256c003800d03aa) (w 0x3fac37c4025804a 0x34643d7402987ba 0xce1aa87471a9e 0x1c9c5e181e51299)) (q (w 0x28ec4ab89511276 0x243648605004e 0x94003800d03aa 0x1b8429c894c800f) (w 0x28bc49440098e56 0x164c6c58c86801b 0x35c44a640258a72 0x20630f8eb5004f)))) (q (q (q (w 0x24ec1e084c31251 0x255434087271476 0x170c36a89df000e 0x253c06a895b0dca) (w 0x20e29c894d0a66 0x26c4630843f1835 0xf5444b88910ea6 0x2b6406e84fe810f)) (q (w 0x3c75280110c8e 0x36141ab86b502ce 0xf5437284df0bba 0x3cfc0de408f8b76) (w 0x3cd46bf87f50902 0x3e4c2dd8b69011e 0x21c4dd83e907f2 0x3f45a285650aea))) (q (q (w 0x16f447884190cd2 0x130c494862712a6 0x3f0c48d894d0dca 0x189c4a984c31252) (w 0x1b944a6800712aa 0x3f48098044810f 0x40dc494891b028a 0x24ec39589530782)) (q (w 0x256c0418957010e 0x14cc4a7894d01aa 0x14e42e186d513be 0x255404189570c4e) (w 0x2c444ad4045800e 0x364404089571276 0x1c4aa811f206a 0x20e0228a2f1252))))) (q (q (q (q (w 0x1cac4a780871275 0x1b844ab895b0d96 0x1145f680810dbe 0x36e2043c0831176) (w 0x1fb401288d71892 0x19a47b783f5112e 0x25540228bed12ae 0x187c4ad86e5000e)) (q (w 0x96022800d010e 0x9448d8b110019 0x2fb44ab800712aa 0x21c30f895b008a) (w 0x946c7893a804b 0x20c45d4025808a 0x164c0884025804a 0x325420087cc808b))) (q (q (w 0x21e31389708107 0x246a047c3f51c55 0x17d428040ab98aa 0x39c42aa8e4c817b) (w 0x3761a78f7c818b 0x270207bc84d1e89 0x21ec43787d113a6 0x7fc4e8411187ea)) (q (w 0x4e6484891a8263 0x246a0a7c3f311d5 0x133453c4125824a 0x193c4f38d2682ff) (w 0x69627c8e0e8303 0x2c9208bc1171235 0x314448d41a787aa 0x6f61178eaa8373)))) (q (q (q (w 0x246a0e2c3631235 0x1c9c5e141cb8e9a 0x7863918e8483ab 0x78e10880f5116d) (w 0x10a467f82d51f55 0x2e0a0f2c3d10bb6 0xbe46c802f013a 0x7a6411888b163d)) (q (w 0x15e40f4878d038d 0x7d612d891a838f 0x246a0fcc37f1235 0x20fc48d42018706) (w 0x96e4cb891a845f 0x246a090c1211235 0x42c48d410f821e 0x44e089891a8217))) (q (q (w 0x246a08dc11b1235 0x98448d4127824e 0x9861af891a84bb 0x246a148c3611235) (w 0x9a448d426384c6 0x9b6136891a84d3 0x246a137c36d04dd 0x2d5c48d429794ce)) (q (w 0xac657b891a8553 0x246a070c36d01c1 0x304448d42b3980a 0xb3e5dd891a858f) (w 0x246a16ecc291235 0x319448d42e5982e 0xbde5a9891a85cf 0x246a17ecc4f1235)))))))) (q (q (q (q (q (q (q (w 0x32e448d43039096 0xc362d3891a860f 0x246a187cc791235 0x334c48d43119956) (w 0xd76521891a8643 0x246a139c2731235 0x35b448d435f8f86 0xd8e6ac891a86c3)) (q (w 0x246a1b4c9e31235 0x273c48d436f9b86 0xdfe523891a86fb 0x246a1c0ca1d1235) (w 0x3a4c48d43839332 0xe566bd891a870f 0x246a1cdc36d1d7d 0x30c448d43a99e3a))) (q (q (w 0xede7b2891a876b 0x3eda1f1cc331235 0x3f2c48d43f786da 0x10a651f891a880f) (w 0x246a216cfc31235 0x303c48d44319c5a 0x114e5fb891a888b 0x246a22ccbef1235)) (q (w 0x40e448d4469a05e 0x11ce48c891a88e3 0x4a2240c7691235 0x3c3c48d412986da) (w 0x125e520891a8913 0x246a24dcd811235 0x348448d44b39036 0x130e7e4891a896b)))) (q (q (q (w 0x246a26cc7ad1235 0x1f1c48d43018602 0x13d63fb891a89c3 0x246a1d8c3b11235) (w 0x342c48d44f990ce 0x144e4d1891a89f7 0x246a175c2eb1235 0x83c48d40918122)) (q (w 0x1466531891a841f 0x246a13ac36d04e9 0xbc48d436d9662 0x110c53e8256805f) (w 0x13fc35787a68887 0x6600c80170a37 0x14764b3800712c5 0x25ca295cca312b9))) (q (q (w 0x5047b54543984a 0x152e4d08a368a8b 0x1b9438c84a50b81 0x153e5eb81848a9b) (w 0x1546081824f1445 0x21c4081904306f5 0x77a2c3c87b0ea6 0x228479541df9a7e)) (q (w 0x3a9a2d0c3550722 0xff42d045a381f2 0x936127824d15ca 0x93e140831b157d) (w 0x338c6f8839d1921 0x3ebc78687430b66 0x26bc75781370282 0x3fc06a88f28503))))) (q (q (q (q (w 0x169614882008b43 0x30a2d3c53b0fe1 0x26c405f40c38796 0x1b942dc40bf94ae) (w 0x16e61168dfc8b57 0x3a622e2c82d0dad 0x107620e8f031b4a 0x8022e5c63900f9)) (q (w 0x11f45d145cf8d72 0x11f6372856b0a02 0x27cc5af8c6b1745 0x17763aa88e48bb7) (w 0x6a2f5c5bf1739 0x123c195809b097e 0x1f5c3dc876519d6 0x3d0a00dc4e70fa6))) (q (q (w 0x1d4c162903f07a2 0xd541e98d8c8137 0x33fc241864c858b 0x28da273c3d50df6) (w 0x1c8c4fb45f78b66 0x18561a982008c27 0x185e4c98a171735 0xe162b58385034d)) (q (w 0x15ac0d383d50349 0x186608b81a0834b 0x346a30dc2e51611 0x164c4bf46358a82) (w 0x1722320c3d51016 0x24b210bc4c1042e 0x11d2260c4090a06 0x26c468644eb89d6)))) (q (q (q (w 0x190e31f88168a07 0x108c43889b101ed 0x3de36b887b0fda 0x158c16c8caf0bed) (w 0x87c7f989f50ade 0x1b941ea8aa519fe 0x21bc4e9887b0fda 0x222c5d042d98dae)) (q (w 0x158e37287531f42 0x2e922b7c3c704e1 0x413c7b045f789a6 0xb5456b465f946e) (w 0x6960d28a0885ab 0x17f421f824b0a35 0x140228dc0fd0bf6 0x3f415d417982f2))) (q (q (w 0x17442f0833e8577 0x1f62290c6bd0a42 0x5041c5839304fe 0x2b9402189c684ff) (w 0x140423c887c8717 0x17865aa820088f3 0xe62330c6cb1a09 0x40c221439986aa)) (q (w 0x110e2ca8a588207 0x2932005c00b02e9 0xe4413b8313065a 0x26b43bc83e91352) (w 0x196c37782d10306 0x1c9469d870d0c3e 0xe24260859106aa 0x148a0bac23903f6)))))) (q (q (q (q (q (w 0x5d478183138252 0x131c25684ab0952 0x175412189830ba2 0x5d607387250b22) (w 0x11bc0ba88390299 0x164442187250b22 0x14e44ac414d8e4a 0x5342968b75029a)) (q (w 0x14342548312829b 0x13a429682ff0ba2 0x232407f88bf1e06 0x16444c1814d0c3e) (w 0xab4013414d8e4a 0x3272013c8bb029a 0x2562040c14d0102 0x26e2040c0811d6a))) (q (q (w 0x30ba012c007004a 0x320c74b80410cea 0xbfe2878a4c82eb 0xc4e36a82390c26) (w 0x90c101858d0bad 0x23c41cd881d0b32 0x9c040894d0626 0x9e3928389029a)) (q (w 0xbfa040cc2111e1 0x184c06a894f1d6a 0x3ad44ac80810472 0x398a040c0d5129e) (w 0x142c23a8e970082 0x253c274852d1aca 0x1066f6872501fe 0x253c15680811175)))) (q (q (q (w 0x9c020894d01aa 0x29dc07083aa804f 0x3b0c1fb88bc8083 0x1114515852a8103) (w 0xab41238d710936 0x17e470d414d804e 0x10c44838d3b0cb6 0x8e420f85390a5a)) (q (w 0x80e39280270b22 0x103421c8fd30375 0x1c3437683950406 0x8e421887250b22) (w 0x1c9411c8335004e 0x3fc30f8c248377 0x6ee4a681bb129e 0x14b42448d99001d))) (q (q (w 0x1acc35e81bb1e06 0x1c944a685910e1a 0x3a1c29041bb804e 0x3762101c6bd0d66) (w 0x1c9438884750cb2 0xbfc32a847485ff 0x2f3c38687110406 0x1212101c7251aca)) (q (w 0x302c13942ff838a 0x39d454085250d66 0x9c27882ff01ae 0x80c2ca8475098e) (w 0x121206bc7251aca 0x4ac007845d130a 0x6ec27b802701ae 0x80c2ca84750b32))))) (q (q (q (q (w 0x35e0a687251aca 0x1a8a095c25d16d9 0x35c0058e75041e 0x5341c48475098e) (w 0x16543928d65004e 0x2f8c81e400b8406 0x80c392800b0472 0x2c5e78a4c8017)) (q (w 0x256423881748017 0x80c2ca84750016 0x2f3c27b87251aca 0xafa005c1bb004e) (w 0x28845768079164e 0x1afc37784730156 0x1734229870d187e 0x1c9421882430492))) (q (q (w 0x5340dd802709ee 0x2f3c4ac400b8016 0x241c0628c4a81af 0x161423a80d70016) (w 0x193c52640c58b2a 0x35c06287111c9a 0x253c3928bcf0016 0x2b92005c1bb01aa)) (q (w 0xffc4d489d31dde 0x2c543a1836a818b 0x10a4055800e81ab 0x3a0a6cf9304c2) (w 0x5d6483807300da 0x1bea03ec63300f9 0x10b448341bb961a 0x83e3738e268407)))) (q (q (q (w 0x9ce0d4822b03e5 0xeea17fc3f51059 0x390a189c1370282 0xc4c5748eed007a) (w 0xcd643587930f3a 0xdae04f8b4f11cd 0x211c18987531ee9 0x19e07e85c900ce)) (q (w 0x24bc49580151259 0x11d41208d0e872b 0xcd61aa83348737 0x24b20f9c22703e5) (w 0xa021ddc00b025a 0x87c1aa824f07ea 0xa0639f86d6849f 0x26c443d87ed0e01))) (q (q (w 0xfde43c89f910e2 0x3dc0618ca11969 0xaac2d687b708da 0x21ec3f686e50442) (w 0x21e44fc886f13a6 0xd8c16340c38dae 0xe0469740f79456 0x28ac0b1819d009a)) (q (w 0x241a155c0f70a62 0xacc0d042c18582 0x46c4a882470a6a 0x27bc2924363929e) (w 0x42c542838109e2 0xd8e4a78363001e 0x241a20fc6c30909 0x3074604426384c6))))))) (q (q (q (q (q (q (w 0x241c0268be11022 0x14d40b1819f00de 0xd8c4a880d7048e 0x3dc2264363929e) (w 0x34942ff8651005a 0x30242f186cf181a 0xb631c89571022 0x3de08581c50401)) (q (w 0xdba016c02d120d 0x3c0e284f10786 0x30242f186cf181a 0x253c016802b1022) (w 0x3022016c6f5120e 0x140421f88111a4e 0x1b5c31f887113e6 0x28ac04f80e716be))) (q (q (w 0x28ac4a68363022e 0x57c39e4431920e 0xb4218818b032e 0x23f2016c363129e) (w 0x9b41d8418b8b6a 0x37606e8c088763 0xaac48388111896 0xb64a7802d12b6)) (q (w 0x1cf2155c4711d2d 0xb41a382971c82 0x3104007429786c6 0x64c0c681950702) (w 0x320a0c6c07500de 0x10cc0fa83bd2076 0xd1c1c08b6d083e 0x634085830306de)))) (q (q (q (w 0xa5c03a806f001e 0x235a085c94f005a 0xaaa0c6c94d0ada 0xb6016810b0706) (w 0x1c085c62712a9 0xb44ac419392a6 0x16c4016c94f05c2 0xaae726897d052f)) (q (w 0xb428a838309f5 0x3c07f86348607 0x10dc14889ab0e5e 0x9a428984851c82) (w 0xb428a82310556 0x3852155c30316da 0x8c4155849702aa 0x3b7a155c02d0a2a))) (q (q (w 0x10dc2a080ff05ee 0xacc2068e410342 0x8c415580910762 0x2564181802d0a2a) (w 0xaae35f84848123 0x25520c5c18b12f5 0x277436f42f7800e 0xa5e1c0829712fa)) (q (w 0xd8451a43039d2e 0x62e14b818b0606 0x150c14bc0151299 0x1212181c02d0a2a) (w 0x145468d819b05fa 0xbf60c58247005a 0xbf429d853f0605 0x7140d9418b8316))))) (q (q (q (q (w 0x1034720800f1442 0xaac0fa812b1ee6 0x2934095c18b16da 0x12141488e490e56) (w 0x6ce0c5823116da 0x244155c0071f61 0x62c09589070366 0x4ac3b780908257)) (q (w 0x42ea048c02d2176 0x24601680910462 0x1cb472482910909 0x2db40958091048e) (w 0x145400a85428123 0x62e00a89588257 0x24401680151459 0x28c2048cd9112b2))) (q (q (w 0x24484641b39bc6 0x1bc483402d805a 0x2466c8908c80df 0x24417ec2e1129d) (w 0xc0e1ef8aa28123 0xd862cb84cd1d89 0x353a17ec5b105f9 0x6ee52b89b10376)) (q (w 0x241a1b1c1190b4d 0x2a3448342bd857a 0xec61ae82008707 0xbb21d7c3af1981) (w 0x12945ce42ed8682 0xef635483419ede 0x108c0f182f31025 0x21ec01d87ed0ea6)))) (q (q (q (w 0x1b5c6548e2313ea 0x26ca0f1c0f507a6 0x318a179c5730426 0x1c4b7441f803e) (w 0x8540ff889c8863 0x23cc00a88fe886f 0x814460444591ea 0x1112226cac711ee)) (q (w 0x14fc29a85dd03fe 0x1c444e44458a76 0x114e466800f042a 0x82400780711135) (w 0x6840ab845303fe 0x1c60fd819b1a36 0x1ac36684370bb9 0x2f840cf83a709c2))) (q (q (w 0x1c4515837d200e 0x1c60fd8261088a 0x229c45880151149 0x28ac2ee8215086f) (w 0x12c1d386cd090a 0x128c0ae826100d6 0x2ef2035c0711c22 0x25cc4c8844589be)) (q (w 0x292c0d98e71193a 0x177410a8437013a 0x65c75080e71456 0x308c251846300d6) (w 0x5740fd82611c22 0x544f7406b80e2 0x25342e189dd0b86 0x1ac1be8ffd0a76)))))) (q (q (q (q (q (w 0x253a035c3b700e2 0x1ac4a84071852e 0x8640bd8f9680d7 0x22ec035c06b1686) (w 0x26020d9c8f1040a 0x7bc23a81c9099e 0x15741cf804b03da 0x72604e86b70d66)) (q (w 0x5452a8ea9005d 0x3f14207894f0752 0x86c21b81c90742 0x43c696800f1176) (w 0x157449183810242 0x7ec35986b70da6 0x6cc36a81bf00d6 0xacc05c81cc805f))) (q (q (w 0x3f1412d80b9810a 0x26020f6c121045e 0x224214800f0096 0x34b412d83a71f8a) (w 0xefa0f6c26103da 0xac40078d2d013a 0x132426784750852 0x1b540fd843703da)) (q (w 0x22ec10d802f0366 0x7b6130832100d6 0x411c5e0887f1c99 0x96c7e2822f06be) (w 0x7b40f7c17105ce 0xbe13081b3005e 0x6ce44c821f1151 0x7b610d82211181)))) (q (q (q (w 0x113413086d303dd 0x428a0f7c06b005e 0x10a40078c8d1846 0x98412d8fc5045e) (w 0x410422884b28567 0xdf65fd908b1422 0xb741be832112bd 0xacc0998d2d0242)) (q (w 0x10b485142b384c2 0x25ac15986d11422 0x6cc0f788bb043e 0x1ac017844d03da) (w 0xaa452a8c38805f 0x4840878089001e 0x2d0c1d38fc5081e 0x9844be86cd0372))) (q (q (w 0x30e464282a883df 0x101c1af8089191a 0x2d0c1d38fc50242 0x87c46486cd0372) (w 0x6fc0fd826103de 0x7b40d9844d005e 0x484242408980d6 0x98422680891a5a)) (q (w 0x3d9c26b408980d6 0x33e429484c9099e 0x3c0508121010a 0x34b409080b8810b) (w 0x6ce10288f08173 0x101c0b985bd117d 0x6fc0d988b5090a 0x7ec04480b904c2))))) (q (q (q (q (w 0x41fc46140b980d6 0x101c00782dd09f2 0x231445a816d02ce 0x232444c80070412) (w 0xbc0df806b04c2 0x2e605c90270172 0x3c455828d20fd 0x3f14090810f06be)) (q (w 0x6e45a188ad074e 0x370445880070d9a 0x2e401782610436 0x241c1af8c8a82db) (w 0x101c45a828d1f8a 0x2d0c10488c5074e 0x226400386cd0372 0x1ac130816d1192))) (q (q (w 0x5b605c802f037e 0xa344838bc52155 0x2d0c46283a7080e 0x98446480070d9a) (w 0x22401781bf00d6 0xa347ed41b38172 0x43c0908007001e 0x1b345a183a7200a)) (q (w 0x43e05c808904c2 0x3f141178429001d 0x34e47a9808483db 0xe840a686b7053a) (w 0x130c0f6825b07c6 0xe840e48380810b 0x323448a414d84b6 0x26240a68fc506be)))) (q (q (q (w 0x43c47f80851846 0x2e40b681b3040a 0x7ec130802f0112 0xbc10888d6805f) (w 0x2542017c06b1176 0x13a46cc800f1e06 0x216390844280d7 0x22649680ff137d)) (q (w 0x3ea205cc67f0d39 0x59c7a9410f939a 0x59e2698704829b 0x3d420b6c2371379) (w 0x30ec7d441b3846e 0x7b67a38fa88393 0x2fa0f7c2310e71 0x1b947f940bf87aa))) (q (q (w 0x6be4e581ae846f 0x4fa12dc0fd2015 0x3ec00c413f843e 0x3ee19c89068033) (w 0x241a14ec33d120d 0xcb448341f583ea 0xc861a289068567 0x241a196c347120d)) (q (w 0xcc448343398692 0x1de03b89068663 0x241a03ac075120d 0x1b4483407380e6) (w 0x97612e890680db 0x241a143c287120d 0xa2c48342898512 0x97e12f89068517))))))))) (q (q (q (q (q (q (q (q (w 0x241a132c265120d 0xae4483428d851a 0xade15b89068573 0xa6a15fc2bf120d) (w 0xa84137429b8542 0x1ee150807a84df 0x4a0b4c16904e5 0xb5c2c04013826e)) (q (w 0x8147828dbd04e7 0x108a150c3f5027a 0x17fa139ca0f04e6 0xba4137433d84c6) (w 0x34f2174c5ff0bf6 0x2af431043458802 0x21cc16c43478da2 0x1e243ed43498dae))) (q (q (w 0xa4c06c437d8436 0xe06650892481b3 0xe4c1ad82fb0779 0x2cc1fb439f871e) (w 0x172425088711362 0xe7a1dbc87913f2 0x1b941fa8f6f1ebe 0x61400b8376873f)) (q (w 0x2af415b43bd81f2 0x97c15b43bf8672 0x3dc400743e3853a 0xfda015c02b07ef) (w 0x1b4c6d043f780ea 0x21ec00b9078880f 0xf4c36b81e31952 0x31b20f1c21101ea)))) (q (q (q (w 0xb4215ac3f1056a 0x962198c29d0662 0x1d3c0a887930006 0x3ebc1e383d10e8a) (w 0xe3c141837506ee 0x1f441aa838d0576 0xf546a741518ea6 0x19442238602871f)) (q (w 0xcb439686a4881f 0x119402b87e0885b 0x10b202bc3471efe 0x2ba2216c4cd0ca2) (w 0x1aac0a28d410c1e 0x1136086819a8887 0x67a229c0751d29 0x113222ecee30ff2))) (q (q (w 0x1bc007444d82ae 0x962237c45d08c7 0x3cb4238c375003e 0x1e543ab83cf06ae) (w 0x122613282b888e7 0x126e14681730741 0xdda254c077033d 0x101a1bbc0eb06b2)) (q (w 0xce416044ab957a 0x178c1328b72895b 0x13062258bac8967 0xcc2264c06f13d1) (w 0x101e20382bf06ca 0xe7a267c44b058d 0x21bc3e889b113a6 0xb721cfc87b10e2))))) (q (q (q (q (w 0x3bc422e42dd8236 0x46c12e8b6c88bb 0x9dc12582b68237 0x1360268d2e89af) (w 0x132162c3f50589 0x2af41fb40498092 0x7141318200809b 0x412415e430d861a)) (q (w 0x225415f43f78582 0x158a27cc3a1074e 0xf0c07244fb8cd2 0x2af415f40e589da) (w 0x8c0108a2889db 0x9c61e782708043 0xc746668f951e5d 0x143e55e8eb28a17))) (q (q (w 0x12b227cc4f90579 0x19bc50144ad80e6 0x37ac75c451387f2 0x78432b82ed0932) (w 0xbb619684351efe 0xb0224cc32d151d 0xa2402582d103ea 0x65475b800e8a43)) (q (w 0xbb20cac06f00ea 0x12641438af51cba 0x3dfa176c6d302ca 0x3c6c15b86bf185a) (w 0x1b4c0ca82ed074e 0x6561968d1702ca 0xa242828049056d 0xa44007870d18de)))) (q (q (q (w 0x2db40fc81270d7e 0x12619682eb0752 0x2a2145c28b201d 0x366c70b812f0616) (w 0x116c7bb85351cca 0x2c09689288153 0x2c096892a825f 0x98c751412d927a)) (q (w 0x9be01b826e85db 0x144180430ba11e 0x98c30145058c9e 0x14a624885d68a47) (w 0x1e2295c2470879 0x148415c45418512 0x150e29d8dcc8a43 0x150c2c785830ba9))) (q (q (w 0x11d22a1c53b048e 0x8e42458d7917c6 0x114c23745638a5a 0x113629d8247089a) (w 0x10d415481f51efd 0xd8423a446f865a 0xd861238be317ca 0x160e12f86531a49)) (q (w 0x161632d825f0bf9 0x16360378075001d 0x7d4154458f86ce 0x16563a182ae8b23) (w 0x5ce146817309c1 0x16522cbcb5b08d9 0xbc45c459598ea 0x98c22c45a7843e)))))) (q (q (q (q (q (w 0x1ba41ad876a8b9b 0x1eec3c187570346 0x8f455d435b8656 0xd5470c85da8ba3) (w 0x1eba2ebc6d710e2 0x4ec09a8759197e 0x1e64833413598fa 0x13f427f85690046)) (q (w 0x9c479980be8277 0x10fc36185e08bb7 0x18fc2f0c6030bfa 0x183e11f86188bf3) (w 0x25fc49c851f11cd 0x21c421f85028c33 0xfda140c6d70502 0x407202cc2bd00b2))) (q (q (w 0x84c2b845038642 0x188423080ac8ae3 0x13e2056cbb50c3a 0x13cc55e8165009a) (w 0x41f409d46218bc6 0x6840aa858c8277 0x68613084aa82ab 0xa2c58485a505a1)) (q (w 0x12ae2f1836d04c6 0x283a2d2c29103f1 0x1edc6368f950162 0x21ec3c084bb08da) (w 0x2c625f821f0dae 0x288a11dc23b1995 0x1ba403f44bb854a 0x5e469b4635879e)))) (q (q (q (w 0x15246cc41798ad6 0xa445a04655801e 0x6f60af81bc8cb3 0x18dc4bc805112ed) (w 0x2f469b465b8c62 0xb7c37b40bd8ad6 0xb446142df952e 0x391c09b8d5a8cd7)) (q (w 0x19ac4a1466f8e86 0x153e2a787ae8cd7 0x27d2338c3d51585 0xca33cc31d07b2) (w 0xfac3a987d107aa 0xf54217403387e2 0xfc60b78da887d7 0x1b40398577039d))) (q (q (w 0xce46ea859d0116 0xf6c2b983b680e7 0xede74d860c839f 0x88a0e7c219039d) (w 0xa8447b42238a62 0x256a2bbc7ed125e 0x53e49488f1029e 0x2ba2306c49f08e9)) (q (w 0x48c6cf467f97ae 0xce01983ea8d0b 0x23721f5c9e71959 0xf541e9897f1b56) (w 0x1a2e7b8858c8d13 0x1262203cabd080e 0x5940cb44998e46 0x32bc06183808d1b))))) (q (q (q (q (w 0x37547b680c88187 0x4240a640c98452 0x8c4309414d89e2 0x32426584748463) (w 0x1a32064c3391baa 0xd9c2c6800f022a 0x456369849b074a 0x1dcc28080210e75)) (q (w 0xd541c58e9f0576 0x97c1604381906e 0x1a341468ab48937 0x6ba309c6d309f2) (w 0x1bc2c68ab509e2 0x24a408a86130822 0x1064478822702be 0x4520d7c8bb0b6a))) (q (q (w 0x59449d823d149e 0x4560d788bb1252 0x138c068813b06ed 0x27cc068c01918ce) (w 0x21c42da803b0ea6 0x1b5c7118ca910f6 0x45407e8515043e 0x2bd4196849a8277)) (q (w 0x2af41438c831d9a 0x4cc02e893b09f2 0x6be07e8e231952 0x23c41bbcabd1dc9) (w 0x104c47844119d9a 0x81c49d8411065a 0x24a436981af03f6 0x235a08ac1150276)))) (q (q (q (w 0x21c43a989f31eaa 0x146a09dc6d710f6 0x3a5a103c64f0bc6 0x10463698ecd0c42) (w 0xb020cac7230329 0x23c412585530b1e 0x256c2da83df06f2 0x235c2b68101032a)) (q (w 0x656208832d0b86 0x65455e868b09d9 0x24ec45d8411065a 0x65608a813b1252) (w 0x1b4c0d7821311ad 0x45409d81951252 0x24443678052822b 0x1b5439a8ecd12b6))) (q (q (w 0x193c6ae8da28277 0x109a0cacc8312b6 0x18147a18c890b8e 0xb6c1e3813b032a) (w 0xd342af8d4f0496 0x2bec1c583810576 0x14541fa83850b6a 0x1d4c3e887ed0b86)) (q (w 0x274c43889f310f6 0x106408a86d710de 0x17478f82c08277 0x87c3d38ca90496) (w 0x1fb41aa813b01fa 0x45436b887b0ea6 0x7ca0d7c93b0277 0x103415982d10356))))))) (q (q (q (q (q (q (w 0x6ae2f185851c82 0x1cbc2b58c1f0701 0x23c40af81ab12b6 0x3b3474b823d0b6a) (w 0x170c28a86d51176 0x27cc43d87530fa2 0xe020d5c6d710e2 0x256c2b585b516de)) (q (w 0x1f4445d823d0932 0x21c44f9887b0ea6 0x6bc0d5832d0dae 0x14020d5c1150a2a) (w 0x1e040108b7b0b8e 0x1d4c07e887113e6 0xcd20d7c6d710f6 0x3b3474b86050bce))) (q (q (w 0x11f41898c3c83e7 0x26c44f9886b0f26 0x1e9c16d80fd10e2 0x7cc3408a0b06aa) (w 0x21ec3e887810ea6 0x137429241f38dae 0x30f427f81330577 0x42d405e85f30d9e)) (q (w 0x1e9c2a481af03e6 0x6ac0bd80fd1416 0x170c36a81bf0276 0x21ec3a987d106aa) (w 0x45436b887113e6 0x1d4c84988d6817b 0x28a209dc6d710f6 0x15b408085011692)))) (q (q (q (w 0x3b3474b88d70bc6 0x21c44f9887b0ea6 0x8c439e41ab8dae 0x6ac45d893b12b6) (w 0xcb421941af8276 0x22cc46a8a1507d2 0x27c55085b50702 0x1f4428a813b035e)) (q (w 0x26c44f9887b0ea6 0x1b5c05e81ab10e2 0x147c46b413b822a 0x253408a80bd0276) (w 0x4561d783e4817b 0x3e1209dc69f08e9 0x22841fa842f0716 0xd5c02741ab8fa2))) (q (q (w 0x28dc32e860c809f 0xa1c16882d30e1e 0xe941d086bf06ca 0x2b741f483ef07f2) (w 0x6be36988f102e2 0x1dc29b815f033d 0x27cc00c41f3844e 0xad43f28bd714ae)) (q (w 0x165c51b82af027e 0x15846f887b716d2 0xf4407e804f0ad2 0x4fe1aa821f1d5e) (w 0x4fa011c02315b1 0x23c209fc3f50b66 0x7ce45d88a303e6 0x1c3a064c2290191))))) (q (q (q (q (w 0x95401142318d7e 0x8e52b8c6106f6 0x37c451b8f0d170a 0x95602785690ac2) (w 0x24a44ab813f06a1 0x284c3718c5e827f 0x9542cb88f105de 0x157c02785b30b6a)) (q (w 0x6ba027c5690ac2 0x3f44a9804f07f6 0x255445d86270cd2 0x1c09f8dfb12ae) (w 0x15842b489591cf6 0x8340f9404f8abe 0x25640278221043e 0x4fe17a8b9c809f))) (q (q (w 0x13c0d7c28f12b1 0x2e7a0f9c18d009f 0x79c6a9853d0252 0x1b2c0f984e90a5e) (w 0x13e2af804f12b2 0x180a094c56b035d 0xa74329825f11d2 0x79e7e28750835f)) (q (w 0x13e027812912b5 0x7ce4ac80071f62 0x17ea106c5370db9 0x1c2435d8da304de) (w 0xbdc4ac42558c9e 0x254c38d825484bf 0x157c38d89030596 0x97c0f9862b12b6)))) (q (q (q (w 0x13e027812912b2 0xada094c6d912bd 0x13c4a841f384ca 0x36c443a8c00809f) (w 0x194466880b884ab 0x2e611484d10116 0x1982027c6ad009d 0x13c4ac426f8a6e)) (q (w 0x16e47f88474809f 0x280a143c721045a 0x303403d428f93a6 0x3594442847480f7) (w 0x12a20bfc72102fe 0x15ac4a5429d848a 0x10347d942af9282 0x36720f0c1e10456))) (q (q (w 0x13c15ac93b0e3e 0xc4e46588bc856f 0xae4160806d196d 0xc8459f824b0a06) (w 0x15ac02386de866b 0x2544365851512b6 0x3a15bc959056e 0x32b21c0c9c51b3e)) (q (w 0xe864e2800f1e9a 0xebe2f184f30701 0x3a1f2c22b0afd 0x1b3c3fd84118966) (w 0x8ac468442f89d2 0x104e115841288fb 0x1f8224cc6cf0ff5 0x104c205817101f6)))))) (q (q (q (q (q (w 0x3c6ff84888937 0x13cc7b8861d08b6 0x1b4c2f18abd068e 0x10f407d8f7e868f) (w 0x24ec06b82b6887b 0x20c495404f809e 0x2a12041c51d12ca 0xd8206bc19b00ea)) (q (w 0x24ea15bc5350e5a 0xacc0f343618122 0x1b4c209817101f6 0x32441ce806683cf) (w 0x19e2d68ce30972 0x11f41cec3e5001d 0x104e54c8d4e87cb 0xf9623a858b07c9))) (q (q (w 0x1652076c3cf01d9 0x11f61fa8d510282 0x211c0608c9119c5 0x12263bf87810fd6) (w 0x1a44f9883d20a5 0x1d140a9800301a6 0x3cda034c03b0eb6 0x1f9452b89f30032)) (q (w 0x311401d80690182 0x3f410f84890312 0x116c49040198b6a 0x1abc2d18cf080d3) (w 0x26c427e85010dee 0x2c7407e8a5713e6 0x3d2a060c0fd13e6 0x4342c640d38e5a)))) (q (q (q (w 0x57c4ed8405021b 0x122608e84c0880b 0x1b046f382650bfd 0x366c2928eb7001e) (w 0x12a629a81650da6 0x1632054c6750151 0x4260cf819b0212 0x564542858d0ba1)) (q (w 0x51c59141598212 0x14d46cd41478296 0x8ac07d905c8297 0x14bc4a644c19626) (w 0x93c00c44d192b2 0x1c28a88bb12aa 0x256402784d112ae 0xad44ac853312a2))) (q (q (w 0xf7c179401992b2 0x7456c8d5e849f 0x12842d684bd13fe 0x93c4438379038e) (w 0x1b94550821307be 0x25544ad88d70c4e 0x2564003804f1176 0x14bc4a6808112ae)) (q (w 0x3ba43df408192b2 0x228c281833507d2 0x1ecc3da8067043a 0x104c71a83cf07ba) (w 0x16d447881e71252 0x256c07e86270dca 0x253445d89551276 0x2044ab80070a5e))))) (q (q (q (q (w 0x256a033c959009e 0x19c4a688bb168a 0x644ac852f009e 0xaac4ac853312a2) (w 0x10f4539401992b2 0x181c4ac40678486 0xb844ac40198032 0x58c29240198032)) (q (w 0x122c19f4081801e 0x93e1198e170bb2 0x64135c26b1275 0x283416042b592b2) (w 0x3c440f543358572 0x7ae5bb86cb129a 0x6d60f581b50db9 0x6d44ad8b450251))) (q (q (w 0x6445d81eb16ee 0x6615a804f12b2 0x62027c1d512a1 0xf0a00cc95905c2) (w 0x19ec02b40e181c2 0x2af47ff861d0596 0x3d7202bc5e30da2 0x3d140118253104e)) (q (w 0xdec2cb83591e52 0xf5427d840306ea 0x11b43db84df01fa 0x178c55e861c8047) (w 0x6d62728cf68253 0x23a0eac21d1f71 0xa41ad41eb828a 0xbd452b89b101d6)))) (q (q (q (w 0x317404687cb1392 0xd540a28dcf07ea 0x1be2014c6e507aa 0x8763728aa5105e) (w 0xb42129cabd20d5 0x16340cb42b581f6 0xc47298a6c867f 0x13e2018c1d70966)) (q (w 0x1b4455e83a70b1e 0xde604e884486b7 0x5741138b8d067d 0xa6402d433f8232) (w 0xa662cf879e80b7 0x66a04bc4cb012d 0x66a209c4c9108a 0xce403b8e2906f2))) (q (q (w 0x11721bcc2330a76 0x14ec1198ffd021a 0x55e0ab858c887b 0x1432236c6671405) (w 0x854083448b89d6 0x3ee07d8662820f 0x253a25ec2c10bfa 0x132e00c84c9a11a)) (q (w 0x85a268c01915d5 0x24449e421793f2 0x644a744e3917a 0x3ea430f812c89cb) (w 0x2564265895b09ca 0x43c004893a89d7 0x3d46a787c514d2 0x724495400987be)))))))) (q (q (q (q (q (q (q (w 0xf7c00489271c7a 0x43e15589588013 0x13944ac800909d5 0x2f0c09640098996) (w 0x170c7d4895b13ae 0x7244a644eb8d9a 0x24ec4ac83df02ee 0x244ac84e509d6)) (q (w 0x24445d40098996 0x2649d800912b2 0x84449481450589 0x2532048c00909ca) (w 0x5de4ad8fa90c3e 0x14e451742c592b2 0xf4c0e4894d09d7 0x132c048895909ca))) (q (q (w 0x2c4416240918012 0x256400389551252 0x644a780090996 0x91403b845c8393) (w 0x170c8578958848b 0x11761a98b06858b 0x24426582c50391 0x256c7d48e808393)) (q (w 0x16f40c742c592b2 0x14fc1aa8bdf020e 0x231c16286f512b2 0x64048894f0392) (w 0xe9a0c7c4cb0012 0x2cdc02583e908ba 0x22bc0738845042a 0x3a840ae8bfd1ffa)))) (q (q (q (w 0x14fc1e985bd11fa 0x63c49a8d470d9a 0x253c0e488c7058a 0x256400c80090122) (w 0x2532004c8d70996 0x256a025c94f1f52 0x253426589590c3e 0x644a78fa90123)) (q (w 0x7261b088ba831f 0x24ea162c72b14e5 0xd864ac84cb1c7a 0x1c00c8b1112dd) (w 0x87222ec18f12b2 0x16dc2dd8dcf1552 0x13dc1ea85c3037e 0xd8400484cb08ba))) (q (q (w 0x132c29c800d031e 0x2c44462400d92b2 0x13ac45c445d800e 0xd84006836308ba) (w 0x132c0c7800912b2 0xd8671e8946801b 0x23c2db821b0051 0x6fc014c1450b7a)) (q (w 0x23e1b08363118e 0x14e40478a2f1269 0x132c006801912e2 0x3ec40c789590012) (w 0x23ca006c959000e 0x2426080670106 0x2564395800d031e 0x138c49e862f0996))))) (q (q (q (q (w 0x344ac800712c6 0x19e39580668033 0xfa4494802504b5 0x72449d82c500ce) (w 0x132c004895909ca 0x2532004c10f0032 0x15d4011400d801a 0xbdc2dd8b450aca)) (q (w 0x63c0048959001a 0x42bc494400d89ca 0x3417b85c31622 0x25640c784cb0012) (w 0x2564135800992ae 0x1b940dd87ca801b 0x6635b83d51b9e 0x24400681eb09c9))) (q (q (w 0x8c10880288047 0x3400486810122 0x25641e0892909ca 0x3ea41ea89f08047) (w 0x342728929004b 0x8e4ac83c10046 0x256401187270995 0x187c4a840238012)) (q (w 0xa67d4895b129a 0x14e45e180191251 0x134401489510e4e 0x256400484e5001a) (w 0x24a4012894c8033 0x66272800d0032 0x13a012c2371029 0x64366800909a2)))) (q (q (q (w 0x11d200cc94d12b2 0x6cc26980b91e7a 0x23c445189530e4e 0x18ac003895111ae) (w 0x2ef4268800912b2 0x2c942af82550b7a 0x97c01180fd07aa 0x6426f8fa9001a)) (q (w 0x16f4480400d89ca 0x254481a88ba8033 0x13444ac8009001a 0xfac4ca83808013) (w 0x16142cf8fd10afe 0x363678b5d0bc6 0x167404a83210871 0x99c0e881cd081a))) (q (q (w 0x1b3c006872f01c2 0x12cc00486d509d2 0x3d0c33f40238bc6 0xc473440298f5e) (w 0x13e1c58f428063 0xfd457d8a251912 0x274c43d87d10fda 0x87c00486d710de)) (q (w 0x68c5eb878480cf 0xff41dc85ad138e 0x7c2da87d10dd6 0xdd407580f515ae) (w 0x4a200fc3550ea6 0xd1c02b40838da2 0x23e053898a80af 0x24647380ff11b5)))))) (q (q (q (q (q (w 0x2560048b7b08f9 0x104246854708e9 0x1a428d40418bc6 0x21ec3a985e30a1e) (w 0x24fa034c87113e6 0x4dc0d540a78776 0x233205cc7d11aa2 0x38647088d306ee)) (q (w 0x1d4c3c082710a9d 0x4a60968968821f 0x4b64d28f1706f5 0x2052053c0a712e9) (w 0x274c43d8753022a 0xacc15a411590de 0x102c1d1843306ca 0x68e0f18008831f))) (q (q (w 0x13a47818df50321 0x126400741918a5a 0x6ce3918bf08357 0x244af80bd12b9) (w 0x73656e82868393 0xac27986c315f9 0x2af419683830572 0x11d40498a7e8057)) (q (w 0x24e0b88add1afa 0x31d41c582f10135 0xd541fa8afb144a 0x35440be87d10fda) (w 0x1c8439b409b8fa2 0xf743258aa683c7 0x1a1424c839c83d7 0x956274855514a2)))) (q (q (q (w 0x21c44d882d9125d 0x34b212dc0090dae 0x3d7c83589770966 0x257c7a28abd05a6) (w 0xb646f0897911ee 0xf543a58483105a 0x21c44d886e519fe 0x21ec3e88dcf04b6)) (q (w 0xefa12dc0090dae 0xf3c00f417582ea 0x1cb41218b3284bf 0xd5467a8ab28487) (w 0x226044893884cf 0x162413b82e308e9 0xffc7bd838d0b36 0x13cc007426b85de))) (q (q (w 0x24c6be81230d76 0x16247bd4093971a 0x178c327828b17b2 0x1c8c39b86cf0aaa) (w 0x1ac40678e9a8247 0xeb43d782c90ffe 0x33e27b858305a2 0xa1e1e882d51b95)) (q (w 0xc2a0c0c5550301 0x341c3278d27207a 0x54a15ac7210aaa 0x5c654818503fa) (w 0xdd412c83590002 0x54e00480f506f6 0x7f61ab83cd06e9 0x15c40fe8ce30f65))))) (q (q (q (q (w 0x29c4b5425981ea 0xfd40278afa814f 0x24a40418952809f 0x24a40c88950858b) (w 0x24a20c8c8d7129a 0x2542015c93b0056 0x24a013c93b004e 0xb8c0b882530cae)) (q (w 0x24a45a388d711e2 0x24e004895b017a 0x26d2068c03b01a1 0x288c5bd80131a06) (w 0x3d4109825903fa 0x21ec3a987810fa2 0x2436b887913f2 0x15fc217401386aa))) (q (q (w 0x4c46b859f0456 0x15c49485b511e2 0x1a0449d80bd10da 0x4e4ad80090c66) (w 0x17c07a81fd0051 0x228c46b830500c6 0x23c413581b30546 0x2f40158355192a)) (q (w 0x1e043e8893b12b6 0x2436b887b0ea6 0x4e4aa801312ae 0x21b44948b8d075d) (w 0x1e043e887ed012a 0x17e00486d710f6 0x21ec03383c7003d 0x255a00fc0090dae)))) (q (q (q (w 0x23c4049859f00be 0x244ad80bd11ae 0x3440c4405f843e 0x19e10f80fd188a) (w 0x68c2da801f00bd 0x14a009c9550026 0x2bec04d838b0ade 0x7e3a987d107ea)) (q (w 0x1e5c007801120cd 0xeac3d781b106a6 0x100c03482ef0dda 0x6442798fff01fa) (w 0x178c00f8929168e 0x1d4c340863310da 0x3e2c36786d710f6 0x4bc49d81a311ae))) (q (q (w 0x62200fc00912a2 0x100c0818183026a 0x25344a9820501fa 0x73420e80f311e2) (w 0x3e2c46b801f12ae 0x2544097893b0346 0x1d4c3c087ed12b6 0x1b5c43889f310f6)) (q (w 0x1f441cb401f8012 0x4c00f405f90f6 0x107474b401392aa 0x4e009894e803f) (w 0x1454034c275011d 0x353a009c0090026 0x29140048a2305b6 0xc2049c0090dae))))))) (q (w 0x78411581d7001a 0x167c49d88f10a22 0x235c1438c9509d2 0x1fb43e88753129a) (w 0x21ec07380fd01ea 0x3600486d70126 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,2040039),(4,983093),(5,139103321989175),(6,626467483276832842748487073817),(9,45943756397282490610679833),(10,123703179010133),(12,138549069316183),(13,943710033285048065354385951476956454334218598822883874459112620310534),(15,9335079445721561866361),(16,1387146622072692741),(17,179610424178850569459590886378111207371543027632218152),(18,520004632022317031388746804824172711280646),(19,1139463486578286645),(20,421967083815425898808046721703583993085956),(21,8892371093243721859112),(22,12953264180),(23,100609676443681),(25,130870831952066251455799321),(26,990900230655549573),(31,563016477566214189),(32,5132058766047116729312626443993141),(34,1013428677709635731),(35,136903760986196),(36,5192923329040419722055532677595176),(37,14363033724),(38,69823399006939383589814312),(39,6287799536547216687777121367851048),(40,127008962437172),(41,4990067043540972179122097280573446),(43,8855477612801542250536),(44,8486398590298805567528),(45,571988146730141096939095130247),(47,113949781862823629427236917),(48,6896328780477671077391604264378374),(50,9076816011044274528403),(51,3791545958151199989403047576603118642114314265),(52,7895891078868890337333),(53,76473634861605291706957920),(54,79723788034088),(55,84121834545192),(56,123709421158521),(57,4888588138900140073680389195046952),(58,84121834528808),(59,84122371432488),(61,74357461319954437875204137),(62,106115153993829),(63,4612235524108890841148),(64,74356907868128915645153412),(65,1071983720276615208),(66,139104395993293),(67,1080981565226131542),(68,963870384137904182),(70,4612181450124217982998),(71,1035945570361876582),(72,7896165816038547464220),(73,30240126902292),(75,4888573283318027548572236979077265),(76,16711024704),(79,954848891298914397),(83,963838496421363776),(84,77380144826435018595885209),(85,11946467380),(86,74357461319993475168714895),(88,20106541052833306523401769178169024529),(89,208915598630972),(91,8523368657784919023751),(92,130868618297740309718835204),(93,1396146123605008409),(94,7933054781343073214504),(95,15385147566805177770004),(96,69288544858817991673913228401190445081),(97,34896919880668528713669462724755124576047480504352),(98,1860053720004730927),(100,72845824128356207287140392),(101,105563720179776),(102,1139533865389334624),(103,2556382920877319764754238268535434288821360759057743675413),(105,1085491218207727773),(106,6491064339237534456891779808641030),(107,65289927079801733493366824),(108,517280375533123859549645256003181806338068),(109,8782592869083066629900508305031193),(110,76473450452709699157434409),(111,69823915677937673894011027),(112,532372553319353471913173434396),(113,9076816015442857910427),(114,623996137076625644147352699027),(116,19647295278696244109811718),(118,1783494176009527342),(119,1081703210064191148913211007843522683489984536),(120,309510701745762383706624155669),(121,1139543212245655709),(123,90170222338100),(125,76171182140342293417566248),(127,139102516093015),(130,9150598488138068787264),(131,4611978782643293757457),(132,7969714102104837242920),(133,15435964517),(134,959350843269783592),(135,71947000709248452365521901529673564164),(136,1697917537020731414),(137,117107988783156),(138,513166414581933397845475600855468853067782),(139,86321931657268),(141,84121565429800),(143,136904298405940),(144,86321663090740),(145,76473450461726245737996328),(146,117108525670452),(147,117107988668468),(148,1013426472713093184),(149,1117016413249921109),(150,419244493120696883570359454141689553387524),(151,16980385985),(152,37782326356633689086222365),(156,1013428127953821748),(157,62267206837506826906574998),(159,33854018585804027250221100),(161,1013416031312355440),(163,1787959290716413956),(164,1396163717401862163),(165,1013428127551135879),(166,7932924197848627749011),(167,9297978755151334744089),(168,39553036684772522244474850361737679570846737481752),(169,28137162808581310299158106338023131504459934572569),(170,65287897933450026016735272),(171,824242854582886440),(172,65289927228424370091401256),(179,8892344059556766269576),(180,7932969250887465934995),(182,8302025743848468373649),(185,968374534258720808),(186,72846303851792363150254120),(187,136904298168407),(188,6896586310089920551607174725017620),(191,1139543211977179352),(192,76473450461726245939503317),(197,136354542051413),(198,116558702321757),(199,74356059173762148143980584),(200,76473081454714051193389084),(201,16711975025),(202,8892366592399585017977),(208,8523364136589279526952),(209,35737684910105),(210,69215615403944834570395701),(211,4612100396326712680468),(213,8523364151433089925252),(215,1085493418506166312),(218,312064763531406052622546822816923273884348020764647428),(219,10330361345906179227665),(220,1121500773102043188),(221,8458299659202765941071749430304821),(222,65289927075298133866061957),(226,12013690932),(227,37782068079683264107937804),(228,8265096155427519242280),(229,12282011700),(230,76473450434699700171169949),(231,1697925785505505309),(233,8412152194057900466201),(234,10330613544186575724551),(237,1022575346901097381969671741463),(238,11363757328498918924313),(239,6896256975724152156684458540589076),(241,9335137995816192188628),(242,7708108024104677745792057365340192),(243,7932969247039175237672),(244,15938549880221713530900),(245,1711436584655953965),(246,1878068120661958733),(247,8892371081157080768665),(249,8449401510561984847912),(250,95118829191208),(252,11946721332),(256,97867541938228),(257,125906362728488),(259,6896781912779218200117640310464537),(261,4612122903329062166566),(262,1139547611097391257),(263,1711436583985127484),(267,15827815375333176352785),(270,940872212330932198388464582684),(273,1040449725718012036),(279,95118292983860),(280,139104060407987),(283,14094753692918695297071),(285,8117490716677745311889),(288,1031444175261311109),(289,8892344071655957995677),(290,68010047306130069816221736),(294,93693780400695191879852057),(295,77379554472072916931698841),(297,72846303851796762069221416),(298,596756922851213214126018125981),(299,11363649242107861958661),(300,7140170785705321094658416122765337),(301,2687544710194957704764156896191131762154479637),(302,90718635196456),(303,130870832096183638689226777),(304,12282388532),(305,125905154768936),(306,125905155432488),(307,51509674085804402757940601091900235780),(308,125905692565556),(310,125905155432500),(311,1139547610023649433),(312,1387177408666705940),(313,792318197547042701465830498326),(319,51508883064403126801441992872160337927),(320,69217054268010177034362940),(323,11807303351597162471469),(324,96218475716648),(325,9076883578784056729640),(326,100616522227752),(327,227057540644926),(328,12550823988),(329,14020912673427523215380),(330,116558836539476),(331,123709286195287),(332,76472417187314452443332753),(333,819750800901324841),(334,8302007694811517296680),(336,11806461178466844008473),(340,12282265652),(341,16712073257),(342,1139534415212847257),(343,9298167925025503092800),(344,100615851122740),(345,106114751782952),(346,626470506182461410584700559401),(347,8892344071654615523481),(348,96768164659240),(349,1108004270018576467),(350,91270472073256),(351,96768164429864),(352,96768030212136),(353,37783064393032572460245033),(354,1071983711618514984),(355,968391031027605556),(356,220455974060076),(359,1153060604707446836),(364,114852565094397084573278233),(366,1031422181471461428),(367,14020088513051010760749),(368,16711868569),(370,15235055668),(371,968361341596360756),(372,8449626707035758698537),(373,117108995416116),(374,9445872508951534665768),(377,37783433305404295186980889),(379,2039910),(380,128462463042699176935047215),(382,16711360609),(383,13909408037609878773813),(384,4888650045273899197649841059971124),(385,562996686356914205),(387,8117535783463230349364),(390,7969952787936882098216),(391,968380035038961716),(392,9445872497402301284404),(393,9298113859840010592280),(399,277325772619590373231521382449),(400,106114751537192),(406,132504104607784),(407,124830113815955904131424281),(408,132503634845736),(409,59546717915013086753063053),(410,8486322025807276703784),(411,132503634845841),(412,132503030603816),(413,8522940745441641685017),(414,1031448572635545640),(415,7859137221553789542440),(416,7748182559818210112501444325523500),(417,4612068860133533679645),(418,563016481257218079),(420,4612231007312976191513),(421,117108995498036),(422,8782496309760002370244013640106008),(423,9335137995816192155860),(424,16711868440),(429,1040432129505411112),(430,117107988676660),(431,125906363719732),(433,123709353599129),(436,8302025742199402209332),(437,1135023664799686749),(438,1085494519158644788),(439,968358592548855860),(440,732878941331265312973060743176),(444,596755108871935747256183037992),(446,122113314260270412334309393),(447,990910129816936500),(449,1085473624209555496),(450,309514329445693545866456375320),(451,7969961801733610037300),(453,1396149973036736519),(455,11363757335096324431892),(458,7896161326732369723446),(460,1396198901304172575),(461,8892362087703264919685),(463,933444572685569779638280314902),(464,66498853138110991813460102),(468,16577232948),(472,959364588171739188),(473,15237452002731642806327),(474,9335183005420361007156),(475,68629508548328663684372346357437227026),(478,93097618525725993520513029),(480,17181909175),(481,9298267022916855414939),(482,11363757329598631878681),(497,8892362062961568710696),(498,527424723942423014732815540358),(499,37478951172067865758367772),(502,1751935993403244575),(504,9076766473647597805703),(507,8486322019207656554536),(514,65289927318514504714887208),(515,8892371093251708624936),(516,819741999438700567),(518,106115691282591),(519,1085493418573537444),(520,8523427203476268040232),(521,4381527885208174547434160374743070),(522,93694038664121072536961028),(523,105015575683230),(525,299612320325443395514253123604),(527,25388807397082652425232390),(528,4612100385330925273117),(532,10537295924),(533,115461308166804487269204030),(534,8892362091551488745512),(535,69823915659921622358442024),(536,136903559790678),(539,9150598488138068394000),(541,36876296074709370749034521),(542,8301994200505913647144),(545,846844682422695425171765239833),(546,4612077878328575631380),(548,7969961830870332522548),(550,8301994206005082398760),(551,986407079945412756),(553,8301994206003068969000),(554,10330559509787341668357),(556,90170490822708),(561,689131016531509288),(563,15436669071),(564,1112515016270315572),(566,210022760947774),(567,9445818439364640145448),(568,6247705145133016491029139992936485),(569,973113962778555630047434473512),(572,6896712539471997919559463507009556),(576,125908376657972),(578,11946590260),(579,4169256924874264649748),(580,8449581681490282094725),(581,8117540287063529193620),(583,224851335888900),(587,14295392308),(588,1040449725516734599),(589,69823399051991874014519336),(590,8412688192243149996164),(593,1013428127484076185),(596,69219305176158421170462760),(597,74357830277400644479778856),(598,1085457679881642024),(601,1040457422299242536),(602,1085493419445690420),(604,1837530776884428881),(605,36572035423903963441954825),(606,5111761500558419949465933735591976),(608,1153027618150522920),(609,86321663098932),(610,4132476041012858945552),(612,1835222),(615,8449577176787116400692),(618,139104060399829),(619,792708303892570149),(620,1013430326977044532),(621,1835039),(624,968374536339898420),(627,7708216907519667890909367100678188),(630,1040432131048800296),(631,14362312789),(633,1040455773166428295),(634,9335020892328060756020),(642,626470506440724837014913581108),(645,122112945055167462204842022),(647,1040457421293019176),(649,1720443784045010991),(651,100066162040886),(652,10268860468),(655,4464548961734501834777),(656,6862981519123384008744),(657,1062975419294580776),(659,9076770979995400216723),(660,9445746390018417008800),(661,1153045212618424473),(672,52896666505286962776145960),(673,9445818456958840610969),(674,10330424401798520537095),(677,8458074320261265653906236120612908),(678,945823972488073720587438506014),(680,4464494902046164852741),(682,1085494519158989007),(683,117110270533684),(684,2398346975800010866708),(685,1085494519158907076),(686,9224385467181551575197),(689,77380144799407923139190943),(695,1387144423317872660),(699,1072123780582364215394722914329),(703,8117526747124434444435),(704,299601136839274751560570314774),(705,1085494519158644776),(706,1139536614974136360),(707,1697903792789823493),(710,84122438541352),(712,100616924201000),(720,1139497575264215070),(721,11363433067675876794373),(722,12550701108),(723,5608247083309310836769),(724,1108010317332922518),(725,945823972746265074029241401375),(727,13503521126143398363185),(736,3542180233402932363294),(738,4612231010061755334709),(741,106115153993769),(742,1031410636598706216),(743,135800693096500),(747,309521583959873461666909167636),(749,567642165837541605569224058171043128639508),(750,9150598488138068492316),(752,102767402561860751554420788),(754,9224480048822248685746),(756,1139528367697559616),(757,33854018585793031328595999),(759,37783396267791063617626129),(763,9445818456959310094481),(764,102767144014679507271852084),(768,63144577348983256523580516646682796082),(773,4612230989719984799776),(775,8302007697010741805108),(778,90169886015539),(779,19647258425753688349073437),(780,623989486361047550332930531353),(781,1031440873907462196),(783,139104932864213),(784,74357461333504272507281448),(785,4464566959640202780692),(786,1139537163857698937),(794,4612231007314318417973),(800,76170481055921719178928181),(801,130300517490780),(810,5030646715912721625483677503996036),(812,9076816018191838306356),(813,8264965570280584282153),(815,2535600807638517566212861573054508),(818,77380550699847784177467564),(821,1026875694917255192),(823,8215069165220513699564082417418244),(824,37783433282878050243330084),(828,4612230989719447871520),(834,8449599695888791609477),(836,554662125221656728397125492789),(854,16711950551),(856,1878068121400131634),(876,136905372737751),(894,309521583959895979665381580853),(905,124836496353389807105884210),(906,1139547611097506004),(907,13909344978968087150617),(923,9445872508951670333652),(926,1294433),(929,222652312633348),(933,68727597662268),(935,213858904293420),(937,3547445),(942,1139547611433058405),(947,3547409),(952,3186967),(955,140754468831411),(960,3547417),(968,3318049),(971,3252517),(973,3350821),(976,3252519),(980,3547433),(983,217707194990636),(985,222105241501740),(986,224854020571180),(1000,3547447),(1002,14757800630218742456338),(1003,15052948535398095282194),(1014,3547457),(1015,216060880781411),(1024,224307217989731),(1026,3252585),(1027,3318109),(1028,9445872508950864920789),(1029,1134992872366907445),(1030,72845898068465885511917716),(1031,106390084249001693230407705),(1032,15301812265),(1035,68727597793372),(1040,11806353092076122742801),(1042,3383639),(1045,15237402456538739040278),(1046,13909408037609878831157),(1048,7969714103204348854404),(1052,140754468700371),(1058,117108257235078),(1063,544971293066518553),(1065,544971292596756509),(1070,3006759),(1071,11437373174605322559519),(1073,12987070831176628543513),(1074,85772108210197),(1076,1860053722890649650),(1078,15301812337),(1089,26297162157932335384018966),(1094,3137845),(1095,4612230989720118878237),(1104,1396146124611772457),(1128,8117526747124300128389),(1154,1835166),(1157,4464548950739855474713),(1161,136354475212887),(1179,1396182408629723183),(1225,11806208974138932191261),(1231,1531291499445788740),(1232,1878069770868924493),(1236,3383607),(1240,3416445),(1243,130857387319462),(1250,117108525670534),(1256,4612100385331260874784),(1257,3383679),(1258,87421443301508),(1262,119307280253024),(1266,596749970605233053198351302801),(1267,1031444175731146949),(1269,119307280056404),(1271,119307280056406),(1273,3416405),(1276,3514721),(1278,1441187618040913952),(1281,210015110414398),(1287,544971293200875552),(1289,4501500985682430394400),(1297,544965795038658580),(1298,1441187618577842208),(1299,74357461319943991440424999),(1301,117108257234996),(1303,16711876791),(1305,1153060609002873052),(1307,3320765255823988736044),(1309,16711688304),(1320,121510330744989),(1330,10330424401798990340103),(1335,12544348973407935283220),(1336,8301994186211859808392),(1346,118207768879236),(1348,4612235504314862706717),(1349,100615582834820),(1352,9445687834968802443280),(1355,563017031751532604),(1359,2398346975800010735636),(1360,1711436584387518493),(1362,208915598639164),(1363,208915598770236),(1365,37782326356633689086378022),(1366,1396151622304153638),(1370,86321931657350),(1372,4612068860133533540381),(1373,7969714102104837128325),(1374,127005875298344),(1380,33854018585810625662386222),(1387,1387141674270367780),(1390,1139531116677685405),(1394,1396149973036736550),(1396,1396146124611698710),(1399,26297272838396777641328665),(1404,208915598770268),(1405,1396151622304178214),(1412,1031448573710205077),(1415,37783433354935644885319712),(1419,139103053717710),(1425,218254266122244),(1430,1153027619224346784),(1433,9445818456958974992544),(1434,131956697178221),(1436,117658348167254),(1437,14362591329),(1439,11363577185613537116185),(1441,12282134580),(1443,127004800630824),(1445,277332120254906584634660798468),(1452,1153060609002873019),(1457,37782732284096247065141273),(1462,11007066164),(1464,8449622214436684669076),(1466,139102583955577),(1467,16711868629),(1469,84629271732816998652125189),(1470,869299193499607197),(1471,9076870067985174937806),(1472,299611715862578624195939508249),(1475,8449599696438547423365),(1477,519988619565604329510346473604),(1478,959367336615452819),(1481,29319845686888028522807328),(1482,9076784491345178992787),(1484,8523368657784918974599),(1486,33854018585804027250196524),(1487,1108004270019092630),(1488,14020088513050473570349),(1491,19647332212727234408218646),(1493,4612068869480255070237),(1496,68725181423645),(1500,7822122132367738052740),(1513,79167588868105),(1514,1139528367697231896),(1515,1787959290313760772),(1516,8707894651365021622478),(1518,4095641104608263618604),(1522,9445746396066468855965),(1523,11806208975238309601309),(1524,63478284034709707774306854652413681686),(1525,972865490711134341),(1526,136905372737752),(1532,4990044759108739292304481195294855),(1537,1013428127954034847),(1540,15436029993),(1542,1108012517093875847),(1545,1535796200598241372),(1552,544965795038617625),(1562,139104060407931),(1568,1108004270018576531),(1569,9076883578784258318534),(1571,544971292261220383),(1572,138548934615101),(1573,16107118633),(1584,15384967400829514850324),(1587,25993897505195122300600324),(1588,93694038664124370534998037),(1590,123622995615113317506555912),(1592,1711436585126076507),(1593,563003284097785885),(1594,1396149973036507155),(1601,15436906617),(1604,1720545485649223727),(1607,1040450275608019076),(1610,1396146124611641369),(1612,1711436585461653564),(1613,1711436584052072507),(1615,1040450275608092804),(1618,10330559509787811454981),(1620,544953148775759880),(1622,990910129817288852),(1623,1441220604597854240),(1624,108312969494662),(1625,11806479192865621934111),(1629,7932955736241568268447),(1634,8892371093253319286929),(1635,33853944789827131569438764),(1638,1819489987478298665),(1644,136903762026583),(1648,1139540462862188716),(1649,27179884620),(1652,4612230989719984816164),(1653,26575904844),(1654,1035953268821663768),(1655,8486515701484524347494),(1657,8302021240249244057760),(1660,7674638256168252850309),(1661,11806208974138261053457),(1662,12544240884268098854917),(1663,14020088513050138124341),(1664,123709890928846),(1667,1139543212379906212),(1668,557139516568425717738950090902),(1672,1031448573777092741),(1673,210014103363639),(1679,1139548160047939757),(1682,129757876101284),(1683,129757876101316),(1685,824246153117843588),(1686,100615985488004),(1694,68727597809726),(1697,4612231007312170688537),(1698,1013427027301343385),(1700,14093857468346309992470),(1701,544969643463712790),(1703,1387141674270367764),(1704,1396151622304178198),(1711,12544222866020157857817),(1713,139096341798996),(1714,140754468741339),(1715,1080981566434091094),(1716,11806353092076122857501),(1717,11806353092075787296797),(1719,3539065),(1721,11363577191111095369757),(1723,8523368657784918950023),(1724,9445746396066469290144),(1727,37783101318059662709833774),(1729,27203708975708465048772612),(1740,1108004270019068039),(1742,17181909207),(1743,8449599695888791535749),(1745,1139543212245663908),(1749,1139528917520195737),(1750,869291496649785503),(1751,11363757329598631878676),(1752,10330469437794794242065),(1755,105180088500217490172379164),(1756,11806208975238779346969),(1757,544953148775776264),(1758,1441187618913247257),(1767,11437373174605322559513),(1771,66498188870676753547427984),(1774,1108005919353659542),(1776,1002760449472315026431040233493),(1779,972885831676248197),(1781,118211795673241),(1783,139105000063069),(1784,1837521980522930254),(1788,11806479192865823432736),(1792,7932924204995587580049),(1794,3320765255824324354092),(1800,8301967165713808564359),(1803,1013428126947205273),(1806,14462751817976295047214),(1809,544953148775776276),(1812,72846082459332233862955144),(1815,1035953273653952553),(1818,549495783079452719),(1821,567044848352715553701045698645),(1823,1711436585125814331),(1827,1824004580007124998),(1834,8892344074404938391697),(1839,136905372475575),(1840,114859759342613973703311405),(1843,1139534415213011092),(1845,8302007727800892760212),(1851,15237573608719084118071),(1855,1396149423549374502),(1857,10330568524683177787400),(1859,1040450275608510671),(1863,15385147574503101579341),(1867,16107995257),(1869,1801487135586017298),(1870,14020088513049064382509),(1874,391854952915779628),(1878,1040432130780553366),(1894,16108011641),(1895,6287856498715276697081468565250101),(1897,11363757328497979400217),(1900,11437373172956055117849),(1902,117661570228361),(1904,1108016365720846471),(1916,7969961814378463568008),(1917,132506252222623),(1919,13909236883231651323929),(1923,8302007711304795758728),(1925,7969952812676565639318),(1930,11806353092076257017881),(1932,1711436585126027349),(1937,1040455223410417817),(1944,8302003224201131188381),(1945,33853944789819433645621292),(1948,2324564503104732889116),(1953,30829748429675369062522886),(1954,222105711403052),(1962,102770058298488782395449373),(1963,1040449725718380697),(1964,10330568516986596392967),(1971,123709890871453),(1975,1720442135247331383),(1976,118209782268051),(1979,8892402623948269338766),(1980,1040450275608510614),(1984,9076667379610442629270),(1989,139103052759068),(1990,1783461190794838047),(1991,869283249036984348),(1995,81917106159640),(1997,15435964457),(2004,8322211925),(2008,16108011561),(2018,105015642783903),(2024,66497340320449363042345108),(2034,1842018978516606982),(2038,1000371018179327175831755169845),(2047,9076879075184429351078),(2057,93997672215712058747043860),(2060,58035154753570136309022862),(2067,79169199546393),(2070,1026943868463743017),(2072,12483657775),(2074,136905372737689),(2078,139103322218702),(2079,71946493673769882459112421467768373254),(2097,1040457420286337199),(2113,140750441807935),(2115,1294423),(2118,1835095),(2121,11363577191111229612061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693017 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ec01580571d2d 0x23c2018c0091252 0x36f446b88a31c02 0xc41e881a319f6) (w 0xb4c36b887b0fda 0x255400689290012 0x38446a400d8026 0xc67e28cba8027)) (q (w 0x24034800d12b5 0x256153824c801b 0x123c2d687d70e25 0x96409b81150e86) (w 0x341c1528957030a 0x15144a9824b049a 0x2c4a886231446 0x27e443787811276))) (q (q (w 0x168c3e888a110f2 0x2436b887b0ea6 0x12641d0409b86aa 0x235c115859f0afe) (w 0x13dc274809b01ea 0x25442da88f10a2a 0x2cfa04dc93b0016 0x1d4c04d894d012a)) (q (w 0x255436b887b0fa2 0x2e204ac009001a 0x26e1aa87530b46 0x3400480951ade) (w 0x75c1998fd0812b 0x167c115840d195a 0x253446b893b11e2 0x3d43e8809b192a)))) (q (q (q (w 0x24c43d80e701fa 0x3416980090dae 0x18e40044093812a 0x242e5800c812b) (w 0x16a04dc0931252 0x8a4468800f08c2 0x23c4099805d171a 0x87c2da8e231952)) (q (w 0x240d188d70b3e 0x2e627b819080b7 0x1e046d8805b1145 0x16e00486d710f6) (w 0x2084191804306e1 0x3545e988a3030e 0x16c07380eb0532 0x23c40b88ead0596))) (q (q (w 0x1fb405c821f0b6a 0x1b5c43d87a90f02 0x240d188d71252 0x20441038c4a8087) (w 0x24ec021894d0012 0x1d4c049800d0136 0x1b5c43889f310f6 0x1a44ad89550012)) (q (w 0x12ec741400d8012 0x1f440a28ae90f02 0x10e00486d710f6 0x253c49d86250179) (w 0x2202dc0090c0a 0x24e00680698c5a 0x358a02dc05b0019 0x18c4004805b1f52))))) (q (q (q (q (w 0x99a02dc00d0012 0x35441438423078e 0x1f443f68b7b07ea 0x1b5c43d87530f02) (w 0x3a04dc009043e 0x13a44f38d9f07e2 0xf8c11880308173 0x193c342800f051a)) (q (w 0x23c4641859f171a 0x24494895711ae 0x32b2018c18900ba 0x2e3401880e70172) (w 0x320c369859f15ba 0x16d449488d711e2 0x21ec3c086050346 0x26c10f80090dae))) (q (q (w 0x2f4006805b0126 0x2dd400440318012 0x16c4033895c8127 0x1d4c3c080930b6a) (w 0x1b5c43889f310f6 0xc4006805b0136 0x18c400640318012 0x2542018c0090062)) (q (w 0x4a202dc93b025e 0x334053801501fe 0x254c079895680cf 0x68c049c95111ae) (w 0x18b4314803100b6 0x253a006c00d0012 0x344ad40319ac6 0x271428380b6801b)))) (q (q (q (w 0x21b42f180230bfe 0x8ac27480090d02 0x143ea40238936 0x95c4348c710052) (w 0x8c31d85ed0be2 0x92c07682c9100a 0xd545118d4f018a 0x23c427b849b1252)) (q (w 0x255449d80bd11ae 0x1b946a185c3129e 0xa4c13887d110de 0x21ec3a988711362) (w 0x2ba2002c0090dae 0xa40878bd7007a 0x353c07682710fa2 0x4c46d40238ea6))) (q (q (w 0x16002800c8027 0x1b54340872f0871 0x26e00485c30dea 0x255c0398cc507c9) (w 0xfa445183210136 0xe41c5814103aa 0x235c47880290456 0x253c4aa893b017a)) (q (w 0xfc3c087d11a86 0x1b94062887b04be 0x3400486d710de 0x1600280f901ce) (w 0x24ec47881e71251 0x4e0098073929e 0x340048d43000a 0x9c406c40058b6a)))))) (q (q (q (q (q (w 0xd242d880048137 0x388a002c009001a 0x21ec3c08b7b17ae 0x2df2053c0090dae) (w 0xedc57240b7865a 0x2dc1f48a0318ea 0xb2427b806912ae 0x24ec05e88d711e2)) (q (w 0x16d43728d43129e 0x1f4443b835505f2 0x21bc4e9825f007e 0x2de00486d710f6) (w 0x350c46b85b500e5 0x340028009016e 0x141a48008800b 0x1d4c1494005801a))) (q (q (w 0x2de43889b110f6 0x8a002c5b10009 0x21ec3728023818a 0x2436b80b710de) (w 0xd6400b8c668173 0xec1e281dd1da6 0x1b945bd80228077 0x21ec3c080b710de)) (q (w 0xec00980090dae 0x21ec3a98e231952 0x8e004800d0dae 0x23ec4b78c0312c5) (w 0x19f4162892912f2 0x26c2e082ef093e 0x1a0c32285671a7a 0x18cc1e28aa70e96)))) (q (q (q (w 0x21ec3a98bb107be 0x2436b88711362 0x3a6c358403b8d02 0x1ed416480031002) (w 0xd5406280b904ae 0x21bc43880b70dca 0x1b5c43d875304e2 0x5a4007409b8012)) (q (w 0x255449d88f10932 0x2b941f488d7129e 0x13fc3d0828509ba 0x26c3d780110002) (w 0x1b9406280b90042 0x21c44f987d1016e 0x21ec3a9827110de 0x4c01d80090dae))) (q (q (w 0x6002800d0076 0x21643b8879b02a5 0x2552009c64d10aa 0xf14010c94f0056) (w 0x255c36b887b0ea6 0x129c05a402b8012 0x3a6c2eb8ecf0942 0x1ee435882250652)) (q (w 0x5c00e88010f22 0x1ecc3a782c90006 0x31405c82570f6a 0x1b941aa8d4f1446) (w 0x1d9c3e880b710e2 0x21ec3a9827110de 0x8401580090dae 0x34011800112ae))))) (q (q (q (q (w 0x14b47354001800a 0x235c4a8800389d2 0x3d4002894f129a 0x600080e701fa) (w 0x2a9c2bd86290025 0x2dc1ef8daf0e96 0x1d4c43889b10f02 0x4e00486d710f6)) (q (w 0x24ec4a6824311ad 0x1cb421c401792a2 0xfa44a8893b065a 0x15d4053854d03f6) (w 0xbe42eb87af0aca 0x1f4405b887706aa 0x1d4c138886f13a6 0x1b5c009801710f6))) (q (q (w 0x1a44ab8009129e 0x7403988d6803b 0x158a009c0690026 0x24ec4a688f10e5a) (w 0x243168000803b 0x255c00b894e8047 0x4c07e80f50046 0x6002800d0002)) (q (w 0x24a411c86d1031d 0x255449d9087168e 0x2420d89510027 0x24ec0a18928802f) (w 0x21b42bf84108047 0x244aa908711ae 0x61c40b81fb0abe 0x16ec01e80391afe)))) (q (q (q (w 0x25342db8ae90052 0x3b640a280c507fa 0x21bc43d87810fa2 0x21c44d886e51742) (w 0x254400980090dae 0x5c07a80f901fa 0x4e00680050002 0x24ec47880d311ad)) (q (w 0x5e00b80f512a2 0x255a014c02312a1 0x40028013002e 0xff41de81b48027) (w 0x5142218e35007e 0x1f4443883551db2 0x209443d87530f02 0x1b9400486d710de))) (q (q (w 0x5c0148008802f 0x34000801300d2 0x30840044001800a 0x24a402b886c8027) (w 0x1a0400489551276 0x8200bc0010026 0x400b89570026 0x2461080228027)) (q (w 0x4c0348951002f 0x42de8001000a 0x3f42c3812c8003 0x191440385b70afa) (w 0x2a9c7f68ba11702 0x1b9411b874b1932 0x21ec3a987ed07aa 0x21c44d8886f13a6))))))) (q (q (q (q (q (q (w 0x34aa009c0090dae 0x5d4129895304ca 0x3d1445182d303d6 0x20b46f08b8d06fa) (w 0x255c46b8929129a 0x4c3f6895511e2 0x21ec3e88dcf0b7a 0x21c44d88aa70906)) (q (w 0x541ea874b0dae 0x20d46db40218012 0x842b780b70f6a 0x274c11b8753002a) (w 0x120c43d87ed10de 0x1b5c43889b1154e 0x8600483d50e96 0xae2de80fd04b5))) (q (q (w 0xfbc01580b71d49 0x274c11b897b105a 0x120c43d87ed10de 0x1b5c43889b1154e) (w 0xae00483d50e96 0x4c01581a30041 0x8600680050002 0x16ec07a85b70439)) (q (w 0xf5436b88711362 0x3cca015c009002a 0x1d4c2b780b70c52 0x21bc43d89d30a26) (w 0x21c44d88aa70906 0x241ea874b0dae 0xe401589508073 0x400280210026)))) (q (q (q (w 0xc4a64013801a 0x3d4073894f11ae 0x144a8801301fa 0xf5442780088007) (w 0x17d411b812c8043 0x2fc63089d306f6 0x21bc05b87ed0ea6 0x1b5c2c3887b10e2)) (q (w 0x409a015c00907aa 0x24a43988a9f09a6 0x8b460185930baa 0x235c4a6852d1e62) (w 0x1b54010894f11e2 0xf5420c86f50012 0xc00981a30056 0x144a8800d0002))) (q (q (w 0x12946dc821c8003 0x225c50187e50166 0xcc1fa81bb1116 0xe1ea84f70dca) (w 0x24a4601802111e1 0x13a429685c30006 0x746254003929e 0x5a002c4f70012)) (q (w 0x253c00480050c72 0xe00680010006 0x8dc12886390bb5 0x1fb43a989d306f6) (w 0x21ec438886f016e 0x3f436b81a70aea 0x932002c3d50012 0x4e3e8810f054a))))) (q (q (q (q (w 0x5e00486390051 0x15444508013167d 0x1d4c3e880fd016e 0x5c00486d710f6) (w 0x170c001894d000a 0x22001c00d0002 0x2dc06040058c6e 0x4e43880fd0ad6)) (q (w 0x144a982551811 0x23c449d800912ae 0x350c46b894f0c72 0x21c44d8895105b2) (w 0x4a002c0090dae 0x144a686370c72 0xc36b89510b6a 0xe000800d0012))) (q (q (w 0x176a002c3d50049 0x21ec3a98871016e 0x3d6405b80048027 0x21ec3a987810fda) (w 0x2436b886f13a6 0x16dc2dd821c800b 0x10c0028022802f 0xf5400b40058012)) (q (w 0x2436b88711362 0x34c49d401781ea 0x1407a88d7002e 0x2400a85c312ae) (w 0x25400680010006 0x421a000c00111e2 0x4234001800103b2 0x253a000c8bb0006)))) (q (q (q (w 0x40048e97080e 0x1192001c0091906 0x1884257835b02c2 0x436880830a1e) (w 0x23ec1fd85ee800b 0x11d4216893b0946 0x1b4c14e8ddd115a 0x261c0b285350952)) (q (w 0xc002897912de 0x28ca006c0010012 0x261c2548721207a 0x14047898b12f2) (w 0x3400080090006 0x1643680088007 0x43688621129d 0xc34080051d9a))) (q (q (w 0xbfc36b40038012 0x5e19c8e28801b 0x21147438d010a19 0x8629a84e91732) (w 0x24ea012c94f0002 0x2a2446b82b7001a 0x24a474b80010dca 0x40f40bf402b8012)) (q (w 0xac4ad87210152 0x429a8025129a 0x244a780031d2e 0x34004402592a2) (w 0x240128c82801b 0xcb4396852a804b 0x3c5b880648057 0x13a41688b99108a)))))) (q (q (q (q (q (w 0x155429a84b30b06 0xce36785e30516 0x20b41fd8f2311e1 0xe600480010dae) (w 0xe401dc02b124d 0x16fc70e40398002 0x3142008a0308e6 0x21bc477875313a6)) (q (w 0x1b5c01f8f2310f6 0x2401586e5001a 0xe62f380390002 0x23c201ec4b30445) (w 0x1f4479181090732 0x235c36b823f10f6 0x24d401e89651762 0x400485350072))) (q (q (w 0x36bc78588dc8073 0x12cc29880cf150a 0xd5436785e30516 0x417f894110e2) (w 0x1d4c372886f018a 0xfc2f386d710f6 0x3d0c57240438012 0xb441f483ad0716)) (q (w 0x2ec47c781af0866 0x250419680430392 0x21bc17f87d1018a 0x1b5c01f828b10f6) (w 0xe44bd892f0dca 0x1b3c01285e30002 0xe60018009129e 0x3d9c23a84cd0ba5)))) (q (q (q (w 0x4cc4738ddd047e 0x1f443a98d511ae6 0x25a41aa86d710f6 0xac0f1894b1272) (w 0x1b3c00485550066 0x344a015c0010a6a 0x9dc029861d0cce 0x274c1438afb0716)) (q (w 0x21bc3f687d10ea6 0x251c36b83f510f6 0xac49a898f055a 0x1b3c00485e30002) (w 0x1a241a7870e8057 0x92c3a986ef15ae 0x341c43d82d11282 0xa2c32781230b0a))) (q (q (w 0x25ec497897f0dae 0x253c36780390056 0xc00080090bc6 0x13a012c955004a) (w 0x274c18d86871a26 0x1efc24385591352 0xae849810107a6 0x256c0208f8b0ba5)) (q (w 0xac46b823f001a 0xf44a689290d9e 0x235a015c00112a2 0x256c123830302b2) (w 0x2534015805b1276 0x253c4948951007a 0x944f78003000a 0x943408ecd0002))))) (q (q (q (q (w 0x1d455d40038012 0x9600081091516 0xd6a015c1590001 0x421a019c0011516) (w 0x44948039887a 0x283a01ec00312a2 0xc5419c84370412 0x1d447984ed07f6)) (q (w 0xe541ad8a8b02ba 0x145436a803d12ca 0xc0008951002a 0x113449d403d8012) (w 0x254401d800112a2 0x11344a3403b8002 0x44a8803b126a 0xd6c0ab83828077))) (q (q (w 0x25941ca8105157a 0x145436a803d0076 0xc0008951002a 0x344ad403b8012) (w 0xc00480ff007b 0x24ec39685428083 0x254402080010087 0x544a689570076)) (q (w 0xee004800312a2 0xea020c9d50825 0x12cc0194005800a 0x111c073848a8067) (w 0x275469380131a12 0x23b431f84830466 0xfa41fc83fb19fe 0x21c4416855f1362)))) (q (q (q (w 0x1b941ea86d70e96 0x14ec2f385150112 0x4e34080090002 0x19046a281191bad) (w 0xe2c0a4903f1016 0x8cc4ea87d106f2 0x3436b801910f6 0xcc009835507ea)) (q (w 0x3fc2f389510b06 0x1425980010006 0x418c15f400d8012 0x143c7ff84af1dba) (w 0x178c3688abd0106 0x4c01e89288027 0x2407f8515001a 0x102006c003000a))) (q (q (w 0x3484381d90466 0x254429d80050966 0x182a002c0010006 0x3600483270412) (w 0x40cd810d033d 0x54002894c8027 0x16004800312a2 0x33a200cc0091906)) (q (w 0x215427386a908e2 0x7947c683ed0f2e 0x23ec104800d0bde 0x14ec122843d115a) (w 0x1fb42f3808f07aa 0x21c44d8887b0ea6 0x145467780190dae 0xc002800112a2)))))))) (q (q (q (q (q (q (q (w 0x8cc418400d8012 0x180447d80e70896 0x24cc1aa885f071e 0x1f443a989b1001a) (w 0x6436b887b10e2 0x33bc29d808f07aa 0x254428a8009000a 0x23ea006c0010006)) (q (w 0x114c00989d50b7a 0x14ec0068945048e 0x14544a8800519de 0x1600080090006) (w 0x16d447a815d06b5 0x672006c001125a 0x21144948165009a 0x3429884e91732))) (q (q (w 0x3630280050002 0x6630285b10009 0x107c1ba400d801a 0xce000817b06e6) (w 0x24445381190531 0x3de201dc0010012 0x2cea01ec53109d2 0x88401e89750076)) (q (w 0x13c17782f1084e 0x2ab41c58033078e 0x1f443a98d6b050e 0x352c43d81330fda) (w 0x181400280010dae 0xfd4004835509ee 0x2430285c5001a 0x142d8800d07ea)))) (q (q (q (w 0x16d4077400d8c0a 0x40bd821907a6 0x24ea01dc3f506aa 0x8f4015400d801a) (w 0x6600c894e8057 0x1cf201ec2fb1591 0x1400c8531080a 0x36000800d0c0a)) (q (w 0x1400680bd0031 0x662002c0090c0a 0x1145c3858d13aa 0x8cc29d81190b26) (w 0xa7c0f9400d8002 0xce44ea815b0142 0x228c03b8379002e 0x23c400688d7020e))) (q (q (w 0x42de8c831d9a 0x24a449d8009000a 0x3fc4ad85b112a2 0x275484340178012) (w 0x91c29d84530026 0x400b85b112a2 0x23c419f88d68027 0x24ec36b85b5039e)) (q (w 0x254200bc0010012 0x400980170072 0x5c226908c802f 0x3fc4ad80010026) (w 0x2542009c94f0012 0x4c00bc5b1052e 0xbfc4a240138012 0x76c6a840199266))))) (q (q (q (q (w 0x274c32f854d1bf2 0x159433687ed0fa2 0x34f443d886f0aea 0xd5436b803f152e) (w 0x5ec1c286e51c6a 0xfd41ea80090002 0x19c426b8aaa8073 0x1061ea83550dca)) (q (w 0x93a009c013129d 0x36ac4ad404d9aca 0x400480bd11ae 0x4c28a803b0026) (w 0x18a4049895a809f 0x145402780030c5a 0x2442980090026 0x23c4390804c80a7))) (q (q (w 0x14c4ad8ecd12a2 0x4004804f13de 0x24a40098515000a 0x2234019404d9276) (w 0xa0c304808d1406 0xce1fa835507aa 0xec01980190dad 0x40bd83850416)) (q (w 0x2400280130a2a 0x4647354019809a 0xe44a6403389d2 0x27bc46b89510066) (w 0x400985150006 0x1f8c304828e8067 0xf540198be70c2e 0x4c28a800307ea)))) (q (q (q (w 0x15d42b2854c8067 0x54402088970073 0x340d4894d0b1a 0x145400183f502f6) (w 0x1470b846703e2 0x23c40af89510466 0x228a006c0130002 0x2a24083894d06f2)) (q (w 0x119c80c800d11ae 0x23c470b815f0466 0xcc6418ecd12a2 0x6400186291c6a) (w 0x4c28a80050002 0x24a402686e50012 0xac000400d9276 0x18944ad40198026))) (q (q (w 0x4c0028009017a 0x644664005801a 0x16d405e8531080a 0x2443889b11542) (w 0x1436b80010026 0x256a002c009001a 0x2532013c419004e 0x91c3968a891666)) (q (w 0x18b44ab895111ae 0x2400189ef0032 0x1b9400080130a2a 0x24a40068005004e) (w 0x246f580bc8007 0x1600980010006 0x5943698c410b19 0x3600980010006)))))) (q (q (q (q (q (w 0x27bc4a8823f0049 0x4c28a8001000a 0x144a840198006 0x964298008800b) (w 0x340128f0711e1 0xc002893b11ae 0x1200cc0190002 0x6400980010a6a)) (q (w 0x91c0068ef88033 0x6400180130002 0x400980050a6a 0x24a4230805e8007) (w 0x2400186d71812 0x13a46bb8c08800b 0x40b180030012 0xad4161895a801b))) (q (q (w 0x312c60488111252 0x243188639120a 0xec46b40138006 0x8cc11389511252) (w 0x4009815f0336 0x2ad446b40198a2a 0x14544a889290076 0x3022002c001000a)) (q (w 0x6400980051e46 0x1600180090002 0xd343e882a715f5 0x24a44a6887b0b6a) (w 0x1429889ef0dae 0xc28a800102f6 0x53446b40058012 0x27cc2ad8f551962)))) (q (q (q (w 0x21ec4388d070ea6 0x40d286d712b6 0x20442f184f31896 0x24001894d1812) (w 0x323c120855a8027 0x20442aa8ddd08ea 0x240018c4b1812 0x400281650da6)) (q (w 0x3d5456e88d68033 0x256c3a989f308ea 0x69443d88710026 0x16d42aa86d711e2) (w 0x25346258c091022 0x1400c853113de 0x2400185150002 0x20245ec40059276))) (q (q (w 0x1c8c32787370a62 0x279a009c5550bc6 0x122400782e901be 0x178c0008531001a) (w 0x302462588110aaa 0x4ea006c0030012 0x2b9479983e908ee 0x21bc07887d1018a)) (q (w 0x205c2eb815f10f6 0x18d447886d7007e 0x25442da86fd0ad6 0x18e454488d7056e) (w 0x256c37285550c6e 0x312c60488110026 0x344a68001000a 0x23c2006c0090006))))) (q (q (q (q (w 0x24a401485b503de 0x18e46258c09001a 0xc00080050832 0x113c4f340058012) (w 0x240028030801b 0x144a7401389ee 0x10a012c5b10033 0x18c431c8c4b0586)) (q (w 0xc004801312b6 0x9e000802512a2 0x1ea00cc5bd0031 0x29c4006803502da) (w 0x27ac08c8d450b26 0x302436885e309ee 0x8cc013892902ba 0xc004801911e2))) (q (q (w 0x36000802512a2 0x3444007836701c9 0x27ac0098199181a 0x302436885e309ee) (w 0x8cc013892902ba 0xc004801911e2 0x4e000802512a2 0x279c67986931af1)) (q (w 0x21141748e111dc2 0x8cc0068013023a 0x178c368801911e2 0x27ac4a88c4b1812) (w 0x9c49484f7004a 0x204400180090002 0x253a000c0030012 0x140048001002e)))) (q (q (q (w 0xc342e780808003 0x13a42988a2b04c6 0x3a001c001099e 0x1b3c5cc845b0a4e) (w 0x265ba895a800b 0xb44006c0010cb1 0x1554145833d13ce 0x436785e306da)) (q (w 0x125c606800e8027 0x12cc19e8493097a 0x98c36785e31a4a 0x203421c40178002) (w 0x1c8c02440198b26 0x6542848200804b 0x368c29186c30002 0x256c131864f0026))) (q (q (w 0xbac21740278002 0x16d44788ecd0053 0xae000826312a2 0x44c03586cf1d99) (w 0xac2e18e670a5a 0x2dd44ad80270002 0x13540c0402792b6 0x6aa015cc090c9e)) (q (w 0x312a018c4e90896 0x24013895b0056 0x9600080248013 0x9e0048b7712b1) (w 0xc2004c00912b1 0x4101402b85ce 0x187c01384c88063 0x1502004c95b0012))))))) (q (q (q (q (q (q (w 0xae419a82c10492 0xcb43968b330902 0x400182630026 0x98c5158b6c8007) (w 0x17f2013c8bb0002 0x22ea019c63f05ca 0x144f34035805a 0x13a45cc800f01be)) (q (w 0x426782c70a62 0xec60489588077 0x3b8201dc027129e 0x2e1c00783690d6e) (w 0x178c29d80450b26 0x228a01fc0011812 0x108410a8315012e 0x8cc2e9855f13a2))) (q (q (w 0x235c62485bd11e2 0x302433a836d007e 0x136423a86f5098e 0x2429d8a2b16e2) (w 0x16c44a88c4b0002 0x9c01d893b12b2 0x401a40279176 0x1cb40928018806b)) (q (w 0xd401340198002 0x12dc11a89e4804f 0x235c144886300f2 0x120415c83350582) (w 0x5ec004832d0696 0xee0008263081e 0x242c10f8e610185 0x16cc01d893b07ea)))) (q (q (q (w 0x4c37285b511e2 0x1fb41c4894f12a2 0x274c43889b110f6 0x1b5c43c89f910de) (w 0x23c201dc9570012 0x25444aa85b50052 0xec131862d129e 0x30c78a40298002)) (q (w 0xfd410f8e610b66 0x21c44d8887b0fda 0x1b9436b886f13a6 0xa601480268077) (w 0x185201fc0010695 0x9dc741839101ce 0xcb416082b900ba 0x106000814504c6))) (q (q (w 0x2ea014d08d0051 0x18243f185c11352 0x36e433685670af6 0x3124108843b13a2) (w 0x1b941fa895511ae 0x1bd44a780130272 0x4e00085c30012 0x4c4a780031275)) (q (w 0x9c014838912ae 0x4e00b8ecc8007 0x20ac1c9861112a9 0x1b941fa8f6f065e) (w 0x274c43d87d1028a 0x24ec00bc6d710de 0x21ec3c087d10082 0xc4ab80090dae))))) (q (q (q (q (w 0x1a0c21d4003804e 0xfd46248211161e 0x10646b86e50dea 0x4e402080131275) (w 0x1a0400486f5129e 0x2400b80138002 0xfa407d84328083 0x349419d833d0926)) (q (w 0x8e431689550bc6 0x98c37a893b11e2 0x242de80410d02 0xa400180010026) (w 0xd02001c959004e 0x4e37289fd195e 0x21ec43787ed13a6 0x302430286d70cf2))) (q (q (w 0x134c79840298012 0x53c451895111ae 0x84410f821b129e 0x10600483890dea) (w 0x25c44bd813911c5 0xa410f82110082 0x253a014c6390002 0x446b89510272)) (q (w 0x9c01480028083 0xa400b80088053 0x11ec6634017804e 0xc1a021c2df0053) (w 0x16d452888f10056 0x44a7804111ae 0x16b40218af88057 0x1b942d9857310c6)))) (q (q (q (w 0x6dc72a88a28083 0x742968d01027a 0x1554015804112a2 0x24ec27b85e71812) (w 0x21c44d8887b0f02 0x253c36b887913f2 0x5c31c800912ae 0x340200ec0270006)) (q (w 0x2f4c0b385f70146 0x1d2a015c72d00ba 0x3a0c6dd81c30382 0x8e400c88d70056) (w 0x16c41b68951081a 0x255c49d895511e2 0x1b5c43d8781028a 0x42de86310012))) (q (q (w 0x7400b80030c72 0x155a001c959004e 0x14460440098002 0xc49440178002) (w 0x14460480308007 0xe4ac80010006 0xea436f401996ee 0x76000800304c6)) (q (w 0xa00cc019129d 0x423400c40278556 0x76001801d0a72 0x2542015cc7311ad) (w 0x6400185b117da 0xe00c800319b2 0xe00180270039 0x660008def0bc1)))))) (q (q (q (q (q (w 0x368a00ec5f915f1 0x9e000826305ca 0x25344ac8c490501 0x169419840318006) (w 0x4131806f0582 0x3c03a83f68083 0x11a425580410087 0x4131800301ee)) (q (w 0xc4c01988168083 0x98c00180411192 0xce000802712b6 0xb3c14485a505a1) (w 0x403782c1057a 0x10408d800e8083 0x98c4ad800101ee 0x170c20c80330e6a))) (q (q (w 0x400e40338002 0x116404f8030803b 0x400186f504c6 0x190a018c8bb0066) (w 0x199c00983010b8e 0x1b941fa8f6f1cc2 0x430286810006 0x21ec3f6895b1812)) (q (w 0x21bc4e988711362 0x349460440138dae 0x19dc67040338c9e 0x9a4604834f0a0a) (w 0xc009864f0066 0xc44ac89290002 0x312c0184013929e 0x205a009c9590026)))) (q (q (q (w 0xb449d40318bf2 0xb449f40338002 0xca020c001117e 0x4e2d888bb0026) (w 0x62022c0031299 0x98c3278da30d76 0x16cc2d740198002 0x33342858d1304fa)) (q (w 0x126430821f144a 0xc4435981210ca9 0xc173870d1072 0x19a4195404d8002) (w 0x1ef4636828500c6 0x338c6f887a11646 0x344c73f85b319d6 0xb5c2b5856907ce))) (q (q (w 0x1ef4195404f8002 0x2c47f28e470972 0x13c2e485b308f2 0x147c49b82d70282) (w 0x16b4139842318ea 0x1fb410f83f5144a 0x27cc43d87810fa2 0x27e443789d310e2)) (q (w 0x114027c6d710f2 0x2894192804880a7 0x2994652866f043e 0x1f443c089d300a6) (w 0x1b5c43d886f0fda 0x4c494821f008a 0x17242d680288093 0x12d420640298b66))))) (q (q (q (q (w 0xcb4115843305ca 0x98c4a586191202 0x15ac00c80538002 0x1b5c43889f30b86) (w 0x15e0098049008a 0x1b5c43889f30061 0x170c02940318002 0x98c02b80310032)) (q (w 0x11436b887113e6 0x400985b50092 0xc62b5895a8033 0x32942d98d831c45) (w 0x171c36b887b0f02 0x193c118848501ce 0x157c2b085690062 0x400c8013008a))) (q (q (w 0x14043578c688063 0x16cc663847f1d1e 0x205c79c80290b5a 0x256c372807f05be) (w 0x1f4434085e70a3e 0x21c44d889f310f6 0x11436b887913f2 0xc600080310026)) (q (w 0xc406e80491275 0x5e200cc0030032 0x98c5b682e501ce 0x6449440318002) (w 0x236404f82168033 0x1b5c2608a9110f2 0x25942e189690e5e 0x1a0c69e405391e6)))) (q (q (q (w 0x1d2c40b86471e72 0xabc4a589470a3e 0x240202bc0010b86 0x186202fc4c10062) (w 0x27cc2da805f0062 0x170c39786d710e2 0x12400c804500ae 0x6462540318026)) (q (w 0x13446a40318062 0xc2f4873511de 0x41318520809b 0x15c261818c80af) (w 0xa4468f82d10566 0x1345b681f90d7e 0x5ec2e1855f0ada 0x13600082630006))) (q (q (w 0x39c280843f0679 0x16d40268b6d05ca 0x21c44f9800104c6 0x1140188c4b0dae) (w 0x24a400980490032 0x2db41728e3a8027 0xc30d8b6c8033 0x1bda018c00104c6)) (q (w 0x36c423888b0052 0x87c37289d107b2 0x6600080188093 0x13ba009c01312b1) (w 0x1c54463896505c2 0x4a026c95b0006 0x256a02bc8bb05fa 0x17e00980030e2a))))))))) (q (q (q (q (q (q (q (q (w 0x62024c56b0091 0x1142b582630dca 0x179c02280490002 0x4c02b805f0132) (w 0xc200cc9571252 0x4c17b80190c5e 0x19dc282804a8027 0x256c3908b5905a2)) (q (w 0x66000836d0006 0x802024c00103f1 0x411740578002 0x1960008b6c80bf) (w 0x49a034c0010225 0x40e2406b8002 0x1d6000826080e7 0x9b203bc0010521))) (q (q (w 0x415440798002 0x1fe00081b880f7 0xac2040c0011685 0x40e540838002) (w 0x24600082c6811b 0xf9a049c00105cd 0x40e940958002 0x26e00080aa812f)) (q (w 0xdba050c00106bd 0x41bf40a38002 0x2a60008386814f 0xed2055c0010751) (w 0x423440b18002 0x2d600084588167 0x4e205bc0010851 0x479c40b98002)))) (q (q (q (w 0x2fe0008f96817b 0x142060c00106b9 0x408f40518002 0x31600083008187) (w 0x13d2066c00109c1 0x422440cf8002 0x34e000836c81a3 0x45a06ac001061d)) (q (w 0x451540d98002 0x376000827e81b7 0x98a06fc0010679 0x401640e18002) (w 0x39600083b0805b 0x972075c0010a31 0x401740ed8002 0x3be00081f4805f))) (q (q (w 0x1732078c00101ed 0x428240f38002 0x3de000811a81eb 0x164207cc0010c1d) (w 0x429040fb8002 0x3fe00082ec81fb 0x5ca080c00108dd 0x416e41038002)) (q (w 0x42600085a6820f 0x196a086c0010cd5 0x40d0410f8002 0x9c766898c8003) (w 0x1364ad8605009a 0x834089c63112b1 0x256c0228fa9129e 0x18c44644115809a))))) (q (q (q (q (w 0x4544608bd50db2 0x1344ad80130006 0x18c4137898c822b 0x4544bd88c712e2) (w 0x3ea44ad8013009a 0x16a4584404d808a 0x15402c80030166 0x3c4021806f057a)) (q (w 0x1114082405581c2 0x40d402a894f0bba 0x1dc02b80e712a2 0x10c03782c10662) (w 0xc01680f301e2 0x22ec07086050026 0x1b6a021c045009a 0x2542026c7270166))) (q (q (w 0x2fb44ac40558026 0x154318801313ba 0x10e4ab88bb0086 0xd3c3338c350e31) (w 0x166001864f01ea 0x3022037c00d2061 0x19dc16840198032 0x1de00180d3018a)) (q (w 0x1b6403b80191311 0x9c390894f16b2 0x664ad8fa90c9e 0x1b3c2f183f5144d) (w 0x3c5ca8474804f 0x31c67c8c0d0116 0x8fc36785351c52 0x6f464f408b89a6)))) (q (q (q (w 0xc8c451808b015a 0x3643678535062a 0x31432884748167 0x284c09986671bba) (w 0x15541fa8003174e 0x124411d40c78d9e 0xcdc00684750ab6 0x23c410488a30116)) (q (w 0x1b3c2aa85e3015a 0x1e41cd408b81b2 0x14d40af8ddd193e 0x31a056c6cf0aaa) (w 0x178c29a80b30116 0x4c2045c0ad0aaa 0x22c62488d70af2 0x302401380ad11e2))) (q (q (w 0x6401886f50dca 0x24ec022804300aa 0x15400a894f005a 0x2a145fc4027808a) (w 0x174a045c6cf001e 0x34941cd8be50d32 0x3d9c11f853500f2 0x13c41e140798aaa)) (q (w 0x1e404580730146 0x2ae4472823f01b2 0x178c36780ad11fe 0x1b6429a89891292) (w 0x2eaa039c02d0dea 0x3cc06f85dd087e 0x40d42f184df0006 0x3644ea8b8a80f3)))))) (q (q (q (q (q (w 0x3dda045c6b90d6e 0x28e33a80a508be 0x11d42ad849503ad 0x8fc81a89891ece) (w 0x1acc35b855d01b2 0x28c083808a814b 0x40d44c486b9014a 0xb4407181d08117)) (q (w 0xc7b38b7f0cee 0x220a052c0d30bc6 0xa6c18481f70266 0x187422884b104ee) (w 0x29433a8c430146 0x8fc06c812b0116 0x1e41fa85e309be 0x22e03990351312))) (q (q (w 0x4fc42d87ef1ced 0x274c50185bb0ce6 0x2a9418b831d1102 0x17742bc83db0686) (w 0x179c1fa80790116 0x1cc4a784df0006 0x10c4c480450032 0x25240138055206a)) (q (w 0x1540168027206a 0x15d40378a368033 0x2be478c8e3f08ea 0x398431f8651094a) (w 0x199c3f689b1018a 0x1b5c69e887b10e2 0x34c2f1800307ea 0x9e36785550dca)))) (q (q (q (w 0x18747708b2d0535 0x6600c88ba80df 0xc2039c1470829 0x261c003898d1896) (w 0x3fa00cc0190086 0x10e02a895b0e42 0x274c15080390039 0x21bc3f689f31362)) (q (w 0x253436b887b10e2 0x25641fa80130006 0x6428a80e10086 0x44a009c0550db2) (w 0x1644ad401d8db2 0x1b5c43789d31812 0x2d6403b403987ea 0x26244c8864f0e42))) (q (q (w 0x7636c801d0072 0xc4a680271811 0x256402a8013003a 0x1c2009c0550db2) (w 0x4c02a801d8006 0xe6001804a804f 0x404c4f981ed00c1 0x2bbc1c984570f96)) (q (w 0xc0264043828a 0x154013895901c2 0x16ec13e80428097 0xc2f3894d129e) (w 0x255437283f50032 0xe40258959000e 0x2ea009c013004e 0x34f42a684a5007a))))) (q (q (q (q (w 0x9e42df8b4a804f 0x11546a48c7504f6 0x1f4409e84010176 0x21bc4e9887b0f02) (w 0x18c401840398dae 0x1b3c2f1806e807b 0x11d42948d268087 0x10e400686910d2e)) (q (w 0x1034021867705a2 0x155436788f10472 0x1cb460485e301a6 0xf402280391276) (w 0x64018801300aa 0x3602a86d912b2 0x6600180990209 0x7400c8a3b12b1))) (q (q (w 0x255c02a8013001a 0xc431c800d9252 0x22ec06189588027 0x7602d895a8033) (w 0x360188f9b0019 0x4c006800712b1 0x4e2188972801b 0xe611f80d701f1)) (q (w 0xf61f981ff084d 0x258c018863112cd 0xe00680510006 0xc2021c533145d) (w 0x5e4ac800d002e 0x27e42b58029102d 0x3f12014c6d710f2 0x340b8807f0142)))) (q (q (q (w 0x10c00b84db11e2 0x10e4a7800d002e 0x179c33c8029021d 0x3ea4018800d005e) (w 0x10c48980430006 0xe02180030316 0x1b3436d87272119 0x3ec4021800d0006)) (q (w 0xe006803100a2 0x1a04014c0511f61 0x24ec00680030062 0x397c01480308007) (w 0xe0068003002e 0xdc5cf86b900ad 0x36c274849d0122 0x58c068400d8006))) (q (q (w 0x22d2006c0db001a 0x3dc24e40178b6a 0x5c298800c8053 0x116c7ab400d929e) (w 0x23742d58a5112f2 0x223c64d8e9d0c92 0x157c1fa86e5102e 0x274c43889b1014e)) (q (w 0xc4bb86d710de 0x25e40088004802f 0x1f441fa863100e6 0x1ebc01486d710f6) (w 0xf41eb83c91912 0x36ac58b88dd1326 0x1f444e9801712b6 0x1b5c43d886f0fda))))))) (q (q (q (q (q (q (w 0x13a406d80a70a62 0x25ac4a088c111ee 0xc006892f12fa 0x1414a895e800b) (w 0x25042bb8d6e800b 0x16002873d12fa 0x1b40f881ad0191 0x36114816f013a)) (q (w 0x14c40af8de70939 0xc27480db0122 0x65a00bc8bb0023 0x36411380ed08c6) (w 0xa60af80b50126 0x5e4a780171299 0xc04b803b12b5 0x126465880e48063))) (q (q (w 0x9dc3338c83136e 0xb5c04a8e7f1a26 0x274c51284231912 0x21ec43787ed0fa2) (w 0xc1fa84e9043e 0x6fc04980cf0dae 0x18c0c440378dea 0x2f5c3dc80e90656)) (q (w 0x16043d7874f0282 0x108c64482d70792 0x1f443c089d3144a 0xfd443d886f0fda) (w 0xdc46b86d7007b 0xc10f80970062 0x1400b89591252 0x87c04b801a8063)))) (q (q (q (w 0xc44a6401b8006 0xa1442e85ae8063 0x16cc00d83b30bbe 0xb5c04a8e7f1a26) (w 0x31d449b85ad0282 0x1d9c4e982730846 0xf43f687d10f02 0x1b5c485887b10de)) (q (w 0x25cc4b683f50076 0x25c10f8031125a 0xc002801703b2 0x202002c9511276) (w 0x18dc00bc1030182 0x6e00180091186 0xc00d8097002d 0x3b402b401b929a))) (q (q (w 0x1a4040403180d6 0x25c0818031001e 0x6c4b380091192 0x253c001800500ea) (w 0xc436400592a2 0x164ac80050013 0x235a00dc00312a5 0x11044cf40298052)) (q (w 0x16cc09f831f0e32 0x283c2e483d70792 0x15b410c8d690c52 0x21c44f980290036) (w 0x23c42d6887913f2 0x21bc4e985b507ea 0x1436b887b0fda 0x24a400188111176))))) (q (q (q (q (w 0x24a2004c00912a2 0x25440018097009e 0x164ac80050012 0x2e4c41e83190a95) (w 0x18f2004c21f101e 0xc7c4028a1317ba 0xf2c00484bf19d6 0x16b437289d107b2)) (q (w 0x262d983f5043e 0x2c8a002c0051275 0xb7c05e8ceb01ba 0x147c372874b1342) (w 0x33f44d8887b0fa2 0xa636b887113e6 0xb7c01480bd18e9 0x1f4428f86e50e96))) (q (q (w 0x1b5c43889b110f6 0x60008c828053 0x2042018c0031176 0xc601880378006) (w 0x5c41d280fb1f89 0x1d401880970e7a 0x1600180050da6 0xc605b8083001d)) (q (w 0x253c4ac800512a1 0xee1158dac800b 0x10e19687230869 0x9402180ef0819) (w 0x1cbc196803a804b 0x3a5a022c4c101de 0x1439e895b004a 0xc45dc40258006)))) (q (q (q (w 0x20407d809b1f02 0xb403a86d30206 0x96012894c8097 0x235c01fc045007d) (w 0x10aa022c6f50e7a 0x11ec59a8e05065a 0x274c4fc8863096e 0x21bc43c83e10c7e)) (q (w 0x1d2c40b85ad0b66 0xc2b986e50dae 0x11600b80451252 0x3bc02f80fd001d) (w 0xcb4049803b059a 0x18fc702842a809b 0x16cc2d684b708f6 0x27c431881705be))) (q (q (w 0x274c4fc804d11b2 0x21c443788791362 0x24ac02986d7065a 0x1142da88f301aa) (w 0xd401286f50dca 0x432012c951000a 0x11620c80970c6e 0x40b40128003000a)) (q (w 0x12012c003004a 0x15ac0144035806a 0xc28f88de8053 0xaec537895a809b) (w 0x2ac00780e702de 0xec077805f00ca 0x24c260872f065a 0xb627b802d0a92)))))) (q (q (q (q (q (w 0xb430c80290099 0x21c44f983890832 0x122016c73d0dae 0x103407786570eee) (w 0x3a5c01dc7230086 0x9401a873d005a 0x24a2016c003000a 0x9401684f70096)) (q (w 0x112012c951000a 0x14012902d0006 0x381423640258006 0xcb431f86490d42) (w 0x12dc4b886f705be 0x18cc2b985b30b5a 0xfc37288db10c6 0x25ac59c809712ea))) (q (q (w 0x21bc4e988711362 0x25b436b887913f2 0x1420c80250082 0xec6b3402d8006) (w 0x25ac59c8097005a 0x1064012804112da 0x359a016c003000a 0xa4260895b0e46)) (q (w 0xb44ae851f11b6 0x25ac04b896d1672 0x1420c80250082 0x1f44b640298006) (w 0x940028029125a 0x304c6af40058006 0x962b984410c92 0x12b2002c00512b1)))) (q (q (q (w 0x36006800f01da 0x228a014c1030061 0x15ac0498009001a 0x1b5404c895b11e2) (w 0x16d4023801b0d02 0x1436586df06a2 0x1fa004c0291252 0x2340778d2d1f8a)) (q (w 0x244a7400d80f6 0x256c01580988013 0xa600280090d02 0x24c42da800d11f1) (w 0x2bc212400d8006 0x1fc26287ed07d2 0xbcc0e381e9004a 0x312443288d702e2))) (q (q (w 0x11c08488f11252 0x342da85ad0b66 0x264372836b1176 0xb8436f802912b6) (w 0x1434086cb16ee 0x25b2004c94f0012 0x1ccc6ce8013010e 0xc00286d50012)) (q (w 0x1b2c3ae400992a2 0x244a7801b000e 0x42c4a94009800a 0x28ec0018192801b) (w 0x32004c0050012 0x1c676400d8006 0x4e0028009012e 0xc00982e10009))))) (q (q (q (q (w 0x2400280071c5e 0x16846894f0006 0x77a004c2110079 0xe4c0be86af1d1e) (w 0x24dc17d8a0f155a 0x21ec3e880050b86 0x12941fa887113e6 0x1b5c43789d31ede)) (q (w 0x5540cd40138dca 0xc00f894e804b 0x2e41b188be803f 0x238401088da8053) (w 0xa431488bb111e 0x8447d4029800a 0x22ec002894f0022 0x7c4ad86290052))) (q (q (w 0x253a008c0050036 0x4431b8929002e 0x52c00740118036 0x21407b80eb08ea) (w 0x118a00bc7211aca 0x57c054819f17d6 0x3a5a00fc5350466 0x1445d8003002e)) (q (w 0x16640e6401792b6 0x6c31b80168043 0xe446b4017929e 0x25344788ab9017e) (w 0x7e002801f0a6a 0x7c00180011251 0x18dc4a780170022 0x12000c8bb0036)))) (q (q (q (w 0xcc00080118032 0x5e20b84348003 0xa82000c0011175 0x4478887b0fda) (w 0x256c01088d6803f 0x40028009003e 0x2600d86370dae 0x11ac10783cb1739)) (q (w 0x274c0098e61004e 0x1fb43e889b11342 0x34f443d887110de 0x400285c30dae) (w 0x4e37283f50036 0x34042868d990181 0x14b464186cf1d0e 0x18a4009894d09d2))) (q (q (w 0xc00d80050012 0x2c455e85e48013 0x3c278816b1ee2 0x1b4c08180fb0136) (w 0x256c494800300ea 0x3e004801b0c6e 0xbd46598e610bd5 0x8141fd8c471a7a)) (q (w 0x26c443d87ed0dca 0x23c2009c6d710e2 0x2af4066801302e2 0x18a431b89291906) (w 0x400d8009001e 0x170c00e40018006 0x241a288f08013 0xcb400b86650cce)))))))) (q (q (q (q (w 0x24ec396800b1df6 0x18dc0018389000a 0x401180010036 0x13b2000c94f000a) (w 0x36ec507805d062a 0xfa41d38133005e 0x1d43688abd0746 0xc0008e968013)) (q (w 0x1436c89590003 0x1ab44c6400b929e 0x14000800b12e2 0x14ec06d80248003) (w 0x54843894d0466 0x4400088bb000a 0xe7c3088efe8017 0x145c08883f50e2e))) (q (q (w 0x4204801b0dae 0x3c2d08900801f 0x3e00080cb0b7a 0x3bfc308832f011d) (w 0x5141fa8d490726 0x21ec3e885150112 0xe7a008c86f13a6 0x1f440a283f517d2)) (q (w 0x1b5c43789d310f6 0x44494801b0002 0x320a008c0010dae 0x2600180110012) (w 0x14542e1806712b5 0x199c8418d3c8023 0x1cb419680170cca 0xc37a8005001e)))) (q (q (q (w 0x23bc3968100801f 0x4002800f0b7a 0x3bec49d400f8012 0x440048005001e) (w 0x2c00080050012 0x2e5b180008013 0x256401b800912b1 0x1436a80188013)) (q (w 0x2c4aa400f8012 0x14e44a680071252 0x3c39383c10dc2 0x14000800902ee) (w 0x64ab80090132 0xe4ac800310da 0xc003800d0001 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h47 h52 h58 h59 h63 h64 h92 h94 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2693017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R u1 Z3 1),(R u1 Z3 1)⟩,Z781,(R u63 Z1572 63),(R Z2592 u122 122)⟩,⟨⟨(R Z270 u5 5),Z3873,(R Z270 u5 5),(R Z270 u5 5)⟩,Z954,(R u37 Z1912 37),Z2859⟩,⟨⟨Z478,Z3979,Z478,Z478⟩,(R u85 Z1156 85),(R (R Z2143 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z587 u44 44),Z4141,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2353,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,Z797,(R (R Z1628 u28 28) u64 64),(R Z2644 u116 116)⟩,⟨⟨Z334,Z3901,Z334,Z334⟩,Z989,(R u47 (R u37 Z1960 37) 47),(R Z2908 u116 116)⟩,⟨⟨Z502,Z4041,Z502,Z502⟩,Z1197,(R Z2217 u111 111),Z3304⟩,⟨(R Z617 u92 92),(R Z1388 u92 92),Z2375,Z3501⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R u1 Z101 1),(R u1 Z101 1)⟩,Z817,Z1729,Z2764⟩,⟨⟨Z400,Z3931,Z400,Z400⟩,(R (R Z1041 u92 92) u116 116),Z2031,(R u121 Z2942 121)⟩,⟨⟨Z520,Z4070,Z520,Z520⟩,Z1223,(R Z2270 u100 100),Z3323⟩,⟨Z683,(R u85 Z1490 85),(R u47 Z2404 47),Z3564⟩⟩,⟨⟨⟨Z149,Z3824,Z149,Z149⟩,Z923,Z1811,(R Z2802 u117 117)⟩,⟨⟨(R u65 Z449 65),Z3954,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1086 21),(R u57 Z2070 57),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,(R u121 Z1268 121),Z2330,Z3378⟩,⟨Z751,Z1520,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,Z785,Z1584,(R u52 Z2601 52)⟩,⟨⟨Z287,Z3878,Z287,Z287⟩,Z968,(R u101 Z1932 101),Z2869⟩,⟨⟨Z486,Z4023,Z486,Z486⟩,(R u85 Z1166 85),Z2161,(R Z3205 u122 122)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4151,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1341,Z2361,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,Z805,(R (R Z1632 u28 28) u64 64),(R u52 Z2649 52)⟩,⟨⟨(R Z347 u69 69),Z3909,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u52 Z996 52),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨Z506,(R (R Z4053 u36 36) u100 100),Z506,Z506⟩,Z1204,(R Z2221 u111 111),Z3308⟩,⟨Z645,(R Z1392 u92 92),Z2379,Z3515⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,Z823,Z1757,Z2770⟩,⟨⟨Z404,Z3937,Z404,Z404⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2046,(R u121 Z3027 121)⟩,⟨⟨Z528,Z4076,Z528,Z528⟩,Z1227,(R Z2275 u100 100),Z3328⟩,⟨Z702,Z1503,(R (R Z2461 u44 44) u64 64),Z3572⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3833,(R Z164 u36 36),(R Z164 u36 36)⟩,Z927,(R u37 Z1875 37),(R u63 Z2811 63)⟩,⟨⟨Z460,Z3963,Z460,Z460⟩,(R u85 Z1109 85),(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨⟨Z551,Z4122,Z551,Z551⟩,(R u121 Z1280 121),Z2340,Z3401⟩,⟨Z761,Z1553,(R u52 Z2542 52),Z3617⟩⟩⟩,⟨⟨⟨⟨Z35,Z3697,Z35,Z35⟩,Z789,Z1596,Z2613⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,Z972,(R u101 Z1936 101),Z2889⟩,⟨⟨Z492,Z4027,Z492,Z492⟩,(R u85 Z1171 85),(R Z2168 u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z600,Z4165,Z600,Z600⟩,(R (R Z1365 u28 28) u59 59),Z2367,Z3473⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,Z809,Z1652,(R u52 Z2656 52)⟩,⟨⟨Z372,Z3915,Z372,Z372⟩,(R Z1010 u28 28),(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z511,Z4057,Z511,Z511⟩,Z1215,Z2253,(R Z3312 u127 127)⟩,⟨Z651,(R u21 Z1452 21),(R u63 (R u47 Z2388 47) 63),Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R u65 Z126 65),(R u65 Z126 65)⟩,Z898,Z1765,Z2791⟩,⟨⟨(R u1 Z420 1),Z3944,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2053,(R u121 Z3040 121)⟩,⟨⟨Z534,(R (R Z4105 u36 36) u100 100),Z534,Z534⟩,Z1232,(R u47 (R u37 Z2291 37) 47),Z3337⟩,⟨(R Z720 u94 94),Z1511,(R Z2482 u111 111),Z3579⟩⟩,⟨⟨⟨Z178,Z3859,Z178,Z178⟩,(R Z931 u81 81),(R u101 Z1891 101),(R u63 Z2826 63)⟩,⟨⟨Z469,(R (R Z3969 u36 36) u100 100),Z469,Z469⟩,(R u21 Z1130 21),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨Z557,Z4129,Z557,Z557⟩,Z1305,Z2344,Z3422⟩,⟨(R Z772 u111 111),Z1558,(R u52 Z2554 52),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,Z793,Z1606,Z2639⟩,⟨⟨(R Z324 u5 5),Z3895,(R Z324 u5 5),(R Z324 u5 5)⟩,Z982,(R u101 Z1940 101),Z2899⟩,⟨⟨Z498,Z4035,Z498,Z498⟩,Z1190,Z2198,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z613,Z1379,Z2371,Z3495⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,Z813,(R Z1656 u94 94),(R u52 Z2665 52)⟩,⟨⟨Z387,Z3924,Z387,Z387⟩,(R (R Z1037 u92 92) u116 116),Z2019,(R u121 Z2938 121)⟩,⟨⟨Z516,Z4063,Z516,Z516⟩,Z1219,Z2261,Z3318⟩,⟨(R Z668 u69 69),Z1470,(R u63 (R u47 Z2398 47) 63),Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z906 u17 17),(R (R Z1788 u33 33) u36 36),Z2796⟩,⟨⟨(R u65 Z437 65),Z3950,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1080 21),(R Z2062 u100 100),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z542,(R (R Z4111 u36 36) u100 100),Z542,Z542⟩,(R u57 Z1245 57),(R u101 Z2320 101),Z3351⟩,⟨Z724,Z1515,(R Z2486 u111 111),Z3598⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3863,(R Z189 u100 100),(R Z189 u100 100)⟩,Z941,(R u37 Z1906 37),Z2842⟩,⟨⟨Z473,Z3973,Z473,Z473⟩,(R u21 Z1141 21),Z2135,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z564,Z4134,Z564,Z564⟩,(R Z1313 u58 58),Z2348,Z3432⟩,⟨(R Z776 u111 111),(R u63 Z1562 63),Z2586,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,Z782,Z1574,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z271 u5 5),Z3874,(R Z271 u5 5),(R Z271 u5 5)⟩,Z956,(R u37 Z1913 37),(R u52 Z2860 52)⟩,⟨⟨Z479,Z4018,Z479,Z479⟩,(R u85 Z1157 85),Z2154,Z3186⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4144,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1338 u92 92) u122 122),Z2356,Z3443⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,Z800,(R (R Z1629 u28 28) u64 64),(R Z2645 u116 116)⟩,⟨⟨Z335,(R (R Z3906 u36 36) u100 100),Z335,Z335⟩,Z990,(R u47 (R u37 Z1969 37) 47),(R Z2910 u116 116)⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,Z1199,(R Z2218 u111 111),Z3305⟩,⟨(R Z640 u5 5),(R Z1389 u92 92),Z2376,Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R u1 Z102 1),(R u1 Z102 1)⟩,Z819,Z1732,Z2765⟩,⟨⟨Z401,Z3932,Z401,Z401⟩,(R u21 Z1044 21),(R Z2032 u36 36),(R u121 Z2943 121)⟩,⟨⟨Z521,Z4071,Z521,Z521⟩,Z1224,(R Z2271 u100 100),Z3325⟩,⟨Z684,(R u85 Z1493 85),Z2435,Z3566⟩⟩,⟨⟨⟨Z152,Z3825,Z152,Z152⟩,Z924,(R (R Z1812 u97 97) u100 100),(R Z2803 u117 117)⟩,⟨⟨(R u65 Z450 65),Z3957,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1103 85),(R u57 Z2074 57),Z3105⟩,⟨⟨Z547,Z4117,Z547,Z547⟩,(R u121 Z1271 121),Z2332,Z3384⟩,⟨Z753,Z1521,(R u121 Z2516 121),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,Z786,Z1585,(R u52 Z2604 52)⟩,⟨⟨Z288,Z3879,Z288,Z288⟩,Z969,(R u101 Z1933 101),(R u52 Z2872 52)⟩,⟨⟨Z488,Z4024,Z488,Z488⟩,(R u85 Z1167 85),(R Z2164 u122 122),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z592,Z4152,Z592,Z592⟩,Z1355,Z2362,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,Z806,Z1640,(R u52 Z2651 52)⟩,⟨⟨(R Z349 u69 69),Z3910,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u52 Z999 52),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨Z507,Z4054,Z507,Z507⟩,Z1205,(R Z2222 u111 111),Z3309⟩,⟨Z647,Z1393,(R u47 Z2383 47),Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,Z883,Z1758,Z2771⟩,⟨⟨Z405,Z3938,Z405,Z405⟩,(R u85 Z1060 85),Z2047,(R u121 Z3028 121)⟩,⟨⟨Z529,Z4077,Z529,Z529⟩,Z1228,Z2276,Z3331⟩,⟨Z706,Z1504,Z2473,Z3574⟩⟩,⟨⟨⟨Z172,Z3835,Z172,Z172⟩,Z928,(R u37 Z1879 37),(R u63 Z2815 63)⟩,⟨⟨Z462,Z3964,Z462,Z462⟩,(R u85 Z1112 85),(R u121 Z2096 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,(R Z1282 u81 81),Z2341,Z3408⟩,⟨Z762,Z1554,(R u52 Z2544 52),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3701,(R u1 Z36 1),(R u1 Z36 1)⟩,Z790,(R Z1601 u127 127),Z2632⟩,⟨⟨Z293,Z3883,Z293,Z293⟩,Z979,(R u101 Z1937 101),Z2893⟩,⟨⟨Z495,Z4030,Z495,Z495⟩,Z1180,(R Z2169 u122 122),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z602,(R (R Z1366 u28 28) u59 59),Z2368,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3747,(R u65 Z69 65),(R u65 Z69 65)⟩,Z810,(R (R Z1653 u92 92) u94 94),(R u52 Z2658 52)⟩,⟨⟨Z375,Z3918,Z375,Z375⟩,Z1016,(R u101 Z2000 101),(R u121 Z2935 121)⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,Z1216,Z2255,(R Z3314 u127 127)⟩,⟨Z656,(R u21 Z1456 21),(R u63 (R u47 Z2390 47) 63),Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,Z900,Z1782,Z2792⟩,⟨⟨(R u1 Z421 1),Z3945,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1076,Z2057,(R u121 Z3041 121)⟩,⟨⟨Z538,(R (R Z4106 u36 36) u100 100),Z538,Z538⟩,Z1235,(R u37 Z2296 37),Z3339⟩,⟨(R Z721 u94 94),Z1512,(R Z2483 u111 111),Z3589⟩⟩,⟨⟨⟨Z179,Z3860,Z179,Z179⟩,(R Z932 u81 81),(R u101 Z1895 101),(R Z2829 u53 53)⟩,⟨⟨Z470,Z3970,Z470,Z470⟩,(R u21 Z1131 21),(R u121 Z2109 121),(R (R Z3155 u117 117) u127 127)⟩,⟨⟨Z558,Z4130,Z558,Z558⟩,(R (R Z1310 u28 28) u58 58),Z2345,Z3424⟩,⟨(R Z773 u111 111),Z1559,(R u52 Z2557 52),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,Z794,Z1609,(R Z2641 u116 116)⟩,⟨⟨(R Z326 u5 5),Z3896,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z983 u81 81),(R u101 Z1941 101),Z2900⟩,⟨⟨Z499,(R (R Z4038 u36 36) u100 100),Z499,Z499⟩,Z1191,Z2200,Z3301⟩,⟨(R Z614 u92 92),Z1381,Z2372,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,Z814,(R Z1657 u92 92),(R u52 (R Z2670 u36 36) 52)⟩,⟨⟨Z389,(R (R Z3928 u36 36) u100 100),Z389,Z389⟩,(R Z1038 u116 116),Z2020,(R u121 Z2939 121)⟩,⟨⟨Z517,(R (R Z4067 u36 36) u100 100),Z517,Z517⟩,Z1220,Z2262,Z3319⟩,⟨(R Z669 u69 69),(R u85 Z1484 85),(R u63 (R u47 Z2399 47) 63),Z3546⟩⟩,⟨⟨⟨Z139,Z3820,Z139,Z139⟩,Z920,Z1808,Z2797⟩,⟨⟨(R u65 Z441 65),Z3951,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1081 21),(R Z2063 u100 100),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨Z543,(R (R Z4112 u36 36) u100 100),Z543,Z543⟩,(R u57 Z1248 57),(R u101 Z2322 101),Z3357⟩,⟨Z725,Z1516,Z2487,Z3602⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3864,(R Z190 u100 100),(R Z190 u100 100)⟩,Z944,(R u37 Z1908 37),Z2851⟩,⟨⟨Z474,Z3974,Z474,Z474⟩,(R u21 Z1142 21),(R (R Z2138 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,(R (R Z1314 u28 28) u58 58),Z2349,Z3433⟩,⟨Z777,(R u63 Z1563 63),(R (R Z2588 u116 116) u122 122),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,Z783,Z1580,Z2594⟩,⟨⟨Z284,Z3875,Z284,Z284⟩,(R Z959 u17 17),(R u37 Z1915 37),Z2863⟩,⟨⟨Z480,Z4019,Z480,Z480⟩,(R u85 Z1158 85),Z2156,Z3192⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4145,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1339 u94 94) u122 122),Z2358,Z3445⟩⟩,⟨⟨⟨Z61,Z3716,Z61,Z61⟩,Z801,(R Z1630 u64 64),Z2646⟩,⟨⟨Z344,Z3907,Z344,Z344⟩,Z992,(R u47 (R u37 Z1972 37) 47),(R Z2911 u116 116)⟩,⟨⟨Z504,Z4047,Z504,Z504⟩,Z1200,(R Z2219 u111 111),Z3306⟩,⟨(R Z642 u5 5),(R Z1390 u92 92),Z2377,Z3509⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,Z821,(R (R Z1735 u33 33) u36 36),Z2767⟩,⟨⟨Z402,Z3933,Z402,Z402⟩,(R u21 Z1046 21),(R Z2034 u36 36),(R u121 Z2944 121)⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,Z1225,(R Z2273 u100 100),Z3326⟩,⟨Z694,(R Z1496 u94 94),(R u47 Z2437 47),Z3569⟩⟩,⟨⟨⟨Z155,Z3829,Z155,Z155⟩,Z925,(R (R Z1813 u97 97) u100 100),(R Z2804 u117 117)⟩,⟨⟨Z455,Z3958,Z455,Z455⟩,(R u85 Z1106 85),(R u57 Z2080 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z548,Z4120,Z548,Z548⟩,(R u121 Z1274 121),Z2335,Z3385⟩,⟨Z756,Z1524,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,Z787,Z1587,Z2607⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,Z970,(R u101 Z1934 101),(R Z2883 u64 64)⟩,⟨⟨Z489,Z4025,Z489,Z489⟩,(R u85 Z1168 85),(R Z2166 u122 122),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z596,Z4162,Z596,Z596⟩,(R (R Z1363 u28 28) u59 59),Z2365,Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,Z807,Z1641,(R u52 Z2652 52)⟩,⟨⟨(R Z352 u69 69),Z3911,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1001,(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨Z508,Z4055,Z508,Z508⟩,Z1213,Z2250,Z3310⟩,⟨Z648,Z1447,(R u63 (R u47 Z2385 47) 63),Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,Z894,(R (R Z1760 u97 97) u100 100),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z408 1),Z3940,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1062 85),Z2051,(R u121 Z3029 121)⟩,⟨⟨Z531,(R (R Z4103 u36 36) u100 100),Z531,Z531⟩,Z1230,(R u47 (R u37 Z2278 37) 47),Z3333⟩,⟨(R Z718 u94 94),Z1506,Z2474,Z3575⟩⟩,⟨⟨⟨Z173,Z3854,Z173,Z173⟩,Z929,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u63 Z2823 63)⟩,⟨⟨Z463,Z3965,Z463,Z463⟩,(R Z1128 u94 94),(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨⟨Z555,Z4125,Z555,Z555⟩,Z1288,Z2342,Z3412⟩,⟨Z764,Z1556,(R u52 Z2545 52),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3703,(R u1 Z37 1),(R u1 Z37 1)⟩,Z791,(R Z1603 u127 127),Z2633⟩,⟨⟨(R Z296 u69 69),Z3885,(R Z296 u69 69),(R Z296 u69 69)⟩,Z980,(R u101 Z1938 101),Z2894⟩,⟨⟨Z496,Z4031,Z496,Z496⟩,Z1182,Z2170,(R u63 (R u47 Z3227 47) 63)⟩,⟨Z609,(R Z1367 u59 59),Z2369,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,Z811,(R (R Z1654 u92 92) u94 94),(R u52 Z2660 52)⟩,⟨⟨Z376,Z3919,Z376,Z376⟩,Z1021,(R Z2009 u111 111),(R u121 Z2936 121)⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,Z1217,Z2256,(R Z3315 u127 127)⟩,⟨Z660,(R u21 Z1461 21),(R u63 (R u47 Z2392 47) 63),Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,Z901,Z1783,Z2793⟩,⟨⟨Z429,Z3946,Z429,Z429⟩,(R u21 Z1077 21),(R Z2058 u100 100),Z3052⟩,⟨⟨Z539,(R (R Z4107 u36 36) u100 100),Z539,Z539⟩,(R u57 Z1239 57),(R u101 Z2310 101),Z3341⟩,⟨(R Z722 u94 94),Z1513,(R Z2484 u111 111),Z3591⟩⟩,⟨⟨⟨Z181,Z3861,Z181,Z181⟩,(R Z934 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2838⟩,⟨⟨Z471,Z3971,Z471,Z471⟩,(R u21 Z1133 21),(R Z2112 u97 97),Z3158⟩,⟨⟨Z559,Z4131,Z559,Z559⟩,(R (R Z1311 u28 28) u58 58),Z2346,Z3427⟩,⟨(R Z774 u111 111),(R u63 Z1560 63),Z2560,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,Z795,Z1620,(R Z2642 u116 116)⟩,⟨⟨Z331,Z3897,Z331,Z331⟩,(R Z985 u81 81),Z1957,(R Z2906 u116 116)⟩,⟨⟨Z500,Z4039,Z500,Z500⟩,Z1193,Z2205,Z3302⟩,⟨(R Z615 u92 92),Z1384,Z2373,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,Z815,(R (R Z1658 u92 92) u94 94),(R u52 (R Z2672 u36 36) 52)⟩,⟨⟨Z391,Z3929,Z391,Z391⟩,(R (R Z1039 u92 92) u116 116),Z2025,(R u121 Z2940 121)⟩,⟨⟨Z518,Z4068,Z518,Z518⟩,Z1221,Z2265,Z3321⟩,⟨(R Z670 u69 69),(R u85 Z1487 85),(R u63 (R u47 Z2401 47) 63),Z3550⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,Z921,Z1809,Z2799⟩,⟨⟨(R u65 Z443 65),Z3952,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1083 21),Z2064,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z544,Z4114,Z544,Z544⟩,(R u57 Z1251 57),(R Z2325 u111 111),Z3359⟩,⟨Z730,Z1518,Z2488,Z3603⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3866,(R Z191 u100 100),(R Z191 u100 100)⟩,Z945,(R u37 Z1910 37),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z475,Z3977,Z475,Z475⟩,(R u21 Z1143 21),(R (R Z2140 u44 44) u58 58),(R Z3182 u64 64)⟩,⟨⟨Z566,Z4138,Z566,Z566⟩,Z1322,Z2351,Z3434⟩,⟨Z778,(R u63 Z1566 63),(R (R Z2589 u116 116) u122 122),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3668,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z784,Z1582,(R u52 Z2600 52)⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,Z967,Z1931,(R u52 Z2866 52)⟩,⟨⟨Z481,(R (R Z4022 u36 36) u100 100),Z481,Z481⟩,(R u85 Z1159 85),Z2158,Z3198⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4150,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2359,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,Z804,(R (R Z1631 u28 28) u64 64),(R u52 Z2648 52)⟩,⟨⟨Z346,Z3908,Z346,Z346⟩,(R u52 Z993 52),(R u47 (R u37 Z1973 37) 47),(R u57 Z2924 57)⟩,⟨⟨Z505,Z4050,Z505,Z505⟩,Z1202,Z2220,Z3307⟩,⟨(R Z644 u5 5),(R Z1391 u92 92),Z2378,Z3510⟩⟩,⟨⟨⟨Z113,Z3764,Z113,Z113⟩,Z822,Z1755,Z2768⟩,⟨⟨Z403,Z3936,Z403,Z403⟩,(R u21 Z1050 21),Z2045,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z524,Z4075,Z524,Z524⟩,Z1226,(R Z2274 u100 100),Z3327⟩,⟨Z697,Z1501,(R u47 Z2439 47),Z3570⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,Z926,(R (R Z1814 u97 97) u100 100),Z2806⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,(R u85 Z1108 85),(R Z2086 u33 33),(R u57 Z3111 57)⟩,⟨⟨Z550,Z4121,Z550,Z550⟩,(R u121 Z1277 121),Z2339,Z3399⟩,⟨Z758,Z1525,Z2541,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3690,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z788,Z1591,Z2610⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,Z971,(R u101 Z1935 101),Z2887⟩,⟨⟨Z491,Z4026,Z491,Z491⟩,(R u85 Z1170 85),(R Z2167 u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z598,Z4163,Z598,Z598⟩,(R (R Z1364 u28 28) u59 59),Z2366,Z3470⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R u65 Z67 65),(R u65 Z67 65)⟩,Z808,Z1642,(R u52 Z2654 52)⟩,⟨⟨Z369,Z3914,Z369,Z369⟩,(R u52 Z1008 52),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨Z510,Z4056,Z510,Z510⟩,Z1214,Z2252,(R Z3311 u127 127)⟩,⟨Z650,(R u21 Z1449 21),(R u47 Z2387 47),Z3521⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R u65 Z125 65),(R u65 Z125 65)⟩,Z897,(R (R Z1761 u97 97) u100 100),Z2790⟩,⟨⟨(R u1 Z415 1),Z3943,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1066 85),Z2052,(R u121 Z3039 121)⟩,⟨⟨Z532,(R (R Z4104 u36 36) u100 100),Z532,Z532⟩,Z1231,(R u47 (R u37 Z2287 37) 47),Z3334⟩,⟨Z719,Z1507,Z2480,Z3578⟩⟩,⟨⟨⟨Z175,Z3858,Z175,Z175⟩,(R Z930 u81 81),(R u101 Z1889 101),(R u63 Z2824 63)⟩,⟨⟨Z465,Z3966,Z465,Z465⟩,Z1129,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨⟨Z556,Z4126,Z556,Z556⟩,Z1294,Z2343,Z3420⟩,⟨Z771,(R u63 Z1557 63),(R u52 Z2553 52),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3706,(R u1 Z38 1),(R u1 Z38 1)⟩,Z792,(R Z1605 u127 127),Z2636⟩,⟨⟨(R Z298 u69 69),Z3886,(R Z298 u69 69),(R Z298 u69 69)⟩,Z981,(R u101 Z1939 101),Z2895⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,Z1187,(R (R Z2194 u44 44) u59 59),(R u63 (R u47 Z3231 47) 63)⟩,⟨(R Z612 u92 92),Z1378,Z2370,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,Z812,(R (R Z1655 u92 92) u94 94),(R u52 Z2662 52)⟩,⟨⟨Z384,Z3923,Z384,Z384⟩,(R Z1036 u92 92),Z2011,(R u121 Z2937 121)⟩,⟨⟨Z515,Z4062,Z515,Z515⟩,Z1218,Z2259,Z3317⟩,⟨(R Z666 u69 69),(R u21 Z1467 21),(R u63 (R u47 Z2394 47) 63),Z3540⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,Z903,Z1785,Z2794⟩,⟨⟨(R u65 Z434 65),(R (R Z3949 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1078 21),(R Z2060 u100 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z541,(R (R Z4110 u36 36) u100 100),Z541,Z541⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3342⟩,⟨(R Z723 u94 94),Z1514,(R Z2485 u111 111),Z3596⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,Z936,Z1905,Z2839⟩,⟨⟨Z472,Z3972,Z472,Z472⟩,(R u21 Z1140 21),Z2117,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z560,Z4133,Z560,Z560⟩,(R (R Z1312 u28 28) u58 58),Z2347,Z3428⟩,⟨(R Z775 u111 111),Z1561,(R Z2566 u58 58),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,Z796,(R Z1627 u28 28),(R Z2643 u116 116)⟩,⟨⟨Z333,Z3900,Z333,Z333⟩,(R Z988 u81 81),Z1958,(R Z2907 u116 116)⟩,⟨⟨Z501,Z4040,Z501,Z501⟩,Z1196,Z2211,Z3303⟩,⟨(R Z616 u92 92),Z1385,Z2374,Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,Z816,Z1712,Z2753⟩,⟨⟨Z396,Z3930,Z396,Z396⟩,(R (R Z1040 u92 92) u116 116),Z2026,(R u121 Z2941 121)⟩,⟨⟨Z519,Z4069,Z519,Z519⟩,Z1222,Z2268,Z3322⟩,⟨Z671,(R u85 Z1488 85),(R u63 (R u47 Z2402 47) 63),Z3563⟩⟩,⟨⟨⟨Z146,Z3823,Z146,Z146⟩,Z922,Z1810,(R Z2800 u117 117)⟩,⟨⟨(R u65 Z446 65),Z3953,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1085 21),(R u57 Z2067 57),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z545,Z4115,Z545,Z545⟩,(R u121 Z1265 121),Z2329,Z3375⟩,⟨(R u47 Z731 47),Z1519,(R u57 Z2490 57),Z3608⟩⟩,⟨⟨⟨Z247,Z3868,Z247,Z247⟩,Z953,(R u37 Z1911 37),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z476,Z3978,Z476,Z476⟩,Z1154,(R (R Z2141 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨Z570,Z4139,Z570,Z570⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2352,Z3437⟩,⟨Z780,(R u63 Z1571 63),(R (R Z2591 u116 116) u122 122),Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

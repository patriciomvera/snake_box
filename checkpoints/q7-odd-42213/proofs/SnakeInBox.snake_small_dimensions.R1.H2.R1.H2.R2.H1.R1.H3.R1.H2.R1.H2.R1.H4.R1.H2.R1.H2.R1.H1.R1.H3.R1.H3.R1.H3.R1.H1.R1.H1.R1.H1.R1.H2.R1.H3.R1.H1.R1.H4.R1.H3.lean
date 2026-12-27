import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2721147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772418144) (lf 57349) (lf 57349)) (lf 35738221977629) (lf 9298154428528259072156) (lf 3424565)) (node (lf 12147990677) (lf 1630403) (lf 136904835899593) (lf 3260777)) (node (lf 55528357404677) (lf 6241755205) (lf 2007267) (lf 138548935098396)) (node (lf 12819243183) (lf 9002984002601856041108) (lf 1153061709118423230) (lf 12885450816))) (node (node (node (lf 13221601413) (lf 16644923512) (lf 13221601413) (lf 13221601413)) (lf 106115557073053) (lf 123160269373646) (lf 3178821)) (node (lf 14563942537) (lf 117111478853765) (lf 2056427) (lf 3424633)) (node (lf 11745435815) (lf 7449731143) (lf 16980549813) (lf 16643981342)) (node (lf 106114751766697) (lf 16711885001) (lf 17249050849) (lf 14228676692))) (node (node (lf 11342585993) (lf 69823216607263) (lf 6913040483) (lf 3178833)) (node (lf 121508719730829) (lf 13826056386) (lf 69826438291503) (lf 3506559)) (node (lf 876591) (lf 53331750363153) (lf 8389615675) (lf 16643981347)) (node (lf 3557187621) (lf 68725718605909) (lf 3416479) (lf 17046683715))) (node (node (lf 6493974569610265067656) (lf 141300197744829) (lf 9003074083391570215076) (lf 3178845)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 17248886961) (lf 10469228572)) (node (lf 7315365933) (lf 5839151123) (lf 9445872513900345131228) (lf 16912810108)) (node (lf 20938489908) (lf 139103053766869) (lf 3227941) (lf 14227955796)))) (node (node (node (node (lf 286739) (lf 15301656676) (lf 286739) (lf 286739)) (lf 68723570810925) (lf 53332690034719) (lf 3211577)) (node (lf 14295670933) (lf 46734412161093) (lf 16712016041) (lf 3309933)) (node (lf 95119098552453) (lf 14027432133) (lf 2056403) (lf 12080021534)) (node (lf 16040452263) (lf 188022797295698) (lf 17249067261) (lf 12885606464))) (node (node (node (lf 7231862348606289805445) (lf 17047576702) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 139100905971885) (lf 12986944728738600452128) (lf 3260743)) (node (lf 50029859676187) (lf 7822338331541218279556) (lf 13429720636300764741676) (lf 3539321)) (node (lf 128104447402149) (lf 14966989007) (lf 2039929) (lf 12080021539)) (node (lf 12953460909) (lf 6241869851) (lf 17249018049) (lf 15033983072))) (node (node (lf 24740957921293) (lf 12953575599) (lf 59930430971973) (lf 3391829)) (node (lf 10551816850933027127310) (lf 57729796874311) (lf 17114718383) (lf 11275468816)) (node (lf 1532077) (lf 14027448465) (lf 16980599003) (lf 12886278208)) (node (lf 33538661720085) (lf 53332555767837) (lf 3383707) (lf 123158724870216))) (node (node (lf 7674638256168252833928) (lf 141300197728417) (lf 13208364209916567371814) (lf 3408225)) (node (lf 15100813469) (lf 1695949) (lf 1153052362330144944) (lf 105563585773596)) (node (lf 12684992677) (lf 51132995510293) (lf 9335178535360133824700) (lf 13087703092)) (node (lf 94905178124558541550665754) (lf 139103322218709) (lf 3162411) (lf 139652204838996)))) (node (node (node (node (lf 1089541) (lf 138553766936676) (lf 1089541) (lf 1089541)) (lf 106115557187741) (lf 69825498701855) (lf 3211583)) (node (lf 117110136283269) (lf 55530236715013) (lf 1925227) (lf 3285391)) (node (lf 125905424130181) (lf 15906480325) (lf 1728691) (lf 13422362654)) (node (lf 1450033) (lf 136904298930389) (lf 141304358969569) (lf 12885778496))) (node (node (lf 1122313) (lf 9298023808194401697964) (lf 1585320401323032608) (lf 3490121)) (node (lf 14631256219) (lf 47834058006599) (lf 15906676909) (lf 3391869)) (node (lf 128104447385737) (lf 16040714439) (lf 1153058410180968664) (lf 13422362659)) (node (lf 12953460881) (lf 16846135515) (lf 3162371) (lf 1597542))) (node (node (lf 95118293082253) (lf 17114325167) (lf 13134568226422339960868) (lf 3539285)) (node (lf 18144022470673) (lf 12101532530700077023240) (lf 16040960209) (lf 109960827043856)) (node (lf 1925307) (lf 15101206729) (lf 2072701) (lf 14228455508)) (node (lf 1098981675319574692) (lf 68725718556749) (lf 3326229) (lf 15772221512))) (node (node (lf 46731190509587) (lf 1153027620231053472) (lf 66527500755045) (lf 3539297)) (node (lf 15100813457) (lf 1695939) (lf 1153051262549885104) (lf 116558702215196)) (node (lf 8707709976289488437388) (lf 1531270608053633044) (lf 1720444884832075870) (lf 123157382692916)) (node (lf 16845873339) (lf 139103322218653) (lf 3309867) (lf 876630)))) (node (node (node (node (lf 10000343173) (lf 16643981414) (lf 10000343173) (lf 10000343173)) (lf 139100906021021) (lf 52232641437727) (lf 3440961)) (node (lf 1319049) (lf 117111747322053) (lf 1007723) (lf 3391859)) (node (lf 1026915284316102788) (lf 6376005711) (lf 16712114389) (lf 15301640222)) (node (lf 97318524493969) (lf 16711885013) (lf 141304358772929) (lf 139650862661696))) (node (node (lf 110510650499205) (lf 69823350956091) (lf 9445746397716005191840) (lf 3260747)) (node (lf 51131384602653) (lf 56630687948871) (lf 139104127590573) (lf 3359103)) (node (lf 1044928033423917192) (lf 1712209) (lf 140754200363224) (lf 15301640227)) (node (lf 1482931) (lf 1810525) (lf 3252619) (lf 16643981379))) (node (node (lf 17043571204103) (lf 35738356260897) (lf 9003074085041039229124) (lf 3473751)) (node (lf 53328528793617) (lf 8560262142083443769540) (lf 16040730801) (lf 9664512016)) (node (lf 3288702989) (lf 1728595) (lf 1711436586065690684) (lf 1376358)) (node (lf 1564851) (lf 105181121531399715726917660) (lf 3522845) (lf 14227783764))) (node (node (lf 46732801122309) (lf 581699) (lf 1621361843598295112) (lf 3359079)) (node (lf 417827) (lf 1925339) (lf 811091) (lf 10469818396)) (node (lf 7449468967) (lf 121510330671253) (lf 14093884496544365527102) (lf 15772057652)) (node (lf 68723839311931) (lf 139103053652125) (lf 3277107) (lf 17046683734))))) (node (node (node (node (node (lf 286725) (lf 136354475212896) (lf 286725) (lf 286725)) (lf 68723839311925) (lf 1826911) (lf 3473717)) (node (lf 14295474325) (lf 1728707) (lf 136904835899561) (lf 3178861)) (node (lf 55528894275589) (lf 7315497029) (lf 2007251) (lf 139648446742556)) (node (lf 16040468655) (lf 9003002017000365523092) (lf 1153061708313116862) (lf 13087801408))) (node (node (node (lf 11074183301) (lf 16912449643) (lf 11074183301) (lf 11074183301)) (lf 139101174472877) (lf 139652943790286) (lf 3227973)) (node (lf 118757994430600) (lf 125907571875973) (lf 1941613) (lf 3449251)) (node (lf 11678318759) (lf 7449862223) (lf 16443547861) (lf 16912449566)) (node (lf 97318390276241) (lf 1117015867454554312) (lf 17249050817) (lf 704579))) (node (node (lf 13490069641) (lf 11732417495893935505438) (lf 128658163130562) (lf 3211601)) (node (lf 8117288054694580748428) (lf 1646665) (lf 13503516619794991923246) (lf 3539327)) (node (lf 876603) (lf 12396576851988690042896) (lf 8523833435) (lf 16912449571)) (node (lf 29140480991253) (lf 51133398294557) (lf 3449251) (lf 17047249022))) (node (node (lf 7674566190327676371080) (lf 106115691323553) (lf 9003074085041038983332) (lf 3277149)) (node (lf 53330676293649) (lf 8560262142083443753096) (lf 15638077617) (lf 10469269532)) (node (lf 11879686309) (lf 14698586323) (lf 9445872513900345131196) (lf 17047027838)) (node (lf 20938948660) (lf 121510733455517) (lf 3227943) (lf 15772319828)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301697636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 68723570810909) (lf 53332690001999) (lf 3227961)) (node (lf 99516339626117) (lf 55530505183301) (lf 15638012073) (lf 3211631)) (node (lf 125905692598437) (lf 14832771277) (lf 2056371) (lf 12885426206)) (node (lf 12819226767) (lf 188022327492678) (lf 141304359002337) (lf 123158187999296))) (node (node (node (lf 4764803079) (lf 138555109113976) (lf 4764803079) (lf 4764803079)) (lf 139100905971869) (lf 1585320401457348640) (lf 3375433)) (node (lf 32437673615379) (lf 8412634141899923931268) (lf 13429788191944845393964) (lf 3187075)) (node (lf 97318121824393) (lf 16040730831) (lf 25233924200) (lf 12885426211)) (node (lf 106114751733905) (lf 8255168603) (lf 141303956119745) (lf 15301640259))) (node (node (lf 42333143965709) (lf 17114341567) (lf 13134568226422340206660) (lf 3424597)) (node (lf 10551960982613844549658) (lf 57729796874309) (lf 16040714415) (lf 98965710602256)) (node (lf 1925293) (lf 123709085556937) (lf 16980598971) (lf 1376323)) (node (lf 11363464594523139899412) (lf 68725987057741) (lf 3178761) (lf 125357748158536))) (node (node (lf 1812111379) (lf 869299194305052832) (lf 13208337187768711561254) (lf 3440993)) (node (lf 106113677893777) (lf 1679555) (lf 1071986469257216176) (lf 10469531676)) (node (lf 15906218149) (lf 1531274456545771588) (lf 9445872510601273245884) (lf 109963242962996)) (node (lf 12819341499) (lf 123709890928797) (lf 3195179) (lf 15033172054)))) (node (node (node (node (lf 2483200005) (lf 139653278580836) (lf 2483200005) (lf 2483200005)) (lf 139101174472891) (lf 69825364451415) (lf 3350935)) (node (lf 1319061) (lf 55531042086981) (lf 893035) (lf 3342703)) (node (lf 99517413499013) (lf 13758931085) (lf 1126034062429536434) (lf 14227767326)) (node (lf 35737416605713) (lf 15101272277) (lf 141304358969537) (lf 15772155968))) (node (node (lf 1188959098322862084) (lf 9298023808194401632412) (lf 141302345474209) (lf 3162443)) (node (lf 1286173) (lf 56630687899719) (lf 16980484301) (lf 3416479)) (node (lf 792726454291169416) (lf 13893165199) (lf 140754200461544) (lf 14227767331)) (node (lf 1466419) (lf 14967070931) (lf 3187075) (lf 1925187))) (node (node (lf 95118293049477) (lf 1144019871287689390) (lf 128108474179749) (lf 3359063)) (node (lf 35736342749213) (lf 12101532530700077006856) (lf 16040960177) (lf 116557896908816)) (node (lf 128655344124076) (lf 14027399313) (lf 68727732019293) (lf 1376342)) (node (lf 1098981675319574676) (lf 51132995575837) (lf 3244315) (lf 136352864600136))) (node (node (lf 46732801122323) (lf 1153027620096835744) (lf 57731273498697) (lf 3375461)) (node (lf 15101075617) (lf 1794255) (lf 1007715) (lf 10469687324)) (node (lf 1433647) (lf 12544200348022960848916) (lf 1720444884832075838) (lf 125356405981236)) (node (lf 9224227824150620029082) (lf 139103053717709) (lf 3326251) (lf 1925206)))) (node (node (node (node (lf 11074084997) (lf 16912449638) (lf 11074084997) (lf 11074084997)) (lf 106115557138605) (lf 69825364418591) (lf 3506497)) (node (lf 1777825) (lf 125907840344261) (lf 1941739) (lf 3252619)) (node (lf 1026919682631049348) (lf 7449747535) (lf 16712114357) (lf 835614)) (node (lf 11879702697) (lf 136904298930377) (lf 17249050873) (lf 13422362691))) (node (node (lf 11342520453) (lf 69823350956079) (lf 9445746397716005126304) (lf 3293515)) (node (lf 85837127663781805736280084) (lf 56630687883271) (lf 9298226494919463764140) (lf 3383707)) (node (lf 1044931881915957384) (lf 53331750412361) (lf 2056315) (lf 835619)) (node (lf 12550840499) (lf 53332555817045) (lf 3293443) (lf 16644595832))) (node (node (lf 25840603766799) (lf 11806208975238779502624) (lf 9003074085041039229092) (lf 3490135)) (node (lf 53330676293663) (lf 7969930299079227113608) (lf 17248919785) (lf 15771762704)) (node (lf 7315267629) (lf 5839167571) (lf 1711436586065559612) (lf 1376363)) (node (lf 1564839) (lf 105181121517887267174711324) (lf 3359007) (lf 123159530176596))) (node (node (lf 10182836931262867980292) (lf 680003) (lf 16712016101) (lf 3408231)) (node (lf 811043) (lf 1053962173398220994) (lf 679987) (lf 10469859356)) (node (lf 7449600047) (lf 9003002018649834406084) (lf 141304358756543) (lf 136351522422836)) (node (lf 68723570860085) (lf 9298167940976811344076) (lf 3309875) (lf 125359358771296))))) (node (node (node (node (node (lf 155655) (lf 138553498501216) (lf 155655) (lf 155655)) (lf 68723839311917) (lf 53332690034775) (lf 3506485)) (node (lf 12147925125) (lf 1859779) (lf 128108474212521) (lf 3195245)) (node (lf 10773132750418740527108) (lf 7315628109) (lf 2007219) (lf 286750)) (node (lf 12819226791) (lf 9003002018649834291348) (lf 1148555359906676926) (lf 109964048269376))) (node (node (node (lf 13221666949) (lf 16913358972) (lf 13221666949) (lf 13221666949)) (lf 139101174472861) (lf 1843297) (lf 3162439)) (node (lf 17044376608787) (lf 117111747289221) (lf 68726792429645) (lf 3473785)) (node (lf 97318121824421) (lf 7449731087) (lf 16443547829) (lf 17046683678)) (node (lf 11879686313) (lf 1794139) (lf 141304224555201) (lf 1597526))) (node (node (lf 110512261177481) (lf 12953575611) (lf 1876069) (lf 3293521)) (node (lf 8117414157133615890572) (lf 44535120453701) (lf 13503584176538449985582) (lf 85771570872336)) (node (lf 10994736881380318609442) (lf 14027448521) (lf 8523833403) (lf 17046683683)) (node (lf 4094074901) (lf 53332555767885) (lf 3514795) (lf 116561655005256))) (node (node (lf 7674638247921714299016) (lf 106115557105825) (lf 61029942616135) (lf 3318163)) (node (lf 10805813393) (lf 876623) (lf 17248690353) (lf 11275567132)) (node (lf 12685025453) (lf 119860996235458) (lf 9445872513900345000124) (lf 105565196386356)) (node (lf 20938948672) (lf 139103053766813) (lf 3260711) (lf 136353669906516)))) (node (node (node (node (lf 1597573) (lf 15772450916) (lf 1597573) (lf 1597573)) (lf 95507501207548606221221916) (lf 69825498701911) (lf 3391803)) (node (lf 117108525670533) (lf 55531042054213) (lf 136904835670185) (lf 3244399)) (node (lf 99517145063557) (lf 15906513101) (lf 1859795) (lf 548894)) (node (lf 16040583343) (lf 188022797295686) (lf 141304359002305) (lf 125357211287616))) (node (node (node (lf 2617368583) (lf 139654620758136) (lf 2617368583) (lf 2617368583)) (lf 139100905906333) (lf 12986944728738600452128) (lf 3408201)) (node (lf 10404369013426366930962) (lf 8412670172895966150788) (lf 16980484325) (lf 3219847)) (node (lf 128104984289447) (lf 14027448463) (lf 141303956283609) (lf 548899)) (node (lf 12953460905) (lf 104576584825608357357961242) (lf 17248821441) (lf 15302418532))) (node (node (lf 86321394720901) (lf 140200686117039) (lf 13134568226422340206628) (lf 3473749)) (node (lf 10551960982613844549646) (lf 12101532530700077023300) (lf 1144045712696787118) (lf 9664225296)) (node (lf 1532079) (lf 14027432137) (lf 17114816731) (lf 1597608)) (node (lf 103915996881045) (lf 53332555702301) (lf 3178773) (lf 13422608456))) (node (node (lf 3422724115) (lf 1153027620231151792) (lf 13208364209916567142438) (lf 3490145)) (node (lf 123708011454621) (lf 1794253) (lf 1153052362329948336) (lf 13087506460)) (node (lf 12684992653) (lf 12544200348022960848916) (lf 2089087) (lf 116560312827956)) (node (lf 12685107379) (lf 139103322218701) (lf 3244331) (lf 15301640278)))) (node (node (node (node (lf 4630683653) (lf 876646) (lf 4630683653) (lf 4630683653)) (lf 103916399665309) (lf 52232909938719) (lf 3375425)) (node (lf 1220745) (lf 97926090784102505085681668) (lf 909419) (lf 3482023)) (node (lf 125906229436549) (lf 15906611405) (lf 16980582645) (lf 704542)) (node (lf 1369121227842879504) (lf 136903762026697) (lf 17249067233) (lf 136352327729216))) (node (node (lf 9731907717) (lf 9298010295745849426076) (lf 141302345441441) (lf 3195211)) (node (lf 51129237069845) (lf 47833655336967) (lf 16980484269) (lf 3441021)) (node (lf 1044931881915957412) (lf 16040845519) (lf 140754200461528) (lf 704547)) (node (lf 3959857203) (lf 14967070875) (lf 3195139) (lf 1597547))) (node (node (lf 112710479093893) (lf 1581121) (lf 130307497435301) (lf 3408215)) (node (lf 53328528793629) (lf 110514274869385) (lf 16040927441) (lf 9664380944)) (node (lf 1417261) (lf 15101206673) (lf 68726792364093) (lf 15033761888)) (node (lf 1098977826827436180) (lf 68725718556701) (lf 3277083) (lf 138551887888456))) (node (node (lf 46731190509573) (lf 1597507) (lf 66527500755017) (lf 3391845)) (node (lf 303139) (lf 1925327) (lf 1007699) (lf 123155772080156)) (node (lf 3288719399) (lf 1531274456545656852) (lf 1720444884831944766) (lf 12080431156)) (node (lf 1548349) (lf 121510330736797) (lf 3211569) (lf 16643981398)))) (node (node (node (node (lf 13221568645) (lf 17046683750) (lf 13221568645) (lf 13221568645)) (lf 106115557138589) (lf 140202833862875) (lf 3522881)) (node (lf 1777801) (lf 112713432342661) (lf 1958123) (lf 3375481)) (node (lf 1368103) (lf 5436465167) (lf 16980549861) (lf 876574)) (node (lf 106114751783057) (lf 15101272265) (lf 141304224751841) (lf 13423370312))) (node (node (lf 13490004101) (lf 69823350956063) (lf 9445746397715736690848) (lf 3342667)) (node (lf 85837127663781805736230924) (lf 98530627489893313900199942) (lf 1957999) (lf 3408255)) (node (lf 1044931881915941000) (lf 53331750412305) (lf 8523849851) (lf 876579)) (node (lf 1532083) (lf 68725987057755) (lf 3326211) (lf 16912449603))) (node (node (lf 43432789811215) (lf 106115691421873) (lf 8707908163813707907236) (lf 3539287)) (node (lf 35736342732817) (lf 8560226109437932765320) (lf 17248919761) (lf 136349106503696)) (node (lf 4094009381) (lf 6107603027) (lf 1711436585126035516) (lf 1925288)) (node (lf 12752142502) (lf 123709890978005) (lf 3440927) (lf 125358553464916))) (node (node (lf 10182981046450943836164) (lf 811075) (lf 15638241481) (lf 3424615)) (node (lf 1351717) (lf 6241787981) (lf 1666398938913718322) (lf 15771861020)) (node (lf 7449468943) (lf 8117540287063797563540) (lf 1153061709118554334) (lf 138550545711156)) (node (lf 68723570860061) (lf 8265136760400524181660) (lf 3375413) (lf 15033221216))))) (node (node (node (node (node (lf 286727) (lf 139653010145376) (lf 286727) (lf 286727)) (lf 68723839311901) (lf 69825498701915) (lf 3522869)) (node (lf 14295408773) (lf 1613893) (lf 16712016073) (lf 3260781)) (node (lf 99517413531813) (lf 100344827939109294114897932) (lf 2056419) (lf 1376286)) (node (lf 11745419407) (lf 1540282755446358086) (lf 141304359002361) (lf 116561118134336))) (node (node (node (lf 13221798021) (lf 17046683755) (lf 13221798021) (lf 13221798021)) (lf 103915996946589) (lf 1585320401457348688) (lf 3211591)) (node (lf 32437673631771) (lf 125908377182341) (lf 68726792429613) (lf 3506553)) (node (lf 92919941079177) (lf 14027448519) (lf 16443416757) (lf 1376291)) (node (lf 106114751766673) (lf 6376104027) (lf 17249018081) (lf 15033172035))) (node (node (lf 13490266249) (lf 140200686117051) (lf 59930162520133) (lf 3375445)) (node (lf 34636831121435) (lf 57729259987013) (lf 17114718415) (lf 9663922192)) (node (lf 1433773) (lf 15101206735) (lf 17114833147) (lf 12080971828)) (node (lf 3557072917) (lf 68725987057749) (lf 3547567) (lf 13422477384))) (node (node (lf 7674638256168252850312) (lf 141300197728433) (lf 13208364209916567371846) (lf 3375457)) (node (lf 12953329821) (lf 12175328519692063703106) (lf 1153052362330144976) (lf 98966515908636)) (node (lf 15906250925) (lf 1744981) (lf 9445872513899808129212) (lf 12080144436)) (node (lf 4228358203) (lf 123709890928845) (lf 3309863) (lf 138552693194836)))) (node (node (node (node (lf 1589380) (lf 136354743648356) (lf 1589380) (lf 1589380)) (lf 106115557187765) (lf 53332690001951) (lf 3178813)) (node (lf 117110136348821) (lf 46734143692805) (lf 1117020815994978472) (lf 3260783)) (node (lf 125906229469349) (lf 14832738501) (lf 1859763) (lf 1597470)) (node (lf 8781505959783715618958) (lf 123709622493385) (lf 17249067257) (lf 12885737536))) (node (node (node (lf 4764852231) (lf 139654889193596) (lf 4764852231) (lf 4764852231)) (lf 7084401006900703232156) (lf 1585320401457250336) (lf 3457353)) (node (lf 12483526811) (lf 1630279) (lf 15906676941) (lf 3375485)) (node (lf 128104984289445) (lf 14966972615) (lf 141303956185305) (lf 1597475)) (node (lf 11879653521) (lf 14967087323) (lf 9482770506747171569856) (lf 835651))) (node (node (lf 95117487743109) (lf 17114325179) (lf 13134550210374361710628) (lf 3490133)) (node (lf 1318945) (lf 12101532526851584983048) (lf 16040960233) (lf 13087408144)) (node (lf 1925295) (lf 15101206733) (lf 17114816699) (lf 13423149128)) (node (lf 846776247694688404) (lf 68725987057693) (lf 3277077) (lf 13422649416))) (node (node (lf 1220629) (lf 1153027620231151776) (lf 1908841) (lf 3514795)) (node (lf 12953329809) (lf 1925325) (lf 1153052362061512880) (lf 109961632350236)) (node (lf 15906349229) (lf 1531274456545771540) (lf 69826438225983) (lf 12080300084)) (node (lf 12685107355) (lf 123709890863261) (lf 3260715) (lf 835670)))) (node (node (node (node (lf 9463472261) (lf 1925222) (lf 9463472261) (lf 9463472261)) (lf 139100906021045) (lf 69825364418639) (lf 3408193)) (node (lf 1777813) (lf 97926681079912863791333380) (lf 876643) (lf 3359091)) (node (lf 810742502202318980) (lf 5436465223) (lf 16712114405) (lf 15033171998)) (node (lf 106114751783081) (lf 14564368585) (lf 17249067201) (lf 138551351017536))) (node (node (lf 92918464454789) (lf 1564735) (lf 9445746397716005191888) (lf 3244363)) (node (lf 51131384569883) (lf 56629748359175) (lf 15906480301) (lf 3506557)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 136905574121688) (lf 15033172003)) (node (lf 11289668610479358230546) (lf 9224371956933029675162) (lf 3227907) (lf 1925315))) (node (node (lf 918828892453707908) (lf 4362592317) (lf 134705543946405) (lf 3424599)) (node (lf 35736342749201) (lf 119311039013061) (lf 16040927409) (lf 123154966773776)) (node (lf 3288703013) (lf 8265082710607389065360) (lf 1711436586065690716) (lf 15302197348)) (node (lf 1098981675319459988) (lf 68725718491165) (lf 3326235) (lf 139651399532616))) (node (node (lf 46732801187861) (lf 565315) (lf 66527500738633) (lf 3457381)) (node (lf 319523) (lf 1794243) (lf 1007667) (lf 125354795368476)) (node (lf 7449485359) (lf 119311307530389) (lf 1720444884026638398) (lf 12080472116)) (node (lf 35738222026805) (lf 139103053717661) (lf 3244337) (lf 16912449622)))) (node (node (node (node (lf 11074117765) (lf 16643981419) (lf 11074117765) (lf 11074117765)) (lf 139101174472885) (lf 140202833862863) (lf 3547567)) (node (lf 14563942549) (lf 125908377215173) (lf 1925347) (lf 3408249)) (node (lf 1324083581831888902) (lf 6375989319) (lf 16980549845) (lf 1925150)) (node (lf 12953460911) (lf 16711950553) (lf 141304224751809) (lf 14227767363))) (node (node (lf 110512261111941) (lf 69823216705567) (lf 9445746396616225063072) (lf 3391821)) (node (lf 88521223397525) (lf 98531217785703672605851654) (lf 69826438291535) (lf 3441023)) (node (lf 368675) (lf 53331750395977) (lf 8389615707) (lf 1925155)) (node (lf 1482805) (lf 53332555816989) (lf 3350935) (lf 16913031292))) (node (node (lf 13825851535) (lf 106115691421857) (lf 9003056068993060733092) (lf 3391835)) (node (lf 53328528777233) (lf 8560262138234951729288) (lf 17248886993) (lf 138548129792016)) (node (lf 7315234853) (lf 6107619411) (lf 139104127525053) (lf 16644374648)) (node (lf 8120705077) (lf 139103322218715) (lf 3522847) (lf 14227914836))) (node (node (lf 10537312389) (lf 1614019) (lf 15638241449) (lf 3457383)) (node (lf 55528894341157) (lf 7315529805) (lf 2056437) (lf 136349911810076)) (node (lf 11879702695) (lf 9003002018649834406036) (lf 1153061709118554302) (lf 139650057355316)) (node (lf 35738221977645) (lf 9298167940976811278492) (lf 3391797) (lf 15033262176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1a418c2b3070d 0x75a419c2b90816 0x89c0e7c1cf0a0a 0x73a41ac08b0226) (w 0x15d241bc08b021a 0xd6c1c448398a7a 0x155c27a836a9077 0x91c1268152907b)) (q (w 0x210627a8574907f 0x19d2421c599087d 0x13fc2b348458d66 0x8740e945678ad6) (w 0x211e35d86528ad7 0x1acc35848498c56 0x155c426c6691097 0x12941e5884f8856))) (q (q (w 0x1174280846290a3 0x12b401282aa88bb 0x15242b0837b06fe 0x2ba231c3630a3e) (w 0x7bc05840af817e 0xdf2058c0c3018a 0xdfa05fc3850a06 0x7be28f85610a12)) (q (w 0xdf628f85470ac1 0x1ae21c2c35b06dd 0x15d435785038d76 0x214e29e841b0ab6) (w 0x1dca2f2c6910bc9 0x20aa42ac77d095a 0x119a42bc51b0a42 0xe843e248598882)))) (q (q (q (w 0xe5c3f2485b8732 0x1f2242ec85b0fa6 0x1f4a42fc3a1073e 0x217e42f8803073a) (w 0x21863b583970ed9 0x218e35c86bb0d39 0x191a432c08906fd 0x13f2433c6530d76)) (q (w 0x1e5a34bc5c90d2e 0x1e62434c5930b0e 0x21a6434882f0b3e 0x1a1a435c6ad0c69) (w 0x3cc38b46878d22 0x1d441c9875490db 0x21c62a3856490df 0x1ae4439c6bb0ccd))) (q (q (w 0xdc243bc42f10eb 0xd6c43cc38710ce 0x14c628c853090f7 0x159243ec5910a71) (w 0x21fe2c585470452 0x22063e483970fb5 0x22041ce83930f89 0x1704334842c9103)) (q (w 0x2216333842e9107 0x186c2e2866d085d 0x222627c8386910f 0x20ac416858d0f29) (w 0x1a5432c486990d2 0x123429c488b8cfe 0x223e27c844e911b 0x19a4448c6b30c91))))) (q (q (q (q (w 0xd6c214836d1127 0x1e141cb878686db 0x225e2428458912b 0x10a4439c8730ca5) (w 0x172432983869133 0x227643983869137 0x96a336c66f0cd9 0x220c3244887910e)) (q (w 0x227e29e85709107 0x192a450c5150a69 0x13d42b8464b8d46 0x21de43b85749147) (w 0x22963c2839d0f15 0x229e3eb839d100d 0x22a6388839d0e2d 0x2192455c5470ac5))) (q (q (w 0x20340a948ad8a4e 0x1fea457c107021e 0x39c37048b188e2 0x22d624385389167) (w 0x54a45bc10702a5 0xe843bd48b98342 0x6b413948bb8ed6 0x22fe1a8843e917b)) (q (w 0x23063a880890e8d 0x230e3e280890ed5 0x231628d85150ef9 0x159a463c48d0a6d) (w 0x147c3f248c9895a 0x147c3b648cb8a2a 0x199431d48cd8a42 0x233e0a282e70be2)))) (q (q (q (w 0x234629085150ef5 0x73a469c1ad04d9 0x132427448d5820e 0x16fc2f948d7895a) (w 0x6e40e945f3828a 0xb7c18482e091b3 0x23760b1815291b7 0x3a2ffc6b30bfd)) (q (w 0xe843fa47bb8f76 0x1a5432648df8f8e 0x8ac0e948e18cee 0x2396127815291c7) (w 0x239e0e584fb06e5 0x14ca474c66f0c9d 0x3cc3b248eb8b0e 0x3cc3c348ed8ee2))) (q (q (w 0x3cc3c448ef8fb6 0x6b409e48f18fd6 0x3a4073878a91e7 0x23de074871691eb) (w 0x1a7a47cc6a30d41 0x1aec33c48fb9122 0x15d247ec6730cf3 0x12b427445438a86)) (q (w 0x17c62f8814491ff 0xbea480c3310999 0x10fc19783af061e 0x23ec2954903887a) (w 0x684083813c920b 0x24260d68270920f 0x242e25a81a509e1 0x194c35c88410711)))))) (q (q (q (q (q (w 0x1c3c00746b98b92 0x4f40b584e88e1f 0x1484471490d8916 0x6b409d48e38372) (w 0x1f0c007490f8916 0x39c11282728f87 0x244e35186b49223 0x14da48ac3cf0ab5)) (q (w 0xee42ad49178a32 0x246e03f80a29233 0xe5628c83950a6d 0x130c173886b0d15) (w 0x2476351865690d7 0x151c2be491f8d7e 0x17b434d85b69243 0x8a40a949238016))) (q (q (w 0x1ac42ad4925842e 0x21342ad49278b82 0x752495c4311253 0x1a6c31b48b7916e) (w 0x24be0dc81d4925b 0x54a498c40d070d 0x15d2499c219045a 0x104443b493590ea)) (q (w 0x16fc2de4877847a 0xdac27c844a8b7b 0x16fe2e086490cea 0x1aba33ac1bd0a25) (w 0x19bc32d4937908e 0x24e604588e28cb7 0x10ac2ad82591071 0x170c33386af0d7e)))) (q (q (q (w 0xe1c32986570b92 0x9661e3853d06b6 0xdba49dc53d0aad 0x14ca49ec3c900ee) (w 0x14f42ad493f8a36 0x213642684309283 0x14ca4a1c24504dd 0x227421549458a2a)) (q (w 0x1e341468784913b 0x2526449842a928f 0x139a4a5c9290855 0x12ec4a6c4ef02ce) (w 0x153c0a9494f89ce 0x18c6337863092a3 0x1ad2337c28d06d5 0x13d41b7464b8c96))) (q (q (w 0x171435a864f0ab6 0x170e30086050b86 0x16de2dc85b70015 0xd6c1b788671261) (w 0x6140bf826c8b73 0x180619c84e68b8b 0x13a4277830d0975 0x1dac14687728c9f)) (q (w 0x2556181855692a7 0x1d924abc1b903a1 0x8dc2b949598b52 0x171e2e386068ae7) (w 0x512303c9230289 0x192c1b745ed8bda 0xb9a4adc5571247 0x83c0a946378c6e))))) (q (q (q (q (w 0x89c10a815292bb 0x257e3c986e9042b 0x128428581f1116d 0xdac27a855a916f) (w 0x170432486b112c3 0x163c2cd882e8b83 0x258e01181d28d63 0x14ca4b2c16903a5)) (q (w 0x1a5431749678b36 0x25ae02680c492d3 0x15d24b6c4b908b5 0x16c4005496f89ee) (w 0xf2421545b18b66 0x25c6125857e8b67 0x254212cc40d04b1 0x194c1c549518942))) (q (q (w 0x25ce32385c98b92 0x151c2bf497586de 0x25e61ad893092ef 0x10ba4bdc2a708bd) (w 0x1d8a4bec38d10e6 0x16e24bfc753081a 0x1c1a4c0c0770792 0xe6448b498381b6)) (q (w 0x261e2cd84ee930b 0x14e24c4c3a10a6d 0x170c0e5498b8742 0x263e00b80c4931b) (w 0x264610580d51295 0xe1a4c9c33f084d 0x36c44e4995923a 0x145c29b4997881e)))) (q (q (q (w 0x266e0c380609333 0xe844cec0470145 0x268610586e8933f 0x14da4d1c62b0599) (w 0x86c4ae49a58a36 0x269e0b4823292bb 0xdaa4d4c39f1349 0x26ae146855d0c96)) (q (w 0x15d24d6c6bb0ce5 0x156a4d7c41b047a 0x1dc1ea83850c96 0x61c02f464b8416) (w 0xe2c27c84669363 0x26d61ea83849367 0x20fa4dbc51b0a69 0x26e61378273034e))) (q (q (w 0x18bc34a86590715 0x58c0e8462f859e 0x26ee0b385630a16 0x233a4dec3d506dd) (w 0x1afa054c0a70152 0xe4429a49bf8d46 0x270e2d589c18a32 0x27160a3814904a5)) (q (w 0x255a4e3c50503b9 0x27260dc896392c6 0x20ec4e5c86706dd 0x8441108152939b) (w 0x273e4a383708423 0xf54491c9230ab5 0xe2a4e9c53d13a3 0x4640e849d59116))))))) (q (q (q (q (q (q (w 0x19ea4ebc1490376 0x130446749d98d66 0x9c08c49db897e 0xd6c159897493bb) (w 0x28c00d81d492eb 0x67c13849df810a 0x82c1ea88e693c3 0x92410848e780ee)) (q (w 0x250a4f1c27104e6 0x6a40cf81530422 0x238422549e593c6 0x15e44df867c91c3) (w 0x19fe34a867e8af3 0x19224dfc3d512e9 0x5fc09149d993b2 0xf448d49e783ba))) (q (q (w 0x27ae02d80a893d3 0x27b610583d510a5 0x29402c805b0c0d 0x34406580cd014e) (w 0x29e433836a814b 0x1fdc417841b0e45 0x193430188e68c0f 0x19de34a86768c07)) (q (w 0x7540e981eb134d 0x239e0bf82708d2b 0x91412481a902a5 0x25824d3c26f04e6) (w 0x1a8c35986b50c92 0x192629586a10d3e 0x14ac2ad89130d41 0x1a7235ac53d0d43)))) (q (q (q (w 0x14ac1c68913908e 0x1ad24f7c2b312c3 0x218c29549f187aa 0x14ac489838890c7) (w 0x7724fac35b13e7 0x218c41c49f78496 0x27ee143844e93f3 0x27f600c801b039d)) (q (w 0x23ee29588fb06dd 0x27e24ffc4ad0ac5 0x26b43294a018836 0xacc146838b089e) (w 0x60446e49ad8882 0x9cc0e981d70376 0x2376489852a83af 0x27d2489c0890701))) (q (q (w 0x143c0e84a038836 0x143c0ea4a058a02 0x60c2bf450f8a02 0x2a503c83f04e2) (w 0x12405445bd8b7a 0x12606880bb017a 0x772054c19f12b9 0x25c205dc24911ce)) (q (w 0x280c3f94a0989fe 0x27d43fb4a0b8e3e 0x9244ae46078c0e 0x1c4a506c27304e2) (w 0xacc2364a0f8836 0x77426481229423 0x8f44294a138afe 0x239612888e4942b))))) (q (q (q (q (w 0x75250bc3d50ab5 0x15fa50cc525022a 0x2d40654a1b897a 0x17741b8836b143b) (w 0x195c35d86a30c8e 0xd6c14683890ca6 0x195e0c481dc8ca7 0x287e2a382510afe)) (q (w 0x26f2510c44108d1 0x752511c35b120a 0x1a7c295496592ca 0x289e25e8584944b) (w 0x28a610383d51429 0x96c30ec61f0c39 0x8f412d4a2b8d86 0x249404b81d2945b))) (q (q (w 0x6e42c58521143e 0x28c6220846a945f 0x157c2764a338566 0x26bc48f8388946b) (w 0x249248fc53d0836 0x15fa51bc1b9143e 0x16ac29a4a3992a2 0x1a8c33e4a3b8a36)) (q (w 0x88c10981528cfb 0x28f603b89bc8d47 0x28fe0a3814d0469 0x2906351818312ed) (w 0x2732521c50b0afd 0xacc40c49cd86b6 0x741c04a45870e 0x1afc20d8994948f)))) (q (q (q (w 0x14f451589ae932b 0x187c2ef4a2b847a 0x22d61cd88b48bbf 0xb6a524c53d135d) (w 0x292e04c838b055e 0x160c2c084c912a1 0xb9c4968622949b 0x27740ea4297852e)) (q (w 0x144425a84ad0c47 0xfa443280bf03de 0x269a432c0890726 0x9ca054ca0d0152) (w 0x158a496c21b0352 0x74c0eb850b0936 0x20420ebc21f04de 0x20e24eec7d5051a))) (q (q (w 0x12742664a0d8836 0xb0614082c0899b 0xd92221c2850885 0x9fc15643658506) (w 0xaa613f82a8855b 0x12ea155c27f0555 0x127448044bb8936 0x293e28d89569203)) (q (w 0x22d2528c51b125d 0x2042b548b58b4e 0x12ae24984aa8ad7 0x47a254c4930951) (w 0x3e40db411f81ee 0xaf613c82bc836f 0x41215fc279057d 0x1254262410581ea)))))) (q (q (q (q (q (w 0xa5613b8294898b 0x21fa261c4950985 0x14744b6487f8a42 0x25ee291897a92db) (w 0x28ca489c5271225 0x8a44dd4a3388e6 0x24360d2890c9377 0x22da481c27f1205)) (q (w 0xbdc23148b789fe 0x26461e7899088c7 0x276a133c2671481 0x16ec00549db892a) (w 0x2e2da800a8b77 0x5122dac5e90289 0x17bc0a245e98bd6 0x17ae2fc81b6828b))) (q (q (w 0x7a20dbc5fb036d 0x18cc17341e98c1a 0x17e631a82e68bdf 0xb9a2fdc63905cd) (w 0x18f4173460d8c76 0xc1e31f830685cf 0x13f21d6c65f0759 0x1aec2ed44fd8d32)) (q (w 0x7a635981e88bb7 0xeb2183c6b3060d 0x1acc27e43ad8d66 0x176630f85d889fb) (w 0x16d230fc6ab0c49 0x1aac2f745b58d56 0x189635686848bdf 0x17a2005c6ad0015)))) (q (q (q (w 0x1ab42fc45e98d5a 0x178634d85e08bf3 0x182a2f1c69b0bc5 0x1a44347460b8d36) (w 0x18d634886808c67 0x512314c6910c51 0x1a442fd41458d22 0x18e633286448bf7)) (q (w 0x18322ddc6650b75 0x184c2eb460d8cca 0x174630985d08baf 0x3a309c7b7001d) (w 0xa0c00742f185e2 0x9fe13f800e8507 0x3a31dc72f001d 0x9d4007463d8f6a))) (q (q (w 0xa06140800e84eb 0x3a142c285001d 0xbdc00742eb85d6 0x18fe3a6800e85ef) (w 0x3a322c7ad001d 0x1e84007465f8f3a 0x1a063c1800e8ccb 0x3a342c7bf001d)) (q (w 0x1ec4007468f8f4a 0x1a663d4800e8d23 0x3a34dc769001d 0x1bb400746ab8d9e) (w 0x3600682fa801f 0x26ea17dc51b1391 0xbb423146ad8a42 0x1ace06d887688c7))))) (q (q (q (q (w 0x99a35dc47513dd 0x11cc4d6425d84ba 0x1574251846084cf 0xe041dc850d08c3) (w 0xa0a367c523017e 0xfa41bf80bf0542 0xa7c17146ed8a3e 0x462397c35108fa)) (q (w 0x4660ea89650036 0x1d36410800d0f75 0x11f41a882a305c5 0x1e0e34a81dc8ed3) (w 0xf543cec07712e9 0x1e960b785648f43 0x153c4b2823303a5 0x141450947a98a16))) (q (q (w 0x122c17047ad89fe 0xacc3ba47b186a2 0xad42db47b58ed6 0x1ede1c4838d06c2) (w 0x1efe409828d0fad 0x21de13f828105bd 0x6e44d6c10d03a9 0x1f324e4c5211377)) (q (w 0x1f124f7c47708e2 0x1ea2520c7dd08ee 0x81c37347a989fe 0xd1c21b4a538406) (w 0x9fc05f4a55883e 0x32c4f580cc94af 0x9c202ec0cd00ba 0x936351825d049a)))) (q (q (q (w 0xe0a12ec24904e1 0x93413749eb850e 0x296619c8068849b 0x275c0dd802303a1) (w 0x1ab40c0815313af 0x1ab60eb827304de 0x13e40e780fd089d 0x21141ba836b00de)) (q (w 0x151c2c04a5b9122 0x87c29086ac94bb 0x6ec4eb81d28d5b 0x69c0ce815293af) (w 0x298611b826a94bf 0x10aa2a1c4070a85 0x100c2be44098812 0x10aa532c4bd14c7))) (q (q (w 0x101c2a18a6790ea 0x92c39244078776 0x10261dd840894d3 0x2244281884106dd) (w 0x29ae21586690cce 0x1d32536c54b0ac9 0x22ac2b2831507c2 0x343404a6f8a8e)) (q (w 0x29ce026806894e3 0xe6026803900d1 0x15d253ac58d14b9 0x113439c4a77847e) (w 0x83253cc0f501f6 0x92c2c2420d8c1e 0x29ee2a0855a8c1f 0x29f613d827706d5)))))))) (q (q (q (q (q (q (q (w 0x12aa53fc58d1155 0x2a0624985ef0d06 0x17bc3204a8382b6 0x86c52646418686) (w 0x165c1258a8584da 0x2a2622084fc950f 0x16fe25282930b7d 0x2882545c1f914f5)) (q (w 0x1a920bac17702ea 0xc8c2334a8d8cee 0x87c46c4323863e 0x11042254a8f8a42) (w 0x2a4e125826c9523 0x1146180830508a1 0x2a5611c85450ae9 0x1f9a54bc3050895))) (q (q (w 0x2b40654a998a4e 0x2a761a982dc9537 0x9fa54fc4a30ac1 0x343224aa1804e) (w 0x2a662908a989547 0x27e2552c0910d09 0x1e4c5384aa78806 0x2aa634684c294e3)) (q (w 0x2aae24984970895 0x1a92556c4c71241 0x12d445546a58cfe 0x2ac62908229155f) (w 0x130a2b9c4bd0ae5 0x128c27846938d26 0x2ad62c48ab09567 0x92c54381a91499)))) (q (q (q (w 0x343474a878b2e 0x9241364ab78fe6 0x2ac447285809573 0x233a55dc5470b12) (w 0xf943a64a95952a 0x152c2b443f987f2 0x165c41f8a4c8ad3 0x67c41f8a38957b)) (q (w 0x9b255fc5970352 0xd343a64ac1846e 0x152c2b14ac3868a 0xdac2248556958b) (w 0x20e2563c8911096 0x12d42b14a6794ce 0x2b2e29e894a9593 0x341554acd8822))) (q (q (w 0x2b462c388aa959f 0x54a569c3cf0855 0x20fa56ac1a9033e 0x7d42e04ab19562) (w 0x2440074ad794b6 0x6c41394ad9811e 0x236c15682de95b7 0x110e24f844291b7)) (q (w 0x10ac56ec89306dd 0x10ac43a857095bf 0x253e263894e95c3 0x2b8e25983f306f9) (w 0x2b96047821503a5 0x2b9e14584a50895 0x10ba574ca7d0f3d 0xa4c41e43238646))))) (q (q (q (q (w 0x20f64258891094a 0x2bae18d831708cd 0x1a2c26243238646 0x2bb608e813a898b) (w 0x1572577c12103b9 0x57c0824af18946 0x161425e8468820b 0x19e42ad853b09e6)) (q (w 0x14ac34f869d1096 0x1a8627a86a095e7 0x2bd633588f90a55 0x19b43534af78856) (w 0x2bee04088e295f3 0x16ca57ec5a90a71 0x13d44184aff81c2 0x2c0e04081d29603))) (q (q (w 0x18fa450c59d1141 0x164429a4b0593d2 0x2c2601e863e960f 0xe02585c32f0581) (w 0xd6c47d4b0d8a32 0x92435189a691f7 0x277c31f4b0f8eba 0x1d1c0dc85211623)) (q (w 0x16945874b1383be 0x1d7c1ce8b130e92 0x21c3a84b0f916a 0xf43a980a313da) (w 0x1d8c58286e50c7e 0x8dc0ef87490496 0xf404280a293db 0x27b458ac7470c7e)))) (q (q (q (w 0x1d7c1ce8b0f0ec2 0x75a4f6c707116a 0x2c3e2d281d78a42 0x2c261ce8b090145) (w 0x273258ac39d1629 0x1d4c3a8841b07aa 0x2c5e037863f010e 0x54c0f6c1ed13cd)) (q (w 0x9bc1388a3f02ca 0x2c6658285510eba 0x2c642cc8b170ec5 0x77c3a48b050dca) (w 0x1d7c1ce8b15037e 0x2c244f68707116a 0x9c41098ad49613 0x2c4c3a485a504de))) (q (q (w 0x1d744f68b090ec2 0x27b645a875f073a 0x8f43b185951425 0x1702584c1b9046e) (w 0x23e42ae852b0892 0x81c30b86191096 0x1b941ea80f30e92 0x11c43ac461981d2)) (q (w 0xa1c23786489627 0x5b40b7802909e2 0x284c4728113039e 0x1d4c42987630b2a) (w 0x644049863f0132 0xd44584861904b6 0x1d5c3a8820707aa 0x148429285270ec2)))))) (q (q (q (q (q (w 0x22d43af875d09fe 0x3a437280f30e92 0x18660dc80cf0e0e 0x2fc3b18a030ea1) (w 0x12ec27684330b2a 0x28d421b46498aa2 0xcc432487610b42 0x11bc16082e9065e)) (q (w 0x6441a882e305b6 0x187451646498ea6 0x292c51b865d0ec6 0x7d43ae83510b42) (w 0x28640ea80270c92 0x6e44b281d30c7e 0x22d43af80990c32 0x33c38380f30e92))) (q (q (w 0xe74376875106b6 0x772324c7530126 0x8cc0a686ed8246 0x74c32486951427) (w 0x3a4079809312ca 0x158230cc6190372 0x18643a346498b42 0x1d2445a875f03be)) (q (w 0x74a30cc9ed01e6 0x27b629081b90126 0x1d5c329c41b0ca5 0x24c31f8a190ea6) (w 0x1d8c11e80cf0372 0x16844328a370ea2 0x1c1c372874913da 0x14843ae80e901e6)))) (q (q (q (w 0x27b623a852a90cb 0x1d8c069823d0ca5 0x21bc37287570e92 0x28643a98a8f145e) (w 0x1c1c04289df1272 0x6e429088650c7e 0x18643a784250eba 0x21961cf88a08ca7)) (q (w 0x1582450c3e9017d 0x93249cc51d095a 0x2b5412e424d8496 0x28b64d382130d46) (w 0x77c3a480f30b4a 0x194c3a388650ebe 0x28a43a946538eba 0x1d62517cb070ec6))) (q (q (w 0x146c3a387530f42 0x18643a7839f145e 0x1b9438386530ec2 0x28be079874901d2) (w 0x28d61468ad71449 0x1bc525ca190c7d 0x28d43ab8905137a 0x2c260dc83d50d42)) (q (w 0x1d6258ac1b91495 0x2c6e5848b1988ea 0x28bc3af81df0e8e 0x1d2410386190e9e) (w 0x1d8407486e501e6 0x284c0e94a2f8ca6 0x6e429389650d2a 0x1d240ef87471182))))) (q (q (q (q (w 0x1d4432980e901e6 0x27043af4695945e 0x1a5651787510d2a 0x1d1c509cb1b1181) (w 0x2fc4b28622945f 0x11dc58487510a4e 0x6e45178b150eae 0x169c3af81df0e8e)) (q (w 0x81c34a8433086a 0x3a407986e50e92 0x194c3b086190e9e 0x149c08c80a28867) (w 0x4663a387511182 0xed43b185950871 0x1d4c05880c31406 0x204051863f002e))) (q (q (w 0x2c2451a86e50772 0x18fa00bc74f08ee 0x1b9404080a313fa 0x1c1a061c1f5040e) (w 0x6e408c80c3002e 0x1d6200bc7570e8e 0x211c1c580c38566 0x1d4c1ad852b0d3a)) (q (w 0x1d5c23b801710de 0x292a00bc74f084a 0x4663a381b90102 0x1b941038a131629) (w 0x77c3a380170232 0x194c3b086190e9e 0x6e458840178866 0x1d64159862e8233)))) (q (q (q (w 0x1d443ab835b051a 0x14d44e0846f0a2e 0xe7c01885a70a72 0xf544ba8758886b) (w 0x1fc04386e50ea2 0x1d4c21a80a300de 0x5c3af839f0c7e 0x194c3b086190e9e)) (q (w 0x16ac29c40178866 0x21145124435873e 0x18be043863e8c47 0x1fc3a98a230dc9) (w 0x1bc32987610c7e 0x10d458c875e8d2b 0x18643a789fd88de 0x9ba509c0170e92))) (q (q (w 0x10cc56a824703da 0x1d7400b87490b5a 0x91e125827083db 0x1d242d6843303da) (w 0x26fc3a941ed802e 0x1bc3ac89e30dca 0xe7c4e080a30ea2 0x1d8430c874f0eba)) (q (w 0x1d242d684330ca6 0x27c443749bf802e 0x1b943838b170146 0x7d4212875d13c6) (w 0x10cc329876104e6 0x284c00b87490b5a 0x1d7a517c1ed0ec6 0x1d4a4dfca2f137e))))))) (q (q (q (q (q (q (w 0x1d6421f83b912ea 0x1d242d6843509c6 0x1a543af44e380de 0x5c30c874f09c6) (w 0x10cc05189bf1426 0x138c317875089c7 0x1c1a271c4330146 0x21bc3af87531406)) (q (w 0x7b43b184e3073e 0xe1a271c4251426 0x26fe42386958186 0x106c1ad852b0d3a) (w 0x1cc15a800a945f 0x22444b48371059e 0x4441d86550cb2 0x1d5c146863f06b6))) (q (q (w 0x182429a87470a2e 0x1d2c39381e51476 0x16ac1cf841b0062 0x138c3838a2f0ebe) (w 0x5c3a486190e9e 0x12bc278400b8ea6 0x1d3c4fe800a83cb 0x2e00b87490c32)) (q (w 0x2e00581ed0ec5 0x7b619c80c305a1 0x7b2168c599087a 0x3431f41ed8062) (w 0x107c0f6884307ce 0xc43ae82d1083a 0x1d4c29586a70c62 0x10cc30c874f1426)))) (q (q (q (w 0x1d4427180170e92 0x7b6212800b10de 0x1d443a385270231 0x8242f6411990de) (w 0x1edc120823f0d6a 0x2fc20d8a0d0772 0x18fc008801d0e0e 0x1d6c3a58727012a)) (q (w 0x14ac34e8503108e 0xb4600d897a8483 0x1d4c08c8b190481 0x194c3b086190e9e) (w 0x21bc3a884e30866 0x7b43b184250016 0x2c3a889c30ebe 0x14d2005c0170e92))) (q (q (w 0x21443ab40178b26 0x18dc28f85230ec2 0x13d41ac835f0702 0xe343db83890562) (w 0xee42148667108e 0x2fc207834101b2 0x74383874f0d92 0x1d4c008803d006a)) (q (w 0x1d6c3a587270c7e 0x18bc051800b0eaa 0x7b642383888233 0xacc1c642418cce) (w 0x1d64271c8470867 0x17b6067842b0cce 0x1c1a30cc53d1321 0x194e3a9862f881e))))) (q (q (q (q (w 0x214600588438eaa 0xa841dc85ed0e9d 0x2c3aa8b0d06fe 0x214431f85190232) (w 0x1d8c48f87608bdb 0x21be383858f0b36 0x1d22120c2410855 0xd6428c853510de)) (q (w 0x146429a85a90bda 0xd044be45ed8ea6 0x17b4049811890df 0xc8c07f8a808bdb) (w 0x19e4336844f0896 0x1a7c34e86a7108a 0x1d5c3ac84410a56 0xa1c237874b053e))) (q (q (w 0xd0457a842e92f7 0xefc1bd897b0e9e 0x33c1dc83cd079e 0x103c3a943cd88de) (w 0x25ec1e68af692f7 0x1b9407786c908de 0xf3638380cf01ce 0xd643a9840f13e5)) (q (w 0xf36383846f079a 0x1d844e1c3cf15ed 0xf34237851f12f6 0x1c1c07386e5019e) (w 0xa841a0874e879b 0xee433380bf085e 0x18fc1c48241108e 0x3bc36480cf0126)))) (q (q (q (w 0x1c1c3a9840f06b2 0x9b42698a7e93fb 0x134e4bb84c90d46 0xe0407e806f0395) (w 0x1d3c3ab829f08ba 0x128c3ac847508e2 0x13dc2e3884b0aba 0x252c4e186710cd2)) (q (w 0x1d841e7820b0856 0x1d743d6897b09a6 0x186620886189427 0x1d5a517c0930701) (w 0x28be517829f1626 0x28bc525cb190e9d 0xee4049837e945f 0x10445178af71613))) (q (q (w 0xf344fe8a130ec6 0x39c3728707019e 0x147c30c8760945f 0x27f45098763145e) (w 0x39c3728707079a 0x249c35e4a13819e 0xf3c10588390a7a 0xce425a84f0945f)) (q (w 0x15d429d8ac89623 0x1d8421686670a06 0x147c5888b09145e 0x1d8c2088a2f0ec2) (w 0x924122824b02a6 0x284c11b825f04c6 0x1c1c4fe83cd0eba 0x77c3a480e70dca)))))) (q (q (q (q (q (w 0x46406785ed0ebe 0x1d8a131c00b0eaa 0x168c3b085970c32 0x39c372870704c6) (w 0x17b43af81df0e92 0x46600587550232 0x1c1c51e84f51321 0x252a131c0e70dca)) (q (w 0x224451e820b09ea 0xf361e3842b0cd2 0xe1c1b582c70a55 0x2c143a7875306b6) (w 0x23e413183cd0dca 0x199c3358891108e 0x194c1e3842b0cd2 0x4643a8800b0eaa))) (q (q (w 0x9362c6824c84c7 0x1c1c2088a750ec5 0x62409145ed8806 0x284e2c6897693fb) (w 0x224449e835b0ea5 0x39c37285b30cd2 0x28b22f6c7550bda 0x1d842f68ac98b46)) (q (w 0x1d44005875d04c6 0xf244e642638232 0x2c1601a80a28bdb 0x36437286c900fe) (w 0x33c31f870701aa 0x2c3aa82631613 0x27f64fe81dc84c7 0x5c2c98a090a0a)))) (q (q (q (w 0x2c461ad82409413 0xf1c589c75312fe 0x14d2504cb091412 0x1d842cfc5150b3e) (w 0x1d54131875f1412 0x98e08c87510016 0xf1c4a581c514d5 0x4643a88b090a7a)) (q (w 0x1d543838411046e 0x98c12587630016 0x1dc1e48a6a9413 0x2c5e06780e70dca) (w 0x1b94029807f0189 0x2c2458983b90792 0x1d843518b170c7e 0x1d8c38384111412))) (q (q (w 0x924122824b02a6 0x1d543ae8263046e 0x14e08c87510016 0x20ea061c0c312f9) (w 0x14da131c647108e 0x1d8428e8a0988f6 0xe1414683c70eae 0x18fa589c35b06e2)) (q (w 0x2c4c03780a3006a 0x98c49e86e501ca 0xd6c06183410d92 0x26fe4df86668187) (w 0x2c4e28a859b0a69 0x4643a880c30ea5 0x1d5406d81df0ebe 0x30e02987490016))))) (q (q (q (q (w 0x252c29e858f0ec5 0x80c24383c70a72 0x77c3af81190ea2 0x1d24005875501b6) (w 0x30e061874f00a6 0x1d7c0618b130ec1 0x25ec029874903be 0x14e2029c00b0eaa)) (q (w 0x14c38340c38b1e 0x884503821080a7 0x120624089988233 0xd6c4bdc40f0481) (w 0x281e58487530e0e 0x238c50383c70ec1 0x2043a8800b0eaa 0xe2a58bc0530e8e))) (q (q (w 0xf245034b198566 0x2c3a887550dca 0x20fc1374a07962e 0xee41204b17925a) (w 0x244c05f83591637 0x2c7e57a8430963b 0x9c3a9840f1639 0x754584863f0e0e)) (q (w 0x22400587550372 0x14c3a38a070a4e 0x20c4532846680a7 0x18bc3aa4a078566) (w 0x165c1374b098016 0x2b1a58ec75d107e 0x168c3564ac78a7a 0x1d8c4fa8ac70ec2)))) (q (q (q (w 0xe2432a875d163a 0x902356c75706b6 0xd6c00587551306 0x14c3a983970ea2) (w 0x73c08986ac958f 0x87c2ae87608227 0x1d5c224811303ea 0x1954448836b1096)) (q (w 0x44e4fa835b0712 0x454356c50f08bd 0x27d423781130a4a 0x1954448836b050e) (w 0x2b1c3a4835b0712 0x1d7c1cb875110a2 0x44e02987530742 0x1d4c1cb8b110ea1))) (q (q (w 0x33c005875500a6 0x2c3aa862f0226 0x238c37241138ea6 0x44c1e383c90ec2) (w 0xe5c3a8800b0eaa 0x21342ae411380a6 0x25c089863e822b 0xccc02f411380a6)) (q (w 0x18c03482dd033a 0x109c02682870672 0x199c37286c906d6 0x1dc23780d91122) (w 0x27d43838655108e 0xf41c489cd0482 0xe5c3a8835b0c7e 0x1d1c1d0875f0ea6))))))))) (q (q (q (q (q (q (q (q (w 0x19a4448893c80c7 0x33c073842b0dca 0xd6c3aa884300c6 0x1d1c1cb87510ea6) (w 0x1b940738ac880c7 0x18c1e383c90ec2 0x44c3a381df0e92 0xe5c1d087510ebe)) (q (w 0x14c00587550eba 0x103c57a842680c7 0xf1c4df84268227 0x29c418433386b6) (w 0x1d5c3ac80a7851a 0x1d8423d83c71087 0x92c3d684d30a66 0x1eb61ad85a90eba))) (q (q (w 0x1d1c3728237145d 0x6c405489e304e2 0xccc1a086c901de 0x1eb43b185a90eba) (w 0x1d5c146836c8667 0x1d1c1e480770682 0x2a3c37286c908f6 0x27c07380ef0a66)) (q (w 0x1d845648515019e 0x1d4c3a886530666 0xcce3ae83990b52 0x1d623d6c52703a5) (w 0x1d4c199875f0d76 0x1d5402980630e9e 0x2c3aa86530016 0x213603b89cc8667)))) (q (q (q (w 0x15d435f891d0d29 0xd6c29d85470ec6 0x14844b1863e8d2b 0x1d7c0ef87470372) (w 0xee4256884290a3 0xd6c28a85630aca 0x1d8c11e8706937f 0x1d444df85470d2a)) (q (w 0x1d3c02983990ea6 0x2144199874900c6 0x74a34ac3330e92 0x77c3a381b90a42) (w 0x14cc267857c937f 0x14544bf854715a2 0x25c4df497f8806 0x1d5434a897f0ebe))) (q (q (w 0xccc3a480530016 0xccc42887488d2b 0xdc40e3844e90a3 0x1a542cd885092ff) (w 0x2244422897e8d2b 0xa34220865510a3 0x11ec3ac87571062 0xe8c3a7853308de)) (q (w 0x14c005806306ce 0x14cc23d884292ff 0x1d1c11586e50792 0x14542cd8b0912fe) (w 0x2c3aa83670746 0x1a54031874f00a6 0x25fe34e852a9087 0x1d5c42389bf88ee))))) (q (q (q (q (w 0x23043298b150712 0xe643af81df0e8e 0x2c3aa88430ea2 0x1d24031874f00a6) (w 0xee457b48438666 0x1d5c1c18477145f 0x75431f8b15004e 0x1b94070863f8372)) (q (w 0x1d1c460822b0ca6 0xe6428f875f03be 0x210c1ac835b0ea2 0x1d3c029800b0eaa) (w 0x1a54199874900c6 0x11dc51a46958ea6 0x1a741ac81ec9087 0x36c23b852b0c7e))) (q (q (w 0x194c38387570a4e 0x25c58a87530746 0x1d1c3af874f0eaa 0x18c029875f03be) (w 0x18fe00583330e92 0x163c329c47b0a65 0x13cc165846a9183 0x19fc333855b084e)) (q (w 0x1964423884b0b82 0xf1c1ad88310caa 0x18bc44e4a358566 0xd6c3ac82b31306) (w 0x1d4c1cc8751078e 0x1a543b0863f00a6 0x18c3a783330e92 0x195a005c00b0eaa)))) (q (q (q (w 0x166c3294053831a 0x199c27a81ec80c7 0x13b2199c42f0d66 0x27da317c4a30672) (w 0x145c460463f9486 0x1a5649a842a8caf 0x1ace2b183b90a76 0x194a49ac15f1501)) (q (w 0x11aa329c5a90a2e 0x77408e838d1116 0x160402989509307 0x1602521c8e50b06) (w 0x19e44d94ac78b26 0xd4427849b3908e 0x2de05b80ca9613 0x2c461ad897306e1))) (q (q (w 0x9021bac28d06e9 0xef42028b1586be 0xdec012837e963b 0x2c8e01d891a9643) (w 0x73a592c3c714f9 0x1d2a593c3831542 0x103457f4b298912 0x2cae1ea8a7c95ff)) (q (w 0x2cb620780d50481 0x2fa597c3931159 0x73a598c08d0542 0x1540584b33821e) (w 0x9ec13c838a80ab 0x131c20f85828163 0x2cde01882ce966b 0x2442546ca8d089d)))))) (q (q (q (q (q (w 0xf245744b39835a 0x2a36546852a9677 0xe0259ec29f0701 0x10aa59fc37f061e) (w 0x146c0e94b4181b6 0x2d16241874a9687 0x11cc29985170f55 0xe844634b4788de)) (q (w 0x2d2e43d879e9693 0x10e259ec5231679 0x2d2a5a6c5a501e6 0x13c25a5c06f0112) (w 0x11c42954b4f835a 0x4d40c2827096a3 0x2b162568ac496a7 0x27fa5aac03d0ed1))) (q (q (w 0x15341db49ff8a3a 0x14f434b43b7883a 0x2d66244853896af 0x8ac4ff4b5b8b4e) (w 0xd142774b5d8a8e 0x13c419584e896bf 0x2d8e26584e896c3 0xdaa5b2c03b04e9)) (q (w 0x2da61e38b67920a 0x14aa59dcb3b0f3d 0x11d43d74b6b88ee 0x2d965b2874a96db) (w 0x1c325b7c35105c5 0x2d2c0ea470d881e 0x1494386874b021e 0x9e40ef87670372)))) (q (q (q (w 0xffa5a5c7a304ee 0x2a3c05f8459062a 0x244c044850d06c6 0x2cec29281b90ad6) (w 0x1bac1c386551122 0x6e4292856b0e1a 0x1e9c3d1827b04f2 0x9e44b9893c8ad7)) (q (w 0x1e8a4b9c7a304f6 0x8944c7470d8e1a 0x2c941dc87bd04ea 0x21ec03780a306d6) (w 0x9dc4b986eb01ce 0x1954448856b0ece 0x2d2c3c0870d070e 0x9ec3d187a704f2))) (q (q (w 0x9d428682d08ad7 0x1e7c29180950702 0xb8c3cd42d18ad6 0x1b3421783390682) (w 0x9d2366c0cf01de 0xb4436680a3010e 0x211c333856b0f3e 0x2d2c3c0870d070e)) (q (w 0x1e8c13d82790f4e 0x11d43b4879a85a3 0x211c34e852b0f5e 0x9ec13c838b04ea) (w 0xb465b282d10f46 0xb4616889990f71 0x23741c5456b968a 0x9ec13c87a30d9b))))) (q (q (q (q (w 0x1ee4168846f0e1b 0x2b243c042d18ad6 0x1bac471876703be 0x2ba459283c90f7a) (w 0xe741cb87a70f3e 0x25c3d98b6d0f36 0xe2c32a88910136 0x14ac13c87a304f6)) (q (w 0x9ec1c588470d3a 0x1ef22b5c2790f46 0x1e9c3cf8b2500c6 0x1ee428b839f0732) (w 0xe2c32a88910ad6 0x1e8c168827b04f2 0x12b42c4856085a3 0x1e022b5c51d0a8e))) (q (q (w 0x1da63e087bd04b2 0x2d1c46080630b52 0x11aa46ec51704f2 0x9e42e44973823a) (w 0x1ebc238897f04f6 0x14641cc8534931f 0x112c1dc8a9e95d3 0x1ef428a854714fa)) (q (w 0x163c574879f164a 0x19cc323827d04ee 0x2cee0e184fc953f 0x14542b087670a76) (w 0x1ef425180fd14a2 0x112c22783b900de 0x1e7c53e8371164a 0x9f413b827b15d2)))) (q (q (q (w 0x13f40d98982968b 0x1ef441c853d046e 0x196c3608b450b36 0x1f0420689310caa) (w 0x9e43238673153e 0x9e42e4827d04f6 0x163c3b441b384f6 0xe844468b130b52)) (q (w 0x26143cd874b0f3e 0x9e40d9846f08e6 0x9ee28a89668367 0x263c3dc81b30f5d) (w 0x14aa2e4c2d10f56 0x259e51887698d4a 0x14d22e4c5c90f45 0x1e6a4c1c39f0b4e))) (q (q (w 0x28c4f48031059e 0xc613b827901d2 0xe7c59485a70a71 0xb8a13bc5c90f4e) (w 0x1d2c1a882cf808e 0xb443d584770f36 0x9dc3dc85c90f4e 0x9dc38687b8953f)) (q (w 0x1c3254fca9f1653 0xe743cd870d88ee 0x9dc3dc85c90f4e 0x2ca213bc2d10f56) (w 0x9de13b8a9f08de 0xb461f4851f06f5 0x1726044852703a9 0x2a3a54fc4891309))))))) (q (q (q (q (q (q (w 0x1c343d54b298112 0x9fc150879b054e 0x2a7c3dc470d84ee 0x1eaa386c74b0e1a) (w 0x1ef428a80630366 0x18e386879f164a 0x9fc37580250061 0x21941cf87bd1656)) (q (w 0x25a43d780630f4e 0x2c432a86591122 0x1e8c386879f04ee 0x18e1d084808063) (w 0x169c3d381b30f45 0x14e44cc87ab0f5e 0x1eaa058c03108de 0x1e6c3d7847311ba))) (q (q (w 0xe7c1d087a30f4e 0x1c343cf80310162 0x6e429281d48063 0x4743b4846a8163) (w 0x9c3cd813908ea 0x9f413c801d0546 0x1d2c01887b904ee 0x11fc13b827f0f5e)) (q (w 0x263c3d141b38e96 0x6cc3d580310f72 0x6ce20f8aac8063 0x253a058c10f0161) (w 0x9de2ca82e9068e 0x9f63f1800d0cc9 0x742240c0850cc9 0x25e2375c10f0376)))) (q (q (q (w 0x65c45c470d8572 0x941bc82ac8e97 0x24f406a894886f3 0xe4429847a38792) (w 0xf1c29e884e8723 0x11ac0bc811e8a63 0x14f457047a788ce 0x36c36347ab878e)) (q (w 0x24cc2b447af81c6 0x1e42de456982a6 0xf1c2e0484f80e6 0x237647289769173) (w 0x15840b781eb02a5 0x64099494f8aca 0x82c48a498f8046 0x8242ad49158a7a))) (q (q (w 0x11c1cb80a2955b 0xd0406c842e95c3 0x46428580ba964b 0x92c2cc826f0422) (w 0xd6c1e382408233 0x99e1ad82669657 0xacc519888b0719 0xe562438394968b)) (q (w 0x2d1e1e782071295 0x2d2e49282fb0c75 0x6e439f81dd0242 0x18ec4c789c896cb) (w 0x2db60428a18931f 0x1c9a5b8c1b90c76 0x2d2c0c28181131e 0x2d94393498f8e7e))))) (q (q (q (q (w 0x594099498f931e 0xacc4ea846a9697 0x1ccc398835b0e76 0x2704237839b0e6a) (w 0x3dc2d3893f0a6a 0x1c9a4eac51b01f6 0x2d5c3a24b658912 0x2dce1248aee96af)) (q (w 0x20c41468ad70ca9 0x146c460873b0e72 0x103c1ad83c708de 0xe8439987350e62) (w 0x146c49f853515d2 0x2306382898f0e86 0x3ec07b82b308d5 0x23025bac73b15af))) (q (q (w 0xe7c58348c18b1e 0x146c4608737160f 0x260e28d89829183 0xa3439983991225) (w 0x13f42278359050e 0x3ec07a80f9108a 0x2de656b873496ef 0x1ce43988b770cf6)) (q (w 0x14f4237847b090e 0x1d1439d898f0e86 0x9643954b779182 0x1cd439882b30b52) (w 0x14cc4c283a10e66 0x146c39d8b770a6e 0x23043a2898f0e86 0x1c9a460c9d50e6e)))) (q (q (q (w 0x11fc393498f8916 0xa344c7873093ab 0x21144ea8739089e 0x3ec07a852b0d3e) (w 0xaf25bbc74108de 0x11ac25f85ef06be 0x188430f873b08d2 0x29e422784a5052a)) (q (w 0x211427e86790e72 0x3dc34f869d13aa 0x3d4003800301f2 0x11bc39e872d01f6) (w 0x11bc29582c30a7a 0x1e4608b770e82 0xa5629380911359 0x1a7433c8b790e75))) (q (q (w 0x11bc00387310a56 0x772003c8c10e82 0x7544b2812911ca 0x1d1404481b90e7e) (w 0x1ccc3938527000e 0x1ce41468a8c800f 0x11bc07d80f516e2 0x23043a0898f0e62)) (q (w 0xa342274007800e 0x187e07d80f5057b 0x2722310c40f13e9 0x1c9c31d898f810a) (w 0x2bca003c0070e86 0x1d141ea89f50806 0x11c410a8a030dc6 0x7d439d81db0242)))))) (q (q (q (q (q (w 0x1ccc0e781390e86 0x214086803b131e 0x18ec39a8705052a 0x1c0dc873f01ee) (w 0x23043a08b710e72 0x43400c8138800f 0x26b620183889183 0x27562c2840313e5)) (q (w 0x1c9a501c35109d5 0x103c3824007800e 0x104406a8a6a951b 0x3c40334b718792) (w 0x228c1c44b7786aa 0x2de63b48ad69147 0x160a5bdc085039d 0x14ca5bec4bd0806))) (q (q (w 0x2e062448b7f8b1e 0x15c25c1c5910a65 0xe125c2c53d081a 0xd042184385878e) (w 0x149410786ea970f 0x257441f89e09713 0x1b8a496cb17125a 0x1bc04181cb0416)) (q (w 0x1c39480f501f2 0x2c5e570872693c3 0x82c39586e301ce 0x278400387290406) (w 0x2e2e39887330bfe 0xe5c05f82a10c75 0x17fc4f0884b1232 0x2e2e39987311716)))) (q (q (q (w 0xe6448cc91906fd 0x17fc4f0884b0a32 0x24662918918971b 0x246439c8477089d) (w 0x211407d80f5050e 0x24662ff89e11096 0x2fa5c7c24b1211 0x24662ff89e11232)) (q (w 0x12a25c8c8470719 0x102c158896108ee 0x17342e785ef0d0e 0xe4c39b83cf00fa) (w 0x156c1dc83051232 0x72c5c687410ab2 0x4fc07a80090006 0x17fc399873d0e5a))) (q (q (w 0xd645c5835f1096 0x3ec003872909fa 0x11d439d400381f2 0x1f623a8b788013) (w 0x7431d45cd8e76 0x1d041cc8b0d0146 0x1cac37180e70b9a 0x278400182030416)) (q (w 0xd645c587330bfe 0x3ec003872909fa 0x16a4299400381f2 0x77c39445cd8912) (w 0x131c5af45cf800e 0x1cf654f87268d0f 0x246634382c105bd 0x1f43988597072e))))) (q (q (q (q (w 0xec09e80270e76 0x1d1439381ad0c76 0x1d042e7872b0a7a 0xe39980030e7a) (w 0x1cec03e848b0e61 0x1ccc39e87410e4e 0x283438240038006 0x173e11b824b0e8a)) (q (w 0x1cf638286190dc5 0x1ca407980e70e6e 0x243984961800e 0x1cdc39e8083162e) (w 0x6b44b082710b5a 0x1ca40ef872b0e4e 0xa8448c473d800e 0x18ec04d80990e62))) (q (q (w 0x1d142cb82710012 0x1cac0d685cf0e7a 0x1ca423781df0e4e 0xc35e8733000e) (w 0x240018a248013 0xe545ba87308013 0x243a080030cf6 0x11bc4c240038e66)) (q (w 0x1ccc00487410006 0x19e4519873a8007 0x1ce4398866f0c8e 0x14cc29c85170742) (w 0xc1e3835b01ee 0xe5647e861e8013 0x1cc439c873b1466 0x11bc07b848708f6)))) (q (q (q (w 0x173e0de81dc88f7 0x9c42c0854f0e95 0x100c20787370b32 0x1cfc32a883b0e0a) (w 0x1cac12587270006 0x1cf6003872903be 0x1ce431d811108b9 0x128c143846f0892)) (q (w 0x112431087048893 0xdbc1b581c50aba 0x1b8c08c8737078e 0x1cf4448884b147a) (w 0x1cac001835b0e7e 0x1c394872703be 0x20ec20d87048893 0x1d1429e84fd0caa))) (q (q (w 0xd6c07d80f90892 0x103c1e644498006 0x39c39b87050dc6 0x1cac22480cf01e6) (w 0xc003872903be 0x3d407c898c879b 0x22224c0070e52 0x1d0421a87370b52)) (q (w 0x1d04001847b079a 0x2d9429c4621879a 0x1cdc23d80088c77 0x1d04001863b073e) (w 0x163c5ab4009879a 0x3e41e3866f0c8e 0x169c39b447b81f6 0x1d04001835b08f6)))))))) (q (q (q (q (q (q (q (w 0x1c1223dc009079a 0x1c9c4cf80cf12f6 0x1cdc1e3844900de 0xd6c23d87310b4e) (w 0x1cac00387290406 0xc1e687410c42 0x2a3451a40098012 0x3dc1cf87370e76)) (q (w 0x1cac00387290406 0x18c39880030c42 0xf343a080090e72 0xc5b285368007) (w 0x1d0400487390a2e 0x16ac2994003879a 0x3de4a1874a8013 0xf3639f891101ce))) (q (q (w 0x3cc07bc0f704e5 0xdbc37183c90e6e 0x1cfc0fa81c5079a 0x22fa224c0070e52) (w 0x188c30f447b873a 0x77c395461f88ee 0x1886003872901e6 0x11ec39c861f0e61)) (q (w 0x187e2d086211272 0xfc41b780770dc5 0x188600387290772 0xc3a1853b0c3d) (w 0x188407d80f90d2e 0x187e001874306b6 0x1c9c39582250799 0xf36003872903be)))) (q (q (q (w 0x20ea310c39d1339 0x187c4238737151a 0x168c224461f8e82 0x1d0c07a80f90396) (w 0x1c39487270e56 0x1b8c2d183cc8893 0x77c395844900ee 0x1ca41ad80030e86)) (q (w 0x1d0430f85fd000e 0x1c1420785b28893 0x3dc06780f30e6e 0x1c9c39f83cd0dc6) (w 0x7d403b81ca81ef 0x168c1e680f70dc6 0x171c33481df0e56 0x1d0422486511122))) (q (q (w 0xc3a180f501f2 0x2b5a07bc0070e52 0x1cec39c8731072a 0x14cc2378483091a) (w 0x1d0c07b85150e4e 0x1d0c07b859b0006 0xe6458940f78006 0xc3a180f70e66)) (q (w 0xe5626486a281f3 0x28b2224c329087d 0xf6a2d9c73f01e6 0xc9c16043db85fa) (w 0x18ee16f82e30c3f 0x1cf6023829f090a 0x1f43988745872e 0x1d0439380f70e66))))) (q (q (q (q (w 0x16ca03ec73b01f2 0xefc54040f78b4a 0x113c191842b0606 0x211433c866d14f2) (w 0x14ac34f869d0d4e 0x1ce4207873b08e2 0x33c371807d0e0a 0x1cdc2d18ac9079a)) (q (w 0x1d040ef872b01ee 0x1cfc001874301f2 0x1cb409f80fb01ea 0xe39a80070e52) (w 0x28a003c0ef04e5 0xcac266407d8076 0xaa207ac4e909e2 0xc3c1bc40f7804e))) (q (q (w 0x3ee28a8ad081f3 0x1cba09fc0890901 0x165452a430f871e 0xf362388a3086f3) (w 0x2b12240c4711441 0xe745aa45b38a3a 0x1c162c48b5c8dc7 0x118a375c5250dd5)) (q (w 0x151c3d4446387c2 0x1ca61e8883c8e4f 0x295a13bc2f504ed 0x147c537472b8112) (w 0x1cbe2938ae48e5b 0x2ac2398c5971259 0x149c59347338b2e 0x1cde0cb8b528e6b)))) (q (q (q (w 0xcca08cc0e70231 0x16342694333881a 0x16fe1e885be89a7 0x1ce616f802511b5) (w 0x1cee1dd83c505cd 0x281a39fcb3b06e1 0x1d0633d865509fe 0x1ba23a1c58b1241)) (q (w 0x122413d47a987e2 0x22fe2448532907b 0xaaa48cc0850d01 0x114e59f802708a6) (w 0x1104233c2b308cd 0xb341ac89ea925b 0x18c434e8847070e 0x203455149438d4e))) (q (q (w 0x25ee2a3851292c3 0x263625a82290acd 0x26761a8838f086d 0xe224f0c2b50715) (w 0x281e20289eb86be 0x22441e8895506d5 0x2145824a259096 0xe4c07980a2945b)) (q (w 0x28d60dc82949463 0xf3c1a080df163d 0x9fc1ff838294ab 0x1fe2537c2eb05ee) (w 0x1c9253cc411081e 0x29e653c8715081a 0x29ba546c4751011 0x28d410e821f0a4e)))))) (q (q (q (q (q (w 0x29be51a82830112 0xe32551ca790d75 0x29bc46c4ab190e6 0x1fea537c0890a4e) (w 0x1b82562c2b312ce 0x1b12568c6c701be 0x2b4656880d501b2 0x20ea224c4490871)) (q (w 0x156a439c42710e6 0x106c4514205840a 0x2b9620a838895af 0xc2098417119d) (w 0x14042868382960b 0x10bc17e842a8a03 0x29600180a4962f 0x276a024c0030091))) (q (q (w 0xc2d849db8006 0x16f600185bc8b63 0x16ea2dbc0030b6d 0xc2f845bb8006) (w 0x176001805c8be3 0x16d22f9c0030be5 0xc2f445b58006 0x51600181448bd3)) (q (w 0x2a523dbc0030f6d 0xc4674a958006 0xe001884e919f 0x1fd2427c33909e1) (w 0x12244c34b279626 0x2cfe1cc87f4930f 0x2cfc5938a9f1055 0x261e4c387f6964f)))) (q (q (q (w 0x203c235847f15d9 0x10414682c50596 0x261c3f286dd06e2 0xd0c2618831164e) (w 0x233c321868b0326 0x2c5c19c831b0bf2 0x13cc24a84bd085e 0x190e0bb81910062)) (q (w 0x2bb629b85151035 0x19b430b864304b5 0x17fc423867911d2 0x210406d85fd0c0a) (w 0x15142a188390aee 0x17f611e84110aea 0x10bc33885df0199 0x130c19e83250bff))) (q (q (w 0x1f62302c4110aee 0x29aa321c85d1062 0xe643214b278e76 0x2d4e2cd87e68c87) (w 0x190c48bc539122e 0x2c5c3338847164e 0x65430284bf13b6 0x150c41c884101b6)) (q (w 0x17d42f9803103be 0x12540bb85e90d16 0x10442ba85450aee 0x72c0ab8489047a) (w 0x25bc0ef800b0bfa 0x2a302c23d0822 0x2d4c4a246438912 0x190c48b83990fce))))) (q (q (q (q (w 0x8f420888390d17 0x1fdc1628978922f 0x9ec1b883a10faa 0x224430a8847110e) (w 0xdca443c25b0c2e 0x17cc467873b0526 0x166c4cc881101fe 0x14e457684bf0982)) (q (w 0x15dc24a8841110e 0xc42a285431072 0x96c30b88910aea 0x72c30289170912) (w 0x36c0ef800b0bfa 0xdce11e841112de 0xcfc22583050859 0x130407f88cf0516))) (q (q (w 0x20643e9880f097e 0x2114336848b08fe 0x125412d86170c36 0x104459240ff88de) (w 0x211c41887f48517 0x20643e9828b0cce 0x17d442081950916 0x15dc0bb84950bd2)) (q (w 0x8f420885750a8a 0x150c2bb80ff02ae 0x72c018854509e6 0x77c1b9800b0bfa) (w 0x36c208896f0aea 0xec3dd40ff847a 0x1fd2145c191027a 0x211c208842d8712)))) (q (q (q (w 0x3fc145825b0c2a 0x17f40e580fd06e6 0x210406d81df0016 0x3fe11e841112de) (w 0xa2e1ed85fb0cc5 0x28741ed80731535 0xb9c2f785d70cc2 0x10ac2178b170636)) (q (w 0x18542ed849506e7 0x10b21edc61b0cda 0x1044420891d03be 0x19ac1b9442d847a) (w 0x36c018842d0bba 0x150c41c8577092a 0x8f420885750a8a 0x179c08f437381fe))) (q (q (w 0x334035802d0b76 0x175c54d402d8196 0x174c54d406b85ce 0x1aa216c0310b6e) (w 0x199c2178b170636 0x125432e88470bbe 0x1a32035c07300ee 0xc8415a84c30b6e)) (q (w 0x1cea260c8311262 0x199c215842f0636 0x1254001842d0bb6 0x1e403980770062) (w 0xc9418d85fe885b 0xc1c33443258822 0x56458b833f0512 0x5142fd873b02b6))))))) (q (q (q (q (q (q (w 0x261a0a2c5d50bae 0x176c333842f0672 0xc940a280ad0196 0x125425e88410982) (w 0x1cc03b81770322 0x15dc018806b00f2 0x64c46741458822 0x5662178b170c82)) (q (w 0x11e4235802f0199 0x130c1b5802d0526 0x18cc31a85fb0e76 0x32c05685d50bae) (w 0x199c2ef88910cf2 0x36c0ac86710cd2 0x2bb2017c177092a 0x10b446f802f097e))) (q (q (w 0x1cc03b852909e6 0x15d42a2803100f2 0x21042bb80db0a86 0xe2411e84111072) (w 0x20e44208489028a 0x15d42a2803100d6 0x104406d85770a86 0x2cfc3ec402f847a)) (q (w 0xbc345406b8a52 0xc400583db04b6 0x150c41c857701b6 0x8f420885750a8a) (w 0x4f2017c37301fe 0x112a056c48d008e 0x10241e3828d1506 0x5160da81ca81ff)))) (q (q (q (w 0xab4480831109d5 0xb8c1708121004e 0x18c02380ad0276 0x1a12031c9850742) (w 0x110407f40ad84f6 0x206c408833b08e6 0x44413d87e70faa 0xc4422813d015a)) (q (w 0x2c5c4c286bd0856 0x19b4217833900c6 0x2c32184110d82 0x1b0c30e825b0322) (w 0x15b406d823d005e 0x1f541a086de815b 0x2b4020827b01ff 0x19b4217833900c6))) (q (q (w 0x2c32184110d82 0x1b0c30e825b0322 0x15b406d823d005e 0x19c19b89b0815b) (w 0x13ac02080e50276 0x1f1425183410da6 0x26441e385590de2 0xce403180ad0a7a)) (q (w 0x2c215856d085e 0x1b04336825b0322 0x261420886bd1096 0xbc361861d0c86) (w 0xb9a031c0db047a 0x1c3415d83710006 0xa1c203897906b6 0xb0417082dd10ba))))) (q (q (q (q (w 0xb0c40f80310fea 0x15a437f40ad9032 0x42c22b84551056 0x9c15683c70792) (w 0xb8416e839710ba 0x11c16183b91042 0xabc1c687f482b3 0x48405682e902b2)) (q (w 0x2b6023813d0276 0x13ac02b833700c9 0xba428e84ad0ad2 0x14f4559855880af) (w 0x1962b6882b0b5e 0x11aa02bc0570235 0x11cc220844f058a 0x1afc33e86bd108a))) (q (q (w 0x15c26684ea82b3 0x203c0858111095a 0x48440c806502b2 0x4f409d80fd023a) (w 0x1f4c59286dd0082 0x2c5c1dc8339015a 0x6fc12a842b085e 0x224420884250ada)) (q (w 0x1afc48e86bd1096 0x96c0c886c10cda 0x77c03188210016 0x8f401786c30c3a) (w 0x5142f4405781b6 0xa440ca85f5005a 0x5d4226844f02b6 0xd0440c844102b2)))) (q (q (q (w 0x1b0c2e385df0822 0x1afc33e86bd108a 0x11fc407846f103e 0xb424587d2805b) (w 0x150405581e8805b 0x112c31285e90956 0xb142fa85f70b6e 0x5d42358195056e)) (q (w 0x20640998441023a 0xd0419f86dd0082 0x55c081848b0fa6 0x203c01680fd0382) (w 0x19f435e884508fe 0x11bc40f81910d7e 0xc40318057085e 0x19b412d81df0016))) (q (q (w 0xbc36186c10c3a 0xb606d8411047a 0x2662017c517117d 0x214433d40578906) (w 0x1104496828d00c7 0x2ae59187ba80cb 0x2b6400800d0d31 0x40e259834d09cd)) (q (w 0xb320a2c5bd05cd 0x2b4a0abc33b0562 0x12b4278415981c2 0xff20bac35102b7) (w 0x5de2b185670a92 0x4d20cac3951425 0x18200dc13b0036 0x6d601a8a5f009e)))))) (q (q (q (w 0x5360a3814d045d 0x70620584050c6d 0x2d020f4c8e50b09 0xe5c05f422f878e) (w 0xe22148c2a1010e 0x3dc22d42b78836 0x127c24d82ef08b2 0x20a453c883881ef)) (q (w 0x1a7428182370496 0x117440642c58a56 0xc46096875c860f 0x20a2192c9630c25) (w 0x148c22c433794c6 0xdce24f849b053e 0x28a1cac0871461 0xec3f183db810e))) (w 0x1f8a204c6131416 0x6b43ae442d9416 0x8ab 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,1153027620096835729),(4,1121530463204942017),(5,168),(6,1053962173398220933),(7,10470064156),(11,1148554810553467073),(13,1044931881915957381),(22,4685909879624235917343),(23,140754200338601),(24,67),(28,62871559003799854209179781),(36,3166850113202627131669033295454382120826470417),(41,16040476847),(42,66498963782546637051822213),(43,136904567357609),(46,389300641935232441916208542080817074249745),(49,888872384004896720123672952885),(50,2231322579063421594970869566349365),(53,136903760986196),(62,972870438983204997),(82,47522051017481406482645614444041871364),(83,255046176938135870873455444041),(84,1153050160420790432),(85,9150557930998920880248),(86,1008926177124515936),(87,102265387180181),(88,125906229469332),(91,708130115659372115452030607389),(93,1153027619425738912),(95,990910679573102740),(97,140204444549336),(122,9445877009802585309358),(123,9003069581441411743944),(124,125359158239381),(125,1148557009912430780),(127,9298059812248247607377),(129,9445872507302469804233),(130,1315111018065862660),(137,36573843403009611350540319),(138,37782916796576829731733536),(140,1148546562941001885),(143,161631296610310),(159,12147925076),(162,262470492037476332790507159556),(166,864795044384989340),(171,99135754568063921825587268),(172,12987070831177568362525),(173,9445872504003733618864),(186,77380587552798586946789552),(187,5192923329947888899567644306800796),(202,9408979016953410076861),(217,1153061709319774415),(218,579414275919322380636620177541),(219,1819486138784964626),(224,119687567288493311217205314),(231,103366241058964),(235,9445872482560035258516),(242,9445777926760882086064),(244,9408965508356302946476),(246,227055460081746),(247,77380587570808037050065044),(258,14020088513049064382509),(262,117268165960611931365933084),(264,1053948428361777309),(266,1053946228801650845),(279,106390084249006641368277023),(288,3579091739247999860768),(291,1153061705292841120),(294,1148557008905445536),(300,38388006895679902000398401),(302,1153027619291521184),(305,187473041481813),(307,3800484190580992712740),(314,1081411),(315,9408974512256620175567),(317,16980582632),(318,981901280825409620),(319,1613956),(320,1630340),(321,1728644),(322,1859716),(325,20605184100368234344513846969725632540),(328,120960574890117),(330,959366238378991749),(331,2150183033198643116711202311913476),(340,954875284611965060),(341,1026932878649892996),(342,1026937276964839556),(347,1540300897388216351),(350,107598235323386772274618404),(351,12027736546106405347334),(352,1687751),(354,71031513205828172326436961),(359,8560262142083443753129),(360,9335065929974743187652),(371,15053020595190753755202),(373,1679492),(376,1695876),(379,1794180),(381,136901815607429),(387,8707921676259843932260),(391,1031448024021803144),(392,129208254079143),(401,886471457437845056170932953120),(402,1099007514312614066),(409,38386973832971928358617119),(411,9445858996503788372063),(434,14631469267),(438,1967626492090101650069814245589012),(441,1058473471150563529),(442,12544240884268099248148),(444,1148541614803321039),(446,9445881522748330311893),(450,12544348973408069525524),(456,1153058409375604949),(458,1013427027099844741),(470,126035018123768025208995866),(475,9408852908469007302810),(486,13208413748962578186278),(493,972894628238917765),(508,9335169515514481582200),(515,4685909893919564873760),(516,71032361656995613019938920),(534,1058462469188427880),(537,1540287703718486089),(538,136904768757953),(545,1868003),(548,9445746396616225054880),(552,13134550210374026240036),(553,4949484888639168088682494141178004),(554,15772164273),(558,1062977070777794724),(560,7707919833346148010728638538022972),(561,9445872496856035664072),(563,108202919607636519910301769),(573,1153045214430568608),(576,13208413752811003355174),(596,1639370194458083372),(597,1639378441399271468),(605,1135037413527748780),(610,1765480330611507246),(614,139654017433774),(617,9408979022453719703742),(625,1860043277261791305),(638,1878068121400131634),(640,1022438075987951764),(641,3383679),(647,124806717800596),(664,38388006945224996063715360),(673,1720444883154198590),(691,1153060608667254972),(693,140204712960220),(697,1720506462113882234),(700,13245334269153726152766),(719,139104932790465),(728,1751936540138848260),(729,1153060608197230779),(730,1751958533056086060),(731,1787965337157812228),(732,38386973855493776128655380),(735,15385147564608570695757),(736,15385147558010427047996),(737,11400650838089163833364),(738,1153027620096827559),(740,117110136520868),(742,136905573802153),(743,12752216230),(744,3350805),(748,3547421),(751,3547423),(752,3252517),(753,3252519),(754,3285287),(756,1769972931565568044),(757,1801471740275482642),(758,3579091736499086139412),(759,14352044320389790793794),(760,1819512527466643500),(761,1842030525603495980),(764,14499618272979467206722),(765,14794766178158820032578),(768,1153052362330144849),(769,128150748948012475185659933),(771,9372080964728391532629),(773,3252537),(774,14942340130748496445506),(775,1148555359906676929),(777,1925252),(780,4686035998005518393373),(782,3547457),(783,1712327),(784,1013420428419661972),(785,23958855784),(788,3285319),(791,1153052358302605393),(792,3514697),(795,14610298737421724516418),(796,3318097),(797,1044953874296242312),(798,1081451),(799,9445881514499107176614),(801,2040041),(802,15301902436),(804,9335178535360133865692),(805,4612235505416387600413),(807,633901471222454571343560442028),(809,16711983297),(811,17114800357),(813,3514711),(815,13422854216),(818,14228160596),(822,3514721),(823,12544240884268099321929),(826,1126034062429536443),(827,3481957),(828,3383655),(830,3449191),(831,3481959),(832,12885983296),(834,16912515196),(835,9445881511201511907504),(837,16711123028),(839,1081430),(840,1081446),(841,1837529677708247086),(842,38387896215219308503482400),(843,1860053722890649650),(844,15033466976),(845,12080676916),(848,4612231011163079073852),(849,1139539361538744494),(850,3088743),(853,9664757776),(854,73753035317174659844440212),(856,141303955308668),(857,348491185511900002340614545331755707514912),(858,4686036011203080978492),(860,1860056471401324606),(861,544992186069606473),(870,544992735355617350),(871,7707882691215480920226931841933372),(881,125909182521477),(885,1031427681311695017),(886,104465551442088),(898,1148557008569802909),(903,1081374),(915,9408969986663605567636),(916,1878069770868924493),(917,990910679572979844),(918,633902378470284644474674446456),(919,8634035592734449189021),(920,1148546560793419936),(921,9408979016953410085045),(922,8117526774614171492500),(923,77379812613877415105822880),(924,574473094970082794893888102536),(925,123314344747336099095494722),(926,1031443076219478185),(927,8458606640825314068308624958464037),(928,69125048709097630798008525841526046793),(929,1148557009174143198),(930,125908377215145),(933,1053948428160475305),(934,1117012568181407864),(948,24093073512),(961,623995531359193124633513787540),(974,31133234447846165530976285),(976,37782732284096247601995805),(977,29319919496391666742583325),(978,77380587633871627382128813),(979,108209708009455645025157126),(980,9335065932722111774748),(981,38388006954232195318456352),(982,959370086871089300),(983,79171347292193),(984,8302007721203017785480),(986,900818887359651892),(987,119998505593084561551015940),(989,16644079736),(991,9371972920119111884869),(993,17046732926),(1048,12618036868861838114889),(1049,12618036870511105556559),(1050,99517413433477),(1051,846776247090651269),(1052,1720444885033271358),(1053,188022797295701),(1054,16980582569),(1055,1148546560793501868),(1056,1720444882952806462),(1057,54708505568571483967103049),(1058,3416421),(1059,3383639),(1060,2810185),(1061,3416445),(1062,3468402264857574285341),(1063,1153051262549622865),(1064,1032473428562000832011971362869),(1065,38388006873161902319960095),(1066,1067452076055625780),(1067,134702322122872),(1068,13208364209916567396422),(1069,136903760969800),(1070,119305065365576),(1071,119305065463880),(1072,977380080823631924),(1073,25703686248),(1074,16980582625),(1075,2810197),(1076,1157494381789249600),(1077,274854729019115366590001463342),(1078,106113677393950),(1079,29319919505393919335858193),(1080,9445881522748867182780),(1081,3579091739247999885392),(1082,3137889),(1083,1044953874295750788),(1084,28412966877263664068984852),(1085,3468379745758919294996),(1086,1148554809748234456),(1087,9408979012007419617453),(1088,119303454752840),(1089,12581116359116990316576),(1090,1855536379099480096),(1092,1540285504695230534),(1093,2941271),(1094,1153058408301666473),(1095,13134550210373355077668),(1096,3416405),(1097,2892117),(1098,977386677893398592),(1099,73753182891143743537709225),(1100,12654903335411828523040),(1101,1860038328989663302),(1102,29319919527919614859722784),(1103,1720444885033402462),(1104,9335065929974743072916),(1105,14094852773213029253207),(1106,977386678698704960),(1107,1144033610820223048),(1108,119303454654494),(1109,9445881522748867313852),(1110,990910679573217461),(1111,6863004042621361627236),(1112,8412724170455587283040),(1113,106113676853276),(1114,16711950537),(1115,9261116804849248575636),(1116,15385147560759206117436),(1117,977380083239551028),(1118,1153027620096778400),(1119,140754200461481),(1120,8560104494653659848837),(1121,900801844728102964),(1122,136905640345652),(1123,1121530462131003561),(1124,1153060608197492924),(1125,139104663568468),(1126,139104663273524),(1127,262470492037476332793191841836),(1128,139104663568436),(1129,1153027620231151785),(1130,846776247359185044),(1131,77380661434352123495448751),(1132,134153036538004),(1133,574473094970082794893887996036),(1134,9445881522748464644268),(1135,119305065381960),(1136,12581165904211053658180),(1137,139100368904340),(1138,140203437580460),(1139,9445602264932722991264),(1140,3514709),(1141,1148557009912496360),(1142,810736450055700532),(1143,954851638131720256),(1144,88517129191488),(1145,1044941227764777096),(1146,88521222914112),(1147,88521222914078),(1148,3449209),(1149,4464580490782332067860),(1150,2941285),(1151,9445872507302470000816),(1153,633896030576569881606447734944),(1154,22885113960),(1155,8560158544446727987336),(1156,1153027620230996128),(1157,9445872504002324045993),(1158,9445804932963134414984),(1159,905329639316308104),(1160,1153060605781213341),(1161,972894631594852533),(1162,14020097521897922011165),(1164,105565264191552),(1165,972865490979455109),(1167,4686035992509906690079),(1168,1153061709319880926),(1169,37783433282889047305846804),(1170,1139539361270243502),(1171,1878069772278267964),(1172,1589839396126556220),(1173,37783433305410893599178784),(1174,108202919607636520111628361),(1175,134152566636692),(1177,1139539361270186141),(1178,37480722203628425615786021),(1179,3121495),(1180,1153060609606852828),(1181,1711437685778645084),(1182,12544222866021097578525),(1183,140754200363189),(1184,1711437685778513980),(1185,513186355233304162831088211282757472034886),(1187,8412616123095850721344),(1188,1535780805556273184),(1189,37783433305411993916112928),(1190,1153052362061512877),(1191,633901773896676369865131942062),(1192,140204578291884),(1193,8412616116498780954676),(1194,14020088513049064480837),(1195,134153036538020),(1196,1157562005511995444),(1197,37783433354950489835978772),(1198,1053948428361834670),(1199,7084401004151520624668),(1200,1026940575633997924),(1201,1098981675319574661),(1202,1098977826827509908),(1203,4464580496830585421862),(1204,3481929),(1205,66497856775238581375606917),(1206,9335097462319832473764),(1208,1153061709118554305),(1209,13208620915095327490118),(1210,3800443658184346378260),(1211,1153061709319880894),(1212,12618144956902162473030),(1213,9408979022453182972082),(1214,3579091736498750930976),(1215,27649843304),(1216,38386973832974677473402909),(1217,16711950517),(1218,16712007893),(1220,136905574121673),(1221,140754200363209),(1222,1153060607593193645),(1223,139100369002629),(1224,37783433305411991298629661),(1225,12986944728738600427593),(1226,14130777965448451899423),(1227,29319845718422572300247071),(1229,53199193175658590463164552),(1230,9445746397716005167305),(1231,1121506819476553876),(1232,7084252354570109820981),(1233,15200585535083281694788),(1234,136904768684213),(1235,1153050160420847776),(1236,136904768757941),(1237,309517654545131344502293340220),(1238,188031454339154),(1239,14093884496542821785631),(1240,13825794191),(1241,15237506058024617959494),(1242,12544348967910376710164),(1243,140754200232117),(1244,77380661348762287347073169),(1245,1098977826223325317),(1246,12544348966810663755796),(1247,226507516321865),(1248,140754200305877),(1249,37783396443450693290033181),(1250,139650863194285),(1251,16443228326),(1252,1139510222869659781),(1253,1544785255427883028),(1254,423388948346871828),(1255,841868142865338988141386137620),(1256,37783433251362199170162708),(1257,38388006841633956014825492),(1258,631424986680775784064352968786),(1259,9003038032051945513128),(1260,2941269),(1261,314470321470415540720478142508),(1262,9298185943824139460677),(1263,9002983985007522218117),(1264,1540278906820042759),(1265,9445786914166779674781),(1266,1153050160420618397),(1267,104465551466664),(1268,972888031169323141),(1269,188022797328471),(1270,206716307038281),(1271,109959283810405),(1272,38388007003775638906044445),(1273,544992735825420370),(1274,544992735825420373),(1275,140200686010534),(1276,4686036011203080994878),(1277,13134969046789176180772),(1278,131404391661736),(1279,1153060609606852796),(1280,38388007003775639040278559),(1281,8781713156156255969456),(1282,124807187701924),(1283,188022998655063),(1284,136905574097112),(1285,1058415739541454933),(1286,14093884498192089202719),(1287,954832946366963796),(1288,108202919607636519171989542),(1290,38388006873161902521286687),(1291,14020088513048594579485),(1292,1031423832416747653),(1293,1153061709118161007),(1295,1153061709319389359),(1296,13208364209916567396390),(1297,37783396443445195127889940),(1298,15385147574503101579341),(1299,1148555358832672879),(1300,38388006850642804872568861),(1301,314474552120375782775898505247),(1302,972877036052947077),(1303,8154005873315648618528),(1304,1013427027099943048),(1305,13208332683068834390054),(1306,117110136447109),(1307,9445881522748195840181),(1308,9445881514498905718956),(1309,1121520016770474165),(1310,12544348966810663952413),(1311,1135011022027219100),(1312,8412670170691841892436),(1313,9445881512302029979820),(1314,103372307702594992545087561),(1315,73752444949314401467441285),(1316,14093884498192089227295),(1317,109962438058089),(1318,1153061707239112876),(1319,136901815607460),(1320,136901345706132),(1321,810733703222796349),(1322,37783396443450691880722449),(1323,990910679572709508),(1324,6493974569610130817105),(1325,1032498818955718821412696924228),(1326,1153061709319749822),(1328,869298093987987519),(1330,1153061709117513823),(1331,38388006895683750760792096),(1332,106115690905630),(1333,314466089898014508338383159316),(1334,9445872510600199241915),(1335,1008923427472842921),(1336,981897982156210240),(1337,62870636594536924620849285),(1338,1148557008100139198),(1339,14093884496543291498527),(1340,17046446175),(1341,1711436584052031547),(1342,186923151433795),(1343,9408979022453853921468),(1344,37480722203628425615786028),(1346,77380661294719091953017008),(1347,140202632290485),(1348,15385134053259932745778),(1349,1711436584052072507),(1350,1026887242541203529),(1351,139101174407316),(1352,13134568226422474448964),(1353,1153061705292939440),(1354,519972560299795235629690440237428496515116),(1355,107598235323386772811522116),(1356,134702322122836),(1358,8560194582591139094664),(1359,16711852201),(1360,1613989),(1361,9371490981630723153993),(1362,1135024216233648252),(1363,8227819882754733834302),(1364,1783486482179801134),(1365,1603340298196131908),(1366,14020088513049064284205),(1367,9445881522748866920621),(1368,194070111248454),(1370,140204712566957),(1371,119860593524822),(1372,1153027620096835759),(1373,1148557008905683125),(1374,1148546562739675308),(1375,1148548762568237233),(1376,1153027620096835647),(1377,1117012568382709880),(1378,4624944023344024137056536238825510),(1379,9408965514402811355326),(1380,139103925969056),(1381,38388006895683750760775712),(1382,38388006895682649101434911),(1383,70730573144651400432124101),(1384,85771571437601),(1386,128655813984433),(1387,14094852773213029195807),(1388,117110136283164),(1389,1153027620096704657),(1390,1589821251701587988),(1391,29319919527918515347783700),(1392,959377232891216020),(1393,1153061709319676109),(1394,1540281106178916383),(1395,107599010100150317097787465),(1396,17181909205),(1397,13208337187768711651407),(1399,104465551450281),(1400,1711498158918041660),(1401,42373645531031202444530924789579612198),(1402,23690420328),(1403,4464580493531580956704),(1404,3088737),(1405,16980025501),(1406,136904768684225),(1407,106390158035979087915786269),(1408,12618126945802657652809),(1409,1098981675319574685),(1410,2576128491667288936085707345477676),(1411,140204444647649),(1412,9445795942809799827632),(1413,1827015),(1414,9187451443338951557268),(1415,9335065917328211574932),(1416,391859901523591188),(1417,16980582616),(1418,3579091739248268337184),(1419,1585320401457225760),(1420,1540287703248683081),(1421,8153897781426362400800),(1422,563003285842878496),(1423,4464580493531446640672),(1424,9003002018649834406021),(1425,972870438983278725),(1426,12986944728737324982289),(1428,139102516682933),(1429,4612122919274128515104),(1430,3579082729299630088221),(1431,1013430876733325493),(1432,8117540287063193264261),(1433,1031427680908943508),(1434,1153061707440578750),(1435,12101681162681919782980),(1436,1153060605781155997),(1437,126035018141776923609833493),(1438,8449581680390569533588),(1440,12986944728738600329247),(1441,1121499673456427156),(1442,3800484194429417627686),(1443,37783433305411992103944221),(1444,136905573867689),(1445,6973648475517619568776),(1446,9335065933273747882177),(1447,9445795942808658911401),(1448,206716307038309),(1452,140754200232105),(1453,136904298922153),(1456,1153051262549876912),(1457,9445795942808591663279),(1459,4464580490782197825604),(1460,37783396443450692686463044),(1461,206716307021897),(1462,125906229543045),(1463,8560302678878136598664),(1464,38386973823954831217500180),(1465,106114818891945),(1467,1013406682913554568),(1469,103366241058949),(1470,1153061705090981983),(1471,140204444647656),(1472,140204444647593),(1473,1148554810553598177),(1474,14093884498193632993367),(1475,12986944727637813362705),(1476,1031430430090764457),(1479,1153061705292783776),(1480,227055460081734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721147,get4 s2721147 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721147 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c25085150ac1 0x11ae1dc8b1e88af 0x1f8a23cc0850c25 0xd641ad85130a4e) (w 0xc1a260c49f0942 0xc1e24d8287051a 0x1de2261c40f0e3d 0x6e42e4454183be)) (q (w 0x2034457845a8ad3 0x127c24d8151029e 0x16ee4fd83828b5f 0x11542dec1df0f25) (w 0x16142ca84208b8f 0xbd424e84a10afe 0x230431045d385f2 0x2c6430988010fa2))) (q (q (w 0x6e438f84c101b6 0x174c11b825b019e 0x1de422a87930322 0x1aa430e87f30b8e) (w 0x11c4295869d108e 0x53c12945d3902e 0x7722eac45502a2 0x1de42e985d50372)) (q (w 0x14942d745d38b8e 0x20dc30945af901a 0x148441282070dfa 0x7d43bc84550f26) (w 0x17540dc83248bab 0x1de42d785d303ea 0x58422643258b8e 0xdcc3e8415d82ba)))) (q (q (q (w 0xdce2388475101a 0x233a226c51511d5 0xe7c43e45c782f6 0x175606d871e8ba7) (w 0xd6c15984c3113a 0x1f8c3f987d1078e 0x200440b89850742 0x209422a87930ba6)) (q (w 0x30c1928821089a 0x20922e9c3251042 0x1f44159825904f6 0x26141d087e30fe6) (w 0x208422a8793102e 0x9ee2e98829064a 0x208413d839f1001 0x2104418427b864a))) (q (q (w 0x20922ebc8470a06 0x94c0ee445788ae 0x5440a785370a0a 0xc94410845504f6) (w 0xbd421042538ba6 0xf1c22b427b85f2 0x94c3ae43258772 0x115e13d858484a7)) (q (w 0x1f8a270c4e104a5 0x15f42e4840313ea 0x77c09787790372 0x1e4c24e84a10016) (w 0x1fcc129846f08aa 0x12243ae44e189c2 0x94c27088210ba7 0x176e2e9825289c3))))) (q (q (q (q (w 0x1de40dc85c90859 0x11bc00581df025e 0x1e4c2ed882104a6 0x4be270882908aa) (w 0x116a095c12b0245 0x127c24d812d024a 0x148c3ae8253825e 0x4bc08e8a33101a)) (q (w 0x11d4295869d0cf2 0x13863f988170fa2 0x1ec22edc52304a5 0x1a7433c83cd055e) (w 0x4ac08e838f0a56 0x4b41b984e1029e 0x176c4068817025e 0x8dc12d45dd8eba))) (q (q (w 0x100c54085830aaa 0x10bc0af83a7060a 0x1394227844b163e 0xb7c17082870672) (w 0x4ac0c887b3093a 0x1aa430e844109c2 0x1a9c336869f108a 0xf341578a210642)) (q (w 0xdcc295869d0cf2 0x1d742ed880d025a 0x38c097811d102e 0x1e4c2ee88010db6) (w 0x13841cb814f08aa 0xe5c27044e59052 0x1d740d784e48aab 0x2a040fc825a89cb)))) (q (q (q (w 0xe9c182856f13b6 0x112c58f842f02be 0xb841438339089e 0x1ecc2aa80e305be) (w 0x13840a7812b0322 0x2114354861d0882 0x12fc353866d0d3e 0x6bc36d83cd055e)) (q (w 0x14ac34e86791442 0x4b41b984550f26 0x176c406812f023a 0x57e3ae881709ca) (w 0x57c400838f0f61 0x1a7433c83cd055e 0x176c1b9880d0a56 0x474270875d025a))) (q (q (w 0x205c0a7812f0256 0xabc3d8812282bf 0x4ac08e8817079a 0x1502091c14f025e) (w 0x1f420fcc75d0b5e 0xc161ce87f30566 0x1f443f987691465 0x1de42d78471023a)) (q (w 0x2c097812d03be 0xdce40b84550f26 0x11c41b987690245 0x4b40ef87790b5e) (w 0x11543c9800b025e 0xc144b34123902e 0x1de42d784710246 0x1e4c00581df025a)))))) (q (q (q (q (q (w 0x205c097811d08aa 0xc46188812e8247 0x1502091c1231001 0x57c18880f70a4a) (w 0x7e207bc4550f26 0x1e4c22280f708fa 0x175409140f788aa 0x96a0fcc4550f26)) (q (w 0x7e429f84a70b8e 0x1ca4545855b0aba 0x7d42908825078e 0x6e423c81cf03aa) (w 0x2c0ef81250ef2 0x19e451083cd0642 0x1a7c34e861d1096 0x2034238852b0d52))) (q (q (w 0x57c3f1812301ee 0x1e4c0c887b30922 0x4bc08e881708aa 0x144c1bb836481ef) (w 0x128429b81b914a2 0x146c092849f05f2 0x4bc09680f71042 0x38c0d786da8247)) (q (w 0x11543c9839f1002 0x1bf20afc0f71042 0x1fc412897507aa 0x1bc30985150fa2) (w 0x15c05185370e72 0xbd43f982c102be 0x1f8c0a7812b102e 0x2084097812d130a)))) (q (q (q (w 0x115a02bc0cf01ee 0x1c7c515882910fa 0x1454412820303b6 0x64424e84a10a6e) (w 0x4bc09684550f26 0x3dc41081230ef2 0x18a02bc7f300ae 0x11cc1468a330882)) (q (w 0xe8412987d1101a 0x1fcc1ad80570a5a 0x47440b89850fc6 0x4bc09680f71042) (w 0x20c202bc1230ef2 0x191c4238979066e 0xd6c159830706d6 0x1f8c3f987d1064a))) (q (q (w 0xe7c1cc83a11002 0x127425080570a72 0x4b407b8821102e 0x15e3ae812f024a) (w 0x2c42031c53d0ab1 0x15c27440f78566 0x16a4091c49b093a 0x4b62cd81228257)) (q (w 0x1f42097c58f0245 0x1f8c12c82b31312 0x205c4128793130a 0x146c3f9812b025a) (w 0x1c7a0a7c12f1052 0x53c3bc8203005a 0x4ac3c9812f1052 0x2002095c12d104a))))) (q (q (q (q (w 0x48e091812b0b4e 0x276a095c8471631 0x174c091412d877a 0x2c3404183fe8247) (w 0x12844b8412f86f6 0xf1c421414f893a 0x7e620686ba82bf 0x41622781050895)) (q (w 0xacc1af8413070d 0xbe62da868284a7 0x10c20a7c599029d 0x8e42f84307878a) (w 0x1284307423b8476 0xd6c5124311893a 0x184c14a87e2864b 0x6e409188211416))) (q (q (w 0xc1440b43378016 0x20841c9842c860b 0x3cc00584090246 0xcdc3bc81df0f26) (w 0xd9640081231042 0x28c0e780e90465 0x1b32119c03b021a 0x13040918821060a)) (q (w 0x21411943058372 0x2c1828613131e 0x53c40081510296 0x8ce1b288291002) (w 0x208411985bd0ef1 0x20a4400814f0246 0x1f420a7c7f306ca 0x126c24e84751406)))) (q (q (q (w 0x2004091882100ae 0x53e40b814f08de 0xd4c21780e30db5 0x122c275814f0672) (w 0x8ce02b849b093a 0xc1627685a31049 0x1f4424585a309d1 0x210441288171062)) (q (w 0xcde19b882886cb 0x1f443f1808315c1 0x209435a81f9078e 0x9ac2d181f5046a) (w 0x15c0a8814b04e2 0x77c3c98829029e 0xcdc3bc875d102e 0xc120a5c1231042))) (q (q (w 0x10bc37e8339122a 0x12740a580cf01ce 0x1e4c20680570936 0x19b434f884b03be) (w 0xcdc3bc852b0d4e 0x48c410814f1052 0x8dc16283648297 0x1a7442385030296)) (q (w 0x77c295875d0f26 0x126c24e83370ef2 0x1034091882100ae 0x1f420a5c14f1052) (w 0x211c33688310466 0x14ac40b869d0d4e 0x48c41081b90982 0x1d743c9814f0986))))))) (q (q (q (q (q (q (w 0x48c41087930a82 0x54413d831082a3 0x52e0a5814f084a 0x223a0a8c33905b5) (w 0x52c3f94233851a 0x11c1ab84ea8297 0x11c4406427b8082 0x208430988170222)) (q (w 0x15c09e814b0246 0x9ec3ae814b08de 0xbd4177849d0eba 0x53c21280570936) (w 0xdaa02bc14b08de 0x1a5a091c293152e 0x50e24c81430bd6 0x52e2fd866307b1))) (q (q (w 0x15620a1c4970285 0x2a3c408414f894e 0x14f419282e684f7 0x1a6a162c413082e) (w 0x151c49c42e7801a 0x1dfc3b9858b05df 0x51217ac7710efa 0x9ca147c28f0562)) (q (w 0x512182c21f0b4a 0xc4603a83c307a6 0x29da182c0f30609 0x11f416c43378a8a) (w 0x15d21b2c39d06a2 0x23721b9c54503ce 0x15c472437780ae 0xf441e08636871f)))) (q (q (q (w 0xf0e3d4878a874f 0x1dfc3b9856b0ef9 0x1c0c07389e487a3 0xad414743d380ae) (w 0x1cc1ad838b0512 0xf4c3cc428f882a 0x16842d1878a87a7 0x10261258a7487b3)) (q (w 0x1694403442d8f1a 0x201408c870088ab 0x115e02b882f0f2e 0x11e62c6858b0f15) (w 0x115623c84550f31 0xe2a23cc24b0b01 0x28643424491863e 0x126e3be88110372))) (q (q (w 0xf7c1f681b305cd 0x1dc43bf858b05ea 0x141c22c42e780ae 0xc46038831085eb) (w 0x20fa08bc4b9022d 0x15c0a9449d80ae 0x127e02b890282a7 0x24ca250c0570c9d)) (q (w 0x15c10a44c180ae 0x130e02b895c842b 0x278a108c0570421 0x15c05444e180ae) (w 0x139602b89a68153 0x24922a0c0570d45 0x15c51b454580ae 0x3602b800c8aab))))) (q (q (q (q (w 0x2aea2d7c0571371 0x15c55f45bd80ae 0x174e02b8abc8b8f 0x1cba2eac057159d) (w 0x15c26945db80ae 0x177602b8ad489a7 0x1cca2f3c0570e61 0x15c56445eb80ae)) (q (w 0x93602b824c8beb 0x290a2fbc05713c9 0x15c08c45fb80ae 0x17f602b894e8233) (w 0x7a22ffc0570e95 0x15c0da41e980ae 0x15e02b8194836b 0xa5a0cac4c3039d))) (q (q (w 0x181600a80311632 0x6e412580bb0dd9 0x39c07986f48177 0x184e2d680a88c1f) (w 0x185e0518b191149 0x236230dc00d0d35 0x201a30ec7fb0a4a 0x18963b8878b150e)) (q (w 0x832319c0e70e05 0x14c0f4420d8b6a 0x13fc11382150b6b 0x6e404081d5039e) (w 0x18d63b888070dea 0x74c0f480530a89 0x201c0dc854712ca 0xe3c2c040538a42)))) (q (q (q (w 0x162c2a3887f0c83 0x198600686908c9f 0x16da0cac10d0329 0xe2c03a80710576) (w 0x16fc423836f0c6e 0xd6c34f869d1122 0x1d6157838a80e3 0x8422dfc5971211)) (q (w 0x9c41378663832e 0x782338c24b0b32 0x2da414981c10c16 0x6fc018835b0e46) (w 0x1a8e43685e68d1b 0x1a8a366c06f11f5 0x29a4138468d8d1a 0x1c2403b86e101ce))) (q (q (w 0x2c2cb81ad0d47 0x19ba346c8fb0d1a 0x24b43c746db9122 0x19ba386c4bd0dfb) (w 0x1a34385471f920a 0x188438f87d68d1b 0x23ec3b1835b00de 0x1a3634687248e3f)) (q (w 0x179c0df80f30c49 0x9cc10d849c8c4b 0x1274137472f84e2 0x1cbc0cb81a10986) (w 0x183c03b8a228e5f 0x1272398c40f11da 0x88613882730442 0x1ce62cb8733835a)))))) (q (q (q (q (q (w 0x1dc447d80770dea 0x1d764338b188e97 0x1cc43a58599171d 0x68411a4731881e) (w 0x9c4137854f8a9e 0x115c12584790166 0x1cc4402859901e6 0x103c20186250016)) (q (w 0x3cc38f46258d1a 0x1a342078625100e 0x11c2458b6e8c4b 0x1e1445282870e3f) (w 0x1cc63c5866f06d6 0xe7402380750f61 0x1e14386857c8e97 0x191c42386790e96))) (q (q (w 0xd6c39385950e62 0x23d4366878b0e92 0x15f427f89648ef3 0x1c342c181b9071e) (w 0x165439886470cf2 0x1d241ad86210f0a 0x1c363bc86cd0f16 0x71c22784410f1d)) (q (w 0x251c337864d0cee 0x1884222835b0f0a 0x1bc03b86e911ea 0x1d9447d878b0e92) (w 0x103c31287990e1a 0x1ab2312c4030d1a 0x1a36087847f0a4a 0x174a356c5990e5d)))) (q (q (q (w 0x130a386cb330436 0x68424e47318242 0x1a323bcc26f04e6 0x1c8c38c8b69050e) (w 0x1fea346c35b081e 0x1a342f380f30e1a 0x1a8a386c06f0806 0x1dc30746a3881e)) (q (w 0x6b4351824711da 0x1894005870d0b2e 0x42c258845c8d47 0x1cdc261470d88fe) (w 0x1dc1e94737821e 0x16b413987370efe 0x11fc53c880701e6 0x18940058813035a))) (q (q (w 0x7d423043d38d46 0x43c2928b330a1e 0xf4e1e988fa88c3 0x2932287c40f0e15) (w 0xec09e46a3871e 0xa3c38547938552 0x1e2c3c086210f0a 0x1ba447a869d108e)) (q (w 0xa1c230876500ee 0x212c1ad889106d6 0x1e34037852b0d3e 0xf4c28787490f2e) (w 0x10221e9c8fb0c4a 0x234a230c3d30806 0x17fc13846258bd6 0x1de41118213093a))))) (q (q (q (q (w 0x163431247798b1a 0x3cc3bc4625843e 0x1ece10f88bc8f53 0x84c2a085ff04b9) (w 0x1f46079825d917a 0x1f8e53c8455100e 0x11861e984610ec6 0x155446c450f8a1e)) (q (w 0x1fce03785558a42 0x10ec2b384d10e85 0x200411686409003 0x1ba41e188f50c83) (w 0x100c3f9876500ee 0x1e6447d878b0a8e 0x118428783d308aa 0x122c03a82dc8787))) (q (q (w 0x1a343378711008e 0x1bc20783390e0e 0xa1c34e884711f6 0x14ac34f889106d6) (w 0x134014407586b6 0x1ebc3878041021a 0x10c407087070dc2 0x19b4037840f00ea)) (q (w 0x22441b582870d4e 0x23ec1ad852b0d3e 0x77c38440758786 0x80c2ae43d3881e) (w 0xf0c03a83d288ab 0x11860ef877e80eb 0x17c2287c00d0d09 0xbda2f8c1f703fe)))) (q (q (q (w 0x2b40388635021a 0xb741a683450ffa 0x29f43e480470916 0x19bc0df836b050e) (w 0xabc34f889106b6 0x1a74423874a8d1b 0x20d42fd47f386b6 0x20060dc86ef0cbe)) (q (w 0x165440080710f99 0x100c18f868d0fe6 0x19bc0058a7d00ea 0x14ac34f889106b6) (w 0xd6c34e88470716 0x1d2c3eb40718a56 0xd6c3378071100e 0x211c34f889100ea))) (q (q (w 0x1c6005852b0d3a 0x1c6420c86051011 0x1bc00580b100e2 0x22441b5869d108e) (w 0x23ec1ad852b0d3e 0xc7e074862080e3 0x14943ab87cb0dee 0x7d4103861d03a6)) (q (w 0xa4c14483030aba 0x23ec037807500e2 0x1a7c448836b1096 0x6e41ad83c30a56) (w 0x1c44421871880e3 0x1b8438b80e90c42 0x81c0e985250016 0x10541d5855b03ea)))))))) (q (q (q (q (q (q (q (w 0x1bc03a81b900e2 0x14ac34f884b11f6 0x1d2c4a940718786 0x11141ad87710527) (w 0x1dd21d5c00b03be 0x294a302c35b0c0a 0x1dac2ae862101d2 0x105430282890606)) (q (w 0xeac3b887090832 0xd6c448836b00e2 0x1a7c425869d108e 0x1d447d806f0a56) (w 0xf0c0ef800b0786 0x1a1410a883680e3 0x16542fd43038242 0x43401481cf02da))) (q (q (w 0x1b3402381b90d0a 0xa63b0828713ba 0xeae1ce80470f61 0xd6c222802916cd) (w 0x1c4402882f0806 0x1b34058402980ea 0x1c43b080291022 0x1c8c14787d48053)) (q (w 0x1dc38080e90c42 0x211c1b7836b00de 0x1df434f869d1122 0x1ef440280290a56) (w 0xd6c03a80710ec2 0x1c626485448053 0x113a03ac39d0e3d 0x151c2da428f8882)))) (q (q (q (w 0x25942a28a790b6b 0x100c47d806f03a6 0x1552302c1b90a42 0x1f0c36680530b16) (w 0x100c302800b131e 0x23dc37040538052 0x187626085668c0b 0x1dac1b589d91259)) (q (w 0x1a36222835b12a6 0x1a34366c48b1611 0xe3c25a81a50eea 0x15443a3877105ce) (w 0x29740ef84bd0b12 0x14c1e985891242 0x118420183c30052 0x1512014c3c300a6))) (q (q (w 0x2bec39140538b6a 0x103c1e383c90dc2 0x43434c42e78052 0x255c11480528787) (w 0x18d41ea88050a42 0xa420187550786 0x2bba029c1b905ce 0x6e4113895f071e)) (q (w 0xe3c10a88d48453 0xacc34842e784a2 0xe2c10a88370cbe 0x6e417381dd0242) (w 0x14ac34e88470102 0xd6c04080e90c42 0xf4e5a581ce8787 0x77404c838f020e))))) (q (q (q (q (w 0x76c2c246358372 0x47437c8a21097a 0x2c439386f70c6a 0x14ac34e86790126) (w 0xec1e9468d81e6 0xe3c00783d3820e 0x1be238fc1b903ba 0x1bbc38f811d1466)) (q (w 0x1c7e05886210dee 0x1c7c3a5c085001d 0x1a34295869d0cf2 0x100c1ea800b0786) (w 0x12021e1c0530052 0x275425e84818ed2 0x1a3640d811d03b6 0x3a4393835b0c6a))) (q (q (w 0x2c049849b01e6 0xee402983c30c9e 0x77231ac4030052 0x6e404082e70606) (w 0xe3c1e986848607 0x1c9c34681b903ba 0xc0e181835b0936 0x1ab418180850d09)) (q (w 0xf0c005864f0c6a 0xa41dc840300a6 0xc0e207870880a7 0x1ed41c543c380a6) (w 0x3a41ad87470c42 0x1b9c295869d108e 0xa41e1877107aa 0x1fc34d43d380a6)))) (q (q (q (w 0xa41ea86e707a6 0x16406443d380a6 0xdc202cc311016a 0x224442380590526) (w 0x1aa434f869d0bbe 0x33c3a3876706b6 0x3c436580e90dce 0x2d6448874080b3)) (q (w 0x147420c80590a55 0x151c32040598efa 0xad418840c98b16 0x22443188371059a) (w 0x14ac1ad869f0d4e 0x1dac4a980c90dce 0x10e421d839d0672 0x9442fe851d00b2))) (q (q (w 0x162c20c8581046e 0xf4c3be87090a8e 0x14c3b383c30ee2 0x14e01483b90806) (w 0x1a6202cc1df11e9 0x16439c429380fe 0xf5437a875500a6 0x1e2a02cc029078e)) (q (w 0xf1c02c831183be 0x54a02cc0530052 0x1c2a1e1c19b034a 0x93438543d39166) (w 0xf240ef83d30e46 0x14c02c840f0052 0x100c2048310849b 0x164126880500a6)))))) (q (q (q (q (q (w 0x1b9408c874880b3 0x3cc07486e88233 0x1fc30b878e849b 0x1a04212835b0076) (w 0x19c4295869d108e 0x9c2188c24d0232 0x92c45e84790a9e 0xc4437483d38b32)) (q (w 0x100c02981bf0aa2 0x46602c824d0232 0x115c20480c90dd1 0xee4201824d0232) (w 0x77c02c84250052 0xd4421b411980a6 0x3cc21288a50f0a 0x191c33c86fc849b))) (q (q (w 0x10b412682c3139e 0x12f412885fd0a3a 0x151c2c5857d0b02 0xee4201835b0f2e) (w 0x4641ea805300ee 0x77c02c80f30052 0x10243a4424d80a6 0xf4c3cb43118ec2)) (q (w 0x10b4032878e87a7 0x94445285fd0a3a 0x1d0c52e8439097a 0xf4c2a3858b0812) (w 0xee4201835b0622 0x2cc02c8425037e 0xa408c83d500a6 0x14e02981df049a)))) (q (q (q (w 0x166292810f12ad 0x207415984410f4d 0x2c43eb881313c2 0x178c07480810c42) (w 0x211c33c8491074e 0xd6c3bf852b0d3a 0xf1c40387c10ec6 0x14c01483d50e06)) (q (w 0x229c59187c280cb 0xd6c58c881c8233 0x464295869d108e 0xf1c403876301da) (w 0x14c01483d50e06 0xa40ef87988053 0x1e62014c05300ca 0x263c3e140658fc6))) (q (q (w 0x14c014882f0ec6 0x20bc3b1806508c2 0x2732014c0530052 0xa44fa405380de) (w 0xcbc198857c8053 0xcd421040658582 0x187208cca5d12ee 0x1512126c4d10992)) (q (w 0x40c2b184f10306 0x40e29084b3069a 0x15141e184c909d9 0x15842b1830b042e) (w 0xc4629085470966 0x159a198c00d001d 0x69425a813d02d2 0x1fea1e9c5890916))))) (q (q (q (q (w 0xeb2210c7710162 0x1ed444d43ad8a7e 0x115e4c78698885b 0x12461a8848b09dd) (w 0x1bd22a7c24502a5 0x16943d945618c26 0x185e54788048bc7 0x185e30b8b0f0e45)) (q (w 0x18760e7810d0e1d 0x7d410e89f10ac1 0x103420d886d0c3a 0x1bc30b85618052) (w 0xa4206841b10da 0x1584040874a8c2f 0x1c8a2b0c6171446 0x21b42b087170bc6))) (q (q (w 0xa420d840d0016 0x185e20d870a8ac3 0x66c099461d8052 0x15862b0861c8c6b) (w 0xa430ec41b0e11 0x153a2b0c5610c83 0x15844fa454f8492 0x1a5c03681b68ac3)) (q (w 0xa5c545893b088e 0x183429e801506d2 0x24ec14684a8802b 0xd6c1b48015040a) (w 0xc9430686891096 0x18843e540158a7a 0x2a2415f41b78842 0xafa002c00500da)))) (q (q (q (w 0x1ec0008013051e 0x211405881b7000a 0x1658c871a8003 0x14f4423838b0002) (w 0xc420b85f90c4e 0x103420d86050826 0xd6c00a836b07aa 0x104c00588910d3a)) (q (w 0x174429e8325082e 0x14ac34f8031058a 0x1c62000c0290ac2 0x1c42009c28d0162) (w 0x181400987170c42 0xd6c00083711446 0x1034295869f1122 0x600580290836))) (q (q (w 0x430389c90e1d 0x2c014841b0ada 0x4042870e8003 0x64fa80290836) (w 0x211444884410245 0x600086408027 0x27d200ac4f30ae9 0x16b42fb40018002)) (q (w 0x48e0ef878480f7 0x211c20d835b0009 0x6de014852b0d3a 0x1c4445489e90e1d) (w 0xf5430286e1036e 0x816014841b081a 0x14ac34e88470009 0x2d340ef870a800b))))))) (q (q (q (q (q (q (w 0x81439181b71152 0x103420180010772 0x1c420dbc0290836 0x1dc3028621000a) (w 0xd6c0db88fb00de 0xa420d840d0002 0xa420d840d0e2e 0x1e12000c9f50016)) (q (w 0x147417a40058756 0xa649c847f095a 0x17d20dbc0750f09 0x168c59c420581ce) (w 0xa5e3c287d50dde 0x2052162c3450999 0x1a7433c82f588ce 0xda624b84950a56))) (q (q (w 0x20dc31e44478002 0xf542ac86fb03ea 0x15863bb84990926 0x17461c582bb1029) (w 0x140c2b8841b0e39 0x125424c852b0d3a 0x125417a45718002 0xafa17ac001092e)) (q (w 0x1794314811f08d2 0x193c2b08822823f 0x50c03688fb0772 0x103c3ff82f5023e) (w 0x211c33c871d0716 0x1a7c34e884b09fa 0xb9424c835b0a56 0x1d6c24b84950282)))) (q (q (q (w 0x43bb8571104e 0x211c2e8406d8806 0xd6c295806d0d3a 0xc7a036c9f50002) (w 0x3b403d411f8102 0x18841b487ce8283 0x50e37d87ff01d2 0x50c15fc40f0e39)) (q (w 0x1b43ad806f00ee 0x1d43ff406d8002 0x1b41b88287057e 0x14ac34f88910eb6) (w 0x422387cf06b6 0x3a4064400193ea 0x198c270406d87e2 0x50e07380c9917a))) (q (q (w 0x26a452881310145 0x3a43908709073e 0xafe0dc87828263 0x146c4d48a510252) (w 0x154412a87210e12 0x28ca098c7170262 0x1dac172cb191116 0x14da18fc8b505eb)) (q (w 0x1c6a1b4c48d0736 0x3f438c871104ce 0x146c52880b106d2 0x4c21c5c7210e12) (w 0x106c206800100de 0x111e41e877c8263 0x219439144698ef6 0x106c09887170e42))))) (q (q (q (q (w 0x1eea098c001081a 0x48410a8497906e 0x6e441682e703ba 0x1f5c133881c85cf) (w 0x4840ee82511026 0x74c1b480fd042a 0x2c4173851b14a2 0x1a6a24cc0010372)) (q (w 0x1586074839f1646 0x1ed442c888b1631 0x22322b8c2c30eea 0x12f42b845d18736) (w 0x13fc28b857d0ee6 0x17443b5835b117e 0x1796000877b0b22 0x181624185171705))) (q (q (w 0x126624c85e50efd 0x201a303c2510bf9 0x4840ee825114f2 0xb9c28d81d3042a) (w 0xa1c16e46278372 0x18f62468b7e8c53 0x189c320c3030ee1 0x126620180010932)) (q (w 0x7740998165071d 0x76c2ca85808c4f 0xec08681cf0c4e 0x20b439381b90f76) (w 0x193e03782550002 0xafc0948b830f85 0x198e528810d0a36 0x954037864f10ca)))) (q (q (q (w 0x19c620787208c9f 0x163c2fd46899006 0x29444b2810d0f86 0x6e432786890a36) (w 0x1a26201806f0002 0x1a243bf85e50c81 0x1bc20181310932 0x19061ad891e8263)) (q (w 0x1c844c7891f1055 0x1a26000835b0f76 0x13cc2278b4913b9 0x8dc41c85751022) (w 0x238c10a812103ba 0x6e428d81d30162 0x1a360378a5101fa 0xe2e1ad891f0715))) (q (q (w 0xe2c34bc8650d09 0x1bc0008a51021a 0xf541e386f48d53 0x2bfc40246ad9282) (w 0x1aa4356883d0e02 0x212c33386c10d1a 0x1954423865b108a 0x146c0e981f51076)) (q (w 0x4c403781b90d12 0x1bc000838a8d1b 0x4346877b088e 0x2cac067899e8717) (w 0x111c12c806f0f6a 0x1dec098838b0ee2 0x1f0a1c5c0010d1a 0x85409081dd04a2)))))) (q (q (q (q (q (w 0x146c52881d3021a 0x1a360dc800105ce 0xa761a5829d05b5 0xb0417287d310be) (w 0x73c313811d1032 0x6e43dd803b021a 0xd2e058880f084a 0x1d3205ac0b50cdd)) (q (w 0x20b420f841d0696 0x41ad85510cc6 0x16742aa434b80de 0x4343dd86630f86) (w 0x193c1a5885703aa 0x6e412a806f0002 0xf2407082408697 0x15561ad86ff1006))) (q (q (w 0x144e22182830a25 0x294408687c30e4e 0x1a341a585550a36 0x1bc00081b90162) (w 0x15843bd434b84aa 0x36c12045558002 0xf1c1ad87090c9f 0x198e000877b118a)) (q (w 0x199c42387b50719 0x2d243848447045e 0x1dc4000877b0cc6 0x122429b45558aaa) (w 0xe2c1a585548d1b 0xe7c5ac45558262 0x199a354c77b0b22 0x198c2158b49085a)))) (q (q (q (w 0x1aa43b883c901c2 0x1dec3bf85550dce 0xd6c098838b0696 0x87438541318002) (w 0xd2e0dc851b03a6 0xe7c0948a3b057d 0x294428d88651352 0x1c841a58717057f)) (q (w 0xe2e037840d0836 0x184a216c21d092d 0x354390455581e6 0xf542aa88030482) (w 0x2a3c415842d0dfe 0xe2c037835b0f2a 0x196c36085748aab 0x14f40ee883b046e))) (q (q (w 0x87410a87970242 0x198e0dc81d311c6 0x3c1e480d51599 0x2a3c34c870f0d0a) (w 0x294408682bf0d02 0x6e428d81d303ea 0xe2c2aa851b0cc6 0x26c400d438b80de)) (q (w 0x1384034832d0a5e 0x1b2c0d5804d00c2 0x1c244238667164a 0x1a6c41d803b1646) (w 0x1dac2b0877101ce 0x6e30e80e7133e 0x14be07685ab0191 0x79c0bd81610419))))) (q (q (q (q (w 0x20e444f855b0aae 0x6a0f3c53d078e 0x1a6a00dc76500de 0x8361cf80f300fa) (w 0x155612080d50e11 0x187410687710792 0x1dec3b2801b0dce 0x6e037835b0716)) (q (w 0x27dc3dd81210329 0x6e4037882d0f2a 0x8741148798832b 0x2dcc26142298166) (w 0x74c08686810717 0x6e40ca851b14a2 0x164c0a1419580de 0x15522b0c7650efe))) (q (q (w 0x8343b883c90606 0x1dec3b285610dce 0x1bc098801b032a 0x2b7200dc00106b6) (w 0x4c61ad8aff0792 0x65629e820713a1 0x1a24173808b0f75 0x100c513420d8002)) (q (w 0x206433c89cd1442 0x26f408e81db0c8e 0x434415862707aa 0xd6c3dd803b131e) (w 0x2c440780010372 0x4343dd42e78002 0x1c9c17381ce8607 0x418186ff04aa)))) (q (q (q (w 0x155604287ba85cf 0x20b4106800105ce 0x83600d80010d12 0x1a14387891f0f85) (w 0x43409081dd04a2 0x2bec5818a51042a 0xd6c28d81b90102 0x8f45b842e7841a)) (q (w 0xafc387800f0d32 0x8341738a51021a 0x22dc28942bf8036 0x167428745138242) (w 0x14d40988195015a 0x3c17b82eb05e2 0x146c1ad8085012e 0xb9c106801b057e))) (q (q (w 0x1a262d388be857f 0x25940ee838f0f85 0x146c528810d0372 0x146c0e980b10a26) (w 0x144e528810d0372 0x21404a86270f85 0xe3a0e6c1cd0372 0xbec52787c3020e)) (q (w 0x7360dc81dd039a 0x2d241ea89750cbd 0x1aa600786910d0a 0x48428d8545010a) (w 0xafc00d8513039a 0x1aa20e6c20d05ce 0x1f0c142828312f6 0x146c0dc81cd05f6))))))))) (q (q (q (q (q (q (q (q (w 0x6c10682e7057e 0x8362a781dc839b 0x43ca80010859 0x8a420d8662857f) (w 0x146c0dc81d30696 0x8a60e682bf0102 0x48429e89f71059 0x6e40fa84c30ab6)) (q (w 0xafc18181ce857f 0xf544de88e90d6e 0x1bfc2aa8a8f1056 0xafe1ad80010f2a) (w 0x1e2c4488369139d 0x273441d83c90caa 0x2c4289870b0836 0x2464374851b06b6))) (q (q (w 0x153c57742e7857e 0x6e45a189650986 0x6e41c5434b8a36 0x25c2cf86a88717) (w 0xb9c1a5838b05f6 0x73411482bf0a36 0x122409a41cd8036 0x8c4114c16902ca)) (q (w 0x1dec28a81db03d6 0xf1c4e642bf8002 0xd6c18f8771081a 0x1dc42c885d085cf) (w 0x12643bf89cd078e 0x1dd4172876b05ce 0x1dcc15f89c7023a 0x1dec1ad8517118a)))) (q (q (q (w 0x271217dc2550002 0x8c218fc56d04aa 0x95418f834b907a 0x8a41c7431f83d6) (w 0x1dec0ed831f0efe 0x1dea18fc1cd0002 0x95400081cd0696 0x15c43b5434b837a)) (q (w 0x774114834a885b 0xc7c0e680010ef6 0x144e48f87088697 0xd2c09084c10efa) (w 0x1dca1a5c1cd06b6 0x120c24684bd085a 0x8c42c3853306ee 0xd6c0ee81bd0452))) (q (q (w 0x254a114c0010ef6 0xdc4118c60506d2 0xf1c1b4c8910ee2 0x1df441d89cd0caa) (w 0x1dfc11481210982 0xbec18f834b0932 0x7343bd801b06b6 0xb7217dc2550002)) (q (w 0x163c2bf806509b2 0x1dac3bf848d027a 0x9401182e505ce 0x47434d87750032) (w 0x231415f81dd0ee6 0xd6c27f85050a2e 0x189a15fc0010ef6 0x7641c78169012a))))) (q (q (q (q (w 0xbd43b942298452 0x1dd45bf8483091a 0xd2c3bf8229023a 0x6c1ad82fb057e) (w 0x9540e680010ef6 0xafe1ad85128453 0x73415f800108d1 0x16442e88952857f)) (q (w 0xf1c448877106e2 0xd6c41d89cd0caa 0x21c2173c8c50a2e 0x1dc41e3877d0b0e) (w 0xee444883710462 0xd6c41d89cd0caa 0x103c2f287708463 0x1c2417382f58806))) (q (q (w 0x1c2217dc0010ef6 0x43bd823105ea 0x6c15f877f05f6 0x2922114c229039a) (w 0x23143444231932a 0xd6c09881950ee2 0x14e43a088ba857f 0x13cc244858f0eea)) (q (w 0x224447486b70ab6 0x231452983d5137a 0x1b9c15f877f06b6 0x195217ac0010ef6) (w 0x25d458c83c906d2 0x1dfc17dc76b06b6 0x1dd4000877b057e 0x1b9c15f877f0c7a)))) (q (q (q (w 0x8a417a80010ef6 0x79a114c01b039a 0x191c47485030d6e 0x1dc422383c706de) (w 0x2cc2b0852f0c3a 0x13a20f3c76506b6 0x6b4244826d0ae6 0x128c4ac855b03ea)) (q (w 0x23a44ad85030d6e 0xf544de853d0c8e 0x1dea15fc765118a 0xd6c15f80010b9a) (w 0xafe3b280010ef6 0x13fc563840305cd 0xbec3ba42e78496 0x164c1738533091a))) (q (q (w 0x79c37382bf0efe 0x7343bd82290eca 0x2e1a00dc0010036 0x103c32741cd81c6) (w 0x2a12114c72103cf 0x10fa15fc597035a 0x132c27642e786aa 0x15142af819b05eb)) (q (w 0xd6c3ae866e85f7 0xd2e2d08938863f 0xd56256847f08b5 0x178a1b4c96d02a5) (w 0xbb4211442d81e6 0x10dc156832f08d3 0x168403a83ab06a2 0x12641f682ac8933)))))) (q (q (q (q (q (w 0x28141b442ad80ea 0x4f40bf85450dd6 0x33c120417f8272 0x126601d868486d3) (w 0x13660408215039d 0xf2457f88930cdd 0x5fe087817e89e7 0x1802289c11d0271)) (q (w 0xacc49682cd097a 0x6ec08381528a5f 0x144a0ddc1d3039e 0xd6c13382e501fa) (w 0x144e470836a85cb 0x2d6220835b0169 0x2d6a2aac39f0a69 0x3b40644561873e))) (q (q (w 0xbee1a382fa8193 0x144a2b8c483127d 0xa34220852f0946 0x19344b486470cf2) (w 0x127a289c35b0cde 0x1d41d580f306a2 0xd5401d82848a5f 0x5fe087847f02fe)) (q (w 0xa6e257829b08b9 0x15ce20e841f0e99 0x20444ee8b3705c9 0x2c6432c89690566) (w 0x2232172c35b0faa 0x224439f45878742 0xd6c58c82670caa 0x113a2c8c441051a)))) (q (q (q (w 0x211427e83710386 0x164400d41c39122 0xd6c48f8720889f 0x4416800109fb) (w 0x167e000882b0b2a 0x17960748b230d2d 0x11722cfc5a70b3d 0x180624281110546)) (q (w 0x1eec30ec2a30c75 0x8a231ec047090a 0xd0a114c3c706b6 0x8a4415434381c6) (w 0x42cf88030c9f 0x201c48f87168cc7 0x250449b883a8d2f 0x29e40f387250d53))) (q (q (w 0x1a5e1ad8697078e 0x1aa61e3840d0d51 0x6c101858f0d2d 0x2d0234bc6630b3e) (w 0x80c35446ad881e 0xc6c0be88ce8d53 0xeec19980cd0aee 0x1b040ff81f7078a)) (q (w 0x79c06d823d0bbe 0x1c8c32e865b005a 0x10343de835b1076 0x29e1ad80a683ef) (w 0x201400d81f7105d 0x198c2c786970b3e 0x55c424883a83ef 0xc2db873b0382))))) (q (q (q (q (w 0xe1e2807300f2 0x1e2a0e0c5ad0f29 0x444099459f8b52 0x7dc00081c08b6f) (w 0x167c40141c18b4e 0x7060fb80010382 0x20e42cfc1f514c1 0x196c42586c10ab6)) (q (w 0x20ec0d680cf0caa 0xd6c29e840d0482 0x198e41583c70f2a 0x70433185971059) (w 0x198e00081f70f2a 0x5ec17cc2f90951 0x20e43c2828d03f6 0x156c2ab8aad170a))) (q (q (w 0xc94360899f06d6 0x196c06788911096 0x20ec120806f0caa 0x14f41e3835b139a) (w 0x198c3cc801b081a 0x163c0e081f70f2e 0x70633185a90cc6 0x7de00084fd1055)) (q (w 0xc7c192c5530895 0x2114220828d0b22 0x12a61ad8b190caa 0x69423689511435) (w 0x4f408e812103b6 0x203c23f81110272 0x2c6432c867f0952 0x41ad88190566)))) (q (q (q (w 0x43dd803b0036 0xeac13b82c089fb 0x217c3e9863d0916 0x200c41581c109fa) (w 0x1e5400081f7105a 0x127c03a41f78002 0x193a24fc3510756 0xd6c0f344fd8002)) (q (w 0x1e5427e81f68b23 0x211c52241f78002 0x1ec37f8a3d0c8e 0x20b4390841b06b6) (w 0x1ee0798b8f0002 0x192c27ec1430dfd 0xd04441463d8a7a 0x3bc37f86dd127a))) (q (q (w 0x2e3c325c0cf01ce 0x18f44168721081e 0xd6c03d8803078e 0x217c297407b8002) (w 0x13f2297c7d31006 0x1bfa27ec7210c32 0x103c5c780e7109a 0xf1c27e882d0e42)) (q (w 0x1ee000807b0a5e 0x13f61b78893084d 0x6a0c5c18b04e1 0x441581c100f6) (w 0xd3c21f407b83ee 0x109c25e862e83ef 0x14f42068b850aae 0x18f620184788c5f))))))) (q (q (q (q (q (q (w 0x1e3a327c34d09e1 0x1ea331c7850952 0x2c8c32f46978ac2 0x1aa422787fc8dd7) (w 0x144a227c01b0a7a 0x113c403881d078e 0x22e433486ac889f 0x1bf63fe871b078e)) (q (w 0x1d0442283250385 0x113c37e85130882 0x6c101835b051a 0x1ec0e088bf0912) (w 0xc960f387108387 0x217c2c383c706b6 0x122429c80010386 0x265a0e1c1c100f6))) (q (q (w 0x1f2c40487190566 0x70c3fd83c70b0e 0x70403d802f06b6 0x113e254801a8387) (w 0x70c3c685870cc5 0x1ec01786970036 0x122417241c38382 0x1ec01785871036)) (q (w 0x1ff20e1c1c30382 0x18f43eb42e58ac2 0x1bc1ea89d3139a 0x22f405186ef03ea) (w 0x3cc32f803b1646 0x223429a87c909fe 0xb92289c35b10be 0x6c00085130952)))) (q (q (q (w 0xb9603d81c30382 0x2074254c09b171d 0x12240d6862f0a72 0x39c10882728a27) (w 0x70c0e085128c5f 0x19a4323850300f6 0x19bc47486b71122 0x113c1ad82e5078e)) (q (w 0x144e2c387cc889f 0x1bbc31ec0e70bed 0x12a43eb46638c32 0x14e42c387110cc6) (w 0x113c00d82e50912 0xb9603d81c10386 0x113e01785610ff5 0x224451e81430ded))) (q (q (w 0x202420788310caa 0xbc2c387cb0e32 0x70400d844f06b6 0xb96172807b0386) (w 0xacc4c081430e01 0x20142c387d51036 0x70c0e0801b0ac2 0x1d02227c2e500f6)) (q (w 0x277440d844110a2 0xd6c3028b071022 0x22fa254c5870faa 0x50c38083c9016a) (w 0x20142c387d51036 0x39c39940b58952 0xbc05a88108953 0x70c172844f105e))))) (q (q (q (q (w 0x1ee03d81c10036 0x2d615d82b90289 0x1ea0a2c5891059 0x5f454a41c18b42) (w 0x1b040668577063a 0xbf432e865b0bbe 0xd6c19981e71076 0x8f406d8407081a)) (q (w 0x1c840bec02d03fe 0x200c0ffc7b90387 0x7060e080010036 0x7043ca85a300f5) (w 0xa1c43c41c18002 0x2b0c31442b9855e 0xaee1dc83e506d6 0x403d81c10289))) (q (q (w 0x70658c8818828b 0x2062172c5a30f29 0x10e442f81c704ce 0x1dc37f83f101d2) (w 0x100c0a2807b0036 0x702133c0011006 0xa341b88647108e 0x29320e0c35b0fa6)) (q (w 0x106c09c882d03b6 0x1eec390890b004e 0x11c245835100ea 0x51403d84030382) (w 0x70613380011006 0x99e1ef83ed0e99 0x7060e080010ce1 0xea40a581c708a1)))) (q (q (q (w 0x1c8411e80d70196 0xac42d885cb0066 0x19bc16682d3056a 0x177c448884512d2) (w 0x20ec32e86550cb2 0x1ee42a8835b105a 0xce403c80730382 0x10e442f828d0876)) (q (w 0x1bfc074807b07e2 0x514401801b00ee 0x1bfc03d806d0002 0x4401801b00ee) (w 0xd6c00a88508067 0x20ec32d86c10caa 0x1f4c390823d051a 0x3a4037882d0c42))) (q (q (w 0x200c00d80770dfe 0x1543dd40158002 0x10743a680e907e2 0x1bfc0198015083e) (w 0x1ec00d806f00ee 0x5600088030382 0xa1c14680750fa5 0x20ec32a889106e2)) (q (w 0x54000803386b6 0x5600081c11006 0xd6c146826306e1 0x32e59c86fe80db) (w 0xa34297414b80ee 0x1954448814b06e2 0xd6c00a87951076 0x7040a2807b0036)))))) (q (q (q (q (q (w 0x7fc00d40158002 0x52e000882d0002 0x206425e80b510b1 0x71e3dc83d306ee) (w 0x71c1c783a50231 0x19fc00982bb07a6 0x20ec32a86591122 0x1cc0a2807b06b6)) (q (w 0x6c03b86ff00f2 0x19400088190916 0x2ac01d83a300e7 0x10940a283670f76) (w 0x1bfc0a5807b0a8e 0x1e6000801b00ee 0xc169802b0599 0xd6c146866f0682))) (q (q (w 0xc03987d28007 0x195432c889112d2 0x10940a287b91076 0x1b740a5807b0a8e) (w 0x6c03b86ff01ca 0xe03c80990002 0x1941bb824d05b9 0x11c2a3848b07a6)) (q (w 0x1b41b887d3050e 0x273432a83b91122 0x514000835b1076 0xe001807b0296) (w 0x24f41e480e11291 0x41ad80030dfe 0x24f406540038036 0xd6c41d86551122)))) (q (q (q (w 0x1ec00d80030f2a 0x540e08001028a 0x12e431388aa8007 0x29741c781d903b6) (w 0xec088841b105a 0x100c28e87bb0e42 0x1ec0018145101e 0x141c1aa40158002)) (q (w 0xfc4015c51d0696 0x440180770dfe 0x27341dc802a80db 0x200c3dd811100da) (w 0x203c00d80150002 0x1b6000807b0006 0x2322039c0b9016d 0x36c01681f51636))) (q (q (w 0x1ec00d835b0e42 0x1b4001880f028a 0x16da03cc001002a 0x4843dd81830076) (w 0x2ae11684c106ee 0x12e41f2838f0231 0x147405588ab0aca 0x1e8c37f40ab8a8e)) (q (w 0x1e441687210156 0x51403d801b06b6 0x10940008003101e 0x2d8a00ac01500da) (w 0x1e610c84c10786 0x1e42d983c316c1 0x56a03cc47f095a 0x10a419c847f035a))))) (q (q (q (q (w 0x1c84448840f0cd2 0x1bfc067893d0792 0x1e541ad814304ba 0xc407806d002a) (w 0x514000807b0036 0x12d42a7826c8007 0x17b437f4015835a 0xc2cd807a80db)) (q (w 0xc41e807a8157 0x2de1cf843c80f7 0x150205cc0770e05 0x9cc13884ef031a) (w 0x2b7c21380cf0672 0x51641e800a8197 0x29720a5c4d70b8d 0x56e2a3857f066a))) (q (q (w 0x60e0ee85c50dd9 0x1d320e0c4b50939 0xf2437f41c7875e 0x75a0ecc64b01ce) (w 0x1d7a0ebc0e70102 0x45c22f41ff8006 0x116208bc51d08b2 0x4ea10cc45b1542)) (q (w 0x141c10c424d8bfe 0x866256851d13fe 0x3cc37c87a30ff9 0x1c6c20d825d0286) (w 0x1e8a131c35b0eb2 0x1c6c3fe82b5881e 0x12a43bc86f901e6 0xd6c131881d0eb2)))) (q (q (q (w 0xd6c206824084c7 0x9ee037827a8577 0x1c6c1e480d50575 0x1be43ac842d0ffa) (w 0x75e131877503ae 0x1d6440e86250ee9 0x75e2d1826303ae 0x213a0ffc81f03fd)) (q (w 0x22443348429002a 0x1c84207835b127a 0x1bfc1e48273019e 0x153a131c1ad1222) (w 0x9b4131877b120e 0x1f4c023852f035a 0x5140ff846f0ebe 0x8643ab42638b46))) (q (q (w 0x86610c871885a7 0x23240bb830b09e1 0x1dca0bbc51d095a 0xf243d18adf04f6) (w 0x106c0bb86f70ff6 0x9cc06780f30432 0xd6c1b381ad1222 0x866000846f0aa2)) (q (w 0x3cc0bb824b1025 0x6b4488827304da 0x11bc169821906ce 0x423885a30002) (w 0x7fa0bbc1d704c6 0x48412641ff828a 0x11bc3af80470433 0x15043e9821303fe)))))))) (q (q (q (q (q (q (w 0x13a20ffc14502ee 0x12b4131c24d0312 0x1bdc2ff80470a82 0x84c2a886e5052e) (w 0x224c065427b844a 0xd6c20683c9127a 0x32e03b800108de 0x1d3c3ab81750ea9)) (q (w 0x13a425687fa82eb 0x11c12681890922 0xa5c3e887c8852f 0x11bc2ee80cb02ea) (w 0x9ec10985410002 0x4238846f02ee 0x1d8a065c1d703fe 0x1220bac75711ae))) (q (q (w 0x1f3c38880bd0096 0x1040238ad10da2 0x176442388330432 0xf2449e86510c8e) (w 0x1dc000846f06b6 0x1ea43eb404982e6 0x5d402482970f92 0x4238846f0bba)) (q (w 0x89410981f50a82 0x5dc01880cb04f6 0x7fc000847108de 0x17fc131404983ae) (w 0x1d1c42a80470a82 0x84c2a880490ed6 0x11c42378177043e 0x168c0eb81ff0002)))) (q (q (q (w 0x1c8420781d88093 0x12e1ad80f31006 0x12402588bd0ebd 0x5fc40740bd828a) (w 0x1dec3af801b08e6 0x1240eb80bd11a2 0x23fa05ec145103e 0x11cc138880f031a)) (q (w 0x1d7c00185ff08de 0x87c2a0877b0096 0x1240eb80bd0426 0x12e2d18145103e) (w 0x12c05ec4750001 0x7ca024c1d70092 0x11cc40c404b876a 0x5ce2d985dc8197))) (q (q (w 0x1e3a0bac0cb101d 0x11d43c7417788e2 0x12b4300868083af 0x1d243c784710f1a) (w 0x1e5400081d70f0a 0x1e32024c049028a 0x12d40a9417782ee 0x76601e87ba83af)) (q (w 0x130411684c906ed 0x131c0e3858083e7 0x12d42598377071e 0x16242a388ab0aca) (w 0x7fe2678376838f 0x84e17781b304cd 0x25aa0ffc4b503fd 0x6e45b6421980fe))))) (q (q (q (q (w 0x8b623e829a844b 0xd520d9c58b0365 0xd7c57242638a3a 0xa5e2cb8b8e84f7) (w 0x127a14dc5890621 0x16240f942d3873a 0x7fe26d81fe83e7 0x16d2177c0db0665)) (q (w 0x9e405a42fd828e 0x562d18014816b 0x17213cc5a105f5 0xe74156405d81a2) (w 0x74c2888734855b 0x8ac047852107ee 0xbee2ce89c0811f 0x5fa188c4731259))) (q (q (w 0x3bc0da417f8a3a 0x1ff409886f8836b 0xcce243898a863b 0x15942b3854b03ad) (w 0x1ee239807a83af 0x15ac2c4807907f1 0x207c3dc817c80f3 0x1243bd8803105a)) (q (w 0x1d20bec1450e42 0xae61ad83ab0572 0x106c005803302f9 0xce0a28721105a) (w 0xdc41dc82870051 0x20c432a889106de 0x168415c87d31032 0x203c005841b06b6)))) (q (q (q (w 0x514390882d0066 0x131c1fc403382fa 0x5f62c4890d07a6 0x17ec0a9804b0231) (w 0x141450f817d071e 0x16242a381f3038e 0x103c023806d0097 0x2c0a287211006)) (q (w 0x32c3e9406d8066 0x207c001806d0233 0x20c20bec00b028a 0x20641dc87d31396) (w 0xcc1ad856b00da 0x200c207817d101e 0xeaa036c1450e42 0x4640d9817d8582))) (q (q (w 0x1b42c58213101e 0x207c00580030066 0x4c437f4033828a 0x514416803315f6) (w 0x1b60a288030092 0x1d7a08cc1450ebd 0x20b4390841b0572 0xa0d9c06d028a)) (q (w 0x1d7c0a2881f0196 0x6ce0a281b30fa6 0x164015827904cd 0x6cc4078119021e) (w 0x1b603681450066 0xdda08cc22b092d 0x162429081c700e2 0x1b40198071956a)))))) (q (q (q (q (w 0x1b6c4044033828a 0x227421582b30cd2 0xebc2c1406d86b6 0x40c27483fd0302) (w 0x1c1449c84ad08fa 0x151c4ff85450992 0x1dc3b541038b12 0x11cc3ba41b38dde)) (q (w 0x107c20e861a838f 0x3841e4806c8427 0x1bdc239801a80db 0x103403686fb0df2) (w 0x2c023804a80db 0x51401980770dfe 0x70e0e1882c8097 0x207c02487b90096))) (q (q (w 0x5143bd87d31006 0xf0c090813a8097 0x148446c82170a8a 0xcc03780470457) (w 0x207c005800308de 0x12e02581450fa6 0x70a133c5450375 0x70e40187b9103e)) (q (w 0x1240e1807902e9 0xc01980770dfe 0x514025881f0016 0x46427986fe80f3) (w 0x1241ad817f101e 0x1dec02588030016 0x20b2025c14500f2 0x1e43bd804b00e2)))) (q (q (w 0x9c3dd404b828a 0x11cc40780290056 0x18843e983f11032 0x207c00185a101d2) (w 0x2c02580770dfe 0x1dec0a2803300de 0xc0c497404b828a 0xcc037804b0a42)) (q (w 0x139a019c1450016 0x27fc1a885450992 0x12b42a385890206 0x204c238881c8097) (w 0x1dcc238877480e3 0x81c1df00f3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,9150346227178059522133),(2,8301926651459975839808),(3,1153027620096835729),(4,1121530463204942017),(5,168),(6,119860593524869),(7,10470064156),(9,126034354081518715711144013),(10,1139541010806177961),(11,1148554810553467073),(13,6235476935654773530676),(20,9445872502353862099113),(21,9335083949321524420772),(22,4685909879624235917343),(23,140754200338601),(24,67),(25,139096274690133),(28,62871559003799854209179781),(36,139094060081216),(37,77078356097894928780697781),(41,671088027699437653),(42,66498963782546637051822213),(43,1148557006153957565),(44,125906699329705),(46,47522051017484428944849675546907615249),(49,1711437685778645052),(50,140754603163847),(53,136903760986196),(54,37886425993368798740931768749658742836),(56,1144039658134380649),(57,86441664509200697687007261),(58,123708548612265),(60,1026919679208005684),(61,51081027052388001851809865),(62,972870438983204997),(71,139102516584605),(82,47522051017481406482645614444041871364),(83,31133566520768538924982345),(84,140750441848992),(85,9482387620504831451221),(86,1008926177124515936),(87,102265387180181),(88,125906229469332),(90,262474421489161483201370275844),(91,9445854485756463677600),(92,9371648620261259255829),(93,9445881489759290065056),(94,544992185599828041),(95,990910679573102740),(97,140204444549336),(100,1153045212618367133),(101,1116958685332807753),(122,9445877009802585309358),(123,3800421139085892550676),(124,125359158239381),(125,1148557009912430780),(127,9298059812248247607377),(129,1026919679208005697),(130,881501563393400308432514744324),(137,36573843403009611350540319),(138,37782916796576829731733536),(139,626467786025566774630070681732),(143,1013420429225042077),(145,900825486711128117),(149,1860043276791988297),(150,21104030009139818081447655068085469228),(151,41875732791398606323322789417916661956),(152,38386973832974677137661972),(159,12147925076),(160,15101075613),(161,140750441750685),(162,2072825),(165,140203370487985),(166,864795044384989340),(167,14020088513049668321325),(168,7969898772232433369169),(169,12483674284),(171,99135754568063921825587268),(172,12987070831177568362525),(173,1153061709319626942),(174,13134550210374361653293),(175,54708505568571484302647369),(185,9445872502352050094257),(186,1117018059967373385),(187,1026926276277772352),(190,123708884197545),(191,139103590326441),(193,9445602264933595496616),(197,9445602257236141539471),(202,38388006841633956350369812),(217,7379508363184359145493),(218,7121280977100065587333),(219,8301917644260721098816),(221,9002857884217687482516),(224,1148557009106772159),(227,810705664065740852),(230,12986944727637813633041),(231,103366241058964),(235,9445872510600199241902),(236,136352931848312),(242,9445777926760882086064),(243,3579082729299630366751),(244,1148555359906676908),(246,227055460081746),(247,77380587570808037050065044),(249,140204712632477),(251,9445746396616225038496),(252,4686017986908497043529),(255,140204713025769),(258,16980123805),(262,106114818867366),(264,106115557081245),(265,9408852910117267865652),(266,103915996954781),(268,8117414157133615865989),(272,9445881489758954455197),(274,15369412741),(276,74958013042610723657261121),(277,9335097435927727997064),(278,125907840344228),(279,106390084249006641368277023),(280,38388006850641155940950047),(281,107598235323379625314820132),(285,14905541226988472623148),(288,3579091739247999860768),(291,1153061705292841120),(294,8560158547195238596744),(297,12618144960200965808201),(300,38388006895679902000398401),(302,1153060605781156000),(305,1139536614974103716),(307,9335151479123592159380),(314,1081411),(315,9408974512256620175567),(316,76472860120867794385805481),(317,188022595969055),(318,981901280825409620),(319,1613956),(320,1630340),(321,1728644),(322,1859716),(325,20605184100368234344513846969725632540),(327,13134550211474074664996),(328,120960574890117),(329,123155839623264),(330,959366238378991749),(331,140200685936800),(333,1148557006959190185),(334,68010047270111171421732997),(340,954875284611965060),(341,1026932878649892996),(342,628950012927792529033491980420),(346,29319661241974634808860701),(347,1540300897388216351),(349,4685909894469455093792),(350,107598235323386772274618404),(351,9408839382824771821737),(352,1687751),(354,1144045711019024558),(359,8560262142083443753129),(360,9335065929974743187652),(361,1153045213155238048),(370,1157564209099112512),(371,9445746396616224669841),(373,1679492),(375,4685909891720206098463),(376,1695876),(378,9445795929614452129967),(379,1794180),(380,32947139744644019507281964),(381,139104932864213),(382,1148557008100016303),(386,1139534413736353968),(387,12986944723789992796192),(391,1031448024021803144),(392,13208364209366677250121),(398,554644290392747743411299688468),(399,3800484193329906098249),(401,886471457437845056170932953120),(402,60449870063460758365732929),(408,981897982155915292),(409,17181909193),(411,1720444882952609823),(417,831925025839625061987854589985),(434,1031448023216472260),(436,5940288492581551792210),(438,1967626492090101650069814245589012),(441,1720444882952626235),(442,12544240884268099248148),(443,1153061709319880876),(444,1148541614803321039),(446,9445881522748330311893),(450,12544348973408069525524),(453,106115557138601),(455,17114325164),(456,1153058409375604949),(458,1013427027099844741),(467,119688268305299409180672066),(469,123708548628649),(470,126035128804232467466305562),(475,9408852908469007302810),(481,12483698857),(486,13208413748962578186278),(488,8117378109642684268596),(492,141304223498304),(493,972894628238917765),(516,140204712902849),(528,8264902534729476866100),(537,1540287703718486089),(538,136904768757953),(545,1868003),(547,1121495274604167220),(548,9445746396616225054880),(550,140204713124072),(553,4949484888639168088682494141178004),(554,14020088505352482988085),(555,1139533863175135328),(558,1062977070777794724),(560,1144013269855313985),(561,9445872496856035664072),(563,108202919607636519910301769),(564,139652943691981),(565,8154005873315648503840),(572,1153061709118423233),(573,1153045214430568608),(576,4464607518978239930406),(584,9445804946159153053865),(588,138549807620220),(589,1134988478280138804),(590,140200686117036),(592,77380550686333686760472748),(596,1153061705292783773),(597,1639378441399271468),(605,1135037413527748780),(609,106115557138606),(610,1765480330611507246),(614,139654017433774),(617,1148557009576534206),(620,99517480599709),(624,1153027619291398301),(625,1860043277261791305),(626,140750441906336),(638,29319919527918515348176916),(640,1022438075987951764),(641,3383679),(647,1135026966690889852),(649,1153058405146738760),(664,38388006945224996063715360),(672,139101174472878),(673,1720444883154198590),(674,139100905971886),(679,12953575596),(682,140754200461537),(688,16711950505),(691,1153060608667254972),(692,14295670948),(693,140204712960220),(696,1153058409173917865),(697,9408956494009484279928),(700,13245334269153726152766),(712,3579082729299831693343),(719,869291495843684413),(727,9445881489759759761553),(732,38386973855493776128655380),(733,59155595265130047685563758155202838564),(734,140204712902837),(735,1148524020603625632),(736,15385147558010427047996),(737,11400650838089163833364),(740,117110136520868),(742,136905573802153),(743,12752216230),(744,1153058408905646249),(745,140202632290476),(746,8412697195593711812805),(747,124826276812127629019258942),(749,959366238379032733),(750,12953534641),(751,3547423),(752,3252517),(753,9335065917328211648672),(754,9187491977382113550460),(755,140200686035104),(756,1769972931565568044),(757,1148557006153965749),(759,14352044320389790793794),(760,14905446628856040955950),(761,1842030525603495980),(762,16980123808),(763,140750441676957),(764,14499618272979467206722),(766,77380587633871626241040558),(767,106115355779241),(768,1062975419631083653),(769,128150748948012475185659933),(771,77380661434362020107092159),(773,3252537),(774,14942340130748496445506),(775,106113677393948),(777,123708011618464),(779,864760953819553856),(780,4686035998005518393373),(781,981897982156111924),(782,8560320693276645589125),(783,1712327),(785,23958855784),(787,77075994671426125643939976),(791,1153027619291512989),(792,3514697),(793,1144020419029745692),(794,788222854663798920),(795,14610298737421724516418),(796,3318097),(797,1044953874296242312),(798,17181450397),(799,9445881514499107176614),(800,4686035992510108016671),(801,2040041),(802,15301902436),(804,9335178535360133865692),(807,9445795942808457650352),(809,16711983297),(811,17114800357),(813,3514711),(815,13422854216),(816,119860593524838),(818,14228160596),(822,3514721),(823,12544240884268099321929),(824,1116958684795887703),(826,1126034062429536443),(827,3481957),(828,3383655),(830,3449191),(831,3481959),(832,12885983296),(834,16912515196),(835,9445881511201511907504),(836,136905574064297),(837,16711123028),(838,136905573990569),(839,1081430),(840,1081446),(841,1837529677708247086),(842,38387896215219308503482400),(844,15033466976),(845,12080676916),(848,4612231011163079073852),(849,140754602934444),(850,3088743),(852,38388006895679902000357429),(853,9664757776),(854,12986944727638753157151),(856,141303955308668),(857,348491185511900002340614545331755707514912),(858,4686036011203080978492),(860,1860056471401324606),(861,544992186069606473),(870,9445795938959898312873),(871,7707882691215480920226931841933372),(881,125909182521477),(885,7969894252687471648840),(886,104465551442088),(902,125907236135081),(903,1081374),(916,1878069770868924493),(917,990910679572979844),(918,633902378470284644474674446456),(919,9445881489759290073248),(920,869298644079419559),(923,633895426261130433643538620576),(926,1031443076219478185),(930,125908377215145),(934,1117012568181407864),(948,24093073512),(969,574468258824028433212132106404),(974,31133234447846165530976285),(976,37782732284096247601995805),(978,77380587633871627382128813),(981,38388006954232195318456352),(982,959370086871089300),(983,79171347292193),(986,900818887359651892),(987,119998505593084561551015940),(989,16644079736),(991,9371972920119111884869),(993,17046732926),(1048,12618036868861838114889),(1052,1720444885033271358),(1053,188022797295701),(1054,16980582569),(1056,1720444882952806462),(1057,54708505568571483967103049),(1058,3416421),(1059,3383639),(1061,3416445),(1062,3468402264857574285341),(1065,38388006873161902319960095),(1069,136903760969800),(1070,119305065365576),(1071,119305065463880),(1072,977380080823631924),(1073,25703686248),(1076,1157494381789249600),(1077,274854729019115366590001463342),(1079,29319919505393919335858193),(1081,3579091739247999885392),(1082,3137889),(1083,1044953874295750788),(1085,3468379745758919294996),(1088,119303454752840),(1090,1855536379099480096),(1092,1540285504695230534),(1094,1153058408301666473),(1096,3416405),(1098,977386677893398592),(1099,73753182891143743537709225),(1100,12654903335411828523040),(1102,29319919527919614859722784),(1103,1720444885033402462),(1104,9335065929974743072916),(1105,14094852773213029253207),(1106,977386678698704960),(1108,119303454654494),(1110,990910679573217461),(1112,8412724170455587283040),(1113,106113676853276),(1116,15385147560759206117436),(1117,977380083239551028),(1118,1153027620096778400),(1119,140754200461481),(1121,900801844728102964),(1122,136905640345652),(1123,1121530462131003561),(1125,139104663568468),(1126,139104663273524),(1129,1153027620231151785),(1132,134153036538004),(1133,574473094970082794893887996036),(1135,119305065381960),(1137,139100368904340),(1139,9445602264932722991264),(1140,3514709),(1142,810736450055700532),(1143,954851638131720256),(1144,88517129191488),(1145,1044941227764777096),(1146,88521222914112),(1148,3449209),(1150,2941285),(1154,22885113960),(1156,1153027620230996128),(1159,905329639316308104),(1160,1153060605781213341),(1161,972894631594852533),(1162,14020097521897922011165),(1165,972865490979455109),(1167,4686035992509906690079),(1168,1153061709319880926),(1169,37783433282889047305846804),(1171,1878069772278267964),(1172,1589839396126556220),(1173,37783433305410893599178784),(1178,37480722203628425615786021),(1180,1153060609606852828),(1181,1711437685778645084),(1182,12544222866021097578525),(1185,513186355233304162831088211282757472034886),(1189,37783433305411993916112928),(1190,1153052362061512877),(1192,140204578291884),(1194,14020088513049064480837),(1195,134153036538020),(1200,1026940575633997924),(1201,1098981675319574661),(1202,1098977826827509908),(1204,3481929),(1209,13208620915095327490118),(1210,3800443658184346378260),(1211,1153061709319880894),(1212,12618144956902162473030),(1213,9408979022453182972082),(1214,3579091736498750930976),(1215,27649843304),(1217,16711950517),(1218,16712007893),(1222,1153060607593193645),(1223,139100369002629),(1224,37783433305411991298629661),(1225,12986944728738600427593),(1227,29319845718422572300247071),(1229,53199193175658590463164552),(1230,9445746397716005167305),(1231,1121506819476553876),(1232,7084252354570109820981),(1233,15200585535083281694788),(1234,136904768684213),(1237,309517654545131344502293340220),(1238,188031454339154),(1239,14093884496542821785631),(1240,13825794191),(1241,15237506058024617959494),(1242,12544348967910376710164),(1243,140754200232117),(1245,1098977826223325317),(1247,226507516321865),(1249,37783396443450693290033181),(1251,16443228326),(1252,1139510222869659781),(1257,38388006841633956014825492),(1259,9003038032051945513128),(1261,314470321470415540720478142508),(1262,9298185943824139460677),(1263,9002983985007522218117),(1267,104465551466664),(1268,972888031169323141),(1269,188022797328471),(1270,206716307038281),(1271,109959283810405),(1273,544992735825420370),(1275,140200686010534),(1276,4686036011203080994878),(1278,131404391661736),(1279,1153060609606852796),(1280,38388007003775639040278559),(1283,188022998655063),(1284,136905574097112),(1286,14093884498192089202719),(1287,954832946366963796),(1288,108202919607636519171989542),(1290,38388006873161902521286687),(1291,14020088513048594579485),(1298,15385147574503101579341),(1300,38388006850642804872568861),(1301,314474552120375782775898505247),(1302,972877036052947077),(1303,8154005873315648618528),(1304,1013427027099943048),(1305,13208332683068834390054),(1306,117110136447109),(1308,9445881514498905718956),(1311,1135011022027219100),(1312,8412670170691841892436),(1315,73752444949314401467441285),(1316,14093884498192089227295),(1317,109962438058089),(1320,136901345706132),(1321,810733703222796349),(1322,37783396443450691880722449),(1323,990910679572709508),(1324,6493974569610130817105),(1325,1032498818955718821412696924228),(1330,1153061709117513823),(1331,38388006895683750760792096),(1333,314466089898014508338383159316),(1334,9445872510600199241915),(1335,1008923427472842921),(1336,981897982156210240),(1337,62870636594536924620849285),(1340,17046446175),(1341,1711436584052031547),(1343,9408979022453853921468),(1350,1026887242541203529),(1351,139101174407316),(1352,13134568226422474448964),(1353,1153061705292939440),(1356,134702322122836),(1358,8560194582591139094664),(1359,16711852201),(1360,1613989),(1361,9371490981630723153993),(1362,1135024216233648252),(1363,8227819882754733834302),(1364,1783486482179801134),(1365,1603340298196131908),(1366,14020088513049064284205),(1367,9445881522748866920621),(1368,194070111248454),(1370,140204712566957),(1371,119860593524822),(1372,1153027620096835759),(1376,1153027620096835647),(1378,4624944023344024137056536238825510),(1381,38388006895683750760775712),(1382,38388006895682649101434911),(1384,85771571437601),(1387,14094852773213029195807),(1388,117110136283164),(1389,1153027620096704657),(1392,959377232891216020),(1393,1153061709319676109),(1395,107599010100150317097787465),(1396,17181909205),(1397,13208337187768711651407),(1400,1711498158918041660),(1401,42373645531031202444530924789579612198),(1402,23690420328),(1403,4464580493531580956704),(1404,3088737),(1405,16980025501),(1406,136904768684225),(1408,12618126945802657652809),(1410,2576128491667288936085707345477676),(1412,9445795942809799827632),(1413,1827015),(1417,16980582616),(1418,3579091739248268337184),(1419,1585320401457225760),(1420,1540287703248683081),(1422,563003285842878496),(1424,9003002018649834406021),(1425,972870438983278725),(1426,12986944728737324982289),(1428,139102516682933),(1429,4612122919274128515104),(1430,3579082729299630088221),(1431,1013430876733325493),(1432,8117540287063193264261),(1434,1153061707440578750),(1437,126035018141776923609833493),(1438,8449581680390569533588),(1441,1121499673456427156),(1442,3800484194429417627686),(1443,37783433305411992103944221),(1444,136905573867689),(1446,9335065933273747882177),(1447,9445795942808658911401),(1448,206716307038309),(1452,140754200232105),(1456,1153051262549876912),(1461,206716307021897),(1463,8560302678878136598664),(1465,106114818891945),(1467,1013406682913554568),(1469,103366241058949),(1470,1153061705090981983),(1472,140204444647593),(1474,14093884498193632993367),(1476,1031430430090764457),(1480,227055460081734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721147 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12208cc8b10ff9 0x20e1c03303be 0xae601980490206 0x11d43b586010d35) (w 0xcc00081c30eea 0x70e00582b9095a 0x198215cc465070d 0xa6c1bb83350766)) (q (w 0xc0e55a85890b7a 0xddc19a83b312c1 0xc0c23885bd0536 0x1c44bd8589156a) (w 0xa6e29081b90886 0x2133c52104cd 0x70c00580330536 0xc7423886f68537))) (q (q (w 0x464024813115f6 0x197a181c0330002 0x238c115806d008e 0x11bc181806f1392) (w 0x70c0df800b0092 0xcc00081190536 0x1260e1800b02fe 0x14842a28a6d02a5)) (q (w 0xab423b865e80db 0x2a343e542ad8c8a 0x263c156430393de 0x41b3829b0ada) (w 0x1240e1800b0066 0x9e400682848537 0xf7c1f6850713fe 0xa6c087802b04c6)))) (q (q (q (w 0x2c0e180490b42 0x126125815a8057 0xdf20e1c023017d 0x98e28f85470f4a) (w 0x236026808d0189 0x3161f083f30e99 0x13c20c0c18102a5 0x1e1a13cc1ad002a)) (q (w 0xba4234429b83be 0xc76153827e855b 0x342ea82830705 0x1edc1908aa8866b) (w 0x21021a5c38d1146 0xd2c451838902f6 0x27aa1a5c8470a06 0x185c3cc43558826))) (q (q (w 0x1a621afc403169a 0x9fc1684371810e 0x118c1a7800d0506 0xfa423d843f0892) (w 0x1a4a1bec5a10726 0xaac16843a58be6 0xea612584d285a3 0x15042af826505e9)) (q (w 0x29fc0e0826c85eb 0xea628f83a88383 0x9fa1d9c047121d 0x7721dac37b1642) (w 0xd1413c43d38a22 0xd043e642798916 0x26c12e43458db2 0xd6427c85ba87bf))))) (q (q (q (q (w 0x74608381d087cb 0x15e111849d00ad 0xca425a816509d9 0x77408e8b4487db) (w 0xa618e802887e3 0x24821fcc0f306f9 0xfb6263837707da 0x110422581ed0ce5)) (q (w 0x128c14387fd0232 0xdfc0f780bf06b2 0x106c28f87fb07be 0x7b638b83a9100e) (w 0x7b20ebc54103ad 0xbd20f6c80306e2 0x153c469818f065a 0x51c0d6825d0242))) (q (q (w 0xfcc1f080ad0996 0xa1c04d8380831f 0x138c31582b3059a 0x12f42bc831085eb) (w 0x106c17a833909da 0x14ec13c87c90126 0x542b187fd0a12 0x201c46982370e2e)) (q (w 0x6b4139851f0382 0x4643fd818f0a82 0x2b61f983e1015a 0x115c3c581df0ee1) (w 0x7bc2598334831f 0x24c0e0c4630a3e 0xfa41c9837d03df 0x2240e0417d82fa)))) (q (q (q (w 0xa020e0c3e90726 0x1e6217ac3ab0522 0xfa41c9837908c2 0x144414a82aa866b) (w 0xe4c59780891142 0xba419a829587d2 0x267419783aa8557 0xed2155c3e90556)) (q (w 0x147c0a685650a12 0x147c59082d0829b 0x17f41f842d187d2 0x53416885090a22) (w 0xdf4074835f0f1e 0x15b41f4851f0726 0xaac174878d0f0a 0xb465be89b2829b))) (q (q (w 0x1b2197c3f90f1d 0x6bc09d406d931a 0xd7e0cf8540866b 0x17d2169c0f305a5) (w 0x3bc138437f81de 0xff61ac838887c3 0xdee14f839706f5 0xe0a203c3971679)) (q (w 0xefc215442d8112 0x33c12e443b880a 0x112e35d878e8893 0x1a02115c0890455) (w 0x113e3c28ae1010e 0x11463c282910d01 0x112222bc5a3169d 0x138c34e44498b46)))))) (q (q (q (q (q (w 0x1442a7826a88b7 0x11c24282e280a3 0xd12171c29f072e 0x112c161837f09c6) (w 0x19b4217852b0d3a 0x1dd2230c52b0d4e 0xf941c4446389c6 0x3f404484331012)) (q (w 0x118c0dc85c90c46 0x11840ef851f108e 0x2bd44bf842b0772 0x1186224844a87cb) (w 0x1c22231c3e50016 0x3840ef86e1011e 0xf9423180db011f 0xce4235802887cb))) (q (q (w 0x12b423f85a308ae 0x112e1f2800b0896 0xf4411e85d712fd 0x5fc3ba8af70772) (w 0x112c0ef84450aa2 0x1c221e8c3e50016 0xf4422581df02fe 0x11821e8c3e50016)) (q (w 0xf9600583d101b6 0xf4400584490e15 0xf441f2808f07ca 0xf7c1fe83b4811f) (w 0x10ac1dc851f0b46 0x19b421583b908a2 0x14ac34e86a7108e 0x197a1dac00b011e)))) (q (q (q (w 0xed40ef876b146a 0x1a6a1e8c00b011e 0x27ca1efc29103be 0xe5c1ef88ad06b2) (w 0xed651783b507a2 0x20c00780d50e1d 0xf460678ae1010e 0x113a1efc0db0e21)) (q (w 0x33c1e883df0892 0x23e005808f076a 0xed624a83111029 0x99e384808904cd) (w 0x28cc2fc81790989 0x1c2a1dac3b50622 0x6e417e43d18812 0xf440ef870904ce))) (q (q (w 0x23c20784030016 0x1162047c08f14f2 0xb7a133c30d0612 0xe5c02382e30c3e) (w 0x133427442fd853e 0x4842a0801504f2 0x243c0d685a30752 0x11bc1818177008e)) (q (w 0xd5a00ac00b011e 0x13a4195802907e6 0x6b42d1845706fe 0x11d43c24279895a) (w 0xbf413c832b8f1e 0x11bc0058425002a 0x23c0818015811e 0x11bc00580470456))))) (q (q (q (q (w 0xa0a081c08f0606 0x11d43eb422b801a 0x11d43b543a9903a 0x23c0ef83d18eea) (w 0x23c23782fd002a 0x4d200ac00b0206 0x85c2a283c30242 0x40c00a810f00b2)) (q (w 0x56047846f0016 0x211c4d7841b1601 0x2b40f6408f8a06 0x543c5852907b2) (w 0x5340be40ad8016 0x702081c01507b2 0xf64081829505d2 0xfa417a83f9002a))) (q (q (w 0x1aea056c0ad0016 0x63a081c3110ade 0x2c056801504aa 0x1684155817c829b) (w 0x267458583aa82fb 0x63c0818710831f 0x1c64295869d0cf2 0xa543b54103847a)) (q (w 0x192415784b30756 0x21040ef853b070e 0x147c20d808f135e 0x1a74281884707d2) (w 0x10dc1a381ee8383 0xfa438885d70806 0x63c1be83930b42 0x2b4005869d0382)))) (q (q (q (w 0x40c29585a107d2 0x16841f480ad0016 0x16841f4818e8207 0x2c081817c831f) (w 0x2b60a680ad04aa 0x534056818f0605 0xfa401440ad8016 0x1d1423f82788053)) (q (w 0x2b400580150f16 0x40c1ec80288207 0x40e00a800b015a 0x40a014c5a10051) (w 0x224210410383be 0x2b408184450ee2 0x2c01480150016 0xcbc3fe4029815a))) (q (q (w 0x2b60ef8029002a 0xa5445082a505d5 0xb0c05687750112 0x543fe83930016) (w 0x1cac3ba41038052 0x40c3e68291015a 0xa43fe839307d2 0x14442e44103802a)) (q (w 0x2b43ba810f165e 0x1ff41f4800b0206 0xb9200ac0150052 0x266c09940298b36) (w 0x13408684d90332 0x3ea056c04101ca 0x11fc00540fb83fe 0x536245800a8207))))))) (q (q (q (q (q (q (w 0x2bf20bec28d1555 0x63e24387870742 0x22220ccc5a71009 0x10ba0e0caeb0632) (w 0x122406141ed81c6 0x7be0c288e68187 0x7fe3c380150f11 0x88e25a82230acd)) (q (w 0x9e63b6802b0edd 0xce3fa80331195 0x2a4214ac41d08f1 0x97400542ab851a) (w 0x9f212ec0f30b4a 0x2a172cab70056 0x4cc00542f5890a 0xc0c112865e85fb))) (q (q (w 0xdf60008788865f 0x754332810d0ea1 0xe1e09f851b0372 0xb21ecc38f1471) (w 0x16a42fb43df8402 0xfce101802c87cb 0xcec19f828b1139 0x292417785431082)) (q (w 0x196c36080db047a 0x3ea145c40f071a 0xed207dc44d03e6 0x1f9c5738b1d0646) (w 0x1f74239844101f6 0x199c14587e90cae 0x196442388450cfe 0x103c06d838d0caa)))) (q (q (q (w 0xe7c42e87db0566 0x1c4c29487e10f3e 0x3ee37887df0fb2 0x1bc43328b230ea1) (w 0x30c3a841f381f6 0x1f6c01687e90517 0x1f9c10181f301d2 0x1db437880fb1626)) (q (w 0x56207dc713070e 0xacc20781599562 0xa2c1cf885d0fb6 0x1c4c3ec87df0a52) (w 0x20f43a841f381f6 0x2a0f9c1f30fce 0xb43ed828b8ac2 0x3ec10081f30fd2))) (q (q (w 0x3ee38983870eda 0xf920f9c5610ea1 0x26443ed432381ce 0x1db420d853d03e6) (w 0x1bc438987d9070e 0x7ce07d87870646 0x9c40dec1bd0bb9 0x139451f82970dda)) (q (w 0x14141f843e58496 0x26c4778535081e 0x195c12587dd07ca 0xe1c2a881f30fd2) (w 0x16a438987d90fbe 0x1e1c191818f0f8a 0x26c2fa418f81f6 0x1e1c0c787e71626))))) (q (q (q (q (w 0x29941c640fb81f6 0x1f6a0c7c8471366 0x23ca0f9c02b002a 0x130c0dd43878912) (w 0x1dbc00a82788377 0xf962c7833284f3 0xdba1fcc5a90665 0x218c44f43fd8d42)) (q (w 0x10862d585d08813 0x1eea224c3eb017d 0x2b641c1444b83be 0xe0e29383b9079e) (w 0x4be28c8399025d 0x10b2224c3930891 0x21c1c0442d8a4e 0xeac2ca8064889b))) (q (q (w 0x100c1278af2889f 0xf0c22787eb15ee 0x210c3e3848b027a 0x136437983d501a6) (w 0x189c27f811d0242 0x73c0ea87f703ea 0x43401d898f0fb2 0x11c438a81b9146a)) (q (w 0x1dbc3f780b10fda 0x1a3a127c00b03be 0x6e40ea83c3821a 0x20e443a822e83ab) (w 0x8f40ea85210fee 0x77c3b78a790e2a 0x15b43ec87eb0016 0x8be042868e83ab)))) (q (q (q (w 0x7560ef876f03aa 0x77c3b78085049d 0x7543fc824f8d1e 0x75451a868e83ab) (w 0x75600581df0ede 0x73a227c0890f59 0x11c435a422f845e 0x47c37987ef07aa)) (q (w 0x7d40dc85c90fb2 0x1fdc11287ed045e 0x48431a4451931e 0x210c1ea86f3042a) (w 0x1fb43fb84510f8e 0x1f64112803b131e 0x1a3c11781b90b92 0x77c3b783c30ff2))) (q (q (w 0x210a0eac1d50016 0x93c0ea422f87aa 0x93e01d868e83ab 0x72c27b84fb1245) (w 0x13d459641cb8b86 0x1c9453c83c39322 0xf1c4174451879e 0x2114119836a88af)) (q (w 0x2a7c3b142339122 0x3d2230c82d0fd2 0x3d60a3816302d6 0x70a0b1c4530701) (w 0xcb403041c3804e 0x842229c0eb00d2 0xcec4be419d833a 0xf9c0fb44638816)))))) (q (q (q (q (q (w 0x1dfc08687c283ef 0x11a6230800b03be 0xe5c3eb86bb1039 0x18ca235c807081e) (w 0x1f0c011807d08a2 0x201c00a882f08d6 0x11463928a6f0efe 0x3cc3e1802300f9)) (q (w 0x11843f484510726 0x1d8c23487990ff2 0x11460d681348047 0x1122226c2a10899) (w 0x7413f44498106 0x7607484490146 0x13c2230c4b70c9d 0xffa234c4af08fe))) (q (q (w 0x2b2a235c2e905e6 0xc2c30d447b881a 0x1c22194c3af0652 0x15843a344879492) (w 0xbb41f78054892f 0xbb601d800a80ab 0x3c417343ef8146 0x127e023874685cf)) (q (w 0x1d1a257c18d02a5 0xd3c30d4447888e 0x11cc3b544b3868e 0x1db43bb84210036) (w 0x1d1c28b87730a32 0x1d1a210c76f0eea 0x108400444b78912 0xe4c21c4009896e)))) (q (q (q (w 0x12cc1ee89f90806 0x12ba210c2790efa 0x7ac27884ef02de 0x6c210876c895f) (w 0x8dc257835107a2 0x1ddc0d6827104e6 0x10863a380090ef6 0x155c0fa8ac100e5)) (q (w 0x1af42ef884b0ab2 0x128c25e889f0d86 0x1dac0d686cd0922 0x1b9c384841b0d76) (w 0x1dd43a3842101da 0x1dec13c877d0a7a 0x1dba039c5ad0012 0x29c3b740ed8036))) (q (q (w 0x1dd422383c70822 0x145c28c87730eda 0x16a424487090a66 0x263bd80090ee2) (w 0x2e0428c80ed0ed9 0x1dcc3ba84730eee 0x243bf8593005e 0x1daa004c7470ef6)) (q (w 0x263bd800907f2 0x9b2076c929084d 0x39c1104421837a 0x6c0e387728443) (w 0x1d1c0e3c777005e 0x12de06187468923 0x2b6a25cc5a916b1 0x7920cec4e1033a))))) (q (q (q (q (w 0x15040b941e5869a 0xd441e84173833e 0x1dbc000876c833f 0x1344300434d8726) (w 0x1d1c386869b03d2 0x1a6a0f4c07905ae 0x1e43a380470c3a 0x11bc19483d103d2)) (q (w 0xb5e206887283d3 0xce40f4877f0ede 0xfec1d887710772 0x67c3b682790616) (w 0x7a61ee84b2833f 0x1e43a388610e79 0xf44161819f06ce 0x13062cb8220833f))) (q (q (w 0x7a43b881130e11 0x43b683b90672 0x1dc2089c19f0ede 0x67e089877b092e) (w 0x14e40f4c4d50af9 0xca4089877b0762 0x22ec248876e898b 0x14643b681130ef6)) (q (w 0xca40f484c50a66 0x7a61d881130ef6 0x199c2818487088d 0x1c22194c4310ede) (w 0x7a43bf832901b6 0x1dec0cf83b90672 0x7a608980090eca 0x10940f48ae907f5)))) (q (q (q (w 0x111c2a8830b033e 0x138a0f4c1130ef6 0xb5c3b64329881a 0x163c26f877f130a) (w 0x1dec0cf83b90672 0x44e3b781e90226 0x2bda0cfc90507f9 0xb8c00541e98806)) (q (w 0xb3e24582ce85af 0x122c3a342e38e8e 0x5ce2d181728763 0xa0a022c0450015) (w 0x4c49a43fb807a 0x4e42282bd0556 0x29ca1fec47715ed 0x44c21c4487806e))) (q (q (w 0x165c2664491887a 0x291a262c4eb09e2 0x127c3b544cd810e 0x133e020800a893f) (w 0x134e07781b100d1 0x135628c868d0e8d 0x9aa26bc3e70c35 0x162457144db8422)) (q (w 0x17f40c6892089c3 0x1624273c5470b02 0xf7426b44eb8a3e 0x3a403f805489af) (w 0xde4187840080ab 0xb0417482f304ee 0xaa2179c35105c2 0x772010c0210626)))))))) (q (q (q (q (q (q (q (w 0x702154c5850a16 0x2d443ee41c1862e 0x7ac0b281808627 0x2d1a099c13302cb) (w 0x10419a418181c2 0x4de09b800a862f 0xcd636b80d70e2d 0x1162276c38f0b9d)) (q (w 0xd343bd431d863a 0xc76291831c869b 0x13be3f2802b0fe9 0xd761ae83c10759) (w 0xe321d6c58b09cd 0x227a1e0c847160a 0xca273c83902f6 0x163402440338a2a))) (q (q (w 0x6d60a481b48093 0x74210cc0e50431 0x16b416941d18436 0xdee291837a85a7) (w 0xa52279c589155d 0x11f40f242958a9a 0xc5e244831683cb 0x75a1a6c4970699)) (q (w 0x16241f641d78b46 0x5960b284ae87db 0x12a1d2c4950749 0xac4231404b88fa) (w 0x8ce146823288c7 0x206a197c32f0ed5 0x1a42257c7d508ea 0x11d43ba8303044a)))) (q (q (q (w 0x1c62197c1df065e 0x204227bc71b08e2 0x1c227dc81b08e2 0x13dc27d823105e6) (w 0x1e408f83ab055e 0x11c0ef846f06b6 0xac005832f073a 0x894140411f8002)) (q (w 0x1416371869a85e7 0x47c28282f30755 0x4005832f03be 0xa8c16a8876823f) (w 0x6dc3c288a5000a 0x10940bb878f08ea 0x47c005800108de 0x47e169800a800b))) (q (q (w 0x1e4c38641b78606 0xd3c2a782a38216 0x6b4138827302ca 0x2c23780f30b5a) (w 0x2c00282d3036e 0x227a002c00106ce 0xba420041658572 0x1bbc23a86f8836f)) (q (w 0xb5601587dc8573 0xcfc18342f38fda 0x1e1c0028788860f 0xc6c1d2434f8f2a) (w 0x227c21389db02f6 0x92c469440193f2 0xe7c4db45058b2e 0x1f7a284c5a70ed6))))) (q (q (q (q (w 0x227a28ac02b002a 0x117a18cc31b0632 0x148c08882a70a02 0x1c041cf85e48637) (w 0x14643f388c500ee 0x3dc3fb45018ec2 0x1f9c28b89dd0faa 0x664446451d8a32)) (q (w 0x1d8428e839b084a 0x1d84344881b0a02 0xebc0db84228333 0x2de1cf80b7087e) (w 0x4d20dbc3eb1661 0x4d60878b890bfe 0x1f521cdc23d0e45 0x204440d847307f2))) (q (q (w 0x1441543af8ca6 0x25c31d43eb8332 0x12643428025095e 0xad4391409788de) (w 0x25c00042b58e02 0x77c24d40979056 0x43cb881b08e2 0x4f204bc0971056)) (q (w 0x1a140d684238222 0x25c23784fb0932 0x25e3b0882b0002 0x1bc04081310e01) (w 0x25a098c3eb100a 0x39415a43af875e 0xad61f5880506b6 0xd4c16780250d09)))) (q (q (q (w 0x2212012c3a1133e 0x1a423983390696 0x44088801f1022 0x103441180ab0f7a) (w 0x4f41f588050d62 0x1f542448041035e 0x1a1404b8761004a 0x3fc1d08b22804b)) (q (w 0x1c8c1e482ef0e02 0x103401286850482 0xd6c2d486b10f2e 0x25c3b083eb100a) (w 0x19540ab8012804b 0x20c423983bb0c56 0x206c22080a709c6 0x1ef4017881113ba))) (q (q (w 0x1d841f5880506b6 0x10a2009c7d5012e 0x211c33489790592 0xbe20686471122) (w 0xb1c165889912f1 0x10341ad802f06d6 0x20142068012805f 0x25c012833307d6)) (q (w 0x204403d881a82af 0x1f540ab882f0cae 0x1d8441180250666 0x26c0614025812e) (w 0x1ee01280970ec2 0x208c05583330025 0x20bc20680970ec2 0x4e1f5880500f6)))))) (q (q (q (q (q (w 0x1e5c07f82ef0e45 0xf2438080e701ca 0xfac40287d5005e 0x33402d85f0805f) (w 0x1c8c1cd860d005a 0x177c333842f067a 0x197442383bb078a 0xad436f883b0482)) (q (w 0x4c01783f90f2e 0x9403d882f081a 0x20141ad87bd1046 0x1c8a009c09707d6) (w 0xfac402801301aa 0x4c06d8722804b 0x1b7a017c3eb100a 0x1c8c0f780d9062e))) (q (q (w 0x1e5c2d481ad0c5e 0x1d841f58805005e 0x1c0400980cf012e 0xebc00d4013804a) (w 0x9641187610026 0x4c4017c9bb0d09 0x2e0441780250f2e 0x4c4628761088e)) (q (w 0x2a640174013812e 0x14444ef40258026 0x943fb402f899a 0x1fda012c0890ec2) (w 0x9402dc7e70026 0x27b457c8b24804b 0x122c3f787f50f8e 0x20c051407b8912)))) (q (q (q (w 0x129c0ae8062812f 0x139a055c84b108a 0x195c3bd40cd881a 0xb0c23983d10ee6) (w 0x27b4095869c81ff 0x7dc10984908257 0x1aec3bd41318b2a 0x1dbc2018775092e)) (q (w 0x1d43a341578ee2 0x55c3b6876b0532 0x107c3b7861b000a 0x1dc424b877b083a) (w 0x1db424f830e80eb 0x55c002876e82af 0x1dd41e8807901fe 0x156a07fc4970ef6))) (q (q (w 0x15f44258a530a76 0x1a7c07488ed0772 0x14ac0988379098e 0x1dec3be834d0b2a) (w 0x26720aec771092e 0xa9405f42138b2a 0xa962d383908533 0x8f406d84110d29)) (q (w 0x1d9429e8709056b 0x111c1e385290012 0x1dfa163c4970ee2 0x1db2163c2c7096e) (w 0x2822163c2c709aa 0x2ac435642cf8a2e 0x1ed412c42ef881e 0x111c29480090eca))))) (q (q (q (q (w 0xe643b684970ee2 0x71a004c2c70ede 0x243bf87470b1e 0xb1c1cc876f0eda) (w 0x19a418340098ed6 0x2e0400541c78e52 0x96423287aa860f 0xe84004430f881a)) (q (w 0xcec2174009858e 0x1dc41e381e6858f 0x9e4002801306b6 0xcee004877b0ede) (w 0x1c2219ec1af0015 0x8f4500433b8676 0xd4415082e28697 0x1c2420d86bb0ed6))) (q (q (w 0x1dbc3ba83930d36 0x243bd833b0eda 0x2cc41dc82b485c7 0x1b9c3b588610e12) (w 0x10340c086bb0d36 0x1df429e82e30ee2 0x1dec3ba876f04f2 0xb8e19d876d0012)) (q (w 0x44c16d82af05dd 0xa84148803d0772 0x103c35d876b10c2 0x1dbc3ba869b0e12) (w 0x243bd833b0eda 0xfa41d642ef8ee2 0xeac3da434d919a 0x2bc05f4379855e)))) (q (q (q (w 0x12cc16683b7050e 0x10dc318876b0672 0x135c0a486a70426 0x57409886a30a56) (w 0x1dbc1bc859501fe 0xd34212800b0726 0xb8c3bf82ef0806 0x243bd833b0eda)) (q (w 0x135c1d88276815f 0x1dac3b681570426 0x3fe148869a817f 0x2fa03ac42500e9) (w 0x1dfc3ba80750d76 0x9e43b780af05c6 0xcec17780090ef6 0xa8408982da80eb))) (q (q (w 0x2fc3bf40af8522 0xee45298b0b142a 0x1dac14881b7015e 0x1a6c38482ed0256) (w 0x1dbc1ac87750726 0x1db403a82790efa 0xbbc004877b0676 0x109c17f855680eb)) (q (w 0x1aec3b540af8796 0xee41e3876d01fe 0x1dec13c877d0eea 0x121c34d40bf8012) (w 0x1b2c3738747035a 0xce406780d901aa 0x1d9405f84270856 0x1a6a05fc40f00ea))))))) (q (q (q (q (q (q (w 0x11bc023813d0222 0x1dec3a381ad00f2 0x1dac03a87650012 0x19ac47c89ed0a56) (w 0x243bd8775017e 0xfc21140798ede 0x1e603c8708817f 0x1d43b282d307a1)) (q (w 0x3fe004877b0e8e 0x2834055823f0781 0x1a7c4228ae70a06 0x28cc220846702f2) (w 0x44e4f6869d0cf2 0x1dfc095c24b0c7d 0x28cc25e811d0226 0x110434e867908ce))) (q (q (w 0x1dac3da877313da 0x1d9c3bb848b08fe 0x16b412e877d0eea 0x1c24004877b01fe) (w 0x1d43b280790ee2 0x174c27a89ac8227 0x13c4251816f0ab2 0x12cc0fa884b108e)) (q (w 0xa54549869f0d3a 0x44c039877f0a56 0x1dec12e877d035a 0x3fc03a87650b5a) (w 0x1d1c00480790ee2 0x98423440098ede 0xa8c010830902e2 0x6b4258810b0e1a)))) (q (q (q (w 0x10ac06a87148043 0x1fac37983c90cda 0x1d622e87ec80e7 0x1e60b989d70bb9) (w 0x148410f83050bc6 0x148403c40ff81e6 0x6ea03cc1ad043e 0x1bc023890f030a)) (q (w 0x1fd41fe8a6b0f8e 0x1f643f683c9107a 0x29e43a98a6f02fe 0x8dc2f580cf0ff2) (w 0x244413682730de6 0x168c07f80790fd6 0x299a03cc521043e 0x8dc28287f914f2))) (q (q (w 0x95447883cf019e 0x39c3798079004a 0x9c207fc8d3117a 0x6240c6824d0142) (w 0x122429c85710942 0x1adc57840a1835a 0x100c03d807309d2 0x2b343fc82bf0992)) (q (w 0x29bc36a83cf0fb2 0x3bc478825f0e2a 0x6b412a80cf01e6 0x130c10e86f303ea) (w 0x1ce03c802501fe 0x86c0d687370941 0x29bc1278a3080f7 0x1fb411787d90112))))) (q (q (q (q (w 0xecc3e3807b08fe 0x1cc13881ef031a 0x86c37980a10fea 0x3fc10e820f0986) (w 0x1ce0d68079004a 0x7d435a84710fdd 0x17a430481e080f7 0x1a540b081fd02f6)) (q (w 0x35429887ab1296 0xf1c3fc853d0fe2 0x9aa050ca790e2a 0x28437980e703b6) (w 0x1f1c023890f00f6 0x6b412a81bf02be 0x16a43fa85970ff2 0x9453787d9078e))) (q (q (w 0x1cc2d687eb00f2 0x11fc127813c80e7 0x6b403987ed021e 0x1e62f3800880e7) (w 0x1ee13881bd13cd 0x22050c4c30011 0xc044aa40ff843e 0xf741a38ab68227)) (q (w 0x4c60fb8439087a 0x5262938aa50375 0x149c0dc81d10419 0x55c090814882af) (w 0xf243f34149802a 0x57600a82d482af 0x1f1a0b7c1f102a5 0xa620b8c7d3002a)))) (q (q (q (w 0x264017417387ce 0x24aa017c527013a 0x2244105893d09ea 0x5e61e384310cd2) (w 0x2a20bfc40f0e21 0x16a442d81b30136 0x20ea054c3a10646 0xdbc323884702fe)) (q (w 0xf1c1d0835b0152 0x217c46f802b0026 0x1d3a054c85b0a52 0x2a42d485390912) (w 0xb1427440a987f2 0x5a4549417f89e2 0x6261e382ba830b 0x103412084f50d29))) (q (q (w 0x146c45f800a831b 0x4d20d9c0090b52 0x10840c141358e62 0x6de18a84ba8307) (w 0xa720d4c1a908c1 0xba41ce803d0582 0x1fe400287e8807b 0x1bcc00286f08377)) (q (w 0x2adc002827c837b 0x786245875283a3 0x7be3f780050fbd 0x177c173805d0da1) (w 0x214c36183b907ae 0x1c443eb841b1072 0x8dc2a7824b02aa 0x9743ea87cf0f36)))))) (q (q (q (q (q (w 0x1bbc21283671102 0x16b427281f50282 0x554484874e82ab 0x47c2d687c701e6) (w 0x1f1400287c682ab 0x60a0f8c11f02aa 0xd6c596418391a6 0xf243e3871103ef)) (q (w 0x836105819e83fb 0x292a0fec1fd0ddd 0x1f1c1d180010dd6 0xd72107c0e706ce) (w 0x10ac0578401018e 0x14f420889f906e6 0x1a9c336869d0a06 0x1a7c425893b02c2))) (q (q (w 0x7f2063c3c70a56 0x7c405487c9041e 0x1f1c20783c282c3 0x1f240b887d5079e) (w 0x5c607386ef0e22 0x197c112848f0941 0x97c13281b913fa 0x2ca4227896504d2)) (q (w 0x230c0dc8a6f0a4e 0x5c63e281710012 0xe341c483610169 0x197c00887c714f2) (w 0xf2c1de88470f9e 0x1f5c29586b50d3a 0xc6c32f41fd83ea 0xee41e786ef0106)))) (q (q (q (w 0x2e14232838c841f 0x156c35788470a06 0x7f42378303041e 0x9ac0fa87c7081a) (w 0x1f5c29e81ad0f9a 0x7f62fa87d5052e 0xc0c08581db08a1 0x1afc47c852b08de)) (q (w 0x153c38884110aea 0x1f5c29e81fd046e 0x17d43ea874f052e 0x2a40b087c502e2) (w 0x1620b0c1f10f92 0x5243b04135826a 0x1ad20a4c7f700b6 0x21da0b8c9f90b3e))) (q (q (w 0x130c086826b0136 0x11c090813d03b6 0x7f60d6848b0766 0x83e1e383cf0de1) (w 0x240b081fd0015 0x1f6c08c800083fb 0x2c245817e8427 0x5842a785dd096a)) (q (w 0x60c12482450b46 0x14543f7417f8b46 0x7ce0f987ea843b 0xeca10fc15d0fd9) (w 0x5fc2a0800b0242 0xf2c096416182c2 0x17a43088242825b 0x8be088800a82ff))))) (q (q (q (q (w 0x1bca0ccc1991009 0x1952121c6f10056 0xc841d24245924e 0xac1c280128493) (w 0xef429f80ec849b 0x93e21a87ea81db 0x22e212fcb430011 0x9861e38a5b03ea)) (q (w 0x9a63c3802b0f11 0x9de20283bf1629 0x596423850302c9 0x9e61ad83c706d5) (w 0x9f601589b50025 0x2cc214ac2a10c75 0xe0c004429987ee 0xa8e4b18008853b))) (q (q (w 0x31e1e380c70d69 0x9be138835f04dd 0x2215dc40b058d 0x21c0b940818102) (w 0x543f041738726 0x168c11142bf9046 0x143c1038a708447 0x89c00442c58662)) (q (w 0x41e0838008844f 0x220e9c1d30011 0x224004421b8436 0x73e0e780088113) (w 0x22045c08b0011 0x2440044085810a 0xb1e28d80088123 0x2216ac5210011)))) (q (q (q (w 0x149400442db8a4e 0x436086800885c7 0x8d20dcc1b90011 0x85c0044235837e) (w 0x43e0878008842f 0x2208dc1bf0235 0x85400442e792ae 0xba65288008842b)) (q (w 0x22177c9a50011 0x259400442ff9226 0xc162a280088603 0x22184c9c90011) (w 0x2a64004431594b6 0xcc654780088637 0x2219dc5bd0011 0x23640044347956a))) (q (q (w 0xd662ed8008869b 0x2209fc13f0011 0x2c4004435d8b92 0xd7e51680088163) (w 0x221b5ca350011 0x57c0044225844a 0xdbe57d800882bf 0x2205dc0bb0011)) (q (w 0x16400443738716 0xde6397800880b3 0x221c1c6130011 0x6fc08b438589b2) (w 0x6fe2278008822f 0x22025c04b0011 0x2b4004406d80da 0xe2e4c18008815b))))))))) (q (q (q (q (q (q (q (q (w 0x221c8c42d0011 0x2dec0044025804a 0xe964dd80088737 0x221d5c5690011) (w 0x1cc0044135826a 0x5260a4800880e7 0x22017c02f0011 0x3cc1c1400984c2)) (q (w 0xf5403b819e84c3 0x50427281bd03ea 0x97402d87d90b5a 0x11dc0f8414181e6) (w 0x842a741418282 0x2c2d682d31212 0x67e1ea820c8043 0x5043f6847f0041))) (q (q (w 0x86130800b01e6 0x4c411b8aa70ff1 0x3cc1c98271052e 0x16b4010800b035a) (w 0x1fba098c25d0fee 0x554098814188ea 0x21c1f741318042 0x95447880210726)) (q (w 0x1d4a043c68f0fd6 0x21c3fa824f0912 0x761c9801c810f 0x285a009c02b0025) (w 0x6f437f41558416 0x1ce0398752837b 0x21ea106c4cf0145 0xd6c27e82cb0592)))) (q (q (q (w 0x93e00983c70002 0x3643558b230d91 0x103c073820d0482 0x4c1e381f6841b) (w 0xe8c10682b883ef 0xf1c127806f03ee 0x14009835b081e 0x1ff400082c306ce)) (q (w 0x7de0008475000a 0x199c13c82cb084d 0x20c432a88471122 0xc00983c706b6) (w 0x103c3af8819103e 0x1bfc3d08818841b 0x200c2d680130192 0x5d2064c75f041a))) (q (q (w 0x207c001846f026a 0x1fd40fb80c90ebe 0x3262d1826e8007 0xd9c1e380210fd5) (w 0x23c452a86f2826b 0x1e220bac78901ce 0xa2c3fa41f7810e 0x1fe41f98714841b)) (q (w 0xcc3fb80c38186 0x237c2468b4905de 0x1e2410687eb0f8e 0x30c3fa42418fea) (w 0x30e3c4820d0fd6 0x30c127c83d0fed 0x3f40e540c38fea 0x12240d787f7027a))))) (q (q (q (q (w 0xf241008077107a 0x1841a489b084df 0x4f4347801f090e 0x39424481af062e) (w 0x1ac020826f0de6 0x8343f587890186 0xa1c03a401f8fea 0x19a444885c10cde)) (q (w 0x4540e684f50946 0xd0407182031256 0x19bc3f684830222 0x73427a86691122) (w 0x38c10183c71256 0x1ac347824f0682 0x1b543c487f50186 0x8343f58241003e))) (q (q (w 0x1ae042868e803f 0xb1c03583a50d1d 0xd3200fc7f5003e 0x1ae163837300d6) (w 0x1d63fa85cd003d 0x3f43018677051d 0x2a41c3828d08e6 0x30e00f87f50fde)) (q (w 0x39c0a1852d00f9 0x1a3c01d80c30de6 0x145c3ec87f70fda 0x1ac03a85190066) (w 0x1bca03ac7f5003e 0x1a3c04a807f0186 0x145c3ec87f70fda 0x7c03585190066)))) (q (q (q (w 0x1fd42e680750fea 0x37c0bc401f803e 0x7e00f87528067 0x7a4043406b83aa) (w 0x6a455b4075803e 0x1d423c86a30a9a 0xf3c3e381e10d0e 0x99402b87f702ea)) (q (w 0x33c00f80870b2e 0x3bc36a80e70de6 0x2fc34740578f12 0x11c43a987c70fda) (w 0x99402b846f0282 0x92c0c187ef003e 0x1ea02bc7890b2e 0x165c1258057052e))) (q (q (w 0x20c20340578f12 0xc34193822a80eb 0x148c242889705be 0xd8c2868397053e) (w 0x1ee00582d707f6 0x1e2203ec28105b1 0x11c08b407f83be 0xbdc14282df07fe)) (q (w 0x1f418583510502 0x1d41bd844d08fa 0x148c1cb807b05fe 0x43c0054075853e) (w 0x1f61b1822a80f7 0x2a04ac0b10015 0x6b4005405980b2 0x2fe24e857e8163)))))) (q (q (q (q (q (w 0x2a01fc03f0015 0x103445140c38356 0x181a087c503108e 0x2cd2088c5470af6) (w 0xd040f641178b2a 0x50e20883368283 0x5d6144833f0599 0x2a0bcca290025)) (q (w 0x10cc3fa4197832e 0x5f440541a98fa6 0x4c43fa417d8f9e 0xb5407f81d28263) (w 0x6ae08681ce81ff 0x295a0d6c2fb05e5 0x70e1d580890386 0xe6c0e6c10d0015))) (q (q (w 0x4ce09981dc83c3 0xaaa085c10b0015 0x55c38041e988e6 0xac3fc4157841e) (w 0x37c08a41ed8fd2 0x1fd432087e481bf 0xac36a41158726 0x15c3fc420d8da6)) (q (w 0x90609e800a8457 0x1a420d5c1ab0015 0x41c005424f88ea 0x1c3c12780c684cb) (w 0x93e3e186650cbe 0xda2137c35f0db9 0x20b4206835b078e 0xa2620689f884f3)))) (q (q (q (w 0xa7e27f850b03a5 0x292155c5050015 0x103c38940a58bbe 0xcc401242c98fb6) (w 0x1a6412787ba8597 0x200c13c87e4849f 0x940d5824e84f3 0xc40dc80ff037e)) (q (w 0x1eea07fc1b30556 0x1b740d883530072 0x2cac06a80d90dfe 0x1c8413c87e514f2) (w 0x6e40fe81bf1006 0x3fc1fc80730586 0xe613082cb0556 0x1c5c37a80d10dad))) (q (q (w 0xc644a140d195a2 0x3fe34e8503082e 0x2a0d5c3730015 0x6e401c80a116e6) (w 0x2861bc80ba8073 0xe7c05dc4b90015 0x2140fe87ba8367 0xe20fec0a90072)) (q (w 0x83c2dc424f827e 0x106c38b42798026 0x191c42388310557 0x1bc13c86f504fa) (w 0xd6c01c80890102 0x2a41598261049e 0x27c00b427980e6 0x98401c880700f2))))) (q (q (q (q (w 0x5c53c4079858e 0x2841638039013e 0x93432388471062 0xd6c054803900de) (w 0x9e403c8073049e 0x211c418840f0e4a 0x9e403c824d0c8e 0x93c1ad803900de)) (q (w 0x5e2d480a900e6 0x1e641683a90001 0x204037820f12e9 0x93c00980390112) (w 0x200a04fc1fd00e6 0x5c0fe809f017a 0x5e0398261049e 0x5c01c80850d21))) (q (q (w 0xa5c0778344802f 0x1c6c20780d506da 0x195c404828d0016 0x5c03b83d50586) (w 0xe40d987fc8073 0x1ce0a584348073 0xe437c84a90015 0x144c00540398b26)) (q (w 0x1bda01cc5930072 0x1e74329831f0646 0x2a401c8017078e 0xe43d08016813f) (w 0xc8c37a40398152 0x28403982468143 0x164c04f80390c1e 0xa3427189a28073)))) (q (q (q (w 0x145c19c841b0dee 0xacc2aa80b70dc2 0xd9c37c86ef0e06 0x1544191843508de) (w 0x1bd2039c3f90072 0x1ce30780730c7a 0x103405386530ded 0x18f437c86ef0e06)) (q (w 0xfe403983c70072 0xd6c4e940738b52 0x207204fc0770416 0xe4054809f12ea) (w 0x1cc1ea801700ee 0x17a01cc529003e 0x69c0da8069065a 0x17e01a80ef028e))) (q (q (w 0x1ce2948013003d 0x231c00540398072 0x2861cc80ba813f 0x2a01cc03901f5) (w 0x28401c40a9891a 0x76041801c8073 0x2a050cb250d89 0x53416f40b78272)) (q (w 0x2f62df800a8177 0x6418281210265 0x6e416a83090546 0x48410a4019821a) (w 0x182099c1b903ba 0x61c387804d006a 0xe3c09989e703ba 0x6e41138061842a))))))) (q (q (q (q (q (q (w 0x13dc00087148273 0x74c0df82e30e26 0x20436381b90272 0x97c18080608273) (w 0x20409c8721058e 0x38c0dc86e10d8e 0x18606780e101b6 0x1bca09cc2a70d9d)) (q (w 0x52e37886fb0036 0x1c74389801b0e29 0xe14237814b01a6 0x68c083813d06ba) (w 0x41e02081b9028e 0x22a438983d5063d 0xd7c1b580250e32 0x1c543878019044a))) (q (q (w 0x18406780d30e36 0x1b84056870e8033 0x1bd417481bc827b 0x2dda056c0ad021a) (w 0x1a6417881af1362 0xdac05640418082 0x640208085015b 0x6e4083838f03ba)) (q (w 0x6f4068401980c2 0xba431381db0266 0x4341b5803b0736 0x1c3a01dc1b9010a) (w 0xee01d86ab01ae 0xec06e80d30d8d 0x1439040198032 0x2a01dc7150e26)))) (q (q (q (w 0x9bc3dd40198032 0x9fc22486648083 0x100c1f84061801e 0x3c069870e81a3) (w 0x1438a4107810a 0x34c01d410d8e26 0xee1c9839f037a 0x1c3c06e80350d8d)) (q (w 0xd436240dd8dc2 0x37406980d7001e 0xec08380cf0146 0x1b7400286d28077) (w 0xe2c3a640dd8daa 0xbac17882f7000a 0x1ae112806b00c2 0x33c39080d70081))) (q (q (w 0x1a3c00280608083 0x37406b810c80c3 0x1040308035005e 0xec059809d0716) (w 0x1c4c520834a805f 0x640dd81d5000a 0x2cc035836f004a 0xbc051839d0726)) (q (w 0xd601d8081019e 0xd439081151059 0x9401780a3073e 0x33c01d836f0102) (w 0x36c38740198032 0x1ebc19a402f8d32 0x36c0568754806b 0xbc01a808501a6))))) (q (q (q (q (w 0x4f4383402f8032 0xd4017871701c2 0x5143a640198032 0xbac17882f7002a) (w 0xb92017c68f0d0a 0xbc4175868505ee 0x77c340402f805e 0xee00982be806b)) (q (w 0x12a020c2590025 0x3ac0ce404b80ea 0x1ae24982f880c3 0x21aa056c7a10025) (w 0x62400940b3892a 0xc040b7829e81a7 0x2cea06bc50b09fe 0x110418f81e90aa6))) (q (q (w 0x11140be800b0036 0x211414780f70586 0x11cc1ad8b190caa 0x2a00dc28d0026) (w 0x69400540dd8342 0x41e084800a81ef 0x2a084c1250015 0x11c005410d8336)) (q (w 0xde01b800a808f 0x2a08ac1210015 0x4a40054121824e 0x2e09d800a824b) (w 0x49e171807b08bd 0x2a72094c0b10015 0x2ea022c14d008a 0x148c22f40bb808e)))) (q (q (q (w 0x153c26d41338206 0x45401a813b81ce 0x1aac0858033001e 0x90400583390d32) (w 0x11c16e8365008a 0x11d4322865f024e 0x9fc017846f08e2 0xce3328281050a)) (q (w 0xcc09ec0010d1d 0xd6412f86650f76 0x46c0dc82150102 0xaf20a5c691022a) (w 0x5be2208a3311fa 0x5ba0bec3a111b5 0x1a3c0be865f08e6 0x191433281df0f76))) (q (q (w 0x48408e828101fa 0x112a0b7c691024a 0x52c132816f130a 0x77c132414b824a) (w 0x1c2cb802282df 0x197c1ab869903f2 0xbac1cb83930d1e 0x26fa003c36705e2)) (q (w 0x197c3478a330cf2 0x1a0426280070176 0x51c0b5816902de 0xbc4140864504fe) (w 0x1e0848125023a 0xffa0a3c6a51465 0xe4434083930296 0x1c08d801705fe)))))) (q (q (q (q (q (w 0xa0c017855104fe 0x1e08482f705d6 0x1a420a5c39705bd 0xf620b7c10b000e) (w 0x11b401184bd0b2e 0x1a74425867900c6 0x3c105852b0d3e 0x128c0ef86810276)) (q (w 0x1a3c18e81270566 0x454348800708ea 0xd9c142802f02de 0x52c32f8109023a) (w 0x9fc1408121024a 0x1eec152812e800f 0xbc2a8827f000e 0x49417b82eb0506))) (q (q (w 0x19b4356870e800f 0x11d429580238d4e 0x4861cb80ba80c7 0x49632284710279) (w 0x77c34080b10065 0x484332868f0002 0x4920a5c27f0502 0x484332814b00f6)) (q (w 0x496140869104fe 0x11c40a5c1270c89 0x1a4413f813d08de 0x134405f416f850a) (w 0x1a0427f84b109ba 0x77c22f845d05ba 0x11bc2388645008e 0xa14140869104fe)))) (q (q (q (w 0x2fe09e816f024a 0x9fc05f81210cc9 0x165c09540bf8502 0x28cc25e811d006a) (w 0x1a7433c868f0622 0x2fc32f84750a56 0x1a04031868e824b 0x9fc092829d002e)) (q (w 0xbc05f865f0506 0x7ac11a40638d32 0x3cc2d6827304e2 0xf3c06f41258892) (w 0x2741c040df8416 0xd0406f800f0106 0x133c35581250d32 0x77c34080b10016))) (q (q (w 0x1c08584a30506 0x40c099865f08b2 0xa1413f80750a46 0x1a3a003c02f0aa2) (w 0x1a4403187c303f2 0x3e0038645084a 0x1f0a01ac0b10069 0x8dc017824b1402)) (q (w 0x16b4138868f0e1e 0xd40ef868101e6 0x197c23b800f0d32 0x1c32282810242) (w 0x11bc0a5400784fe 0xa1413f852b16d6 0xee432f86990046 0xe041c883970726))))) (q (q (q (q (w 0x224340868f0506 0x9fc00382db002e 0x14f415a870e800f 0x197c05f800f8f86) (w 0x73c03d864502be 0x1a040fa82c50102 0x5c17b82eb05e2 0x199434c802f0aa2)) (q (w 0x38c23d4023800e 0x2fc35587c30d1e 0x1a04017827f008a 0x40c09340358502) (w 0xd40af865e808b 0x1c33286990046 0x114322802f002e 0x1c0e8827f050a))) (q (q (w 0x8e17882f705d6 0x8c1e381d10d31 0xbac01780070cca 0xdd2011c2f105ee) (w 0x224411988b90392 0x1a4201ac28d078e 0x77c34080b10066 0x1c332868f0002)) (q (w 0x163c00740078046 0x190c01c86810a72 0xbac0978665078e 0xbdc2a8827f0506) (w 0x1c3dd828b0d32 0x5d41da400f805e 0x19ec20584050047 0x11cc01a80a70c5a)))) (q (q (q (w 0x195c2998645058e 0xacc02087c30b1e 0x3c1d0868f0cbe 0x1a640978665078e) (w 0x9fc13a86430516 0x1a04348802f0aa2 0xbdc17582830072 0x14e2003c0070f76)) (q (w 0x77c3cb400f8c86 0xce023800a805f 0x54a01ac0390f1d 0xa52022c0f7021a) (w 0x5341704063872e 0xbb41ca407b808e 0x543e24081800e 0x2fe0ef81f68113))) (q (q (w 0x21da007c58f001d 0x38e02380df80c6 0x37a090c1cd0755 0xf6c0034125829a) (w 0x27e163809e824f 0xb3c3fd801b0ff9 0x4be32189848257 0x4ae3e4812b0fb6)) (q (w 0x1c5c5248657100d 0x2c643fd865b0d82 0xe43c587fd0036 0x1f6c1ad80130f92) (w 0x201a095c12b0732 0xd6c38b891f07ca 0x1e2c03187db0026 0x4ac05480470072)))))))) (q (q (q (q (q (q (q (w 0x11c05483a110ee 0x53407140a98256 0x4ae3e4888101c7 0x14ac34e82ab09c5) (w 0x1f6c09580a91006 0x4ae05488030002 0x1e2c35b8155002d 0x14f413e819511d2)) (q (w 0x2a440181f3100a 0x1dc04a413386b6 0x1d43ed813300de 0x4ac08c84750f92) (w 0x1a037c0a91006 0x4f61208133845e 0x2540ef878b0162 0x11c03786f50526))) (q (q (w 0x11bc23a81190f92 0x1be05488030256 0x1ff2095c2ed000d 0x214003406f80de) (w 0x1fec08c8480810b 0x52e3fe80a91006 0x1f2423a87691421 0x1ff4054880300ea)) (q (w 0xf540e5414b8296 0x17a0aac20b00ee 0xe5c092404f809e 0x58c17e405f808e) (w 0x26c0588129024b 0xdc434c82ed017a 0x92c1e989c700be 0x43ed806f100e)))) (q (q (q (w 0x2f608e80a91006 0x11d43e480470251 0x200c08e80bd08de 0x55205ec7fd0152) (w 0x88412086f501fa 0x165c03a80b10fb6 0x7cc402846f0232 0x1bc40380a91006)) (q (w 0x1f6a0aac047002e 0x1f240aa800100be 0xf620aac0a91006 0x4540a58169097a) (w 0x2c120824b0306 0x11d400087db017a 0x201c2cb87fd02aa 0x1be054880300de))) (q (q (w 0x11d405e81031589 0x2a440187fd02aa 0x2f4095806e817b 0x894109406f8162) (w 0x200c00381df0242 0x1be037878b0152 0x153a042c0850129 0x13b4022409584ca)) (q (w 0x1d425740a98212 0x9743c340bd89f6 0x12c407b84f08213 0x34003414b8206) (w 0x9b404a82e6801b 0x90204ac0b10356 0x1e1a0aac16702d6 0x1bc3f5415f86fa))))) (q (q (q (q (w 0xcbc00081d482c7 0xe3c068815c82cf 0xd1c042833b0372 0x1a7416484e281a3) (w 0x1f7c23a87d90a56 0x59e0b381698f8a 0x1e143c7847502bd 0x140ea416782ce)) (q (w 0x77c068416b82ce 0x10641da40d18fb2 0x138c573816f882a 0x15b404287dd0882) (w 0x21140ef86790f3e 0x1f9c295869f0d3a 0x1f6423a871301a2 0xd3c0b587c50fbe))) (q (q (w 0x67a068c52902ce 0x13452c416780ee 0x3f4095824082d7 0xae403b820b0396) (w 0x2c40378221078e 0x423780130b2e 0x5a4068825500ae 0x65c4a8818e82d3)) (q (w 0x3cc125827101ba 0x8423a82b30b32 0x1a7401080050f8a 0x143e284750a56) (w 0x3440b4802103de 0xc0c171809481bb 0x9542cb80570002 0xc4a02bc0d101ba)))) (q (q (q (w 0x16408e87dd028e 0x1f640dc81ab13ee 0x37402b87c50fbe 0x27a4003405781a2) (w 0x1a0202cc39d01d2 0xa1c251845d045e 0xf1c42588b90aba 0xd6c32a838881a3)) (q (w 0x3ce385840f01bb 0x3440a3c1c50499 0x5dc02d80f31122 0x9a43c4878b08de) (w 0x14a40ef834f02be 0x2a411640d18536 0x45c20e81d103ca 0x16540a5838f0d46))) (q (q (w 0x7540af40a986a2 0x11c43f640f38002 0xe1408682408297 0x15c0238007039a) (w 0x5a6079846f01a2 0xac10e804b0295 0x13dc2c881d48057 0xac042811902ae)) (q (w 0x3cc068805702d2 0xac04281768057 0x1fb2015c0f301a2 0x140f784710152) (w 0xae02b80f30056 0x1992025c0e10875 0x55c57b40a9839a 0x3ce3ec87db0592)))))) (q (q (q (q (q (w 0x16541ce806500f5 0x35c10b80f306a2 0x11409f81e1070a 0x9043328471021a) (w 0x6404280a90fba 0x1f7c3c380d1008e 0xae02b814d0056 0x904550809b0175)) (q (w 0x92c138814d008e 0x1a1c16080b10b2e 0x2c42cb8057029a 0x77c1a7402b8056) (w 0xd8405780b4808b 0xe241c6801109ea 0x15e3f08665140e 0x29ea032c24b0f2d))) (q (q (w 0x5c3c6408583f6 0xbd411782408153 0x77c195403f807e 0x2ee2cb8246816b) (w 0x902068c2031341 0x39c13540d78216 0x132c133800c81e7 0x42e27884e90a0e)) (q (w 0x4da08cc0830df1 0xf1c3cb4137845e 0x12b4085413f8f16 0xf1c3ef410b9272) (w 0x115c3f4414b9036 0x5a60cb8ab882af 0x24e408185490215 0x42e01481d70162)))) (q (q (q (w 0x1a408a84df0251 0x23402680370422 0xde05880eb00c2 0x40c2568b610189) (w 0x95401480b10216 0xf8c006404d8a3e 0xbd406b400d87ea 0x236062822280c3)) (q (w 0x9ec41c84e702fd 0x35e20988470a06 0x50c4ed8209029d 0x1d32075c53d170a) (w 0x554584410b8a9a 0x1654351814d01ee 0x53e10c87ba8287 0x133c077818b00cd))) (q (q (w 0x10bc0eb86dd0672 0x63433383b9164a 0x35433880b10d72 0x1f4c39082050dfe) (w 0xf4c092800a80cf 0x45404d80990126 0x8dc064826d0a82 0x1e54058802900ce)) (q (w 0x18c07a811a8017 0x2c023814d0482 0x2c401487f50ada 0x2e2778795009a) (w 0x25f433f833f0769 0x118c15982770cb2 0x1fd43dc87d30352 0x18c046811a80cf))))) (q (q (q (q (w 0x11c0a686870482 0x2c416881900ce 0x1c8440786ff01aa 0x2c402682050ce2) (w 0xa427787f50f2a 0x1fd441580131196 0xc844c980b28017 0x6a41c6835509ce)) (q (w 0x211c281810f0cda 0xf3c48a86af0d6e 0x20b420687d30f72 0x5b424e404d8fea) (w 0x3bc2d784d304e2 0x10a419c83410dba 0x20640d488470cce 0x2362cb87d30162))) (q (q (w 0x211c04cc1a91031 0x1b741a084290cce 0x354026808d099e 0x1c8420787d3079e) (w 0xdc3dd404d8fea 0x211c3338b250dba 0x1c8420787d30132 0x304229408d8fea)) (q (w 0x36411b86dd01e6 0xee4006847b10a6 0x1c843fa80b1011a 0x23605884c0801b) (w 0x140c08784e70165 0x25f433383cb0566 0x2c94076892b08c6 0x14f4207834101b2)))) (q (q (q (w 0x3400187e48133 0x20b404c86dd099e 0x1c8402686ff011a 0x363fa87b90fa6) (w 0x1361e382451075 0x26641686190dfd 0x1f9204bc397012d 0x2640738097009a)) (q (w 0x1c84207882d0a7a 0x1363fa800d008e 0x1d403181850235 0x53405880470482) (w 0x21343f240998b2e 0x23437f83cf0132 0x34390840f009a 0x3600587950fea))) (q (q (w 0x153c0eb84b50d65 0x9b40b480cf046e 0x4c46580290bea 0x1e54058840d1056) (w 0x1b7402787ba8053 0x1c84360866d164a 0x3cc11b854f1072 0x2c4014820b0dfe)) (q (w 0x1f4c00681f50f2a 0xa63fa882d081a 0x1cb2026c1b100a1 0x20ac43484ef0092) (w 0x15b400681f50f2a 0x23437f40498052 0x1e5401480490416 0x7640934029801a))))))) (q (q (w 0x1340344049872e 0x1b7402183530362 0x1243f280d301b2 0x7d43fa882d0e42) (w 0x82c37f80e70052 0x2343ca800d0016 0x34005820b0dfe 0xf7c390400b8f2a)) (q (w 0x1b72006c82d0016 0x199c1fb8141029e 0xb4047882b03ea 0x1043f2872107e6) (w 0x20b4206800b0566 0x3437f87f50fa6 0xd9032 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,9150454321264422625311),(2,123703179010133),(3,132),(4,1032479775533247790653549084724),(5,1116958684795633717),(6,9372062992111256739893),(7,17114800344),(9,8322211925),(10,139102516093015),(11,1581108),(12,4362502177),(13,463926292795531337),(14,15101239453),(15,983126),(16,1013426477343907926),(17,267917366304858986892813368242517855957049888458981442),(18,16912449588),(21,17114497145),(23,1135012667536121909),(24,67),(25,127556839145638),(26,16710942784),(27,8117526765266241986693),(28,2040001),(29,68177841971287),(30,123708817088645),(31,125907571703941),(32,4685909891720541683777),(34,9150598487037214400565),(35,1646729),(37,12986944727088997343261),(41,671088027699437653),(42,123708816728197),(43,63145470054779053902709690694659399764),(44,15101141149),(45,16913170556),(46,47522051017484428944849675546907615249),(47,1745097),(48,1031434827399012488),(49,1044952225028309125),(50,1148556456263385152),(51,41210124663250283869091272547922870301),(53,4021840609816753848364),(54,1153060607593136180),(55,15033172055),(56,1144039658134380649),(57,16711123029),(58,15369674953),(60,9372062992111659311189),(61,118761216090310),(62,117112150016204),(63,105561237143605),(64,15101239489),(66,1711436584052023349),(67,12952797270),(68,9334953287748799856712),(69,86321663090740),(70,17114341533),(71,124826276812123779788972063),(72,117107988668468),(74,140753864499252),(75,959377232287211656),(79,136903694819380),(80,871556941076971878140948504604),(82,71946615440029235647253069176693202948),(83,31133566520768538924982345),(84,125351036977204),(85,126035202730826948493983789),(86,3800421139085892427805),(87,114860939934234693262360653),(88,1581233),(89,33551455035463848864268334),(90,900825486711398453),(91,127554490237064),(92,9371648620261259255829),(93,140200685994144),(94,1135024212408213609),(95,66526896635957),(97,12953460881),(98,9335169515514951745656),(99,314474553374930040517063884831),(101,1116958685332807753),(102,14093884498192760496175),(104,864776898751209525),(105,572010484829167648),(107,8376949640860961354256226435153964),(110,228704727523413),(111,1044953875101589640),(113,14497259721),(117,34897588905747241663119028301311114768701821722655),(121,869299194305052829),(123,1450157),(124,125359158239381),(125,16711843924),(127,4204022622071227701919227094065830941015220294),(129,1908965),(130,881501563393400308432514744324),(131,11611185285),(132,1139534415010627648),(133,9408970017451609260152),(134,1450159),(136,9408979022452981727423),(137,1711436586065436741),(138,1433767),(139,140202833731774),(140,117107988414492),(143,15101141185),(144,14295277620),(145,900825486711128117),(147,118761551298696),(148,127556302192776),(149,137),(150,2576175538225075449395465035399212),(151,2040021),(152,136354542919766),(153,1876133),(154,7121006228932003545173),(155,8560320671284064223365),(156,7707882691215480776102946666422332),(157,869291496784101533),(158,127558718193800),(159,9298167925025503092800),(161,1148541614937415816),(162,2072825),(163,12544222867120810598453),(164,1135013217291935796),(165,1135023661175808093),(166,1908937),(168,7969898772232433369169),(169,12483674284),(171,9372081013107238641757),(172,37782510954693659789369373),(173,1153061709319626942),(174,1139536058171293783),(175,954868682239836224),(176,1144053406526021704),(177,1835104),(178,1022576860456655824562393112658),(179,4612231011162609066013),(181,53198639728292135961665617),(183,59485508650031222397925618275825762335),(184,3914940856760319666274954059169884),(185,123709353992325),(187,1026926276277772352),(188,4685864854623413854237),(192,4612235510914549817373),(204,138555176222816),(212,12618689949084137873502),(214,1139547610225057892),(219,1135037413527888044),(220,1466420),(221,1144038014638342265),(222,1117016416874364956),(224,108211478896886720404004943),(225,120960776314932),(227,37782658542155949306093600),(229,37782326446705681499455508),(230,11074052148),(231,103365100077108),(233,1098981675118002228),(234,8120877121),(240,12617556020),(243,3579082729299630366751),(246,139654957006974),(247,123709286195302),(248,123708011126856),(249,139103254290528),(252,4686017986908497043529),(255,1139516266961862720),(262,139102449172496),(264,106115557081245),(266,103915527053364),(269,106115557072948),(270,16979533926),(271,139103522725988),(274,15369019444),(276,74958013042610723657261121),(277,8456421440),(279,15369281669),(280,38388006850641155940950047),(285,14905541226988472623148),(288,127555161325704),(289,139102449270812),(292,4095636590562067726380),(297,12618144960200965808201),(302,16980385985),(305,9445881522747256512685),(308,139102449565760),(324,38388007003775639711572030),(325,2040033),(327,13134550211474074664996),(328,120960574890117),(332,9335025395928023670917),(340,1148548761762906278),(342,17047478477),(347,1540300897388216351),(348,900805695502098460),(349,12986944724889437282336),(352,1687751),(355,16712114228),(360,8377269068684285231402575121276998),(365,16443416628),(374,1122437),(375,136904768684084),(382,96768164659336),(385,125357748330601),(386,139100905914420),(387,17114800372),(391,2576175536411686719970224013582368),(392,13208364209366677250121),(393,13872978480700976848980),(394,1032498816114906718314271637556),(397,134698496589876),(402,60449870063460758365732929),(404,15237582618668124790857),(405,900825486711398464),(409,17181909193),(411,1720444882952609823),(414,1450129),(417,831925025839625061987854589985),(423,1117016416874659904),(428,959364588843016244),(439,16979828788),(443,1153061709319880876),(447,16980123793),(455,17114325164),(467,119688268305299409180672066),(474,59485508650031222213458178638443257922),(486,13208413748962578186278),(495,4685909879623765975069),(496,1153027620231053457),(502,140204712779965),(505,4686035998006323879967),(516,4686036011203483730014),(545,1868003),(554,14020088505352482988085),(557,1697913690676453449),(558,1062977070777794724),(565,1135030266232430748),(573,38388006895682650913603616),(597,1639378441399271468),(599,1135017065582633065),(605,1135037413527748780),(615,1187977),(624,140204712829133),(625,1860043277261791305),(627,1720444885033271343),(629,1148557008100360405),(633,1148557009576493229),(641,3383679),(644,1121520015695740980),(693,140204712960220),(697,9408956494009484279928),(736,15385147558010427047996),(747,124826276812127629019258942),(751,3547423),(752,3252517),(759,14352044320389790793794),(773,3252537),(780,4686035998005518393373),(795,14610298737421724516418),(796,3318097),(801,2040041),(811,17114800357),(813,3514711),(815,13422854216),(818,14228160596),(822,3514721),(823,12544240884268099321929),(826,1126034062429536443),(828,3383655),(830,3449191),(832,12885983296),(837,16711123028),(839,1081430),(849,140754602934444),(852,38388006895679902000357429),(854,12986944727638753157151),(861,544992186069606473),(989,16644079736),(991,9371972920119111884869),(1058,3416421),(1059,3383639),(1061,3416445),(1070,119305065365576),(1079,29319919505393919335858193),(1096,3416405),(1098,977386677893398592),(1113,106113676853276),(1116,15385147560759206117436),(1125,139104663568468),(1146,88521222914112),(1162,14020097521897922011165),(1165,972865490979455109),(1167,4686035992509906690079),(1189,37783433305411993916112928),(1190,1153052362061512877),(1204,3481929),(1209,13208620915095327490118),(1211,1153061709319880894),(1212,12618144956902162473030),(1214,3579091736498750930976),(1218,16712007893),(1227,29319845718422572300247071),(1230,9445746397716005167305),(1237,309517654545131344502293340220),(1239,14093884496542821785631),(1241,15237506058024617959494),(1249,37783396443450693290033181),(1251,16443228326),(1261,314470321470415540720478142508),(1276,4686036011203080994878),(1287,954832946366963796),(1290,38388006873161902521286687),(1298,15385147574503101579341),(1301,314474552120375782775898505247),(1312,8412670170691841892436),(1316,14093884498192089227295),(1322,37783396443450691880722449),(1323,990910679572709508),(1331,38388006895683750760792096),(1340,17046446175),(1352,13134568226422474448964),(1361,9371490981630723153993),(1366,14020088513049064284205),(1387,14094852773213029195807),(1395,107599010100150317097787465),(1419,1585320401457225760),(1420,1540287703248683081),(1426,12986944728737324982289),(1429,4612122919274128515104),(1430,3579082729299630088221),(1461,206716307021897),(1463,8560302678878136598664),(1474,14093884498193632993367),(1480,227055460081734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721147 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xfdc041829914ad 0x20ac37f87e510ba 0x36c1f983df01a6 0x20b400587f50e42) (w 0x4da006c00d0586 0x131c06240298206 0x16242a384eb0afa 0x15ac033880e805b)) (q (w 0x13cc1bb40438ada 0x10c06283ed098e 0x56441588cb0b12 0x206415980ad0fca) (w 0x103c07087d3001a 0x363fa800b0e42 0x98c221867502a5 0x31403e84c90ad6))) (q (q (w 0x16242a3815b12ee 0xacc437404389c2 0x1c8420787d31032 0x5ac4be40498fea) (w 0x394267833d0f76 0xacc20780490dba 0x1fd43e988190e42 0x1c82006c00d0dfe)) (q (w 0x36005800d01b6 0x11c0a680630f75 0xfb4062400d801a 0x10c1c7811109e6) (w 0xb61b388cb005a 0x343f282290025 0x49a005c00b0fea 0xc390400d8256)))) (q (q (q (w 0x2c40180810fca 0x44052865c8007 0x96c0c987bb0352 0x106c40c85d70c2a) (w 0x1ee4016882d047a 0x33c39087f5103e 0x1bfc10080f10dba 0x200c1c9812701d2)) (q (w 0x1f4c00187950016 0x64c2ef805c8023 0x285451586c307ae 0xb611e8a490836) (w 0x76c08b810b0b01 0x1a8c07b810705fa 0xb441685950ae6 0x4441587bb02e6))) (q (q (w 0x3a436e86ff0402 0x1ee409380cf01e2 0xc3ca87f5103e 0x200c39083930fa6) (w 0x1a8a008c12b0016 0x154120857301ee 0x203c37f8103045e 0x165440c801b015a)) (q (w 0x1eec390891f105a 0xc3ca800b1006 0x443f2801306b6 0xe09587f50fa6) (w 0x76c41681170581 0x9c3f280b702f2 0x47c3ca87bb0542 0x2dbc03d86ff0e42))))) (q (q (q (q (w 0xd44023814d00b2 0x200c3fa8003073a 0xe43cc40038016 0x4601c878c8017) (w 0x2c62013c0390f09 0x4cc22e402d8caa 0xd6c48f871a8073 0x131c4a6838e8087)) (q (w 0x261407d4049822e 0x13e001804d8c86 0x146202840b0769 0x8a02ac28b02c5) (w 0x1014205867912d2 0x19bc05386470c9a 0xd400882b308e6 0x4c1e3835b0062))) (q (q (w 0x155c066806a8047 0x28943608085155a 0x14f432a865b1096 0x4432b800b12f2) (w 0x4c1e3835b0006 0x8a008c04f003e 0x4422280a7081a 0xf1c00180350566)) (q (w 0x46027801f0026 0x4c32b80431039 0xc008801f009e 0x19a4356871a8047) (w 0x8c404828d1172 0x4c0088203078e 0xe2011c01f009e 0x170422a82870946)))) (q (q (q (w 0x4c10183c71096 0x13c008801f0c86 0xd6c409802d0006 0x7c01182b30082) (w 0x1c62016c04f0022 0x265c001802d0cae 0xf1c00880230566 0x7c027835b0026)) (q (w 0x129433d83b4805b 0x26ac45c84050816 0x104016828d014e 0x4410180230566) (w 0x4c1e3835b0062 0xc02a804f003e 0x10ac1a184268023 0x13c35480128047))) (q (q (w 0x14c051402d803e 0x2c20680d3019e 0x4c1e38047001e 0x9c1d0804f003e) (w 0x7c03780030022 0x7c037802d0017 0xd6c0f38724801f 0x4c037800b078e)) (q (w 0x3e007801f009e 0x441ad83330649 0x1bc0058013078e 0x3c2c7801f009e) (w 0xe001828b0006 0x1aea005c21d1035 0x3e159800305a2 0x1e22008c1df0005)))))) (q (q (q (q (q (w 0x4243f3402d84ba 0x10608a81dc8073 0xb63f5802d0fed 0x1e22021c0390fb5) (w 0xec3f8404f82c2 0x1f1c00987c48077 0x15601581ec80a7 0xb400280150071)) (q (w 0x2243e3405d83e6 0x19e01587e880c7 0x1a620581c1085d 0x1ae3f581310f11) (w 0x2a4203ec1f10f09 0x1e22042c113094a 0x2fc00140218042 0x1a3c176891a8113))) (q (q (w 0x26e040870a8133 0x165417080490581 0x11c1c98351029a 0x44040878e8093) (w 0xc044806f03de 0x3bc20780a08113 0x25a050c8b301ce 0x77c134409781ce)) (q (w 0x51c2ad40a380b6 0x2b63578647014b 0xf1c448884b0149 0x2660738098814b) (w 0x1e3c385840f0d75 0x5bc35d40b78006 0x2b9c34e86790062 0xc295869f108a)))) (q (q (q (w 0x8bc09c40bf8882 0x2fc3c686810126 0x26c00688f501a2 0x212c05b81630726) (w 0xcac3c2852b0d3e 0xbc00880030f1e 0x295a017c003002a 0x1ba41dc80830522)) (q (w 0x19b420789c30856 0x543cb852b0d4e 0xe5c09380cf0006 0x20c02481628107) (w 0xc3cc81770e16 0x44017804700ea 0x11c1cb80de805f 0x1be452a86d88093))) (q (q (w 0x103c4e140758f9a 0x1d400786ef0e22 0x165c05d83e1019e 0x14ac34e824b011a) (w 0xa007c0b10006 0xbc04081631546 0x58c00787d7103a 0xaa2007c02f0102)) (q (w 0x100c27c84bd12e6 0xacc35d8b191366 0x14ac34e8679108e 0x4ac09e40758006) (w 0x3c23783030162 0x1d2007c02f0006 0x2c41787d500ca 0xc00a800f095e))))) (q (q (q (q (w 0x542007c02f04aa 0xee423584310582 0x25c00382a10522 0x33c0408163008e) (w 0x1a9c3368397001a 0xbc00780150a56 0x11bc024402f8006 0xa007c00f005e)) (q (w 0x8aa017c00f00fe 0x3e007802f04aa 0x48a017c0110f1d 0x116a024c00303f2) (w 0x1e1404d852b0836 0x2d400181df0006 0xc017804902c6 0x3fa024c05f001e))) (q (q (w 0x2cc08a82b1138e 0x9ac1dc83bd0422 0x46437c80b102e2 0x19b448a80af0142) (w 0x1a7c353817b1096 0xa242958409046e 0x1034001853d0062 0x27409e40658f9a)) (q (w 0x186415c80e7001a 0x11bc18180b10e36 0x197a032c00300ca 0x3ac3e5809d0052) (w 0x1c4410883bd022a 0x39c079800d02e2 0x19b448a80af0dde 0x1a74353884b0a06)))) (q (q (q (w 0xa2429582370d3e 0x1034058853d0062 0xa6001806503f2 0x1bbc073809d0019) (w 0x1940fc87110c32 0x8bc32f400d8006 0x11bc181800d0482 0x1940fc80b10052)) (q (w 0x2040b1805f0006 0x1f52006c00f0092 0x14ac34e832900be 0x2f4024808102c6) (w 0xc00a800d0016 0xee401b400d801e 0x1b5406181710d1e 0x39c38a8a79164a))) (q (q (w 0x212c33689150de6 0x11d4295869f0d4e 0x3c2b680030f8e 0x443c480870fde) (w 0x1b52014c05f001a 0x1c5453c8b2506fe 0xb429586a70cda 0x1f1c23a80110f12)) (q (w 0x1fdc3f7800f0ada 0xde0018029001a 0xdc1618011009d 0x15b400680290fee) (w 0x1fa2006c003001e 0x594056400f80f2 0x72a01bc35b0053 0x2e438180498416))))))) (q (q (q (q (q (q (w 0x184120813b01fa 0x1e6409480b1022a 0x11bc038815703be 0x40098163008e) (w 0x1fa402a81bb001e 0xc006802b0a52 0x57c09f8036801f 0x109429e85510f0e)) (q (w 0xbc0ef840d0006 0xbe007800d0006 0x14a4017804502c5 0xc051800d0006) (w 0x29406e402f801a 0x3404487df081a 0x15a01bc00f0a7a 0x1a9c42588470cda))) (q (q (w 0x34295869f0d3a 0xdc0078003081a 0x1f7401f8664808b 0x343e2804508e2) (w 0x3c00181f90162 0xa201fc02f006e 0xfc1ad8001078e 0x3c29e8003081a)) (q (w 0x283c2714029806e 0x3c23a852b0d3a 0xa40b18005006e 0xbc0f8800d0006) (w 0xa6001802902c6 0x4c02181f902c1 0x954014805b0016 0x34015800f005e)))) (q (q (q (w 0x59c379400f8006 0x1f1c1d184750132 0x1e243f787d90a52 0x3400780110042) (w 0x31c38a40298006 0xc0b187f90062 0x1bcc03b8048805f 0x18408a80fd0276)) (q (w 0x1fb405881290482 0x11c017846f08e2 0x843c481350052 0x1f64001802b0022) (w 0x8600787ef001a 0x13c1bf8b250419 0x1c5453c800304d2 0xac29586a70cda))) (q (q (w 0x3c008802d00b6 0xa60018021001a 0x9a4014847502c1 0x1fbc010805b0022) (w 0xc006802b001e 0xc4412989da8007 0xef427180b2801b 0x2bc21582bb019a)) (q (w 0x1a7c425840d170a 0x1a9c336869d0a06 0x5c3c4400f8a7a 0xc0e940118006) (w 0xa6001821a8043 0x242016c003039d 0xc0f1402f8006 0xfe00182c6806f))))) (q (q (q (q (w 0x6e2021c00305b5 0xc10a40458006 0x13e00183048093 0xc6a02ac0030629) (w 0xc1ac40578006 0x17e001822480b7 0x1b2030c00306dd 0xc08240658006)) (q (w 0x1d6001850880db 0x9203bc00305dd 0xc0a440258006 0x26001800880f3) (w 0x5a03fc0030115 0xc0e640178006 0x6600180188103 0x782041c0030385))) (q (q (w 0xc04f40878006 0x22e00180948113 0x2a2046c0030241 0x1fc00340038006) (w 0x1d603a87d280ff 0x1f92048c1991055 0x17c003406780ce 0x1e240ea87f480bf)) (q (w 0x1560fa80548127 0x1c01780810059 0x24c12a8010805b 0x7e294801e8023) (w 0x252c0fa807f0041 0xbe022853d007e 0x2200fc01f0021 0x1be4334828d08e6)))) (q (q (q (w 0x60421586f10dde 0x15602a85c080ff 0xa3c54881010955 0xabc16e828700da) (w 0xce42f086831722 0x53402386370bde 0x18c0258b17085e 0x19e4194866d00d2)) (q (w 0x1a743538845108e 0x11c418984410d3e 0x6401d8013081a 0x54030824302ba) (w 0xc40ff800b00be 0x1a01dc0250026 0xec3f28007811a 0xca01dc01f0026))) (q (q (w 0x4540868033829a 0x7e402d87cb0097 0x8a030c05f008a 0x8ec096800d0c72) (w 0x211c33c866d015e 0x125425f884b0156 0x1a7c34e86a70472 0x110429589f90812)) (q (w 0x3629e840d08e2 0x1f72011c30f0001 0x1bdc00c802300c2 0x10340c08031001a) (w 0x2022006c05f0a7a 0x3c5b5402380be 0x45408680330cbe 0x11400c808d00b6)))))) (q (q (q (q (q (w 0x10340c080230df2 0x95c23d400f8a7a 0x1544206814b14ce 0xc4006800f0032) (w 0x1e1444a80e2801b 0x11c40fc800102be 0x343c7805f0f1a 0x1c59587e4801b)) (q (w 0x343ca8019081a 0x1a2a006c01f0076 0x562007c00d00e6 0x202437b87cb0566) (w 0x4bc006402380be 0x16e1d080768077 0x64017807f0045 0xf1c29e840d00b6))) (q (q (w 0xe84013402381f6 0x1e3401a8537014e 0x103407d83c70046 0x7c321805f007e) (w 0x36006800f0076 0x3e3ca80150f2d 0x3200ac0791055 0x87c408400d802e)) (q (w 0x1ba011c05f101e 0x1fb2006c01f001a 0x6b4011401f80be 0x8e02f800d1022) (w 0x81c1dc8a150e31 0xe4c00e86f70106 0x143ee80230006 0xe02f801f001a)))) (q (q (q (w 0x203a00ec5ad0115 0x17c00680030516 0x7e23880848007 0x10943fa81d500d5) (w 0x8e006828b001a 0x1bfc02c80cb00e9 0xc006872102f2 0x9e01180170f2a)) (q (w 0xe402e8015001d 0x92200ac005084a 0x2b5c1c6833709ce 0x2aa017c0230836) (w 0xbe15b802f09f2 0x6dc25d82ad1339 0x15b41a8814d09e2 0xb201ac05f001a))) (q (q (w 0x342d680350052 0xbc00140298162 0x3e4010402d8046 0x942d08065009e) (w 0x8602f801300ae 0xcc08e83cd0fbd 0x28ac35f81910cfa 0xc00287131492)) (q (w 0x1ec15780190046 0x96006839d06a2 0x943f281790e41 0x2dbc0258021040e) (w 0x1641ce8047037a 0x1140068023029a 0x23c0054021800e 0x1f943898b6b0d3a))))) (q (q (q (q (w 0x8c001801300a6 0x140c4d787128017 0x14520852b0d3a 0x17c29e800d0046) (w 0xac41d38054800b 0x9c52482310d7a 0xa3440f80310e42 0x182c011835b0006)) (q (w 0x1403a80370fca 0x1c00680210016 0x242002c00d0516 0x109400a800f04ba) (w 0x35c00f89da8017 0x8fc422884b0156 0x10244fc869f0d3a 0x14f422084710a56))) (q (q (w 0x106c3c887810006 0x1e3c385800f8046 0x562a880050052 0x11dc385800f0059) (w 0x1a7428188470d3e 0x3400a807d16d6 0x3400e8003000a 0x743ca40038086)) (q (w 0x8c021800b0006 0xd3a001c005001a 0x140068003002e 0x2001c00d0516) (w 0x1c033802b00e2 0x6001805f0022 0x1602282510081 0x20b40a1803d0ae5)))) (q (q (q (w 0x2cb40b1800305da 0x1bfc1ea872106b6 0x143dd80870092 0x1c03380110026) (w 0x160018001105a 0x203c002801b0fa5 0x400380670022 0x2062002c05f0006)) (q (w 0x222000c0050002 0xc00087d70742 0x16000803f060e 0x1fe2003c04d0001) (w 0x19a433d842b00a2 0x20bc0ab81c70012 0x1f041b38019028a 0x11cc00382c30f7e))) (q (q (w 0x144098001103a 0xfc183805f0006 0xa2c00040058002 0x160018005100e) (w 0x4002803f060d 0xfc1838798800b 0x5c00180050002 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h64 h75 h76 h81 h91 h115 h120 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4136,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1512,Z2380,Z3566⟩,⟨(R u76 Z497 76),(R u101 (R u65 Z1698 65) 101),Z2687,Z3797⟩,⟨Z902,(R u37 Z1910 37),(R u121 Z2932 121),Z3959⟩,⟨(R u85 Z1157 85),Z2167,(R Z3260 u123 123),Z4065⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4157,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1540,(R (R Z2430 u79 79) u107 107),Z3632⟩,⟨(R u76 Z609 76),Z1753,(R u101 (R u85 Z2746 85) 101),Z3860⟩,⟨(R u91 Z967 91),(R u37 Z1970 37),(R u121 Z2979 121),(R Z3978 u79 79)⟩,⟨Z1219,(R u76 Z2269 76),(R u120 Z3304 120),Z4082⟩⟩,⟨⟨(R u76 Z184 76),Z1573,(R u57 Z2490 57),Z3689⟩,⟨Z717,(R (R (R Z1817 u67 67) u107 107) u115 115),Z2824,Z3885⟩,⟨(R u21 Z1052 21),Z2029,(R u57 Z3112 57),Z4011⟩,⟨(R u28 Z1290 28),Z2335,Z3331,Z4101⟩⟩,⟨⟨Z400,Z1636,Z2592,Z3742⟩,⟨Z793,Z1869,(R u120 Z2903 120),(R Z3940 u79 79)⟩,⟨(R u21 Z1085 21),(R u57 Z2080 57),Z3205,(R Z4032 u20 20)⟩,⟨(R u28 (R (R (R Z1415 u12 12) u20 20) u27 27) 28),Z2361,Z3491,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4141 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1518,Z2386,Z3582⟩,⟨(R u76 Z501 76),Z1723,(R u120 Z2691 120),Z3816⟩,⟨Z921,(R u101 Z1932 101),(R u121 Z2940 121),(R Z3964 u79 79)⟩,⟨(R u85 Z1168 85),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u120 Z3292 120),(R Z4069 u107 107)⟩⟩,⟨⟨⟨Z87,Z4161,Z87,Z87⟩,Z1544,(R Z2457 u44 44),Z3647⟩,⟨Z622,Z1760,(R Z2776 u56 56),Z3864⟩,⟨Z1019,(R u101 Z1986 101),Z3052,Z3983⟩,⟨(R u120 Z1223 120),(R u37 Z2285 37),(R u120 Z3308 120),Z4086⟩⟩,⟨⟨Z261,(R u91 Z1584 91),Z2553,Z3708⟩,⟨(R Z745 u11 11),Z1824,(R u120 Z2841 120),(R Z3900 u20 20)⟩,⟨(R u85 Z1062 85),(R u120 Z2047 120),(R u121 Z3137 121),(R Z4019 u20 20)⟩,⟨Z1305,Z2342,Z3341,Z4105⟩⟩,⟨⟨Z405,Z1648,(R Z2616 u59 59),Z3759⟩,⟨(R u76 Z816 76),(R u101 Z1889 101),(R u120 Z2907 120),Z3946⟩,⟨(R u85 Z1107 85),Z2135,Z3209,Z4037⟩,⟨Z1470,Z2367,Z3517,Z4123⟩⟩⟩,⟨⟨⟨⟨Z35,Z4146,Z35,Z35⟩,Z1529,Z2392,Z3608⟩,⟨Z505,Z1728,Z2700,Z3823⟩,⟨Z925,(R u101 Z1937 101),(R u121 Z2944 121),(R Z3969 u79 79)⟩,⟨Z1182,Z2261,Z3296,Z4073⟩⟩,⟨⟨Z141,Z1548,(R (R Z2461 u44 44) u64 64),Z3658⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1770,(R u120 Z2792 120),Z3874⟩,⟨Z1031,(R u101 Z1996 101),(R Z3099 u123 123),Z3993⟩,⟨(R u120 Z1228 120),(R u101 Z2310 101),Z3317,(R Z4090 u115 115)⟩⟩,⟨⟨Z287,(R u91 Z1597 91),(R Z2567 u58 58),Z3715⟩,⟨Z779,(R Z1843 u44 44),(R u120 Z2888 120),Z3906⟩,⟨(R u85 Z1073 85),(R u120 Z2054 120),Z3158,(R Z4023 u20 20)⟩,⟨(R Z1336 u92 92),Z2346,Z3420,Z4109⟩⟩,⟨⟨Z466,(R Z1657 u92 92),Z2649,Z3764⟩,⟨(R u76 Z821 76),(R u101 Z1894 101),(R u120 Z2911 120),Z3950⟩,⟨Z1128,(R (R Z2141 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),Z4041⟩,⟨(R u85 Z1482 85),Z2371,Z3524,(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4151 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1536,Z2400,Z3616⟩,⟨(R u76 (R u75 Z596 75) 76),Z1749,(R u37 (R u21 Z2720 21) 37),Z3835⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),(R u121 Z2975 121),(R Z3973 u79 79)⟩,⟨Z1214,(R u76 Z2265 76),Z3300,Z4078⟩⟩,⟨⟨Z180,Z1557,Z2484,Z3666⟩,⟨Z687,Z1782,Z2797,Z3880⟩,⟨(R Z1039 u92 92),Z2011,(R (R Z3103 u92 92) u123 123),Z4001⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2329,Z3322,Z4097⟩⟩,⟨⟨Z305,Z1609,Z2588,Z3721⟩,⟨Z786,Z1865,(R u120 Z2895 120),(R Z3911 u115 115)⟩,⟨(R u21 Z1079 21),Z2064,(R (R Z3180 u58 58) u64 64),(R (R Z4027 u20 20) u115 115)⟩,⟨(R u91 (R u75 Z1379 75) 91),Z2353,Z3458,(R Z4114 u107 107)⟩⟩,⟨⟨Z479,(R u37 (R u1 Z1672 1) 37),(R (R Z2673 u20 20) u56 56),Z3784⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1901 101),(R u57 Z2926 57),(R Z3954 u115 115)⟩,⟨(R u21 Z1142 21),Z2161,(R Z3237 u59 59),Z4045⟩,⟨Z1504,Z2375,Z3559,(R Z4132 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1513,Z2382,Z3568⟩,⟨(R u76 Z498 76),(R u101 (R u65 Z1703 65) 101),Z2688,Z3810⟩,⟨Z903,(R u37 Z1911 37),(R u121 Z2933 121),Z3960⟩,⟨(R u85 Z1159 85),Z2168,(R Z3262 u123 123),Z4066⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4158,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1541,(R (R Z2434 u79 79) u107 107),Z3635⟩,⟨(R (R u76 Z617 76) u92 92),Z1754,Z2753,Z3861⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u37 Z1972 37),(R u121 Z2980 121),(R Z3979 u79 79)⟩,⟨Z1220,(R Z2270 u107 107),(R u120 Z3305 120),(R Z4083 u107 107)⟩⟩,⟨⟨(R u76 Z185 76),(R Z1574 u27 27),(R (R Z2537 u81 81) u115 115),Z3690⟩,⟨Z719,Z1818,(R Z2829 u56 56),Z3886⟩,⟨(R u21 Z1057 21),(R Z2034 u56 56),(R u57 Z3117 57),Z4013⟩,⟨Z1296,Z2336,Z3333,Z4102⟩⟩,⟨⟨Z401,Z1640,Z2593,Z3746⟩,⟨Z797,Z1870,(R u120 Z2904 120),Z3941⟩,⟨(R u85 Z1103 85),(R u121 Z2096 121),Z3206,(R Z4033 u20 20)⟩,⟨(R u28 (R (R (R Z1418 u12 12) u20 20) u27 27) 28),Z2362,Z3501,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4142,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1519,Z2387,Z3583⟩,⟨Z502,Z1724,(R u120 Z2692 120),Z3820⟩,⟨Z922,(R u101 Z1933 101),(R u121 Z2941 121),(R Z3966 u79 79)⟩,⟨(R u85 Z1169 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3293,Z4070⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4165,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1545,(R (R Z2458 u44 44) u64 64),Z3652⟩,⟨Z630,Z1761,(R Z2777 u56 56),Z3866⟩,⟨Z1021,(R u101 Z1987 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3987⟩,⟨Z1225,(R u37 Z2290 37),Z3309,Z4087⟩⟩,⟨⟨Z262,(R u91 Z1586 91),(R Z2562 u58 58),Z3710⟩,⟨(R Z747 u11 11),Z1830,(R u120 Z2842 120),Z3901⟩,⟨(R u85 Z1064 85),Z2048,(R u121 Z3138 121),(R Z4020 u20 20)⟩,⟨(R Z1313 u58 58),Z2343,Z3351,Z4106⟩⟩,⟨⟨(R u1 Z411 1),(R Z1653 u92 92),(R Z2618 u59 59),Z3760⟩,⟨Z817,(R u101 Z1890 101),(R u120 Z2908 120),Z3947⟩,⟨(R u85 Z1109 85),(R (R Z2138 u44 44) u58 58),Z3210,Z4038⟩,⟨(R u85 Z1475 85),Z2368,Z3519,(R Z4124 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1530,Z2394,Z3613⟩,⟨(R u76 (R u75 Z592 75) 76),Z1729,(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨Z926,(R u101 Z1938 101),(R (R u121 Z2945 121) u123 123),(R Z3970 u79 79)⟩,⟨Z1196,(R u76 Z2262 76),Z3297,Z4074⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1550,Z2477,Z3661⟩,⟨Z671,Z1773,(R u120 Z2793 120),Z3875⟩,⟨(R Z1036 u92 92),(R u101 Z1997 101),(R (R Z3100 u92 92) u123 123),Z3995⟩,⟨Z1235,(R u101 Z2313 101),Z3318,Z4092⟩⟩,⟨⟨Z290,(R Z1603 u79 79),Z2583,Z3716⟩,⟨Z780,(R Z1844 u44 44),(R u120 Z2889 120),Z3907⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2056 120),Z3166,(R (R Z4024 u20 20) u107 107)⟩,⟨(R Z1337 u92 92),Z2347,Z3445,Z4111⟩⟩,⟨⟨Z469,(R Z1658 u92 92),Z2650,Z3775⟩,⟨(R u76 Z822 76),(R u101 Z1895 101),(R u57 Z2923 57),(R Z3951 u107 107)⟩,⟨Z1129,(R Z2142 u58 58),(R (R Z3233 u59 59) u64 64),Z4042⟩,⟨Z1496,Z2372,Z3525,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4152 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1537,Z2401,Z3618⟩,⟨(R u76 (R u75 Z598 75) 76),Z1750,(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨(R Z934 u81 81),(R u37 Z1961 37),(R u121 Z2976 121),(R (R Z3974 u79 79) u115 115)⟩,⟨(R u120 Z1215 120),Z2266,(R u120 Z3301 120),Z4079⟩⟩,⟨⟨(R u76 Z181 76),Z1562,Z2485,Z3668⟩,⟨Z694,Z1785,Z2804,Z3881⟩,⟨(R Z1040 u92 92),Z2016,Z3105,(R Z4003 u115 115)⟩,⟨(R u121 Z1268 121),Z2330,Z3325,Z4098⟩⟩,⟨⟨Z308,(R Z1630 u64 64),Z2589,Z3722⟩,⟨Z787,Z1866,(R u120 Z2896 120),Z3913⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),(R (R Z3181 u58 58) u64 64),(R Z4028 u20 20)⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2354,Z3460,Z4115⟩⟩,⟨⟨(R Z480 u12 12),(R u37 (R u1 Z1677 1) 37),(R u120 Z2684 120),Z3786⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z3955⟩,⟨(R u21 Z1144 21),Z2164,Z3247,Z4047⟩,⟨Z1507,Z2376,Z3560,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4139,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1515,Z2383,Z3569⟩,⟨(R u76 Z499 76),(R u101 (R u65 Z1704 65) 101),Z2689,Z3811⟩,⟨(R Z904 u20 20),(R u37 Z1913 37),(R u121 Z2934 121),(R Z3961 u79 79)⟩,⟨(R u85 Z1166 85),Z2169,(R Z3263 u123 123),Z4067⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4159,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1542,Z2435,Z3642⟩,⟨Z619,Z1756,Z2770,Z3862⟩,⟨Z1016,(R u37 Z1974 37),(R u121 Z2981 121),(R Z3980 u79 79)⟩,⟨(R u120 Z1221 120),Z2276,Z3306,(R Z4084 u107 107)⟩⟩,⟨⟨Z186,(R u91 Z1580 91),Z2541,Z3694⟩,⟨Z723,Z1819,(R Z2830 u56 56),Z3896⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2043 120),(R u57 Z3118 57),Z4015⟩,⟨(R u28 Z1300 28),Z2340,Z3337,Z4103⟩⟩,⟨⟨Z402,Z1646,Z2600,Z3756⟩,⟨(R u76 Z814 76),(R u37 Z1880 37),(R u120 Z2905 120),(R Z3943 u20 20)⟩,⟨(R u85 Z1104 85),(R (R Z2112 u73 73) u107 107),Z3207,Z4035⟩,⟨(R u28 (R (R (R Z1419 u12 12) u20 20) u27 27) 28),Z2365,Z3503,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4143,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1521,Z2388,Z3591⟩,⟨Z503,Z1726,Z2693,Z3821⟩,⟨Z923,(R u101 Z1934 101),(R u121 Z2942 121),(R Z3967 u79 79)⟩,⟨(R u85 Z1170 85),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3294,Z4071⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4166,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1546,(R Z2459 u64 64),Z3653⟩,⟨(R Z643 u5 5),Z1763,(R u120 Z2790 120),Z3868⟩,⟨Z1022,(R u101 Z1988 101),Z3090,Z3989⟩,⟨(R u120 Z1226 120),Z2299,(R u120 Z3310 120),Z4088⟩⟩,⟨⟨Z284,Z1588,(R Z2563 u58 58),Z3712⟩,⟨(R Z749 u11 11),(R Z1839 u44 44),(R Z2858 u115 115),Z3904⟩,⟨(R u85 Z1066 85),(R u120 Z2049 120),(R u121 Z3143 121),(R Z4021 u20 20)⟩,⟨Z1331,Z2344,Z3412,(R Z4107 u115 115)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1654 u92 92),(R Z2619 u59 59),Z3762⟩,⟨Z819,(R u101 Z1891 101),(R u120 Z2909 120),Z3948⟩,⟨(R u85 Z1110 85),(R Z2139 u44 44),Z3211,Z4039⟩,⟨(R u85 Z1478 85),Z2369,Z3521,(R Z4125 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4148 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1532,Z2395,Z3614⟩,⟨(R u76 (R u75 Z593 75) 76),Z1734,(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨Z929,(R u101 Z1939 101),(R u121 Z2973 121),(R (R Z3971 u79 79) u107 107)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2263,(R u120 Z3298 120),Z4076⟩⟩,⟨⟨(R u76 Z178 76),Z1551,Z2480,Z3663⟩,⟨Z678,Z1774,(R u120 Z2794 120),Z3876⟩,⟨(R Z1037 u92 92),(R u101 Z1998 101),(R (R Z3101 u92 92) u123 123),(R Z3997 u107 107)⟩,⟨(R u57 Z1242 57),(R u101 Z2317 101),Z3319,Z4093⟩⟩,⟨⟨Z291,Z1606,Z2586,Z3718⟩,⟨Z781,Z1848,(R u120 Z2891 120),(R Z3908 u107 107)⟩,⟨Z1076,(R u120 Z2057 120),Z3178,(R Z4025 u20 20)⟩,⟨(R Z1338 u92 92),Z2348,Z3446,Z4112⟩⟩,⟨⟨Z477,Z1659,Z2655,Z3776⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),(R u57 Z2924 57),Z3952⟩,⟨(R u21 Z1130 21),(R (R Z2143 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),(R Z4043 u115 115)⟩,⟨Z1500,Z2373,Z3546,(R Z4130 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4153 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1538,Z2411,Z3619⟩,⟨(R u76 (R u75 Z600 75) 76),Z1751,(R u101 (R u85 Z2742 85) 101),Z3858⟩,⟨Z936,(R u37 Z1962 37),(R u121 Z2977 121),(R Z3975 u79 79)⟩,⟨Z1216,(R u76 Z2267 76),Z3302,Z4080⟩⟩,⟨⟨(R u76 Z182 76),Z1563,Z2486,Z3670⟩,⟨Z697,Z1787,Z2806,Z3882⟩,⟨(R Z1041 u92 92),Z2020,(R u57 Z3106 57),Z4005⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2332,Z3327,Z4099⟩⟩,⟨⟨Z309,Z1634,Z2590,Z3724⟩,⟨Z791,Z1867,(R u120 Z2899 120),Z3915⟩,⟨(R u21 Z1081 21),(R u57 Z2070 57),(R (R Z3184 u58 58) u64 64),(R Z4029 u20 20)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2356,Z3463,Z4116⟩⟩,⟨⟨(R Z481 u12 12),(R u37 (R u1 Z1678 1) 37),(R u120 Z2685 120),Z3787⟩,⟨Z883,(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3956⟩,⟨(R u21 Z1145 21),Z2165,(R Z3258 u123 123),Z4048⟩,⟨Z1510,Z2377,Z3563,(R Z4134 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4140,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1516,Z2385,Z3570⟩,⟨(R u76 Z500 76),Z1712,(R u120 Z2690 120),Z3814⟩,⟨Z920,Z1931,(R u121 Z2939 121),(R (R Z3963 u20 20) u79 79)⟩,⟨(R u85 Z1167 85),(R (R Z2191 u44 44) u59 59),Z3291,Z4068⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4160,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1543,(R (R Z2456 u44 44) u64 64),Z3644⟩,⟨Z621,Z1758,Z2771,Z3863⟩,⟨Z1018,(R u101 Z1985 101),(R u121 Z2982 121),(R Z3981 u20 20)⟩,⟨Z1222,(R u37 Z2278 37),(R u120 Z3307 120),Z4085⟩⟩,⟨⟨(R u76 Z187 76),Z1583,Z2547,Z3707⟩,⟨Z727,Z1821,(R u120 Z2840 120),(R Z3897 u79 79)⟩,⟨(R u85 Z1060 85),(R u120 Z2045 120),(R u121 Z3132 121),(R Z4017 u20 20)⟩,⟨(R u28 Z1302 28),Z2341,Z3339,(R Z4104 u107 107)⟩⟩,⟨⟨Z404,Z1647,(R Z2615 u59 59),Z3758⟩,⟨(R u76 Z815 76),(R u37 (R Z1888 u5 5) 37),(R u120 Z2906 120),Z3944⟩,⟨(R u85 Z1106 85),Z2117,Z3208,Z4036⟩,⟨(R u21 Z1449 21),Z2366,Z3505,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z4145,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,Z1527,Z2389,Z3598⟩,⟨Z504,Z1727,(R Z2697 u115 115),Z3822⟩,⟨Z924,(R u101 Z1936 101),(R u121 Z2943 121),(R Z3968 u79 79)⟩,⟨Z1180,Z2260,(R u120 Z3295 120),(R Z4072 u115 115)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4167,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1547,(R (R Z2460 u44 44) u64 64),Z3656⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1765,(R u120 Z2791 120),Z3873⟩,⟨Z1028,(R u101 Z1995 101),Z3095,Z3990⟩,⟨(R u120 Z1227 120),(R u101 Z2304 101),Z3313,(R Z4089 u115 115)⟩⟩,⟨⟨Z285,(R u91 Z1592 91),(R Z2565 u58 58),Z3713⟩,⟨Z777,(R Z1842 u44 44),(R u120 Z2886 120),Z3905⟩,⟨(R u85 Z1068 85),(R u120 Z2051 120),(R u121 Z3144 121),(R Z4022 u20 20)⟩,⟨(R Z1335 u92 92),Z2345,Z3417,Z4108⟩⟩,⟨⟨Z459,(R Z1655 u92 92),Z2647,Z3763⟩,⟨(R u76 Z820 76),(R u101 Z1892 101),(R u120 Z2910 120),Z3949⟩,⟨(R u85 Z1111 85),(R (R Z2140 u44 44) u58 58),Z3231,(R Z4040 u107 107)⟩,⟨(R u85 Z1481 85),Z2370,Z3522,(R (R Z4126 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4149 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1533,Z2399,Z3615⟩,⟨(R u76 (R u75 Z595 75) 76),Z1735,(R u37 (R u21 Z2719 21) 37),Z3833⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),(R u121 Z2974 121),(R Z3972 u79 79)⟩,⟨Z1213,(R u76 Z2264 76),(R u120 Z3299 120),Z4077⟩⟩,⟨⟨Z179,Z1553,Z2482,Z3665⟩,⟨Z681,Z1775,(R u120 Z2795 120),Z3878⟩,⟨Z1038,(R u101 Z2000 101),(R (R Z3102 u92 92) u123 123),Z3999⟩,⟨(R Z1256 u27 27),Z2325,Z3321,Z4094⟩⟩,⟨⟨(R Z298 u69 69),(R u28 Z1607 28),Z2587,Z3719⟩,⟨Z785,Z1855,(R u120 Z2892 120),Z3909⟩,⟨(R u21 Z1077 21),Z2059,(R (R Z3179 u58 58) u64 64),(R Z4026 u20 20)⟩,⟨(R Z1340 u92 92),Z2349,Z3449,Z4113⟩⟩,⟨⟨Z478,(R u37 (R u1 Z1666 1) 37),Z2661,Z3780⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),(R u57 Z2925 57),Z3953⟩,⟨(R u21 Z1133 21),Z2147,(R (R Z3236 u59 59) u64 64),Z4044⟩,⟨Z1501,Z2374,Z3547,(R Z4131 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4156,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1539,Z2416,Z3620⟩,⟨(R u76 Z604 76),Z1752,(R u101 (R u85 Z2745 85) 101),Z3859⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1969 37),(R u121 Z2978 121),(R Z3976 u79 79)⟩,⟨(R u120 Z1217 120),(R u76 Z2268 76),Z3303,Z4081⟩⟩,⟨⟨Z183,Z1569,Z2487,Z3672⟩,⟨Z698,Z1788,Z2823,Z3883⟩,⟨(R u21 Z1045 21),Z2022,(R u57 Z3111 57),Z4006⟩,⟨Z1288,Z2333,Z3328,Z4100⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z1635,Z2591,Z3735⟩,⟨Z792,Z1868,(R u120 Z2902 120),Z3916⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),Z3204,(R Z4031 u20 20)⟩,⟨(R u28 Z1407 28),Z2358,Z3467,(R Z4117 u115 115)⟩⟩,⟨⟨(R u76 Z496 76),(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),Z3789⟩,⟨Z901,(R u37 Z1908 37),(R u121 Z2931 121),Z3958⟩,⟨(R u85 Z1156 85),Z2166,(R Z3259 u123 123),Z4049⟩,⟨Z1511,Z2379,Z3564,Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

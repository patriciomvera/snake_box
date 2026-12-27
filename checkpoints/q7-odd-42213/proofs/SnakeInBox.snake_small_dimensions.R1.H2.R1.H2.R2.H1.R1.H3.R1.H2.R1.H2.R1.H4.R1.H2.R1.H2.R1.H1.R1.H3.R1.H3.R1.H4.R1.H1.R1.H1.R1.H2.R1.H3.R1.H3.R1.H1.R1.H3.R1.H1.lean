import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2740172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (lf 8486322024707362447522) (lf 869299194305052832) (lf 59380406452260)) (node (node (lf 1384585) (lf 12080021539) (lf 1384585) (lf 1384585)) (lf 4058562945784431820814) (lf 1925327) (lf 130307497500845)) (node (node (lf 1228936) (lf 131953610063926) (lf 1228936) (lf 1228936)) (lf 32988905898004) (lf 14698602707) (lf 1859795)) (node (node (lf 15100813469) (lf 139654083887216) (lf 15100813469) (lf 15100813469)) (lf 103915996946589) (lf 69825498701915) (lf 1157564759124345024))) (node (node (node (lf 1409359877) (lf 100065222246416) (lf 1409359877) (lf 1409359877)) (lf 128104447385737) (lf 1459208065340948484) (lf 131407277777063)) (node (node (lf 927837190414786694) (lf 15435874339) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622097) (lf 15906611405) (lf 132507192058063)) (node (node (lf 33537051025429) (lf 15033172035) (lf 33537051025429) (lf 33537051025429)) (lf 1107989974220161190) (lf 423386199232135190) (lf 17114833147)) (node (lf 1859747) (lf 69823350956079) (lf 123710025195735) (lf 3277077))) (node (node (node (lf 2617319431) (lf 98966515908636) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 12027736546106338197510) (lf 132506789388457)) (node (node (lf 945853788618670227) (lf 13087604776) (lf 945853788618670227) (lf 945853788618670227)) (lf 106114751783057) (lf 16040714439) (lf 62129856716849)) (node (node (lf 122606352326807) (lf 125358687682646) (lf 122606352326807) (lf 122606352326807)) (lf 1548349) (lf 14967087323) (lf 141304224522429)) (node (lf 125906229469349) (lf 140200686117047) (lf 8265145767599913156766) (lf 3178801))) (node (node (node (lf 1122313) (lf 98966650126366) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 15638077637) (lf 62129722662957)) (node (node (lf 14429708439) (lf 125356405981236) (lf 14429708439) (lf 14429708439)) (lf 1466419) (lf 123709085573265) (lf 9445818464107209818288)) (node (node (lf 35736342732817) (lf 15772450916) (lf 35736342732817) (lf 35736342732817)) (lf 68723570745373) (lf 15101305051) (lf 9445881521099734106334)) (node (lf 56628540203047) (lf 35738356260913) (lf 1153045214564941984) (lf 3195211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 1153027620231053472) (lf 130307497435301)) (node (node (lf 918820095555379332) (lf 12885426211) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 5436448837) (lf 1957999)) (node (node (lf 50029859676187) (lf 13087801408) (lf 50029859676187) (lf 50029859676187)) (lf 12148162724) (lf 1802450) (lf 17114783975)) (node (lf 15100813457) (lf 7084401006900703232156) (lf 69825498701903) (lf 3162371))) (node (node (node (lf 2483200005) (lf 117657408552976) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 1876165) (lf 9076870068535266394278)) (node (node (lf 7674566190327676371080) (lf 1335403) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672361) (lf 1695823) (lf 132507191861423)) (node (node (lf 121506840682651) (lf 15435874371) (lf 121506840682651) (lf 121506840682651)) (lf 9076653868811560468630) (lf 999917328870719638) (lf 17114816699)) (node (lf 29139809902597) (lf 69823216705567) (lf 140202833862871) (lf 3178789))) (node (node (node (lf 4765048839) (lf 13087506460) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 15503909063) (lf 1925227)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 16040714383) (lf 62129789599792)) (node (node (lf 122608365592727) (lf 131955757547606) (lf 122608365592727) (lf 122608365592727)) (lf 33539064504349) (lf 14967070931) (lf 1153060609606779068)) (node (lf 125905692565637) (lf 105015911309471) (lf 53332690051153) (lf 3277119))) (node (node (node (lf 9731907719) (lf 13087522846) (lf 9731907719) (lf 9731907719)) (lf 15906349229) (lf 1044949476048404616) (lf 68726792429613)) (node (node (lf 100615985488019) (lf 131953475846196) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 123709085556881) (lf 1007667)) (node (node (lf 10805829789) (lf 15435915366) (lf 10805829789) (lf 10805829789)) (lf 106115557187765) (lf 14832853149) (lf 9445881518900173848766)) (node (lf 88859811120685952352403462) (lf 35738289143840) (lf 1859683) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 26391030824968) (lf 581699) (lf 1062975421309026468)) (node (node (lf 9961593105864873598982) (lf 1335363) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819226767) (lf 7315497029) (lf 69826572574799)) (node (node (lf 120407060603027) (lf 126456722931776) (lf 120407060603027) (lf 120407060603027)) (lf 34088551858214) (lf 1761367) (lf 16577781943)) (node (lf 1335331) (lf 1564735) (lf 52232909938719) (lf 3260675))) (node (node (node (lf 11074084997) (lf 15771762704) (lf 11074084997) (lf 11074084997)) (lf 385059) (lf 13758931077) (lf 9076870067985174806694)) (node (node (lf 7674638256168252833928) (lf 16912449571) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 6375989319) (lf 140203773255855)) (node (node (lf 990879889489084556) (lf 1925315) (lf 990879889489084556) (lf 990879889489084556)) (lf 8254906427) (lf 9076798001593970114710) (lf 68726792364093)) (node (lf 55528894275589) (lf 69823216607263) (lf 140202833862815) (lf 3227943))) (node (node (node (lf 13355786375) (lf 126454307012636) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 118211393151111) (lf 1007723)) (node (node (lf 47832447049751) (lf 138549740404776) (lf 47832447049751) (lf 47832447049751)) (lf 106114751733905) (lf 53331750412305) (lf 132507192074417)) (node (node (lf 8191210140627843072142) (lf 126458870415456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738221977629) (lf 9224371956933029675162) (lf 69827243663455)) (node (lf 8412526037914533249156) (lf 140200551833775) (lf 123710025212065) (lf 3227973))) (node (node (node (lf 11342520455) (lf 126454441230366) (lf 11342520455) (lf 11342520455)) (lf 3288719399) (lf 630851) (lf 139104396091621)) (node (node (lf 118208171532423) (lf 12214362166) (lf 118208171532423) (lf 118208171532423)) (lf 12148170899) (lf 132506252353681) (lf 67076786634802)) (node (node (lf 10805829777) (lf 139653412798566) (lf 10805829777) (lf 10805829777)) (lf 139100906021045) (lf 139103322218701) (lf 141304359002305)) (node (lf 100616656707719) (lf 106115691421873) (lf 8634112179769926238370) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 86871082516496) (lf 1335443) (lf 1335443)) (lf 97318121824393) (lf 1630403) (lf 60480052543558)) (node (node (lf 113811198713999) (lf 15033172003) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 981886983952629915) (lf 138551351017536) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015642742935) (lf 5839052823) (lf 8389615707)) (node (lf 811043) (lf 35738356211759) (lf 69825364418591) (lf 3178761))) (node (node (node (lf 13221798021) (lf 86871887822876) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 56630687948871) (lf 16175145191)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 91882494649641645491191824) (lf 14966989007) (lf 9372022478413690945710)) (node (node (lf 3468267126628559306766) (lf 16913031292) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 12685107355) (lf 6376104027) (lf 563017030879117372)) (node (lf 99517413531813) (lf 106115691405471) (lf 140202699579599) (lf 3244331))) (node (node (node (lf 11208417415) (lf 139648446742556) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 14027382981) (lf 2056427)) (node (node (lf 12282159251) (lf 12080144436) (lf 12282159251) (lf 12282159251)) (lf 7084346957107568115856) (lf 15101206735) (lf 132506789224625)) (node (node (lf 53328528793629) (lf 138553498501216) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311901) (lf 68725718605853) (lf 69827176415294)) (node (lf 56628003282983) (lf 9371810785588751548590) (lf 123709890896033) (lf 3211591))) (node (node (node (lf 1122437) (lf 138549069316126) (lf 1122437) (lf 1122437)) (lf 3154436111) (lf 1794253) (lf 139104396091565)) (node (node (lf 10805764233) (lf 125356540198966) (lf 10805764233) (lf 10805764233)) (lf 1482805) (lf 12470404365078690807826) (lf 2023603)) (node (node (lf 123705863954577) (lf 16913358972) (lf 123705863954577) (lf 123705863954577)) (lf 139101174472885) (lf 14832738461) (lf 141304224686305)) (node (lf 127005875364007) (lf 141300197744801) (lf 59380406698052) (lf 3277149))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 8486285992611741450374) (lf 1153027620231151792) (lf 130307766132933)) (node (node (lf 24740957921293) (lf 12080930868) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 1794243) (lf 8855504637150434525356)) (node (node (lf 10738647176) (lf 138550679928886) (lf 10738647176) (lf 10738647176)) (lf 103915996995749) (lf 14430134419) (lf 1859763)) (node (node (lf 123705863938193) (lf 139654889193596) (lf 123705863938193) (lf 123705863938193)) (lf 139100905971885) (lf 53332690034719) (lf 1157564759124213952))) (node (node (node (lf 2483101701) (lf 105562780467216) (lf 2483101701) (lf 2483101701)) (lf 128104984289417) (lf 1679557) (lf 128108608413863)) (node (node (lf 927837191354310790) (lf 15436374118) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446959) (lf 14832738445) (lf 132507192058031)) (node (node (lf 51129505521685) (lf 15033983072) (lf 51129505521685) (lf 51129505521685)) (lf 1107989974220161174) (lf 135804653068487) (lf 16980599003)) (node (lf 1351717) (lf 69823350956063) (lf 140202833862875) (lf 3227927))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 14430101703) (lf 15638241449)) (node (node (lf 29139004465171) (lf 117659019165736) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607919) (lf 13893165199) (lf 62129722499121)) (node (node (lf 122608365609119) (lf 126458199326806) (lf 122608365609119) (lf 122608365609119)) (lf 35738222026805) (lf 14832853203) (lf 139104127525053)) (node (lf 125905424130181) (lf 106115691307167) (lf 9371954918371161129118) (lf 3178813))) (node (node (node (lf 22541129293831) (lf 100066161770526) (lf 22541129293831) (lf 22541129293831)) (lf 11611185293) (lf 15637979273) (lf 68727060930637)) (node (node (lf 12282159239) (lf 126455917625396) (lf 12282159239) (lf 12282159239)) (lf 3691421747) (lf 15101206733) (lf 9445818464106941382832)) (node (node (lf 53328528777233) (lf 131956697071716) (lf 53328528777233) (lf 53328528777233)) (lf 95507501207548606221221916) (lf 139103322218715) (lf 9445881521099734106302)) (node (lf 56628540137479) (lf 35738221944865) (lf 9445746397716005126304) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 26391030841380) (lf 1153027620096835744) (lf 1062977070778040516)) (node (node (lf 918828891648401540) (lf 12886237248) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 6241787981) (lf 69826572574823)) (node (node (lf 87421711769747) (lf 117660629778496) (lf 87421711769747) (lf 87421711769747)) (lf 103366241173668) (lf 1720516) (lf 17114783959)) (node (lf 15101075617) (lf 9298023808194401697964) (lf 53332689936415) (lf 3187075))) (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (lf 1044928033423917192) (lf 1613957) (lf 8781695141208057757862)) (node (node (lf 7674638247921714299016) (lf 1925283) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605713) (lf 5436465223) (lf 140203773452495)) (node (node (lf 121508719730843) (lf 15436636262) (lf 121508719730843) (lf 121508719730843)) (lf 4228358203) (lf 1108007568553951382) (lf 2072701)) (node (lf 55528894308389) (lf 34638307647519) (lf 123710025162911) (lf 3227941))) (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 14430036103) (lf 893035)) (node (node (lf 30238650327059) (lf 11275165736) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766673) (lf 8781650092566125265038) (lf 62129655382064)) (node (node (lf 8191075032088930599054) (lf 138552827412566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723570860085) (lf 16846151899) (lf 1139548160517701820)) (node (lf 125906229436549) (lf 140200551866551) (lf 6510338129) (lf 3350935))) (node (node (node (lf 9731907719) (lf 117658348077086) (lf 9731907719) (lf 9731907719)) (lf 15906218125) (lf 127556637982856) (lf 110016382146554406048989228)) (node (node (lf 118208171532435) (lf 138550545711156) (lf 118208171532435) (lf 118208171532435)) (lf 3691405331) (lf 16175079633) (lf 811091)) (node (node (lf 88521357631633) (lf 15772467302) (lf 88521357631633) (lf 88521357631633)) (lf 106115557187741) (lf 15101305037) (lf 9408965512754617893054)) (node (lf 100617059377319) (lf 292768064666468384) (lf 6913040483) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 680003) (lf 1062977070777794724)) (node (node (lf 87420906365063) (lf 1597603) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 7315628109) (lf 69826572574767)) (node (node (lf 102815008776339) (lf 12885778496) (lf 102815008776339) (lf 102815008776339)) (lf 34088551858198) (lf 5839151175) (lf 16577650871)) (node (lf 303139) (lf 35738356244535) (lf 69825364451359) (lf 3293443))) (node (node (node (lf 13221568645) (lf 131951059927056) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 125907840311429) (lf 132506789404901)) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (lf 62125695639569) (lf 7449731143) (lf 9372026984762366017742)) (node (node (lf 990895282853224602) (lf 16107044931) (lf 990895282853224602) (lf 990895282853224602)) (lf 4501284810151336230938) (lf 794711) (lf 68727664902236)) (node (lf 88253503491431971867082756) (lf 96111964126363120197550110) (lf 140202699612375) (lf 3309863))) (node (node (node (lf 10134610055) (lf 15771861020) (lf 10134610055) (lf 10134610055)) (lf 7315234853) (lf 127007486173319) (lf 1941739)) (node (node (lf 47832446984199) (lf 139649252048936) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607913) (lf 62128917192781) (lf 141303419347177)) (node (node (lf 1318945) (lf 15033262176) (lf 1318945) (lf 1318945)) (lf 68723839311925) (lf 1810525) (lf 69827243663423)) (node (lf 8412526040113556504708) (lf 140200551833759) (lf 141302345490641) (lf 3260741))) (node (node (node (lf 9731907717) (lf 10604077086) (lf 9731907717) (lf 9731907717)) (lf 4228259887) (lf 12175328519692063703106) (lf 132507057823949)) (node (node (lf 118209782210711) (lf 13087719478) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 8855446076609906966672) (lf 2056439)) (node (node (lf 12953329823) (lf 16107044971) (lf 12953329823) (lf 12953329823)) (lf 139100906021021) (lf 123709890863261) (lf 141304358904033)) (node (lf 127005875314855) (lf 106115691421857) (lf 1876069) (lf 3277139)))) (node (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (lf 128104984289447) (lf 1728707) (lf 60480052543526)) (node (node (lf 113810124955783) (lf 15033720928) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622121) (lf 14832738501) (lf 110621361578709332567638062)) (node (node (lf 981886983818403986) (lf 139650862661696) (lf 981886983818403986) (lf 981886983818403986)) (lf 135802505322647) (lf 52232641470535) (lf 8389615675)) (node (lf 1351843) (lf 35738356211743) (lf 69825364353055) (lf 3326217))) (node (node (node (lf 882795696314450053) (lf 10469269532) (lf 882795696314450053) (lf 882795696314450053)) (lf 1925293) (lf 56630151012359) (lf 132506789404841)) (node (node (lf 12013723795) (lf 100066832859176) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 16040730831) (lf 1974385)) (node (node (lf 105014166282395) (lf 17046683715) (lf 105014166282395) (lf 105014166282395)) (lf 16845873339) (lf 6241869907) (lf 68726725247036)) (node (lf 95119098552453) (lf 140200686117051) (lf 122609976598687) (lf 3260715))) (node (node (node (lf 13355901063) (lf 10603487262) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 15637995717) (lf 1941613)) (node (node (lf 14429642899) (lf 13087703092) (lf 14429642899) (lf 14429642899)) (lf 8855301943827497320616) (lf 16174948559) (lf 9445818464107210014928)) (node (node (lf 35736342749201) (lf 139653010145376) (lf 35736342749201) (lf 35736342749201)) (lf 33538661785629) (lf 68725987057693) (lf 69826371108926)) (node (lf 30239321546759) (lf 9371810785588751483038) (lf 141302345474209) (lf 3293511))) (node (node (node (lf 11342520453) (lf 139648580960286) (lf 11342520453) (lf 11342520453)) (lf 7449468967) (lf 1925325) (lf 132507057627309)) (node (node (lf 10738647176) (lf 126456051843126) (lf 10738647176) (lf 10738647176)) (lf 32988906012708) (lf 1761491) (lf 2056419)) (node (node (lf 123708011454623) (lf 17046683755) (lf 123708011454623) (lf 123708011454623)) (lf 106115557073053) (lf 16980353181) (lf 141304224686273)) (node (lf 127005338427527) (lf 106115557105825) (lf 59380406698020) (lf 3211615))))) (node (node (node (node (node (lf 286727) (lf 3342701) (lf 286727) (lf 286727)) (lf 8486322024707295297670) (lf 1153027620231151776) (lf 130307766132901)) (node (node (lf 86321394720901) (lf 12214255651) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 1925339) (lf 9298240007368015970476)) (node (node (lf 1310856) (lf 139650191573046) (lf 1310856) (lf 1310856)) (lf 103366241173668) (lf 14698569875) (lf 1728691)) (node (lf 123708011454621) (lf 139100905971869) (lf 69825498701911) (lf 1157564758318907584))) (node (node (node (lf 4630585349) (lf 9664225296) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 15369609413) (lf 131407143297191)) (node (node (lf 1187857) (lf 876579) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 15906480269) (lf 140203907735759)) (node (node (lf 51131384602653) (lf 15301640259) (lf 51131384602653) (lf 51131384602653)) (lf 1107986125593821334) (lf 122609976533143) (lf 16980598971)) (node (lf 29140078370853) (lf 34638576148511) (lf 123710025195679) (lf 3277079))) (node (node (node (lf 2617434119) (lf 105563585773596) (lf 2617434119) (lf 2617434119)) (lf 1925307) (lf 15503843527) (lf 16175145129)) (node (node (lf 29139004465157) (lf 123156577386536) (lf 29139004465157) (lf 29139004465157)) (lf 132503030849681) (lf 16040845519) (lf 62129789829200)) (node (node (lf 105014031999119) (lf 14362173526) (lf 105014031999119) (lf 105014031999119)) (lf 35738222026781) (lf 16846135515) (lf 1153060609606910172)) (node (lf 99517413499013) (lf 140200686117039) (lf 9371950412022486253726) (lf 3277117))) (node (node (node (lf 22541129293829) (lf 105563719991326) (lf 22541129293829) (lf 22541129293829)) (lf 15906218149) (lf 127557309087940) (lf 68727060930605)) (node (node (lf 14429642887) (lf 12080472116) (lf 14429642887) (lf 14429642887)) (lf 3959857203) (lf 16174948557) (lf 9445818463007429755056)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 95509714830349899919622172) (lf 123709890977949) (lf 9445881521099733975230)) (node (lf 88858040197222780681601030) (lf 292768064666468384) (lf 1153045214564843680) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 22542538801160) (lf 1597507) (lf 1062977070778040484)) (node (node (lf 918828892453732493) (lf 548899) (lf 918828892453732493) (lf 918828892453732493)) (lf 11745419407) (lf 7315529805) (lf 62129856897103)) (node (node (lf 102815008792731) (lf 123158187999296) (lf 102815008792731) (lf 102815008792731)) (lf 12617949348) (lf 14765670596) (lf 17114783927)) (node (lf 123708011454609) (lf 9298023808194401632412) (lf 69825498701855) (lf 3227907))) (node (node (node (lf 4630814725) (lf 125353990062096) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957384) (lf 15369543813) (lf 9076843046387410583718)) (node (node (lf 7674638256168252850316) (lf 16107044899) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446957) (lf 6376005711) (lf 140203773452463)) (node (node (lf 121508719763613) (lf 1925187) (lf 121508719763613) (lf 121508719763613)) (lf 4094124083) (lf 1108003719927611542) (lf 68727732019293)) (node (lf 55528088969221) (lf 69823216672815) (lf 140202833862863) (lf 3309861))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 15503777927) (lf 909419)) (node (node (lf 47832446984211) (lf 15771959336) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 1712209) (lf 141303419363565)) (node (node (lf 8191210140627843104918) (lf 139652339056726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 14967070875) (lf 1153060608667254972)) (node (lf 6641602578041397330052) (lf 140200551866527) (lf 436900847076114464) (lf 3178821))) (node (node (node (lf 11342520455) (lf 123155906297886) (lf 11342520455) (lf 11342520455)) (lf 8707709976289488437388) (lf 127557309087880) (lf 110016824881924623630434348)) (node (node (lf 118209782145171) (lf 139650057355316) (lf 118209782145171) (lf 118209782145171)) (lf 12282405043) (lf 15101206673) (lf 811059)) (node (node (lf 106113677910173) (lf 131956831289446) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 16980386013) (lf 141304359002353)) (node (lf 96218610196615) (lf 35738289045536) (lf 106993846205060452603936802) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 811075) (lf 1892455)) (node (node (lf 113809185431687) (lf 14362001443) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 14027432133) (lf 69826438291535)) (node (node (lf 120407194820755) (lf 15772155968) (lf 120407194820755) (lf 120407194820755)) (lf 30239925518358) (lf 6376054855) (lf 2056315)) (node (lf 319523) (lf 35738356244511) (lf 69825364418639) (lf 3326211))) (node (node (node (lf 11074117765) (lf 138548129792016) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 15369543813) (lf 15638257893)) (node (node (lf 1543675923) (lf 17046683683) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 990895282853224588) (lf 16107724912) (lf 990895282853224588) (lf 990895282853224588)) (lf 12819341499) (lf 23086235734) (lf 68727664902204)) (node (lf 88255274378863047984037892) (lf 96114251527134608856825886) (lf 122610245099679) (lf 3162411))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 127008023044231) (lf 1958123)) (node (node (lf 10256777031044682629126) (lf 100067638165556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 132503030800529) (lf 62128917192721) (lf 141303419347153)) (node (node (lf 18144022470673) (lf 15772418144) (lf 18144022470673) (lf 18144022470673)) (lf 35738221912093) (lf 68725987057755) (lf 69827176546398)) (node (lf 1368103) (lf 140200551768223) (lf 141302345490593) (lf 3293509))) (node (node (node (lf 9731907717) (lf 15771877406) (lf 9731907717) (lf 9731907717)) (lf 7449485359) (lf 1695949) (lf 132507057823917)) (node (node (lf 118209782145159) (lf 117659958689846) (lf 118209782145159) (lf 118209782145159)) (lf 12282388627) (lf 1728595) (lf 2023651)) (node (node (lf 15100813471) (lf 16108052592) (lf 15100813471) (lf 15100813471)) (lf 106115557138605) (lf 139103322218653) (lf 141304358904001)) (node (lf 127004935774343) (lf 141300197744829) (lf 59930162520101) (lf 3211609)))) (node (node (node (node (lf 873787397950718084) (lf 92368640737296) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 1859779) (lf 56631426072614)) (node (node (lf 783713206245908614) (lf 15301640227) (lf 783713206245908614) (lf 783713206245908614)) (lf 26941189333009) (lf 15906480325) (lf 110621361574202983892762670)) (node (node (lf 981886983952621714) (lf 14362001475) (lf 981886983952621714) (lf 981886983952621714)) (lf 135801968320663) (lf 52232641470487) (lf 8523833435)) (node (lf 1368227) (lf 69823350956087) (lf 105784551419033653416149022) (lf 3293455))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 56630687883271) (lf 15638257833)) (node (node (lf 12013756563) (lf 105564391079976) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 14027448463) (lf 62129856946257)) (node (node (lf 88521357582479) (lf 17047249022) (lf 88521357582479) (lf 88521357582479)) (lf 12819325083) (lf 6376087635) (lf 139105067180221)) (node (lf 125905692598437) (lf 106115691372719) (lf 140202699579551) (lf 3309867))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 13356277897) (lf 68727060930661)) (node (node (lf 10671546503) (lf 117659824472116) (lf 10671546503) (lf 10671546503)) (lf 8855234388183685070992) (lf 14027448465) (lf 9445818464107210014896)) (node (node (lf 53328528793617) (lf 126459138850916) (lf 53328528793617) (lf 53328528793617)) (lf 68723570810925) (lf 68725718491165) (lf 572024230268092478)) (node (lf 56628540153895) (lf 9371806279240076607646) (lf 1153045214564942032) (lf 3342663))) (node (node (node (lf 11342585993) (lf 11274616867) (lf 11342585993) (lf 11342585993)) (lf 4228243471) (lf 1695939) (lf 139104127590605)) (node (node (lf 10738647176) (lf 12214689846) (lf 10738647176) (lf 10738647176)) (lf 32988906012692) (lf 1794259) (lf 2056403)) (node (node (lf 10805813393) (lf 17047576702) (lf 10805813393) (lf 10805813393)) (lf 139101174472877) (lf 9298167940976811278492) (lf 141304224555201)) (node (lf 127005875298439) (lf 141300197728417) (lf 55531914428452) (lf 3318163))))) (node (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (lf 1384489) (lf 9445602264933595480224) (lf 128108474179749)) (node (node (lf 95118293082253) (lf 12215148598) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 1053962173398220994) (lf 9298226494919463764140)) (node (node (lf 32437673631771) (lf 12885450816) (lf 32437673631771) (lf 32437673631771)) (lf 12617949362) (lf 14765670596) (lf 1126035161941164210)) (node (lf 12953329809) (lf 139100905906333) (lf 53332690001951) (lf 1157563658807279808))) (node (node (node (lf 4630618117) (lf 13087408144) (lf 4630618117) (lf 4630618117)) (lf 1044931881915957412) (lf 13758931077) (lf 9076870068535266394310)) (node (node (lf 1771031555610981269512) (lf 1925155) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 26941055115281) (lf 8707854109071898083468) (lf 140203907735727)) (node (node (lf 51131384569877) (lf 15302418532) (lf 51131384569877) (lf 51131384569877)) (lf 1107989974220062870) (lf 1108007568553951430) (lf 17114816731)) (node (lf 55528357437477) (lf 69823216705591) (lf 123710025162959) (lf 3326231))) (node (node (node (lf 4764917767) (lf 10469531676) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 13893165191) (lf 1080992019110461608)) (node (node (lf 1243008891726479364) (lf 125355600674856) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 106114751766697) (lf 14966972559) (lf 62129789829168)) (node (node (lf 122606218043535) (lf 15772336214) (lf 122606218043535) (lf 122606218043535)) (lf 68723839311931) (lf 14832853147) (lf 1153060609606910140)) (node (lf 125906229502117) (lf 140200686117023) (lf 1843297) (lf 3211583))) (node (node (node (lf 1188959098322862084) (lf 10603749406) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12684992653) (lf 114362498449544) (lf 68726792429645)) (node (node (lf 14429905047) (lf 15772057652) (lf 14429905047) (lf 14429905047)) (lf 3557187603) (lf 132506252353741) (lf 1007715)) (node (node (lf 53330676293649) (lf 139653278580836) (lf 53330676293649) (lf 53330676293649)) (lf 95509714816837451367415836) (lf 16980353243) (lf 9445881521099197104318)) (node (lf 88859811084653856798556166) (lf 35738289143856) (lf 1153045214430625952) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (lf 26391030841352) (lf 565315) (lf 1044961022799544484)) (node (node (lf 918828892453707908) (lf 1597475) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 6241755205) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 125357211287616) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 1802436) (lf 16577781975)) (node (lf 8265006124671624773776) (lf 9298010295745849426076) (lf 69825364451415) (lf 3252619))) (node (node (node (lf 9463472261) (lf 126453501706256) (lf 9463472261) (lf 9463472261)) (lf 1044931881915941000) (lf 15369609413) (lf 9076870068535266164902)) (node (node (lf 7674638256168252850312) (lf 16107462768) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416572945) (lf 7449747535) (lf 131407143362735)) (node (node (lf 846764701413228684) (lf 1597547) (lf 846764701413228684) (lf 846764701413228684)) (lf 4228341811) (lf 1108007568553853078) (lf 68727732019261)) (node (lf 55528894341157) (lf 69823216672799) (lf 123710025097375) (lf 3211559))) (node (node (node (lf 11208302727) (lf 125354795368476) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 127008023109831) (lf 876643)) (node (node (lf 30238650327047) (lf 131952670539816) (lf 30238650327047) (lf 30238650327047)) (lf 132503030833297) (lf 62128917192783) (lf 132507192107185)) (node (node (lf 8191210140627843104910) (lf 125359358771296) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738221977645) (lf 14698569883) (lf 2089087)) (node (lf 8412490009117514285188) (lf 105015642808479) (lf 141302345490653) (lf 3195205))) (node (node (node (lf 1122439) (lf 125354929586206) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 127557309071496) (lf 110016824868412175078228012)) (node (node (lf 100615985488007) (lf 105565330604086) (lf 100615985488007) (lf 100615985488007)) (lf 12550840499) (lf 16174948497) (lf 679987)) (node (node (lf 123705863954589) (lf 138553901154406) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 15101304989) (lf 141304359002337)) (node (lf 127005338443943) (lf 35738154827808) (lf 15504023779) (lf 3293521)))) (node (node (node (node (lf 1597575) (lf 85771570872336) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 1614019) (lf 61029808365639)) (node (node (lf 113810124972175) (lf 14362632278) (lf 113810124972175) (lf 113810124972175)) (lf 8781505959783715618958) (lf 14832771277) (lf 69826438291503)) (node (node (lf 981871590655615122) (lf 131954281152576) (lf 981871590655615122) (lf 981871590655615122)) (lf 34088551759894) (lf 6376054807) (lf 8523849851)) (node (lf 417827) (lf 69823350956091) (lf 52232641437727) (lf 3350935))) (node (node (node (lf 13221601413) (lf 139647641436176) (lf 13221601413) (lf 13221601413)) (lf 1417379) (lf 1630279) (lf 128108608659625)) (node (node (lf 5570207763) (lf 17046986878) (lf 5570207763) (lf 5570207763)) (lf 91882494582086001678942224) (lf 14027448519) (lf 9372026984762365821102)) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (lf 12685107379) (lf 1794139) (lf 68727664771132)) (node (lf 88255274414894044026257412) (lf 106115691405495) (lf 140202699612319) (lf 3195179))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 3984766962290204639244) (lf 8486466157489704943750) (lf 1925347)) (node (node (lf 10671546515) (lf 105565196386356) (lf 10671546515) (lf 10671546515)) (lf 132504104607889) (lf 12396644407632502292496) (lf 141303419314353)) (node (node (lf 35736342749213) (lf 131956428636256) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311917) (lf 53332555816989) (lf 69827176546366)) (node (lf 30239724216359) (lf 7084410014100092207262) (lf 141302345474257) (lf 3342661))) (node (node (node (lf 11342520453) (lf 131951999451166) (lf 11342520453) (lf 11342520453)) (lf 4228243495) (lf 1679555) (lf 139104396091597)) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 6863008549520194945170) (lf 6107619411) (lf 2023635)) (node (node (lf 106113677910161) (lf 16912449643) (lf 106113677910161) (lf 106113677910161)) (lf 106115557138589) (lf 16980353229) (lf 141304358772929)) (node (lf 100617059360903) (lf 106115691323553) (lf 59930162274341) (lf 3178845)))) (node (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 1613893) (lf 60480052314150)) (node (node (lf 927828394321764486) (lf 15302156388) (lf 927828394321764486) (lf 927828394321764486)) (lf 62125695688745) (lf 13758931085) (lf 140203907735783)) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (lf 855784546461073558) (lf 52232641372183) (lf 8523833403)) (node (lf 1466531) (lf 35738356146207) (lf 105785658228184424664121374) (lf 3178773))) (node (node (node (lf 1543577607) (lf 92369446043676) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 12027664488512300269574) (lf 16175145189)) (node (node (lf 14161240211) (lf 11274838056) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 14966972615) (lf 62129856946225)) (node (node (lf 105014166282391) (lf 123159664394326) (lf 105014166282391) (lf 105014166282391)) (lf 9224227824150620029082) (lf 4501428942933745877018) (lf 141304224653533)) (node (lf 99517145063557) (lf 106115691372703) (lf 140202699514015) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 92369580261406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 15637995657) (lf 62129722662989)) (node (node (lf 12282224791) (lf 123157382692916) (lf 12282224791) (lf 12282224791)) (lf 8855301943827497320592) (lf 132506252353743) (lf 8892402629997261095088)) (node (node (lf 53330676293663) (lf 15301697636) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810909) (lf 12839366271999406604316) (lf 140203773386943)) (node (lf 56627600613383) (lf 1581121) (lf 1013431976714698912) (lf 3162443))) (node (node (node (lf 1187977) (lf 11275624488) (lf 1187977) (lf 1187977)) (lf 7449600047) (lf 1794255) (lf 139104127590573)) (node (node (lf 1310870) (lf 15772074038) (lf 1310870) (lf 1310870)) (lf 29140413874196) (lf 1728659) (lf 2056371)) (node (node (lf 12953329821) (lf 138554572243056) (lf 12953329821) (lf 12953329821)) (lf 139101174472861) (lf 1826911) (lf 141303419248833)) (node (lf 6715398561535624495238) (lf 141300197630113) (lf 486444291670442020) (lf 3309923))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x55c4c2c39b07d1 0x242c299890c930f 0x23d429988f69313 0xc7c37c83269317) (w 0xc9e1768322863f 0xebc4c6c7170eb1 0xeec1e28246931f 0x264e3bb85e69323)) (q (w 0xc1a4cac49f0115 0x16e4293499786ee 0x1bb418a49998e16 0x16344c7499b8c3a) (w 0xeb40eb8310933b 0x1ea43dc81b50466 0x1e243c6878b0f1e 0x1c0c314499f8012))) (q (q (w 0x1a2c3ab49a18df2 0x23c04a80aa9347 0x1bf43b04095890e 0xce408e49a58dee) (w 0xc4a4d3c131026a 0x26ae3ac89a98dd2 0x26b62d785a5090d 0x1d144d7c6fd0a11)) (q (w 0x26ce17183129363 0x1c843a249b581a2 0x26e6385852a936f 0x1c5c39b49bb81c2) (w 0x35c06e801c937b 0x14a437b852e937f 0x14be2d384430a53 0x1bf44e0c42b0a15)))) (q (q (q (w 0x27160ba81029387 0xee61dc83c3048d 0x18621e1c1730205 0x1dc43a449c78bd6) (w 0x20543f049c98e42 0x62c0b9886c9397 0x17724e7c103139b 0x1c843a449d189d6)) (q (w 0x27561bc89c893a7 0x16c44ebc7770bc1 0xe0c3a449d982f6 0x24324edc76f0e42) (w 0x5d443249cf939e 0x273e08189cf0316 0xc7a4eec44b00bd 0xf4c19149df87a6))) (q (q (w 0x190c48749e18e1a 0x190c30549e3917a 0x279e224852c93cb 0x141a4f4c5ab0a55) (w 0x1c843a349eb8846 0x27be225852893db 0x274a4f8c39d0eb1 0x5fc41c49f38ede)) (q (w 0x27de0dc824693eb 0x91a4fcc6f9060d 0x9e418849fb858e 0x108c287427d84fa) (w 0x27fe169840a93fb 0xbfa500c4eb0bcd 0x15fc2e64a0385c6 0x281e2de8528940b))))) (q (q (q (q (w 0x1f9a504c6ff0e8d 0x8cc23987bd0ffa 0x283617883069417 0x72507c2d30805) (w 0xde43a44a118896 0x5cc1e384089427 0x285e1a08748942b 0x1efe11987970f7d)) (q (w 0xc8a50cc4fb0a11 0x7c418f4a1b8e1a 0x6e44c88402943b 0x1bb42fe4a1f86f2) (w 0x288e1c287489443 0x3f24ddc5bd1375 0x20443d14a2582d2 0x289e2bd85088f47))) (q (q (w 0x11b2514c16910bd 0x1e9a515c46b092a 0x96412347a78f2e 0x28be225852c945b) (w 0x108c518c5790a1d 0x28d61c283069467 0x235a51bc3cb048d 0x284251cc8df0316)) (q (w 0x62c4854a118832 0x5fc4864a3b927e 0x5a44364a3d8302 0x6741154a3f8302) (w 0x60407e4a418336 0x29162d585289487 0xc92523c71d0eb1 0x1542524c6f70e0a)))) (q (q (q (w 0x1ef41194a4b8e46 0x29362a985e68f7b 0x293e0ba85b10bc9 0x294619a828b07b9) (w 0x294e31e81f50459 0x121a52ac4c10d71 0x179c25f85410936 0x4442a84a578bca)) (q (w 0xb4c20441118a0a 0x29660bf81048a0b 0x21a642e88690039 0x296e07080e501b6) (w 0x225c48f89bf10d5 0x1c4c19249bf94b6 0x29760ce819f110e 0x7251ac2ed1469))) (q (q (w 0x8b252fc0e301b2 0x2412530c64505a6 0x1cda52fc93d14be 0x1fc07e4a638ab6) (w 0x299e030810494cb 0x1cda534c1630b99 0x10d42854a6b8aa6 0x29be27d852a94db)) (q (w 0xf9a538c39d0621 0x10a43074a738736 0x29de1af82fa94eb 0x29e623989cb1011) (w 0xe8c1f64a7b8d32 0x1d8253fc15f14fb 0x20443c64a818e42 0x1a12541c0090f72)))))) (q (q (q (q (q (w 0x2a16305860f04ca 0x1432543c383048d 0xdc45434a898aa6 0x27de4fb8308950f) (w 0xbea0e2c1c50611 0x1b9c2fd4a8b85c6 0x2a3e1768308951b 0xc42548c67d0c15)) (q (w 0xe1c1234a9385c6 0xcf41ec437386e6 0x1e5254ac1510296 0xbc406047958f2e) (w 0xf2413082468f2f 0xbb41938309060e 0x2a661798706952f 0x82a54dc07508dd))) (q (q (w 0xbcc1234a9d8356 0x2a861ce8a92953f 0x2402551c3b70809 0x121a552c8f90cba) (w 0x1b8c36e84b70cf6 0x97c36d4aa78832 0x1b6c3438aa98dc6 0x2ab639482469557)) (q (w 0x1cd2557c6650e69 0x1e340044ab18d7e 0xa0c201478d8f1e 0x1264343478f8516) (w 0x1cca559c6dd0dc6 0x2a7c1914ab58922 0xc1255bc19d03f2 0xbb44734ab985da)))) (q (q (q (w 0x2af60f782469577 0x8ca541ca830465 0x1bb418847b98f72 0x2b0637385f8957f) (w 0x91a3f1c7e308e5 0xdbc1234ac386d2 0xcec4fb4ac58702 0x154219dc6590dfe)) (q (w 0x27de39385b7021e 0xc1a563c2b11539 0xb841854ac984c2 0x2b3637487589597) (w 0x1e263c587890011 0x1e2e14c83410801 0x2ab2567c3c10ec5 0x16dc3b54aad8cb2))) (q (q (w 0xcfa569c72715a3 0xe6c18b4ad585e6 0x2b66390876295af 0x142256dc2e30629) (w 0x10d43074add8aa6 0x2b861e9876a95bf 0x1cda571c10b0265 0x2b9e17e8ae58dd2)) (q (w 0x1c1a574c4350a1d 0x302575c4ff05ea 0x13fc17a8aed8216 0x2bc603980a895df) (w 0x3fa579c10f0265 0x19743994af582a6 0x19941ae873495ef 0x11cc4e587fa95f3))))) (q (q (q (q (w 0x2bc60428af09397 0x41257dc3390715 0xabc1f74afd8102 0x2c061af884495ff) (w 0xc1c581c3751585 0x9841c64b0583f2 0x2c2620f850e960f 0x13ec2854b0b8bf2)) (q (w 0x2c3e1d18758961b 0x1bb42fd4b118b32 0x1b7258ac2ff1627 0x2b0a58bc6e30932) (w 0x2c0a0e2c307038a 0x2b0e20484050582 0x101420582cb1321 0x2c6634587548597))) (q (q (w 0x282a58dc4eb0dc1 0x91a58ec1070212 0x96c16e4b1f8d5a 0x2c8620484050512) (w 0xe3a591c5a70a4d 0xc1a592c409030a 0x16842934b2785da 0x140c2964b298a02)) (q (w 0x14b2595c71301da 0x2cbe3898b2d89f6 0x2cc620582590619 0x2cce37086210dc9) (w 0x1c4c1e085a90ec9 0xde44bc8b02966b 0xdac1bd8246966f 0x1f3e40a87ce86d7)))) (q (q (q (w 0x2ce602d805d0649 0x1ada59dc1a30619 0x98c09a4b3d8982 0x1a5434b8a0a967f) (w 0x2d0e01c81ce9683 0xc8c5a2c28b0405 0x40a5a3c7051492 0x2ce45a24b49809e)) (q (w 0x39c29683250646 0x41401883089673 0x2d2e2cc898e968b 0xdaa5a6c2c30811) (w 0x2d3e204840b077a 0xb0c123836b1545 0x179a551cb4f059a 0x2d462b88b4f89c6))) (q (q (w 0x179239cc6690e71 0x1c5c3aa4b538afe 0x239c4d6886096ab 0xb341dc49ad91b6) (w 0x17925abc4050816 0x16ac2f24b5989be 0x1ce61b0873896b7 0x2ce452ec0e714b9)) (q (w 0x137c2d385e49673 0x16842b285e096bb 0xa0c071820296bf 0x2d861908323033a) (w 0x1cd25b1c0790209 0x18841904b658cba 0xc925b3c3c10ec6 0x2da6073852d0c46))))))) (q (q (q (q (q (q (w 0x143a5b5c0330a15 0xcd45834b6d8aa6 0xc1a583c309060e 0xa0c2044b6f8682) (w 0xef4166824696e3 0x2dce202840b076e 0x18725bac1f90641 0x43419f4b77886e)) (q (w 0xcfe2b6874c821b 0x2de638683c10641 0x2d2259ac7771669 0x62c07f4b4980b2) (w 0x2df6338874696f7 0x28b25bfc74712f1 0x1443164a2d850a 0x2e0e37d87629703))) (q (q (w 0xc225c2c7030609 0x1c3c3184b878e06 0x2e2e14487629713 0x18a23cac7950011) (w 0x2e3e2f78b8d8e12 0x2c0a5c8c5a10a51 0x7f41924b938586 0x10241de8b02972b)) (q (w 0xcd41ed4b978816 0x1a9c34f82029733 0x2e6e38687630642 0xe3251bc3d1146d) (w 0x72c1844b9d847e 0x2e8626685e4973f 0xc925d1c28f0641 0x2e9617683270516)))) (q (q (q (w 0x2dd25d3c5eb0c35 0x2e945cc4b758e22 0x11342364b99864e 0x2b2656483089753) (w 0x2eae006800b01ed 0x2eb60ea8391063d 0x1b1a5d7c6f70a11 0xd0459d4bb18d16)) (q (w 0xac415788329677 0x2ed62ed81049767 0xc7a5dbc3910641 0x28dc1934bb98506) (w 0x2ef601a81349777 0xc125dfc5eb0c39 0x2a5c5cc4bc1838e 0x2a5e1768307174a))) (q (q (w 0xc9a5ccc70d1775 0x132a5ddc3c10e1a 0x2ab43b14bc3812e 0x142c21481ce978b) (w 0x18e42364bc78612 0xee42044bc989d6 0x1641904bcb82f6 0x29761878a5c979b)) (q (w 0x2f3e0cd819f0611 0x17825e8c56d0a11 0xdb41234bd38afe 0x8fc1c74bd586fa) (w 0x1bfc3b14bd7846a 0x2f6e2f7862697b3 0x2ee61de8bb90811 0x245a5eec6890c61))))) (q (q (q (q (w 0x3fa411c8230566 0x11345e44bdf81be 0x2f8e38b8b1097c3 0x2f9648183591085) (w 0x1da43b286a71559 0x19c45a1830897cf 0x143c4d887050cf2 0x1a0a5a1c56d0a12)) (q (w 0x12741848ac90c12 0x142428789b10e0a 0x194c4d84be98ada 0x2d0c2b68be917d7) (w 0xbb406f89e09687 0x21e4068890297d3 0x2e5c5c98b7297db 0xdd4166840a9727))) (q (q (w 0x1d9c3798768972f 0x21c406888fa8ecf 0xbb417880f68ed3 0x2fc62cc898c97df) (w 0x2fce01a8263039d 0x2fca4cac0371329 0x6741004bf38336 0xbde0cf82f68403)) (q (w 0x1aca35cc6550d71 0x106422b46b38caa 0x1ad632a86b488af 0x7fa2f8c41d0be1) (w 0x67410241ff833a 0x80e0ce8202840b 0x1a0a35bc6550d6d 0x194c34246838ca6)))) (q (q (q (w 0x1a1e32986868d0b 0x7320e7c19b039d 0x66c0e841cd8336 0x74e0cd81d283a3) (w 0x28b252ac65514a9 0x195459e4a2d8336 0x19be325866e967b 0x19aa336c64b0cd9)) (q (w 0x6540f2466b8c96 0x7a60ca81e883cb 0x13e20f3c19503cd 0x104421f44f98826) (w 0x11062088440887f 0x1a6a0d9c1930365 0x103c210469b8c9a 0x1a76326869c8843))) (q (q (w 0x17b234cc64d0d31 0x64c0da45ed8c9e 0x6de0c981b6836b 0x297a529c07114a5) (w 0x5f45784a5f916e 0x2b5e0688ad695e3 0x2ada52bc41714ad 0x8ec5534ab78e22)) (q (w 0x2d1e37b8b46954f 0x2da20e2c00f0389 0x1c345b34b698e1e 0x2d063268b4096cf) (w 0x2ce250fc19b143d 0x5c04a4b39861e 0x267e0c9899e812b 0x223c9c7930011)))))) (q (q (q (q (q (w 0x1ed411940098f22 0x1ed63db82328f23 0x11ca119c7bb0465 0x1f8423947b78fbe) (w 0x1f7e3f284728f77 0x11ca3f0c7e708e5 0x1fcc27c44738fd2 0x17b63ff85ec89f3)) (q (w 0x1e423f2c813100d 0x204c3db47919026 0x1ed640a87b48f6f 0x1eaa3ddc8150f75) (w 0x20443d847ab9022 0x1f4640887d08f63 0x223e9c80d0fa5 0x20341194009901a))) (q (q (w 0x1f7e40687de8467 0x1f523cec7fd0f39 0x1ff43ed47d58ffa 0x1f9e3fe87ee8fb7) (w 0x1f823c9c7fd0f25 0x1f2c3cd47e18ffa 0x1f2e498801c8f37 0x7223ec47d0039)) (q (w 0x105c00e441b8836 0x1fa6447801c882f 0x723f7c92f0039 0x106400e440d881a) (w 0x107620e801c8833 0x7223bc4770039 0x230400e44838906 0x1ff6493801c8fe7)))) (q (q (q (w 0x723ffc9090039 0x24f400e48079272 0x204649a801c901b 0x72409c91f0039) (w 0x24ac00e481591e6 0x2306491801c911f 0x7246dc8db0039 0x212400e4827904e)) (q (w 0x6e00d8486803b 0x121a424c893090d 0x5c24340118022 0x121e4558848802f) (w 0x17c23e5c8ab0f95 0x6443f445f18342 0x1fbe45487ee8fd3 0x1072206c8910819))) (q (q (w 0x6642f6441d8342 0x1fce43f87f28bdb 0x1ffa3fec89f0ff9 0x22cc40347ff9116) (w 0x203645b880c900f 0x204a408c8af1021 0x221c40a4813912e 0x2126451888e902b)) (q (w 0x236a447c89b1181 0x206c41348939106 0x7641e801c9037 0x2ce2413cab7063d) (w 0x2c04a48c18e26 0x236e0d58b14812b 0x23ce00b80110835 0x242627f89a50d4a))))) (q (q (q (q (w 0x247e07180d90ffd 0x1c0439d865b0c21 0x248e287850b0aa6 0x1802493c39b1369) (w 0x288417d492b8356 0x16b4479492f8356 0x13f432986771212 0x15b428489b109fe)) (q (w 0x24260378be091e7 0x143c27f842b0835 0x215a498c56d0a12 0x11ba49ac35106a6) (w 0x24e6275863f0852 0xc245648031039d 0x13ac216846e927b 0x36420b4a218c7e))) (q (q (w 0x3441894ab781c6 0x1c443164b158736 0x139c36d4b3983e6 0x16b400b4bf58ce6) (w 0x9a43a44bf78b46 0x1bf45fdc68317f3 0x14242878bfd893a 0xb7a5ffc56d1362)) (q (w 0x9640e94c01850a 0x7d431e8a530456 0x30161d789b49807 0x2b24603c38d060d) (w 0xbf2604c6ff0e52 0xbc41844c0b85c6 0x28dc50d4c0d8382 0x304620f850a981f)))) (q (q (q (w 0xfa2609c35107dd 0x19142364c158746 0x1a7c36e4c1789d6 0x16443f04c198c76) (w 0x1a2c4714c1b8b2e 0xe6c4824c1d91d2 0x249c4804c1f8746 0x308e15a83ec9843)) (q (w 0x38c55b841908d5 0x6fc1844c2581b2 0x2102614c2ed184f 0x106a615c35306b2) (w 0x1d12616ca4903e2 0x137c2ee4bfb97f6 0x13fc20b4c2f8b5a 0x30ce28785091863))) (q (q (w 0x30d607180d90fe5 0x30de07180d91125 0x2ab261cc351130d 0x1d8c314867503de) (w 0x17bc384869f1832 0x6ac17d4c3b8c82 0x30fe1e28408987b 0x1d22620c3bd0811)) (q (w 0x107c2864c438dfe 0x311e3748c3c988b 0x1a243ab4c4996ca 0x312e37d87150c62) (w 0x31361868bf30269 0x313e2fd86e70e65 0x314638784490c61 0x1a0a629c1a30bf9)))))))) (q (q (q (q (q (q (q (w 0x315e2508c5584ca 0xc1a62cc7210ec9 0x77430d4c5b85de 0x291a62ec5eb0d16) (w 0x197c3624c5f8b02 0x318e0ee8ba698c3 0x1b1a632c2b107dd 0x82a633c64b0c9a)) (q (w 0x302634c1950326 0x42c178850301d6 0x1f84401866e98d7 0x31b617583129007) (w 0xc2a637c4a10d05 0x1c943a44c718346 0x31d604b80ac98e7 0xd9e1b382330f89))) (q (q (w 0x187263bc49f011d 0x31ee2f58c7983ba 0x31f61d7858d0eb5 0x266263fc44708cd) (w 0x15dc4f54c818886 0x5c00d87fe9907 0x76c18a4c858022 0x4400b880c990f)) (q (w 0x1dc462c4c8992fa 0x32361e384069917 0x17ac647c68b0c31 0x324e1d487589923) (w 0x3256325864d0d89 0x64c0cc85fb1139 0x27be07889ee992f 0x24dc64cc65d0bf1)))) (q (q (q (w 0x326e2078415124a 0x192c328873512ed 0x327e38b8b64993b 0x1f221b1c7c306c5) (w 0x1f0e19583b50466 0x14a23e4c6510e65 0x1c6c39b4ca18b76 0x1daa652c34d1947)) (q (w 0x9d43ab4ca78e16 0x1dc44f64ca984e6 0x1edc400866c9957 0x32b6325824f091a) (w 0x1f02646c7751919 0x180215cc2b90f22 0xe9c1884caf8056 0x1c3c22485269963))) (q (q (w 0x32d6127866c9967 0x1f5a658c2e91961 0x103c01584210f2a 0x32de3b68a808057) (w 0x29ba65cc3d318b1 0x17ea65dc71301e6 0xdd45f34cbd8c9e 0x32fe3ba83c10806)) (q (w 0xc42660c6ed0c39 0x192c3e44cc384e6 0x6540c9820c8f93 0x331e1a38ca2998b) (w 0x1cca664c1771919 0x332e33384891582 0x2e9a666c0470c39 0x2c9a667c27504e2))))) (q (q (q (q (w 0x1146664cd186f2 0x334e2448420999b 0x17e266ac69f0dc5 0x6b46574cd78bd6) (w 0x123c2498600995f 0x310e621830a99b3 0x192c65a87bf1009 0x19443268754996b)) (q (w 0x3376373875499b7 0x337e1cb871f0eb1 0x189a670c69f0ecd 0x1a7c31c8ce38892) (w 0x339e2f58ccc99cb 0x1cd265ec64b1979 0xfa2674c669049a 0x17d43784ceb872e))) (q (q (w 0x1cd2396c72d0beb 0xe420b4ced9582 0xd1c1ca83e899df 0x33ce33c81ce99e3) (w 0x1ff267ac0290419 0x33de008801b002e 0x1d943b5869f0f0d 0xde44598b3699f3)) (q (w 0x33ee27d850c966f 0x33ba67ec3910eb1 0x15fc2944cef8336 0x321648a8c8499ff) (w 0x33fa680c1a30c01 0x340e0648cff886e 0x1d62048c091014d 0x1c7c3ab40a78b12)))) (q (q (q (w 0x341e2bd88389a0b 0x3426285849b0af9 0x27b2685c6a51501 0x343e1c18d0d8cf2) (w 0xca24e9c76d13a5 0x6c20c4d1183aa 0x345640786989a27 0x1ef2675c34719d5)) (q (w 0x18a268bc29b054a 0x343a68cc6a303f2 0xb345f34d1b8eda 0x1dd438683c1197e) (w 0x4400b8812997f 0x1daa68ec9470036 0x2b245e34d1f8df6 0x14b25e3c9c105e2))) (q (q (w 0x3486389844b01ea 0x348e18986e913e1 0x34963ba899117cd 0xb3416189911789) (w 0x1bf42834bc58eea 0x34a62f585fc9a4f 0x101a695c4db0995 0x12cc30e4d2d82ee)) (q (w 0x34be0ee85eb18c6 0x2f1431c869f162d 0x142a698c7750d3e 0x13ec6594d338846) (w 0x32421b85289967 0x34de224846c9a6b 0x1d1a3aec6890eb9 0x19e43a34d398e4a)))))) (q (q (q (q (q (w 0x33ba69dc247150e 0xd6439b4d3d802e 0x16043f04d3f8ab6 0x16043f14d418b12) (w 0x111431745818b12 0x6c6444d438d42 0x16ec6424c8992fa 0x33bc2854d458b6a)) (q (w 0xb3416182469a8f 0x19643b0897c9a93 0x67c0cd83049a97 0x352e32a8d4a9a9b) (w 0xc22687cd0f1321 0x16043aa4d4f8dfe 0x354622a852c8b03 0x344e221844b1a25))) (q (q (w 0x25d400d80171021 0x355627d89c09aa7 0x14a2213c42708dd 0x16ec2934d578892) (w 0x1ac2364d598886 0x348e1ce8d229ab7 0x3576277807508d9 0x18b4313828f03fd)) (q (w 0x1ac277846c9abf 0x11b451584f29ac3 0x17c632b85f09ac7 0x3596236803308c9) (w 0x82a6b3c39b07d9 0x116c2854d6983ba 0xa4c35a4d6b89f6 0x35be281841a9adb)))) (q (q (q (w 0x26da6b8c6a51555 0x2ae26b9c6770aee 0x1c141854d7584ca 0x333e66783ec9aef) (w 0x12421f4d798732 0xe640f083109af7 0x35fe0f183149afb 0x360625784ab0c31)) (q (w 0x360e057802f0159 0x18726c2c1eb0641 0x149a21dc43b03c6 0x18e43134d878b66) (w 0x1c2c6724d898d3e 0x362e1a9873499cb 0x73a6c6c0b90239 0x18242864d8f8852))) (q (q (w 0x2bc017808e9b23 0x13642f24d93815a 0x2826cbc5af1b2b 0xa460a6814b0522) (w 0x1d8a6ccc68b16a9 0x1fc0824d9b8d6a 0x367e61a80fe9b3b 0x28e26380530145)) (q (w 0x2caa6d0c4bf08ad 0xdd45984da38892 0x2b62598c7771322 0x3743f94da58e1a) (w 0x1de43a24da781ae 0x36ae2b6850e9b53 0x31026d6c6710e89 0x2dcc1b68bd51a92))))) (q (q (q (q (w 0x2e563888b949883 0xcc6d7c7050a15 0x19746764db1968a 0x36d607380fe9b67) (w 0x36de384869f1789 0x27a26dcc34114d5 0x13c5c049e981c2 0x36ee33986e49703)) (q (w 0x1d6a6dec03115bd 0x13c0804bdd97ba 0x156c4684dbf864a 0xd4c6d94dc1907e) (w 0x370e32d85f89b67 0x32aa6e2c0e70a55 0x1a9c5ea84030d9e 0x7dc18f46cf95b2))) (q (q (w 0xa3c31282029b8f 0x1dc456c462580ba 0x31063bd8c409b93 0x14b26e5c0730209) (w 0x1b2a6e6c0e71492 0x1bc20d4dcf89aa 0x374e345875a9ba3 0x10126eac3a30b1a)) (q (w 0x40a6ebcb971322 0x181c0e74dd981ca 0x39408046078072 0x3fc02681049bb7) (w 0x4141fe830c9bbb 0x363a6efc0330072 0x2e1c3074d8f8856 0xc2456481ce9bc3)))) (q (q (q (w 0x37962f7860c9bc7 0x143a5d1c2931745 0x343c3674de79b1e 0x1ab45ec8b788d9f) (w 0x1641014de983f2 0xdfc2bd89c89bd7 0x37be34887549bdb 0x313a64cc5eb1931)) (q (w 0x10a42834df18346 0x37d66f383089be7 0xc7c6fbc2830405 0x37ee27586e49bf3) (w 0x17ea6fec0f51659 0x13ac2f24dff8bd6 0x6540cb83109c03 0x381621585069c07))) (q (q (w 0x412703c3531891 0xbc46774e0980ee 0x1482705c30d060e 0x153c2844e0d8b32) (w 0x2ac43ab454f8a8e 0x383e35387669563 0x17e2708c42b0a1d 0x177a709c415081e)) (q (w 0x19747094e1589da 0x386638b86f09c2f 0x104c2ee87731276 0x247270dc2e3082a) (w 0x11143134e1d8a66 0x388638486ab1c3f 0x1d82711c1c10619 0x26ea712c7090d3e))))))) (q (q (q (q (q (q (w 0x28c400849bb89f6 0x24b420681170856 0x28c4699801a9463 0x13ec49689bb1902) (w 0x12e42318aaa9463 0x14a426280fd1266 0x2e400d81291c2e 0x10342be8d13124a)) (q (w 0x142c4e0849b0852 0x24b4448872b0f06 0x32d2094ca3109f6 0x35e42fc8c91049a) (w 0x104466f83e907da 0x11c420a840f111a 0x1c3c4944471873a 0x14b4294857f08e2))) (q (q (w 0x24942068d130172 0x211c214842b02ca 0x24dc2bd85770a16 0x13ec49688910252) (w 0x241c4908a311276 0x14cc48e84fb0a12 0x4a62a788f11242 0x45a238c4cd0bbd)) (q (w 0x38323c1c18102ea 0x28c606884130822 0x32d63c180bf0a11 0x10ac20680b901fd) (w 0x153c0948cb50a1e 0x35e62d68766996b 0x6c19e8e0d8d4a 0x103219ec1170232)))) (q (q (q (w 0x137c713c01b0022 0x38ae49684971c53 0x293c2b5856f0679 0x26f219ec92d0ee6) (w 0x24dc4238e2d86b2 0x24ec2a9856d0ade 0x4a465a8e2b067a 0x41219ec9070a9e)) (q (w 0x1c043088e2b8062 0x10d411c850b0d0a 0x153c20687830236 0x38c6214850a9c5f) (w 0x385c4928e2f017e 0x15b42b5856f126e 0xcf44998129196a 0xce41bb811a8253))) (q (q (w 0xc1c7058dae8237 0x3fa08dc11b067b 0x38be08c8cb582e6 0x2f418389970672) (w 0x34a205ec11b0172 0x184c492811b8356 0x117422f84a11252 0x3204296801b0892)) (q (w 0x38ce207892d0e16 0x1c3c0d58d291251 0x344c214852d124a 0x263449b85770a16) (w 0x38cc49d83af0b1a 0x247404088bf039a 0x4040c589210a66 0x8e4089886701fe))))) (q (q (q (q (w 0x103c49688911c5e 0x236405c80bf001a 0x44e0bf80fe817f 0x45a05fc0b9017e) (w 0x1032717c17f02e6 0x2f405f8e2f16c6 0x2fe2a7812911e2 0x17f2719c70f0a59)) (q (w 0x38d620a840f0356 0x248a71bc2650399 0x38ee0d18e398852 0x38ba71ec37f0e99) (w 0x38fe08081050172 0x22fc720c0810201 0x103471a80b91c87 0x2364214842b124a))) (q (q (w 0x38fa05ec50f017a 0x1aac3184e3f8102 0x279e38789e69c8b 0x391e20a841118f1) (w 0x2f2724c37f0e91 0x2f605f81290a9e 0x103205fc4e71c51 0xc1c18682f1037e)) (q (w 0x38a62d887668253 0x1d9a725c44908d5 0x393e3528e4d8b7e 0x1d1a728c57b0e95) (w 0x394e33f872106fa 0x179272ac57b1c21 0x110c2964e5789c2 0x396e2bb8a189cb3)))) (q (q (q (w 0x286272ec17114c9 0x1f407d4e5f8af6 0x34242844e6182e2 0x398e22789989a13) (w 0x2fa732c2af07d9 0x1c5c4f840bf925a 0x39a627d89e89ccf 0x16a443389271239)) (q (w 0xb845b74e6b8b62 0x39be0a98ba09cdb 0x39c626685530bbd 0x14aa739c4fb0a4d) (w 0x1a0a73ac52700b6 0x11442944e77893a 0xfb2078c0f108a3 0x28ba73cc39b02be))) (q (q (w 0x1cbc2fc4e7b81ca 0x39fe26286b69cfb 0x1782740c0590a59 0x35b43b24e8382de) (w 0x15b46f94d6d8ec2 0x3a1e214860a9d0b 0x248a744c0dd0201 0xc1a745c2fb0346)) (q (w 0x142c28787050e82 0x3a3e1a882fc9d1b 0x5a748c4291619 0x14a42a681170b76) (w 0x289c009844b1cb6 0x40a749c4fb01ca 0x1bc294854d1c5e 0x3a5607280130896)))))) (q (q (q (q (q (w 0x1c2c74bce671275 0x14a429689370afe 0x394496844b1d26 0x3a4e74a890709f6) (w 0x2f274ac6fd0e91 0x38fa749c8f11d26 0x3a4c70e4e3f8a9e 0x3a6603780fc9d27)) (q (w 0x62c2f04e9b81ba 0x16ac4f74e9d8efa 0x4c3c18ddc9d3f 0x2f474989210a9e) (w 0x1e0e0c58104817b 0x143a749c4e30bbd 0x13ec6f94ea18852 0x2fe00b80be9d47))) (q (q (w 0x19144948e47117d 0x2e0c3144ea58c72 0x1b8c16c8283050a 0x1dcc384869f1552) (w 0x20941578a7d1276 0x62c0c48867120e 0x2e0e45f815302ea 0x1dcc4838e97126d)) (q (w 0x179c2bf877f0ef2 0x391c4948b830bbe 0x16c6194e97917e 0x302753c42b0202) (w 0x3aa606d82f10a06 0x2042378ea708d9 0x23c44488ea51d2e 0x13fc2844e9789d6)))) (q (q (q (w 0x3a9e27d89e69d4b 0x34e2713c0171c4d 0x24b405f4d398ce2 0x211a05fc49709be) (w 0x1c5c39b856f06b2 0x1482755c9371276 0x16bc48e886701a2 0x15fc209841116ba)) (q (w 0x389e4968e269d5b 0x2fc7138ead0bc9 0x3a5c2b580bf8ac2 0x3ab60c5877f11e2) (w 0x391c49486391705 0x3aaa5c1c8bf0bb2 0x2e0c05f87790ee6 0x3ab4483856b0aa6))) (q (q (w 0x305a05fce9711e2 0x26f449d4b838102 0x389c42386a506b2 0x15bc2b589371556) (w 0x154c496856d0ac2 0x305c03881289d57 0x241c35484c11606 0x15ac7558aab1c4e)) (q (w 0x2244322856d0ac2 0x2bf42ed85d9125a 0x114205fce97017e 0x1e420d412981ca) (w 0x11940288e3109fe 0x13ac44889390852 0x1e451044518c7e 0x2fe22880be9443))))) (q (q (q (q (w 0x10a471384d918fd 0x1bc75085610ad6 0x1844135868488a3 0x13fc20d81cb0076) (w 0x10a42b6850b0e02 0x11444488ea10ad6 0x13fc7184c7f817e 0x31fc03c840d1d2f)) (q (w 0x16bc2ef445188a2 0x28c4433817518ff 0x5c3b784d91276 0x36ac4988bff0846) (w 0x247470b89370ada 0x24b444884fb09fa 0x24da518c9251266 0x24cc5188bd11c2e))) (q (q (w 0x2fc22888f1124a 0x11463be8a12817f 0x1542509c39d07cd 0x22fa518c5a30e4e) (w 0x12ec3b34eab8c8a 0x38ec17d4ead8972 0x15bc423835f05c6 0x15b449b8e17124a)) (q (w 0x3abe22284649c77 0x386620a84131c31 0x62c4338987120d 0x1dcc2d685e5149e) (w 0x38ec4998e191276 0x24dc713884706be 0x15b42b0856f0ad6 0x13647134e1985c6)))) (q (q (q (w 0x386670c84970ac2 0x211c4838c3910cd 0x23640c0818b02ea 0x236470c84d90bbe) (w 0x24ec602891c9c77 0x16bc2d685a710ce 0x389a71dc8d91c76 0x236470c85a513fa)) (q (w 0x3ac647880bf1c76 0x389c3bb818b169d 0x24ec73585a3120e 0x38647588867180a) (w 0x23c405f8e3b11b2 0x263c72d89369cd7 0x1684433893b1c4e 0x39ac48e85ab0b52))) (q (q (w 0x23c405f8e3b0afe 0x389c27e8a4a9cd7 0x3ace27e85089d63 0x385c49984e71c35) (w 0x2494217850e9c37 0x39ac7598e271c36 0x2fc46c8e191c76 0x38644fe4e1b91e2)) (q (w 0x39ac70d89371d62 0x236470c80bd1c76 0xc4a05ec8f1017e 0x1e423340bf875e) (w 0x386e03784569c33 0x171271dc18b0bc9 0xd5c5574e6b82ea 0x3ac60b785de955f))))))))) (q (q (q (q (q (q (q (q (w 0xb8c75ac39d0625 0x3ae62808e749d6f 0x1b2275dc5611d65 0xd4c17d4ebd8562) (w 0x3b0628189e69d7f 0x24f2761c0c90625 0x136c3714ec58102 0x1b9425d86dc9d8f)) (q (w 0x18fc21484649d93 0x11b2765c44309b6 0x5941f44ecd888a 0x3b461d789be9d9f) (w 0x1032769c06f08f9 0x390a76ac0e501b6 0x3b544f389291c8e 0x13ec478850b0856))) (q (q (w 0x2f44908533123a 0x23c627d8c80817b 0x389c5958ed308d5 0x2f449688911a26) (w 0x279c04088c09c87 0xbd40604e4781ce 0x14ac690854d081a 0x39c3898e430a02)) (q (w 0x303c2e14e43817a 0x40c4608143037a 0x11d449688910646 0x39c389852b08f2) (w 0x103417a8503017a 0x126422584490c26 0x2f4237846b09c6 0x140c72341439c86)))) (q (q (q (w 0x50c037840d05ea 0x14042954143817a 0x390e03c8100837b 0x50e05e80e70286) (w 0x391e38980e714dd 0x182a769c7010c15 0x38de380860f1c6e 0x11ba76ac4eb08dd)) (q (w 0x14cc4908ed789b2 0x38760a18e1c9db3 0x142c20687011b79 0x36f605e804d01b2) (w 0x8aa70ece1d1241 0x3a5c23e4edb83e6 0x11bc713807900de 0x143c2ec85610ad6))) (q (q (w 0x36f407f45d99122 0x50c48e85d91db2 0x38c74c41439c3a 0x27f62b589fc8bb3) (w 0x38740a18ebb1c4e 0x36f60718dbe8287 0x142c080806f168d 0x1d825a3c0bd1122)) (q (w 0x1a24490893b0bb6 0x1864299857f0b32 0x41437b86fd0a42 0x219c03c8e310a1e) (w 0x32407180df081a 0x104c2088e97168e 0x2c3448e80bd082a 0x50c31a89290c86))))) (q (q (q (q (w 0x103638983288287 0x1c84338876d0e89 0x14cc586891c968f 0x38761e0831e9b7f) (w 0x37c713c17501fd 0x3b76040846e9db3 0x24940408e35117d 0x248476a8e358286)) (q (w 0x249470b89331b7e 0x3aac4994edf8286 0x211c6098e17055e 0x6240c08907104a) (w 0x38d408281530316 0x50c4928dbf1242 0xd4460a4e179dbe 0x60448388471d57))) (q (q (w 0x36fc49081530316 0x3b862b685069dbf 0x15b4771c76f136d 0x219c76f893b1dcb) (w 0x17e432d8103138a 0x248420a840f1c6a 0x24dc0a189251b7e 0x38c49848679c2e)) (q (w 0x248405e889110ce 0x219e70b89371b7e 0xc226dfc1f30649 0x23641768e1798a6) (w 0x103c0a1892510ce 0x24da0a1c0bd082a 0x14245e88553137a 0x62c49d8a970dee)))) (q (q (q (w 0xd0455b80ff1732 0xc2456483070072 0xbb40a1892d1122 0x1174080440f817a) (w 0x13c0288dcc90cf 0x1bc08049258e26 0x24ee1578c12926f 0x209445f8907108e)) (q (w 0x2040a9818b0302 0x2adc08080ff00fe 0x224420788d90856 0x14b2207c143017a) (w 0x1c4c07384fb10ce 0x103c4908533123a 0x4020a1c143017a 0x204081440f956e))) (q (q (w 0x211e7628100904b 0x342a433c5a90ec1 0x104464749078b5a 0x1ec40f44d0b882a) (w 0x38d613181cc9b9b 0x2a3a570c70d15c1 0x1ec1154ec58382 0xd4c1f44edf8c7a)) (q (w 0x3ba603a84669dcf 0x1dcc23a84df1ae1 0x14ac22a8d6e9ae3 0x2a0a6b7c70f0a52) (w 0x35f418a8393016a 0xbbc1824eeb8622 0xaec4fd4eed8382 0x3bbe388832093f7)))))) (q (q (q (q (q (w 0x119423784c11c35 0x3bc638486269c37 0x18ba54cc7111531 0x282a779c69f0e12) (w 0x73277ac3a7075a 0x182c1308ef78072 0x2f0e26e8bc29df3 0x3bee0b3815f1031)) (q (w 0x3bf626c84e3002d 0x91a6d2ca371b49 0x1d243a28269066a 0x25d40088d529dff) (w 0x3c062bc85691aa7 0x361e38585011b0d 0x298a781c0dd1449 0x3c1638b8a6386be))) (q (q (w 0x14a2783c35d0e6d 0x15ac4f54f0981ce 0x34c64381b493d7 0x1ef43dc87930f56) (w 0x3c36129873a9e17 0xa5614a84c90d69 0x1ad61ae8f0d05f5 0x3ea255c4ab0881)) (q (w 0x65c75f4f0d82e2 0x54c07e4ebf8326 0x3c460ba81049e1f 0x6441768b050641) (w 0x1fa2582c711114e 0x2e7c3f44f1381b2 0x3c5617680e301b2 0x325a6c2c3bd1b09)))) (q (q (q (w 0x91a78bc89d0cba 0x2e941db8b031782 0x64478b8f15064e 0x2a5a5e0c2ed114e) (w 0x229c0c88f171e2a 0x22525e0cbc10e9e 0x2f065e087130a66 0x211a78cc0e70a59)) (q (w 0x14cc44a80e70c7e 0x2f061768bc1115a 0x13ec10b8b691181 0xbb407383250612) (w 0x30544444b698e26 0x216c5a281530316 0x38c06f80d90fd2 0xbb41838341108e))) (q (q (w 0x1fa25e0cbc11132 0x2e7c0808f1b80de 0xbb45e08f151d2e 0x3c56345861a9783) (w 0x2b2410b8a370641 0xbb445381910612 0x2f0445a8f1d8e1a 0x3c860ab83e89e3f)) (q (w 0x28dc5e64f2386b2 0x229c0c88ac91732 0x142a5ccc70d05da 0x13fc1848ac90c0e) (w 0x22d41768b990fd2 0x1a6a5cccf1f1782 0x108421c87cd0fca 0x17f43338bbf174e))))) (q (q (q (q (w 0x18e444e8c971142 0x31a415888ad0c7e 0x6640c98003032a 0x1d8a3e6c8890462) (w 0x2c145d186470eea 0x2e7c78e870d038a 0x6441768ac9146e 0x21f44e187cd114e)) (q (w 0x22545e088b51e3a 0x22520e2cb991aaa 0x36aa3e6c53316d2 0xbb41848ac90c0e) (w 0x1f3444c81c51162 0x3c5445041c5840e 0x22b40cc81950c7a 0x71443e8f1d116a))) (q (q (w 0x7160e2887d0c8a 0x211a303c0e31e25 0x1f9676287cd85da 0xbb43f28c270c0d) (w 0x38c06c8d468fcb 0xc7c17683090dee 0x1bdc71887cc960b 0x1f325b4c31d0f9b)) (q (w 0xc6e5b48b050636 0x24c40c58181180d 0x2254299889916c6 0x644071860701ce) (w 0x2e9411f823505da 0x13ec742431b8636 0x1f360738ea68c0f 0x80a582c0e70201)))) (q (q (q (w 0x1bc19287e91b46 0x1f9417680e700f2 0xc6e58287130636 0x1fa403c8ed70021) (w 0x142c37b84ff1b7a 0x37d46c785610ad6 0x14cc44c83091592 0xbb4453831b112a)) (q (w 0x31a20e2c7e5038a 0x15b450c431b8562 0x2c1638283088fcb 0x216a5a1c1911685) (w 0xc5406480d1138a 0x65c0ca8b430102 0x71444287e5112a 0x222453888b49687))) (q (q (w 0x6545a1877d0ede 0x2d0e0e28885032e 0x2b625b4c1730809 0x19a5ccc69f0e12) (w 0x1a6c157880f0f36 0x187421c820d18d2 0x1400181950c36 0x1611881990326)) (q (w 0x355407280db0fd1 0x22545e6cea71783 0x29c2603c8990a66 0x1d2a6a3c197032a) (w 0x338a6d1c65b0682 0x1f7c27c4ce38bde 0x31a6634887c9d0b 0x107c21485fd1139))))))) (q (q (q (q (q (q (w 0x64c2998895161a 0x2d0e5a188990332 0x3b163b586fd0a61 0x261a76bc18b0811) (w 0x216c41d8f1386b2 0x22c457e81750302 0x22640e288851686 0x33844504f158a66)) (q (w 0x22b400285b10ee6 0xc6c45a839110b6 0x21f46a38e0315ae 0x71444281951e2a) (w 0x3b12002c5331132 0x10dc385885b0b7a 0x3241c8839b0d12 0x380c30d861d116a))) (q (q (w 0x6544508d47062a 0x7144428199032e 0x301c6a3c005112a 0x351c3878e68980f) (w 0x166038005112a 0x1442d839b1c05 0x1422002c1c5110a 0x216e27d81c58ade)) (q (w 0x301e5a18f171161 0x22646a3c18b15f9 0x225400288890a66 0x13fc5e34e03979a) (w 0x62c5b187e9178f 0x380c29988991212 0x225400288890322 0x12847504bcd979a)))) (q (q (q (w 0x229c2148a850c16 0x18d44568c071686 0x2f344568c070bde 0x301e1b48eec979b) (w 0x1c403d8c0d0fd1 0x27ec0e08643045e 0x6440028889180e 0x2d8c78d47e9914e)) (q (w 0x22645e3818b020a 0x64474888950a66 0x163f480051112 0x2e5c58189911699) (w 0x29e434d41919bae 0x223411887170e32 0x325c32e8667114a 0x186c2598b431162))) (q (q (w 0x1444e81990c3a 0x8c60ca8bcd1142 0x8c437884f50a15 0x1444e85fd083e) (w 0x160cc8193032e 0x17f42fd86670841 0x1f4c0cc81930006 0xd7c17f80c70f42)) (q (w 0x64c0038003032e 0x227417d80051102 0x22040c981971c62 0xf042824003800a) (w 0x38c03680fa800f 0x1bc427a80028463 0x2202001c1970332 0x3b1a0ccc0051d7e))))) (q (q (q (q (w 0x113431647a18d4a 0x32407f47d383ea 0x2236444817f0fd3 0x100414c8afd18d1) (w 0x223418a88850782 0x1c5c45a819502fe 0x20ec1a081991112 0x65c0c982fb06be)) (q (w 0xe00180051102 0x65603b81bb045d 0x1a0a0ccc5331131 0x2f52442c4a504d6) (w 0x3a545e8488d8d4e 0x12e42f3489d8ada 0x22961a0889c9143 0x65c299889905f6))) (q (q (w 0x220400188b10326 0xd4417d4899800a 0x21f457e81811076 0x1de444488ad0636) (w 0x22c40c981970efa 0x226400288810006 0xbcc08640038332 0x4360c3840a800b)) (q (w 0x3b020c9c07908d5 0x2f0444a419781b6 0x12ec35c40038006 0xbea0ccc6dd0dca) (w 0x13c42f2431b8682 0x1284342483b8312 0x22260738e589103 0x390244ac3f9063d)))) (q (q (q (w 0x1dc08048998006 0x1840018100914f 0xe44c887d198a 0x28a20ac4150bd9) (w 0x1dc472940a3828e 0x17b63b68b98828f 0x332243ec773185d 0x1c4c6fe489985ae)) (q (w 0x22c63908c08915b 0x32b245ac019178d 0x12046b846c38d86 0x287e3b88a1e9687) (w 0x300a479c77311e5 0x192c4014b4d8016 0x2e663848d309007 0x343a0c8c7750321))) (q (q (w 0x1c446f44bc18eea 0x2f363798c4a978f 0x1b3a601c70919f1 0x2b246fa46cf8eea) (w 0x18ac37a862e980f 0x1c60388b4c8c57 0x2f1a317c47b1731 0x122c6654b4d87a2)) (q (w 0x310c37e8d909733 0x34f25e3c7490e9a 0x26bc5114c098036 0x221409a4a238af6) (w 0x2a0a617c74d110b 0x9cc19580b5199a 0xc5410582ff05f6 0xc0ee82e31526)))))) (q (q (q (q (q (w 0x82c12682fa9507 0x2a0e0ee82e31506 0xb8c541802105fd 0x1082541c30f017a) (w 0x2a0a3e8c7e30fa2 0x7741068c630c9a 0x198434d4c438bd6 0xc405864d0f72)) (q (w 0x31a60d882fe9897 0x32e264bc76f1501 0x2afc30d4cad8e1a 0x231255fc27504e6) (w 0x32e647b895118c6 0x1c1a662c96119ed 0x1d32664c7210e1a 0x179a665c6790706))) (q (q (w 0x1dfc275856f030a 0x1b40f8822a99ef 0xc3401c8b0c99f3 0x39406d880c9a1f) (w 0x34f6299894c9a63 0x167e3dd87fb0b3d 0x1fee06682eb0629 0x3fa6b8c7a9036d)) (q (w 0x26447074d9181b6 0x27026ebc3751606 0x2326f4cc270e0a 0x15f428644a38946) (w 0x11de23b8483082e 0x161e2c685871299 0x161c435858510f5 0x161e0f682248b0b)))) (q (q (q (w 0x1802546ca8d16c9 0x375c4ab8df58cba 0x34242a089bd12b6 0xde41fe841f12b2) (w 0x253c2a981a30682 0x30cc18483070a16 0x4c17884ff181a 0x2bf40bf889b12aa)) (q (w 0x19746ff4dd79bd2 0x7044ab8951129e 0x89435386ad0346 0xfcc1fd8959052e) (w 0x226c4aa83791606 0x17ac32e85fe9bfb 0x287c4a8895712b2 0x27ec20f8a5314c2))) (q (q (w 0x1c1417781a30a16 0x388c183830d129e 0x2bf444d89551bfa 0x1b4080805900a6) (w 0x17fe6f48dd7111e 0x107c5298d2912a1 0xbbc0d1850b13f6 0xc1c186894f0e0a)) (q (w 0x223c44d89551c46 0x256250fcde91bae 0x256c50f83791696 0x2bf40b9886d0bfe) (w 0x38c47b80e5127e 0x375c447806d0202 0x87408245ff9bd2 0x204116421d87f6))))) (q (q (q (q (w 0x115c6b1421d843a 0x27ec2c38246943f 0x342423b848500da 0xddc0cf870505e2) (w 0xc241ba837906d2 0x11da2c3cde9061a 0x2acc50f44778836 0x11fc123828f03de)) (q (w 0x13fc06d8d09090a 0xde41b483fd08ee 0x6e40e0819b1bd2 0x61c52c82170426) (w 0x8540808059020a 0x2c345f742138b0e 0x16410983071c16 0x854082810102e6))) (q (q (w 0x197462742138b0e 0x85e2998949042b 0x250250fc5331295 0x85e50f82170a66) (w 0x14242a981a30bfe 0x39410981c114c2 0x142c20b806d0202 0x37a418382f10e0a)) (q (w 0x1d6a6b1c5870336 0x250c4a6868b075e 0x14cc4c5894910d6 0x1d1c2c283ff14a6) (w 0x1a0c0728d631956 0x1b453081730202 0x34cc28584171bba 0x2c9c37f870505e2)))) (q (q (q (w 0x66c2ff8de9060e 0x84c2c381b90382 0x212c2ad894a94a7 0x39453082170a66) (w 0xde41bb81a30bfe 0x87411081010382 0x358e2c3821314a6 0x154c06d8a61042d)) (q (w 0x4046b18c3308ee 0xde41bb821d0442 0x68c0e0821314a6 0x37a42ff85870336) (w 0x18c432a8b1e8427 0x6c40d42178e12 0x87641880170022 0x1d2a110c8a10bc1))) (q (q (w 0xefc18f44778aea 0x9c413d86c88b0f 0xc4402280d48bff 0x14429448a18626) (w 0x19845054a53809a 0xc2fe85fb0922 0x1c3c2248b28963f 0x358e2158ee89653)) (q (w 0x375e38e858f0ea9 0xc2c785951415 0x380e3b78cac9bfb 0x2d0258ec0031639) (w 0xc3c44b418006 0x2600180088f13 0x1e323cac0030f29 0xc3c9478d8006)))))))) (q (q (q (q (q (q (q (w 0x1ef600187bc8f27 0x1ee23dfc0030f7d 0xc3c847b98006 0x1ed600187b48f23) (w 0x282a119c0030465 0xc68b4a0b8006 0xae600182b89a2f 0xaa1b3c00306cd)) (q (w 0xc3e1402b8006 0x394e0018eea8f87 0x3c2a734c0031de9 0x15042e040038006) (w 0x3afe215846a9d2b 0x1ece3c987b303cd 0x3b061d1815f07d1 0x12fc762c5410b85))) (q (q (w 0x29bc2848ec78a5a 0x3ba6073871309f6 0x1ef2671c63519c5 0x1e344054eeb8f26) (w 0x2684192480b8d32 0x3bd6748895c9ddb 0x3c2e4a081ab1185 0x19b278ac081045d)) (q (w 0x17ac08d85fb0922 0x96436f466d8356 0x1e243cc4f1784ca 0x6d43c987ac8f33) (w 0x1ee43d881e48f5b 0x4400b888e83cb 0x11ca78dc9550036 0xe4c68b4f1d8f2a)))) (q (q (q (w 0x2a4a78fc3e907de 0x14aa792c1e1075a 0x3c9e281871301da 0x3722794c1ab05fd) (w 0x125c233488d911a 0x1c643338a0a9e57 0x8b401882269e5b 0x3cc637f87449e5f)) (q (w 0x18a2799c18b0bcd 0x3cd638186f90c7a 0x3cde13582690269 0x3f255ec19d1579) (w 0xc8a79cc0e514a6 0x1c1437b8f3b81ce 0x1edc3fb855e9e7b 0xbf401487ac8fef))) (q (q (w 0x12b436247ad85f6 0xe2279fc6910eaa 0x1a627a0c235047e 0x7ac54f4f4384ea) (w 0x1daa54fc31f181e 0x9ac0464f45946e 0x3d261cd83129e8f 0x44644870b1a95)) (q (w 0x36fe3888dbe9a97 0x194c32a84eb0db5 0x194c32c87469e97 0x194c31a8e869e9b) (w 0x3247534f4f8cae 0x3d4e5f888749ea3 0x3d5617187e90625 0xc4c7abc0c901f5))))) (q (q (q (q (w 0x18a27acc06105c6 0x377419e4f5b8c66 0x3d761f883f7067b 0x3fa7afc3f71bb9) (w 0x3d5447f8f6181b2 0x3d7447383f70722 0x2a4a7aecf5f0f96 0x38c3e54f5f83ba)) (q (w 0x2d8c7ae4f6381b2 0x1c5c4d14f5d87ee 0x195c3298e869ecb 0x182a7b3c63f1d0f) (w 0x263c47f4f698c7e 0x77419088fe9ed7 0x10a43084f6d83aa 0x299c10881a31edf))) (q (q (w 0x258432b86530532 0x3dba7b8c3ff119a 0x26da7b9c6570ca6 0x35a447f4f758ada) (w 0x19643b1870d1eef 0x1e342c04f798caa 0x77c06186e909a6 0x82c18082fb0d92)) (q (w 0x7342b6801f1e36 0x1d141a0885311ce 0x8ec7a6837f06f2 0x1214240847b0cb2) (w 0x233449686530c92 0x1b222c0c68b0346 0x1c5c34587550b96 0x1b242bf8ba08b97)))) (q (q (q (w 0x1c5c4ba818d0eaa 0x172c78d4ba192f2 0x1a2c2c089791742 0x3dcc0d18f7912fa) (w 0x1214240847b0532 0x90411d82dd1eba 0x23344b08f6712ea 0x199450545819ee2)) (q (w 0x10ac63b80a88b97 0x11bc2b7845700ae 0x13b403f899308da 0x8ec16e8647030e) (w 0x4125d0c4810482 0x3d2c0c5850b08c6 0x251c29989551742 0x18543b186f70e16))) (q (q (w 0x196432a8f5d0be6 0x367416e44638b02 0x8ec231877507fe 0x391c7b544638482) (w 0x21d42e189790b1a 0xffc1fd81731e9a 0x25f42e384850902 0x1bc6c887ca87ff)) (q (w 0xffe1ff810500f2 0x23fc0ee83af062d 0x32407080e710ea 0x31de0ee820e9743) (w 0x121468e846307fd 0x3db21ffc47b0902 0x23fa231c71305da 0x6ac473846318ee)))))) (q (q (q (q (q (w 0x1e0a231c211041e 0xffc4aa846300c2 0x34744668f5d0532 0x160423d8481090a) (w 0xc846f5832287ff 0x25e459b8f4c88c7 0x37ac1904f678482 0x1f2a6f5c2ed064e)) (q (w 0x62c45a8b631bba 0x3dae1ff853312aa 0x1e0a7b6c9c11bc5 0xc7c7b18f7180f2) (w 0x25540c585d90406 0x18547ae82410a66 0x239c0d58f7707fe 0x23342c082991ed6))) (q (q (w 0x16062b6895487ff 0x1dc43a383fb15f9 0x3d7632c83ff0ca6 0x1b2c26a8d4712a9) (w 0xa647ae89790cba 0x121424082d1043a 0xffc169897508f6 0x25843218e869ebb)) (q (w 0x3d767ae83ff1ed7 0x1d1436484d50b01 0x87432986590532 0x11ec242848105a2) (w 0xb4c4ba89790d16 0x16067ae897d07fe 0x3c6c7b9c4d50d91 0x87414c85810efa)))) (q (q (q (w 0x11ec242848105a2 0x25d47ae897d0d16 0x8764bc83ff05a6 0x16065d8865d1ed5) (w 0x196427d87130e0d 0x84a7b5c2ed0cae 0x16044be4f779a8e 0xffc16989751eba)) (q (w 0x1d8a10ec21d0532 0x18e416e43ff8e12 0x1c5c39945818c7a 0x25e472888529ebb) (w 0x183477b860a9ef3 0x3dee21a86109def 0x3fa6e4c7091b91 0x117c0824f7d81ae))) (q (q (w 0xb743bf8f4a9eff 0x3dfc082808100fe 0xb760c582410476 0x251c16e853312a9) (w 0xb7610e896b0892 0x1bc299878312a9 0x7fc2c0862a9eff 0x62c082808100fe)) (q (w 0x8ec388853312aa 0x25ac16e82410caa 0x4127bfcf7f043a 0x189c2c0807f030e) (w 0x90432a823b1efe 0xb7410e896b0cae 0x3dfe02c81fe8b03 0x189c296821b01ce))))) (q (q (q (q (w 0x251c38784fb0c62 0x195c12086550b02 0x87616e821d12d6 0x8ec31c863d05b5) (w 0x2bf216ec21d0482 0x14cc4aa85818312 0x21d27c0c449128e 0x25f4082817517c6)) (q (w 0x3d2c3bc877312f2 0x87448a853312aa 0x3e1606d81009f07 0xb7c7c18449128d) (w 0x90411d82191f02 0xb743138629043a 0x3e0a7c3c6570caa 0x11244a38f8980fe))) (q (q (w 0x189c7c382d905b6 0x90432a823b05ba 0xb6a7c3c21d0cae 0x90411d82d91f12) (w 0x1c3c4a382dd043a 0x2047c14f899f0e 0x3e0c7c082de9f07 0xb7410e82410476)) (q (w 0x3e1c38789471f12 0x11b427682de9f03 0x3e240408f811792 0x251c299895505ba) (w 0x90411d8f870e1e 0x15c54a42dd843a 0x57c43a405780b6 0x5f407e4f8187da)))) (q (q (q (w 0x3e1e1768de29f07 0x1daa7c4cacd0621 0xe441ce897d0e12 0x3de27c5c6550cb2) (w 0x194c32c835306a2 0x11dc4294f798682 0xd4c1a889791f1b 0x29242954f8f91ce)) (q (w 0x3e4e06f89c49f23 0x173c3a34f958102 0x26341a089790e96 0xa64329865907ce) (w 0x3e5e2bf821d122a 0x25d43c28f6516fd 0x25540b3883105aa 0x87448a86530cb2))) (q (q (w 0x3e663a782dd12d6 0x9546c08d7d1415 0x1ba4373871d091a 0x268c5d886c91a0a) (w 0xa6449686490d16 0x24541ce82dd12d6 0x37c18f49a3843a 0x3e7602d84569f37)) (q (w 0x3e7e07280db0f95 0x3e864be85bd0ed5 0x195432c85a90ed5 0x3e9628f83169f47) (w 0xe6c1ce8fa110e9 0x3e8632a86590722 0x94612882550bf5 0x3e841ce870b12f9))))))) (q (q (q (q (q (q (w 0xd0455c88ff04ab 0x245414c83ef07da 0x376c3e54fa1843a 0x3e7460b4fa79f0a) (w 0x2bf4080818905be 0x3e9c4a3853312aa 0x8ec040822b037e 0xb7410e84810482)) (q (w 0x3ea675f87ca9f3b 0xfbc7d5c1530209 0x239c14c80811ef2 0x3e7610e89151f3a) (w 0x195432c870b10cd 0x2fae2b68bea90cf 0x8aa7d6c0f3063d 0x11b27d7c077037e))) (q (q (w 0x33045384fb180fe 0x2c3c43a4cc183ba 0x1c4c72389e90afe 0x1e543ee4b0f89f6) (w 0xbac28f84b3087e 0xc5c3ab803f0046 0x31dc5388cc10416 0x1c5c0ee839d1cce)) (q (w 0x2cac6b084168a3f 0xca26aec4651aba 0x3c9c17a85ab07b6 0x1c4c122824101da) (w 0x112c21587ca9f67 0x112c7d987cb1536 0x23fc3a788ab1aba 0x1b6c3bc89790a3e)))) (q (q (q (w 0x195432982d909e2 0x2554120823b05b6 0xb744b58f9d119a 0x24b414c821d122a) (w 0x115c21584689537 0xb74240800b00ea 0x120422b8fb080eb 0x3e1c4734d5d85ba)) (q (w 0x107c74389610236 0x1d46ae806b1daa 0x25e428f88ff1536 0x255427886db0ef2) (w 0xa6449686530caa 0x90411d82db05b2 0xb744b58f9d119a 0x251a03ac21d122a))) (q (q (w 0x2a6e03a851f8a66 0xe446098abb0819 0x54c0b583ed10a6 0x3cc10e89150532) (w 0x23fc0b5c0f314ca 0xb744b588cd1982 0x8ec7ce82d9122a 0x103654d8241043a)) (q (w 0x21d420684371f61 0xb6414c84ef14fe 0x3e74120823b05b6 0x1d603a821d122a) (w 0xa641c883d31f01 0x1702206c21d122a 0x121424080df01ce 0x13c43b986da9537))))) (q (q (q (q (w 0x299255dc6530caa 0xfb418b81530192 0x87448a829904aa 0x1e663cc80669abb) (w 0xc7a6aecd5d0a3d 0x1c34206876b1536 0x19646ae8a9b91fe 0x25f455d89550caa)) (q (w 0x3e7416c82db00ea 0x357610e82410476 0x19646ae81dd1535 0x233416e896b0caa) (w 0x1d44be8abb12aa 0x8747ce82d905b6 0x147a03ac2410476 0x16f428f4a9b8e16))) (q (q (w 0xf5c32a86590ec2 0x8741208245081a 0x2a6c3b1440d9536 0x103632a8659081a) (w 0x4122dec35910a5 0xb7c0be82db0446 0x87403a840d0dae 0x147a54dc23b0482)) (q (w 0x214c60988e71f42 0x88c10f8fab1536 0x8ec20686d705b6 0x87448a82990482) (w 0x1f3c669421f80ea 0x12246c084d70fda 0x17ec2fc86cb005a 0xb744b585eb0532)))) (q (q (q (w 0x29432189610cba 0x16c43b540a592f2 0x147e1c88875081b 0x25d416f80a505b5) (w 0x90411d86d70ede 0x87c4aa8075043a 0x23fc1cd88748f9f 0x1d8c3b3870d0b62)) (q (w 0x2a6e32a86590722 0x15bc429835907cd 0x3dd40c489791402 0x90411d82d905b6) (w 0x245454d82990ca6 0x29416f4abb843a 0x8ec3228f7512ea 0x255410e86530482))) (q (q (w 0x25543e780751576 0x3eb447f40a5843e 0xe441d1839d10ea 0x1f3e0708528843f) (w 0x25f41ce829907d9 0x3c3c10e8915014a 0x3302111c0750446 0x25f416e896b086e)) (q (w 0x8744668915014a 0x357637c830499a7 0x334e1118cd30a51 0x334c7bac57f1f11) (w 0x25ac11188cd03ba 0x2944be839d05ba 0x88e070821d122a 0x15fc669c1dd1f11)))))) (q (q (q (q (q (w 0x1b6416a85e5119a 0x25544ba88310dae 0x29fc4d1815302b6 0x1d414c8a1307da) (w 0x25f41ce82dd12d6 0x268e10e8915014a 0x88e4d1822310e9 0x2dfa4d1c7131f21)) (q (w 0x3cc4d1857f131a 0x88c47f86530cb2 0x90411d82db0dae 0xa641f3834100ea) (w 0x2944be821d122a 0x39c7cb89a296ff 0x2dfc43a8a7f12aa 0x2944be89150532))) (q (q (w 0x268e10e822311fe 0x268c1d1816b10e9 0x2454120823b05b2 0x23fc052897d043a) (w 0x3e3c7cc416b8446 0x2454329865905da 0xd04052897d043a 0xc8407983da9347)) (q (w 0xfb41f389a3064a 0x914120816b043e 0x25f410e89150532 0x88c47f8713014a) (w 0x33047d28f8882d7 0x25e210fc1dd073a 0x15bc2b688531c5a 0x25540c485e70aa6)))) (q (q (q (w 0x1b5c36c82238a66 0x90411d82d905b6 0x25f410e891500ea 0x2960b58947014a) (w 0x2554322858105bd 0x5ac4a380a50a66 0x874120823b00ea 0x11b45a4845680eb)) (q (w 0x14cc4aa818909da 0xb7c16e84810a22 0x8ec16d82190436 0x29603a8241043a) (w 0x7547438ba712c1 0x86c16e896b00ea 0x8ec4ba82db0d16 0x1d416e896b0482))) (q (q (w 0x22b44a3416b843a 0x13bc6b086d70446 0x245411d82d902d6 0x80c02e8201043a) (w 0x87603a82dd0482 0x88e27d89c11f4d 0x255460b805d08ad 0xb7424089470a66)) (q (w 0x1d410e821902d6 0x1d410e82190446 0x3e8c72383d682d7 0x1c2c12282410b52) (w 0x864101421d9376 0x1744564219809e 0x3a0216fc2030402 0x2cac7d446d980ba))))) (q (q (q (q (w 0x2d2621b8bbe9347 0x258436c82051346 0x13ec16f821b1d0e 0x8640ea896b0e16) (w 0x25f412082dd00ea 0x86c55d421982d6 0x2944aa87731e96 0x1d410c89470a66)) (q (w 0x203a03ac16b12fa 0x5ae34d80a58f7e 0x1cd210cc1a305f5 0x1bc3e5421b8e2e) (w 0x8ec592840285bb 0x20c24d1c075048a 0x1d042844abb80fa 0x282a592c30d0e0a))) (q (q (w 0x3fa5bfc6610cbe 0x107c5b64c1781c2 0x19643868ace9ac3 0xb9417d4acf8caa) (w 0x3a1e17483109d03 0x2bb27a5c7911001 0x2bb627f82f501d2 0x3e060ef843d177d)) (q (w 0x11da7c7c3971a09 0x11de3298659070a 0x239a7c8c56d0e95 0x1e3223bc85308ee) (w 0xf9a7cbc7b903b6 0x194c7724f998562 0x10361e9840c9f3b 0x3e8638c85390e65)))) (q (q (q (w 0x3e8e38d834b0e69 0x11de1a7835508ed 0x282a7d2c77d17d5 0x19642064fa7849a) (w 0x2b3a206c70d0caa 0xab41f34acf8eee 0x1ed43d74fa986ae 0x3ec624586ca9f5b)) (q (w 0x198c399848b0d89 0x86610c82248917 0x37ca7d9cfad03cd 0xe5c3de4fb58aa6) (w 0x3d8c4234fb78742 0xbb42b68ea11c22 0x3eee0b083e89f73 0x1df47b34fbd9062))) (q (q (w 0xd047c84f6792f2 0x3e46329865907ce 0x309a4e2c07d1389 0x37418987cb05c2) (w 0x20c44e280c901ae 0x3e4415882b5119a 0x27167b3891512f2 0x309e2cc80d11a45)) (q (w 0x23fc1ce89c510ea 0x3d9c48a89791f72 0x2fae3bc8bea938b 0x25e44e28f6792ea) (w 0x27143f28946938b 0x3b6443a49c592f2 0x271448a8f9197c6 0xc9c71383da9f73)))))))))) (q (q (q (q (q (w 0x3ee44a3871301ce 0xf6e3a782450482 0x37f43318fb10e65 0x24b432483e7068e) (w 0x1c5c3ab8693155e 0x1ccc2a985e09f63 0x1aec3c08fb10d7e 0x1d5c48a872b0e9e)) (q (w 0x2827d8c57f0e2e 0x90407e804b00fe 0x5d41208a950902 0x76c00f880a8097) (w 0xc5c3e582eb03ae 0x32406b80dd0626 0x1d3c496821f0096 0x1c5c3ab84b50afe))) (q (q (w 0x2d2c43a81751f62 0xf6c47f839d1cce 0x282025c9c5122a 0x90473080fb00da) (w 0x202e1208a950902 0x75403b81bf0449 0x35c06e83170f96 0x12c466880b0192)) (q (w 0x1d45a5887502ea 0x399c2bf839d0e9e 0x271448a83db11fe 0x3f40398d6e8097) (w 0x15c66080a112d6 0x202c29488cd086e 0x22ac0708175152a 0x15fc3a784810482)))) (q (q (q (w 0x24541ed88ff1cce 0x15e0258947138a 0x203c3dc8aaf0d31 0x2e840ed87950f1a) (w 0xba438b892d0c92 0xc5c13d831305d6 0x1f2c00f839d0192 0x2332405c0e501b6)) (q (w 0x36c3e5880b1c12 0x399c25a80ff01ca 0xf6c47f839d0eae 0x251c4e28717122a) (w 0x16f460a404b8096 0x21d402581530302 0x12e4e2891500ae 0x15e1c883bf1ea5))) (q (q (w 0x25d45b28b9f12c1 0x2dec3bf83411ec6 0x1d402b84090802 0xf6e176818b0e2e) (w 0xf6c405cdb5128d 0x37f46f743db8316 0x156433186651cd2 0x25d439b873510a6)) (q (w 0x10043bf834106ee 0xe441d383ad0812 0x1c5c03a892d0c92 0x2cec5b24a958316) (w 0x2cee4968649163e 0x2cec4ba877f1635 0xba413d8b9f12c2 0xc5c3e582e10dda))))) (q (w 0x32406b80dd0626 0x1d5c25a858f16f6 0x2d2c43a8a95131a 0x1c5c03a86530caa) (w 0x271402583db11fe 0x152b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,75564874335441879613825181),(3,77380661380287484403196064),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(21,342311506240749574),(37,1058469620376576127),(43,71031513205860058566467671),(56,1040456870329131143),(58,1925297),(72,44863027004546143139845368848773611526),(74,38884340957047103400135936313234882695),(81,122607224676495),(82,1652879341253935148),(83,572024229395554366),(94,1491011),(95,571987392601514006),(120,999917328669073543),(134,1153027620096835729),(136,9224371956933029240979),(137,12953297046),(141,463926291520200745),(148,122060220784775),(161,67),(163,1148557008569901229),(181,311994743918519647700338982956),(200,77077913385024565716205728),(201,127556637982853),(202,1044931882184417413),(203,15503909011),(204,633902075796053850299794063534),(217,10773132750418941878276),(218,10773348923201055662084),(219,10773348927599370608644),(222,1108007568822427798),(226,15101214877),(230,810742502202318980),(231,1026915284316102788),(232,1026919682362613892),(233,1026919682631049348),(242,262460819745340580137078677510),(243,10847144907794660253702),(244,10847144912193109417990),(255,819750800968704134),(256,1035927981531660455),(257,1035923583082487942),(258,1035927981531652230),(265,123158255804585),(266,563012082607030308),(267,631419243840446821342454792354),(268,53198971810212906476675122),(269,69827377856572),(270,1148547112696996032),(271,4685936913316963606569),(272,1153045214430617760),(273,15772344456),(280,100616656650375),(281,1806001728584532012),(296,55531914371117),(298,1058464114294644791),(318,30239925592079),(328,549707643026093256057979797638),(330,131957436235919),(348,277330607695589446404865884176),(357,633902377769060657947357741201),(366,129202415280260),(367,1035946123473518759),(379,837769598330101906),(397,103907406004260),(399,104465886920854),(403,1107989974220185750),(413,9261116804849248575650),(414,12617949344),(415,1153060608667295932),(433,117268165960611931365933084),(435,307041168527758110209454997532),(437,8633945525139679756445),(441,9335106447525364908189),(476,8633945526239057166495),(481,106113543618696),(493,71032693806487978856407165),(511,9445881521099197178046),(518,1148547112696733855),(519,887309742778679428),(522,222108194734179),(523,887298196832829572),(524,896305396087570564),(525,950348591616016516),(526,124804368744580),(528,178125984538628),(531,1044949476517675141),(541,463924642990972935),(543,1468220762757849094),(544,1468229558850871302),(552,9335178524913699397813),(555,1035945575865442438),(561,74357424264358147099312296),(568,1013431976714305617),(569,15053020595190753755202),(571,9335110970908885884973),(574,932334193106534532),(577,986377388634980484),(579,119860593524899),(581,563017031214809165),(593,995390086119030925),(597,1468229559052197894),(636,1801489334743490578),(642,9445818439365110866080),(655,631424986976139924706102337566),(660,122060220711062),(663,123709488226454),(679,1794203),(704,15100878993),(706,1144031963700273247),(707,869295344537821334),(719,2555846082366163931527589801771038),(734,1058431682728173629),(741,20771479616327491572077834781940203566),(748,12282232967),(758,1148557009375518910),(760,15436906723),(762,4501496501875354517541),(767,62127776063527),(771,139103590686935),(786,131404995559591),(789,1071984270166769830),(791,9408924972109419520162),(821,13429734148748914294828),(822,901257829432699492432431382569),(823,13429788191944442740780),(833,1080994217999302828),(834,1135039063399170220),(835,1135037413527748780),(844,13503521126143398363182),(845,13503584177088541343790),(846,13503584176538181550126),(857,1144046262788341966),(858,563000534513369133),(859,1144046262788145326),(860,1144045712428351662),(865,37480722203630075017445425),(871,631425893670518145924963147938),(876,1108003719927357575),(918,37782953708079925550268453),(924,4612235513113438691357),(942,1076430138117963838),(947,1153061708313116862),(948,8486322015906839584791),(961,15101075592),(964,1751936540138848260),(965,869299192425062449),(966,1787965337157812228),(967,1153027620096827559),(968,1751958533056086060),(969,1823994134176776196),(970,1842008532686258180),(971,945855437886111891),(972,2435051291319650533380),(973,3350793),(974,3318031),(976,9445881516150992003248),(977,3252503),(979,3350807),(981,3252517),(982,2028404386586195586886435954900998),(984,3252519),(985,252559716987521837668862312452),(986,1769972931565568044),(987,14352044320389790793794),(988,1783483730447679532),(989,14499618272979467206722),(990,1819512527466643500),(991,1842030525603495980),(993,311992928795602618697247981598),(996,8389484636),(997,129202415255684),(998,15503909047),(999,122060220711071),(1000,32039854985043497856811012),(1001,9076843046387410346119),(1002,3318085),(1005,3318087),(1007,14794766178158820032578),(1008,14942340130748496445506),(1009,14610298737421724516418),(1010,16980386007),(1011,3318097),(1012,1310743),(1015,80273342496875),(1017,756685010740740136),(1019,262472305979671133941301526556),(1021,47832447107091),(1022,1026900988382969956),(1023,864771401797632064),(1025,307042076661112988414421516332),(1027,1134987379439861884),(1029,129204898496598),(1030,1143994578694602878),(1032,1080944183911415920),(1033,963850593599782998),(1034,819735405523927094),(1037,657604719426961424),(1041,8855301925678172479529),(1042,11342708886),(1043,8634116662475879710870),(1053,1153054010859307153),(1059,125356473729174),(1060,1035908187637710950),(1069,15101255837),(1075,1153061708111814871),(1076,711649014467035166),(1086,1148550411231920335),(1088,1135039063399309484),(1090,72544293960510362747142301),(1092,1108003719927685303),(1094,5172640920948884651417298712109218),(1095,1008886589873487968),(1097,810728206269186100),(1098,9482495749231247368342),(1100,9408924951217557463185),(1102,140754468741308),(1104,84023517582450822507380754),(1106,140754468741181),(1107,11342626949),(1110,118210789040263),(1112,1148555906575147164),(1114,12148080787),(1120,8486470663287281696936),(1133,486444288650321940),(1144,17114521807),(1145,1148557009375469730),(1155,77380661434359820882550991),(1156,132506655137927),(1167,864791743903596608),(1169,1031432077814243388),(1170,118209782030471),(1171,391848905400557599),(1173,486444289657053225),(1175,454900949786730537),(1176,139103321735302),(1178,1134992872366907445),(1179,1228935),(1180,132506520920200),(1181,2398315442904628437009),(1182,1026920232789541001),(1218,292766964819165215),(1219,292766964819157021),(1220,123159665180736),(1221,123159665098806),(1222,69827377741886),(1223,572025878461472799),(1224,9408893426020367302818),(1225,9408852908468268966048),(1226,108313439240333),(1227,106115020243101),(1228,1148536116574019782),(1229,463909248217432086),(1230,572025878662799391),(1231,1416241616446957777358985134688689933623803908),(1232,1071984270166614182),(1233,77380550672819037238968500),(1234,1153061708313116883),(1235,66498963579883554308505740),(1236,67624126308374),(1237,572008833883758614),(1238,8302039248048467902494),(1239,2056412),(1240,140754468831452),(1241,34088551882774),(1242,391847256133115935),(1243,1153061709319864540),(1244,1148539965200285846),(1245,17114521759),(1246,69827377725500),(1247,83021986971678),(1248,1720453),(1249,2056325),(1250,1058469619637936252),(1251,60480052568134),(1252,1148557007965921468),(1253,12950091770787864870978),(1254,106113677393950),(1255,675614717339238430),(1256,1153054010859307228),(1257,1148557009375428796),(1258,1148557007965921461),(1259,9408852909568585900192),(1260,1148541614803132575),(1261,9408979012007419617453),(1262,7932847631706153353351),(1263,1148518521434792086),(1264,1148518522240098454),(1265,1049444273005002792),(1266,1062975421309026473),(1267,127008023134358),(1268,1108009217821393055),(1269,15101214925),(1270,1153061709319864508),(1271,122060220391559),(1272,572024229194113079),(1273,1148557008301686972),(1274,869283249371987996),(1275,9408830389920510238877),(1276,16577429685),(1277,8633945523490613698722),(1278,1843405),(1279,9445818439364976648352),(1280,1153054010859290784),(1281,30240126828564),(1282,1004356049392238624),(1283,1148536115768320150),(1284,1153060608666992819),(1285,262470492037476332793191841836),(1286,12617949331),(1287,9445818439365111021737),(1288,968383332164452484),(1289,571992890830938160),(1290,1153061705292841119),(1291,1153060609606778941),(1292,1802455),(1293,1148522370866495638),(1294,855784545856962695),(1295,138552827412577),(1296,132506520920197),(1297,140754468380829),(1298,87421711728776),(1299,16980263069),(1300,756693258620698654),(1301,127557107761288),(1302,1053947328648847525),(1303,1108003719927218311),(1304,9408852908469007302810),(1305,1679517),(1306,139100503318685),(1307,9408893424920318804130),(1308,810736450055700532),(1309,963858837386477632),(1310,88521222914112),(1311,88521222914078),(1312,127554691555464),(1313,123705595445384),(1314,1013428126947205270),(1315,69825297342526),(1316,116010759012502),(1317,9335052421375286984858),(1318,1153045213624926301),(1319,1153061707440586911),(1320,9371806280889343991966),(1321,122060220211335),(1322,1144045712428294318),(1323,77379886544987041975279776),(1324,12953297032),(1325,118207634505758),(1326,14429905059),(1327,1143997327339405366),(1328,1085473624411127944),(1329,563017030140600349),(1330,10738647185),(1331,1310729),(1332,3579091739247529664529),(1333,121504424476732),(1334,15369650309),(1335,135254830145686),(1336,571992890495352870),(1337,292766964819296287),(1338,127558718603428),(1339,562979093835186205),(1340,13540387581146570522690),(1341,2271904730338006202848682145497134),(1342,571992890025443359),(1343,572010483352469535),(1344,9445881522749001547998),(1345,262474421784165260546250407945),(1346,623994323983129723818510745796),(1347,9335106447525834768546),(1348,14094467165),(1349,32989040255012),(1350,4612194984565687156772),(1351,12282405028),(1352,9335097462319832735940),(1353,34088551882790),(1354,1058469619637936215),(1355,628947897528820497584986800278),(1356,9224412492627606724791),(1357,9445881512851986194495),(1358,454892702644117542),(1359,631420149206578397316054794390),(1360,571992890495377446),(1361,633898146528692003996467200157),(1362,8855464076159572877366),(1363,633898146676441616215547707565),(1364,9445818464106941382829),(1365,5192920853161189796119410466488524),(1366,1148555905367113890),(1367,563017031214440493),(1368,38388007008284184792236081),(1369,5192920853161189796119410466226348),(1370,563017029805252677),(1371,887309742778802308),(1372,103366375415972),(1373,129203958784016),(1374,8634116660276118233255),(1375,463901001477644326),(1376,67627213692996),(1377,633896029395861152452834492561),(1378,8633927506343123763357),(1379,4169419059958408093734),(1380,12148162733),(1381,103366241058867),(1382,69825297104947),(1383,1148547112696815799),(1384,77078245480485829578571935),(1385,9408947493956786569375),(1386,9224227824150620070042),(1387,391848905400434719),(1388,9445881522749001547966),(1389,30240126844950),(1390,1720413),(1391,1044961022799282309),(1392,9408965508355497320607),(1393,8117414157133750182035),(1394,68725651243059),(1395,563000534983155732),(1396,15369732229),(1397,1126035161940942995),(1398,100615985537171),(1399,824246153520529555),(1400,936835043887792261),(1401,8117553784115428581533),(1402,1228833),(1403,563017031214735452),(1404,563017031214342189),(1405,9298023808193998979227),(1406,1384608),(1407,292766963879641105),(1408,7084252354570109820981),(1409,8633945525140149616802),(1410,14161453220),(1411,9298023809293577765020),(1412,1802309),(1413,120953527640162),(1414,1761476),(1415,71032693905567167034638401),(1416,572024228724351007),(1417,59380406312996),(1418,391848905400533023),(1419,9445818464106941358256),(1420,572024230469492830),(1422,2150128559605231334346751075393563),(1423,18777495625973433720823837405930176548),(1424,633897844481704544924962390160),(1425,9076811512392852299974),(1426,1157564204603302052),(1427,12617965749),(1428,127008694296791),(1429,118210789040275),(1430,135254360244374),(1431,118210789040278),(1432,631420150497895528918162882720),(1433,77380144848956314797605031),(1434,9408965501208202059959),(1435,869298644079460476),(1436,8560329705973257527465),(1438,1144046262788087982),(1439,8117414164280978440349),(1440,314470321470415540720478142508),(1441,77078319244940828349309135),(1442,99517749002373),(1443,1148557009375502556),(1444,109408320004134),(1445,572025877991710751),(1446,9445881510650816422063),(1447,1153045214430601376),(1448,1153060607928934560),(1449,1153045213624926303),(1450,69827377872990),(1451,633898146528692006745246269599),(1452,9445818456959444705440),(1453,9445746393866908729503),(1454,9445818456958974943392),(1455,9445746396066401747101),(1456,74357424264358147099336872),(1457,1310853),(1458,563017031214735420),(1459,633902378359536635932738773170),(1460,1153027620231151775),(1461,14093983877),(1462,1605725),(1463,12148162621),(1464,9445602264932722991264),(1465,633898146528692006746655572128),(1466,1040435979809603759),(1467,109408319979558),(1468,1148524020133937318),(1469,15101075606),(1470,9445872513900143747260),(1471,2292182188181463838263381710028846),(1472,9076843046387410083975),(1473,132506252263593),(1474,124807187701924),(1475,15235195044),(1476,8781690634858913120422),(1477,77380661420849018577494191),(1478,9408911461862038323366),(1479,9408911461862038347942),(1480,1013430327111630998),(1481,633898146528692003997742284960),(1482,1040432131183132807),(1483,9445818439364506919072),(1484,68726255394893),(1485,42540468498609103542788855944636022918),(1486,9298023808193663434908),(1487,125906229543045),(1489,1108016912255041711),(1490,1107986125795221654),(1491,60480052568102),(1492,1044962121102721159),(1493,963870386419851397),(1494,100615380787239),(1495,2023644),(1496,572019282331623472),(1497,1080943079768596521),(1498,141302345474184),(1499,1107986125593821247),(1500,9445602261084432236694),(1501,1148524020133961878),(1502,8117414159882596360325),(1503,56631627399206),(1504,631425893486019157450353451170),(1505,8781650092015765151889),(1506,631423777865852868787929751714),(1507,9445872502353862033589),(1508,1085494518890414216),(1509,633896030576466281221019943071),(1510,9261305965378909757502),(1511,1482915),(1512,16980386002),(1513,1153045214430232671),(1514,9335106449725394895010),(1515,1135011022027219100),(1516,9445881518900173586611),(1517,9076870068535266418886),(1518,609136323133309965396133789758),(1519,12282232991),(1520,1085494518889906311),(1521,572025877991792671),(1522,9297978754048064987190),(1523,633902378211998707192077582498),(1524,140200014946463),(1525,139104396075233),(1526,9297978755151536250903),(1527,7896021713497137275014),(1528,572025877991768095),(1529,125355601207437),(1530,77380144857964065217847501),(1531,9408893443614701092999),(1532,9445872513899875238061),(1533,77380587633869427754893516),(1534,633901773527709959895014596805),(1535,1153060608935756001),(1536,8855301951524280041616),(1537,631425591586592153365460287678),(1538,572004985123282975),(1539,120958427218088),(1540,8634058124478226407589),(1541,32989040254996),(1542,125906229469331),(1543,77077654900915705845399702),(1544,1720389),(1545,292763116058705949),(1546,571992890830749727),(1547,14429716639),(1548,77380661380311127124476073),(1549,122407650373614628820762655),(1550,8855473082259450224692),(1551,1144014365272825887),(1552,72542264296171572142972959),(1553,508942496181780497),(1554,8560113498003617153156),(1555,572004985794387999),(1556,100617462030469),(1557,810733703222796349),(1558,63777589254200074196631684),(1559,633901773527669423098173849757),(1560,950367834143244420),(1561,120957151789188),(1562,824251100920053800),(1563,824257697989820468),(1564,292764215905869853),(1565,5192928280801167231442936556495010),(1566,454896551270432809),(1567,9445881489758954578080),(1568,76473450475217251263070368),(1569,3800484172986658922532),(1570,14765670469),(1571,553998283530739753),(1572,4612194980714644938793),(1573,980486596373007170792585642030),(1574,68916889132202542184530077),(1575,563009333827960868),(1576,1071983720075550886),(1577,90716488089668),(1578,1080994217999302821),(1579,1080994217999442085),(1580,9445881522749001416894),(1581,12617998517),(1582,4685981958111746252841),(1583,69825498669118),(1584,508967237811044429),(1585,495452590638030889),(1586,508942496047636512),(1587,7584178224),(1588,454892702778163205),(1589,968373436358566035),(1590,34088551628819),(1591,1080994217999442092),(1592,103366241173541),(1593,1153060607593251003),(1594,62871780364728738858016908),(1595,463901001410486280),(1596,463924642386993193),(1597,463926291654434857),(1598,572017632325591071),(1599,8302025739450421870751),(1600,140202162667727),(1601,16980263117),(1602,981897982156210240),(1603,247725470047715335),(1604,1144034165945630846),(1605,9408979023552426025150),(1606,77077913200374231879385247),(1607,572019281996038214),(1608,572019281996062790),(1609,572024229194063903),(1610,7584178256),(1611,9408979023553500029150),(1612,563012082741321796),(1613,138553766846531),(1614,16912310332),(1615,572025879736918076),(1616,968387732626989206),(1617,68725651243067),(1618,68725651234845),(1619,9408965508355497582782),(1620,69827176046639),(1621,1148557009039663292),(1622,9445881522747390484639),(1623,486444287844851717),(1624,69822948237350),(1625,15503966423),(1626,12953313430),(1627,9408979023553701462238),(1628,69521499588933697965695072),(1629,122060220588191),(1630,7181475876),(1631,77077913330981370322133154),(1632,4685936903971114770473),(1633,247725470584791078),(1634,1026940575633997924),(1635,68725651284027),(1636,9408979012556504359090),(1637,9445872508950931742893),(1638,56631425687559),(1639,3800484178484821090336),(1640,139101174423733),(1641,4685936917165052977193),(1642,77380661380308928101482672),(1643,59380540940356),(1644,55531578957860),(1645,8523702366),(1646,69826371149918),(1647,69825297129531),(1648,9445881516150925017278),(1649,1108016365720871127),(1650,1148550411634622679),(1651,56631627014151),(1652,563017030409003053),(1653,572025876515348512),(1654,563009333827764284),(1655,108312969494662),(1656,562985691508899871),(1657,76473450488747290592059524),(1658,184668476852469765),(1659,132506252222621),(1660,1044935730206638215),(1661,14765711556),(1662,105011884277854),(1663,118207567093831),(1664,90716957876292),(1665,118203875909655),(1666,69826370846779),(1667,1139532212363051036),(1668,1135030266031128732),(1669,69826572509251),(1670,9445881522748665594029),(1671,118210117935237),(1672,9076653868811560337447),(1673,70730204196258027511496836),(1674,15053047628335000698926),(1675,14905446628855839596585),(1676,74357830281905344559374511),(1677,1148557009375109293),(1678,981902380337037398),(1679,9408947493957323702462),(1680,118211594346631),(1681,572008834085085206),(1682,631423777865834847792350462114),(1683,16846127300),(1684,56631627382820),(1685,8892402622299001897102),(1686,77378373754336014173986961),(1687,463926292258414633),(1688,1144032512986611838),(1689,1720525),(1690,122060219670551),(1691,1044962121573073032),(1692,9445872508951535780027),(1693,5192923331761462141452026243301538),(1694,139652339056737),(1695,563017030140698653),(1696,122408425186410819356295234),(1697,9076883579334148350118),(1698,8228216242957416915008),(1699,15101075625),(1700,8892384591956164354210),(1701,633892403540852115988185915518),(1702,12617949347),(1703,16845807780),(1704,9076838533990616055943),(1705,1080983771162443888),(1706,1761413),(1707,127008492937366),(1708,1108003719927685279),(1709,1044949476047986823),(1710,135802303979684),(1711,609136625549358428175966994566),(1712,761925),(1713,114362498031749),(1714,127557309087877),(1715,292764215570333727),(1716,463901001410486308),(1717,15638126791),(1718,633902378359595187678180262094),(1719,8523395679379461947524),(1720,14315123789751604518916),(1721,1153061709319905485),(1722,1067456478062223533),(1723,116011094679716),(1724,9445881514501254799550),(1725,1468220762757849127),(1726,463906499438460975),(1727,463901001544548359),(1728,56631426162767),(1729,7674638256168252850309),(1730,9076667379610442653865),(1731,140202431144134),(1732,9408947495606859612358),(1733,563017030878896181),(1734,981886983952621719),(1735,108313439436965),(1736,14429716627),(1737,515044718053547161499015979150),(1738,1153045214564835488),(1739,1153045213557817503),(1740,572025879736934494),(1741,5192928283521803777459651633201326),(1742,1310865),(1743,824251101524033576),(1744,1035950524204638342),(1745,1139548159443050557),(1746,633902378470239620021729198242),(1747,756692158707171368),(1748,9335178533710866424028),(1749,16980385988),(1750,9445872513900143747292),(1751,1605811),(1752,99516540854405),(1753,4612194980715181908021),(1754,14429905056),(1755,77077913385045457242562722),(1756,121508719468666),(1757,77380144830940816776732848),(1758,135252212596871),(1759,1040432131183288470),(1760,9297915703655429546024),(1761,130298906689604),(1762,1108007568553951415),(1763,855784546259615879),(1764,9408979019154983493822),(1765,10738606213),(1766,14647174191377277050886),(1767,508966138030718993),(1768,950348591616041092),(1769,572019281996005438),(1770,4685981958111477899295),(1771,69826371084375),(1772,118208238518407),(1773,14429520007),(1774,1310855),(1775,1157533419083047045),(1776,1044961020786155684),(1777,1026920232789540996),(1778,1062977070912282788),(1779,120957823156389),(1780,12148088965),(1781,74357424264358147300638888),(1782,140204712665245),(1784,743162665241452636),(1785,15369732306),(1786,563012082606833700),(1787,1035925232349929606),(1788,69520245214845237038596230),(1789,9445818463007429894320),(1790,2576128491667288936085707345477676),(1791,59380540940324),(1792,1153054010859307168),(1793,9408979012007553851551),(1794,14765670533),(1795,4612194980714980483113),(1796,11342708869),(1797,108314513285254),(1798,9445881516150522241214),(1799,9445881516150320775343),(1800,1802373),(1801,7248584771),(1802,1013431976714305681),(1803,815249395867729988),(1804,114362498449541),(1805,8818588628804915822788),(1806,1148524020133838998),(1807,9076870068535266394319),(1808,1148545463832297679),(1809,125906699329705),(1810,9445881521099398504670),(1811,15100797078),(1812,9445881514501254660255),(1813,11074273413),(1814,572025878327336989),(1815,981890832444645522),(1816,1876178),(1817,1040449725517054102),(1818,810740302977540228),(1819,70126147096801536703266948),(1820,125905088258108),(1821,1153045214564843713),(1822,9445872506202152771741),(1823,12953395355),(1824,1384598),(1825,1228933),(1826,77078097838972647616594086),(1827,14899929271),(1828,9445872513898734166173),(1829,1044962121572974728),(1830,9445881514500046700703),(1831,9445881516149314142367),(1832,1139548160517439645),(1833,144296838723723621971026709771024144056324),(1834,16979828869),(1835,9445746397715132317841),(1836,1108003719927685270),(1837,16980304077),(1838,10671538321),(1839,16980304029),(1841,1148544913002610895),(1842,292768063391268881),(1843,572025878461554743),(1844,2576128490155799620174094440783916),(1845,76775091584784699926102177),(1846,12147204147),(1847,1153045214563803169),(1848,1013431972687224913),(1849,135254830145734),(1850,1108007568553951367),(1851,1080994217999245484),(1852,436884901674221599),(1853,135254360342663),(1854,4612240016713468903485),(1855,1144046262788284590),(1856,32989308690468),(1857,9445746397716004724893),(1858,262470492332655769768214151186),(1859,34088820334630),(1860,10671423623),(1861,8449491560009442959410),(1862,141304224317621),(1863,292763116192899092),(1864,1876183),(1865,1013431976714674336),(1866,8265145769249180598430),(1867,1876115),(1868,10738647175),(1869,10738720903),(1870,1139534415682830529),(1871,123709487833223),(1872,1876188),(1873,15369732311),(1874,1802387),(1875,15503909014),(1876,118209647952019),(1877,4685765757837211066397),(1878,1153061706366836926),(1879,1044962121103302852),(1880,8302034753246813479069),(1881,1802459),(1882,571992890495352854),(1883,571992890495377430),(1884,1108007568822427783),(1885,1843419),(1886,508967236401635369),(1887,127556637491333),(1888,572010483352567839),(1889,83017289097266),(1890,9371954918371362455710),(1891,5152341173534926836467689682354326),(1892,9445818463007429746864),(1893,132506520838351),(1894,1044962121103302792),(1895,436884902144081949),(1896,5571511255235857735735),(1897,1062977070777917636),(1898,1085495068646211720),(1899,1153045212618539184),(1900,15100993695),(1901,8560329682331811217544),(1902,127557309071529),(1903,1040424433796546693),(1904,139103322128580),(1905,1148557009039925468),(1906,140204713017569),(1907,562985691710398496),(1908,1144037465084321950),(1909,262463237744553761983627837444),(1910,74357719601440899416244374),(1911,1040435979809603750),(1912,9408911461862038323398),(1913,9408924972660920205478),(1914,126458266435684),(1915,71335183677961894102401192),(1916,584377824689863841435209760933),(1917,711647912471830561),(1918,1053966022494265479),(1919,633901773896631326170330546338),(1920,1080985420429500528),(1921,87421711614087),(1922,572025878662783005),(1923,563017029805056045),(1924,122060220711095),(1925,8412679160296561352741),(1926,87421241925768),(1927,10067443745),(1928,15100797064),(1929,562985691240456221),(1930,127555161366692),(1931,8892402627796626940069),(1932,1108003719927611575),(1933,1008926177124515936),(1934,262470492037476332790507159556),(1935,122105418783588137889505312),(1936,292768064666329117),(1937,562985691710218269),(1938,572013781216305199),(1939,122060220588179),(1940,454892702778335252),(1941,995408230879887496),(1942,20771682440423528494610438377968091180),(1943,1044931881915957381),(1944,1153060608667254963),(1945,1153045214430625985),(1946,1071983716921057446),(1947,1067474069577007261),(1948,122060220399751),(1949,1108003718585311410),(1950,118211661512887),(1951,572024230469533775),(1952,864795044384989340),(1953,13503521126143398363185),(1954,5172633493308538258687149508755618),(1955,1067465272343003277),(1956,292764215704543254),(1957,1643872141999194156),(1958,140754468823228),(1959,15772475621),(1960,15503908887),(1962,87965091422261),(1963,10738532375),(1964,720610028931162121),(1965,74357830308926942525276326),(1966,69827377856604),(1967,463904850171043881),(1968,12282232979),(1969,129204898422916),(1970,572025879736934462),(1971,139103993340016),(1972,1085497267938148548),(1973,129207046168757),(1974,1026936175909552296),(1975,129757741858980),(1976,15101075589),(1977,508967237542346769),(1978,1004372540053184550),(1979,12953493673),(1980,129196978839605),(1981,1062975421308764293),(1982,10738720915),(1983,819750800968704151),(1984,463926292795170823),(1985,86321730297992),(1986,14429610120),(1987,1026921332502495364),(1988,572008833883758630),(1989,8671010168207565119543),(1990,76473782525640869852708892),(1991,69826370871355),(1992,71032693761421192498700353),(1993,123707340349576),(1994,123707340431519),(1995,17613609726801645310645872814238875652),(1996,508942496182009897),(1997,104465886920863),(1998,140204713009377),(1999,129207045906564),(2000,68726725271643),(2001,68726724976693),(2002,139103993340097),(2003,2150158270771006118243477641109550),(2004,563012080190865453),(2005,1114145),(2006,1328620168083259436),(2007,1044934630695026821),(2009,262474118076930293647676858374),(2010,15369650269),(2011,14905541226988472623148),(2013,292768064666312721),(2014,8670618268728119754781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740172,get4 s2740172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2c2048ddf1619 0x3fc07080e507ba 0xf6c54a89471b22 0x9044e2804b0316) (w 0x12e3a78075048a 0x4121edcbeb12f1 0x3d8c2b6850f0066 0x27164aa897901fe)) (q (w 0x21d441882b514f9 0x2a560a981750312 0x284c15a8abb01f9 0xb8c1ce83130192) (w 0x25d454a8f791577 0x255402588e707b6 0x6a40d5899e9637 0x284c10884770686))) (q (q (w 0x2c6c46682b11eb2 0xe7418980d3019a 0x2a544e288ff05c6 0x24b432483db12ea) (w 0x255402588e7122a 0xd447c643db92f2 0x2a5407f44778682 0x27167b380e7122a)) (q (w 0x194c32c84771575 0x11de54a804b11ce 0x23341588f791425 0x271447f891508ee) (w 0x251c7b3804b11ce 0xf6e4aa897907b6 0x11de4aa89151f22 0x1c5c23b8b0f128d)))) (q (q (q (w 0x11de1ed891512aa 0x12d429c81230fed 0x399c605875707d2 0x124c23b88ff073a) (w 0x1c5c1a98735137a 0x24b4324891507b6 0xf6e4aa804b11ce 0x258407f8ae91ec5)) (q (w 0x25d439b8b650aa6 0x268c200877f0682 0x1c5c0c5807500ae 0x202c0258fa512f2) (w 0x3a844b040578316 0x1f2a23bc5530356 0x377408280d700ee 0xbec23b88cd196a))) (q (q (w 0xb8c38b818b0e6e 0x3e944bc8b4b10ea 0x15c47f804b11ce 0x1f2c0348f0288ef) (w 0x4d40858037132a 0x8ec2b7850f0266 0xd041af88531017 0x62c5a5887508ee)) (q (w 0x12c4738fa512f2 0x21d223bc05711fe 0x3240708313075e 0x11dc4a380ff1347) (w 0x62c02b88ff05c6 0x255402588e707b6 0x1dcc2788b328097 0xac415789751062))))) (q (q (q (q (w 0x184027820f0406 0x75403a86530482 0x4041928057919a 0x6041c643db8e1a) (w 0x3d8c1838b4508ef 0x3e74122823b07b6 0xc321edc2ed122a 0x1dc0df810508ee)) (q (w 0x8ec1ed8e411ec6 0x18a21edcf9d048a 0x31dc4b5821708be 0x8ec03f8831055e) (w 0x195c12288ab0caa 0x31dc4b5447780c2 0xe34638820c9157 0x14244b5856f03ba))) (q (q (w 0x11dc37b86f90e12 0x91411d806100ae 0xf6c47f89151f3a 0x3c4c4294057919a) (w 0x11de0ba818110ea 0x23fc23b805701f9 0x24547ce897907b6 0x15bc2de873a80af)) (q (w 0x25d4287865d0aa6 0x3d3c31c845b12c2 0x195c32a86310c52 0x2b5c28f83168b7b) (w 0x19642de896b03ba 0x2b9228fc0c90caa 0x774429831506b2 0x14244b585530ade)))) (q (q (q (w 0x3dfc28f86f70e12 0x90446680570192 0x23fc48a8f9d12f2 0x2554025897d07b6) (w 0xf6c47f847715fa 0x25f44aa8f9d12f2 0x22d202bc9150096 0x377407f80f71eee)) (q (w 0x62c5678777142a 0x25f44aa807500ae 0x21d202bc5110096 0xf6e1c883c7136a) (w 0x20c43b984f10dc1 0x195415882af12ea 0x258228fc0750ca6 0x4cc703811d1d2e))) (q (q (w 0x1dcc42985cf12ea 0x2a6c0a981570ed6 0x147c1f383ef0722 0x121412286550cb2) (w 0x3fa2dec35310ea 0x27160c08e091ec6 0x3d8c0518d831061 0x174c4ba80ff056a)) (q (w 0x2a6c3b587730baa 0x55c1f483ef0722 0x16f446689c510a6 0x3e744bc838b06a6) (w 0x8ec386840d10ea 0x91412086550cb2 0x28e473891500ea 0xf9c0308f8b1155)))))) (q (q (q (q (q (w 0x2454466851f020a 0x39c4365440d91fe 0x147e12986b50496 0x1eb43dc871b16c9) (w 0xbec49686490a3e 0xc4c13880450f1a 0x11dc49683e71526 0x302c17182fb0052)) (q (w 0x30446d9427186a6 0xe643b580030dee 0x147c13883910726 0x24b432486550cb2) (w 0x302c17d802908ee 0x2c5443a85b106a6 0x9c61718f9d12f2 0x1b842788a9b1f79))) (q (q (w 0x30c13889750ee6 0x1034103880b10a6 0x11dc58a88750b62 0x25e41c583531816) (w 0x28c47f82e31f3a 0x91432a823b122a 0x25f44aa80750ca6 0x28e02b88e70096)) (q (w 0x21d40ee80d10629 0x1d9c1ff85b112d6 0x1ddc32a865907b6 0x9c656788ff05c6) (w 0x28c1388d471199 0x25f44aa805711ce 0x1ddc10e40578096 0x25f402b894710ce)))) (q (q (q (w 0x186a025c9550096 0x1a2c58c80578dce 0x8760b28c128147 0x31a138c0d30f19) (w 0x186a063c7890f3e 0x12a1c5c27704fe 0xb8468843db8a66 0xbd44e087ca881b)) (q (w 0xe4427d8d210646 0xf6c4a3871301ce 0x54c532883088ef 0x23341f383e9055e) (w 0x24541ed894701ce 0x251c0738e4108ee 0x82417d451f87b6 0x1e922dec3e71526))) (q (q (w 0x39722e9c8a10012 0x21d4418865381c2 0x9541f4815f02ce 0x12c48a851f11fe) (w 0x80a28fc3db128e 0xc7c29686d90892 0x90407387131e7a 0x18c23c4c3db128e)) (q (w 0x1c2c3b5896b0a4a 0x268c18a897d03ba 0x195432c80c91efe 0x23fc46686570482) (w 0x88c45a82dc8f3f 0x88e1ed89471aaa 0xbec0d58e9112c1 0x23fc11188e705c6))))) (q (q (q (q (w 0xf6c4a383910f12 0x171c10942dd919a 0x202e28f82dd0096 0x1f2c0ea80770449) (w 0x32407280db062a 0xbec0d18e4100ea 0x251c23b88ff05c6 0x202c47382dd07b6)) (q (w 0x1f2c08c8ea880eb 0x1bc03c817302fe 0x1214122810101fe 0x171c109822285bb) (w 0x25aa111c51f0096 0x3d7c0ea847798a2 0x251c32b86551526 0xfe47a6480b87b6))) (q (q (w 0x26344bc80ff07e6 0x23fc3c483c112fa 0x233403a851f1016 0x23fa28fc22311ce) (w 0x233428f80e71016 0x239c03a83db128e 0x23fa28fce410446 0x147c06480e71366)) (q (w 0x239c03a83db128e 0x77423b40758446 0x88e32b865503aa 0x2c341888d8f1595) (w 0x954466823b0446 0xf6c4a38f6b11fe 0x8ee47380750682 0xc340df8f9f1c81)))) (q (q (q (w 0x1d41a083db128e 0x282a11dc8e70476 0x3de411d425589a2 0x251a11dc075122a) (w 0xb7611d83db05ba 0x39406d8d0f0f95 0xd041ed894705ba 0xefc2e1407580ea)) (q (w 0x1204723831f0782 0xb7602585c7090a 0x6ac2f58a830419 0x88c718896108ef) (w 0x25ac16f82dd11fe 0x8ec324824113ce 0x233427d807511ce 0x1e7a111c3db128e))) (q (q (w 0x23fc06483130722 0x39c47f82e301ce 0x239c1ed89470446 0x1f2a03ace4100ea) (w 0x1d407280db1aaa 0x399203ac3db128e 0x1964653422382ce 0x15fc1ed89470caa)) (q (w 0x330448a423b80ea 0x251c2bf8e4711fe 0x25f44b5843707b6 0x117407e42dd80ea) (w 0x1c3c16e81730a16 0x21d446685290a56 0x13ec4dc897d0b1a 0x1d41ed89470afe))))))) (q (q (q (q (q (q (w 0x8ec4be42dd8096 0x90443a83d70b1a 0x90603a804b048a 0xb7216fc1d51525) (w 0x4bc2be42dd9c82 0x414019802f0a1e 0x8ec1fa877107f2 0x1f2c2c6897d1a96)) (q (w 0x36c6c688750482 0xb7407080e701ca 0xf6c4a380750afe 0x1214240847b048a) (w 0x1ef2017c04b0b8e 0x1b22025c7e1034e 0x380a03ac4b5095a 0x1dbc62c423b8b62))) (q (q (w 0x91633487348483 0x1cd216ec7c70769 0x77456b43b58e36 0x6ac1a8830087b7) (w 0xd9411987c487eb 0x9161ab82448467 0x21b21b2c7791401 0x13ac232447b97d2)) (q (w 0x1bc40344818c72 0x11ee23d88f6890b 0x102a256c2b309ad 0x319a268c3790efa) (w 0x764505451f8562 0xf0419146498872 0x195e5d68dd28cab 0x1bcc38a8cfd0645)))) (q (q (q (w 0xef40ce82468cb3 0xbc1918325076e 0x860108cf48f13 0x20623cfc6391de5) (w 0x13423e2c1750312 0x1c7c64944d18316 0xefe1df84048f97 0x267a405c6930eb5)) (q (w 0x20c60d582e3034a 0x1d62049c09300bd 0x82a429c71f0656 0x1c3432a4867849a) (w 0x105620a86f08cab 0x256a43ac1811401 0x28da450c91b16f6 0x22ae01783c11116))) (q (q (w 0x2336154829f0f71 0x1ee2473c34b1d01 0x4e247fc395073e 0x1b1209cc27704f2) (w 0x27544ac4279895a 0x1bc2256c95b11be 0x1cca198c3110662 0x2cdc18649158dd2)) (q (w 0x1dbc3b68956925b 0x21d62ba8874928f 0x24324aac1751071 0x38d24b0c7790ef6) (w 0x25d6308896b806a 0x25e638683c11915 0xc824bec77d12b5 0x24324cfc19f033a))))) (q (q (q (q (w 0x246a4d1c7710ede 0x83a4bec9a312fa 0xd6c18049c580c2 0x1a7c7ad4a65834a) (w 0x1d92541c7090bde 0x187a54ac70d0782 0x5841f7461f83ba 0x237c3bc88e89537)) (q (w 0x1d4434584149577 0x1d460718806882b 0x1012565c0cd18d9 0x2b3e017818b1662) (w 0x2642587c67f0399 0xbc1234991805e 0x2560178094848f 0xee252bc02f14ad))) (q (q (w 0xbc41343b9805e 0x2ace0178ab2904f 0x2b121b9c02f06e5 0xbc5424ac5805e) (w 0x2c0e0178b02950b 0x2aaa1b5c02f06d5 0xbc5ab4aab805e 0x2cce0178b929637)) (q (w 0x28da516c02f1459 0xbc5b94a37805e 0x2cee0178bca966f 0x2a1a5abc02f17a9) (w 0xbc54b4a87805e 0x2b0e0178ac2952f 0x425b9c02f181d 0xbc1654011805e)))) (q (q (q (w 0x5e01780168597 0x2fda00dc02f0035 0xbc5e24b93805e 0x2eb60178d3a9743) (w 0x2cc25e2c02f1a49 0xbc3674b31805e 0x2f2e0178d488d9f 0x2f020c8c02f0321)) (q (w 0xbc6db4bc1805e 0x2fae0178c4097ab 0x344a551c02f1545 0xbc77f4bf7805e) (w 0x31060178da4981f 0x3bf24fdc02f13f5 0xbc6044c51805e 0x319e0178f449813))) (q (q (w 0x223255ec02f1579 0xbc54f488d805e 0xcc61748330805f 0x201a0dbc253036d) (w 0x377407f8a9f81ae 0x68c14c820a98db 0x5fc0c5884c98e3 0x2cce3bf8b329927)) (q (w 0x11ee46f847b12b5 0x23da653c0111125 0xac43654cf5964e 0x343e1cc87bc99fb) (w 0xd8a688cb791029 0xe942cf43638f22 0x24322cfce691416 0x3cdc34144ad895a)))))) (q (q (q (q (q (w 0x4d44e9874b094a 0x4400d88149a27 0x34ee0b8882a9a4b 0x344a6a4c01b100d) (w 0x2122689c3850e42 0x352e008801b002e 0x255a6c6c63d08c9 0x26426d2c7770eea)) (q (w 0x191476a4db786ea 0x19046f04ddf8102 0x5c6534de18382 0xb1c4c84def8036) (w 0x3442701c4050816 0x67c0078015033a 0x1bfc3b24d118032 0x1c3406f83d313c2))) (q (q (w 0x1c344558be69c6b 0x4400d87f29157 0x39864fd840897cf 0x380c1be836d1322) (w 0x5cc4fa4e038ee2 0x39a61ea8e0e93eb 0xd4c39d4e71950e 0x3bce37482fa9d03)) (q (w 0x352600880171a91 0x3bf61a1834f0f79 0x2bf277fc359107d 0x3bcc39b4f378302) (w 0xa5614a81509e8b 0x1d9a7a6c3d50ecd 0x25544264f4f8d12 0x19146fd4955947e)))) (q (q (q (w 0x6400788689ea7 0x62461188169eb3 0x20fa7adc1530302 0x39c44e94a299452) (w 0x1e43f94e718eda 0x28760718a1c9ec7 0x3d9e15f82c9048d 0x21927b5c6450452)) (q (w 0x21124fac9f502d2 0x91a7bcc18b0302 0x1d821e4c3cf0792 0x115c25f8f8b8982) (w 0x2b6426285c09f1b 0x28dc0174f9198b2 0x6c00b801c805f 0x16fc6cd4f9d8022))) (q (q (w 0x277c71a86ff03e6 0x366e38683d313c2 0x3c6a71ac7190a7d 0x25fa7cfc5b70b7e) (w 0x1b8a7d2c76f0ee6 0x240a7d8c4eb0c8a 0x191427947518ea2 0x1e827dcc46b08ce)) (q (w 0x6bc17d4fbd8c8a 0xbd46df4fbf869e 0x6040c488169f83 0x2f9e00b8be69f87) (w 0x91a692c0171a49 0x1c0c59c4fc5876e 0x304a7e3c63d1b7e 0x196c2fd4fc9856a))))) (q (q (q (q (w 0x23dc66889589f97 0x191470d8fb09f9b 0xb1c1dc4fb185a6 0x3f125b4cb690816) (w 0x305442f4fc5877a 0x3a4077888e9f9f 0x3be349875681d3 0x3f462d285af1bdd)) (q (w 0xf9a7e9c25305f5 0x2a8a7eac7571e86 0x32a41f34aa38efe 0x3f6634986c69faf) (w 0x540ce85871eb1 0xc7c1498b3c8b0f 0x7cc7e38dbf1e6a 0x2b243c48a969e6b))) (q (q (w 0x36145814f5985da 0xafc1174d8585da 0x7b41164fc78c8a 0x1aa43704fdb857e) (w 0x3f7e06b88149fbb 0x21ba7f0cac115ed 0x18a27f1c7fd01ae 0x3f627f2c7570d12)) (q (w 0x1ba43ab4fe79952 0x6e41234fe98626 0x3fae183830d05de 0x3fb634781e10c35) (w 0x224a2e5c6630b95 0x19a46fe4fef81ae 0x15942b9801a9fe3 0x3fd63738b1e9fe7)))) (q (q (q (w 0x325e3558709192d 0x184e33984250c25 0x37ba7b3c3cd1ecd 0x3f5a7fbc5630ae2) (w 0x37454f4fd78742 0x11bc25b8456953f 0x3747ef4ff988d6 0x37406b880c9fbf)) (q (w 0x8ac14182049ff7 0x75418a4ffd845e 0x40063488a0a9fff 0x1f0a801c4c308cd) (w 0x19aa3e1c31504ee 0x295c6ef4f4b9e96 0x366a52bc4eb1706 0x179a6cdc02f046a))) (q (q (w 0x1394372500589ce 0x401e2d88e828dcb 0x102a804c10f0261 0x3c72805c17f06d6) (w 0x3baa78ec43d0872 0x2cf459c500d83c6 0x403e0b38c22967b 0x3b6a808c097015d)) (q (w 0xe4c6874edb8c7a 0x1ab41ea8ad89a1f 0xee473050138e12 0x5cc5b4837d06da) (w 0x15d41b989f296d3 0x39861d18dd28aeb 0x1ffa1f5c2b507d5 0x366a80ac0d701ba)))))))) (q (q (q (q (q (q (q (w 0xdcc3a44d9b81be 0x20c60d48830a02f 0x17ac80cc1ab0bf5 0x51e0a38990a037) (w 0x1b445d0501d8eca 0x1d8c2628c588da3 0x6bc7d64ba18e42 0x1e3c2314fad83ce)) (q (w 0x1a84315501f8642 0x408e33c8990a043 0x2ede1708bb71599 0x1b8a812c17b10bd) (w 0x5cc1df50278d42 0x1a4c3488ff4877f 0x3fd63e5875b0eb2 0x2c3e3058b0f0c1d))) (q (q (w 0x1a7c2f690230db9 0x3b24604502997aa 0x182c3918bcb084a 0xbcc777460d8c1a) (w 0x29044fd822c9813 0x34e437d860c9d93 0x3722306c67116fa 0x2045204d398d5a)) (q (w 0x372635686289483 0x40ae7e280d9104d 0x40b60408abd1d91 0x2ee60b980df1771) (w 0x18aa817c6392051 0x264469c5031888a 0x183269ccb5706fa 0x1114810460d8c7e)))) (q (q (q (w 0x91c55e8dc8a043 0x10945484abd8e12 0x372626d90269523 0x91a813c679048d) (w 0x96c36e43cd879a 0x1c4477650338cf2 0x387e3508e1e9ddb 0x3102002c005048d)) (q (w 0xe1e1b983870d4e 0xfa281ac6a90db5 0x59c0335037873a 0x40e606f832880cf) (w 0x1d643aa83971681 0x1a240ea862aa077 0x40fe06f80fca07b 0x39726f2c6331bc9))) (q (q (w 0x1ab4620504181be 0x3bf63c98efca087 0x32b2800c6932001 0xf240024cad9f3e) (w 0x3eda002c74b0cfe 0x3247874f9f8fc2 0x3ede24c8bfa9e1f 0x1d12822c0d111ed)) (q (w 0x6045e94fb79f6e 0xe7c6e688fe97a7 0x2b82823c39b1b9b 0xa561e980df052a) (w 0x8441a780411b99 0xac41f783ed158e 0x69417d4ae18356 0x412603c80fc9b9b))))) (q (q (q (q (w 0x3d1a825c39107cd 0x1c3c67144a5894a 0x2e7e1768b9e99c7 0x3f7a4fac11f13e9) (w 0x18fc3094f4781be 0x3f7e31c90208c27 0x21d2483c76f120d 0x62470a48758ef2)) (q (w 0x34663888d18a043 0x319a70fc6391c3d 0x50c3cc4c678e1a 0x2a8e0c28aa28f33) (w 0x40a2003c775000d 0x6481550298eea 0x40b631e902ca057 0xe1a6a6cd4d1fd5))) (q (q (w 0x8ec65643878eda 0x2b3e3bb8ace995b 0x2dfa2e5c64b0b95 0x104478e4b7f8c96) (w 0x2a5e5e78a969e3b 0x196255fc1e1157d 0x6ac62146598dfe 0x104620886489887)) (q (w 0x1422324ccbd163d 0x15ec58fc3070e0a 0xdcc0024feb870a 0x107c21b8464800b) (w 0x365e0ba8d96a09b 0x409a827c4b70c4d 0x409e3a4874d0e4a 0x1aa626d86a90dc5)))) (q (q (q (w 0x1b6a730c5991cc1 0x1bfc1944e1b9c36 0x3d9c3b350518de6 0x11b27b3c6a50f42) (w 0x1aac5e1505380de 0x29434e50558b7e 0x1a76087814c814b 0x3f7c6e4828303fd)) (q (w 0xb1c34150578c72 0x416e1b88c5aa0b3 0x329a82ec07301f9 0x16b42d18b930036) (w 0x35365438d4c994f 0x1d1a4cac9950269 0x1a7c51b86792066 0x40ce390876d0bda))) (q (q (w 0x379263fc4d918fd 0x10626f2c5ef1df2 0x5d452b4ef9889a 0xc3c6148a5ea0bf) (w 0x2a1c6398246a0c3 0x22dc34f8b8c98e7 0x1d225c6c19d0342 0xbcc55e50638df6)) (q (w 0x7cc51b8eef0e06 0x3fbe06e8fee957b 0x7a2832c5a31aa5 0x1c8c5fd41e98082) (w 0x41a62148daaa0cf 0x2f9a835c4e10bbd 0x3212836c5670aee 0x13fc513506f8846)))))) (q (q (q (q (q (w 0x1ae0358092a0e3 0x38f2049c3c11741 0x34e44e44e3d8af6 0x1c845fc89b6a0e7) (w 0x7f4226806a97f3 0x1de43b6895a80d7 0x3be1d080eea0eb 0x41de2f7863514e9)) (q (w 0x74a83cc4b9015d 0x3cbe1138f2f04ca 0x3e762b385771f39 0x41ee2f781c315bd) (w 0x2ce259ecb3d0c51 0x2cf283ec41d0832 0x7cc38881a1047a 0x41fe24e8506967b))) (q (q (w 0x42061a283550f79 0x163c27b871d0a7d 0xd241ad87bc8a7f 0x320c37e8da88e3b) (w 0xb9417e50838cee 0x405e2bd9016a10b 0x1bcc37d87151fc9 0x143c5fe89b09fcb)) (q (w 0x37ca5fec57b144e 0x6c20b50878dfa 0x10d42178487002e 0x6ac0d28002a113) (w 0x422e27e90888007 0xc3c05e82e30005 0x42361c889b48007 0x2ff62bd8ea117f9)))) (q (q (q (w 0x404e3909013202d 0x15ec5fc9043202d 0x44400d50438e42 0x213444d9042a11f) (w 0x11d423c85c0a087 0x159c2bb8deea123 0xac415187b2a127 0x3adc5098aa101a6)) (q (w 0x31e0a180c6a12b 0x425e1d681d71525 0x3d6a10ec2b10439 0x1b450e81030722) (w 0x40fc4d34f5b81c6 0x207284cc0370066 0x3f0284dc2b1056a 0x308c4154fc181b2))) (q (q (w 0x28740a9817d0722 0x30c3c942318462 0x18c4264805ea13b 0x108c00b909f88a6) (w 0x428638881fd00de 0x21dc3e28fc912a9 0x4222851c17502a6 0x1ffc3be8bff0442)) (q (w 0x36ac2b680fd0066 0x1bc5e884fd09fe 0x31484a50a581fa 0x3adc06683511816) (w 0xbec0149094a14f 0x3adc06682e31816 0x3f94301850ca12b 0x1d243a68c2f0dfa))))) (q (q (q (q (w 0x25542bd90950682 0x1e140ea90a7109a 0x18541ef8aa1073a 0x256c60289570286) (w 0x321e0698c86985f 0xc4c3ac851d0829 0x1e4c1d3871f1a0a 0x10561718c871062)) (q (w 0x1d244aa87151621 0x3b8228ec34106a2 0x121c7f2c41b082e 0x5c84ac0110036) (w 0x42ae2b68a00a153 0x2c4c61e50ad8ef2 0x253c32d8b138356 0x24ba6d6cdad0e8a))) (q (q (w 0x40644a750af988a 0x24ba858c65b0ce2 0x42d64a790b39612 0x1efc68a50b7918a) (w 0x3e6e0f98f9a9a2b 0x42e606180c50f25 0x103661e840d1539 0x30f238ed0b90e39)) (q (w 0xfcc6e350b985c6 0xfec7ee4dc796ae 0x24a85dcb570e86 0xd4461e40938e1a) (w 0x270411a81cea17b 0x416c37f8705175a 0xde4306830d060e 0x3db282dc213175b)))) (q (q (q (w 0x38c27b6c6f70df2 0x19c4214863f1da6 0x27040e7830a9da7 0x31a285fc6f70df2) (w 0x159c5fd4c69818a 0xf048488f912183 0x430e390870d12f2 0xc04173c2e70055)) (q (w 0x159c27e8506a18b 0x32ac8118402a18f 0x381455b802ea047 0x159c27e90c717f2) (w 0x381631c8b8c805f 0x3792530c08114c1 0xc826f2c6710c66 0x432628586f70e0a))) (q (q (w 0xf72622cc451255 0x2232865c2350472 0x1c1a446c37d1322 0x67c0d0848709fa) (w 0x433e1798cc8a19b 0x17c41c483370e0d 0x159c27e8b4717f2 0x434639085ed1f22)) (q (w 0x434e33c825b0dc1 0x1a9c3a4901721a1 0x1c847c88ad90ace 0x435e25c90d2a1ab) (w 0x436611a823907ad 0xf5639083d5181d 0x143a724c57b1c91 0x1c844db8bfb093a))))))) (q (q (q (q (q (q (w 0x1bfc62a8746a1b7 0x62c85650dd861a 0x42bc37e8daca1bf 0x438620f892a9b5b) (w 0x438e37e865b1889 0xd04872c7490e9a 0x321c38e4dad9b5a 0x439e17190971406)) (q (w 0x1bf43768fcb1b51 0x6ac2b690af187a 0xcfc87187489b53 0x36a62b68da90682) (w 0x2fac7e5ca8b11ed 0x42ea857c89b0682 0x6ac44d90af09b6 0x23dc602886ca15f))) (q (q (w 0x42ee44d8beb1636 0x387a871cc0511ed 0xe443ae50e98e22 0x387c5e5901f0dc2) (w 0x1bec37f87150e4a 0x25423aec7470de6 0x42c46ff85e921d2 0x1d74874c1ab0cb6)) (q (w 0x438c2cc889b09b6 0x23144a790bb139a 0x13f45e8475d91be 0x43ae26286e0a177) (w 0xdb45ab8bcb1fb9 0x32b451b90d49fbb 0x32b66b9889b0e1a 0x6ac2888bf91f96)))) (q (q (q (w 0x435c5404fcb91be 0x4356352870d1882 0x3f9286bc5a31c49 0x3f9600b80110036) (w 0x25c2876c56d10f9 0xb6437186391bfe 0x6040c484c51e82 0x137c2b690ab0bba)) (q (w 0x43b44b388d30356 0x19dc33c90bb1fca 0x13148694fe58cb6 0x13ac4e883891912) (w 0x42ac77081810846 0x1d1437e87250e46 0xe22770c56d136e 0x19e47f2824310ea))) (q (q (w 0x27e45d04ee19dc2 0x27545e085671e36 0x2f066b9889b06f2 0x85c4a885eb1615) (w 0x2b6478d84bf0516 0x1bdc38084fd134a 0x35cc4db865b0a12 0x346c54386a706e2)) (q (w 0xf6c43642179136 0xa1431c8e4f12a2 0x3c6c26d86e10db6 0x23dc10b85670e86) (w 0x226c54386a71882 0x142a10bcd1b1ae6 0x17ec20f81a31aee 0x11b2585c5eb0bf2))))) (q (q (q (q (w 0x1e7c31c9057009e 0x2a0425f8b0b12a2 0x136c4f6865b217e 0x226c68d86a51882) (w 0x274c2b38f1b129e 0x2f0448682171ae6 0x416a10bc94f118a 0x16fc7344b0b9136)) (q (w 0x21fc47988d29783 0x23cc43e90cc9883 0xe6c1f24d778ada 0x246c41b887b055e) (w 0x1bf424e83411aee 0x54c0c481750dee 0x14246d5889d1362 0x31041f2c56d215a))) (q (q (w 0x39a601c83089883 0x12746bb89051f0e 0x26c437b86fd0e0a 0x3f962b685091b56) (w 0xbb47c38e691b55 0x2f443828c069cd3 0x19143544c078ada 0x19dc855cf1b20b7)) (q (w 0x26c616989b11d66 0x26c4813cb57204d 0xb4c82d49b19136 0x416e2bb85671e36) (w 0x37242368a550dc5 0x408c322808109b6 0x3c6c44d905b16ae 0x408e16985770ace)))) (q (q (q (w 0x106a82dc3c71c9d 0x3dac513907103da 0x7b6040823f1e82 0x144409b8baf21a1) (w 0x292a5d7c7210e92 0x393c78d84fd0b6e 0x91c19c8baf10da 0x74c0f68373181e)) (q (w 0x2fe46b9889b1c22 0x42aa0f6c7210e92 0x31cc15f850909fa 0x35cc44d8bf903da) (w 0x32b486a8d0c83db 0x3d9c43643739136 0x136c23684bf124e 0xdcc47b86450102))) (q (q (w 0x243444d851111be 0xafc7de4a4b92b6 0x159c78d8a4b1a9a 0x256c6b9889b03da) (w 0x159c2bb8f1a83db 0x13f419c8a309497 0x27cc5fc8def0712 0x23b485681811ae6)) (q (w 0x3acc64449f38ada 0x15b46ef842311e6 0x5d475985c49463 0x274425f8b82975f) (w 0x406c4624cad8ada 0x254439584ad129e 0x196c486889b20e6 0x2da2256c95b136e)))))) (q (q (q (q (q (w 0x1bdc6414d0d9136 0x26442568d0d1f22 0x14445fd8bf908f2 0x24344ad87211136) (w 0x32ac82c8402895b 0x3d9e21490c69a1b 0x292c4db867d1e36 0x1bdc718467d92b6)) (q (w 0x51c33e8ba11ed7 0x19f6486895b1136 0x1ac43b384c7052d 0x264a7decb5707f6) (w 0x13f46f9501b8316 0x42ae0c58220a0b3 0x1abc0fd84530c61 0x1abe26c85dc83f7))) (q (q (w 0x3f2a85dc4e30bb9 0x3f2e39087490682 0x24424e2c2991389 0x1ae437050bfa1be) (w 0x434e243841aa1a3 0x435626f85af0bc9 0x31ca64bc5ad192d 0x77423b4c739996)) (q (w 0x332e1618b5688ef 0x30f252bc18b14ad 0x196c6558341218a 0x3e0408d85fb0922) (w 0x237a876c5eb0356 0x2f041e650ef842e 0x16dc66243cd9c9e 0x15ec4284bc18b7e)))) (q (q (q (w 0x30f41a083510e92 0x341c3a44e4f9192 0x217c61e834106a2 0x3e7485e8be69a0f) (w 0x404c2df85b707aa 0x38942f68e051a0e 0x35cc390874f1c9e 0x21bc5e08e2487ab)) (q (w 0xb8c58a83d512ba 0x3c7a1eacd730e42 0xa6c1f64bc1a102 0xbb45b78c149a0f) (w 0x3f427f8dd09c0b 0x105a727ce110a12 0x393c28780dd01ae 0x38447c34f1f9c22))) (q (q (w 0x404e87689509f3b 0x231444d902f21de 0x8245d3502f929e 0x2bac3f950819bfe) (w 0x43b62bd8f1ea17b 0xa646e4c6391b91 0xe7410f83ed12a2 0x341e1d08d06a1e3)) (q (w 0x21340ab8f1f10d9 0x226c6d688df1446 0x87c4a850f382a6 0x292c857875ca1eb) (w 0x231458588df1b5a 0x14cc817895b129e 0xd4485c88f68ebb 0x15ec525884d06e6))))) (q (q (q (q (w 0x144410b90ef1f96 0x85e486894f118a 0x13f487884231e35 0x3e1c28488f70a1e) (w 0x23146d68e1111be 0x360c0744373929e 0x21b426481711cba 0xabc60a86e11056)) (q (w 0x304c1a890e90532 0x37c08040e989b6 0x3e1c43680790993 0x23dc07488df1c0a) (w 0x15ec525884d21e2 0x85c4ad88c506e6 0x14cc3ae890d129e 0x23dc82b90f481d3))) (q (q (w 0x1fc07e80df01ba 0x5840ab882b10da 0x43cc2bd8a4b109a 0x85c4ad80e902a6) (w 0x23144a7875d121a 0x99c6c940e98a66 0xb1412340ad815a 0x3a676980e8842f)) (q (w 0x42020f4c1e90415 0x101a133cbb10d16 0xb6a1b9c3c702e6 0x16fc7a742db84b6) (w 0x2c2e03f846e8ebb 0xb0616081870811 0x1d226c1cdaf060d 0x7ec00b4d279a4e)))) (q (q (q (w 0x28e0ee80a29b27 0x36b606180c50005 0x3d3654386b11e99 0x237a7e5c3911741) (w 0x226c1bc8d392026 0x1bdc2865013918a 0x196c363868915b2 0x1c845fd89b7093a)) (q (w 0x32e2817c9570562 0x1c34384886d0eba 0x292c4268ba102ae 0xf9c1c8902f0af6) (w 0x404c48682b107de 0x14cc4ab88c5129e 0xfba3aec34101d2 0x3a843ae50138682))) (q (q (w 0x3ab2817c53312b6 0x3d0416d80ad2096 0x255c15883df0682 0x25c2df8f4d118a) (w 0x5840ab882b10da 0x15ec2bb8a4b109a 0xac48098153205e 0x226c4ad875d0cfa)) (q (w 0x3a42998957118a 0x2c645ba895085b7 0x198447b8dfd1f8a 0xb8437482e305ca) (w 0x24bc61e8b130922 0x9bc44d89531242 0x196c843874485cb 0x73483b47459762))))))))) (q (q (q (q (q (q (q (q (w 0xe44160475d9c22 0x1022160c5991ba6 0xb0443683b902ee 0x1d1414c82b31056) (w 0xb944a7875d12a2 0x226c5ab837911be 0x255c1a082db06fa 0x3d0629988c501d2)) (q (w 0x30c06281df0f29 0x200c0d28a650416 0x375c364848d08e6 0x3bda0efc68b1762) (w 0x2b23cac5ef0c6a 0x264436817709ba 0xa64159882b0582 0x12a43ca895103be))) (q (q (w 0x3d042bb8a4b0e86 0x213446f82e5129e 0xdfc1be837916ae 0x226c4a989210e56) (w 0x3a42998957118a 0x21b204cc2db0682 0x23dc1d1815317be 0xac450983e707de)) (q (w 0xd0416d8099121a 0x3a42998957118a 0x21b48468ba08133 0x24c1b9870911ee) (w 0xd446ff890d12a2 0x1a0c58981ab04be 0x21b2056c65b129e 0x1a240bbc3911c9a)))) (q (q (q (w 0x304c36383e702ae 0x2b433e82b106a2 0x196c0748957118a 0x213452589ed0942) (w 0x256c39087490af6 0x2432056c5330132 0xb0646f872b125a 0x55c4158c7510d9)) (q (w 0x2e8216dc15302c2 0xb6c1f683911aba 0xb041588cfd099a 0x8d412f826504d6) (w 0x3a44ab88c50d06 0x292c4f684a10cb6 0x1c843a4857b109a 0xb0629988df0132))) (q (q (w 0x5de1f3898702ed 0x223c037844708d5 0x1c1418586050396 0xb042148e970a16) (w 0x292c4f680ad11be 0x2644ad87210e92 0xc1c46f40ad8a66 0x196c37e86ff188a)) (q (w 0x264462874d0e92 0xb9a160c533129e 0x30f449783010cbe 0x84454e80411626) (w 0x3f6438e42e58356 0x375c32442e791b6 0x76634585eb03b2 0x111419083911799))))) (q (q (q (q (w 0x1bcc37f81d912a2 0x23dc173865b0e8e 0x10417290e70692 0x248454e821103aa) (w 0x7660d584a912a6 0xa64159810d1055 0x76648681d9021b 0x18c2173d0dd060d)) (q (w 0x19f637d86f3088a 0x292c0ec82e711bd 0x23144a782c10aee 0x2b404c80e912ae) (w 0x34b443641d98a66 0xacc2cc83911056 0x1d1458c87570532 0x1c543ae89510d16))) (q (q (w 0x23143a687490cfe 0x264074853312ae 0x64c58742e7815a 0x17bc2148635088a) (w 0x254408681de8327 0xb9c52584a90326 0x254c490872b05f2 0x3a42998957118a)) (q (w 0x4362f980ad0132 0x1c143a386090a15 0x237c183830d0dfe 0x243404c81d9021a) (w 0xb9c4a7410d8a66 0x196c46f86fd188a 0x15ec71e8a231c92 0x2314486810d109a)))) (q (q (q (w 0x15ec872410d8a66 0x2641728351109a 0x23144ab810d0562 0xb6a0ecc0e90a66) (w 0x33f412f826b099a 0xb6e4ab865b0d06 0x1a2410581d50cf9 0x1c5418587570346)) (q (w 0x254416d87470dfe 0xac41ce8c5d07da 0x21344a788c512ae 0x35d434142db9446) (w 0x182606f8f5885cf 0x1bcc38a8b1110da 0xb6c47b82e70e8e 0x237c16085771496))) (q (q (w 0x26444d894f03b2 0x3a408680ad0e9e 0x64c52541d98a66 0x19fc5d889510eba) (w 0x43415880ad0cb6 0xbe40ec88c512ae 0x2542160c0e90a66 0x292c254819303be)) (q (w 0x1cac17c82c10e9a 0x2b404c89531242 0x3a44ab810d0562 0x7642f98533118a) (w 0x10a431a8eae8327 0x33f45d884cd12a2 0x38c216dc65b0562 0x292c16d87470dfa)))))) (q (q (q (q (q (w 0x2640c988df178e 0x3a44ab810d015a 0x2b60ec8533118a 0x288c3a682c111bd) (w 0x14cc056884d0af6 0x1bf451340998132 0x15ec0bf88851ca2 0xab468740ad86fe)) (q (w 0x344a074c3ef07d2 0x4314497410d8af6 0x39420c9c1ab187a 0x271a0ecc57b110a) (w 0x25ea160c68d0872 0x147c4b942db99b6 0xd5415283ee85cf 0x1d5413f86988cfb))) (q (q (w 0x1a360bf8e4e8cff 0x1a6645e877b119d 0x43b202fc1fd00bd 0x674530474582d2) (w 0x4940918c0a8ebb 0x38447ed8c32824b 0x217463980810c8a 0x3a24619479590c2)) (q (w 0x200e45780811c22 0x221661980e30201 0x2c3e040892d9c22 0x21125e3c8af1202) (w 0x2f36445886521da 0x31161a880c51815 0x11ba639c0b901ed 0x31d621480810c86)))) (q (q (q (w 0x2da2066c0cd04e1 0x30c60542718ee2 0x34b61e98f9a9a27 0x2a426aec4dd1d99) (w 0x13748084d758e02 0x1bac28d86189c7b 0x1bae3218a748a37 0x3a5c2148ef908d5)) (q (w 0x41dc0cd907b0102 0x113406b84189c93 0xa2415e862b031e 0x4040f78faf045a) (w 0x20457e8feb1a9a 0x5c6ba8c8283df 0x431c23584b708ae 0xaf6214808118ea))) (q (q (w 0x142a6bac0110835 0xedc6044e4d88ba 0x36a44874c099d92 0x42b486f8a39117a) (w 0x11dc46f4e8992c2 0x254446288f7129e 0xebc7c44ef992a6 0xf940ee817510ca)) (q (w 0xf9645e88ef1222 0x22e441f8c3910bd 0xb8c58a886e9e83 0x21827a6c7791b52) (w 0x3d047a688e307b6 0x23e46d488d487b7 0xf6a7cdc7791176 0x1de4500887502ea))))) (q (q (q (q (w 0x14cc77c8f9b0ada 0x23dc10f907487b7 0x14cc4a88099118a 0x3be6299809912c2) (w 0x15fc50090df07c9 0x3be43bc856d13a2 0x1de481b8c4087cb 0x30544314c4187be)) (q (w 0x22741a08c411fca 0x28043bc815302ea 0x1de41f283db0ada 0x1d5a1edced31df2) (w 0x1c543c883a10d2e 0x21343368e511002 0xd041a88343069e 0x42c46ff84910326))) (q (q (w 0x17ac0d5811b1f02 0x14cc4a986bb0e56 0xf94769894e87cb 0x258483a88c511be) (w 0x363a1f2c5330132 0xbb41848e8d1592 0x254404c83e50cdb 0x274a1edc3db0a66)) (q (w 0x20b21f2c8d31dc2 0x22763bc881f1b52 0x3a22620d0251179 0x386a6d4c3db0a66) (w 0x386e33884290c7e 0x13ac70d8c071b51 0x36a628883db0ef2 0x22e43bc856d07c9)))) (q (q (q (w 0x5d428e8fce87cb 0x14cc45c83e502a6 0xf7c2b687791402 0xabc45283ee87cb) (w 0x54c3bc8189113a 0x15b43bc8a0107ca 0x22962b6908287cb 0x386c6d48c0707c9)) (q (w 0x14441ed877909d6 0xf967c7841087b7 0x2d445f38f6717fd 0x15b43be818b2156) (w 0x15b43b790da980f 0x386e0ba8f1e9b53 0x36a44698e6110be 0x22f42b688cf10fe))) (q (q (w 0xf6c29988c5180e 0x14cc462856d1d42 0x34141958192980f 0x197c668841111be) (w 0x32e45d38dd70cc2 0x25f434582671922 0x3e044ab8953121a 0x301c1ed85330132)) (q (w 0x42dc6d18dfe9da7 0x312a770c94f0356 0x82c66b80230f1a 0x3fb4198841f0ff6) (w 0x143c27a81dd18ee 0x19b428488f71972 0x17ac4908ee111be 0x255c15882c11f02))))))) (q (q (q (q (q (q (w 0x1e14390874f180e 0x14cc4a78ed307be 0x64a625c09907b6 0x46c1a88dff0922) (w 0x5845e044918356 0x82c01187990f26 0x77463b8fed0ff6 0x124446f866d11ee)) (q (w 0xac4625857b109a 0x253c2f58f811da6 0xf6c4ab89531242 0x12462998c070132) (w 0x16546c086e71631 0x77e34581df0d92 0x137423384c3015d 0xacc415807f030e))) (q (q (w 0x360c46f81df0532 0x2484395890d12fa 0x20aa0efc53312a6 0x304c0a981611b3a) (w 0x68c105479991be 0x142c0ee87050616 0x77c158879919ea 0x15ec5258741109a)) (q (w 0x12442f984291d42 0xf6c4ab8099180e 0x13f44fb41df8a66 0x1e663be8bfe8923) (w 0x64c46b49f7922e 0x10447348d050656 0x31745d38dd711de 0x198432f8f811922)))) (q (q (q (w 0x244c487868b04ce 0x27dc5ff877d12fa 0x314482949f78a66 0xf6c5ff81de9783) (w 0x23a4584811a9897 0x260410f89011cd2 0x2c264fb856d12c6 0x11ac26c8c5108ad)) (q (w 0x107c03090c708de 0x32e60d5811b0422 0x375c330865f07c9 0x30745d88c91174e) (w 0xf9617382b111da 0x33d645b8f1f10f5 0xe5c5d38dd70821 0x307c67a868b1922))) (q (q (w 0xd041f783e702a6 0x196c330865f0e96 0x36ac37e841f19ae 0x1dbc2b6866d0a12) (w 0xb9c65c83e50562 0x77c3b783db0a22 0x3312173cc070562 0x31442119053088e)) (q (w 0x14246198dab09fa 0x2c24173889f1c22 0x301c4fb8c4b0ede 0xf6c32381df0ada) (w 0x11bc028846485cf 0xb9c83481de87cb 0x414c2238d4a83bf 0x24c427e842318a2))))) (q (q (q (q (w 0xb9e4518bd11b56 0xb9a336c04f0651 0x77c4a883db0c8e 0x77c4a890690a66) (w 0x408c4d841df8a66 0xb9e299890d12c2 0x21b4602888511ed 0x237c44d84ad16d2)) (q (w 0x14cc173890d0426 0x23dc60289cc87b7 0x25f444d8885020a 0x243410988df07b6) (w 0xf6e0408e110a66 0xe440ea8fbd1a19 0x23dc1718313062a 0x19224d8c89b0126))) (q (q (w 0x10f413b81e5035e 0x2e9c6eb8dd30f96 0x1a2c2cc8c051922 0x41144d849f78bd6) (w 0x27dc4ad8e030126 0x253c44d8953040e 0x2da443684a912ae 0x15dc10988df1136)) (q (w 0x2bf24d8c5331496 0x27dc584c90d139a 0x292c25489b112fa 0x237c173895707b6) (w 0x254c4a7890d0426 0x50c0ef82070a66 0x12fc4798bae87b7 0x42b444589d11706)))) (q (q (q (w 0x25842b6851121be 0xf6c0ef88f38a66 0x5d480a882492c3 0x81c16089f710ca) (w 0x245c489856d1c22 0x26c63cc891b121e 0x143c382841f1c2d 0x17ac4d888d70a12)) (q (w 0x77c3cc890f1b52 0x25841ed856d0286 0x292c0df8c3287b7 0x2043548fdb1f8e) (w 0x226c6a682bf0c8a 0x31a466f8eea8d53 0x145c07e89551f7e 0x7840f18acb0192))) (q (q (w 0x2a8475b8c0505c6 0x24b24b0c953073a 0x103a4d8c0811136 0x292c26d846f0856) (w 0x258447b89b1081f 0x1aa4322808111be 0x253c44d83df03da 0x314c7e346a98a66)) (q (w 0x237c7468d4d083e 0x41d42f5889b12c2 0x103a4b0c0810a66 0x258447b89b11136) (w 0x253c35486450102 0x3c3c189440f8a66 0x30c3c98d0f01d2 0x21341a88c451816)))))) (q (q (q (q (q (w 0x254c1718bfd1f7e 0xd4479046a992ae 0xf4480b884d12c3 0x21324d8cf910722) (w 0x2c9418449f783b2 0x3a3420f85fd0346 0x1aa40698d7e964b 0x34ea5b4c53305c6)) (q (w 0x261c0bb886d056a 0x1a0c35889ed0682 0x255c86d85771496 0x14546914177846a) (w 0x3240bb895b1922 0x35344268afd0202 0x226c5b488df1446 0x253c040840f12ae))) (q (q (w 0x3346bf41778a66 0xe4c68787b90f26 0xc4c78783e88d63 0x311460580c30d62) (w 0x21b43a2884d06a2 0x254c1718fbf162a 0x237a4f6c5331136 0x3fb40bb89ed164a)) (q (w 0x103c4ab894f0bd6 0x21b20bbc0810a66 0x1c340178d9b1362 0xbe44d85110e42) (w 0x2e9c28a80df0cad 0x39843458c9110da 0x14cc4ab802f12b6 0x36423e8a4a805f)))) (q (q (q (w 0x30a4080888501c6 0x7545bb46579136 0x1c1426e832108ce 0x15ec525850b031e) (w 0x404708842b01be 0x20450e888f15fa 0x21342bd892c9363 0xe441e9886d12c2)) (q (w 0x1c843868aeb1362 0x195c46f802f0f0a 0x103c040817711ee 0x14cc44d894f0bd6) (w 0xf6c1ef85f103be 0x5d457e402f8286 0x5de1ce839b10f6 0x54c0c48c23106d))) (q (q (w 0x28c2207c98115fa 0x28c232bc779195a 0xe741cd8cad10ba 0x5432b492d8ef2) (w 0x14446568b8308ae 0xfa24d8c77903be 0x1e5228ec1530a3a 0x24b44d8851d184e)) (q (w 0x14cc3bc90ad02ea 0x33d228ec56d03be 0x5dc2074795a146 0x428c064882482ef) (w 0xe7429989b51d6e 0x324428a8dd2881f 0x145440188768a2b 0xfaa401c39d184e))))) (q (q (q (q (w 0x624183882d0682 0x142457e870502a6 0x103c40188e112c6 0x14746d48177073a) (w 0xbc2b683db03be 0x35cc38690cc87d7 0x195c44388b70e42 0x2e0a207c779195a)) (q (w 0x2eba28ec9d11b42 0x27445c1851d088e 0x147685687790ada 0x103c3a781df0a22) (w 0x103e1f5802f03be 0x6048388e091019 0x200e4b088591eb6 0x142483086f71eb1))) (q (q (w 0x221e45b856d11da 0x24c24d8ced910f5 0x26c44018391143a 0x260445b8905110e) (w 0xbc1ed81df1b52 0x2ec2401c40f07d6 0x2dfc32481e50496 0xb045d38dd7087a)) (q (w 0x240447e868b1922 0x2174442443d8bd6 0x204708843d1f2a 0x81c1cb83a10746) (w 0x14545e3443d8ada 0x2c3a21ec43d0ada 0x15b421e88f9113e 0x77c1f5840f1006)))) (q (q (q (w 0xbe017814307b6 0xf6e26d84e50021 0xaf21f5cd0b1265 0xbc28882bd8c86) (w 0x16b4832402f83be 0xd3c7e98bb0881f 0xaf43cc443d855a 0x77c2888911217e)) (q (w 0x1456017853312a2 0x77c4b886571b51 0xbc451853312a2 0x41c470488488c93) (w 0x200e4288f5b0302 0x3adc42887450ed1 0x228c494830f214e 0x25823b4c515005e))) (q (q (w 0x200c43888878746 0x14543b488fb1f2a 0x19243a7851d12da 0x14440ef853312a2) (w 0xd0460a451d805e 0x54c0ba830710e2 0x238c2848afd0e0a 0x15b40ef86490a3a)) (q (w 0x1454299802f12a2 0xbe28881df057a 0x22520efcea5111d 0x77c0fe85d901c6) (w 0x384485b90e711ee 0x254c490802f0356 0x2b442688c5129e 0x77e29980990ef6)))))))) (q (q (q (q (q (q (q (w 0x77c46f8379163d 0x1e444741df8a66 0x176407f810501b2 0x48409c871c857b) (w 0x7540208bb71e52 0xacc54e82e50422 0xaf40a981871056 0x166460288f70e22)) (q (w 0x14cc4a98921005e 0x439c61e41218356 0x273415e88f705c6 0x254c49081ab0242) (w 0x2643bd8957118a 0x34405f41218a66 0x3f34170833d139a 0x1d0409088df060e))) (q (q (w 0x1cac056884d03be 0x2643bd8533129e 0x14cc486809912fa 0x3e4484688f6815b) (w 0x9c42b3886d2186 0x256c4be84ad0e12 0xb9c44d802f0a22 0x2b4486821311be)) (q (w 0xedc56a41218a66 0x3b24392836d0273 0x2c2471f90e303e6 0x237c090863d0102) (w 0x14cc486802f0426 0x25544fb40ad815a 0x2c54090c34106a2 0x253c0d582e305f6)))) (q (q (q (w 0x55c1b341df8a66 0x432138c3e704a2 0x3c7a086c84d12aa 0xd043a083ef02a6) (w 0x107c680830a857b 0x1424287865b0e0a 0x9c41f642e58e96 0xe6c37682e903ae)) (q (w 0xfb2138cb1515ae 0x2f0c1c8882b02c2 0x1aac22285bf0ed6 0x43415e82e51496) (w 0x77c46f827110da 0x253c44d89530e56 0xbc384872120ea 0x2644ad89470562))) (q (q (w 0x43629988c5015a 0x2c4c1f38661208d 0x55c42681d90682 0x1044a98ae102a6) (w 0x2b1c15881ab0422 0x48420641d9929e 0x76443683d301be 0x23dc1588721129e)) (q (w 0xc1c0ab90128243 0x11ec51a82ed109a 0x43447b812111be 0xbc38490750c2a) (w 0x2644ad89470562 0x43629988c5015a 0x292c03f84ef1d99 0x54c0b08f1f1056))))) (q (q (q (q (w 0x292a090c6391136 0x13bc0578f1f012e 0xabc415807f02e2 0x76609083ed0532) (w 0x226c0efc7451099 0x309c43681d910da 0x231444d802f073a 0x4343a787850a66)) (q (w 0x76605683df0132 0x292c20f84db1d5d 0x23144a790b7125e 0x387c00b42bd8c72) (w 0x1c0427e841b0846 0x289c838850f1c22 0xaf41a8884d0af6 0x1d3c3c2889b11be))) (q (q (w 0x2b41ef8099021a 0x14cc0ec88f70e22 0x55c70242bd805e 0x182451a886d109a) (w 0x76447b8711057a 0x2b4299889b005e 0xc4a086c10d0e9e 0x436c0698a4b1f96)) (q (w 0xf7c49081ed0d52 0x253c171895b0e12 0x14cc04080ad11be 0x292a0ecc10d005e) (w 0x58478f882b1aba 0x3ffa0f6c89b02a6 0xa643c9822901a6 0x251c0f68c1301d2)))) (q (q (q (w 0x248431e808103b2 0xbc4ad810d12a6 0x21b460580c3188a 0xb8c17d81a3130e) (w 0x14cc46f80ad06a2 0xb8403b821881d3 0x28747778299111e 0x25840ab83911826)) (q (w 0x7cc7e08d2d10da 0x2b41a880e911ee 0x256c46f802f021a 0x1d1443640e98a66) (w 0x2b444d82e3162a 0x14cc074884d11be 0x8c4708888e83b3 0x23dc8218fc1128e))) (q (q (w 0x3a4426857b03b2 0x14cc08680ad12b6 0x48443640e9805e 0x30bc1ce8c2707d2) (w 0xd443a7802f0a66 0x11ac2228a4a8243 0x1c483e8cef1c22 0x18f444d8fc11db6)) (q (w 0x77c43640718102 0x1c447b8c270242 0x226c01788df01d2 0x1c6299810d015a) (w 0x226c017863d03dd 0x2b41ef80710a66 0x25545e64071821a 0x2ffc4be8c0521ce)))))) (q (q (q (q (q (w 0x50c29982e3187a 0x243c46b81ab1226 0x4282056c0710f32 0x36ac498870109fa) (w 0x23bc708891f17a2 0x1e6445e888b015a 0xbc2b685331d12 0xf544f940ad80e2)) (q (w 0x2ffc3b7874f07be 0x3a630a876f192e 0xabc47082711359 0x3d0444e82db1e9a) (w 0x5d40c488a50afe 0x1de485689d10302 0x2b4074856d0e56 0x1e52086c02f00e2))) (q (q (w 0x48647682e3162a 0x76675b90a30fd1 0x77e4418e1b10c1 0x4340908c2703b2) (w 0xbc2b6853301d2 0x24aa056c0ad00e2 0x1bf420f892f1b46 0x3a62b68bd11b56)) (q (w 0x7f403780e3213d 0x2f9c3f988bb021b 0x1ff408688f88243 0x108c09080e9198a) (w 0x1bdc38084ff09fa 0x15b47088bd11b56 0x3a60178071015a 0x7f4037909f1bdd)))) (q (q (q (w 0x24c438084fd0846 0x1c444418bd11b56 0x23542b68e11186e 0x1c401780ad01d2) (w 0x5d480a90a4815b 0x384448d8c0510ca 0x3cd2074c56d11ae 0x436040863d184a)) (q (w 0x384408680e911dd 0x23cc3cc888b1b52 0x2b4038802f0ada 0x36a45c6865681d3) (w 0x436038802f0e9e 0x17141f48723142d 0x2e0c0a984bf125a 0x1de485689d120be))) (q (q (w 0x434038856d0a22 0x3d5a090c02f0c7a 0x77c6138eb72146 0x4340908177184e) (w 0x15b4299863d0102 0x3a40568071005e 0x2e0c25f8bae81d3 0x15b43bc90ad13a2)) (q (w 0x1bdc31e87d28243 0x2cf440a41778e02 0x2f4427f81771262 0x384408681210c7a) (w 0x144405680e90c7a 0x2b6038856d005e 0x108c49881fb1909 0x222c48782e5150e))))) (q (q (q (q (w 0x1c0437b8dab005e 0x142437e845109fa 0x3a603880ad0ada 0x274470f8d771cd5) (w 0x108c2b68779215a 0x11345e0410d9b56 0x357c22290cc8243 0x1bf437b81211866)) (q (w 0x384428484fd0e02 0x1d2c62a830a8243 0x24c46c98a8683b3 0xfbc0a985de83bf) (w 0x433431882b1098a 0x77c0ce88af10fe 0x116c23081d90682 0x3a4211810d0242))) (q (q (w 0x1bf4382870109fa 0x14247348dab0dee 0x2b42b6802f0a22 0x2f3c49840e980e2) (w 0x2b40748bd102ee 0x31a038c071005e 0x72c7bd40ad816a 0x3a8439f8098818f)) (q (w 0x17bc214860b20d2 0x1c401786351c92 0x3ca438e8c3c805f 0x2665238ff480e3) (w 0x1c14728849d03b1 0xe14513850f0dfa 0xe9c3ac40e98af6 0xd0c17d410d8e3e)))) (q (q (q (w 0x1ecc3d781b10f6a 0xc4c0698fbf03ce 0x34e1718a931596 0x91a090c0e713cd) (w 0x1ca468c8627154e 0x2f541ff86fb0e4e 0x5de1e087750d3e 0x18b20ecd01912bd)) (q (w 0x25a20efc4490c7a 0x79e4a288fd0f9a 0x10dc327864d0c31 0x13ec38980e70a5a) (w 0x79e0f388fd128a 0x7b64728d8b1225 0x7be327864d0c35 0x105a0fdc6a117b5))) (q (q (w 0x1ae478b42199aca 0x8c611a847509ca 0x3e5a138c58b0b99 0x41c19942bd83ae) (w 0x16942b085de85b7 0xb9e2d7906a85cb 0x25921a1c0e70651 0x1b1a1b3c9591272)) (q (w 0x7845d3436d8cba 0x189c02e81fe87ab 0xda45e5440d8c52 0x11465cb8b1b1676) (w 0x3eda23dc28b16e1 0x158c39184eb1be6 0x158c2ee849d89fa 0x1456017890a895b))))))) (q (q (q (w 0x1c1a28ec1611275 0x24122c5c19f0342 0x12b2324c87b130a 0x168c54a46578b42) (w 0x1ca601788968d53 0x1df42b1849d0bcd 0x110c293449d8316 0x1abe2d386ae8e7f)) (q (w 0x365239fc5a70e7d 0x1c4c78c47698b4e 0x15b411090948f2b 0x12743be85d916a2) (w 0x1c04318449d8316 0x1b223ccc70f0a4e 0x169c72b47af8566 0x195c5a890a88f67))) (w 0x1f363be818b0ed2 0x3bc2248c5690921 0x105a3e9c6ab089e 0x401c0f501da)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614035657403322253988199937570127876),(2,5132068668962635871980456785469597),(3,9408924951217222000800),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,22542538678277),(21,342311506240749574),(23,2072663),(37,17614319690372888063741565640026431525),(43,67627347927078),(47,69822771817639228533178503),(51,79792683055667943508590596),(53,8523220008206863573127),(56,2150185501824244315472405742198790),(58,62128782958640),(72,44863027004546143139845368848773611526),(73,9445881522746383933623),(74,4422080338314117699579800034803847),(76,2576145826152901525248643592126495),(81,4685981958111276490793),(82,311994441502579288907440308268),(83,572024229395554366),(86,126113435359428612),(94,1491011),(95,571987392601514006),(99,1062975421308903557),(102,14647106643980540108804),(105,144296673280162957671179105701973771796520),(116,1139542662422372509),(119,572024230469181487),(120,999917328669073543),(134,69825297080375),(136,9224371956933029240979),(137,12953297046),(141,463926291520200745),(144,127008023134391),(146,418865005472260125),(148,122060220784775),(156,9224241334949502181530),(161,67),(163,9408979014204631015586),(181,311994743918519647700338982956),(187,631423777865825845540898136226),(200,9408924951217087725728),(201,3726584609449915523078),(202,1044931882184417413),(203,15503909011),(204,633902075796053850299794063534),(217,10773132750418941878276),(218,10773348923201055662084),(219,10773389486384832880644),(222,1108007568822427798),(226,15101214877),(230,810742502202318980),(231,1026915284316102788),(232,1026919682362613892),(233,1026919682631049348),(236,8412201745201760739369),(239,9076838540038265708710),(242,262460819745340580137078677510),(243,7181353014),(244,727939572700668332718904606729),(246,7084360440965059412075),(247,7181492262),(253,74357830281905344760897734),(255,819750800968704134),(256,1035927981531660455),(257,1035923583082487942),(258,1035927981531652230),(265,123158255804585),(266,563012082607030308),(267,8892168410377017901201),(268,70125372275004194293956742),(269,69827377856572),(270,4169401045559898611741),(271,4685936913316963606569),(272,1153045214430617760),(273,436884902143926289),(280,76775681921134051743604901),(281,307041168638452088749129302044),(285,1148557008301383839),(288,9408979023552627589310),(290,563017030409134125),(291,102266259734690),(296,55531914371117),(298,17614238560735380151424580822902341649),(307,4685981960860659916841),(312,3579082725451138072607),(316,6815169434525284726899077483470889),(318,30239925592079),(328,549707643026093256057979797638),(330,631424986754742959874925396127),(348,277330607695589446404865884176),(350,2150098843603716459575852614696964),(352,508963389520404559),(357,77380661164111952100982929),(365,36874525164759746403885085),(366,118479379190005248588890142),(367,91813382119477),(370,1013430326641557663),(371,8302025738897511932049),(379,837769598330101906),(397,103907406004260),(399,104465886920854),(403,1107989974220185750),(408,441397847418920998),(413,9261116804849248575650),(414,12617949344),(415,1153060608667295932),(417,9076766462650871070886),(433,262462633392378466706752110620),(434,1139543211977179296),(435,9298244455434923311200),(437,869298643609600157),(438,563012083211083824),(441,9445881489759759892639),(451,77078356138405333248000157),(453,56631426015279),(474,68726724984891),(476,869299742987010207),(479,1153027620096893087),(481,106113543618696),(484,860288145685758111),(486,77380661380295180246335647),(490,495452590638030895),(493,132505782591621),(498,127557309071495),(501,131949919002691),(506,3726535066004918345748),(511,9445881521099197178046),(518,609138438975003871658447847592),(519,9408920465212465315952),(520,17614360255194815450199064448174727207),(522,1416251145350842234205020179713939033307627524),(523,887298196832829572),(524,896305396087570564),(525,950348591616016516),(526,124804368744580),(528,178125984538628),(531,1044949476517675141),(541,463924642990972935),(542,38387564200831633959829549),(543,1468220762757849094),(544,1468229558850871302),(552,633898146196650609570183643295),(555,1035945575865442438),(561,74357424264358147099312296),(568,1013431976714305617),(569,15053020595190753755202),(571,3911173669917072728105),(573,1153027619224346784),(574,932334193106534532),(576,1085494518890414276),(577,986377388634980484),(578,1134987379641188476),(579,119860593524899),(581,563017031214809165),(584,140202430685341),(590,139103321989303),(593,995390086119030925),(594,130302598054029),(597,1468229559052197894),(598,1153060607929073883),(612,12282224776),(616,1139534413736353968),(636,1801489334743490578),(642,9445818439365110866080),(650,139102583783488),(653,495452590235639891),(654,292763115588919313),(655,62129588150313),(660,122060220711062),(663,123709488226454),(671,572007736318550042),(679,1794203),(698,9408979012004332454045),(704,15100878993),(706,1144031963700273247),(707,869295344336420894),(709,137455463973027),(719,144295676237479092629783422816950273032236),(734,19647332235249081842548777),(741,309519165997544756919495245870),(745,1744450652739608897727085804568580),(748,12282232967),(758,1148557009375518910),(760,15436906723),(762,4501496501875354517541),(767,62127776063527),(771,139103590686935),(772,9372053975570247336095),(774,77380587593330981445533858),(777,132506520756388),(783,495452588557656105),(786,131404995559591),(789,1071984270166769830),(791,9408924972109419520162),(804,76773504872009797590286368),(809,14429708433),(810,1148524020133937302),(811,1153060607929049303),(812,1130504121851306078),(821,13429734148748914294828),(822,74355948493304302285168775),(823,13429788191944442740780),(830,292758717542432797),(831,906210496653181138927253831743),(833,1080994217999302828),(834,1135039063399170220),(835,1135037413527748780),(838,990898031766511766),(844,9482765956958927716392),(845,13503584177088541343790),(846,67103463518288104782012566),(852,77380661420837475651690679),(855,1153045214430683343),(856,1182079706313987707294388824990926874981056516),(857,1144046262788341966),(858,563000534513369133),(859,1144046262788145326),(860,1144045712428351662),(865,37480722203630075017445425),(871,77078356160951919358419106),(872,77078097884012491241300130),(876,1108003719927357575),(882,9445818463007429730480),(885,125909249368228),(910,262463237855265752723526688774),(916,16980295843),(918,37782953708079925550268453),(924,4612235513113438691357),(927,1108009217821393103),(930,139099093852317),(936,9297839136966555172918),(942,132504104542371),(947,1153061708313116862),(948,1153045214095073440),(961,15101075592),(964,9076667379610442629270),(965,869299192425062449),(966,1787965337157812228),(967,1153027620096827559),(968,1751958533056086060),(969,1823994134176776196),(970,118211594469559),(971,945855437886111891),(972,8781690632659889864870),(973,3350793),(974,3318031),(975,1148550411634393254),(976,9445881516150992003248),(977,3252503),(979,3350807),(981,3252517),(982,2028404386586195586886435954900998),(983,508967236401438737),(984,3252519),(985,9445746393866841620625),(986,1769972931565568044),(987,14352044320389790793794),(988,1783483730447679532),(989,14499618272979467206722),(990,1819512527466643500),(991,1842030525603495980),(993,20937491027505779936238007667455672342),(994,123705862897680),(996,8389484636),(997,69825297080351),(998,139103322169537),(999,122060220711071),(1000,32039854985043497856811012),(1001,9408884439714182652111),(1002,3318085),(1005,3318087),(1007,14794766178158820032578),(1008,14942340130748496445506),(1009,14610298737421724516418),(1010,16980386007),(1011,3318097),(1012,1310743),(1015,80273342496875),(1017,756685010740740136),(1019,262472305979671133941301526556),(1021,47832447107091),(1022,1026900988382969956),(1023,864771401797632064),(1025,7932987261437885997188),(1027,1134987379439861884),(1029,572019281391763503),(1030,1143994578694602878),(1032,1080944183911415920),(1033,963850593599782998),(1034,819735405523927094),(1037,657604719426961424),(1041,8855301925678172479529),(1042,11342708886),(1043,1040435979809554582),(1048,21103644531929143198848045331077283846),(1053,1153054010859307153),(1059,125356473729174),(1060,1035908187637710950),(1065,69825297096763),(1069,15101255837),(1075,274744319032999972),(1076,711649014467035166),(1082,139104395993245),(1086,1148550411231920335),(1088,1135039063399309484),(1090,990892534208200836),(1091,571992890360979485),(1092,1108003719927685303),(1094,77078356160951919358484642),(1095,1008886589873487968),(1097,810728206269186100),(1100,9408924951217557463185),(1104,1143996777180692544),(1106,139104395993293),(1107,11342626949),(1109,633902378027445676620377243712),(1110,118210789040263),(1112,1148555906575147164),(1114,12148080787),(1120,8486470663287281696936),(1126,14610330271413866733609),(1133,486444288650321940),(1139,68723436593188),(1144,17114521807),(1151,14610298723676822274079),(1155,9408979023553701355727),(1156,132506655137927),(1162,68726725247027),(1167,864791743903596608),(1169,1031432077814243388),(1170,118209782030471),(1171,391848905400557599),(1173,486444289657053225),(1175,454900949786730537),(1176,139103321735302),(1178,1134992872366907445),(1179,1228935),(1180,132506520920200),(1182,1026920232789541001),(1194,88517128732700),(1200,292768064196567069),(1205,98967322140813),(1210,71335072983970160288530573),(1212,1148557008100139191),(1218,292766964819165215),(1219,292766964819157021),(1220,123159665180736),(1221,123159665098806),(1222,69827377741886),(1223,572025878461472799),(1224,1148524020670759074),(1225,9408852908468268966048),(1226,66498188942740944856522896),(1227,106115020243101),(1228,1148536116574019782),(1229,463909248217432086),(1230,572025878662799391),(1231,135252682399907),(1232,1071984270166614182),(1233,1157565308946088000),(1234,1153061708313116883),(1235,66498963579883554308505740),(1236,67624126308374),(1237,572008833883758614),(1238,8302039248048467902494),(1239,2056412),(1241,34088551882774),(1242,391847256133115935),(1243,1153061709319864540),(1244,1148539965200285846),(1245,17114521759),(1246,69827377725500),(1247,83021986971678),(1248,1720453),(1249,2056325),(1250,97315973308454),(1251,60480052568134),(1252,1148557007965921468),(1253,12950091770787864870978),(1254,106113677393950),(1255,675614717339238430),(1256,1153054010859307228),(1257,1148557009375428796),(1258,1148557007965921461),(1259,9408852909568585900192),(1260,1148541614803132575),(1261,9408979012007419617453),(1262,7932847631706153353351),(1263,1148518521434792086),(1264,1148518522240098454),(1265,1049444273005002792),(1266,1062975421309026473),(1267,127008023134358),(1268,1108009217821393055),(1269,15101214925),(1271,122060220391559),(1272,572024229194113079),(1274,88521222651934),(1276,16577429685),(1277,869296994543542434),(1278,1843405),(1279,9445818439364976648352),(1280,1153054010859290784),(1281,30240126828564),(1282,1004356049392238624),(1283,1148536115768320150),(1284,1153060608666992819),(1285,262470492037476332793191841836),(1286,12617949331),(1287,9445818439365111021737),(1288,968383332164452484),(1289,571992890830938160),(1290,1153061705292841119),(1291,1153060609606778941),(1292,1802455),(1293,1148522370866495638),(1295,138552827412577),(1296,132506520920197),(1297,140754468380829),(1298,87421711728776),(1299,16980263069),(1300,756693250768879644),(1301,127557107761288),(1302,105015844151461),(1303,1108003719927218311),(1305,1679517),(1307,1148522920622260386),(1308,810736450055700532),(1309,963858837386477632),(1310,88521222914112),(1311,88521222914078),(1312,15570641059),(1313,123705595445384),(1314,1013428126947205270),(1316,116010759012502),(1317,1139533865859792992),(1318,1153045213624926301),(1319,1153061707440586911),(1320,9371806280889343991966),(1321,122060220211335),(1322,1144045712428294318),(1323,1153054010859069609),(1324,12953297032),(1325,118207634505758),(1326,14429905059),(1327,1143997327339405366),(1328,132504104542374),(1329,563017030140600349),(1330,238715522013962260),(1331,1310729),(1332,3579091739247529664529),(1333,121504424476732),(1334,15369650309),(1335,135254830145686),(1336,571992890495352870),(1337,292766964819296287),(1338,127558718603428),(1339,562979093835186205),(1340,13540387581146570522690),(1341,2271904730338006202848682145497134),(1342,571992890025443359),(1343,572010483352469535),(1344,9445881522749001547998),(1345,1148550411634647206),(1346,76171182117838041390874820),(1347,1139514621721690274),(1348,14094467165),(1349,32989040255012),(1350,4612194984565687156772),(1351,12282405028),(1352,1139538264443338957),(1353,34088551882790),(1354,9445881521098123124919),(1355,9372053980518184034454),(1356,9224412492627606724791),(1357,292766964349378577),(1358,454892702644117542),(1359,1134994527406293116),(1360,571992890495377446),(1361,8892344059559316570269),(1362,8855464076159572877366),(1364,9445818464106941382829),(1365,633901471333153050184327495884),(1366,1148555905367113890),(1367,563017031214440493),(1368,38388007008284184792236081),(1369,633901471333153050184327233708),(1370,563017029805252677),(1371,887309742778802308),(1372,103366375415972),(1373,9482765963555997745204),(1374,77077581330114941900103842),(1375,56628540219439),(1376,67627213692996),(1377,77378373754332164943773841),(1378,851279847053607069),(1379,4169419059958408093734),(1380,12148162733),(1382,69825297104947),(1383,9408852893623519715490),(1384,77078245480485829578571935),(1385,9408947493956786569375),(1387,391848905400434719),(1388,9445881522749001547966),(1389,30240126844950),(1390,1720413),(1391,1044961022799282309),(1393,8117414157133750182035),(1394,68725651243059),(1395,563000534983155732),(1396,15369732229),(1397,1126035161940942995),(1398,100615985537171),(1399,824246153520529555),(1400,936835043887792261),(1401,8117553784115428581533),(1402,1228833),(1403,563017031214735452),(1404,563017031214342189),(1405,9298023808193998979227),(1406,1384608),(1407,292766963879641105),(1408,7084252354570109820981),(1409,869298644079460514),(1410,14161453220),(1411,9298023809293577765020),(1413,127557309071505),(1414,1761476),(1416,572024228724351007),(1418,391848905400533023),(1419,9445818464106941358256),(1420,572024230469492830),(1421,77380144655277888233537695),(1422,2150128559605231334346751075393563),(1424,633897844481704544924962390160),(1425,9076811512392852299974),(1427,12617965749),(1428,127008694296791),(1429,118210789040275),(1430,135254360244374),(1431,118210789040278),(1432,77077322904565522776735904),(1433,72846082535909922618753184),(1434,9408965501208202059959),(1435,77380144655277889642840224),(1436,8560329705973257527465),(1439,8117414164280978440349),(1440,314470321470415540720478142508),(1441,77078319244940828349309135),(1442,99517749002373),(1443,1148557009375502556),(1444,109408320004134),(1445,572025877991710751),(1446,9445881510650816422063),(1447,1153045214430601376),(1448,1153060607928934560),(1449,1153045213624926303),(1450,69827377872990),(1451,1139516821281816738),(1452,9445818456959444705440),(1453,9445746393866908729503),(1454,9445818456958974943392),(1455,9445746396066401747101),(1456,74357424264358147099336872),(1457,1310853),(1458,563017031214735420),(1459,633902378359536635932738773170),(1461,14093983877),(1462,1605725),(1463,12148162621),(1465,9408663734191759048854),(1466,1040435979809603759),(1468,1148524020133937318),(1469,15101075606),(1470,9445872513900143747260),(1471,279807395833728110513388732462),(1472,9076843046387410083975),(1473,132506252263593),(1474,124807187701924),(1475,15235195044),(1476,8781690634858913120422),(1477,77380661420849018577494191),(1478,1085495069048594558),(1479,9408911461862038347942),(1480,1013430327111630998),(1481,1148541615004549255),(1482,1040432131183132807),(1484,68726255394893),(1485,42540468498609103542788855944636022918),(1486,9298023808193663434908),(1487,125906363785349),(1488,9445881522749001294014),(1489,1108016912255041711),(1490,1107986125795221654),(1491,60480052568102),(1492,1044962121102721159),(1493,963870386419851397),(1494,77380587593311189430763682),(1496,572019282331623472),(1497,1080943079768596521),(1498,141302345474184),(1500,1153027619761283231),(1501,1148524020133961878),(1502,8117414159882596360325),(1503,56631627399206),(1505,8781650092015765151889),(1506,77078097884006443927306402),(1508,1085494518890414216),(1509,1085473625552068770),(1511,1482915),(1512,16980386002),(1513,1153045214430208095),(1514,9408924972108614082722),(1515,1135011022027219100),(1516,9445881518900173586611),(1518,609136323133309965396133789758),(1519,12282232991),(1520,1085494518889906311),(1521,572025877991792671),(1522,9297978754048064987190),(1523,981897982156013608),(1524,140200014946463),(1525,9335137974922383736992),(1526,9297978755151536250903),(1527,7896021713497137275014),(1528,572025877991768095),(1529,125355601207437),(1530,77380144857964065217847501),(1531,8043748802220791185540),(1532,1153061709319733421),(1533,77380587633869427754893516),(1536,8855301951524280041616),(1537,631425591586592153365460287678),(1538,572004985123282975),(1540,70126220802705890685010056),(1541,32989040254996),(1542,125906229469331),(1543,77380587633858430155210914),(1544,1720389),(1545,292763116058705949),(1546,571992890830749727),(1547,14429716639),(1548,77380661380311127124476073),(1549,122407650373614628820762655),(1550,8855473082259450224692),(1551,1144014365272825887),(1552,72542264296171572142972959),(1553,508942496181780497),(1554,8560113498003617153156),(1555,572004985794387999),(1556,100617462030469),(1557,810733703222796349),(1558,63777589254200074196631684),(1560,950367834143244420),(1561,120957151789188),(1562,824251100920053800),(1563,824257697989820468),(1564,292764215905869853),(1565,5192928280801167231442936556495010),(1566,454896551270432809),(1567,9445881489758954578080),(1568,8301791526421677801502),(1569,463926290647785513),(1571,553998283530739753),(1572,4612194980714644938793),(1574,68916889132202542184530077),(1575,563009333827960868),(1576,123709689569415),(1579,1080994217999442085),(1580,9445881522749001416894),(1581,12617998517),(1582,4685981958111746252841),(1583,69825498669118),(1584,508967237811044429),(1585,495452590638030889),(1586,508942496047636512),(1587,77078245444448234050519202),(1588,454892702778236933),(1589,968373436358566035),(1590,1134995077698977916),(1591,1080994217999442092),(1592,97317852356646),(1593,7896026205551691227270),(1594,15369633961),(1595,463901001410486280),(1596,463924642386993193),(1597,463926291654434857),(1598,572017632325591071),(1599,1013430876330262687),(1600,140202162667727),(1601,16980263117),(1602,981897982156210240),(1603,391843407506776071),(1604,1144034165945630846),(1605,9408979023552426025150),(1606,77077913200374231879385247),(1607,572019281996038214),(1608,572019281996062790),(1609,106113677393948),(1610,7584178256),(1611,1148557008704381135),(1612,563012082741321796),(1613,138553766846531),(1614,16912310332),(1615,572025879736918076),(1616,968387732626989206),(1617,68725651243067),(1618,68725651234845),(1619,9408852910117267865652),(1620,69827176046639),(1621,1148557009039663292),(1623,486444287844851717),(1624,69822948237350),(1625,15503966423),(1626,12953313430),(1627,9408979023553701462238),(1629,122060220588191),(1630,7181475876),(1631,77077913330981370322133154),(1632,4685936903971114770473),(1633,247725470584791078),(1634,1026940575633997924),(1635,68725651284027),(1636,9408979012556504359090),(1637,9335137974922786513058),(1638,56631425687559),(1639,3800484178484821090336),(1640,139101174423733),(1641,4685936917165052977193),(1642,77380661380308928101482672),(1643,59380540940356),(1644,55531578957860),(1645,8523702366),(1646,69826371149918),(1647,69825297129531),(1648,9445881516150925017278),(1649,130857387729111),(1650,1148550411634622679),(1651,56631627014151),(1652,563017030409003053),(1653,572025876515348512),(1654,563009333827764284),(1655,108312969494662),(1656,562985691508899871),(1657,76473450488747290592059524),(1659,132506252222621),(1660,1044935730206638215),(1661,14765711556),(1662,508966136890007593),(1663,118207567093831),(1665,118203875909655),(1666,69826370846779),(1667,571992889958408224),(1668,1135030266031128732),(1671,14905446628856175190060),(1672,140200685887542),(1673,270246217769000979),(1674,277332120402588641210264829996),(1675,14905446628855839596585),(1676,8892375605650314944687),(1677,1148557009375109293),(1678,981902380337037398),(1679,9408947493957323702462),(1680,118211594346631),(1681,572008834085085206),(1682,981897982156128310),(1683,1153060607593316540),(1684,56631627382820),(1685,8892402622299001897102),(1687,463926292258414633),(1688,1144032512986611838),(1689,1720525),(1690,122060219670551),(1691,1044962121573073032),(1692,9408979015304142626978),(1694,139652339056737),(1695,563017030140698653),(1696,122408425186410819356295234),(1697,9076883579334148350118),(1698,8228216242957416915008),(1699,15101075625),(1700,1135026966690889852),(1703,16845807780),(1704,9076838533990616055943),(1705,1080983771162443888),(1706,1761413),(1707,127008492937366),(1708,1108003719927685279),(1709,1044949476047986823),(1710,1044962121035686024),(1712,761925),(1713,114362498031749),(1714,127557309087877),(1715,292764215570333727),(1716,463901001410486308),(1717,15638126791),(1718,633902378359595187678180262094),(1719,8523395679379461947524),(1720,14315123789751604518916),(1721,1153061709319905485),(1722,65894242622850079749456006),(1724,9445881514501254799550),(1725,1468220762757849127),(1726,463906499438460975),(1727,463901001544548359),(1729,13154877621),(1730,74356059200793093166407842),(1731,140202431144134),(1732,9408947495606859612358),(1733,563017030878896181),(1734,1040445876421034153),(1735,108313439436965),(1736,14429716627),(1738,1153045214564835488),(1739,140752589545631),(1740,572025879736934494),(1743,824251101524033576),(1744,1035950524204638342),(1746,1157565304919687264),(1747,756692158707171368),(1748,1148557009308385505),(1749,16980385988),(1750,17614035657403322253988199937570218005),(1751,1605811),(1752,99516540854405),(1753,4612194980715181908021),(1754,14429905056),(1755,9408708777335999340706),(1756,121508719468666),(1757,77380144830940816776732848),(1758,135252212596871),(1759,1040432131183288470),(1760,9297915703655429546024),(1761,130298906689604),(1762,1108007568553951415),(1763,626455997522892332621903347847),(1764,1153054011261837488),(1765,10738606213),(1766,270245118056177705),(1767,508966138030718993),(1768,950348591616041092),(1769,572019281996005438),(1770,4685981958111477899295),(1771,69826371084375),(1772,118208238518407),(1773,14429520007),(1774,1310855),(1775,132506252247209),(1776,1085493417432490153),(1777,1026920232789540996),(1778,76473450461726243993059496),(1779,120957823156389),(1780,12148088965),(1781,74357424264358147300638888),(1782,140204712665245),(1783,981897982156111924),(1784,743162665241452636),(1785,15369732306),(1786,563012082606833700),(1787,1035925232349929606),(1788,69520245214845237038596230),(1789,9445818463007429894320),(1790,2576128491667288936085707345477676),(1791,59380540940324),(1792,1153054010859307168),(1795,4612194980714980483113),(1796,11342708869),(1797,108314513285254),(1798,9445881516150522241214),(1799,9445881516150320775343),(1800,1802373),(1801,7248584771),(1802,1013431976714305681),(1804,114362498449541),(1806,1148524020133838998),(1807,1108018014988288207),(1808,1148545463832297679),(1809,125906699329705),(1810,9445881521099398504670),(1811,15100797078),(1812,9445881514501254660255),(1813,11074273413),(1814,572025878327336989),(1815,981890832444645522),(1816,1876178),(1817,1040449725517054102),(1818,4612109407376003186714),(1819,70126147096801536703266948),(1820,125905088258108),(1821,1153045214564843713),(1822,7637744768021773295752),(1824,1384598),(1825,1228933),(1826,77078097838972647616594086),(1827,14899929271),(1829,1044962121572974728),(1830,14094491785),(1831,120957152002198),(1832,1139548160517439645),(1833,144296838723723621971026709771024144056324),(1834,16979828869),(1836,1108003719927685270),(1837,16980304077),(1838,10671538321),(1839,16980304029),(1841,1148544913002610895),(1842,292768063391268881),(1843,572025878461554743),(1846,12147204147),(1847,1153045214563803169),(1848,631425893485965129097560735903),(1849,135254830145734),(1850,1108007568553951367),(1851,1080994217999245484),(1852,436884901674221599),(1853,135254360342663),(1854,4612240016713468903485),(1855,1144046262788284590),(1856,563009333223759925),(1857,9445746397716004724893),(1858,262470492332655769768214151186),(1859,34088820334630),(1861,8449491560009442959410),(1862,141304224317621),(1863,292763116192899092),(1864,1876183),(1865,1013431976714674336),(1866,8265145769249180598430),(1867,1876115),(1868,10738647175),(1869,10738720903),(1870,1139534415682830529),(1871,123709487833223),(1872,1876188),(1873,15369732311),(1874,1802387),(1875,15503909014),(1876,118209647952019),(1877,4685765757837211066397),(1878,1153061706366836926),(1880,8302034753246813479069),(1881,1802459),(1882,571992890495352854),(1883,571992890495377430),(1884,1108007568822427783),(1885,1843419),(1886,508967236401635369),(1887,127556637491333),(1888,572010483352567839),(1889,83017289097266),(1890,9371954918371362455710),(1891,5152341173534926836467689682354326),(1893,132506520838351),(1894,1044962121103302792),(1895,436884902144081949),(1896,5571511255235857735735),(1898,1085495068646211720),(1899,1153045212618539184),(1900,15100993695),(1902,127557309071529),(1903,1040424433796546693),(1905,1148557009039925468),(1906,140204713017569),(1907,562985691710398496),(1908,1144037465084321950),(1909,262463237744553761983627837444),(1910,8781695141205171814550),(1911,1040435979809603750),(1913,67623992074276),(1914,126458266435684),(1915,71335183677961894102401192),(1917,711647912471830561),(1918,2150098845719558045365482201071620),(1919,6198808639032118452264),(1920,1080985420429500528),(1921,87421711614087),(1922,572025878662783005),(1923,563017029805056045),(1924,122060220711095),(1925,8412679160296561352741),(1926,87421241925768),(1928,15100797064),(1929,562985691240456221),(1930,127555161366692),(1933,1008926177124515936),(1934,262474421489161483201370275844),(1935,120957152002207),(1937,562985691710218269),(1938,572013781216305199),(1939,122060220588179),(1940,454892702778335252),(1941,995408230879887496),(1942,20771682440423528494610438377968091180),(1943,71637415128336662732808358),(1944,1153060608667254963),(1945,1153045214430625985),(1947,15100879005),(1948,122060220399751),(1949,1108003718585311410),(1950,118211661512887),(1951,572024230469533775),(1953,13503521126143398363185),(1954,563000534983155748),(1955,87421308928054),(1956,292764215704543254),(1957,277331515939669825596911108140),(1959,1153061707239112815),(1960,15503908887),(1961,9445818463006959730857),(1962,87965091422261),(1964,9372053975570247336086),(1966,69827377856604),(1967,463904850171043881),(1968,12282232979),(1969,756685010942083112),(1970,572025879736934462),(1972,1085497267938148548),(1973,2023653),(1974,135804988334248),(1975,129757741858980),(1976,15101075589),(1977,508967237542346769),(1978,1004372540053184550),(1979,12953493673),(1980,123705863176220),(1982,10738720915),(1983,819750800968704151),(1984,463926292795170823),(1985,86321730297992),(1986,14429610120),(1987,1026921332502495364),(1988,572008833883758630),(1989,77380661420849020725223623),(1990,633902378359595182179548192902),(1991,69826370871355),(1993,123707340349576),(1996,508942496182009897),(1998,1026941673601933480),(1999,2576128490155799620174094575067180),(2000,68726725271643),(2001,68726724976693),(2002,1157565307067269232),(2003,2150158270771006118243477641109550),(2004,563012080190865453),(2005,1114145),(2006,17614340000011127101951973209923690502),(2008,5192893615155299808382027172421801),(2009,262474118076930293647676858374),(2010,15369650269),(2011,77380587633869427754893521),(2012,554659404806723919120503537800),(2013,292768064666312721),(2015,454899300049502253),(2016,127005875314835),(2017,123705862881296),(2018,869299743725289634),(2020,4169256923773343604753),(2024,8302039248048468779060),(2026,7423676388582859890083266424193084),(2027,572024227247915055),(2028,572019282331172911),(2030,5192923329041194462796328870584482),(2031,132506654990502),(2032,4612194984565687418948),(2033,8412395414831426732062),(2035,572024230469533743),(2036,572017629976780822),(2037,16980025501),(2038,508963389318815791),(2039,810735354235617332),(2040,172884213794315999365151217887529065201710),(2041,1013431426018943123),(2043,9335065932723052249140),(2044,8560325195776425787526),(2045,1144001726661034110),(2046,70126183859670450447646854),(2048,2576145827664243249198766473297964),(2049,936862535101046920),(2050,9445818456959310471328),(2051,9445881507354093281437),(2052,8117553768722198667404),(2053,9445602257236074447005),(2054,17614360195764928077432756408097587204),(2055,508960088569397265),(2058,864778549764063296),(2061,1148541614803255489),(2062,5192928284428645743144262272819362),(2063,5192905994554511962466671706652840),(2064,123709958094993),(2067,77380587593326033643094178),(2068,77078356138428975969476770),(2069,1040437629076996243),(2070,1040437629278322857),(2072,1071984270166843558),(2073,77078356138428975969394850),(2074,77380144848956864553672879),(2075,571992890830938144),(2076,9076653868811560468639),(2077,2576168108166656024956687278940204),(2078,1044962120431427623),(2079,100616052662408),(2080,12282224785),(2084,10738647173),(2086,127557308047429),(2087,74357719601440902302277839),(2088,1130507972356915350),(2089,127557309087879),(2090,9408879922918536241297),(2092,15369732315),(2093,9445881516149314166943),(2094,87970997739653),(2097,1153060608063275196),(2099,77380587588826833874542796),(2102,1139532215585407016),(2103,981897981686448192),(2104,16979828883),(2105,9408979015305954599074),(2107,15504023716),(2108,67405252188283597323616392),(2110,574474000446768720772995268740),(2111,130306893562061),(2114,32989308690452),(2116,125908712800453),(2117,125908243038405),(2119,75566055071188231870718099),(2120,1008928926440464542),(2121,1139532215585505332),(2123,571987392802971689),(2124,544759511011577729990475792517),(2125,756683909819277361),(2126,122406174444905658178387972),(2133,1153045214430617793),(2134,139104395993248),(2137,990847447385677865),(2138,68917036850223583443984425),(2140,454896551404675113),(2141,1153045214564942029),(2142,619044376919349009560303075368),(2144,77380587633869427754885324),(2147,16980336836),(2148,107764891705510),(2149,1144019320927789214),(2150,1126035160598937763),(2151,9408979012556504391863),(2152,5192925804921273132636621099106478),(2153,65894242622850078675615876),(2154,9445818456958437687455),(2155,77380661420846272550281435),(2156,864796144030818462),(2160,887268506998317097),(2165,77380144848951916751347888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2740172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb6332865d0f59 0x222e1ab83471bf9 0xfbc615893511d5 0x1c2c2d48240912b) (w 0x142c2a1857c8483 0x1fc40f45438a1e 0x206406b881a913b 0x3fc6ee807f00f2)) (q (w 0xdf41dc481b820a 0x23ce2b585068773 0x34ca494c35d1b99 0xce41c6492d8e0a) (w 0x1c14293412b8256 0x15fc4c6438d8df2 0x1efc402866e9277 0x134e2698c608cdf))) (q (q (w 0x2d9a402c3511d81 0x96c1238aad066e 0xf045a68409080a 0x251e1a98ec084b7) (w 0x10244afc2f31795 0x1c642e5497d88c6 0x1dc83e49b18e36 0x3f040f9822b19f2)) (q (w 0x6740d0862c93db 0x27ce44b870f0892 0x27de2dc85b31bdd 0x65c23286d90431) (w 0x237210cc4490e1e 0x15942434a1d805e 0x37fc127820a9463 0x1a2c4244a35834e)))) (q (q (q (w 0x8dc3ae902d115e 0x90c00a800f0032 0x6840ce8b88948f 0x2b2e1a983e6954f) (w 0x162e39084fb0b15 0x1d5a518c5731461 0x30ac4de4ad58e2e 0xd4c185888295c3)) (q (w 0x2c260cd819f0682 0x1fda587c3091105 0x272c2ce4b138926 0xe741a188148b3b) (w 0x3c0cf80190722 0xdb24e5c19d002a 0x22bc3f98b1f8562 0x18d431c863d0ffa))) (q (q (w 0x2c9600a800f0032 0xac42668edd10fd 0x33b436386c5083e 0x124c7f84b3b8cba) (w 0x2d541cb83a10e6a 0x2e3456a8717137a 0x41dc3fe8b3b1022 0x6459289f31612)) (q (w 0x22440cd8015001e 0x290443f4b259152 0x217438890389677 0xe441ce83a3102a) (w 0x54007819f0032 0x2c944514b3d833a 0x6459287fe969b 0x2c964518015001e))))) (q (q (q (q (w 0x281e42e89bf140d 0xd0c40688150736 0x6740cf83911396 0x5400c800f1026) (w 0x3c50388129397 0x226a503c0150032 0xfb40af83d70482 0x1ffc121823d061e)) (q (w 0x64007802f1026 0x14a2120c137002a 0x20541a180e70ebe 0x6740cf8a070482) (w 0x1ffc01789cb1026 0x90600a800f0032 0x3240738fe91029 0x22dc35b84c50a52))) (q (q (w 0x22bc15889cb0482 0x11240ef86390fe6 0xbc40989f30e1e 0x6743448b251166) (w 0x643ff823d0342 0x77e4518015001e 0x29e2120c449154d 0x1cd45b28f430cce)) (q (w 0x163c83b87fd07ce 0x66c4c68b090b2a 0x2cf45a688a91122 0xbc45987171146) (w 0xd0e0078019002a 0x225a1ebd077113d 0xd0e45182410686 0x1d7e28785530e75)))) (q (q (q (w 0x1ff44578b090cba 0x18c431a863908b6 0xd0c40687090c52 0x90444b802f1166) (w 0x6840ce88a303be 0x5400780190ffe 0x3c742aa889a83bf 0x433430e87fb10fa)) (q (w 0x205437b86fd03ba 0x6ac4418f870a12 0x204432287f3035a 0x108c2f58b650bfa) (w 0x3a8428787fd083e 0x1cd439b84930aa6 0x22a400a800f0032 0x36cc6b0873a8687))) (q (q (w 0x21fc32288af0cba 0x224c71c87fd187a 0x2c241a186e9179e 0xbc45981df0336) (w 0x5400780190ffe 0x2f3c61e88928687 0x154c3f987370dd2 0x14447fc850f0102)) (q (w 0x66c53a87fd1612 0x77c3ff86150342 0x6400a802f1166 0x6ac59d49cb801e) (w 0x272c20f85fd161e 0x67c53a87fd0bd6 0x640ef81a10336 0xd0e1a18015001e)))))) (q (q (q (q (q (w 0x20542fecf871105 0x19143f9821f0236 0x1ff420f8b651022 0x26f42a98e390a1e) (w 0x22cc38b819b1612 0x3c00c8015005e 0x20540c985fc9397 0x1ff43f9821f1f02)) (q (w 0x1c5c39a89bd0926 0x5401788b31612 0x29d4520800f0032 0x22dc4e581a10336) (w 0x540ef87ff0686 0x1d7a0c9c00f0032 0x1f7a1a1c41f0bee 0x2dc27c80090876))) (q (q (w 0x22a4448872d0a76 0x29cc434443b8bd6 0x203411489bb0532 0x10ec40889bd0c8a) (w 0x33b46d980810cce 0x11dc0d8834310fe 0x6740cd82e31516 0x3c4098b091152)) (q (w 0x20520d8c0150032 0x204c0d8843b94ba 0x6c600a8019001e 0x3c00c8c0b0875) (w 0x204c58481b1002a 0x6c600a8019001e 0x201442e89bf1941 0x121c6408443116e)))) (q (q (q (w 0x28645e885671136 0x397c00e8e5b09f6 0x3c00c80151026 0x1ffc0ef81b11166) (w 0x6c600a8019001e 0x227a0efc70b0b15 0x6440981b11d22 0x67c5878015001e)) (q (w 0x33fc7c441b18336 0x10ee0ee839d1982 0x13e62d985b9090d 0x14ee390876d16f9) (w 0x282a2c5c5731d25 0x339c18a45f78962 0x1eac3c681b503c6 0x17f645488910f72))) (q (q (w 0x52a0c9c1930361 0x52e29482910986 0x64a0d8c45f0a59 0x18fc53a4291996a) (w 0x17f2396c1a10336 0x2a2c35a8ca50186 0x31a41af855b1816 0x3d7c3f945fd85c6)) (q (w 0x226c2fe801c8ebf 0x22bc3c1817f1fda 0x21fc3ae808115fa 0x3a443fe85eb1886) (w 0x64c00a800f0032 0x21fc5238c7c8bfb 0xebc2c68f8903ba 0x26fc14848058326))))) (q (q (q (q (w 0x77c45b880510ba 0xbc40987cd1136 0x64c00a800f0032 0x77c2fe88b283bf) (w 0x2b54523875e8523 0x64c00a800f0032 0x15ac26c84868ebf 0x272e2f085e50ac2)) (q (w 0x121c503c56b169d 0x1ddc4e585ad0b46 0x15ac3bf8a00948f 0x3664243881114e7) (w 0x642bf85a50b5e 0x64c0c58015001e 0x122c6eb859e94eb 0x22bc3458d9915f2))) (q (q (w 0x3c9453a89cb0efe 0x2d2c38b875f10ba 0x226c0c58a47116e 0x22cc14888970a66) (w 0x64c454889103be 0xe445f888688523 0x8dc3c4899f1e8e 0x22cc68888b7033e)) (q (w 0x64c52e8897005e 0x3c00c8015102a 0x1fcc608811a8b3f 0x1d7e00a8019001e) (w 0x166442e8f470b0d 0x1d7c3ae88af1b32 0x167c37b802f1166 0x3c40a8a5d112e)))) (q (q (q (w 0x344445b80150032 0x220430845878326 0x227c39684291be6 0x8dc2cf86f70b0e) (w 0x225c01781a10336 0x64007881514ba 0xa461488587802a 0x2c3a2cfcbcf1105)) (q (w 0x67e0cd819f0522 0x26fc0ee882510fd 0x22cc373802f0c36 0x21745aa875502e6) (w 0x64c0078587100a 0x167c0cf85890d2a 0x17f429988968523 0xa444068d110b3e))) (q (q (w 0x64c00780150032 0x16240ef88b28b13 0x64148880d1a22 0x77e0c9800f002a) (w 0x187c30d84b119b9 0xc4a148c69503ba 0x3243fe82c11da2 0x1d744128643115e)) (q (w 0xb8c148887f1482 0x62c0cf859f0b0e 0x3c0c981df1136 0x20320cfc0150032) (w 0x226c0c5819f148e 0x64007819303be 0x16a42f2419f802a 0x197436541df8eee))))))) (q (q (q (q (q (q (w 0xb061d38d048523 0x642998b0d1025 0x39fa2c3c015001e 0x108c1208cb309f2) (w 0x14cc0cf88131146 0x8f400a800f0032 0x186211ec6bb0b0e 0x313a120c61b1af6)) (q (w 0x13e60d5892b1ac2 0x67c451902d0fe6 0x3c12182370326 0x90e32e8019002a) (w 0x2d6a2c3c56f0a1d 0x169c739458982f6 0x1d7e2b085e08bfb 0x1c5c1ce8ab11425))) (q (q (w 0x227c32d8f6e8f13 0x6840cd8b650e6a 0xbc45988b70e2e 0x228c12183d6900b) (w 0x22cc5e788930336 0x3c00c8015005e 0x32a423886c88487 0x3664245857f1bfa)) (q (w 0x6142b782430d16 0xd741af834b107a 0x224445b8717100a 0x224c11e889b1152) (w 0x3c01788b3179e 0x90e0c980150032 0xf5e2b58561090d 0x201644d818b148d)))) (q (q (q (w 0x90c41ec193047a 0x2fe17180be8487 0x29bc72380c9102a 0x217627d89e910d2) (w 0x15fc440c98f10d1 0x217627d885d13d2 0x22062bf85ab1101 0x1c3c52e885d1029)) (q (w 0x67c3e688a31166 0x2f3c449823d1136 0x20f445b82431026 0x64c00a8019001e) (w 0x90e0708a44847b 0x142a41ec4171619 0x8f442ec41b082e 0x227e1768cc89123))) (q (q (w 0x22a62028a2d0815 0x13544e5c2b30d95 0xd740d78ef29483 0x1a143084a4595f2) (w 0x29d61308b3e948f 0xd341b08fe71415 0x39d2553c55d0ab2 0x62c4eb4ab18b42)) (q (w 0x12b63b784ac93af 0x12640e6803108d1 0x11a6542860b04ca 0x1d603a869116a9) (w 0x1efc2e583610e69 0x2c2668783ec8d23 0xbb45dd805916f1 0x3cfc5538b6480b3))))) (q (q (q (q (w 0x2a9e32e87171eba 0x2c3e06c80e31025 0x2c9603680771025 0x2cee3b9856f200d) (w 0x2cf62f5838b199d 0x2cfe6a980111121 0x2d362718c510036 0x2bfa572cae51879)) (q (w 0x56c1f74b4f82ce 0x13a46444b5b855e 0x113c0fd4b6789c2 0x2da60ee8ada83f7) (w 0x38da5b8c0390a1d 0x82a5bbce310852 0x16d40de4b898562 0x13ce24b84f2972f))) (q (q (w 0x2dc25d7cffb01fd 0x2b2a5dbc031176a 0x38ac5d74acb8562 0xe42854baf82ea) (w 0x2dc42a98f449777 0x23cc6444bc18346 0x13ec2d385a12112 0x150425f908891e7)) (q (w 0x1c3c27d8d6f0a5a 0x189c2628526978f 0x15a400844c58e1e 0x113c5914bcd8af2) (w 0x15840084b238e1e 0x14225edcb710ad6 0x2ffe27d8bfd8ac2 0x68c4f38d2912e1)))) (q (q (q (w 0x34c420f896709f6 0x37d44c14c078072 0x3a446034c119302 0x15ac8024c07961a) (w 0x311605d880c985f 0x142a08ec5470239 0x199439d4c4b89fe 0x15bc6f34c5386c2)) (q (w 0xe455b8e4098ab 0xfbc15a89811bbe 0x160441b8905116e 0x260c1ac864898c3) (w 0x31845d7830f005e 0x260c1ac853312b6 0x1926603894d005e 0x31864698c651301))) (q (q (w 0x288449c806f1019 0x1fc0584a219d2e 0xa6415788370312 0x13ac5108bf307de) (w 0x256a058cc6111a6 0xd640588a218a66 0x2534324802f1306 0x3cdc4ad40b1980e)) (q (w 0x2164603894d0a66 0x60453a46498162 0x14cc4ad856f18aa 0x2c442c864914eb) (w 0x2532058cc07129a 0x23a324cc0714ea 0x2bc0548259006a 0x15846448b67012e)))))) (q (q (q (q (q (w 0x3fec07e40358ad6 0x256c03f803516e2 0x55c0b2883710f6 0x54c324885902c2) (w 0x2ebc4ad40358162 0x2bec09a409790f6 0x56c04b40a98262 0x3eac03e883702ce)) (q (w 0x246a01ac0b1006a 0xc4a04bc0351a8e 0x25c51040b18f86 0x253204bcc07129a) (w 0x73a098cc071442 0x984018880d1d2e 0x23b419e87831bba 0x246c098818b012e))) (q (q (w 0xc3c1ee4167806a 0x3fc2008ffb14be 0x8d411c825904c2 0x192617c818b039a) (w 0x15bc42c835f1781 0xbc4c1864916e2 0x25c0988167129a 0xd660380351236)) (q (w 0x259a04bca5f1141 0x25c1718c3d1c72 0x260c46985c7006a 0x259c0d58c10812f) (w 0x33dc2878ea1083e 0x4c601788d30ade 0x4c442c835f012d 0x25e1ef802f1306)))) (q (q (q (w 0xc2407f8ddd1889 0xd40c5809711da 0xd044c38858812f 0x2fbc619830b0ade) (w 0x21ec52f8035116e 0xb143c041319ff6 0x322427080af0442 0x13f44d3849f0116)) (q (w 0xe0456285090a1e 0xd044c388590ade 0x2be43d891b116e 0x2bc18582e11629) (w 0x4c4009804d00a6 0xd47fd8a5f10f6 0xbc04b891b0a22 0x4c61ac8a9a815f))) (q (q (w 0x2d6a057c0af01fd 0x216443d883706b2 0x234c0c081750312 0x38e20b3c02f1306) (w 0xbc4c18353006a 0x246c0b380af11da 0x358449742c5812e 0x127e4b3838195ca)) (q (w 0x2bc4768353058a 0x246c0b3898311a6 0x234a04bc02f012e 0x4a484440af893e) (w 0x2ffc05788f30a16 0x59e27d8bd11306 0x261c07f817510f5 0x3c9c2b7890510b2))))) (q (q (q (q (w 0x203427d88f30a12 0x260c0578d3102ce 0x542057c4fb17a2 0x21ec11a83d902ea) (w 0x3044c3812b0672 0x2414261880d0616 0x391c29481290df2 0x322442c85a71cb2)) (q (w 0x23b450c8d330ade 0x2f441ef8035015e 0x25346988bff09f6 0x216c42c40af812e) (w 0x2f444c180af06b2 0x2be04b894d09f6 0x34c40578b7b1235 0x6f204bc097129a))) (q (q (w 0x270440640af8b42 0x348409088c105ea 0x4ae0738e4109f6 0x3ff20b3cd311c81) (w 0x59c005842b1c96 0x59e09586450102 0x832162cd310201 0x3a5c47689670356)) (q (w 0x184037880d116a 0x279c4b881dd058a 0x59c46989c11a62 0x253427d812b120a) (w 0x1422095c0350a66 0x1b9c73e41678ad2 0xf662b785de858b 0x3d2224fc359206d)))) (q (q (q (w 0xcc61844c38192 0x161c6ee81050a12 0x3992324c1810ade 0x1dcc66a47c382b6) (w 0x1b9633d86e49143 0x15f245bc0db0a59 0x42479c47508fe 0x37ba4d3cbf70886)) (q (w 0x28862a084b9092e 0x13a627484e11bdd 0x1d8a4f4c70513d1 0x15ac6f74a5f9642) (w 0x39406d889294eb 0x13748018af0958b 0x115c7954afb80f2 0x16d44d3852c9643))) (q (q (w 0x3cc27d8e5b14de 0x3fdc8028dee96cf 0x37ba5bdc65716ba 0x13a25d7c4df09ce) (w 0x2f062f085e70b42 0x15943d985731bdd 0x2eba3d9c1831782 0x2f062f085e70b42)) (q (w 0x15845e08b5d14e9 0x19741334bc19782 0x13a4159881e84cf 0x178426685610d92) (w 0x30746cc857f0bca 0x287447588e311d2 0x2d4c5aa4bf38a22 0x144450e88eb16a7)))))))) (q (q (q (q (q (q (q (w 0x3d725fbc6db0d12 0x13ac5fb865b149a 0x23ac45c818b17e6 0x295c526c511143a) (w 0x287456a88ea97e7 0x12f40504bf78a22 0x21840a7814d00a6 0xce45aa857f0b32)) (q (w 0x101415d82d113f6 0xe445a988830812 0x23ac5f98c1d17ee 0x62c5268511143a) (w 0x20451c81048143 0x53e2e3814d87be 0x186c378832f0821 0x199430585e90c32))) (q (q (w 0x9e45d842d18cb6 0x238438b842905a2 0x146c3dd87ed04ce 0x122c6eb8d990b2a) (w 0x30740a788b915aa 0x1c5c050877f11d2 0x23642888a1d11d6 0x2862e388e311ca)) (q (w 0x1a442e5855f0e65 0x16743fc83b10752 0x53e38b84730fbe 0x218430f8cbb11a9) (w 0x9e62bf859b0962 0x235430f84370485 0x53c2c988611976 0x171c47288d904f2)))) (q (q (q (w 0x2b5438b848b11ba 0x28445c8d990afe 0x53e4748c1d11c6 0x23740a7860711d5) (w 0x62c5e0414f8142 0x23740a782438efe 0x1abc6f7414f8142 0x90c46e42798ada)) (q (w 0x127446a42438142 0x23a413388eb18ba 0x22e40a788e10486 0x92c6ff414f91c6) (w 0x238a121c6611762 0x99e21b84491922 0x1792168c2e90579 0x257c201432f9d5a))) (q (q (w 0x5fc61f900a8823 0x146e2d68dee897b 0x36ea2afc5410ad6 0x15bc4ca459d89ca) (w 0x29f21b5c36b0b0e 0x10a42c3460782b6 0x2a6a348c53311be 0x1c1a399c8411856)) (q (w 0x2ec38347df8a96 0x14242858545178e 0x2ee2f7870f09f6 0x2ea0fdc70f03f5) (w 0x8fc17b4545801a 0x18c445687070d6e 0x39d422a854b13ee 0x11e438784fb0db2))))) (q (q (q (q (w 0x8fc5368892847f 0x17bc27d88830a8a 0x1154562852c847f 0x182a17bc70f1126) (w 0x422428384a10c6a 0x17bc27d823f1bde 0x113c31a84c4847f 0x8fe2f784fb047e)) (q (w 0x13ec05d90890a15 0x2ec6a884828177 0x220c21a9089158a 0x7ec586870f09f6) (w 0x26e205dc23f0c66 0x1f3c43041fb93ee 0x13160e186ea847f 0x37122a2cd551589))) (q (q (w 0x13646f746d98e26 0x1f3e24b85610dd7 0x3ee23f6c53311bd 0x1c3c739405d80ba) (w 0x22b63ba8e248ff3 0x142a4cacc2b130d 0x2b124fbc4fb08b2 0x13ec4fb85291382)) (q (w 0x27de510853311ba 0x1f3e4fb87cf11bd 0x26624fbc3af15a9 0xe743ab49fb934a) (w 0x293629988dc9443 0x238a536c2b50c0d 0x2b144f3841f19ae 0x207c44e8d6308ce)))) (q (q (q (w 0x163411f4b5389f6 0x1354534423f8afe 0x8fc3e78b5314d3 0x13ec3e7850896a7) (w 0x19146e988e89783 0x238c0408bc108da 0x148e1d78523178f 0x19144718cd31171)) (q (w 0x2fde6668d7e97e7 0x1832603cac513cd 0x1d22306c77b16ae 0x1d6a366c74b0d9a) (w 0x37ba608c58d0746 0x195a618c5b50b76 0x30f650e88df1576 0x30fe38581471741))) (q (q (w 0x31163b8870b2039 0x18b261fc771187d 0x11242f78635051e 0xa3e35986b70e1e) (w 0x2872316c06f08cd 0x3c2450e46b39d22 0xe744d48a208d6f 0x32435b88d51353)) (q (w 0x99c2bf8a1d0a52 0x1ade35988e1143a 0x1acc47082671439 0x1c4c4418b6684cf) (w 0x1adc3ad83a310c2 0xe743ad4c55943a 0x1ade35b8c5511aa 0x1adc60e8f511a45)))))) (q (q (q (q (q (w 0x315635d88d5143a 0x287435b8d571839 0x318662a857f0d76 0x32418b81d50f31) (w 0xe7462a857f18c2 0x3074224868911aa 0x1e6650e86bb0d6e 0x287435b8ea71839)) (q (w 0x28743cc80e70d76 0x207c3b787b28d6f 0x55c0ad88df1082 0x11aa3ccca1d02be) (w 0x22e431e822919de 0x1e641f682990562 0x1e41cd831703aa 0x2b1407288d510c2))) (q (q (w 0x112407380e1032e 0x32435b88ed143a 0xba41758eea8f67 0xa8c18b831303c6) (w 0xe6c3cc83ed055a 0x2b1446a8861003e 0x239446c80e701c2 0x32435b88ed143a)) (q (w 0x7ea0f1c7b311c6 0x78c50e84fb1cb6 0x37420f1c6b711da 0x13ec50e41fb80f2) (w 0x1e6672d8a1c8d6f 0x78c46b87cd1439 0x38461885288f67 0x2fec2a98b5298ab)))) (q (q (q (w 0x1d643498b7f0e2a 0x23640868c7d18be 0x237c35d86b311c2 0x287472f88410f66) (w 0x8fc62a8861075e 0x220c4d387b311be 0x37bc64088ed0952 0x2222086c6b7143a)) (q (w 0x43446a88898e26 0x43635b8a1d1bde 0x1acc08687232181 0x43650e8e5b0d76) (w 0x23542918c631171 0x3074294852d0e26 0x28746038ac511c6 0x1adc35d86b311c2))) (q (q (w 0x4343b888ed0b1a 0x1ecc46f81e311ae 0x1e421584668a47 0x148e50e8bc10a46) (w 0x1ace22190931431 0x23b2291ca1d0a46 0x235c086877104ce 0x396c62a410d83c6)) (q (w 0x4342918861143a 0x78e3858cb6821b 0x2872133ca191439 0x1e6413c45238d66) (w 0x237c0868abb187a 0x2f1c45c4279943a 0x1ade47186b399a6 0x78a133d09304cd))))) (q (q (q (q (w 0x148c11f47998d4a 0x99c3cc88ed04f2 0x8fe50e810d11d2 0x11d42918c551439) (w 0x2fcc6b2427984ce 0x14a42938ac50e1e 0x23b426d8523075e 0x43447482670f32)) (q (w 0x9e4430823f143a 0x23543898526847f 0x8fe2918a1d047e 0x9e613388891439) (w 0xebc2bf85230d6d 0x16e4476827911aa 0x99c11f85bb10c2 0x8646a1423f943a))) (q (q (w 0x220c11f870f0c72 0x23a413384db143a 0x16e40f1410d821a 0x13ec08641e38d4a) (w 0x19fc3ac410d943a 0x12b45d785dc8433 0x1db450e8ff70b52 0x99e3b68d72847f)) (q (w 0x1b46ec8a4d0299 0x17943e785e0829b 0x1c2c27d8a2e84f3 0xf7c51c8a4d01ca) (w 0x112c5e34523829a 0xbdc69088d5075e 0x2374009800b09f6 0x5cc430858d0a66)))) (q (q (q (w 0xf7c51c852311da 0x2dc742414d829a 0x1c2c5e240b78a7a 0x115622a8e3285ef) (w 0x1c4c17a80ed0649 0x14f63bd90268a47 0x30c443083af0d65 0x1c2c2bf842311da)) (q (w 0x238c296852908ce 0x1bc60380e51782 0x2c690844b11aa 0x24ec475467f89f6) (w 0x263447546b3821a 0x269c23346b7821a 0x384421587cf0ac2 0x2ffc4d347999106))) (q (q (w 0x220c3cc8ac50a52 0x1adc2c688df13d6 0x1ade1d786b309f6 0x235c22f814f11bd) (w 0x334c21d85290b1a 0x20403c88b9158a 0x1acc65988e30d6e 0x1e4562414f875e)) (q (w 0x10dc6998c548877 0x77447085eb0c3a 0x22e444988e31d2e 0x19fc040807913ce) (w 0x235421d84fb10c2 0x23845a4852c88bf 0x23b474b81dd0e16 0x53c45c889311c6))))))) (q (q (q (q (q (q (w 0x19fc040807913ce 0x235421d84fb08be 0x53c17a88c0829f 0x20403c89e71126) (w 0x53e21d84fb0cfe 0x9e221dc9951081 0x434475445f8eee 0x15140a781008cff)) (q (w 0x15165128840829f 0x35b2359c5692011 0x1dd467046b78e4e 0x303c1498a808f33) (w 0x177a149c7210eca 0x158453a41838306 0x22261ce82228f67 0x289621588031d4d))) (q (q (w 0x17a517c0e51d31 0x86a02fc06f089a 0xc823c5cbb10f16 0x2936386876b0dfe) (w 0x1eb21e1c0e10785 0x1cdc39d86e717ee 0xd7c1718c0b0186 0x2abc37489288f5b)) (q (w 0x129e4ba84a694eb 0x25fa012c0250841 0x2c9c481436786ce 0x31941f683410736) (w 0xbc4bf88d10562 0xe7c1ca879092eb 0x8f439688ae9577 0x204644888108e5b)))) (q (q (q (w 0x1842562c23d115d 0x1d2a219c1cb0866 0x71c55c4b498aee 0x2e525a9cfc51606) (w 0x2dcc54b4b7f81c6 0x208a54bc2ed1592 0xf0420048239766 0x20ac0ad886c96e7)) (q (w 0x1c442298e44972b 0x14e453d445383fa 0x1d5c13a86bf096a 0x1cac64e83e70eb2) (w 0x26f438b8d8b0926 0x4540604bb386a6 0x108c20b8be709fe 0x15ac5f341158856))) (q (q (w 0x14cc4624bc18ac2 0x2f1e2878bc1178b 0x20fc07e8aef1ec5 0x4525f9c85f1452) (w 0x2f1c215841705ea 0x426c54d411590be 0x2fcc72e8359103a 0x230c01788d110be)) (q (w 0x17a5e3c8cf1d4e 0x217c7ef8bc70136 0x22e41a98cec80bf 0x10a44638f870cba) (w 0x231a04dc8cf083e 0x11ac26686350522 0x233c84d809b08ce 0x26c4848bc48137))))) (q (q (q (q (w 0x2c226806b00de 0x3a9c461802f11a2 0x3a9c461805f022a 0x17e1ef819310be) (w 0x8b404dc2f31459 0x27b40408dbf063e 0xabc09842918c7a 0x18265f4860893db)) (q (w 0xc8a5ffc533111d 0x13fc17a80c10276 0x105c2408bfe8277 0x301e72188110832) (w 0x4ec1c88ee710c1 0xbd407f832302a6 0x24dc603413b916a 0x4ee10387110276))) (q (q (w 0xd641a9854510c1 0x24de0ba82e48a8b 0x151457780791125 0x11aa2a2c3531856) (w 0x106420b88110c72 0x303e272846e980f 0xabc54d4c318846 0x4ec54dc84b1052)) (q (w 0x4c57785451cba 0x37c3048ea7026e 0x15161ef81930e22 0x64c06f81370275) (w 0x5a454d413b87be 0xd4c03c8e5d01fa 0x3c0c54d4aef91ba 0x2bbc409806f00d6)))) (q (q (q (w 0x3a9c09d88dd06a6 0x64c38880df0c12 0xa42035c54507be 0x3b64684413b83e6) (w 0x2f1c70f811f0e02 0x7f408a8bf308fe 0x1ac09d805f1186 0x4dc39587111d4e)) (q (w 0x17e1ef819301be 0x29e2035c6e914e1 0x26f439a8fd50926 0x1c5c39b85390e2e) (w 0x45656a898d096a 0x6840cf8ce51145 0x20120d0c23d115e 0x26440d088970a66))) (q (q (w 0xf9c12787348343 0x9fc5aa41fd86ae 0x2e34562423d931a 0x24e3b88092849f) (w 0x292a148c77520b5 0x1d7456245398ada 0x18260738b0e8a8b 0x42ea256c5a30959)) (q (w 0x1dfc52b475d8ad6 0x77e0c581de900b 0x2ac2354c7270d51 0x18fc2ce48af8a02) (w 0x140e28188b68b3b 0x40fa45bc3bd16a5 0x3a847ce4a4b82e6 0x5de386817694af)))))) (q (q (q (q (q (w 0x27ea337c64b0cdd 0x193468a49fb8b72 0x2a6e5e78f5894f3 0x371a558c77b1fb9) (w 0x1dfc2284aef802a 0x2a5e5e78a9688a3 0x2621b5c18506d5 0x62c7004099997a)) (q (w 0x7b25a9c77f161f 0x25542ef41ed8c96 0x1c9c86b4b8d8b8e 0x64c51b4bc78ee6) (w 0x2f544504bcf8342 0x2fce26f84ca9143 0x3d7410d83610fed 0x2e7611a8b9c987b))) (q (q (w 0x2052527c773149d 0x1e5620c841b0f2a 0x31564a7811b12a1 0x163c10d80ef0b95) (w 0x412077c7170b2a 0x3f141904c6182e6 0x324638b8af69913 0x223a64eccc30415)) (q (w 0xc4a656c0db01ca 0xcfa196c32d0656 0x137c3c0433f8ef2 0x250a65bc2210bbe) (w 0x32ee72f8cb9805e 0x3d941cb80ef1b31 0x330e01788d081df 0x38523afc5a50ebd)))) (q (q (q (w 0x15bc7414cc98ade 0x33760d682bc999f 0x38424f0c6ff13c1 0x15942a84ce18ade) (w 0x35544a5410f821e 0x70c11745518a66 0x30ec33a81a099eb 0x30ee16987751832)) (q (w 0x1212358cd7d0d61 0x3643a8448580f2 0x30a64818c2919f3 0x21e44c38e6d1629) (w 0x24646148de9153e 0x30a642b8f771c82 0x256267fc34107d1 0x18e422b4d018a66))) (q (q (w 0x2a7e6d88a9e9a17 0x201a67cccf91205 0x343645a8b631bba 0x3446545871d1405) (w 0x11a266ac77519a9 0x11a62f790770852 0x345607280db100d 0xc245648c291b1d)) (q (w 0x1c1428788b30c92 0x256450c894b0a12 0xa1614282d89a5b 0x1b8437186030d0d) (w 0x269486c850b050a 0x16b4352883b0ece 0xfb2142c4df0ee6 0xa144bf86038562))))) (q (q (q (q (w 0x27f46a4830f0736 0x4dc48c88d11d76 0x25d45db8b9a850b 0x33e40718b070612) (w 0x391c54b82ed1296 0x55c14289030e1a 0x35242d688571166 0x22c448c8ebb13fa)) (q (w 0xa164ac8d2d0ade 0x5d47888a9f01fd 0x2cc419748b192b2 0x16b4142818b0eee) (w 0x3aec4fe8d491166 0xa16458887912b2 0x246441a83a30f85 0x260c686818b0312))) (q (q (w 0x21e44ac88d1050a 0x305448c42859162 0x1c2c7c58998865f 0x2e7419d832f1306) (w 0x554459818b0bb6 0x169c42b8581106a 0x2bf41a08c291296 0x13ec2d381291c16)) (q (w 0xa14614894b161a 0x34b42b788b110f2 0x256475d89fd1a92 0x390445a848482ab) (w 0x154468a42858202 0x5541428a1f02aa 0xa160968c3282ab 0xcbe5b580311609)))) (q (q (q (w 0x26aa19dc15307dd 0xe6c3e14485875e 0x1606223846c8aa3 0x197418481a31bfd) (w 0x22ce0f98c089163 0x224a4bac4eb149d 0x26ae03c806f1d4a 0xabc399856f0fd9)) (q (w 0x30dc17a865511ae 0x237408688eb11aa 0x224c45c889d029e 0x26ac040807900de) (w 0x754726879e943f 0x18463b820f11c6 0x1fb42af8b52953f 0x53c46e82af11ae))) (q (q (w 0x13fc4d58a1f153e 0x1bc44e88b91126 0x14fa3f6c08100f2 0x1ce43338b41163a) (w 0x1c5c7ae8b55047a 0x329425485ad11da 0x154c3d9857f135a 0x280413c8a731082)) (q (w 0x53c46e818b19ee 0x23ac46c88e50efe 0x14fe31c88e3021a 0x1ce633482510435) (w 0x14cc44ec14f11b9 0x30bc65382789357 0x2bfc45c4a1f8ee6 0x30ac2118ddf153f))))))))) (q (q (q (q (q (q (q (q (w 0x16b450e8def11d6 0x6040a985a90b46 0x237c0c4881f1472 0x1fb63f6893895ff) (w 0x237c46b8a3908bd 0x1b2413f83e688bf 0xa8c3f5873309ae 0x1c6433189b10f6e)) (q (w 0x236447287370e76 0x154c3d984a90547 0x9e43b988e9023e 0x1dcc4e8473391be) (w 0x207c15a88948fd7 0x9e42ee815309da 0x225615a813089db 0x26c644a9021103d))) (q (q (w 0x2aba58ec3470769 0x26ac46f4b6b8e2e 0x1c643e882c4976f 0x313c57b873b035a) (w 0x12c2fd42c58cba 0xf9c373871904fe 0xdb425783b516ca 0x197467e8b990562)) (q (w 0x28cc28d85de8097 0x154c3fb85370302 0x2e6425784cd058a 0xdb467e89ab11be) (w 0x12c61583590562 0x19fc47288d90cba 0x21840b785e68097 0x3e8446f898d0746)))) (q (q (q (w 0x13345cc8a0b0aaa 0x324467e8fd90aa6 0x2c745538f3f1082 0x23b43c0871716d6) (w 0x1aec46c88e50096 0x19fc1ef865d0e56 0x11346ad404b8562 0x2a9c42983628a37)) (q (w 0x33244204537993e 0x237c46c88e5154e 0xacc40f867f0afe 0x23b42a98f5c8aab) (w 0x237c51c845f0bbe 0x2c742e482c4963b 0x197446c88e50afe 0x19fc0258b99099a))) (q (q (w 0xb165cc82c48b93 0x69c58ec41f1be9 0x214c42083630b0e 0x23b464f8aa71fb2) (w 0x28e416285531326 0x13342e489ab11be 0x23941b686cb095e 0x12c46b865d11b2)) (q (w 0x33418a42c58cfe 0xd045b988cd11aa 0x6b410488ed0e36 0x3d7457b89150e76) (w 0x197446c88e5189e 0xacc40f81870532 0x235c0a788dd058a 0x13a2066c67f0096))))) (q (q (q (q (w 0x61c4c989d70b46 0x23b42aa85368413 0x154c4d588df0412 0xaa440f8187019a) (w 0x235c16282b3053e 0x19fc46c88e50096 0x143a066c8e10097 0x2e8c23142098862)) (q (w 0x85e1678216858b 0x109a167c4c11555 0x1a94555442780f6 0x1fc7c1443188ea) (w 0x13a61ce8ece895f 0x218229bc1bb1dbd 0x23ac4768be300be 0x30dc07f4555821a))) (q (q (w 0x155446b8a391ee2 0x155646f814f11ba 0x15522e4c5531379 0x220c09d45559356) (w 0x2af429b8c368277 0x1554441813b0c7a 0x10ac01d413b83e6 0x287c57f87668a6f)) (q (w 0x1a7c4d588df0ee6 0x4ec45c804b11d2 0x2fd46f748538aaa 0x233634f8bc70ee6) (w 0x2a661238aad1531 0x143c30584a11509 0x2eda556ca1d0852 0x18d47108aad119a)))) (q (q (q (w 0x214c47085ef0aaa 0x113c3d94853829e 0x1dcc5d78e730bba 0x26ac46f8bc70b52) (w 0x2ec470804b11d2 0x20ec40f40bb9172 0x4d2466c7730f86 0x30ac0a9856f010e)) (q (w 0xf9c1f6881f0682 0x37ba043c2b10f86 0x2f1c46685ad13fa 0x2874475808711d2) (w 0x218445c80bb176e 0xf045e783d311ae 0x155409d88530722 0x5bc13c40878e22))) (q (q (w 0x30ac2e484ec8177 0x53c50e88eb0176 0x4ec2bf8b188277 0x23a4475871711c6) (w 0x1d3c0a78a1d0f02 0x2f8c430413b87be 0x23744d588df0276 0x4ee0a78a1d11d6)) (q (w 0xf642ef855315c1 0x21844c6857f02ea 0x237450e88eb17c6 0x71442043d3829e) (w 0x237a276c9ab11be 0x177a2aac9ab13d6 0x5d42aa89ad09d6 0x13b41ac89bd0aa6)))))) (q (q (q (q (q (w 0x26ac46f8be310c2 0x23ac46e80870276 0x2a7a09dc14f143a 0x1ecc6158b430c8a) (w 0x1fac0a98181103e 0x1dcc50f883b0fda 0x30ac15144ed91d6 0x154c3d9856f0952)) (q (w 0x22e22aac5c70547 0x30dc470804b1c82 0x1f0e4748e111be6 0x2edc2e388e90546) (w 0xa8e0a78a1d11d6 0xa8c50f8aff09d9 0x4ec476814f143a 0x30b209dcbb70b8e))) (q (q (w 0x13fc44188b9114e 0x16c414a42a38276 0x23b40a9815710c2 0x210461580ef07de) (w 0x12c15888e10d22 0x237437e88e311b2 0x4ec27d8a1d11d6 0x3842077c08711d2)) (q (w 0x3bc1518c370aaa 0x4ec27d8a1d11d6 0x1f3c23340ef91d2 0x207a2aace110856) (w 0x3a64420818913da 0x155461b88931486 0x10dc5c181fb1172 0x287447584ff1106)))) (q (q (q (w 0x1a4609d80ef09f6 0xe4450f83d311d9 0x75440f83290312 0x23844208bbf13da) (w 0x220c0fd89391486 0x2ebc27f87050dee 0xa8c34884fd01de 0x2874475808711c6)) (q (w 0x7ea151c13b09f6 0x23b2348c4ff1106 0x30ac6d089bd09da 0x384467085550aa6) (w 0xa8c61b80e30d22 0x2874475808701de 0x3be5db813b09f6 0x33d209dcf3d0db1))) (q (q (w 0x62c50f407b80f6 0x26ac46f80ef11ae 0x14fc31f88e08547 0x21c15188ed0142) (w 0x26ac46f80ef11ae 0x138c4c940a1913a 0x9e42d68def0f66 0x30dc41242a38eee)) (q (w 0x1f0a276ca391ee2 0x13b446b453f8142 0x13b64d588df01de 0x3f14151878b11d9) (w 0x129c32d86810316 0x220c45c804b11c2 0x235c24e88eb11c6 0x21c05088e901de))))) (q (q (q (q (w 0x37bc21184e30e02 0x237c3d9853f09fa 0x3662253c4ed1356 0xa8c2ef88ed0afe) (w 0x1274475808711c6 0x28447480ef11ae 0x237c25384d908fe 0x8c0db453f9356)) (q (w 0x32a413b820f0416 0x32943db8a0b0f52 0x3d74420848b0cca 0x1c5c60e8dd71eca) (w 0x14fc47685530ade 0x22e4025818b0546 0x129c23f84a909da 0x284474814f11ba))) (q (q (w 0x26ac46f849d11d6 0x21c47188d911ca 0x1e42025c0ef11ae 0x18d423440878732) (w 0x3be3ba85048143 0x6de169863b19a9 0x8fa107ca1f176d 0x10ec4758a1d03c6)) (q (w 0x83c0ba818110c2 0x8fe5db804b11aa 0x2edc50e877916f5 0x2edc27583d28547) (w 0x23b402588d5073a 0xc5a11fc8d7047e 0xe740ee8cc11a6a 0x23745a589ac87a7)))) (q (q (q (w 0x12c46a814f14e6 0xa8c475877f04f2 0xf7c51c820f11da 0x83e5db85c7047e) (w 0x3aca11fcca7176d 0x143c24a86eb0f9e 0x60a151c7cf176e 0x157c4c941838ade)) (q (w 0x2edc3bb818d04f2 0x23542c3843a84f3 0x28744758bb70096 0x16c411f88610846) (w 0x2edc151827911ae 0x21840bc8732847f 0x2104615843b1362 0x9e446b823f0306))) (q (q (w 0x2edc2e3804b11aa 0x83c4748a1d11d6 0x5bc1ec423f8546 0x56c61142798b62) (w 0x16c4758443b8736 0x21042b7843b10c2 0x2edc02588d5112a 0x83c4748a1d11d6)) (q (w 0x8fe11f881f0546 0x8fc46b82a32035 0x16b422f42a3976e 0x171c11f82a30f66) (w 0x1ada11fc8ed176e 0x53c11f42a388fe 0x22e405080cc847f 0x2edc27184231b1a))))))) (q (q (q (q (q (q (w 0x19fc395820f11d2 0x2d2c4308bb71fa2 0x53c46e804b11aa 0x282066c23f0cfe) (w 0x19fc107872b029a 0x224c70480a0829b 0x5ec395814d1d2e 0x12c46a8b4b10c2)) (q (w 0x2edc11f867f041e 0x32d20a6c14f11ba 0x33a41b1832d0192 0x154c2ef84cd0d96) (w 0x327c32e8af7154e 0x5ec066814d11c2 0x23644728b4b10c2 0x19fc38b804b11aa))) (q (q (w 0x23a411f869311ae 0x2edc0a788dd041e 0x16543328c3c819b 0x53c46e8dfd1bae) (w 0xe9c1d68b55029b 0x23940668ad50916 0x171c02588d511b2 0x1c5c10788e9176e)) (q (w 0x532066c23f0cfe 0x2edc2e388d911ca 0xeb41d387170916 0x30744748b5515aa) (w 0x12c46a823f041e 0x33633f80cd029b 0x2d2c61580bb10c1 0x53c2bf88dd0f12)))) (q (q (q (w 0xf7c1ce8781131a 0x235433f872b019a 0x8fc3a78bb70096 0x30aa05dc20f11d2) (w 0xf7c3c48781199e 0x2354395874f176e 0x83c474823f0096 0x83e22c850e819b)) (q (w 0x11143d9832d8bbe 0x235c0bd8bb70176 0x23745f88861019a 0x8fc4c6857f176e) (w 0xd8e07080fc819b 0x32d2066c14f0199 0x11143d98e111fde 0x235c43080bb176e))) (q (q (w 0x2354066839d075e 0x12e33f823f0096 0x12c086814d11d5 0x2ee62d8bca8097) (w 0x2ea066c37909a2 0x1dec5d640bb86f2 0x225c0668213112e 0x4360c58212819b)) (q (w 0x11ec530414d93fe 0x225c0a68b03021a 0x4343bf8212821b 0x2e7c3048326821b) (w 0x126425b8d1c829b 0x31d432189e508d6 0x75c64e414f8852 0x10ee2d68b58847f))))) (q (q (q (q (w 0x12a22fcab10e8d 0xd7c60541918322 0x184c638859c88d3 0x17bc319840c892b) (w 0x2d82253c7090d3e 0x275a268c40912be 0x14162b084ed8b46 0x186229fcb030095)) (q (w 0x15dc68e44b18962 0x24c4bc85558a82 0x13ac31c88a08abf 0x1a062758fb08cff) (w 0x158e2b185711a39 0x2ad22b8c3790095 0x16b468e448f891e 0x1ac3ab46918b46))) (q (q (w 0x2a5a035c39d03ba 0x3747f146b78dee 0x15a457946eb826e 0x2143758e5c8e67) (w 0x1bae32e892a810b 0x1152104c56b0411 0x3e46d8445581ca 0xb4617582d08f13)) (q (w 0x142428784fd20dd 0x3a6c06b88108f17 0x1ede6ee88108f67 0x1f0e2078d951aa5) (w 0x46a151c5b30545 0x169408747cf883e 0x78455f8280821f 0x7861d6827d0d2e)))) (q (q (q (w 0x1c9c2d981111421 0x233c85c896284fb 0x384140c8251d22 0x267443b43ad82e6) (w 0x25fc2998949075a 0x233c2a98ae4875b 0x3a447048e1112c6 0x1fb606d80e51022)) (q (w 0x258c467855b15c9 0x28cc748882510aa 0x26e429685b3134e 0x1c2c4bf8ac50fda) (w 0x3904467481f89f6 0x3a444b18ae5104b 0x89412e84a29083 0xc540d181d50076))) (q (q (w 0x233a12ec2e31e8a 0x10ac708825d15ca 0x394748881112c6 0x210406480f901b6) (w 0x61c0bf88550ab6 0x252212ec97f103e 0x260412e84a38a66 0x4384287425d875a)) (q (w 0x354a1d6c5530e62 0x21dc10c87330952 0x24cc4b9899d1a82 0x14cc47889488e63) (w 0x153465984a2903f 0x207c7808d530266 0x1cbc33387311302 0x203c4b683ad189e)))))) (q (q (q (q (q (w 0x8fc3de87bf08ee 0xd0417189730356 0x233c519835d0696 0xd7c42a817f15fa) (w 0x128a12ec97f04ba 0x9744b143ad9d22 0x18b4408425d875a 0x40321d6c1970892)) (q (w 0xb8c4d9831504ee 0x3f403788108a9b 0x3554408462da092 0x2092397c0e501b6) (w 0x2c344b1841f0236 0x1cbc753896d1d22 0x6f2398c02f1292 0x97240fc70b0b66))) (q (q (w 0xa8c6a9425d8e62 0x77c3858da509c6 0x158419641df92ae 0xa02151c18b0b42) (w 0x21da140c35f0fda 0x162c2bf85ab131e 0xa8c4d3828110aa 0x110c4bf81df1302)) (q (w 0x62c56287cd0892 0xb946a941df92ae 0x161c5198c7f08b2 0x83c17242818ade) (w 0x29ac63f420f8ac2 0x354a172c18b0547 0x83c172832d93fa 0x21dc140885506be)))) (q (q (q (w 0x62c4c087171696 0x275a107c02f12fe 0x281c20787c30ac2 0x77c4a4820f1b4a) (w 0x3c7a0efc9570316 0x1cbc5c8420f958a 0x83c43b8b4b1292 0x26040c58e9d12fe)) (q (w 0x25fa107c56109da 0x252401782819696 0x83c2d285a110ee 0x83e2b084ed1302) (w 0x255c6d28a070f85 0x21dc2b6828085cb 0x1da46cb82211292 0xa061af87368443))) (q (q (w 0x31fc2a9856f10aa 0x14ba207c97f0316 0x21dc5a589490e5e 0x1df44bf8717081e) (w 0x2604196818b0442 0x62c0ef820f05ca 0x20420efc25d12ae 0x83e5b18d91145e)) (q (w 0x2d8c7bb88b50f6d 0x8860ef804b0316 0x255a12ec44708c9 0xcb611082e58946) (w 0x103e1968173041d 0xcb222cce0b1619 0x3ddc02545a5841e 0x315c186473183be))))) (q (q (q (q (w 0xde61bc8cab13aa 0x1cbc3b4c81f1a11 0x25b23dbc3070e0a 0x1d8c23986ad1a5e) (w 0x199c38a87190f7e 0x1cec39b826f0cd2 0xd041fe8b0307e6 0x25fc2ad8ca50f6e)) (q (w 0x24cc4b98ac506f2 0x258c0bf885512ae 0x25b23dbc04b0e16 0xc4c0ee80c91d4e) (w 0xebc2c68acd0622 0x233c74887b71302 0x103c43b85a50e62 0x77c1108957065a))) (q (q (w 0xc9c1f9830683bf 0x12c17680e70e26 0x255c0ef89010946 0x252407388408443) (w 0x25fc1af855b0a66 0x348417a8810865b 0x13ec7538e431182 0xbc4a4840f81ce)) (q (w 0x24040bf8855065a 0x886110895703be 0x3e147218d211021 0x20417280e709f6) (w 0x8860ef89010442 0xb92196c53312ad 0x8840ef89011b6a 0xb9658183068443)))) (q (q (q (w 0x25fa2d2c71316cd 0x3644084731805e 0x62c2ec80ff1ee2 0x77e0ef89010442) (w 0x1ec21381950d0d 0x127416986451bf6 0x118a03dc4eb0efe 0x6565eb838f066e)) (q (w 0x42110c411203d 0x10462d385a10412 0x652213c4a10d0d 0x1b8431c82c505da) (w 0x1dfc24e83fb1bf6 0x11246b247b789d6 0x29542fe47c38c72 0x169c26545fd8d72))) (q (q (w 0x15842ee47ed8886 0x19ec3f680110b42 0xef404e85fd0dc2 0x6341fb8fc50782) (w 0x1c4c0058b370442 0x1f0c007877f0b12 0x1b8204ec07b09d6 0xef41f882690bfa)) (q (w 0x1c4c275877f1f8a 0xb0c1fd897c831b 0x1edc11a85fc87e3 0x102438984eb0dc2) (w 0x10444e845fd8efe 0x12743bf8269084e 0x6341f885fc8823 0xfc655187130efe)))))))) (q (q (q (q (q (q (w 0x2cd43b386ff0589 0x17f638983c10b52 0x9a42088b9f0329 0x1c4c24e822107e2) (w 0x1f0c2fe800f1546 0x6563bf807b09d6 0x17f40ca818d0139 0x1f0c03d800f0efe)) (q (w 0xd7c10d407b89d6 0x63616686e4813b 0x65600885611c21 0x37e21f8c4450901) (w 0x36845a943f787ee 0x10ac0ca83f10016 0x824275842b1c32 0x134203dc1df00f6))) (q (q (w 0x19fc20b86810316 0x383424380170036 0x1dfc38683c10d52 0x13c026831e832b) (w 0x1cdc1a08404809b 0x82638b898d0722 0x15fc1048cf901fd 0x62c50085e50aa6)) (q (w 0x1dfc24e830f012e 0x25e0ca880509d6 0x2b520cac2350d0d 0x182407f42098d12) (w 0x1ec04b81de87e3 0x2cac05789a6812f 0x5a208c71301da 0x1c4c07a88af0a5e)))) (q (q (q (w 0xc3c208879481eb 0x16844e840f581ea 0x13ec39f848707ae 0x1dfc04b871301ea) (w 0x27ca03dc07b03be 0x19ec86840978c72 0xedc7e283bd1796 0x62c50340f588ea)) (q (w 0x1ee0ef877f00f6 0xc0212dc25b02ed 0xec4505425384a6 0x2dc420d43018752) (w 0xb921d4c5091d4a 0x1c4c0738a5d174a 0x3dac7c342e585da 0x14cc0868e431536))) (q (q (w 0x77c02582e50e9e 0x8bc0df8c248823 0xb4c32285450102 0x12761ed86e08903) (w 0x295c4e0842709fa 0xc645d18813029a 0x36407182ed063a 0x3db444b83211606)) (q (w 0xfec40983f3173e 0x2c9c1ba83fd0a66 0x36407182e505da 0x14cc5b18812829b) (w 0x12040a680d901c6 0x12c0ef82e50822 0xb967218f86829b 0xb9445b8f6b064d))))) (q (q (q (q (w 0x1272172cf771136 0x2c0c27e84271746 0x2d8c56483fd07f6 0xc1c52b8f6d1382) (w 0x364240888f173e 0x226c17682e501c6 0x12c03d81df029a 0x283c5ea8df6829b)) (q (w 0x152c68442e58806 0x361418ccb9b0dfa 0x1645bc82e506ee 0x1c341e08da5197e) (w 0xc76176889b12b6 0xbb43ba8319197d 0x7ac1ba8fc506ee 0x4ac0ce8b0303ee))) (q (q (w 0x2de40954319863a 0xc6618e82ed0632 0x1ec18c80351571 0x267c172431d83be) (w 0xf043ba805916f2 0x53418c831d0e1a 0x12c176807b03be 0x1b9431c80f480b3)) (q (w 0x16207ac3c109ca 0x74202cc04b19a2 0x61c044414d9776 0x3d40a6826d1382) (w 0x1bf41db8bcb1f8a 0x1d1c1de860d17d6 0x3f1433c874d0af6 0x136c87540898ef6)))) (q (q (q (w 0xbe404440f58b86 0x22ca044c1df00b2 0x22432281990102 0x1dec7e28bcb0cf2) (w 0x2261de83b703be 0x5360178a5d112d 0xef40a68b570111 0x666017893e8113)) (q (w 0x38bc00980d907ed 0x1bcc09c853d0a8e 0x2fac20182211796 0x77c3bd8089141e) (w 0x30942a38e108027 0x209c09c811701f2 0x100c1668bcb2056 0x1dec1df8beb02fe))) (q (q (w 0x2f2c20140f98c72 0x22400980f90e4a 0x27a009c1df0ef6 0xca409e805309de) (w 0x372438182970dc6 0x1c4468c86a303f2 0xb0c201409f8c72 0x2240ef877b0026)) (q (w 0x1dec04f8bea8027 0x3c2c6ff409f8586 0x3e665c802f1282 0xbd44d38e430905) (w 0x17c433b873d0e0e 0x45e38980e70a5a 0x3d419185411e61 0x39c577811701eb)))))) (q (q (q (q (q (w 0x3e4389813b1e7a 0xb0c3bd8bb917d6 0x3d204fcb57013e 0x1dec5dc813b01ce) (w 0x347207ac7130586 0x13942308533218e 0x66436e86e109b6 0x4e60178940822f)) (q (w 0x25344618c470ea9 0x45c3448139005e 0x2ee407a81990b0a 0x1dec03d809f0cb6) (w 0x2d5c16183410112 0x27e02c81df0026 0x1b7437a87030589 0x18fc3388de51dee))) (q (q (w 0x1dec02c82f9013e 0x2d5c161837d0112 0x2982044c1df0026 0x4c5ab808903d6) (w 0xeca009c14d03be 0x3492044c7b50f8e 0x16dc34e409f98fe 0x45e3748d8a81eb)) (q (w 0x2242054c16f0151 0x27ea09ece111d4a 0x218a0a6c6ab089e 0xd5c3df41d181c2) (w 0x45e08b82fc83f3 0x9b64278e071089 0x2dd214bc3d116e9 0x1cc44842c5877a)))) (q (q (q (w 0x3fc0828ddd01b2 0x37d4247842085cb 0xc7632e8a8c8633 0x4208ec11d025d) (w 0x1b7a097c5730aca 0x113c3154195832a 0x387c5e643278d42 0xece4e08e110e02)) (q (w 0xc2a1dbc2690d0d 0x1a420d42f185e2 0x3f82034c0fd20ba 0xd4c605430b8cba) (w 0xe741cc80a4877f 0xc4c168831687ef 0x35e2168c30f017a 0xb8c2de43fd8d56))) (q (q (w 0x8fc64380708823 0x6ac171830f017a 0x109e22c804a80e3 0x2b0a22cc0e11941) (w 0x59a165c2cb1b6e 0x111482a416789fa 0x33b41a1831c8903 0x2e045d443438cba)) (q (w 0x14f61ce8602893b 0x10622a2c57b1095 0x35d2097c12f1fe6 0x152e27184d918a2) (w 0x23422b2c01121a5 0x212a2dec8bd1dfe 0x2cfa2e1c90b06b2 0x15922fec01b002e))))) (q (q (q (q (w 0x15dc2fe4565802e 0x53483986038ace 0x156c425414d958a 0x24ac24486ca8c1b) (w 0x19e61cd8ee68ce3 0x127c4de812305f9 0x2fea24fc35905c6 0x15bc752467f9906)) (q (w 0x17f462885808d03 0x1a760ee8b888b03 0x3fe2043c393010d 0x16845f346a38856) (w 0x1aa62b385088b43 0x12a372d06d0e91 0x43545f3437786ee 0x217c620875f14e6))) (q (q (w 0x11e4833470787be 0xcf619e804a8e4b 0x2a02392c5670e49 0x1c2c2dc89990982) (w 0x16cc8448e768e7b 0xa4c5fc8507111a 0x1cf483686e5136e 0xbc461870b09f6)) (q (w 0xa4e43f87710e42 0x171c2d984fb1a11 0x1fca372c8d3023e 0x14ac73a80db0856) (w 0x1b94586870b09f6 0x3422149c8d30526 0x230a372c6fd0e4e 0xa4e149874d8a66)))) (q (q (w 0x38423dbc0e11969 0x13ec64087c7979a 0x26e406d87f3100b 0x20960bf84fb1e72) (w 0x16e42d98a3317cd 0x234c149883f104a 0x38446cf42938e9a 0x12a412c8bb02fe)) (q (w 0x1bf42854307860e 0x179c2d68bc0904f 0xa4c46287770bca 0x2f0427645e791a6) (w 0x234c27184d917ce 0x62c2f38293118a 0x149c293118a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17614035657403322253988199937570127876),(2,5132068668962635871980456785469597),(3,9408924951217222000800),(4,1805979735667294212),(8,119860593524869),(9,1144053406526529648),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,22542538678277),(18,178125984538633),(21,342311506240749574),(23,2072663),(26,17047003262),(37,1474612),(38,104465886683271),(43,67627347927078),(44,106115153920052),(46,4543769844176608436860580692820103),(47,1040432129907859521),(51,79792683055667943508590596),(52,7785255670216062550161),(53,4685968447310448222249),(56,32040260853933970167242781),(58,572025879736737840),(61,123708011634800),(66,8412431456273702166628),(67,14352044306644888641580),(68,262462633466165444101101944862),(72,44863027004546143139845368848773611526),(73,1148557007093506231),(74,4422080338314117699579800034803847),(75,132506654629974),(76,314470925859556380640910016543),(77,860288146155643045),(78,572025879400980509),(79,557139516642199178836859674678),(80,76171182113334439884259496),(81,4685981958111276490793),(82,311994441502579288907440308268),(83,572024229395554366),(84,5111724359635903807229822604910732),(86,126113435359428612),(87,1108009218089869462),(88,2555846072693502838372161886076950),(91,262472003489930288054682533909),(93,9335137974922249642146),(94,1491011),(95,571987392802840598),(99,1062975421308903557),(102,9335137986467927072854),(105,144296673280162957671179105701973771796520),(116,1139542662422372509),(119,9408924951217691762848),(120,999917328669073543),(122,77077101530108795473338518),(124,76473044619837575753728053),(134,8892294519963281334358),(135,9224385467181551575197),(136,9224371956933029240979),(137,12953297046),(138,2576175538527417607266719249186876),(139,4612172442925298786324),(141,463926291520200745),(142,547226323740569427308912459916),(144,127008023134391),(146,418865005472260125),(148,122060220784775),(149,139654150996065),(151,68010231742054406217244806),(152,562985690770677777),(156,139103523487844),(157,122060220645559),(158,14765047921),(161,67),(163,9408979014204631015586),(165,549710363109187388973622886534),(166,77380661434356521676497089),(167,69219342083161214822711382),(170,16912916604),(179,1794205),(181,311994743918519647700338982956),(187,77077913376038257987870882),(193,1013431975908974737),(198,9445818460806594437293),(200,9408924951215812640820),(201,1573027),(202,5111763979158803083382923770331311),(203,15503909011),(204,139103255052384),(207,1335399),(208,140200686117036),(216,9076847541189870796937),(217,10773132750418941878276),(218,10773348923201055662084),(219,9408924972109620846761),(222,1108007568822427798),(226,15101214877),(230,810742502202318980),(231,1026915284316102788),(232,968373985576665118),(233,1026919682631049348),(236,8412201745201760739369),(239,16107708528),(240,572013781216280623),(241,1148557009375387855),(242,262460819745340580137078677510),(243,7181353014),(244,727939572700668332718904606729),(246,864790092891242603),(247,7181492262),(252,123617277219031559224901678),(253,116009349562505),(254,563017027993190445),(255,819750800968704134),(256,1035927981531660455),(257,1035923583082487942),(258,1035927981531652230),(260,131400163369022),(263,16107888800),(265,123158255804585),(266,563012082607030308),(267,1085469776657268881),(268,110621398517234025747955790),(269,69827377856572),(270,4169401045559898611741),(271,4685936913316963606569),(272,42540285934636425535326250379173494946),(273,436884902143926289),(280,76775681921134051743604901),(281,307041168638452088749129302044),(285,1148557008301383839),(286,69827377741871),(287,247725470450524196),(288,12027772588649064611918),(289,572019281996062765),(290,563017030409134125),(291,102266259734690),(295,127558852305022),(296,55531914371117),(297,490925348289355796),(298,17614238560735380151424580822902341649),(301,633902378027486214515319914656),(302,1044949476652384391),(307,140204713058509),(310,564558692109422070631152033820),(312,3579082725451138072607),(316,1148541613997547677),(318,631415919036265032420110344324),(320,563017029805056029),(322,6973598931523067756676),(327,9372026984762030350542),(328,1148550410023739551),(329,106114147401768),(330,631424986754742959874925396127),(331,1148544910854865071),(337,68009715026032766774886460),(348,277330607695589446404865884176),(350,2150098843603716459575852614696964),(352,69826370822199),(354,1040437629077045423),(357,77380661164108103810285713),(359,5192920853160968408155732638793927),(360,32038821863774984626946052),(365,36874525164759746403885085),(366,118479379190005248588890142),(367,91813382119477),(370,100616052547697),(371,8302025738897511932049),(376,103366241058963),(379,77077913330993465621053602),(384,2576128490155799620174094440693791),(387,12617924660),(389,563012082607030340),(396,97927603624304674263564292),(397,103907406004260),(398,563012082606768164),(399,104465886920854),(403,8892375605649576943782),(406,131956428636247),(407,12147826821),(408,441397847418920998),(413,88515048603696),(414,12617777204),(415,1139543212715417788),(417,68727060865084),(433,118208238706824),(434,1139543211977179296),(435,9297771570876174336096),(437,68009198580256246999523472),(438,563012083211083824),(441,9445881489759759892639),(443,106115556941876),(444,9408979020254293794997),(448,563005482785480745),(451,77078356138405333248000157),(453,56631426015279),(454,122060220711091),(468,120957353345158),(470,8855477605105967595652),(473,1108018014987722885),(474,68726724984891),(475,1135037413527748797),(476,9334921801041160978591),(479,562985691240636436),(481,118210453299336),(484,860288145685758111),(486,77380661380295180246335647),(489,67103315660577396190797865),(490,495452590638030895),(491,123709890871459),(492,1013431975908999325),(493,132505782591621),(498,127557309071495),(501,131949919002691),(504,100616052441174),(506,3726535066004918345748),(507,2251609940124150302693580440264748),(510,9445881510652964102334),(511,9445881521099197178046),(518,609138438975003871658447847592),(519,131955825238184),(520,2398355985748178935849),(522,1416251145350842234205020179713939033307627524),(523,887298196832829572),(524,896305396087570564),(525,950348591616016516),(526,124804368744580),(528,178125984538628),(531,118210117550132),(536,633902378433359641576700772559),(537,8707894651364148945029),(541,9445881516150522241184),(542,38387564200831633959829549),(543,1468220762757849094),(544,1468229558850871302),(552,72846082535908821832040607),(553,9408879933364500881543),(554,127008023134343),(555,1035945575865442438),(556,118211393142943),(559,5192923331761462150471321870934178),(561,74357424264358147099312296),(564,562980193548083220),(568,1013431976714305617),(569,15053020595190753755202),(571,3911173669917072728105),(573,1153027619224346784),(574,932334193106534532),(576,1148544912465322129),(577,986377388634980484),(578,572008833413799958),(579,119860593524899),(581,563017031214809165),(583,68727664648261),(584,140202430685341),(586,9445818459157325750310),(590,9076843046387410665607),(591,4686035980413466746909),(593,131955757547617),(594,130302598054029),(595,77077913371533558110601384),(597,1468229559052197894),(598,140204712927451),(599,10537320593),(600,495452590437032015),(606,9445881489758954471581),(609,680079281552244767),(610,125909249368197),(612,12282224776),(616,42540285934636425535326247629387743392),(617,508967237811183693),(628,4685909879624235933725),(630,1148541614803345601),(633,8855446083207178076304),(636,563009333827641385),(641,135254360244371),(642,140202833830081),(650,139102583783488),(653,1044962121102794887),(654,292763115588919313),(655,62129588150313),(657,118209782268051),(660,122060220711062),(663,123709488226454),(667,90169349832837),(668,139103053660256),(669,1148557009375502524),(670,4685981937217938202656),(671,869298643609600052),(673,1135030265091489948),(674,1139532216121606172),(677,8302016733900568805522),(678,17614360195764928077464281604348329988),(679,1794203),(680,292764215100563473),(682,9335056925524334592086),(687,77078356048347085267198038),(689,9335065932723589333078),(690,981900731069595794),(696,139101174472756),(698,9408979012004332454045),(704,72544109479557728331432071),(706,1144031963700273247),(707,15101100189),(708,9445746393866908999839),(709,1013431975707672733),(718,1153054011127603376),(719,1335348),(720,68010305569566948811145256),(722,1139528915506970783),(734,9298023796647515365416),(737,7896071240446439505981),(740,121504558719036),(741,309519165997544756919495245870),(745,1744450652739608897727085804568580),(748,12282232967),(758,1148557009375518910),(760,15436906723),(762,4501496501875354517541),(763,2150170653798176453410861072367660),(766,131956026753228),(767,62127776063527),(769,139104328851662),(771,571992890025435153),(772,100615448461398),(774,7895909093815544946774),(777,132506520756388),(783,495452588557656105),(786,131404995559591),(789,1071984270166769830),(790,131952133980306),(791,9408924972109419520162),(804,15100821661),(809,14429708433),(810,1148524020133937302),(811,1153060607929049303),(812,1130504121851306078),(821,13429734148748914294828),(822,74355948493304302285168775),(823,37480722248663321169739820),(824,34156139355739092567851049),(828,4611978782643293782047),(830,292758717542432797),(831,77380587633869427754893522),(832,15100780691),(833,1080994217999302828),(834,1135039063399170220),(835,1135037413527748780),(838,990898031766511766),(840,9408852910117939150934),(844,9482765956958927716392),(845,13503584177088541343790),(846,4169428067157797052452),(849,8560325195772399239301),(852,16980336850),(855,1153045214430683343),(856,144296839149656702550584573363150118862852),(857,986376289995956364),(858,563000534513369133),(859,950365086773846166),(860,1144045712428351662),(865,37480722203630075017445425),(870,9335178533711067709628),(871,77078356160951919358419106),(872,77078097884012491241300130),(876,122060220809399),(882,1148556460290736284),(885,4612194980715181809705),(899,77380144799395825490133022),(910,262463237855265752723526688774),(914,1153060608935755995),(916,16980295843),(918,1876131),(919,16107888791),(920,131949717749847),(921,986391683225870493),(924,572025878931587117),(926,9445881522746920943823),(927,1108009217821393103),(930,139099093852317),(934,117659019255848),(936,9297839136966555172918),(942,140752589668557),(943,1153045214363123871),(947,1153061708313116862),(948,77078319168370287626649750),(961,15101075592),(964,99515936874629),(965,120960105054272),(966,1787965337157812228),(967,1153027620096827559),(968,1751958533056086060),(969,1823994134176776196),(970,7932829615108083712054),(971,945855437886111891),(972,9408924972110560370878),(973,3350793),(974,3318031),(975,1148550411634393254),(976,9445881516150992003248),(977,3252503),(979,3350807),(981,3252517),(982,2535581006038571652189612952322077),(983,508967236401438737),(984,3252519),(985,1080951882170687620),(986,1769972931565568044),(987,14429986975),(988,1783483730447679532),(989,14499618272979467206722),(990,1819512527466643500),(991,1842030525603495980),(993,1085494518219407493),(994,123705862897680),(995,13825712261),(996,8389484636),(997,69825297080351),(998,139103322169537),(999,887265758219247657),(1000,32039854985043497856811012),(1001,9408884439714182652111),(1002,3318085),(1005,3318087),(1007,9076816020391130185906),(1008,14942340130748496445506),(1009,14610298737421724516418),(1010,16980386007),(1011,3318097),(1012,1310743),(1013,1148550411231936732),(1014,8781663607213365256334),(1015,80273342496875),(1017,756685010740740136),(1019,262472305979671133941301526556),(1020,127008492937414),(1021,47832447107091),(1022,1026900988382969956),(1023,864771401797632064),(1025,7932987261437885997188),(1026,140202162233477),(1027,1134987379439861884),(1029,572019281391763503),(1030,1143994578694602878),(1032,131951194325124),(1033,963850593599782998),(1034,819735405523927094),(1037,10737664016),(1039,140202431144086),(1041,1080969473349263401),(1042,8117436679529798484008),(1043,2056388),(1048,21103644531929143198848045331077283846),(1053,1153054010859307153),(1054,968362990125498500),(1059,125356473729174),(1060,1035908187637710950),(1069,15101255837),(1070,89070240841860),(1075,274744319032999972),(1076,711649014467035166),(1082,139104395993245),(1086,1148550411231920335),(1088,4564094347064296982101504237215799),(1090,990892534208200836),(1091,571992890360979485),(1092,4685909879623900274705),(1093,21104029996757999467943174895263260718),(1094,77078356160951919358484642),(1095,1008886589873487968),(1096,80273342496881),(1098,563012080190595089),(1100,9408924951217557463185),(1103,9408979012556504359093),(1106,139104395993293),(1108,9445602263833949544608),(1109,633902378027445676620377243712),(1110,9408965510005369061569),(1112,6678523064143590514789),(1114,12148080787),(1133,486444288650321940),(1139,68723436593188),(1144,17114521807),(1145,1135030266232430748),(1151,14610298723676822274079),(1155,9408979023553701355727),(1156,132506655137927),(1162,68726725247027),(1167,864791743903596608),(1169,1031432077814243388),(1170,118209782030471),(1171,391848905400557599),(1172,562979093835259945),(1174,1679539),(1175,454900949786730537),(1176,139103321735302),(1178,1134992872366907445),(1179,123709756670111),(1181,122604070346814),(1182,1026920232789541001),(1187,4686035998006323879967),(1194,88517128732700),(1200,292768064196567069),(1205,98967322140813),(1210,140203907621023),(1218,292766964819165215),(1219,292766964819157021),(1220,123159665180736),(1221,123159665098806),(1222,69827377741886),(1223,572025878461472799),(1224,1148524020670759074),(1226,54407417829795001482338333),(1227,106115020243101),(1229,463909248217432086),(1230,572025878662799391),(1232,1071984270166614182),(1233,1157565308946088000),(1234,1153061708313116883),(1235,981902929958592674),(1236,572017630178107414),(1239,2056412),(1241,34088551882774),(1242,391847256133115935),(1243,1153061709319864540),(1244,1148539965200285846),(1245,17114521759),(1246,69827377725500),(1247,83021986971678),(1248,1720453),(1249,2056325),(1250,97315973308454),(1251,60480052568134),(1252,1148557007965921468),(1253,508966136889810961),(1254,106113677393950),(1255,675614717339238430),(1256,1153054010859307228),(1257,1148557009375428796),(1260,1148541614803132575),(1261,9408979012007419617453),(1262,7932847631706153353351),(1263,1148518521434792086),(1264,1148555905970987158),(1265,1049444273005002792),(1266,1062975421309026473),(1267,127008023134358),(1268,1108009217821139103),(1270,562985690300915729),(1271,122060220391559),(1272,572024229194113079),(1274,88521222651934),(1275,572025879535214623),(1276,16577429685),(1278,1843405),(1280,1153054010859290784),(1281,30240126828564),(1282,1004356049392238624),(1283,140752589529248),(1284,1153060608666992819),(1285,262470492037476332793191841836),(1286,12617949331),(1287,9445818439365111021737),(1288,968383332164452484),(1289,571992890830938160),(1290,1153061705292841119),(1291,1153060609606778941),(1292,1802455),(1293,1148522370866495638),(1296,572024230267854903),(1297,140754468380829),(1298,1040449724644516002),(1299,16980263069),(1300,756693250768879644),(1301,127557107761288),(1302,105015844151461),(1303,14429716615),(1304,1013431426018992285),(1305,1679517),(1306,463926289976598566),(1307,1148522920622260386),(1309,963858837386477632),(1310,88521222914112),(1311,88521222914078),(1312,508966138030661649),(1313,123705595445384),(1314,563012082606710829),(1315,623994323798635247737742131364),(1316,116010759012502),(1317,106115154305160),(1318,9408911456361728368806),(1319,1148550411231821983),(1320,9371806280889343991966),(1321,122060220211335),(1324,12953297032),(1325,118207634505758),(1326,14429905059),(1327,42540468498610616544782824195403022480),(1328,132504104542374),(1329,563017030140600349),(1330,238715522013962260),(1331,1310729),(1332,4169401061505434361873),(1334,572019279445352465),(1335,135254830145686),(1336,571992890495352870),(1337,1085491219013312672),(1338,4612194960922965811241),(1339,562979093835186205),(1340,33854018585804027250196524),(1341,2271904730338006202848682145497134),(1342,571992890025443359),(1343,572010483352469535),(1344,9445881522749001547998),(1345,1148550411634647206),(1346,76171182117838041390874820),(1347,1139514621721690274),(1348,14094467165),(1349,32989040255012),(1351,12282405028),(1352,1139538264443338957),(1353,34088551882790),(1354,9445881521098123124919),(1355,1107991073731813526),(1356,631419243840500862888850063522),(1357,1144049557564727446),(1358,454892702644117542),(1360,571992890495377446),(1362,8855464076159572877366),(1363,38388006967747942472499229),(1364,9445818464106941382829),(1365,633901471333153050184327495884),(1367,563017031214440493),(1369,633901471333153050184327233708),(1371,887309742778802308),(1372,103366375415972),(1373,14352044306644888551455),(1376,67627213692996),(1378,1966243),(1379,4169419059958408093734),(1380,12148162733),(1381,4612194960923569856553),(1383,9408852893623519715490),(1384,77078245480485829578571935),(1385,9408947493956786569375),(1386,69827377872958),(1387,391848905400434719),(1388,9445881522749001547966),(1389,30240126844950),(1390,1720413),(1391,1044961022799282309),(1393,8117414157133750182035),(1395,563000534983155732),(1396,15369732229),(1397,1126035161940942995),(1398,100615985537171),(1400,936835043887792261),(1402,1228833),(1404,563017031214342189),(1405,932352885542494341),(1406,1384608),(1408,7084252354570109820981),(1410,14161453220),(1411,9298023809293577765020),(1412,122105418783585388640698400),(1413,127557309071505),(1414,1761476),(1415,1153054010859307201),(1416,572024228724351007),(1417,269902968640626434001976442908),(1418,391848905400533023),(1419,9445818464106941358256),(1420,572024230469492830),(1421,77380144655277888233537695),(1422,887277853652852772),(1423,4612194985665198825513),(1424,569519219118942952499522371718),(1425,1040455223410835663),(1426,963863238788849750),(1427,12617965749),(1428,127008694296791),(1430,135254360244374),(1431,118210789040278),(1432,77077322904565522776735904),(1433,72846082535909922618753184),(1435,77380144655277889642840224),(1436,8560329705973257527465),(1437,1148550411231420573),(1438,463926291318824992),(1440,314470321470415540720478142508),(1441,77078319244940828349309135),(1442,99517749002373),(1443,1148557009375502556),(1444,1139548160517578940),(1445,572025877991710751),(1446,1080987620258488526),(1447,436884902009708561),(1448,1153060607928934560),(1449,132506252460225),(1450,69827377872990),(1453,292766963879632913),(1454,9445818456958974943392),(1455,9445746396066401747101),(1457,1310853),(1460,463901001746030614),(1462,1605725),(1463,12148162621),(1464,14765301893),(1466,1040435979809603759),(1467,1044961019712307332),(1468,1148524020133937318),(1470,9445872513900143747260),(1471,127005875388551),(1473,132506252263593),(1474,124807187701924),(1475,15235195044),(1477,77380661420849018577494191),(1478,8302034753246812422172),(1479,9408911461862038347942),(1480,1013430327111630998),(1481,1148541615004549255),(1482,8264852992934283845665),(1483,1108005919286091926),(1484,68726255394893),(1486,1135012671898640540),(1487,125906363785349),(1488,9445881522749001294014),(1489,1108016912255041711),(1491,60480052568102),(1493,963870386419851397),(1496,572019282331623472),(1497,38388006918186353922916405),(1498,141302345474184),(1502,8117414159882596360325),(1503,56631627399206),(1504,1013431426019033128),(1505,8781650092015765151889),(1506,123156577312808),(1507,1148550411634614491),(1508,1085494518890414216),(1509,1085473625552068770),(1510,121509860581509),(1511,140200551833772),(1512,16980386002),(1513,1153045214430208095),(1514,9408924972108614082722),(1515,1135011022027219100),(1516,9445881518900173586611),(1517,123708883902597),(1518,609136323133309965396133789758),(1519,12282232991),(1520,1085494518889906311),(1521,572025877991792671),(1522,9297978754048064987190),(1523,981897982156013608),(1524,140200014946463),(1526,9297978755151536250903),(1527,7896021713497137275014),(1528,572025877991768095),(1529,72846562295392469364818062),(1531,463924641380319239),(1532,1153061709319733421),(1533,77380587633869427754893516),(1534,15101288658),(1535,1008886589873487959),(1536,8855301951524280041616),(1537,631425591586592153365460287678),(1538,572004985123282975),(1539,8523125425466923597956),(1541,32989040254996),(1542,125906229469331),(1543,1085495067304034440),(1544,572017632325672991),(1545,292763116058705949),(1546,571992890830749727),(1547,14429716639),(1548,77380661380311127124476073),(1549,122407650373614628820762655),(1551,1144014365272825887),(1552,72542264296171572142972959),(1554,8560113498003617153156),(1555,572004985794387999),(1559,1153054010859167904),(1560,132506722082952),(1561,120957151789188),(1562,824251100920053800),(1564,292764215905869853),(1565,77077913371533558848757922),(1567,77078356084376432981581986),(1569,463926290647785513),(1570,631425893818038048723517841570),(1572,4612194980714644938793),(1573,1605779),(1574,68916889132202542184530077),(1575,563009333827960868),(1577,563012082002665501),(1578,69521647351997886754103337),(1580,9445881522749001416894),(1581,12617998517),(1582,4685981958111746252841),(1583,69825498669118),(1584,12953313416),(1585,495452590638030889),(1586,508942496047636512),(1587,77078245444448234050519202),(1588,454892702778236933),(1589,968373436358566035),(1590,1134995077698977916),(1591,1080994217999442092),(1593,7896026205551691227270),(1594,15369633961),(1595,463901001410486280),(1596,463924642386993193),(1597,463926291654434857),(1598,572017632325591071),(1599,1013430876330262687),(1600,140202162667727),(1601,16980263117),(1602,981897982156210240),(1603,391843407506776071),(1604,74356059173768746019111074),(1605,9408979023552426025150),(1606,77077913200374231879385247),(1607,572019281996038214),(1608,572025879736918108),(1609,106113677393948),(1610,7584178256),(1611,1148557008704381135),(1612,563012082741321796),(1613,138553766846531),(1615,572025879736918076),(1617,68725651243067),(1618,68725651234845),(1620,69827176046639),(1621,1148557009039663292),(1622,1008924524165496928),(1623,486444287844851717),(1624,69822948237350),(1625,15503966423),(1626,12953313430),(1627,628949710585643654533508235424),(1628,139103657705574),(1629,139103657238630),(1630,7181475876),(1632,4685936903971114770473),(1633,92367298945064),(1634,1026940575633997924),(1635,68725651284027),(1637,9335137974922786513058),(1638,56631425687559),(1640,139101174423733),(1641,4685936917165052977193),(1642,77077913376038258994585776),(1643,59380540940356),(1644,55531578957860),(1645,8523702366),(1646,17614319630945720774082899665072988178),(1647,69825297129531),(1648,15100780677),(1649,130857387729111),(1650,1148550411634622679),(1651,56631627014151),(1653,572025876515348512),(1654,563009333827764284),(1655,108312969494662),(1656,562985691508899871),(1657,76473450488747290592059524),(1659,132506252222621),(1661,14765711556),(1662,508966136890007593),(1663,103908211408928),(1664,138553498501207),(1665,118203875909655),(1666,69826370846779),(1667,571992889958408224),(1668,1135030266031128732),(1669,8892380099902751432838),(1671,14905446628856175190060),(1672,262463237633904823839481896966),(1673,270246217769000979),(1675,14905446628855839596585),(1677,1148557009375109293),(1678,981902380337037398),(1679,9408947493957323702462),(1680,118211594346631),(1681,572008834085085206),(1683,1153060607593316540),(1684,56631627382820),(1685,8892402622299001897102),(1687,463926292258414633),(1689,1720525),(1691,1044962121573073032),(1692,9408979015304142626978),(1694,139652339056737),(1695,563017030140698653),(1696,122408425186410819356295234),(1697,9076883579334148350118),(1698,8228216242957416915008),(1703,16845807780),(1706,1761413),(1707,127008492937366),(1708,1108003719927685279),(1710,1044962121035686024),(1713,114362498031749),(1714,127557309087877),(1715,292764215570333727),(1716,463901001410486308),(1717,15638126791),(1720,14315123789751604518916),(1729,13154877621),(1731,140202431144134),(1732,9408947495606859612358),(1733,563017030878896181),(1735,108313439436965),(1736,14429716627),(1739,140752589545631),(1740,572025879736934494),(1743,824251101524033576),(1744,1035950524204638342),(1746,1157565304919687264),(1747,756692158707171368),(1748,1148557009308385505),(1749,16980385988),(1750,17614035657403322253988199937570218005),(1751,1605811),(1754,14429905056),(1756,121508719468666),(1758,135252212596871),(1760,9297915703655429546024),(1761,130298906689604),(1765,10738606213),(1767,508966138030718993),(1769,572019281996005438),(1770,4685981958111477899295),(1773,14429520007),(1774,1310855),(1775,132506252247209),(1776,1085493417432490153),(1777,1026920232789540996),(1781,74357424264358147300638888),(1782,140204712665245),(1784,743162665241452636),(1785,15369732306),(1786,563012082606833700),(1790,2576128491667288936085707345477676),(1791,59380540940324),(1797,108314513285254),(1798,9445881516150522241214),(1799,9445881516150320775343),(1800,1802373),(1801,7248584771),(1804,114362498449541),(1806,1148524020133838998),(1807,1108018014988288207),(1808,1148545463832297679),(1809,125906699329705),(1811,15100797078),(1812,9445881514501254660255),(1814,572025878327336989),(1816,1876178),(1818,4612109407376003186714),(1819,70126147096801536703266948),(1821,1153045214564843713),(1822,7637744768021773295752),(1825,1228933),(1827,14899929271),(1831,120957152002198),(1832,1139548160517439645),(1833,144296838723723621971026709771024144056324),(1834,16979828869),(1836,1108003719927685270),(1837,16980304077),(1838,10671538321),(1839,16980304029),(1841,1148544913002610895),(1843,572025878461554743),(1847,1153045214563803169),(1848,631425893485965129097560735903),(1850,1108007568553951367),(1851,1080994217999245484),(1852,436884901674221599),(1853,135254360342663),(1856,563009333223759925),(1859,34088820334630),(1861,8449491560009442959410),(1862,141304224317621),(1863,292763116192899092),(1864,1876183),(1866,8265145769249180598430),(1867,1876115),(1869,10738720903),(1871,123709487833223),(1872,1876188),(1873,15369732311),(1874,1802387),(1875,15503909014),(1876,118209647952019),(1877,4685765757837211066397),(1878,1153061706366836926),(1881,1802459),(1882,571992890495352854),(1883,571992890495377430),(1884,1108007568822427783),(1885,1843419),(1886,508967236401635369),(1887,127556637491333),(1889,83017289097266),(1890,9371954918371362455710),(1891,5152341173534926836467689682354326),(1893,132506520838351),(1894,1044962121103302792),(1895,436884902144081949),(1898,1085495068646211720),(1899,1153045212618539184),(1900,15100993695),(1905,1148557009039925468),(1906,140204713017569),(1907,562985691710398496),(1908,1144037465084321950),(1910,8781695141205171814550),(1911,1040435979809603750),(1914,126458266435684),(1917,711647912471830561),(1918,2150098845719558045365482201071620),(1921,87421711614087),(1922,572025878662783005),(1923,563017029805056045),(1925,8412679160296561352741),(1926,87421241925768),(1929,562985691240456221),(1930,127555161366692),(1933,1008926177124515936),(1935,120957152002207),(1937,562985691710218269),(1939,122060220588179),(1940,454892702778335252),(1941,995408230879887496),(1942,20771682440423528494610438377968091180),(1943,71637415128336662732808358),(1945,1153045214430625985),(1948,122060220399751),(1949,1108003718585311410),(1951,572024230469533775),(1954,563000534983155748),(1957,277331515939669825596911108140),(1959,1153061707239112815),(1961,9445818463006959730857),(1962,87965091422261),(1966,69827377856604),(1967,463904850171043881),(1968,12282232979),(1970,572025879736934462),(1972,1085497267938148548),(1974,135804988334248),(1976,15101075589),(1977,508967237542346769),(1978,1004372540053184550),(1980,123705863176220),(1982,10738720915),(1983,819750800968704151),(1984,463926292795170823),(1986,14429610120),(1988,572008833883758630),(1990,633902378359595182179548192902),(1991,69826370871355),(1993,123707340349576),(1996,508942496182009897),(1999,2576128490155799620174094575067180),(2000,68726725271643),(2001,68726724976693),(2002,1157565307067269232),(2003,2150158270771006118243477641109550),(2004,563012080190865453),(2006,17614340000011127101951973209923690502),(2009,262474118076930293647676858374),(2010,15369650269),(2011,77380587633869427754893521),(2013,292768064666312721),(2015,454899300049502253),(2017,123705862881296),(2018,869299743725289634),(2020,4169256923773343604753),(2027,572024227247915055),(2031,132506654990502),(2035,572024230469533743),(2037,16980025501),(2038,508963389318815791),(2044,8560325195776425787526),(2045,1144001726661034110),(2048,2576145827664243249198766473297964),(2055,508960088569397265),(2058,864778549764063296),(2068,77078356138428975969476770),(2072,1071984270166843558),(2073,77078356138428975969394850),(2074,77380144848956864553672879),(2077,2576168108166656024956687278940204),(2078,1044962120431427623),(2080,12282224785),(2084,10738647173),(2086,127557308047429),(2087,74357719601440902302277839),(2088,1130507972356915350),(2089,127557309087879),(2092,15369732315),(2097,1153060608063275196),(2102,1139532215585407016),(2104,16979828883),(2107,15504023716),(2108,67405252188283597323616392),(2111,130306893562061),(2114,32989308690452),(2117,125908243038405),(2119,75566055071188231870718099),(2120,1008928926440464542),(2123,571987392802971689),(2124,544759511011577729990475792517),(2126,122406174444905658178387972),(2133,1153045214430617793),(2134,139104395993248),(2137,990847447385677865),(2138,68917036850223583443984425),(2140,454896551404675113),(2142,619044376919349009560303075368),(2147,16980336836),(2148,107764891705510),(2149,1144019320927789214),(2151,9408979012556504391863),(2156,864796144030818462),(2160,887268506998317097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2740172 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230c6618b4b0e0d 0x1ec45d877f0526 0x24ec46844e38d76 0xa4c1d788a50eba) (w 0x217c35d807b1176 0x138c3bf84eb0b12 0x16242d089d08b13 0x1626271877f1782)) (q (w 0x138c2c4818b16b9 0x286446144e38efe 0xa4c4c685899986 0x20940098dc08b43) (w 0x154c2d083af1176 0x23142c686bb0e9e 0x1f422f3c29309c6 0x17ec2fc802d0912))) (q (q (w 0x117c0ac865b0b9a 0x1b9c34c857b107e 0x317c2d088d10e2a 0x232c45f898d0eb2) (w 0x12a435d83df10fe 0x138c462858d09b6 0x39c597402d8526 0x179c01683af1176)) (q (w 0x230c2218ecb118e 0xa4c27188c50a66 0x117e2218458805b 0x2314016885f0e9a) (w 0x3943f9402d89c6 0x42f2244cea7032e 0x1c4c6908c350cb2 0x17c42d083af1176)))) (q (q (q (w 0x23142c68e110912 0x3a8c27d829309c6 0x1b644ce88ba8b43 0x168483688d11d8a) (w 0x4dc016874f09f6 0x1d3414984e3118a 0x1012016c4e3118a 0x1fca2d0c4091996)) (q (w 0x5cc5b18e9b1b22 0x1acc1bd808a8bcf 0x22e23c816d0e66 0x5b629985e71185) (w 0x138c462802d10be 0x103c4c788ba805b 0x5b442f858d0e9a 0x367a0b6c293005a))) (q (q (w 0x5b4462818b1ee2 0xb40c5820e88f3 0x2f9a107c16d118a 0x138e4fe8bc11d66) (w 0x217a2f3c16d118a 0x12c5a5835f0546 0x5b446282930e2e 0x83c46184791176)) (q (w 0x2d8c45a87f28547 0x217c2b78c7e8cb3 0x19641518b4b107e 0x11e445d82930bce) (w 0x23140c5820f1186 0x3a6c42f42a382da 0xa4c0c582a31696 0x11e445d816d118a))))) (q (q (q (q (w 0x2f9a0b6c20f1186 0x15b43be86af0cae 0x234466188c31cb6 0x5b42c4420f82da) (w 0x11e607585288547 0xebc2448dd31191 0x142c42f842b0b1a 0x233c207845f1176)) (q (w 0x230c27d8293005a 0x41b410788c51986 0xb60b688d10546 0x261a0b6c4fb1a65) (w 0x83e41f88bd0b7a 0x12a151c8b10095 0xbc4bb440f964e 0x179e4df80fe8b13))) (q (q (w 0x12a32bc0e51d4d 0xc1402541b98372 0xc26184804a860b 0x12a1b4c3690095) (w 0xc34025437586ea 0x6fe0df804a861b 0xe3a176c2ed0095 0xbe41c4438f85f2)) (q (w 0xc0e181804a8713 0x12a177c2ef0095 0xdc4025436f86de 0x7060e0804a86e3) (w 0x12a0e3c1c70095 0xbe40e641cb8396 0x74e17c81d2839b 0x12a1c2c3850095)))) (q (q (q (w 0x276c02543838706 0x1a6655c804a8cb3 0x12a357ca8f0095 0x2b2402546b397d2) (w 0x1d36583804a8e0f 0x12a3aeca870095 0x2e1402547d1968a 0x21065c3804a904b)) (q (w 0x12a429c2f917ad 0x316c025486198d6 0x224e5f7804a9107 0x12a44ec93d0095) (w 0x346c02548a199a2 0x22be45a804a914f 0x12a458cb310095 0x313402546cf8d9e))) (q (q (w 0x22d6711804a9167 0x12a45bce8d0095 0x3aa402548b99c16 0x211e423804a9183) (w 0x38da3cbc7970095 0x303402548cd85f2 0x84e109804a91ab 0x12a46bca230095)) (q (w 0x37ac02548d99bc6 0x237e5cf804a91bb 0x12a470cacf0095 0x39c402548e39536) (w 0x23a64cb804a91cb 0x12a475cde10095 0x27e402548ed9666 0x24ce7f5804a9257)))))) (q (q (q (q (q (w 0x12a49cc2f91e5d 0x360c025493b9eda 0x31e063804a927b 0x12a4afcb6f0095) (w 0x3a4025445188a2 0x25e6506804a81d3 0x12a4b5c2f912d5 0xbe40f6489f913e)) (q (w 0x25f654b804a83db 0x2652219c4330095 0x554025499385f2 0x26566a7804a82ab) (w 0x12a050c2f90141 0xcbc0254997960a 0x336066804a865f 0x12a086c10d0095))) (q (q (w 0xbc402546b78d6e 0x1e263c4804a85e3 0x2a205dc0bb0095 0xbe45bb40a985f2) (w 0xde61bc804a85f3 0xc12025c2cb0095 0xacc10842cb8346 0x17ac34582409333)) (q (w 0x166c2c98300933f 0x10244e280fa8603 0xe941d587bc9357 0x243c987a501aa) (w 0xcac6548fa68013 0x86c79f86c71f42 0x1c5c2458b5515aa 0x1b1e7b8893e8657)))) (q (q (q (w 0xfc61ef8a3b07e2 0x20b23d2cddd1025 0x13645a649ad912a 0xc342a98df09363) (w 0xd0418e48b39166 0xc12459c65d1166 0x4621b7c2ef06de 0x128430841198a8e)) (q (w 0x10bc38283030a1a 0x7e61a381f8885f 0xeb62248e190759 0x151e345865d0655) (w 0x197c3dd87d9133d 0x166c2c98cd70c96 0x267e64c89828f77 0x112c2978b91002d))) (q (q (w 0x1dfc1698f52938b 0x2574648896c93a3 0x26024eac96f12e2 0x240a4cfc967133e) (w 0x275e47c89011932 0x158400d80db0a5d 0x21ba4edca190ad6 0x245a4f5c96513ee)) (q (w 0x26a432e89f383be 0x1eec6e949f799ae 0x27dc43c897f075e 0x14444eb899f13d6) (w 0x107c74880bd11e2 0x1a244ea84fb0a16 0x204474f80530fda 0x1c4c748850b0856))))) (q (q (q (q (w 0x14bc591873f0192 0x13ec2fe89b111e2 0x15ac2b0856d0aa6 0x8223ddc9db1432) (w 0x14c43887ed075e 0x142c21588491d3e 0x15b44b7897111f6 0x1eec27589db1432)) (q (w 0x1c4c591852f11e2 0x11f2104c4fb0e7e 0x4a40cf84fb1382 0x8264ed85a70412) (w 0x5c1eb80111079 0x15842b589db0412 0x1bb463c42099432 0x1ecc07f43d78622))) (q (q (w 0x1daa2d3c17316c6 0x23239fc76107f2 0x61c1ba84a50866 0xc3401d884102fe) (w 0x72c5b18079085a 0x10ce1af8f44885b 0x1c2c39385b30ec1 0x1eee10488f4894b)) (q (w 0x1fb62b585611909 0x3afa4cfc6f90611 0x7741eb49d580f2 0xe447a7861e87af) (w 0x47409a49d787ae 0xc5208ec23906f6 0x3da24edc1db019e 0x1822339c4250ce6)))) (q (q (q (w 0x15144a549eb96c6 0x19aa2a2c35306a2 0xd4c39b8d8b0926 0x27de0ee8aa08cd7) (w 0x27e618387051c61 0x1e0c02d8f2b0a85 0x38c440981fb0202 0x10a47508e97085a)) (q (w 0x225c4fc83770ae2 0x2da44a1442d9216 0x32446182f90c6a 0x36f4080814f11ea) (w 0x1c1438084fd03f6 0x3a5c71888130dee 0x11ba0a7c42d112e 0x275217cc63f07b6))) (q (q (w 0x2e8c31284630c42 0x161439f83c116f2 0x252426a85cd0afe 0x61c5d5882905f2) (w 0x1314082815302e6 0x2ba42a98e4300f2 0x1c0438286f7104e 0x1b1c21a850b09fa)) (q (w 0x2c6a0a7c14f1216 0xbe63bd85a10772 0x3fa1dcc3511095 0x10b44a044639756) (w 0x16860a78940898b 0x1974459860d189d 0x102c4a087711296 0x68c0dc8a2d038e))))))) (q (q (q (q (q (q (w 0x22c41868949127e 0xeec0d088970322 0x18361c88f548777 0xcce1a5871b0665) (w 0xcca1ddc60d0775 0x51c15e894b020e 0x32c6888f0b0352 0x2a4c4d989db03ae)) (q (w 0x247444b89451186 0x21ac0d082490722 0xdec42582e3078e 0x225c1e283bb0a7e) (w 0x1682083cafd0342 0x1f5418c414787be 0x17ec65787bd0dce 0x3ca432e823f11ce))) (q (q (w 0x251449481470356 0x51e1718afd1186 0x77456d80c91355 0x10245ea83199286) (w 0x230c08388970eea 0x101469c83188667 0x25240a3894b0ee2 0x253408388970666)) (q (w 0x297a0a3cafd1186 0x2e3a18cc995133e 0x25040ee89430c6a 0xc640d1831d0416) (w 0x12c23d82990512 0x6444a481070812 0x225c29f83411186 0x1312025c5711296)))) (q (q (q (w 0x24fc2ad873b0cba 0x212c4a5804b0eee 0x12e1a083770ae2 0xa640d18a670421) (w 0x230c0838401061a 0x6444a483df0096 0x2bf44a68147112e 0x41e4cb8e308097)) (q (w 0x118a0a3ce970f49 0x51e09b814711be 0x5c449f8b4f1051 0xd0421680ff02ea) (w 0x21ac0e589bf13f2 0x1d0c3424289820e 0x143447582690633 0x10bc4cb8435018e))) (q (q (w 0x7060e088410612 0x2c940e089bf0201 0xa2446188b511aa 0x36f44c388f48383) (w 0x9a40e5881284d3 0x38c409686f71096 0x41c1818e971d42 0x7040a3842d0682)) (q (w 0xbac06a410793f2 0xf5c5388317008e 0x1ee453c87a303ba 0x37c32a4147873a) (w 0x70617082e311ea 0x2a0c6468f0b0635 0xc444a181d517aa 0x9a646188971ebe))))) (q (q (q (q (w 0x2c5c31990b91281 0x16dc6468d1d0682 0x225c3cc8bd50d3e 0xa2614883c70eea) (w 0x275c2db84951a39 0x2d40d28009008e 0xd0460582fb0042 0xa443ba891d128a)) (q (w 0x77456d81c104d2 0xa244a18c431282 0x3bc46188970322 0x212a181c173078e) (w 0x2d468e846901ea 0x18c0d180090c26 0x31dc105892900ca 0x14ec41482991296))) (q (q (w 0x25041818899191a 0x9a456d8c430192 0x2514144894303ba 0x3bc4618291123a) (w 0x5cc0c881c1078e 0x96c2684065912e 0x3bc03288f50e1a 0x1dd444b8173078e)) (q (w 0x225c31c817680cb 0x18fc7858432816b 0x75430d40ef8c8a 0x1a244a08e1d0bd6) (w 0x38443b18df30c12 0x170474a87270a92 0x2d44a183c100ca 0x3d63ba87a10e1a)))) (q (q (q (w 0x22ac393818d1a39 0x3bc3d080f5152a 0x22344a5855b00b2 0xfc43ba889707f6) (w 0x212c4a4870d00f6 0x882077c90b02fe 0x1c3405a80ef141e 0x242c4a487750782)) (q (w 0x1c26840ef912e 0xf0438680b501de 0x25244858775112e 0x840d28008800f) (w 0x2d61718c0b05f6 0x3be47a874f0095 0x129c0eb8f0b1a21 0x25141c883c50622))) (q (q (w 0x23d417188c3123a 0x252c38a8a6281eb 0x276c07a85ed07fe 0x23d4461877505c6) (w 0x209420640f58d3e 0x2acc1db8265046a 0x41c31786390dba 0x1c2434f80f5019a)) (q (w 0x21ac3ba889717aa 0x5fc4258a3b00ca 0xc1a07ac90b01de 0x100c1c8831105c2) (w 0x5dc4418bca82ef 0x3cb20bbc775112e 0x14fc39b873b04de 0x329469781770682)))))) (q (q (q (q (q (w 0x252c4a0855b146a 0x225c4a280cd020e 0x5de46181dd123a 0x34440d281a90011) (w 0x2b6c4ed83ab0196 0x7740bb82e31ebe 0x24744a280f51286 0x212c51d806510d6)) (q (w 0x230c48580ef02fe 0x99478a40f591ea 0x18ec58b90290d0e 0x225c34f8c3b1832) (w 0x220bbc2d30eea 0x6bc5498adb0196 0x196c49c85fb03aa 0x31a45fb86450dba))) (q (q (w 0x24744a289410bd6 0xb4c032886b0eea 0x5dc4a1810d05c6 0x436485817f1096) (w 0x3ab468e8e9520b1 0x2c5c33a81a10ece 0x43432086dd0dc6 0xb4c0c580650eea)) (q (w 0x1747fc40659216 0x10a42ce8a610102 0x61c0c587750c82 0x176077817705a6) (w 0x25045d381d514c1 0x19434486a500ba 0x3bc07a81771286 0x2524485800711ea)))) (q (q (q (w 0x1760bd8450800f 0x4045d5813f0209 0x1844135803a80cb 0x319c032403b8392) (w 0xd4c4de40658ed6 0x230c45e88d31986 0x25bc3768c8e81df 0x68c7a282fb06ce)) (q (w 0xbc29986850c22 0x10f433740f58be6 0x1bb45d883a1091a 0x3e644de8ebd1f1e) (w 0x242c34586190562 0x17cc07a89431292 0x4362a2890a81eb 0xd4c49a856f12b1))) (q (q (w 0x161c219884482ef 0x68c0bb890d1232 0xbc29986850c22 0x3d62a980f5021a) (w 0x253401a802f148d 0x18fc2a980ef01ea 0x1947508475086e 0x12fc20c87010076)) (q (w 0x11bc31a84c1088e 0x7ec63a842908ce 0x1bdc37e84fb1d2e 0xbc47940658e5a) (w 0x53c0828f7102fe 0x3a8427d806507be 0x7ec23384470832 0x1962148e970e5a))))) (q (q (q (q (w 0x72c06383190609 0x1064750803b00ca 0x1c043828475088e 0x7ec237863f08ce) (w 0x1962148e970e5a 0x19422b805b0201 0x119c237863509f6 0x3a5c39681fb0852)) (q (w 0x196374873480b7 0x31e421835f1205 0x472077c4970af9 0x4207ac78707f2) (w 0x1d8401a410d896e 0x1e1c41186c90d16 0x29644f989e31222 0x4760d18f4506a6))) (q (q (w 0x4740a7cd011295 0x17cc01d86850c22 0x13340fd86fd0dee 0x1cb42a580ef0aa6) (w 0x2a1425c84dd0976 0x12dc05084290e02 0x13f424b856509b6 0xee27d805b1d2e)) (q (w 0x184450581a311cd 0x1994331868f0b06 0x1b2c36485cd0cb6 0x250c43582b302ba) (w 0x1f240a185331186 0x233c1a98b4e823b 0x20a208ec11d13e6 0x1daa08ec11d0a66)))) (q (q (q (w 0x25ac0e6876101ea 0x196c3458611006a 0x20ac15986cb0d92 0x474462895112ae) (w 0xec20d8f03029e 0x137425b84b90142 0x159425484db0976 0x10a42a9849701de)) (q (w 0x13ec38086fd0dee 0x16c2a584cd03f6 0xee74b84fd0e5a 0x2861af855b15cd) (w 0x159201dc03b1d41 0x27942358499096e 0x13f438084290c86 0x16c74b872d03f6))) (q (q (w 0x2334548810c81eb 0x143a086c70108d6 0x1a2c01a411d8c06 0x304c48586c90ee2) (w 0x212c41481630566 0x32e40cc88c31292 0x1c0430884fb005e 0x1eba0a7c50f0af6)) (q (w 0x230c4a488290d16 0x2a0401a802f1972 0x1c0437b8611029e 0x272c414414f89f6) (w 0x196c01788c31292 0x12ec26e84b9029e 0x43431f8635023a 0x7ec27d84290076)))))))) (q (q (q (q (q (q (q (w 0x1cb402d854b099a 0xee07a8e9709fa 0x256c411868b0d91 0x14cc462895112ae) (w 0x133401780ef11d2 0x88c414410d820e 0x1e1c01781991186 0x23a43c3411d87be)) (q (w 0x474216802f01de 0x4343b0876b0722 0x12dc25c846b0c6a 0x159426d84bb09ba) (w 0x3d401d8ea1092e 0x13ec0fd805b0a96 0x1bdc37e870509fa 0x38c474b84290e5a))) (q (q (w 0x16e2b681988077 0x3be00b84db04b9 0x3be07784e507c9 0x3d627f84fd0ac9) (w 0x4362df86f51a3d 0x322208eca370ec5 0x53e17688dd03ee 0x5763a090350eb9)) (q (w 0x83a0b1c4eb07b1 0x22ec42f8b4b0526 0x3fc6618c351b4e 0x8246e588c3005e) (w 0x367c45d417b8312 0x217c4698af11696 0x60c17385ad098e 0x330c0c4817b0ade)))) (q (q (q (w 0x5ee27082091186 0x3e7a0c1c7731c19 0x234c4de855d0ab2 0x233c15583910306) (w 0x22540b0813107d2 0x22fc46588bd0b7a 0xbc016883f0952 0x207410488c31986)) (q (w 0x5bc65b413182f6 0x1c5c588885f0b5e 0x177a0bdc8bd0e9e 0x16b443e81811362) (w 0x15bc016817b11a6 0x230c661802f0262 0x4c6271847f0412 0x2f1201ec03d1f65))) (q (q (w 0x95415b417b8262 0x15fc32e86670b9a 0x1eac3e08e47036a 0xe7c47f8abb1176) (w 0x232c76783ef130e 0x156c0bd88c3117e 0x31409888c502ca 0xd4c0508f450d6a)) (q (w 0x217c09888c50ab6 0x1cdc37487191376 0x23142ad8e81194a 0x234c0bd88c30262) (w 0x28614988bd06a6 0x1c9c0888eb90905 0x20145f385690b66 0x13ec43f8c811466))))) (q (q (q (q (w 0x20fc0bd88c30e16 0x1f2a050c8d30142 0x28a460b41118b1a 0xb445e894710be) (w 0x4c446280a11e0a 0x25f2050c17b1186 0x33ba0c8c71301ce 0x15fc42f8f3910c2)) (q (w 0xd0418289f1133a 0x1c2c4698717137a 0x27043f941b58df2 0x230c27d80e501b6) (w 0x267451441c182f6 0x396438581b511a6 0x2f9c0c888bb0382 0x2b74586811f02ce))) (q (q (w 0x13ec6998131118a 0x22f4050817b1186 0x22ec261885e8143 0x234c72389bb1372) (w 0x1cdc4de85410dd2 0x22f405085bd1a12 0x4c456e8a190e56 0xb40bd88c309f6)) (q (w 0x234422f906c8143 0x6460bd88c30142 0x29f462f86c30b99 0x2c34464841f19ae) (w 0xe8c2c68d550912 0xec463819110be 0x12a4478816511a6 0x154c2bd906d107e)))) (q (q (q (w 0x230c09888c5117e 0x22f405088d102f6 0x1aa44d3402d805a 0x230c0168a188143) (w 0x5d42f2402d82f6 0x12602481e48263 0x2a2a0bdc3a11015 0x166c23941918496)) (q (w 0x1f6412041b58b26 0x34143ab87b50dce 0x2a4c02289b28383 0x72637486b4808b) (w 0x1f64404869b0481 0x1b9c6e1874a8397 0x1c942fe41e58e2a 0x15b401d90ab215a))) (q (q (w 0x7de3be818b16a2 0x1d1a107c4bb209d 0x1ada110cb7d19e6 0x14245b8850f156e) (w 0xe944da42418d5e 0x1d1c637874884ab 0x3e3c1d08dfc84b7 0x1a2c7b28d990916)) (q (w 0x2eca12ec717155e 0x9240544269873a 0x9262a982808153 0x276c4eb85bf10d5) (w 0x30c05a80470c06 0x302c0ee8f5f062a 0x25142af88f505c6 0x1c35d8771123a)))))) (q (q (q (q (q (w 0xdfc425834107be 0x11e44b8d391972 0x26dc32d8ea101f1 0x81c44b8d39008e) (w 0x276c43540478ee2 0x97c11f8d1106e6 0x251401d86831e16 0x212c3b88207123a)) (q (w 0xb8c65584a11bda 0x2724301809311ea 0xf7c00386bb008e 0x1dac2df8d1c808f) (w 0x1a443f540b595a2 0x33fa07cc56d04ce 0x9ae0fb890b073a 0x347466b8e1f1971))) (q (q (w 0x196c3798723083e 0xcfc83187491a4e 0x2804452815304d6 0x25343bc856d1282) (w 0x3e601d88f501f2 0x1de436d84c11705 0x377a135c64509be 0x9ac32d85f9083e)) (q (w 0x23d2135c03b1282 0x253459c81d514e2 0x325c22286a10c56 0x1bb42f485eb1972) (w 0xec4a0864504d6 0x3b8a135c1f71216 0x12b42b18d1d0cee 0x1544135802c84df)))) (q (q (q (w 0x1c3441d88f51052 0x21ac13789070b5a 0x9ae2758779149e 0x5d443581531829) (w 0x285c135894d06ca 0x17740ba85c50e46 0x13ac3bc856306ca 0x3aac120426f84d6)) (q (w 0x21ac0ab805b01f2 0x9ac4a6826f1b2e 0x171c3bc88751096 0x23d2135c3df112e) (w 0x3a5454a426f8096 0xacc32e8dce8503 0x84c1bc802d1296 0x20a408389410d76))) (q (q (w 0x1c0c58a3b030e 0x250a144c90b129a 0x14fc7e282a316ea 0x228420787071296) (w 0x41c4a0889705da 0x242c144804a8523 0x32c0d38cdc8513 0x4447c484850132)) (q (w 0x23d4144858d075e 0x1aec2d3886b0522 0xb44a0891d128a 0x242c08385c70426) (w 0x3fc5b189be834f 0x267443581730513 0x33447a894d1296 0x69c4a48059000e))))) (q (q (q (q (w 0x236202cc3df1216 0xcbc09b889315fa 0x1e0c14480ff1bba 0x41c02c893f1476) (w 0x464460405987be 0x22e420b837706d2 0x1edc5868a190b3e 0x24ac2b8857c819b)) (q (w 0x1445298b2d0a82 0x377408081130316 0x2864586849b01ca 0x69e3678378820f) (w 0xb2144c3db08cd 0x15c4183422f845e 0xa4e4ca87628523 0x20e4421898f10b1))) (q (q (w 0x41c19780cc8547 0xade3828306820f 0x162181c19f1145 0x355402c4107820e) (w 0x16602c80e5019a 0x33660380971021 0x16608380590201 0x40402882b70a59)) (q (w 0x5cc19e405181ca 0xade37f8306820f 0x26441238b8b0805 0x23dc6318950862b) (w 0xc6e299894e8633 0xc6418ec53300b1 0xb418d86890d3e 0x1dd418a81c70372)))) (q (q (q (w 0xbb449582b705de 0xc340cd88e1060e 0x118449e431980b2 0x99418c86dd0dc2) (w 0x24ac3ba8bcb062a 0xbbc186819b056e 0x2c742864315860e 0xc6c19682150aa6)) (q (w 0x24f210ac1a3038e 0x84a18cc2071b1e 0xcce186819b11c2 0xcf6005803b039d) (w 0xccc19e88b90a15 0xcce1838705061a 0x71c0d3821502a9 0x238449580590666))) (q (q (w 0xc1c382830d0336 0xbc02c41a7862a 0x85418c41c782aa 0x84c183802d0e0a) (w 0x71e02c81c7061a 0x377407f8893060d 0x71c0c580590a22 0x2d2c47b41c7820e)) (q (w 0x103c18e895b10da 0x8560d3810700b2 0x1e3c53089c10441 0x100c38282ef07ba) (w 0x1dec05d88a10522 0xadc083821502aa 0x71c0d3830d0336 0x1dfc44188a88177))))))) (q (q (q (q (q (q (w 0xc340e380bb0316 0x144445780f68177 0x167c02e410780b2 0x22bc408405d820e) (w 0x37747b880ff00ba 0x2aca02ec18b15fa 0xdd429f86a70076 0x228a083c0bb0ae2)) (q (w 0x41a0cfc19f049e 0x2ec1b4819f1796 0x152428441078e9e 0x67e7568e950b82) (w 0x1a1c302899f0525 0x383c848819f0dc2 0x144429f89910d4e 0x2ec2b8837500b2))) (q (q (w 0x2f2c50a810700ba 0x41e2cf80bb06d2 0x143c2848d8f132d 0x69e01d894e833f) (w 0xcb40e3c5330686 0x41c2b881550682 0x41e02c805d0176 0x26f41098553033d)) (q (w 0x164299895b042b 0x15c40aa83750682 0x41e05d805d020e 0x5541ba83410429) (w 0x85602e80bb0ae2 0x369402c8341038d 0x174083821512b6 0x14cc05d857102aa)))) (q (q (q (w 0x23cc590405d80b2 0x363c2a1889d029e 0x144401d893b033e 0x84c1bb857100b2) (w 0xb141ba8fc50d5e 0xbb405d859f0a7e 0x1e243c1405980ba 0x23b406c80e31022)) (q (w 0x16402e818b0b3e 0x16602c818b01fe 0x2dfa02ec06d0059 0x139c799406d85da) (w 0xec47c40bb8ae6 0x53e0c382e4820f 0x67e1af855b0e75 0x1e520e3c03b12cd))) (q (q (w 0x84e7c283031bb6 0x85640a8a5d0f29 0x3e1410a84550425 0x886115802c8427) (w 0x3c6c29c907f136d 0x8ae40f85b91346 0x376c06683031079 0x332148c5111f0a)) (q (w 0x22b2066c511032e 0x3c6c2dc87d30df6 0x30640db863b0932 0x1dd4252889b17aa) (w 0x3dfc31841b78d3e 0xf141e086fb0a62 0x113c3cc88ad134a 0x1dd4384869f0b72))))) (q (q (q (q (w 0xa4c3178f1a8527 0x1dd434f81b7094a 0x26cc02c41b79136 0xf1c43680d10722) (w 0xf0447b81b7127e 0x33547568f1a836f 0x1c9c44d8bd5162e 0x1a7c38481b70ec6)) (q (w 0x9420dbc6390eea 0x16d478d42518dda 0x396c05042938b76 0x12d453c40a189f6) (w 0x842162ca21056f 0xa405641e983d2 0x7455b8586815b 0x1e24172c0d901c6))) (q (q (w 0x5940af883885df 0x5840398818862b 0x205a18cc83910d2 0x55c0ad801d00e6) (w 0x377408280d90632 0x1ce76c815301fe 0xf7c0c982ef15e9 0x54c0828073023e)) (q (w 0x223c0af886880e7 0x372c77d8b9485df 0x37c07180d905de 0x54c07f807302a6) (w 0xbbe017884a80e7 0xc6627d80a10a4d 0x3c6a18ec20912b5 0xbc47a432d9cb6)))) (q (q (q (w 0x16cc2dc85fc8667 0x13b43af90ca867b 0x142a19fc5610316 0x1cb420b43658836) (w 0x2054038805886cf 0x274400e802d00f6 0xd9c3fe868719ee 0x1fbc448881103ee)) (q (w 0x8244098417046e 0x8de20b81930846 0x105c40880970605 0x25c11b8bfe812f) (w 0x204431c8302812f 0xc9c8638486846f 0x25c40883030e52 0x33ec3944327833a))) (q (q (w 0x25c11b83270aee 0xb211bc85d100e 0x13ac4d843278c8a 0xda62d4869086cf) (w 0xa4a078c5bb01e1 0x19440f642938b56 0xdce02c86b683db 0xb9a097ca31025d)) (q (w 0x1c84622417982f2 0xdd60cd83a885cf 0x472052c64d0149 0x192c7a5411d8e1a) (w 0xde61a9895e86ef 0x2da1bdc69707a9 0x193453d40b78826 0xe8608f899286ff)))))) (q (q (q (q (q (w 0x45a1d2c64d07ed 0x164120411786a6 0x3600690988483 0x1a21d4c7171fad) (w 0x1d0c0ae406982fa 0xe0d4800282bb 0x221dbc65f0ce1 0x220411b40098286)) (q (w 0xb1e163802c8777 0xb2164c2c90059 0x6e401641bb8376 0xaee15d802c8373) (w 0xb2169c2d30059 0x18ec01643d58c6e 0xfde31e802c87bb 0xb216ac2d50059))) (q (q (w 0x1f401642bf857e 0x206040802c80fb 0xb203bc0770059 0x7ac01641bf837e) (w 0x7d60fa802c83d7 0xb20f9c1f30059 0x7c401641c38386 0x89e113802c83e3)) (q (w 0xb2112c2250059 0x8a4016422d845a 0x8061038200805b 0x80a0ffc20703fd) (w 0x81c0e74203840e 0x73610381cc839f 0x191a114c20705b1 0xba40a34207840e)))) (q (q (q (w 0x183c13281cc828f 0xb4c11642d98c16 0xffe040846a87f7 0xd2200c03b121d) (w 0xc9c23544058e1a 0xf7411344098102 0x66e0cd819d0606 0xc820cec7091b11)) (q (w 0x3d12181c70d17b2 0xb4c0cd440d9512 0x1064204419b8326 0x102604b88110336) (w 0x1c3c70f80e11d89 0x143c6598ce513ce 0x8243fe8c431092 0x107404b88110076))) (q (q (w 0x204c10a84fb0812 0x104e1c08236842b 0x184432d8a891d01 0x104c3fe840d0346) (w 0x1ffc0c983530836 0x102411b841d012e 0x28042a98432881b 0x161c0c5877f003a)) (q (w 0x103404b8811046e 0x102401d87fd0356 0xd9200ec21517fe 0x25c00e80590326) (w 0xeec2d4880c803b 0x93c20c8626812f 0x203420e88110d3e 0x73a0c9c81107ba))))) (q (q (q (q (w 0xb540c742158e0e 0x3b540828bcd01be 0x10ac7088e43045a 0x204110423787f6) (w 0x3bbc0dd8fc4849f 0xafc12343658442 0x133c13842bf8592 0xeee00586a284e3)) (q (w 0xfee040832708d9 0x2532204c1f316f1 0x290a206c94b0436 0x15642e5441380c2) (w 0x106603b8782882f 0x136082804d0039 0x41420ec05d0039 0x6ee0dd82248853))) (q (q (w 0x39c216c0770201 0x10ce32e84f8885f 0x142221ec07d0205 0x39c72c84518a72) (w 0x13ec3e688f70e26 0x12746b2801c88c3 0x18d42f7828f0976 0xa3e224870f19c6)) (q (w 0x32407380bf11ed 0x376a231cea7017f 0x312c447446b80de 0x1f7c4d344739aaa) (w 0x223c59685f105ea 0x108c4018a250a56 0x3484389889b0856 0x59c78d447589f6)))) (q (q (q (w 0x15a413e447b9466 0x9f647887c71b0e 0x226c13e88f11e35 0xd4c51e813284fb) (w 0x28f408244838682 0x38c06c801c890f 0x28fc33c88f70913 0x1236082810102a6)) (q (w 0x125606e80d70039 0x1236040848d090d 0xa2419384451ff1 0x2c215834312ae) (w 0x2042438353091a 0x6644ac803b129e 0xd4c1c0400b88fe 0x6dc219895688ff))) (q (q (w 0x23da243c47f121a 0xe046218341166e 0x255c23f890d1136 0x25442198da50866) (w 0x11fc4868a3d090e 0x256401d894f0016 0x11ec519827d0332 0xcc41c5816a8017)) (q (w 0x28d428c8513062e 0x17ac0ee8c7918c6 0x35c085879682d7 0x1c0456b801d10da) (w 0x6741d981d520a6 0x1114384879f0c72 0x1d3c4a9816b12a2 0x12a449f803b129e))))))))) (q (q (q (q (q (q (q (q (w 0x136c35d8a3304fa 0x2c02c890d08f6 0x10ac14288b8833b 0xfec2378105088e) (w 0xa1626d8081064e 0x73c1ba812d0fa1 0x103c17682611b7a 0x67447b870d0d5e)) (q (w 0x11ec01d889b050a 0x36bc182419d8016 0x313c18581a3083e 0xa161a183410cba) (w 0x107c38282cb0c01 0xa142a9850f0a12 0x255c32e83430682 0x6644ac800b033a))) (q (q (w 0xec4a78a3304fa 0x286c1e882028017 0x740cb82f50a46 0x40403c808100de) (w 0x7744cd419d81ce 0x324073895111ee 0x361c40f84370892 0x3c6c2dc852884fb)) (q (w 0xa1640f889b134e 0x32b2165c0770839 0xb9c115853915d2 0x243427d889b187e) (w 0x272439e85388457 0xd444ac890d1346 0xb9e27d834106be 0x207a0a6c9a30299)))) (q (q (q (w 0x2c346848435195a 0x5344ac8c49129e 0xb9c48681b712ae 0x1da20a6c4fb109a) (w 0x25641d088f701ce 0x21b4426814d09f6 0x23c413e832d1376 0x6642438958829b)) (q (w 0x53601d894f029a 0x1394077845708c9 0x34a2077cf1b0846 0x25444a78465083e) (w 0xec20f8c54865b 0x255c07784fd0a16 0xec4a789590866 0x3bc756843081df))) (q (q (w 0x1dd485c88f70782 0x10cc23f8957121a 0xd7c0a6803b129e 0x664005884d12b2) (w 0xcc663d88f681df 0x10dc292892d0caa 0x13940c6832d05ee 0x11fc4ab890d0eea)) (q (w 0x3c6c72d89590866 0x254407788f104fa 0xec4a781ab029a 0x84a077c00b1136) (w 0x23dc07381b11c86 0x3bc0d384fb2172 0x2c42682e70e16 0x13ec7318450829b))))) (q (q (q (q (w 0xcb601d90b48363 0xcb437288f30501 0x23dc38686d1142a 0x24344ab8da52172) (w 0xd7c4a7847f1892 0x5340cc89590076 0x3bc005884d1136 0x34246b58d8681df)) (q (w 0x80c190414d89f6 0x103c6de874d173a 0xa0602c870d05da 0xa0447b8d2f02d5) (w 0xd0c4ab863912a2 0x256401d8359129e 0x1d3c4a9893f0332 0x164486800b109a))) (q (q (w 0x23c429c416b81de 0x2c0b58a19029a 0x13ec13e8d08829b 0xac46b388f682d7) (w 0x78c2dc89571c8e 0x21b40ab816b0a72 0x243442689bb1432 0xa04198416b80b2)) (q (w 0x78e0b5819912a2 0x15041f383911805 0x3d428482990e4e 0x1a7c6ae86df1e36) (w 0x10dc676865b03c6 0x11bc236841f0846 0x255c415807f09de 0xd644a7834313da)))) (q (q (q (w 0x5ac0cc89590076 0x3bc02c890d029a 0x402077c00b109a 0x255c19383bb092a) (w 0x25644a783590686 0x21340cc803b0102 0x26ec30a80ef0016 0x270c601414d90da)) (q (w 0x50406e813f0326 0x1d3c080810501ae 0x18aa06ec0810e12 0x30209fc44d03ea) (w 0x27042a7819301ae 0x18a44d087011a12 0x1a7c09f87090e9e 0x6641ef80dc8183))) (q (q (w 0x2544077886d1376 0xbb419040dd829a 0xa6412c8c13179e 0x23dc0f9824f045a) (w 0xd640408157130e 0xfdc384819912b2 0x30940804141909a 0x20444d814d8776)) (q (w 0x64e0df86ae82d7 0xc9c0f1c34312ad 0x5044c388f702d6 0x21340cc895906b2) (w 0x25620a0c03b129e 0xe6c7088f230a72 0x67408088f7195a 0x21340a0808111e2)))))) (q (q (q (q (q (w 0x3fc03e818e8283 0x3bc0a0416b8202 0x387206ec00b01ba 0x78a0a0c0e303e2) (w 0x21340cc895906be 0x67601d894f00b2 0x99436e8689174d 0x8b411781d303aa)) (q (w 0xb4c19389510776 0x253c0ce81b70eea 0x164005803b0102 0x67606e890d01de) (w 0x8140c680e50509 0x6dc1e081a1078a 0x112c102418d8eea 0xcdc78d8f3b1456))) (q (q (w 0x214c17b838f0b66 0x634201888d04c2 0xc9c3d0822d045e 0x1c2c02c889b0102) (w 0x2c3ba82d3036e 0x67406e890d01de 0x6860778080831b 0xf542f781c315bd)) (q (w 0x6dc1a1894e836f 0x3e140d8888f12b2 0x213422a895705ce 0x243407780590016) (w 0x6840c6819d01ba 0x19fa0d8c19d09f6 0x268c39e822b0a72 0x84a0dbc4fb0e42)))) (q (q (q (w 0x70e27d88f7085e 0x1eb41a18fb5129d 0x13ec0db89590386 0x6840d8895105ce) (w 0x1640ce818d12ae 0x248407780dd121a 0xc1a005c00b109a 0x11ca06ec5091b72)) (q (w 0x36644a840ef88ea 0x391c09089590afe 0x2c4ad88f708c2 0x63627d8957121a) (w 0x78412182c10f69 0x384436419d8d16 0x6744a8846313ce 0x253c3fa818d05c6))) (q (q (w 0x254c27d803b0a6a 0x255c4ad851100b2 0x273a0c6c00b121a 0xfe4370419d8102) (w 0x1ae416684e50cf6 0xef47e289a70206 0x4ec0de8f2703f6 0x112407387130db2)) (q (w 0x11d4287413b8886 0x110c0b98ec50076 0x2c486818d0276 0x1c4c5968db51136) (w 0x24946ed413b81ce 0x2fe05f886c8343 0x35940708b9707b5 0x1c3c31c886d003a))))) (q (q (q (q (w 0x256c23181970892 0x63448680590016 0x27341b141b188d6 0xb4c11741b790da) (w 0x334c0408290837b 0x23dc005895b075e 0x15fc0d889510276 0x70e4ea8cad0a52)) (q (w 0x19cc23287cf129d 0x21b40ce829309ca 0x14a428186f50386 0x6344ea8cad111e) (w 0x2544235890d00b2 0xebc7af41c38362 0x83403081b703c7 0x18fc0ee894f0356))) (q (q (w 0x634005895b064e 0x243402c813b11ee 0xc420f8c1b112a2 0x3d7c169822d03aa) (w 0x23dc0c6805905c6 0x6c44a8890d0276 0xf5c04041f583e2 0x254409d88f703ea)) (q (w 0x7c40e184370362 0x67416c805883eb 0x7d41d7886d01c2 0x23dc486800b12b6) (w 0x7c40e1845d0276 0x8c40e6420580f2 0x2e5c4d38613039b 0x226c03c82050dea)))) (q (q (q (w 0x70c0d8818d00b2 0x21b4070819d03e2 0x2c4ad81f5075e 0x6dc486813b11ee) (w 0x2c4ad81f5075e 0x636486813b11ee 0x6ac1068061036d 0x6740ee818d129e)) (q (w 0x7d41d7886d01c2 0x4ec47b81b112a2 0x243402c800b12b6 0x22c7ef8f1a8277) (w 0xebc23b886d12a2 0x28cc7b0898d11ee 0x7544268c931bfa 0x834473835f0cce))) (q (q (w 0xa9c14e838109f2 0x20ac44789570422 0x1bc03c84330356 0x2484030808100fe) (w 0x25644ad805912a6 0xec4a7800b0332 0x636486813b127e 0x256c5a589cd0209)) (q (w 0x24fc0cc89590016 0x6c60c6890d0276 0x74c12382f306c9 0x8b411082c70576) (w 0x5320dbc3f703e6 0x25442a38957064e 0x254c44d8921036e 0x253c0cc895900b2))))))) (q (q (q (q (q (q (w 0x6c447b800b12b6 0x243409d803b031a 0xd7c6498104829b 0x253c0c6814d0702) (w 0x4ec0cc803b12b2 0x292209dc90d00b2 0x486073812103e6 0x6644368be312b1)) (q (w 0x256c07380df127e 0x536080813b0016 0x636212863f181d 0x54c4aa835107d1) (w 0x70e0cb828e8363 0xe744d4903d062d 0x140425c8f1a83e3 0x7c406489e70a52))) (q (q (w 0x2c4ad8a2b08da 0xb420f8c4490276 0x40c0648eb504a2 0xac47cc83ed02a6) (w 0x7c41fb863912ae 0x53447b839d12a6 0x256c09d803b129e 0x33fa0f8c01f0016)) (q (w 0x6fc082830d02a6 0xfa40658efc83eb 0x32407e81530362 0xb8c75b804503c2) (w 0x23dc1ce89531242 0x2c4ad813b029a 0x7747ba83d28363 0x7c44a881b103ea)))) (q (q (q (w 0x53447b839d003e 0x6c6005895b0276 0x6c60d88cad0201 0x37f4333848f0bf1) (w 0x7f437682e904f6 0x2b5428b8eb5062e 0x7c638b839d131a 0x6c449f819912b2)) (q (w 0x53447b803b129e 0x2c4ad89531242 0x6fc186414d8276 0x348401d80ee8363) (w 0x31dc4a840ef89f6 0x20ac44782af032e 0x4ec040807f00f2 0x23da0fac14d00c2))) (q (q (w 0x532077c1f501de 0x80a077c0ef00de 0x3b429183230516 0x3bc0cc41f585ea) (w 0xbb410a86ae83fb 0x53409d847f00f2 0x7f44ac81a70be6 0x8140f888f6840b)) (q (w 0x24840d381fd12b2 0x4ec005895b12a6 0x53404080ef127e 0x3be03b81048017) (w 0xc7c192809b0459 0x4ee164822e8137 0x5360f983dd0459 0x6ea0d3c2f50ca9))))) (q (q (q (q (w 0x2a6400e82c700ee 0x7cc381870505ea 0xb7203bc4090282 0xd2c84241bb8f6a) (w 0x7f6052848a83e3 0x1ab438183f70c51 0x1c2403b840903e6 0x69e06c81a680ef)) (q (w 0xa9468b8d0f1d0d 0x26e04d8220840b 0x271c5aa838b0bed 0x1c5c2f58b410eae) (w 0x19a40d785fa842b 0x83403182b88457 0x344406182bd153a 0x3ca411f835b0692))) (q (q (w 0xb8c63490b90356 0x8c60d1822480c7 0x432a121c26103a5 0xdf4205840302e6) (w 0x2044e08290848f 0xabc63b425189f6 0x8a6143822884c3 0x62c20c81a70099)) (q (w 0x62c205404d8782 0x6c00b801c84fb 0xcfc21d80118022 0x3b5c6178335071e) (w 0x62c0cd84bd04fa 0x4200bc2d300b2 0x6e0c58c2f0a0a 0x66e2b085a30bc5)))) (q (q (q (w 0xa16273867b0dc1 0x6400780150039 0x240c0f18878801f 0x10a200ac98312de) (w 0x660c58f610832 0xa1e3af85af0021 0x2d745af80bb0021 0x294476b40bb8316)) (q (w 0xb4c13e8019044e 0x2c3c617828707ba 0x15841b342278316 0x16b400d428b8bc2) (w 0xa462d68010851f 0x42145c28b0bc9 0xa2c2d682938b46 0x994117429d940e))) (q (q (w 0xbd4165425f84be 0xa9e0dc869884cb 0xa9a15cc0d912f9 0x7b44bb42a78706) (w 0xa5406f89e08577 0x153215ec1750b62 0xad47b942c18192 0x7c41bb8116858f)) (q (w 0xb460408104822f 0x427468742dd8302 0xd447678e8f18d2 0x4ee0dc813a85cf) (w 0x1f8c1a48d130f19 0x19740cf41b99416 0xba60408782833f 0xf2c16582bf0299)))))) (q (q (q (q (q (w 0x26847768eef01b2 0x53634f83dd03e6 0x4741b482c90509 0x7cc31486fb0ec2) (w 0x1dcc1ee869f0e12 0x41406b82ca823b 0xa160b48c1681af 0x304a15fc0471215)) (q (w 0xa3410142c982ae 0xbce5de83048407 0x344217bc4b31d79 0x280a11fc2e3047e) (w 0x32c00481a90042 0x276c7af8b6903ba 0x154101402185c6 0x37c0a8829520a2))) (q (q (w 0xd5c0398c6480ab 0xbdc220415194ea 0x2e6426b41a98956 0x165c0fe8c1a8407) (w 0x1ef43ee81a90a42 0x75c0ee81db03f2 0x2c5456b86e90dde 0x23ba0d4c34701a2)) (q (w 0x21c6b841fd80b2 0x2601f8008810f 0x328a01fc2e31251 0x245418842958696) (w 0xcb602c890e85ef 0x1042102c2051611 0x144213433186a6 0xc62028ca190e82)))) (q (q (q (w 0x2b143858e5b067a 0xcd61a983428633 0x7219bc5670021 0x39d429580db1382) (w 0x4219ec70b09f6 0xcf42dc85b31466 0xd2e73d801c867f 0xd8e19380811861)) (q (w 0xd4c58043658022 0xe0e01f802086fb 0xc54422815910c9 0x16cc0b6801082b3) (w 0xbe218ac33d0b72 0x79a17cc00f02e6 0x79e328864d1442 0x29e219ec1f313bd))) (q (q (w 0xa0c100427584ea 0xe3e01d89648717 0x41e21d0c1890879 0x1dfc05d43b3898e) (w 0x15e42b480108177 0x35643e3801c877b 0x13ec3898aed1a42 0xf165cb80108783)) (q (w 0x421e5c5d708dd 0x1d72057c52f015e 0x3c61243d5801e 0x100e007893087f3) (w 0x11f2204c00f0835 0x3c4d3440b801e 0x107600788e48837 0x15d21e4c00f0791))))) (q (q (q (q (w 0x3c69c4425801e 0x1600780048853 0x1d121c3c00f070d 0x3c78f442f801e) (w 0x10f600788848863 0x393a220c00f0d19 0x3c1b5444b801e 0x7ee00781fa86d7)) (q (w 0x169210bc00f042d 0x3c034444d801e 0x11460078c3280d3 0x572230c00f0c91) (w 0x3c508415d801e 0xb9600782e488c7 0x2821e6c00f0799 0x3c12040a1801e))) (q (q (w 0x536007814c8483 0x6da232c00f2065 0x3c08e41b7801e 0x3e0078076823b) (w 0x174a03bc2e31e51 0x11ae17180c3018a 0x63430980790399 0x110c1fd418d8c7e)) (q (w 0x32c3c641cd89b6 0x3c42054443819e 0x11ce2b580108817 0x83223ac35109d1) (w 0x57c29e40098012 0x241453f886288ef 0x11f64a3886288f7 0x274a13cc36704f1)))) (q (q (q (w 0x2c4c39a4387870e 0x1faa243c717137a 0x97c12d448d8ade 0x1c841fb84291956) (w 0x1bdc8488c8a84b7 0x272433f8bfb07e6 0x198412b425f8e42 0x74c5d5842c84af)) (q (w 0xb2c07d41d3848e 0x1b242ab900081f7 0xacc26a8a69076e 0x3d42239052848f) (w 0x26a1f9c32706c6 0xf740f9832504ca 0x2bb407d42658e22 0x10f207dc0df02d2))) (q (q (w 0xe1a192c57b1caa 0x1c6c69f43878af6 0x5c408244299416 0x342c585442d80fe) (w 0x38442158d6311e6 0x1ddc14e443d89de 0x16440848e34892f 0xb460ba82d08213)) (q (w 0xb2a24cc6ab2061 0xcf415e449b81b2 0x62c24b42bd81be 0xbec38e82fe867b) (w 0x1f603e810485ff 0x9b2250c03b12c5 0x62403e426d8076 0x129676c886e80fb)))))))) (q (q (q (q (q (q (w 0x35e0b480d701fd 0x60c3528aa9179d 0x12ae65c896e894f 0xa52177c2ef10ad) (w 0x7dc485429596da 0x1864024861a8967 0x12ce259894a8093 0x38a225bc02f1305)) (q (w 0xbf21e3c777078e 0x1c4a6406580ca 0x23d418a8904800f 0x25c418a894285fb) (w 0x260c18a894a897b 0x192c32781d8897f 0xd74334821a83b3 0x21ac18a887a8983))) (q (q (w 0x246c18a890a8987 0x24fc18a895a898b 0x251418a897a899f 0xcce199890289a3) (w 0x19226ec5151231 0x284a032c35d04a6 0x2b20c8c34f0322 0x239c18980ad808a)) (q (w 0x2a2a129c2e3074e 0x3adc24f83bf015a 0x8aa056c353073a 0x9dc56a435d8bd6) (w 0x1c5c6548a9d04f6 0x9ee2bb833684ef 0xcde4b78cbb10a1 0x24fa1d3c5f505f5)))) (q (q (q (w 0x7dc4ad449f8966 0x7de25f849f062a 0x34da270cef50955 0xc544a044e386ce) (w 0x4c47a44e592ce 0xc544c040139216 0x1aac08644e79292 0x124413c410d9c42)) (q (w 0x119631c846484f3 0x42e40d1907712c9 0x16244a244e99516 0x14063e7850689db) (w 0x1312282c02f093d 0x1b9c25841f783ee 0x79c51081c10eb6 0xc5418e41c1873a))) (q (q (w 0x17744fe836883cf 0x2534256876f06ce 0x79c0cc802f00b6 0xa2c50382868333) (w 0x216418a884a8517 0x4342488010863b 0x7260e48f0686d3 0x26bc07a810f0021)) (q (w 0x43e2b789fd18fe 0x12b6247866719ad 0x2c62258c65d0139 0x122c57c83eb0602) (w 0x1c5c35d868b1eca 0x43e0b7810e8603 0xa4a0b7c87710aa 0x43c43d848d10fa))))) (q (q (q (q (w 0x1faa149c9fd0ade 0x2d0c2d880110ac2 0xec14988591072 0x5be4fe816f064e) (w 0x8521f5c56108e5 0xd742ac855d072e 0xd761a989bd07d2 0xec3f58b4307d5)) (q (w 0x239c04443eb864e 0x15fc0d58277131a 0x3cc1e08a6f109e 0x29c3f044738e26) (w 0x2243de866718be 0x6ac13b84f911ce 0x1c5c239886f0113 0x29c04488f8814f))) (q (q (w 0x19408b40898e2e 0x21bc087884e80cb 0x45e22187b8814f 0x16ec07884790039) (w 0x159c13d842b0836 0x3c627d8a190a16 0x3ae08580eb0295 0x3b545f0842b0039)) (q (w 0x187a085c3270596 0x28e0518b691a06 0x25243048d43046d 0x1c4404081210136) (w 0x9ac24f414b83e6 0x423a11bc00b1296 0x1364236412f825e 0x1fa475b426b888a)))) (q (q (q (w 0x36c1658a5884ef 0x221c435441b81fe 0x4747c9884b129a 0xba4485808105ba) (w 0x25345e38364823b 0x242c08e88f504d2 0x50c04082e904d6 0x4764a4894307ba)) (q (w 0x106413e8243044d 0x8da113c2d30efe 0x4760058949023a 0x50c443846b1d1d) (w 0x90e1ce804505c6 0x23ba135c2990675 0x138a13ec9030f9a 0x47219dc08107ee))) (q (q (w 0x27a4438411d8412 0x39c1c883a30646 0xd447dd43238e26 0x20bc1918bb3066e) (w 0xc8e0a180e70742 0x23ec0568243066d 0x2a191c4bd0646 0xba4485411d823a)) (q (w 0xcde38b865d1b16 0xd964438ed910d5 0x60407f80ef0c11 0xcdc24f83651096) (w 0x9da1b2c00b1282 0x23d4121884b0302 0x2c19b849f06ca 0x36a44a542779282)))))) (q (q (q (q (q (w 0x25344a086bb066a 0x9ba19bc00b04ee 0xcdc4858a3b009a 0x4740058277129a) (w 0x9be594833a823b 0x47213bc11d0646 0x106400e426f84de 0x62c07f80db01ca)) (q (w 0x47413b826f1222 0x2fe07080be823b 0x47601d811d0015 0x111427f8bfd0021) (w 0x2045e483630216 0x364085426f8016 0x2f8c43b427784ca 0x9bc480897f1db2))) (q (q (w 0xc8e08e800b005e 0x23ba19bc2770015 0x1d3c0058337044e 0x240400c8916866f) (w 0xc8e191800b066e 0x42e0ba8f7d0215 0x3ada19bc14304d1 0xbc187810b17da)) (q (w 0xcee08e800b066e 0x42e174810b10c9 0x1dfc5398287161d 0x2d2c08542878316) (w 0x2c19d82271232 0x47401783230e9e 0x89e3c0828a8217 0x27cc0ba874f07be)))) (q (q (q (w 0x42c4bf8b4b10ee 0xc8c08e800b005e 0x2a941d184a48217 0xd4c10d8bb30cba) (w 0xc8e35d800b0286 0x3b6441a8a6d10f1 0xbc191890300fa 0x4c2191c11d0016)) (q (w 0x5ec43c84cd0afe 0x34c6138aa10bfe 0xe7419b89650b12 0x50c1ef87810646) (w 0x2c01786bb0e9e 0x3b6443240d3823a 0x10ac86441318032 0x8b412c891f1802))) (q (q (w 0x6403e824f0136 0xfdc040871103e6 0x93c3c188ee849f 0x96635d800b0102) (w 0x5d435d874f044d 0x10643d9819c844f 0xbc35d8175044e 0x676069811d0016)) (q (w 0x2c0ce82e910c9 0x34c12c8c0501a6 0x2aaa069c10b023a 0x1dcc34f84eb06c6) (w 0x42e1ee8277120a 0xd406c82cb0441 0xf740f9814d04ca 0xbec1658230829b))))) (q (q (q (q (w 0xe4419082e105ea 0x56c1f783e90532 0xaf403e88771066 0x2404384835303e6) (w 0x42e085898112fe 0x56e708842b0795 0xa2c0ad84950205 0xfdc040800b02ea)) (q (w 0x9bc61088770207 0x34c017810b061e 0x23e2085c11d0016 0x6762888333066a) (w 0x414116893504d5 0x7cc04083f705ba 0xcd443c4221805e 0xb8c58a810310de))) (q (q (w 0xbc0858221033a 0x5a081c11d0016 0x53447789050eee 0x34c081802f049e) (w 0x241200bc11d0016 0x34c00b88ef067a 0x4200bc1030016 0xd8c48d8445178e)) (q (w 0x42e04082e91792 0x44c6ee8c730905 0xd7c42c856f01ae 0x12dc48d83430316) (w 0xc3c28889671302 0xf407b40d78016 0x26d405c8adb0756 0x290c43281330192)))) (q (q (q (w 0xdf47bc82790ade 0x29147d1834106be 0x244c48c865d0686 0x2c0178511121e) (w 0xcf4040811d061e 0x42c06b800b13e6 0x2c0698103002e 0x115a00bc03b023a)) (q (w 0xfac23684a71726 0x13ac19383630ee6 0xad41f7403d8102 0x2f8c4b8803d12da) (w 0x414417887102a6 0x2c65c807d1db2 0x144400b84ab06a6 0x3fa05cc081023a))) (q (w 0x21c40ba80d3892a 0x23ec28884ab1696 0xfac5c98da081af 0x11b41dd80d712e2) (w 0x32e4275832706c6 0x4740058511002e 0xd78102 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2150150837085366486082543937691666),(2,626473226191728011716364329117),(3,963839597006733376),(4,144294014053360588088177997947427168075780),(5,1835104),(6,66498963746530484617977989),(7,1148544911525994536),(8,14631420108),(9,76776124561862148307288118),(10,628949710769930917195077296169),(11,1040387595458486312),(12,123708011634728),(13,9445881516150522233025),(14,9798992004),(16,262474421341443402777422536735),(18,178125984538633),(21,342311506240749574),(22,8560081975006121230376),(23,2072663),(26,17047003262),(29,229),(30,631425591254546256988279857192),(31,562980193548214313),(34,34088551882759),(35,77078356016810335821799465),(36,2231327530823467925406092865404968),(37,7896075746245157240887),(38,1148541612991111208),(40,1157564208965673012),(42,5172608729671458778632950497140777),(43,67627347927078),(44,1581108),(45,139103053725792),(46,9195020328),(47,1040432129907859521),(49,2271892349425127791848103359094813),(50,309518863433985402392948359188),(51,79792683055667943508590596),(52,950345843105480849),(53,4685968447310448222249),(54,127005875036212),(56,32040260853933970167242781),(57,100609676443681),(58,572025879736737840),(59,454893802491289620),(61,123708011634800),(62,15100682280),(64,1122344),(66,8412431456273702166628),(67,2150183025642303247210969714434052),(68,170629495479979395971782254675276956530190126124613660),(69,8080543186434577793156),(72,44863027004546143139845368848773611526),(73,1148557007093506231),(74,4422080338314117699579800034803847),(75,68010305569533958764396599),(76,314470925859556380640910016543),(77,74357498019799896817729576),(78,572025879400980509),(79,557139516642199178836859674678),(80,16980304071),(81,532352604456945895928830009385),(82,38085258954455229361668140),(83,1026944416809730076),(84,5111724359635903712645982817001517),(86,572025876515315765),(87,1108009217821343894),(88,2555846072693502838372161886076950),(90,5172633493308538168605261826351190),(91,32040039488516880866050069),(92,6751967750920608325672),(93,1085491219684401309),(94,1491011),(95,8265109701963415289909),(96,42374254129621538826251285387751424040),(99,9297978754047796494389),(102,1040449720550473860),(105,10738720900),(107,8892150354741721210920),(110,945853786672283700),(116,1139542662422175796),(117,549710363109187390622689001606),(119,10738507816),(120,139102650990751),(122,14161658060),(124,9335137992516650319958),(125,100615985537064),(131,12214632502),(132,37782326473742124616769565),(134,9408884439712907378847),(135,15100797085),(136,69825498406943),(138,2576175538527417607266719249186876),(139,2150098843603716468584700600049668),(140,995397782834741403),(141,463926291520200745),(142,459419944321720360),(144,127008022913064),(146,418865005472260125),(148,122060220784775),(149,139654150996065),(151,5071159541033579993124540886704262),(152,1013410525767598110),(156,139103523487844),(157,8892375573758436868136),(158,14765047921),(159,1071984270166253608),(160,1148524020133584936),(161,67),(163,11601918239148144556458866480209181997069830004766),(165,8560329682327985373224),(166,1085494516071252008),(167,106115154190449),(168,6752071343057886617641),(170,16912449588),(172,864778000343506977),(173,1157552662683648133),(174,626470506219318860588716105780),(177,1085491220153893021),(179,1794205),(181,8265006123022223065128),(182,1761485),(183,76170628238069935689154588),(187,9298154361448183603253),(188,1013430876330254481),(189,572019281391788079),(193,1148550411231813822),(198,76775681912126302732066857),(200,571992890495377453),(201,100614239846440),(202,5111763979158803083382923770331311),(203,15503909011),(204,16979574880),(205,9445881507354026573984),(206,68915486841831284246233141),(207,4612194980717127966749),(208,14429905031),(211,140200686051475),(212,1405117107468385318449922230343064406943146015),(216,103363018915880),(217,10773132750418941878276),(218,123315119551120690450546719),(219,69823878667337788918505512),(220,1182062010135729149805757042325336450314321924),(221,311992928795602617047980539934),(222,8892375584755432882216),(223,90718635196456),(224,314470019238942616616622735404),(225,1144046262251462871),(226,15101214877),(227,17046683748),(228,68725651185709),(229,970583076095590593494317121582),(230,132505581248552),(231,1026915284114505769),(232,968373985576665118),(233,2854841154338171721579721989286429803439104040),(236,125351506649129),(239,16107708528),(240,572013781216280623),(241,4685936895723972141087),(242,9335043396577402855492),(243,14429438048),(244,88859811120687052333850660),(245,100617059360808),(246,105561505751093),(247,7181492262),(248,68723436593172),(249,127005875298344),(250,74357424376948135702872105),(251,567521729212760128),(252,15089999660526313381934),(253,14161166473),(254,100059853537332),(255,819750800901324841),(256,1035927981531652137),(257,101554380988563622422233104),(258,1000287590675131501545376759840),(259,1080992019110461481),(260,1843415),(263,9076843046387410673871),(265,968389377733460022),(266,21104029996760417836154294109888528428),(267,132503634845841),(268,110621398517234025747955790),(269,69827377856572),(270,4169401045559898611741),(271,4685936913316963606569),(273,436884902143926289),(274,792724804889280552),(276,7084346956006177234985),(277,563005485335617581),(278,1044931881714384936),(279,1044931881580167208),(281,307041168638452088749129302044),(283,1085485166262747222),(285,1148557008301383839),(286,69827377741871),(287,262463237633904821090702827526),(288,14765449268),(289,4685860340027999297565),(290,563017030409134125),(291,11601929382714265939000422430147912499618172346385),(292,995364245313331229),(296,1761320),(297,38388006724525521826447381),(298,391845606865674271),(299,34155880916658532456366092),(301,5192928284428276740708241968791592),(302,314474553079791145835634901057),(303,348491518001450540639710856939246795890846),(304,3800322043399268081672),(307,140204713058509),(308,38388006918186353922859061),(310,58034195288665277151387676),(312,4169401060405050343455),(314,33854018585804027250221100),(316,140202833338525),(317,16980353230),(318,8302003207153063034934),(320,77078319195374289580097577),(322,14429708445),(323,132506252222623),(324,8892312537111576248453),(325,140752589160607),(327,9445881516150522372289),(328,1148541615004664012),(329,1085491215791538206),(330,107760528613429),(331,1148544910854865071),(334,140754602959008),(337,76773504872026294291513372),(339,1139511322648936488),(347,33854018585813373099032620),(348,1107991073731534900),(349,138551350878261),(351,77078356016751510473318441),(352,25091328610893871687006314351854501892),(354,21103969164386584899639153138088656940),(355,508967237542486033),(356,292763116058697757),(357,9799016488),(359,5192920853160968408155732638793927),(360,15100796968),(361,132504104607784),(362,132503030603816),(364,70126147164355527891656745),(365,36874525164759746403885085),(366,15100780584),(367,91813382119477),(370,1013410531606822940),(371,144296507045481852357837894738478954160134),(372,15101075496),(374,12282388532),(375,117658214170652),(376,103365100068916),(377,66497856856305024539598900),(379,4612172457768839995430),(380,139104395731103),(382,100064014549046),(383,262463237560104336745761579014),(384,38388006967747942606610463),(385,9445881514498905792678),(386,103366039732276),(387,12617924660),(388,11946721332),(389,563012082607030340),(390,12617809972),(394,2089175),(396,140204713050327),(397,125359358771287),(398,85770363387932),(399,104465886920854),(402,139100503122056),(403,16175145000),(405,38388006967750141965844546),(406,125351036977204),(407,9195003956),(408,4611978786491718869033),(409,117659959001142),(410,563012082606809141),(414,17114603713),(415,17114521757),(417,68727060865084),(421,1108003719927185540),(430,21104029996760417836046201670645055517),(433,16174915624),(435,15101280465),(436,77077581330126487980073117),(437,8301904123566436360336),(438,563012083211083824),(439,102815344336948),(440,139100906020916),(441,116010758881332),(442,14765301894),(443,33853944789819433645621292),(444,97864924012605),(445,572013784303329327),(446,864776898751209525),(447,277332120254960645426268094510),(448,563005482785480745),(449,309517050155981475390159134751),(450,139100905775156),(451,1148557009375125661),(452,7084401006900166230069),(453,1035927981732978729),(454,122060220711091),(455,16912449636),(466,274853519207739438184538759212),(467,36876259343362904878915634),(468,572025876515356719),(470,1080990918592037060),(473,8228180198765087563912),(474,68726724984891),(475,4169419066555477917737),(476,7895909072372920459317),(477,1044961571749560453),(478,14832746653),(479,562985691240636436),(480,118209782210717),(481,118210453299336),(482,9076766471448373223574),(483,1148548761964257439),(484,105015642783903),(486,9445881516149313994911),(489,67103315660577396190797865),(490,139100905914420),(491,463909248687333417),(492,1013431975908999325),(493,132505782591621),(498,127557309071495),(501,9408974517204221149224),(504,963876435411075158),(505,1085483522632769576),(506,3726535066004918345748),(507,15638257704),(508,1044935728998449284),(509,132505111412776),(510,9445881510652964102334),(511,127556637982760),(512,12885721152),(513,16980385926),(514,135801968304254),(516,116008275722372),(517,968387730009636996),(518,9372081014205542219836),(519,12617965620),(520,2398355985748178935849),(521,123705595445257),(522,1416251145350842234205020179713939033307627524),(523,2535581007851997329148947311476765),(524,123708011225128),(525,968380033495441448),(526,77078356138423477672861748),(528,178125984538628),(530,1148557008301310109),(531,118210117550132),(532,170158797699029966205144363589583417737245),(534,1302673),(535,16979845277),(536,14765260959),(537,563012082606710825),(541,9445881516150522241184),(542,623994625845568641070709915781),(543,1468220762757849094),(544,120959232352406),(545,14647012062339440762884),(549,14765260950),(550,139102650818719),(552,14765047940),(553,9408879933364500881543),(554,127008023134343),(555,1035945575865442438),(556,118211393142943),(559,14430101663),(560,1843357),(561,118210855846020),(562,1148557009375518903),(564,562980193548083220),(568,1013431976714305617),(570,4685909879623900373021),(571,38387564173810036329750559),(573,76773504871993854671634480),(574,450657931555789195922005999669),(575,563005483121025065),(576,1148544912465322129),(578,572008833413799958),(579,2576175536713659888926702904508444),(580,12282159236),(583,68727664648261),(584,140202430685341),(586,10671546500),(587,140202833617056),(588,1148545463832141990),(589,100615448502312),(590,9076843046387410665607),(591,963838496421363776),(592,16107044964),(593,131955757547617),(597,126458199507046),(598,563017030543646797),(599,10537320593),(600,4686036006804832821277),(601,1013427572224737344),(603,139646433460311),(606,126452293746774),(607,138546921832534),(608,572025878931218477),(609,86869875015710),(610,105561572687936),(612,12282224776),(615,123153758814294),(616,8456593494),(617,508967237811183693),(622,117660630089792),(624,126452159529060),(626,125352782102614),(627,131949851967574),(628,76170849589963034653532201),(630,14362312811),(633,8855446083207178076304),(636,563009333827641385),(640,8117513204985577775145),(641,135254360244371),(642,1139528361791193152),(650,139102583783488),(653,1044962121102794887),(654,292763115588919313),(655,62129588150313),(660,122060220711062),(663,123709488226454),(667,90169349832837),(673,1135030265091489948),(674,8154424698183241670709),(678,17614360195764928077464281604348329988),(679,1794203),(680,292764215100563473),(682,9335056925524334592086),(704,72544109479557728331432071),(706,1144031963700273247),(707,15101100189),(709,1013431975707672733),(737,7896071240446439505981),(740,121504558719036),(741,309519165997544756919495245870),(748,12282232967),(755,87969789296670),(758,1148557009375518910),(760,15436906723),(769,139104328851662),(771,571992890025435153),(772,100615448461398),(790,131952133980306),(809,14429708433),(811,15503908999),(812,9408979012007419551796),(821,901258132033129809411611992108),(822,74355948493304302285168775),(830,292758717542432797),(832,15100780691),(835,1135037413527748780),(844,103366375276596),(845,13503584177088541343790),(846,4169428067157797052452),(855,12282265652),(856,144296839149656702550584573363150118862852),(857,140200014766132),(870,9335178533711067709628),(885,4612194980715181809705),(899,11946795060),(919,16107888791),(920,131949717749847),(921,986391683225870493),(924,572025878931587117),(936,9297839136966555172918),(947,1153061708313116862),(964,83022322901044),(965,120960105054272),(968,1751958533056086060),(969,1823994134176776196),(973,3350793),(974,3318031),(979,3350807),(984,3252519),(986,1769972931565568044),(988,1783483730447679532),(989,123707272642614),(990,1819512527466643500),(991,1842030525603495980),(993,1085494518219407493),(994,123705862897680),(995,13825712261),(996,8389484636),(997,69825297080351),(998,139103322169537),(1000,97867273379892),(1005,3318087),(1010,16980386007),(1011,3318097),(1014,1013431426019229760),(1019,262472305979671133941301526556),(1020,127008492937414),(1021,47832447107091),(1032,131951194325124),(1033,963850593599782998),(1037,10737664016),(1048,21103644531929143198848045331077283846),(1059,125356272173108),(1069,15101255837),(1072,968361341596360756),(1075,274744319032999972),(1091,571992890360979485),(1092,4685909879623900274705),(1093,21104029996757999467943174895263260718),(1098,563012080190595089),(1103,9408979012556504358964),(1107,1148557009375043636),(1115,141304224317492),(1116,108314512900148),(1120,118207835955252),(1131,140754468184116),(1133,486444288650321940),(1137,1144049557564473396),(1145,1135030266232430748),(1156,132506655137927),(1167,864791743903596608),(1169,1031432077814243388),(1171,391848905400557599),(1173,16577429556),(1175,454900949786730537),(1177,16979828788),(1178,1134992872366907445),(1179,123709756670111),(1187,4686035998006323879967),(1194,88517128732700),(1200,292768064196567069),(1210,140203907621023),(1212,12617670708),(1214,1107991073731559476),(1218,292766964819165215),(1219,292766964819157021),(1220,123159665180736),(1221,123159665098806),(1222,69827377741886),(1223,572025878461472799),(1227,14161313844),(1228,508929300297293832),(1230,572025878662799391),(1234,1153061708313116883),(1238,68914084943339173848817693),(1239,2056412),(1241,34088551882774),(1242,391847256133115935),(1245,17114521759),(1246,69827377725500),(1247,83021986971678),(1248,1720453),(1249,2056325),(1250,1013428127349784711),(1260,1148541614803132575),(1261,247725470047789063),(1262,7932847631706153353351),(1267,127008023134358),(1269,100616052596822),(1270,562985690300915729),(1271,122060220391559),(1273,16107044928),(1274,88521222651934),(1275,4685936901221664596009),(1278,1843405),(1280,1153054010859290784),(1282,1004356049392238624),(1284,1153060608666992819),(1292,1802455),(1299,16980263069),(1303,14429716615),(1305,1679517),(1306,463926289976598566),(1309,963858837386477632),(1310,88521222914112),(1312,508966138030661649),(1313,123705595445384),(1317,106115154305160),(1318,9408911456361728368806),(1324,12953297032),(1325,118207634505758),(1330,238715522013962260),(1332,4169401061505434361873),(1336,571992890495352870),(1339,562979093835186205),(1342,571992890025443359),(1343,572010483352469535),(1349,32989040255012),(1353,34088551882790),(1362,8855464076159572877366),(1363,38388006967747942472499229),(1376,67627213692996),(1379,4169419059958408093734),(1381,4612194960923569856553),(1385,9408947493956786569375),(1386,69827377872958),(1388,9445881522749001547966),(1389,30240126844950),(1393,8117414157133750182035),(1397,1126035161940942995),(1405,932352885542494341),(1413,127557309071505),(1414,1761476),(1415,1153054010859307201),(1416,572024228724351007),(1418,391848905400533023),(1420,572024230469492830),(1423,4612194985665198825513),(1428,127008694296791),(1437,1148550411231420573),(1438,463926291318824992),(1441,77078319244940828349309135),(1443,1148557009375502556),(1444,1139548160517578940),(1445,572025877991710751),(1447,436884902009708561),(1449,132506252460225),(1450,69827377872990),(1453,292766963879632913),(1457,1310853),(1460,463901001746030614),(1478,8302034753246812422172),(1481,1148541615004549255),(1483,1108005919286091926),(1488,9445881522749001294014),(1493,963870386419851397),(1497,38388006918186353922916405),(1498,141302345474184),(1503,56631627399206),(1505,8781650092015765151889),(1511,140200551833772),(1512,16980386002),(1513,1153045214430208095),(1517,123708883902597),(1518,609136323133309965396133789758),(1519,12282232991),(1521,572025877991792671),(1522,9297978754048064987190),(1528,572025877991768095),(1529,72846562295392469364818062),(1531,463924641380319239),(1532,1153061709319733421),(1533,77380587633869427754893516),(1537,631425591586592153365460287678),(1538,572004985123282975),(1541,32989040254996),(1544,572017632325672991),(1545,292763116058705949),(1546,571992890830749727),(1547,14429716639),(1551,1144014365272825887),(1555,572004985794387999),(1559,1153054010859167904),(1560,132506722082952),(1564,292764215905869853),(1569,463926290647785513),(1572,4612194980714644938793),(1577,563012082002665501),(1580,9445881522749001416894),(1582,4685981958111746252841),(1584,12953313416),(1586,508942496047636512),(1588,454892702778236933),(1590,1134995077698977916),(1595,463901001410486280),(1597,463926291654434857),(1598,572017632325591071),(1601,16980263117),(1603,391843407506776071),(1610,7584178256),(1612,563012082741321796),(1613,138553766846531),(1615,572025879736918076),(1624,69822948237350),(1625,15503966423),(1626,12953313430),(1630,7181475876),(1632,4685936903971114770473),(1634,1026940575633997924),(1635,68725651284027),(1638,56631425687559),(1643,59380540940356),(1644,55531578957860),(1645,8523702366),(1647,69825297129531),(1648,15100780677),(1651,56631627014151),(1653,572025876515348512),(1655,108312969494662),(1656,562985691508899871),(1659,132506252222621),(1662,508966136890007593),(1665,118203875909655),(1667,571992889958408224),(1668,1135030266031128732),(1672,262463237633904823839481896966),(1678,981902380337037398),(1680,118211594346631),(1681,572008834085085206),(1684,56631627382820),(1685,8892402622299001897102),(1687,463926292258414633),(1689,1720525),(1694,139652339056737),(1695,563017030140698653),(1696,122408425186410819356295234),(1698,8228216242957416915008),(1706,1761413),(1707,127008492937366),(1714,127557309087877),(1716,463901001410486308),(1739,140752589545631),(1740,572025879736934494),(1744,1035950524204638342),(1748,1148557009308385505),(1749,16980385988),(1750,17614035657403322253988199937570218005),(1770,4685981958111477899295),(1774,1310855),(1786,563012082606833700),(1790,2576128491667288936085707345477676),(1791,59380540940324),(1800,1802373),(1801,7248584771),(1807,1108018014988288207),(1808,1148545463832297679),(1811,15100797078),(1814,572025878327336989),(1821,1153045214564843713),(1822,7637744768021773295752),(1825,1228933),(1832,1139548160517439645),(1833,144296838723723621971026709771024144056324),(1834,16979828869),(1836,1108003719927685270),(1837,16980304077),(1838,10671538321),(1839,16980304029),(1843,572025878461554743),(1847,1153045214563803169),(1851,1080994217999245484),(1852,436884901674221599),(1861,8449491560009442959410),(1874,1802387),(1875,15503909014),(1883,571992890495377430),(1885,1843419),(1889,83017289097266),(1890,9371954918371362455710),(1891,5152341173534926836467689682354326),(1894,1044962121103302792),(1895,436884902144081949),(1900,15100993695),(1906,140204713017569),(1907,562985691710398496),(1908,1144037465084321950),(1921,87421711614087),(1922,572025878662783005),(1926,87421241925768),(1929,562985691240456221),(1937,562985691710218269),(1939,122060220588179),(1940,454892702778335252),(1951,572024230469533775),(1966,69827377856604),(1967,463904850171043881),(1968,12282232979),(1970,572025879736934462),(1980,123705863176220),(1984,463926292795170823),(1988,572008833883758630),(1990,633902378359595182179548192902),(1996,508942496182009897),(2002,1157565307067269232),(2004,563012080190865453),(2006,17614340000011127101951973209923690502),(2009,262474118076930293647676858374),(2011,77380587633869427754893521),(2015,454899300049502253),(2017,123705862881296),(2020,4169256923773343604753),(2031,132506654990502),(2035,572024230469533743),(2038,508963389318815791),(2045,1144001726661034110),(2055,508960088569397265),(2058,864778549764063296),(2077,2576168108166656024956687278940204),(2080,12282224785),(2084,10738647173),(2086,127557308047429),(2089,127557309087879),(2104,16979828883),(2117,125908243038405),(2120,1008928926440464542),(2123,571987392802971689),(2137,990847447385677865),(2140,454896551404675113),(2147,16980336836),(2151,9408979012556504391863),(2156,864796144030818462),(2160,887268506998317097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2740172 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e406b834312d9 0x47428884ab06a6 0x2e601d801712ba 0x21c45a5849712e1) (w 0x6407f88fb092a 0x2e4488818b0832 0x144400580170956 0x17c4354017823a)) (q (w 0x74475340b991ea 0x52a05cc0b90242 0x251c27282fd066a 0x21aa05cc3f70172) (w 0x54c14c80df14fa 0x7cc082822d0136 0xfdc04088f50e22 0xffc21580cc81af))) (q (q (w 0xfdc04084490cae 0x18243018e10819b 0x5344a6809b0932 0x252c06b871103e6) (w 0xfdc05c80cd11ea 0x185400b803b0102 0x26e30a80170a66 0x185405cc533002d)) (q (w 0xad472e882881af 0x139c70889bf1826 0x253408685ed04f6 0xe4476740f7826e) (w 0x3de1a8816501ee 0xd4407b89870985 0xfdc04d8615002e 0x388407a40f7819a)))) (q (q (q (w 0xc745198a270e02 0x3344a683f701ee 0x434569801081ef 0x3040ea8a930722) (w 0x1c241fb809b0b8e 0x5c08f869f06c6 0x30e426140c18c2a 0xd0c273894d0182)) (q (w 0x250407b894b06a6 0x30604d80cd0076 0x5140a484451a55 0x5a424880ff1a3a) (w 0x2612081c69f06d2 0xc7408184c302be 0xd0c27383630182 0x250407b894b06a6))) (q (q (w 0x26c30a8017129a 0x14cc1fb80cd0076 0x1272060c615002e 0x1c0407a8409041e) (w 0x289c8388e550dee 0x2ecc4a582ef1466 0x185400b814308ea 0x3041ce83f7019a)) (q (w 0x185400b85330136 0x5fc20d804a8137 0x3de3b8825a8183 0x3dc25f835f0685) (w 0x13944a680070d76 0xc7401d80cd0102 0x3de04d84c50182 0x3da081c035045d))))) (q (q (q (q (w 0x3de30a80170a66 0x131400781211299 0x26c07b80d705fa 0x26c066890a801f) (w 0x6f40ef40f781ae 0x212c53b84b10346 0x2041fb894114b2 0x3c07b803b019a)) (q (w 0x8ba085c2e301ae 0xb4c3bd82f903a6 0x3e243498fac821b 0x31f40888099008a) (w 0x31844358585075e 0x25144a5810d03be 0x33404083f71282 0xc3c08580f70076))) (q (q (w 0x1d3c30a80170286 0x23ba007c0d7001e 0x23d207bc90b0242 0xec0668081036e) (w 0x26c06b800f01ee 0x38422f83c4801f 0xb2c78188108137 0x2b8c2878b3b006e)) (q (w 0xd040bb8935026a 0xa540dd403782ea 0x32424a89b30856 0x33643289f501fe) (w 0x35e1be8343122d 0x244c43280cd12ea 0x245a066c4011236 0x219406689751fda)))) (q (q (q (w 0x10042f5822b1236 0x107c64c8916819b 0x211414e85870ee6 0x153207bc4011ef2) (w 0x3dc2348c690186 0x8ac066825501a2 0x244c48d84010bd6 0x29a066c2e30286)) (q (w 0x34601d816f0686 0x3fc0e48cc70581 0x30c0a18153024a 0x1ac207bc3531816) (w 0x3dc1f78ee70496 0xaec01480d10186 0x50c60589271516 0x2e4066835305c6))) (q (q (w 0x336299800b005e 0x31a406186b11365 0x3fc42b8c0b0192 0x2c0ba8279006e) (w 0x249c7df88790a66 0x13b448c8983071e 0xb8c0a180b9019a 0xba40054037805e)) (q (w 0xde29980370173 0xf9c0a9839b0bcd 0x754016829907de 0xa41938e530776) (w 0xefc54584e70346 0x2040a18353066a 0x3efc2f58bf7128a 0xec27282e31216)))))) (q (q (q (q (q (w 0xa60078037097a 0xb8c7df814305cd 0xfa41a081e4805b 0x107c0af839b0de2) (w 0x289c287886b09ea 0xb4177857b085e 0x242c014894b0332 0x13942f58bf7128a)) (q (w 0xdc25e82e30076 0xb7c1124029801e 0x1b2c3b382990722 0x6e4269865f0d12) (w 0x1734138857f0b06 0x252c3b8825f0aa6 0x68c0d784d5033e 0x61c6348d111052))) (q (q (w 0x21ac0a98a3b0316 0x12c42586bb1fda 0xf7c060800718c2 0x13942f58bf70052) (w 0xdc4a68945097a 0x50c171803b0102 0x126c07f4029801e 0xf406b402d820a)) (q (w 0x414299800b147a 0x246c47789190802 0x2040178029001e 0x2e4c6d0846c806f) (w 0x14cc00583eb09d6 0x674480832706c6 0xbc014800f120a 0x12e01b80810076)))) (q (q (q (w 0x216415a803d10a9 0x40a060c2dd1f86 0xf60408327007a 0x75418185d51499) (w 0x203c34d84390c3a 0x17ac02487bf0d12 0x258c4c08cf10556 0x3360a988771066)) (q (w 0xf406683351359 0x9cc14c82bb0182 0xa41f483ef0722 0x54c1a9803b005e) (w 0x3b6403e8017005a 0x3c01b85330016 0xfe4080403d8096 0x306040804b8776))) (q (q (w 0x1f442b8fc91069 0x25fc299800b05ba 0xb40a980c1064e 0x3c01b803d0666) (w 0x262a01bc02f0052 0x2a01ec905067a 0x6600c80cd8a66 0xde01b8029007a)) (q (w 0x2fe41c485f1219d 0x155436680f5168e 0xe4462c8ad91742 0xe1c42583511d9e) (w 0x242c38682670eda 0x28143b5403d8e42 0x384434486c10aa6 0x5ac1ca86090092))))) (q (q (q (q (w 0xe44414817110d6 0x304c76782b5055a 0x171c192884b06a2 0x2cf44a581990e42) (w 0x54c2f584e7066a 0x30401684e5064e 0x2514485803b0102 0x2534386800f097a)) (q (w 0x126014803711ea 0x30622b84f308cd 0x61c060809311e5 0x29642158e11005a) (w 0x1c40982cb0d76 0xf7c0a0804d034e 0xdc4a688f50092 0x1fda014c00f0052))) (q (q (w 0x124c2ca858f024a 0x26f44c683e90c96 0xe741a981430436 0x1e04193815a806f) (w 0x5d407f828b092a 0xbc3a7803710ca 0x2c5a585330102 0x27a01bc0290a66)) (q (w 0x2f8c4318175126e 0x26f41b184eb0aa6 0x23bc0ce83531202 0xa4299800b006e) (w 0x14cc05c40378076 0x389c0054037806e 0x246475b85330192 0xbc1998c0510f2)))) (q (q (q (w 0xccc602887918c2 0xbc0148081006e 0x126193804a806f 0x4c42cc8d99122e) (w 0x14cc00580170102 0x12e01b800f0052 0x199c2ac8dfd2075 0x26f415082ab072e)) (q (w 0x50c1f783e90436 0x20e440c886f0e2e 0xdf40258be310e6 0x2c16e807d1db2) (w 0xb40a98533002e 0x6401b80290076 0x221c43c4017806e 0x2c16e8ed910ae))) (q (q (w 0xdc01489190a66 0xdc00c802f002e 0xe9c25a80b6802f 0x302c4c68ad50cce) (w 0xe7401d89410436 0xd4c38b894505c6 0x21ac07d884a8033 0x25040a9835d182a)) (q (w 0x6447a803b005a 0x2514014814306a6 0x6600780171286 0x302c33380b7074d) (w 0xd7c04e898f0b36 0x2504630884b10d6 0xb8c01d808114b2 0x242c0148717128a))))))) (q (q (q (q (q (q (w 0x252201bc0170032 0x292c2c28d990092 0xdc47a83f10102 0xa43a780191216) (w 0x6600780171286 0x7468e84db07e5 0x41c451381671292 0xbbc3458e551466)) (q (w 0x78412181910382 0x252c4a1802905c6 0xde00780170032 0x44424281af022d) (w 0x21ac2c28d1118d2 0x127c52c8c611096 0x7845fb80371216 0xec04089410bd6))) (q (q (w 0xa43a7814305c6 0x640078943128a 0x1324435400f802e 0xc944258029110e) (w 0x3c19980811296 0x173201bc0170032 0x4043048e110aa6 0x61c2c2882909aa)) (q (w 0x242c24f80131496 0x2040168153006e 0x644a5800f0666 0x3e014874f002e) (w 0x50c47d82691221 0x35140508528802f 0x21944fa8c168033 0x23bc782899d108a)))) (q (q (q (w 0x219452d80188053 0x6627d89c11906 0x2142007c251001d 0x3c421884513ee) (w 0x24445b488ee805b 0x395400a4037801e 0x218c44389471086 0x32400783151d6e)) (q (w 0x36c072801d01c2 0x25c45b482fc8093 0xc5428880370092 0x3b1201bc0c9001e) (w 0x10ac70884670972 0xdc024c4491966 0x36c07280e1003a 0x11f201bc3150202))) (q (q (w 0x5400b802913ee 0xc54007816920e2 0x5e06d80ff032e 0x11d41a88b4f1041) (w 0x6448c4029801e 0x63c78281370052 0x65c07f8017005a 0x1bc00e807f01b6)) (q (w 0x20da00bc03700f2 0x25c417e84c504c2 0x1bc00e8197002e 0xdc030807f00f2) (w 0x5e00783150a22 0x27dc05f8ea712a1 0x5c47b84cf121a 0x3ba200bc00f0a22))))) (q (q (q (q (w 0x34cc0084019862a 0x39c38984fb1cb2 0x1c4c0738019172e 0x3a00bc209002e) (w 0xd2416d40198a3a 0x8fc06588310e3e 0xb8c1d789db0626 0x7d2014c00f0286)) (q (w 0x3c03c801d032e 0x355400e402d8e26 0x65c00e403781b6 0x78c436404b80f2) (w 0x3c267895111ee 0x310c1d7886e809b 0x2c3203ec00f1ebe 0x1f447c811b083e))) (q (q (w 0x3a03ec00f0076 0x2a2a049c68b0146 0x840ee81a510ce 0x1f44bd84c305fa) (w 0x8600783150a22 0x3f412680610421 0x5fc4188a8b0466 0x214402280c90196)) (q (w 0xa41d79097090a 0x25a42c68111133a 0x84438897111f6 0xf7c2888143009a) (w 0x860078315002e 0x195c02580490039 0x8618a8021032e 0x15fc50082490545)))) (q (q (q (w 0xc5405d8b530efe 0x12600b80210316 0x271423186f3025d 0x14a4824852f015e) (w 0x26cc2bf80c90b16 0xa41d7898f10a2 0x62c049887112d2 0x5438b804903be)) (q (w 0x843e6800f062a 0xc0447d404b802e 0x77c02588fd10c6 0xc5400a87170092) (w 0x5c01087cd001e 0x25c41c182fc8097 0x54025897b0986 0x1f3400783150a22))) (q (q (w 0x25a00ac0170042 0x5c5a989090f86 0x12e5948367032e 0x279c2bf870117b9) (w 0x26cc0ea80c91aae 0x136224870f1526 0xebc43786eb10f1 0x70c1d6841f009a)) (q (w 0x3c18a804b03be 0x2ca41b380170f9a 0x4382026c021002a 0x70c1d688f9154a) (w 0x13413e87170092 0x3c18a801707be 0x8400a8b2906ce 0x139420f86ea8093)))))) (q (q (q (q (q (w 0x12c0ef81c3075a 0xd9c02481f705fa 0x842e380151652 0xf7c18a8511001e) (w 0xb41094015802e 0xc3c27d81a11c86 0x22a00ac01501ce 0x28cc3e380111cba)) (q (w 0x25bc62189648043 0x396c078402d801e 0xec00a802d0093 0x2144621884e8097) (w 0xec010804b1e0a 0x117c0708017001e 0x11741e14021802a 0x16d4824852905b2))) (q (q (w 0x18fc04d80110dea 0x38418a800f031a 0x5422f801702e6 0x431c72d80108097) (w 0x222026c01508be 0x1344818f050982 0x23e447d811b083e 0x5c1ef81430042)) (q (w 0x12c0ec8015026e 0x310c4a7404d801e 0x12c02688f712a2 0x844a8404b801e) (w 0x8600b81df0126 0x13ec08386030a01 0x240c00a845f001e 0x12bc075801c809b)))) (q (q (q (w 0x210c2bf904913de 0x23dc0268f051b32 0x12c0ef802111f6 0x5c00a817301c2) (w 0x310c01d84e48043 0x1444010897105fa 0x3847538315001e 0x5cc5ef8209002a)) (q (w 0x20e200ac017002a 0xbc43c401780c6 0x4e2010c01510d6 0x3c01684ab1886) (w 0x5426e402d802a 0x3240be844a8097 0x26cc414854505de 0x15442088b1512c2))) (q (q (w 0xb8c00a800f0736 0x10bc1dc90b8809b 0x54007894b1282 0x2d8c636407d8076) (w 0xbc274893502d2 0x3c01d802d00fa 0xccc025804d0042 0x324220402d802a)) (q (w 0x252c4d982ef0af6 0x13b460283af0052 0xafc4a64029802a 0xa4025c5331296) (w 0xa61ef800f002a 0x1140ed800915b5 0x31a417f835b0186 0x212c0d590b900ee))))) (q (q (q (q (w 0x50c01d842f0272 0x252c1718015001e 0x13b400790970a66 0x12c0148021002a) (w 0xf7c00a8333001e 0x43c1774009805a 0x1c41c74029802a 0x13b460280210052)) (q (w 0xf7c24f85050016 0x12da014c00f002a 0x2c24f8029067a 0xccc01683df0012) (w 0x2b44854009802a 0xec4a04029802a 0x242c1a990b9005b 0x24299800f002a))) (q (q (w 0x11600a85c71316 0x3a2c0ba84350bcd 0x11fc1cd89410986 0x242c014833106a6) (w 0xa6171800f002a 0xcc2c38923109d 0x25546ee8105003a 0x68c00180b30186)) (q (w 0x11fc1cc83931516 0xcc458a8353077e 0xe171800b001e 0x3fc08280792029) (w 0x12e602886502ea 0x13600584611089 0x1342348dad047d 0x50c4da82550756)))) (q (q (q (w 0xa400182e3190e 0x3c0f680450016 0x248c487404d8012 0x10cc05880310066) (w 0x41448b80c9202a 0x21940ba897501fe 0xc025891b009a 0x7b4171803f0052)) (q (w 0x1140058009001e 0x23bc23f81068007 0xe004800f0006 0x3a014c0150059) (w 0x1c014c0290866 0x11600a899d0067 0x862025c25303e1 0x1ccc6a08d1d0952))) (q (q (w 0x10cc27c83410cce 0x28cc4a08c432172 0x212c38b81430076 0x12c3da88090f7a) (w 0x544a290971e0a 0x114435800f007e 0x21ac0b98033002a 0xce1ef8015008a)) (q (w 0xca01fc03b10dd 0x33dc42540338a66 0xa44a0894900c6 0xf7c00781430076) (w 0x544a280330016 0xfc67b80168053 0x3c0a181df050e 0x3014019800b07be)))))))) (q (q (q (q (q (q (q (w 0xa1c4b940178052 0xcc005801710e6 0x29a00bc029180a 0x31420a40458076) (w 0x50c234823f0186 0x11400782e3190e 0x2c0078433180a 0x154c2bf84708097)) (q (w 0x12c3e48cdb192a 0xcc005818b002e 0xa3c0e340178052 0x12e0ef877f161e) (w 0xb0c1b5849710b1 0xd0420382d7059a 0x12c3bf90b900c6 0x50c4da839103be))) (q (q (w 0x2c0c583df001e 0xc00b80290066 0x10ec00d40298012 0x1dfc143887b0037) (w 0x12ec008404b8316 0x1ddc2b585611c76 0x26044ec85b1078e 0x6a025c04b10ee)) (q (w 0xa44bd89730eee 0xcc005818b0096 0x6e0048003002e 0x5c0c58497038d) (w 0x2c007801b0866 0x5e00480030066 0xe0200dc0151316 0x6c0838cf7018e)))) (q (q (q (w 0xc004872b001e 0x41a001c0171202 0x2400b80030866 0x8dc4a44003801e) (w 0x9d200bc0150013 0xd3c20f84a90236 0x3d40888c1114fe 0x28cc01090b30a1e)) (q (w 0x3c217857b144e 0x20a482080208037 0x6c4258019110e 0x252c001830f0026) (w 0xec09c874f002a 0x4e00a800b1296 0x3c02384650079 0x2524009894d002a))) (q (q (w 0x54005894b0006 0x2fec22087848027 0x395451989af0c12 0x7a200dc03b0af6) (w 0x2c643aa87b10d7e 0x299446d86e90f72 0x6ac001830f1e52 0x49c12b4029801e)) (q (w 0x29a412382b30106 0xec4014814f1052 0x50c088858d0132 0x242c0d589450006) (w 0xa600a800f043a 0xa401080df1969 0x6c425821d1216 0xc007803b0272))))) (q (q (q (q (w 0x1aec00a800b1296 0x46c255401b8e9e 0x3d420f813908a6 0x4f4287803b0e02) (w 0x540078a271466 0x253400182ef0af6 0x4c00a894b0036 0x6c4a682bf043a)) (q (w 0x252c007800b0026 0x1409c4013802a 0x84401081ab079e 0xc00a800f0c0e) (w 0x25341e88424800b 0x1840278329000a 0x740348a431052 0x3437b87050c12))) (q (q (w 0x1a045138167135e 0x15b400181810b0e 0x5425982b11296 0x4c2e38017001e) (w 0x36ac8458bd0800b 0x20a40bc90b30272 0x3c44380190042 0x212c1a8894b0ada)) (q (w 0x5400984b3000a 0x8ec1648020801b 0x14425800d129a 0x171c25980170562) (w 0x252c001800f0026 0x2d3c0074005802a 0x1f1a006c00506a6 0x1824009c42b15f6)))) (q (q (q (w 0x20a40be807f01fa 0x544258003001a 0x5fc4f580fe801b 0x34425890b0006) (w 0x3a006c00b002a 0x1400bc02d08fe 0x342e383f11216 0x5a006c0150006)) (q (w 0x1a00bc005002a 0xfc400680051e0a 0x6e00a80031216 0x5c00d8c490059) (w 0x341af8015001e 0x4c3a84005800a 0xc3c03f80fd01b2 0x334002400d82fa))) (q (q (w 0x3e9430384b68027 0x25fc0878a010042 0x15bc0c08005005e 0xbc41a800f055e) (w 0xc009800d000a 0x541778005005e 0xb942098998802f 0x3c1c78ce10356)) (q (w 0xbbc002802f0006 0x3441a401b802a 0xbbc00b80130036 0x140178003002a) (w 0x30bc0cd8010801b 0x11200ac7730876 0xd4c416801796b6 0x34007847f0076)))))) (q (q (q (q (q (w 0x214054401b8026 0x337c437849306ee 0x86c58889bd0752 0x177c4b3857f0e2e) (w 0x15bc00d84f1002a 0xec42789630302 0x11fc1a983df005e 0x3400780050026)) (q (w 0x1c143368a428037 0x1424172801d0dee 0x15bc2c384350d02 0x11fc1a980168053) (w 0x5e009800f001a 0x338403f82e51485 0xc0148017105a 0x2b2c1c8801308fe))) (q (q (w 0x9b4007800d0036 0x3c1ef800d0036 0x176403c801c801b 0x3de400bcf61020a) (w 0x36001800d0026 0x12dc06f88870041 0x62403f801501fa 0x25fc00c84eb106a)) (q (w 0x34002802f1232 0x66009800300f6 0x48c33e8ceb06ed 0x26f41d4855d00ca) (w 0x6e1af800f013a 0x1d942d189fd0021 0x60c400866b0e2a 0xe441cf82a50f22)))) (q (q (q (w 0xfc79182c9072a 0xbc15d877312ea 0x100400d81c70e1a 0xd7c009838100f6) (w 0x3c002800d0032 0xd7c1c084a10006 0x66006800f0032 0x84402080c30055)) (q (w 0x2b1c1fa892f076e 0x3c0d583510562 0x5e0c580168037 0xc1c7801b1232) (w 0x4c0068005005e 0xe5c20b40058032 0x2744de83a900ea 0xac4565835f0286))) (q (q (w 0x17c02a401b801e 0xfc00d81c70b62 0x31941c882c902a6 0x1aec0018acb0562) (w 0xd7c00c80130702 0x66007800d000a 0xe0400c80170801 0x3c001800506be)) (q (w 0x52001c013001a 0xf4a002c18909e2 0x16347c4400d8afe 0x330421b8459007e) (w 0x41c270839d03ba 0xc0aa8a1904f6 0x113c281801c801f 0x238a009c70f08aa))))) (q (q (q (q (w 0xe14728401581ce 0x1c1418240178006 0x660018385144e 0x5e2bd89af002d) (w 0x3e6200dc00300b1 0x2f41cd8fa90352 0x15640844021861e 0x8244a4402989ee)) (q (w 0x33ac1628e668057 0x3d72016c7171a0e 0x2f942e440338aba 0x1cac0fe82fd0a12) (w 0x1c4c00a403d8006 0x172c67e40158006 0x218420583bc807f 0x10600184fb0a12))) (q (q (w 0x361ce800d1319 0x10fc06a87a70fb9 0x1a5430b82eb199a 0x1ac6608a71062e) (w 0x18b2023c39d03ba 0xc070816910c2 0x15c3a983108097 0x164485404d8dd2)) (q (w 0x173c371404f8006 0x7fc146828317e6 0x137c48484451fbe 0xc18240558d42) (w 0x166001830880af 0xc3202fc003060d 0xc0d940638006 0x1a600182ec80cb)))) (q (q (q (w 0x1962035c00306e1 0xc34c40718006 0x1e600186ae80ef 0x1aca03ec003081d) (w 0xc38340838006 0x22600183d4810b 0x229a045c0030fa1 0xc45b40938006)) (q (w 0x26600188b8812f 0x211a04ec0031181 0xc46b409f8006 0x28e001841c8143) (w 0x3a2053c0031255 0xc4bc40a98006 0x2be001889e815b 0x552058c00312f9))) (q (q (w 0xc4cb40b38006 0x2e6001832e816f 0xdca05dc003084d 0xc17840bf8006) (w 0x30e00187888183 0xdba062c0031265 0xc0ae40c78006 0x1b6001806c8197)) (q (w 0x1ca068c003037d 0xc12040738006 0x35e00181b081ab 0xa9a06cc0030571) (w 0xc09d40e98006 0x37600180dc81d7 0x64a078c0030501 0xc19640f78006))))))) (q (q (q (q (q (q (w 0x3f600181fc81f7 0x21a081c00305e5 0xc02840878006 0x1465b180d28007) (w 0x2b541a38357056d 0xf5a069c115131a 0x1343ac83171a06 0xb8402b404d83ba)) (q (w 0x4261ce8f64820f 0x42e154829f0f79 0x12744a18cd71281 0x196c36986d5083e) (w 0xdd437b870109f6 0x6451380170a1e 0x5e01d857b0142 0x8041c582350129))) (q (q (w 0x28bc03789dd031e 0xce40e780c08033 0x286404e81190472 0x131c00c406f8076) (w 0x1bc00e80e50252 0x9ec0b68d5509b6 0x9ea00cca190ace 0x6600c8a19039a)) (q (w 0x1d3c60f858d1319 0x2540068862812b 0x21941d7804c801b 0x21c2006c00d01fa) (w 0x3600688fb133a 0xef2026c12d0209 0xde204aca19039a 0x30546aa8463071a)))) (q (q (q (w 0x30471688388183 0x150404e8a190aa6 0x13ec0ac8d090a9e 0x2e4026409d9432) (w 0x3422a80130176 0x286427d83bd012a 0x3f44ce8864809b 0x136059804d013a)) (q (w 0x12e43708217031d 0x1fe40358743020a 0x113c00180bb0172 0x1c3c22a80130d42) (w 0x134513827b0032 0x17a001c4fb1432 0x196c05983411412 0x25b466b898d182a))) (q (q (w 0x163420f872f1d4e 0x21dc1ce8b0d02be 0x258c48089170f0a 0xe01d874f0006) (w 0x1142009ce1f0021 0x146c7ef801f04f6 0x1ee44a184430c72 0x7540ee84ef1a46)) (q (w 0x20a41aa83450536 0x154460a8a7d1f12 0x664a2815f073a 0x2c2c02980ad19dd) (w 0x13bc0558341045e 0x63c0478c1505aa 0x40408280eb1756 0x64040832706c6))))) (q (q (q (q (w 0x2634059801705de 0x21ac2c2839d02be 0xc47a890b1292 0xe00580bd0e9e) (w 0x35544f3804110a1 0x27a00bc0e109f6 0x5b4070809b0df2 0x10ac24a40198076)) (q (w 0x18e42778e5d08de 0x2224414801f80fe 0x14da020c0471286 0x5c424a808d01a2) (w 0x14408080eb02d2 0x11e040832706c6 0x6447a89490082 0x644854041826e))) (q (q (w 0xe00580030082 0x14240768ec71e4d 0x1c4c6aa8d21003a 0x3422020c4fb0e9e) (w 0x1c4c5cb844d0782 0x10602084fb01e6 0xa026c0d100b1 0x21aa029c74f002a)) (q (w 0x1cc60a8047808e 0x1ae03e83411292 0xabc06f8f0d1051 0x30541f7803110d6) (w 0x2141a0806b039e 0x1cc034807900fa 0x22402f40318076 0x3a41e4831f03d6)))) (q (q (q (w 0x14c018406b80d2 0x5448540318006 0xe3a780030062 0x5ac018c0e5006d) (w 0x4b405340378032 0x3ba029c0ff1cb2 0x36c04c801d025a 0x13ec1de805301ca)) (q (w 0xde01b8b0d1432 0x397c438815914f9 0x3400780b318ba 0x3b1c6ab400d8562) (w 0x3e50c84fb0e1e 0x1d3c007800d08f5 0x3600180370562 0x1c5c69f8109002d))) (q (q (w 0x2ca007c0490166 0x3c1428049007a 0xc4006400f89f6 0x3eca006c003001e) (w 0x3e240bd82ad019e 0x29fc24281111baa 0x3e1ce858d08ee 0x2514007842d10d5)) (q (w 0x23d41ce900f1052 0x360058003001a 0x1d642e686bd1581 0x5642c68c7d075e) (w 0x6401d890f10ca 0x243c18580b31cbe 0x2c3420f8a190aa6 0x242c48688ef0076)))))) (q (q (q (q (q (w 0x104006c003001a 0x21ac304806a801f 0x327c60a80f70166 0x1cc03e834118ca) (w 0x242c00bc03b1282 0xe001800d001e 0x3605680d70039 0x72001c01b0005)) (q (w 0x142475280f5088e 0x3e1b18e1107f6 0xa00cc2cf0021 0xbc05940038a66) (w 0x15c11a81ce803b 0xc682980cb03fe 0x9ec7ef844509b6 0x1bdc37c85091382))) (q (q (w 0x108c00940378076 0x1424287870109fa 0x1c0c6b280308027 0x3f7c2228e1f09b6) (w 0xec01b801304f6 0xbc48c40138c72 0x2d8c0968e108063 0x10604281ce806f)) (q (w 0x14e01d813912c9 0x2a035c2070775 0x23610480038006 0x14a047c03b1282) (w 0x21ba04ac08f0a22 0xc07d8be305a2 0x15466240998076 0x3aec31c89fd0862)))) (q (q (q (w 0x2fc4437803b02ea 0xc3c1ce821f12ba 0xc04c80fb12c6 0x26e01d8095011e) (w 0x23e476c8be310dd 0xc07d80950136 0x3e2047c03b011e 0x1f944a440958412)) (q (w 0x121a04ac0950137 0x3c8c2c981b503f2 0x19344c680030b8e 0x824425409d95aa) (w 0xc16e839d1e46 0xc1048046814f 0x25405980a70056 0x51a023c003061e))) (q (q (w 0xdec2568a71013a 0x12d4326814303ba 0x9141ce898d15aa 0x41a04ec08f0e2e) (w 0x82c53880a78346 0x34c1f1834103ae 0x91404e802d022a 0x1c5c0238ad50c9a)) (q (w 0xc3c1ce80950166 0xb604781430006 0x2cc04d8209046d 0x13ec01e40478b8e) (w 0xf647a885b11ea 0x172200ac74f0029 0xf403480d506f2 0xb6001802d008e))))) (q (q (q (q (w 0xb6016808d009d 0x206a01ec4610005 0xd641f4815302c2 0x309c017883910f2) (w 0xcca023c02d073a 0x256288886317c6 0x2cc2a983411379 0x25401780d500fa)) (q (w 0xb44023c02d008e 0x2fa01ec003007a 0x1a407b80dd123e 0x1c5c4328b4b01fa) (w 0x6c28a80b305a2 0xb401e85110006 0x171c28280b2807b 0xd0402f409b8a22))) (q (q (w 0xc2308046813b 0x1460ba8050808f 0xa023c003008e 0x26e023802d0136) (w 0x34a2055c01b10c9 0x1e4c0d6820d004a 0x32c43df87bd0fae 0x77439c81ef0ff6)) (q (w 0x17ac7c0837b095a 0x2b638b802d011e 0x4205cc01b1089 0x27f431c843100aa) (w 0x6c75d81751222 0xce333803280ab 0x15205dc01b1225 0x3f45a580ab015a)))) (q (q (q (w 0x26c016803d0006 0x85201ec0470286 0x35202ac5eb0e72 0xdfc254807b0fda) (w 0x1f2c5aa802900aa 0x50c0018599047a 0x23c01680330176 0xa402880aa8053)) (q (w 0xc01e84610172 0x73a014c09b008e 0x4d4081805704c6 0x10402c402d8076) (w 0x641fd40338076 0x2045da800e8033 0x3aec4fe801909d6 0x3e01d832709d6))) (q (q (w 0x66014804713e5 0x1c140ab809d1829 0x15b405485091096 0x6435d80030412) (w 0x1eec00140298076 0xa601480b2807b 0x2cc00187e510d5 0x14400140298052)) (q (w 0x154c5e940298052 0x10347ae898d0b86 0xe7404689410cba 0x1aec014872b0f02) (w 0xc3a783df0032 0x62014c03d0076 0xa400a8029002e 0x5410484b2802b))))))))) (q (q (q (q (q (q (q (w 0x1ea403240178006 0xfdc09f40298f22 0x1c140e2403d801a 0x212c0c2803d005a) (w 0x1a243458aa71286 0x86c19585530682 0x251448e80031eba 0x250432e80151216)) (q (w 0xec00b8019011a 0x5200bc01d002b 0x29c200ec0170132 0xa437680011f66) (w 0x37f42478cd90bf2 0xd1c1ab864d0d26 0x3d7410d8ad5131a 0x42438b80150cba))) (q (q (w 0x741ce80170032 0xd1c737803e8053 0x15fc2c78f9907da 0x2b544c680750d26) (w 0xc1ce80290562 0x1aec1ef8781002a 0x1d3c00b872b0032 0x2f9408780948053)) (q (w 0x2f40148aa50436 0x6435d80150006 0xa601d80170e56 0x9400080270121) (w 0xf8436584d70842 0x1f5c3f8879d131a 0x33640fc87bd1116 0xc2e38df5197a)))) (q (q (q (w 0x3f9c5f18357068e 0x5400b865d0e2e 0x68c03b40018032 0x3cfc1a08001004b) (w 0x19747ae8e130436 0x5c38b8019003a 0x7a2000c02900e6 0x9743dc87b1004a)) (q (w 0xd1c6838c9b0a3e 0xac40a883ef0682 0xa418780730002 0x5c39580150032) (w 0xec07d80018076 0x2e408780aa803b 0x2ec07e8aa71696 0x5c05e80150006))) (q (q (w 0x1f4000801d0032 0x5c00e8c9f0682 0x118442740018032 0xe6c2998f23129e) (w 0xe000803b09ca 0xc43780510635 0x13944b3831500a6 0xec47c80010076)) (q (w 0xb8476181008007 0x3417e805d00be 0x261c006c3410002 0xbf4261831d0736) (w 0x2cc0178001018a 0x34405b89c0802b 0x5e0408101137e 0x2cc00a802f026e))))) (q (q (q (q (w 0x442db80a2802b 0x1db404983cd04f6 0x40e5401984ce 0x57c00683e8803b) (w 0x417e80170736 0x130c789831c801b 0x133c00082d108c2 0x400a82fd001a)) (q (w 0x5e3da801c801b 0x3429982dd0015 0xde41a18854803b 0x2c5479182e1001e) (w 0x1f12012c72b0736 0x41443b8839112a 0x1cac040800f05a2 0x74299800b004a))) (q (q (w 0x96001800d002a 0x2c1a1800f1201 0x9400e8be50a66 0x3400180150e56) (w 0x122420280b08007 0x4034804d00f2 0x3b32001c00307be 0x2044fe801106ce)) (q (w 0x246a006cebb07ee 0x4001800f8036 0x171c0018988802b 0x7600d8015062a) (w 0x4475282cb1861 0xa742d685a30ba2 0x24343b983eb064e 0x744f9801b0006)))) (q (q (q (w 0x5418a8007005e 0x18a003c0010006 0xd0c6ff83410346 0x243c00689110cba) (w 0x242c018803b0006 0x1c00e8003121a 0xe00d8015062a 0x2602003c34d0769)) (q (w 0x36000895b0256 0x252200ac31500a5 0x15ec3b68a190e62 0x339c21f401d8142) (w 0x31ec69787db062e 0x28d443582050736 0x251418e801902ca 0xc0ee84c51292))) (q (q (w 0x2c00d802f0002 0x250a00cc0b3062a 0xbc00189490026 0x2cc00e83150032) (w 0xc54199800d002a 0x14cc2724013801a 0x5a00ac0010076 0x20a200bc3990726)) (q (w 0xc5c11180c9095e 0x17ac0ee8a35002e 0x65200bc003128a 0x111482981ff0506) (w 0x5c25e86391fbe 0x4425484db0d4a 0x1cac26281671466 0x4001803b067e)))))) (q (q (q (q (q (w 0xcfc25180150a66 0x10a469784bc802f 0x20a43338719003e 0xabc435873b0e6e) (w 0xfbc4c3867d0732 0x170c0b2855b07d2 0xc5427384d1063a 0x540a180010006)) (q (w 0x4262800d0016 0x340098017019a 0x262a009c01b0016 0x4e0068013062a) (w 0x35544dd806f0695 0x5600184fb067e 0x188c21e80971f19 0xf6c144818f08de))) (q (q (w 0x38444e184fd025a 0x252419089c116c6 0x38c07380c3179e 0x2c401980850072) (w 0x6c041807d00f2 0x334001870d00d2 0xca006c013001a 0x4e03e80f1006e)) (q (w 0x58c41b82170765 0x604063855103f6 0x246c1498681038a 0x3aec4fe80110036) (w 0xc0008079120a 0x38f436b83ba802f 0x365c03f801f1ff6 0x21ec3e288371cba)))) (q (q (q (w 0x21641ac898713da 0x253448284b7002e 0x82403c891b0022 0x260400d89fd1d76) (w 0xc000800d006a 0xd9c14883d8802f 0x660c08ebb13fa 0x212c4ba898710d5)) (q (w 0x2401584c50b86 0x6c00685c711ea 0x132a004c001062a 0x1a1c22d86e10452) (w 0x2d0c4d290d90a16 0x144ba81830d4a 0x16b41b3801b0ee6 0xc75d89fd0022))) (q (q (w 0x1ac24a40058076 0x20cc03f8e5d0902 0xd644c3887713da 0x1448b890110aa) (w 0x44004802f0166 0x6475d801b13fa 0xc00b8315001a 0x176c1fe40058076)) (q (w 0x2f6c0458bcf01e2 0x354019808500b6 0xc54002806900f2 0x3400b85c70032) (w 0x1fb43c540058006 0x401a80788013 0x3e000800e801b 0x21640598895106d))))) (q (q (q (q (w 0x1aec02580490ca6 0x21ec0028d3d0002 0x141588e790002 0x44ad89050006) (w 0x1e6c0338204802f 0x10c21f87dd0fb6 0x31dc63d8d2f0046 0x13440ee8d69146a)) (q (w 0xec000800309ca 0x1a245a480b4803b 0x1c8452082c70cb6 0x180c218401f8006) (w 0x7c414848102e2 0xfbc1f683410722 0x2cc21782ef02ca 0x1c2418a82b10d76))) (q (q (w 0x1204008401f8006 0x29042488a331052 0x7c1a1865d0b86 0x39e4261801d097a) (w 0xac41ef82fd09ca 0xec0008003062a 0x5c002800b0a66 0x27c1dd83f88017)) (q (w 0x1f200bcaeb03f6 0x5a00ec3ef0682 0x1c8418c80af040e 0xec2f8870d00d2) (w 0x1a400940178006 0x1aec00b80138006 0x150c8488c02802f 0xdc4e18bcf0112)))) (q (q (q (w 0xcc042829719de 0x36403e806d002a 0x1c3400b80790106 0x140058069001a) (w 0x21ea005c00307be 0x8400887811b2e 0x3aec4fe84b7005e 0x25ec0068905129a)) (q (w 0x79c1ef80050d76 0xc000800b0b8e 0x3edc73b83e4801b 0x3b94201872100e2) (w 0x5601d876f0ada 0x139400c85c30685 0x21a00bc0010076 0xf5c2a9804518a6))) (q (q (w 0x160421b8451177e 0x18401183bb08da 0x77463b869d0042 0x1aec30a82070562) (w 0x3aec1b389fd0a3e 0x7e01d80010006 0x7c47c8be50685 0x185410380150032)) (q (w 0x5c001803b0d76 0x81c1ef80150166 0xec00186bb0c2a 0x81c00680150026) (w 0x79c00286bb0c2a 0xec001800b0b8e 0xec6d440138002 0x21bc5e1882c802b))))))) (q (q (q (q (w 0x8422286ab112a 0xec47c895d109e 0xbda00fc0010006 0x2945c681d70aa6) (w 0xd1c1ac8021074a 0x197458f8be506ae 0x12a42d6801f0686 0x27f400c83670022)) (q (w 0x147c00080031d76 0x5405983df002e 0x72008c0030d76 0x14158801100e6) (w 0x4c00585c703ce 0x2e0018001001a 0x3c18a80cd009d 0x64007400d8016))) (q (q (w 0x31ec103904c8023 0xc35d861519ae 0x80c36240138076 0xacc08580a50fce) (w 0xc000865d053e 0x82c0538310802b 0xdb405281d704fe 0xd842548013002a)) (q (w 0xd0c00483670682 0x171c05d801b1d76 0x3400880b9000e 0x2cc07d80050cba) (w 0x3c18a804f005e 0xec00080030016 0x1f41a083428003 0x2c07e80fb000a)))) (q (w 0xbc05980010076 0x2c0078315009e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h74 h76 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2740172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,Z984,(R Z1653 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3983,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R Z1154 u151 151),(R u101 Z1896 101),Z2798⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z4061,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z816 76),Z4164,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1543,Z2385,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3902,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1031,(R (R Z1734 u36 36) u42 42),Z2627⟩,⟨⟨(R Z349 u69 69),Z4003,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1190,(R u101 Z1939 101),Z2838⟩,⟨⟨Z677,Z4085,Z677,Z677⟩,(R Z1389 u92 92),(R (R Z2196 u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1562,Z2409,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),(R Z1788 u36 36),Z2686⟩,⟨⟨(R Z455 u74 74),Z4021,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1216,(R u101 Z1996 101),Z2869⟩,⟨⟨Z757,Z4125,Z757,Z757⟩,Z1500,(R u101 Z2304 101),Z3200⟩,⟨Z924,Z1586,Z2430,Z3545⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,(R u85 Z1107 85),(R u100 Z1856 100),Z2766⟩,⟨⟨(R u76 Z545 76),Z4042,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1235,Z2046,Z2909⟩,⟨⟨Z791,Z4143,Z791,Z791⟩,Z1520,(R u106 Z2356 106),Z3258⟩,⟨Z954,Z1608,(R Z2484 u108 108),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z990,(R Z1657 u92 92),Z2586⟩,⟨⟨(R Z295 u69 69),Z3987,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1159 85),(R u37 Z1906 37),Z2806⟩,⟨⟨Z622,Z4066,Z622,Z622⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u121 Z3036 121)⟩,⟨(R u76 Z821 76),Z1547,Z2390,Z3317⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3908,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1038,(R u106 (R u100 Z1752 100) 106),Z2642⟩,⟨⟨Z401,Z4007,Z401,Z401⟩,Z1195,Z1958,Z2842⟩,⟨⟨Z701,Z4089,Z701,Z701⟩,Z1393,(R Z2218 u108 108),(R u121 Z3144 121)⟩,⟨Z897,Z1569,Z2414,Z3488⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3948,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u100 Z1799 100),Z2700⟩,⟨⟨Z512,Z4027,Z512,Z512⟩,Z1221,(R u101 Z2000 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z769,Z4129,Z769,Z769⟩,Z1506,(R u101 Z2313 101),(R Z3207 u122 122)⟩,⟨Z928,Z1591,Z2437,Z3610⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3968,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1111 85),(R u100 Z1867 100),Z2771⟩,⟨⟨Z550,Z4046,Z550,Z550⟩,(R u57 Z1248 57),Z2052,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z804 76),Z4148,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1527,(R u106 Z2362 106),Z3262⟩,⟨Z962,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2488,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122)⟩,⟨⟨(R Z326 u5 5),Z3991,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1169 85),(R u37 Z1911 37),Z2814⟩,⟨⟨Z651,Z4072,Z651,Z651⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2170,(R u121 Z3040 121)⟩,⟨Z830,Z1553,Z2395,Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3913,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1049 21),(R u106 Z1756 106),Z2646⟩,⟨⟨Z405,Z4013,Z405,Z405⟩,Z1200,(R u37 Z1969 37),Z2852⟩,⟨⟨(R Z719 u74 74),Z4094,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u21 Z1462 21),Z2222,Z3178⟩,⟨Z903,Z1573,Z2418,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),Z1809,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z531,Z4032,Z531,Z531⟩,Z1225,Z2020,Z2892⟩,⟨⟨Z775,Z4134,Z775,Z775⟩,Z1512,Z2325,Z3225⟩,⟨Z933,Z1597,Z2465,Z3635⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3974,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1130 21),(R u37 Z1874 37),Z2790⟩,⟨⟨Z556,Z4051,Z556,Z556⟩,(R u121 Z1271 121),Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u76 Z808 76),Z4153,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1533,Z2369,Z3294⟩,⟨Z970,Z1634,Z2537,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3897,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z336,Z3999,Z336,Z336⟩,Z1182,(R u101 Z1934 101),Z2829⟩,⟨⟨(R Z668 u69 69),Z4077,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1384,(R u44 Z2179 44),(R u57 Z3111 57)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1558,Z2401,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3940,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),Z1782,(R u100 Z2679 100)⟩,⟨⟨(R u65 Z443 65),Z4017,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1206,(R u101 Z1986 101),Z2858⟩,⟨⟨(R Z748 u143 143),Z4100,(R Z748 u143 143),(R Z748 u143 143)⟩,(R u85 Z1481 85),(R u37 Z2278 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z920,Z1582,Z2425,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u100 Z1845 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u76 Z541 76),Z4036,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1229,(R u100 Z2042 100),Z2904⟩,⟨⟨Z781,Z4139,Z781,Z781⟩,Z1516,Z2339,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z943,Z1601,Z2476,Z3644⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3979,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u21 Z1141 21),(R u101 Z1891 101),Z2794⟩,⟨⟨(R u76 Z596 76),Z4057,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1288,(R Z2086 u42 42),(R u121 Z2938 121)⟩,⟨⟨Z812,Z4159,Z812,Z812⟩,Z1539,(R u106 Z2373 106),Z3304⟩,⟨Z980,Z1642,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,Z985,(R Z1654 u92 92),Z2579⟩,⟨⟨Z261,Z3984,Z261,Z261⟩,(R u85 Z1156 85),(R u101 Z1898 101),Z2802⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4063,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1319,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨Z818,Z4167,Z818,Z818⟩,Z1544,Z2386,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3903,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1034,(R u106 (R u100 Z1749 100) 106),Z2630⟩,⟨⟨(R Z352 u69 69),Z4004,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1191,(R u101 Z1940 101),Z2839⟩,⟨⟨Z684,Z4086,Z684,Z684⟩,(R Z1390 u92 92),Z2213,(R u121 Z3137 121)⟩,⟨Z883,Z1563,Z2411,Z3425⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3945,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),(R u100 Z1796 100),(R u100 Z2689 100)⟩,⟨⟨Z465,Z4024,Z465,Z465⟩,Z1217,(R u101 Z1997 101),Z2875⟩,⟨⟨Z760,Z4126,Z760,Z760⟩,Z1501,(R u101 Z2307 101),Z3204⟩,⟨Z925,Z1587,Z2432,Z3598⟩⟩,⟨⟨⟨Z147,Z3965,Z147,Z147⟩,(R u85 Z1108 85),(R u100 Z1860 100),Z2767⟩,⟨⟨(R u76 Z546 76),Z4043,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u57 Z1239 57),(R u100 Z2048 100),Z2910⟩,⟨⟨Z792,Z4144,Z792,Z792⟩,Z1521,Z2358,Z3259⟩,⟨Z956,Z1620,Z2485,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1658 u92 92),(R Z2588 u122 122)⟩,⟨⟨(R Z296 u69 69),Z3988,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R u37 Z1907 37),Z2811⟩,⟨⟨Z645,Z4069,Z645,Z645⟩,(R (R Z1339 u74 74) u122 122),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u121 Z3037 121)⟩,⟨(R u76 Z822 76),Z1548,Z2391,Z3318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3909,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1039 u92 92),(R u106 (R u100 Z1753 100) 106),Z2643⟩,⟨⟨Z402,Z4008,Z402,Z402⟩,Z1196,(R u37 Z1959 37),Z2849⟩,⟨⟨Z707,Z4090,Z707,Z707⟩,(R u21 Z1449 21),(R Z2219 u108 108),Z3158⟩,⟨Z898,Z1570,Z2415,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3951,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R u100 Z1800 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z524,Z4028,Z524,Z524⟩,Z1222,Z2009,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z772,Z4131,Z772,Z772⟩,Z1507,(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨Z929,Z1592,(R u44 Z2440 44),Z3613⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3971,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1112 85),(R (R u100 Z1868 100) u108 108),Z2776⟩,⟨⟨Z551,Z4048,Z551,Z551⟩,(R u57 Z1251 57),(R u100 Z2054 100),(R u57 Z2926 57)⟩,⟨⟨Z805,Z4149,Z805,Z805⟩,Z1529,(R u106 Z2366 106),Z3263⟩,⟨Z967,(R (R Z1630 u64 64) u160 160),(R u57 Z2490 57),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122)⟩,⟨⟨Z331,Z3992,Z331,Z331⟩,(R u85 Z1170 85),(R u37 Z1913 37),Z2815⟩,⟨⟨Z656,Z4073,Z656,Z656⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u44 Z2172 44),(R u121 Z3041 121)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1554,Z2398,Z3325⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1757,Z2674⟩,⟨⟨Z406,Z4014,Z406,Z406⟩,Z1201,(R u37 Z1970 37),Z2853⟩,⟨⟨(R Z720 u74 74),Z4095,(R Z720 u74 74),(R Z720 u74 74)⟩,(R Z1470 u157 157),(R u60 (R u44 Z2229 44) 60),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z904,Z1574,Z2420,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3956,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1083 21),Z1810,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z532,Z4033,Z532,Z532⟩,Z1226,Z2025,Z2896⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,Z1513,Z2329,Z3226⟩,⟨Z934,Z1598,Z2469,Z3637⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3975,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1131 21),(R u37 (R Z1888 u5 5) 37),Z2791⟩,⟨⟨Z557,Z4052,Z557,Z557⟩,(R u121 Z1274 121),Z2061,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z809 76),Z4154,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1536,Z2370,Z3298⟩,⟨Z971,Z1635,Z2541,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z344,Z4000,Z344,Z344⟩,Z1187,(R u101 Z1936 101),Z2830⟩,⟨⟨(R Z669 u69 69),Z4078,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1386,Z2181,(R u57 Z3112 57)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1559,Z2402,Z3359⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3941,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1064 85),Z1784,Z2680⟩,⟨⟨(R u65 Z446 65),Z4018,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,(R u101 Z1987 101),Z2859⟩,⟨⟨Z753,Z4101,Z753,Z753⟩,(R u85 Z1482 85),(R u37 Z2281 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z921,Z1583,Z2426,Z3522⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3961,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u100 Z1847 100),Z2753⟩,⟨⟨(R u76 Z542 76),Z4037,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1230,(R u100 Z2043 100),Z2906⟩,⟨⟨Z785,Z4140,Z785,Z785⟩,Z1517,Z2345,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z944,Z1603,Z2477,Z3649⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3980,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1142 21),(R u101 Z1892 101),Z2795⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4058,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 (R u106 Z2093 106) 121),(R u121 Z2939 121)⟩,⟨⟨Z813,Z4160,Z813,Z813⟩,Z1540,(R u106 Z2374 106),Z3305⟩,⟨Z981,Z1646,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3817,(R u1 Z10 1),(R u1 Z10 1)⟩,Z988,(R Z1655 u92 92),Z2580⟩,⟨⟨Z284,Z3985,Z284,Z284⟩,(R u85 Z1157 85),(R u101 Z1901 101),Z2803⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z4064,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,(R (R Z1336 u92 92) u122 122),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨Z819,Z1545,Z2388,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3904,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1036 u92 92),(R u100 Z1750 100),Z2639⟩,⟨⟨Z353,Z4005,Z353,Z353⟩,Z1193,(R u101 Z1941 101),Z2840⟩,⟨⟨Z687,Z4087,Z687,Z687⟩,(R Z1391 u92 92),Z2214,(R u121 Z3138 121)⟩,⟨Z894,Z1565,Z2412,Z3427⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3946,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1073 85),(R u100 Z1797 100),(R u100 Z2692 100)⟩,⟨⟨Z476,Z4025,Z476,Z476⟩,Z1218,(R u101 Z1998 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z767,Z4127,Z767,Z767⟩,Z1503,(R u101 Z2310 101),(R Z3205 u122 122)⟩,⟨Z926,Z1588,Z2434,Z3602⟩⟩,⟨⟨⟨Z153,Z3966,Z153,Z153⟩,(R u85 Z1109 85),(R (R u100 Z1865 100) u108 108),Z2768⟩,⟨⟨(R u76 Z547 76),Z4044,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u57 Z1242 57),(R u100 Z2049 100),Z2911⟩,⟨⟨Z793,Z4146,Z793,Z793⟩,Z1524,Z2359,Z3260⟩,⟨Z957,(R (R Z1627 u28 28) u160 160),(R Z2486 u108 108),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1659,(R Z2589 u122 122)⟩,⟨⟨(R Z297 u69 69),Z3989,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1167 85),(R u37 Z1908 37),Z2812⟩,⟨⟨Z647,Z4070,Z647,Z647⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u121 Z3038 121)⟩,⟨Z823,Z1550,Z2392,Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3910,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1040 u92 92),(R u100 Z1754 100),Z2644⟩,⟨⟨Z403,Z4009,Z403,Z403⟩,Z1197,(R u37 Z1960 37),Z2850⟩,⟨⟨Z713,Z4092,Z713,Z713⟩,(R u21 Z1452 21),(R Z2220 u108 108),Z3166⟩,⟨Z899,Z1571,Z2416,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3952,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u100 Z1801 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z528,Z4029,Z528,Z528⟩,Z1223,Z2011,Z2887⟩,⟨⟨Z773,Z4132,Z773,Z773⟩,Z1510,(R u101 Z2317 101),(R Z3210 u122 122)⟩,⟨Z930,Z1595,(R (R Z2459 u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3972,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1128,(R (R u100 Z1869 100) u108 108),Z2777⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,(R u121 Z1265 121),(R u100 Z2055 100),(R u57 Z2927 57)⟩,⟨⟨Z806,Z4150,Z806,Z806⟩,Z1530,(R u106 Z2367 106),Z3292⟩,⟨Z968,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2511,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,(R u37 (R u1 Z1678 1) 37),Z2594⟩,⟨⟨Z333,Z3997,Z333,Z333⟩,(R u85 Z1171 85),(R u101 Z1932 101),Z2823⟩,⟨⟨Z657,Z4074,Z657,Z657⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u44 Z2175 44),Z3105⟩,⟨(R u21 (R u1 Z842 1) 21),Z1556,Z2399,Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3916,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u106 Z1758 106),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z408 1),Z4015,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1202,(R u37 Z1972 37),Z2855⟩,⟨⟨(R Z723 u74 74),Z4096,(R Z723 u74 74),(R Z723 u74 74)⟩,(R u85 Z1475 85),(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z906,Z1577,Z2421,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3957,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1085 21),Z1811,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z534 u12 12),Z4034,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1227,Z2031,Z2899⟩,⟨⟨Z779,Z4136,Z779,Z779⟩,Z1514,Z2332,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z936,Z1599,Z2471,Z3639⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3976,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1133 21),(R u101 Z1889 101),Z2792⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,(R u121 Z1277 121),Z2064,(R u121 Z2936 121)⟩,⟨⟨(R u76 Z810 76),Z4155,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1537,Z2371,Z3299⟩,⟨Z972,Z1636,Z2548,Z3726⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1027,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z347 u69 69),Z4001,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1188,(R u101 Z1937 101),Z2832⟩,⟨⟨(R Z670 u69 69),Z4083,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1387,Z2183,(R u57 Z3117 57)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1560,Z2404,Z3388⟩⟩,⟨⟨⟨Z88,Z3942,Z88,Z88⟩,(R u85 Z1065 85),Z1785,(R u100 Z2683 100)⟩,⟨⟨(R u65 Z449 65),Z4019,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,(R u101 Z1988 101),Z2862⟩,⟨⟨Z755,Z4102,Z755,Z755⟩,(R u85 Z1487 85),(R u37 Z2287 37),Z3193⟩,⟨Z922,Z1584,Z2427,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3962,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1105 85),(R u100 Z1848 100),Z2764⟩,⟨⟨(R u76 Z543 76),Z4040,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1231,(R u100 Z2044 100),Z2907⟩,⟨⟨Z786,Z4141,Z786,Z786⟩,Z1518,Z2349,(R (R Z3237 u59 59) u191 191)⟩,⟨Z945,Z1605,(R Z2482 u108 108),Z3651⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3981,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1143 21),(R u101 Z1894 101),Z2796⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4059,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 (R u106 Z2096 106) 121),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z814 76),Z4161,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1541,Z2379,Z3306⟩,⟨Z982,Z1648,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,Z989,Z1656,Z2583⟩,⟨⟨Z287,Z3986,Z287,Z287⟩,(R u85 Z1158 85),(R u101 (R Z1904 u69 69) 101),Z2804⟩,⟨⟨Z621,Z4065,Z621,Z621⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u76 Z820 76),Z1546,Z2389,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3905,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1037 u92 92),(R u100 Z1751 100),Z2641⟩,⟨⟨(R Z374 u136 136),Z4006,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1194,Z1957,Z2841⟩,⟨⟨Z690,Z4088,Z690,Z690⟩,(R Z1392 u92 92),(R Z2217 u108 108),(R u121 Z3143 121)⟩,⟨Z896,Z1566,Z2413,Z3430⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1798 100),(R Z2695 u124 124)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4026,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1219,(R u101 Z1999 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z768,Z4128,Z768,Z768⟩,Z1504,(R u101 Z2311 101),(R Z3206 u122 122)⟩,⟨Z927,Z1589,Z2435,Z3608⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3967,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1110 85),(R (R u100 Z1866 100) u108 108),Z2770⟩,⟨⟨(R u76 Z548 76),Z4045,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u57 Z1245 57),Z2051,(R u57 Z2923 57)⟩,⟨⟨Z797,Z4147,Z797,Z797⟩,Z1525,(R u106 Z2361 106),Z3261⟩,⟨Z959,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2487 u108 108),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3990,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1168 85),(R u37 Z1910 37),Z2813⟩,⟨⟨Z648,Z4071,Z648,Z648⟩,Z1341,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u121 Z3039 121)⟩,⟨Z827,Z1551,Z2394,Z3322⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3911,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1041 u92 92),(R u106 Z1755 106),Z2645⟩,⟨⟨Z404,Z4010,Z404,Z404⟩,Z1199,(R u37 Z1961 37),Z2851⟩,⟨⟨(R Z718 u74 74),Z4093,(R Z718 u74 74),(R Z718 u74 74)⟩,(R u21 Z1458 21),(R Z2221 u108 108),Z3167⟩,⟨Z901,Z1572,Z2417,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3953,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),Z1808,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z529,Z4030,Z529,Z529⟩,Z1224,Z2019,Z2889⟩,⟨⟨Z774,Z4133,Z774,Z774⟩,Z1511,(R u101 Z2320 101),Z3211⟩,⟨Z932,Z1596,Z2464,Z3633⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3973,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1129,(R (R u100 Z1870 100) u108 108),Z2778⟩,⟨⟨Z555,Z4050,Z555,Z555⟩,(R u121 Z1268 121),(R u100 Z2056 100),(R u57 Z2928 57)⟩,⟨⟨Z807,Z4152,Z807,Z807⟩,Z1532,(R u106 Z2368 106),Z3293⟩,⟨Z969,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3896,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,(R u101 (R u65 Z1692 65) 101),Z2606⟩,⟨⟨Z335,Z3998,Z335,Z335⟩,Z1180,(R u101 Z1933 101),Z2824⟩,⟨⟨(R Z666 u69 69),Z4075,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u44 Z2177 44),(R u57 Z3106 57)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1557,Z2400,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3917,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1061 85),Z1765,Z2677⟩,⟨⟨(R u1 Z415 1),Z4016,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1205,(R u101 Z1985 101),Z2856⟩,⟨⟨Z724,Z4099,Z724,Z724⟩,(R u85 Z1478 85),Z2276,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z908,Z1580,Z2424,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1102 u150 150),Z1817,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u76 Z539 76),Z4035,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1228,(R Z2033 u36 36),Z2903⟩,⟨⟨Z780,Z4137,Z780,Z780⟩,Z1515,Z2333,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z941,Z1600,Z2475,Z3641⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3977,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1140 21),(R u101 Z1890 101),Z2793⟩,⟨⟨Z564,Z4056,Z564,Z564⟩,Z1282,(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨⟨Z811,Z4158,Z811,Z811⟩,Z1538,(R u106 Z2372 106),Z3300⟩,⟨Z979,Z1640,Z2560,Z3742⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,Z1028,Z1712,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z348 u69 69),Z4002,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1189,(R u101 Z1938 101),Z2837⟩,⟨⟨Z671,Z4084,Z671,Z671⟩,(R Z1388 u92 92),Z2188,(R u57 Z3118 57)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1561,Z2406,Z3412⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3943,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R Z1787 u36 36),(R u100 Z2685 100)⟩,⟨⟨(R u65 Z450 65),Z4020,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,(R u101 Z1995 101),Z2863⟩,⟨⟨Z756,Z4124,Z756,Z756⟩,Z1496,(R Z2299 u173 173),Z3198⟩,⟨Z923,Z1585,Z2428,Z3525⟩⟩,⟨⟨⟨Z139,Z3963,Z139,Z139⟩,(R u85 Z1106 85),(R u100 Z1854 100),Z2765⟩,⟨⟨(R u76 Z544 76),Z4041,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1232,Z2045,Z2908⟩,⟨⟨Z787,Z4142,Z787,Z787⟩,Z1519,(R Z2351 u42 42),Z3257⟩,⟨Z946,Z1606,(R Z2483 u108 108),Z3661⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3982,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u21 Z1144 21),(R u101 Z1895 101),Z2797⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z4060,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 (R u106 Z2100 106) 121),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z815 76),Z4163,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1542,Z2382,Z3310⟩,⟨Z983,Z1652,(R (R Z2566 u58 58) u178 178),Z3773⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

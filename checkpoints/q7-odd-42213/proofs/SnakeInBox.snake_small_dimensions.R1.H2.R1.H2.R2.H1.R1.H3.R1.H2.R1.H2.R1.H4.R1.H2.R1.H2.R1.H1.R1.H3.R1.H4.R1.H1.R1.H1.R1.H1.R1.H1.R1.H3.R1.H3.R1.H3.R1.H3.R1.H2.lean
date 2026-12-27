import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126454441230366) (lf 286725) (lf 286725)) (lf 1925295) (lf 7969930299079227113608) (lf 2056403)) (node (node (lf 927837190414786694) (lf 116561118134336) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 6107619411) (lf 3482023)) (node (node (lf 1777825) (lf 15435915366) (lf 1777825) (lf 1777825)) (lf 33539064504349) (lf 1695903) (lf 3375425)) (node (lf 811043) (lf 680003) (lf 15638012073) (lf 3539315))) (node (node (node (lf 4630814725) (lf 1925155) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 1695939) (lf 16712130791)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 188022327492678) (lf 3490077)) (node (lf 33537051025429) (lf 139100906021045) (lf 13134568226422340206628) (lf 3162443)) (node (lf 810742502202318980) (lf 97926681115943859833552900) (lf 16980484325) (lf 3383707))) (node (node (node (lf 13355835527) (lf 136350717116456) (lf 13355835527) (lf 13355835527)) (lf 7449468943) (lf 1695823) (lf 13946297033705294348346)) (node (node (lf 10182836931262867980292) (lf 125357748158536) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12953510069) (lf 14564368585) (lf 3522857)) (node (lf 10551816850382935736334) (lf 35738356146207) (lf 13208364209916567142438) (lf 3359067)) (node (lf 819750800968704134) (lf 56629748359175) (lf 1958095) (lf 15771762704))) (node (node (node (lf 13490004101) (lf 105565330604086) (lf 13490004101) (lf 13490004101)) (lf 11215841098488869093392) (lf 53331750395977) (lf 8389599297)) (node (node (lf 47832446984199) (lf 126458199326806) (lf 47832446984199) (lf 47832446984199)) (lf 1531963) (lf 14295867549) (lf 3277107)) (node (lf 88521357631633) (lf 1581121) (lf 66527500738601) (lf 3359079)) (node (lf 97318121808009) (lf 8486430125394151096454) (lf 1007715) (lf 10469859356)))) (node (node (node (node (lf 1204357) (lf 11274616867) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 8560262142083443753096) (lf 9224480056518695862450)) (node (node (lf 44531361898505) (lf 126456722931776) (lf 44531361898505) (lf 44531361898505)) (lf 12550840499) (lf 14295916691) (lf 3178761)) (node (node (lf 17044376608787) (lf 16643981419) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977629) (lf 1843417) (lf 3547567)) (node (lf 29139809902597) (lf 1728707) (lf 909419) (lf 3449251))) (node (node (node (lf 13221666949) (lf 100066832859176) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 5436448837) (lf 2023607)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 14564384967) (lf 3522847)) (node (lf 103914654638235) (lf 106115557073053) (lf 9003074085041039229124) (lf 3342673)) (node (lf 30239724216359) (lf 117111478853765) (lf 16980484269) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 12080144436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702671) (lf 7449731143) (lf 2072701)) (node (node (lf 14295474325) (lf 136352864600136) (lf 14295474325) (lf 14295474325)) (lf 1499305) (lf 16711950553) (lf 3260715)) (node (lf 35736342749213) (lf 11732417495893935505438) (lf 9076870068535266394278) (lf 3375457)) (node (lf 26940786663461) (lf 98531217785703672605851654) (lf 16040911023) (lf 10469269532))) (node (node (node (lf 15944059559941) (lf 116560447045686) (lf 15944059559941) (lf 15944059559941)) (lf 12953460911) (lf 15101206735) (lf 211114554818624)) (node (node (lf 14429642899) (lf 138552827412566) (lf 14429642899) (lf 14429642899)) (lf 4228341787) (lf 123159531061404) (lf 3473717)) (node (lf 15100813471) (lf 4362575921) (lf 136904835916005) (lf 3539303)) (node (lf 8560081976655523119240) (lf 40136939708425) (lf 679987) (lf 10603487262)))) (node (node (node (node (lf 1597587) (lf 548899) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 745551) (lf 16712114357)) (node (node (lf 82209907429036952849072140) (lf 138551351017536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1482805) (lf 1531270608053633044) (lf 3522833)) (node (node (lf 10404369013426501148690) (lf 138555109113976) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661785629) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 55528894275589) (lf 55530505183301) (lf 1958123) (lf 3187075))) (node (node (node (lf 4764803079) (lf 109962437656616) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 14027432133) (lf 2039929)) (node (node (lf 1220629) (lf 1925315) (lf 1220629) (lf 1220629)) (lf 1396149973036711974) (lf 136903762043093) (lf 3227941)) (node (lf 1302559) (lf 139100905971869) (lf 9003074083391570215076) (lf 3473749)) (node (lf 56627600613383) (lf 7822338331541218279556) (lf 139104127393965) (lf 100065222246416))) (node (node (node (lf 40134925950981) (lf 117659824472116) (lf 40134925950981) (lf 40134925950981)) (lf 16040452263) (lf 16040730831) (lf 8389500989)) (node (node (lf 7822230220957683957892) (lf 125358553464916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16711688373) (lf 1558312547387064346) (lf 3457325)) (node (lf 53330676293663) (lf 12953575599) (lf 1908841) (lf 3539297)) (node (lf 10920940888539839889416) (lf 127008023060679) (lf 16040730801) (lf 10469531676))) (node (node (node (lf 95117487743109) (lf 126456051843126) (lf 95117487743109) (lf 95117487743109)) (lf 12953460909) (lf 14027432081) (lf 3195139)) (node (node (lf 14429905047) (lf 15772418144) (lf 14429905047) (lf 14429905047)) (lf 12819341499) (lf 15101255887) (lf 3408183)) (node (lf 15100813469) (lf 12953575613) (lf 136904835915977) (lf 3162479)) (node (lf 385059) (lf 12101532530700077023240) (lf 2007267) (lf 105563719991326)))) (node (node (node (node (lf 2483101701) (lf 14362001443) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 12175328519692063703106) (lf 16443547861)) (node (node (lf 7674638256168252850316) (lf 14228676692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661720085) (lf 186922681532436) (lf 3211543)) (node (lf 86871888846994) (lf 95509714830349899919622172) (lf 55531981545509) (lf 3375433)) (node (lf 125906229469349) (lf 55531042086981) (lf 68726792429645) (lf 3375485))) (node (node (node (lf 4765048839) (lf 125355600674856) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 15906480325) (lf 2056315)) (node (node (lf 29139004465157) (lf 16913031292) (lf 29139004465157) (lf 29139004465157)) (lf 11437260579116744491030) (lf 14564384969) (lf 3375401)) (node (lf 34636696838159) (lf 35738356244535) (lf 56631493189671) (lf 3408215)) (node (lf 127005338443943) (lf 47834058006599) (lf 1648378493627121710) (lf 116557896908816))) (node (node (node (lf 11342520455) (lf 12080472116) (lf 11342520455) (lf 11342520455)) (lf 26941189333009) (lf 1958095) (lf 1139548161054703804)) (node (node (lf 47832446984211) (lf 136353669906516) (lf 47832446984211) (lf 47832446984211)) (lf 16711688361) (lf 16980385997) (lf 3178801)) (node (lf 10625612834976808796176) (lf 12819292335) (lf 66527500755017) (lf 3391845)) (node (lf 11879653543) (lf 118211393151111) (lf 1071986469257216176) (lf 117658213859356))) (node (node (node (lf 17043571204103) (lf 138550679928886) (lf 17043571204103) (lf 17043571204103)) (lf 7084346957107568115856) (lf 1728595) (lf 3293443)) (node (node (lf 1237141) (lf 15301697636) (lf 1237141) (lf 1237141)) (lf 9224227824150620029082) (lf 15101190303) (lf 3326269)) (node (lf 15101075617) (lf 869299194305052832) (lf 136904835899593) (lf 3342703)) (node (lf 1433773) (lf 128106595147913) (lf 2023651) (lf 116558836432926))))) (node (node (node (node (node (lf 286739) (lf 15771877406) (lf 286739) (lf 286739)) (lf 1925307) (lf 8560226109437932765320) (lf 2056371)) (node (node (lf 927837191354318991) (lf 117660629778496) (lf 927837191354318991) (lf 927837191354318991)) (lf 3959873587) (lf 5839151123) (lf 3514795)) (node (node (lf 1777801) (lf 15772467302) (lf 1777801) (lf 1777801)) (lf 68723570860085) (lf 123159665295518) (lf 3408193)) (node (lf 1351717) (lf 811075) (lf 9150634525732254580904) (lf 3252619))) (node (node (node (lf 11074084997) (lf 16643981347) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 1925327) (lf 16712130775)) (node (node (lf 3422740499) (lf 15301640259) (lf 3422740499) (lf 3422740499)) (lf 1387141674136010772) (lf 188022327492630) (lf 3522845)) (node (lf 10478020867438799962132) (lf 139100906021021) (lf 13134550210374361710628) (lf 3244363)) (node (lf 1026915284316102788) (lf 125907840344261) (lf 15906676941) (lf 3178881))) (node (node (node (lf 11208417415) (lf 138549740404776) (lf 11208417415) (lf 11208417415)) (lf 91277957943850287122137102) (lf 5436465223) (lf 2072827)) (node (node (lf 10182981046450943836164) (lf 126457259802696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1499317) (lf 16711885013) (lf 3162411)) (node (lf 7010483411371519295630) (lf 34638576148511) (lf 128108608413863) (lf 3391835)) (node (lf 1035927981531660455) (lf 56630687948871) (lf 1958063) (lf 136349106503696))) (node (node (node (lf 110512261111941) (lf 12214362166) (lf 110512261111941) (lf 110512261111941)) (lf 11215908654132681342992) (lf 53331750363153) (lf 8389402689)) (node (node (lf 10256632915856606773254) (lf 14362173526) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4228358203) (lf 16980287645) (lf 3309875)) (node (lf 106113677910173) (lf 35738356260913) (lf 57731139051561) (lf 3408231)) (node (lf 11342749833) (lf 8486466157489704943750) (lf 1007667) (lf 15771861020)))) (node (node (node (node (lf 1597573) (lf 12080021539) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 647245) (lf 16980582645)) (node (node (lf 44531361882121) (lf 12885778496) (lf 44531361882121) (lf 44531361882121)) (lf 12550856883) (lf 14430134419) (lf 3244301)) (node (node (lf 32437673631771) (lf 16644923512) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311925) (lf 1843409) (lf 3178821)) (node (lf 55528894308389) (lf 1859779) (lf 876643) (lf 3473785))) (node (node (node (lf 13221798021) (lf 105564391079976) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 7315529805) (lf 16577781975)) (node (node (lf 12013756563) (lf 876611) (lf 12013756563) (lf 12013756563)) (lf 34638307680279) (lf 14430036119) (lf 3211553)) (node (lf 10537361557) (lf 139101174472877) (lf 9003074085041039229092) (lf 3375445)) (node (lf 56628003282983) (lf 125907571875973) (lf 15906480301) (lf 86871082516496))) (node (node (node (lf 1122313) (lf 13087703092) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 5302181903) (lf 8389615725)) (node (node (lf 14295408773) (lf 138551887888456) (lf 14295408773) (lf 14295408773)) (lf 2039991) (lf 16711885001) (lf 3309867)) (node (lf 53328528793629) (lf 12953575611) (lf 9076843046387410583718) (lf 3408225)) (node (lf 22542605918217) (lf 98531217821735768159698950) (lf 16040960233) (lf 92369446043676))) (node (node (node (lf 24740957921293) (lf 117659958689846) (lf 24740957921293) (lf 24740957921293)) (lf 11879702673) (lf 14027448465) (lf 1729450434685042752)) (node (node (lf 10671546503) (lf 125359358771296) (lf 10671546503) (lf 10671546503)) (lf 8254906427) (lf 138553499222172) (lf 3506485)) (node (lf 106113677910161) (lf 4362575905) (lf 16712016103) (lf 3178861)) (node (lf 385069) (lf 44535120453641) (lf 1666398938913718322) (lf 92369580261406)))) (node (node (node (node (lf 106662426886276) (lf 1597475) (lf 106662426886276) (lf 106662426886276)) (lf 3020201997) (lf 876623) (lf 16980549861)) (node (node (lf 6493974569610265067656) (lf 13422362691) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 33538661834789) (lf 186922681647124) (lf 3358995)) (node (lf 87421711769747) (lf 68723570810925) (lf 15504023779) (lf 3342661)) (node (lf 88255274378863047984037892) (lf 55531042054213) (lf 1925347) (lf 3219847))) (node (node (node (lf 4764852231) (lf 116559507521576) (lf 4764852231) (lf 4764852231)) (lf 4228259887) (lf 1712333) (lf 25233924200)) (node (node (lf 29139004465171) (lf 16643981379) (lf 29139004465171) (lf 29139004465171)) (lf 1396149973036711958) (lf 14564384981) (lf 3309861)) (node (lf 34636831121431) (lf 139100905906333) (lf 9003074085041038983332) (lf 3490133)) (node (lf 56628540203047) (lf 8412634141899923931268) (lf 9298226494919463764140) (lf 105562780467216))) (node (node (node (lf 40134926016521) (lf 123157382692916) (lf 40134926016521) (lf 40134926016521)) (lf 8781505959783715618958) (lf 14027448463) (lf 1711436586065690684)) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (lf 1482921) (lf 15101239501) (lf 3522861)) (node (lf 35736342732817) (lf 12953575583) (lf 66527500755045) (lf 3309923)) (node (lf 10920940892388331929608) (lf 118210990497927) (lf 15906709681) (lf 13087506460))) (node (node (node (lf 112709673787525) (lf 12214689846) (lf 112709673787525) (lf 112709673787525)) (lf 12953460905) (lf 15101206729) (lf 3227907)) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (lf 12685107355) (lf 1843415) (lf 3473719)) (node (lf 106113677893777) (lf 12953575601) (lf 16712016101) (lf 3211631)) (node (lf 483375) (lf 12101532530700077006856) (lf 2007251) (lf 10603749406)))) (node (node (node (node (lf 4630585349) (lf 15033172003) (lf 4630585349) (lf 4630585349)) (lf 7315234829) (lf 1695949) (lf 16443547829)) (node (node (lf 7674638256168252850312) (lf 14362001475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136125476) (lf 9002984002601856041108) (lf 3277079)) (node (lf 102265185861787) (lf 106115557187765) (lf 57731139018789) (lf 3408201)) (node (lf 125905424130181) (lf 55531042021381) (lf 68726792429613) (lf 3391869))) (node (node (node (lf 11208302727) (lf 126455112319016) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 1941709) (lf 8389615707)) (node (node (lf 46731190509573) (lf 116561655005256) (lf 46731190509573) (lf 46731190509573)) (lf 12819292339) (lf 16711885015) (lf 3408169)) (node (lf 10551816850933027127318) (lf 35738356244511) (lf 13208364209916567371846) (lf 3473751)) (node (lf 127005875364007) (lf 56630151028807) (lf 1958119) (lf 117657408552976))) (node (node (node (lf 13490004103) (lf 15772057652) (lf 13490004103) (lf 13490004103)) (lf 35737416605737) (lf 1695887) (lf 1958079)) (node (node (lf 30238650327047) (lf 138552693194836) (lf 30238650327047) (lf 30238650327047)) (lf 2040001) (lf 15101173917) (lf 3211569)) (node (lf 10625756967207516225564) (lf 12819292319) (lf 66527500754985) (lf 3457381)) (node (lf 128104984289447) (lf 127007486173319) (lf 130857723101360) (lf 123155772080156))) (node (node (node (lf 25840603766799) (lf 12885450816) (lf 25840603766799) (lf 25840603766799)) (lf 1466419) (lf 5839167571) (lf 3326211)) (node (node (lf 1237129) (lf 15772450916) (lf 1237129) (lf 1237129)) (lf 1548349) (lf 1843359) (lf 3244351)) (node (lf 303139) (lf 1597507) (lf 128108474212521) (lf 3482023)) (node (lf 1532077) (lf 119311039013061) (lf 2023635) (lf 117658348077086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136350046027806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128655344124076) (lf 8560262138234951729288) (lf 1859795)) (node (node (lf 927837191354310790) (lf 123158187999296) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 6107586579) (lf 3547567)) (node (node (lf 972865490509791368) (lf 136354877866086) (lf 972865490509791368) (lf 972865490509791368)) (lf 68723570860061) (lf 1843297) (lf 3473729)) (node (lf 29140078370853) (lf 1614019) (lf 1925227) (lf 3375481))) (node (node (node (lf 13221568645) (lf 16912449571) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 128656686547138) (lf 2023655)) (node (node (lf 82814444134824463330082835) (lf 15302418532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685058213) (lf 1540278906820018198) (lf 3408159)) (node (lf 10478020867438799962124) (lf 106115557138605) (lf 13134568226422339960868) (lf 3293515)) (node (lf 1026919682362613892) (lf 112713432342661) (lf 15906676909) (lf 3211649))) (node (node (node (lf 13355901063) (lf 100067638165556) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 7449747535) (lf 16980598971)) (node (node (lf 14295408787) (lf 13422649416) (lf 14295408787) (lf 14295408787)) (lf 1581239) (lf 136904298930377) (lf 3195179)) (node (lf 1318945) (lf 34638307647519) (lf 131407143297191) (lf 3490139)) (node (lf 1035923583082487942) (lf 56630687883271) (lf 16040714415) (lf 138548129792016))) (node (node (node (lf 13490069641) (lf 13087719478) (lf 13490069641) (lf 13490069641)) (lf 11879702697) (lf 12396576851988690042896) (lf 8120967233)) (node (node (lf 10256777031044682629126) (lf 15772336214) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4094124083) (lf 16980222109) (lf 3375413)) (node (lf 10805829777) (lf 4362592317) (lf 66527500509225) (lf 3457383)) (node (lf 15637749925) (lf 1646665) (lf 811091) (lf 136349911810076)))) (node (node (node (node (lf 1204359) (lf 12214255651) (lf 1204359) (lf 1204359)) (lf 3288702989) (lf 745549) (lf 16712114405)) (node (node (lf 26940249612297) (lf 15772155968) (lf 26940249612297) (lf 26940249612297)) (lf 12550824083) (lf 1744981) (lf 3244303)) (node (node (lf 50029859676187) (lf 16912449643) (lf 50029859676187) (lf 50029859676187)) (lf 35738221912093) (lf 1859683) (lf 3227973)) (node (lf 55528088969221) (lf 1613893) (lf 1007723) (lf 3506553))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 7315497029) (lf 16577781943)) (node (node (lf 14161240211) (lf 1925187) (lf 14161240211) (lf 14161240211)) (lf 30239992635415) (lf 9076770979996205891734) (lf 3244321)) (node (lf 103914386186381) (lf 139101174472861) (lf 8707908163813707907236) (lf 3391829)) (node (lf 30239321546759) (lf 125908377247941) (lf 139104127590605) (lf 9663963152))) (node (node (node (lf 22541129293831) (lf 109963242962996) (lf 22541129293831) (lf 22541129293831)) (lf 12819226791) (lf 14027448519) (lf 8389615677)) (node (node (lf 14295670933) (lf 117661971955796) (lf 14295670933) (lf 14295670933)) (lf 12953493673) (lf 9150593986187843240136) (lf 3326251)) (node (lf 35736342749201) (lf 12953575607) (lf 9076870068535266164902) (lf 3490145)) (node (lf 26940786647049) (lf 127007486189767) (lf 16040960177) (lf 100066027552796))) (node (node (node (lf 9887797121270329483268) (lf 123157516910646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686313) (lf 14027432137) (lf 3162371)) (node (node (lf 14429708439) (lf 126458870415456) (lf 14429708439) (lf 14429708439)) (lf 3959840795) (lf 138553499156636) (lf 3522869)) (node (lf 10805813393) (lf 4362477601) (lf 15638257865) (lf 3244397)) (node (lf 368675) (lf 12101532530700077023300) (lf 2023669) (lf 98966650126366)))) (node (node (node (node (lf 1089541) (lf 13422362659) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 745539) (lf 16980549845)) (node (node (lf 7674566190327676371080) (lf 13423370312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661834773) (lf 1531270608053633044) (lf 3178773)) (node (lf 102815008792731) (lf 68723570810909) (lf 1053968771944571074) (lf 3211591)) (node (lf 88255274414894044026257412) (lf 46734143692805) (lf 2056427) (lf 3309947))) (node (node (node (lf 2617434119) (lf 117659019165736) (lf 2617434119) (lf 2617434119)) (lf 3288719375) (lf 15906513101) (lf 16712114409)) (node (node (lf 46731190509587) (lf 16644595832) (lf 46731190509587) (lf 46731190509587)) (lf 1396146124410372118) (lf 15101272279) (lf 3211559)) (node (lf 17044242358287) (lf 7084401006900703232156) (lf 1892455) (lf 3539285)) (node (lf 56628540137479) (lf 8412670172895966150788) (lf 1957999) (lf 9664225296))) (node (node (node (lf 9740205138888510980100) (lf 125356405981236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450033) (lf 1695943) (lf 16980598973)) (node (node (lf 30238650327059) (lf 14227955796) (lf 30238650327059) (lf 30238650327059)) (lf 2039989) (lf 16980386005) (lf 3359023)) (node (lf 53328528777233) (lf 12819325111) (lf 57731273498697) (lf 3342691)) (node (lf 10920940892388331913224) (lf 127007083520135) (lf 130857723298000) (lf 109961632350236))) (node (node (node (lf 112710479126669) (lf 15772074038) (lf 112710479126669) (lf 112710479126669)) (lf 11879653521) (lf 14027399313) (lf 3252619)) (node (node (lf 100615985488007) (lf 138553498501216) (lf 100615985488007) (lf 100615985488007)) (lf 12550824091) (lf 15101255839) (lf 3506487)) (node (lf 12953329809) (lf 12953575585) (lf 15638241481) (lf 3244399)) (node (lf 876603) (lf 114912455614661) (lf 2007219) (lf 13087522846)))) (node (node (node (node (lf 2483200005) (lf 15301640227) (lf 2483200005) (lf 2483200005)) (lf 90673421238059478307602444) (lf 1679555) (lf 16443416757)) (node (node (lf 7674638256168252833928) (lf 14362894422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125460) (lf 1761367) (lf 3244315)) (node (lf 102265051635858) (lf 106115557187741) (lf 59930162274341) (lf 3457353)) (node (lf 125906229502117) (lf 97926090784102505085681668) (lf 13429720636300764741676) (lf 3416479))) (node (node (node (lf 13355786375) (lf 11275165736) (lf 13355786375) (lf 13355786375)) (lf 4228243471) (lf 1679501) (lf 8389615675)) (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (lf 12819292327) (lf 15101272277) (lf 3457321)) (node (lf 10551816850933027127310) (lf 35738356211759) (lf 13208364209916567371814) (lf 3490135)) (node (lf 127005338427527) (lf 56630687899719) (lf 16040911055) (lf 123154966773776))) (node (node (node (lf 9731907717) (lf 136351522422836) (lf 9731907717) (lf 9731907717)) (lf 26941055115281) (lf 1712209) (lf 137455464202430)) (node (node (lf 47830836371463) (lf 123159664394326) (lf 47830836371463) (lf 47830836371463)) (lf 2039977) (lf 16980385949) (lf 3244337)) (node (lf 10625756967207516209168) (lf 12819226783) (lf 57731273269289) (lf 3506533)) (node (lf 11342766217) (lf 127008023044231) (lf 130857454665904) (lf 125354795368476))) (node (node (node (lf 9961593105863934074886) (lf 13087801408) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3691421747) (lf 6107603027) (lf 3350935)) (node (node (lf 1220745) (lf 136354743648356) (lf 1220745) (lf 1220745)) (lf 35738222026805) (lf 1761487) (lf 3277119)) (node (lf 319523) (lf 565315) (lf 16712016073) (lf 3359091)) (node (lf 1925293) (lf 114912455598217) (lf 2023603) (lf 123155906297886))))) (node (node (node (node (node (lf 1106053) (lf 138549069316126) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 8560262142083443769480) (lf 1859763)) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (lf 92484965266054652776169490) (lf 14430150867) (lf 3383707)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 193520556703776) (lf 3522881)) (node (lf 55528357437477) (lf 1630403) (lf 893035) (lf 3408249))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 11611185293) (lf 1679437) (lf 2023639)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 9002857884217955877012) (lf 188022327394326) (lf 3490079)) (node (lf 10478020867438799912972) (lf 139101174472885) (lf 128108474425541) (lf 3342667)) (node (lf 1368103) (lf 125908377215173) (lf 16980484301) (lf 3342721))) (node (node (node (lf 13356032135) (lf 105565196386356) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 5436465167) (lf 2056379)) (node (node (lf 10537312389) (lf 15772221512) (lf 10537312389) (lf 10537312389)) (lf 16711688375) (lf 15101272265) (lf 3244331)) (node (lf 18144022470673) (lf 11732417495893935570990) (lf 9076870068535266394310) (lf 3318163)) (node (lf 1384489) (lf 98530627489893313900199942) (lf 16040911055) (lf 86871887822876))) (node (node (node (lf 13490266249) (lf 109963377180726) (lf 13490266249) (lf 13490266249)) (lf 106114751783057) (lf 14027448521) (lf 211114555015232)) (node (node (lf 10256777044238822162438) (lf 136353804124246) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 8254890043) (lf 138553499222220) (lf 3391797)) (node (lf 12953329823) (lf 4362592305) (lf 15638257893) (lf 3506535)) (node (lf 15637749897) (lf 44535120453701) (lf 811059) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 12885426211) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 876621) (lf 16712114389)) (node (node (lf 44533509398537) (lf 136352327729216) (lf 44533509398537) (lf 44533509398537)) (lf 837769598330101906) (lf 186922681647172) (lf 3293455)) (node (node (lf 10404369013426366930962) (lf 16913358972) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311901) (lf 6913040483) (lf 3260741)) (node (lf 55528894341157) (lf 46734412161093) (lf 1941739) (lf 3539321))) (node (node (node (lf 1543577607) (lf 13087604776) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 5167947789) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 1597547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307581975) (lf 123709622509781) (lf 3178789)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 9003056068993060733092) (lf 3424597)) (node (lf 56628540153895) (lf 125908377182341) (lf 139104127590573) (lf 98965710602256))) (node (node (node (lf 40134925950983) (lf 116560312827956) (lf 40134925950983) (lf 40134925950983)) (lf 11745419407) (lf 1712335) (lf 68727732019261)) (node (node (lf 117110136283269) (lf 123159530176596) (lf 117110136283269) (lf 117110136283269)) (lf 1581237) (lf 8255135771) (lf 3391789)) (node (lf 53328528793617) (lf 106115691307167) (lf 9076870067985174806694) (lf 3514795)) (node (lf 10920940892388331929636) (lf 113812943986823) (lf 16040927409) (lf 105563585773596))) (node (node (node (lf 9887797121271134789636) (lf 125356540198966) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751766673) (lf 15101206733) (lf 3187075)) (node (node (lf 14429642887) (lf 15033262176) (lf 14429642887) (lf 14429642887)) (lf 8254873627) (lf 138552693850268) (lf 3359031)) (node (lf 12953329821) (lf 11806208975238779502624) (lf 15638257833) (lf 3342701)) (node (lf 483373) (lf 12101532526851584983048) (lf 2056437) (lf 100066161770526)))) (node (node (node (node (lf 1409359877) (lf 14227767331) (lf 1409359877) (lf 1409359877)) (lf 4094009357) (lf 876635) (lf 16980549813)) (node (node (lf 7674638247921714299016) (lf 14227767363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 29140480991253) (lf 1531270608053633044) (lf 3277077)) (node (lf 102814874558611) (lf 68723570745373) (lf 1876069) (lf 3342663)) (node (lf 125905692598437) (lf 55530236715013) (lf 1941613) (lf 3342715))) (node (node (node (lf 4764917767) (lf 123156577386536) (lf 4764917767) (lf 4764917767)) (lf 7449485359) (lf 1679557) (lf 1121531563521933528)) (node (node (lf 46732801122323) (lf 16912449603) (lf 46732801122323) (lf 46732801122323)) (lf 1396149973036613654) (lf 136903762043081) (lf 3326247)) (node (lf 34636696870935) (lf 1564735) (lf 57731273252903) (lf 3359063)) (node (lf 88859811120685952352403462) (lf 1630279) (lf 1648378493627318350) (lf 13087408144))) (node (node (node (lf 9731907719) (lf 126455917625396) (lf 9731907719) (lf 9731907719)) (lf 35737416622121) (lf 16040714439) (lf 16980484285)) (node (node (lf 47830836371475) (lf 15772319828) (lf 47830836371475) (lf 47830836371475)) (lf 1581225) (lf 15101239453) (lf 3522863)) (node (lf 53330676293661) (lf 12819325087) (lf 57731273498665) (lf 3375461)) (node (lf 97318121824421) (lf 127008023109831) (lf 130857723297968) (lf 116558702215196))) (node (node (node (lf 918828891648401540) (lf 136351656640566) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460881) (lf 15101206673) (lf 3260675)) (node (node (lf 118209782145159) (lf 126459138850916) (lf 118209782145159) (lf 118209782145159)) (lf 16845856923) (lf 1843407) (lf 3522871)) (node (lf 15100813457) (lf 12953559217) (lf 15638241449) (lf 3285391)) (node (lf 10994736881380318609442) (lf 110514274869385) (lf 2056439) (lf 109961766567966)))) (node (node (node (node (lf 4630683653) (lf 15435874339) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 1925325) (lf 2040055)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 1387137825643986964) (lf 47834326425623) (lf 3440925)) (node (lf 1286173) (lf 139101174472891) (lf 13134568226422340206660) (lf 3490121)) (node (lf 125906229436549) (lf 97926681079912863791333380) (lf 13429788191944845393964) (lf 3539325))) (node (node (node (lf 11208351879) (lf 15771959336) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 15906480269) (lf 8255135803)) (node (node (lf 46732801122309) (lf 123158724870216) (lf 46732801122309) (lf 46732801122309)) (lf 9076653868811560468630) (lf 136903762026697) (lf 3506473)) (node (lf 10551816850933027094542) (lf 35738356211743) (lf 13208337187768711561254) (lf 3539287)) (node (lf 127005875298439) (lf 47833655336967) (lf 16040911023) (lf 126453501706256))) (node (node (node (lf 11342520453) (lf 138550545711156) (lf 11342520453) (lf 11342520453)) (lf 35737416572945) (lf 53331750412361) (lf 8389599329)) (node (node (lf 47832447049751) (lf 125358687682646) (lf 47832447049751) (lf 47832447049751)) (lf 1116998272919437480) (lf 16980287693) (lf 3260721)) (node (lf 10805829789) (lf 7084410014100092207262) (lf 66527500738633) (lf 3539301)) (node (lf 11879653541) (lf 7896134315035445444742) (lf 129757943038128) (lf 126454307012636))) (node (node (node (lf 96217938927759) (lf 109964048269376) (lf 96217938927759) (lf 96217938927759)) (lf 3959857203) (lf 5704933395) (lf 3416479)) (node (node (lf 1777813) (lf 138553766936676) (lf 1777813) (lf 1777813)) (lf 35738222026781) (lf 1761439) (lf 3350935)) (node (lf 417827) (lf 581699) (lf 16712016041) (lf 3391859)) (node (lf 1532079) (lf 8560262142083443769540) (lf 2056419) (lf 125354929586206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1282320c58d0c81 0xf0c2504913877a 0x245e27187e4922b 0x81248cc47b0945) (w 0x1d621a5c34b06a2 0x1e8439b491b8f3a 0x14fc2f382b4923b 0x1a0434187650dea)) (q (w 0x6bc253873b0e7a 0x1bba340c3bd0aba 0x1e743cd491f8f42 0x14b42f885328f37) (w 0x14ce2f484a28a5b 0x248606f827d0565 0x1292491c47b0925 0x249e23d892581be))) (q (q (w 0x33e06783a90935 0x24a644782dd1055 0x24ae42f85a110a9 0x24b646d85a111a1) (w 0x24be16982cf1055 0x24c626184cb1175 0x24c446484c111b1 0x132c26488be9263)) (q (w 0x23cc26388c89267 0x1e8439549339266 0x128424887378e6e 0x1e74381449188f6) (w 0x24de16d8928926b 0x24a449b82d71081 0x24e61a981429253 0x1df6343877d0bd5)))) (q (q (q (w 0x18da49dc60b0c6d 0xb54420493d8c1e 0x1304467493f85a6 0x12f445d4941917e) (w 0x1224a0c941098e 0x1dec39d404987a6 0x247c37249438eca 0x148a4a3c2b1128b)) (q (w 0x1e7439649498bca 0x14a24a6c74b1297 0x1304440494f8b42 0xb24430495190fe) (w 0xb5c41449539056 0x255e4a98955858a 0x1b9a3a6c74f0e99 0x44249ac36f126a))) (q (q (w 0x12b2177c4cf05de 0x1e2439744cf87a2 0x1a7e09384970d3e 0x141a397c1671271) (w 0x22123c4c499129a 0x217249cc87f098e 0x253649f882705ba 0x21a24acc6430cb1)) (q (w 0x23aa4adc8670982 0x5bc3e3495d8aa6 0x38e34c80e292bf 0x50a4b0c91f0e01) (w 0x132c42e496382be 0xb5c3e54965909a 0x235c1a549678f9e 0x8f411d82b092d3))))) (q (q (q (q (w 0x1bbe37782b0847b 0x25ae3ea84c70fb5 0x217a4b6c27d053d 0x2362308c6110c16) (w 0x19624b7c85d019a 0x1a824b8c5f50c06 0x185446c46838d06 0xb5c41346a18c16)) (q (w 0x25d6497884712e7 0x25de30b8615109d 0x106436587470e49 0x170c102497983ee) (w 0xc7c195897b8b22 0x175a4bec6590bae 0x19f4366497f8b86 0x251c4b646cd83ee))) (q (q (w 0x26060648104928f 0x260e373879d0f0d 0x148a4a3c27d128d 0xb2442249858bce) (w 0xb0c4144987904e 0x1f324c3c98705a6 0x101a4c4c7cb0592 0x1b9a4c5c4050862)) (q (w 0x22d4009498d8f3a 0x20f41648872916b 0xb2416e8876931f 0x1ccc3a786ea9323) (w 0x12544cac29f1327 0x12e426588e6932f 0x232425d88bc9333 0x1dec39849999332)))) (q (q (q (w 0x148c24a899b8eb6 0xd561aa8204933b 0x125a49dc61f1275 0x1cca4cfc2a10bd2) (w 0x5bc44249a18e9e 0x57c3fe49a382e2 0x252c3c349a582e2 0x26a63d08760934f)) (q (w 0x16842ea49ab8eae 0x26be4d5853e935b 0x1752365c6cb03ed 0x10dc21249b18872) (w 0x1fd400949b388aa 0x26d603281048feb 0x21124dbc2d5109d 0x21a24dcc2cb05aa))) (q (q (w 0x1e7435d49bb8596 0x14ba373c1cf0dce 0x11b420449bd874e 0x27062f4829c937f) (w 0x18da4e1c4bf0c6d 0x7642ee49c58c42 0x27263c18672938f 0x8124e5c0050d8e)) (q (w 0x1c8a4e6c321065e 0x272620c80051392 0xac24e7c27d0535 0xccc10249d184fa) (w 0x62c29149d38646 0x19ee33e867a93ab 0x1d6424785e50a3d 0x182233ec67f0e5a)))))) (q (q (q (q (q (w 0xe3429447598516 0x1d3c39e49d7891e 0x12844edc6f513b3 0x277e0c581ce93bb) (w 0x148a4f0c0bd0925 0x21fa4f1c18b0ac6 0x12824f2c8870726 0x88c2ea49e788f6)) (q (w 0x12c431b42238bba 0x276c25344b18c1e 0x175411185b293d3 0x9140ec81c093d7) (w 0x27be323820493db 0x17724f8c9db0569 0x27ce1ef844d889a 0x123a38fc74f0e3d))) (q (q (w 0x19cc00249f58726 0x1a1c37746738cea 0x1a1e30685288ceb 0x1bbe14f85e90925) (w 0x175c2ee84350b65 0x21341c988548b67 0x21bc1c9886693ef 0x1b0634286c093f3)) (q (w 0x1bb237bc6850ded 0x272c0fb46858d0a 0x1b1e36381f68ddb 0x10624e5c5e70561) (w 0xc6c10247238e46 0x27ee11281a08637 0x17524fec91b0e35 0x28062d389ff8866)))) (q (q (q (w 0x1aea501c71f07d9 0x1dec38e4a059236 0x281e2d7852a8e3b 0x19b6337866d0009) (w 0x1834308818b11fd 0x19fc39684928cdf 0x1af63bd86bc8cff 0x1972504c9f10949)) (q (w 0x16544f74a0b869a 0x283619f82b693df 0xad2507c6430cb9 0x158c0e84a1184fa) (w 0x27b42264a138316 0x12ec26582cb07be 0x11c1c386210c6e 0x149250ac5450a86))) (q (q (w 0x1ae250bc74f0eba 0x12ec31b4a198f42 0x287626586369437 0x16ca50fc2dd0381) (w 0xb744f681c103f2 0xb2c2a28543008e 0x2854305860d121e 0x288606982b4942b)) (q (w 0x1822511c33f13a1 0x1f3a17ac2f705ea 0x276c25242f7862a 0xc9418d42b98572) (w 0xc960238a1e8637 0x16ca49ec4c31279 0x27ca50fc6370c1a 0x287c1c384bb0996))))) (q (q (q (q (w 0x80412280470c92 0x1514165832503f2 0xc9650a86210a86 0x73a2a1c9450539) (w 0x121c24d45458d82 0x177421a85d693e7 0x93e1278084942b 0x287e085810d12f1)) (q (w 0x12b2512c5c90409 0x3ce31780f30916 0x2464513c7370925 0xc9c487831a9453) (w 0xc7419482049457 0x28b61c68530863b 0x1022517c5e50a7d 0x1d9c29f4a3188e6))) (q (q (w 0x1cf639e85e70e9e 0x267e05e8315133d 0xae6252873d0571 0x147a39ec57d118d) (w 0x165c32c499b9336 0x28d639d84a09467 0x1d9251bc57310dd 0x28643b047658ef6)) (q (w 0x28662be88ba8ec3 0x42403c807b0dd9 0x51c09d813f0216 0x28e639b848e80f3) (w 0x267a399ca170e65 0x125a4cfc7310dd2 0x1dec3ad4a179326 0x28ee51784a48eb7)))) (q (q (q (w 0x28f6253891d0f09 0x230a51fc11505f1 0x1962520c5650ab6 0x19644874a438b42) (w 0x291e01e854a948b 0x1972524c0cd0935 0x18942a78a4b8bfe 0x144c2dd854e949b)) (q (w 0x1772528c625149f 0x12529c57508e6 0x14c1f9467b8cf6 0x17bc2f68a0a94ab) (w 0x296639c84a094af 0xd52396c72d0f3a 0x28e4251435586b2 0x28e623d83598726))) (q (q (w 0x1c1a52dc50f0a79 0x143c29f47078e12 0x197252fc3bd14bb 0x15b42034a6193de) (w 0xc7c1024a6388e6 0x144c2a34a658656 0x28a623d8a2894cf 0x1aa2534c26914c9)) (q (w 0x1ccc24746a98e12 0xf561ea8a628e67 0x298e40380df10f1 0x29ae40080df10e1) (w 0x29b6465839311fd 0x89e01382270345 0xf8a01fc03f049d 0xe1c1f0424f870e))))))) (q (q (q (q (q (q (w 0xf8e1c5851487c3 0xed21efc38707bd 0xe141d843b5870a 0xece1c283b28763) (w 0x19ba258c6230961 0x161c2cf45158c16 0x16762c3859c8b3f 0xa1a0dbc17d036d)) (q (w 0xdf41d0428782fe 0xe7e1be839e8743 0xf2a1e3c37f078d 0xdfc1e443cb86fe) (w 0x16e62c485b88793 0x16da1cec37d0739 0x162c28845b78b12 0x64e0bd81928a23))) (q (q (w 0x26f20cac17b0329 0x184c503466f8c32 0x281e30e8a48937b 0x24da524c55514bd) (w 0x37c50649378c62 0x26ce1c289b2941b 0x1233cc6790009 0x19dc00246718ce2)) (q (w 0x29634980a4800b 0x7da33bc6c303ed 0x1b240fb46938d8a 0x1b0e367821c83ef) (w 0x872362c6d10439 0x1b54121421d8da6 0x90e36b82428d93 0xa1a367c6e1050d)))) (q (q (q (w 0x1c8420c42878dc6 0x1b4e39284188da3 0x134220cc7270831 0x1d0c26846d58e82) (w 0x13463a284d08daf 0x1442370c7550a21 0x1dfc2f545118ea6 0x17ae3c085ea8dc7)) (q (w 0x1902390c7970c81 0x1e8405246418f2a 0x1b263d086c8814b 0x1b0a36ac7a10da9) (w 0x1e7436b46c38f3a 0x1b8e3ce86e28daf 0x1a9a362c77b0d89 0x1d3c26846a78e9e))) (q (q (w 0x1a8e38486a289a3 0x872348c7090d21 0x1c24121421d8e12 0x1c263c887708487) (w 0x1b4233bc7910ced 0x1e4c33846d18f22 0x1a4e3c986928ce3 0x1c32358c7830d61)) (q (w 0x1ddc387470d8f06 0x1b7e3bb86de8e1f 0x7da002c7770009 0x1d1c34741f78eee) (w 0x1c463a387108d1f 0x1b4a33cc7470cf1 0x1bfc35b46d38e8e 0x1be637f86f88d6f))))) (q (q (q (q (w 0x4a37fc8b10025 0xe2400944218842 0xe161c280128713 0x4a392c8130025) (w 0xdec0094727915e 0xe1e1c3801286f7 0x4a1c5c38b0025 0x20bc009441d883a)) (q (w 0x1d0e45280128e83 0x4a3a2c8950025 0x21f400947479132 0x1d4e45c80128e9f) (w 0x4a3aac89d0025 0x22a4009477190ca 0x1dee45080128eef 0x4a3bfc84b0025))) (q (q (w 0x1f4c00947818f6e 0x4600884248027 0x1092005c00b0849 0x604370400f801e) (w 0x14460c08510884b 0x2484370c96106dd 0x62c2924783867e 0x62c4c2829a8f23)) (q (w 0xf5602d83d48f27 0x1e562b285611181 0x1e5e2ba83a70811 0x246c3c9479d88e6) (w 0x4445a4793931a 0x1e86485800b001e 0x15d423983ab0811 0xcfc06f82b28f6f)))) (q (q (q (w 0x204e37b82b28fa7 0xef423d872d13c1 0x168c23785d48e5b 0x212e27b800e905f) (w 0x21962398581080d 0x161c107842d12f1 0x215a43ec5210a46 0x175a44ac84d077a)) (q (w 0x19ca44cc56f0b76 0x128c2538483077e 0x23442af88ba913b 0x1fdc19f88669143) (w 0x23fc2af88ca914b 0xe6c034869e9153 0xa0408480a48d3f 0x1e0e1848782814b))) (q (q (w 0x150e13e85431241 0x1c2c1ce48af867e 0x11fc23e89c89163 0x6ac0d886ec9173) (w 0x9bc133820492c3 0x261630084ac84cf 0x73a4e4c1af14b5 0x153a52fc17d02f6)) (q (w 0xa141594a6f87a2 0x29ce35e878a94e3 0x283c53ac4590f41 0x6bc29f4a778c4e) (w 0x29ee1e7840094f3 0x29f64ac843b0f41 0x2c00780110e9d 0x2a060d682b494ff)))))) (q (q (q (q (q (w 0x2072541c35306f1 0x2a160bd81810a42 0x1bf2543c6a90275 0x7de171834903ee) (w 0x123a067c61d019d 0x256237ec38106fa 0x2a2e1a58a898b52 0x2a0a546c5a90695)) (q (w 0x1dac2cf416382c6 0x1b62547c5870da2 0x2a4613186d98cee 0x167a549c01f0a49) (w 0x19ec3894a95841e 0x2a5e1be801f073a 0x273254cc58b0a41 0x14fa54dc59104a2))) (q (q (w 0x8cc1584a9d8bce 0x5f40bd81d0953f 0x16641cc867c9543 0x5ae0b58a829547) (w 0x14fa552c5bb0bb5 0x8c452d4aa7806e 0xc9c1534aa9846e 0x1d6c3c54aab8c2e)) (q (w 0x2ab628786330a42 0x124c24c83991171 0xd45534aaf8dfa 0x2ac63c38632954f) (w 0x1fc2559c78f0c65 0x19cc36e4ab589fe 0x2ae627f8806956f 0x2a3255dc4290739)))) (q (q (q (w 0x2af64ac8a8d8b1e 0x147a55fc5bb0bb9 0x43c09e4ac18a1e 0x2a4e0c68a929587) (w 0x2b1630b89cd054d 0x2b1e30b832712b1 0x2b2635e878b0c65 0x161c54a86cd0edd)) (q (w 0x8cc11a813e9597 0x15b41e88546846b 0x161c54c4acd8b76 0x2a6601583848b0f) (w 0x1d0a567c01d03a1 0x2b460058011001e 0x752569c71f0f19 0x9a41024ad59592))) (q (q (w 0x2b66036812495af 0x224253fc88d14fd 0x13b256dc6650cbe 0x1e2a56ec49b086e) (w 0x2b7e319878b8eca 0xcbe30b832f1511 0xafa570c43b12b1 0x9c41bc4ae3834e)) (q (w 0x2b9e005874295cb 0x2ba612b825b0d95 0x44005800f0ea9 0x48436a4aeb91ca) (w 0x2bbe23e848e95db 0x177a578c4e50f41 0x1d840e94af38866 0x14842f0865295eb))))) (q (q (q (q (w 0x246c10782090416 0xd2c5304af78f36 0xfba530c27104d2 0x28140e84af9872e) (w 0x281628781af0a46 0x155c4e484490a7d 0x285257dc1af0a1e 0x298457ec56d0b76)) (q (w 0x340424aff8b76 0x119c23687a09603 0x126c21b83b29607 0x2c1e3228658960b) (w 0x1532584c6631195 0x165c33e4b0b8b7e 0x2c3e33188fe961b 0x8144e685a90cb1))) (q (q (w 0x2c4e33188789623 0x1da254cc00f1531 0x19d435c4b158dee 0x2c5e4a586fc8ceb) (w 0x2b9e47d800f15cd 0x123a58cc4ff0fe5 0x2bd429f4b1b9172 0x2bd62ab850f035e)) (q (w 0x2b5a58ecb0d12b1 0xcbc1a54ad784e2 0x2c8648d851e963f 0x702591c4290a3d) (w 0x9462a5854704a2 0xf8a592c3e30c11 0x941ff43e38b26 0xed41ff4025880e)))) (q (q (q (w 0x28ce17d8a32964f 0x23a2594c5c30cb9 0x1fc04c4b2b8cc6 0xd7432e409984d6) (w 0x187c31b4b2d8b86 0x2cc637e8896965f 0x2cce3ae89a1091d 0xac236cc6d904c1)) (q (w 0xad259ac33d0366 0x110c29d4b37836a 0x15b42a34445888a 0x189c5664b398b76) (w 0x151c1928548959b 0x93a59dc61f064b 0x183c24d4b3d88aa 0x2d063148a0e967f))) (q (q (w 0x298224bc9a1092d 0xf825a1c6250b76 0xec5234b45807a 0x2d1e2d185de948f) (w 0xe220a1c07f0285 0x11541f04b4980b6 0x122c5a6c4ad1697 0x16844ac4b4f8c46)) (q (w 0x2d4e06f891896a3 0x2d5641885591075 0xe7e336870b073d 0x28a2517ca2f1225) (w 0xe4c3994b5781be 0x244c39b89f48e67 0x2d6e289852a96b3 0x2d762b485130d0d)))))))) (q (q (q (q (q (q (q (w 0x176a5afc4870959 0x144c1924b6188ba 0x2a3a192c6210ad2 0x1c641f84b63842a) (w 0x2d9e4cd849496cb 0x126207bc0f716bd 0x5fc1584b698726 0x247c3c24b6b82fa)) (q (w 0x2dbe13e829c96db 0x20b25b8c0a706f5 0x15ac2bf88a714f2 0x1d941c1837f0aa2) (w 0x225c39886fc96e7 0x198c43d4b7596e6 0x264c14e4b7785b6 0x2dee05e8b7993c2))) (q (q (w 0x20b25b8c0cb16e1 0xb3c4244b7d85ae 0x2e063c2863296ff 0xe9c4494b83923a) (w 0x228c2af851e970b 0xe0c1be85970b42 0x1ede03087b6970f 0x2e261c0837f1249)) (q (w 0x2e2e2e383cd0a8d 0x15842914b8d8c4a 0x2e46332887a971f 0x2e2406f8a870e7d) (w 0x21ec332889e950f 0x2e5633088b69727 0x17c1f785651059 0x17e1be837f0096)))) (q (q (q (w 0x226429581d70a91 0x184c28986250b76 0x1564451882d114e 0x18cc2a8855f0aca) (w 0x252c3ad8787170e 0x425c3c6fd0e62 0x136427d811909ee 0x22b433088b709ba)) (q (w 0x1cde39b86fc972f 0x13cc44d4b999712 0x2e6627d87f31732 0x2e6e008800b06f5) (w 0x2e76456843308d2 0x2e4e43d8b971725 0x290a50bca170539 0x2e7e4518a438c26))) (q (q (w 0x225a5d0c0bd0539 0x6a43644b999732 0x1b34416823d068a 0x1c8412a82730b6a) (w 0xb8418885df0baa 0x46c5bd843b0866 0x59c3e884e90fe6 0x1054455881102de)) (q (w 0x9f43be87350dee 0x197c39583830702 0x252c3c386330aa2 0x105644f88970dfa) (w 0xf44416855b114d 0x189c08284ad00ce 0x128444d46c98972 0x2e1c44984150d92))))) (q (q (q (q (w 0x212432f8633116e 0x29c05680a9059e 0x1cac48e838106fe 0x227c37e894b0f0e) (w 0x1282364c8971732 0x2a5d1c38106fe 0x3b408c84fd09ca 0x2e8c44d84b9020a)) (q (w 0x1022076c061115a 0xa4274843301fe 0x224c03080ed0256 0x18cc45b8551170e) (w 0x1cac48e84150cbe 0x227c37e894b0f0e 0x1b241bd8b7f112e 0x62c50240299732))) (q (q (w 0x229c296855b1146 0xf441fb83f90876 0x189c27e84ad0022 0x3b6025837d115a) (w 0x3fe0b781670231 0x159402f8ad30c65 0x3fc08280611126 0x15941f7405f86f6)) (q (w 0x42095c37d06fe 0xfde45684e109fa 0x46c0fd81a101d9 0xfdc0048487105a) (w 0x4ac44984ff1092 0x1e3438f882d0096 0xdf40c58b8e81db 0x14c09543f78706)))) (q (q (q (w 0x186424d83a71126 0x5d43da83f71146 0x246c38f80ed020a 0x20b442487870f1a) (w 0x144c12840ed890e 0x228c20ac62b07a2 0x156c2b08893114e 0x1b2641685510aca)) (q (w 0xdec05480ed0c65 0x2dc430c849b075e 0x3b60148487059e 0xfdc37ec91b1561) (w 0x212436480ed1146 0xb5c4168863059e 0x8a40d040ed9726 0x19bc29480610d93))) (q (q (w 0x144c30c83a70f3a 0x156c2b088a71146 0x2e123dac82d0aa2 0x2b4025849b0256) (w 0x18640b3805f020a 0x129445187f301a6 0x247438f83f71712 0x1e1c3c2878d1236)) (q (w 0x21245b8838106fe 0x168445b405f859e 0x186444f85290cbe 0x228c3da83a70a26) (w 0x156c2b08893114e 0x17c31985510aca 0xa416780ed1136 0x2e4c16b882d10c6)))))) (q (q (q (q (q (w 0x3b648e84a080bf 0x159431987b58f0a 0x12cc260889b1126 0xa416b882d00be) (w 0x2e4c431838106fe 0x17e2e3854e8053 0x133a502c1130fa1 0xdfc53c44cf8c56)) (q (w 0xe9c24d4b718706 0x2c9e0128b26970b 0xcb45328b2d0235 0x190c3138b5105e6) (w 0x22b432f88b70c26 0x190c195865896a3 0xcdc1594b8f8c26 0x2e3e2d78b8e9727))) (q (q (w 0x1fca409c8130e7d 0x13743e84a05940a 0x2b84280800a9747 0x22b408e811905e6) (w 0x2e961bd84e30c16 0x2e9e1c1837d13a9 0x1d6c5d385731145 0xdf41c0848f0e62)) (q (w 0x18dc16e882d0aa2 0x2eae48e89e69753 0x12ec247889b0e56 0xdf41c0837f1752) (w 0x21225d4c61f0c16 0x2ea65d48bad85aa 0xe0c1c086390ef9 0x2ec63218b2c975f)))) (q (q (q (w 0x22cc5d28ba9112d 0x1a143af4ba58052 0x2ece22a84ac9753 0x2ed61c0837f0949) (w 0x22b400884bb1765 0x2ede31180a9015a 0x182c5dcc43b0cb1 0x182c5dc8bb69777)) (q (w 0x5960b289b4976f 0x26d619f85010fe5 0x2c925dcc57d165d 0x187c2d08b2f0ad6) (w 0x2c9630588ad0cb2 0x28160a881571409 0x2c9605580ad1649 0x1fcc08984c309d1))) (q (q (w 0x41c44f8a05150e 0x2eec0088b25136a 0x226c59284c9115a 0x26d616d887b176e) (w 0x26d2502c2db10f5 0x2f450b49b58c86 0xf8a543c37d0702 0x126c29383b30ae2)) (q (w 0x225c261893d09be 0x187c3218609150e 0x1f4416a884904fa 0x29c004860b0226) (w 0x2617d80ab015a 0x1f4c37a89d91711 0x46c198884904fa 0x21ec17980090fe6))))) (q (q (q (q (w 0xfe42b58b4e8013 0x182c09481050c6e 0x188c25d84ad014e 0x2c62053c0a9015a) (w 0x226c053811b0262 0x26d417982db0012 0xa44598863174a 0x29e21b849a8013)) (q (w 0x2ae44f8b77116d 0x2aa056c4590cb9 0x2601488b30012 0x812055c55d16e1) (w 0x15c44c54113965a 0xb74416411b87a2 0xcfc4ee89208253 0xb543f9889b1092))) (q (q (w 0xb6c43d84fb09e6 0x22cc431838106fe 0x18da004c0090052 0x2dc2014c6210ad6) (w 0x15cc31b42f39356 0xbd42b983e28767 0x3c05380c9023a 0x121c25683dd07b2)) (q (w 0x3bc25d8b750c1e 0x240068863115a 0x17cc31b411d8c46 0xf663118a1a85eb) (w 0x2e9a1f1c6a70de9 0x1834451855705e6 0x4a416a83d91092 0xf66311863685e7)))) (q (q (q (w 0xbcc43145278c16 0x13941d842f3823a 0x262c227800e936b 0x277601d84b7080e) (w 0xf6625d85f107b1 0x12ec31182f50959 0xf741ec854b0086 0x2408e82f3114e)) (q (w 0x10c256411d8c46 0xdfc5b98a348087 0x1cdc4f342f38702 0x2cbc1bf860f112e) (w 0x226c43182f305eb 0x16ec59d42f3823a 0xe0459989e287b3 0xc9239bc38306fa))) (q (q (w 0x1cdc4518a358b76 0x225c44982dd105a 0x212458cc4c30996 0x227a179c2f305aa) (w 0x26cc2044b2589aa 0x226c2be82f4969f 0x244a5b9c4cb023a 0x2ac5bac76713b2)) (q (w 0x2dcc44981290702 0x229c431811d1136 0x18645c2411d85e6 0x2dce18a829c85e7) (w 0x3c1da84670811 0xf4c4c543b5800e 0x224c25c805b076a 0x12344568b8716a2))))))) (q (q (q (q (q (q (w 0x18cc2a8865f116e 0x4621dacb170f0e 0x12b401e80ff1302 0x225c24384ff0966) (w 0x3bc0068627076a 0x47445980091722 0xdfc58b8a5881ff 0x3a1dac89b0702)) (q (w 0x197c45b850109be 0x18ca1e9c897115a 0x138c08c49818aca 0x225c1e9865f116e) (w 0x2400680ff076a 0x2c9407fc11d1166 0xdf41bf8490876b 0xf4c05e8b7e87a7))) (q (q (w 0x2e5c43d43d38fa2 0x22cc1da889707a6 0x137407f889f023a 0x4621dac0ff113e) (w 0x226c00684dd09ea 0x3fc44f8009076a 0x4ec1f182b2876b 0x22cc1da8b9487a7)) (q (w 0x2b4c09543e3823a 0x16441685650c66 0xc543e840598096 0x225c13e829d0192) (w 0x2c416784951092 0x4ae1be8381020a 0x34c0778bb51135 0x4ac25e8b308923)))) (q (q (q (w 0x1a144a5891d0922 0x18cc3c787870f0a 0x2dca095c1790aca 0x4ac5be449184fa) (w 0x1e74451405980b2 0x1d6c16b882d07ee 0x9f418a829d0dd2 0x33406488490fa2)) (q (w 0x224c263805b0162 0x135c08c412b80b2 0x34095810501d6 0x224c263805b02f2) (w 0x34202ccb9900b2 0x2cc2075c105059e 0x16443d412b89ae 0x227c1da88b707c6))) (q (q (w 0x2408e88b301fe 0x135445b400990c6 0x3c5ce40598cc2 0x47656f8b7081ff) (w 0x2cc21dac5610c65 0x1663c3894b00b2 0xa244f7834b05f1 0x9a41388ad70636)) (q (w 0x2e6a004c009115a 0x10ec22c831b801e 0xf8e45685df0bba 0x15dc453811d1059) (w 0xf8a08ec5510ace 0x218c08e850b0012 0x22b44e68b948013 0x142e2d08b0689eb))))) (q (q (q (q (w 0x81427a8661116e 0x186c456826d04ca 0x11a445680fe89eb 0x13d41f140ff8866) (w 0x2443d80ff023a 0x16ec2ea43e390c6 0x229c45b85a109eb 0x164319855b0cc2)) (q (w 0x21ec07f83e3105a 0x26431811d0012 0x136427b884b1735 0x1664568661116e) (w 0x128444d84f10635 0x252c48e8b3109a6 0x20b41da87870f0a 0x228c02c887b059a))) (q (q (w 0xe04456837f0012 0x226c49287f28013 0xe041bf84f109f2 0x476456831a81ff) (w 0x91c2ed40ff81fe 0xf8e05881048637 0x18ca244c48905e5 0x157c5cf461b934e)) (q (w 0x19c5a788648f3b 0x11cc45183f7105a 0x224c2a888ad1486 0x1254398875b0f3a) (w 0xfde44b837d0702 0xfda3cec0bd1745 0x252c3c38633175e 0xe043ce84950e56)))) (q (q (q (w 0x225c424827d06fa 0xfde43185090012 0x14261be8381142d 0x9f41fb82fb0f3a) (w 0x225c004884910c6 0x1cac48e80fe87ef 0x2f43e884db0256 0x1cac326877c81ff)) (q (w 0x22dc07f84950a12 0xe0c1be838107ee 0x24424886304fa 0x13dc08e4009912e) (w 0x2600484d301ff 0x101a095c315150d 0xf442a643f780ce 0x9f409545098c56))) (q (q (w 0x22dc3e882d51092 0x134c26c84db112e 0x224c05588a68257 0x218a3cec57d0ad6) (w 0x3fc00488b30256 0x3fe185829a8013 0x152a095c48b099d 0xf44311825113ba)) (q (w 0x198c44f44cf8ae2 0x18dc30588b70012 0x281425b857d0c46 0x15f426582f48a97) (w 0x290a17ac54b1136 0x278c5d6454b8c86 0x218c3ce87631236 0x20b41c182f51126)))))) (q (q (q (q (q (w 0xdf42b988a30afe 0x183439b88a28f3b 0x212449e8637112e 0x1e7416e882d05aa) (w 0x1cde30f82f51126 0x26a40558b19114d 0x218c39b82f51126 0x2ac3958b308157)) (q (w 0x1cdc26182d51092 0x1d404e40ab8252 0xcc4521412988e2 0x2c8439c42f58c86) (w 0x226c45384a10aa6 0x170450786270c4a 0x16a4451811d0696 0x256452184df0b2e))) (q (q (w 0xe04456837f0c86 0x2ac459838306fa 0x119c2ee47378c2a 0x177c22885d68f3b) (w 0x22ac40886d888a3 0x1fce0c1852c8db3 0x160a408c5c50bad 0x16c0824893838e)) (q (w 0x22ae22785da914f 0x22b432b8a6504d2 0x137c08e87370b82 0x199432f887b116e) (w 0x2ac4598009113e 0x228c1da8b7c8e6f 0x123c4a587871486 0xdf41c08737112e)))) (q (q (q (w 0x22dc321866510f6 0x22cc004889f0cbe 0x9f454348a38156 0xcb419387d11092) (w 0x21ec45b88a305f6 0x227c43186650cbe 0x225c05588b30012 0x181429440098e6e)) (q (w 0x1994162887a8157 0x31424447378012 0x12262d2852c818b 0x21ea431c613129d) (w 0xb2c45982c500b2 0x22cc39b889f0012 0xafa02cc0090596 0x175a39bc62906b6))) (q (q (w 0x228e2d08a4314d2 0x1d1a492c5330569 0x235c007800b0022 0xce405086ec929f) (w 0x269e1588b35056a 0x102422b803d049d 0x18942a349dd87fe 0xef40e583ee940b)) (q (w 0x18b43ac4a179492 0x1536312854c8eb3 0x10dc1d84a598b76 0x2a1e295802b14d3) (w 0xac0d04ad38a52 0x2dc05f867a960f 0x2c661aa8b40962f 0x64a590c5330565))))) (q (q (q (q (w 0x19e435880e11502 0xf220c9c6cb0d8e 0x5fc07f4b258886 0x276448c40ff82f6) (w 0x248406f8b318dea 0x2d3e1db84a69683 0x20525a8c6631035 0xef429f4b718afa)) (q (w 0x12b25b9c18102fa 0x19844074b7781e2 0x2dfe1c9852296fb 0x208a5c2c18102f6) (w 0x19944074b878cc2 0x2a162cb8a849713 0x26a067c4c1019d 0x124a5c8c47702ee))) (q (q (w 0x2c3924b958c36 0x136427b884b0022 0x1994330881b104a 0x9425cbc8231042) (w 0x105440e4b998c56 0x156c2b08815103e 0x10562a888090aca 0x2dc25c0c91f1701)) (q (w 0xad25b8c55116e6 0x5fc0be863316da 0x3c008872496db 0x116c21e8b9b8016) (w 0x5dc23b8b91013a 0x12c12a825f0f5a 0x20845648aa114be 0x16fc28582048f5b)))) (q (q (q (w 0x14ac2ea82a5033a 0x207423985130b42 0x156c2b08815103e 0x203c3d685510aca) (w 0xb4c16788231012 0x1eb630b882105aa 0x128a5c8c4fb0fd1 0x6744de49f193e2)) (q (w 0x16ec3128a0e833b 0x206c1678b88937b 0x1eb616a88230f5a 0x207a5c4c33716d5) (w 0x1b8a5b8c56b16e2 0x2e760c0817f08f6 0x2e1a5cfc663101d 0x1eb63d6882505aa))) (q (q (w 0x1eb63d682cf101d 0x2c2a5c3c459001d 0x156c31941b98372 0xa8418a87c89617) (w 0x5ec0bf80b10192 0xe72150c7ad1016 0x429185210b32 0x208a5d1c18102f6)) (q (w 0x20225d2c56105b6 0x2e8c5d28ba785ae 0xa7c06186970e1e 0x5fc1858315101e) (w 0x202c0bd80030002 0xa6c4c6891b0f5a 0x205426082f3103a 0x1eb4405817b02fe))))))))) (q (q (q (q (q (q (q (q (w 0xa8640b898d0542 0x2a8452f805304c5 0x1594319878f0d82 0xb6c16b88231012) (w 0x1b7c40781f103da 0xa6c18a80c30d2e 0x415080ff053e 0x11e44c6817b0006)) (q (w 0x6043d6880b0dc6 0x17043ce400182fe 0x7b6326829a8007 0x1eb4405817b02fe) (w 0x206a000c98d0002 0xa8633181f189f6 0x203a34bcb71165d 0xad406f87e90542))) (q (q (w 0x5f400086f1101a 0x8c08242a182fe 0x14a42d281a10196 0x144c30c83a70cde) (w 0x205440f881d0982 0x15442b2855b0ac2 0x59c40488230c66 0x1fa415082d705b6)) (q (w 0x203415a80df01a6 0x205c3d6817f02fa 0x600087870de2 0xb2c1628b7d1045) (w 0xad440640018002 0x19be16d8b9e8543 0xb6c4078a231721 0x202c0be866f1036)))) (q (q (q (w 0x26ac5c2466f8f5a 0x205440e881f1492 0x5f42be85730ad6 0x197c0f846df8aa2) (w 0x208c15a80df0fd2 0x7c60bf817d0cde 0x1bc44c681ed1739 0x202c0bd817f03e2)) (q (w 0x203a000c0010f5a 0x203433081ed858a 0xb2c41141f18002 0x6000880d03e2) (w 0x124a0f8c4c50c6d 0x275a337c6eb1342 0x207c30985a10a26 0x15442b0855b103a))) (q (q (w 0xde45c4880c8e1f 0x203c3e4816f058a 0x95417d8369017a 0x1a1452f829b053e) (w 0x1c3c319878f0d82 0x247c000882502f6 0x11ec3d6880b02fe 0x20341b289d08f3b)) (q (w 0x5f416b82c9101e 0x1f224d5c7ad1016 0x124c4ebc0bd09ba 0x203c332881b16e3) (w 0x20943ce880905ae 0x11ec3d6880b0002 0x1eb45b8880a8f3b 0x1e763ce882296e3))))) (q (q (q (q (w 0x1c3e16b870f1011 0x2dc63328b711035 0x18cc5b8870f101d 0x4412879d0f0a) (w 0x2072387c82308f6 0x20223cec5611486 0x18cc17d879d1356 0x202c0bd817f0536)) (q (w 0x1e1c31c879d8f5a 0x252c37b86850efa 0x208c38787350e56 0x4412818102fe) (w 0x2e1440e470f88f6 0xd8c14d49ab902a 0x1b043428b6b14be 0x15745b987690dee))) (q (q (w 0x1eb4405817b02fe 0x5fc4eb829e96e3 0x275e3d6880b02f6 0x1bc42b1891b1709) (w 0xcdc1928b6b103a 0x2dc440f89bd0b76 0x1b7c59784cb102a 0xb6c16e880f1012)) (q (w 0x4412870f0c16 0x1b7c165880c8dbf 0x138c3e446df8e1e 0x187c49e470f8612) (w 0x1da25b8c6df102e 0x59c4074b738d0a 0xd8c05887e9020a 0xa6c06980df0096)))) (q (q (q (w 0xad45508a5f053e 0x1bdc360868516d6 0x202c0bd817f02fa 0xb2c40685510f5a) (w 0x130c16e880916e2 0x1a5a5b8c6df102e 0x130c00088250c2a 0x2dc43b486df102e)) (q (w 0x2dc616d880e8d2f 0x2b2634b8ac91045 0xa6c558c98d1561 0x59c1bc82fb16fb) (w 0x1a5c411817b02fe 0x2e2619b87ad1016 0x9545c48367101d 0x1a5c55888229713))) (q (q (w 0xb5c387880e9723 0x297c4048b910536 0x205c0bd8ac91712 0x202c00088250dbe) (w 0x37c3f48b6b0f5a 0x2b260bf817d056a 0x19945c4c4d51035 0x1b7c40b8001104a)) (q (w 0x29925c8c6971046 0x228c5218b9d8b86 0x1544451c8210c86 0x20945c8880f1592) (w 0x2e9452f4ac98002 0xb5c1bc880904aa 0x1b04342829b05f6 0x1eb4405817b02fe)))))) (q (q (q (q (q (w 0x26f440f4b9f82ce 0x1e3c31985531747 0x203c564881d173e 0x208c00088251722) (w 0x1fa45b583370d2e 0x5fc0be82b501be 0x2b2603381048fd3 0x16a42a9834b1745)) (q (w 0x15444518959103a 0x206c3328633101e 0x1e1414d82fb09aa 0x1fa4378891f131a) (w 0x18540bd882102fe 0x441286df102e 0x1eb440586971046 0x203433281ec8fd3))) (q (q (w 0x2e2434b88230fd2 0x1b7c40b8001104a 0x17c431a83d88003 0xf662b583d883db) (w 0x2d4400084f31031 0x2e1234bc60b104a 0x12ec40c46df8ac6 0x15f44d547e98002)) (q (w 0x1fa431b85510ae6 0x206431186e90eb6 0x297a3f4c6970002 0x1bdc36089d106c6) (w 0x207440a86df0ebe 0x15442b9857d101a 0xa6c25d86370596 0x5ec0bf817d0fd2)))) (q (q (q (w 0x1a5c00088190c46 0x1eb440582dd1012 0x148c1f4853e86c7 0x26a435e875b03a2) (w 0x5ec0be86e50dd2 0x1c3c41246978302 0x207c34b80ff0536 0x15f42b5881d102a)) (q (w 0x5fc25885510ae6 0x205c3d6880b02f6 0x3fe000881906c6 0x3fc404857f0961) (w 0x440c8363102e 0x137440d40ff96e2 0x1f2407f88230cca 0x5ec0bf829f017a))) (q (q (w 0x1eb44058615102e 0x2a8453983b486c7 0x12c01e8809082a 0x12b408282d7058a) (w 0x3fc41180011032 0x2db416b84148d2f 0x34c07880ef101a 0x208c00088190d2e)) (q (w 0xd8c407816f01fe 0xa7c05880bd0f92 0x1eb4405817b02fe 0x184c40e85f30bda) (w 0x2e6a1b1c615102e 0x157c5c244159042 0x208a2f9c0ff1046 0x207a34bc0ff0c66))))) (q (q (q (q (w 0x206434b8553159a 0x1a5e07f88230002 0xa8606980f10541 0x1e1c2f986971029) (w 0xd8c374898d0eb6 0x205c309881d0be2 0x18420243638c2a 0x3a409546978756)) (q (w 0x291c4c58b868257 0x151c34b812b0e4a 0x2084315851307a2 0xa8234bc0011032) (w 0x440c817f02fa 0x13544eb88168543 0x207434b88148dbf 0x3fc41185610aca))) (q (q (w 0x4141ba89bc8d2f 0x1bcc35e81d10096 0x26f21bac17b02fa 0xdd45b5870f866e) (w 0x2c4387894686eb 0x5ec0be869706ea 0xb1440687ad1016 0x2b8420a4375974e)) (q (w 0x283c2e185c114ca 0xcdc31386979042 0x175a387c0011032 0x9542da88a3150a) (w 0x1af43b28a5f0a7a 0x274437886f31236 0xb5c404855b0e1e 0xb144068375103e)))) (q (q (q (w 0x3fc411818102fa 0x5f61b187ad1016 0x2e5a0c0c4f31035 0x5f60be880f01fe) (w 0x203c3138a8b0d2d 0x440c88210cca 0x206a1bac0ff1046 0xa6c17d83750dbe)) (q (w 0x5f415086f1131a 0x202c0bd817f06c6 0x1e1c3ce417d8f5a 0x1d7c48d86f70d0a) (w 0x228c321881d0be6 0x3fc4118665101e 0x12cc40b84b51036 0x20640be84b9102a))) (q (q (w 0xac1d8417d8002 0x2f4558829e8543 0x3fc411817b02fe 0x283a0bdc7ad1016) (w 0xcac532834b0b86 0x440c86271042 0x18540bd881682ff 0x13943e4817f06ea)) (q (w 0x199440784fd082a 0x3fc41180011032 0x5ee412817d0aa2 0x206c27884d90829) (w 0x440c882502f6 0x208c32f818082f7 0x440c817b01fe 0x3fe1c185108003))))))) (q (q (q (q (q (q (w 0x25620bdc3830849 0x1304062417d8c16 0x4ae25c812a818b 0x29720bfc4c707a9) (w 0x154c52d41818aa6 0x5ae13b816a86c7 0x142a08dc4b70235 0x18bc07b43758c26)) (q (w 0xe0e26387b681ef 0x2920dcc56f0371 0x5243c140a58166 0x10562a98aac87ab) (w 0x2bfa212c61514f9 0x2ec34f44b58c4a 0x144630b8b108a17 0x12d22f9c5571391))) (q (q (w 0x182c58e44b5883e 0x156c2b088f68d2f 0x117c0278b1a8d3f 0x2fc1f683ef08c2) (w 0x143c4ea46df8002 0x1c960088a988e1f 0x1c3a3c1ca4116a9 0x1bb237ec5530dfa)) (q (w 0x8cc17180a1154e 0xad40e7829f0536 0x1bdc360868513a2 0x1bb600081af04fa) (w 0x1bb40e7820b0535 0x6bc13e86c10d0a 0x8fc33a81ce8ddb 0x17cc0d785571552)))) (q (q (q (w 0x2a9c05086788ceb 0xa7c29182b5003e 0x1ae44c6891b123e 0xaa4004827d0d76) (w 0x6bc2ab818b0a1e 0x5c14f479d8002 0x2413e86850dda 0x11fc2f546ed8552)) (q (w 0x2a5433c839d0c76 0x21f400d83e9085a 0x1bb43af85230a42 0x1e740e881cf0062) (w 0x1b2c33b87110ed6 0x14fc57d82a90012 0x19d428781af0aae 0x17cc2c4818b04fa))) (q (q (w 0x12142f547118002 0x22e42f544858c7e 0x2a3c386863d073a 0xe76000842d0e46) (w 0x17ac336847d1161 0x1c441ce863f090a 0x14841f4842d041e 0x24376875f0a46)) (q (w 0x17cc2c48afb0552 0x14fc0e88031039e 0x428781af0aae 0x12163ba85b8873b) (w 0xe7a386c191053d 0x264c151439f8002 0x196417d87758926 0x1d6c50b85228f3b))))) (q (q (q (q (w 0x1cac39889a90e3a 0x1eb6287847b13ea 0x1ede48f891d1249 0x1f2614f8ba90a45) (w 0x413086d9156d 0xb8c17282b08db3 0x8cc4e5853c85c7 0xef429d42e5846e)) (q (w 0x23b42f988368a77 0x143c29d47e990da 0x202e47d8ad09013 0x203e27b880d89b2) (w 0x34240ac56d0809 0x1292068c00d000e 0xe7c2474817877a 0x36414282b49033))) (q (q (w 0x19b434a80c09037 0x8240ca40c18002 0x207e3db8784903b 0x2e0c48c4821876a) (w 0x20960aa87c29047 0x21f62c7865f1489 0x228e3d581550f8d 0x228c0a5814f0f51)) (q (w 0x153c2c88a248f53 0x443c048a38c4a 0x1e063e0800f0016 0x1e23e0c7170791) (w 0x450f40798002 0x249600089609163 0x12336c0010cd9 0x433840058002)))) (q (q (q (w 0x22e600088b88ce3 0x19ca33dc0010cf5 0x433c46738002 0x1b2e00086ca8cf3) (w 0x1b1a366c0010d99 0x433b46c78002 0x1a4e00086928cef 0x2aba44ec0011139)) (q (w 0x44bc49478002 0x25e60008ae892c3 0x2a5a4c5c0011521 0x456549ab8002) (w 0x7de00081f69393 0x2c5a4d3c001134d 0x40c949cb8002 0x130c25988e68003))) (q (q (w 0x275625d88cc8327 0x4f24ebc6790d95 0x64c4ea4a1780fa 0x62c41a49d58c62) (w 0x118c3e24a1f91be 0x10b42cf4a259196 0x62c287870f0a42 0x1a741208ac29483)) (q (w 0x291e33c86730d96 0x1dea344c66d0d11 0x23c4008800b001e 0x169c23685d494bb) (w 0x29ce33d841894bf 0xde253ec33912f1 0x179c29e417382e6 0x1e1437b89a9056a)))))) (q (q (q (q (q (w 0x62c14f4a858f1e 0x283a548c27d1517 0x1c40494a97973a 0x5ea049c05d04ce) (w 0x99e1de83bf1396 0xcd2071c67101c5 0x3020ffc1f903fe 0xc245d040c18142)) (q (w 0x2a861c78a729533 0x248c24780bb016a 0x2ab61df83b908f6 0x2abe2ff860705f1) (w 0x20fa55bc5e713c5 0x11ec5ca4ac384e6 0x1a144a586ee9597 0x1752377c78f0f0e))) (q (q (w 0x2b462c7859108e6 0x163c2ca86130cb1 0x14a4150852a95d3 0xa862c9858f083e) (w 0x196257fc1a70a9d 0x2c462c785950c2a 0x152258bcb811241 0x62c0ea4b1b8ace)) (q (w 0xed42a2878e963b 0x165430b86588a8b 0x2d4c4014b518b1e 0x2dae06f82b896ab) (w 0x2742588cb11121d 0x156c5614b6d835e 0x202c0c586ee9587 0x2dc6211841f15d2)))) (q (q (q (w 0x1a1c29582d1160d 0x163c0fe860d0ae6 0x60c51642d18b26 0x1b0438f81d507e6) (w 0x163c4c0878f0f1a 0x242c02984630b26 0x139a516c3a7118e 0x2ba420f82a115a2)) (q (w 0x6bc162887495d3 0x18cc3c786c103a6 0x2ba42ba88c700a6 0x107c2118781107e) (w 0x231c0298ad495d3 0x14a429885750306 0x1e042c9858f04aa 0x242c20f842304ee))) (q (q (w 0x3dc07986fe95ab 0xef443a8aeb095e 0x74c1f781af076e 0x1e3c3c686c10e3e) (w 0x14c211841f0c66 0xe9c1d788f1118e 0x2ba456a838d145a 0x1e0441f825506ee)) (q (w 0x2b0c20f842304ee 0x1972079c2d11216 0x3cc2f685910b2a 0x21d2079c8fb06e6) (w 0x18a427d88e516aa 0x16442ca865d0c4e 0xb4630f865c81ef 0x15140c582cf10b5))))) (q (q (q (q (w 0x18a443a81af04aa 0x242c41f85570cba 0x16542c8837305a2 0x6bc0e940f381e6) (w 0x12be1c987ac883f 0x8044878a2b16a1 0x3ce13980f28dff 0x1f02516c6250cb9)) (q (w 0x62c42d47c18cf6 0x16442ca8a2c9587 0x3ce079890306e6 0xdce2958b070a51) (w 0x175256ac0d90945 0x164459d447788ee 0x164423b4ae98b26 0x7f413c84778b1e))) (q (q (w 0x23c2583c0f30402 0x2ba44858b070cca 0x2232574c0f3111a 0x2d460798b078cca) (w 0x242c5a884f311e1 0x216a5aacae90ad6 0x2c425c1c18b0586 0x12825c2c2fb0616)) (q (w 0x216c5c2829b0bd2 0x11ec4fa4b858586 0xb0c5618b84970f 0x22341db8b8711ae) (w 0x23ec463883f01e6 0x19844874ac391ca 0x69c5c181ce970b 0x252c48e8ac30a9e)))) (q (q (q (w 0x1e1c3c286c10d0a 0x18b45aa86330f1e 0x20fc12a85930b22 0x159c47d856d0aa2) (w 0x2b0e574856b1216 0x19941af84fb11e1 0x80c2c88595145a 0x15ac4858ac3111a)) (q (w 0x2b0e10080f315d2 0x19944854ae98ade 0x2e0e0ec854896ab 0x2ba45c4c6250a91) (w 0x2e462c98591008e 0x164c2c88ae91705 0x2e441ef862b1586 0x2ba42a64b838846))) (q (q (w 0x76c5024ae98b22 0x2b0c2c9859115d2 0x2e240ec8ac283b7 0x16440ed8b830ada) (w 0xa6424c41d98b26 0x84410c852083b7 0x235c23d87b49587 0x23941de84d50c66)) (q (w 0x2b44463855909e6 0x1984332890f11e2 0x76448180f3111a 0x1ed416e890a8f6b) (w 0xf1c33d871695a3 0x2e0e1c9870e95d3 0x152517c3bd145d 0x38451d40558d12)))))))) (q (q (q (q (q (q (q (w 0x28bc4724689878a 0x21d41af81af09fe 0x157407982030402 0x26a448e81d91206) (w 0x23ec25788e49477 0x182c59782a10976 0x24f446b8663121e 0x157430f80f3111a)) (q (w 0x11d40ec8903118e 0x23c43da890b0baa 0x2b4441f827908ee 0x163c100859103fa) (w 0xb5442d42a181e6 0x6bc35c81cf0316 0x95416588751476 0x19742a881d91206))) (q (q (w 0x187c150857311f6 0x28ba23bc5910b2a 0x18a44728875035e 0x16442ca865d0c4e) (w 0x223423b8b54895f 0x1cf45aa447781e6 0xa84079888d08ee 0x2d442bf890a88ef)) (q (w 0x11de1508477107e 0x200a39ec5770541 0x18a427d8875067e 0x16442ca83370cba) (w 0x28ee06f86808f6b 0x18a427d88751006 0x23942c885950cba 0x2a741584ad189e6)))) (q (q (q (w 0x1e3c3c286f71352 0x240c43a81af0c66 0x3cc44687b503b2 0x186415d86088f6b) (w 0x128423c847b11ae 0x260215dc5930b2a 0x18a415d891d0f0a 0x239456883bd0f6a)) (q (w 0x231c0ec890309e6 0x154439e883f0aea 0xaee23b88f10542 0x223423cc4d51709) (w 0x34c1f1473d81e6 0xf8e23d89190926 0x1941f1847911ad 0x252c48e8177098e))) (q (q (w 0x223431987870f0a 0x160c27988e501e6 0x154410081fd04f2 0x76631880f303b2) (w 0x235c2c08b87118d 0x18cc3c3894b0e7a 0x2394150855103b2 0x23ec23b88f109e6)) (q (w 0xb2c1af41d98576 0x242c30f865d09f6 0x165423b88f103b2 0x3cc10182010b22) (w 0xbec1858a4481e7 0x4120ecc58f0b2a 0x73a150c4ad168a 0x15d447d42bb924a))))) (q (q (q (q (w 0x11c0214477918e 0x24744d48a2e8087 0x1b36366877888f3 0x296a39ec55d0f59) (w 0xb423b0c9df0ec2 0xb462c88595066e 0x3cc2c785910bad 0x1bac4d089228f6b)) (q (w 0x2a7623d848e948b 0x27f628f89fd07d9 0x2b4659f80c909d9 0xa6a59fc5e91225) (w 0x9f45b68b51928a 0xa6a0ecc18b03b2 0x62c5a84b878316 0x7625c4c27d16a3))) (q (q (w 0x223443a885b05a2 0x23ec16d82cb05aa 0x15ac2b9883f1206 0x7663da86350afe) (w 0x282a168c3930929 0x18d62c885950c52 0x14fa505c27f0535 0x19e44bc4b91924a)) (q (w 0x61c12d81d4972b 0x6341cd8522972f 0x6c41e281809737 0x2e76383836e8363) (w 0x2e7e36381ad0ce5 0x16442ca86270cb9 0x19741ad85029743 0x18a421185910b2a)))) (q (q (q (w 0x2e8e316854e8847 0x2e960ec8acb1215 0x3dc16184fb06bd 0x235c3198785123a) (w 0x242c101820109aa 0x242c4788b8503b2 0x3de167888d03b2 0x200a100c4dd0fc5)) (q (w 0x1f8e19b83531242 0x8025d3c06710c9 0x135446b8ba5017a 0x216c478888d170a) (w 0x8060ec890b01ee 0x200c0d780df0569 0x1f8c51684fb1206 0x21d413e85910b2a))) (q (q (w 0x7644858b810c6a 0x18d416b883e8c6b 0x23c407b885b0402 0x3dc27988e481ef) (w 0x15443da40f791e2 0x14f207bc0f70403 0x141421146358bc2 0x228a211c0f7093a)) (q (w 0x7f40d382af169e 0x1f4a0fec5930406 0x3da101c0df0a66 0x1ed60ec890b160e) (w 0xacc0d781fd1205 0x1bdc06f87b70a66 0x7f63c2891d0f1e 0x1ed437fc65f0dfd)))))) (q (q (q (q (q (w 0x3dc0ec890b10b6 0x23c607086729147 0xa6c257818b08ed 0x28b42eb82fb1206) (w 0x16543f181671506 0x9f4079858f0b22 0x24743c786850dee 0x7f440187851352)) (q (w 0x242c4518633107e 0x7f6211887503b2 0x108e07b81d916a9 0x1ed223bc5ed0cb1) (w 0xb5c44641fd83fa 0x1a220fec1fd0846 0x8fc29e4423836a 0x9ec57144af8472))) (q (q (w 0x1a14360829b039e 0x76437f890a8d13 0x12ac2a746ff81ee 0x239419b8ba08957) (w 0x1bfc3da47e383fa 0x62c2b388fa8dff 0x1a145b6829b1206 0x175c559827d0dee)) (q (w 0x163c2c882c510ea 0x216c3f187b501e6 0x20fc0ec890b0dfe 0x29ba079c7b505ae) (w 0x69c0d789030c56 0x167a2c7c5930b22 0x200e33987e38eda 0x1b7a446c2c50f69)))) (q (q (q (w 0x231c2a78393076e 0x23ec0d3858f1206 0x184c5b889d116da 0x21f448783370bda) (w 0x252c38f865f1742 0x1e3c3c3878d0dee 0x165444688750c66 0x22b42c985850b22)) (q (w 0xbec0fe88e501ee 0x242c37f885b01e6 0x1bb40e841fd83b2 0x2c422c2c18b0a1e) (w 0x242c0fe88d70cbe 0x3cc17d80f703b2 0x3ce3da82d7107e 0x27d407bc3931291))) (q (q (w 0x2a642f489e083b3 0x27420fec6851296 0x19ca2c7c337034e 0x8040794591817e) (w 0x128401b80c081e7 0x1e1448e847b1046 0x1b52100c0590c66 0xe6424742ed85da)) (q (w 0x7d4367877c8b27 0x11242dc41f58b1a 0x10540e48a5b0302 0x2aa43b78779152a) (w 0x161c0e58a5a8303 0x162c0fa45958b12 0x206c2c48a7283eb 0xa1a367c1af0be6))))) (q (q (q (q (w 0x1df4143c5e305da 0x8c40db42ed8c76 0x29fa36fc1d103aa 0xe40e846ed89b6) (w 0x74c0f581b68dff 0x1ed636f881d032a 0x22143e784dd1121 0x1906320877c907f)) (q (w 0x19e435a86b30f69 0x20740e847b58ce2 0x1f0435981af083e 0x1374486485b8cf2) (w 0x74440e81d290eb 0x223632f884290fb 0x246c3e085950831 0xdfc3c289a90f0e))) (q (q (w 0x62c18482a286ff 0x3c008877e8b2b 0x197c42f48a38016 0xc1c0c782a2915b) (w 0x15b423983fe918f 0x21c4472c4c711af 0xb143b848fb93f2 0xe541dc8a729207)) (q (w 0x59626381649217 0x1f3200bc017159d 0x162c3be490f89ba 0x15b452c458b8b1a) (w 0xf8a4a4c8bf0b1b 0x123c02583e91272 0x247425087871296 0x1b1a1f1c47b0f0a)))) (q (q (q (w 0xe4c3da425984b2 0x15d444a47b5803e 0x29be298852d0a26 0x131c239857507fd) (w 0x2ace162887294e7 0x41416284c713f1 0xef436f4acf82f2 0x24402a4ae387d2)) (q (w 0x164105821703aa 0x2c1e162886c842f 0x123a588c2c510f1 0x144c5024b4f87d2) (w 0x232a502c5670b76 0x1b4c07f4b5594e6 0x19025b8c3b9077a 0x19061dc8b710da6))) (q (q (w 0xd0402a814d06dd 0x19cc4bc86c703a6 0x16449280590cf2 0x294652889068da7) (w 0x21825b8c629057d 0x2c625c2c7cd065a 0x3cc1aa4b1981e6 0x221a5d0cb7106ab)) (q (w 0x9625d2c86f058a 0xb14445425984ba 0x18a45274bad90e6 0x198443c88ff120e) (w 0x23ac26e87dc949f 0x144c4e987de975f 0x184c2d08a430a62 0xe345d78bb581e6))))))) (q (q (q (q (q (q (w 0x74c11781a7149e 0x18e431f89790d8e 0x99c1c787230efa 0x11ec1dc83bd07d2) (w 0x1e3c3608785017a 0x6140c183b70c66 0x13743ea4a4f852e 0x15d42964bb7917e)) (q (w 0x2ebc5db8bbb8b42 0x2d5447f4baf8306 0x2f45278baf11ea 0x2dc33c8673076e) (w 0xe3402c8037017e 0x18cc3c3894b091e 0x1b4a527c66108f6 0x9fc14a89790d86))) (q (q (w 0xaea361c0590cf2 0xa6c1b4830705fa 0x10b421787c10d86 0x293c571839f0816) (w 0x1e3c34286c10e0e 0xdc33886b501c6 0x123c02c80b7017e 0x11ec31987871296)) (q (w 0x23bc43a87e08577 0xaee33080bd0576 0xdbc1bf81370dad 0x1540db814d0786) (w 0x167c0ea81cf03d6 0x9fc14a852112f2 0x1b0438385e30bce 0x1dbc33c80e30f1e)))) (q (q (q (w 0x16401b86710d6a 0x1e1c48d818b0b0e 0x2c9411d8090829b 0x290403786c700aa) (w 0xc1c17e81d5039e 0x53414d836906d6 0x62c1c983990b0e 0x1b0405e86610576)) (q (w 0x246c3c786910d0a 0x1a2c4e5876f0e2e 0x2fc05b80370ce6 0x2474250848f00b2) (w 0x1e1c4a588230f0a 0x19a20a6c47b0c66 0xe3c391877d0c76 0xa5c23d83b904ce))) (q (q (w 0x23ac5678886852b 0x219c162887e8577 0xf8c5398b0686d7 0x1e1448e84a1076e) (w 0x1e1c4a5848f071a 0x12c15d836b08f6 0x8dc52381d3028a 0x1b1c492853d047e)) (q (w 0x19a4329863d0bc2 0x1e3c35486c101a6 0x19cc07189a90f36 0x1f04216840d175a) (w 0x252c247839f0816 0x16441180370f0e 0x18cc3c2891d0942 0xa6414a823788f6))))) (q (q (q (q (w 0x2dc33980b1030a 0xdc4e587a7017e 0x2474250848f00b2 0x1e1c4a588230f0a) (w 0x5345d6847b0c66 0xc0c49242bb817a 0x102c3e08bad046e 0x1e1c4a5848f073e)) (q (w 0x128402c8823006e 0x11ec3198785123a 0xc4c10e436b8cd2 0x10bc21681cf06d6) (w 0x19c435a8ae3073e 0x128401b878f0d82 0x1644118785123a 0x18cc3c3894b091e))) (q (q (w 0x15210ec66908f6 0xdac18181d104b2 0x2b8c5d68673046e 0x123c02c86710d6a) (w 0x208c01b87871296 0x11ec3c2891d0942 0x19a4319878f0d82 0x57450b4237843a)) (q (w 0x7ac12e810f068e 0x1aa410e823703de 0x1a7434686fb01c6 0x103420586730d5a) (w 0x19c435a8ae3073e 0x128401b878f0d82 0x123c4118785123a 0x11ec31987871296)))) (q (q (q (w 0x1e9c05882bb00b2 0x2dc05f80371396 0x1e1448e84a100b2 0x53423d86331046) (w 0xd341f1415d817a 0x2b3c430421d96e2 0x268c3e7423790da 0x1a2413d834d043a)) (q (w 0x1a1441180d30536 0x1b040e781a703aa 0x97631486330f1e 0x8141f1834d15c9) (w 0x2440a2821d0516 0x1bc363822f0476 0x69c345878f0d22 0x1054592831301e6))) (q (q (w 0x97417d86510606 0x73c0258055046e 0x19cc3c786c103aa 0x2eb438b80bf016e) (w 0xe640c58517017a 0x252c247815d0726 0x19a405880d30f0e 0xdc4e587a7029a)) (q (w 0x18cc3c2891d0942 0x2b2c02c882308f6 0x8c402a81d080df 0x16433986c704b2) (w 0x8de1818a0a843b 0x19a40378af7043a 0x1a1436080b7017e 0xdc4e587a70f1e)))))) (q (q (q (q (w 0x62c0a68bad00b2 0x1284247815d0726 0x2b2c4118785123a 0x11ec31987871296) (w 0x53602a86de80df 0x5761b781370249 0x65440e830d0426 0xbfc492425d8292)) (q (w 0x24409c836f061a 0x1640ea81cf00aa 0x42c09241398292 0x1f0409c836912f2) (w 0xe7c2058429085e 0x1acc0fa825d15c6 0x19e400281490d6a 0x7c06080e30ce2))) (q (q (w 0x2840378059091e 0x1a8c36087071596 0x1e1c4a5878f0d22 0x1e1448e84a1006e) (w 0x4e6411847b0c66 0x97619d83410d8d 0x1ec11d805503a5 0xbfc09086c7027a)) (q (w 0x19cc12e814906de 0x42c56c407b80b2 0x1ec1b4897904be 0x7d424789f50732) (w 0x19e400281490d16 0x61c06080e30ce6 0x2840378059003a 0x1aa436087071596)))) (q (q (w 0x1e1c4a5878f0d46 0x1e1448e84a1006e 0x4e4411847b0c66 0xc34035815c8477) (w 0x1640ea807b00aa 0x53203dc1490142 0x1ad403d825f0302 0x304071867b0ce2)) (q (w 0x123c4fa801f0732 0xdc09c823b0b0e 0x246c48e89a90942 0x1b0435486a31296) (w 0x1e1c3c280a10e0e 0x198431988230f1e 0x1bc565805908f6 0xf7))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28317776298909169624835092882556359134184931999748),(1,127557242003632),(2,1805979735667294212),(4,1491011),(5,128656686547077),(7,128656686547079),(8,128656686547091),(9,702641815212294172),(11,10920940888539839766533),(18,8560262142083443769477),(20,136905574113496),(31,113260906135695),(33,9076770979996205637767),(36,64987179143083960426365063),(42,21763099804354644795244548),(44,67),(47,9076838540037729075366),(55,299612925120538728936814059561),(60,47522050948155554692703369871835144196),(61,299612925120538728937552265257),(73,579414275919322380636620177541),(76,7674633752569565028492),(82,124824616379946375282081811),(83,9002984002601856114836),(85,9003074085041039106244),(86,137455463948478),(96,19949194611138482535448580),(98,125908377215123),(103,959382182841196677),(104,954862087519248519),(113,19949268407121976427069444),(117,4381525419301992269962623283429508),(118,227054990278726),(121,235),(123,107598235323379625314820132),(127,222108194734179),(137,9224480051018453057695),(141,9187518998432538239112),(142,13826097219),(148,7563957791726800871560),(149,127008023060627),(161,57430433512784046031290513),(177,869298093987979421),(178,8301940144115641647249),(181,106115489849489),(185,7121298999746992775313),(189,224307217989731),(190,139104932954300),(191,127008694149255),(192,67797889194714520402310277521419411497),(201,119311306784854),(202,10773348927599370608644),(206,9335097462319832539309),(216,108203325431501441642864647),(219,10847144912193109417990),(220,1108012515215138985),(236,107606942200102011332534308),(237,12544168813478311010341),(246,16712114407),(248,9187586568371679535305),(250,124836348752399673659392018),(251,32038895686789422668677150),(254,15976758415610691887133),(255,864795044384989340),(256,299612924788488310267100438532),(257,12618969110134936494111),(267,221518342828355277054510710555201892733420410266238980),(270,3300654586387531125167019565098061517612433412),(273,130857454665901),(275,125355601207437),(282,10551758312384275669014),(283,1387177408666705956),(286,1396146124410445839),(289,130870278536229392593764366),(295,1035945575865442438),(296,609136625549358428175966994566),(300,14610298719827592028177),(302,14610298723676822274079),(307,2028486098790218399601680219283477),(323,1022660577315181930888208736274),(330,20741971894006922287534508862499740115981825983041424396165141),(336,40878426359450087458638502489129926804),(348,2109625640725028670359478737354774),(360,12544240880419607224340),(369,1396149423549374502),(370,886458763716739078921877053478),(374,8377635459642430307020591746940946),(375,1270082716897075218),(377,8449581680390569533588),(378,139103590326429),(379,7084252354570109820981),(397,1071986467646464175),(398,1053948428361777309),(402,136905171460325),(407,16980025517),(421,128655814025388),(426,12819292332),(428,3726634162791658364950),(433,13208413752811003355174),(441,604186074354943536044875022504),(442,139103590383803),(445,80273342496835),(449,125909182521477),(450,108311694327940),(451,109411205955716),(452,116008275722372),(453,124804368744580),(462,59488956659663841706005026728650768388),(463,247610980104290664207699984388),(464,11953940565911115702276),(472,954875284611965060),(473,1121531563521908952),(474,206716307021865),(483,12027664488512367419398),(484,12027736546106405347334),(485,12027736550504854511622),(489,18740379571072435893780502),(490,26296534901074886576562205),(492,16711999714),(495,963883583378350214),(496,1035941177416278150),(507,8560262142083443769513),(522,544994935452770340),(524,15053020595190753755202),(526,112709740839044),(527,89464348038150891925479432),(528,113809252466820),(529,108211478896886720403791879),(530,9335169511116435325048),(546,13208337187768711651407),(550,1071984268556165296),(552,129757943029936),(571,1139548161256030396),(572,15237479035876024066086),(578,217710752022574),(580,1044961020786090148),(584,11363757329598631878676),(587,1932090974889607188),(597,74357719596934553157288087),(599,13208337187768711503919),(600,136904768676053),(602,127007351972033),(615,616564870247980526487073112232),(616,1932111316458815514),(634,129757943226576),(644,8781695141207319584934),(645,250089580634849888059726635013),(648,9335178529859219923118),(650,1121531005711491109),(659,1139547610493419735),(662,1062977070777794724),(665,188022327238678),(669,108202919607636519910301769),(673,26296424243129542303277076),(674,36573843420999817516859428),(677,16980418748),(678,1071984270166769830),(706,589428548463732511108972005697780283940902),(707,1603340298196131876),(709,227056332455986),(710,127007083511974),(711,1396220899052937269),(712,119989023840511190087385094),(713,1531279404348096589),(714,93091014645392451370721300),(718,1639370194458083372),(719,1639378441399271468),(729,76171108339870595208839340),(731,201218077802574),(732,201218077605934),(757,1945622115810689074),(761,13208364209366676987945),(776,136905640345652),(781,22885113960),(794,13208422760010325221414),(800,37726393804102581224824900597173621106602242687026),(822,1751936540138848260),(823,169880251416596),(824,1769950938648330244),(825,1787965337157812228),(826,886396201694677381888801579044),(827,1751958533056086060),(828,1823994134176776196),(829,1842008532686258180),(830,15385071003414905397316),(831,229253879316500),(832,3800421132487614603286),(833,3514653),(834,3547445),(835,9187541525778134745284),(836,589409937122046760968407870430560546791460),(839,3318031),(840,3547409),(841,1769972931565568044),(843,1032518466509423057179855462468),(847,1035953266741813289),(848,139104663568468),(849,3547421),(851,3514655),(852,3547423),(856,3252517),(859,3350823),(862,3481897),(864,3547433),(866,128452353101016640017170444),(867,1783483730447679532),(868,1067452079008948356),(869,1819512527466643500),(870,1652879341253935148),(871,32704555890997843541900107150508521062232009785348),(872,14352044320389790793794),(874,1860053722420887578),(876,1176501089039917271056484411686916),(879,6004321182859828938078344638955526),(880,11474167581912007573536),(881,1878068121400131634),(883,11400556238304780271652),(886,1013423178742210624),(887,1697903792319922196),(891,3547447),(892,3350845),(894,4464575992129231691817),(895,89464347894028006462652423),(899,3547457),(900,3187055),(902,11363649242107861958661),(903,107598235332395619655786537),(904,886396201694690895436865437737),(910,3481929),(911,3514697),(912,1837536825943212090),(913,14610298737421724516418),(914,1053955576194179237),(915,80273342496875),(918,3800421139085892427805),(919,869282149592907918),(921,32644834507272616415928356),(923,824256599485046934),(926,31133566489239492303028265),(928,756685010740740136),(929,1026900988382969956),(930,900800198816596040),(931,954843394345042004),(934,3514721),(935,864771401797632064),(937,1134987379439861884),(938,963850593599782998),(940,75566866777478066511241399),(941,3481957),(944,272378244514577812723161440294),(946,3481959),(952,819735405523927094),(954,3136315820688974053396),(955,1035908187637710950),(957,1008886589873487968),(958,1860053722890649650),(959,810728206269186100),(960,113263389048848),(961,1035937876733272169),(964,3579051200253008281620),(965,3088743),(968,107598382910851808959569961),(969,126034354072493372836585513),(970,1026930674324283433),(971,8449581680390435315848),(973,3416445),(974,5132068673496697549942326563209236),(976,136353267941496),(980,711654512695975969),(982,257522661737848336671320866857),(986,221502997038869363188993178239546867693645252847009798),(987,1860034478551121942),(992,252563344724350999821138575364),(996,257522057164172478927826354196),(1001,11437373174605322534943),(1009,1783493629475127340),(1012,886434589627921210525738639456),(1017,1062977070777794597),(1018,711649014467035166),(1025,307042075775561167789715668996),(1028,108202919607636520111628361),(1029,125358151663716),(1030,1139536065151484004),(1031,139103523577956),(1032,1062977069301235887),(1033,1544768760739938326),(1034,8523368650087532626056),(1035,12618036865013211799574),(1036,56494218272293882227500336080090087428),(1037,1396163716931960851),(1038,10773348927599706152964),(1039,1697904891965784086),(1040,36573732677488828767059990),(1041,544992735355641878),(1042,9150233644883486449693),(1047,1071984270032773325),(1055,864759304619032604),(1061,128657961615495),(1069,221502997016559089918075834167429225614762821153767428),(1073,1139538264443338948),(1074,8302007721203017785480),(1086,6004316231099598000573751083728900),(1094,1134999473195065384),(1097,9150634525732254580777),(1098,8486403092793753395252),(1100,129757875667113),(1102,119998505561551667107905540),(1104,8412670170691841892436),(1105,1053955576194039860),(1106,7379517371482253041727),(1107,7969898751338625532039),(1108,9298185943824139755625),(1109,130857723093168),(1110,1135006070264832052),(1111,26296534923593984560586772),(1112,2150128559605231334346751075393563),(1114,1116972980930379896),(1116,262468981064678267941168398340),(1123,11363649248705133256724),(1131,8523409190730717511876),(1138,1040455222471213252),(1144,119989097627488584571437060),(1149,4624946522499319292095929170567222),(1153,869275001425002550),(1157,144294679154210597108698960016868626284550),(1159,1139534412997115932),(1161,1540287703248683081),(1162,1540287703248683087),(1163,1139547059461750812),(1164,188022327517206),(1165,3416421),(1166,3383639),(1167,3383607),(1168,11437373172956055117855),(1169,186922815889428),(1170,2150190453584585897409895756611588),(1171,12617964806318856790047),(1172,8053588008),(1173,1067452076055625780),(1174,1067469668241670228),(1175,12147228712),(1176,119305065365576),(1177,119305065463880),(1178,11400380605617169367072),(1179,16710631464),(1180,977386678698704960),(1181,139104932921560),(1182,136905708339413),(1183,12147687464),(1184,119303454752840),(1185,2941271),(1186,2548021),(1187,841831266974903526344485814276),(1188,8523404677233135845448),(1189,3416405),(1190,8053489704),(1191,116562058641492),(1192,977386677893398592),(1193,105557411676200),(1194,12952453160),(1195,4295409704),(1196,139104597409980),(1197,977381180335259702),(1198,8412724170455587283040),(1199,869283249371987996),(1200,262470492037476332793191841836),(1201,7010478906672380297358),(1202,977380083239551028),(1203,85766202261532),(1204,954869236693827668),(1205,977366887489404956),(1206,1387138925356941332),(1207,1116974629257904180),(1208,139104060145843),(1209,106114952101928),(1210,4295393320),(1211,139104663273524),(1212,14905446628855839596585),(1213,16040542380),(1214,76473782561670217097289904),(1215,129757942775983),(1216,206716306792489),(1217,3088693),(1218,9261373529272213880982),(1219,3624304680),(1220,85765531172892),(1221,32038895664264827462058000),(1222,3416373),(1223,7181090856),(1224,11342381110),(1225,2793781),(1226,1535756613347213332),(1227,25692699239112873404039188),(1228,119305065381960),(1229,12581165904211053658180),(1230,257522057164249056065618214932),(1231,128150748948012475185659933),(1232,3514709),(1233,88521222914112),(1234,88521222914078),(1235,3456759802610970310560007358970267057571020804),(1236,3383655),(1237,25390246441303524251942918),(1238,1139541563179573456),(1239,13171443699621292458022),(1240,1071984268623323333),(1241,15705104581),(1242,9335007374382420172932),(1243,136903425425460),(1244,16710549556),(1245,136903425425462),(1246,16980435134),(1247,8560262140434176311432),(1248,1387154318989631508),(1249,9187586568371679437001),(1250,1121530463204991192),(1251,1071984268623028391),(1252,37480722140567033904218156),(1253,15089819494550180372486),(1254,1139539361270243502),(1255,1387141674270367780),(1256,1396149973036736550),(1257,1139539361270186141),(1258,136903760986196),(1259,262463237744553761983627837444),(1260,3514711),(1261,2810167),(1262,591805464962424588981524570308),(1263,89464348029142593159110694),(1264,1531270608053510173),(1265,107598124629397786098835497),(1266,8412616123095850721344),(1267,188022327517254),(1268,170979897163798),(1269,76171108339870595209101516),(1270,100067437764742),(1271,16845750444),(1272,3210102794234831880214),(1273,9002984003701568995476),(1274,1531279404348096585),(1275,8412616116498780954676),(1276,8412616117598292582454),(1277,851279296895164548),(1278,267426484283635819374929559620),(1279,130857723297997),(1280,139104194724045),(1281,15827774833589406449732),(1282,15504023750),(1283,972894631594852533),(1284,26297162157928486757777430),(1286,11437373174605322436639),(1287,139104731644094),(1288,1396146124611698710),(1289,89464237222577360865640456),(1290,130857454641328),(1292,1121524414547656776),(1293,1121531563521933527),(1294,1121531563521933513),(1295,8412679160296561352741),(1296,1396198901304148006),(1297,11437274089915827929119),(1298,9298059812248247607377),(1299,188571949088788),(1300,47834460241940),(1301,869298644079460476),(1302,137454927274174),(1303,108211478896886720403939366),(1304,8560302678878136598664),(1305,1139548161053663293),(1306,16711999717),(1307,1121524412534521910),(1308,454911396825079830),(1309,3800421132487614603295),(1310,207263780880406),(1311,75564874335441879278280861),(1312,7383678546517717019819654160678953),(1313,139105000005820),(1314,169880385658900),(1316,13208332683068834390054),(1317,135255903985854),(1318,1071983718196297894),(1320,9298190446327074095206),(1321,1071982620496699568),(1322,99135754491495030840434705),(1323,134706147893431),(1324,127558852591782),(1325,13208364209916567396390),(1326,123159128408160),(1327,1139541563179376841),(1328,1108016365921902769),(1329,9297978755151536250903),(1330,1139539361538744494),(1331,9076870068535266418886),(1332,116561655931012),(1333,8486322015906839584791),(1334,9298185943824139460677),(1335,4949492320207785390285394815803444),(1336,1396149973036482579),(1337,1031448023216472260),(1338,136355482534008),(1339,9335169512215812751480),(1340,108202698242201285109932073),(1341,65289669037080275546341511),(1342,122105418783589787157012521),(1343,113263389442112),(1344,11437229051169969717255),(1345,869298093987987615),(1346,113945317250806005604073494),(1347,604186074354943536047022735557),(1348,139104597016749),(1349,11363649242107862130708),(1350,139104127295679),(1351,37480722203628425615786028),(1352,11363649243207575085076),(1353,107598382910851807147368453),(1354,1639378441399271473),(1355,9335160515461180276925),(1356,11363577191111095369757),(1357,1139542110049312935),(1358,186922815889476),(1359,11437229051170506792998),(1360,17614096571487847391846150224063021060),(1361,15385147564608570695757),(1362,129757875929264),(1363,13208337187768711176199),(1364,13208337187768912715823),(1365,9334921795542864658580),(1366,6896281735733937502404431210627101),(1367,1022421581635739802),(1368,20737630312),(1369,12952887350),(1370,118210385412126),(1371,107598124516805045628854313),(1372,138552894521374),(1373,11953868506667541897220),(1374,1139544859096899772),(1375,127558852673712),(1376,13134568226422474448964),(1377,13134550210374361653293),(1378,76473191982101192137539732),(1379,139104060186805),(1380,7969898756287098962068),(1381,544992735355641876),(1382,127008761372873),(1384,623997043697216908868758110404),(1385,73753182904656193365115080),(1386,1540278906819895315),(1387,128655813984433),(1389,138551350992993),(1390,623995532539942390582289334420),(1391,24093073512),(1392,139104597156028),(1395,1026933978429538404),(1396,212949263467218831024366600196),(1397,117661570269270),(1398,124826092290637097580339221),(1399,186923084324932),(1400,1139547058992291960),(1401,129757943013552),(1402,31133566412661804285370376),(1404,99135754586070623149162501),(1405,13208332683068297371689),(1406,127007351972016),(1407,9076870067985174806567),(1408,927837191354343567),(1409,136353469243512),(1410,604183655912936430039030988932),(1411,123158255108150),(1412,1135017063770292289),(1413,206716307038249),(1414,15385651967766836191300),(1415,1135032457134612545),(1416,138551418126390),(1417,1135007168165584950),(1418,2941239),(1419,36573843357957120254713887),(1420,139104194322604),(1421,9076870067985376362662),(1422,89464348029142593159110664),(1423,1139539361538760885),(1424,12618969110134735167510),(1425,107598382910851810973065293),(1426,12027736547755672788998),(1427,574473094970082798742581878982),(1428,137455463809199),(1429,1135024760351801409),(1430,137455463686303),(1431,136905574121688),(1432,170979897286678),(1433,196268530483268),(1434,11437445232199360462895),(1435,11437445226701466550279),(1436,1108012517094400198),(1437,1121527164670107874),(1438,126458200121478),(1439,1540287703248609331),(1440,3210116308882340356127),(1441,128658364178609),(1442,1035941177416278153),(1443,1044961021591658672),(1444,950370032092782724),(1445,126457260597382),(1446,609136020532996765652469596294),(1447,12544168821175697858569),(1448,11474329710398611537961),(1449,1540278907021221919),(1451,391859900516655124),(1452,3800484190580992786505),(1453,9003074085041173471396),(1454,1121526065091354820),(1455,9076770979996407218326),(1456,130857722839121),(1457,37480722203628425615786021),(1458,15200585535083281694728),(1459,267426484283635822124312592404),(1460,1531279404348022804),(1461,2109625640725028670359478737354783),(1462,11437445230550093045801),(1463,1387141674270367764),(1464,855784546461073558),(1465,2941237),(1466,1616848896913981513),(1467,9076770979996205891767),(1468,25692699203084076385017876),(1469,3136315820688974168093),(1470,4464580473187864035364),(1471,107598235323386772274618404),(1472,20871848040),(1473,881444743842984925567394422825),(1474,9334903781686459678748),(1475,11363649245956354228265),(1476,11474329710398745780265),(1477,9076843046387410657481),(1478,1044962122311262409),(1479,139103590424749),(1480,3991977687542609296293890848450006720660520964),(1481,1396220891536703510),(1482,2150098845719447346883892655210500),(1483,89464348029149190027550728),(1484,574474002033395896488501248134),(1485,107598235323386772274356229),(1486,15975173135897138167840),(1487,17613609726801645310645872814238875652),(1488,824256599887757462),(1489,8781690634857772146854),(1490,125351036977206),(1491,1013428676904665257),(1492,2924853),(1493,227054990303302),(1494,7181172790),(1496,139104731127967),(1497,9076770979996205965462),(1498,626473226191619920376833556508),(1500,136905573990601),(1501,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22144438a7310fd 0x219c539886e8273 0x2ab409c82c510da 0xedc33486530c76) (w 0xe3402c867b0f4e 0x1ed209cc47b091e 0x4e20a6c3bd07d2 0x7d40ca8211042a)) (q (w 0x30433c80050d66 0x252c0508059003a 0x128401b87870f36 0x11ec3198785123a) (w 0x1e9c334415d9046 0x123c00f82158cf6 0x16401b87871296 0x18cc3c2891d0942))) (q (q (w 0x8ee41180a108f6 0x49418b83050d8d 0x6ac0a38091026a 0x19cc0ea81cf00aa) (w 0xc14329409180b2 0xc5c09c41358c7a 0x4d402c86730d8e 0x4e40f5821c8273)) (q (w 0x1f0411d8091026a 0x102c214842d085e 0x38c002839f03ea 0x123c00f814d0182) (w 0x1b04050805902ba 0x252c3c786910d46 0x128401b87870f36 0x11ec3198785123a)))) (q (q (q (w 0x24e446b40919046 0x306442887f1112 0x214c4fb88e510ad 0x23ec4364139871a) (w 0x3041c681390582 0xbb420c415d871a 0x19a40ae83c30a1e 0x19e400287a703ea)) (q (w 0x27d400f83990cf6 0xdc0488517091e 0x252c48e84a1076e 0x208c3c387850142) (w 0x2b2c02c847b0c66 0x73a037c07b00de 0x1ee02c8925043a 0x8fc12081470279))) (q (q (w 0x24940e98a5b00aa 0x1b1c208810d0f82 0x6da048c0590ce6 0xee41de84190d6e) (w 0x73c0d486c682bb 0xda418382fd0357 0x90a11dc27d0536 0x25e419e81a9047a)) (q (w 0xe3c485863f0002 0x248c133848f0efa 0x1bdc1dc83bd0b6e 0x1e142c587871296) (w 0x19ec3bc867908f6 0x62c13e86330f1e 0x6bc4d3423d830a 0xbb620588188577))))) (q (q (q (q (w 0x124c15d83058f82 0x8ec0c58185047a 0x1e3c34286c10dee 0x9f42c587871296) (w 0x19cc23d86330f0a 0x82c17386c68477 0x75414d877d0352 0xfa414a80ff03a2)) (q (w 0xef4491848f13ea 0x252c3c786850d82 0x1e1413e858b0f0e 0x19e4339847b0c66) (w 0x16411d867b0f4e 0x184c32b8530847b 0xc5e02c8214852b 0x18f429e823f0001))) (q (q (w 0x2db418b86530bc2 0x102c21687c1035e 0x61414c848f073e 0x26a43cd86f70316) (w 0x8ec3c2827d0b16 0x1e1c4a5823d0926 0x36407086330f1e 0x3fa18bc47b00b2)) (q (w 0xc0c189877d00f6 0x9f42c582150c9a 0x6aa10ac0590cf2 0x85c3348303043a) (w 0xe743e08b250896 0x56c18b829b042a 0x8ec11e8493017a 0x19cc38b87a70d5a)))) (q (q (q (w 0x37c06c80590cf6 0x1a4434286c101c2 0x26a43c3894b0f1e 0x18cc3c2827d0b16) (w 0x6244b6415b88f6 0x1a140ad81ab817e 0x1ffa0adc6330f1e 0x2ec4400421589f6)) (q (w 0xa542fc8513139a 0x184c52185a114de 0x85e1db8a5101e6 0x85c475421d842a) (w 0xab43be8639043a 0xe341f481d3034e 0x11ec0c1881d091e 0x1e3c36080df0f0a))) (q (q (w 0x1acc31987871296 0x38406c867901fe 0x2d3c0ea421d877a 0x494177877c8477) (w 0xe3c0e8806d055a 0x97c1b6848f07d2 0x1a2c35180df06d2 0x19e407f86730d3a)) (q (w 0x80410e823b077a 0x2474250815b1596 0x1e3c36087871296 0x18cc3c280d901c2) (w 0x11ec02c806f1046 0x38433d87a70cd2 0x164037882301b2 0x1b412d866880db)))))) (q (q (q (q (q (w 0x1e3c360821d0476 0x1e9c0ad87871296 0x36402c80e10cf6 0x1e1448e84a11046) (w 0x1b623d806f0c66 0x162c3be863b1559 0x123c1f4887d055a 0x1e3c36080ff00da)) (q (w 0x2b2c10087871296 0x36433c86b302b6 0xef441180e100b2 0x18cc3c2891d0942) (w 0x252c4fa847b00de 0x1b623d86330f0e 0x6540e781af0609 0x36433c86b308f6))) (q (q (w 0x54c092421d81c2 0x103442d811100aa 0x11ec247839f0816 0x1e3c35186c101be) (w 0x1a7431987871296 0x16407080d90ce6 0x1e9c10882130cd2 0x7bc06c80e10cf6)) (q (w 0x24742508201043a 0x1b043c3894b08f6 0x208c31987850f1e 0x1c843be411180b2) (w 0xab43e080ff0822 0x7bc08881cf035e 0x252c3c786c1043a 0x1e1448e84a10f0e)))) (q (q (q (w 0x19e433d847b0c66 0x208c070805901b2 0x44612f866881ff 0x44402a82ed10b5) (w 0x252c3c786c101fe 0x12840ad8acb0f0e 0x11ec3198785123a 0x16406c867b0f4e)) (q (w 0x1b4037882301c2 0x194c2dc863481ff 0x73c0ca821103d6 0x4d40d7805504b2) (w 0x103c21687c110b6 0x3fc247839f0816 0x1e6c4a5878f0d82 0x2b2c10089a90f0e))) (q (q (w 0x1e1448e84a102b6 0x1de4339847b0c66 0x36433c86b30cf6 0x1bc41180e100b2) (w 0x4841b740ff80da 0x54c2f182ab0daa 0x61c20c86690576 0x15142c4859300aa)) (q (w 0x1f040d785f3083e 0x16433d87a71352 0xab412186c68243 0x94a09ac2830556) (w 0xd742e1807f04d6 0x3c09c85110fea 0x136400580110f02 0x5943e2407f81e6))))) (q (q (q (q (w 0x5960698a631196 0xf0c22083b700fd 0x145c0b2847b0942 0x84e4a487e8832b) (w 0xdbc0d38153032a 0xbac17382e10562 0x37c15486390e42 0x164070867b076e)) (q (w 0x1284224841101b2 0xbfc1b7419588f6 0x6a415781530d8e 0x14640ea81cf00aa) (w 0x26a409a81950efa 0x112420986730162 0x1b407f81210896 0x123c06c80e10dee))) (q (q (w 0x8043c787070d82 0x2474250815b1596 0x252c02c88230f0a 0x11ec03786330f0e) (w 0xabc0a9836e8243 0xc345cb81cf00aa 0x36402c8121030e 0x1e3c360870701c2)) (q (w 0x12840ad8acb0402 0x11ec3198785123a 0x3fc036806f1046 0x38433d87a70cd2) (w 0x1bc41180d900b2 0x1f042dc85f28243 0x1fa0cac67b0ef2 0x145c1db81650c86)))) (q (q (q (w 0x11ec25083c30882 0x69c0e485250426 0x25e417082830562 0x102c2098449152a) (w 0xaa41b38257032a 0x246c3c786f701be 0x2c41db89a90f0e 0x2474250815b1596)) (q (w 0x19e423d86330f0a 0x44407f806d0ede 0x38433d87a70242 0x1bc41180d900b2) (w 0xac4175877c80ff 0xa0c0e485190223 0x1e9c03f86688243 0x36402c80e10cf6))) (q (q (w 0x194a03fc06f1046 0x151431d851d15da 0x26a43e081af0d9e 0x4e20b2c91d0942) (w 0x3061e180c1059e 0x1e6c3c786f702ca 0x1e1448e84a1076e 0x16441180e101b2)) (q (w 0x123c1c68aa30a2e 0x18cc3c3894b0402 0x2aa40ca413988f6 0xe3409c80c10f82) (w 0x145c03f8661091e 0x1e1c4a5806d01fe 0x56c56583b71352 0x18cc3c2891d0942))))))) (q (q (q (q (q (q (w 0x208c07080d908f6 0x1b1a036c05900de 0x7c247406f830e 0x1e1c4a58acb00da) (w 0x1902036c47b0c66 0x242c0ae828103e6 0x1645d6838f08f6 0x3642c5890a80ff)) (q (w 0x16423d807f04fa 0x221a03fc38f006e 0x21e2060c891176a 0x304162886f176a) (w 0x1b1c11781a90183 0x19cc3be86390c7e 0x124c0508267052e 0x60c0c2807f082e))) (q (q (w 0xe541f481d303aa 0x1e3c3608059071a 0xdc3c3894b13c2 0x247448988230942) (w 0x199423d86330f0a 0x18cc3c3894b091e 0x9f4559407f88f6 0x30207fc58b1116)) (q (w 0x1df41318639045e 0x60c0c28297029e 0x1b6c35a86df01c6 0x30602c80a10ce2) (w 0x1df40ac863f04b1 0x1aac060827d01be 0x242c33886730a0e 0xe341f483e7071e)))) (q (q (q (w 0x123c05080bf04ce 0x1fc33280ff0926 0x1d343c786c100b2 0x1e1c4a589e10f1a) (w 0x244c41184a1006e 0x11ec3198785123a 0x2eec43f407f8cbe 0x290c19687d48183)) (q (w 0x2e9406080ff9776 0x2b6c1628a628273 0x1df431c813902b7 0x75429c8183052e) (w 0x4c40a7805503a6 0x1b043c2805901c6 0x1e1c4a589e10f1e 0x28401b847b0c66))) (q (q (w 0x2b9a0aec665017e 0x45417c828d0a02 0x190c196837915ae 0x3cc3ee87ff110e) (w 0x30432180fe82cb 0x3c3a940c182ca 0x100c233800b0022 0x30446588ff0aea)) (q (w 0x12c0e783370306 0x37c20f81af16da 0x1e3c36086f702ba 0x109c1c683b713c2) (w 0x514332840b0f82 0x2fc1cf84290a0e 0x1e1448e84a1006e 0x208c24980a100fe))))) (q (q (q (q (w 0x1e1c4a5848f00b2 0x18cc3c6874d08f6 0x290a07fc0f300da 0xa6c13d8ba1170a) (w 0x8c413182070416 0x4e40c181d1034e 0x1540ad8ba50c86 0x34c0718131029e)) (q (w 0x27843c786850d82 0x11ec31987871296 0x199402c86730dba 0x17b42f781128273) (w 0xde42ba83290a5e 0x298c46587e711fe 0x14340c180c115b6 0x23429e82e103a2))) (q (q (w 0x56419b85b90692 0x37c0d78b6d05ca 0x3fc12a81390552 0x1f042838665028a) (w 0x1ab420584270852 0x19cc1cf87790df6 0x28405f89cb071a 0x1bdc02c8493091e)) (q (w 0x1d344d4878f0d82 0x1e1c4a589e10f1a 0x1e1448e84a1006e 0x1fc411847b0c66) (w 0x1b432f80f300da 0x52c214850680ff 0x1640a680e3073e 0x23601b801f0142)))) (q (q (q (w 0x2152060c217110d 0x30606082cf042e 0x68207fcaa51111 0x3fc0828023059e) (w 0x3040c1823b04aa 0x37c06980b108f6 0x1234274843b0866 0x18fc3638207023e)) (q (w 0x162c3be890b0c72 0x69c0d482ad028a 0x13340bd887d0a0e 0x244c1f483e7071e) (w 0x1274246863107ca 0x19ec1c686650a0a 0x28433c86b30ce6 0x804046803700b2))) (q (q (w 0x1e1448e84a1003e 0x11ec3c3894b091e 0x1e3c360878d0e9a 0x1fc56588230c66) (w 0x55402a40c180da 0x102c214885b0a0e 0x30207fc059073e 0x80404680ff0cbe)) (q (w 0x123c250801f006e 0x1b044a5891d0e9a 0x1e1c3c2878d0142 0x11ec31988230f1e) (w 0x1fe03f8acb00da 0x2360ea81810dbd 0x218431483550d11 0x2c1a580ac8183)))))) (q (q (q (q (q (w 0x139432c80770bda 0x1f345c2816f025e 0x21e407986431742 0x4f413d81071742) (w 0x69c1a3829b0182 0x81c0f781eb0432 0x105452089df0b2e 0x141c592808f0112)) (q (w 0x23402a8087029e 0x1aa436080d301c6 0x1dbc38b818b0d0a 0x19c435a86730df6) (w 0x1da044c059006e 0x258c0978081000e 0x9c41348205022a 0x1f7c1a9816309ca))) (q (q (w 0x1de079858d1002 0x1fdc046c3531379 0xb8c12c408f9186 0x1dc04740c18a8a) (w 0x29b42c6890680ef 0xb7c06081a700ee 0x141c0a28159010e 0x1f0459282fb0882)) (q (w 0x9f406f839d0536 0x145c31880890552 0x26a437b80d30522 0xedc4f0878d0e9a) (w 0x1ab44e587170162 0x2dc33280590ce6 0x208c01b8493017e 0x1a143c2891d0942)))) (q (q (q (w 0x246c2c3878f0d82 0x123c1cc89f50316 0x18cc3c3894b00da 0x1b432f807f08f6) (w 0x1ac561812480ef 0x4343be863f0122 0x11942878181050e 0x141c2218b250832)) (q (w 0x26a407181f50296 0x1ca438b80050cf2 0x22602c80370cf6 0x3cc4238ac51121) (w 0x215c04687ec811f 0x2a0a048caab011b 0x24442f815b1456 0x1b1c12a822f011e))) (q (q (w 0x37c13d8283026a 0x27942c688888123 0x236167808c8183 0x234483858d1195) (w 0x74c046c1a70182 0x2443be87210242 0x11ec0c181870a32 0x1b0437b87850a2e)) (q (w 0x24606f86330f1e 0x154048808d03a1 0x112c283814502aa 0x2c9420884130892) (w 0xedc05885170792 0xdc339867b0e2e 0x22406f866500b2 0x123c1cd83990402))))) (q (q (q (q (w 0x2474250894b13ea 0x1e1c48d878d0e9a 0x1e3c36086a90d46 0x18cc3c28acb0142) (w 0x11ec036807f00ee 0x2994570408d9046 0x116c04085ed001e 0x1fb41a9872f141e)) (q (w 0x41c16780f310be 0x9ec2f1808f0daa 0x1541588183010e 0x16d411f8545045e) (w 0x17cc0d78195083e 0x23448a81810d9e 0x34c058808901be 0x1a8c35486c10dee))) (q (q (w 0x1d344d4891b0f1e 0x1b433289f50f1a 0xe6c33d82010732 0x1fc3c3894b091e) (w 0x1e1448e84a1006e 0x28402c847b0c66 0x197c03b8acb1046 0xefc485406d80da)) (q (w 0x5a43e34077871e 0x21e01886fe80ff 0x129401a802f03a1 0xc44151402f810e) (w 0x16ec5164035830a 0x144c2dd8b1a810f 0x6bc2a040898c4a 0x136427b88a2811b)))) (q (q (q (w 0x1752047c0f310a6 0x159c294409188ae 0x38e06c8a708183 0x19ec010801b03a1) (w 0x16bc0d040219036 0x30628980c081ff 0x812089c0f30695 0x3cc4d9412181e6)) (q (w 0x4d607985b2824b 0xc7209cc0f313a5 0x3cc4f5413d81e6 0x5360798a64828b) (w 0x2a0acc0f31399 0x3cc007400b81e6 0x460798010801f 0x29820adc0f31095))) (q (q (w 0x3cc288415d81e6 0x5a60798ad682cb 0x2d0a0bdc0f3163d 0x3cc267418181e6) (w 0x7260798724832b 0x2a5a049c0f30125 0x71c03640f381e6 0x7ae141877c80db)) (q (w 0xac2088c2830221 0x14fc2dc85e7047e 0x7aa0f7c1af011a 0x9540e741eb8c7a) (w 0x5e43ed41f38306 0x2c3bf41f582de 0x81619e86ca8403 0x82e00580110ee1)))))))) (q (q (q (q (q (q (q (w 0x1dda109c0110ea5 0x85e0058011001e 0x87603385811461 0x8c6008800f0401) (w 0x65e2bb81970911 0x8ee00580110e81 0x148211ec16712bd 0x3c109423f8a1e)) (q (w 0x131c56442138016 0xbf418386ca8487 0x9661ab812084a7 0x131c5d3426386ba) (w 0xa5e2e18158850f 0xaae2bb85a10a59 0x148a10ec4c70439 0x1b44c342ad8a1e))) (q (q (w 0x269403f87da855f 0xaee26e87ca80ff 0x2212171c2d3106d 0x1b417142e78cc2) (w 0x994136812085c7 0x7a62c081e905d7 0x57e11e815f0fe1 0x1f3a11ec2d71109)) (q (w 0x255a0b8c17902e2 0xb5c43f417980da 0xbbe12a836e85db 0x140a17fc5f5147d) (w 0x202182ca0f08b2 0x454397845b001e 0x5ac1bc826902d2 0x27843e5832d09ca)))) (q (q (q (w 0x197c421892f104e 0x1fac0b3835308f6 0x34c06f894b1056 0x1b431988230f0e) (w 0xc5e16b808182f2 0x19642ef824b02b1 0x185c2d3846d14be 0xc762808a7e8497)) (q (w 0x29fa194c35705f1 0x1604201846708da 0x78c155433b80ce 0xcec26689e5020a) (w 0xe343e783b702be 0x123c4f084a10162 0x1e144a5891d0926 0x37c4ba86330f0e))) (q (q (w 0x123456d882301a6 0x1b4318847b093a 0xc5c04081790a0a 0x4400780128103) (w 0x163c4de415f8016 0x199404041e38b1a 0x18942e48a0e8103 0xcee0368974862f)) (q (w 0x1faa1a0c50114b9 0x37c169834789f6 0x1b41718823055e 0x23c42f42af8102) (w 0x20419d8661055e 0x1b411e8836811f 0x20dc164886c847b 0x1b2a157c08100da))))) (q (q (q (q (w 0x2cd420c86e30c7e 0xa6a171c3c30a1e 0x23b219dc307031e 0xe6419d82e303c6) (w 0x1a1437b878708f6 0x9f41db86330f1e 0x227c05f86791396 0x100c2338a5c83c7)) (q (w 0x23ac1cf857b084e 0x20dc44f838d03c6 0x2fc47a83b700da 0x11ec033848f07ca) (w 0x1e1c4a5806d106e 0x296447641e38c66 0x4141de81e703ba 0x2c40f184cd117e))) (q (q (w 0x20dc318849d091a 0x2a6403f83b700da 0x18cc3c7868504fa 0xabc06f80d90926) (w 0x247425080370cc2 0x1e1c3c280d31296 0x11ec11e86331046 0x1b8a03fc08f0102)) (q (w 0x27d403b82670c76 0xd1c12182ed091e 0x34c06f891d0942 0x18cc41187870f0a) (w 0x1b423d817904fa 0x5c405b80b100b2 0x186c03f808f017a 0xd1c16b883e80ef)))) (q (q (q (w 0x1dc4ab882301be 0x23c040806d017a 0x210a03bcacb00fe 0x243c43c40818576) (w 0x1b404082c9017a 0x175a040c0bd0cc2 0x5c62b785bb04da 0x137415484fb14c5)) (q (w 0x208c03f80810cc2 0x1f1a0bcc08f00ee 0x20406f817909f6 0x1fc03b8823017a) (w 0x3c11d4077811e 0x206007820a80ff 0x1e1c4a580770925 0x229a03bc47b0c66))) (q (q (w 0xe545504179898e 0x18cc2c5878483bb 0x1dc047898f04fa 0x205a036c47b00da) (w 0x16fc2a440779286 0x78e26d87a0811f 0x15dc29541e789ee 0x2ccc291420b8b42)) (q (w 0x8f621588028477 0x5f2121c99b091d 0x2ec409c42678b52 0xaee4d089f4855f) (w 0xb8e2d183a30a59 0x2532176c4f70f41 0xd260368347838e 0x3a1a5c5010f41)))))) (q (q (q (q (q (w 0x13641184369879e 0x17b42fc852e86d7 0xdfe23d8b5886db 0xe7e4f089931531) (w 0xcfc5a043b984fa 0xf3e27d88048793 0x223c43b83e38792 0xf9e03688f30692)) (q (w 0x103614381250439 0x24421f3c2c907cd 0xf9c036840f8cc6 0x24a21f3c06d111e) (w 0x1b4209c361038e 0x26844f043e787ce 0x11b42ef44178dd6 0xf9e16e83e68857))) (q (q (w 0x1bc2217c50d07b1 0x9f43e944498cfe 0x249c4ed87d288af 0x37c59887d288b3) (w 0x11ec22482b288cb 0x204c48c444984fa 0x136427c87a08913 0x6d41e28a08899b)) (q (w 0xce419e89d6899f 0x146626e88f28a23 0x241228ec4d905d9 0x2fc33c84cf137a) (w 0x9f4459847b016e 0x1a1419d86cb1452 0x1cfc19b8339067a 0x21dc13e89190912)))) (q (q (q (w 0xf9c1a4806d0592 0x122603681c71252 0x15162dd8a5f0695 0x283a102c3390409) (w 0x162631285c906ba 0x26422c5c4e50695 0x162c3f2458f80da 0x37c1dc88050b27)) (q (w 0xf9c1a4847b0b1e 0x71c244892900da 0xcfc224448980da 0x133626688f28893) (w 0x16be26e839f0fc9 0xc8c09c82eb1021 0xdd417584508647 0x1e842bb85a10646))) (q (q (w 0x163c1dc87e509ca 0x23f41f3834908f6 0x71c494806d0912 0xb2c43842eb80da) (w 0xf9e51389e68693 0x13640404451877a 0x1404040448989ee 0x16ce2728a7e8b1f)) (q (w 0xe722dbc1c7126d 0x38426745f59352 0x62c1c98996899f 0x18d64ca84928c37) (w 0x18f60d683bf1411 0x15c631085711439 0x23da31fc46314a9 0x2182320c56b0ae6))))) (q (q (q (q (w 0x194616d864d8596 0x1d7c3ab86c10be9 0x9f4287818b0a42 0x19ee08983048beb) (w 0x3ca344cb8f0225 0x173c0ae437186e2 0xe6c2cb85f48d17 0x143c0c5899d0f3a)) (q (w 0x44648f81108d1b 0x1404348cb410fe1 0x1704321865d066e 0x16cc30f82cb10c2) (w 0x2b2355c0bd0f9e 0xcdc5a040ad8c86 0x17242c4865d0fe2 0x1a3444345c98c86))) (q (q (w 0x2224165857910c2 0x182c26585710c6e 0x29fa346c61f0c86 0x1f3a356c60b15c2) (w 0xbec09c829d082e 0x144c59d85c70d5a 0x172430d88870ad2 0x11ec165886104fa)) (q (w 0x11ec1f344178c3e 0xa7407686e487cf 0xef41f340ed84fa 0x21fc20b888907cf) (w 0xb6c41586ab0d1a 0x1eb220bc5b708f6 0x16de1f2885513ee 0x19742da8b750119)))) (q (q (q (w 0x211a2e4c3bd0c86 0x105c346c2db05aa 0x2f44ca89e0882f 0x1ab62f3899c8d57) (w 0x186e0c583930c36 0xa8a0eec37d03b9 0x2c621bec18b148a 0xcce09c83330b86)) (q (w 0x222a0f8c57903e1 0x16f42a646b385b6 0x222451a88868d6f 0x132c43f855d0ac6) (w 0x182c31886371252 0x1b0e16d84170aa2 0x24a2367c4cb1061 0x27ea369c6310aae))) (q (q (w 0x290c343852b0756 0xb542ae887f0b42 0x182c318892905ba 0x221c2fc85f70aa2) (w 0x105c31088890da6 0x26f220bc6c305b6 0x16f42ee46c3957a 0xd4c5a088048da7)) (q (w 0xb3c42e89bd066e 0x105c03682c510ee 0x2fc337870c8daf 0x1b436b89048cdf) (w 0x159c56946d7882e 0x1b7628986130b42 0x1b7e07081ad13e1 0x2fc1cd86ad0cdd))))))) (q (q (q (q (q (q (w 0x1b8e122854c8cdf 0x184c29480ff0a5d 0x26f454685d681ff 0x154437dc1810b76) (w 0x105c48286d70dff 0x1c96167885c8e43 0x67e294819f14d1 0xe8c0e484670bbd)) (q (w 0x726295852902d2 0x1ca641b856111d5 0x722397c5bf0299 0x184c52183750bfe) (w 0x5a44bf41c98b42 0x1684521831f029a 0x1d0632185510d3e 0x1bfc3a082d71075))) (q (q (w 0x209a36bc7210dae 0x20ea37fc8550ac2 0x29a429447218e82 0x144c10585a10336) (w 0xd2c402419b8c26 0xe723d6c0df0e83 0x246c35e87651736 0x62c28786f10de6)) (q (w 0x13943d647b584fa 0x1ed415a86ab0fca 0x21dc0c5827d035e 0x11ec16782c510ba) (w 0x23f448482eb1082 0x1972355c8c90392 0x174c2e789590bda 0x37c40281671506)))) (q (q (q (w 0x190c5b682b5066e 0x21dc13e87b5035e 0x210416782c510ba 0x15d447e890905d6) (w 0x23f2175c8c90d56 0x24a42a885570392 0x105c46486d705d6 0x20c40e4883885d7)) (q (w 0x168457984e88d57 0x154416b86aa8f5b 0x1b42ad855300da 0x2012175c6d705d6) (w 0x9f45bc44cd899a 0x2f423d82c510ee 0x217419687e505f6 0x1aae20b82eb064e))) (q (q (w 0x255c13e8b7b12cd 0xbac196847b05f6 0x1b5c355806d0ab6 0x1aac036855b12ea) (w 0x14c57a42eb8dae 0x290c0b588fd0f86 0xd4c1bc82550c86 0x282406f880502ce)) (q (w 0xb1443b81af04fa 0x1b5c49483bd08f6 0x105c392841705d6 0xb1407688768d57) (w 0x217405e83bd08f6 0xbec19683270fca 0x105c17586d70d56 0x3b42ac806c81db))))) (q (q (q (q (w 0x1bea076c6d705d6 0x44c18b42eb8ada 0x23f218bc14d0656 0x15d40e4432b8c26) (w 0x2c00787448393 0x158c30d46ab8022 0x1b5e39785d68c37 0x29fa392c37502d1)) (q (w 0x87c21b85d70b7a 0x144c29583730a52 0x221c44486130b42 0x15440e385610ab6) (w 0x1ade1e686b68e5f 0x1564443819b1111 0x20ac2a883e50abe 0x2d044ab419b8e5e))) (q (q (w 0x297c19b831d0fe2 0x211c2a885bb137a 0x1b40cd887f0e5e 0x3b42468417111e) (w 0xc8e19185b28337 0x1cd43428b6f12ad 0xc8c3e780bd0926 0x221c2d08a4305f6)) (q (w 0x11ec0cd88890aa6 0x1cbc41588470aa2 0x105c447806d0c86 0x16a40b8419b81da) (w 0xc8e23386d282e3 0x1b40cd8561125d 0x1b4e0768417111e 0x1f0622e814b0a0d)))) (q (q (q (w 0x29fc2df84670ba9 0xdd62d083750242 0x17542eb83f50dc5 0xe8c1ba81590b7e) (w 0x2224289819d0a52 0x15442b2855b10fe 0x7a21bac5a10c2e 0x175c2ef8a9b07fa)) (q (w 0xc842ac826510fe 0x144c521888902b2 0x664155852b0bfe 0x221c2d083751056) (w 0x223c03685510da6 0x66c30b841701da 0x2c641e4887681db 0x25642a285a9100a))) (q (q (w 0x3b42b8885d0b76 0x16242d482588333 0x1fdc0cdc17d137a 0xb2c433827d08ca) (w 0x3b40cc88c9109a 0x15ac2b688c88333 0x175a12cc19903d3 0x21da155c5a90442)) (q (w 0x20141558b191682 0x16ec4de8545066e 0x9640f4857110ba 0x9f423287f684b3) (w 0x2c64090886706ba 0x16ec4de82ab05e2 0x66442681e901da 0x1e820ccc1e904b2)))))) (q (q (q (q (q (w 0x23242dd8b8d14be 0x7a40cc85f10c16 0x155c33785f48333 0x230446188670316) (w 0x2cbc0be85970996 0x966305847b0596 0x2c6433785f510cd 0x5f42cb85a90b96)) (q (w 0x15f446088c30316 0x66423d82590aa2 0xc864b28b2e84b3 0x182c12c884d0afa) (w 0xd763da8b6c84b3 0x8fa1bac94516d9 0x17142ea423f8aae 0x105e2658b2e87fb))) (q (q (w 0x1fda2e5c60b1186 0xee43e987d5055e 0x219c30f827d0f6a 0x155c49d84cb0cdf) (w 0x2302369c0ed08f6 0x182c2e586d3082e 0x230433788c28b97 0x11ec2e585510afa)) (q (w 0x9640cc82cb01da 0x172e1e2853e84b3 0xc82337c2a91371 0xc86426857d0c16) (w 0x29d458c425984b2 0x1b4e4ac85a90b4e 0x1ec27280d70e81 0xc2418382fd0fca)))) (q (q (q (w 0x24643ba80d79212 0x1aec39c839b005e 0x3b423d867f133a 0x1b8e28785570316) (w 0x1dbc35d891b1481 0x192406e89cb01ae 0x2fc2ab818b1166 0x1f94272834b100a)) (q (w 0x1ea06bc307017a 0x1cec36087650b96 0x249406b89190e7e 0x22cc484830705fa) (w 0x143c2ab818b01da 0x1ee37180b7017e 0x176c3af82551739 0xd5410385a91482))) (q (q (w 0x1e8418285c1066e 0xd2c31485570c92 0x3744e5876f1606 0xd2c40288b3093a) (w 0x35e05e87e509ca 0x170419b82ef0bb5 0x165c22e87a1060a 0x246c3a4823f0a0e)) (q (w 0x1cfc39c891d0e0e 0x54403d80d71232 0x1f94272834b100a 0x232424e86e3017a) (w 0x241442e818b01da 0x141431488fd0332 0x2f4371407b84b2 0x1ec47984dd0fca))))) (q (q (q (q (w 0x23f40cc890510ba 0x11ec31a407b84b2 0x1b9c19d40d784fa 0x35c05f89a704b6) (w 0x9f40d787b5099e 0x62c2ab807b10ee 0x22cc42e88fd120a 0x11ec0cc82591212)) (q (w 0x87c2ef407b81da 0xdcc29583fb0333 0x2a1c2b9851316ba 0x15cc2898b5d138a) (w 0xdcc112852a84b3 0x184c2fb85f91486 0x2177c5730b42 0x2db459a881b0672))) (q (q (w 0x1cd40c281890dee 0x9f423d84930c6a 0x2cb409c43fb835e 0x1684309864312b2) (w 0x11943ea87f70b97 0x132c433827d0772 0x18dc076847b0596 0x1ec2b9861305de)) (q (w 0x15cc177863712ca 0x13a231ac07b0c26 0xccc3ce818305c6 0x11ec246864312b2) (w 0x14142ba85a10c26 0xdcc0cc852a8c6f 0x19642ff8b030333 0x1b8e2ba85a10c26)))) (q (q (q (w 0x14aa31bc63710b9 0x23ca10fc373043e 0xccc37146e78a3a 0x1b9c31b80bd0fca) (w 0x1ec31a88c910ba 0x2c0c1fe87a08c6f 0x1684371813909ca 0xee43f243fd8aea)) (q (w 0x11ec31b887707fa 0x2174464807b01da 0x1b3c597407b8c6a 0x2104418857d0c16) (w 0x9fc5c8407b80f6 0x1cca1fec5e70502 0x16dc42b46358316 0x66c1fd88f68b6f))) (q (q (w 0x1f743ff8b2d0272 0x190c30f83b90792 0x11ec30d88f910de 0x18d21fdc0ed0012) (w 0xf243ff46358ac6 0x18d231bc86f0336 0x11ec31b89590b2e 0x18d231bc60b01da)) (q (w 0x98c3ff463588f6 0x187c1e4855d0b92 0x16a431a886f11ee 0x2564076847b0b2e) (w 0x1ffa131c60b0c6e 0x1f741e481391762 0x179c14d463590de 0x27d439a86850476))))))))) (q (q (q (q (q (q (q (q (w 0x11ec2b1818b0726 0x8ec30f86348477 0xfec05e80ed05f6 0x10bc42b423b84c6) (w 0x165c39c89130486 0x215423d817d0d2e 0x27f2121c3e513ee 0x296422e8597076e)) (q (w 0x91c12685dd0bae 0x143415582f10242 0x15ac1ec85bb137a 0x21542b185b684c7) (w 0x27dc2b1824304c6 0xf94165823b10aa 0x2a1c343423b80f6 0x16843058a430bfe))) (q (q (w 0x172c40042438ae6 0x21c41dc83c90fbe 0x1752131c0ed08f6 0x170c04083fb889e) (w 0x16843e6813909ca 0x14fc5b9829a885f 0x14a4296850d0306 0x26a448a81ee8b6f)) (q (w 0x1cd439586f7123a 0x1de42db838d091e 0x9f40d784cf1396 0x15cc2d0847b085e) (w 0x2f400482fb0c16 0x98c2ae83bd07ce 0x12341f282430596 0xbbc30585a104b2)))) (q (q (q (w 0x280c3b341ef891a 0x14b4046845d071a 0x88411285b50bbe 0x1fb42e583350556) (w 0xcdc17882b901be 0x19bc42281af0b92 0x7bc42b88950aba 0x15cc17782590486)) (q (w 0x11ec246823b0b42 0x1ec1f280ed06c2 0x66c3f541ef8c16 0xb2c41480ed0792) (w 0xee43e58621055e 0x3b41e487eb08f6 0xdfc41d82cb1052 0x17141fd423b904e))) (q (q (w 0x1f2c272813900fe 0x90c16588290772 0x8ec41c85a10ae6 0x11ec24681ef104e) (w 0x7be03d83e501da 0x2e8a11dc47b0575 0x6a41f68877076e 0x167c4ef8461034e)) (q (w 0x19e43b786c712f2 0x16f401789cb0ce6 0x1cc43d0891d0e3a 0x192427289f50e56) (w 0x2f43f280b7017e 0x143435f847b0c36 0x158c2928b83120a 0x179c14d82fd0676))))) (q (q (q (q (w 0x1bac1c9875d13c6 0x62c48488b30476 0x2f43f2851901da 0x1eb2017c47b0c36) (w 0x14ac10f802b136a 0x184c2b385130a52 0x152c47e423b8b42 0xccc3f24259805e)) (q (w 0x244c39c894b13c2 0x8ec12c890508f6 0x12341f2802f11fa 0x1ec0f7885d1082) (w 0x7bc076836105be 0x2d6a131c4dd0477 0xef45c842af8ace 0x26a415789050aba))) (q (q (w 0x1cac0c181850312 0x179c140827f0f3a 0x11ec2d786550926 0x184c07688b31212) (w 0x96401788fd0b42 0x98c42e87e5017a 0x1ec0f788410476 0x10dc3f9879c805f)) (q (w 0x1404355407b8b5a 0x8ee178833483df 0xa6a12cc27d1531 0x13c0e94263830a) (w 0xcd6070863c8573 0xb8a1f3c60b15c1 0x15b435b42e38aea 0x14662ab870e885f)))) (q (q (q (w 0x82a0f8c60d03e1 0x15b45c5420b8c26 0xe061c088b88b5b 0x107a2d7c20f1391) (w 0x158c5c1441f8ab6 0x15602c80548b6f 0xb922e4c4fb0681 0x155c3b042e58366)) (q (w 0x17d62ab85f48c37 0x20221cec18b0739 0xe4c39e46358aaa 0x24e0ba80928c6f) (w 0xba31ec5570f69 0xd5c0b2465585aa 0x1ade19f8b6a8d2f 0x177235fc2dd0ca9))) (q (q (w 0x17522e2c4670b8a 0xb6c43046cf93ba 0x26a435e839c8dc7 0x1c7616d882a8e1f) (w 0x2832399c70106dd 0x180c15f46e18dc2 0xb24017473b8bee 0x21dc1dc85928e7b)) (q (w 0x11ec42e80ed0e7a 0x37c224473d8d7e 0xbc39e88051322 0x112607686bf10ba) (w 0x159c289819f055d 0x14fa0cfc5a10c2e 0xa5c58c473d962a 0xa5e19786170da6)))))) (q (q (q (q (q (w 0x190c2a8824b0695 0xa5c5ab88768ec3 0x20123b3c6bf0892 0x21dc464876116ae) (w 0x1d8635f8449052e 0x15122c9c1570b25 0xca40b245458ada 0x1b54117810702b2)) (q (w 0x843bc84190b72 0x8f2083c6430852 0x26745b38b9b030e 0x23f42ba89ac847b) (w 0x14f42da8107047a 0x192413d85e30bce 0x6bc3b088b31212 0xa5c43b80e101b2))) (q (q (w 0x26a439a86c10dee 0x247448a87310eb6 0x1514482847b0e56 0x1d2c283845d1192) (w 0x1d9c40285931296 0x41e35f80ed0892 0x49c47e82f50fc9 0x154363808b030e)) (q (w 0x73c0e980190ce6 0x2cd41b2833906ce 0x1d2c28381070562 0x252c37b86c10d46) (w 0x242423d84930e6a 0x24140d787611166 0x38406c88c90a8a 0x20142c9829710ee)))) (q (q (q (w 0x1afc07684490ece 0x37c26640199452 0x112414b88771452 0x26f200cc0190d7e) (w 0x15632185890d2e 0x11ec02a84511209 0x23f2045c6bf0892 0x24144a5819f05a2)) (q (w 0x37c25186810e72 0x11ec246808b100a 0x1afc224829710ee 0x112449f801907ca) (w 0xc8c12281c08033 0x5fc045c56d085e 0x1684048824e820f 0x2462bd886508e6))) (q (q (w 0x22e003808b0015 0x24120cfc2c3005d 0x68c48d808b047e 0xa9c39c88c90306) (w 0x37c13d85331472 0x165c1a5880508ca 0x2c419784e512b2 0x21dc47e86170032)) (q (w 0xbc19880ed1082 0x13a211ec655033e 0x12344ac824f8876 0x12142f942d18c2e) (w 0x1ae448e89a9122a 0xca62ab81af039e 0xcc608883390e65 0x2bd2037c06f0651))))) (q (q (q (q (w 0x1bc33983c5009a 0x95413587c30662 0x232423685a70bb6 0x6bc28786370696) (w 0x3b423d8055120a 0x170c11788b31212 0xe6422388b080df 0x4fc247850704b6)) (q (w 0x252c3a4836f0276 0x1ce448e87070d52 0xcfc06f85330e7e 0x8bc037880508ca) (w 0x11ec16882fb02b2 0x2d405d88b31212 0x1f9407681570032 0x23f40cf8877047a))) (q (q (w 0x1be32a8841005e 0x2d64de824d0111 0x15742ea8b031191 0x13a205dc5c30aa2) (w 0x190c17a85750496 0xa540f985da833f 0x11e421b84330d72 0x20145d885f90696)) (q (w 0x67c46483bd0d6e 0x2d448281af0176 0x290c43b81590b86 0x11ec24682970b42) (w 0x41205dc0ed0c86 0x2ec037423d80ba 0x1be01786551082 0xbc03782d511e5)))) (q (q (q (w 0x15a42e38b3a805f 0x2f43e6406f8a26 0x1f5405e884c8177 0xb4605e87de84b7) (w 0xbc41af42f590ae 0x195428e802e8653 0x56c0088200805f 0x162c402420189ee)) (q (w 0x2644076827d08ca 0x6405e87e5005e 0x6635f885d0d7e 0x6600c82d3005d) (w 0x1ffa017c7951061 0x20ea198c7eb0ac2 0xe6634f88390aa6 0xf1641b855b11d9))) (q (q (w 0xaac2a485f10cb1 0x16ec1aa82bd0b52 0xaf63168643137a 0x111e2af85651071) (w 0xe6415ec5510579 0x1ca2224c01900da 0x1b4076880f0cca 0x10bc03f44518032)) (q (w 0x1cfc37b8a0d034e 0x11442b0898716a6 0x190c02a824b0662 0x111c01783990aa2) (w 0x112416f829100da 0x6407683610c62 0x6415e806c805f 0xfd421883b08497))))))) (q (q (q (q (q (q (w 0x151c0de89ed0bb2 0x191409085bf011e 0x6741528a430bee 0x14a4015824b05be) (w 0x18c42468513055e 0x1b407683610aa2 0xbc2d086130032 0x23e27b82168057)) (q (w 0xbd403d8665078a 0x3b42a8847b10ae 0x190c00c806d0c26 0x6f627b807e833b) (w 0x2f403d8665106e 0x6742ad89871312 0x11ec3218a430666 0xbc30980ed0aa2))) (q (q (w 0xaa400c806d0056 0x170c2ea407b8586 0x67c521847302b2 0x1ec16f85a10c86) (w 0x1234017802b0f06 0x3b41b085510c62 0x3b2015c01900da 0xdca017c0190cca)) (q (w 0x1ee28982af044a 0x5c64de817106a9 0x297c1e483410ff9 0x16ec0b888bf10da) (w 0x154442988eb0abe 0x3b4015866500da 0x2d043bf419d8032 0x56c00580110fea)))) (q (q (q (w 0x17520adc4fb0102 0x5c40ad846f0b4e 0x26f42dd84f7066e 0x640368551033a) (w 0x2574476415b8056 0x3b40368665033b 0x85a125c15b0032 0x203427b855309b2)) (q (w 0x64036815b09ee 0x75c44c415b8496 0x168430982af0112 0xa96015815b0497) (w 0x123a15ec2c90055 0x60c1c6829b1326 0x1684309820b0a52 0x172c1cf87da8417))) (q (q (w 0x9f417d820b0bf2 0xaf4017886d12b2 0x184c036855108f6 0x3b4015815b0b42) (w 0xf243fe420b8032 0x82c15e802f10da 0x1994429402f81da 0xbe00c80ed005e)) (q (w 0x1222076c4d9011d 0x124c39a868516de 0x1684309895905f6 0x19c1b480908417) (w 0x2f412d896b050e 0x156426c84dd0416 0x11ec24e82bd01da 0xa940ad802b00da))))) (q (q (q (q (w 0x24600c802f0a0a 0x11cc2ea85c106d5 0x24442b8559109a 0x56c2d082a5005e) (w 0xbe00c806d0aa2 0xae01782d30055 0xbe2af85531185 0xbc460855911ed)) (q (w 0x44005838a805f 0x137c03f4091801e 0x56e1a680ac81db 0x253a105c2fd12f1) (w 0x137c3d0425b89b2 0xaf61238120854b 0x1b2a17ac4df02bd 0xa92198c3010622))) (q (q (w 0xc5c3614333815a 0x3c0088384862f 0x21a0c3af075a 0xf9c4a74001830a) (w 0x1624280813906d3 0xeb626f8230873f 0x16433686950185 0x19cc06e889c875f)) (q (w 0xf162418ad481bb 0x2a021e4c5e90535 0x2e1c47e43f581c2 0x2e433c442f9082) (w 0x2e1a198c3310166 0x2d44490444784fa 0x95400182a48893 0xc2448b445186de)))) (q (q (q (w 0x247c380845088cb 0x21dc2c0833f1242 0x121626f834a88a3 0x119424284511009) (w 0x122633a85b888a3 0x5a40a685c50549 0x13362ba81c9063e 0x29ea0adc62902b5)) (q (w 0xbcc06588b500b6 0xe9c22780ad0bf6 0x13a634482a5018a 0xe9c2ba80ab05e5) (w 0xa9a055c6150b42 0x17ec2fe80cf0346 0x147605c870c819f 0x14ce15182811355))) (q (q (w 0x10b44ac82fb0536 0x62c20a81b10b2e 0x1e3c342802b0dfa 0x156c31987851352) (w 0x10b60d787b68363 0xf0c0c584890be5 0x276427484a711fa 0x1bcc37a88c90eca)) (q (w 0x21040d782b50d02 0x241413e80df05ae 0x2e41ce4489900a 0x263435e87651516) (w 0x13a613e86f10de6 0x1f2437486bd0041 0x206c33880b90e1a 0x155c28784e907ea)))))) (q (q (q (q (q (w 0x15160d7827d0316 0xb1443b84850911 0x1b4c1a680f28913 0x1c24244457b8c52) (w 0x19241b086670f46 0x23f2244c615062e 0x7442080ab073a 0xa7414d84510162)) (q (w 0x276425383bd1192 0x1bd44c686bd0eca 0x37c3e986f10de6 0x9f4154846502a2) (w 0x122444789050e82 0x18a4182445189be 0x22aa2c4c4df0696 0x16a411082a50b82))) (q (q (w 0x18542c5c6d306aa 0x114443b85890b27 0x2102228c505093a 0x23f42ee818b0ade) (w 0x1e84502829b089e 0x129c1b783b704aa 0x247c4c689d90e02 0x248406f86f10dea)) (q (w 0xcdc2dd846504fa 0xd2c4028151137a 0x164c43b458989be 0x11444de85890b7f) (w 0x18ca228c489111e 0x1edc3c384a70a6e 0x1226372898d123a 0x156c0d7881f0c65)))) (q (q (q (w 0x20e459189608a6f 0xf0c29c8481107a 0x128c0d781b30a0e 0x24743db874d094e) (w 0x1e1c3c2878d1236 0x25641cc85970c66 0xbec18883011486 0xf0e15480090c86)) (q (w 0x20c40c780ab1071 0x19e41de883d0d96 0x129c0d781b30686 0x26a43db89210846) (w 0x1e3c3c286f7123a 0x37c15480090c66 0x1e0c05583988367 0x2c405980b90366))) (q (q (w 0xb5c1e18b6f0536 0x18540a580df0912 0x1c443ff41b384fa 0xbec18883011486) (w 0x2ac23c87f68787 0x2e1c5b787ff0162 0x1e1434289a90786 0x156c0d786330f1e)) (q (w 0x190c0d982d70fd6 0x2a2c47b41b384fa 0x240417d83311486 0xa6c05c80008787) (w 0xd0c1e18b8716de 0x24841fa83c50352 0x1bdc342891d0f6e 0x1c84319878f0f0a))))) (q (q (q (q (w 0x29ac40082d71076 0x9f432181b31202 0x1f2a000c2a90012 0x1f1c06f82d70a6e) (w 0x627180010fbe 0x202a0d9c50101d9 0xf0e26f86431486 0x2c40f780ab1015)) (q (w 0x6c41e182fb16de 0x1a1428084df0c2a 0x11e42ad86330f1e 0x156c0d786330f0a) (w 0x137c16b81b3042e 0x101a000c0010a02 0x19c2c087cf0f82 0xedc1de887f09c6))) (q (q (w 0x1e3448e874d094e 0x6c606f86330f0a 0x2ac17d80b116dd 0x1564443887f1486) (w 0x10b441540ab8aa6 0x2ac31981b10f0a 0xc72055c0df0912 0xc743f841b189be)) (q (w 0x190c00088890156 0x2d84283400189be 0x1e343a680ab8cae 0x22ac28144818c66) (w 0x170c24044898cae 0x120618f814d02d2 0x21bc2cb818b0829 0x156c2408a4312b2)))) (q (q (q (w 0x1f340a582d71052 0x190c30a82c50fde 0xd34182448189c6 0x127424088710c52) (w 0x163a240c0010a0a 0x14de1a980f30c52 0x140426f82c50101 0x22aa040c0010902)) (q (w 0xd54240c6570442 0x18a453f83050b82 0xd542d489590a73 0x185424e83050b13) (w 0x218431484df0a0a 0x2040d880010102 0x20622a83de8003 0x52c283845d07ed))) (q (q (w 0x157c271887f0f9e 0x1cbc502882b110e 0x129c31983b70aa2 0x247c4ec874d0f0a) (w 0xa4449080df0dea 0xc743f889bd066e 0x430a831709be 0xfdc2c4886087ef)) (q (w 0x44de8317063a 0x127426f84510cca 0x23f2000c5050c2a 0xad427488c9099a) (w 0x21040d7827d0d02 0x1146162887687ef 0x1ee2d0856700f5 0x24a2216c0df0859)))))))) (q (q (q (q (q (w 0x104c1fb44cd86c2 0x2414242880501be 0x18542bd831710ee 0x12221fbc4e30fca) (w 0x12740a684138b86 0x15ee18f81690a0a 0xc7c0a681690825 0x44c0808378863f)) (q (w 0x20c2209c9590b52 0x37c253842d077a 0x118c4614589923a 0x118c3fb45c58f7e) (w 0x118c4ad45c78f56 0x17142e385890f62 0x104c13b87a90a0e 0x185401582c50af6))) (q (q (w 0x1e343a6878509c6 0xb5c26087830c66 0x11e2209c615062e 0x7bc10b857b835e) (w 0x85a29bc5010a6e 0xf0c2cb818b047e 0x1e1448d853712b2 0x18543c186330f0e)) (q (w 0x13040d9850109be 0xfdc209831705ae 0x18ca1fbc0010c2a 0x2182209c0df147a) (w 0x12742c485378a72 0x14e63f884df0a0a 0x148406e82070fc5 0xa041c8839706aa)))) (q (q (q (w 0x62c3c988610bce 0xcdc4438b17170e 0x14e444489bd00f6 0xac32484c112a2) (w 0xbec3f8887b0c2a 0x1e1c48d878f0d0a 0x1cbc3198785123a 0x14da06ec2911056)) (q (w 0x22241de85590826 0x81e3f884df093a 0x221c430855f162d 0x26f41258171066e) (w 0x3744a887f1040e 0x222206ec5050056 0x104c19b83bd137a 0x21844a8855f162e))) (q (q (w 0x221c53f85c11632 0x3744ac8a430b52 0x190c30a802b0fe2 0x199426f831d09be) (w 0x1f4a06ec3f70002 0x5c613e80df13d2 0x21dc31485930609 0x127448283bd02e2)) (q (w 0x10ba103c805111e 0x1bc405a81b9131a 0x5c4490835f076e 0x201444782a904fa) (w 0x16fc4de83370c4a 0x223c23289bd05e2 0x6e410389308373 0xefc36c41b98056))))) (q (q (q (w 0x2e419d8b8700f2 0x26343538931046a 0xf54084810b115e 0xf4c3f286f10dea) (w 0x37c19f81711242 0x21dc27188fd04fa 0x5440dc86d31486 0x141430a802b100a)) (q (w 0x223c23289091166 0x37426f834b0c86 0x1e12000c00107ee 0x25cc03cc3b5085a) (w 0x256432487ed1256 0x127430a8505063e 0xb3c42b40b9859e 0x2e630a83170172))) (q (q (w 0x19ec31482cf1089 0xc7c4ac85a90172 0x42828615093a 0x170c24e84888173) (w 0x1fc403c882b04ca 0x247459040dd82b2 0x18cc3c787850dee 0x211c28280dc82a3)) (q (w 0x15d4340887e81bb 0x113c13285d51056 0x1fc406f849d0912 0x137c53f85a10b86) (w 0x56428280dd110e 0xdd908e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9335169511109119631413),(1,127557242003632),(2,1805979735667294212),(4,1491011),(5,13826097285),(7,13826097287),(8,13826097299),(9,702641815212294172),(11,10920940888539839766533),(12,139096274690133),(16,556753465871342752221904209435695251767302),(18,8560262142083443769477),(20,136905574113496),(21,16979255381),(23,1035953272043544681),(26,11363433064927097757716),(31,113260906135695),(33,9076770979996205637767),(36,64987179143083960426365063),(42,139103724544159),(44,67),(47,9076838540037729075366),(54,66527433515093),(55,136904701681871),(59,13245226163519336554518),(60,36573806527533111514046495),(61,76473561142190686250369192),(63,113263389245480),(64,117661167575174),(67,16779108542),(68,15504023718),(69,8523314606890930208901),(70,108202919607636518030991401),(71,126458938359910),(72,15235399884),(73,7121280977100065587333),(76,7674633752569565028492),(82,124824616379946375282081811),(83,9002984002601856114836),(85,106394807250549291382218784),(86,139104731390142),(90,139103724937391),(92,626472621138400783105679695959),(93,6715317451105015078933),(96,1099008066954502340),(98,125908377215123),(103,41044863842367609213954264351554994324),(104,954862087519248519),(107,3210116305033915301908),(110,2821334220096046132453836492746730655975923764),(113,1396163717401862163),(117,4381525419301992269962623283429508),(118,1139527817538895912),(121,1139545958608519357),(123,107598235323379625314820132),(127,626467786025566774630070681732),(131,8523409185782915055784),(136,15237452002731508555814),(137,12953575596),(141,9187518998432538239112),(142,13826097219),(144,12483674284),(146,1630405),(148,7563957791726800871560),(149,127008023060627),(154,9298230997419579277484),(156,139100905914525),(158,106115557081245),(161,57430433512784046031290513),(162,9298230997419579539660),(166,139101174472878),(168,4464580488031875031062),(172,139100905971886),(173,139102114029751),(174,135255903707313),(175,113263389147164),(177,869298093987979421),(178,1139548157161939118),(180,12953534641),(181,106115489849489),(184,3210048756537197240351),(185,7121298999746992775313),(188,8301940144665397461127),(189,139101174489269),(190,139104932954300),(191,127008694149255),(192,15503728817),(201,119311306784854),(202,75264155684704446714396840),(203,125907236135081),(204,604186074354943536046754136232),(205,1139547610426081439),(206,8486529217774857560160),(207,9335083948771231998133),(213,11363577185613537157125),(216,1139527816599298112),(217,1139527814988685352),(219,10847144912193109417990),(222,123708749709352),(228,1139536613296578748),(236,107606942200102011332534308),(237,12544168813478311010341),(238,262470492295739760873408970758),(241,1117016416471720056),(243,136354542624888),(244,128108607766600),(245,15237573608719084118071),(246,16712114407),(247,112163609108552),(248,1121531562515243209),(249,10921269719486788083750),(250,106113677393948),(251,32038895686789422668677150),(254,15976758415610691887133),(255,864795044384989340),(256,123708749807668),(257,12618969110134936494111),(258,14905446628856175190060),(261,122105418783588687511167017),(265,138552291197052),(266,125359425880094),(267,126457663291494),(270,123708548612265),(271,604186074354943536044875063464),(273,130857454665901),(275,125355601207437),(280,113263389343796),(283,1387177408666705956),(285,7084410015749225414812),(286,7969714098256210960517),(287,13134568225872583925796),(289,9335174023512558469308),(295,130307162013852),(296,609136625549358428175966994566),(297,14905446628856040955950),(300,11363577191111229612061),(301,1139534415011627092),(302,14610298723676822274079),(305,11363464594523139973161),(307,139104932561069),(323,123708548628649),(330,9335083949869669785764),(331,1139547057448984696),(336,40878426359450087458638502489129926804),(338,1139547059462455416),(341,1139541563179245741),(342,13134550211474074664996),(343,1099008066954502308),(348,89464347903039054343880711),(349,1932099771184070729),(350,105015844151468),(360,8486204891529061244949),(369,125907840344228),(370,108210298305266000844955695),(371,1008911878036856928),(373,139103724708033),(374,136354543009912),(375,9335174033409303806120),(377,8449581680390569533588),(378,1139527817538797596),(379,7084252354570109820981),(383,75566903486297736943493277),(386,9335160509965031424158),(395,139104597369025),(397,1071986467646464175),(398,112163072237632),(400,9335173996568348524596),(401,1044962121036144816),(402,136905171460325),(404,7084410015749359648926),(405,1139547061609234532),(407,16980025517),(408,262463237855265752723526688774),(409,9335169529258846961784),(410,26297162171439285639913479),(413,11363649248705133297709),(416,125908377256133),(419,11342381108),(420,136904633532470),(421,136353133355128),(426,12819292332),(428,3726634162791658364950),(430,257522661737839316826474324009),(433,13208413752811003355174),(436,9335174014166306881620),(437,1139534414608760884),(438,1112516666678870180),(440,139104731275453),(441,604186074354943536044875022504),(442,11400551742402673942569),(445,80273342496835),(446,30528587061577169355743252),(447,463926292795531337),(448,32039670540121858879045636),(449,125909182521477),(450,108311694327940),(451,109411205955716),(452,116008275722372),(453,124804368744580),(460,1035953269896061033),(462,7261835529744121302002566739337220),(463,76473745609622075483594836),(464,11953940565911115702276),(470,1139527817538994228),(471,3099179116718851145732),(472,954875284611965060),(473,1121531563521908952),(474,206716307021865),(476,3136315823437887479837),(481,1139527817539059812),(482,188022327271443),(483,12027664488512367419398),(484,1387154318989631524),(485,12027736550504854511622),(487,136354542321694),(490,26296534901074886576562205),(492,16711999714),(495,963883583378350214),(496,1035941177416278150),(497,614086265990512376832523165749),(499,139104932700348),(506,11437373169107428777991),(509,130857723297999),(510,487301963811353665401371977905545115148292),(518,15101141161),(519,1135043453593067585),(521,4464580488032411901983),(522,544994935452770340),(523,136905574121673),(524,15053020595190753755202),(526,112709740839044),(527,89464975227449398050234376),(528,113809252466820),(529,108211478896886720403791879),(530,9335169511116435325048),(533,1062977069167222960),(534,15237474523478155927583),(546,13208337187768711651407),(547,11363649245956488470569),(548,2048738790276218430029222100934687),(550,1071984268556165296),(552,136352394838070),(555,11437373174605322559519),(556,26297272838398426908868639),(571,1139548161256030396),(572,15237479035876024066086),(576,1139541561501524141),(578,1139547059462070392),(580,76473339749728358006915230),(584,11363757329598631878676),(587,1932090974889607188),(597,74357719596934553157288087),(599,13208337187768711503919),(600,136904768676053),(602,127007351972033),(614,12952993832),(615,3800421137435417001991),(616,1932111316458815514),(628,93997782959210404992327709),(634,129757943226576),(644,8781695141207319584934),(645,250089580634849888059726635013),(648,2150098845719631841347876782391300),(650,1121531005711491109),(652,13134545706772720951337),(654,11363649242107862032389),(659,1139547610493419735),(662,1062977070777794724),(665,51176981748314617029163975789754220550),(669,108202919607636519910301769),(673,26296424243129542303277076),(674,67964752526524235788448089883464245277),(677,16980418748),(678,1071984270166769830),(696,136905574113481),(701,124825428261896389149515817),(706,589428548463732511108972005697780283940902),(707,1603340298196131876),(709,76473708774681275123818616),(710,127007083511974),(711,112162401148982),(712,119989023840511190087385094),(714,93091014645392451370721300),(718,1639370194458083372),(719,1639378441399271468),(726,1108012517094449353),(727,4575283464424686755886),(729,1139523968308584512),(731,107598198429891477224464425),(732,201218077605934),(740,13691510880),(741,1139545961024184477),(757,1945622115810689074),(761,13208364209366676987945),(762,32644797613767974375989252),(776,136905640345652),(781,33249260523574189116170278),(794,13208364209366677250121),(795,3800484190580992712745),(798,93997782959226897801060393),(799,99135754568056224505733137),(800,136904834859108),(806,136902083084342),(808,16710631478),(822,1751936540138848260),(823,16711606324),(824,1769950938648330244),(825,1787965337157812228),(827,1751958533056086060),(828,1823994134176776196),(830,15385071003414905397316),(831,229253879316500),(832,3800421132487614603286),(833,3514653),(834,3547445),(835,9187541525778134745284),(836,139103590424767),(837,135255568162993),(838,16710631476),(839,3318031),(840,475416730865577113395986358325),(841,1769972931565568044),(847,1035953266741813289),(848,139104663568468),(849,3547421),(851,3514655),(853,113263389507656),(854,257522056684620191652565516308),(856,3252517),(857,16710983744),(862,3481897),(864,3547433),(866,128452353101016640017170444),(867,1783483730447679532),(868,1067452079008948356),(869,1819512527466643500),(870,1652879341253935148),(871,584377824726712307332129824964),(872,14352044320389790793794),(875,76473265998790206305050800),(878,1139537714687410376),(879,3210102794234831904775),(880,1764730586463366487359115437015071),(881,136901411995702),(883,139104864895072),(886,1013423178742210624),(887,1697903792319922196),(891,3547447),(892,3350845),(893,139103792062657),(895,8412526037911579992116),(903,8621046651157975999391358970568708),(904,886396201694690895436865437737),(910,136900472471592),(911,3514697),(913,14610298737421724516418),(914,1139536612759666865),(915,80273342496875),(916,8412724196295184293984),(918,3800421139085892427805),(923,824256599485046934),(925,1130507972356915350),(926,11474343244840013709350),(929,1026900988382969956),(930,900800198816596040),(931,954843394345042004),(934,3514721),(935,864771401797632064),(937,1134987379439861884),(938,963850593599782998),(940,75566866777478066511241399),(941,3481957),(946,3481959),(952,819735405523927094),(955,1035908187637710950),(957,1008886589873487968),(958,1860053722890649650),(959,810728206269186100),(960,113263389048848),(961,1035937876733272169),(964,3579051200253008281620),(965,3088743),(968,107598382910851808959569961),(969,126034354072493372836585513),(971,8449581680390435315848),(973,3416445),(976,136353267941496),(980,711654512695975969),(987,1860034478551121942),(996,257522057164172478927826354196),(1001,11437373174605322534943),(1029,125358151663716),(1034,8523368650087532626056),(1037,1396163716931960851),(1040,36573732677488828767059990),(1042,9150233644883486449693),(1047,1071984270032773325),(1073,1139538264443338948),(1086,6004316231099598000573751083728900),(1094,1134999473195065384),(1097,9150634525732254580777),(1100,129757875667113),(1104,8412670170691841892436),(1106,7379517371482253041727),(1108,9298185943824139755625),(1110,1135006070264832052),(1114,1116972980930379896),(1123,11363649248705133256724),(1144,119989097627488584571437060),(1153,869275001425002550),(1161,1540287703248683081),(1165,3416421),(1166,3383639),(1167,3383607),(1168,11437373172956055117855),(1169,186922815889428),(1170,2150190453584585897409895756611588),(1172,8053588008),(1174,1067469668241670228),(1175,12147228712),(1176,119305065365576),(1177,119305065463880),(1178,11400380605617169367072),(1179,16710631464),(1181,139104932921560),(1182,136905708339413),(1184,119303454752840),(1186,2548021),(1187,841831266974903526344485814276),(1189,3416405),(1190,8053489704),(1191,116562058641492),(1193,105557411676200),(1194,12952453160),(1195,4295409704),(1196,139104597409980),(1204,954869236693827668),(1206,1387138925356941332),(1207,1116974629257904180),(1208,139104060145843),(1210,4295393320),(1211,139104663273524),(1212,14905446628855839596585),(1213,16040542380),(1214,76473782561670217097289904),(1216,206716306792489),(1217,3088693),(1218,9261373529272213880982),(1221,32038895664264827462058000),(1222,3416373),(1227,25692699239112873404039188),(1228,119305065381960),(1230,257522057164249056065618214932),(1231,128150748948012475185659933),(1232,3514709),(1233,88521222914112),(1235,3456759802610970310560007358970267057571020804),(1236,3383655),(1239,13171443699621292458022),(1240,1071984268623323333),(1243,136903425425460),(1244,16710549556),(1245,136903425425462),(1246,16980435134),(1247,8560262140434176311432),(1248,1387154318989631508),(1249,9187586568371679437001),(1251,1071984268623028391),(1253,15089819494550180372486),(1255,1387141674270367780),(1256,1396149973036736550),(1258,136903760986196),(1260,3514711),(1262,591805464962424588981524570308),(1263,89464348029142593159110694),(1264,1531270608053510173),(1265,107598124629397786098835497),(1266,8412616123095850721344),(1267,188022327517254),(1270,100067437764742),(1271,16845750444),(1272,3210102794234831880214),(1273,9002984003701568995476),(1274,1531279404348096585),(1275,8412616116498780954676),(1276,8412616117598292582454),(1279,130857723297997),(1280,139104194724045),(1282,15504023750),(1283,972894631594852533),(1284,26297162157928486757777430),(1286,11437373174605322436639),(1287,139104731644094),(1288,1396146124611698710),(1289,89464237222577360865640456),(1290,130857454641328),(1292,1121524414547656776),(1293,1121531563521933527),(1294,1121531563521933513),(1295,8412679160296561352741),(1296,1396198901304148006),(1297,11437274089915827929119),(1298,9298059812248247607377),(1300,47834460241940),(1302,137454927274174),(1303,108211478896886720403939366),(1304,8560302678878136598664),(1305,1139548161053663293),(1306,16711999717),(1307,1121524412534521910),(1308,454911396825079830),(1309,3800421132487614603295),(1313,139105000005820),(1316,13208332683068834390054),(1317,135255903985854),(1318,1071983718196297894),(1321,1071982620496699568),(1323,134706147893431),(1324,127558852591782),(1326,123159128408160),(1329,9297978755151536250903),(1331,9076870068535266418886),(1334,9298185943824139460677),(1337,1031448023216472260),(1339,9335169512215812751480),(1340,108202698242201285109932073),(1342,122105418783589787157012521),(1343,113263389442112),(1345,869298093987987615),(1346,113945317250806005604073494),(1348,139104597016749),(1349,11363649242107862130708),(1351,37480722203628425615786028),(1352,11363649243207575085076),(1353,107598382910851807147368453),(1356,11363577191111095369757),(1358,186922815889476),(1359,11437229051170506792998),(1363,13208337187768711176199),(1367,1022421581635739802),(1368,20737630312),(1370,118210385412126),(1371,107598124516805045628854313),(1372,138552894521374),(1373,11953868506667541897220),(1375,127558852673712),(1376,13134568226422474448964),(1379,139104060186805),(1382,127008761372873),(1384,623997043697216908868758110404),(1389,138551350992993),(1390,623995532539942390582289334420),(1391,24093073512),(1392,139104597156028),(1396,212949263467218831024366600196),(1397,117661570269270),(1399,186923084324932),(1400,1139547058992291960),(1404,99135754586070623149162501),(1405,13208332683068297371689),(1406,127007351972016),(1407,9076870067985174806567),(1408,927837191354343567),(1409,136353469243512),(1410,604183655912936430039030988932),(1411,123158255108150),(1412,1135017063770292289),(1413,206716307038249),(1414,15385651967766836191300),(1415,1135032457134612545),(1416,138551418126390),(1417,1135007168165584950),(1418,2941239),(1419,36573843357957120254713887),(1420,139104194322604),(1422,89464348029142593159110664),(1427,574473094970082798742581878982),(1428,137455463809199),(1429,1135024760351801409),(1431,136905574121688),(1434,11437445232199360462895),(1435,11437445226701466550279),(1436,1108012517094400198),(1437,1121527164670107874),(1438,126458200121478),(1439,1540287703248609331),(1440,3210116308882340356127),(1442,1035941177416278153),(1443,1044961021591658672),(1444,950370032092782724),(1445,126457260597382),(1446,609136020532996765652469596294),(1455,9076770979996407218326),(1457,37480722203628425615786021),(1458,15200585535083281694728),(1460,1531279404348022804),(1462,11437445230550093045801),(1463,1387141674270367764),(1464,855784546461073558),(1467,9076770979996205891767),(1469,3136315820688974168093),(1470,4464580473187864035364),(1471,107598235323386772274618404),(1472,20871848040),(1475,11363649245956354228265),(1476,11474329710398745780265),(1478,1044962122311262409),(1479,139103590424749),(1481,1396220891536703510),(1482,2150098845719447346883892655210500),(1484,574474002033395896488501248134),(1485,107598235323386772274356229),(1487,17613609726801645310645872814238875652),(1488,824256599887757462),(1492,2924853),(1493,227054990303302),(1497,9076770979996205965462),(1500,136905573990601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22620dcc56102a1 0x221c0dc882b0cae 0x26f405a8337048e 0x211c0ac80dd1112) (w 0x24ba06ec7f101be 0x190c521888700f2 0x271c2a64079908e 0x113c0dc882b0ade)) (q (w 0x22244de833708aa 0x221c53f85c100f2 0x190c06f80dd1486 0xc1203cc7f109be) (w 0x218431480dd86aa 0x2e4423832f00f2 0x19940008505093a 0x1404193823080f3))) (q (q (w 0x1c4c55d85068173 0x147c2118a490042 0x246c48e89a90e9a 0x1e340c686f70d82) (w 0x10543c787870f0a 0xaa400481af076a 0x1dc2010c50f0aa6 0xb340d980210582)) (q (w 0x8c4008800b02aa 0x165c3c0800f042e 0x25640b583c305ea 0x137c18b85010172) (w 0x8627186150056 0x8205cca850c65 0x1e40d880790002 0x1a3c4bc40218cca)))) (q (q (q (w 0x42c225803300fa 0x97c09d813f094e 0x1bd41b786a713b2 0x6bc2168a0d0e02) (w 0x80a019c33f01be 0x2aa03cc91f123a 0xcc48289bd048e 0xbec0ac822f0b86)) (q (w 0x138c3f2814b1212 0x223c42080790e92 0x1f6402829710ee 0xcc2dc830d0d99) (w 0x4ec09f810b0482 0x1bd43b286a70be6 0x37c0d78a0d0de6 0x9341af4033867e))) (q (q (w 0x2ae30382890a9e 0x25c2e989ed14b1 0x8c46484630f86 0x89c0d180070116) (w 0x2ac4b7845d054e 0x18944de845b08aa 0x23f42838033120a 0x256452184410b82)) (q (w 0x1e43a4807d084a 0x242430a802b1082 0x138c3f288050296 0x21dc19784df0c86) (w 0xd1c447885d052e 0x84000885d059e 0x401084848003 0xdc413381128003))))) (q (q (q (q (w 0x140c05680218c3e 0x430f8505093a 0xd7c27181fe80fb 0x5c2045c2cb05e2) (w 0x1c743f58831077a 0x1f540a580328157 0x21fc3fb88c1118a 0x1bd43b289d9145e)) (q (w 0x2ac0d78b6d0de6 0xc243728b868067 0x1f7c41d864100f2 0x9f401988891002) (w 0x15cc2be857f0aa2 0x247459f8b868067 0x8fc3af87570d0a 0x1f34433818b0612))) (q (q (w 0x1b8c51b88711052 0xce2be857f0066 0x215c4138a3b1089 0x138c01983210fda) (w 0x1104045817d0b2e 0x15fc18283370a06 0x130c49e80290596 0x18c42828615093a)) (q (w 0x8842ed40338c3e 0xcc000408b8b52 0x7ec1af403380fa 0x15142c7407d83f2) (w 0xf0c16c82c701da 0x47410b823106e2 0x14043d287a702be 0xd8418b84e30cce)))) (q (q (q (w 0x187c31886150c92 0x15f44ee40ab89be 0x141c3a2845d097e 0x1bac4d4874d0a76) (w 0x143c2ab8b870dca 0x3fa08ec5b5093a 0x9ec08e880b0ae6 0xe2c0ab83090c12)) (q (w 0x85c03f8389070a 0x44005800f05ea 0x26f42808a0f0362 0x137c30f86430c2a) (w 0xd6c147411d89c6 0x15fc49e413b86ae 0xe24304813b023a 0x2c007838b0c3e))) (q (q (w 0x140400886430c2a 0x2ac280823109be 0xce019800109be 0x1b0434280171515) (w 0x62c2fa823f0ebe 0x2ae0d7827d0aae 0x2e1a08ec57d1385 0x4ee13e80ab1466)) (q (w 0x1a145b68365170d 0x1cf209fc27d0dee 0x55650482b50bca 0x600082d50065) (w 0x29742a2815b10d9 0x20dc47588ed0fb6 0x138c26a8853113e 0x1e9430a84df062e)))))) (q (q (q (q (q (w 0x140424440338f4e 0x13541bb8a5d0b82 0x168430a84df12b2 0x19243348033093a) (w 0xa8a019c3610002 0x172406e415b9752 0x1ff206ec4df0c52 0x120458c415f8fa6)) (q (w 0x9f45be41718b82 0x29740b8886d0347 0x214c0c584df05f6 0x14040af41b18002) (w 0xa6c372891f02bf 0x2974436830904fa 0x16a427180dd0fb6 0x1ca40c581b112b2))) (q (q (w 0x20dc30a849d11d6 0x444284df10a6 0x1ff412a83d48363 0x170422785010bb6) (w 0x80e5c089d08367 0x29740b881b310d9 0x168452184e30fb6 0x221432184df0362)) (q (w 0xcc000885311e6 0x37c0a8403389aa 0x6bc52441518ffa 0xcdc06f81b88363) (w 0x23b402a89bd0ffa 0x18cc3c289a90362 0x6bc19f86e080ab 0x140447681530ffa)))) (q (q (q (w 0x954135856d0f7a 0x22fc23385db0baa 0x21b432b8a5d00aa 0xbec0ac85c31632) (w 0xcbc26f84e30fb6 0x14040a8415391e6 0x3340678a0f066e 0x21b402a88bf0c2a)) (q (w 0x1ca419785c11632 0x137c52e883711d6 0x20dc167888502a6 0xcc47988eb0e52) (w 0x11ac3de40558002 0xdbc12a825f0bb6 0xcfc506891f0e02 0x6bc28087fd0292))) (q (q (w 0x2d40b888ed10da 0xbec0ac8a5d0b86 0xb3c44284df12b2 0x20dc3ed80550b42) (w 0xcc27180010c2a 0x6341cb85228067 0x135401940558ac6 0x57a05ac2d70067)) (q (w 0x33e3c786f704fa 0x185406e81711511 0x19c233840681bb 0x67445f8941079a) (w 0x54647585510abe 0x37443680cf0c65 0xb4c442849d10a6 0x137c0158a5d02a2))))) (q (q (q (q (w 0x44798033016a 0x33e26f8a5c816b 0x15dc06785c107f5 0xcc00080b50b42) (w 0x1da40d8403389aa 0x214c47680b5827e 0x185426182d50052 0x37600088370066)) (q (w 0x20dc429854511d9 0x130c16e82d50052 0x1e9c3d2889f0c2a 0xb1c436415191d6) (w 0x1924442866b02a2 0x54600080330c62 0x37601982dd01b9 0x3740a9c2cb10d9))) (q (q (w 0x1f6c475803302a2 0x445f800109c6 0x15cc177893c8003 0xb74019800105aa) (w 0x18545dc40018066 0x13540198001097e 0xdc431488688003 0x165c34286590276)) (q (w 0x62c4c084150f1e 0xed2019c8330c86 0xb0443481b10f16 0xc5c4698033109e) (w 0xce000802b1066 0x18d443485b514ad 0x24843fc40dd8362 0x295c19b835310d2)))) (q (q (q (w 0x37446985bb137a 0x1e3c3c286f71352 0x20cc01989771302 0x220416b80010056) (w 0xce000802b0cca 0x841b880ad06d1 0x4ea06ec8d90c3e 0x23620a8c7690d0a)) (q (w 0xac468803305b6 0x445d88cf0002 0x4fc4db415f8056 0x236441981b10ed2) (w 0xac00088d10066 0xcc46c88d31376 0x57c44088bb11a2 0x4fe000802b119e))) (q (q (w 0x1b941cf80790ff1 0xbec1558b870476 0x22044de85bb0ad6 0x5c613e80010056) (w 0x1fe429080790ead 0x5c40be819b0b2e 0x21a416a89b70316 0x4fc1ec82cb0a1a)) (q (w 0x20cc2b1815f1102 0x2344467803311b2 0x1e601580011176 0xcc09fc2dd11b1) (w 0x445d88d1119e 0x213a019c0790056 0xb144344079859e 0x5c627b825a82bf))))))) (q (q (q (q (q (q (w 0xce000802b0066 0x1e120bec27d0891 0x66e4c081af08f2 0x234c1b8862910d2) (w 0x220432183171486 0xcc30986650aca 0x6ce01580011176 0xdbc02881850a21)) (q (w 0x177c12a81d3039e 0x1ae43a4850708ba 0x6bc2ae84790e02 0x1fe42e587d702ae) (w 0x1a0406f80e101b2 0xb544db807b11a6 0x21a416d88810c3e 0x15cc12182cb05f6))) (q (q (w 0x184c46a88970b42 0x6cc46c88bb0066 0xac00088cf1066 0x190c2bb897c80f7) (w 0x1994440892d04e6 0x4fc30985170c92 0x401588cf00f6 0x401581710066)) (q (w 0x1b040d785848067 0x1e144d4807900f7 0x158446a83b50f1e 0xbac469883311a2) (w 0x57c000802b0066 0x406e802b0002 0x17e407940798056 0x15d40cf81c906e6)))) (q (q (q (w 0x19244968b8f0d12 0xcc03c86130a2e 0x24ea03cc0010056 0x199446c8a191262) (w 0xcc1f280791102 0xce000802b119e 0x199409f407985ae 0x233c01980791102)) (q (w 0x5f2019c0010056 0x13ec3fc4079867e 0xac0b8803281bb 0xdd409d40018002) (w 0x62c2c3807a8067 0x4fe2b6832281e7 0x57e1a9816706f1 0xbca0bec0650801))) (q (q (w 0x14cc3c9419f8982 0x23c20d9c18b170e 0x154c44341d381b2 0x157c43f42079112) (w 0x3d415f4227910e 0x19e40e98b3681eb 0x8be19c82050d8e 0x8d6233846d0015)) (q (w 0x3d203bc0770a7d 0xcc45c340f5837e 0x199444542419516 0x90c27988ee8487) (w 0x91e0f680288487 0xe4c3e485e91339 0x472125c18b0ac6 0x90c484411d8c1e))))) (q (q (q (q (w 0x238c43982cb058a 0x9362de8a668487 0x124a012c0250709 0x6a45cf425b9382) (w 0x99e07882be84cb 0x702135c5ef05fd 0xa062a48547008e 0xa3e0c48395132d)) (q (w 0x214214bc047057d 0x1a82153c84f0056 0x2b0200cc8e70032 0x1bbc31942ab8726) (w 0x239c2b088de857f 0x18bc5bb42c1906a 0x2bac015894e859b 0xbae2fb898485b3))) (q (q (w 0x2172177c64309cd 0x11c04442f38d1a 0xc4c1314047940a 0xbd6332874e84c7) (w 0x8c217fc5690a5d 0x10c012430589fa 0x18ac09584b907fe 0x4428402587a2)) (q (w 0x14bc36486868257 0x1a4a186c5730c1a 0xf1c1c087150222 0x8fc10781ce8223) (w 0x246c3c786c1030e 0xa0c349420f8f0e 0x16e45538773056a 0x1bdc3c2806d0222)))) (q (q (q (w 0x28c57441118f1e 0x107c15b82b10062 0x1bdc0d782e5095e 0x2cba051c1110d82) (w 0x6c2088c60d0af2 0x1d3a18bcb6d162a 0x3c45a6431f8cc2 0xc8625984870c5e)) (q (w 0x1114191c3bb07d9 0xd1e05b8590865f 0xd5e0da83c10a81 0x9f4372870f0dd1) (w 0xd7e2618ad086b7 0x126a1b2c0011221 0xc545bd40cb8196 0x246c07b848e86d3))) (q (q (w 0xf5c12640f79296 0xdce0d78a10849b 0x5521bac2350811 0x25b21c8c1af077a) (w 0x1384005439f9562 0xf0e21885da8783 0x9921e3c50f0f91 0x10a41d043d38606)) (q (w 0xf1e0c583c687af 0xbfe306851305fd 0x26ba065c3a90195 0x155c2878519035e) (w 0xea41cb835a8753 0x1d2a1d4c27d170e 0x149a0fec75103fa 0xcaa1fbc4b70afa)))))) (q (q (q (q (q (w 0x16ac215432b8c16 0x168c2bb85de87f7 0x108e07484ac880f 0x109622784330461) (w 0x10a63068573165d 0x31c082442b8992 0x215c31b884c885f 0x10ac42a856b0afa)) (q (w 0xf644ee444990a2 0x37c51c884d0baa 0x112459785f11372 0x214421588550992) (w 0x112416e88268893 0x134c21b843b109e 0x13dc3f68231084a 0x1dfa212c4fb09e6))) (q (q (w 0x442f444981d2 0x1126077844888b7 0x1f411d83e70609 0x217c16584ff09c6) (w 0xeb203ec85f0042 0x217c30f807d015a 0x1f422d885080fb 0x283c27f832880fb)) (q (w 0x15cc50d40ad8c3e 0xa9c308861f0653 0xf9a22dc85f00fa 0x2b6182865b015a) (w 0x252c15885e913e9 0x17cc3b487630dee 0x217c05682a688cb 0x7fa056c66f00fa)))) (q (q (q (w 0x2b418283e709ca 0x8442f807d054e 0x187c1b8402190be 0x1f4153830507ce) (w 0xcfc23240ad90be 0x215c4a689b9035e 0x18c41fb884d137a 0x16d4427845b10aa)) (q (w 0x2b4423861f141e 0xa9c01084ff0fda 0x262010c85f00fa 0x18341d9407d88e2) (w 0x10dc59340998c46 0x14c20f40ad87fe 0xece1a88b28854f 0x116e30f8a4b1675))) (q (q (w 0xbca232c28304c9 0x2e4c1bc42f386c2 0x11e62cb865288d7 0x8c2240c65f10a5) (w 0x144c0c08b8d15fa 0x15942ad884d10ae 0xbcc03685510dfe 0x2bf41824231838e)) (q (w 0x120442f44858302 0xbcc2ef85a709e6 0x1206236823110a2 0x28a244c4f310a5) (w 0x2e6c2f9853f15f6 0x1e14107891b1352 0x143c319878f0f0e 0x109c240857510aa))))) (q (q (q (q (w 0x6bc1f288591092 0x121442b855b108a 0x28e179823110a2 0x83e118830510a1) (w 0x60c1b182e310a9 0x9540ae81cf0b6a 0x1b044d4820f0146 0x156c319878f0f0a)) (q (w 0x189c2428857035e 0xbcc422823110a2 0x215c15387ae8147 0xbcc12a818104ee) (w 0x13fc2e18b00841f 0x10fc22485db01d6 0x27404d807500e6 0x14c3d7817508e2))) (q (q (w 0x8c4428848d0096 0x13fc3f640738836 0x1d614182b10686 0x18fc1c9839510f9) (w 0x1d4363898b0d62 0x107c0e882e50412 0x1bdc1b08859035e 0x1e144d4878f0d82)) (q (w 0x1594319878d0e3e 0x2c342ed407585e6 0x21544fb83f308ba 0x215c2dd8a150ace) (w 0x1e1c118885100ea 0x83c039878d0e3e 0x1594319878f0d82 0x1342039c84d05e6)))) (q (q (q (w 0x82433b86d105d2 0x107c0e886af05ca 0x21241ca83e910fa 0x1b0437b878d10b2) (w 0x18cc3c289a90f1e 0x1d61dd81af0aca 0x1c8c00b80a10ce5 0xac403a8aef092a)) (q (w 0x179c2f085e50776 0x14f405c854106ae 0x16d42dd8857035e 0x212442a85a30bb6) (w 0x1e3c36086f710b2 0x1e144d487871296 0x1d621385650c66 0x176c2ef85bb0b05))) (q (q (w 0x5d4081809d087e 0x145c1c9863f0f5e 0x1224039843300ea 0x1c7c1188851038e) (w 0x1e3c360820f0f1a 0xbcc31885650c66 0xc1442280a3109a 0x1ce162823110a2)) (q (w 0x2d1a03ac4450a0d 0x534392409b88da 0xa3405740a184d2 0x2be315824c8147) (w 0xd04075c5a30181 0x211c03989748413 0x214c1d6884f0cca 0x11c1ef407386d6)))))))) (q (q (q (q (q (q (q (w 0x2a9c59b420f940a 0x9360308b488463 0x2ba0b9c27702e5 0x1cc42e40af8ace) (w 0xf2a039c6490042 0xc61f683f30062 0x4ae24e812b1159 0x1492039c4fd00e5)) (q (w 0x27044f042118422 0x252c3a88685017a 0x88415e42838e96 0xfe45a2428d85e2) (w 0x2012153cbb3095a 0x18b407a42bd8e6e 0x20cc015883481eb 0xba623d836885cb))) (q (q (w 0xbc646c802b11cd 0x6fc31683db00bd 0x6fe269807e80bf 0xc161c383851029) (w 0x621abc4d30f41 0x182c01440198c16 0x33e26a80ce8053 0x99a049c1fb0125)) (q (w 0x15d404d41fb8c5e 0x99e24584228137 0x3da1b1c27d0739 0x155c1e340f78726) (w 0xdae2ae839086d3 0x3ca150cbb30541 0x155c03d40f38aae 0xa3e05f828e80f7)))) (q (q (q (w 0x2120d9c98d0365 0x92604e80950492 0x421c8c473157d 0xe0c0bf8305079a) (w 0xb8c2638067050e 0x2afc0eb808882ff 0x1b4239855102fe 0x75e1d180ea82ff)) (q (w 0x3c00583871409 0x5fc08382878022 0x15241228280820f 0x75c2f685bb0bb2) (w 0x1b42a881070b46 0x41e0bf851308e6 0x16b414385a309e9 0x1b42a881070c5a))) (q (q (w 0x1b3a083c51308e6 0x6f20bfc3a30b46 0x12742ad817f081a 0x41c239806d0aa2) (w 0x5fc04741bd898e 0x127408384c7037a 0x23e239806d0aa2 0x23c036840d0731)) (q (w 0x23fc2b08842820f 0x20ac2b0888682ff 0x5fc3308abf0302 0x26c40a241bd8aa2) (w 0x15440de821d0b76 0x60455f414588e6 0x1b40158144837b 0x1522047c107011e))))) (q (q (q (q (w 0x18942ff89ef048a 0xa1c2af880a820f 0x88c234846f0d56 0xec20a2c5510b76) (w 0x177c234846f0016 0xbc13685a5032e 0x5162a881450f06 0x101c13986611111)) (q (w 0x65e483821708de 0x101c139866110fd 0x156446586ab08de 0x65c047802b00da) (w 0xac0368783005e 0x19841134197811e 0x83c45481350302 0x127427b81970b76))) (q (q (w 0x23c0a285510056 0x210a047c48d00da 0x1dc209ac8cb0aca 0x65e1c38389059a) (w 0x223c440808f1105 0x87654f81ce83af 0xfba113c00111c1 0x82122c3f107ae)) (q (w 0xb2c43c426d85aa 0xa1e2b18b1c8503 0xb3654c84db0fcd 0x84a037c06f041d) (w 0xb32182c4f709a6 0x9f422b86f1131a 0xb2c16d88791122 0x84c27988e904da)))) (q (q (q (w 0x13ec40388db09ee 0xc1446d426d891a 0x179424b426d84da 0xe0e03586c4859b) (w 0x265a1cec061085d 0x6bc30d43ad8d5a 0x9b40478910878f 0x23d416b8ada8797)) (q (w 0x84a1e6c9110796 0x2e3456d83d7896a 0x4d42ad89070a26 0x15441e6884302fe) (w 0xf2c47a891100da 0x91a0bfca35026b 0x158c46583cb8996 0x210c09a817f11fe))) (q (q (w 0x232c306841682ff 0x241c2ab855d11fe 0x1544421813502fe 0xf3616d889082ff) (w 0xec400383df04a1 0xec61cd835a84a3 0x4d41b584171195 0x2db459a822e87b7)) (q (w 0x19fc16d86f11122 0x3640c2818908f6 0x15cc48688b707b6 0x4d428a818b11fe) (w 0x8141e6422f84fa 0x19e40c2890d16da 0x232a1edc8b70312 0x143429f83bd143a)))))) (q (q (q (q (q (w 0x123c1c6852f06da 0x1bc4379894b0eca 0x15cc11780b707b6 0x60c28a818b11fe) (w 0x210c0d7817f026a 0x11ec42f827d099e 0xb6c1058890845f 0x73c05f86790417)) (q (w 0x263435e829b053e 0x22dc48686f10de6 0x210c0d7817f026a 0x11ec42f827d099e) (w 0xc1c102436d845e 0xf6e48682db1122 0x73c16d8a7d1121 0xf6c4e786e90d7a))) (q (q (w 0x22dc48680bf0cf2 0xdb45b680d707b7 0x210c0d7817f026a 0x11ec42f827d099e) (w 0x2dc06b436d845e 0x8be42f822f06da 0x69c1b6c3b714b1 0x247c48e881b094a)) (q (w 0x36405b829f0dca 0x4d42b5827d08f6 0x24741b689e6853f 0xf321b6c1350ad6) (w 0xdb4372829b04a6 0x69c13e8135121a 0x6a406b80bf0cf2 0x241c14f88b7035a)))) (q (q (q (w 0x82c0e7425390be 0x1bcc4c686bd0536 0xf6c33c82b10de2 0x9f445b890d017e) (w 0x5fc14f825301ae 0x9f423d86df026a 0x210c42f822f120e 0x10e42b8825081af)) (q (w 0x144c15782ff0b7a 0x14540c588ff064a 0x18842b580d70306 0x127442f822f120e) (w 0xaa44218135091a 0x35c16a813481af 0x35c163887881af 0x116a105c891026a))) (q (q (w 0x35c140422f8b76 0x35e09a82dd026a 0x4d64e7833112d9 0x94607780e90ea5) (w 0x1002129c30511e9 0x19944884281846a 0xa7e16782d51122 0x94a157c2cf15b5)) (q (w 0x11fc0ee4253853e 0x77624c849308fa 0x23a427982af11e9 0x94e12988db01ae) (w 0x94e12982d51221 0x80214fc4dd11d1 0x179402a420189a6 0x143457f81d0855f))))) (q (q (q (q (w 0x6362b18055031a 0x109442986630041 0x8631882f3108e 0x2be2163c41b09cd) (w 0xedc0c642f380a2 0x1d62028c2f300a2 0x8f20c6c12113de 0x4ac42e423d818e)) (q (w 0x217a095c8530042 0x8442e865f00e6 0x1ce095885110a6 0x4ae139856f157d) (w 0x2142100c20100e5 0x804427808f09e6 0x86039802110ba 0x6a437b86c10439))) (q (q (w 0x6a627b8aea80e7 0x136416c420189a6 0xbce05e8b6e843b 0x87626a84f70439) (w 0x124217fc2cf0041 0x136c0d44331817a 0xafe05e82be8353 0x23320d4c1a90fb2)) (q (w 0x287c0d482018402 0x198444182d70582 0xbfc318821d11d2 0x87447486611106) (w 0xb8c0f9809a8353 0x140426d8aea83e7 0x1b1c0d5867286db 0xd0c1a280d501b6)))) (q (q (q (w 0x98c3ec836d0ff6 0x1a145b682b50662 0x2c2c0d7878f0dee 0x8413e889b11c6) (w 0x294c04041ab859e 0x16ec0c08a05008e 0x20d2040c1ab11c2 0x21aa040c08105ae)) (q (w 0x80404081ab858a 0x23a433088830352 0x15b445e4081843a 0x1e1c47080f70df6) (w 0xb0450f83b506ba 0x185446682d7106a 0x8446f85a90cb2 0x1a24089814d10d6))) (q (q (w 0xcdc1a8834d02f6 0x23320bdc6430c62 0x2f414a844f0682 0x1f642fc81830bb6) (w 0xdc44e78b6f0b86 0x290c17d814d065a 0x3cc46f85a10142 0x1e14342891b1352)) (q (w 0x84319878f0f0e 0x23842ad8643059e 0x5ec41a81ab137a 0x197c44188e905ae) (w 0x20604088dd0cca 0x3ce239856d0379 0x9f418489350539 0xc9c010414d817a))))))) (q (q (q (q (q (q (w 0x2e60d780b882f7 0x58409681430279 0x50e1a7813c825b 0x11920b0c4fd0f41) (w 0x35c46d41a9850a 0xec41b441ab91d2 0x6aa0dec27d1516 0x443c42018002)) (q (w 0x87e2e6821e843b 0x7dc32780730bd5 0xad41ad80df170e 0x18f41ae859b017e) (w 0x143c2ab80ab037a 0x9f423d818b035e 0x2cf401e8a30850b 0x27bc17c403d824a))) (q (q (w 0x176a092c1210226 0x9c41fd42958876 0x1f6404787d68583 0x2bac047894e859f) (w 0x238404788d285f3 0x5960b28020864f 0x237a196c00111b9 0x10c42ef434f8002)) (q (w 0x9b613688f486d3 0x76215dc2bb0dd5 0x1bac4d086e90eb6 0x92c2f283ac83b3) (w 0x1bac16689e28497 0x2f44cf82a30eb6 0x28b2166c18b062a 0xdb61ec85bb0bfe)))) (q (q (q (w 0x54c1d6c4c9048d 0xf3625d886a8763 0xb6c43086630761 0xa41e6821d0763) (w 0xa616583b110f2 0xe4c2b1818b0495 0x98c03986c6843b 0x27d40ec82370e6a)) (q (w 0x92e13e85630316 0x1cc0f582630d95 0x2dfc3af87570d0a 0x7ae0c5856304fa) (w 0xe221d8c2d50041 0x15e082823d00ae 0x2dba11ec3c11609 0xefc25343cd8616))) (q (q (w 0x7433c43bf81c2 0xa7419d820501c2 0x274415a881b0536 0xaa400486f70d0a) (w 0x6a415b401d84fa 0x6a615480090566 0x23aa15bc33706d9 0x9f441b8b8700de)) (q (w 0x7ac475406f8052 0x19e41ec8a350a1a 0x1bc372891f01c6 0x2413e828f066a) (w 0xa441b88ef0552 0x2374015826d08f6 0xec2037c3b1119e 0xac136806f0616))))) (q (q (q (q (w 0x24cc26188dd119e 0x18c412384bb0996 0xb7416d8885056e 0xfd4120406f875a) (w 0x2437b868500e6 0x38e0c5827d0552 0xaa4004831307a5 0x662120c29b03d7)) (q (w 0x183428985a305aa 0x666238856b05ba 0x92a16ac4bb048d 0x2410e8335068e) (w 0x92e23d827d0552 0x82c12583cb10fd 0x20ac16a88830056 0xdb601482dd1116))) (q (q (w 0x18841b6893d1101 0x1a340cc88870ad6 0x15ac310893c8333 0x21fc2658bb886db) (w 0x20ac015820b0496 0x82e01482dd1116 0x46c30280fb0959 0xaa4310819507a2)) (q (w 0x1c6a08dc4bb0052 0x158c0cac63f01ee 0x220c08d887f13ca 0x22040cc87b30416) (w 0x62c28b806f06da 0x46e0f682dd1056 0x168c075821f06d1 0x221c3068513064a)))) (q (q (q (w 0xb742b582910236 0x1a4434640eb8d1a 0xa4117831d066e 0xdb4440411b8ad6) (w 0xb5444180eb0236 0x2fc0f540eb85b6 0x198c037411b816e 0xd3c47f406f81d6)) (q (w 0x66603782d5146a 0x7b641883931065 0x82e45e821d1199 0x80210fc6bd13bd) (w 0x1bc12384bb0986 0xbf413282b08403 0x1bdc34284470676 0xf642868b7f0ebe))) (q (q (w 0x3ac1548009056e 0x62c014827d0ac6 0x82c05b80bf0332 0x130c0d582e511c6) (w 0x6644ea82dd00de 0x91c25d8201117a 0xe22014c3cb0762 0xedc526406f8016)) (q (w 0x666331884281d7 0xad2037c00f00dd 0x9f437b86850482 0x82e16d887e8403) (w 0x13ec3f58459126d 0x9f4014883b077a 0x8bc1658828845f 0x1332117c631129a)))))) (q (q (q (q (q (w 0x252c5b442418c62 0x92e0c887c8848f 0x13f407642b78736 0x21044468001106a) (w 0x197c0bf40ed8482 0x904420806d0056 0x90432f884082ff 0x14141278ac685ab)) (q (w 0x11141188380849f 0x146c0f684b51076 0x278424c85070bca 0x252c4d4874d0322) (w 0x1e143c686ef0dee 0x9f441e878f0f0e 0x7b62138833017a 0x18cc2a886fb0731))) (q (q (w 0x290c41c807f03da 0x93c01084fd06e2 0x190c27f87eb0296 0x20d431382d51086) (w 0x2104076883302fe 0x1fa076c11f0482 0xb94272807f89fa 0x21043e5888d09c6)) (q (w 0x58a076c0ed0482 0x3b44aa411f82d2 0x5fe27b81be81db 0x20d20dfc0ed106e) (w 0x6fc419808f09e6 0x3b441b82411082 0x20d4047883281db 0x6fe42084f302fe)))) (q (q (q (w 0xe420f6c56d0a11 0xf4056424f8ada 0x20c40f8857d08e6 0xa40bf8833045e) (w 0x13cc26488350c3e 0x3b6076882a815b 0x3b2056c0ad037d 0x3b605688370cca)) (q (w 0x5fe2e1831b0cb9 0x190c32e808b0475 0xaac0868a8e8117 0x1a8c3ad88c70246) (w 0x2da439a87310d0a 0xca2086c0bd02ae 0x4320dfc6230c16 0x117c0df88390aaa))) (q (q (w 0x7f427f87eb0a0e 0x55c0bf81590042 0xbec27284330f96 0x137c2d383e71066) (w 0xa441d882d084e 0x20c432186230c92 0x20dc120882b07ee 0x20d40768841015a)) (q (w 0x1fc41a410d8002 0x20ac0cc810d0002 0x20dc07688410482 0x1864104407f815a) (w 0x3b606f836a815b 0x82066c0cd0041 0x1874010410d8c2e 0x6fe16980208333))))) (q (q (q (q (w 0x820f8c2c30041 0xa4416f41fd8512 0x68614881a08413 0x820d2c2910349) (w 0x564010422f940e 0x34614880d082b3 0x3fa0ffc29103fd 0xa4418640ff8522)) (q (w 0x90612980208477 0x22a010cac70041 0x204473408b8522 0xd0c1a286ca84a7) (w 0x1433c869b01ca 0x191c0fe8608800b 0x2f418a854281cb 0x99415c867883fb))) (q (q (w 0xa4621987a08513 0x16ba15cc001081d 0x2db4055823305c2 0x23441e3812109d2) (w 0x1f5c2da85c30042 0x283c2d38a4311a6 0x190c4de837109ca 0x111a010c42711b6)) (q (w 0x197c01042339306 0x13cc27e88cf129e 0x35a010c62712d2 0x134c53f402b8056) (w 0xb0e16787e481af 0x96e4c6894b04b5 0xad209bc13713a1 0xad20d6c1ad01b6)))) (q (q (q (w 0x13ba09bc27d026e 0x15d429442cf8836 0x412169c3a30b46 0xb5602d84b901de) (w 0x167c18c86f90edd 0xb962ba837485bf 0xb32186c2db1105 0xa7c3ec42cd8726)) (q (w 0x21aa14fc3090616 0x6c28c43198596 0x1af43ad801b83a2 0xa7c22386e906b6) (w 0x287c18c8557035e 0x237c01488e1106a 0x239c1d888e705ba 0x239a14fc8e7061a))) (q (q (w 0x10ac14f431b85b6 0xb74473429f91ce 0x22f44cc8bb8863b 0xa342eb432591ce) (w 0x7c1b1428d941e 0x7e13e8a8b0a32 0x268429e85e513c1 0x2a6412d86eb0ec6)) (q (w 0x9f409c87d9017a 0x27542da85c3035e 0x24ec17d828d10d6 0x15cc2d08a430596) (w 0xc7441a802911c2 0x4e632188e70c3e 0x4ec1b3821f0dd1 0x237c18c81af0066))))))))) (q (q (q (q (q (q (q (q (w 0x238400c86430272 0xc7441a88e70052 0x274419c87108273 0x166c372891f1352) (w 0x4ee0d780ab088e 0xa7c46e81391655 0x237c30683248273 0x238409c855d0aae)) (q (w 0xc7441a88e70052 0xc3447383b10273 0xa36040821f91ce 0x220c14fc0810635) (w 0x67e064819e861b 0xc661628b6f10ed 0x31412684c10f2d 0xc6e21984ec849b))) (q (q (w 0x934219846700dd 0x16c1c3406f818a 0x3a126c40907fe 0x15d412684670866) (w 0x1bc06286190196 0x3fa18ec3a70982 0xe2c20284ed00ce 0x10cc239831d070e)) (q (w 0x67c0658575049a 0x314260806f045e 0x1972037c3a70c32 0x11414b40c586aa) (w 0xe3c23083ec8197 0x8be05e825a833f 0x3da108c2190421 0x1db20edc94b03b6)))) (q (q (q (w 0x1fa126c59f068e 0x91c3c3429785ae 0xa410b42478c66 0x414f431d8f42) (w 0xa24365429f89e6 0xcf419c82a90012 0xaae2aa82aa8513 0x21b4434808f10d5)) (q (w 0xca61ad89ce864b 0xfba19cc631043d 0xcee02780398072 0x2b8219ec25b0f0d) (w 0x1fa0bdc10d02f6 0x2c5453c427384e6 0x3a407788b4868b 0x158c1c9819481d3))) (q (q (w 0xd3e03788fc832b 0x1fa1b3c65f0ef5 0xb7403f43698afe 0x1a0c09b812286db) (w 0x6560c5819486eb 0x24c04e84530109 0x1740ba81f904de 0x2164d4807a80bb)) (q (w 0x24e3b883a90e85 0x1b94375891f06e9 0x7e626f800e82eb 0xedc1de8a0511d9) (w 0x1284137c18b11d6 0xdd64c08785123a 0x6bc1b5801703a5 0x11321c8c2a90012))))) (q (q (q (q (w 0x28142dd820f0302 0x2c5c3fe43998ace 0x6041bc8163066e 0x1f6c4d1839111da) (w 0x221409a82fb0d8e 0x25b403989cf046e 0x23bc15480090cc2 0x1bdc1fa86c10aca)) (q (w 0x26043c7868504c6 0xe64442439184fa 0x72c0e682030512 0x1c2c53c824511da) (w 0x1794241866d04de 0x6240c5837511d6 0x1c7c1fa82630722 0x1bdc36086851352))) (q (q (w 0x26043c787850f1a 0xaa4004849d00da 0x15941f2827d11de 0x159c50a8a5c8397) (w 0x35423541cd815e 0x58c06187fd03ea 0xc5433b87db0d2a 0x62c477823701ee)) (q (w 0x111c17d827d1516 0x58e21985da8187 0x13f40898a5d0b62 0x16ec0c08627141e) (w 0x1cc13180c283eb 0x1a1448d871f00a2 0x1e1c3c686f70d82 0x159413e89810f1e)))) (q (q (q (w 0x1460c5802911e6 0x2972061c5ab02c5 0x4ac21a823789fa 0xbfa095c1811132) (w 0xd34028c86d00a2 0x1fc3128050848b 0x6ec2558b7080a3 0x180430180c3031a)) (q (w 0x197402885ef0bfe 0x23ac0fa88f50c4a 0x12d445f8181039a 0x16ec09584fd14ba) (w 0x297425a88bf048a 0x1fc0e688eb09fa 0x16ec0fa812b11ea 0x2972028c1810c4a))) (q (q (w 0x60450a8abf089e 0x72c17f412b8b76 0x23d403f82c510da 0x4ac2b688bf065a) (w 0xa4479805111ba 0x1e4a095c12b0ade 0x18cc1c9878703b6 0x73603f818d8ac2)) (q (w 0xde20edc2710459 0x23c3dc41f58226 0x218a116c7bb0f86 0x15b45cc42458aee) (w 0x12e40e6874484df 0xa263a180010eaa 0x12b417582fb08ed 0x165c05f80d30652)))))) (q (q (q (q (q (w 0x18f405581bd1422 0x1aac1378217035e 0xa240cb82a9039a 0xe1c00087550716) (w 0x62c20e84210712 0xe7a0e6c07f0e86 0x12cc0cb849b0162 0x62c0e687470c2a)) (q (w 0xe141c480010eaa 0x73603f87430ac2 0x1d520bec47502f9 0xb5c0e642178002) (w 0xb6c45a8753039b 0x15441cf426f85fe 0x168429880ff0306 0x27cc058826f048a))) (q (q (w 0x43aa84b3032e 0xe2c17f82db116a 0x3fe3a98615070a 0x3e631180f90959) (w 0x27cc07c86651169 0xe1426a84b30ef6 0x1d4c30a8389070e 0x1d4c10b80ff0e9e)) (q (w 0x3fe2c0807e81f3 0x189c1b8854b0399 0x3e416c86650e9e 0x736210841d0ea6) (w 0x108420e84f305b1 0x1d4c0e6877b01f2 0x9f431e8a20839b 0x65c25681af0e86)))) (q (q (q (w 0xb7425d807f0476 0xe241c383850716 0x1e84311831d0e8e 0x1d4c07c82d9039a) (w 0xec40e6c421083a 0x8ee0008338842f 0x2b2122c44f0521 0xeac17240ad8836)) (q (w 0x31631480c484df 0x15ea02ec00700b9 0x50c09642898aba 0x50e05f82b6825b) (w 0xb7a0fec1fd0055 0x5b402b42b78432 0xb5e16d831880af 0x1fa002c0590009))) (q (q (w 0x15bc03f42dd8aee 0x9d613a807e85bf 0x1fa0f0c1e100fd 0xb2403f406780ce) (w 0x7960f2807e8593 0x1fa031c06300fd 0x6fc03f41df83be 0x6fe0e381c280ff)) (q (w 0x7120e0c1c70381 0x71c0d041c3838e 0x6960e381a48343 0x8220e2c1c704f1) (w 0xecc17a41c7838e 0x189c32180e502ca 0xe240e6810d0716 0x107407c842105b2))))) (q (q (q (q (w 0x39610b88b50ea6 0xb6407284f30ef5 0x3e43a9841d0842 0x68207cc65f01cb) (w 0x1a1c29781658452 0x59429441cd8c1a 0xbfc18f41658a5e 0x85e3128b388413)) (q (w 0x39433082970e9d 0xd9c27987548453 0x1bc3a2427981ca 0xb662b085650e86) (w 0xff2172c31f01c9 0xa8c14e80350312 0x4c24d83150162 0x3e43bd84d7097a))) (q (q (w 0xe241de86851352 0x18cc3bb878f0f0a 0x18643a281650ace 0xe14393837b00de) (w 0x8a416c80e50716 0x38c481403584f2 0xb6439386330f1e 0xd43a182790452)) (q (w 0xd9c26b801305ca 0x13c5ca401381ca 0x3940098208806b 0x1dec27982f88027) (w 0x4c20e842101f2 0x4c1b688b48027 0x15cc0b283b081f3 0x1d1c31b87430c1a)))) (q (q (q (w 0x132c26187550e8a 0x1ddc1c583850976 0x3e400988b50052 0xc2c09d87428413) (w 0xb2c1d88771039a 0x1ddc1c5838501ca 0x22d416d874f0052 0x22d209dc0f90026)) (q (w 0x24a0e6c0130762 0xa43bb83bd0596 0x394185857d0e8a 0x3e40e682db0e9e) (w 0x4c45a813b0ae6 0x1d1c0a1835a8127 0x65c1af827d088e 0xc2c049813909e6))) (q (q (w 0x15cc3a1850f039a 0x3e4104813b0aa2 0x1ddc3a78389083a 0x4c45a802905b6) (w 0x4e0728649070a 0x5940d085d30a61 0x21fa049c27304e2 0xb6c448888307ee)) (q (w 0xa416d888881cb 0x284c01a89de81f3 0x110457840358ac6 0x244405e87e50e46) (w 0x4e610e89090616 0x1cc43ad859f0f21 0x158c1c9813915de 0xd1c3b683070616))))))) (q (q (q (q (q (q (w 0x11840184139843a 0x272c38b81390816 0x249438d85630726 0xbf418386bb006a) (w 0x87405f8909016e 0x242417e80350676 0x2fc05b85630726 0x4e638d86bb043a)) (q (w 0x1aec027803903a1 0xaec14d40398e36 0x1184221827f0702 0xa1c1f983ef12f2) (w 0x19e42b1818b0726 0x13e10e80b7017e 0x62c13f81d90535 0x62c0ec413b8ac6))) (q (q (w 0x50415e41658ac6 0x6dc13d80f10472 0x111c14d887701ce 0xeec225810f02ca) (w 0x1a9405e821f0822 0x19c435a86990d3a 0xd1c09d8035034e 0xe4c0c585630072)) (q (w 0x2dc05f86bb0272 0xd602c8909043a 0x1cc437483c913e9 0xd401885190eb6) (w 0x8744e5871707d6 0x62c2b18039009e 0x1aec38d81390726 0xa6a018c0591212)))) (q (q (q (w 0x1cc4342875b156e 0x117c1c0848f0e6a 0xe401883ed033e 0x242402c871b0272) (w 0x2fc2b1818b0726 0x2c0094031843a 0x221201ac011001e 0x28a027c6610256)) (q (w 0x1d9400f40a3822e 0x1bcc4c6891b0d7a 0x10a447540bf8de2 0x43e5a58b5e81cf) (w 0x26fa08bc34516d9 0x16da09cc3a30aea 0x10a209dc18b02b6 0x2e6c46741418996))) (q (q (w 0x2ee41ad875f0c1e 0x23bc1858447003a 0x23b42ab850f035e 0x645dc41658052) (w 0x504475816511ea 0x132c16583b110da 0xb6c4428631093a 0x2d40a9401986da)) (q (w 0x6445f82db110a 0xec401488ed06da 0x23ac261842882cb 0x11e4295419782ca) (w 0x45c3cd85e10a1a 0x269c10281830de2 0x6bc1e68263139e 0x45e015830b04fa))))) (q (q (q (q (w 0x45a0cfcbab0dc9 0x36433c819f0ae6 0x9f4147836b066a 0xef42ae88ef113e) (w 0x11ec01488ed0c1a 0x22140cb88cf0762 0xdb400c88bf05b6 0x660a9816511d6)) (q (w 0x22fa02ec07100b9 0x7c475806f0396 0x1b446782c510da 0x1e3c34286c10ab6) (w 0x1e144d487871236 0x4ac47682ff1616 0x23cc24e832d11ea 0x23d417382970032))) (q (q (w 0x127400c88f3065a 0x221402888ec8033 0x14627e80ce803f 0x13f42dd8a0114b9) (w 0x154402788f5065a 0x10242548402809f 0x26c17181e100db 0x154411b846d0746)) (q (w 0x156445f855b033a 0x2372027c04f11da 0x13e02780718032 0x277c0e8804d1315) (w 0xc0409a80b304ca 0x62c54580730622 0x1a1428e86c1088e 0xd8c14b40b384fa)))) (q (q (q (w 0x1e3c3c286c11352 0x21b413e86330286 0x23ac467850f058a 0x13c00f854b00a2) (w 0x7e17f832d06c2 0x7c067c62706e1 0xdcc14b401f865a 0x2db40d68004822f)) (q (w 0x62400b839e826b 0x6bc5b68263000a 0x1a1436086f704fa 0x35406d86330f1e) (w 0x23bc27f87fd052e 0x45c24e812b11da 0x23b4319878f0dee 0x23d458382ff0256))) (q (q (w 0x7e00f804f00e2 0x2b840ac843302fd 0x36e08686430b4e 0x139452e411794ba) (w 0x23d419687db09fa 0x4ac184822e8257 0x18cc3c38051119e 0x45c44288f5065a)) (q (w 0x23d419684fd0c4e 0x13c00f88850cc2 0x189c06d8a7e803f 0x254a027c0cf09fa) (w 0x126439a868516de 0x14616e852d071a 0x177a08bc33d1615 0x45c16e805103be)))))) (q (q (q (q (q (w 0x220406080bd1112 0x29fc26f84370866 0x1f3c17d86130b42 0x13c06784fd0b66) (w 0x10dc53f40518a96 0xf8403384088183 0x118c3c4406784ce 0x19c25c887f13ca)) (q (w 0x9d427f87b30f52 0x2f429a86270bbe 0x21fa033c8810f9e 0x2f403380ff048e) (w 0x169c06d84331102 0x189c2a98a7f09be 0x16cc3e78051110e 0x280453f406789fa))) (q (q (w 0x19c44485bb05be 0x19e00984fd0182 0x3060c58561057d 0x220406084e50f9d) (w 0x19c53f84df01b6 0x14427e8627110e 0x1f3415b823280cf 0x1f7c5d084151616)) (q (w 0x26f417080a90386 0x76c0898121024a 0x1f7400981a50316 0x63c1978a8e8257) (w 0x19f44d4871f15de 0x1e143c6894b01ee 0x18cc1c9850f0f0e 0x154407f87df0faa)))) (q (q (q (w 0x9cc2ed85df0b76 0xecc3ee87d10256 0x5ec27284270c86 0x169c21e843312e2) (w 0xa4c09a80b88257 0x1bbc43786f70312 0x45c58583110f1e 0x30447c87ff11ee)) (q (w 0x16d404f812b017a 0x70c5d0869f141e 0x4940548113137a 0x10f40bd81a503b6) (w 0x190c1d985a712e2 0x84434409f8026 0x2a40e18ba1013e 0x76c0898125137a))) (q (q (w 0x25c421e8297034a 0x14426f85a702f6 0x190c1d980cf0026 0x4403384ff0c4e) (w 0x1b2008c4fd0026 0x2202009c0ff00c6 0x1a2c443888906ba 0x8619b865b0bb6)) (q (w 0x23dc27280c10fbd 0x16d456f808d11a6 0x1a7c1db8021141e 0xe9400982810812) (w 0x189c03084b9046a 0x13f400585a709be 0x1394168821c8027 0x8646988c311ee))))) (q (q (q (q (w 0xdc0c280d50009 0x95404680b9039e 0x1b042ea85df0b6a 0x2db40d787851352) (w 0xde319878f0dee 0xd8c47c87ff0866 0x137c31888930042 0x26a43c786c10b4e)) (q (w 0x8601786330f0a 0xaac156832f16c5 0x279457788890a1e 0xa5c443888110fe) (w 0x246c4d4871f0042 0x1e1c3c2878d1296 0x137c009802f0c66 0x13f427f800b084e))) (q (q (w 0x204008801500a2 0x7c332865f0002 0x3043e640098012 0x137c272829710d2) (w 0x24430886f0016 0x204008805109fa 0x7c332865f0002 0x30415489568013)) (q (w 0x137c44388810f9e 0xb1427e800b09ca 0x20400880510012 0x7c332865f0002) (w 0x2406d800a8013 0x20400884fd0c4e 0x7c332865f0002 0x30416f89fe8013)))) (q (q (q (w 0x220427285a70f9e 0x36c26f85bb110e 0x6040b140138c4e 0x2c009c5a70026) (w 0x13f400880090b76 0x197c000808100a2 0x3a004c01f0cca 0x4627e85bb0026)) (q (w 0x9c40d281e50bbd 0x10cc21e812503b6 0x36c27289710232 0xecc27f80510b4e) (w 0x4e06786270c86 0x1d340c88075128d 0x1e34377894b1352 0x143c31987870f0a))) (q (q (w 0x4c00740158296 0x24003800d09fa 0x7c33280010102 0x1e3c0428784801b) (w 0x13f42d3800e8027 0x2f400a8ab48043 0x222c01685b30f9e 0x221c0088889040e)) (q (w 0x7e2008c4fd00a2 0x844ac401589fa 0x2204008810d009e 0x204004800d002a) (w 0x2600f86650002 0x28940df805b0091 0x5cc28382690106 0x2db419b813306f2)))))))) (q (q (q (q (q (q (w 0x3bc0b7887906e6 0x1e3437b874d058a 0x13fc4038b0b0f1e 0xa5c483848d0356) (w 0x4621d8162801b 0x9a42e183b305de 0x604008800e802b 0x5409e800d0b76)) (q (w 0x189c27582c70482 0x2456d848d0356 0x14c2006c01f0cbe 0x2b6a008c5a30786) (w 0x298c0dc4015852e 0x8619b834d10f2 0x21e453181a71041 0x140c22a805f149a))) (q (q (w 0xc340108a2d0bfe 0x4c402388ff0b76 0x121c2598042805b 0x13f40618090805f) (w 0xbc2a78a4d0226 0x18942dd802d07ba 0xbec223402d8302 0x1a14017c2ff02be)) (q (w 0x3d443c83b50f1e 0x201c1a98a2d0c06 0x11c0c088ff005a 0x902016c8db0b76) (w 0x2c4448683b50026 0xb140cd88788087 0x10c47f806f1196 0x199455c830d008f)))) (q (q (q (w 0x156c32f88db15b6 0x104c5884049802a 0x13e18683bd0ab6 0x32418d80930bb5) (w 0x168c053850d0b6a 0xd041db8a79011a 0x12b44d48879001e 0x3bc3c282c51766)) (q (w 0x121c17f89810966 0x1bc465804f0c4e 0x236c00388ff0c32 0x3e01689070ab6) (w 0xb1443c80131615 0x10c007404f85fe 0x5401689070092 0x2b6c32f8665001a))) (q (q (w 0x11a006c01f0012 0x4fc1eb400f8ab6 0x841bc40158302 0x2e1c3f382fb02de) (w 0x243413e80e3005e 0x1e3c588868505fe 0xe642b2898111fe 0x241c0c080151196)) (q (w 0x199418688db001e 0x7c32f800915b6 0xf5c0278906801f 0x232c03784fd11fe) (w 0xdca00ac8db121a 0x21e408786f701a6 0x260419084b30f1e 0x189c48383e505fe))))) (q (q (q (q (w 0x6ec06189ee8043 0xd3451681810e76 0x13f410980f10b76 0x1f9c05988fe805b) (w 0x13f400583c1015a 0xbfc31982510f1e 0x2e2b2890d116e 0x23fc05984e10fcd)) (q (w 0x1e3c5d98213015a 0x22dc17f86330966 0x21e40058487121a 0x542b28021005a) (w 0x1994007862711b6 0x7c0048adb0cbe 0x6b4126400b801a 0x87429287930422))) (q (q (w 0x29b437b891b0316 0x159c3c7878711fe 0x109c50a85651302 0x13f456682131196) (w 0x9f445b8a2d0bfe 0x12340d585bb0302 0x23fc0c688ca801f 0xd440e0808903da)) (q (w 0xbfc2dd8ab9001e 0x12340d582c510f2 0x74402987c4801f 0x232c2ed818308e2) (w 0x84c04d85a30022 0x19742f785ff09fa 0xda008c62702ba 0x232c34585d1051e)))) (q (q (q (w 0x7cc2d1880706f2 0x84c27f816f027a 0x14f42f289e10fce 0x442da85c30b82) (w 0x252c4d488ff066e 0x1e1400982030d82 0x2c2c0d7878f0f0e 0x9f400789070ab6)) (q (w 0x243417f82c510f2 0x12340d586270056 0x2456d865f0016 0x2b6c14b800d003e) (w 0x1b72004c01f0012 0x159c2d086d70392 0x136401a400b8142 0x204004800d89fa))) (q (q (w 0x6d40ee400f8002 0x4e27980088023 0x4c0d5866103ad 0x5600780090c62) (w 0x2400786610609 0x13dc06b401f802a 0x5600f8009002a 0x41a00fc567105d)) (q (w 0xa5c00a40218446 0x23c58b87f8805b 0x242828081064a 0xdac06f80dc805f) (w 0xc94047827d1176 0xb40098081064e 0x5417f80090a0a 0x2427b80348027)))))) (q (q (q (w 0x4e004801309a6 0xd201bc4d30069 0x9cc55f8a1508d2 0x7aa021c5bb05be) (w 0x24743db8a93078a 0x37c0d1839f1236 0x62c3c387850b2e 0x18cc2ed88d50ff2)) (q (w 0x11bc04788a111a2 0x6ac107832502d2 0x13cc32380350102 0x141404384f709f6) (w 0x5400980430b76 0xba007c00f0012 0x44c1a9814509e6 0x2400a800f066e))) (q (q (w 0xda007c01505fe 0x24007801389ee 0x52007c015058a 0x13c401b402f858a) (w 0x10e26d8034806f 0x13a435e81f311a1 0x136c50882c30de6 0xbe40d7855b01be)) (q (w 0x13ec27b83270ff2 0x1414318832501e6 0xbc040808f002a 0x24016800f09e6) (w 0x5417f80090026 0x3e27280348013 0xac5010069 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,127557242003632),(2,2150148362716445149295238034014212),(4,121),(5,1139537714687410369),(6,16980386007),(7,16980230301),(8,6896281739662872597650482724659220),(9,1843413),(10,1671327),(11,10920940888539839766533),(12,15033172055),(13,59156649663194098976360092661241380869),(14,8782545832198088765692615363829798),(15,1071983720276959437),(16,9261337509272361762993),(18,70126220901799928511668391),(20,2040039),(21,8322211925),(24,566271067058450181240875810956071164878889),(25,5132068673491790788065318878486569),(26,1687756),(27,15101255893),(28,125732122491488924701327367),(30,70126184053351076303806663),(31,113260906135695),(33,15101182109),(42,13134536697924534214661),(43,65289779492336695667474577),(44,67),(46,869289846442696837),(55,15369674953),(56,15034138720),(57,130870057143776410199203876),(59,2109625644049759195789689912344598),(60,250090184470570409514183761951),(61,1072164276793168497290850508841),(62,7563953288127307718796),(63,426024),(67,16779108542),(69,626472017597895752167242039349),(76,136904567357655),(77,125907840344240),(81,7748474770410060284051),(82,124824616379946375282081811),(83,9002984002601856114836),(85,3984960646211910934569),(86,127008962683085),(87,127008962699471),(90,255046176679795873351960272937),(93,6715317451105015078933),(95,11474338740137988890665),(97,130855642464429),(98,137454926880940),(101,9076694405056833142919),(102,14295408692),(104,954848892909838389),(109,139104731373620),(114,1121464482708127808),(115,1121519467013898336),(116,1117010915222388856),(117,1071983717659230279),(118,31133049917338539434254367),(123,15385052987366054633508),(124,16710942784),(136,136904567357641),(137,12953575596),(141,2535563669436711720926666868187157),(142,136905708183753),(143,869298094659068061),(144,12483674284),(148,7563957791726800871560),(150,58337644381824382372290701),(155,11437229052819035906075),(156,1031443075682607240),(157,255046176606008894308208680980),(158,106115557081245),(160,16711983305),(161,31435797993682744155455493),(166,210469454010727376716709494813),(168,7282011520937694285564746496647209),(170,257522661221262924919569956886),(173,1607818055877165076),(176,136353871921272),(180,12953534641),(181,106115489849489),(184,139103322144852),(186,6267413136957765952360033013702676),(188,8301940144665397461127),(190,972888033719779473),(191,1126035162612236463),(192,15503728817),(201,119311306784854),(202,30528955996465790372356113),(204,16443416628),(208,774709854475821097),(212,767554863178799545422083964932),(213,138552828133500),(214,11437229051169969790983),(216,108202661339699891323461673),(217,69288118900976797830923147639467089926),(222,31133566480215799031472148),(225,1035923583015108649),(226,7084346957107567919145),(227,1116998272918396969),(233,14647106643980540108804),(235,9150598488138068787264),(236,11400556267444791484452),(241,1117016416471720056),(243,136354542624888),(244,128108607766600),(247,112163609108552),(248,1499188),(250,869298093988085920),(251,32038895686789422668677150),(253,968378385771675814),(254,26297272802364132197392413),(255,864795044049289269),(256,71947000835518941093781409164471451652),(261,136902620020800),(266,125359425880094),(267,127008761258182),(270,3726625148993387438100),(271,14362280022),(275,139103657705574),(278,9150598488138068394000),(280,886458763716739102561779728391),(285,16980582614),(286,4949472509238775234883043886080148),(287,13134568225872583925796),(288,16912449588),(289,7181353014),(290,16644710520),(292,515045321926098099812703469702),(293,257522057164172478927826223109),(295,127008694149296),(297,16644751446),(300,11363577191111229612061),(301,1878047777884643348),(302,14610298723676822274079),(305,11363757328498919055401),(306,2150098843603716459575852614696964),(309,9039760383413524357277),(310,138555176222816),(311,1031443075413639301),(321,1589817401732931613),(322,20771337624603474271036839723249606697),(324,15237474523479364001833),(326,1753174),(327,25692699261630871540932613),(328,136353469284472),(330,130855844028592),(331,1581096),(335,16980385985),(336,4990042280206309504225031604060308),(338,1139547059462455416),(339,609136927743874817037295599753),(343,13134536689678197006341),(348,1116958684795822145),(352,1044947826982265005),(353,9150598488138068492316),(356,1499176),(358,37782658488106155097006109),(359,138552693874844),(360,8486204891529061244949),(361,1099004218328064201),(362,968384431541878919),(363,11364063610107890933780),(367,15638257704),(369,125907840344228),(372,4612077878327770497053),(374,136354543009912),(376,1139547059529613432),(377,11363577188362450542621),(379,7084252354570109820981),(383,1581108),(395,255046176679795871702692831273),(401,99135754595081671299113028),(405,139104663568484),(408,11363757346091440709661),(409,9335169529258846961784),(412,16711860310),(420,136904633532470),(421,136353133355128),(423,1117009819066105956),(426,12819292332),(427,1117016416941883512),(428,3726634162791658364950),(429,93393320049403090404974596),(430,257522661737839316826474324009),(434,136347764326487),(436,16712015912),(437,31133049917338539434254358),(438,2039848),(441,11437445226701668032534),(446,30528587061577169355743252),(447,463926292795531337),(448,32039670540121858879045636),(449,1052281676603528315020660416529),(460,1040457422366900417),(462,7969898751339095310469),(464,11953940565911115702276),(468,255046176163273525740431646761),(471,3099179116718851145732),(472,2039860),(476,3136315823437887479837),(479,1540278906215915527),(482,188022327271443),(487,136354542321694),(490,26296534901074886576562205),(496,1035941177416278150),(497,614086265990512376832523165749),(507,139104932782281),(519,1135043453593067585),(524,15053020595190753755202),(532,16711983320),(533,16711983329),(534,15237474523478155927583),(547,11363649245956488470569),(552,136352394838070),(555,11437373174605322559519),(600,136904768676053),(602,127007351972033),(628,93997782959210404992327709),(645,250089580634849888059726635013),(652,13134545706772720951337),(662,1062977070777794724),(677,16980418748),(709,76473708774681275123818616),(710,127007083511974),(714,93091014645392451370721300),(718,1639370194458083372),(719,1639378441399271468),(731,107598198429891477224464425),(761,13208364209366676987945),(795,3800484190580992712745),(798,93997782959226897801060393),(806,136902083084342),(808,16710631478),(822,1751936540138848260),(825,1787965337157812228),(827,1751958533056086060),(833,3514653),(834,3547445),(841,1769972931565568044),(848,139104663568468),(857,16710983744),(862,3481897),(864,3547433),(867,1783483730447679532),(878,1139537714687410376),(883,139104864895072),(886,1013423178742210624),(904,886396201694690895436865437737),(913,14610298737421724516418),(918,3800421139085892427805),(934,3514721),(941,3481957),(958,1860053722890649650),(976,136353267941496),(987,1860034478551121942),(1042,9150233644883486449693),(1106,7379517371482253041727),(1114,1116972980930379896),(1161,1540287703248683081),(1165,3416421),(1166,3383639),(1167,3383607),(1168,11437373172956055117855),(1169,186922815889428),(1170,2150190453584585897409895756611588),(1172,8053588008),(1176,119305065365576),(1177,119305065463880),(1181,139104932921560),(1186,2548021),(1189,3416405),(1213,16040542380),(1222,3416373),(1232,3514709),(1236,3383655),(1243,136903425425460),(1245,136903425425462),(1246,16980435134),(1253,15089819494550180372486),(1255,1387141674270367780),(1260,3514711),(1263,89464348029142593159110694),(1264,1531270608053510173),(1272,3210102794234831880214),(1276,8412616117598292582454),(1286,11437373174605322436639),(1289,89464237222577360865640456),(1290,130857454641328),(1292,1121524414547656776),(1297,11437274089915827929119),(1300,47834460241940),(1337,1031448023216472260),(1339,9335169512215812751480),(1340,108202698242201285109932073),(1345,869298093987987615),(1352,11363649243207575085076),(1358,186922815889476),(1367,1022421581635739802),(1390,623995532539942390582289334420),(1392,139104597156028),(1399,186923084324932),(1400,1139547058992291960),(1409,136353469243512),(1412,1135017063770292289),(1415,1135032457134612545),(1417,1135007168165584950),(1418,2941239),(1434,11437445232199360462895),(1440,3210116308882340356127),(1455,9076770979996407218326),(1458,15200585535083281694728),(1462,11437445230550093045801),(1475,11363649245956354228265),(1476,11474329710398745780265),(1500,136905573990601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd2016c4fd0069 0x1c8a017c4fd01b6 0x69c07540478c76 0xbe313802e8093) (w 0x21c127856d0041 0x98a010c4730b76 0x7c01a404f84fa 0x137c01a401f8b76)) (q (w 0x16e0b6812880a3 0x121c25980cd014d 0xc2c17b405f8332 0x19e0c580f680c7) (w 0x1b605780ad0f41 0x1d60c5815b0a31 0x532040c4bb0131 0xb2443b408384aa))) (q (q (w 0xb40c08a14810b 0x138401a40898b76 0xc0c18986c6811b 0x24627e808c811f) (w 0x2bc2049c4fd0549 0x44158409989fa 0x1bac378845f1342 0xa0c179825b0a0e)) (q (w 0xe02008c0bd04fa 0x1794118853f0776 0x12644f08395071e 0x1bc43b186eb1342) (w 0x2f413e825b05e6 0x2c40ba82d6813f 0x64c243861915ba 0x24c4888315093a)))) (q (q (q (w 0x23cc27f88050296 0x34c5af40a18fca 0xea427483b706e6 0x24a40d780a111fa) (w 0x64c0498911062a 0x223c46487e5093a 0x2863138877120a 0xbec18a854b1221)) (q (w 0x6bc2ae88fd013e 0x236405e8929037a 0x1f9448489050142 0x2362050c8771192) (w 0x87447e40a78126 0x123405e800b0153 0x223c46487e5014e 0x1ac03482648017))) (q (q (w 0x2b62388294814f 0x2be02980a71425 0x42c05780ad0f85 0x242409381230212) (w 0x1a0c37486bd1166 0x52c18a84470dd6 0x21c0618112815b 0x2b40588add0bde)) (q (w 0x13fc27e8805006a 0x1b447e85bb0302 0x1f9424e84870326 0x222036c91111e6) (w 0x236416688fd0ace 0x24a4005891100da 0x23243f288770142 0x13cc44782c5111e))))) (q (q (q (q (w 0x198c04989108017 0x201419f801080db 0xc240ab890909fe 0x2c03688d91192) (w 0x13cc47940118fca 0x2a008c9050022 0xc8a050c8f300da 0x4404240ad88be)) (q (w 0x25c2e7852c815f 0x1f0c003803b0342 0x7ec231803f0386 0xa2c21b843d0a0e) (w 0x3140908a77048a 0x13fc27e864306aa 0xa4404e40078b42 0xfe23185068077))) (q (q (w 0xee08081030075 0x12b432d80cb07c1 0x14c404586070c0a 0x18bc01a84370866) (w 0x152c2d084fd01e2 0x89401f87c30076 0x7fc00382210456 0xd8427e832b0a96)) (q (w 0xa0c008887702ae 0x2bc482813b11fa 0x2c18488f31192 0x1f9405088d9017a) (w 0x1e00588f3081e 0x58419b80831429 0x24c2dd89bd11b2 0x1f944798157000e)))) (q (q (q (w 0x23cc005840f0016 0x4600382df010a 0x236436e80bd0151 0x1c46487e50126) (w 0x2c479840f0022 0x1d8c388400789e6 0x2db40d681b30686 0x155c18a85990b36)) (q (w 0x201448880ab09d2 0x1bc27f809311fa 0x1c1f287e5091a 0x8c0d0400b84fa) (w 0x1e8416082e30272 0x6f447e857509fa 0x21dc00588d9017a 0x1f944478929058a))) (q (q (w 0x2e48280070972 0x1b6c339806904c1 0xdbc10686930d8e 0xcfc0858109036a) (w 0x9f459a8309026e 0x1a0c3818123024e 0x1b94375898d123e 0x1b446c80bd04b2)) (q (w 0x55c18489091166 0x13fc40280850fca 0x46479800b120a 0x26c03282250389) (w 0x8e09c82e30a96 0x249433b825713bd 0x167c08581090ed6 0x8fc09181270436)))))) (q (q (q (q (q (w 0xe6c35e875b0d06 0x165403a86e90dd6 0x8c47e818b0aae 0x192432185a702fe) (w 0xc241b089091166 0x236420780bd084e 0x201458187a100da 0x189c00884ff09fa)) (q (w 0x1f94482800b02ae 0x2e47980070972 0x16343028b030049 0x462b683d1042e) (w 0x1e27980070016 0x9dc005c05b02c1 0x1d3428340238206 0x960a784630dea))) (q (q (w 0x74402781890009 0x141c3a886c10d0a 0x2db41b981ad01aa 0x14c231814f004a) (w 0x9613e81af0aba 0x127401280230f85 0x21dc27f88051212 0x1c04c8911058a)) (q (w 0xfe27081608077 0x15e150848b00ad 0x2a02dc0fd0015 0x9dc02d805701f6) (w 0x244401d80250f86 0x201416288770132 0x5bc494862709fe 0x1c484849d111e)))) (q (q (q (w 0x103a005c8c9120a 0x103a012c0070132 0x94005403b89c6 0x4e447e400b91e6) (w 0x21dc05880fd037a 0x25ea02bc4b9058a 0xa9c0b48a150582 0x41445a848b0146)) (q (w 0xe743d0805705aa 0x12e4494890509fa 0x2364447862702de 0x15e00580070122) (w 0x18431e826f11f9 0x15c06980e906e6 0xb1443b809111b2 0x2414003888f1252))) (q (q (w 0x23ca005c00b0972 0x78a005c00b004a 0x2e003800b09e2 0x9647980251251) (w 0x12742b180670061 0xc647988c9004a 0x1a02bc099000d 0x3a4082403f807e)) (q (w 0x7d4509805d0096 0x1f0c17d811b0046 0x7644e786bb0162 0x62c033821d032a) (w 0x2242a8856711fa 0xfc46c84510302 0x1c0b7800b1212 0x13fc44780571222))))) (q (q (q (q (w 0x8e46488f3004a 0x8c479803b000d 0x198c36e8910800f 0x1c46c803111fa) (w 0x13cc01188f30016 0x21ba003c00b0022 0xe5c125400b8596 0x8e27e80508023)) (q (w 0x241a008c01106b5 0x13f411e40258cc6 0x183c24384bb0192 0x2c4008829a8063) (w 0x9f40188add00c6 0x2184448818b0a1e 0xb6c43f8889110e 0x183c24380290976))) (q (q (w 0x2fc51140118596 0x198c0d7880711fe 0xee0128b130063 0x8c2a883690022) (w 0x10a427f82cb0962 0x4628280290976 0x1d7c3b1807b0c99 0x221c2aa85b700ce)) (q (w 0x21fc444888b1102 0x3a01fc2db0052 0x874168802509fa 0xa446188d311ee) (w 0xdb42148011007e 0x27c3ee400f8976 0x9646088f911a2 0x16d401281510be5)))) (q (q (q (w 0x139457082fb0116 0x24ec01a84330aa2 0x188c30584fd0c86 0xc2012c1af0852) (w 0xfc16d802509fe 0x12ec1b684290022 0x109c0164025801e 0x272c0568aef0832)) (q (w 0x1d7401c871b1342 0x15742db818b00ce 0x219c437821d13f2 0x12ec1b6842900b2) (w 0x26ec24e8243001e 0x2db2007c011004a 0x21b419f830b1712 0x9b447680e7110a))) (q (q (w 0x13fc01180370ffa 0x12ec1b6802905b6 0x13cc44240118596 0xa427988ec8047) (w 0x87405e87da804b 0x22fc07388cf09ca 0x4427e800d006a 0x23aa006c4bb06da)) (q (w 0xb625d842909e6 0x1d6c0a180551175 0x9f422386e906b6 0x21b2018c5570a1e) (w 0xc2c016803109e6 0x8c012800d04da 0xdb4165800f0022 0x2dc002400d85b6))))))) (q (q (q (q (q (q (w 0xd740a1859b06e6 0x18f40de827d035a 0x1fc42ab850f0156 0x222c443888110c2) (w 0x1601480e51112 0x3e0d7863d1445 0x39c46787fd10da 0x1401d84f311da)) (q (w 0xdb425882cb09fe 0xf941fb857d0852 0xa425d82db001a 0x239a002c49d000e) (w 0x232003c00506ca 0xc046400d8a02 0x9f40d781548023 0x1edc02484a68047))) (q (q (w 0x23f45c386e5123a 0x24141cc85bb06a6 0xb1443b827d06d6 0x9600288e71192) (w 0x129c0d3833701d5 0x247c48e87b71242 0x16ec47e8b870dca 0x9f41b589050732)) (q (w 0x2014464800511ce 0x961628877004a 0xef42ae802308a1 0x8e00288e71192) (w 0x1e82016c34f11b1 0x273c47e818305c6 0xdcc378898d088e 0xc628082c510ee)))) (q (q (q (w 0xb201ac4b50695 0x1b944f8844708f6 0x14473842d035e 0xc4012402d84fa) (w 0xc60128035120a 0x60425a80030f41 0x21dc016890503d2 0xc440283e5058a)) (q (w 0xe4478929004a 0xef42ae828916c9 0x141a012c46300a6 0x176c22e8471104a) (w 0x194c00685970fca 0x7643a6879f11b2 0x158c22386eb0d0a 0x23f431c834b0316))) (q (q (w 0x16ec0c08399010e 0xb61a980051192 0x167405680470ca5 0x109c1a540318742) (w 0x2424459848d0062 0x54096807c8063 0x236405e87e5027a 0x19cc385876b0062)) (q (w 0x13c0b580170cda 0x1b9438c87c305ae 0x941d487990d72 0xef42ae81af0512) (w 0x22cc464802d120a 0x38406c892901a6 0x21dc06f880502ce 0x144738003058a))))) (q (q (q (q (w 0x29e200bc007111e 0x192c4d4877d093e 0x2ac28785570dca 0x4ba016c27d088e) (w 0x6840138115018e 0xb8c160816906ee 0xba43f287a10136 0x23f4037857511b2)) (q (w 0xd42808905005a 0x20140b38007002e 0xb1443b827d01be 0xc447800511ce) (w 0x9448240039252 0x2a0c0b581810f86 0x128c15783ae802f 0x276454883c5077e))) (q (q (w 0x1bc437a898d1236 0x23f419b82b31682 0x24140c0839906f2 0x5c40280df0046) (w 0xa5c162887704fa 0x1c18a87e502de 0x223c00288e71192 0x27c200bc00305f6)) (q (w 0xdca011ca290236 0x42012c711162a 0x9448281e90302 0x23f4006880501be) (w 0xa5c1f288e700de 0x3600282c510ee 0xa141a582d311f9 0x4541358aaf120a)))) (q (q (q (w 0x242408f8353006a 0x21dc14b800511ce 0x8a008c88f058a 0x11ec008880501be) (w 0x21dc13e800d11b2 0xc4c3f28297058a 0x5c00383150606 0x2424447800305f6)) (q (w 0xcca001c00511ce 0x1234350858b0c52 0x239c15c8002800f 0x134c1764003800a) (w 0x4600188f3001b 0x239c00883e311b1 0x24a4002800311e6 0x128a00bc2c910ee))) (q (q (w 0x87405b82010e7e 0x24141cc88fd0316 0xa3c015890906d6 0x11ec43b827d1192) (w 0x14473801111b2 0x37c1e74023802e 0x239c43b8023004b 0x71c00188f3000a)) (q (w 0x1cb446c4023802e 0x1f9400288e70022 0xbc2008c8c9120a 0x13dc4794007800e) (w 0xd5c46c40278006 0x9c00f88fd059a 0x232400188f3002e 0x8c00389110fca)))))) (q (q (q (q (q (w 0x23cc0f38011000a 0x29c09340078006 0x247c0528683056a 0x7f437286eb0686) (w 0x236423d80bd0662 0xa7c4888013062a 0x9f406f83d5111e 0x239c48488b310ee)) (q (w 0xc4798017000a 0xdcc4824011828e 0x954372824f123e 0x21dc00880df0662) (w 0x201400b800511ce 0xc479800709f6 0x7c01e8a728023 0x8e27b84c70aea))) (q (q (w 0x134482855703a9 0x97419b86730042 0xb14447825f06de 0x49c091806b0212) (w 0x263435e86830e06 0x142c15186e90dd6 0x4401188fd0316 0xc5421b847b017a)) (q (w 0x4c48882ed11b2 0x242445981470dce 0x201400b800511ce 0xc479800709f6) (w 0x1140bc40118fca 0x10dc124817d01a2 0x1b9c16782ed087a 0x1f0c0328177001a)))) (q (q (q (w 0x13ec23984c70022 0x79c00188f3000e 0x221a001c00311e6 0xb6c440400785b6) (w 0x5e13e80ec8023 0x5c010c2db0fe1 0x131408888d08047 0x141138906804f)) (q (w 0x21e2016c0030052 0x7bc45240318476 0xb6331802c806b 0xa4469811d1185) (w 0xe633181aa806f 0x7da01dc36d0005 0xc5c10c876900e6 0x62c1d480ab0362))) (q (q (w 0x2184003827d002e 0xb6c26182cb0852 0x1acc07c855d077a 0xc002821f0022) (w 0xb6016803d8076 0x1ffc58784df0029 0x1410f886f002e 0xb426184290596)) (q (w 0xfe001803b007a 0xfc05a86630061 0xc002821f0596 0xb6016803b007a) (w 0xf4016823b0071 0xca016c0050006 0x219c32184df006a 0x21fc46082cb1612))))) (q (q (q (q (w 0x187c2148bb9006e 0x24c400182db0c1e 0x6a018c03b005a 0x1ba41ad875f0d7a) (w 0x155c18589cf003a 0x24ec46881ab0316 0x28644dd81af0852 0xc444088d311aa)) (q (w 0xb416d89310076 0x1410f80030052 0x764a284568037 0xa447b80791001) (w 0xb6002821f0006 0x1400d801300e1 0x2d421488d08027 0xa446989bb0022))) (q (q (w 0xdb42648005043e 0x743fc40318006 0x22ec01384fb088e 0x5c4136830b0062) (w 0x4c00889bb06da 0x87c001801b00e2 0xdfc0034011800a 0x168c00a401381f2)) (q (w 0x2a740c1838d0a5a 0x8c4c6894b139e 0xc07c80130ae6 0x1410f80110076) (w 0x11ec39c89128027 0x1cc39f8912802b 0x4c491808f0532 0xdac0e980151296)))) (q (q (q (w 0xc35980f90aba 0x11ec147802b00b2 0xec13e8005043e 0xac33180138022) (w 0x560088005043e 0x198c00a86510005 0x1410f80110056 0xc0098650802b)) (q (w 0xa421488f68027 0x10ac001401b8006 0x854002801500e2 0x132410f801b002e) (w 0x5403880030076 0x13dc0214017800a 0x87405a82d10037 0xec0018029002e))) (q (q (w 0x44009801500e2 0xd22009c005043e 0x5e00180130052 0x132400984290015) (w 0x1400a80710006 0x4401d80170c6e 0x1c2005c005043e 0x50400340138cc6)) (q (w 0x1e001800b0416 0xb2c433814110dd 0x643318006802b 0x44002821f0056) (w 0xec142864c800f 0x4401586b301f2 0x1410f800305b6 0xac00c8663000e)))))))) (q (q (q (q (q (w 0x1e002821f0022 0x27c427c80df0041 0x6bc17487cf0dda 0x3e4165886104fa) (w 0x87c008847b0056 0xc1b682db000a 0xb44384017800e 0xdb401484fb0596)) (q (w 0x4401580170616 0x13242148005043e 0x1f7200cc003000e 0x3e1dc87c7001e) (w 0x3c00a80bb06f9 0x6400d84fb0596 0xdb400b830b0852 0x11ec00580070992))) (q (q (w 0x87c00180110056 0x7a001c009000a 0xc1d8400589ee 0x2e001802e800f) (w 0xa32007c0030482 0xc00782410002 0x46001807e8003 0xc10f805f02c1)) (q (w 0x3424e8012802b 0xc17f888f0002 0x1da006c009002a 0x6bc1b585e70bd2) (w 0xec40064013877a 0x198c120400d8006 0x2e001828d0016 0x5600482ff111d)))) (q (q (q (w 0x2415c80030016 0x26da005c003002a 0x2a00ac003001a 0xac19c400b800e) (w 0x5400488d8802f 0xc0f84015801a 0xe00182fe8033 0x23ca00dc00911e5)) (q (w 0x2c03880090102 0x95404d82ec803b 0xb0c187814906de 0x283448f870103ce) (w 0x1c27d8805067e 0x94009401f801a 0x7c00388c90aba 0x13cc004821f035e))) (q (q (w 0x60008011003a 0x13cc000800703ad 0x60068003003a 0x2c47680290035) (w 0x14482400b8002 0x2400580070002 0x2400388768003 0x5c17840018002)) (q (w 0x6400040058356 0x239c331800e8003 0xae400488f3111e 0x2e00488f3111e) (w 0x61c1c1400f89e6 0x1c1448f81a90b36 0x97c285836f0e02 0x4600a8011061e))))) (q (q (q (w 0x92404a804102f9 0xb3c176843d086e 0x44116817700ca 0xb0c19f80df0292) (w 0x24cc27d81e7100a 0x1428288fd1212 0x21dc129847b05e2 0x3400488c908e6)) (q (w 0xd62002c001002a 0x23f427d880501be 0x400a847b0012 0x2c4478877000a) (w 0x64004800f04a6 0x3000e 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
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
  intro h12 h28 h44 h58 h59 h64 h76 h81 h92 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u109 := (R u111 (R u110 (R u101 Z2304 101) 110) 111)
  have u46 := (R u110 Z2329 110)
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3974,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),Z1866,(R u121 Z2940 121)⟩,⟨⟨(R Z349 u69 69),Z4068,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),(R u57 Z2076 57),Z3335⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4148,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,Z1506,(R u127 (R u111 Z2428 111) 127),Z3614⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),(R u120 Z2692 120),Z3841⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4006,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u101 Z1894 101),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z408 1),Z4086,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1313 u58 58),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3456⟩,⟨Z677,Z1533,(R Z2563 u58 58),Z3661⟩,⟨(R Z930 u81 81),Z1737,(R u120 Z2790 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4031,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1145 21),Z1958,(R Z3129 u63 63)⟩,⟨⟨(R Z480 u12 12),Z4106,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u92 Z1421 92),(R u76 Z2264 76),Z3515⟩,⟨(R Z750 u47 47),Z1561,(R Z2619 u59 59),Z3733⟩,⟨(R Z983 u81 81),Z1775,(R u127 (R u120 Z2840 120) 127),Z3913⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4050,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1205 u56 56),Z2022,(R u64 Z3277 64)⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,Z1447,(R u110 Z2373 110),Z3559⟩,⟨Z805,Z1606,Z2662,Z3784⟩,⟨Z1027,Z1814,(R u57 Z2923 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3981,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z1870,(R u121 Z2945 121)⟩,⟨⟨Z360,Z4072,Z360,Z360⟩,(R u121 Z1268 121),(R u121 Z2100 121),Z3351⟩,⟨⟨Z619,Z4156,Z619,Z619⟩,Z1512,(R u111 (R u110 Z2462 110) 111),Z3620⟩,⟨Z897,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4018,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R u37 Z1906 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R u111 Z2201 111),Z3467⟩,⟨Z700,Z1540,Z2588,Z3696⟩,⟨Z941,Z1753,(R u120 Z2794 120),Z3896⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,(R u85 Z1158 85),(R u37 Z1970 37),Z3158⟩,⟨⟨(R u76 Z498 76),Z4111,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u92 (R u76 Z1428 76) 92),(R u76 Z2268 76),Z3522⟩,⟨Z780,(R Z1577 u63 63),Z2642,Z3758⟩,⟨Z990,Z1788,(R u127 Z2850 127),Z3941⟩⟩,⟨⟨⟨Z258,Z4054,Z258,Z258⟩,(R u120 Z1217 120),(R u120 Z2045 120),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R u76 Z542 76),Z4131,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u21 Z1461 21),(R u110 (R Z2377 u109 109) 110),Z3568⟩,⟨(R u76 Z810 76),(R u64 Z1621 64),Z2675,Z3792⟩,⟨Z1038,Z1822,(R u57 Z2928 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3989,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),(R u37 Z1879 37),(R u121 Z2976 121)⟩,⟨⟨Z377,Z4077,Z377,Z377⟩,Z1288,(R (R Z2139 u44 44) u46 46),Z3399⟩,⟨⟨(R Z644 u5 5),Z4165,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1517,Z2511,Z3639⟩,⟨Z903,Z1724,(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4022,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1130 21),(R u101 Z1932 101),Z3052⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,(R (R Z1363 u28 28) u59 59),Z2252,Z3491⟩,⟨Z724,Z1545,Z2592,Z3712⟩,⟨Z946,Z1760,Z2799,Z3902⟩⟩,⟨⟨⟨Z157,Z4040,Z157,Z157⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R u64 Z3173 64)⟩,⟨⟨Z510,Z4116,Z510,Z510⟩,(R u92 Z1433 92),(R (R Z2299 u46 46) u47 47),Z3531⟩,⟨Z787,(R u127 Z1588 127),Z2647,Z3764⟩,⟨(R Z1013 u28 28),Z1799,(R u120 Z2895 120),Z3947⟩⟩,⟨⟨⟨Z285,Z4058,Z285,Z285⟩,(R u120 Z1223 120),(R u120 Z2053 120),Z3319⟩,⟨⟨(R u76 Z548 76),Z4136,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1475 85),(R u111 Z2413 111),Z3574⟩,⟨(R u76 Z816 76),(R u92 Z1633 92),Z2681,Z3818⟩,⟨(R u21 Z1049 21),(R Z1843 u44 44),(R u121 Z2932 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3997,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2980 121)⟩,⟨⟨Z403,Z4082,Z403,Z403⟩,Z1305,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3424⟩,⟨(R (R Z666 u69 69) u109 109),Z1524,Z2551,Z3652⟩,⟨Z924,Z1729,Z2770,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),(R u101 Z1937 101),Z3105⟩,⟨⟨Z476,Z4100,Z476,Z476⟩,(R Z1367 u59 59),(R u76 Z2258 76),Z3508⟩,⟨Z741,Z1554,Z2610,Z3718⟩,⟨Z969,Z1770,(R (R Z2830 u56 56) u63 63),Z3907⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4044,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1188,(R u111 (R u101 Z1998 101) 111),(R Z3206 u128 128)⟩,⟨⟨Z528,Z4121,Z528,Z528⟩,(R u92 Z1438 92),(R u110 Z2369 110),Z3545⟩,⟨(R Z798 u12 12),(R u127 Z1597 127),Z2655,Z3776⟩,⟨(R u92 Z1020 92),Z1809,(R u120 Z2908 120),Z3951⟩⟩,⟨⟨⟨Z305,Z4063,Z305,Z305⟩,Z1229,Z2064,Z3325⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4142,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1496,(R u111 Z2417 111),Z3604⟩,⟨(R u76 Z822 76),(R Z1656 u128 128),Z2687,Z3825⟩,⟨(R u85 Z1060 85),Z1854,(R u121 Z2936 121),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1073 85),Z1867,(R u121 Z2941 121)⟩,⟨⟨(R Z350 u69 69),Z4069,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u57 Z1248 57),(R u57 Z2080 57),Z3337⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4149,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,Z1507,(R u111 (R Z2430 u109 109) 111),Z3615⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),Z2697,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4011,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R u101 Z1896 101),(R u121 Z3028 121)⟩,⟨⟨(R u1 Z420 1),Z4087,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3458⟩,⟨(R Z694 u46 46),Z1536,(R Z2565 u58 58),Z3665⟩,⟨(R Z932 u81 81),Z1750,(R u120 Z2791 120),Z3887⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1154,(R u37 Z1959 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z481 u12 12),Z4107,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u92 (R u76 Z1423 76) 92),(R u76 Z2265 76),Z3517⟩,⟨Z771,Z1565,Z2630,Z3735⟩,⟨(R Z984 u81 81),Z1782,(R u127 (R u120 Z2841 120) 127),Z3915⟩⟩,⟨⟨⟨Z183,Z4051,Z183,Z183⟩,(R Z1206 u56 56),Z2029,(R u64 Z3280 64)⟩,⟨⟨(R Z533 u12 12),Z4127,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u21 Z1449 21),(R u110 Z2374 110),Z3560⟩,⟨Z806,Z1608,Z2663,Z3786⟩,⟨(R u92 Z1029 92),Z1817,(R u57 Z2925 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1078 21),(R u37 Z1873 37),(R u121 Z2973 121)⟩,⟨⟨Z366,Z4073,Z366,Z366⟩,(R u121 Z1274 121),(R u121 Z2106 121),Z3375⟩,⟨⟨Z621,Z4157,Z621,Z621⟩,Z1513,(R u111 (R u110 Z2463 110) 111),Z3632⟩,⟨Z898,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4019,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),(R u37 Z1908 37),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z449 65),Z4091,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1353,(R u111 Z2214 111),Z3470⟩,⟨(R u110 Z704 110),Z1541,Z2589,Z3707⟩,⟨Z943,Z1754,(R u120 Z2795 120),Z3897⟩⟩,⟨⟨⟨Z141,Z4037,Z141,Z141⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R u64 Z3160 64)⟩,⟨⟨(R u76 Z500 76),Z4112,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u92 (R u76 Z1430 76) 92),(R u76 Z2269 76),Z3524⟩,⟨Z781,(R u127 Z1583 127),Z2644,Z3759⟩,⟨Z992,Z1791,(R u120 Z2886 120),Z3943⟩⟩,⟨⟨⟨Z261,Z4055,Z261,Z261⟩,(R u120 Z1218 120),(R u120 Z2047 120),(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨(R u76 Z543 76),Z4133,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u21 Z1462 21),(R u110 (R Z2378 u109 109) 110),Z3569⟩,⟨Z811,(R u64 Z1622 64),(R u120 Z2678 120),Z3810⟩,⟨(R u21 Z1044 21),Z1825,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3990,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1082 21),(R u37 Z1880 37),(R u121 Z2977 121)⟩,⟨⟨Z400,Z4079,Z400,Z400⟩,Z1293,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3401⟩,⟨Z645,Z1518,(R u121 Z2516 121),Z3641⟩,⟨Z906,Z1726,(R u101 (R u85 Z2745 85) 101),Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4023,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1131 21),(R u110 (R u101 Z1933 101) 110),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z465,Z4097,Z465,Z465⟩,(R (R Z1364 u28 28) u59 59),(R u76 Z2253 76),Z3495⟩,⟨Z730,Z1546,Z2593,Z3713⟩,⟨Z954,Z1761,Z2804,Z3903⟩⟩,⟨⟨⟨Z160,Z4041,Z160,Z160⟩,Z1180,(R u101 Z1988 101),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,(R u92 (R u76 Z1434 76) 92),(R u110 Z2366 110),Z3534⟩,⟨Z791,(R u127 Z1589 127),Z2649,Z3773⟩,⟨(R Z1014 u28 28),Z1800,(R u120 Z2898 120),Z3948⟩⟩,⟨⟨⟨Z286,Z4059,Z286,Z286⟩,(R u120 Z1226 120),(R u120 Z2054 120),Z3321⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,(R u85 Z1481 85),(R u127 (R u111 Z2414 111) 127),Z3577⟩,⟨Z817,(R u92 Z1637 92),(R u120 Z2684 120),Z3820⟩,⟨(R u21 Z1050 21),(R Z1844 u44 44),(R u121 Z2933 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1086 21),(R u101 Z1889 101),(R u121 Z2981 121)⟩,⟨⟨Z404,Z4083,Z404,Z404⟩,(R (R Z1310 u28 28) u58 58),Z2167,Z3427⟩,⟨(R (R Z668 u69 69) u109 109),Z1527,Z2557,Z3653⟩,⟨Z925,Z1732,Z2771,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),(R u110 (R u101 Z1939 101) 110),(R u57 Z3111 57)⟩,⟨⟨Z477,Z4103,Z477,Z477⟩,(R u92 Z1368 92),(R u76 Z2259 76),Z3509⟩,⟨(R Z747 u47 47),Z1556,(R Z2615 u59 59),Z3721⟩,⟨Z980,Z1771,(R u127 (R u120 Z2837 120) 127),Z3908⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4045,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1193,(R u111 (R u101 Z1999 101) 111),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z529,Z4122,Z529,Z529⟩,(R u92 (R u76 Z1439 76) 92),(R u110 Z2370 110),Z3546⟩,⟨(R Z800 u12 12),(R u127 Z1598 127),Z2656,Z3780⟩,⟨Z1022,Z1810,(R (R u120 Z2909 120) u128 128),Z3952⟩⟩,⟨⟨⟨Z308,Z4065,Z308,Z308⟩,Z1235,(R u57 Z2067 57),Z3327⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4143,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1500,(R u127 (R u111 Z2418 111) 127),Z3609⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,Z2689,Z3830⟩,⟨(R u85 Z1062 85),Z1855,(R u121 Z2937 121),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1868,(R u121 Z2942 121)⟩,⟨⟨(R Z352 u69 69),Z4070,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),(R u57 Z2083 57),Z3339⟩,⟨⟨(R u76 Z613 76),Z4151,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1510,Z2435,Z3617⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),Z2700,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4013,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),(R (R u101 (R Z1904 u69 69) 101) u109 109),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z429,Z4088,Z429,Z429⟩,(R u92 Z1325 92),(R (R Z2194 u44 44) u59 59),Z3462⟩,⟨(R Z695 u46 46),Z1537,(R Z2567 u58 58),Z3668⟩,⟨(R Z933 u81 81),Z1751,(R u120 Z2792 120),Z3888⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4034,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z489 76),Z4108,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 (R u76 Z1426 76) 92),Z2266,Z3519⟩,⟨Z777,Z1570,Z2639,Z3739⟩,⟨(R Z985 u81 81),Z1785,(R u120 Z2842 120),Z3916⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4052,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u120 Z1215 120),(R Z2034 u56 56),(R u64 Z3283 64)⟩,⟨⟨(R Z534 u12 12),Z4128,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u21 Z1452 21),(R u110 Z2375 110),Z3563⟩,⟨(R u76 Z808 76),(R u64 Z1610 64),Z2667,Z3789⟩,⟨(R u92 Z1030 92),Z1818,(R u57 Z2926 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1079 21),(R u37 Z1875 37),(R u121 Z2974 121)⟩,⟨⟨Z370,Z4074,Z370,Z370⟩,(R u121 Z1280 121),Z2117,Z3385⟩,⟨⟨Z622,Z4158,Z622,Z622⟩,Z1514,Z2488,Z3635⟩,⟨Z899,Z1712,(R u37 (R u21 Z2720 21) 37),Z3863⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,Z1128,(R u37 Z1911 37),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z450 65),Z4092,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1355,Z2220,Z3471⟩,⟨Z705,Z1542,Z2590,Z3708⟩,⟨Z944,Z1755,Z2796,Z3898⟩⟩,⟨⟨⟨Z147,Z4038,Z147,Z147⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R u64 Z3162 64)⟩,⟨⟨(R u76 Z501 76),Z4114,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u92 Z1431 92),Z2270,Z3525⟩,⟨Z785,(R u127 Z1586 127),Z2645,Z3762⟩,⟨Z1001,Z1797,(R u120 Z2889 120),Z3945⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4056,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1221 120),(R u120 Z2049 120),Z3317⟩,⟨⟨(R u76 Z545 76),Z4134,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u21 Z1464 21),(R u110 (R Z2379 u109 109) 110),Z3570⟩,⟨(R u76 Z814 76),(R u64 Z1626 64),(R u120 Z2679 120),Z3813⟩,⟨(R u21 Z1045 21),(R Z1839 u44 44),(R u121 Z2930 121),Z3964⟩⟩⟩,⟨⟨⟨⟨Z35,Z3993,Z35,Z35⟩,(R u21 Z1083 21),(R u37 Z1882 37),(R u121 Z2978 121)⟩,⟨⟨Z401,Z4080,Z401,Z401⟩,Z1294,(R (R Z2141 u44 44) u58 58),Z3412⟩,⟨Z647,Z1519,(R Z2537 u81 81),Z3644⟩,⟨Z908,Z1727,(R u101 (R u85 Z2746 85) 101),Z3871⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1132 21),(R u101 Z1934 101),(R u92 Z3093 92)⟩,⟨⟨Z466,Z4098,Z466,Z466⟩,(R (R Z1365 u28 28) u59 59),(R u76 Z2256 76),Z3500⟩,⟨Z735,Z1547,Z2594,Z3715⟩,⟨Z956,Z1763,Z2806,Z3904⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4042,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1182,(R u111 (R u101 Z1995 101) 111),(R u110 Z3194 110)⟩,⟨⟨Z524,Z4118,Z524,Z524⟩,(R u92 (R u76 Z1436 76) 92),(R u110 Z2367 110),Z3536⟩,⟨Z792,(R u127 Z1592 127),Z2650,Z3774⟩,⟨(R Z1015 u28 28),Z1801,(R (R u120 Z2906 120) u128 128),Z3949⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,(R u120 Z1227 120),(R u120 Z2056 120),Z3322⟩,⟨⟨Z555,Z4139,Z555,Z555⟩,(R u85 Z1490 85),(R u111 Z2415 111),Z3578⟩,⟨(R u76 Z820 76),(R u92 Z1638 92),(R u120 Z2685 120),Z3821⟩,⟨(R u21 Z1057 21),Z1845,(R u121 Z2934 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4001,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1102,(R u101 Z1890 101),(R u121 Z2982 121)⟩,⟨⟨Z405,Z4084,Z405,Z405⟩,(R (R Z1311 u28 28) u58 58),Z2170,Z3445⟩,⟨(R (R Z669 u69 69) u109 109),Z1529,Z2560,Z3656⟩,⟨Z927,Z1734,(R Z2776 u56 56),Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1143 21),(R u110 (R u101 Z1940 101) 110),(R u57 Z3112 57)⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,(R u92 Z1372 92),(R u76 Z2262 76),Z3512⟩,⟨(R Z748 u47 47),Z1558,(R Z2616 u59 59),Z3722⟩,⟨Z981,Z1773,(R u120 Z2838 120),Z3909⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4047,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1194,Z2011,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z530,Z4124,Z530,Z530⟩,(R u92 (R u76 Z1440 76) 92),(R u110 Z2371 110),Z3547⟩,⟨(R Z803 u12 12),(R u127 Z1599 127),Z2657,Z3782⟩,⟨(R u92 Z1023 92),Z1811,(R (R u120 Z2910 120) u128 128),Z3953⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4066,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1239 57),(R u57 Z2070 57),Z3328⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4145,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1501,(R u127 (R u111 Z2425 111) 127),Z3610⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),(R u120 Z2690 120),Z3833⟩,⟨(R u85 Z1064 85),Z1857,(R u121 Z2938 121),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3979,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z1869,(R u121 Z2943 121)⟩,⟨⟨Z353,Z4071,Z353,Z353⟩,Z1256,(R u121 Z2093 121),Z3341⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,Z1511,(R (R (R Z2457 u44 44) u46 46) u47 47),Z3619⟩,⟨Z896,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1108 85),Z1905,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R u65 Z437 65),Z4089,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1339,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3465⟩,⟨(R Z697 u46 46),Z1539,Z2570,Z3670⟩,⟨Z936,Z1752,(R u120 Z2793 120),Z3892⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4035,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),(R u37 Z1962 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u76 Z496 76),Z4109,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 Z1427 92),(R u76 Z2267 76),Z3521⟩,⟨Z779,(R Z1575 u63 63),Z2641,Z3756⟩,⟨Z989,Z1787,(R u127 Z2849 127),Z3940⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4053,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1216,(R u120 Z2043 120),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R Z536 u12 12),Z4130,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u21 Z1456 21),(R u110 (R Z2376 u109 109) 110),Z3564⟩,⟨(R u76 Z809 76),(R u64 Z1615 64),(R u120 Z2674 120),Z3791⟩,⟨(R u92 Z1035 92),Z1819,(R u57 Z2927 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u37 Z1876 37),(R u121 Z2975 121)⟩,⟨⟨Z372,Z4076,Z372,Z372⟩,(R Z1282 u81 81),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3388⟩,⟨⟨(R Z643 u5 5),Z4159,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1516,(R u57 Z2490 57),Z3637⟩,⟨Z901,Z1723,(R u101 (R u85 Z2736 85) 101),Z3864⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4021,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R u37 Z1912 37),(R u121 Z3041 121)⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,Z1358,Z2250,Z3488⟩,⟨Z718,Z1544,Z2591,Z3710⟩,⟨Z945,Z1758,Z2797,Z3901⟩⟩,⟨⟨⟨Z151,Z4039,Z151,Z151⟩,(R u85 Z1167 85),(R u111 (R u101 Z1986 101) 111),Z3167⟩,⟨⟨Z505,Z4115,Z505,Z505⟩,(R u92 (R u76 Z1432 76) 92),(R u37 Z2296 37),Z3528⟩,⟨Z786,Z1587,Z2646,Z3763⟩,⟨(R Z1011 u28 28),Z1798,(R u120 Z2892 120),Z3946⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4057,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1222,(R u120 Z2051 120),Z3318⟩,⟨⟨(R u76 Z547 76),Z4135,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1467 21),(R u110 (R Z2380 u109 109) 110),Z3572⟩,⟨(R u76 Z815 76),(R Z1627 u28 28),(R u120 Z2680 120),Z3817⟩,⟨(R u21 Z1046 21),(R Z1842 u44 44),(R u121 Z2931 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3995,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1084 21),(R u37 Z1885 37),(R u121 Z2979 121)⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,Z1296,(R (R Z2142 u46 46) u58 58),Z3417⟩,⟨Z650,Z1520,Z2541,Z3651⟩,⟨Z922,Z1728,Z2753,Z3872⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4025,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1133 21),(R u110 (R u101 Z1936 101) 110),(R Z3099 u128 128)⟩,⟨⟨Z469,Z4099,Z469,Z469⟩,(R (R Z1366 u28 28) u59 59),Z2257,Z3506⟩,⟨Z736,Z1553,Z2604,Z3716⟩,⟨Z962,Z1765,(R (R Z2827 u56 56) u63 63),Z3905⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4043,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1187,(R u101 Z1996 101),(R u110 Z3204 110)⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,(R u92 (R u76 Z1437 76) 92),(R u110 Z2368 110),Z3543⟩,⟨Z793,(R u127 Z1595 127),Z2651,Z3775⟩,⟨Z1016,Z1808,(R (R u120 Z2907 120) u128 128),Z3950⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4062,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1228 120),(R u120 Z2057 120),Z3323⟩,⟨⟨Z558,Z4141,Z558,Z558⟩,(R u85 Z1493 85),(R u127 (R u111 Z2416 111) 127),Z3579⟩,⟨(R u76 Z821 76),(R u92 Z1643 92),(R u120 Z2686 120),Z3823⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1848,(R u121 Z2935 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4003,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),(R u101 Z1892 101),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z406,Z4085,Z406,Z406⟩,(R (R Z1312 u28 28) u58 58),Z2185,Z3454⟩,⟨Z671,Z1530,(R Z2562 u58 58),Z3658⟩,⟨Z929,Z1735,(R Z2777 u56 56),Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4029,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),(R u101 Z1941 101),(R u57 Z3124 57)⟩,⟨⟨Z479,Z4105,Z479,Z479⟩,Z1393,Z2263,Z3514⟩,⟨(R Z749 u47 47),Z1559,(R Z2618 u59 59),Z3724⟩,⟨Z982,Z1774,(R u120 Z2839 120),Z3911⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4048,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1199,Z2016,(R u64 Z3276 64)⟩,⟨⟨Z531,Z4125,Z531,Z531⟩,(R u92 Z1442 92),(R u110 Z2372 110),Z3548⟩,⟨(R u76 Z804 76),Z1600,Z2661,Z3783⟩,⟨(R u92 Z1026 92),Z1813,(R (R u120 Z2911 120) u128 128),Z3954⟩⟩,⟨⟨⟨Z334,Z4067,Z334,Z334⟩,(R u57 Z1242 57),(R u57 Z2074 57),Z3331⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4146,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,Z1503,(R u127 (R u111 Z2427 111) 127),Z3613⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),(R u120 Z2691 120),Z3835⟩,⟨(R u85 Z1066 85),Z1865,(R u121 Z2939 121),Z3973⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (lf 26940786663461) (lf 15906480269) (lf 130307497500845)) (node (node (lf 1207006482650996740) (lf 3449251) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 35737416622121) (lf 9003002017000365523092) (lf 16712114389)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 104465551376534) (lf 14832853205) (lf 210014909087806)) (node (lf 10551816850932691550222) (lf 11806208975238779502624) (lf 1603340847750594628) (lf 3408169))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957384) (lf 14966972615) (lf 132507191861423)) (node (node (lf 44532435656713) (lf 3441023) (lf 44532435656713) (lf 44532435656713)) (lf 91882494582086001678942224) (lf 123709622509781) (lf 3080313)) (node (node (lf 1253401) (lf 2031736) (lf 1253401) (lf 1253401)) (lf 16845889723) (lf 6510338139) (lf 1157563658807279808)) (node (lf 10805780625) (lf 1153027620096835744) (lf 1612349146651181126) (lf 3309873))) (node (node (node (lf 2617434119) (lf 3539301) (lf 2617434119) (lf 2617434119)) (lf 90673421238059478307602444) (lf 132506252353741) (lf 141303419314353)) (node (node (lf 10403111059) (lf 138548129792016) (lf 10403111059) (lf 10403111059)) (lf 132504104607889) (lf 6241869907) (lf 8389615675)) (node (node (lf 119307817394313) (lf 126458870415456) (lf 119307817394313) (lf 119307817394313)) (lf 106115557187765) (lf 122610177982670) (lf 3383707)) (node (lf 55528894341157) (lf 1468220762757849094) (lf 132506789404901) (lf 3375425))) (node (node (node (lf 13745036271623) (lf 3309935) (lf 13745036271623) (lf 13745036271623)) (lf 4228243495) (lf 14430134419) (lf 2007267)) (node (node (lf 99516071190675) (lf 116559507521576) (lf 99516071190675) (lf 99516071190675)) (lf 29140480991253) (lf 53332555817045) (lf 141304224768237)) (node (lf 14832607373) (lf 9298023808194401697964) (lf 9445746397716005191888) (lf 3522841)) (node (lf 1026919682631049348) (lf 1679437) (lf 62129722662989) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 7449747535) (lf 1957999)) (node (node (lf 13758505101) (lf 3187075) (lf 13758505101) (lf 13758505101)) (lf 62126769446959) (lf 1540282755446358038) (lf 16980549813)) (node (node (lf 5838675991) (lf 123158187999296) (lf 5838675991) (lf 5838675991)) (lf 135252682260630) (lf 15101305045) (lf 141304224751841)) (node (lf 10551960982613844475918) (lf 1441187619047604256) (lf 130307766132933) (lf 3522857))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (lf 163831125229612) (lf 14966972559) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 83572547584016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 123709622509721) (lf 3080313)) (node (node (lf 18143619751945) (lf 125358553464916) (lf 18143619751945) (lf 18143619751945)) (lf 1548349) (lf 6510338127) (lf 3195139)) (node (lf 15100813457) (lf 1459212463857246212) (lf 128108608643271) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 1080978823360118928) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 1245208) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 6376087579) (lf 16980598971)) (node (node (lf 972861642219094152) (lf 126459138850916) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100906021045) (lf 53332689952801) (lf 3227913)) (node (lf 99517413531813) (lf 127007486173319) (lf 132506789404841) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 22541666230281) (lf 22541666230281)) (lf 7449468943) (lf 51132995624981) (lf 2023651)) (node (node (lf 117110136283283) (lf 131952670539816) (lf 117110136283283) (lf 117110136283283)) (lf 1387137825643986964) (lf 68725987057749) (lf 139105067180221)) (node (lf 990895282853200012) (lf 4362592303) (lf 9445746397715736690848) (lf 3359007)) (node (lf 1324083581899038726) (lf 6241755205) (lf 68726792429645) (lf 3244363)))) (node (node (node (node (lf 1409359877) (lf 3473751) (lf 1409359877) (lf 1409359877)) (lf 1333091880732491784) (lf 5302181903) (lf 7584211023)) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695672361) (lf 122610110881943) (lf 16712130791)) (node (node (lf 10268893331) (lf 136352327729216) (lf 10268893331) (lf 10268893331)) (lf 8254890043) (lf 139103053717709) (lf 141304224555201)) (node (lf 6509830169) (lf 106115691323553) (lf 9003074085041039229124) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12483674284) (lf 53331750412305) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 1179664) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 136903762026649) (lf 1153058410315284712)) (node (node (lf 1261021641035644936) (lf 138552693194836) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738221977645) (lf 6376087639) (lf 3293443)) (node (lf 123708011454617) (lf 125908377182341) (lf 128108608413863) (lf 3522869))) (node (node (node (lf 10134610055) (lf 3195245) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 5704933395) (lf 1007699)) (node (node (lf 29138736029701) (lf 125354526933016) (lf 29138736029701) (lf 29138736029701)) (lf 12550840499) (lf 16846135515) (lf 68727732019293)) (node (node (lf 12550627475) (lf 131956831289446) (lf 12550627475) (lf 12550627475)) (lf 139101174472885) (lf 12986944728738600452128) (lf 3522833)) (node (lf 125905424130181) (lf 647245) (lf 136904835899561) (lf 3195205))) (node (node (node (lf 92918464454791) (lf 3359091) (lf 92918464454791) (lf 92918464454791)) (lf 16040468655) (lf 1531270608053633044) (lf 2056403)) (node (node (lf 99516071190661) (lf 1474612) (lf 99516071190661) (lf 99516071190661)) (lf 1098981675319574692) (lf 12839492374438441861204) (lf 9445872513900345131196)) (node (lf 6375612443) (lf 516143) (lf 194620404039779) (lf 3309861)) (node (lf 127005338443943) (lf 14027432133) (lf 13429788191944442740780) (lf 3359055)))) (node (node (node (node (lf 4630683653) (lf 3178845) (lf 4630683653) (lf 4630683653)) (lf 792726454291169416) (lf 14027448519) (lf 7449731119)) (node (node (lf 113811198713999) (lf 3539325) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446953) (lf 9076798002144061571222) (lf 2023655)) (node (node (lf 14429659287) (lf 1835104) (lf 14429659287) (lf 14429659287)) (lf 12819341499) (lf 9298167940976811344076) (lf 141303419248833)) (node (lf 35736342700049) (lf 1153027620231151792) (lf 1892455) (lf 3522863))) (node (node (node (lf 2617319431) (lf 3391845) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 12396644407632502292496) (lf 1657386792527724592)) (node (node (lf 3422740499) (lf 125353990062096) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 1117012018962530456) (lf 1153058410180968664)) (node (node (lf 88520954929289) (lf 131955757547606) (lf 88520954929289) (lf 88520954929289)) (lf 11658630518499585720364) (lf 778319) (lf 3449251)) (node (lf 55528357437477) (lf 1630279) (lf 9076870068535266394278) (lf 3277117))) (node (node (node (lf 13355901063) (lf 3162479) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 14430150867) (lf 679987)) (node (node (lf 10182836929063844724740) (lf 138548666662936) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12550824083) (lf 14698569883) (lf 1711436586065690684)) (node (node (lf 12684894363) (lf 138554572243056) (lf 12684894363) (lf 12684894363)) (lf 12685058221) (lf 141302345490593) (lf 3408153)) (node (lf 125906229436549) (lf 1695949) (lf 1117024664621465768) (lf 3342661))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 9003002018649834406084) (lf 1728691)) (node (node (lf 14295408773) (lf 125356405981236) (lf 14295408773) (lf 14295408773)) (lf 1098981675319459988) (lf 123709890978005) (lf 9445872510601273245884)) (node (lf 4228079639) (lf 1581121) (lf 59930162520133) (lf 3227943)) (node (lf 127005338427527) (lf 15906480325) (lf 139104396091597) (lf 3162451))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 1695823) (lf 1080994217999302828)) (node (node (lf 1207006484530044932) (lf 3473785) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 26941189333009) (lf 9003002018649834291348) (lf 16712114357)) (node (node (lf 1677910035) (lf 1572928) (lf 1677910035) (lf 1677910035)) (lf 135252682358950) (lf 16980353243) (lf 210014908956734)) (node (lf 10551960966120767406094) (lf 1441187619047702576) (lf 1603340847750594596) (lf 3424553))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 16040714439) (lf 131407143362735)) (node (node (lf 82209907356971112272592904) (lf 3473791) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 91882494649641645491191824) (lf 136903762043093) (lf 3080313)) (node (node (lf 18143619768341) (lf 2064508) (lf 18143619768341) (lf 18143619768341)) (lf 12550824091) (lf 53332690001999) (lf 1157561459784024256)) (node (lf 12953329817) (lf 1613893) (lf 1612349146651181094) (lf 3227955))) (node (node (node (lf 4764917767) (lf 3359079) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 123709085556881) (lf 9445818464107210014928)) (node (node (lf 14161207443) (lf 92369177608216) (lf 14161207443) (lf 14161207443)) (lf 8855234388183685070992) (lf 8255152219) (lf 1007707)) (node (node (lf 720660063086346376) (lf 131956428636256) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953559227) (lf 1843297) (lf 3522823)) (node (lf 55528894275589) (lf 1468229558850871302) (lf 136904835916005) (lf 3408193))) (node (node (node (lf 22541666164743) (lf 3342703) (lf 22541666164743) (lf 22541666164743)) (lf 7449468967) (lf 14698569875) (lf 2007251)) (node (node (lf 117108257235091) (lf 117659019165736) (lf 117108257235091) (lf 117108257235091)) (lf 33538661720085) (lf 68725987057755) (lf 141304224768221)) (node (lf 846764701211852940) (lf 1564735) (lf 8302034753247350751392) (lf 3277083)) (node (lf 1368103) (lf 5436448837) (lf 62129722662957) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (lf 1333091880732508196) (lf 5436465167) (lf 7584211047)) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688721) (lf 1540278906820018198) (lf 16443547861)) (node (node (lf 47830433718279) (lf 125357211287616) (lf 47830433718279) (lf 47830433718279)) (lf 1107989973884518550) (lf 139103322218701) (lf 141304224751809)) (node (lf 1318945) (lf 1441187618913386528) (lf 130307766132901) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 16040714383) (lf 62129856946257)) (node (node (lf 7674566190327676371080) (lf 92368640737296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 136903762043033) (lf 141303956283609)) (node (node (lf 10330320810210796666888) (lf 126458065109076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738222026805) (lf 6510338127) (lf 3227907)) (node (lf 15101075617) (lf 1459221259950268420) (lf 128108608643239) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3506535) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 1728595) (lf 9445818464106941382832)) (node (node (lf 29138736029715) (lf 116558433779736) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 104576584825608357357961242) (lf 16846119099)) (node (node (lf 972865490711134344) (lf 131956697071716) (lf 972865490711134344) (lf 972865490711134344)) (lf 16980091067) (lf 53332555735073) (lf 3260685)) (node (lf 125905692598437) (lf 127008023044231) (lf 136904835915945) (lf 3522881))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 91277957943850287122137102) (lf 51132995510293) (lf 2023635)) (node (node (lf 10268876933) (lf 136350717116456) (lf 10268876933) (lf 10268876933)) (lf 1387141674136010772) (lf 68725987057741) (lf 141304224719037)) (node (lf 990895282450497676) (lf 4362592303) (lf 9445746396616225063072) (lf 3522847)) (node (lf 1324114368627269638) (lf 7315497029) (lf 68726792429613) (lf 3260747)))) (node (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 7449862223) (lf 7584210991)) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 119311441649815) (lf 16712130775)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 4228341811) (lf 14832804045) (lf 141303956250849)) (node (lf 4362346513) (lf 141300197744817) (lf 9003074085041039229092) (lf 3309867))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 62128917192781) (lf 1657386792662171728)) (node (node (lf 1543675923) (lf 116557896908816) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 136904298930329) (lf 1153058410315284696)) (node (node (lf 1261025489527685128) (lf 123159664394326) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723839311925) (lf 778331) (lf 3326211)) (node (lf 123708011454609) (lf 125358554316997) (lf 127008828350631) (lf 3522875))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 6107619411) (lf 1007667)) (node (node (lf 46730922074117) (lf 126454038577176) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 14832853147) (lf 68727731888189)) (node (node (lf 14698111123) (lf 136354877866086) (lf 14698111123) (lf 14698111123)) (lf 12953559213) (lf 1585320401457250336) (lf 3178773)) (node (lf 99517413499013) (lf 745549) (lf 136905372803241) (lf 3227973))) (node (node (node (lf 92919001325703) (lf 3391859) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 1531274456545656852) (lf 2056371)) (node (node (lf 117108257235077) (lf 116560312827956) (lf 117108257235077) (lf 117108257235077)) (lf 1098981675319574676) (lf 12839492374438441861196) (lf 9445872513900345000124)) (node (lf 4228128791) (lf 12953575611) (lf 15504023779) (lf 3326245)) (node (lf 11342766215) (lf 14832771277) (lf 139104396091621) (lf 3178833)))) (node (node (node (node (lf 4630814725) (lf 3244381) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957412) (lf 14966989007) (lf 13503521126143398363182)) (node (node (lf 113261375774854) (lf 3359103) (lf 113261375774854) (lf 113261375774854)) (lf 62125695639569) (lf 9076770979996205891734) (lf 2023639)) (node (node (lf 14429642899) (lf 1867876) (lf 14429642899) (lf 14429642899)) (lf 12685107355) (lf 1826911) (lf 1157563659344281824)) (node (lf 53328528744465) (lf 1153027620231151776) (lf 61029808365639) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3424613) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 12396716465226540220432) (lf 132507057856721)) (node (node (lf 5570224147) (lf 126453501706256) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 1117015867454570648) (lf 2056315)) (node (node (lf 119307817394327) (lf 136353804124246) (lf 119307817394327) (lf 119307817394327)) (lf 11658900736126696767540) (lf 123710025195735) (lf 3482023)) (node (lf 29139809902597) (lf 56630687948871) (lf 9076843046387410583718) (lf 3309885))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 14698586323) (lf 1666398938913718322)) (node (node (lf 10182981044251920580612) (lf 98967321215016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1482805) (lf 16846119067) (lf 1711436586065559612)) (node (node (lf 12684894357) (lf 138555109113976) (lf 12684894357) (lf 12684894357)) (lf 139100905971885) (lf 141302345474265) (lf 3424537)) (node (lf 810742502202318980) (lf 1794253) (lf 1117024664621449384) (lf 3162439))) (node (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (lf 16040583343) (lf 8117540287063797563540) (lf 9224480056518695862450)) (node (node (lf 14295670933) (lf 126455917625396) (lf 14295670933) (lf 14295670933)) (lf 12819259559) (lf 139103322218715) (lf 8255168575)) (node (lf 4228046863) (lf 35738356260913) (lf 59930162520101) (lf 3309863)) (node (lf 15503515783) (lf 13758931085) (lf 139104396091565) (lf 3227987))))) (node (node (node (node (node (lf 141838207991812) (lf 3473749) (lf 141838207991812) (lf 141838207991812)) (lf 26940786663433) (lf 5436465223) (lf 1135039063399170220)) (node (node (lf 9731940485) (lf 3506553) (lf 9731940485) (lf 9731940485)) (lf 62125695688745) (lf 1761367) (lf 16980549861)) (node (node (lf 47830433718291) (lf 116561118134336) (lf 47830433718291) (lf 47830433718291)) (lf 135252682358934) (lf 123709890928845) (lf 210014103650366)) (node (lf 10551960982613844508694) (lf 1441187619047702560) (lf 1603336999258325028) (lf 3457321))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (lf 483373) (lf 13893165199) (lf 131957436235950)) (node (node (lf 97316510998665) (lf 3506559) (lf 97316510998665) (lf 97316510998665)) (lf 106114751783081) (lf 119311441764505) (lf 3080313)) (node (node (lf 13745439023113) (lf 117661971955796) (lf 13745439023113) (lf 13745439023113)) (lf 16845856923) (lf 6510338135) (lf 3162371)) (node (lf 15100813465) (lf 55531042086981) (lf 1612345298024710182) (lf 3309875))) (node (node (node (lf 4765048839) (lf 3408231) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 132506252353681) (lf 9445818464107210014896)) (node (node (lf 14161240211) (lf 98966247473176) (lf 14161240211) (lf 14161240211)) (lf 8855301943827497320592) (lf 6241869851) (lf 1007675)) (node (node (lf 7969714099905612644488) (lf 136354475212896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472891) (lf 53332690051153) (lf 3178761)) (node (lf 10773348923201055662084) (lf 127008023109831) (lf 128108608659625) (lf 3440961))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 13745036271621) (lf 13745036271621)) (lf 4228243471) (lf 981902380739747986) (lf 2007219)) (node (node (lf 12147925139) (lf 123156577386536) (lf 12147925139) (lf 12147925139)) (lf 1387141674136125476) (lf 68725718605909) (lf 141304224768189)) (node (lf 990879889287708812) (lf 4362592315) (lf 9445746397716005191840) (lf 3293467)) (node (lf 56628003282983) (lf 6241787981) (lf 68727060930637) (lf 3162443)))) (node (node (node (node (lf 9798992004) (lf 3408215) (lf 9798992004) (lf 9798992004)) (lf 1333088032240467976) (lf 6375989319) (lf 62129856897103)) (node (node (lf 11610988677) (lf 3375485) (lf 11610988677) (lf 11610988677)) (lf 35737416605737) (lf 1540282755446259734) (lf 16443547829)) (node (node (lf 5838659603) (lf 126456722931776) (lf 5838659603) (lf 5838659603)) (lf 4228358203) (lf 15101305037) (lf 141304224686305)) (node (lf 2214797329) (lf 106115691421857) (lf 128108474179749) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 1712209) (lf 62129856946225)) (node (node (lf 7674638256168252850316) (lf 98965710602256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607919) (lf 136904298930389) (lf 141303956185305)) (node (node (lf 10330320810210796666888) (lf 131955623329876) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723839311931) (lf 794719) (lf 3252619)) (node (lf 106113677861009) (lf 125908377247941) (lf 131407277777095) (lf 3473717))) (node (node (node (lf 11208302727) (lf 3539303) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 5839167571) (lf 9445818463007429755056)) (node (node (lf 46730922074131) (lf 117657945423896) (lf 46730922074131) (lf 46730922074131)) (lf 1378133375302656018) (lf 14967087323) (lf 138555311210682)) (node (node (lf 972865490711117960) (lf 136354743648356) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557138605) (lf 1585320401457348688) (lf 3326221)) (node (lf 99517145063557) (lf 117661570228358) (lf 136905372803301) (lf 3547567))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702695) (lf 1531274456545771588) (lf 2023603)) (node (node (lf 12147957909) (lf 138549740404776) (lf 12147957909) (lf 12147957909)) (lf 103915996881045) (lf 68725718556749) (lf 141304224522429)) (node (lf 990895282853150860) (lf 532543) (lf 1859683) (lf 3178789)) (node (lf 11745435815) (lf 7315628109) (lf 13429734148748914294828) (lf 3293515)))) (node (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (lf 128104447402121) (lf 7449731087) (lf 7449927759)) (node (node (lf 9961593105863934074886) (lf 3473789) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446957) (lf 9076798002144061571270) (lf 2040055)) (node (node (lf 10268893319) (lf 1736788) (lf 10268893319) (lf 10268893319)) (lf 8254906427) (lf 16980353237) (lf 141303956250817)) (node (lf 6509830161) (lf 141300197744801) (lf 9003056068993060733092) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (lf 3288703013) (lf 53331750395921) (lf 1657386792662171696)) (node (node (lf 5570207763) (lf 117657408552976) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 1117015867454570708) (lf 1121531563521933528)) (node (node (lf 1261025489527668744) (lf 125358687682646) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723839311917) (lf 6376054863) (lf 3350935)) (node (lf 1351717) (lf 116561924366468) (lf 131407143297191) (lf 3178813))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488437388) (lf 5839151123) (lf 811091)) (node (node (lf 46732801155093) (lf 131951596797976) (lf 46732801155093) (lf 46732801155093)) (lf 1532083) (lf 16846151899) (lf 68726792364093)) (node (node (lf 14698373275) (lf 138553901154406) (lf 14698373275) (lf 14698373275)) (lf 139101174472877) (lf 1585320401323032608) (lf 3277077)) (node (lf 125906229502117) (lf 745551) (lf 1080992019110461608) (lf 3260741))) (node (node (node (lf 84122371432581) (lf 3424627) (lf 84122371432581) (lf 84122371432581)) (lf 11745419407) (lf 121510599237829) (lf 1859795)) (node (node (lf 117110136316053) (lf 117659824472116) (lf 117110136316053) (lf 117110136316053)) (lf 1098977826827436180) (lf 12839492372788973043788) (lf 9445872513899808129212)) (node (lf 6375612439) (lf 12953575599) (lf 15436906723) (lf 3162407)) (node (lf 15503532199) (lf 15906513101) (lf 132507057823949) (lf 3211601)))) (node (node (node (node (lf 9463472261) (lf 3277149) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 16040730831) (lf 132507192058063)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 9076798002144061472918) (lf 2039929)) (node (node (lf 14429642887) (lf 1884262) (lf 14429642887) (lf 14429642887)) (lf 16845873339) (lf 53332690034775) (lf 1157563659344281792)) (node (lf 53330676293657) (lf 9445602264933595480224) (lf 56631493189671) (lf 3211569))) (node (node (node (lf 1543626759) (lf 3457381) (lf 1543626759) (lf 1543626759)) (lf 7315234853) (lf 132506252353743) (lf 132507057856689)) (node (node (lf 10134659219) (lf 131951059927056) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 1117015867454554264) (lf 1024123)) (node (node (lf 119307280507017) (lf 138552827412566) (lf 119307280507017) (lf 119307280507017)) (lf 11658900736126696767532) (lf 123710025162959) (lf 3514795)) (node (lf 55528894308389) (lf 56630687883271) (lf 9076870068535266164902) (lf 3326269))) (node (node (node (lf 7305658333200028598407) (lf 3244399) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719375) (lf 14295916691) (lf 2023669)) (node (node (lf 10182981059645083369476) (lf 105564391079976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 33538661834789) (lf 9224371956933029675162) (lf 14020088513050138345532)) (node (lf 14832377997) (lf 16980091061) (lf 123709890961569) (lf 3473689)) (node (lf 1026919682631073957) (lf 1794255) (lf 1941613) (lf 3211591))) (node (node (node (lf 684626317392527492) (lf 3408249) (lf 684626317392527492) (lf 684626317392527492)) (lf 8781505959783715618958) (lf 9003002018649834406036) (lf 16980582645)) (node (node (lf 117110136283269) (lf 131953475846196) (lf 117110136283269) (lf 117110136283269)) (lf 12013854871) (lf 15101305051) (lf 7449862207)) (node (lf 6375530511) (lf 35738356260897) (lf 55531981545509) (lf 3326247)) (node (lf 1035923583082487942) (lf 15906611405) (lf 139104127590605) (lf 3277139))))) (node (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 6376005711) (lf 1135037413527748780)) (node (node (lf 11611021453) (lf 3539321) (lf 11611021453) (lf 11611021453)) (lf 35737416622097) (lf 1540282755446358086) (lf 16980549845)) (node (node (lf 1677910023) (lf 117660629778496) (lf 1677910023) (lf 1677910023)) (lf 135251876954262) (lf 139103322218709) (lf 141304224751857)) (node (lf 10551960982613844508686) (lf 11806208975238779502624) (lf 1603340847750348836) (lf 3506473))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 16040845519) (lf 131957436039342)) (node (node (lf 97317584773257) (lf 3539327) (lf 97317584773257) (lf 97317584773257)) (lf 97318524493969) (lf 136904298930391) (lf 3080313)) (node (node (lf 18143619768329) (lf 123159530176596) (lf 18143619768329) (lf 18143619768329)) (lf 9224227824150620029082) (lf 6510338135) (lf 3187075)) (node (lf 12953329809) (lf 55531042021381) (lf 1612349146650951718) (lf 3375413))) (node (node (node (lf 79187223900077411688054791) (lf 3424615) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879686285) (lf 1080987069898670284) (lf 8892402629997261095088)) (node (node (lf 7748434236364146507923) (lf 105563317338136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 6376087635) (lf 16980599003)) (node (node (lf 972865490711134356) (lf 138553498501216) (lf 972865490711134356) (lf 972865490711134356)) (lf 12685107381) (lf 53332690051105) (lf 3211529)) (node (lf 10773348927599370608644) (lf 118211393151111) (lf 136905372803303) (lf 3473729))) (node (node (node (lf 22541666164741) (lf 3408241) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 1744981) (lf 2056439)) (node (node (lf 14295408787) (lf 126455112319016) (lf 14295408787) (lf 14295408787)) (lf 1387141674136125460) (lf 53332555767885) (lf 139105067180253)) (node (lf 990895282853200020) (lf 4362592315) (lf 9445746397716005126304) (lf 3326235)) (node (lf 56627600613383) (lf 7315529805) (lf 68727060930605) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (lf 1333091880732508168) (lf 7449731143) (lf 62129856897071)) (node (node (lf 13758472325) (lf 3391869) (lf 13758472325) (lf 13758472325)) (lf 26941055115281) (lf 119311441748167) (lf 16443416757)) (node (node (lf 5838659591) (lf 131954281152576) (lf 5838659591) (lf 5838659591)) (lf 4094124083) (lf 16980386013) (lf 141304224686273)) (node (lf 4362346521) (lf 141300197744829) (lf 130307497435301) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 62128917192783) (lf 62129856716849)) (node (node (lf 7674638256168252850312) (lf 105562780467216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 123709622493337) (lf 9445854497302812360920)) (node (node (lf 1261025489527685140) (lf 136353669906516) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68723570860085) (lf 6376087639) (lf 3260675)) (node (lf 123705863905425) (lf 125907840311429) (lf 131407277777063) (lf 3506485))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 6107603027) (lf 1007715)) (node (node (lf 46732801122323) (lf 123155503644696) (lf 46732801122323) (lf 46732801122323)) (lf 1482931) (lf 14832853203) (lf 2072701)) (node (node (lf 1270064576834265106) (lf 138553766936676) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12953559221) (lf 1585320401457348640) (lf 3326223)) (node (lf 125906229469349) (lf 126457663250566) (lf 132506789388457) (lf 3178821))) (node (node (node (lf 84122371432583) (lf 3506545) (lf 84122371432583) (lf 84122371432583)) (lf 12819243183) (lf 1531274456545771540) (lf 2056419)) (node (node (lf 14295441557) (lf 105565196386356) (lf 14295441557) (lf 14295441557)) (lf 846776247694688404) (lf 12839366271999406669900) (lf 9445872513900345131228)) (node (lf 4228128795) (lf 516155) (lf 6913040483) (lf 3227941)) (node (lf 96218610196615) (lf 6241755149) (lf 13429788193594314162220) (lf 3342667)))) (node (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (lf 97318121808009) (lf 100949364644900102929432590) (lf 7449927727)) (node (node (lf 113809185431687) (lf 3506557) (lf 113809185431687) (lf 113809185431687)) (lf 35737416572945) (lf 8191327264458147414166) (lf 16577781975)) (node (node (lf 118207768879239) (lf 1753174) (lf 118207768879239) (lf 118207768879239)) (lf 94905178124558541550665754) (lf 16980353229) (lf 141303956119745)) (node (lf 6510092321) (lf 869299194305052832) (lf 9003074083391570215076) (lf 3440941))) (node (node (node (lf 1543577607) (lf 3375461) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 62128917192721) (lf 1657386792661942320)) (node (node (lf 1812127763) (lf 123154966773776) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 1008925627905638552) (lf 1153058410315186392)) (node (node (lf 88520954929301) (lf 126458199326806) (lf 88520954929301) (lf 88520954929301)) (lf 68723570810925) (lf 778327) (lf 3416479)) (node (lf 29140078370853) (lf 125358017388676) (lf 9076870068535266394310) (lf 3244349))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 12470404365078758055954) (lf 811059)) (node (node (lf 46732801122309) (lf 136349643374616) (lf 46732801122309) (lf 46732801122309)) (lf 1466515) (lf 14967070875) (lf 1711436586065690716)) (node (node (lf 119859250946194) (lf 136355548954736) (lf 119859250946194) (lf 119859250946194)) (lf 16980123837) (lf 141302345490649) (lf 3375385)) (node (lf 125905692565637) (lf 181425459019852) (lf 1117020816129425576) (lf 3293509))) (node (node (node (lf 92918464454789) (lf 3506547) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 121510599237781) (lf 1859763)) (node (node (lf 12147925125) (lf 123157382692916) (lf 12147925125) (lf 12147925125)) (lf 9002857884217955877012) (lf 12839492374438441812044) (lf 9335178535360133824700)) (node (lf 6375858209) (lf 105565935583406) (lf 1876069) (lf 3211559)) (node (lf 15503581351) (lf 14832738501) (lf 132507057823917) (lf 3293521)))) (node (node (node (node (lf 10000343173) (lf 3293533) (lf 10000343173) (lf 10000343173)) (lf 1044928033423917192) (lf 14027448463) (lf 132507192058031)) (node (node (lf 44531361898505) (lf 3408255) (lf 44531361898505) (lf 44531361898505)) (lf 91880723694654925561987088) (lf 9076798001593970114710) (lf 3080313)) (node (node (lf 963853893275631750) (lf 1966192) (lf 963853893275631750) (lf 963853893275631750)) (lf 12819325083) (lf 6510338139) (lf 1157563659344150720)) (node (lf 53330676293649) (lf 1153027620231053472) (lf 61029808136231) (lf 3260721))) (node (node (node (lf 4764852231) (lf 3506533) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 123709085573265) (lf 141303419347121)) (node (node (lf 14161191059) (lf 136349106503696) (lf 14161191059) (lf 14161191059)) (lf 132503030800529) (lf 6376104027) (lf 8389615707)) (node (node (lf 119307817394325) (lf 125359358771296) (lf 119307817394325) (lf 119307817394325)) (lf 11658900734477227950124) (lf 123160269373646) (lf 3547567)) (node (lf 55528088969221) (lf 1468229559387799623) (lf 9076870067985174806694) (lf 3350935))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 14698602707) (lf 2056437)) (node (node (lf 10268876947) (lf 1376296) (lf 10268876947) (lf 10268876947)) (lf 33538661834773) (lf 1810525) (lf 1711436585126035516)) (node (lf 12684796045) (lf 16980091053) (lf 141302345441441) (lf 3490073)) (node (lf 1026915284316102788) (lf 14631420108) (lf 68727060930661) (lf 3227975))) (node (node (node (lf 756683911430455428) (lf 3424633) (lf 756683911430455428) (lf 756683911430455428)) (lf 1450033) (lf 9002984002601856041108) (lf 16712114405)) (node (node (lf 7822230218758660702340) (lf 136351522422836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819161239) (lf 139103053766869) (lf 210014909087838)) (node (lf 6375858199) (lf 35738356162593) (lf 59930162274341) (lf 3375401)) (node (lf 1384489) (lf 14832738445) (lf 139104127590573) (lf 3375445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25761dd8523090d 0xc224afc5150ded 0x20a2180c3010cda 0xbe2184c75b1102) (w 0xc12177c2ef0cca 0x7341774961859e 0x1af4381496381ee 0x259e226848892cb)) (q (w 0x25a636b865108d9 0x20e24b5c6510e05 0x25be433896d9122 0x1d5c3a0880b0919) (w 0x25ce29389718266 0x1bd24bac3fb0121 0x123237ac6f90cbe 0x35417346f98a4e))) (q (q (w 0x25e61a782f292ef 0x223a4bdc89d1015 0x25fe413897d9122 0x260e2a789818dae) (w 0x124c2c5e909d6 0x16e24c3c06300ce 0x1c024c4c66d0cee 0xb41db498b8c16)) (q (w 0x1bbc23c847d0be6 0x263622d86870d8e 0x5940b6831b02ad 0x26464bd8756931f) (w 0x196424449938912 0x265e073800c932b 0x11ee241866308f5 0x1a1c377867108f9)))) (q (q (q (w 0x2666226846e8907 0x266e07080f10019 0x22344cec89d1135 0x14dc36d8703133f) (w 0x19ac24e49a18d7a 0x25f44334497892e 0x268e31986d7093b 0x1c1237cc1090df1)) (q (w 0x24a24d2c7411136 0x269e49689310be6 0x24224d4c89f0e09 0x244a4d5c70b0e12) (w 0x26b64d589470e2e 0x16824d7c6670ddd 0x12c448a49b18ade 0x26d646489211367))) (q (q (w 0x26de49084b31231 0x227443d49b99192 0x11f24ddc6a31136 0x26943e049bd81ea) (w 0x21fc35249a58702 0x270641489bf8e72 0x270e405889d0ffd 0x1ada4e2c8910f85)) (q (w 0x1f9a35cc6b90cba 0x227441249c79116 0x154c4e5c89b1393 0x1d04438865a939b) (w 0x273e33e86ae90e3 0x1c0a4e8c6810d5d 0x274e3e087411136 0x275648c84af1229))))) (q (q (q (q (w 0x154a4ebc8810f55 0x12a448b49d9904a 0x21b440849db9232 0x224440049dd9092) (w 0x202a4f0c82713bf 0x278e24389c99392 0x1f244f2c82f1059 0x1ea24f4c55313cf)) (q (w 0x1a6c18249eb938a 0x1cdc3d482e893db 0x27c635e86fe93df 0x200a4f9c67d0d65) (w 0x1ebc17449f59102 0x1bfa4fbc8070e7a 0x27ee24389f98ca2 0x1c0a4fec73d1149))) (q (q (w 0x21f435249ff939a 0x280e40087371403 0x1f0c1c54a0588e2 0x26f634789bc940f) (w 0x1f12504c89d0f81 0x282e1c489bf937e 0x226c3a087c10711 0x2232507c701141b)) (q (w 0x275c1754a11913a 0xbca1c0c3810f8a 0xac41184a138cda 0x285e20086f6942b) (w 0x286626f85dd0ded 0x210c50dc89d10c9 0x1a0c33e8900943b 0x23fc07a892e943f)))) (q (q (q (w 0x288e2f986f49443 0x289633e8687125d 0x289e344868711e5 0x1fb2514c9c10aa5) (w 0x8a41eb87931046 0x28b634986b29457 0x1aca517c921122e 0x1a0c4784a318d2a)) (q (w 0xbca51ac9211467 0x28e60748a3785a6 0x27ea51dc0e90019 0xc12208c411082a) (w 0x149451449fb86c6 0x28f61a886f29453 0xca43794a3f8d12 0x8a439a87949483))) (q (q (w 0x290e331849a8f2b 0xc02522c45908f9 0x7cc02e4a4783e6 0x292e32b85849493) (w 0x29361ae86890de5 0x154a527c6c90461 0x27a41c44a518a4a 0x23ca0bdc17d02f6)) (q (w 0x1c120bec0ed01de 0x199418349e98c16 0x1454343847c94a7 0x140428983de94ab) (w 0x296616782f294af 0x1ea252dc2430461 0x198c3794a5d9122 0x145c2fc86f494bf)))))) (q (q (q (q (q (w 0x201c41787ae94c3 0x29964fb847094c7 0x299e49084ab122d 0x11c441e886d1009) (w 0x1a642de4a698b0a 0xbca536c1f514d7 0x7b41804a6f86ba 0x3ec1678a6e94e3)) (q (w 0x282444d4a738d0e 0x29de506870494eb 0x201a53cc9eb0715 0x13a446c4a7b905e) (w 0x6940d1890894fb 0x2a062ee86f494ff 0x1f14541c88110fd 0x2a1e4ef887c950b))) (q (q (w 0x52a544c1a50289 0x22744214a8b834a 0x2a3e3618702951b 0x2a463358679060d) (w 0x1372549c6530e05 0x37c0064a958d8e 0x2a6632c8470952f 0x226a54dc7930451)) (q (w 0x2a7631b8a1b9436 0x286c3804a9f8e0a 0x118c0a984dc9543 0x118e32982e882a7) (w 0x1cdc44d87a90e06 0x13763e087c30e82 0x532551ca0d1315 0xc1a552c1a301da)))) (q (q (q (w 0x1a245374aa78d36 0x4440064a6f859e 0xe82555c1151553 0x245a556c1a306ae) (w 0x275c4494aaf878a 0x2ac6440889293af 0x275e17589d70db5 0xbaa51dc0fd1475)) (q (w 0x2ace0de829914f2 0x1b6a55ac0eb152d 0x1af436c4ab78d7a 0x2aee4cf86d89573) (w 0x24a438a85df1259 0x1b6c36c84e9120a 0x9cc1368396957b 0x27164e2888e957f))) (q (q (w 0x22443c04ac1870a 0x3ac0a64ac38f52 0x2b1e365867a958b 0x202c564c525090d) (w 0x2f40064acb8e82 0x11f424c802d159b 0x116426884d508f2 0xf5c4e3885a959f)) (q (w 0xdac568c61b138f 0x2b56440880e95a7 0x2b662438ad79142 0x65c56dc36d0711) (w 0x2b7e43c872a95bb 0x1812570c0050f1e 0x2b8e2c88595049e 0x1e0a572c35b0461))))) (q (q (q (q (w 0x21a64348ae79102 0xbcc572c34915c9 0x1456f87e895d3 0xc843664adf87ae) (w 0x2bae16b867b060a 0x1b6a4c0c9810a99 0xec4571497f92fe 0x2bbe43c87e895db)) (q (w 0x1ffa578c2cf05e9 0x17f42c94acb9596 0x2bd6296855295e7 0x8c257bc1f70461) (w 0x26a1a5c34b06be 0x6f42c2427584ea 0x2bee4e5870295f3 0xdb40cb852d13fd))) (q (q (w 0x1cce39a873293ff 0x160239ac2d3018d 0x200441c846d0caa 0x39400648398e6e) (w 0x2bfe1798afd81ee 0xccc4628b01859e 0xb5433d4b038652 0x2c1e4f2854c960b)) (q (w 0x209c2a74b09914a 0x1bfa585c52d0e6e 0x22842a686d70c56 0x1d0439c8825111a) (w 0x2c36243880b101e 0x28da587c82f1025 0x3945374a3781ca 0x2c4e35d87029623)))) (q (q (q (w 0x6f41054b1586c6 0x2c6616a8230962f 0x259258dc0f714dd 0x22842a786db06fa) (w 0x1d0439c8825111a 0x1134243880b101e 0x1b5a58ec4e90d7a 0x19542384b1f8d7a)) (q (w 0x2c8e363867a9643 0x161a592c4b70d5d 0xdcc1cd4b27837a 0x153c4f383849653) (w 0x278e4f1854e9657 0xe12596c67f0d5d 0x153a597c2e713d6 0x924321497f92fe))) (q (q (w 0x27242a74b318c96 0x1aba599c1910df2 0x181a59ac6810946 0x1b62321c6431662) (w 0x179c36c4b31938a 0x25ce0848972966f 0x1cfc3b04b398322 0x2cee21b85528ec3)) (q (w 0x2cf635886811229 0x224a59fc5b10d22 0x1b5c23989f593ea 0x164c2ca85dd0746) (w 0x1b6c328846e9683 0x1ce439e8893100e 0x125a1c7ab0f5e 0x11ba5a2c72d0e56))))))) (q (q (q (q (q (q (w 0x224c32c87391006 0x2d1e5a186db05ce 0x4d25a4c67f0b21 0x2b2c2374b4b8eb2) (w 0x9b41cc4acb889a 0x19642374b4d84e6 0x20045a8c2e9169f 0x78c1064b538f52)) (q (w 0x9fc58b891a96ab 0x69c35883a10cfe 0x2d5403489031162 0x1a445a987370f02) (w 0xccc19485b103c6 0x35427486bd168e 0x246a59fcb3f1192 0x2cfc0de86b10cfe))) (q (q (w 0x7d446f85b10d22 0x2d56296854e967f 0x247a599c5251665 0x1ac25abc91b0bbe) (w 0x16c43488b3f1466 0x2d660348132967f 0x2b1a585cb0b111d 0x8c41ef8ac788be)) (q (w 0x76a5adc5f70bea 0xccc5a34b5d805e 0x13a44788b5f81aa 0x2d8e3ca886296c3) (w 0x1b5c21685dd0c8d 0x209c4498b658aaa 0x200440187370e72 0x4040974b6789d2)))) (q (q (q (w 0x2dae1f586d696d3 0x82c5b6c1f511bd 0x1c9c42785ed0afe 0x147c29483d70fca) (w 0x1b5c2a7833507d6 0x223c3c1882d0db6 0x1f2439b87390e7a 0x78c1c487c30f8a)) (q (w 0x2d925b7c4e90d7a 0x1cdc39e888f105a 0x20b627487c30f92 0xca447886831601) (w 0x2dbc13f882d070a 0xde43908629033a 0x13a45af85430d9e 0x2c64182482d8d7a))) (q (q (w 0x124c35a4b0183ee 0xd8c478868312c2 0x16c3488b5f105a 0x13a435e85b50b62) (w 0x2c0417d8b5a905b 0x1b5a17dc5f703ee 0xf6c5754b0b9616 0x164c017800d076a)) (q (w 0x123c17d8aeb9692 0x1a4433f86b50926 0xf142d985b100b6 0x1b3c1bc872108ce) (w 0x296447842fb8a86 0x223c36d83291633 0x3542aa88270e6e 0x2d9c3238473085a))))) (q (q (q (q (w 0xc841184b5b89d2 0x774167867b12c2 0x2d6c064847296cb 0x2d925adc4e916ce) (w 0xb3c1784b658486 0x1b6c19988f096df 0x11cc40187391126 0x3544784b7189d2)) (q (w 0x9145b78b7116e7 0xb54190867a96e3 0x2dd60fb82311602 0x123c5ad8b6516e2) (w 0x16c434886ab0926 0x7d40ce85b30b6a 0x1cfc3c44b5b83ee 0x2d8635e8b608f13))) (q (q (w 0x1ad25b2c2d30019 0x1a445b0868316b6 0xde439086bd0b62 0xbec41685430d9e) (w 0x2d860f8823096b7 0x258433d832106ed 0x1ad424981f7059e 0x16cc2d886910d06)) (q (w 0x2dde2c088f896e3 0x112c32a883b16e2 0x2d9c449846d0e72 0x2d6c2ee863f0dae) (w 0x1c8441682fb16be 0x16c42a18379033a 0x2cfc36788c90b6a 0x2dda17dc4e90d7a)))) (q (q (q (w 0x200c41d847301aa 0x20b636b88930e72 0x23bc2ef871511f9 0x2be447448f991f2) (w 0x1c5457c88dc96b7 0x20f448d85df16b6 0x35423988050e76 0x2baa39dc82d11f2)) (q (w 0x2dcc5a0482d8cfe 0x124c4168b75049e 0x195439d867f0d6a 0x16c402d86910896) (w 0x119c35e86cf0b66 0x123c4164aeb83ea 0x20b633f86b50926 0x354174857b1235))) (q (q (w 0x20b439d88f90cae 0x224c3d786d70bba 0x200c40387390e7a 0x16c3488aeb08da) (w 0x1af436785b30b62 0x246a39dc1f508ce 0x11bc32c82e9037a 0x224c39c87ab1006)) (q (w 0x240c38a8b570dae 0x1af44788b6d01aa 0x123c5ba473d89d2 0x165435a824f0926) (w 0xe8c39e867f1692 0x16cc2d886910e76 0x1cfc3d8473b89d2 0x1cfe1d3891a8e7b)))))) (q (q (q (q (q (w 0x1cea3d5cae10451 0x1cee59f88c905f6 0x20b2403c1d516dd 0x46c5ba482d80b6) (w 0x7540ec800d08c2 0x23e633f86910b2a 0x163c23980c915e1 0x1ce440188f90746)) (q (w 0x16c2ee86d71126 0x19fc27485b30b62 0x1a44416873b0d7a 0x1b3c23385b30b62) (w 0x23e606a8b52905b 0x11cc0da83a30b29 0x23e606a880111f2 0x2b863298b4305cd))) (q (q (w 0x2bae5af833301aa 0x11ba5a0c78f0451 0x1b5a4fac6d713ea 0x2d6e2378b438ca2) (w 0x2d7e329865913e9 0x240a5b3c64f0b01 0x2d5c36b4b718e2a 0x13a440187391126)) (q (w 0x2dce1a78b6e9007 0x2dca5bbc7e907ad 0x1ce441d8583036a 0x246c5ab86d71126) (w 0x150c36787210d06 0x1af4401846f0caa 0xd04118480389d2 0x1cec5b8880296e7)))) (q (q (q (w 0x200e4168b3f05f6 0x150c390834f14b1 0x8c2416c6830d9e 0x20b25bcc359068e) (w 0x2cfc17d873b16e2 0x1b7a17dc8030192 0x194436d473b938a 0x1cdc400888f08da)) (q (w 0x20b6436886a9007 0x155431c886b9056 0x293433982f696f7 0x1ea4448875896fb) (w 0x2e0634886b096ff 0x2c5a5c1c67d0b62 0x23c448d8b858532 0xba25c3c8df123e))) (q (q (w 0x1cdc3d488011532 0xba45618b869713 0x3447881d701aa 0xb1c5ba82d7059e) (w 0x75e48181b503c6 0x1f1439c87830415 0x1a4418283630712 0x237c14c81b503c6)) (q (w 0x240c0ce81d71206 0x1c1c385867d0d22 0x2b0e01582f283af 0x1ad4249848f03ad) (w 0x23245c1867d0d22 0x75e02d85b10b66 0x247a247c24b05e5 0x7d45c1870703ae))))) (q (q (q (q (w 0x2e2e06a82e883af 0x5b25c6c4371161 0x64457a4b8f810a 0x2e4e38586b09723) (w 0x17fc2c94b958cfa 0x16541d18470972f 0x2e1e4788b8701aa 0x25ac5c3835d16dd)) (q (w 0x1ce444d88010f06 0x1f0c3e287410e6e 0xdb429683890f82 0x2e54481819d0532) (w 0x78c348862911be 0x19f446485b30b62 0x1ac20ebc1f503ae 0x1a4448f87838e0e))) (q (q (w 0x75e0eb867d0b62 0x11c45c3c9df0eb1 0x1c9c3928004972b 0x287c0de894e9733) (w 0x75c4914b9b8cfe 0x200423741d785f6 0x2de457f42fb8e6e 0x16c400c1f7059e)) (q (w 0x1e16436878495ff 0x4240974b9d8eba 0x2e861948396973f 0x102440989fd0dfd) (w 0x2e2c2a986531592 0xeac1eb81bd0a46 0x1c9c39687cf0fd2 0x41400287250e56)))) (q (q (q (w 0x4bc238806300ce 0x1e9c3ff8825026a 0x67406a844d0eae 0x2b224fec4e109ce) (w 0x12dc35a4ba3889a 0x119c2d885430d22 0x1c0a5d3c1d7174b 0x40418283630a4a)) (q (w 0x2e2c3298191025e 0x1ce43ab87a71142 0x354405880f0e82 0x7d44768b9b1592) (w 0x11345d38665143e 0x232434883b9127a 0x3545654b9b83ae 0x2c725d4c4e9174f))) (q (q (w 0x4042464b1d8a4a 0xee45d48a329757 0x226439e8b8a9753 0x1af42ef86d716be) (w 0x6f448387151272 0x238c49a80d515d6 0x13a40fa8ba911ea 0x4ba5afc67f0d06)) (q (w 0x2e925d4c46f170e 0x23240eb8b3f16be 0x6440994b3f9736 0x6f42ca890a96bf) (w 0x261c59c4b9b836a 0xf5c3f4872d0e56 0x194c16586ff0c22 0x11c41d18b9b1716)))))))) (q (q (q (q (q (q (q (w 0x138440088ef01aa 0x16cc2d8805b09ce 0x1d043ff87a70a4a 0x203c39c88a11016) (w 0x23741dc844d1592 0x2e9c4774b9b83ea 0x241c4878b9b1002 0x75c33e805b0772)) (q (w 0x2cfc383870b1192 0x2d4c0de89349003 0x153a47cc0d511f2 0x209c097838902fe) (w 0x23e439b87590f86 0x16c40fa88e30532 0x3540ce867d0b66 0xee456587071272))) (q (q (w 0x10c41eb417f81aa 0x1d143f489fd00da 0x1c9439587270e5a 0x4140858015000a) (w 0x4bc09a84710aa6 0x1d043ab87ff104a 0x11342928ac91016 0x139c06a819d0772)) (q (w 0x2b6a392c17f09c2 0x1d6a393c2990f82 0x4bc3e288f99102 0x27f61b681030712) (w 0x1ce43ad817b025d 0x10bc20b85531052 0x1fa41eb85290c22 0x27f44c3872b0e5a)))) (q (q (q (w 0x35439387410fe2 0x5ee1dc8299033a 0x1d6c39c87c515b5 0x238c14c817b026a) (w 0x1384392893903ea 0x1c1c06a817f09ce 0xa6456d417b833a 0x1d0439388da82ff)) (q (w 0x1134564880b03ea 0x6741dc88f511fa 0x2c4458d800c8e4b 0x5ec392805b0e4f) (w 0x75c59f87071002 0x14944f1417b9192 0x2e7a39cc4df0e4b 0x5ec592475b8316))) (q (q (w 0x119c0eb8b3f0cfa 0x5ee2d885430d22 0x2d8a0ebc34b0de5 0x1c0c133861b06ce) (w 0x5fc46f48018dfe 0x2dfc174417f8f82 0x3440dd88db826a 0x1cb43958005130e)) (q (w 0x67447882290f1e 0x27f628a86f48f1f 0x245a504ca091015 0x5ec48a4adb8946) (w 0x16c434886b482f7 0xd9c1b5878e964b 0x226c564896b0cb2 0x2cfe08581051016))))) (q (q (q (q (w 0x112c59f823316e9 0x1d044058ac9091a 0x6742d983b902fe 0x1e3a0bfc1f511be) (w 0xb7c1b3836b0662 0xe241c580630196 0x1d5c3e08133025e 0x404246880b0e82)) (q (w 0x23c446f829902fe 0x5fe0fa83b9033a 0x1e3e11886e11609 0x247a59fc70b1205) (w 0x128c48b8b3f02fe 0x14b4383867d0d22 0x2c944648b8302f6 0xb3c574417f8cfa))) (q (q (w 0x16c51d867d03ee 0x16520bfc17b02fe 0x1a0c57f4ae98762 0x2c96292854e95ff) (w 0x4d25a9c6650609 0x21c0564b8381a2 0x2e9632986da9737 0x1cdc3d4888f05ce)) (q (w 0x12344e485528e6f 0xee45998aae8f53 0x261c065812e911f 0x1cb43a0872b0eae) (w 0x1be44b987e91016 0x138c46f8aaf07ae 0x100c1dc888f09d6 0x1cac0848aae8e57)))) (q (q (q (w 0x1cb616383048e57 0x128c1e681910e55 0x16c402d86910d6a 0x7d40bd86811192) (w 0x11ea0bdc17f1246 0xdb41c2417f8762 0x1d0600e800c8e57 0x19ea3f4c52511c5)) (q (w 0x23c2447c45d05ae 0x1b720bdcaff02f6 0x12c435a46dd8d7a 0x287c0bd85b10d22) (w 0x2bc044844692e7 0x44423249878152 0xc6418e89610cf6 0x2bc4179824b0462))) (q (q (w 0x23c44cd82cf03ee 0x1ad425583cd07ba 0x16cc2d8805b0d22 0x25ce4b98a1f02f6) (w 0xc74192851902cd 0x248a50fc5430d92 0x12ac35a8aaf8cfa 0x2bfe0bd85b10d22)) (q (w 0x1e3a599c0750155 0x242c98b9708ca 0xece1d983b5005e 0xb5400484650cf5) (w 0x1b842ff823103b6 0x5aa370c5910b2a 0x4fc0c581570e72 0xc41258a67089a)))))) (q (q (q (q (q (w 0x4fc0a080090d3a 0x4ec5ba808d045a 0x248c1ec83b30d6a 0x11940fb83b9155e) (w 0x2bfc1e683dd0012 0x1a442d885b302f6 0x234118473980b6 0x50c17e867b143e)) (q (w 0x55a3c7c01d004a 0x5b4371867b05aa 0x16c1a58ab502c6 0x2423287390f1e) (w 0xf74557892307b2 0x5ec57f805b079a 0x1b8e34885b303ee 0x1c9239cc15106ed))) (q (q (w 0x1bdc26f8b3f032e 0xddc338822d0c06 0xd2c55a8739018e 0xb5c1828a67089a) (w 0x1b843718aab001a 0x248c383870b0766 0xf640fb82db0d3a 0xf3455786b507ba)) (q (w 0x7d42d98aff00b6 0x16c434883b912e6 0x2abc35a89b302f6 0xece34885b102f6) (w 0x1a441d98aaf0d61 0x1a0435a43b38b62 0x1a441d985b38962 0x1dfa1d9c17b0b62)))) (q (q (q (w 0x145423e46e1913a 0xccc0cb897e8dc7 0x222c3c682288f1f 0x25ce5b1861a8f1b) (w 0x287e1b884090c56 0x1c0c37f823f065e 0x228436b86db0a9a 0x2274440888d104a)) (q (w 0x1234557c80b101e 0x245c57fc52d0d7a 0x2d8e08c81010772 0xca40a6801d02d9) (w 0xdb44828abd0346 0x220444688a10e06 0x1234405880f113a 0x137c2748925156a))) (q (q (w 0x40408c8aab16c6 0x2af629686bd0772 0xc64063874102d5 0x5240d18377063e) (w 0x1d0626f8ab5028e 0x2ad40a381a31205 0x1a445a987410f1e 0x1af435586650cc6)) (q (w 0x19fc2cc8abd0a5a 0x1b5a355c6ab0d02 0x7dc35547418bbe 0x1aae1d9817b00b6) (w 0x13a435e8aaf1745 0x2abe22c84988f1f 0xc8e19283230cf5 0x1b62192c5250f1d))))) (q (q (q (q (w 0x186c55ec5e7066e 0xdbc42d87930452 0x2594445882306e2 0x22843f387ed0dfe) (w 0x227444083d7111a 0x202c40784eb09c6 0x14b435e848d15fe 0x16643c789148f27)) (q (w 0x16cc29683b30772 0x245c0bd85b10d22 0x1e3c25586b48f1f 0x1aac0bd85b10d22) (w 0xc6e18d83608d57 0x23c43c7c6830d69 0x16c434884ab15ff 0x2c725a9c6ab02f6))) (q (q (w 0x16cc47983b30772 0x23d434885b102f6 0x2c325b1c6ab16a6 0x1c5447e86bd0a4a) (w 0x13a42268b6311de 0xecc1dc88f511e6 0x5ec2d98b530d56 0x2dca355c6910b62)) (q (w 0x7dc5bc4b0d869a 0x1a0c52c4b538d56 0x1aac0bd899b16a6 0xd4c11846ab80b6) (w 0xc9447843438686 0xee434e859914ce 0x1bfc50d8634864b 0x2d4e30982851337)))) (q (q (q (w 0x203c2c186551591 0x228444e8881106e 0x4043c9480f9136 0x203c3818363060a) (w 0x14942ef81bd0d7a 0x2494494892d11c2 0x1064321832511e6 0x12ac1e683d90806)) (q (w 0x1adc332867f0d06 0x16640fa85b30d62 0x16c402d83b90d22 0xecc367817b0b6a) (w 0x12c44e8417b8d56 0xece34186b0864b 0x11fa355c3a308f5 0xdb438146b788b2))) (q (q (w 0x195c2c147938a6e 0x20ec44dc2e9101f 0x224c3e688810f62 0x128c35a47b19132) (w 0x2a8431a4b638d02 0x2dce32a85a09543 0x162c1784ba78916 0x1acc333866d0de2)) (q (w 0x28b25d6c6830d72 0x90c1784a2d894e 0x2ebe12486f10ce6 0x1bfa5d8c60b0dfd) (w 0x22044504a9d953a 0x1a0425686b29767 0x8ac1168376976b 0x170c2b985ba976f))))))) (q (q (q (q (q (q (w 0xdd41184bb98d22 0x1c08f4bbb86e6 0x2ac441d4bbd8012 0x2b0c5b74bbf8db2) (w 0x12525e0c2cf1587 0x126a5e1c45f0a76 0x2f1634d811b08c2 0x1b5a5e3c11b0019)) (q (w 0x1b844054bc98c9e 0x259c4e1846e9017 0x2f2e03488b09387 0x204c2d3882f1095) (w 0x5b427e81569027 0x6ac1d0824702c6 0x1b645088842848f 0x212e2b785df0b46))) (q (q (w 0xbc23e8c88b0fa1 0x284611682d103be 0x2f3602c805b060d 0x325e7c1b505dd) (w 0xbcc5b780bd0056 0x108c3134bd1859e 0x185430b8a2a97a7 0x2f5e2b985b897ab)) (q (w 0x52a5ecc27303f9 0x2f345ec4bdb809a 0x46424d8307060a 0x1af4305884a97b3) (w 0x53401082f49097 0x25bc31a4bdd81e2 0x2f7e30585a092df 0xe7c1d083750685)))) (q (q (q (w 0x8c41a18b2897c3 0x2ca65f082b9055a 0x121a5f1c60b0c69 0x1682409c60b1026) (w 0x220441d4be58c9e 0x2ece5d988469077 0x212254ec6bd1539 0x14f42b4484990da)) (q (w 0x1b844214be7887a 0x9b408a81fc8dc3 0x1b62421c303060a 0xee42df4be98bbe) (w 0x25925f6c60917d7 0x14dc49e4bef86c6 0x126c2d8830697e3 0xc1a5fac11917e7))) (q (q (w 0x2fe60f18bf78202 0x51a41ec86d1079 0x1ad2436c14b003e 0x1a442e18bfb8cfe) (w 0x2ffe2e386b897fb 0x3b41774c018e26 0x3016136839e9807 0xdcc1ba82b90461)) (q (w 0xc0a603c39b0742 0x2ac443f4c0983ee 0x21fe35e869f0db6 0x1224558c97b10f5) (w 0x30362268c0b8d3e 0x1c44607c50f0de5 0x304e1b982309823 0xbba60ac9bb12c9))))) (q (q (q (q (w 0x16da60bc01f0042 0x2a1c2374c198c12 0x306e2268a878d3e 0x24aa60ec5f30de1) (w 0x305260fc92d0c16 0x113449b4c218a6e 0x9bc52d4c239256 0x309602785ba94b7)) (q (w 0xbcc17c82d114b5 0x2ac434f42f98742 0x309e07a847e9563 0x30a636b849d0c71) (w 0x15aa615c5371819 0x1ccc0024c2d87ea 0x30a635e8c288e67 0xca4617c3630735))) (q (q (w 0x30ce1568b0c9863 0xc0a61ac3631841 0xc1a602c375180a 0x303449e4c3783f6) (w 0x30e6080811917e2 0xe7c61dc3751619 0xc641bb4c3d8742 0x26861b689a0987f)) (q (w 0x310634681d905e9 0xc0a621c42d0ad1 0x9cc1834c4584ee 0x2692623c2cf12c2) (w 0x311c11849a58c16 0x168a624c6670d92 0x1a646044c4b8ade 0x313634c89609813)))) (q (q (q (w 0x30fa627c87b0d3d 0xbd261fc961188e 0xdb44d2448f891e 0xd8c18049a58a6e) (w 0x314e3828c5183c6 0x22f25e7c329179d 0x1f2a62ac299052e 0x9b418047cb8f9a)) (q (w 0x31662b785a498af 0x316e2ee86bb0ded 0x14dc3c98ad70911 0x40462ec6bd15af) (w 0xb3c61f82f298bf 0x318e38b8a3098c3 0xa6c4964c658d06 0x14c0544c679166))) (q (q (w 0xa6c4584c69809a 0x15c1814c6b923e 0x31be5d9870498db 0x11f2423c881108d) (w 0x146c2b24c718a0e 0xd541a2823098e7 0x30661dc8c1898eb 0x315e1ba8c57073d)) (q (w 0x11fa4e1c44d1385 0x3cc0a68c778046 0x1daa63cc66b0cba 0x2aec4b2476b8f9a) (w 0x31ee2c486ee9577 0x282a63ec6bd0f25 0x2bbc3e94c7f86da 0x2832577c3ab07ae)))))) (q (q (q (q (q (w 0x301a506cc7d06da 0xe6a619cc3d1866 0x259217cc35105f2 0x9340ef4c3d8a6e) (w 0xa44ba4c81804e 0x14e029827492eb 0x258213ac68316dd 0x1a4c59a4c838d2a)) (q (w 0x2bc63418af0966b 0x2d8a642c6950765 0x3b44bc4b638d26 0x2bce3428af292f3) (w 0x2ba25cbc685172d 0x1a3c6134ae98d16 0x2ebe1ad8bae984f 0x1042580c6991601))) (q (q (w 0x1a2c57644118a6a 0x2fd634b8bf495db 0x91a5bac69916e9 0x1cc40024247845a) (w 0x1ca639480048e63 0x11a002c72f0009 0x1e2c11440478e86 0x8a63c882288e5f)) (q (w 0x9aa120c7970481 0x1e8c166426b8f32 0xb363d282cc8e87 0xf5a18bc7b3062d) (w 0x1f9c1eb478b8fca 0x1e5e3f583d68f23 0xf5a3ccc7ed07ad 0x1fc420b43d78fde)))) (q (q (q (w 0x1e8e3fd8456882f 0x115a3d2c7fd08ad 0x205c26544578ff2 0x1ece41a85708997) (w 0x196a2b8c8330ae1 0x21d432d47e590e6 0x196e43b865a8fcf 0x105a3b4c89d0ed1)) (q (w 0x22442654417913a 0x1f9644887e48997 0x1d7a3f3c8810fcd 0x1f343a8475f905e) (w 0x11e3e680468ea3 0xc5a135c7cd04d5 0x22243ba43178f9a 0x1f3644487da8eeb))) (q (q (w 0x1cba3edc88910b1 0x22243c5472f9112 0x115e44484568f17 0x1ca23f5c88b10a1) (w 0x222c3c847299116 0x1d2643c87488f23 0x1de23b7c8790edd 0x21e43e9477990f2)) (q (w 0x1f7e43c87de8fa7 0x1e8a3a1c8790e85 0x217c3ea47a390f2 0x1d2e42f874a8fab) (w 0x123cfc85f0f3d 0x217c114400590be 0x1e5e42f87968453 0x1f5a3b2c8230ec9))))) (q (q (q (q (w 0x208c3f047d79046 0x1fb641187f68fc3 0x1cc23f7c823103d 0x208c3cc47319046) (w 0x1d3e3df874e8f33 0x1d9a3b9c7bf0ee5 0x1efc3be47678f7e 0x1ef63df87bc8efb)) (q (w 0x2f023a6c7bf0e99 0x1a245d747bf8d06 0x1fde58083008fe3 0x2b3a3fcc3db1319) (w 0xd4c12347fb8cce 0x1ff634d8bd8848f 0xe2a40bc1bd1135 0x292c172481f937e))) (q (q (w 0xb243d54823837a 0xb9c0dd882f8596 0x840ef483385d6 0x214617a848f106b) (w 0x208e52e896d1045 0x20ec42cc80f05c9 0x1b6444c88930e7a 0x16ea42fc1bd0bbe)) (q (w 0x21d60fa88738d32 0x21de3058c531895 0x21e630182510de5 0x11f423d83f90ce2) (w 0x141c440c4830d0e 0xb1613782c49113 0x222e0e782d305e9 0x22463518a850709)))) (q (q (q (w 0xfac515489b86da 0x22762c185850472 0x263647e860b11f5 0xbd2525c29d1415) (w 0x7cc0064acf839a 0x21e643c86ee9603 0x18e25d7c45d0019 0x1a421b821110d2)) (q (w 0x20f42c148698536 0x193c5ecc7ad1783 0x177c0de885f05ca 0xaac15b8c1298a7) (w 0xe7a609c3a10736 0x31d41558c8786ea 0x137c2a74c899826 0x32361d184809917))) (q (q (w 0x217e42f865318a5 0x1a6c08e8c69060d 0x9bc13c80a898a7 0xb4401582f0991f) (w 0x9bc1188a119422 0xbe41d0839b0fe2 0x324e3e783a89923 0x160c2c0878b037e)) (q (w 0x325e640816c992b 0x2f242c14c9985de 0x2b7a5e4c96d12fa 0x11ca64dc451089e) (w 0x2dea5c3c135170e 0x180a5bdc5e10866 0xbc41fe8c9d849e 0x199c33686f10de6))))))))) (q (q (q (q (q (q (q (q (w 0x277c54c82e6993f 0x9245274ca194ba 0x2d1a527c6f50de6 0x128c3594ae195c2) (w 0x1eaa5a3c6930d02 0x31fa651c1e503ce 0x1a246484ca58532 0x93c0ef4c9186a2)) (q (w 0x19cc17882f30056 0x82a653c6f50de6 0x2dbc18181b503c6 0x28441794ca9859e) (w 0xaac1184a1185a2 0xd8c1cb4cab856e 0x32be31385be995b 0xf5a658c51f151d))) (q (q (w 0x1ccc659c42f0866 0x32de36186fe996b 0xbdc30186730ded 0x5b464080870112) (w 0x18ca65dc6891973 0x19c424d4cbd8bc2 0x32de28f8cb6997f 0x1e52660c62f1966)) (q (w 0x18bc65987010d8a 0x286431c4cc39962 0x14842a74a198aaa 0x1cbc3da833e8a43) (w 0x33160ce8c7e867f 0x2f42663c2990715 0x33261678305023a 0x332e1b186890d36)))) (q (q (q (w 0x33363cc88550be1 0xf5a667c44f08dd 0x15542a984e70a52 0x272c2a74cd19966) (w 0x138428f8cb119a7 0x335e083873299ab 0x4d409980d3019a 0x6e41204cd98ec2)) (q (w 0x184c31587950676 0xeac38187050d8a 0x326c23784710a8a 0x10cc5bb87d30102) (w 0x1ef466a8437085e 0x20639980cd0e9a 0x9060668103025d 0x336403380630e66))) (q (q (w 0x33543b089e519a2 0xcee3548887110a 0x22fc1838c5317a1 0x82c1ca806903c6) (w 0xb3c34d8ca90422 0x32d23a6cb6f036a 0x19c031810309c2 0x4d4097854f0aa6)) (q (w 0x1d343c3875f13ca 0xac0ef80c90486 0x14b45b782f31902 0x1a240ff833b059e) (w 0xcee48a8ccb0322 0x1aa43a6c7851105 0xc040c58b688f0f 0x82c12181e3072e))))) (q (q (q (q (w 0x6d401581df0192 0xd8c1678b6f05e6 0x221c3c4876103fe 0xc1c3338a1896d3) (w 0x4bc66881010102 0x19c03181e30322 0x6d406482110416 0x32c41678b6f05e6)) (q (w 0x26744f2882d16d2 0x2a0c3b0878913be 0x21f443d88851106 0xcec49d86a9110e) (w 0x245434486cf05b6 0x1384290408186f2 0x14860f5820a8677 0x2d4c3f2860b0afa))) (q (q (w 0x1bcc2ee86bb0c6a 0x137c2a283ab0dea 0x4bc23784710172 0x18c64d8b45019a) (w 0x1df466c87d300ce 0x1e243b08cd116ee 0xcec219842f13be 0x82c5fc812e8afb)) (q (w 0x2da626f8a809433 0x11ba5e8c5550c72 0x20944ef899d12d6 0x137c5fcc54f104e) (w 0xe6437a836318a7 0xac0ef87f1049e 0x14b417982f10192 0x1a240ff82cf0322)))) (q (q (q (w 0x21c2040c9150102 0x9045a247f18af2 0x32cc66c806700c6 0x10bc3b0833b16ee) (w 0x6d417b4ca98866 0x221a665c2cf0192 0x20b45e8887d0afa 0x1aa444289e51106)) (q (w 0x18a42a187230322 0x15f604089150d12 0x3342354c6c90de5 0x2c4c3794bd18676) (w 0x14b40ce86891916 0x1f043e4899d13ca 0x150c391836d0712 0x2c4e488819d0c52))) (q (q (w 0x2c4a5bdc4e716f5 0x25d2040c0810afa 0x5b42408cbb04a6 0x1a2428a80fb0dee) (w 0x320417b457d8ce6 0x1a2428a80fb02da 0x145407d8cba9627 0x15f45894c8b916a)) (q (w 0x2c4e00287548afb 0x16042c181bf0751 0x334622c857c9977 0xbcc0da80c91431) (w 0x206427a4a1996de 0x336e25f8cd98f16 0x286634d82cf1431 0x1a9c44387610f12)))))) (q (q (q (q (q (w 0x337e01783b699bb 0x126435d851b0e05 0x338e07d847c99c3 0x11f2672c6890a2a) (w 0x29cc0404ce781fa 0x1a6c1b18cc88103 0x2f7e2b78bde9993 0x1bfa040c35d0101)) (q (w 0x10cc2aa4c5b98b6 0x33ae1b7870299d3 0x1e54676c6c50a5a 0x2674148828517a2) (w 0x1a9c44289e510f6 0x18c083813297a3 0x24545e8808099df 0x33446454bd18322))) (q (q (w 0xa6c31481ff0316 0x1e525e8cbd10102 0x330466186ff062a 0xa1429685530c5e) (w 0x279443d899d0522 0x18ca645c6a7110a 0x2f446454cc18c16 0x5a25e8c35d0102)) (q (w 0x1b1c0d380e502ae 0x93c5fc84df0dee 0x320401581df0192 0x14b417882f31422) (w 0xd4434482cf1992 0x244414d88bf03fe 0x15f2645c1910532 0x24bc22c8351034e)))) (q (q (q (w 0xa6c45f893b1916 0x18a404082991222 0x1602040cbd103fe 0x13a42aa457d8bbe) (w 0x322e35e8be897a3 0x1cbc661c7b50671 0x32ca668c3111993 0x155435f83110f2a)) (q (w 0x2f22678c6df0dae 0x330a679c5df09d2 0x10cc35f83110f16 0x18e436f86d7085e) (w 0x25f467985df0372 0x32a457a431189d2 0x18dc20985529953 0x32a2661ccb307ae))) (q (q (w 0x1a9c443888513ca 0x1afc64a4ca98322 0xc3460a4c958c9e 0x32a6654891499eb) (w 0x18d41c4826719e1 0x33cc2ef83110372 0x1b5a678c4e912fa 0xbda668c6df19a2)) (q (w 0x2fa41948cf7859e 0x16042c3864f036a 0x1a3c07d84810746 0xeda67cc5df08b2) (w 0x120467dc3fb0052 0x1a3c07d816d19fb 0x334426f8cf899ff 0xa1414c897d05b6))))) (q (q (q (q (w 0x25b449185df0522 0x2bd267cc6a710fa 0x3406353888513ca 0x32a40408cf91235) (w 0x161c03383a899f3 0x33d43ca4d038422 0x99c1c4833899eb 0x340c0dc8cf5044e)) (q (w 0x330c3c587bd0f9e 0x1b5c271854b0a8a 0x10bc2198c9517d2 0x1f2c2ef86390c6a) (w 0x279443e897d12da 0x20b44438789110a 0x286219cc6a71106 0x1d843478789069e))) (q (q (w 0xe2264ac6a7110e 0x1b0436d4cc386d2 0x248c19c891a99eb 0xb6c654846719f2) (w 0x19e467f4ca98102 0x69c0b68c8105ee 0x249434780fb069e 0x241c66884df09d2)) (q (w 0xa641428291116a 0x177c0ff82db0536 0x6741884cd1926a 0x24f4668833919e2) (w 0x27944168ca9126a 0x221444187cb12fa 0xb6c353888710fa 0x27945aa40818102)))) (q (q (q (w 0xce64be8b1e8623 0x2f1a654c5df163d 0x2044904cd1823a 0x96c12f87008103) (w 0x96c12f870499e3 0x4cc020820c99f3 0x33fe3c4876100c6 0x2794682c19116a9)) (q (w 0x1e72683c6a7110a 0xf9c15185ef0fd6 0x213c2f74d098472 0x8e41f3884f8f16) (w 0x1a9c18888849a17 0x343611c884e8623 0x15bc687c61b0dfd 0x89411a889d0c9e))) (q (q (w 0x1e443ce885b0546 0x344e397879a9a23 0x642c34d158546 0x10ec3c587f29a2f) (w 0x346e11c85ee9a33 0x641d487330fb1 0x347e00c81349a3b 0x348618987431681)) (q (w 0x1b7a691c61b0e01 0xe9441c4d25846e 0xcb467a48398bd2 0x2c4e58980dc99eb) (w 0x312a693c0430b49 0x4d2694c25f04b2 0x220a695c06701a6 0x1a942c18d2d907a))))))) (q (q (q (q (q (q (w 0xe9464d4d2f8ade 0xbba239c46f08e6 0x104c2d04c9b961a 0x19c68f4d31881a) (w 0x349e0208d269a3f 0x4cc699c761110d 0xf8c1d44d358d4a 0x34e61f38d1a9a6f)) (q (w 0x345a69dc56f0b01 0x2b9417b4d17837e 0xb3c64d89130d12 0x1a241a88b6e9937) (w 0x4d40648c9a9a7b 0xf541e9843a9937 0x8941f6884e9a7f 0x161a112c89d0b06))) (q (q (w 0x115a6a0c3e907da 0x11a623484c1016a 0x1024438856f0c35 0x11a438186ff1a42) (w 0x1e6c36280b30fb6 0xa8c68a8133026a 0x33e416d8235040e 0x1f4469b4d43933a)) (q (w 0x186c688885b09c2 0x193c68f86ff0812 0x350c69785830b0e 0x25b444387611a12) (w 0x21ec4ce8cf910fa 0x22144f2855307ca 0x311c64d4d098d4e 0x1a409981010d36)))) (q (q (q (w 0x1c0c32782249937 0x78c18583631962 0x40464d81b5041a 0x342403484310266) (w 0x14b467c81910aa6 0x1d84683869b059e 0x21f44b688870f12 0x22144f2887b133a)) (q (w 0x1602112c0810d4e 0x343264dccbb08d6 0x216c6914cbb87da 0x193c515879106ce) (w 0x25b46a085831a5e 0x1a9c43d899d10fa 0x34263ca885690b7 0x138406e4d0d9a36))) (q (q (w 0x326c32786fe9a23 0x1f646888a2b0812 0x343411487950eaa 0x33dc194838506ce) (w 0x4cc09a80c90166 0xb6c0da8207037e 0x25b444387610f96 0xf94146828110fa)) (q (w 0x67444289e50aa6 0x326e353887b133a 0x343465d83671961 0x34bc32788009977) (w 0x21f44b68cbb0b06 0x32ee353887b133a 0xd9c3278d0d0b05 0x32ec20487050dfe))))) (q (q (q (q (w 0x21ec4ce887d12da 0x154c64d83e50d4e 0x341c04086890a5a 0x674353888513ca) (w 0x896112828d0502 0x326e1b386c50e05 0xbba112c2251245 0xfb42c04cbb869e)) (q (w 0x348e69986a69a23 0x24c25bec68916f9 0x15bc6934d438d1e 0x351e22c84809a8b) (w 0x4c26a4c5dd0ddd 0x1f9422b84690176 0xc4c18686d90af6 0xa8c60a879b1a2a))) (q (q (w 0x138c274819b0a8e 0x21f44be88870ec2 0x21ec4ce86bd19e2 0x343a22bc2350d4e) (w 0xa8c05185450862 0x1f6c3a5879f0106 0xf46a287530eaa 0x4d40598b1301ba)) (q (w 0x81c0df84570266 0x1d8427584e9046a 0x33c454688870ea2 0x1a9c43d899d0d7a) (w 0x14a41b78c148107 0x7ac3bb87910f1a 0x345c2c282390ade 0x4d40598b131a3e)))) (q (q (q (w 0x1e243b0820d0266 0x1af4678887d12da 0x221c67f887b133a 0x102437f44318d4e) (w 0x1b6222bc5290aa6 0x10c2234c5eb046e 0x1e2c3cd82a300d2 0xb6c041819108ae)) (q (w 0x279427184eb09d2 0x21ec4ce8cf1110a 0x21f44be86bd08d2 0x1e2c3a940838d4e) (w 0x4cc09a80b301ba 0xe1206ec207037e 0x28ac36a820786ce 0x67422b80dd10b6))) (q (q (w 0x13ac27482db0106 0x221c3b087cb09c6 0x2674678888513ca 0x25f435e846910f6) (w 0x1b62041c6a710fa 0xbc00640dd96ce 0x10c62b788708547 0x892103c32d040d)) (q (w 0x246c0408d070106 0x8962fd81de8107 0x2ee06680bb08dd 0x28aa234c2391a49) (w 0x279443d899d08ae 0xe2c1c4830d110a 0xdac35388870f96 0x1a9c44387cb0712)))))) (q (q (q (q (q (w 0x221c3e5838b066a 0x13ac27186d30d4e 0x1a9c44387cb0716 0x7ac3be87d88da7) (w 0x19c108474b9a06 0x34bc3a54755837e 0x6e411f820b1a82 0x25b43b08cef067e)) (q (w 0xe2c1c4830d10fa 0x1a9c44387890f96 0x221c3e58cc28e97 0xb6c369874b0d4e) (w 0x1ddc22b87908da7 0x160c3278cff03d6 0x6e411f820b1a5e 0x267443e896d067e))) (q (q (w 0xc3444289e510f6 0x13a435388870f12 0xdac16d84e109ce 0x221c3e5838b0712) (w 0x1b4e04186d30d4e 0x82c06481b51975 0xc0c08081e3025e 0x30523a5c2cf12c2)) (q (w 0x1d2c3cdc3630a5a 0x1d843c489030d36 0x350a3a5c6a7110e 0x1d7c097479f8d12) (w 0x216e34d89608fb7 0x3372589cd23025d 0x2d9e3cf8903069e 0x1d36353874d0421)))) (q (q (q (w 0x32ee09a8b9d0421 0x1b4c041874b16cd 0x2d9e28d8c148e97 0x7aa66ec64f08ad) (w 0x193c38285a106e2 0x1ddc22b8409080a 0x9045a2872916ee 0x6d41058af50a8a)) (q (w 0x1a2427084e719ee 0x19c274891306ba 0x7ec1854af580c6 0x1c142d08363121a) (w 0x115c20484050c9e 0x2d142968b770aa6 0x4bc00681010206 0x2bd406480f701ca))) (q (q (w 0x1384273806700c6 0x84257ac2cf0d36 0x279457a81351996 0x1d843c48a8d133a) (w 0x1a9c443887b110a 0x20c489868906ba 0x1e1c50c4af589d2 0x348c1a789230d12)) (q (w 0x13a4369808315ea 0x240ab46d38e96 0x3ec240474b82d6 0x1b4e0c886d295eb) (w 0x1c0a64bcc9719ed 0x146c24b4ccb86c6 0x1b4c1884cff8772 0x1b1438043118322))))) (q (q (q (q (w 0x340e50882308da7 0xc440418cc51215 0xf8c1f38968998b 0x33bc1208ade92d3) (w 0x17b2687cd2b0676 0x8fc68ac79910aa 0x155443f86d712d2 0x347e35e833b09d2)) (q (w 0x115c68f8c951251 0x21f44be89df0d7a 0x22144f2887b133a 0xd4450c4c958d4e) (w 0x253c34487890ec2 0x6443538887192a 0x2040418311198a 0x33bc12087aa8103))) (q (q (w 0x1d8410380839a56 0xc4614682810f96 0x33d44b484071455 0x22642aa854f0676) (w 0xa0418888091062 0x1eaa188c4e9051a 0x33bc1208369066a 0xe241c582071a56)) (q (w 0x153c41887cb0ec2 0x20448b4a1989d2 0xa041468a9a8103 0x187c0fb85b8992b) (w 0xd3c07d8a58998b 0x27141034d1f8d1e 0x334424c4d2399ea 0x1f2c1c24d258d36)))) (q (q (q (w 0x274e4e983849a87 0x24826a5cc9b1455 0x2b9468140818102 0x353636486f69a07) (w 0x30ca6a7c36d14ed 0x182437f4d51834e 0x35561dc84969aa7 0x14fa6abc3630731)) (q (w 0xc4450c4d5987b2 0x248c50cc52d0623 0x32145b18707122a 0xc743df4d5b8b8e) (w 0x46c3fd800d0d9a 0x1c1c24c867b023a 0x1a0c5a384590946 0x1bd26aec2cf0d26))) (q (q (w 0x77c12780c918a6 0x1a0c5b787bf05e6 0xdb41ae8c53859e 0x286449187070a5a) (w 0x357448a890303fe 0x28664818d5b0aea 0x1354366831d1421 0x1c1c2e385750cf6)) (q (w 0x1a0c5a3845916c6 0x2edc68144d58d26 0x1acc2488c83188e 0x1a0c18889230e0e) (w 0x245428d89030d26 0x7fc1678a1909aa 0x11fc1fb83b68623 0x24074849188fa)))))))) (q (q (q (q (q (q (q (w 0x28665608ab689ab 0x2592560c6c90de1 0xc440404cd399a6 0x2dbc3df81de8623) (w 0x187c2de4d038d06 0x2b942fd86f08b7b 0x34ac5a24ae58462 0x25fa677ccef0482)) (q (w 0x35762968d5b8d7a 0x30fc6afcbb71a05 0xfdc1ef4c3f9906 0xe126b0c47d08fe) (w 0x147c3cc4b319662 0x147c5bb4d638a52 0x128c23e4d658a52 0x3f46b04d6788b2))) (q (q (w 0x279e4f3854e9ac3 0x19ec00687fb1ac1 0x17542d4811d078a 0x2d8c26a8499092a) (w 0x1a4c34184590946 0x279468745a9859e 0x18443e287c911f2 0x1fee1b68a770712)) (q (w 0x16a448a8b7b0a5a 0x246c481891f0532 0x2e7409945a983fe 0x78c080820f173b) (w 0x3586167830312c2 0x16a604083110b51 0x3f457882a308fd 0x17545f9811d001a)))) (q (q (q (w 0x11642518b6309aa 0x35a616786930d06 0x35a448a8b7b0ff5 0x246c481891f0532) (w 0x2042d4851b03fe 0x1c546a843118622 0x13a42a745a99796 0xd4441489230ff7)) (q (w 0x9fc099839911f2 0x20a642d8d610202 0x32449184e917f1 0xd8c1c68a5918a6) (w 0x1a4c34181ff1052 0x2d1c48a8c330a5a 0x10d42aa48298e2a 0xc442d48828886b))) (q (q (w 0xab411845a98102 0x69c1d048298572 0x2d5c2748b0a96f7 0x2c2e48a89230d7a) (w 0x340c62982431aad 0x2454341852d16de 0x7fc585835d168e 0x7fc6b44c53968e)) (q (w 0x16a4629870b1616 0xe82040c0810622 0x64404043118582 0x16a63de8cb28103) (w 0x1b5a585c3e30b01 0x1cec1c54c538d7e 0x340e4e2838a8e77 0x35461b6852d14ed))))) (q (q (q (q (w 0x355e2a789e108dd 0x18d2551c6bd1545 0x35862c18c4b0402 0x272e2a789cb0dfd) (w 0x5b26b4c6bd0c16 0x2de41794d6b8112 0x20448b4d6d81f6 0x2b0c11282f08103)) (q (w 0x896333866d0de2 0x35862b7860b1ac1 0x330a6b7c41d0c4d 0x34a41c44d71850e) (w 0x35d61fc83b69ae7 0xf02698cd310aa5 0x10142d04d77808a 0x34c66988d798812))) (q (q (w 0x153a295c52b0aa5 0xccc36c4d7b9382 0x13e627c83de9afb 0x11926bfc0c102ad) (w 0x12ac3594d818186 0x27944424d838d26 0x361e07682f29b0b 0x362630586bd1335)) (q (w 0x11fa4f9c70913e5 0x1af45504d8b8d02 0x1a2417c4aa18bbe 0x363638686ee85f3) (w 0x12cc6c7c69513e5 0x364e283847a9b23 0xb0a6cac5f30ddd 0x365e1d086f50492)))) (q (q (q (w 0xd1463a8829190d 0x22943824d99980e 0x30de34c8c369b37 0xf3a6cec82d0c6d) (w 0x1346124d9f809e 0x36864bd8488984b 0x1340a44da3904a 0x19442444da5860e)) (q (w 0x36a66d1854e9b4f 0x7f26d5c2d506ed 0x36b602d82770b6a 0x1aca6ccc70f1b31) (w 0x126a6d7c67d0e16 0xf3a6d8c1191522 0x126c6d9c4990842 0x27a26dac69308c2))) (q (q (w 0x327a6dbc36d0a5a 0x137c6d44225844a 0x77a6dcc44b193f 0x5326ddc02f0b1a) (w 0x36a26dec1470096 0xeaa6dfc97f0ca2 0x77a6e0cb990f9e 0x2c26e1c2f5091e)) (q (w 0x17fc37b4dc5810e 0x184c3628a2a9b8f 0x121c3828703081e 0x12026e4c97b133a) (w 0xadc1cb4dcb88b6 0x373e34782f29b9b 0x37462fb81d50b25 0x374e34885c70d61)))))) (q (q (q (q (q (w 0x37562db817b0b71 0x164a528c19714a1 0x17343584dd78ae6 0x3ac03a81429bb3) (w 0x170c2b98b489bb7 0x311613d8c449bbb 0x2ee26efc4590935 0x31b46414de183f6)) (q (w 0x3762636c2cf0d2a 0x19446d04dd98e0e 0x27fe2a989ff104a 0x153a6d0c05703f9) (w 0x15cc6ea4afb95f6 0x1ac26f1c6910b86 0x2d1a6f2c6910b86 0x184437f4de78e16))) (q (q (w 0x104620884169bd3 0x1ac435c8681096d 0x12344ee85a0882f 0x17cc4d78dd893bb) (w 0x32ac1d04deb8cfe 0x15bc2be4ded834e 0x37be50d86328afb 0x29126f8c60b1762)) (q (w 0x2a345d34a458942 0xdcc52d4ba792f6 0x30ae0848c2a9be7 0x1bd26f9cdf316dd) (w 0x6cc6444df58a0e 0x32261ac88068367 0x377a6fbc0f71881 0x15bc2c14df9823a)))) (q (q (q (w 0x14742298da89bf7 0x11a41c54dfd89c6 0x26ec3804469866a 0xc7c52d4dff8d7a) (w 0x19ea700c3a10736 0x1eba701c67f0ae6 0xccc42f47db8fb6 0x11e4016847c9c0b)) (q (w 0x2b12704c6811c0f 0x65459d4e0b80f2 0x383e25789bc9c1b 0x34b63508d2d0b01) (w 0x222a047c08f131d 0x1a5c24d488b8d1a 0x384e1ab86f49c23 0x53270ac2bd1559))) (q (q (w 0x38041774e178346 0x38662c784809c03 0x257a70dc3b10901 0x1a1c638495f8d0e) (w 0x5b400e81449c3b 0x1cf4420401d81d6 0x1264210849a9c3f 0x1a4c25184989c43)) (q (w 0x21c43d382e69c47 0x126c210853e9c4b 0x38a634886ae9c4f 0x38ae33e84ad18e1) (w 0x38b623e83f708fd 0xbca717c2970711 0x1c5c35c4e318d06 0x171c3574e338966))))) (q (q (q (q (w 0x170c7144e358d22 0x38de0c783889c53 0x38e624a80590931 0x38e21e3c3c7092d) (w 0x38ee34984590946 0x1a4c25387130d5d 0x38fe2f985929c7b 0x1aba720c0570935)) (q (w 0x120c6c9866b0b12 0x17cc2fc83b68907 0x1abe03982208bf3 0x1b8a721c19b1675) (w 0x297a371c68701de 0x1a146ca4a5f8ce2 0x30b661686f49b2b 0xe12722c60b1bfd))) (q (q (w 0xaf43264e47831e 0x392e0d2856a9c93 0x3841698461018d 0x117423e4e4d8226) (w 0x2b062f98ac09c9f 0xf1e29e8117078d 0x28f254ac53b1529 0x1a1460e4a3d8e22)) (q (w 0x11e433886ee983b 0x394634383f107ea 0x181259bc335166d 0x172c35a4e5384a2) (w 0x395e14c86369cab 0x359a72cc9cd0e09 0x288a72dc68101de 0x18843224e5d86ba)))) (q (q (q (w 0x397e0ff85d68c43 0x39860d180ed02cd 0x35626ecc67f1bb1 0xd8c1854d5987b6) (w 0x399622f84989cc7 0x87a733c2d7060d 0x4546d24e6983ea 0x39ae0d281469b4b)) (q (w 0xc2a736c70d1445 0x12c43594e6f8d36 0x19f43c14e718d02 0x39ce266853e8f07) (w 0x31f273ac05b079d 0x1a1c23c4e77933a 0x7d41834e798a0e 0x3d434782f49cf7))) (q (q (w 0x8c01681489cfb 0x1340278db09cff 0x26743c94e818d36 0x3a1634a85b29d07) (w 0x21ea557c69b155d 0x1af4743c69f1d06 0x3a2e2e387829d13 0x3a36167868d05e9)) (q (w 0x3a32747c77903d5 0x5441934e91839e 0x3a4e1998384864f 0x2fea74ac0eb0019) (w 0x3a5e34d85cd0956 0x2852138c2710c4d 0xaa41104a15854a 0x1a641814e9983e2))))))) (q (q (q (q (q (q (w 0x2c1634c8b049d37 0x260a4e8c4ad13a1 0x2d7274ec4e90d7a 0x19bc2c98b490496) (w 0x1c1c2f98a230dde 0x169413181e89d3f 0x15cc43a4ea18b42 0x34b62ef8d2c9d47)) (q (w 0x1a0416780fb05e9 0x13a435e89ca9d4b 0xd5c38786f49d4f 0x8c41a58d4c9d53) (w 0x33c06b87329a9b 0x200e27488029d57 0x1cd622e80e90e69 0x2a5627d845f1529))) (q (q (w 0x1b6a756c82f05cd 0x4246054eaf866e 0x12d40a34c0b889a 0x46425484969d63) (w 0x180630085969d67 0xd82751c5c51d45 0xf0a1b0c22b045e 0x39dc3d34eb5880a)) (q (w 0x12244dd896a9d6f 0x2ac629b836d1562 0x3ae61db83f10c8d 0x319275dc44d18b9) (w 0x12c46134c65894e 0x1ff65fa87fc9d7b 0x2b3a5fac4df10fd 0x4d2567c68f01fa)))) (q (q (q (w 0x87a699c6a31a66 0x21f275fc1cd003e 0x3b0634f85df1792 0x50a558c1091561) (w 0x26744b54ec38342 0x2f5e0fb8bd69d8b 0x1222763c5dd0b05 0x69c1cb49f993f2)) (q (w 0x3b2e03481349d93 0xbd2766ce810295 0xca437b4ecf8cf2 0x1e963cb87a49da3) (w 0x168a769c69d0e45 0x1a0c6c14c6f98de 0x3b5e1fc83b49dab 0x3b6635e85251761))) (q (q (w 0x3b6e2d9866d1cf9 0x3b7635e85250dfd 0x16f24ccc4e91331 0x108c1e641f183e2) (w 0x1cc0a145bd8b72 0x1232770c1151dbf 0x16f443a4ee38246 0x2c960c88b249dcb)) (q (w 0x3b9e34885c70b65 0x1ad2774c2d50605 0xca45404eeb8d2a 0x100412986029503) (w 0x3bbe2738ce89ddb 0xcf41d587d50f71 0x1f5625b8eea8f73 0x1bca778c69513a1))))) (q (q (q (q (w 0x1a543584ef38a2a 0x3bde23a8ddc9deb 0x1aaa77cc6710901 0x1a545fd46ab8192) (w 0x3bf620d856a9df7 0x153a77fc3e509e9 0x2b22780c525033a 0x3c0e22b84050ca2)) (q (w 0x18e25ebc69917ad 0x27e2782c3ed07ca 0x19dc5f6c48d17da 0x1a6418083030202) (w 0x298c2374f078a4a 0x3c2e2748ae09e13 0xed2786c32916d1 0x9fc5564f0f805e))) (q (q (w 0x142e2858c2c9e23 0x116434384a118e1 0x31c63458cfa985b 0x33ee23e816d08f6) (w 0x11f2789cbb31761 0x34e278ac5090d16 0x1a046b34d398c62 0x388e22c8e229acf)) (q (w 0x32226eac6911ba9 0xfcc7284c898d1a 0x2b063428ac09ca3 0x37e2701c6911c05) (w 0x1c1c6f54df98d36 0x28f63448a3c9bd7 0x3a62673c68f19cd 0xd3c7304e998b92)))) (q (q (q (w 0x7c62e481f09cc3 0x13523fcc4ff0ff1 0x18c468544d58d1e 0x20e627688388c63) (w 0x36d2685c69b1b61 0x64c6b84db18016 0x35b63478d6c9ae3 0x329a112c65d0449)) (q (w 0x65c6a84ca78d12 0x6ce38881b29aa3 0x2fca6dac67f1d3d 0x1a245724bf38d32) (w 0x27fe29289fe95cb 0x36d226ac45d09a9 0x13b44b44db58b9a 0x30fe34a8c3e92d3))) (q (q (w 0xf5a74fc1c91a79 0x2be278bc4e109ce 0x143c72e4af98ade 0x2df43388e189cbb) (w 0x145470cc6f30dea 0x35d278cc0fb06ba 0x1bd43388481005e 0x3ec1ae8a4d16fa)) (q (w 0x23225bec6870a2a 0x3bb40b64f1b9796 0xba278ec6f51ddb 0x18c1064f1f8386) (w 0x298c1754f2183ce 0x1bc426f832908de 0x15d433d4a638dde 0x3c8e1fc86f48aeb)))))) (q (q (q (q (q (w 0x3bd2792c3f71e1d 0x387c2c24f278ba6 0x12e42b24f2985d2 0x4bc4c889669e57) (w 0xbc2c683b69323 0x4142444f2d9c5a 0x3cc60d5856a9e5f 0x3cce03981f3043d)) (q (w 0x361634f8d850aa9 0x41479ac3bb15bd 0x11b279bc967090e 0x1ccc6e083d709ca) (w 0x13b45b5846c9e73 0x36279dc97d13be 0x71a06ccb990ea6 0x3840a34f3d846a))) (q (q (w 0x6c40a64f3f8226 0x19542444f41895e 0xd3c3478a589e87 0x10dc48f4f4581ea) (w 0x3bf677e85649e8f 0x13a42a689c912cd 0x3d2628786f69393 0x3d2e220850d0acd)) (q (w 0x3d3612c82630c6d 0x39e26f4c6511bd1 0x25b440b4f4f8942 0x221c43e873d1ea3) (w 0x33327aac6a51ea7 0x3d5e31986370472 0x39c24e6c9cd1761 0x222c26a4e718e42)))) (q (q (q (w 0x13c24b44d581d2 0x178c515488b8096 0x3d662c2858307d6 0x3d6e361852f0dfd) (w 0x3d76084853713f1 0x14c608485310911 0x28aa7afc7e30785 0xe0a7b0c52f0a6a)) (q (w 0x25da7b1c8990f96 0x10fc1ef49778592 0x12027b3c4431ecb 0x153a7b4c6610cea) (w 0x273a7b5c55307ca 0x391a4e7c6930e0e 0x129449d4e4786da 0x12c44664f6d91ae))) (q (q (w 0x7827b6cf6d0946 0x12ac4654f6f976e 0x1c1c4964f71924a 0x18544a84f739262) (w 0x1c1c7934f758c22 0x2a4c0cb8b2e9eef 0x20727bcc36d0a5a 0x61a7bdceff0f2e)) (q (w 0x3aac0a78185007a 0x1d9c40c8eff019e 0x3dac20483d70f16 0x1f043b4854f0aa6) (w 0x65c1c287c913ca 0x1b1465889650e0a 0x3de41b6852d0e06 0x34641498a2a9dff))))) (q (q (q (q (w 0x3df608784889ef3 0x3db634e8f6d1ee1 0x16e27b8c989060d 0x3dfe2b981f50b8a) (w 0x3bfc6a1cd43114d 0x1d127c0c19706da 0x3e0e03687459732 0x1dc60e287310ee1)) (q (w 0x3e165a0877903d1 0x1c127bbc67d1eed 0x129c4f94f878a6a 0x14742708d569f13) (w 0x3e3629287049f17 0x2aac00680730295 0xb7c06c4f8f9c16 0x15e405980430fca))) (q (q (w 0x1b5c24389670032 0x2b54237846d0db6 0x227c45089df12fa 0x149422686bd1dba) (w 0x1a6c08d84988af3 0xfdc7914f9188c2 0x3c8e0de82e887ef 0x3e4e11080210435)) (q (w 0x94e129825102d9 0x5125b0cb6114d5 0x2aba445c1171116 0x5c3b84aaf8232) (w 0xe723b8c2e505ce 0x18ca7cac2510492 0x267430886ff080e 0x3e5e441882d10f6)))) (q (q (q (w 0x3e660c781091321 0x186a7cdc0b301b1 0x3c46204f9d84be 0x39ee34c8e7a9f3f) (w 0x3e8634780fd0901 0x14dc7d1c1090911 0x1cf44ef8b509f4b 0x16fa5a8c88710fa)) (q (w 0x1a647bf4fa783c6 0x267429289649f53 0x15927d5c69f10f6 0x13c1e64fad8a12) (w 0x2ddc3ef83c29f5f 0x3ece08c83069f63 0x3ed60a580bd0299 0x26747dbc6bd1315))) (q (q (w 0x2a863058aa09f73 0x1c044b2853317a9 0x3ef606a81309f77 0x21ec4bd899d1eb9) (w 0x169a7dfc60b0d4e 0x179c51545a79aaa 0x21be583886e9aab 0xc12583c1190295)) (q (w 0x3d026d0c3031b42 0x1ccc7af4f4181e6 0xc2c1dc8baa9ebf 0x3f0634c85bf1757) (w 0x18d27e1c02d0769 0x2d742c84fc58bbe 0x11543f24b5d8b26 0x3f2607581429f8f)))))))))) (q (q (q (q (q (w 0xe0a02bc05717b5 0x1ce40634bdb86da 0x3f2e0c78c7e8e73 0x327e6c5090acd) (w 0x129c1e64fcf81ee 0x3d3e22c8f4e9fa3 0x141c34384591c0d 0x38de1b68e369fa7)) (q (w 0x160a24cca910931 0x28aa7eac23b047e 0xcc43ca4fd784ce 0x27ac1c14fd98656) (w 0x3f6e3058d5093d7 0x328a7eec6650605 0x2baa7efc2c90596 0xcd45154fe189d2))) (q (q (w 0x1d140354fe3865a 0x3f960ce83888e8b 0x3f9e35f84e50dad 0x3fa624d8d9f0289) (w 0xe2a02dc05b1c81 0x1b846254e4185c6 0x19ac37146e1962e 0x3cde1d38f369fd7)) (q (w 0x1dea7f6c3331f01 0x138c5ea4fef8e62 0x37ec10085a29fe3 0x262a7f9c96d108e) (w 0x228c5f4863506f6 0x2a34424897d10ca 0x1af430585df108a 0x3fde1b687049feb)))) (q (q (q (w 0xe2a7fcc0ef028d 0x178451549e793ce 0x2b645d84ffb8bc6 0x3ff67fa8bde95b3) (w 0x30a27ffc1bd05c9 0x29d41c14c2989be 0x1541e750019f6e 0x400e1b6900080ab)) (q (w 0xb92802cbd50dfd 0x185437f50078592 0xccc72350098a52 0x402e35188870f96) (w 0x842806c59f0419 0x1612807c1b9051a 0x391a808c1bf074e 0x5c2c250138652))) (q (q (w 0x405e1b386d2a02b 0x37a62028de9090d 0x18da80cc5090901 0x4076203901b8c22) (w 0x1b5a80fc2990705 0x32ca810c6bf097e 0x408e2a7855309c6 0x4096082810b0e65)) (q (w 0x28ac360832f0db1 0x40a611b8a2aa04f 0x154a815c6bd1761 0x182c7ae502d9966) (w 0x3a4e0ce8e92a05f 0x1e5e3cb881d09e5 0xf94319481d87d2 0x21f44be85e50dae))))) (q (q (q (w 0x2a6a818c883105a 0x262a819c36b06ce 0x113479d503597ca 0x40e6011814ca06f) (w 0x21ea81dc02308f5 0x103c1eb4e779cee 0x1c442878e12a07b 0x410607c817ea07f)) (q (w 0x2ec4821c64f0b45 0x102451550458c16 0x1cbc3da833ca08f 0x412e1ab871aa093) (w 0x10d27e4c0791f91 0x99c2d1443589d6 0x3cc0a4504d84c2 0x1ce616b8738a09f))) (q (w 0x3fe2828c68d14b1 0x67c7174ff98346 0x4156274887ea0a7 0x415e031810b0261) (w 0x3e6a0ccc1991495 0x303424390598086 0x1a9443d897b089a 0x20b7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(14,66498889919009148279898245),(35,130868802688602808906743815),(41,13825794191),(42,126457663250575),(43,972869339471618183),(45,9076770979996205637767),(64,8412530502476195242009),(65,693272113813509267138646638617),(71,66498963782546636447826053),(93,12544200348019135275027),(108,1918569481602930360324),(110,114861087508179586625601596),(169,1126021967399051411),(189,1121523314164293729),(190,84122639433780),(191,8449599696438547349637),(204,4464621008333893214225),(217,139103321989265),(235,9445872513900345000110),(248,9076883578782177681577),(259,1441220604597854240),(274,77380587620352029118341288),(276,220455974060076),(288,1261054627055607827),(291,9445746381769931915410),(297,1067474069577007252),(309,130870278536229392593764366),(312,131957436039345),(314,136901815607460),(337,108312969494662),(354,8855301951524280041616),(358,1819486138784964626),(375,103366241058964),(380,9445872482560035258516),(381,1878051627853299732),(384,12752044182),(388,2892057),(392,9445818439364976574609),(395,130870721258093759498174490),(397,9298023808193998979227),(401,9076897086833086128283),(402,9445854497302006898841),(403,9224227824150620029075),(412,229256563884124),(413,1585320401255964704),(415,4575067281746565644332),(417,12953559214),(421,16980091054),(432,1135012671898681519),(448,160950945671151468505186172948),(473,1153058410315186357),(483,8302007728900203028615),(491,224306412503116),(507,1153060606586691772),(520,8377581055865370199753447348756550),(523,77380440041898041254002840),(536,15237560100670256332850),(538,12987070831176427241489),(555,14094897806459651350560),(561,1387176308752285716),(564,114859759342597481028755488),(569,841829755485587614731245502468),(573,990910679573102740),(577,348491185613331859818718580726797480648852),(583,1098977826827509908),(584,73752887684684622807072900),(587,999917878962077846),(588,9076798002144061210774),(590,3121521),(613,126035018123768025208995866),(618,972894629648474259),(622,11843233067774922489876),(636,1013431426489106636),(645,77380587521266241387331744),(656,732949363068038787095003955206),(661,1585320400517718048),(664,1540281106178916377),(696,222108194734179),(698,75566940623003356736667826),(700,309518259008063673663643885592),(702,13134644792563942072388),(723,886432171481282684980134993958),(724,1427703210793713745),(729,1121531562716471449),(734,609136625549358436973200851078),(764,1139543212782297220),(768,73752924623204367514050724),(784,77380144848956864486310063),(792,4575283472122811891761),(801,633901471333153050184327495884),(813,1927607717301207090),(852,9445872510600199241915),(853,990910679572062229),(855,8560081976655523029127),(859,9002984003701568995476),(860,140754200363224),(873,210014103388219),(878,1711436585126035516),(880,33249260523574189116170278),(881,1139529467276443801),(890,1153060608667254972),(892,1540284404713701401),(914,3579082729299630407712),(915,16980025478),(916,216055242866692),(917,175926223011872),(918,135252682129459),(919,213858904293420),(920,222652312633348),(921,224851335888900),(922,959366236768223379),(923,15385147558008749203476),(924,63475689939775532546818195),(925,37782916774043986845630496),(926,3547445),(927,125350030385157),(928,14020088513050473963612),(929,1787960941393371154),(930,885524789128048197636),(932,3252489),(933,66498963705999736433639557),(934,544961945942654984),(935,3350799),(936,3547409),(938,10920927381589449711621),(941,1261096412188450836),(943,3514649),(944,3547417),(946,3318043),(947,3350811),(948,3383583),(949,3547423),(951,3252517),(952,6247229764068414440926157362839558),(953,3350821),(954,3186983),(956,3252519),(958,3350823),(961,1139547611433148648),(962,3481897),(963,2433145),(964,3547433),(965,213861052039244),(966,216057927548972),(967,1121531562716496053),(968,216060075294796),(969,210014908899393),(970,224854020571180),(971,4575224926977527496780),(972,222657145061452),(973,105011750051937),(975,134702322122836),(977,14647120165776485146642),(978,27204004159657838140555282),(980,29319919505397767626555414),(981,2140029502323630850052),(984,14056905428455328612372),(985,224307217989731),(988,2515266401832800720248480370884612),(990,3350845),(991,136901815607429),(997,3547457),(998,3187015),(1000,3219781),(1001,3252549),(1002,75264635327076909601947800),(1003,3318085),(1005,1391629878721429524),(1007,3252551),(1008,3318087),(1010,1878068121400131634),(1011,1896082519909613618),(1012,963862685744357416),(1013,3219821),(1014,3318097),(1015,3318109),(1016,124826092371712337643085874),(1019,127006345101462),(1020,9445872508950864920789),(1021,12987070831177568526368),(1022,70427898954381372505260185),(1024,945823066384058867567972327468),(1025,15385147560759206117436),(1027,1099004215777730733),(1029,2810153),(1031,1603340847750209572),(1033,34155954856778657585217574),(1035,107605761626495690282967060),(1038,4575224926977527496773),(1039,544971293066657824),(1041,15385039458423552778281),(1044,132504104681649),(1046,3481969),(1047,1955584580685928644612),(1049,762589200042650530363560067078),(1050,1026915284316102793),(1052,1878069770868924493),(1053,3449189),(1054,3481957),(1057,74357424264355398253084825),(1059,3449191),(1060,3481959),(1061,4612194981816908087334),(1063,37480832969667857997201452),(1064,73752887527039391577047177),(1068,107605761626495690752827428),(1069,118210252152982),(1071,4612194980714644938793),(1076,34156139337704901708029969),(1077,3023201),(1078,972865490711134341),(1079,1661881595122647120),(1080,1860053722890649650),(1081,1044962122311188646),(1082,1044962122311188649),(1083,115465624317555935648981086),(1084,633901773896676373164203933900),(1087,68727597662268),(1088,633901773527669423100053332116),(1092,633901773527669425848832401556),(1093,67103352950413652806238343),(1095,9224480056518695886995),(1096,544971293200973856),(1101,66524816048160),(1102,7220787912409933663545093641322532),(1133,16020111946448387969286152),(1148,3449113),(1198,12618036870511105556559),(1199,1139548160517644476),(1200,135252682383510),(1201,103366241099909),(1202,210015110283326),(1203,1540282755446382614),(1204,14021056788617746849869),(1205,210013029818430),(1206,3416421),(1207,1607847196761096240),(1208,28412966809682178847457288),(1209,33854018585804027250196524),(1210,108313439240333),(1211,11363577188362718978073),(1212,1098984424098644121),(1213,3383639),(1214,3416445),(1215,37783433305411993916112928),(1216,37783433354953239219109968),(1217,37783433354953239219109920),(1218,37783433323428041827393568),(1219,594278926303732231058777817224),(1220,1071984270166614182),(1221,1720442135448969278),(1222,1080990366486618164),(1223,8117549265121833009292),(1224,28412966877236173258014740),(1225,1265563178176757782),(1226,1540282755446104086),(1227,117107988676740),(1228,12544348973408069525524),(1229,4501514521223411515440),(1230,3383679),(1231,3137917),(1232,563000536795193404),(1233,37783433377478385121067088),(1234,34155954825241364089143328),(1235,8744711522236567945300),(1236,228705801322558),(1237,1157564209166024768),(1238,1157562001754161216),(1239,9445872512251077689564),(1240,1612349146651205702),(1241,136903761535060),(1242,119305065365528),(1243,119307280253024),(1244,119305065463832),(1245,3137657),(1246,8117540287063797440665),(1247,2629753),(1248,2891897),(1249,3468402264857574031380),(1250,3121473),(1251,201766424133708),(1252,37782510954693660796125206),(1253,4501501003276764282912),(1254,36876406926330942429200416),(1255,9335174030110970544343),(1256,9445854497302006997205),(1257,4501428928088392564768),(1258,119307280056404),(1259,37783433282875301464145940),(1260,1855536379099480096),(1261,119307280056406),(1262,33249260510085932839911446),(1263,3416405),(1264,2892117),(1265,29319919527919614859722784),(1266,3514721),(1267,29319919527907518755242016),(1268,1720437186975481918),(1269,1391648023146627120),(1270,118210252128406),(1271,1878030185027371028),(1272,210015110414430),(1273,1139547611433017560),(1274,37783433354950489835978772),(1275,1535756613347213332),(1276,14094852763866106617878),(1277,135251876823103),(1278,1153060608667197628),(1279,3579060207452061696022),(1280,3407993),(1281,2793593),(1282,544982289659494420),(1283,1873533183140954144),(1284,2810177),(1285,544971293200875552),(1286,562997786539589664),(1287,4501500985682430394400),(1288,9003038032051945513128),(1289,1112523260997050516),(1290,106115355779241),(1291,76473782561661419192287373),(1292,4612100385331395133472),(1293,3137905),(1294,3023207),(1295,33551713343925724721397804),(1296,9150274193224595308596),(1297,9445872508951536042172),(1298,139104663568468),(1299,139104663273524),(1300,544988887064903712),(1301,3320765255823988736044),(1302,1153058410180911319),(1303,1153055659521933398),(1304,140754200461528),(1305,16712114228),(1306,16442654772),(1307,134153036538003),(1308,1098995419684708499),(1309,117110136283270),(1310,9335178524913699397813),(1311,9445872513898734166197),(1312,9445872513900344999997),(1313,9076901584935490994326),(1314,9003024538847128756372),(1315,104464947265671),(1316,7305671843998910709895),(1317,4464621008333893271569),(1318,1153060609606779061),(1319,77380587606836832189685934),(1320,1585320400987488321),(1321,135256373248150),(1322,1139529467276443796),(1323,14832804046),(1324,134153036538004),(1325,105015844151461),(1326,3416373),(1327,1153060607593439420),(1328,1153060609002676412),(1329,42540427933790804630471768255534235668),(1330,25692699239112873404039188),(1331,119307280253014),(1332,30528992889958886600376340),(1333,1071984270166769830),(1334,1071984270166769833),(1335,16980025492),(1336,104465350074518),(1337,16980287669),(1338,3137857),(1339,4058707070319363227680),(1340,1391648023012311072),(1341,3514709),(1342,9297843613625530097688),(1343,88520954478656),(1344,1153060607592603709),(1345,3449209),(1346,3088705),(1347,544986138151632916),(1348,8302007694811517321352),(1349,1013428673683046536),(1350,3383655),(1351,210013029883966),(1352,14161330326),(1353,210013029646387),(1354,1139534415481462938),(1355,84122639843460),(1356,1531270607113969684),(1357,222105241501740),(1358,4612194985664729186352),(1359,4169459608299785142320),(1360,4612194981816908103728),(1361,37783101291024319976439840),(1362,972883634532065416),(1363,118209446723734),(1364,84122774061188),(1365,10268893316),(1366,1153060605781213337),(1367,999917878962200729),(1368,66526292484121),(1369,279804976653788186213557207060),(1370,10268876934),(1371,208915598639164),(1372,208915598770236),(1373,4612235516961863745596),(1374,14020088513050473570349),(1375,869298093920936096),(1376,9445872508951535780027),(1377,1098981675319574661),(1378,972865490711019653),(1379,74357940935341591244529842),(1380,1540284404713799750),(1381,3579082729299831734292),(1382,83023128215684),(1383,959366238378991749),(1384,33854018585810625662386222),(1385,277332120254960645426268086335),(1386,3449175),(1387,549486988798468118),(1388,36876406926329292692013126),(1389,136903762026582),(1390,175928370536496),(1391,3320765255821304053764),(1392,4612100396326377136148),(1393,623995533130310267332200071364),(1394,77380587633869974691815598),(1395,3449129),(1396,8560320698775009263749),(1397,4612100396326712680473),(1398,623994323909329235074650570885),(1399,3689754181594427990020),(1400,136901345706132),(1401,9335097462319832735908),(1402,9003002017000365523125),(1403,127006076666023),(1404,13134545706772720951337),(1405,4501442454832206561312),(1406,12147925126),(1407,1121531562716495924),(1408,92919940923524),(1409,73750083410241861267726360),(1410,9224471042172615540923),(1411,972895727750684808),(1412,1724931989905834064),(1413,13134568224772871299149),(1414,106115557138606),(1415,3514711),(1416,16980025491),(1417,544953148775776276),(1418,210023566794846),(1419,10920927384338698674214),(1420,134153036267572),(1421,16980025477),(1422,4612122915425703477313),(1423,208915598770268),(1424,1531278304836354068),(1425,76473634987712128990462130),(1426,1585320401323089945),(1427,13134568224770857803817),(1428,140753663172768),(1429,29319919527907518889558048),(1430,9445854497302007029976),(1431,19647332235247982129446932),(1432,37783433354935644885319712),(1433,62870046267194771252543621),(1434,1153058409375523029),(1435,14020088513050473668653),(1436,436896997308571656),(1437,12987016787982039646225),(1438,1153058410315186260),(1439,141304224751680),(1440,217707194990636),(1441,1711436585126035539),(1442,218254266122244),(1443,140754200223957),(1444,9187541525778134745284),(1445,1873515038850056200),(1446,1153027620096827559),(1447,1531274456545517588),(1448,13909259409475521249300),(1449,4501514520122959978537),(1450,193520556802080),(1451,131956697178221),(1452,10330361346455935041553),(1453,114860497212369227316109332),(1454,604186074354943536044875022504),(1455,1261061223655587848),(1456,71939646596761015184359593),(1457,136904768676053),(1458,99517815898244),(1459,122603936096318),(1460,1153060605445120093),(1461,14020088513049064480837),(1462,15503515688),(1463,134153036538020),(1464,141303956250688),(1465,1612349146651058246),(1466,73752998410183409520664726),(1467,217709342736460),(1468,12685058222),(1469,1153027620096835729),(1470,1153060608130326709),(1471,2531609),(1472,1153058410180968679),(1473,10330415389651463372805),(1474,89464680070542517336350758),(1475,27808430103891370167140360),(1476,15384967400829044949012),(1477,11363577184513824161817),(1478,79172421296209),(1479,8117414157133011886213),(1480,193520556703769),(1481,9335174032860555051201),(1482,1265558230038773780),(1483,9335097462319832473764),(1484,213856219611140),(1485,7674638263316085088398),(1486,1337586683192983560),(1487,1261055726567235604),(1488,869299193499615293),(1489,1540284404713824326),(1490,1711436584052031539),(1491,15237506057473788264470),(1492,27808430166941764950343700),(1493,846825343151766330858523050071),(1494,77380587629359780008001717),(1495,117112149426308),(1496,1720442135448969310),(1497,3137895),(1498,1153058410315129045),(1499,12886466733),(1500,1121523316177813670),(1501,12953575596),(1502,117657945956485),(1503,1607853794636169276),(1504,1914089222039158820),(1505,9076811514592278274246),(1506,118761685827731),(1507,118207634522244),(1508,15385147566807594008612),(1509,79167588868105),(1510,135253286338695),(1511,99515734925349),(1512,12987070831176964505632),(1513,131957435981998),(1514,4095641104608263618604),(1515,1071984270167023791),(1516,1391671665264181284),(1517,175926223011888),(1518,73752444805181622010978437),(1519,1612350795918647366),(1520,140750441808032),(1521,1657386792527913008),(1522,1612356293946564678),(1523,77380144799408473029337248),(1524,14020088513050473963580),(1525,9076870067985174544455),(1526,7748727293939270622022410609287190),(1527,210019539722334),(1528,138552827412575),(1529,70428452361209934345814166),(1530,121504424468540),(1531,135251876954135),(1532,29319919527918514005606420),(1533,1121531562716602584),(1534,136904701681880),(1535,1153058409979633880),(1536,1121528813870391512),(1537,103366241058969),(1538,9445840957362442461344),(1539,1153054008711544992),(1540,127006345150639),(1541,544987237797503001),(1542,544987237797502998),(1543,9445872513900345041084),(1544,9335178535359395406012),(1545,1153027620096704657),(1546,68727597678654),(1547,103366240837765),(1548,9076843046387409870919),(1549,544986138285875220),(1550,9445872513900143747260),(1551,1080990368634101844),(1552,68727597621310),(1553,1035945576267300947),(1554,9076843046387410083975),(1555,7969952822025031950489),(1556,8154023892662698508336),(1557,66526292647961),(1558,1139534415213011092),(1559,1153027620096704575),(1560,1153027618216861757),(1561,1153054008711487648),(1562,105011750051927),(1563,127005539614855),(1564,9297848146914052087893),(1565,106115691421877),(1566,210015110225982),(1567,9187505474987661525142),(1568,1031423832416747653),(1569,9445746397715736297553),(1570,135255970693295),(1571,135252078354582),(1572,1139548706582134934),(1573,1612349146651205670),(1574,127006345175190),(1575,3375225),(1576,10066845735),(1577,1711436585126035547),(1578,1080943079768596521),(1579,1153027619224289430),(1580,1612345298226036774),(1581,945862663575123158567989649502),(1582,562997787680579606),(1583,680112269048823873),(1584,9076897068139441995924),(1585,1121530462735106241),(1586,1121520016703365301),(1587,8855391997672062066729),(1588,6494006103054195196039),(1589,131951059410985),(1590,136901949825159),(1591,4058747620860099018790),(1592,134704470204557),(1593,9445746396616224669791),(1594,139101174472878),(1595,73752444949314401467441285),(1596,9113664467040757555333),(1597,633901773896676369315980345541),(1598,210015110225985),(1599,66524815949856),(1600,125355601207437),(1601,136901949825174),(1602,140754200363189),(1603,1153027619291521184),(1604,15369412781),(1605,1711436585461653564),(1606,9003002017000365129797),(1607,7047444454062500708488),(1608,77380587534764394274947232),(1609,1747442840008957956),(1610,1819489987478298665),(1611,604183656060397776692957151380),(1612,68916889132202542184530068),(1613,210013029670971),(1614,1080994217999302821),(1615,66796730625444760787353622),(1616,15384967400829514850324),(1617,31131979875570177766735876),(1618,544997681681211424),(1619,77380587534779238151790760),(1620,1711436585461653596),(1621,106115355779217),(1622,869298093987987519),(1623,609139043400997661833436709030),(1624,210013231210558),(1625,1837530776884428881),(1626,34155733477832071730741252),(1627,210014103674971),(1628,344406301646204036991230573809203959464081),(1629,14508622630536774728974344),(1630,13577312605488041033805),(1631,9261373529272213880982),(1632,1657386792527913040),(1633,1441187618108071968),(1634,9076883579334148505775),(1635,11806425149670160670752),(1636,2361457992901419450412),(1637,210019539697758),(1638,37480722248671019093557292),(1639,1531274456948449300),(1640,14429642884),(1641,4612122919274463871008),(1642,436899197338763296),(1643,1841985993033531396),(1644,4575211414528975290444),(1645,4575220423377497473100),(1646,14094897793815267631136),(1647,125358017388709),(1648,945862059185982327999849218110),(1649,9003002018649834406069),(1650,1139529467276443829),(1651,8117540287063797440645),(1652,12987016787981905797152),(1653,210014908956731),(1654,25636380731),(1655,14647975849153043628057),(1656,210014908588079),(1657,126035128889805808591347748),(1658,1711436584052072507),(1659,1098981675319459988),(1660,210013029539887),(1661,66498890031626629103747220),(1662,73752887702699021316554893),(1663,972895727079120967),(1664,66526963695648),(1665,1715907196182986784),(1666,193520556802073),(1667,66526963793945),(1668,200664764760108),(1669,972895730300928153),(1670,307042983687456031321362907180),(1671,7140101456226975225653219201122329),(1672,13134536697925876686916),(1673,167679415926828),(1674,33853944789827131569438764),(1675,13134568224769045602309),(1676,4132476041012858945552),(1677,13429788193594314162225),(1678,3099395315889445421062),(1679,14295769269),(1680,2324523968508660645906),(1681,563000535318749216),(1682,999917878962176132),(1683,1612345298024325127),(1684,1612345298225864751),(1685,10330559509787811454981),(1686,4612231016111485501508),(1687,544994935452770340),(1688,108211847827261846859669536),(1689,544953148775759880),(1690,544953148775776264),(1691,1459212464192790532),(1692,1639378441399312433),(1693,1603340847884836932),(1694,139101174407332),(1695,1513271053555212304),(1696,1603336998922854436),(1697,1724914395572043808),(1698,1612345298225651719),(1699,9003002018100078477460),(1700,9445872513900345000045),(1701,945814603091556729632995000364),(1702,9335151509363248971948),(1703,495447640419729440),(1704,60479649620016),(1705,210022760923230),(1706,309519165997544756920166334510),(1707,29319919527918515347783700),(1708,15034212557),(1709,4612122919274463854624),(1710,563003285909766176),(1711,75264044851104422114533544),(1712,911232080909486138256526188585),(1713,222657614962764),(1714,217709812637772),(1715,1121517267924459668),(1716,37783101291041914310328352),(1717,8117490733720645304465),(1718,117110136520878),(1719,131957436063918),(1720,175926222905361),(1721,886461785994385625646570528800),(1722,130307430326404),(1723,1468220762757849127),(1724,1612345298024800335),(1725,544988887534764064),(1726,14020088513050138124341),(1727,119859250946199),(1728,981902380739747991),(1729,1153058410180829337),(1730,544988887400448032),(1731,1098981675319574681),(1732,4612194984565821653040),(1733,9187451443338951557268),(1734,76473782561672966145056988),(1735,139104932864216),(1736,139104932864153),(1737,9335065929974743072916),(1738,9445872513900143747292),(1739,42540427909024748703890405990354649232),(1740,139104395731104),(1741,235302871089214),(1742,1914091971422060592),(1743,126457663250569),(1744,9076834016644946051240),(1745,1589822351347433494),(1746,9076770959651415163015),(1747,1540298698834763798),(1748,29319919527919614859411478),(1749,105565935526062),(1750,131404995559591),(1751,1139547611432943809),(1752,9187514495383337353363),(1753,609136020532996765652402487430),(1754,76473745654667421699965096),(1755,1720437186975506497),(1756,66800936496608214073475094),(1757,1049447026616762533),(1758,972865490711117959),(1759,309514329740872988338164072470),(1760,3689691126247949647876),(1761,73752887527039391577047172),(1762,7674638263316085088392),(1763,76473782561666368001245357),(1764,8376914969170095947767647966838828),(1765,9003002020299101733012),(1766,7121298999746791473297),(1767,959370086871089300),(1768,73753367372096930460377261),(1769,1153058410181042407),(1770,9187550532977523703905),(1771,9003074085041173471396),(1772,1139547611433148645),(1773,720660063086321797),(1774,1121526065091354820),(1775,9076770979996407218326),(1776,1121523316177813639),(1777,1121527164602982497),(1778,1153058410180960485),(1779,1139547609352544449),(1780,115465033855101944296251471),(1781,1139547611097506012),(1782,1153027620096917649),(1783,1724940787072729168),(1784,4501514520123564343376),(1785,9002880407714322096305),(1786,9445872506202488479932),(1787,125906229543045),(1788,972895731307823239),(1789,1603340847884836900),(1790,4612122917624860639254),(1791,68727597809726),(1792,77378373745324965554774164),(1793,9224493560170953719986),(1794,4612194980714980483113),(1795,9003002018649834406021),(1796,9187469459386929922181),(1797,972870438983245957),(1798,1585329197751713809),(1799,8302025742199402438809),(1800,8523368657784919343254),(1801,1153060608667254977),(1802,9445872508949119705241),(1803,972883632652976264),(1804,5192923329947630627136762545610900),(1805,73752924596187168735658117),(1806,9335065929974743187604),(1807,2924853),(1808,9076770979996205965462),(1809,1121518367436087446),(1810,36875853429412795251048468),(1811,609134207402535274839065378966),(1812,9445854496202428293336),(1813,9335174021313602404500),(1814,9002984002601856114836),(1815,11806208975237504303121),(1816,1121499673456427156),(1817,1121523865665151129),(1818,9445854496203099398360),(1819,175926222913561),(1820,9076798002144061571207),(1821,1121518367436087431),(1822,9187577559523157352663),(1823,76473561187228334476247204),(1824,96716463884617087231197205),(1825,12987016787982039588881),(1826,563016481458937918),(1827,175926223011865),(1828,77380144848956864553558185),(1829,9445746396616225063065),(1830,968373436022988947),(1831,9003002018649833898131),(1832,9445872495206566863053),(1833,1135039063399170237),(1834,9187586568371612352681),(1835,13577312605486631624745),(1836,4058720597062372016160),(1837,1121517267924459673),(1838,9445872508951536083125),(1839,1117020816129425449),(1840,990898033041555609),(1841,1107983376009314367),(1842,9076798003793396162710),(1843,135251071516819),(1844,1044962118485704840),(1845,1013428673683046548),(1846,9335137994716412084412),(1847,968378385436033174),(1848,623997044508981740550550454425),(1849,123160269398222),(1850,126457663250599),(1851,207266331156545),(1852,9335065929974743187652),(1853,127005539770518),(1854,959366238378950809),(1855,972885831676248197),(1856,972895727280791687),(1857,227057339129921),(1858,136904768659609),(1859,67078330179649),(1860,68727597621313),(1861,1139547611433148647),(1862,125906229428372),(1863,1787985130246430726),(1864,125906229469332),(1865,96718677692073663508422681),(1866,84122639941766),(1867,1121528813736091801),(1868,1085494515534733448),(1869,127006345150630),(1870,4612172460519766794272),(1871,1139516820744937641),(1872,108209708004949294739423238),(1873,127008962560169),(1874,136903493329060),(1875,4612181467719021535264),(1876,1139543212715376833),(1877,1842018980395655174),(1878,762589200042650530362150666244),(1879,14020088513049064284205),(1880,614085967227608350223638904980),(1881,1013431976379072665),(1882,1468229559052197894),(1883,169882935812161),(1884,596759038729728526199278665860),(1885,562997787881906198),(1886,9187437930889862357145),(1887,8560104494653659848837),(1888,4612231016111485452324),(1889,689133216293068936),(1890,227055460048958),(1891,1603411766250586148),(1892,869299194305052817),(1893,10330361346455935025169),(1894,7969961801733610061959),(1895,1098994319703179412),(1896,9335178535360133824573),(1897,1157557060663509113),(1898,1153058408234393753),(1899,130306356584580),(1900,14093875484396838723671),(1901,9187523500931043066009),(1902,1720443784515035223),(1903,6235720156976914792583),(1904,761196308224704647),(1905,103366625956788304536084501),(1906,609136625549358436971187585158),(1907,1121528813870293145),(1908,135252682432678),(1909,136905574121688),(1910,72544293960510362747142292),(1911,12987016787981436035104),(1912,1153058409375604949),(1913,9445872513900344942780),(1914,140754200461544),(1915,75264340174670879870623957),(1916,9261364524271848161428),(1917,136904768790744),(1918,9445746396616225054880),(1919,1720428388332044341),(1920,12986944727638753157145),(1921,945892588104166460805685567520),(1922,1657386791521067056),(1923,115465034386579482185834583),(1924,1391662868097286164),(1925,4612122914324513988628),(1926,1153060600143388733),(1927,116561924366501),(1928,1153060605781024817),(1929,1616859344019447902),(1930,8449622214436684710036),(1931,1837521980522930254),(1932,9445872510600803426485),(1933,83572547723273),(1934,633901773527669423098173849748),(1935,11363649242107861958661),(1936,10920936384940078211079),(1937,11363649242107862130708),(1938,121510263562405),(1939,1153058410181042345),(1940,30528992813381748808515604),(1941,5192910944804581875748044407046296),(1942,604185167070210948325298184340),(1943,12617996332616565071891),(1944,9445746396616225063105),(1945,1044928033289609351),(1946,255042852133805447216663412740),(1947,3813567642067318199992365231652444036218953734),(1948,56494725369673081613575009960063975428),(1949,15385147574503101579341),(1950,10773348927599706152964),(1951,7969961813278951940243),(1952,8301994206003068993669),(1953,1540285504695230486),(1954,117110941851801),(1955,131947905556497),(1956,9335178535360133865660),(1957,9445818456959444689056),(1958,1657386790648406055),(1959,1139534415213011140),(1960,126041880375618785197236244),(1961,13909331475865652240404),(1962,4464598510126361813012),(1963,7464233777429770628539699872514124),(1964,7220817623877866079342033702862884),(1965,210014103625815),(1966,1720563081526566937),(1967,3763487110841554223108),(1968,3505273228957730586668),(1969,1715907196317302832),(1970,1013429776953213073),(1971,123709689569425),(1972,1022438075987951764),(1973,1585320401457225760),(1974,1121515609998917656),(1975,8412580093755452072068),(1976,9076870068535265902742),(1977,9482747966750479745108),(1978,131956831281231),(1979,139104932995241),(1980,2271852729299684337512623165022254),(1981,37480131907821365780660300),(1982,1540282755446358023),(1983,1108016365720871081),(1984,53330676514869),(1985,1475820599486753849348),(1986,2140029502325107515398),(1987,1720435536634175550),(1988,1139547611433017559),(1989,29319808824936074953621524),(1990,1720435537305329726),(1991,972870438983245970),(1992,122060287959187),(1993,1044931881915957381),(1994,9445800424966601416864),(1995,1697924137312157775),(1996,3468379745758583398420),(1997,1918569482702643314692),(1998,13503521126143398363185),(1999,1031423832416788613),(2000,8117526774614708363397),(2001,1540282755446358041),(2002,188022327492633),(2003,9076870067985174806567),(2004,130857387729065),(2005,563016480385065022),(2006,9445746397715736731808),(2007,117661570228361),(2008,3763541157889266212870),(2009,1108003717779865753),(2010,972865490711109768),(2011,1720443784716410942),(2012,1860055373164896318),(2013,945823973447362953716993310764),(2014,10330559516384411435016),(2015,544997684231725081),(2016,6937173413731375992848760355668055),(2017,116561924366485),(2018,13577366650333441073200),(2019,15385134050510213890067),(2020,761196308224721029),(2021,66524815949849),(2022,9445746397715535364256),(2023,99515802730630),(2024,9187491977934352736390),(2025,9335065929974877429893),(2026,1603336999258267693),(2027,33551012259561783922475052),(2028,1842007985816510510),(2029,508963389251788848),(2030,135256373444774),(2031,31131795439656287464644612),(2032,4612122914324849532953),(2033,37782252628212986168188974),(2034,11806353092076257017881),(2035,1711436585126027349),(2036,40878426359450087458638480498427609236),(2037,1139546509908025497),(2038,68725986828341),(2039,162179173105668),(2040,309518561313305554164793163820),(2041,8539926918379562255679575762018345),(2042,13245325257006199382081),(2043,210014103650369),(2044,972894630453649558),(2045,34156176249234388490338350),(2046,4612194981816908169281),(2047,11363649245956354228265),(2048,37783101291024319976538160),(2049,4612194981814492168240),(2050,945823066051981443245023903788),(2051,1387141674538803236),(2052,1720442134777831503),(2053,563016478237302809),(2054,89464606292576719482421256),(2055,10920927390935567114248),(2056,13134536697925339521029),(2057,175934544551961),(2058,13134536697924198506501),(2059,210014103412795),(2060,9003024534998502375572),(2061,1657386790648668208),(2062,1657386791655301168),(2063,11806425149670295044137),(2064,1711436585126060123),(2065,123323420671532149682978848),(2066,1842020078028251140),(2067,7707625167041774001019491640000556),(2068,27203708975711765798461486),(2069,1720443784716410974),(2070,123323420617480157860151328),(2071,14094852765515978039321),(2072,13909408048608216727629),(2073,222105711403052),(2074,115465624150921100168577086),(2075,15385147574503235821645),(2076,7969880736940317376645),(2077,8117540287059636330629),(2078,1837529676902924359),(2079,139104060448961),(2080,1031445275444158597),(2081,1612356293946564646),(2082,14094924823110016024614),(2083,33551012273072582468943916),(2084,4575080794195117850668),(2085,9482743478550726713533),(2086,1612345298024652847),(2087,7969952790685863182469),(2088,125906699329684),(2089,11806353092076256960529),(2090,563016480385048636),(2091,10330568516986596392967),(2092,2619671858843062804484),(2093,299609902473939273693895237636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63c82ec1091625 0x1ccc1de848aa0bf 0x40cc7c35061a04a 0x418e1d58aef0fae) (w 0x34461d28d1108d9 0x27c2832c4c310e1 0x14d42439067881e 0x41ae1ea84f2a0d3)) (q (w 0x1b62836c40d20cd 0xc4c166506f8bd6 0x84412c81eaa0e3 0x14341ef5073841a) (w 0x84283bc4fd20eb 0xd8c6ff507980d2 0x41f6022820ca0f7 0x41fe1a88711194d))) (q (q (w 0x6ac388850f1e55 0x1bdc35d86fe9e57 0x39763868e5ca103 0x7aa360c6c10db1) (w 0x3cf40e3820f0446 0x1df48395083a0e6 0x42162cf840f07ae 0x3cf61068f3d041d)) (q (w 0x1c12843c0151b81 0x167c83950898b3e 0x27c42078a2aa117 0x423e1dd8a2aa11b) (w 0x422a166c7310599 0x8341eb8f570efa 0xcc40e082ea8efb 0x1c14261903c9eaf)))) (q (q (q (w 0x40f639890330e06 0x4232845c37d1525 0x42364f88c1504ce 0x240a848c4e5066e) (w 0x1a9443d84c31d06 0x425619a906ea127 0x1a644b083631f0d 0xeec486840f133a)) (q (w 0xf5c226897b090e 0x10c080810d0e66 0xe9c226897b090e 0x103c1b68f86a12f) (w 0x267484b90998f2e 0x21ec4bd848707d2 0x425e606844d0d4a 0x1f7c05c84310785))) (q (q (w 0x103c1eb8b770e66 0x10c4ce89f10d7a 0x425c84c88ee8863 0xfa44ce90930862) (w 0x21ec4bd848708de 0x277c23883a7181a 0x424e22686a510fa 0x7ec84bc0e10019)) (q (w 0x233c83f88d8a133 0x248a84dc577118a 0x2b0c84c509da0fe 0xb3c52c8699060e) (w 0x1c3c4a188771282 0x251c3448351194e 0x26745468101213a 0x15dc60686a510f6))))) (q (q (q (q (w 0x4266615909b11e2 0x426e076834f1931 0x424c84c84e50861 0x21ec4bd8487181a) (w 0xe9c23783e909be 0x1a9443e89df08e2 0x166c4384431889a 0xf542618f5b0786)) (q (w 0x206c2799093933a 0x2e43e787d30f9a 0x10c1f48dc10756 0x1e4a40dc97b090e) (w 0x206c43d50998986 0x206e606844d0d4a 0x6c84ed00d1f61 0x27c42078aef002a))) (q (q (w 0x4346e0509f89ca 0x428e0768a6ea143 0x2432852c91311de 0xc1c1b186992112) (w 0x23bc0f182cf0602 0x429e22684870202 0x1d0c0f59093211d 0x1f843c687771682)) (q (w 0x429c64d828d192a 0x6c108820d04b2 0x1e2440d8003002a 0x10c1f4899d110e) (w 0x1a9443d897b090e 0x1e2484f8c0d089a 0x10c1f4899d110e 0x1a9443d897b090e)))) (q (q (q (w 0x82a3a1cc0d089a 0x1d0c238481b838e 0x1a9443e89df08de 0x3cf23a1c431089a) (w 0x1f6443887730b3a 0x2bbc1d580b90986 0x167602183e91b82 0x37061d08c571619)) (q (w 0x3704388871912b1 0x1c3c5114dc18362 0x24fc4a3894306a2 0xa6c21c4dc19b82) (w 0x23c23bec2110efa 0x1fcc3be8dc19b82 0x9fc2cf8f5b0f16 0x167400d8211041a))) (q (q (w 0x267444387890202 0xfa426f8883105a 0x121c1dd8c0d0086 0x1134352887b12f6) (w 0x21c42cd8f5a8b3b 0x421c57780b90986 0x26741dd859d002a 0x25ec243804307d2)) (q (w 0x303422686a510f6 0x1dd43b990828173 0x16761d587cf0fb2 0x370414885f10c65) (w 0x1f841e18eb5081e 0x9fc3bb877b0fd6 0x167400d821120e6 0x20b444387890202)))))) (q (q (q (q (q (w 0xfa426f86a51106 0x434843459d8086 0x10c1f480b90b3a 0x1a9443d897b090e) (w 0x372205ccc0d089a 0x40341e1459d8522 0x2ddc57787df0036 0x221c3c489f1081e)) (q (w 0x25ec2438043133a 0x303422686a510f6 0x1dd605c84e507d2 0x1dd400a906715dd) (w 0x23243a180b909ca 0x11c41f4899d1856 0x121c43e89df08de 0x1134352887b12f6))) (q (q (w 0x1ccc81e40b98862 0x1d0e85189128863 0x103c2a9837f1f0d 0x326c1408a2b080a) (w 0xeec0f28a2a8eeb 0x2b7414687748efb 0x231c27083e90eeb 0x22144f2899d0f96)) (q (w 0x221c226897b090e 0x1dd23f5c6a510f6 0x138444289e50f96 0x11344bd848707d2) (w 0x1a94443887b133a 0x30ac3f584e9214a 0x21dc2078fb08eeb 0x1c3c12788d52102)))) (q (q (q (w 0x34f458d8ca703be 0x23641a786890aee 0x10c26f8101118a 0x1cca3f5c4e909c2) (w 0x21de0218f17021a 0x10142a9818b2135 0x11344bd848710ee 0x420258dc57709be)) (q (w 0xe5c3fb86650492 0x3e1c34c8363060a 0x21dc4ae840f11f6 0x25ec243899d0202) (w 0xd5c0d184df089a 0x1fac58d84e91202 0x27944ce8a8d1856 0x21ec4bd8487110a))) (q (q (w 0x1fae606844d0d4a 0x1faa43bc1a32135 0x1fae3ba83e9074e 0x2c6e0f18bbb0601) (w 0x6d48508015041a 0x234446c8d3d1912 0x4282644c101118a 0xe5a6e0c4870086)) (q (w 0x167c7d84f3d8346 0x3cf41b18705081e 0x6c108820d04fe 0x32241a78dc1002a) (w 0x23f27c3c4870086 0xe5c38783630b3a 0x6c108827f155a 0x68c1ab8dc1002a))))) (q (q (q (q (w 0x26746448f871202 0x1fac4bd84870086 0x1e246068c2b0eea 0x1134352887b110e) (w 0x2e427484e107d2 0x21f44ef846f08e2 0x27a205cc44d0d4a 0x231a2ced04518a2)) (q (w 0x7ec2dd47438e86 0x1bcc58a839a8eeb 0x1aec66583048fd7 0x2eec18249018cce) (w 0x4400b8210962b 0x30ac36787429913 0x4400b909c9b83 0x13944f8905b081e))) (q (q (w 0x30ac6e0891309da 0x267444387890172 0x21ec4bd84870086 0x3706606844d0d4a) (w 0x1de4839836d2111 0x834140828d1682 0x10c00880171912 0x370464d8f879f36)) (q (w 0x221c3c480b91856 0x25ec2438043133a 0x303422686a510f6 0x139484289f09b83) (w 0x83402188d909da 0xd3c8288876a01b 0x5c80684df0192 0xb6c05c905b0022)))) (q (q (q (w 0x2674226897b090e 0x1a94443878910f6 0x3245378c2b181a 0x370616d8dc10172) (w 0x4036202840f0c65 0x416281ec2831681 0x25ec23684870032 0x303443e887b13be)) (q (w 0x2e4615844d0d4a 0xbaa6e0cdc105b6 0x2a4a828c1b70662 0xba4175821106f6) (w 0x2d0282cc0150036 0xb8c198820b04c6 0x32541b683830e0a 0x35c0678b450e62))) (q (q (w 0xfa482c8430a0cf 0x3e1a218c47120a2 0x2e44778c9b0086 0x221c3c48dc11856) (w 0x21ec4bd8487133a 0x3e1e606844d0d4a 0x41660db823705d5 0x2d02675c6c519d5)) (q (w 0xf5a841d05919f2 0x1c14381840f0d86 0x195c7ea9086a10b 0x6dc17482eb0422) (w 0x420c84283711682 0x221c39e878919d6 0x11c41f4899d12da 0x2d1443e89df08de))))))) (q (q (q (q (q (q (w 0x25ec24380430e66 0x303422686a510f6 0x1b0c2078796a107 0xeaa844c7030e0a) (w 0x423e84490330fae 0x3034849c10d2105 0x1de45d89072a137 0x9647368b41121e)) (q (w 0x194c1648329046e 0x84410689091216 0x5421882e905d6 0x426c00181bb074e) (w 0x1e24237847109be 0x21f44ef88870e7a 0x11344bd84870086 0x1a9443d899d181a))) (q (q (w 0xb941b88a92a13b 0x1ede3db833d1682 0x1f2c4818c9b20cd 0x10c4ce88870f12) (w 0x1a9443d897b090e 0x3e1c84e8c0d089a 0x416c7888c889f0f 0x231435288870f12)) (q (w 0x30ac05c88f70e22 0x17ba05ccf871b82 0x6f440b82eb047e 0x416e61588c89e23) (w 0x2c52833cc071295 0x17fc37986670ce6 0x1bd40d890670d0a 0x2ec40f550678e22)))) (q (q (q (w 0x9643c690670eee 0x194c1648329046e 0xba41758211041a 0x426c0dd83a7002a) (w 0x221c39e87890202 0x25ec2438043133a 0x137c2388c0d10f6 0x21f44ef844d08de)) (q (w 0x6c40a1509d8d4a 0x167c7ad83d6a13f 0x17c839820d0776 0x221c3c483a5213e) (w 0x427e352887b133a 0x11b45938f0d1045 0x277c22681bd213e 0x1c44352887d12da))) (q (q (w 0xd5c28790669e1b 0xfac7af8cc1213f 0x35c1d583d107c6 0x330675587d9019e) (w 0x1c12833c35720cd 0x33ac5a083710c26 0x330423684df20ce 0x20b443e89df036e)) (q (w 0x26747868b451106 0x33c06b87290eee 0x121c02180c91d56 0x1134352887b12f6) (w 0x3302850cc0d0202 0x1ddc7868883105a 0x3aac06780d70e52 0x25ec24380430192))))) (q (q (q (q (w 0x40422686a510f6 0xfb42794cc1981a 0x7ac2cf8be31eb6 0x1edc11182910416) (w 0x11b426f906719d6 0x40478690a11982 0x277c443873d0f12 0x220c416899d10fa)) (q (w 0x2d1406483790d9e 0x1ca43bb8eab1042 0x25ec243804301ae 0x303422686a510f6) (w 0x3e1c82d909d019e 0xb2c84147b78172 0x1cf40de83a705d2 0x277c2268471110e))) (q (q (w 0x424a660c6a510fa 0x2a4a786cc0d0376 0xb2c843820d18a2 0x4046608f0d05d2) (w 0x2674443873d0f12 0x21ec4bd84870086 0x11bc23883e9181a 0x1a9443e89df089a)) (q (w 0x119c34e8eb098a3 0x3246068101090a 0xde44678c5114fe 0x30ac7c380b90f6e) (w 0x1ede6e088f08173 0x25ec243908f1225 0x1134237847107d2 0x21ec4ce887d13be)))) (q (q (q (w 0xcbc8464c518d4a 0xb2c1738c5109ca 0x6ec0de81b72106 0x25ec24388870e7a) (w 0x1134237847107d2 0x21ec4ce887d13be 0x42444894c518d4a 0xbac16582c90862)) (q (w 0x1cf43c48c5105d2 0x121c021899d110e 0xfa4606887b12f6 0x277c226846f08e2) (w 0xcf2628c6a510fa 0x1ed4839859f13e2 0x41645a0872f0ef2 0x83410882c904b2))) (q (q (w 0x6ec00a82e905d6 0x2674443873d0f12 0x21ec4bd84870086 0x277c2268471181a) (w 0x426c6e0c6a510fa 0x132a628cc5106f2 0x5e42078b7709ca 0x1af460a89f11e76)) (q (w 0x35c0678b451246 0x121c021887d18a2 0x2674606844d12f6 0x2e43db86a510f6) (w 0x5e63a188ee8173 0x1e623a1ca6f1189 0x2a4c37f9071081e 0x5cc2a94c518ca6)))))) (q (q (q (q (q (w 0x2bba786d085080a 0xc343814aef92ba 0x13847d84f3b8d8a 0x418c3dc4f8789ce) (w 0x2bbc79d8f87081e 0x6dc84182cb05ce 0x10c443873d0376 0x11c4606897b090e)) (q (w 0x13a466084e709c2 0x21f44ef844d08de 0x1ee634f887b133a 0xb2c2188dc12105) (w 0x1e2423787b905d2 0x21f44ef88870e7a 0x25ec2438043133a 0x3034226869f10f6))) (q (q (w 0x139c7868f168863 0x5cc1f190848f73 0x1ee4236854f0a9a 0x21f44ef84311d56) (w 0x10c4ce888513ca 0x1a7c43d897b090e 0x2e43db8c0d089a 0x13b42728b768173)) (q (w 0x10c6147903c87c7 0x8323dbc50f1231 0x2d0421882590e8a 0xcbc8034431968a) (w 0xd941b48b4095df 0x37061e8906a9983 0x10c665184310415 0x43c245803b20f9)))) (q (q (q (w 0x2e629b80b89e1b 0x3e1e386870f1211 0x407425f8f050f2d 0x401e16e88709e0b) (w 0x13ca768ced105cd 0x32279cd41097e 0x19bc2c8503d822a 0x416e85188cea0b3)) (q (w 0x418e2b985c10b21 0x148205cc1ff0171 0x1a344bc45218476 0x30ce38c8c3292f3) (w 0x18e27cdc10f1f35 0x2f3c36f50678532 0x1b443f84bcf9792 0x2f3e4be8bce8fe3))) (q (q (w 0x21f2543c0d5150d 0x2f3e2ef869f179e 0x173c0e585f70b25 0xe6c1b98a14a0d7) (w 0x285464350718742 0xd16838834518ea 0x712509c65d1425 0xccc36f457f8afe)) (q (w 0x41ce01d848a990f 0x22c283ec65305c9 0x8d41c1508380f6 0x2a6a843c2e50ee2) (w 0x23da846c32b0662 0x1b6a847c8cf01aa 0x15bc2c2507da0fa 0x235406a88fca123))))) (q (q (q (q (w 0x21c0448602a127 0x161a84dc16d0dee 0x184099509d8bbe 0x291e08a8a46a143) (w 0x429e15482b50461 0x42a634681cf16dd 0x426a855c1ab0689 0xbcc1778673039e)) (q (w 0x3ac284dc68906ba 0x3244f2854f0316 0x119c34f8c1b110a 0x42b62a1869d090a) (w 0x6842a98437115d 0x40485648af8316 0x1afc26550ad981a 0x2504751893e8997))) (q (q (w 0x1dc41958a9aa15f 0x42c602582188ee3 0x3302859c2d71cf5 0x64c40f83850526) (w 0x2b7a149cd71211a 0x315c63a4adf874e 0x183c31b50b5a0e2 0x42de1678e7a8c1f)) (q (w 0x42e673d867710e9 0x236285dc0b911bd 0x10141eb47438e86 0x154c19d8f6b204a) (w 0x42f6292812301a6 0x303485fc1091191 0x285a861c5252183 0x426c0e480910ce6)))) (q (q (q (w 0x1a24177816d05e6 0x7d474d4a1792c6 0x7b45868a12a137 0xd8c064830112c2) (w 0x43166068101182a 0x43140648c0b0e85 0x15c23a1d0bb0a6e 0xc4c3f888710b36)) (q (w 0x267437f8f3b0d82 0x166c7d843138d7a 0x10c0868c5110e2 0x121c4ce86ff081e) (w 0x13b4272844d12f6 0x1a7c60d8c0d10f6 0x1c4485545718d7a 0x302c46788d90fe3))) (q (q (w 0x1d0c2b890c32176 0x302c46345718a6e 0x23122b8c5370ae2 0x68c2b8c5711856) (w 0xbbc10b83968e87 0xd8c0808143069e 0x14dc3a18c15181a 0x2c5210bd0bb0ae2)) (q (w 0xb3c605cee11552 0xbbc0e681c91426 0xdd461c8a709857 0x85c6158351161a) (w 0x3b485d85710e86 0x85e47889030ae2 0x86411085cf03c1 0x1d0e34c8c468ae3)))))))) (q (q (q (q (q (q (q (w 0x4222615c6130e01 0x3a4448d4c3986da 0x1ccc00c901498a3 0x103c6288d1107ae) (w 0xdb432786c30e0a 0x21f44b689df0f26 0x121c02190bb133a 0x1a7c43d897b089a)) (q (w 0x85c29b8c0d0166 0x43439990849dc3 0x267462883a706da 0x25ec22684870086) (w 0x3b8460d847107d2 0x21ec226887d13be 0x85c29b8c0d0d3e 0x3442628c0ed2176))) (q (q (w 0x3b864b689df0ade 0xeec5d886c30f2d 0x422655888c8a02b 0x3dfa10bc21718a2) (w 0x314634c8ea317a6 0xb9210bc21711e1 0x3e741c14f7f847a 0x423c5024f9d8e02)) (q (w 0x10f42b34a0585b6 0x1c6459450ab8e1a 0x430e6788382a177 0xbac11e801b0afd) (w 0x18d22bfc3330db2 0x2d141f150c58c26 0x11c423680cf01ae 0x37c0a880c6a18f)))) (q (q (q (w 0xc14118866b001a 0x301a864ca4714e2 0x29c40d583430e32 0x240c86488cf11aa) (w 0x1f9439982c7001e 0x166c1198109021a 0xf0c2bf8a9b2056 0xf5c3b787df0626)) (q (w 0x13941f184e90f32 0x25f4080836308d6 0x431c13386bd206e 0x10c4ce89f1081e) (w 0x11344ef897b090e 0x33c06b87aa8627 0x21fc2378eaf1e76 0x27c402182670626))) (q (q (w 0x25f44bd899d090e 0x21f443d873d13be 0x305434f8c0d110e 0x85c05c844d0d7a) (w 0x420c0a143138a6e 0x1f2c14981a50aff 0x4322757c69f110e 0x2d04119823105aa)) (q (w 0x431e1b1837114e2 0x248c481860b213d 0x42143278d110786 0x1e486387050e06) (w 0x370475781a50286 0x1ccc67587dd1032 0x1ca45cc8731168a 0x32406780d70086))))) (q (q (q (q (w 0x25ec4ce8471090e 0x21ec08089df12da 0x113434f8c0d10fa 0x150c1898537042e) (w 0x427e2e490b89d5f 0x42d649190b51205 0x29fc0d08293116d 0x1cc45a287330f72)) (q (w 0x33c06b80431d62 0x279423884870192 0x1f2c4ef897b133a 0x21f443d88850202) (w 0x119c34f8c0d110e 0x85c34e844d090a 0x1dc2757ceaf0a6e 0x421c1e183310c2e))) (q (q (w 0x193c38290851a22 0x37043c9836d0ca6 0x1fc43ee8819118e 0x1ca45cc87310e66) (w 0x33c06b804311b2 0x2674238848701aa 0x1cf44ef896d12f6 0x221c43e887b0f96)) (q (w 0x2e4226869f181a 0x3abc1898537042e 0x1ccc3dc47718a86 0x121c06780d70086) (w 0x25ec4ce89e508e2 0x21f443d888513be 0x85c226869f181a 0x1dc450247b98a6e)))) (q (q (q (w 0x85c2268eaf0f72 0x150c1f48c388ee3 0x1ee64bd8487133a 0x1c444814a05889a) (w 0x370649190b51873 0x3704757c1b11205 0x303443d8101140a 0x1dc418985370d3e)) (q (w 0x17cc3429058940b 0x21ea82ccd950b9e 0x14dc226869f0f72 0x421608488c68f73) (w 0x42143f8810911b1 0xc4c29b87b9181a 0x86a3dcca050ee2 0x2502502cf9303c2))) (q (q (w 0x2f5438250858aa6 0xcc477f5087a066 0xfa43cb8799210e 0x421e36187929dff) (w 0x421277fc3bb1dfd 0xb9c180837d03ea 0x1bfc382865306c6 0x3bfc7d88405081e)) (q (w 0xfa42358c9b210e 0x38521bec0430202 0x248c48f8e158e1e 0x1cc0064eff9206) (w 0x740a582d7210b 0x24741ab81a31cf6 0x119c25a89031246 0xdf477f859d09be)))))) (q (q (q (q (q (w 0x2a344ce89e5090e 0x2214080873d12f6 0x1a7c606888710f6 0x85c34e844d090a) (w 0x1ee43b883130a6e 0x2dda1bec5372182 0x420a3b8c1e90ef2 0x6946e081430526)) (q (w 0x121c0218b450e62 0x21ec08087cb12f6 0x14dc34f8c0d110e 0x35c06780c90626) (w 0xdf42268a0308de 0x1cc41494313842e 0x29fc02188b7168a 0x25ec75884870342))) (q (q (w 0x32406780d70f96 0x42b4443887b0202 0x119c34f8c0d1836 0x113410b869d090a) (w 0xa4e1be85370626 0x85c1be8a871191 0x365a10bc293089a 0x85c46f429398ea)) (q (w 0x14dc37f40b98172 0xa941a14217933a 0x68c189d07117c2 0x172c2de85ba86fb) (w 0x1ee65e985b88b7b 0x51a501ce0b1555 0x18da543c1a50966 0x42444a9486b90d6)))) (q (q (q (w 0x42dc1d3801712da 0x4040848f9b113e 0x25342268c5d0f26 0x29bc4ad86bd1d22) (w 0x248a606c0b90192 0x7b4181836312ca 0xbcc34a8a6f16f2 0x229406482cf0d06)) (q (w 0x31840808967161e 0x32460686950d06 0x317a606c53706f2 0x30344784c1b889a) (w 0x365e13d8bd2981b 0x27944b390bd090d 0x47a6e0c44d161e 0x7b40f98231064e))) (q (q (w 0x22944b283630606 0x4045558967161e 0x258c32f81c9162a 0xd3c52c82ef1426) (w 0x29bc4ad82cf090a 0xc9e29b80c91222 0xd8c58788a50e05 0x1af4080830312ce)) (q (w 0x2de44898c6103da 0xb3c1798a6f069e 0x123c58a8c608cbf 0x1a0c32f4963859e) (w 0x32429b83270d2a 0x6ac38b8312864f 0x3bfe11f8cc88627 0x2e4606832711e1))))) (q (q (q (q (w 0x303605c8920864f 0x37ea62ec10918b9 0x22727cdc1b512da 0x311a838c4150c9e) (w 0x2bc45bc81cd1556 0x1a5416780ed1b0e 0x13148384d878d06 0x6243c98ceb0e0a)) (q (w 0x25b44528387030a 0x203458787cb0ed6 0x270c4b3818f102a 0x3aec46c894f17e2) (w 0x95c0f6830306c6 0xbcc0da832916f2 0x12147488a6f15e2 0x361c3418695059e))) (q (q (w 0x9bc858811e870f 0xb3c5bc81ed0606 0x1214176c2ed0d2a 0x18447ac4e9181ca) (w 0x1c1432786c30c26 0x25b4452879319d6 0x23544b3880d161e 0x23644688f770a6e)) (q (w 0x27fc04f8094a0e3 0xfa41eb87970e9e 0x1c142628269082a 0x4b40c2818908e2) (w 0x1d843b589df114a 0x259c40a880d161e 0x113429b818f1386 0xcc636836320e2)))) (q (q (q (w 0x42a40da8c1b023e 0xe1c0728e9104ea 0x361c19384850202 0x2bf44b14095981a) (w 0xb3c04a830703e6 0x25660686830d2a 0x197a04fc0e505d9 0x61634186950a6e)) (q (w 0x240c5dd8c6d023d 0x27c13a81c9090a 0x27e07280ed090a 0x3dc04f8b01060d) (w 0x303434a818501ca 0x2564788095059e 0x88204fc709181d 0x8c415a81859f5e))) (q (q (w 0x21d413d8bd30846 0x19dc18085cb1312 0xad634a830705aa 0x2e5a176c5cb1701) (w 0x12745f443278396 0x105630f85b8870f 0x36a224ec4fd07bd 0x15aa27ec527032e)) (q (w 0x22fa32fc70d088a 0x6446d4474f8336 0x2e5e3868d949603 0x300a5f2c60b17c9) (w 0x17fc1184c0386ba 0x361e38986b89837 0x1e48424e918ba6 0x420e7dc888ca0e3))))))) (q (q (q (q (q (q (w 0x42160768b7905dd 0x1582856c4b313e5 0xf641ed83f50a82 0x284a858c8790dde) (w 0x431285ac0ed06ba 0x1a4472a50b999e2 0x164c0168ed69cab 0x7241184ed78b2a)) (q (w 0x42f617982ef05a2 0x3552860c4e91751 0x149c5804d558bca 0x3d663278f589603) (w 0x18d2863c35711dd 0xbda864c6390812 0xed457150cb868e 0x250c25986b2a19b))) (q (q (w 0x3a42867cf270d2a 0xb842c250d18966 0x108c8538184a1a7 0x39ec84f82d51312) (w 0xdac861418583ea 0x3d5c0e18ead213f 0x227c404873d05d6 0x430e2388ca10f86)) (q (w 0x317e0648c5f150d 0xccc5f48e831119 0xa248624e83812a 0x1af4741891ea1ab) (w 0x4366389891ea1af 0x3a0e86c86bd1d05 0x52c54380df20e1 0x382c55581a50966)))) (q (q (q (w 0x3e62838c4b3034a 0x436606a848517e2 0x3a0c83888d9012a 0x7d415a4e83981a) (w 0x29a480387fea0e3 0x436446c500788e2 0x14d41dd89dca1b3 0x3a0e741891a93bb)) (q (w 0x16f286dc44d18b9 0x31744dc45bd83ea 0x174477580b9089a 0x303474185430cfe) (w 0x3bac25990d8a1bb 0x437404a867f0ba2 0x10ea741ce83181a 0x172c48e50dd833e))) (q (q (w 0x43867f68918a1bf 0x3a0e74190e3812a 0x32872c1b51bf5 0x3a0c49150e7979a) (w 0x43a61988bd49d07 0x303448c87171205 0x139451550eb9d06 0x17445fd50ed89da)) (q (w 0x32b61948cac97f7 0x2294877c6db12ca 0x62c4068b0f12fa 0x1c6c6d48967057a) (w 0x150c22686bd0a4a 0x4044ad84e91222 0x43c687580b91d06 0x29ec4ce889721dd))))) (q (q (q (q (w 0x3ac4064846f0ffe 0x1af4226848508ce 0x1c6c29282bd0346 0x235c4ad84e90a86) (w 0x2e4741891121d6 0x62c1cb4eb1a1e2 0x1b6c3fd83630652 0x1af42928965057a)) (q (w 0x267448885430e36 0x225c4ef88270ffe 0x13a406a846f14f6 0x254758844d12b6) (w 0x225e87580b91d06 0x240a758cd090bd9 0x1c5448f4e839d06 0x3b7431586d6a1df))) (q (q (w 0x2c3c4be88a50d7a 0x14b44b389c9101a 0x234a878c4e90202 0x15fc83886bd1762) (w 0x2c3c0c58437114a 0x259c6d489c90192 0x113424285251386 0x18447af49c989d2)) (q (w 0x1c9475389cd21e7 0x15fc7a38195021e 0x68c35e84e9089a 0x1c5406480cf01ae) (w 0x3b7431589f4a1eb 0x1534274844d0d7a 0x1ffc4ef899d104e 0x113487a90f788de)))) (q (q (q (w 0x13a444b8e83012a 0x35c79c50f5a1d6 0x277c81b846f019e 0xeec2bc889f0086) (w 0x234c3058bb115b2 0x149487a90710d7a 0x121487790f11392 0x225c7418095089a)) (q (w 0x43da44bd0eb09d2 0x248a4e4c4e9089a 0x14944e44897912e 0x66c21b85549393) (w 0x277c4138b249d07 0x35422684e908de 0x25444b89231e73 0x22942ce4897a1d6))) (q (q (w 0x40de4088b0f1092 0x3ba650a83931dd1 0x1532875c4410769 0x15aa4f0c46f13c2) (w 0x1a542de50ef8882 0x232486d89028b7b 0x4ba878cc0d21a2 0x434486c50f5831e)) (q (w 0x43c44898095181a 0x174433f8ef4a1b3 0x240c86b891aa1e3 0x225c60690f121b2) (w 0x43660888306a1af 0x248a87bc215060d 0x438c48150d7a1ae 0x19fc35850d7a1ae)))))) (q (q (q (q (q (w 0x270a87cc5d121c7 0x435c49150fb8a4a 0x43f62938f98a1af 0x1acc0a5866521ed) (w 0x1a5471984b30362 0x246446481b11406 0x28aa719c0b91372 0x225c71950f78382)) (q (w 0x15e2719cc0d21ae 0x3754304857989d2 0x437c48e82ed0cc2 0x44060d18b28a1ff) (w 0x440448f860b0af1 0x435c71988c921fe 0x24622bccc0d112e 0x3ce460690d70626))) (q (q (w 0x1ae22bcc0950af2 0x38ce4dc891b0ba2 0x225c79cd0f11235 0x15e64918579181a) (w 0x27a244bc3bd1e69 0x9a46a54f359766 0x22940c487050816 0xf9440a8b0f0ed6)) (q (w 0x11344ff84fd12ce 0xdb40cb8cd50a4a 0xef413087708817 0x27a482289dd1eb6) (w 0x15bc3058ee117be 0x212440681ff089a 0x259c58788a51022 0x1dc621b863689fb)))) (q (q (q (w 0xb9c17483310389 0x20461d28ade838b 0x212615982a70461 0x430a4eec6290e45) (w 0x204432b8653200e 0x41cc09848118596 0x27fe0858759101a 0x2076238881d08dd)) (q (w 0x102e7c083310815 0x53c3e08769030d 0x2b7e1b689e88ed3 0x354770c5371f31) (w 0x401e0328b829f33 0xe62839c4df1aad 0x430e15e85fb1776 0x15e486bc7091231))) (q (q (w 0x440629290ff981a 0x43fa881c19f1675 0x1c2c48180950816 0x3542882c579181a) (w 0x1cc454d86130512 0x3e0408783310656 0x15e46068707123e 0x25406b80cf21fe)) (q (w 0x30343858903220a 0x333486a51078af2 0x10bc3998795074e 0x219423885531966) (w 0x139c6e487ff104a 0x3e2c5fc83310656 0x3e041b6810f021a 0x1b3c04a844d032e))))) (q (q (q (q (w 0x43fe88090ff0af2 0x10dc14e886b2205 0x1c1c87f891e90d7 0x44148838579181a) (w 0x15e4606870b1206 0x3ddc86788d4a1ff 0x36444a050cf8cfa 0x30348678578a203)) (q (w 0x433e04a80d521fe 0x1edc2bb86672161 0x19f471986b31232 0x121486786291372) (w 0x43fc2bc8c0d0172 0x247a719c09501aa 0x3dde2bc8c0d1eee 0x259c58788a51b6d))) (q (q (w 0x22c40d0857f0202 0xbb448e860b10d6 0x43fc2bc8c0d0cfa 0x3ddc71985370192) (w 0x36de04a80d51192 0x3b82719c9b91461 0x43fc05c8e331b6e 0x36de60685790cfa)) (q (w 0x292418382791b55 0x37c0068a4703e6 0x6841dc857f1f92 0x40dc4588ba300f6) (w 0x13f4305810110d6 0x1acc48d90df096e 0x119c34a90f11dea 0x15e4606867d090a)))) (q (q (q (w 0x150c7bb837921fe 0x43d213ccdb70a4a 0x2e471944fd8212 0x12dc51845798cfa) (w 0x12dc1be89028aff 0x119c2bc85431462 0x15e687f867d090a 0x27c1d086c91429)) (q (w 0x21ae33e83570356 0x15fa524cd531ba9 0x19f4242846710d6 0x240c2bc812121fe) (w 0xe6c1378a4e8af3 0x199c1ab809e8aff 0x24fa435c67d215a 0x11ba6d5c9411bca))) (q (q (w 0x9fc10849f793ee 0x1bd42ee8b269b6f 0x12da7bbc4df08d6 0x15fc5f04fc98a86) (w 0x1224080859c8aff 0x40de4bd8a8d133a 0x36a454f804321e5 0x247c7a3819513c6)) (q (w 0x304c6cc84df1162 0xe6c1b1826f149e 0xd5c55681a304fe 0x232422685250cfa) (w 0x21ac48c80cf01ae 0x654839486b9192 0x304c13788b1149e 0xd5c55681a30736))))))))) (q (q (q (q (q (q (q (q (w 0x278e292867d089a 0x2462839c6731201 0x278c8808691215a 0x301a435c8c910d6) (w 0x3bd42ea83570346 0x2e3431b49e38cfa 0x40dc13f8c1310ca 0x182c1ab8aad0346)) (q (w 0x3bd44f185cd123e 0x113429285990cfa 0x15e643585791192 0x15e434a89b71b5d) (w 0x17522bcc8c90d3a 0x1b143be486b9b32 0x15e62bc890293c7 0xe82856ca6f11e1))) (q (q (w 0xd446f9c39b1be6 0x36bc85688f1027e 0x15e446486950cfa 0x2d6209fcb3f1206) (w 0x12dc6d745798336 0x3b2e0cd8eca96b3 0xc260cd8b3b0612 0x2f2a867c65714d1)) (q (w 0x301452750df8366 0x143c0d58be10ce6 0x1c2c33e8357013e 0x484242846716b2) (w 0x89209fc695027e 0x27a112c70b06a2 0x205a04fc3570cfa 0x2024402873d107a)))) (q (q (q (w 0xc0c5a68da0a1e3 0x25b42ee88169b43 0x205440686f50e7a 0x11344e1848909be) (w 0x43d6878846ea1e7 0xca440a873d05d5 0x44060de90f312ce 0x178c62582c91945)) (q (w 0x1ffc8788a8d10e2 0x2a0440b51058ade 0x4fc481510785d6 0x442636386f2827f) (w 0x3c2606b8f091e3d 0x3ec2607c357181d 0x4fc606500da01a 0xe9c8678f08827f))) (q (q (w 0x18447ac4f0981ae 0x33ac38287030c26 0x38fe3428e3e9eb3 0x882885c2d51d35) (w 0x2674822510d942a 0x2da440b5045951a 0x29744ef896d08de 0x1ee63dc85ba96d3)) (q (w 0x2eea887c6030ded 0x12c03e4e9f9d3e 0x28160f68a04a223 0x20a25bfcb7f05d5) (w 0x187c11851139582 0x17ec33786c91baa 0x445e2fd8230a22b 0x19bc3648cc50dea))))) (q (q (q (q (w 0x171c49051198de6 0x4476770813ea237 0xca488fcf81027d 0x446c5c08920a243) (w 0x3dc634c8f70a247 0x354456e82690ed1 0x1464a8a9b0ec6 0xcac66a810f0e62)) (q (w 0x3e040cb840b0662 0x33c06b852506da 0x9a63838920800b 0xca47c0440ba246) (w 0x9b613686448ed3 0x102e205867d1241 0x191606a819d1aad 0x20fc53d800508dd))) (q (q (w 0x215c788483f889a 0xb2c39e883d20c2 0x11bc4fb8809100a 0x15bc53483a5074e) (w 0x3c4606a844d037a 0x1cf44389051105d 0x8c4420883704ae 0x17ec35d86c90b06)) (q (w 0x1bcc4ff83a70bba 0x1edc5b48a690dea 0x227c0808900905f 0x14942268b6921e6) (w 0x177437880050ce6 0x6f433e883f0b06 0x20fe09f891d0ade 0x257478b8eab1021)))) (q (q (q (w 0x1e244bd88711e1a 0x1aec2c18841106e 0x138437a86f30bba 0x19f4226883f09be) (w 0x24742b781bd027e 0x232406a882e9023 0x15bc40889191b22 0x113448d891d037a)) (q (w 0x4fc383867d0816 0x20f46fd481191e2 0xbac53187ad0bba 0x9dc136482f837a) (w 0xc2c1b1838084db 0x13cc8808101024e 0x3254108820b03c6 0x3c4483087311042))) (q (q (w 0x20f44ff82cb0592 0xe9c712897b0f0a 0x1aec3d387ad14ba 0x20bc1758a690ce6) (w 0x1b3c22681bd0ade 0x246c06a813f0652 0x1a5433e89b9123a 0x18a434a91210d66)) (q (w 0x2044383867d0816 0x102e53a8a928703 0x3cda1c0c38111e1 0x3e2c08584e7101a) (w 0x26443228b6914d2 0x4fc22680d5033a 0x37ea279c56f037a 0x1eb4270883d109e)))))) (q (q (q (q (q (w 0x10c416582e913ee 0xe941d383310656 0x447c2b781bd14d2 0x20344228d2712ba) (w 0x11345b491010f02 0x4fc279856f0d9e 0xe0449044318a4a 0x13ce121864c8703)) (q (w 0x30745ae824b0b25 0x17cc34286670cd2 0x2322322c5cd0e0e 0x19146ec464d81aa) (w 0x13cc2c943818702 0x90c2c944f396ba 0xe04490464596ba 0xfdc787438191be))) (q (q (w 0x30743378b490b26 0x17342f987070cfa 0x208635d87929023 0x43d241fc5c11bad) (w 0x422c6ab484f889a 0x11bc3ff899d0a4a 0x27dc48c8901889a 0x202439e81bd05d6)) (q (w 0x246c09f844d08de 0x84401c87449323 0x20540cf8789170a 0x14940de84870e4a) (w 0x202c2444a638532 0x3d7c0228043162e 0x298e292829914c6 0x100c48d891f1232)))) (q (q (q (w 0x35406b80cf07be 0x26442cc813f089a 0xbac48089f69323 0x113423788090e7a) (w 0x41147ad89e29203 0x252430584331762 0x153448081bd1296 0x1ffc4ce8acb0a4a)) (q (w 0x1cf482889df104e 0x4fc226846f1012 0x194c165910493c7 0x6f478489f70c16) (w 0x278c4a1893f1282 0x3f6a4f1c44d08de 0x307648f89f78532 0x19f409f8e33123a))) (q (q (w 0x26444f18dd781aa 0xe0426f85030a2e 0x213c54082ea8a07 0x202439e891b037a) (w 0x2b22404c44d08de 0x20344338f0d201a 0x138448f8b690f02 0x6f42cc844d09ce)) (q (w 0xd8c7e049918bba 0x3c1438181e30c12 0x219c44f8b850c6a 0xa645b48781101a) (w 0x19cc35d89911286 0x1bd437985dd0cde 0x4fc33e86cf089a 0x3ec42a5901a9323))))) (q (q (q (q (w 0x247c02182991566 0x14942708ac912ce 0xe9448c8599089a 0x25ec4168a7b08e2) (w 0xbac3d387ad0f5e 0x11340de89910652 0x1aec5244991827e 0x264448d49e38cde)) (q (w 0x202628183811012 0x4032218c43112a1 0x227c7868ac91762 0x2da43c0880d10ce) (w 0x149427384e10862 0x18d2218c1bd089a 0x182c5b4899190ce 0x10c44a189410532))) (q (q (w 0x1bcc2ee86bb109e 0x10c609f844d0dea 0x419c31b8f751ff5 0xe0c2a5836706d6) (w 0x138448f82991566 0x29743e187ad105a 0xbac3d78a7b08de 0x4052427c44d037a)) (q (w 0x250414c8bdf1e0a 0x11c41d2884f1286 0x26744168a7b08de 0x1e9c3d687af151a) (w 0x6f4218832905d6 0x4fc33e86cf089a 0x177435d899a8863 0x2522427c6f50de6)))) (q (q (q (w 0x10c44a5893f13ee 0x140c09f83811012 0x1e244bd8f0c8863 0x3c5c42088371d56) (w 0x213c3088a631eee 0x33c06b844d0a4a 0x4fc14c81bd01aa 0x184443786369013)) (q (w 0x149414c8a63085e 0x24643b48808909f 0x4fc2cc891b123e 0x140c2188dd70cfa) (w 0x1fb421c44318702 0xf9403486110ef6 0x84431a81eb08de 0x43c48629067170a))) (q (q (w 0x17743c0886713fe 0xa6422686f516d2 0x44021f2c1bd027e 0x84423781271e0a) (w 0x1ebc3c2882d14f6 0xca455982eb0f5a 0xa64367844d07ca 0x2322093c1bd027e)) (q (w 0x246c09383e59b22 0x143c2a18599123e 0x2da42ee8990824f 0x3d6c44b45038dea) (w 0x2a344ce82cb17be 0xbac35d87a71c4a 0xe942818329105e 0x15bc3058a69074e))))))) (q (q (q (q (q (q (w 0x4fc14c81bd089a 0x143c33e891f123a 0x3b846c888d08a07 0x4fc1c081270a06) (w 0x3541f241278862 0x20264b78dfa8a07 0x237c2188503024d 0xcc46e487c0824f)) (q (w 0x14947c08add06da 0x2404218c4e709c2 0x247c14c844d037a 0x1c2448c891b027e) (w 0x250a281c1270702 0x20be384813f000a 0x10c614c844d0861 0x11342188fdb109d))) (q (q (w 0xa6406a80cf01ae 0x246c09f882f21ae 0x237c09383810a06 0x10c63648c1a824f) (w 0x140e2fe85170ddd 0x20be377866f16b9 0x139c270842f1999 0x41442378e570c6a)) (q (w 0x40dc3d387ff10ca 0x3bd42e1891d0c16 0x149446f891f0532 0x4fc33e86cf089a) (w 0xef4409484f8aee 0xf9448c481383ce 0x49c427911d07cb 0x202c104484f8702)))) (q (q (q (w 0x10c02080371592 0x202e7ed891c8413 0x247c14c8ef50b86 0xf9446f813f0cfa) (w 0x49c1c0884f01aa 0x227c2a582fa87cb 0x182c4f48a9f14ee 0x18246a842fb8532)) (q (w 0x1e54816484f9bc6 0xbec427891c90df 0x247c14c8525089a 0x237c09f836d027e) (w 0x23a217dc7091232 0x184c6a84005800a 0x33c06b8731211a 0x2c3c3048d9a909f))) (q (q (w 0x82448e84891bc6 0x1134171884f1026 0xdb47c082990a4a 0x4fc00288df027e) (w 0xf94384891905f6 0x4ca002c381024e 0x14478412780c6 0x8261fa8878800b)) (q (w 0x1bd217dc4b31c95 0xe061a586f30862 0x3542104c2090ddd 0xa2484643e58532) (w 0x204e28783808863 0x213e1b48e8f1981 0x2e1410883310072 0x1e24480c38b0712))))) (q (q (q (q (w 0x25be0de82990f96 0x2e3a4c8c1b705c9 0x102c597499b81d6 0x27fe00289208817) (w 0x1192524c4d702ad 0xb9a062c0c509b2 0x1f0c4ce8a5d1526 0x2b3a26cc3830f82)) (q (w 0x1a4c7c44a63859e 0x2abe2528aae9503 0x3f4a567c2cf1f3d 0x19fc7144b698942) (w 0x306e3468f18971f 0x140a660c6991989 0x8e468645038d0a 0x14c62298530998b))) (q (q (w 0x42ea24cc69b0931 0x14b47064d0d8356 0x37262e391149b37 0x204a1c0c6850701) (w 0x1c3c86148138d0a 0x285e1ae8a169baf 0x37a20c2c5c90309 0x22bc53f4de9880e)) (q (w 0x162470483b6915f 0x19ac23c83f90d72 0x199c28386ef095a 0x3836384867d176a) (w 0x2c025becc1b16f9 0x68c4574b018212 0x306e3488e8a915f 0x4fa714c3631fc9)))) (q (q (q (w 0x428c4644e33a1fa 0x143c6534e339c66 0x27cc82d4e4b86ba 0x1a54719911d1372) (w 0x1b2488b4e33800a 0xd2c745c6f30dea 0x38cc13c813e9d1f 0x3b8629b8ade9c67)) (q (w 0x3c1636384fb2161 0x3032784c8970b49 0x182c7af4c0d9c66 0x102c1c24e338c22) (w 0x306660c87048817 0x303400280c914dd 0x32e61ae8cb8800b 0xa041468f3b067d))) (q (q (w 0xdb40ce8fe5070a 0x3546e087c9114a 0x23ac60686cf11ae 0x27fa787c13f0a4a) (w 0x25147878f11a146 0xd245084f0f800a 0x1d40a24f178d12 0x3cde3098a769e33)) (q (w 0x1aec56bc10915ad 0x143c09f88ff149a 0x303422688d701aa 0x27fc85180051e1e) (w 0xe24504896693ff 0x4240c7853706da 0x1c44488829911ae 0x27fc386895711d6)))))) (q (q (q (q (q (w 0x1678880051e1e 0x38d24c5d0431315 0x9e400249ff8e0e 0xb544244005827e) (w 0x1e5209fc3030442 0x42f2424c2950512 0x2e40024a0986ba 0x19a433b8304949b)) (q (w 0x20fc1258b5c981b 0x3064243424b8ae6 0x1c1260cc36d0a6e 0x19dc304830b06c6) (w 0xee408085bb14d6 0x25ec4ce8ac90912 0x282271ac5250d32 0x1aa41184a098d12))) (q (q (w 0x2d82354c68906ba 0x8bc30f8e991f5e 0x19bc33086f296c3 0x3c3e29a8f5e9d33) (w 0x154a628c27b18a1 0x115c7658f6b1a32 0x1ebc4ce875f13ca 0x264a788c2e90f4e)) (q (w 0x102a7bbc4fd0212 0x38d43d34f8986da 0x3a3c19481f705d6 0x3e2e34c85152232) (w 0x3c427cfca4d122a 0x3e7c32c865108a6 0x23c446f891b037a 0x3c46292819d0c52)))) (q (q (q (w 0x25ac37f845715a5 0x194441888a71ed6 0x29345128f1095a7 0x274448c426984d2) (w 0x236a788c921122a 0x293478848db837a 0x1c344a24f9f8d32 0x9a61348f9f0e0e)) (q (w 0x441a7cfc2c91989 0x3f4e0de8a5d12da 0x141c7e9875909f9 0x9a688d8268a01b) (w 0x6f45268f8b1195 0xba439e8ad29f17 0x16647c5865908a6 0x65c29281bd0c52))) (q (q (w 0x171c38389d1119e 0x231446188d11196 0x289434c826911ae 0x264c0974269949a) (w 0x3f927c5c1011327 0x1f6c17444dd89ba 0x20023edc2cb020a 0x4144174865308ae)) (q (w 0x1d8452e899d1062 0x20060de87590eae 0xcc464a903309b9 0x281a80ac1bd0656) (w 0xbac1b38a5d192a 0x19c39890150816 0x1494400813520ae 0x20060ce81bd0fb6))))) (q (q (q (q (w 0x405403180670e61 0x200414c8ab31976 0x14940ce81bd0fb6 0x423453c90509003) (w 0x1374398836b2066 0x18c292819d0fb6 0x3cdc54d44dd80ce 0x4144c94a07a066)) (q (w 0xcac26c499388aa 0x6dc3989033140e 0xa64031806709ba 0x13660ce85251326) (w 0x264e1958331140d 0x1e6475a84c1090d 0x10c44c94a078fc2 0x29e6819840a9327))) (q (q (w 0x246a75aca5d1ea1 0x23c42cc88df1002 0x3cde38489d09003 0x3c4648c87091e21) (w 0x24fa7a8c921149a 0x40564a689291e6e 0x3d4640086991ea1 0x252c4a187092019)) (q (w 0x264a806ca4d125a 0x6a4256870918e6 0x3c6c3db89190e62 0x1f6c65d806300ce) (w 0x6f480682991566 0x21e436383de98e7 0x141c2b58efd1ca2 0x62c48c84ad0e12)))) (q (q (q (w 0x2934512891518e6 0x237c40085db1236 0x9a61348f5111e2 0x23220f5c03903d5) (w 0x1b1c377426984d2 0x41447ad886e9003 0x1d8452e899d1062 0xd9c1b587590eae)) (q (w 0x149426c8a77026a 0x36d477b84b689b3 0x1362437c9ff0be6 0x247c26cc299033a) (w 0x150c6f1860910de 0x29345128f11090a 0x248413485c30d22 0x13fc28883de84d3))) (q (q (w 0x23c413488de90df 0x117452a42699192 0x1d645cf4c7381ce 0x1c2c48d85151fa6) (w 0x150c242890316b2 0x1a4413488f10322 0x1b3c4d68b8096b3 0x32ec0d98c669703)) (q (w 0x24a449381bd21be 0x319e7068918973f 0x2d2a5cfca4d173e 0x1e046db4b4b9fa6) (w 0x143c1ab8fd30742 0x24a449381bd21be 0xd5c2bf4db58316 0x2e7c0c58db50a2a)))))))) (q (q (q (q (q (q (w 0x293436789ad1206 0x23cc70688f6935b 0x2e042e389ad173f 0x9a45268a2516b2) (w 0x170c5c98902935b 0x293451288df135a 0x384a134c69104d2 0x9a446449ad8a2a)) (q (w 0xac23d42699242 0xe741558a4e96b3 0x2b242298cb49727 0x14942a9842f1ebe) (w 0x36de82e82689b6b 0xd5c74782ad0739 0x36de0c88db69c27 0x3bde47e88171295))) (q (q (w 0xe1417383630e59 0x3d4678185528e5b 0x3d7a806c2c70615 0x103c7eb501b881e) (w 0x12344fc845312d6 0x149464d8f6b0912 0x2eec0fb900c9faf 0xca41aa8c7505ce)) (q (w 0x18ac840500d8d32 0x99c397462b8bba 0xcf454990810f6a 0xba42ee85e31e76) (w 0x1b3c0de8eb505d6 0x36de6db88c88f6b 0x17ec2ff82991ded 0xc1c1b18b750712)))) (q (q (q (w 0x19c433985dd060a 0x1a6474c86f30dea 0xe142188388a05b 0x3bda82dd0330863) (w 0x17ec2ff842d20ce 0xc1c28d8b750ace 0x1774338867320e6 0x1cf46fa8e990de6)) (q (w 0x267443e896d110e 0x1a64441882d10f6 0x122a5bac5070d0e 0x196416589951e1e) (w 0x21407c816c9def 0x1d8427e89029e1f 0x418613486a3110e 0x419e84681bb0e61))) (q (q (w 0x2462845ca4d1229 0x1a1c5c950b19b6e 0x2eea85dc7110a0e 0x3c6c85d891b0bfe) (w 0xb9c0de83291bea 0x4c40338ef705d2 0x415c38885990212 0xd8c5c94ef791e2)) (q (w 0x22ac244835712d6 0x424097818d0a6e 0x221c39e87611dee 0x1a8c43d899d12f6) (w 0x1d6c38885070d0e 0x221c3b0908b2162 0x3bde83082690d46 0x231c4618b750d41))))) (q (q (q (q (w 0x23440fb838096eb 0xbac16381bd060e 0x230c5ba832905ce 0x233c2838699118a) (w 0x293477b88cb1b6e 0x419a5bac10104d2 0x194c38282e90c26 0x5cc3c985370706)) (q (w 0xa6463f810f021a 0x21ec3e5899d20af 0x1c3446a86a1110e 0x233c46288c316ea) (w 0x9a477b88c71b6e 0x231c81688c296eb 0x1c3482b88d4a05b 0x62c3968329205a))) (q (q (w 0x2314461810116ea 0x232c28386870d32 0x221c39e87cb149a 0x21ec4ce887d12da) (w 0x231c6db88cf0d46 0x1bca396c2691dee 0x14dc6d34b759042 0x231c3968da78f26)) (q (w 0x1a8c43d899d12f6 0x3f02396c2691dee 0xf7c0fb86230a6e 0x17fc2fe8bbb0462) (w 0x1b24363881711a2 0x3a6437985dd0ce6 0x1c4446188c51bea 0x232c46785070d0e)))) (q (q (q (w 0x25ec3968357149a 0x21f443d873d12da 0x36dc77b86a3110e 0x172c3ea426984d2) (w 0x29345128485125e 0x25ec4ce8bec8e5b 0x24440ce812f0eae 0x3a64292810905da)) (q (w 0x7d434c8a4d144a 0x16f402c88748fab 0x93c0f045bd8b96 0x240a462c21b1f26) (w 0x4bc3af87c91fca 0xd8c462827f0322 0x19dc2b986f70606 0x41c408085bd0cde))) (q (q (w 0x293451284850b96 0x2b4a5f6c1f50d32 0x12243148db788a6 0x25ec48887230a4a) (w 0x42409787570ec2 0x1f545f68911033a 0x9a439685990a2a 0xc2c1b1840a8fab)) (q (w 0xb9c16386591f16 0x2fb6138821c8817 0xc64137c26f0461 0x16f412286771d36) (w 0x7d42e590710436 0x1a64292840a9def 0x3bdc488819d03ea 0x1f5419482eb036a)))))) (q (q (q (q (w 0x2442205c269090a 0x293451282ed09fa 0x14944b58e348fab 0x16f433b830306c6) (w 0x1a6424285cb20e2 0x38d27c5c99d03ea 0x1c8c31485c91b6e 0x149448881f50b32)) (q (w 0x1f547c58911033a 0x1e9c3d7873d0ebe 0x2312205c2690816 0x1f241c4895f04fe) (w 0x78477b812f0ebe 0xd8c5de8bb7031e 0x19bc33b85730606 0x172c15a85bd0202))) (q (q (w 0x1cb420589451212 0x9a40fa8699090a 0x372437942b591e2 0x1cb638482ec8817) (w 0x1f560fa86991dc9 0x13f47bb8ec50ead 0x1cb4488836d0a6e 0x9a415a8a4d144a)) (q (w 0x13f638582ec856b 0x2eec378824f0435 0x39ec18086730722 0x24821c8c34503ea) (w 0xad45268a2509fa 0x137c6bd42b584d2 0x35ee14a9032918b 0xad26dbccc50b05)))) (q (q (q (w 0x26245d54dc9a0be 0x1bfc1b1860914d6 0x149471a865112d6 0x29ae4ce897b0d32) (w 0x2fb25d5c6a310f6 0xba443a81b50846 0x7d416386771312 0x160c1f58f6097db)) (q (w 0xb745498c2b0b0a 0x1f5271ac6530cae 0x1a6433b8bed184a 0x2fb66288fa88fab) (w 0xbac17482c91c69 0xe146bd838a98a3 0xfc61f883b69af7 0xd126e4cdc91205))) (q (q (w 0x250a3adc7110eb6 0x14b411990af18a2 0x122c1b18bbb0772 0xca432c8995072e) (w 0x8640da82eb05d2 0x62c02f83451dd2 0x1cf43b0812f0262 0x25ec43e896d110e)) (w 0x42434f887b133a 0x1d6c0fa86990b32 0x23c434f88870ec2 0x75b8b92)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139096274690133),(14,66498889919009148279898245),(35,130868802688602808906743815),(41,13825794191),(42,126457663250575),(43,972869339471618183),(45,9076770979996205637767),(64,8412530502476195242009),(65,693272113813509267138646638617),(71,66498963782546636447826053),(74,92914571714612),(79,1139548161390158017),(92,8120885333),(93,12544200348019135275027),(98,117661972979867),(108,1918569481602930360324),(110,114861087508179586625601596),(147,10330361346455935041543),(159,74357498051326744550580360),(169,1126021967399051411),(188,864759302471450648),(189,1121523314164293729),(190,84122639433780),(191,8449599696438547349637),(194,1085494518151979158),(204,4464621008333893214225),(217,139103321989265),(226,6247705145133200958469876819853316),(235,9445872513900345000110),(245,1324114368627269641),(248,9076883578782177681577),(259,1441220604597854240),(260,633901773896676373164203933905),(267,227057339318359),(274,76473745681688467896443048),(276,220455974060076),(288,1261054627055607827),(291,9445746381769931915410),(293,4949504701725126823706373920293032),(297,1067474069577007252),(308,76473081297127651217694740),(309,130870278536229392593764366),(310,9445818463007429484711),(311,105015844151468),(312,131957436039345),(314,136901815607460),(316,92914571714625),(329,5192923328738372644510174840881296),(337,108312969494662),(346,626467481985997643589131378708),(354,8855301951524280041616),(358,2140056527769685770244),(374,1153058410180960425),(375,103366241058964),(380,9445872482560035258516),(381,9445854485756329459865),(384,12752044182),(388,34155733495824480477544465),(392,9445818439364976574609),(393,136904298733737),(395,130870721258093759498174490),(397,9298023808193998979227),(401,9076897086833086128283),(402,9445854497302006898841),(403,9335097462319832473769),(412,229256563884124),(413,1585320401255964704),(415,4575067281746565644332),(417,12953559214),(418,1153060605781156000),(421,16980091054),(432,1135012671898681519),(446,140750441750681),(448,1153060608197492910),(451,13614260143428863828028),(456,5192923329947741357129805587619990),(473,1153058410315186357),(483,8302007728900203028615),(491,224306412503116),(497,1783494178157273166),(498,508967237542486057),(504,125358352932996),(507,1153060606586691772),(517,42540427931314924737053077511016513633),(520,8377581055865370199753447348756550),(522,74357830281905344559308966),(523,77380440041898041254002840),(536,122113314206227216940310560),(538,12987070831176427241489),(555,14094897806459651350560),(561,1387176308752285716),(564,114859759342597481028755488),(569,841829755485587614731245502468),(573,990910679573102740),(577,348491185613331859818718580726797480648852),(583,1098977826827509908),(584,73752887684684622807072900),(587,999917878962077846),(588,999917878961815702),(590,123709890871500),(613,126035128804232467466305562),(618,972894629648474259),(620,2292184661340942693453215740141588),(622,16118654179475847799566972043938398217),(633,42540245369819033059736523455644205224),(636,1013431426489106636),(638,9335174031760170688681),(641,1153060609606852813),(645,77380587521266241387331744),(656,6004321182253853368238137487466502),(661,1585320400517718048),(664,188022595969049),(696,596741507091464576815783280772),(698,75566940623003356736667826),(700,10330613552982870114321),(702,13134644792563942072388),(703,77380587606836832525320352),(718,14094924843451652300894),(723,886432171481282684980134993958),(724,1427703210793713745),(729,1121531562716471449),(734,9187519004480455909527),(764,1139543212782297220),(768,73752924623204367514050724),(775,13577312601638340788271),(784,77380144848956864486310063),(789,7748506940007408914990620476162129),(792,4575283472122811891761),(801,633901471333153050184327495884),(802,604186074354943536044875063464),(806,83568588398613),(813,1927607717301207090),(815,76473450434699700238286993),(852,9445872497403442348204),(853,990910679572062229),(855,8560081976655523029127),(859,9002984003701568995476),(860,140754200363224),(864,1711436585125773371),(873,210014103388219),(878,1711436585126035516),(880,33249260523574189116170278),(881,1139529467276443801),(890,1153060608667254972),(892,1540284404713701401),(914,3579082729299630407712),(915,16980025478),(916,216055242866692),(917,175926223011872),(918,9335174031760170950825),(919,213858904293420),(920,222652312633348),(921,224851335888900),(922,959366236768223379),(923,15385147558008749203476),(924,63475689939775532546818195),(925,37782916774043986845630496),(926,3547445),(927,125350030385157),(928,14020088513050473963612),(929,127005741146262),(930,885524789128048197636),(932,3252489),(933,66498963705999736433639557),(934,544961945942654984),(935,9150233644883486449689),(936,3547409),(938,10920927381589449711621),(941,42041561740122250782022812250746855444),(943,3514649),(944,3547417),(946,3318043),(947,3350811),(948,103910358917173),(949,3547423),(951,3252517),(952,13577312605487772336145),(953,3350821),(954,9076843046387410583687),(956,3252519),(958,2089311044680134223620899460161575),(961,1139547611433148648),(962,3481897),(963,2433145),(964,3547433),(965,213861052039244),(966,216057927548972),(967,1121531562716496053),(968,216060075294796),(969,210014908899393),(970,224854020571180),(971,4575224926977527496780),(972,222657145061452),(973,105011750051937),(975,134702322122836),(977,14647120165776485146642),(978,27204004159657838140555282),(980,29319919505397767626555414),(981,2140029502323630850052),(984,14056905428455328612372),(985,224307217989731),(986,312071342362947538830288060073512083608439940717027348),(987,16980353120),(988,74357793388417197140197542),(990,3350845),(991,136901815607429),(997,3547457),(998,3187015),(1000,3219781),(1001,3252549),(1002,6247576439269792370386988811329556),(1003,3318085),(1005,26296092093637178211598355),(1007,3252551),(1008,3318087),(1010,1878068121400131634),(1011,1896082519909613618),(1012,963862685744357416),(1013,7748514370368613309279897415581790),(1014,3318097),(1015,3318109),(1016,139103321989289),(1019,127006345101462),(1020,9445872508950864920789),(1021,12987070831177568526368),(1022,70427898954381372505260185),(1024,9445872510601273245915),(1025,15385147560759206117436),(1027,1099004215777730733),(1028,34156213174254881670037540),(1029,1035890043212275760),(1031,1603340847750209572),(1032,9335174030110769184956),(1033,1153060608197533870),(1035,107605761626495690282967060),(1037,6004316229888901275515296751599620),(1038,841836706956646873289265365012),(1039,544971293066657824),(1040,210023565942849),(1041,15385039458423552778281),(1044,132504104681649),(1046,3481969),(1047,42540427918933106160482617329886527656),(1049,762589200042650530363560067078),(1050,1026915284316102793),(1052,1878069770868924493),(1053,3449189),(1054,3481957),(1055,9003096605238333579428),(1057,74357424264355398253084825),(1059,3449191),(1060,1842034374364053553),(1061,4612194981816908087334),(1063,3763428559650096996358),(1064,73752887527039391577047177),(1068,107605761626495690752827428),(1069,118210252152982),(1071,4612194980714644938793),(1076,34156139337704901708029969),(1077,76473155309316915525386400),(1078,972865490711134341),(1079,139103053717710),(1080,1860053722890649650),(1081,1044962122311188646),(1082,1044962122311188649),(1083,8412706195644597207193),(1084,633901773896676373164203933900),(1087,68727597662268),(1088,633901773527669423100053332116),(1092,633901773527669425848832401556),(1093,67103352950413652806238343),(1095,9224480056518695886995),(1096,544971293200973856),(1099,31133160660864922755940356),(1101,66524816048160),(1102,7220787912409933663545093641322532),(1111,12987232991551754584128),(1122,995362044612689952),(1133,250079908047615781915729231880),(1148,3449113),(1152,435610613386810130628845174572152684576800),(1198,12618036870511105556559),(1199,1139548160517644476),(1200,135252682383510),(1201,1108019660899664020),(1202,210015110283326),(1203,1540282755446382614),(1204,14021056788617746849869),(1205,210013029818430),(1206,3416421),(1207,1072090229939134121673624985632),(1208,28412966809682178847457288),(1209,33854018585804027250196524),(1210,108313439240333),(1211,11363577188362718978073),(1212,1031430429688086681),(1213,3383639),(1214,3416445),(1215,37783433305411993916112928),(1216,37783433354953239219109968),(1217,37783433354953239219109920),(1218,37783433323428041827393568),(1219,594278926303732231058777817224),(1220,1071984270166614182),(1221,115465624150921100168511526),(1222,1080990366486618164),(1223,8117549265121833009292),(1224,11363464594523139973161),(1225,122105677168612308198793248),(1226,1540282755446104086),(1227,117107988676740),(1228,12544348973408069525524),(1229,8117414157133347430533),(1230,3383679),(1231,3137917),(1232,563000536795193404),(1233,37783433377478385121067088),(1234,34155954825241364089143328),(1235,8744711522236567945300),(1236,228705801322558),(1237,1157564209166024768),(1238,1153060608667197633),(1239,9445872512251077689564),(1240,1612349146651205702),(1241,136903761535060),(1242,119305065365528),(1243,119307280253024),(1244,119305065463832),(1245,3137657),(1246,8117540287063797440665),(1247,2629753),(1248,2891897),(1249,3468402264857574031380),(1250,3121473),(1251,201766424133708),(1252,4612194978517433884692),(1253,4501501003276764282912),(1254,36876406926330942429200416),(1255,9335174030110970544343),(1256,9445854497302006997205),(1257,4501428928088392564768),(1258,119307280056404),(1259,37783433282875301464145940),(1260,1855536379099480096),(1261,119307280056406),(1262,1157561458710020209),(1263,3416405),(1264,29319919527918515348176916),(1265,115461677160245954446368862),(1266,3514721),(1267,29319919527907518755242016),(1268,1720437186975481918),(1269,1391648023146627120),(1270,118210252128406),(1271,1878030185027371028),(1272,210015110414430),(1273,1139547611433017560),(1274,37783433354950489835978772),(1275,508963389251788841),(1276,14094852763866106617878),(1277,135251876823103),(1278,1153060608667197628),(1279,9335174031760842088664),(1280,3407993),(1281,972870438983245975),(1282,70126110063690805383889065),(1283,67299104123263996139504997664673071110),(1284,1139510223205376148),(1285,544971293200875552),(1286,562997786539589664),(1287,4501500985682430394400),(1288,9003038032051945513128),(1289,135802303979668),(1290,106115355779241),(1291,76473413518672111051473044),(1292,4612100385331395133472),(1293,3137905),(1294,3023207),(1295,33551713343925724721397804),(1296,9150274193224595308596),(1297,9445872508951536042172),(1298,139104663568468),(1299,139104663273524),(1300,544988887064903712),(1301,3320765255823988736044),(1302,1153058410180911319),(1303,1153055659521933398),(1304,140754200461528),(1305,16712114228),(1306,16442654772),(1307,134153036538003),(1308,1098995419684708499),(1309,117110136283270),(1310,9335178524913699397813),(1311,9445872513898734166197),(1312,9445872513900344999997),(1313,9076901584935490994326),(1314,9003024538847128756372),(1315,104464947290247),(1316,122608030015634),(1317,4464621008333893271569),(1318,16979255381),(1319,77380587606836832189685934),(1320,1585320400987488321),(1321,135256373248150),(1322,1139529467276443796),(1323,14832804046),(1324,134153036538004),(1325,105015844151461),(1326,3416373),(1327,1153060607593439420),(1328,1153060609002676412),(1329,117110136447109),(1330,25692699239112873404039188),(1331,119307280253014),(1332,30528992889958886600376340),(1333,15238055567002373464151),(1334,1071984270166769833),(1335,16980025492),(1336,104465350074518),(1337,16980287669),(1338,3137857),(1339,4058707070319363227680),(1340,1000283963897695180603993096212),(1341,3514709),(1342,9297843613625530097688),(1343,88520954478656),(1344,139104932864215),(1345,3449209),(1346,3088705),(1347,1121520012542263444),(1348,8302007694811517321352),(1349,1013428673683046536),(1350,3383655),(1351,210013029883966),(1352,14161330326),(1353,210013029646387),(1354,1139534415481462938),(1355,84122639843460),(1356,1531270607113969684),(1357,222105241501740),(1358,4612194985664729186352),(1359,4169459608299785142320),(1360,4612194981816908103728),(1361,37783101291024319976439840),(1362,972883634532065416),(1363,118209446723734),(1364,84122774061188),(1365,10268893316),(1366,1153060605781213337),(1367,122060220833945),(1368,66526292484121),(1369,279804976653788186213557207060),(1370,10268876934),(1371,208915598639164),(1372,208915598770236),(1373,4612235516961863745596),(1374,14020088513050473570349),(1375,869298093920936096),(1376,9445872508951535780027),(1377,1098981675319574661),(1378,972865490711019653),(1379,74357940935341591244529842),(1380,1540284404713799750),(1381,3579082729299831734292),(1382,83023128215684),(1383,125906229338245),(1384,33854018585810625662386222),(1385,8762278278177509040237982134050848),(1386,3449175),(1387,549486988798468121),(1388,36876406926329292692013126),(1389,136903762026582),(1390,175928370536496),(1391,1720437186975481921),(1392,4612100396326377136148),(1393,623995533130310267332200071364),(1394,77380587633869974691815598),(1395,3449129),(1396,8560320698775009263749),(1397,4612100396326712680473),(1398,623994323909329235074650570885),(1399,1387177408666705956),(1400,136901345706132),(1401,9335097462319832735908),(1402,9003002017000365523125),(1403,127006076666023),(1404,13134545706772720951337),(1405,4501442454832206561312),(1406,12147925126),(1407,1121531562716495924),(1408,436899747228958745),(1409,73750083410241861267726360),(1410,9224471042172615540923),(1411,972895727750684808),(1412,1724931989905834064),(1413,13134568224772871299149),(1414,106115557138606),(1415,3514711),(1416,16980025491),(1417,544953148775776276),(1418,1107991623152009366),(1419,10920927384338698674214),(1420,134153036267572),(1421,106114416033831),(1422,4612122915425703477313),(1423,208915598770268),(1424,1531278304836354068),(1425,76473634987712128990462130),(1426,1585320401323089945),(1427,13134568224770857803817),(1428,140753663172768),(1429,29319919527907518889558048),(1430,9445854497302007029976),(1431,19647332235247982129446932),(1432,37783433354935644885319712),(1433,62870046267194771252543621),(1434,1153058409375523029),(1435,14020088513050473668653),(1436,436896997308571656),(1437,12987016787982039646225),(1438,1153058410315186260),(1439,141304224751680),(1440,217707194990636),(1441,1711436585126035539),(1442,218254266122244),(1443,140754200223957),(1444,9187541525778134745284),(1445,42540427859471176423591211917620969480),(1446,1153027620096827559),(1447,1531274456545517588),(1448,13909259409475521249300),(1449,4501514520122959978537),(1450,193520556802080),(1451,131956697178221),(1452,8117540287062857785477),(1453,114860497212369227316109332),(1454,604186074354943536044875022504),(1455,1261061223655587848),(1456,596757225156450586629024088233),(1457,136904768676053),(1458,99517815898244),(1459,122603936096318),(1460,1139534415213011077),(1461,14020088513049064480837),(1462,15503515688),(1463,134153036538020),(1464,141303956250688),(1465,1612349146651058246),(1466,945863570601637366855119855681),(1467,217709342736460),(1468,12685058222),(1469,1153027620096835729),(1470,140754468642997),(1471,1265544484197007380),(1472,76473745668179870587027520),(1473,10330415389651463372805),(1474,89464680070542517336350758),(1475,27808430103891370167140360),(1476,15384967400829044949012),(1477,11363577184513824161817),(1478,79172421296209),(1479,1153058409308528856),(1480,193520556703769),(1481,5192923329947298464133601450786961),(1482,1265558230038773780),(1483,9335178533710396661980),(1484,213856219611140),(1485,7674638263316085088398),(1486,1337586683192983560),(1487,9335173996566738010164),(1488,869299193499615293),(1489,1540284404713824326),(1490,1711436584052031539),(1491,15237506057473788264470),(1492,27808430166941764950343700),(1493,8560329672982740607063),(1494,77380587629359780008001717),(1495,117112149426308),(1496,1720442135448969310),(1497,3137895),(1498,1153058410315129045),(1499,12886466733),(1500,1121523316177813670),(1501,12953575596),(1502,117657945956485),(1503,1607853794636169276),(1504,1914089222039158820),(1505,9076811514592278274246),(1506,118761685827731),(1507,118207634522244),(1508,15385147566807594008612),(1509,79167588868105),(1510,135253286338695),(1511,54709354136824269641654364),(1512,12987070831176964505632),(1513,131957435981998),(1514,4095641104608263618604),(1515,1071984270167023791),(1516,1391671665264181284),(1517,175926223011888),(1518,73752444805181622010978437),(1519,1612350795918647366),(1520,140750441808032),(1521,1657386792527913008),(1522,1612356294147891270),(1523,77380144799408473029337248),(1524,14020088513050473963580),(1525,9076870067985174544455),(1526,1080990919531421865),(1527,210019539722334),(1528,138552827412575),(1529,70428452361209934345814166),(1530,121504424468540),(1531,135251876954135),(1532,29319919527918514005606420),(1533,1121531562515169449),(1534,136904701681880),(1535,1153058409979633880),(1536,1121528813870391512),(1537,139100368961689),(1538,9445840957362442461344),(1539,1153054008711544992),(1540,127006345150639),(1541,4989950661157020495085797463195780),(1542,15235268758),(1543,9445872513900345041089),(1544,9335178535359395406012),(1545,1153027620096704657),(1546,68727597678654),(1547,103366240837765),(1548,7748727293939307538061541044273217),(1549,139104932995303),(1550,1080920541927841833),(1551,1080990368634101844),(1552,68727597621310),(1553,1035945576267300947),(1554,9076843046387410083975),(1555,7969952822025031950489),(1556,8154023892662698508336),(1557,1720442135448633391),(1558,1139534415213011092),(1559,1153027620096704575),(1560,1153027618216861757),(1561,1085491218207908000),(1562,105011750051927),(1563,127005539614855),(1564,141304224555072),(1565,106115691421877),(1566,210015110225982),(1567,9187505474987661525142),(1568,1031423832416747653),(1569,9445746397715736297553),(1570,135255970693295),(1571,135252078354582),(1572,1139548706582134934),(1573,1612349146651205670),(1574,127006345175190),(1575,3375225),(1577,1711436585126035547),(1578,1080943079768596521),(1579,1153027619224289430),(1580,1612345298226036774),(1581,945862663575123158567989649502),(1582,562997787680579609),(1583,616562147286739384133644460053),(1584,9076897068139441995924),(1585,1121530462735106241),(1586,1121520016703365301),(1587,139104932765792),(1588,6494006103054195196039),(1589,131951059410985),(1590,136901949825159),(1591,4058747620860099018790),(1592,134704470204557),(1593,139102718173331),(1594,139101174472878),(1595,73752444949314401467441285),(1596,9113664467040757555333),(1597,633901773896676369315980345541),(1598,210015110225985),(1599,66524815949856),(1600,125355601207437),(1601,136901949825174),(1602,140754200363189),(1603,14020088505352482988085),(1604,1333091880732368901),(1605,1711436585461653564),(1606,9003002017000365129797),(1607,7047444454062500708488),(1608,77380587534764394274947232),(1609,1747442840008957956),(1610,1819489987478298665),(1611,604183656060397776692957151380),(1612,68916889132202542184530068),(1613,210013029670971),(1614,1080994217999302821),(1615,66796730625444760787353622),(1616,15384967400829514850324),(1617,31131979875570177766735876),(1618,544997681681211424),(1619,77380587534779238151790760),(1620,1711436585461653596),(1621,106115355779217),(1622,869291495843684413),(1623,609139043400997661833436709030),(1624,210013231210558),(1625,1837530776884428881),(1626,34155733477832071730741252),(1627,210014103674971),(1628,42041784868921391234249543559689699473),(1629,14508622630536774728974344),(1630,13577312605488041033805),(1631,9261373529272213880982),(1632,1085495069049110703),(1633,1441187618108071968),(1634,37480832969660160073408558),(1635,11806425149670160670752),(1636,2361457992901419450412),(1637,210019539697758),(1638,37480722248671019093557292),(1639,1531274456948449300),(1640,14429642884),(1641,4612122919274463871008),(1642,436899197338763296),(1643,1841985993033531396),(1644,4575211414528975290444),(1645,4575220423377497473100),(1646,14094897793815267631136),(1647,125358017388709),(1648,945862059185982327999849218110),(1649,9003002018649834406069),(1650,1139529467276443829),(1651,8117540287063797440645),(1652,12987016787981905797152),(1653,25636356155),(1654,25636380731),(1655,14647975849153043628057),(1656,210014908588079),(1657,126035128889805808591347748),(1658,1711436584052072507),(1659,1098981675319459988),(1660,210013029539887),(1661,66498890031626629103747220),(1662,73752887702699021316554893),(1663,972895727079120967),(1664,66526963695648),(1665,1715907196182986784),(1666,193520556802073),(1667,66526963793945),(1668,200664764760108),(1669,972895730300928153),(1670,16175079617),(1671,7140101456226975225653219201122329),(1672,107606942186589563183054925),(1673,167679415926828),(1674,33853944789827131569438764),(1675,13134568224769045602309),(1676,4132476041012858945552),(1677,13429788193594314162225),(1678,3099395315889445421062),(1679,14295769269),(1680,2324523968508660645906),(1681,563000535318749216),(1682,999917878962176132),(1683,1612345298024325127),(1684,1612345298225864751),(1685,10330559509787811454981),(1686,4612231016111485501508),(1687,544994935452770340),(1688,108211847827261846859669536),(1689,544953148775759880),(1690,544953148775776264),(1691,1459212464192790532),(1692,1639378441399312433),(1693,1603340847884836932),(1694,139101174407332),(1695,1513271053555212304),(1696,1603336998922854436),(1697,1724914395572043808),(1698,1612345298225651719),(1699,9003002018100078477460),(1700,9445872513900345000045),(1701,945814603091556729632995000364),(1702,9335151509363248971948),(1703,495447640419729440),(1704,60479649620016),(1705,210022760923230),(1706,37783101318059662709833774),(1707,29319919527918515347783700),(1708,15034212557),(1709,4612122919274463854624),(1710,563003285909766176),(1711,75264044851104422114533544),(1712,911232080909486138256526188585),(1713,222657614962764),(1714,217709812637772),(1715,1121517267924459668),(1716,37783101291041914310328352),(1717,8117490733720645304465),(1718,117110136520878),(1719,131957436063918),(1720,175926222905361),(1721,886461785994385625646570528800),(1722,130307430326404),(1723,1468220762757849127),(1724,1612345298024800335),(1725,14906410425564845801504),(1726,14020088513050138124341),(1727,119859250946199),(1728,981902380739747991),(1729,1153058410180829337),(1730,544988887400448032),(1731,1121528813937500376),(1732,4612194984565821653040),(1733,9187451443338951557268),(1734,76473782561672966145056988),(1735,139104932864216),(1736,139104932864153),(1737,9335065929974743072916),(1738,9445872513900143747292),(1739,131957435982015),(1740,139104395731104),(1741,193521630584849),(1742,1914091971422060592),(1743,126457663250569),(1744,633899657538392573543294845096),(1745,1589822351347433494),(1746,9076770959651415163015),(1747,1720563079982882838),(1748,29319919527919614859411478),(1749,77380440032886435764535392),(1750,131404995559591),(1751,1139547611432943809),(1752,9187514495383337353363),(1753,609136020532996765652402487430),(1754,58492968678426027345008796844060360708),(1755,59153161108548706944126578513578147876),(1756,66800936496608214073475094),(1757,1049447026616762533),(1758,972865490711117959),(1759,309514329740872988338164072470),(1760,129660873245405478073344021),(1761,73752887527039391577047172),(1762,7674638263316085088392),(1763,76473782561666368001245357),(1764,626467482428845619739913035796),(1765,9003002020299101733012),(1766,7121298999746791473297),(1767,959370086871089300),(1768,73753367372096930460377261),(1769,1153058410181042407),(1770,9187550532977523703905),(1771,9335137999112310849705),(1772,1139547611433148645),(1773,720660063086321797),(1774,1121526065091354820),(1775,9076770979996407218326),(1776,1121523316177813639),(1777,1121527164602982497),(1778,1153058410180960485),(1779,1139547609352544449),(1780,14094852765514904248399),(1781,1139547611097506012),(1782,1153027620096917649),(1783,1724940787072729168),(1784,4501514520123564343376),(1785,9445831950163858858144),(1786,9445872506202488479932),(1787,125906229543045),(1788,972895731307823239),(1789,1603340847884836900),(1790,4612122917624860639254),(1791,68727597809726),(1792,77378373745324965554774164),(1793,9224493560170953719986),(1794,4612194980714980483113),(1795,9003002018649834406021),(1796,9187469459386929922181),(1797,972870438983245957),(1798,139104932864213),(1799,8302025742199402438809),(1800,8523368657784919343254),(1801,633901773675301922483341869216),(1802,1139543209829277849),(1803,972883632652976264),(1804,5192923329947630627136762545610900),(1805,73752924596187168735658117),(1806,9335065929974743187604),(1807,2924853),(1808,9076770979996205965462),(1809,1121518367436087446),(1810,36875853429412795251048468),(1811,609134207402535274839065378966),(1812,11806776448033617215513),(1813,9335174021313602404500),(1814,9002984002601856114836),(1815,11806208975237504303121),(1816,1121499673456427156),(1817,4169464099250867585028),(1819,175926222913561),(1820,9076798002144061571207),(1821,1121518367436087431),(1822,9187577559523157352663),(1823,9335137996365948010660),(1824,96716463884617087231197205),(1825,12987016787982039588881),(1826,563016481458937918),(1827,175926223011865),(1828,77380144848956864553558185),(1829,9445872501804441706664),(1830,968373436022988947),(1831,9003002018649833898131),(1832,9445872495206566863053),(1833,1135039063399170237),(1834,1121530463137759401),(1835,13577312605486631624745),(1836,4058720597062372016160),(1837,1121517267924459673),(1838,1139543212245655733),(1839,1117020816129425449),(1840,990898033041555609),(1841,1107983376009314367),(1842,9076798003793396162710),(1843,135251071516819),(1844,1044962118485704840),(1845,1013428673683046548),(1846,9335137994716412084412),(1847,968378385436033174),(1848,623997044508981740550550454425),(1849,123160269398222),(1850,126457663250599),(1851,207266331156545),(1852,9335065929974743187652),(1853,127005539770518),(1854,959366238378950809),(1855,972885831676248197),(1856,972895727280791687),(1857,12987016787981905371153),(1858,136904768659609),(1859,67078330179649),(1860,68727597621313),(1861,77380587606848379209351342),(1862,125906229428372),(1863,9445872510601608790190),(1864,1121528813467664553),(1865,96718677692073663508422681),(1866,84122639941766),(1867,1121528813736091801),(1868,1153060608063275196),(1869,127006345150630),(1870,4612172460519766794272),(1871,1139516821416091817),(1872,108209708004949294739423238),(1873,127008962560169),(1874,136903493329060),(1875,4612181467719021535264),(1876,1139543212715376833),(1877,1842018980395655174),(1878,762589200042650530362150666244),(1879,123705863905344),(1880,33853944789819433645621292),(1881,1013431976379072665),(1882,15385071001762416369684),(1883,169882935812161),(1884,596759038729728526199278665860),(1885,562997787881906198),(1886,9187437930889862357145),(1887,8560104494653659848837),(1888,4612231016111485452324),(1889,689133216293068936),(1891,1603411766250586148),(1892,869299194305052817),(1893,10330613552982870097937),(1894,7969961801733610061959),(1895,1098994319703179412),(1896,6247608631151459692987607928946708),(1897,1157557060663509113),(1898,1153058408234393753),(1899,73753035317191154599231637),(1900,14093875484396838723671),(1901,9187523500931043066009),(1902,1720443784515035223),(1903,6235720156976914792583),(1904,1720437186975424577),(1905,103366625956788304536084501),(1907,1121528813870293145),(1908,9482734445509794406566),(1909,136905574121688),(1910,72544293960510362747142292),(1911,12987016787981436035104),(1912,1153058409375604949),(1913,9445872513900344942780),(1914,140754200461544),(1915,9187518997881708421284),(1916,9261364524271848161428),(1917,136904768790744),(1918,9445746396616225054880),(1919,4021678471983831351342),(1920,12986944727638753157145),(1921,945892588104166460805685567520),(1922,5192923329948036491541780325138646),(1923,115465034386579482185834583),(1924,7261357683377394186456379252948996),(1925,4612122914324513988628),(1926,103374078441400680801665031),(1927,8117526762517664243845),(1928,76473745677187062392684628),(1929,1616859344019447902),(1930,8449622214436684710036),(1931,1139536062601142440),(1932,65287897906426778783719557),(1933,83572547723273),(1934,633901773527669423098173849748),(1935,11363649242107861958661),(1936,10920936384940078211079),(1937,11363649242107862130708),(1938,121510263562405),(1939,1153058410181042345),(1940,30528992813381748808515604),(1941,626472621581253276056335949976),(1942,604185167070210948325298184340),(1943,12617996332616565071891),(1944,9445746396616225063105),(1945,1044928033289609351),(1946,1616854395545960510),(1947,9335174032859749687509),(1948,140754199847012),(1949,210013029638203),(1950,869299194305052825),(1951,7969961813278951940243),(1952,8301994206003068993669),(1953,1540285504695230486),(1954,117110941851801),(1955,131947905556497),(1956,9335178535360133865660),(1957,9445818456959444689056),(1958,1657386790648406055),(1959,1139534415213011140),(1960,945892588104166464654378917920),(1961,13909331475865652240404),(1962,4464598510126361813012),(1963,11363649248705133256724),(1964,945893788581395307923289653284),(1965,210014103625815),(1966,1720563081526566937),(1967,3763487110841554223108),(1969,1715907196317302832),(1970,1013429776953213073),(1971,123709689569425),(1972,1022438075987951764),(1973,1585320401457225760),(1974,1121515609998917656),(1975,8412580093755452072068),(1976,1071984270166507670),(1977,9482747966750479745108),(1978,131956831281231),(1980,2271852729299684337512623165022254),(1981,37480131907821365780660300),(1982,1540282755446358023),(1983,11363685274753373192237),(1984,53330676514869),(1985,1475820599486753849348),(1986,2140029502325107515398),(1987,1157564208629153856),(1988,3468280652822080651284),(1990,1720435537305329726),(1991,972870438983245970),(1992,122060287959187),(1993,1044931881915957381),(1994,9445800424966601416864),(1995,1697924137312157775),(1996,391859901187923993),(1997,1878091761571389541),(1998,63478060952963170955203656505872597052),(1999,307042983687456028572718080046),(2000,8117526774614708363397),(2001,1540282755446358041),(2002,188022327492633),(2003,9076870067985174806567),(2005,563016480385065022),(2006,9445746397715736731808),(2007,117661570228361),(2008,3763541157889266212870),(2009,1108003717779865753),(2010,972865490711109768),(2011,1720443784716410942),(2012,1860055373164896318),(2013,945823973447362953716993310764),(2014,10330559516384411435016),(2015,544997684231725081),(2016,6937173413731375992848760355668055),(2017,116561924366485),(2018,13577366650333441073200),(2019,15385134050510213890067),(2020,977398781111894113),(2021,66524815949849),(2022,9445746397715535364256),(2023,99515802730630),(2024,9187491977934352736390),(2025,1032519373351505834276999733268),(2026,1603336999258267693),(2027,7748752081749331646911377727291414),(2028,1842007985816510510),(2029,508963389251788848),(2030,135256373444774),(2031,31131795439656287464644612),(2032,4612122914324849532953),(2033,37782252628212986168188974),(2034,11806353092076257017881),(2035,1711436585126027349),(2036,40878426359450087458638480498427609236),(2037,1139546509908025497),(2038,68725986828341),(2039,162179173105668),(2040,309518561313305554164793163820),(2041,8539926918379562255679575762018345),(2042,13245325257006199382081),(2043,210014103650369),(2044,972894630453649558),(2045,34156176249234388490338350),(2046,4612194981816908169281),(2047,11363649245956354228265),(2048,37783101291024319976538160),(2049,4612194981814492168240),(2050,945823066051981443245023903788),(2051,10330415389651463446533),(2052,1720442134777831503),(2053,563016478237302809),(2054,762647537281149935328971628564),(2055,10920927390935567114248),(2056,13134536697925339521029),(2057,175934544551961),(2058,626472017376624855686883049556),(2059,210014103412795),(2060,9003024534998502375572),(2061,4095636590559383044100),(2062,1657386791655301168),(2063,11806425149670295044137),(2064,1711436585126060123),(2065,123323420671532149682978848),(2066,1842020078028251140),(2067,7707625167041774001019491640000556),(2068,27203708975711765798461486),(2069,1720443784716410974),(2071,14094852765515978039321),(2072,13909408048608216727629),(2073,222105711403052),(2074,115465624150921100168577086),(2075,15237519568273140277330),(2076,7969880736940317376645),(2077,8117540287059636330629),(2078,84122774159492),(2079,139104060448961),(2080,1031445275444158597),(2081,1612356293946564646),(2082,1860048775423967270),(2083,33551012273072582468943916),(2084,4575080794195117850668),(2085,9482743478550726713533),(2086,1612345298024652847),(2087,7969952790685863182469),(2088,11363487112520941248532),(2089,11806353092076256960529),(2090,563016480385048636),(2092,77380587593330983257538729),(2093,122113314206227216336257056),(2094,544983385815326740),(2097,9003096605238333579460),(2098,15237452008780970213426),(2100,14094852772111974023247),(2101,9003096601389706879145),(2102,210015110160455),(2103,14020088513049668321325),(2104,1121523315170943126),(2105,210023566458974),(2106,123709890969806),(2107,15101305038),(2108,10920688686960572833809),(2109,105011750051950),(2110,114859316620739711664037924),(2111,76472970819353782246613160),(2112,945862663575195233759448121438),(2113,1715940185089040446),(2114,99517480599705),(2115,210012828524609),(2116,83571004596289),(2117,16980279383),(2118,1819489987679658030),(2119,8264952076524132671509),(2120,1603338098971279396),(2121,8855247886883912065045),(2122,14020088513049668362285),(2123,815235655193903236),(2124,1720426191053840449),(2125,127006345150633),(2126,13134644792563807584292),(2127,14094753691269427855407),(2128,10330320810210796642311),(2129,16980025497),(2130,864775249416683572),(2131,132503634845865),(2132,125906699329705),(2133,76473450434700800018735264),(2134,16979755060),(2137,127004935635091),(2138,139104798285977),(2139,127005741097110),(2140,14094969864054763257903),(2142,9002857884217687482516),(2143,10201260055),(2144,309514329408786528776199782420),(2147,1139514621653680180),(2148,1657386792527716400),(2149,9002853380618328506516),(2150,5111771407403501709985383521550468),(2151,30528513261094473547677716),(2152,1121528813467279513),(2153,107598124629395036313116693),(2154,1657386792527601711),(2156,1107983376009339027),(2157,562997787881906201),(2158,831929559901757939104627564577),(2160,123153691451445),(2161,1153058410315186405),(2162,1603372184301789285),(2163,1107994921686679684),(2164,274853821881965740306475728949),(2165,8892344070006422151300),(2166,37782363340203724858834988),(2167,77380144799410672119685280),(2168,12581165902558564524052),(2170,267425577257171169379289997332),(2171,250091091644622525645818544165),(2172,1153058410315161769),(2173,3579082729299831341076),(2175,141298586280021),(2177,12987016787982039916561),(2180,9445872510600199495868),(2181,127006345224358),(2182,8560158547195238596744),(2183,5132068673496845767985539390603436),(2184,684630166153011332),(2185,77380587593330981445533873),(2188,5192923330552647033852328840757436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39ec80686650721 0x1d8439e812f0202 0xd140c586a3110e 0xd140c5905c8723) (w 0x2fdc0984c518e22 0x1d8439e805f0faa 0x1c3c77488870442 0x7d434c83910d46)) (q (w 0xe445d588f68723 0x1d6c62881f5090a 0x9a615a82691b92 0x423215ac0150b09) (w 0xe4682d8d7b0446 0x10bc503475b8e62 0x369a3eac5250722 0x23225d5c99d12f6))) (q (q (w 0xb24173426984d2 0x16fc33b8e9a97ef 0x25ac1dc860906c6 0x2674244848d13f2) (w 0x121a628c69912f6 0x1c144b5860917d6 0xbac11a838a97d7 0x14540eb4dc98662)) (q (w 0x145444041d78d0e 0x1aec6a98fc09103 0x2674665866f0ce6 0x240a665c6bb12f6) (w 0x242a6a9c9211562 0x24271ac94d1562 0x17fc2b3816d1eca 0x2162762c5071bea)))) (q (q (q (w 0x4046284859837a 0xf7a7b0c1f71dcb 0x7dc7474f65875a 0x4a4031875a9eef) (w 0x2b5a7c5c0cb01a2 0x29aa56bc4530d86 0x4246284fa983ea 0x42c091875aa01b)) (q (w 0xc023adc0cb01a2 0x2ac4497502d80b2 0x103c01d8f5ea0af 0x344092848d13f2) (w 0x314282dc5250196 0x109c2db505d8a6e 0xec42c48ec50842 0x12ec0d58f1d1eca))) (q (q (w 0x1b1c2408a5507ee 0x26b43798e990ce2 0x1a1c24283570a2a 0x6ac2bf4ec58d32) (w 0x9a40648ec4a0bf 0x14dc6654ec59aa6 0xd5c28a8f770de6 0x1a8c43d8ec50d0e)) (q (w 0x48c6da4ec59aa6 0x25ec06580d10216 0x1a8c44289e510f6 0xf7c25c8efc9b6b) (w 0x59c0b684d70802 0x143c0d5903f1e56 0x7d480644b986ae 0x416c6da8b5e9e57))))) (q (q (q (q (w 0x25ec443876116bf 0x4036351887b133a 0x1bfc5648f0d2035 0x6f42c1864f0caa) (w 0x1e2436785dd134e 0x25ec43e896d110e 0x2934351887b133a 0x137c59249a78a4a)) (q (w 0x403449689a71d52 0x249c2928f2b11c2 0x22144f28ec50972 0x293424286a310f6) (w 0x32c06880c90b32 0x2e4a25ccd5304d2 0x5b412989751776 0x6ac25d425386ae))) (q (q (w 0x19c42408a5504a6 0xd5c28a89ad0de6 0x121425c8a25125e 0x354c13480c9149a) (w 0x94c388891884a7 0x112c7d144b99aa6 0x149424284bb14aa 0x21ec4bd87110192)) (q (w 0x2d7c49649758d46 0x25ec4ce84b912ea 0x1a8c443887b0ec2 0x1c3c1348599149a) (w 0x94e4908d5304a6 0x12344fc80632035 0x42c09344b98266 0x25d60fb8cca824f)))) (q (q (q (w 0x417a129c25311e1 0x269e28383570e22 0x172c33e8da71701 0x172c7d4899d12f6) (w 0x3bdc4af4a558212 0x16042c285dd036a 0x15cc7b490150746 0x41c42de866f0ada)) (q (w 0x15b62e586910d3a 0x3a6c7348bbd1edd 0x4cc33b857300be 0x7d4838819d0b7a) (w 0x13f42e584851206 0x41c408082530cfa 0x29543ab88370ada 0x9a40648a4d090a))) (q (q (w 0x38a22b6c51504a6 0x22cc110813f04fe 0x2094099910300be 0x14940ce87c10eae) (w 0x3dcc4938a6b0202 0x3bd439681f520e2 0x1b3c242856d120a 0x13f42e58691149a)) (q (w 0x222209fc2530cfa 0x13f638484ad171e 0x1e143e48e410421 0x15b6099875d0ebe) (w 0x170c10881bd127d 0x1f14573872d9e22 0x9a452681250eb6 0xa6412986910d3a)))))) (q (q (q (q (q (w 0x3e2c396412591ca 0x4945d587c10efe 0x250c48488e50532 0x9a40648a4d09fa) (w 0x4fc12986910d3a 0x27fc2568918824b 0x496129867d024a 0x2b4c7c582990ad9)) (q (w 0x12e43af87610f92 0x267406580d1033a 0x25ec292848908a6 0x4242cc88df1206) (w 0x247c7c588de8973 0x1d5c3e0819d0266 0x9a408484b91206 0x75a25cc125027e))) (q (q (w 0x267453589e303ee 0xabc32541d78a4a 0x237c5e58e8f0c3e 0x154c09984df085a) (w 0x64408485250a9e 0x171c0eb8757104a 0x19f409284b90e0e 0x2462092c13f04a6)) (q (w 0x1454527413f89fa 0x31440fb8c750732 0x25ac1b1870b0cfa 0x2674292897b0912) (w 0x75e0648109027e 0x69c0c58b3b1161 0x247c1ab85150afe 0x4fc29281d7104a)))) (q (q (q (w 0x306c33e870b0192 0x422c1348253024a 0xd5c20589ac824b 0x4fe383867d0a2a) (w 0x3252092c12511e1 0x75e1c5838506ce 0x94e01480230155 0x14bc134c4530911)) (q (w 0x2e643a980da855f 0x36c00b82e481b7 0x12e609288c88817 0x13f608a80731515) (w 0x21ea2b6c0ef0971 0x192e351810120ba 0x263a396c1a51f1d 0x44485947538052))) (q (q (w 0x1dfe0808da68eb7 0x275470e845d0e59 0x188c1a5472d949a 0x3d947a481fb0b7e) (w 0x309402785db0b12 0x51400686990d0e 0x19d43388d93034a 0xd2e70e845b08ba)) (q (w 0x364c1a580231511 0xd2c0808baa8697 0x2754351887b0e5a 0x24842b684b9149a) (w 0x176215805c8697 0x16fa1a5c34b1231 0x369202ec3c900ba 0x39fc006472d8d32))))) (q (q (q (q (w 0x117433c8d930e5a 0x40e2396c4af1c3a 0x1a8c4888aab0362 0x14dc244897b10f6) (w 0x364c225872d0202 0x12e4257856d1c3a 0x3cc006434b8696 0xd2c48c456d81c6)) (q (w 0xb165db82c48697 0x1c0c54986bb1da1 0x278e194889a8e5b 0xf7a52ac32916e9) (w 0x3bf43fc8a6b8882 0x1c3425785070ad6 0xd2c569c1a51513 0x177442c4b258972))) (q (q (w 0x2d7e6ca86ef127e 0x208c5bac0c91919 0x160a5c0c6871fa6 0x17742f9893f037a) (w 0x1cb4194840a971f 0x1aec3278b8f0dee 0x1e4c549810d021e 0x4841b685371b4e)) (q (w 0x25b4443873d0d0e 0x6144728a4d10fa 0x21ec4bd899d0efe 0x145424284b90d46) (w 0x208c35582ea830b 0x18f417f83988817 0x446437a8ccb20e6 0xbfe34c899d0de6)))) (q (q (q (w 0x1fda31ecbbb0fed 0xe341aa8c751ec2 0x24240d18d988d57 0x2c944a284b9030a) (w 0x2b4c25c41858696 0x6161a5818511ee 0x6121a5c3b71cf1 0x1e4006418598ce)) (q (w 0x1e4e0c2908a8e5b 0x3ffa41fc685107d 0x145478e49eb93d6 0xb2c68e4ad381de) (w 0x116c23c4b2585d6 0xb9a5c7c68709fe 0x1d5c52e897b132a 0x92a5ccc12f0eb2))) (q (q (w 0xc0a125c5f30b82 0x121a5d5c66b0cf2 0x2dd45934bcb8caa 0x309615e839896eb) (w 0x3fac646c4b11b5d 0xd5c7794d538962 0x39063338e298d0e 0x17ec3398bbb1b41)) (q (w 0x4fc1ab8ea90de6 0x4fe3438e410a2a 0x2d225bfcb7f0269 0x1b1c7b24b4988ea) (w 0x3652720cd9520b2 0x187423a8f650d8e 0x27fc2f98de31bba 0x2eb411244758d0e))))))) (q (q (q (q (q (q (w 0x1bc2112c3510d66 0x38c41778673193a 0xd44653851108ee 0x2a22112c687044a) (w 0x19c45af45118362 0x221c39e86871702 0x2c9a5afc87d12da 0x17742408bad8746)) (q (w 0x1bcc37a8de38ce2 0x3f4c0648b5f0652 0x2d7e343887d12da 0x6ac74783751c25) (w 0x3632709c5070d0e 0x3ffc33886571d8e 0x25b428386871702 0x378c3794d8d837a))) (q (q (w 0x3246c683291bea 0x25b428386871fa6 0x378e33884789b1b 0x221c43e873d1b19) (w 0x387e70f82ea9b1b 0x3aa2745cc751d15 0x8c2762c3571bae 0x1b2419390a70c42)) (q (w 0xc9e2e785f30cde 0x29c45de91110ae1 0xaf40d98bbb03da 0x4245cc45718456) (w 0x1a1c703834a8c43 0xc9c720434b8a0e 0x3c1472883de864f 0x1a1c25781b10ad6)))) (q (q (q (w 0x2df447e4b998a0e 0x12bc0d88efc9c83 0x7e41e485be9d8f 0x3b1c5cc43c98c46) (w 0x12c45184b998a0e 0xd2e338834a9da3 0x832779c6711cf1 0x3c6c1084ef79fbe)) (q (w 0x39441a54f0598aa 0x82628386870412 0x38aa788c6671e6d 0x12b428386870906) (w 0x1b1c63d8b8e8907 0x16247794b8f8d0e 0x141c3438df50de6 0x19c428183de8b13))) (q (q (w 0x3c4263dcf651cf2 0x141c34386f30b12 0x3e6c10c4589895a 0x39e60d88d989c57) (w 0x1cc2779c3eb0751 0xb2c00c8c951e1a 0x208c17586590592 0x240a788c1bd1ffe)) (q (w 0x34bc2ee8f2b935a 0x36a7a4c8df037a 0x137c17f40db9a2e 0x36640c586ab0a9e) (w 0x21ec343891d1206 0x14b4351888513ca 0xbfe48d89191e92 0x2b746588d310c61))))) (q (q (q (q (w 0x34bc1b6819714a2 0x221c3e588df037a 0x22144f2899d151a 0x1b3c351887b0ade) (w 0x3e046658a408c63 0x21ec34385151eee 0x1aae47385250d46 0x3dac67c8cc501b5)) (q (w 0x43456e8fd3021e 0x14545588da7032e 0x221c3e58a4d0d9e 0x22144f2887d12da) (w 0x25ec4ce85251936 0x1aac31486a310f6 0x2d7a06dc2ff0c62 0x1a8c06d88e50a2a))) (q (q (w 0x2df447840db9236 0x43e1408388821b 0x23ba06dc0db0219 0x19c80742ff96fa) (w 0x3c0c8438f7a8c63 0x1aae2a785531ed6 0x2372087c36b021d 0x17cc7954a41935a)) (q (w 0x1aec7434a5181b6 0x294428a8d9516bf 0xd5c46e40db81b6 0x332e1ab890a94a3) (w 0x221c39e832910b2 0x369e353887d12da 0x431a0f5c1eb0415 0x29462ee8a511b4e)))) (q (q (q (w 0x16e42db81f90799 0x31d447381f98bb6 0x121447488dd1762 0xca45c08cca9b4f) (w 0x26340fc8c749997 0x18246d38ccb11de 0x19c435d85250dfe 0x294437786670cde)) (q (w 0x21f434e8687090a 0x7e6353887b133a 0x2a3443e896d1ac1 0x1bbe441882d10f6) (w 0x7e606d835d03f1 0x290466589ad11dd 0x1ba433886a710fa 0xd7434383d910f2))) (q (q (w 0x7e628a80db03f2 0x2b4a43cc1ad1725 0x21e44558b3b0316 0x12e2455c8e90d0e) (w 0x239c4558a4196fa 0x1aec3818bb106c6 0x267447486870de6 0x1a9c44289e510f6)) (q (w 0x237428a84850fd2 0x1a1c5ba8fd29157 0x21e425c4a5192da 0x2ec459d89491172) (w 0x1bcc35d85251296 0x12e443c88ac96eb 0x294447e898d1676 0x19c437a85dd16ea)))))) (q (q (q (q (q (w 0x1bfc44289e510fa 0x21ec4ce870306c6 0x1bcc35d85250d3e 0x62c3f548ad8d0e) (w 0x1a7c43d899d115a 0x22ac5be86870a4a 0x180a3f5c0db03f2 0x14543f548ad9f2a)) (q (w 0x19c452882fe8fd7 0x1a1c37a86f30bba 0x1454485869f10fa 0x36c0fc88ab0fd6) (w 0x252c78888fc83f3 0x3d6c3cc42ff8532 0x18be1c58d7b0c5e 0x18bc4748b7d05fd))) (q (q (w 0xe2c2a98f6b1e06 0x1cf43c487cb10fa 0x25ec44289e5110e 0x1a9c43d899d0a4a) (w 0x7e4194819705ff 0x10c564462f81b6 0x40cc5158a0708a6 0x7dc11882331fae)) (q (w 0xd8c30488e71f82 0x1b2438186ff1762 0x3a6486a86730d76 0x137c3158f030de6) (w 0x25ec2a785531ed6 0x220c416888513ca 0x1a9c43d899d1936 0x67456988c28fd7)))) (q (q (q (w 0x23a43f487eb0316 0x39023f5c687090a 0x1a9c43e894b14a2 0xcfc3bd85209157) (w 0x122402187d5140e 0x2ec47bd84531592 0x1aec381837b1156 0x1bd437985dd0ce2)) (q (w 0x154c7b584df1e06 0x1b3c17f810f0a9e 0x1e243e58687149a 0x1fac44289e5110e) (w 0x26742928c9b12f6 0x18bc0cb86a710f6 0x40da0fcc0db03f2 0x240a17fcbb10ca2))) (q (q (w 0x3d1c45e452186ae 0x1dee06d891e8c5f 0x1f5634388791161 0xd8c3ea8a411239) (w 0x1bcc35d8bb10e06 0x27942a78b3b09be 0x1a9c43d8885133a 0x148429286870ef6)) (q (w 0x1f560fd8e9a8ef7 0x62c34385150afd 0x21e60c888d48fd7 0x22ae3438de30de5) (w 0x1dee3bd85210fd5 0x2ec411889751219 0x1bcc2ff86bb0d92 0x267429286870dea))))) (q (q (q (q (w 0x243c28a86a710f6 0x7e406d85210ef6 0x3c0c3f6843a83f3 0xe142a98f6b2066) (w 0x1f2c4bd899d13ca 0x21ec442828d052e 0x1494351881f110e 0x65c47483290a43)) (q (w 0x207a3bdc1f901b6 0x7e419488df0532 0x1dee0fc81970ef6 0x153c26f8b5f0de5) (w 0x27943bd85250d0e 0x65c0fc86a7110a 0x1a1c70c41f983f2 0x17742ec882e8ef7))) (q (q (w 0x1a74343859917c6 0x21643388d488fd7 0x20be4b686871702 0x24fc0c287eb1281) (w 0x220c39e882d105e 0x23dc350888710fa 0xa641948b7d06be 0x36c4a183571212)) (q (w 0x1fae28a81f911ca 0x6144a085371761 0x250c34386f30d76 0x26743f580db03f2) (w 0x14545be86a110f6 0x257c3388cfc81b7 0x3bc0d18eed02da 0x7e61ab85150d0e)))) (q (q (q (w 0x239c3f5ca730971 0x23a40fc88c3205e 0x150c06d88dd0e1e 0x1a8c43d899d12f6) (w 0x293436786aa905f 0x279443d899d12f6 0x12143f486a3110a 0x34fa355c82f032e)) (q (w 0x42343f68731200e 0x414658836b033a 0x240a3f4c4530912 0x20be2a180db0e1e) (w 0x208a42ccd4119b1 0x239e0de8fff164a 0x36c34e81f90e45 0x4092474c82f0a86))) (q (q (w 0x19c5c148f780ce 0x281e1dd89b092eb 0x3ec65c4a518c1a 0x15340cd8d1895a7) (w 0x3d42592ccd90a9e 0x21ec59dc99d12f6 0x2b4a5afc88513ca 0x281a569c5150d0e)) (q (w 0x2b4c25c89511eea 0x2d7c0c5819b117a 0x281e46a887b151a 0x6f457c83eb1a5d) (w 0x2b4c25c88fd12a2 0x3dac0c5819b117a 0x22144f2887d12da 0x23a446a86ab0d4e)))))))) (q (q (q (q (q (q (q (w 0x3e7c58b4ad3905e 0x15bc697859f0fca 0x12e447e8951037a 0x3d6c56482671a3e) (w 0x2c9422986c31962 0x1b3c46a8a0715a6 0x21f44438789149a 0x23a444289e512f6)) (q (w 0x1a9c43d899d0d56 0x316c37748fd905e 0x29cc25c88d30c16 0x2674343851506ae) (w 0x34469b4a0790f6 0x1bbc47d87b5164e 0x12e428a83570c56 0x221c39e8687149a))) (q (q (w 0x21ec4ce887d12da 0x15343e78a730d4e 0x29343678cd90f16 0x23f4503888513ca) (w 0x18ae35586a711d2 0xa44362872f1031 0x18dc37f84f5050a 0x18ac21786110a9a)) (q (w 0x22144f28a4d0d9e 0x26743558883105a 0x18ae47e86a710f6 0x14541ab8db50f69) (w 0x21f434384b9131a 0x12247ad88870e7a 0x1b0c5d8897b08a6 0x29cc353887b133a)))) (q (q (q (w 0x1a9c47488fd140e 0x38ca3dac6ab105e 0x2b242448043020a 0xfa40df85810caa) (w 0x17842a6863310b2 0x1ed431583d10866 0x293436788fd140e 0x22144f2887d12da)) (q (w 0x1aac4748883105a 0x1c8c353887b12f6 0x20bc2a180db0d3a 0x12e4817894887a3) (w 0xf444a588d114e6 0x1a9c43d899d12f6 0xf46292882f11d2 0x325a315cb5f0d45))) (q (q (w 0x145434380fb06ba 0x153c84c8cd88d57 0xf4452686cf16be 0x279443d899d0a4a) (w 0xf443538197110a 0x18ae292862a8f6b 0x42c0ce87e90a41 0x1f3e29284530912)) (q (w 0x1ed40cb89c11ed5 0x12e21e8c3d10a4a 0x182432347b59a3e 0x15cc12586452102) (w 0x3dea125c5f30b82 0x99c30d46458a62 0x19444b587e98dfe 0x12240218fb090b3))))) (q (q (q (q (w 0x21c3fb48e9890e 0xd5c07788af02da 0x247247dc8b1123a 0x10dc5d888fb0f6a) (w 0x12241b18101123e 0x3dec22986c31962 0x154c26f8b5f0e46 0x1a7452686cf0a9e)) (q (w 0x279443d899d12f6 0x36c41786a7110a 0x3daa3dac5250a86 0x22144f287b50a4a) (w 0x1c3c48f47b58d4e 0x20be2a180db1206 0x18f217fc99d05fd 0x5b478780871556))) (q (q (w 0x366c45848fb81de 0x14541ab891d11f6 0x22144f2887b05fe 0x1ed4417818b0d4e) (w 0x3b4c06d48fb8a4a 0x20bc31488fb0a86 0x36c3878878905f 0x5cc4fc48798a86)) (q (w 0x12e4469860b13d2 0x20bc43c81911a3e 0x1a9c43d897b133a 0x231a43cc5250f6a) (w 0x1ed441788790322 0x82c16e87e48f6b 0x24741bd859f0b36 0x121c478824b0a42)))) (q (q (q (w 0x130c6588f5b2146 0x237c3158f7b08a6 0x154c7b584df085a 0x1a1c52686cf0a9e) (w 0x221c3c4887d07a2 0x279443d899d12f6 0xde439186a7110a 0x150c06d869d0f6a)) (q (w 0x36c34e89dd0a4a 0x92e3da83790a86 0xb763da8ab11185 0x29343678b5f19b1) (w 0x1a9c44289e51ed6 0x3394338895e8987 0x1f3c290c8f106ba 0x1a7424284bb1192))) (q (q (w 0x154c44387610a86 0x153c261899d0be6 0x21ec4bd888513ca 0x1a7416e87230d4e) (w 0xde41e8854301b6 0x1a744ee87b50496 0x1ed41bc854301b6 0x36e3da81970a4a)) (q (w 0x36a125c44b1c35 0x182c7ad42dd9c2a 0x7e616e81f887a3 0x336216ec3710e09) (w 0x2674481836d1962 0x3dac2a78b5f10f6 0x130e353888513ca 0x2b746588cf91ef1)))))) (q (q (q (q (q (w 0x130a315cceb06da 0x130e0fc8a4d0d9e 0x7e426181971205 0x130e555814883f3) (w 0x1ed6458807b1d85 0x336422984890202 0x247c217843701de 0x240c3878e488f9f)) (q (w 0x1222417c5cf0be6 0x50c0808aab0496 0x8640e58bba8497 0x38c00681f3148e) (w 0x6b415d824b01e6 0x240c7a388b100f6 0x92e2168687105e 0x1f2c3148b5f0c55))) (q (q (w 0x154c43d899d110e 0x1f3c44289e51ed6 0x153c7b584df0496 0x36c52686cf0aa6) (w 0x22144f2887b12f6 0x2aaa0fcc1f90d4e 0x1ed40b688b1010a 0x14540ca80ef06ae)) (q (w 0x7e40cb818b1206 0x1cca06dc52501b6 0x23220fcc0d10196 0xbfc62740db81b6) (w 0x21ec4bd86448497 0x153c7b58b5f0d4a 0x1a9444289e50aa6 0x18ae06d8a4d0d9e)))) (q (q (q (w 0xad65c181c30569 0x3092315c5250c55 0x19161a88e9f0e1e 0x36e06d81910c55) (w 0xdce88683732215 0x18ae4858d8d11dd 0x1c3446f8d8d1235 0x1f3e3868b7c8f6b)) (q (w 0x2372417c0db1231 0x18aa43cc70d1c26 0x21e43868e130e1a 0x26b2315c82f0d4e) (w 0x18ac48185f30e1a 0x18ae41787cf105e 0x1a9c44387cb2025 0x1ed63da86a690f3))) (q (q (w 0x23c246ec3671945 0x2e5a3dac82f0f6a 0x21ec4ce87b51042 0x18ac41785070d4e) (w 0x18ae417870d16fa 0x20023daca550e55 0x20b431983df0bba 0x15ac441842d1ca2)) (q (w 0x6c476384af0d42 0x1a1c48f88c90c16 0x40bc48f48018a0e 0x1a9c43d897b133a) (w 0x18ac48e89031002 0x20064178c39105e 0x168c7ad90170ef9 0x26742f185e117be))))) (q (q (q (q (w 0x1a8443d86ef151a 0x247c48d856f0c16 0x1df6400862b11be 0x10e41c580a10421) (w 0x33343fa823f047a 0x395c1f38de90f22 0x26744168f5b17c6 0x220c3e5878912f6)) (q (w 0xa64353888710f6 0x15dc46f891f0c16 0x18ac06d86cf0efa 0x2e62050c91d1002) (w 0x3efc487462b8e22 0x144628889028efb 0x1a1c74584850ae1 0x36c7c386450a0e))) (q (q (w 0x20bc0508511118e 0x121431589028a23 0x1446464882f0a22 0x28448485151d89) (w 0x19142b8462b81b6 0x14447458121090a 0x18ac28386870142 0x15c648180db1f0e)) (q (w 0x18ae05087f1105d 0x144628885710efa 0x1c3428386870f69 0x221c3e58a890316) (w 0x1a7c288887b133a 0x247a2b8c82f1192 0x1a7c43d899d1dc2 0x2ac428885710efb)))) (q (q (q (w 0xef424645118a22 0x115479745718216 0x42c1de8ba68f6b 0x141c1938b968feb) (w 0xbfa400cf87064f 0x1a7c43d891f0a6e 0x36c05085111002 0x208629b824a9003)) (q (w 0xc9a400c801105d 0x1df440043278e1a 0x284288882f064e 0x31cc705800c864f) (w 0x28425784fd034a 0xc9c06d894111a6 0x18ac558890c8143 0x41e2050c0a1064e))) (q (q (w 0x1e4c05043278536 0xdac1c140db81b6 0x1bdc64e82f689fb 0x36c3e7882e8a23) (w 0x2df42af86aa8c57 0x1bda355c82f01b6 0x19e41ae851107f2 0x1a1c70e8d930ce2)) (q (w 0x18ac35580db0a0e 0x144606d80fb105e 0x2840fa864b216d 0xbda288c51101b6) (w 0x165a315c6f70b1e 0xf24354464b8762 0x17f42ff800d07be 0x199c36380e901fa))))))) (q (q (q (q (q (q (w 0xd4451e877b0dea 0x15cc06d89030e22 0x20bc28380a10a22 0x19e41ae862a8143) (w 0x3d47078d930ce2 0xf262838687095e 0x4222315c1d90c95 0x144405080db0792)) (q (w 0x1c3c48840a1905e 0x2cfc49040db8e0e 0x144605089208793 0x1a1c768464b9d0a) (w 0x192c2eb85d50e0e 0x105c09f85d48baf 0x248448c89030d2a 0x2841e485d7090a))) (q (q (w 0xf268468f80827f 0x95c06580d10e62 0x1a1c28a8e8f1696 0x95c1e4464b833a) (w 0x32c39885151d1e 0x29e21e4c9190d0e 0xa041468731211a 0x19c1e484dd0fb6)) (q (w 0x23240ce81bd0c96 0x25c21e4c9190a4a 0xf240858063077a 0x2464464819d0a4a) (w 0x3442f188dc8793 0x202453b86e10196 0xa64292860b09b2 0x6f41e484d9923e)))) (q (q (q (w 0x67448d88df123a 0x4fc48c85d71192 0xf2438384d88793 0x237c46481bd033a) (w 0x248448e89191236 0x23c42eb813f0142 0x2847068920827f 0x1bb423e413f827e)) (q (w 0x12c43c7866b1426 0x4fa1e4c68701ea 0xc94520413f94e6 0x1c1c09f85c70d22) (w 0x3bc44044d98a22 0x13765be84b90962 0x13722ebc3631d35 0x192e09f851109b2))) (q (q (w 0x229c354ca8f1eb1 0x38b466f46ab9082 0xbbc7188679184e 0x39f23bdc0f50962) (w 0x26f423d86791b76 0x3d43bd835b0dda 0x614376c4b10d0e 0x192c09f86910b66)) (q (w 0x61609f87eb0a22 0xf223bdc7eb027d 0x8c00643c98dda 0x1aaa376c14d1b7a) (w 0x1bb40c5836d12de 0x14540778c7308f6 0x246c0de84b10b32 0x237c478891f0a4a))))) (q (q (q (q (w 0x192c0c2877b0792 0x616288813f09b2 0x1d4c0808da3115d 0x116c6d2800d1cfe) (w 0x31cc23d86790896 0x243c28a80ef0dc6 0x4fc34884b10a4a 0x1fac0c285110e16)) (q (w 0x4fc28884dd027e 0x171c19284b88793 0xc96348870716fa 0x24241128c8d0971) (w 0x61419283c91356 0x383409f85110d22 0x3baa0c2c0a11242 0x89634d84ab1486))) (q (q (w 0x3102192ce750601 0x146c38243c981fa 0x1366180849906c6 0x391a26ecc450c91) (w 0xccc288c8990f96 0x198c24a46499afa 0x1aae3418a308c97 0x11d2376c9bb13e1)) (q (w 0x35409744758e0e 0x1dee7398e088ea7 0x1df66bc84071795 0x18742498bcd0799) (w 0x1f3e2dc85bb060e 0xf6c1ee87f90891 0x200671c83ce8fd7 0x38e41e78cc10461)))) (q (q (q (w 0x19742fd863b092a 0x56474c86f30dea 0xf7422f8a9502aa 0x13ec36385610aca) (w 0x18ee526891682b3 0x6a4224415982b2 0x15841ed83dd02b2 0x24520acc4fb0aca)) (q (w 0x28448347eb8fd6 0x6a43f5482f920a 0x56427d85650ac2 0xf5c0818cd682b3) (w 0x220604d80a88fd7 0x23343798879105d 0x28434384a11c52 0x56427d86c7122a))) (q (q (w 0x17ec1aa86f490f3 0x17ec5dd839c91bb 0x1c440439d9052 0x32ac07f801f06ea) (w 0x3bb44568603010e 0x1bcc342839d0892 0x54c1ab903f02aa 0x1b1c51f83db07ba)) (q (w 0x56425084a9152a 0x14ec27d87110ace 0x293447a401f8356 0x19747ee40ff91e6) (w 0x24ec0028a2482a7 0x1e4c125892a800b 0x2eea0aaca4d0142 0xd5c556839b0492)))))) (q (q (q (q (q (w 0x3547aa88e28493 0x293449a88cd068a 0x1451f80ff0bba 0x1bcc3428249013e) (w 0x1b1c71484fb06ae 0x1c4400f903f0356 0x23840648f52873b 0x135c1a281670d46)) (q (w 0x9241ce88791252 0x177407f8685000a 0x40fc0d58e290de6 0x28fc00f809f06ae) (w 0x1638886c709f6 0x6f469785dd207d 0x12e407f892b003f 0x2842428711147e))) (q (q (w 0x3fe1a28c90813f 0x23cc5cf80a111fd 0x1a5443586b08493 0x1c441a28a25125e) (w 0xe74287809e873b 0x12e409f88e11252 0x27e388834501fe 0x1c4404f8685181d)) (q (w 0x199c6028c74813f 0x248227dc7110ce6 0x1c4405084fb0b12 0xe7204fc09f2116) (w 0x2384494892b003e 0x3fc12484b9068a 0x4fc2a18711013e 0xd1404f80ff0972)))) (q (q (q (w 0x304200fc1ab0e22 0xb0c5a683030cce 0x7545dd83992226 0x34f416783510e22) (w 0x1b3c3cf8e4b0366 0x3434496409f8e22 0x6f407fc787064e 0x232c45988e11252)) (q (w 0x6cc3438a25144e 0x6cc07f88b2827f 0x23cc516892f037a 0x249446588e11252) (w 0x4fc04f801f0e22 0x42aa04fc13f134e 0x3fe20083df0a7a 0x2da4692853d18f5))) (q (q (w 0x1448b84590942 0x7c04f89150e22 0x29c463a401f8fe2 0x1f4110409f871a) (w 0x18ec00f413f9f26 0x9265ec8f22803f 0x2484388867d1459 0x2d34181438d803e)) (q (w 0x28047e988f0873b 0xe3438888df1236 0xe363f8850f20fe 0x3240b680ff1e39) (w 0xd5c81f81ab071a 0x7c00287110a1e 0x17f400283de81ff 0x94048438da07e))))) (q (q (q (q (w 0x127c6bf816902ce 0x14f42b3843f0832 0x17fc33886c9071a 0x40fc0d586f30bfa) (w 0x1a6c002871106ae 0x16fa00fc685003e 0x237a012c57315ee 0x7c07f41699e36)) (q (w 0x3fe1b88c2a803f 0x150200fc50f003d 0x142c63a8c570232 0x159477e856b0892) (w 0x39e40d880050e22 0x276a002c01f0366 0x14dc0aa438d949a 0x150c4978925125a))) (q (q (w 0xd441c6801f1b22 0x12a414983750736 0x39e41a281b3000a 0x7c0d887110a86) (w 0x554257800482ab 0x26ba002c50f003e 0x14ec0ac401f8cba 0x56632e864a82ab)) (q (w 0x1c120d9c667197d 0x4ba149c5290c22 0x2282008c1330022 0x182c6c4889f1fe6) (w 0xe362ef856f2056 0x264227dc69f1369 0x19c4670450b866e 0xec2d245418cce)))) (q (q (q (w 0x159e6a281330072 0xa1e14382891a31 0x192e34780fb1489 0x118416b811b018d) (w 0x19b433c84948e23 0x1e4e05c89068f0f 0x215c2f847f1905e 0x10cc65e45f18f2a)) (q (w 0xca40be82f2905f 0x170c2ca417d85b6 0x1fdc13d8f7090af 0x294a435c22b03ee) (w 0x1c54594487982f6 0x20a2456c1a31103 0xccc1c148e185aa 0x23ce14c900091df))) (q (q (w 0x23d60d583430735 0x37ca47dc7151461 0x39a247ec1ab069e 0x177c32448ff8b96) (w 0x3ccc396495f8d7a 0x1cb63ad81f5043e 0x25be52680a1124d 0x438a303c6070c8d)) (q (w 0x8e410546478b9a 0x221c3c481b91bf6 0x20fa0dcc87d12da 0x142423c483f8be6) (w 0x21f44be8ab892e3 0x38b41db498d8d3e 0x165e2fe85969323 0x33c4d3c45108dd))))))))) (q (q (q (q (q (q (q (q (w 0x1ef63de833c9357 0x1f024d7c32917e9 0x344c14f49bd9f72 0x168c6bb85a093bb) (w 0x281e2718c5293f3 0xce6353833910f9 0x21f44ef897d16b5 0x2f02512c4e90d46)) (q (w 0x203c78f4a278c9e 0x203e0e18a5d12da 0x28f60ce82991975 0x18d251fc50908f5) (w 0x177c30586bd070e 0x31ec0ad8efc870f 0x37d46ba88aa9483 0x2224104856b02b6))) (q (q (w 0x25f46454a438a0e 0x291e14c8fca948b 0x4c2325c5090c95 0x12845214a538072) (w 0x1a4c25384949487 0x29e64dd89e894ab 0x2a2606680d30e61 0x16ec2db82770c4d)) (q (w 0x2a3e2518d8a84ef 0x2a561cd8a5b0741 0x20124b8c68112e1 0x201623789f5144e) (w 0x289e34784df15e9 0x25c2556c4b31461 0x12bc51f4971895a 0x2b4e29d8e38947f)))) (q (q (q (w 0x283256ec1931419 0x136c1ef4af5831e 0x2bde2b983c50cf6 0x33dc2ca85c11ca5) (w 0x15cc1d881d90c56 0x1cd422e8322964b 0x2cfe3478dca964f 0x2d2e80e861113e1)) (q (w 0x325a6c0f51b9d 0x41346b94b5b80de 0x3543104b5f8ade 0x2dd64e28cc68c43) (w 0x29744be8ba51ffd 0x29744be907c96fb 0xa5c0c9838a9703 0x12b424188889727))) (q (q (w 0x19cc37282f28907 0x264475e46e58d12 0x842444c4b10d02 0x13ac2aa4991973a) (w 0x11fe796847e9733 0x2a25acc02f16b1 0x191a20fc0b1083e 0x16425cec6950e2a)) (q (w 0xaac1a14b9f8bea 0x23be14c88ee8557 0xb945d2c65317d1 0x210441e873d112a) (w 0x2a3a5d3c5df1bf6 0x1f4c1d44bc188b2 0xbc0158a8e9797 0x109c24b4a8f88b2))))) (q (q (q (q (w 0x15bc7944bd98846 0x141628290ee97d3 0x2fd611f8239103d 0x58a602c57310e5) (w 0x55a607c0bd0182 0x101c21d44d389a6 0x5b2608c5550a9e 0x1ae20b2c1650636)) (q (w 0x2fa218dc7130b9a 0x14ec7324be9837a 0x10f43898560984b 0x19fc2b98856984f) (w 0x1e3e255878e90af 0x28fa280c50108f9 0x12c40a34a3f81de 0x8dc11a82ea9873))) (q (q (w 0x11f40118bae98a7 0x142451f8dbd029a 0x12cc0778baf834a 0x25ec4ce8c1898af) (w 0x316e0c98e2e9833 0x356a63dc1130935 0x30c45504c918a4a 0x420c36c4387870e)) (q (w 0xe841cf832906c6 0x1af42ef838704fe 0x30c6740800c870f 0x23e1ed850d011d) (w 0x43b264bc36d1431 0xa5c56e4c9d8c22 0x45c089800c95bb 0x32f606f8a869973)))) (q (q (q (w 0x1e446b286c31761 0x3dc23c8c7dd0fbe 0x32fe249886b17a6 0x29aa188c1a70621) (w 0x2da45214ccb887a 0x34c65d4a438e12 0x6a42b541bf837e 0x3d2c24e8564999b)) (q (w 0x14ec665449d97ce 0x41d22b2c5650ad6 0x2f9c24e85650a76 0x6ac1c3449d8356) (w 0x355427786d6870f 0x2f9c28284f889df 0x127227cc4a10aca 0x37ea24ec7190942))) (q (q (w 0x14162f18be3046a 0x15422b2c3cb1bf1 0x3141914719832a 0x2386470839897cf) (w 0x27e25ffc71517fd 0x2a344ce8ccb8f22 0x337e2268b0099af 0x304a670c67f1bc9)) (q (w 0x1b32155cbe10556 0xc8e191867b09b6 0xab61568c752225 0xeda063c2d9018d) (w 0x116424a42d98d16 0x28aa24ac6930946 0x125428c495d92ba 0xfce1f983dd0832)))))) (q (q (q (q (q (w 0x182c546899d2069 0x11ec16c847c98eb 0x33f62968ff699ef 0x127a156c70f0559) (w 0x1fda689c67905fa 0x150c6ac4d259b9a 0x34fe0308d349a5f 0x1c0a6a4c33b16ed)) (q (w 0x2d43d247e98fd2 0xf2c70840b5898e 0xb5c08d8306898f 0x13a466f47a58d36) (w 0x31de0798c7699bf 0x40ea6adc023147d 0x13240a74d6181e6 0x287650e86328993))) (q (q (w 0xeda4d8cff51361 0x3e44cb4d739ab2 0x38ec5668e22932f 0x8ee11d8586959b) (w 0xe622c3c69b1c71 0x8dc1c4409f813e 0x35fe0838d349af7 0x351a6c5c34302cd)) (q (w 0x359a6c6c68b0762 0x11642518e09159a 0x25b44be80dc959b 0x364e13d862681bb) (w 0x69400480eb011d 0xa41fd83b4811f 0x23c407688c887f7 0x2b7c5d98bde9b47)))) (q (q (q (w 0xf043e687f29767 0x114202829d0872 0x168c4d88df11b12 0x1af42b7860b1fea) (w 0x10143be44398bbe 0x1f362928b3a8efb 0x9be18c824504dd 0x7d42e58ebf15e1)) (q (w 0x367c24d49b1839a 0x18247d34b3b9c42 0x367e14c8e57041e 0x181a0b4c1690261) (w 0x7c45b083d90832 0x375433b8d6d0552 0x7c634885d316c6 0x2a0c2cf8ba309f5))) (q (q (w 0xc3c166460795aa 0x1b6c17180170166 0x13a41de846f0fce 0x13ec2d0844d12ce) (w 0x25f44ef85250d7a 0x211c56a8a83113e 0xb3200bc8a10c0e 0xe9c059830f05be)) (q (w 0x161423787e70db6 0x11344b384e9077a 0x181c27d85a1002e 0x25b44ef85250d7a) (w 0x2b54541889f12fa 0x5e2b788a1108e 0x2cc16f83a701b1 0x11bc3f3846d0db6))))) (q (q (q (q (w 0x11344b384e9077a 0x25f44ef84fb0b4a 0x211c56a8a83113e 0x1af400b856f1142) (w 0x41c5a240178a4a 0xf4c27840d98206 0x9ec18542cd89ee 0x1a640fb8bd705bf)) (q (w 0xb3c18c82f2861f 0xf4c0618c4c87a7 0xf32061c68d017e 0x2f462643d38236) (w 0x19ec18e832114b2 0xb3c2b986990186 0x39417b40c38d1a 0x8c40ea859304a2))) (q (q (w 0x1a34167857303ee 0x2f418344f18186 0x13de34c84f1059e 0x7542c9825105ed) (w 0x31f449944fb8d1a 0x8c41e9830e8c0f 0x16e421184f709f6 0x2c06184f110e6)) (q (w 0x30e16785730d32 0x1a340ec8ed71881 0x13c6558891287a7 0x15cc0ea8ed709f5) (w 0x21ca27bc68d059e 0x15cc34c81fb179a 0xf4c061800d059e 0x37421e9c2cf0ae6)))) (q (q (q (w 0x2e7c1ef44fb8d1a 0xc8433d845b1eca 0x16d41e680590616 0x13ec118868d059e) (w 0x1a641e985731982 0x76400644fb8c3a 0x323f3c1fb0b6b 0x7ec3f38a8395d2)) (q (w 0x30c27d85bb0fcf 0x13ee34c83d30ae6 0x2a0e00681d91505 0x30c2b987e70b71) (w 0x2f4a3f3c69907a6 0x7ec4398059061e 0x30c16785731506 0x1f9c27d87e707a6))) (q (q (w 0x15cc0618a82861f 0x1a641e5877487a7 0xd2430e860489f7 0xebc17b859307be) (w 0x15cc006802d0546 0x16d42ca461d8d1a 0x13dc1188ac70c3a 0x1a642dd85b703ee)) (q (w 0xf4c061868d059e 0x16d62b9830f09f6 0x7dc20a86e90c09 0x2b1c22f82310cf6) (w 0x3b5c1d782f707be 0x340ec85950b26 0x1a34167869909ee 0x15cc27d83d30186))))))) (q (q (q (q (q (q (w 0x30e18785b5078a 0xc3e06185c1123d 0x165a1e9c45f1645 0x1a340ec83df075e) (w 0x13de3d2800c882b 0xb3c3d28df721cd 0x165e06185b10d32 0xc1a2dacafd05ed)) (q (w 0xb3c34c8bcd023e 0x2b3c86c90e68c3b 0x29bc36646e9859e 0x3f3a190c3210eeb) (w 0x360433d8321017a 0x2f3418383cd07ba 0x1a3416785731d36 0x165c34c80c30b62))) (q (q (w 0x165e05c89168643 0x3a6a3f3c5c31241 0xb3c30e8a391876 0xa6461e88ec8c3b) (w 0x21ec3e5899d0706 0x248405086a7110e 0x5dc7e0487386c6 0x1f2c4bd83830716)) (q (w 0x2484353888710f6 0x16c42d685c30ae6 0x9f413f82cf0186 0xc2c02c83cd084a) (w 0x17142e182cf10e6 0x16c434c83210b5a 0x2de4194830f0186 0x163480c84ba82ef)))) (q (q (q (w 0x28ec22582f708fe 0xb3c08080590916 0x25ec34683b90b86 0x5dc37486a710f6) (w 0x1a6406185b10642 0x1a642d882cf060e 0x1f9c06141778186 0x240c48b817704fb)) (q (w 0x16c4374868d0c3a 0x5de19086990186 0x18ac26883fd07bd 0x1202245c68d1b1a) (w 0x1cd457b83ad0a26 0x19ec245800d0236 0xf2c1e284591476 0x15cc34c832102ee))) (q (q (w 0x1dd20bbc68d059e 0x46c39a8b2709b6 0x15cc16784590cf6 0x394a190c68d0d32) (w 0x18ac17b86e707fa 0xf2e3468d8d03b2 0x16fc73784271b25 0x1a6408e81fb093e)) (q (w 0xf2e07e83ca87fb 0xf2c00680e90641 0x1a6422c867b07fa 0x170434682cf0ae6) (w 0xb7a190c1770186 0x1a64118802503ee 0x9216fc177059e 0xd045868025988a))))) (q (q (q (q (w 0xb3c34c8a59091e 0x8c21e5c1770d1a 0x123c18e83fd804a 0x3a40bb82cf1472) (w 0x15cc34c868d111e 0x1b341ee86268917 0x248c63e891689a3 0x16b6622823089b7)) (q (w 0x5dc167869907f9 0x1a340da90ca87fb 0x1a9473b88d88b63 0x248a30ec8cd0142) (w 0x18c050884f066a 0xe24108820b122e 0x1b360c78299198e 0x247c3668ab111c5))) (q (q (w 0x1a9c44387cb0f12 0xb3c2cc85b10c3a 0xc8406185c10b8a 0x30c3f3890307fa) (w 0x187611786268b63 0x180634681d50c01 0x170434c81fb195d 0x8bc1ec81770186)) (q (w 0x15cc1d6860107fa 0x1b9e14c86348d9b 0x1b340068acf0b61 0xeb4300848b0796) (w 0x18742d645b18ae6 0x3f400681fb0b7e 0x170416786990b62 0xf6424581770186)))) (q (q (q (w 0x16b62b983ad0c02 0x1a345dd8b0d100d 0x1fc46ff89128b63 0x18761b186091222) (w 0x23044a381a91f99 0x1c7449e81991f1a 0x21ec4ce8dff12b2 0x28448b41998d4e)) (q (w 0x3f344a241998332 0x1f2c1c48fe50316 0x256c35e8701114e 0x255c14c8a730e3a) (w 0x109c20e819911d6 0x9ec2d8861d1b26 0x18242e085c506c6 0x15cc34c81fb0b7e))) (q (q (w 0x30c2e1832102ee 0x1a640fd82cf0606 0x21ec35e82168333 0x233405086a511b2) (w 0x30c2e1819911ae 0x7ec2df86090642 0x66634c857302ee 0x66410bc115186d)) (q (w 0xd241fe4199859e 0x18ac59282f70bfe 0x66400680fd03b2 0x1a3416785730b5a) (w 0x31142d841998916 0x7ec2df82cf0faa 0xc860bb85730d32 0x1a646268c470b61)))))) (q (q (q (q (q (w 0x2c341a6802487fb 0x2f40068ac30682 0x1a641e5832107fa 0x960bb868d059e) (w 0x41ea190c11d186d 0xc8c38843418c12 0x85c006432388c2 0xc2a1e5c2cf159e)) (q (w 0x1741fec5bf1b26 0x82c006805f03c6 0x1a640da81d90422 0x30c2e082cf0ae6) (w 0xd6416f405d82ee 0xb3c02e82f7068e 0xca4663405d8d1a 0x340ec818f05ee))) (q (q (w 0x1f2c3c4805d023a 0xf2c46486a7110e 0x245c14c868d059e 0x1a6448b83230172) (w 0xc3c34682cf0ae6 0x30c2e288df0172 0xc2a02ec199122a 0x340fd85bf0682)) (q (w 0x1a6449180e501ee 0x3841e5430f859e 0x5dc2b9830e8647 0x63c589430f80ba) (w 0x47457e43418202 0x32405c8341119a 0x174191830f122a 0x94481405d8332)))) (q (q (q (w 0xc8c630405d80ba 0x170c02e8920861f 0xd742da405d8186 0x474191c00d03b2) (w 0xd0602e868d059e 0xd041a3c63b1229 0xd1a1a0c05d0332 0x1740cc83410236)) (q (w 0x1a3434c830e8683 0x1802187c341004a 0xb7c1ef835b07ee 0x12f436485570a7a) (w 0x11845e2867b093e 0xd04187834707a6 0x30c2e181770332 0x15cc167868d00ba))) (q (q (w 0x7ec1fe42df8d32 0xd1c1e98415001a 0x17040bb81990682 0xb3c346805d0186) (w 0xd6616f86990ae6 0x207449686e71209 0x1bda1e5c7010d86 0x237a1e9c6f10ab6)) (q (w 0x162c17b80c90796 0xd741b183d30bba 0xb3c30485af0616 0x19c42a184030d9e) (w 0x277c34c849f0896 0x20b443d899d10fa 0x14f424b86a71106 0x1741a0834706b2))))) (q (q (q (q (w 0x1a342e08199004a 0x9f406185c502ee 0x16fc0fd8322804b 0x1740bb802504fb) (w 0x1a642b982cf0d1a 0x2f6413e402585be 0xd1c1ac8025097a 0x5dc0cc8341061e)) (q (w 0x1a3402e80c30b86 0xb7c34c8573059e 0x24bc526893a804b 0x113c27284ca80bb) (w 0x5de16a8a5a8187 0x1b7c12d83e71455 0x11a467a838b070a 0x9f61868efe8333))) (q (q (w 0x17cc8318f25107d 0x3e741f689c685bf 0x12fc35e887f0db2 0x221c3e586bd0db6) (w 0x21ec4ce887d12fa 0x37fc60a84130d42 0x7645b282f28617 0x1b62187c2ef0d1a)) (q (w 0xc8e19a83830472 0xd064b2826713e1 0x3b421acc67d13fd 0x1a546d743cb8d02) (w 0xff6349878e87a7 0x266a20ac37514e1 0x1c242c4441d8342 0x89608c8224889f)))) (q (q (q (w 0x2b4a234c68118ad 0x1c24241445f88be 0x122e2308c7a8907 0x3a2a25ec3750b61) (w 0x13fc5c744cb8e1e 0x162608a8ecc89ff 0x28121f9c41b07e5 0x3d4444441b8456)) (q (w 0x16b606587da8b17 0x3fa20b4c12102d1 0x1a643e745af9c42 0x6fe03381be8b63) (w 0x3de22daca5d11cd 0x2eec84d4287850e 0x180601288f08b83 0x1e2c40c86bd09dd))) (q (q (w 0x248482a891889df 0x174c38a83b28c3b 0x1afc25f86da8767 0x31f453a8e46897f) (w 0x48c56a84888c57 0x182c5d889cb1142 0x2eec181463b8a4a 0x1b363c989048ce3)) (q (w 0x2f5450f46df9222 0x1b9e60a89f10a9a 0x342a374c0f105dd 0x3ff462583b903c6) (w 0xff42e8891b1fea 0x1c5c4818095122e 0x247430587091246 0x23c434184b31caa)))))))) (q (q (q (q (q (q (q (w 0x25648a8713123e 0x12cc04a80f5175d 0x3204ac8f10d06 0xff66de814d0042) (w 0x28dc6d181a505de 0x12cc34181210652 0x1f2c5ed46f191e2 0x2ff45ab86d91132)) (q (w 0x400c48e47118d7a 0x237c14c86f10e22 0x240c491891f012a 0x12cc38b87090e26) (w 0x25647884b30d56 0x393a378c70d1be9 0x173471e40e781ce 0x2934050892a8e23))) (q (q (w 0x10fc29e85628e3b 0x158e1b689d2887f 0x298239ac1931135 0x101c4f847758652) (w 0x3da42ca44078812 0x102634581d10762 0x19dc16a906b0461 0x10dc0ca8a288f1f)) (q (w 0x1e1477b8b8a8f27 0x4ac3ac875d14ba 0x1f3e59d8a8a8257 0x38f23eac80102b1) (w 0xa6471b47db8ba6 0x1fc608f8c608fcf 0x2992400c3cd04ed 0x7d42d84807a19e)))) (q (q (q (w 0x108c65f8fae8b63 0x26247758875221a 0x7d4332867705aa 0xe9c5ca8b829033) (w 0x14646c5481d80ce 0x20fe1ec83dd0c46 0x2f72427c1bb0e65 0x256a439cc770cf2)) (q (w 0x38487348898d4e 0x3b3a471c2cf01e2 0xb3c55348e78cc6 0x31845de8dc291d7) (w 0xdce0fa837291db 0x23de09788f70269 0xa3419a85eb0e75 0x266e6598b988e77))) (q (q (w 0x408c291851d07ae 0x274e3a083aa938f 0x2ae24ffc0ef0299 0x25f44b685eb1faa) (w 0x287e2928340940b 0x1b02514c29915e9 0x1b0619683671ec6 0x2f423c5c78b1925)) (q (w 0x281c6594a37833a 0x6346774a398bbe 0x29be2e88efa9477 0x1c4c538c6811e4d) (w 0x108e21186429507 0x1f52321c67f0e21 0x14b457d47118cc6 0x1af43eac36d032e))))) (q (q (q (q (w 0x20e08780829517 0x1e62553c3ff02c5 0x340c84a4ac789d6 0x1f32569c335051a) (w 0x2ba63e087c913ca 0x11b6274844d08d9 0x2bde3488ee71ce1 0x2ae23eac4e90fa9)) (q (w 0x9f436d4b2397ea 0x1232592c6bd163e 0x14dc7a14b278212 0x19943c74b618212) (w 0xf1429e8eb28f1f 0x2e0e3428dc696cb 0x2e3e2928bef1e0d 0x15525cac0eb1e31))) (q (q (w 0x4444b41998332 0x15341f386d68aab 0x1ed42aa4b9989d6 0x149c0c886f90212) (w 0x1be62748b548aab 0x6e00a801b0e99 0x2d56229906d15a1 0x18cc31b823913b9)) (q (w 0x156212805493bb 0x2e7e16980e11c61 0x1a241568a111051 0x329a156c2bd06a2) (w 0x8dc8234bcd9446 0x32c46758f6b0aa6 0x27943958cfd19f2 0x21ec44287cb133a)))) (q (q (q (w 0xdb40cb8a0b110e 0x2f5e58688f097a3 0x2f663438ef91c51 0x2025b5c3e916d5) (w 0x643c54bdb890a 0x1e2e05c89288033 0x19ac6304bef8142 0xedc2404bf58cc6)) (q (w 0x67440f4c3b8d02 0x28ac6158d14989b 0x315e4b287010826 0x2fb60fa8bed1d35) (w 0x2ec2263c4c70019 0x4e44394be597ca 0x39f209cc68f027a 0x41a44744873859e))) (q (q (w 0x22b448f48e98a4a 0x5e00b896498f7 0x370a649c34f11e1 0x20446f4ca7a12e) (w 0x121434983b30c8e 0x232438a8919096e 0xd4415683a08767 0x32be274846e855b)) (q (w 0x2aea681c3a315f1 0x3547854abb8d7a 0x32be32c8cae9b17 0x247a4e1c0d51385) (w 0x38a425b48819102 0x1ae43c186670d26 0x14b45fc4d8d8e2a 0xd0c1cc83631b4f)))))) (q (q (q (q (q (w 0x13a434990f90836 0xb6c48a84b701aa 0x246438a86b9057a 0x29c42e98d8d1246) (w 0x106e38a818b0356 0x25ec57785311139 0xeec1418a5d12da 0x2ce44c887590eae)) (q (w 0x22c478d81090af2 0x6f42b7818b034e 0x245c48e8b9d1236 0x12b45a38dd31232) (w 0x106c46f87150d02 0x277c6578f228507 0x191c3ac891b14ba 0x12dc45886931d96))) (q (q (w 0x3540d581a71232 0x237c38a8283122a 0x2ec65142838836 0x1e140958aef041a) (w 0x1d741478a5d13be 0x3b2c65d873f0eb2 0x3c6c06a84e9170e 0x362c19483111162)) (q (w 0x6ac48c891b037a 0x173447d8681122a 0xa0c5ff86b9123a 0x106c46f87150316) (w 0x2ea2095cc7b1102 0x3f4c79184df0cb2 0x3543a9875914ba 0x137c2f790f48507)))) (q (q (q (w 0x2d141d284cb10a6 0x207440383750466 0xb1c32c8305162a 0x2c6a147c0d5037a) (w 0x346c2f78b170466 0x20f45a28dfb10a6 0x1eb439f83a50f0a 0x41c1478b8b1e52)) (q (w 0x35414181010206 0x245a081c56f037a 0x2452147cb47030a 0x246c48e828f0206) (w 0x19f434a8b9d1836 0x106c46f812b1246 0x1c54440818b18f6 0x277c41386f88207))) (q (q (w 0x19644f7412b9332 0x3543a990c10eb2 0x99c02187aa851f 0x35c57d8337065e) (w 0x32447538da9019e 0x149409587250d7a 0x2322188c4e9089a 0x1aaa081cc7b0206)) (q (w 0x6ac25b441b8e2a 0x23c4242841b1a3e 0x106e63d88810206 0x28bc6328b470765) (w 0x1c54341869d122e 0x31ec08188f10836 0x3eb21d9c91f0207 0x2eb423d441b8356))))) (q (q (q (q (w 0x322bcc4df0daa 0x15547af45ef9b7a 0x154c7b584050076 0x2794008848d0f6a) (w 0x21ec442876112f6 0x1a8c6fe8d35110e 0x10161658fc68023 0x2d4237cc8e11b41)) (q (w 0x12c180472581aa 0x2e4495473f809a 0x343448f475d926e 0x1b9c0b780c28f57) (w 0x305479d854f1732 0x21ec4ce86bd0a5a 0x2c7c11f888513ca 0x13a434f887d12fa))) (q (q (w 0x3664491861d0187 0x247c1d989190346 0x30d448b416f8f56 0x58c269816c8c3b) (w 0x236116808d06a6 0x12345cc8b550911 0x245c2968a1f1dba 0x23431e81010232)) (q (w 0x25f44bd899d13ca 0x1a8c43e887b110a 0x1af43d589190b32 0x24540798d991246) (w 0x23c2046c91f02de 0x129430e46e79a3e 0x4440718147060a 0x2e3c48b461d85ae)))) (q (q (q (w 0x340a381fb094a 0x25ec4ce808d1556 0x248c30e869f10f6 0x5bc48a86991b32) (w 0x3bc48f87ab1232 0x2360d1816f122a 0x225a30ec6e71229 0x14b4246848908aa)) (q (w 0x2aac08c800f122e 0x6f468a481d8202 0x78c107820d046a 0x20740a1830100be) (w 0x237c43f84eb09c6 0x26344bd88870f12 0x21ec4ce86bd2012 0x248c48e861d0d42))) (q (q (w 0x5bc04681a31b32 0x83e3d58919123e 0xca4594838f01de 0x247c0b781a3122a) (w 0x101400d8ca290a7 0x246c2b78af9162e 0x19a434d8b5d122e 0x210c320863f0cba)) (q (w 0xcbc19b827f0572 0x237c16d820f072e 0x1af44b688870f12 0x21f44298c0701de) (w 0x248c48e861d0d42 0x247c04681a31b32 0x24643cd816f122a 0x1eac0d18d991246))))))) (w 0x1b923e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16980385985),(8,309521583406480147752845254678),(11,4401592400135800361345715628654616),(12,3320792278522472734741),(13,7121244945554804252784),(14,66498889919009148279898245),(15,1153060609405583580),(18,15504023733),(35,130868802688602808906743815),(41,13825794191),(42,15436669071),(43,972869339471618183),(45,9076770979996205637767),(46,1139547059529613432),(64,8412530502476195242009),(65,6491064345282606353390486520332313),(70,1040437627063312496),(71,123708816695429),(74,136904298405940),(79,633901771793504319193105047702),(80,139102516093015),(90,28715161434176124608938005),(92,8120885333),(93,12544200348019135275027),(97,563016480385048637),(98,117661972979867),(99,7748474768760792842387),(108,218254736023556),(109,1157564208629350464),(110,15385147566807593812028),(115,1098999269854716051),(127,210014909112367),(129,136905372475504),(134,140754468642868),(135,1441187618040913952),(146,9335092931777203462169),(147,10330568516987066195975),(149,4612122915425703165972),(156,7859128211055597133957),(159,70124191552762044587573382),(169,16443228326),(170,9445872500154771898583),(172,1103503968993730758),(178,623988277804270929959900577932),(180,10330933365181262250004),(183,869278848843120725),(187,105015374389413),(188,864759302471450648),(189,1121523314164293729),(190,9002826357369618464829),(191,8449599696438547349637),(194,1139536064345866327),(204,517287690242321588260938783469957032673312),(217,1130522268155822230),(220,13909308957866978517030),(223,30528513107957241534947333),(226,6247705145133200958469876819853316),(235,14906410399176231034912),(245,732949363068038787095003955209),(248,343046002966324820440256905876797497090145),(252,1842001386330562566),(259,1441220604597854240),(260,633901773527669425848832401617),(263,477902285339383621878239068220),(267,127005539639431),(274,1121523864994103449),(276,220455974060076),(285,13134568224770857869357),(288,1261054627055607827),(291,9445746381769931915410),(292,267425577478387965482737369108),(293,544997684231782487),(297,7674732831760427630725),(308,1540282755714834454),(309,130870278536229392593764366),(310,9445818463007429484711),(311,12819341489),(312,131957436039345),(314,136901815607460),(315,74357793388417197140459718),(316,92914571714625),(318,4021678473083544305710),(321,5192923286723219161424834957877270),(323,277325772619590373231521382449),(327,309514329408655926586499080214),(329,1720437186572705854),(337,108312969494662),(341,140750441676945),(342,9445872508949119803552),(343,188022595969046),(346,881497936505247464562423439365),(354,1080969476504428688),(358,1567320846489067604),(364,1103499020385951876),(366,210014103650351),(367,76473561187227784720392404),(374,1153058410180960425),(375,103366241058964),(380,9445872482560035258516),(381,9445854485756329459865),(383,1860048775423967319),(384,12752044182),(388,34155733495824480477544465),(389,37783396479482237142155324),(391,1031427680908771462),(392,4612122915425703338016),(393,136904298733737),(395,130870721258093759498174490),(397,1121528813736173784),(400,127008022872199),(401,114859759342613973703311405),(402,1035941177349095574),(403,10920981420936351916049),(412,68727597793372),(413,1585320401255964704),(415,4575067281746565644332),(416,210015110283311),(417,12953559214),(418,1153060605781156000),(419,16980295892),(421,76473819383094722090934476),(428,1139547611097522392),(432,1135012671898681519),(441,1044962120096358536),(446,140750441750681),(448,1153060608197492910),(451,77379554359432891622809701),(454,4612194981816908365865),(456,14906410425564845744160),(462,77380329122719726585659567),(473,16711688304),(483,8302007728900203028615),(484,1031441424804364421),(485,140754200207513),(488,1720437186975457367),(489,139104932790465),(491,224306412503116),(497,1783494178157273166),(498,508967237542486057),(504,125358352932996),(505,76171514123198172359172303),(507,1153060606586691772),(509,14228693133),(510,7969736621752241520786),(515,210015110176847),(516,70126147137343278460076165),(517,69292256807205571728195901653097193508),(520,8377581055865370199753447348756550),(522,106114617516182),(523,77380440041898041254002840),(525,9445746397715736731841),(526,990895282383364229),(527,7637744768020833730696),(529,5192920853160968408155732638793927),(536,122113314206227216940310560),(538,12987070831176427241489),(540,2535581006038903828712371236995137),(543,68010194893611054184792209),(551,9335174023513430991036),(555,14094897806459651350560),(559,9076811514592278274183),(561,1387176308752285716),(564,136904298897561),(566,12544348973408069525572),(569,841829755485587614731245502468),(570,76473745654668521815842913),(573,990910679573102740),(575,73753072152125359902728340),(577,9335174029560744943764),(581,9076770979995400216723),(583,1098977826827509908),(584,73752887684684622807072900),(586,1121518367436087494),(587,999917878962077846),(588,999917878961815702),(590,1085491219684565185),(604,1139537711398584407),(606,125907034955957),(607,1711436584253612092),(609,972861642084778116),(611,69823436044574056038678660),(612,1270067325613334546),(613,9335151512112028197038),(616,9298289548613519884462),(617,121508518387858),(618,972894629648474259),(620,14094285368042250748014),(621,210023634092097),(622,633899657944414607843815456943),(631,63140865380787426840692800519594786862),(632,9298023772455910957081),(633,42540245369819033059736523455644205224),(635,118208641155204),(636,9445818456958974992544),(637,1044962122311327879),(638,1441187618913386543),(639,77380587557302186171629781),(640,9002997515050207035540),(641,1153060609606852813),(642,13578406981846893895725),(645,11363757328498919055401),(648,209461327659033),(656,1139540462594072628),(661,1585320400517718048),(664,188022595969049),(672,14094442994582252863550),(682,846835615479039309905115316249),(689,549490835948273696),(690,1040450275608535175),(691,886449696736189497494751879175),(694,117108257235078),(696,12618036868861837647879),(698,75566940623003356736667826),(700,59155027340310336708069658296381251625),(702,13134644792563942072388),(703,77380587606836832525320352),(707,999917878962176135),(708,972895727750684807),(709,75264044945690459179786372),(715,14362288213),(718,14094924843451652300894),(723,886432171481282684980134993958),(724,1427703210793713745),(726,3209972179399069605907),(727,4990042280206309504203040901742740),(728,72846340961487382308602025),(729,1121531562716471449),(730,1032472521240347729596321701894),(734,9187519004480455909527),(736,1040437628741451945),(747,127005539745855),(759,7969714099905478410372),(760,37480722248663321169739820),(764,1139543212782297220),(768,15504023604),(771,14094321396286761992257),(775,13577312601638340788271),(784,28412966877251568299933721),(789,562997786539687961),(791,1080943082923106385),(792,89464237186544165800058885),(797,2474733777227801225469692737691669),(798,127006546428054),(801,1121528813736173783),(802,1139543209829376169),(803,1153058410315260133),(804,4612235516959917514777),(805,123709488275637),(806,83568588398613),(813,1927607717301207090),(815,76473450434699700238286993),(824,1107991623152009382),(852,115465550363939856924000292),(853,140754200232117),(855,8560081976655523029127),(859,9002984003701568995476),(860,140754200363224),(864,563009331411771440),(870,963886881375723584),(873,210014103388219),(878,1711436585126035516),(879,1117010369560707136),(880,33249260523574189116170278),(881,1139529467276443801),(882,1157564209300938900),(883,14295769140),(884,846776246755074181),(886,68727597809758),(887,13909353997715435724841),(888,9335137998564702724284),(890,1153060608667254972),(892,633899657944387578000519430312),(904,74357977846845786507894990),(908,12986944728738600452113),(910,1139537157682937943),(914,13909259409475521249305),(915,16980025478),(916,216055242866692),(917,175926223011872),(918,1044962118485704857),(919,213858904293420),(920,222652312633348),(921,224851335888900),(922,66524816048145),(923,15385147558008749203476),(924,63475689939775532546818195),(925,37782658519626953905217568),(926,3547445),(927,12751806599),(928,14020088513050473963612),(929,127005741146262),(930,885524789128048197636),(932,3252489),(933,66498963705999736433639557),(934,544961945942654984),(935,9150233644883486449689),(936,3547409),(937,10330559516384881221654),(938,10920927381589449711621),(941,127004935659667),(942,1035945576267456614),(943,3514649),(944,3547417),(946,3318043),(947,3350811),(948,103910358917173),(949,3547423),(951,3252517),(952,13577312605487772336145),(953,3350821),(954,1153060609002676285),(956,3252519),(957,616561847638238547639602364549),(958,13209409044479287631951),(959,1720563084278030401),(961,1139547611433148648),(962,3481897),(963,999917878962077875),(964,3547433),(965,1026937271394009175),(966,216057927548972),(967,1085493416291582121),(968,115464480452784681483092044),(969,544997683829071889),(970,224854020571180),(971,4575224926977527496780),(972,222657145061452),(973,105011750051937),(975,134702322122836),(977,14647120165776485146642),(978,14429765779),(980,29319919505397767626555414),(981,15101075568),(984,14056905428455328612372),(985,224307217989731),(986,1540282755445891091),(987,16980353120),(988,74357793388417197140197542),(990,15089995133836673368108),(991,136901815607429),(997,3547457),(998,15238595925285077114912),(999,609136020865042665328319078550),(1000,3219781),(1001,3252549),(1002,563017030140862529),(1003,3318085),(1005,9187577559522687508649),(1007,3252551),(1008,3318087),(1010,1878068121400131634),(1011,1441214007527940121),(1012,115465919339359775612452942),(1013,3320765255821773955076),(1014,3318097),(1015,3318109),(1016,4990076941922097904207245274660998),(1018,15237506057473787895815),(1019,127006345101462),(1020,9445872508950864920789),(1021,12987070831177568526368),(1022,70427898954381372505260185),(1024,609139043437913678975182946438),(1025,15385147560759206117436),(1026,309517654545131344502293037076),(1027,30528513261094473681895444),(1028,34156213174254881670037540),(1029,1035890043212275760),(1031,15385071001762416197637),(1032,9335174030110769184956),(1033,1153060608197533870),(1035,107605761626495690282967060),(1036,75264487753128166806675625),(1037,6004316229888901275515296751599620),(1038,103368802960837524652245068),(1039,544971293066657824),(1040,66528037625943),(1041,15385039458423552778281),(1044,132504104681649),(1046,3481969),(1047,13577312605488041173069),(1049,762589200042650530363560067078),(1050,1026915284316102793),(1052,1878069770868924493),(1053,3449189),(1054,3481957),(1055,41875529935116128563797190518393487508),(1059,3449191),(1060,1842034374364053553),(1061,4612194981816908087334),(1063,15089675365617135403014),(1064,73752887527039391577047177),(1067,1121523316177797284),(1068,115465919294318281243648078),(1069,118210252152982),(1071,4612194980714644938793),(1076,34156139337704901708029969),(1077,127558852403350),(1078,972865490711134341),(1079,139103053717710),(1080,1860053722890649650),(1081,117110136406169),(1082,1044962122311188649),(1083,8412706195644597207193),(1084,75264709172603846879527009),(1087,68727597662268),(1092,206725099487356),(1093,67103352950413652806238343),(1095,9224480056518695886995),(1096,544971293200973856),(1099,31133160660864922755940356),(1101,66524816048160),(1109,77380587498748243787415740),(1110,136905372475545),(1111,12987232991551754584128),(1122,995362044612689952),(1133,250079908047615781915729231880),(1134,9445872508950931841197),(1137,1107994921888063637),(1139,116010624778388),(1140,7748727257364504737702727167656012),(1141,118209648050326),(1142,40878710342894796629223271952614097044),(1143,96718677764131257546350633),(1145,37783101291024319976538153),(1146,1153045212618539182),(1147,123622995624112820179902484),(1148,3449113),(1149,1121530463808848065),(1150,1153055660126511285),(1151,1121523312151003272),(1152,435610613386810130628845174572152684576800),(1198,56826586148181901351099326660969087020),(1199,4612194980714980483097),(1200,135252682383510),(1201,1108019660899664020),(1202,210015110283326),(1203,1540282755446382614),(1204,14021056788617746849869),(1205,210013029818430),(1206,3416421),(1207,1139533859148005463),(1208,1121520016569286852),(1209,33854018585804027250196524),(1210,10330415394599735599109),(1211,11363577188362718978073),(1212,1031430429688086681),(1213,3383639),(1214,3416445),(1215,37783433305411993916112928),(1216,37783433354953239219109968),(1217,37783433354953239219109920),(1218,37783433323428041827393568),(1219,594278926303732231058777817224),(1220,1071984270166614182),(1221,115465624150921100168511526),(1222,68727597793340),(1223,8117549265121833009292),(1225,122105677168612308198793248),(1226,1540282755446104086),(1227,14295408774),(1228,12544348973408069525524),(1229,1010265462141191370202694656032),(1230,3383679),(1231,3137917),(1232,563000536795193404),(1233,37783433377478385121067088),(1234,34155954825241364089143328),(1235,1531274456545263635),(1236,228705801322558),(1237,1531274456545533971),(1238,1153060608667197633),(1239,121508719468665),(1240,1121523312956350597),(1241,136903761535060),(1242,119305065365528),(1243,119307280253024),(1244,119305065463832),(1245,3137657),(1246,1445724207446810686),(1247,2629753),(1248,2891897),(1249,28413151353713248545480726),(1250,3121473),(1251,123323420671532149682921504),(1252,4612194978517433884692),(1253,4501501003276764282912),(1254,36876406926330942429200416),(1255,9335174030110970544343),(1256,9445854497302006997205),(1257,7708117872316525064986577489928196),(1258,119307280056404),(1259,37783433282875301464145940),(1260,1855536379099480096),(1261,119307280056406),(1262,7464206541841105018671076584259600),(1263,3416405),(1264,29319919527918515348176916),(1265,103911969529888),(1266,3514721),(1267,29319919527907518755242016),(1268,1720437186975481918),(1269,250083535267882063511752671273),(1270,118210252128406),(1272,210015110414430),(1273,1139547611433017560),(1274,37783433354950489835978772),(1275,508963389251788841),(1276,108210888628097960200814670),(1277,135251876823103),(1278,1153060608667197628),(1279,972894628239057032),(1280,3407993),(1281,972870438983245975),(1282,1878069770869030957),(1283,1711436585126076507),(1284,1139510223205376148),(1285,544971293200875552),(1286,562997786539589664),(1287,4501500985682430394400),(1288,9003038032051945513128),(1289,135802303979668),(1290,106115355779241),(1291,76473413518672111051473044),(1292,4612100385331395133472),(1293,3137905),(1294,1616854396015837264),(1295,1720443783642538031),(1296,9150274193224595308596),(1297,9445872508951536042172),(1298,4612231013362437890068),(1299,959382182505652317),(1300,4612194973018398990361),(1301,3320765255823988736044),(1302,1153058410180911319),(1303,1153055659521933398),(1304,140754200461528),(1305,16712114228),(1306,16442654772),(1307,106390084249001693230407705),(1308,123324453689200277686329425),(1309,14647975849153043570705),(1310,279803767727882993844539785224),(1311,123709353918617),(1312,42540427881791579993145869290943520917),(1313,76473745650163272652611797),(1314,1878069771674361916),(1315,544997681681211417),(1316,122608030015634),(1317,4464621008333893271569),(1318,16979255381),(1319,77380587606836832189685934),(1320,13208377720165559361615),(1321,10330352335408188260359),(1322,9187491980683735875782),(1323,14832804046),(1324,134153036538004),(1325,105015844151461),(1326,3416373),(1327,1153060607593439420),(1328,1153060609002676412),(1329,117110136447109),(1330,25692699239112873404039188),(1331,119307280253014),(1332,30528992889958886600376340),(1333,1085491219885859022),(1334,1071984270166769833),(1335,136904567357609),(1337,16980287669),(1338,3137857),(1339,4058707070319363227680),(1340,544997684231782462),(1341,3514709),(1342,9297843613625530097688),(1343,88520954478656),(1344,139104932864215),(1345,1121528813467639977),(1346,3088705),(1347,1121520012542263444),(1348,1824004580007124998),(1349,68725987049537),(1350,3383655),(1351,1121514519010779269),(1352,14161330326),(1353,210013029646387),(1354,9445602263833949544608),(1355,84122639843460),(1356,1531270607113969684),(1357,222105241501740),(1358,4612194985664729186352),(1359,4169459608299785142320),(1360,4612194981816908103728),(1361,37783101291024319976439840),(1362,972883634532065416),(1363,8154384221868064456852),(1364,84122774061188),(1365,10268893316),(1366,1153058410180911257),(1367,122060220833945),(1368,66526292484121),(1369,279804976653788186213557207060),(1370,10268876934),(1371,208915598639164),(1372,208915598770236),(1373,563009333357953084),(1374,14020088513050473570349),(1375,869298093920936096),(1376,9445872508951535780027),(1377,1098981675319574661),(1378,972865490711019653),(1379,14942425702990713929806),(1380,1540284404713799750),(1381,3579082729299831734292),(1382,1121518367771648213),(1383,125906229338245),(1384,33854018585810625662386222),(1385,37783433323410446352719904),(1386,3449175),(1387,50033618067481),(1388,36876406926329292692013126),(1389,136903762026582),(1390,562997786539532305),(1391,1720437186975481921),(1392,4612100396326377136148),(1393,623995533130310267332200071364),(1394,77380587633869974691815598),(1395,3449129),(1396,1445708812538994720),(1397,4612100396326712680473),(1398,623994323909329235074650570885),(1399,1387177408666705956),(1400,136901345706132),(1401,9335097462319832735908),(1402,562997786539589657),(1403,76171514154725018883850393),(1404,13134545706772720951337),(1405,4501442454832206561312),(1406,12147925126),(1407,1121531562716495924),(1408,436899747228958745),(1409,73750083410241861267726360),(1410,9224471042172615540923),(1411,972895727750684808),(1412,1724931989905834064),(1413,13134568224772871299149),(1414,106115557138606),(1415,3514711),(1416,16980025491),(1417,544953148775776276),(1418,1107991623152009366),(1419,10920927384338698674214),(1420,134153036267572),(1422,4612122915425703477313),(1424,1531278304836354068),(1425,114852565094379492051623968),(1426,114852564963774553303449646),(1427,1540282755446259737),(1429,29319919527907518889558048),(1430,9445854497302007029976),(1431,19647332235247982129446932),(1432,37783433354935644885319712),(1433,62870046267194771252543621),(1434,1153058409375523029),(1435,14020088513050473668653),(1437,74357424381469331744276617),(1438,1153058410315186260),(1439,8117553797861740028052),(1440,217707194990636),(1441,1711436585126035539),(1442,218254266122244),(1443,140754200223957),(1444,616565474747797338796618096853),(1445,14094969865704030462000),(1446,959370086871089305),(1447,1531274456545517588),(1449,4501514520122959978537),(1451,131956697178221),(1452,990910679572848773),(1453,689131017068421252),(1454,604186074354943536044875022504),(1455,108210667235642776568061984),(1456,188023132839961),(1457,136904768676053),(1458,1040455223410811033),(1459,122603936096318),(1460,1139534415213011077),(1461,1711436586065436741),(1462,15503515688),(1463,134153036538020),(1464,141303956250688),(1465,1612349146651058246),(1466,14056927926662725967904),(1467,217709342736460),(1468,12685058222),(1469,1153027620096835729),(1470,126035128835757662777286697),(1471,18135842811238431282331656),(1472,15385147558008749203492),(1473,9335178527112722612397),(1474,89464680070542517336350758),(1476,15384967400829044949012),(1477,11363577184513824161817),(1478,79172421296209),(1480,193520556703769),(1481,1441187618913329169),(1482,7969714099905612619909),(1483,9335178533710396661980),(1484,114860939934234693262360653),(1485,7674638263316085088398),(1486,136905372770497),(1487,1121499673456222355),(1488,869299193499615293),(1489,1540284404713824326),(1490,14020088508101865996339),(1491,37783101291044111051563044),(1493,14161526950),(1495,9003024536647970791572),(1496,1720442135448969310),(1497,4169428086951623835713),(1498,1153058410315129045),(1499,12886466733),(1500,1121523316177813670),(1501,12953575596),(1502,117657945956485),(1503,1607853794636169276),(1504,1121514519011033236),(1505,9076811514592278274246),(1506,118761685827731),(1507,118207634522244),(1508,15385147566807594008612),(1509,1787975236655292420),(1510,77380587593326033307607208),(1511,54709354136824269641654364),(1512,1697923586482487361),(1513,131957435981998),(1514,4095641104608263618604),(1515,106115557081140),(1516,77380587498746593379098772),(1517,8412683671043752402969),(1518,73752444805181622010978437),(1519,1612350795918647366),(1520,140750441808032),(1521,1657386792527913008),(1522,14094924823110016024646),(1523,74357940935338842264133787),(1524,31133566403653505653219348),(1525,7748727293939270622022410609287230),(1526,1080990919531315369),(1527,1139536058171293783),(1528,138552827412575),(1529,70428452361209934345814166),(1530,950365086639374484),(1531,1387141674538803220),(1532,29319919527918514005606420),(1533,1121531562515169449),(1534,136904701681880),(1536,1121528813870391512),(1537,139100368961689),(1538,1044962122512515238),(1540,127006345150639),(1541,4989950661157020495085797463195780),(1542,15235268758),(1543,846764701010518156),(1544,871611341558262914637088686096),(1545,1153027620096704657),(1546,68727597678654),(1547,103366240837765),(1548,1022612829947960112726728654913),(1549,139104932995303),(1550,1080920541927841833),(1551,1080990368634101844),(1552,68727597621310),(1553,1035945576267300947),(1554,9076811514592278274198),(1555,75264524615086170844102863),(1556,8154023892662698508336),(1557,1720442135448633391),(1558,1139534415213011092),(1559,1153027620096704575),(1560,7969961797884849496196),(1561,1085491218207908000),(1563,127005539614855),(1564,9187437903399185727636),(1565,616563056453364185377967079556),(1566,210015110225982),(1567,9187505474987661525142),(1568,1031423832416747653),(1569,9445746397715736297553),(1570,135255970693295),(1571,135252078354582),(1572,1139548706582134934),(1573,1612349146651205670),(1574,4464548950739721256985),(1575,3375225),(1576,15238051027663786270742),(1577,1387137825576951828),(1578,1080943079768596521),(1579,63473172402020505893931246749171007532),(1580,1612345298226036774),(1581,1441187619047546897),(1582,562997787680579609),(1583,616562147286739384133644460053),(1584,9076897068139441995924),(1585,1121530462735106241),(1586,1121520016703365301),(1587,139104932765792),(1588,6494006103054195196039),(1589,131951059410985),(1590,136901949825159),(1591,4058747620860099018790),(1592,134704470204557),(1593,139102718173331),(1594,1860048775423770686),(1595,73752444949314401802985605),(1596,9113664467040757555333),(1597,136902150922352),(1598,210015110225985),(1599,66524815949856),(1600,125355601207437),(1601,136901949825174),(1602,140754200363189),(1603,14020088505352482988085),(1604,1333091880732368901),(1605,1711436585461653564),(1606,9335174032858474356889),(1607,7047444454062500708488),(1608,4612122918174616682528),(1609,12953559092),(1610,1819489987478298665),(1611,563000535318757408),(1612,68916889132202542184530068),(1613,210013029670971),(1614,309519166071345247860969291820),(1615,66796730625444760787353622),(1616,15384967400829514850324),(1617,31131979875570177766735876),(1618,544997681681211424),(1619,604183654621506695799505993860),(1620,1711436585461653596),(1621,106115355779217),(1622,869291495843684413),(1624,210013231210558),(1625,1837530776884428881),(1626,34155733477832071730741252),(1627,210014103674971),(1628,118207768879236),(1629,14508622630536774728974344),(1630,1121520012542263443),(1631,72544109506578777078554790),(1632,1085495069049110703),(1633,1441187618108071968),(1634,37480832969660160073408558),(1635,11806425149670160670752),(1636,2361457992901419450412),(1637,63477898181175538368174589953589231692),(1638,9445746396616225063057),(1639,1531274456948449300),(1640,14429642884),(1641,4612122919274463871008),(1642,436899197338763296),(1643,8376914974006278891119924023509068),(1644,4575211414528975290444),(1645,4575220423377497473100),(1646,14094897793815267631136),(1647,563003285574426649),(1648,140754200355045),(1649,9003002018649834406069),(1650,1139529467276443829),(1651,8117540287063797440645),(1652,12987016787981905797152),(1653,25636356155),(1654,25636380731),(1655,14647975849153043628057),(1656,210014908588079),(1657,126035128889805808591347748),(1658,1711436584052072507),(1659,66498890031626630177390724),(1660,210013029539887),(1661,66498890031626629103747220),(1662,210014103674945),(1663,972895727079120967),(1664,66526963695648),(1665,13134969046239419998249),(1666,193520556802073),(1667,66526963793945),(1668,200664764760108),(1669,972895730300928153),(1670,16175079617),(1671,7140101456226975225653219201122329),(1672,107606942186589563183054925),(1673,9076798001593164652711),(1674,33853944789827131569438764),(1675,13134568224769045602309),(1676,4132476041012858945552),(1678,3099395315889445421062),(1679,14295769269),(1680,2324523968508660645906),(1681,563000535318749216),(1682,69822587381744580758257809),(1683,1612345298024325127),(1684,1612345298225864751),(1685,10330559509787811454981),(1686,4612231016111485501508),(1687,14966956129),(1688,108211847827261846859669536),(1689,544953148775759880),(1691,1459212464192790532),(1692,1639378441399312433),(1693,1603340847884836932),(1694,139101174407332),(1695,4464256194771159228423),(1696,1603336998922854436),(1697,1724914395572043808),(1698,1612345298225651719),(1699,9003002018100078477460),(1700,119696643086572078154481696),(1701,945814603091556729632995000364),(1702,9335151509363248971948),(1703,495447640419729440),(1704,60479649620016),(1705,1139547609218162841),(1706,37783101318059662709833774),(1707,29319919527918515347783700),(1708,15034212557),(1709,1013427024415498373),(1710,563003285909766176),(1711,75264044851104422114533544),(1712,8117540287059971874949),(1713,222657614962764),(1714,217709812637772),(1715,1121517267924459668),(1716,37783101291041914310328352),(1717,8117490733720645304465),(1718,117110136520878),(1719,131957436063918),(1720,175926222905361),(1721,1026943875309674628),(1722,130307430326404),(1723,1468220762757849127),(1724,1612345298024800335),(1725,11806208975238846586912),(1726,14020088513050138124341),(1727,544953148775661575),(1728,981902380739747991),(1729,1153058410180829337),(1730,544988887400448032),(1731,1121528813937500376),(1732,4612194984565821653040),(1733,4612122914324513988633),(1735,139104932864216),(1736,139104932864153),(1737,131957436039359),(1738,9445872513900143747292),(1739,131957435982015),(1740,139104395731104),(1741,193521630584849),(1742,1914091971422060592),(1743,500944830533510219213459860809300465491976),(1745,9999646744),(1746,9076770959651415163015),(1747,3579082728198776291348),(1748,29319919527919614859411478),(1749,77380440032886435764535392),(1750,131404995559591),(1751,1139547611432943809),(1752,9187514495383337353363),(1753,609136020532996765652402487430),(1755,59153161108548706944126578513578147876),(1756,66800936496608214073475094),(1758,972865490711117959),(1759,309514329740872988338164072470),(1760,129660873245405478073344021),(1761,73752887527039391577047172),(1762,7674638263316085088392),(1764,96725429056282854917668884),(1769,1153058410181042407),(1770,9187550532977523703905),(1771,9335137999112310849705),(1772,1139547611433148645),(1773,720660063086321797),(1774,1121526065091354820),(1775,9076770979996407218326),(1776,1121523316177813639),(1779,1139547609352544449),(1781,1139547611097506012),(1782,1153027620096917649),(1783,1724940787072729168),(1784,4501514520123564343376),(1787,125906229543045),(1788,972895731307823239),(1789,1603340847884836900),(1791,68727597809726),(1792,77378373745324965554774164),(1793,9224493560170953719986),(1794,4612194980714980483113),(1795,9003002018649834406021),(1796,9187469459386929922181),(1797,972870438983245957),(1798,139104932864213),(1799,8302025742199402438809),(1803,972883632652976264),(1806,9335065929974743187604),(1807,1607818055877165076),(1808,9076770979996205965462),(1809,1121518367436087446),(1810,36875853429412795251048468),(1811,609134207402535274839065378966),(1812,1153060609606721729),(1813,1032495191735817362175567913061),(1816,1121499673456427156),(1817,4169464099250867585028),(1818,9150611986834805940249),(1819,175926222913561),(1821,1121518367436087431),(1822,9187577559523157352663),(1823,9335137996365948010660),(1825,12987016787982039588881),(1826,563016481458937918),(1827,175926223011865),(1829,9445872501804441706664),(1830,968373436022988947),(1836,4058720597062372016160),(1837,1121517267924459673),(1838,1139543212245655733),(1839,1117020816129425449),(1840,990898033041555609),(1841,1107983376009314367),(1843,135251071516819),(1845,1013428673683046548),(1846,9335137994716412084412),(1849,123160269398222),(1850,126457663250599),(1853,127005539770518),(1855,972885831676248197),(1856,972895727280791687),(1857,12987016787981905371153),(1858,136904768659609),(1860,68727597621313),(1862,125906229428372),(1863,9445872510601608790190),(1864,1121528813467664553),(1865,96718677692073663508422681),(1866,84122639941766),(1867,1121528813736091801),(1869,127006345150630),(1870,4612172460519766794272),(1872,108209708004949294739423238),(1873,127008962560169),(1874,136903493329060),(1875,4612181467719021535264),(1876,1139543212715376833),(1877,1842018980395655174),(1878,762589200042650530362150666244),(1879,123705863905344),(1880,33853944789819433645621292),(1881,1013431976379072665),(1882,15385071001762416369684),(1883,169882935812161),(1884,596759038729728526199278665860),(1885,562997787881906198),(1888,4612231016111485452324),(1892,869299194305052817),(1893,10330613552982870097937),(1895,1098994319703179412),(1898,1153058408234393753),(1900,14093875484396838723671),(1901,9187523500931043066009),(1902,1720443784515035223),(1903,6235720156976914792583),(1904,1720437186975424577),(1905,103366625956788304536084501),(1906,15238051027667611533399),(1908,9482734445509794406566),(1909,136905574121688),(1911,12987016787981436035104),(1912,1153058409375604949),(1913,1459226208289464324),(1914,140754200461544),(1917,136904768790744),(1918,9445746396616225054880),(1920,12986944727638753157145),(1922,89469365773264252072960036),(1924,7261357683377394186456379252948996),(1926,103374078441400680801665031),(1927,8117526762517664243845),(1929,1616859344019447902),(1930,8449622214436684710036),(1931,1139536062601142440),(1933,83572547723273),(1935,11363649242107861958661),(1936,10920936384940078211079),(1937,11363649242107862130708),(1944,9445746396616225063105),(1946,1616854395545960510),(1947,9335174032859749687509),(1948,140754199847012),(1949,210013029638203),(1950,869299194305052825),(1951,7969961813278951940243),(1952,8301994206003068993669),(1954,117110941851801),(1958,1657386790648406055),(1959,1139534415213011140),(1962,4464598510126361813012),(1963,11363649248705133256724),(1965,210014103625815),(1966,1720563081526566937),(1970,1031444175731146949),(1971,123709689569425),(1973,1585320401457225760),(1974,1121515609998917656),(1976,1071984270166507670),(1977,9482747966750479745108),(1982,1540282755446358023),(1983,11363685274753373192237),(1984,53330676514869),(1985,1475820599486753849348),(1986,2140029502325107515398),(1988,3468280652822080651284),(1992,122060287959187),(1993,1044931881915957381),(1995,1697924137312157775),(1996,391859901187923993),(1997,1878091761571389541),(2000,8117526774614708363397),(2002,188022327492633),(2005,563016480385065022),(2009,1108003717779865753),(2010,972865490711109768),(2011,1720443784716410942),(2013,945823973447362953716993310764),(2014,10330559516384411435016),(2017,116561924366485),(2018,13577366650333441073200),(2020,977398781111894113),(2021,66524815949849),(2024,9187491977934352736390),(2025,1032519373351505834276999733268),(2028,1842007985816510510),(2029,508963389251788848),(2031,31131795439656287464644612),(2032,4612122914324849532953),(2033,37782252628212986168188974),(2034,11806353092076257017881),(2035,1711436585126027349),(2038,68725986828341),(2039,162179173105668),(2040,309518561313305554164793163820),(2042,13245325257006199382081),(2044,972894630453649558),(2045,34156176249234388490338350),(2046,4612194981816908169281),(2047,11363649245956354228265),(2049,4612194981814492168240),(2050,945823066051981443245023903788),(2052,1720442134777831503),(2053,563016478237302809),(2056,13134536697925339521029),(2059,210014103412795),(2063,11806425149670295044137),(2064,1711436585126060123),(2066,1842020078028251140),(2067,7707625167041774001019491640000556),(2068,27203708975711765798461486),(2069,1720443784716410974),(2070,109414159007879),(2072,13909408048608216727629),(2073,222105711403052),(2078,84122774159492),(2080,1031445275444158597),(2081,1612356293946564646),(2082,1860048775423967270),(2084,4575080794195117850668),(2085,9482743478550726713533),(2087,7969952790685863182469),(2088,11363487112520941248532),(2089,11806353092076256960529),(2091,9150539871515333632025),(2098,15237452008780970213426),(2102,210015110160455),(2103,14020088513049668321325),(2104,1121523315170943126),(2105,210023566458974),(2107,15101305038),(2114,99517480599705),(2117,16980279383),(2118,1819489987679658030),(2119,8264952076524132671509),(2120,1603338098971279396),(2121,8855247886883912065045),(2122,14020088513049668362285),(2125,127006345150633),(2126,13134644792563807584292),(2127,14094753691269427855407),(2128,10330320810210796642311),(2129,16980025497),(2130,864775249416683572),(2132,125906699329705),(2134,16979755060),(2138,139104798285977),(2140,14094969864054763257903),(2142,9002857884217687482516),(2143,10201260055),(2148,1657386792527716400),(2150,5111771407403501709985383521550468),(2152,1121528813467279513),(2153,107598124629395036313116693),(2154,1657386792527601711),(2157,562997787881906201),(2158,831929559901757939104627564577),(2160,123153691451445),(2162,1603372184301789285),(2163,1107994921686679684),(2164,274853821881965740306475728949),(2165,8892344070006422151300),(2166,37782363340203724858834988),(2168,12581165902558564524052),(2171,250091091644622525645818544165),(2172,1153058410315161769),(2173,3579082729299831341076),(2175,141298586280021),(2177,12987016787982039916561),(2180,9445872510600199495868),(2183,5132068673496845767985539390603436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc3cd8ba1041d 0x68c6cc8923122a 0x20a43d5891902de 0x6e48f801b05aa) (w 0x25ec40e84150685 0x21fc43d84eb09c6 0x24741cb83290d3e 0x5be6cc8923057a)) (q (w 0xd8c29689bb0e05 0x248c00d86bd02de 0x247c04681a31b32 0x23c200dc7ab1232) (w 0x231437a408d95ca 0x248c38785fb06aa 0x2eec0c8852d0f36 0x246468388c882df))) (q (q (w 0x246c2ee8f54841f 0xd5c46f8a230dea 0x27c1a242b98e1e 0x4bc08082b9057a) (w 0x1c3c35188870ec2 0x2f3204fc16f0322 0xae6387864506a2 0x17cc6ba80290e95)) (q (w 0xd5c5ec86c90d8e 0x35448a8e29135a 0xae4478809f0192 0x2324387820f09be) (w 0xb24684409f9232 0x83e55c82e70bda 0xcbc515819108ad 0x221c39e86bd041e)))) (q (q (q (w 0x21ec4ce887d12fa 0x83e351888513ca 0xae6294861913e1 0x2ae41a2c23d05d5) (w 0xae45bb4351866e 0xb2c0e18ead168a 0x1faa1aac2e705d6 0x4bc22b88b100ca)) (q (w 0x10160c581a7026a 0xaf44588ecb11bd 0x5bc5d044158582 0x267444289e5080a) (w 0x13ac27186bd10f6 0x1a8c4438761082a 0x6c464809f1246 0x101648f87ab1232))) (q (q (w 0x267410782b91a29 0x21f44be835110f6 0x83e35188870e7a 0x159c5ea85470dfd) (w 0x6f446f909b123a 0x195c164820f06aa 0x2ae417382eb058e 0x13ac0b78351080a)) (q (w 0x1cf43b086bd09c6 0x2a3443e897d110e 0x248c351887b133a 0x1eac48c891f013e) (w 0x2162107c01b1192 0x1f943d185670a4a 0xae6065857b05c2 0x195c84d85671239))))) (q (q (q (q (w 0xae615c82e5058e 0x39c25d8cd113d9 0xb9420482c7001a 0x246c11e868b0b9e) (w 0x137c55c82b91a2a 0x1cf43b084e9122a 0x2a3443e897d110e 0x1e644308b770192)) (q (w 0x115c1eb87330066 0x22144f2816f0322 0x1af4351887b133a 0x248c48c84eb09c6) (w 0xecc48f87ab013e 0x232410780cb01a2 0x41c69f423d8036 0xca41cb81a71162))) (q (q (w 0x115c1eb8733047a 0x13ac0b782bd0322 0x21ec4ce86bd09c6 0x248c351888513ca) (w 0x1eac48c891f013e 0x232410780cb01a2 0x18c6bf416f8036 0x237c22b83d70e66)) (q (w 0x344065816f0322 0x22144ce89e5041e 0x138c35186bd10f6 0x247c04f892309d6) (w 0x6c46487ab1232 0x1eac683891882df 0x5be0b7801b1192 0x347c48a84e91a0d)))) (q (q (q (w 0x248c0b788f11232 0x247c00d88c9013e 0x644008401b8f56 0xdc451540118212) (w 0x47c4b1409f86de 0x5be347866b08ba 0x21fa0e9c1d30dd1 0x3362107cc15195a)) (q (w 0x1c7449b423d9ed6 0xb864b789328573 0x3fc21aacbef1269 0x267476e440589d6) (w 0x105638a86268813 0x18122f6c6bd0c91 0x19fc42b8593075a 0xeb60ed85c30ae6))) (q (q (w 0x43aa16fc2df1bd5 0x10243ff4619805e 0x19fc16f44099332 0x25da23ac47505bf) (w 0x42340eb461d8656 0x1e3c2d841d7821e 0x18fe2b985c31982 0x19060fd902d1bc1)) (q (w 0x94322cfed11e1 0x1c8467046699246 0x16f62de90708d8f 0x19fc34884d1111d) (w 0xeb4116822b0ae6 0x18145ae43ad804a 0x946128816a8c0b 0x1b262a78b81104d)))))) (q (q (q (q (q (w 0x16f238ec76119dd 0x7d45378ea3197e 0x32fa3a5c5c30ae6 0xf9446f478f9b5a) (w 0x170c2b98dd50c12 0x245a1f2c91f0e96 0x11d41f2481d8972 0x118470143e58cd2)) (q (w 0x15cc27d82a305ae 0x18fc53742a38b86 0xf961f2890288eb 0x12ac775463f973a) (w 0x2bb41d6800c8cd3 0x10545e983d91bc2 0x338438585c30ae6 0x2ee432083cc875b))) (q (q (w 0xeb40fb862304f6 0xf321d6cbfd0946 0x9ec5dc8641197e 0x37545fe81f70c46) (w 0x20fa320c5c30ae6 0x2fe05f8305072a 0x20a60908fc917f9 0x164c004815704a1)) (q (w 0xa8c86683fb1f86 0x146411684d11052 0xf641ee860515c6 0x19fc1d68641082a) (w 0x15cc6ea8543004a 0x3384385863f0b86 0x20645f6425187ca 0x19a446442a38b86)))) (q (q (q (w 0x2fa28cc5c30cfe 0x14642328d81018a 0x181411684d10cf6 0x311420a83d907ba) (w 0xeb42a180250d22 0x1c2c2b98dd50546 0x2fe33f85c319c2 0x76c1ec80071001)) (q (w 0x377442b8ae3049e 0x170c2b9867f0d22 0x62c2968e9c818b 0x2f4c2dd82fd0286) (w 0x18142c9822b0bba 0xebc017802d0046 0x3754012867f0d22 0x338438585c30ae6))) (q (q (w 0x21ac313402d8546 0xb48668aab07b2 0x150c01284b7018a 0x375415183ad17fa) (w 0x338438589230ae6 0xb605f867f0b86 0x16ec13b84271a25 0x2fc48a802d0f1e)) (q (w 0x2ff415183ad04a2 0x1a446ea863f07ca 0x2462016c5c30ae6 0x246205fcce10e2e) (w 0x129c0aa4251894e 0x9445fe41558e12 0x194c6be4251805a 0x157c2ad898e8547))))) (q (q (q (q (w 0xfec17ec00919c2 0xf641ee83b51f86 0x942568fd1018a 0x170c2dc81fb0b6e) (w 0x233a1d6c5730d22 0x23944a189091452 0xeb605f8bfd075a 0xf748668fc305f9)) (q (w 0x19fc348827707b2 0x3141fd85c30ae6 0x181213bc4ad004a 0x2f4c1158b5d07f2) (w 0x15cc33f80c504ee 0x36aa062c0250b86 0x16641d680c50e42 0x248c5fe867f0aee))) (q (q (w 0x245c0168251017e 0x12cc36340c584a2 0xb45fe80bf018a 0x24545268932818b) (w 0x20742598e8504ef 0x170c1288bfd018a 0xb7a062c02d004a 0x17cc1ac8deb1692)) (q (w 0x18aa128c5c30ae6 0x233c49982df8666 0x3a1425684a31212 0x2fc01288f10b86) (w 0x181a17ec2511246 0x2674175908f0956 0x35f444c888d0e7a 0x242449383330d7a)))) (q (q (q (w 0x3064446435991e2 0xb9432986591afa 0x23321d6ceb70666 0x240c47883ad0bda) (w 0x6d41ac84b3094e 0x1a446ee88570bba 0x15cc2e180bf004a 0xd6617e82511246)) (q (w 0xeb62c9861909e5 0x24921d7c02502c9 0x136a1f2c8cb0c56 0xfe606a8ca1113e) (w 0x230c4668add1151 0x18821f2c3e507f2 0x231c48289070a6e 0x23c419481a907ca))) (q (q (w 0x9441d7816b0316 0x3f0c1fd84b30746 0x17dc1188be70bea 0x33040128713075a) (w 0x19fc2b984a70b86 0x133c70143af8d22 0xc740b143e58d96 0x15741f28465160a)) (q (w 0xb540048be7075e 0x17d41188fc3076a 0x1c4c1fd83ad0bee 0x9433f8691094e) (w 0x24642b985c31982 0x248c05f82fd06b2 0x170c0628efb04a2 0x11d43a54025805a))))))) (q (q (q (q (q (q (w 0x365c2dc4025804a 0x1a44330815310ea 0x16f2016c1f50b96 0xc0433b88750926) (w 0x3bac0fa86910606 0x3546d340bf8b96 0x3146a88904818b 0x58c0c589191192)) (q (w 0x23fc26f80270056 0x1dc18f86030dee 0xb141bb8bb70e42 0x23c413f8ee904de) (w 0x295466889b11f26 0x7d434886690946 0x18241b18ef51dd6 0x19bc6c9842707b2))) (q (q (w 0x21d433b8e7b0cea 0xb405f827b17a6 0x1c82015c5cb004a 0x90c88740c5903a) (w 0x31450482f108ee 0x245a062c4b70e42 0x43fc4834243a1b6 0x90c87f88cc84a3)) (q (w 0x248c256891504a2 0x3ba413780c50e12 0x19dc015869103ea 0xf645e988750cde) (w 0x3bac05f827b1b26 0x172c012802d1dea 0x31612889048057 0x2edc12683950159)))) (q (q (q (w 0x78418c90bc8487 0x3405e82430462 0x86c110804b00fa 0x3bd40fa802b1f26) (w 0x39ec6c9842b1ade 0x9ec5e988750cee 0x172c012802d017e 0xb140138b328057)) (q (w 0x4541b98221001a 0x1cb43ad813b027a 0x21d433b8e7b0056 0x364c5e98d6f0856) (w 0x172c77581f504f6 0xb12015c02d017e 0xdcc11080270156 0x1d6c09d813d21ce))) (q (q (w 0x303a03ec1f50e5a 0x78447f80a7014a 0xb145db80bd14b2 0x3bd47748bbd023e) (w 0x9bc34881f50b96 0x109403e802d017e 0x16424983cd0832 0x172c0168eeb017e)) (q (w 0x3aec48b40a58d22 0x248c61d80c5122a 0x29e0568b1102c2 0x29c2af8b110e41) (w 0x90c2e081e105e6 0x86c09f800d017a 0x1a4403e80a51f26 0x19d405f8ef503ea))))) (q (q (q (q (w 0x109420c83d90202 0xb47758493079a 0x3dc44c480590b96 0x7d40158a6d0b72) (w 0xae2e580250d22 0x15e2016cd630721 0x25b45e48eb50192 0x2d4c515407d837a)) (q (w 0x29e221856a814b 0x2ae35f851d1305 0x381405fc02b11bd 0x47e04a88c8818b) (w 0x47a09fc3350f29 0xb6c08f40c5818a 0x227c6178964823f 0x217c75a85370652))) (q (q (w 0x240c0d8871711be 0x91c16141618bbe 0x1994604424397c2 0x91c35982431776) (w 0x1d448186910e2e 0x36f40a38111001a 0x58406481a5029a 0x314015811f11e2)) (q (w 0x32f4618411f9192 0x4640d2886d0296 0x31408f88c7120e 0x23243fe8916818b) (w 0x1acc35c86630cca 0x1a4408f80c50e2e 0x316012891b0056 0x47e341871711f9)))) (q (q (q (w 0x150c34e89b90189 0x58615182e6818b 0xaaa121c95f1235 0x240c45887170356) (w 0x6f475a8781064e 0x177c12188df01aa 0x314012802b1236 0x93642f88de848f)) (q (w 0x9406282431205 0x1c5c5da89148487 0x90e12386910486 0x2b9c78281a9191d) (w 0xd8c481901f0f8a 0x32041948b791812 0x2bc41798851036a 0x91e341811f059e))) (q (q (w 0x57c5bc8c8f02d1 0x2a20afc0c902b6 0x320452d8f050352 0x57c5b78a11036a) (w 0x407c3e28ae711f2 0x357a054c3630242 0x47c34180a90652 0x12c4818afd18da)) (q (w 0x2bf461b80510202 0xb3c08f88df048e 0xac012824311e2 0x318a028c0c50242) (w 0x15aa054c4ad0d02 0x1e0478281a91ece 0x245c7e984a702aa 0x1c242a187b71206)))))) (q (q (q (q (q (w 0x35448a40c5837a 0x23c400280c5023f 0x237c48d8d910972 0x364401580251192) (w 0x9472580511246 0x14449187090056 0x6145218916818b 0x940288923018a)) (q (w 0x297420540518056 0x137c5be40c5837a 0x14448f40c5818a 0x5561ba8c0880a3) (w 0x131a0afc3290c55 0x31cc704816999a2 0x90e25184590a2a 0x33440b482d717e5))) (q (q (w 0x248c702891a848f 0x9ee478881d04a3 0x2402151c8f7138d 0xa640de87c30f02) (w 0xb1628a8d668587 0x1cc45a28d651325 0x24540df8a3d00c6 0x67455981bd0532)) (q (w 0x5ec3d242d58596 0x2a4217ec6910916 0xc760b4800d03f6 0x1e244168d9f1205) (w 0x17c2a888311056 0x6840758031171a 0x180c37b84df02ba 0x1c846ac831903ba)))) (q (q (q (w 0xe541bb8bb7187e 0x19e428d8d83060a 0x6cc24b85ab0cc6 0x7dc0bd82250936) (w 0x21b40c58e7f0d22 0x240a018c2fd063a 0x180c37b83291f02 0x356429f8bb7099a)) (q (w 0xf146c183950e42 0x126447886730cca 0x23ac1838d0b0602 0xbf418e886d0062) (w 0x247c028802b0d22 0x91a018c0bf004a 0x2d8c7118e210ef6 0x23220aec69108b2))) (q (q (w 0x12ac46440318062 0x46446440318062 0x1c9c47840318062 0x776251891482f7) (w 0x9045c8833b1969 0x1ebc031875f13ca 0x3540078b8b11b6 0x7ec478800d037a)) (q (w 0xc0464182c705ae 0x3e0c88691060a 0xa4c6778eef1a91 0x1ebc4ce875f13ca) (w 0x23c40de8b8b0f4e 0x91e0c882c7059e 0x13a46f6870b1245 0xc245fc83531162))))) (q (q (q (q (w 0x123a17ec22d01aa 0xbf4478868315fa 0x91c61b81910a5a 0x3e31e800f06c6) (w 0x247c05f803103ba 0x246a0eec0251236 0x7740ae8915001e 0x94018891f00a2)) (q (w 0x57448a400f817e 0x77604088f082bb 0x29742f082d51715 0x6f406a82c31d6a) (w 0x240c040819d11e2 0x91e233891b0103 0x247c028859902ba 0x2fc0128031090a))) (q (q (w 0x1664040415d801e 0x940188485123e 0x574251800f017e 0x128c48a80251236) (w 0x90c128400f82ba 0x2f6c4788903122a 0x2fc0128031123e 0x121448f8599048e)) (q (w 0x20605f80250062 0xb3c3df81551619 0x24540c8828282bb 0x4046f3870b1236) (w 0x94c21484948487 0x295c5e083c507e6 0x116470480f9034e 0xa3c48a88b10946)))) (q (q (q (w 0x177c434810100a2 0xc41218923037a 0x23c4012891f017e 0x3c668808102ba) (w 0x9448d80310322 0xc6012891a801f 0x21c00680c10c79 0x69c0b681671e1e)) (q (w 0x34dc41d909c8103 0x137c3a089811126 0x32c5a280330102 0x1f4c2ef80c901a2) (w 0x209c51c8b908067 0x1e540de8eb50f62 0x14942ef86bd16a6 0x20642f8337065e))) (q (q (w 0x20406a80331229 0x149435e8b531682 0xca419b832f1162 0x248c2ef885f10d2) (w 0x6f44818917024a 0x247c090827b0062 0xc601282db001e 0x35845c68c6b1851)) (q (w 0x68c555814d00ea 0x323449185df1ff2 0x24544d980ef0d22 0x10c71940339192) (w 0x14945d18edd12ce 0x203444f80cf01ae 0x177c2748cf3100a 0xcc2268a4d1246)))))))) (q (q (q (q (q (q (q (w 0x2452019c1bd122e 0x944040ca4d030a 0x246c48b80331206 0xcac1b389ea8067) (w 0x1d400640bf8592 0x30e40a68dbd0222 0x30607784b10342 0xca092c8951915)) (q (w 0x247c01580250062 0xc601588df001e 0x85c653815d15ed 0x370a019c2cf0d06) (w 0x90e167868301f6 0x2400380fd0fe1 0x6140198d1f0486 0xce48b86830d22))) (q (q (w 0x13a419489a11205 0x20465389230f7e 0xb3c3418217122a 0x1c82040c033122e) (w 0x20425b86ab2116 0x2012040c033122e 0x293449184e916ae 0x6d448d8915089a)) (q (w 0x370c58680c904ea 0x245c040815d02aa 0x23c416786830066 0xac012800f0062) (w 0x14448c400f80a2 0x134c0b1400f801e 0xc60c788ce8057 0xce33086650b61)))) (q (q (q (w 0x245475d8d0d1205 0x245c60d89230212 0x1a444e88c01094e 0x3c2e389190e26) (w 0x3c600869d1372 0x63c7c440519232 0x57630f81f08103 0x171c17680330d71)) (q (w 0x10244834033801e 0x227a0c2cfe101aa 0x7c676e83331702 0x1442a18691082d) (w 0x7c2121c00f0b8e 0x246c4818a67037a 0x245445684e911be 0x9434e86b90486))) (q (q (w 0x18240198c8511e2 0x171c02886611baa 0x19f43408923001e 0x40e31481028067) (w 0x40c4818fe11191 0x14435c84ab122a 0x1a042e38c8511e2 0x19f44918033001e)) (q (w 0x7c640e89228067 0xce00780331ba5 0x90e16780fb11d9 0xca123c40f12e5) (w 0x892128c00f16e2 0x1a44334811910f2 0x245c028800f0b8e 0x94e7f081dc844b))))) (q (q (q (q (w 0xb3c4d883210019 0x14432281f50f4a 0x94c46f41f584a2 0x89448b81f51192) (w 0x7d61288051004a 0x171c48b8b631229 0x248a0fac1f5001e 0x3c01982258e0e)) (q (w 0x1420fac1f504a7 0x9ee12882531fda 0x3a946b681c902b9 0x150c01284b70486) (w 0xcc38a870700a2 0x1a4434186b5059e 0x26ca012c00f0b8e 0x121412880250faa))) (q (q (w 0x94c35e81f500a2 0x9ec47886830d6a 0x3e00785c70d22 0x967498a7512c9) (w 0x28aa019c2991f89 0x143c666405192d2 0x5145ca8b5a82bb 0x90e28e826883eb)) (q (w 0x1a0422c84a308f1 0x31cc07c800c84a3 0x2af48134253858a 0x9ee2748a8a84d3) (w 0x8242b54283919e 0x305c2f742098a0e 0x2a94076834f1e7e 0x116c280428f8346)))) (q (q (q (w 0x3b607688f08587 0x3b3a162ccdb0aa5 0xb5667380fd16b2 0x241a053c1a9014d) (w 0x23c20d4c909094e 0xcac59742ed96f2 0xc26292892685fb 0x2dea18cc3b31205)) (q (w 0x3dfc36c431d8576 0x28d45174327866e 0x155c537434f8d3a 0x322a1acc69521f2) (w 0xeb68158373933e 0xd6444f8a451235 0x146c007891d2056 0x3e6a1d7c91f1246))) (q (q (w 0x9d444f891b16ae 0x3c48e902b06b2 0xccc47883290a36 0xd6648f8923075e) (w 0xc4e1ac83131205 0x374173846b0db9 0xd1a06eca5d12fa 0xc4c1a3ce0d1502)) (q (w 0xc4a1acca830627 0x9e448b43af9d22 0xd6448a83af094e 0xc4c31483b31206) (w 0xecc13c89028627 0x245425389170c52 0x9e448a4359895a 0x240c38b8f3884f3)))))) (q (q (q (q (q (w 0x12b4253891704f2 0x9e44818717070e 0x29344918359123e 0x129c2568917122a) (w 0x240a1acc00f123a 0x3a4448f8279070e 0x248c1ac800f123a 0x245487f8915149a)) (q (w 0x1f8411a903284f3 0x27e47db8dfb0c6a 0x35e44ce883b105a 0x268c4468893112a) (w 0x182c7fa856f1952 0xf8a11ac6bd0bbe 0x10e420689f90fbe 0x3ff4305823509da))) (q (q (w 0x240c48f89231fea 0x150c38b87130e12 0xebe007891d0ade 0x1af41f2cb570c91) (w 0x19f451843f38aee 0xd3c1f9892307f3 0x248a1a7c359075e 0xd3c4818daf070e)) (q (w 0xd64007891d123e 0x9e41d789170d26 0x10f4211434f922a 0x273c0ac871107b2) (w 0xebc1a785d30fb6 0x3c13c89170d26 0x15dc48a83590626 0x3ff4757856884f3)))) (q (q (q (w 0x56438883b90832 0x245c1d786931b06 0xd1c491800f123a 0x1af429b8df0869f) (w 0xd3c0d290ff1886 0xd1c48f892316ae 0x15dc13c88c921a2 0xd64007891d0626)) (q (w 0x29bc48d4279922a 0x38aa13cc35904f2 0x2a84025889f04fe 0x7cc1b183071f6e) (w 0x246c5ab800d18da 0x1a545378a63059e 0x247c007891d09aa 0x383449183591d22))) (q (q (w 0x29bc1f2434784f2 0xd64748834711e2 0x9e470689230d7a 0x240c38b841a868f) (w 0x9e41ac8313068e 0xd1e23488c88627 0x39a13cc2790626 0x2e9406e43138a12)) (q (w 0x391a06ec5df12fa 0x252c1a7c36d137a 0xe1e199834e86b3 0x268c446843319ad) (w 0x15bc30585df0e82 0x287466543af8d7a 0x40241d784eb0a8a 0x177c35e856f2056))))) (q (q (q (q (w 0x113431d89c8875f 0xeba1ecc6bd09d2 0x70440443af8c16 0x175214ac2950bc6) (w 0x3c35c86b30cfe 0xfce3498bc287cb 0x11e2053c50d014d 0x2c2481543fb9eca)) (q (w 0x102e3dd833c8813 0xbc60ea834d05e1 0xebe1d7899f1951 0x10364378f6504a1) (w 0x23c2207c6511395 0x2b0c4784415944e 0x13a4061887e8833 0x106e2968bd08187))) (q (q (w 0x2c8c81944238d4e 0x462938010884b 0x23c2213c51b14f1 0x192c47840fb81f6) (w 0x10ae29e8c268853 0x1964164825b12b9 0x37242718e930716 0x1cdc4bd87c905ce)) (q (w 0x1d643ab875f14ba 0x2b8221cc19d0666 0x13ac39b443d8666 0x23c221cc7590872) (w 0x138c4bf42d385a6 0x196419344438d7e 0x184c678863688b7 0x11ae38788dc88cb)))) (q (q (q (w 0x23c20e4c1c911e1 0x258447842f585ea 0xbce17988f088eb 0x23c21a6c34d11e1) (w 0xbdc47840f581ea 0xbbe17788f085ef 0x23c207bc0f711e1 0x38447840e581ca)) (q (w 0x3a607488f081c3 0x23c2078c0f111e1 0x1a2447840fd81fa 0x11e634788f088ef) (w 0x23c2245c68d11e1 0xb3c47841cd839a 0xb4616888f0859f 0x23c21a4c34911e1))) (q (q (w 0x75447841cf839e 0x7660ec88f083ab 0x7820edc2db03b5 0xd7447841e185b6) (w 0xd6e1ad88f086bb 0x23c2249caa511e1 0x9d4478449596de 0x126657888f084eb)) (q (w 0x23c2263cc1711e1 0x3184478448f891e 0x133e5ee88f0899b 0x23c2268cc4111e1) (w 0xbe447844d399ca 0x13563cf88f085f3 0x23c226dc85b11e1 0x35b447844f39a7a))))))) (q (q (q (q (q (q (w 0x143663688f08a03 0x23c228ccc9911e1 0x3804478451d9c62 0x155e70788f08aa3) (w 0x23c22aece4d11e1 0x3b54478455f9bee 0xd8616d83608ad3 0x23c22bcce6111e1)) (q (w 0x3a9447845939d1a 0x16c672e88f08b57 0x23c22dbcedb11e1 0x3cfc47845bd9e8a) (w 0x170e7d088f08b83 0x23c22e3cc4711e1 0x312447845cb959e 0x17d685188f08bdf))) (q (q (w 0x23c22fbc87711e1 0x2f3c478460395fa 0x181e4b188f08c0b 0x23c230cc97911e1) (w 0xb6c849461f8e86 0x189e85488f08c43 0x23c2315cc3311e1 0x284c478463b942e)) (q (w 0x190684288f08c7f 0x23c2322cc0311e1 0x42f4478464994e6 0x194685a88f08c97) (w 0x23c2332cb1111e1 0x5f447846759e2e 0x1a0e35588f082fb 0x23c225cc2db0971)))) (q (q (q (w 0x162c4784689969a 0x59616d81648b17 0x23c2346cc6511e1 0x2cfc478468f8dca) (w 0x12f625e88f08d23 0x23c2187c30f11e1 0x23ac47843c98792 0x1ace47388f08d57)) (q (w 0x23c235fc6e911e1 0x21cc47846c791c6 0xab615688f08d97 0x23c236ecbf511e1) (w 0x4e447841d383a6 0x1b965cf88f08273 0x23c20f8c2db03e1 0xa3c478416f82de))) (q (q (w 0xb5616a88f0851f 0x23c216dcce311e1 0x2a6478f42f185e2 0x19645c546e9874e) (w 0x5600a801308e2 0x1c46497800f1255 0x277c3548d1121ed 0x193c4b5887d12da)) (q (w 0x1c1430986110e06 0x27a381c87b133a 0x2d2a04fc5390a66 0x220c416887b133a) (w 0x5d40b98c148e4f 0x5d60db82ea82e7 0x40841868cf12051 0x25f44c68f970c6a))))) (q (q (q (q (w 0x37fc441882d10fa 0x40c443d899d13e2 0x7f2396c6bd0d42 0x52c1838057042a) (w 0x1c44526893680af 0x116434583fa8e6f 0x12bc5d743fb8942 0x4fe196813e8e87)) (q (w 0x1d2e19b81c1174d 0x582079c0f302fd 0xea20b0ca5d12fa 0x1af47dd417f87d2) (w 0x82c11c8ab88753 0x3d3a105c1b7066e 0x8e63788b690bf2 0x2d141f4cf6b16ed))) (q (q (w 0x248a2fcc0d10246 0x30947b246f1949a 0x11642508f4f1c42 0x5643c382f48eaf) (w 0x197433682f482b3 0x19b629c89728cbb 0x3eda3adc0630e99 0x382c248437386e6)) (q (w 0x1da4408477b81de 0xd7407682f28ed3 0x1e3e21189328f0f 0x18623cfc0ed0285) (w 0xa1430747b1859e 0x1efe66884da8c1f 0x7e23edc5251ad1 0x15523f8c8f7024e)))) (q (q (q (w 0x1fc44e345558a62 0x2a345b984868fe3 0x148c30683bb12f6 0x17945a18b008c1b) (w 0x3f7c17447fd89d6 0x25f421242038406 0x221c3e5838510fa 0x138c2a744258d46)) (q (w 0x195c86948018a3e 0x144e2898d6a900b 0x14541ab81a71e1d 0x31f41b68d429013) (w 0x204634a8afe901b 0x2fda022c0451f09 0x3dc0b648198656 0x45c0a14085810a))) (q (q (w 0x117c1e740f780de 0xf3e34984a707e6 0xf5a1f9cd7b1121 0x27e222fc5330a72) (w 0x1c043c6864f0fba 0x964821481d8da6 0xf741e7425999e2 0x35c37443cf801e)) (q (w 0x8ee11f823a8dd3 0xd2a11fc1cd05dd 0x141c45586f307ee 0x2aac36e434b8d0e) (w 0x1b2c07a855716b2 0x141e7898bde87ef 0x155e4ba873103ad 0x101c30a85350821)))))) (q (q (q (q (q (w 0x232a208c99d12f6 0x26744c548298172 0x237a415c60b151a 0x3aec49746278c4e) (w 0x20ee25484af1276 0x20fe4598a4d1169 0x2dfa222c44502b9 0x155a421c0d100ce)) (q (w 0x1f2c3b087891e42 0x2f5462583aa90a3 0x8143eb84e714ca 0x2ec2288367051a) (w 0xe2c0eb833b0596 0x18c4218557070a 0x29ec3d38a8d16fe 0x4bc52e87c313ca))) (q (q (w 0x67417587af0ebe 0x8162078d568177 0x662207cdef0e01 0x21f44be88870f96) (w 0x330a0ccc88513ca 0xf5c212813f19e2 0x67c21a88010f32 0x267444387cb0d7a)) (q (w 0x1a8c44289e510f6 0x109608b8ff8833f 0x131a21ac0f11c2d 0x10d64ed84351926) (w 0xbca3afc70f05f1 0x1702429c47706ae 0x245c21a800d13b6 0x12ac14744358346)))) (q (q (q (w 0x170625e87be851f 0x1986330867705e5 0x1e7a0e7c1cf11bd 0x68c08b86ab009a) (w 0xbba026c917086a 0xbd221ac0ed1926 0x136a3cfc0e105a6 0x13448b81190f36)) (q (w 0x74e1a681d289b7 0x50a317cb8d0c5d 0x320401547bf8232 0x1994322802b8bee) (w 0xd5c33a80ed0346 0x2422fbc4db1246 0x137c37b816d0bfa 0x13c24f851b0a9a))) (q (q (w 0x45c442814313ca 0x754317800d0d3e 0x1d7c347867903b2 0x1e1c322865105f2) (w 0x11dc07681a30cca 0x13448b85f706ae 0xab20eac4db1246 0xb4c42942ad8e1e)) (q (w 0x76435f42d381c2 0xe5c647823085f3 0x32ac26381d3004e 0x191407b82d1001a) (w 0x7540d680ed0f0e 0xb4c1ab8477122e 0x36120e9c4db1246 0x30c48a41d58c5e))))) (q (q (q (q (w 0x324c3cd8396893f 0x74c0d182bd1246 0xab60d182ad009a 0x324c0d185510af1) (w 0x137c2a1871b01da 0x136e076863a898f 0x8fc00681171dbd 0x136a169c2d306ae)) (q (w 0x68c34e84c709be 0x62c0d681d4898f 0x3b416941ad898e 0x127c49141ad835a) (w 0xab42de81ad03ab 0x136026891703a6 0x6b6255869317f5 0xe841cd82d114b5))) (q (q (w 0x68c21a861903a7 0xb4e08c85c6855b 0x245c147804d1241 0xa3e5fd88de809b) (w 0x32041ff831d0121 0x8b42bc8163004e 0xbbc1568a950aa2 0x1ab435740918346)) (q (w 0x28540068abf1b7a 0x2440d1823f0c96 0x147416886e51466 0x68c01582ee82c7) (w 0x55c55385788057 0x12c435690cd07b6 0xac17c800d1b7a 0x147437282d102c6)))) (q (q (q (w 0x68c330871b1466 0x302a015d0ad0122 0x18fc0e4823f059e 0x55e01581b105de) (w 0x6c42ad87b10a31 0x186464040918122 0x8400682cf181e 0x2442498dbd028e)) (q (w 0xac0d882ef02ae 0x24623c86068057 0x18fc24284b5027a 0x2aa40a34157809a) (w 0xbbc01081571b7a 0x147438a81d282af 0x12d423c8b1882c7 0x12140b18157029a))) (q (q (w 0x68c01582ef009a 0x1340d8862a809b 0xae0768c930056 0x85a026c07311bd) (w 0xdf41f24073859e 0x246425988ad0d2a 0xaac317840882af 0x31ec48e86290a4a)) (q (w 0x68c0ab84e9001e 0x1f644e9846c82af 0x10cc75589df12fa 0x2ec420483bd113e) (w 0x1af4274844d15b2 0x35e4e480d70a4a 0x35c0b1c00f1239 0x1c5c48c8c7b0056))))))))) (q (q (q (q (q (q (q (q (w 0x21b400640d782ae 0x3c08c85891b62 0x74e48b81578956 0x36c206bc1a301ae) (w 0x85e255800f0226 0x74a11fc1a302ad 0x35e0d180d70de2 0x35c48a8d531245)) (q (w 0x35e06b891483a7 0x1ec458862f0e31 0x3bc23e814d09be 0x2fec4f2866b0346) (w 0x149476e891b114a 0x18a406b84b10d02 0xab60e985df0c16 0x6b422c81a30ef5))) (q (q (w 0x12c434082ad122e 0x3bc24841ad81ae 0x1c5c5da8c790cd6 0x1a04258893f0362) (w 0x29bc0e985df01ae 0x6b606b84b1035a 0x19ac2be8bfb1235 0x74c23d847d0746)) (q (w 0x3bc06b84b10d02 0x223441b86d709be 0x245a156c0d703a6 0x146c29b82d1955e) (w 0x6b4156899d2056 0x6b60e986bd01ae 0x35c156c0a91231 0x18bc6358a9c85f3)))) (q (q (q (w 0x8fc48b85250182 0x182c0d688df05f2 0x6b631480d703a6 0x31dc0ca8db901e5) (w 0x4540a688bb001a 0x3bc06081010222 0x12c434081a31ff2 0x3c06b80a91282)) (q (w 0x18a411f85d5122e 0x6b400780d71d0a 0x68c5018ff88183 0x30606080d70962) (w 0x30428d852505a1 0x35c00780a91282 0x9e412640c1835a 0x3060608c7a81af))) (q (q (w 0x237a079c0ef0e85 0xc3436941ad843e 0x87e2998ffa83a7 0xe2c1b3828d0f29) (w 0x8fe0878fd9070a 0x375c5dd81550df1 0x1d320aac46b0996 0x3c49b41eb83d6)) (q (w 0xc60cb8030849b 0x22d445f80b91165 0x2edc109883484f3 0x11d4183848b0c82) (w 0x3b416784cd0b8e 0x245c61089b68427 0x9e2168c4a90a86 0x2a1c03d82f98326))))) (q (q (q (q (w 0x3b40a384a9095e 0x1d344db430d8316 0xc3446f82d106fe 0x51c109865d036a) (w 0x3b42a1818b06f2 0x84e02f85f51246 0xb3c51984cf0019 0x1d409c82f885a3)) (q (w 0x44409e82d11556 0x62c1098119022a 0x150c74489da80eb 0x1d40a685f51246) (w 0x12cc41d80ed0316 0x1d40a1814d0202 0x62c2fa80ed1246 0x1d40cb891880eb))) (q (q (w 0x245a03ac18f1192 0x32cc29541159562 0x65c1988fd91456 0x50e25f84428273) (w 0x84e22b88011a95 0x1cda168c69b1cc5 0x2c7437842f98572 0xc7601590a4861b)) (q (w 0x376a1bec1a11729 0x4ac378437f8342 0xe1601586dc8257 0xbc216dc47905b5) (w 0x11e416a42f18916 0xe6e3fd86f085ab 0x1bc2155c1a70555 0xb3c33843a199be)))) (q (q (q (w 0xf96251825287b7 0x5f21ffc6951b49 0x97c12c417d8666 0x586199816084b3) (w 0x370212fc02b07ed 0xc4437843f78a4a 0x2ae27180aa8623 0x7d2204c6bd213d)) (q (w 0xeec20841f58342 0x5be22c816e8823 0x159a00ac0d30029 0x1f406240d38ade) (w 0x3162e988de80fb 0x237a158c2b111bd 0x72446f42b38566 0xa9615288de8393))) (q (q (w 0x237a15dc2bb11bd 0x174446f42bd857a 0x11ae2e788de886b 0x237a236c5c511bd) (w 0xafc46f44938b92 0xaa615488de857f 0x237a153c2a711bd 0x1e446f407b80f6)) (q (w 0x1de03b88de80f3 0x237a038c07111bd 0x85446f41cd839a 0x7b60f688de842b) (w 0x237a0f7c1ef11bd 0x74446f41cb8396 0x7ce0f988de83a3 0x237a10dc21b11bd)))))) (q (q (q (q (q (w 0x88446f42198432 0x87610e88de8443 0x77a0fec1ff03f9 0x7fc0ed41df83fe) (w 0x12d60ff85da83b7 0x175225fc1ff0bb1 0x7fc03f44c783fe 0x7fe199843880ff)) (q (w 0x16542c8824f03b5 0x10e65b685ba849f 0x19a2265c2bd0441 0xb3c34444db8cfe) (w 0x10e634c84388a33 0x154606284b31b0d 0x156e38984a70d71 0xc022b3c0c516c5))) (q (q (w 0x1964786457996da 0x155a2bec2e50b6a 0x16563e18759024e 0x28b22dac7131769) (w 0x4c17445bb8e26 0x13da2dec0d10262 0x1e427b40218042 0x351401c8fbc89ef)) (q (w 0x171e34d8fb28b8b 0xbda2e4c60305dd 0x269c39842f788f2 0x195412445cf9512) (w 0x6f4878846f0cb2 0x234c060890c8493 0x13a464345d1801e 0x854733800c8ba7)))) (q (q (q (w 0x10aa10ac079009a 0x1643fb442b894e 0x16621c8bbb079a 0x1cfc10c827f1349) (w 0x12405643cd83e6 0x38c0a340498162 0x176603c8f408bab 0x176e7da903d0295)) (q (w 0x322eac1110ba9 0x3d022fbc5db0e7e 0x30f41b185f71ab6 0x17de0d884af0baa) (w 0x3fe40a680231555 0x12bc0d88a3f01de 0x8c40a8800c8047 0x21c0fbc1f703f6))) (q (q (w 0x22c40b681670762 0x63406484810b7e 0x60c098868b0ae6 0xec48d86990356) (w 0x247448c8903007e 0x34b419484df122a 0x2dac55c86d7168a 0x35541dc85bd0ffa)) (q (w 0x53c22586551456 0x14c459387b5132a 0x1d8405c81091f4a 0x25ec443873d0ed6) (w 0x1844304902b18fa 0x8a43b18b4113e2 0x25f435e8abd0682 0x267429b8ceb10fa))))) (q (q (q (q (w 0xfe46486a310f6 0x63646c80a11195 0x121425c80a105f1 0x3d7430589230453) (w 0x25ec4ce803f031a 0xfe35180b910f6 0xc1c1b1867717d5 0x2db462881010602)) (q (w 0x12064ce897b0d32 0x13400644b9989e 0x17dc48c45bf8bb6 0x22144f287991732) (w 0x27c43088c7d1206 0x267467583411536 0x25f455e853710f6 0x248c35e86a310fa))) (q (q (w 0x176e05c89150142 0x114c7be83c3090d 0x2d0430887df0bb6 0x2af467589f10682) (w 0x21ec4be897b133a 0x1af429b86a310fa 0x2e448a80a11246 0x28448a403f807e)) (q (w 0xfe410803e8bb7 0x1f22fbc1d10435 0x474180407d8bbe 0x388419245fd83e6) (w 0xc9634d84591bbe 0x52c0a38e81152d 0x18ae43686198232 0xba606582cb05d1)))) (q (q (q (w 0xee01d80430261 0x31a021c07d1401 0x10d426d407d82a2 0x11741ff800c818f) (w 0x73436541518cf2 0x117603c904e87ff 0x11226dcdb31bbd 0x168c7db90b906de)) (q (w 0x2114433889f0b42 0x1ada31dc6bd0c16 0x78c2d343b18762 0x26742ce84d90a36) (w 0x11ea26cc60b151a 0x33fc63a42d985b2 0x39d22cec99d13d2 0x10d477d45a78842))) (q (q (w 0x3c40e682ee8c7f 0x1b2c0a8847e8c83 0x192e4088a3301ea 0x19468738df90019) (w 0x197607e8a8f0931 0xee428d8f3517bd 0xee63498ddf1c46 0x38ea2cec59d0f81)) (q (w 0x1164349811d1c4e 0x136a330c7070ff2 0x13c6ef44db88b2 0x2db427b46718096) (w 0xc1413981fc8ceb 0x9ce16b811b0f4a 0x882344c5cb0c95 0x5de180830702ee))))))) (q (q (q (q (q (q (w 0x5460a89041098d 0x8822c9c1cf0b25 0x2c5a347cb6d0926 0x98e1428fc504c6) (w 0xf5a142c32f17ed 0x35542f28aef109e 0x2db42368c048bcb 0xb3c0be8cc68d5b)) (q (w 0x20f409246af80ea 0x1ade0628782824b 0x3c220bbc1770359 0x1b4471282cb1fbe) (w 0x37ec23785eb09ca 0x1ebc546883d14f6 0xe941d387a70f5a 0x15bc0de8a6905d6))) (q (q (w 0x160a35fc6f1089a 0x17ac5df85eb0382 0x14942b841c1866e 0x2f5c0f683da8da3) (w 0x169c7c8434d869a 0x50427b800d178a 0x24120a0c04d00f2 0xbc0ed43db800a)) (q (w 0x17542ec85be83b7 0x95227bc4af0362 0x72e0e580870566 0xace02680790019) (w 0xaca2d3c2150295 0x72424a45bf85ae 0x44407084cc892b 0x7cc08e86aa8bab)))) (q (q (q (w 0x11dc1ad84948bb3 0x125603d8dc486b7 0x419236bc84907ad 0x25c1ef44c18982) (w 0x25e02480af0112 0x2b1236ec00511b1 0x10bc29546e58346 0x4e436b838a8a57)) (q (w 0x1e64218836906ca 0x221c3e58eef0a56 0x4e644289e50676 0x2d0214ec29d0ee1) (w 0x41c06c8f831ae2 0x372430e80150482 0x3ac40b0436581aa 0x65c09c4161850a))) (q (q (w 0x72e2ff81ca8273 0x3f9c86480510c71 0x14ac19d87ea80a3 0x221c3b081910ea6) (w 0x28921b4c88513ca 0x3b22218ccf305c6 0x541b446f78576 0xe7c15288f4802b)) (q (w 0xfd422342a58356 0x21c058841f04aa 0x2db44c485c686d3 0x2d5c21880dc873f) (w 0x247a06ec91f1236 0x35aa1fac6a70272 0x14ac687441f8342 0xc3a218c1911dde))))) (q (q (q (q (w 0x2dda187cc930c06 0x32c5a287331336 0x25d40998b1300c6 0x200429588870ec2) (w 0x171e353888513ca 0x171a37cc4eb19d1 0x25d429588010fd6 0x279437c88870ec2)) (q (w 0x171e0c886a7110a 0x99c13080331035 0xcd43b9813f1912 0x67462689c70546) (w 0x1d843e582991fca 0x22144f288870f12 0xce3538883105a 0x11c479184e70755))) (q (q (w 0x33c22889ab0596 0x277c443873d0006 0xeac238400390fa 0xa8e08c8474827f) (w 0x3ac21d5c3eb1d61 0x11c636d86d909da 0xeaa387c02b11a1 0x13a42e9880319ea)) (q (w 0x36da1d5c33312fa 0x208c32b82c9074a 0x174e0de896d1ffe 0x207a387c70f1215) (w 0x15f238cc28d066a 0x1dc006457d837a 0x69c4c3407180e2 0x27941628d8480ef)))) (q (q (q (w 0xf7a162c6a7110a 0x1a2c1d847378806 0x32c08385f88763 0x17e60c881350266) (w 0x6240c380b7029d 0x1f2049c3630126 0x8c4230811301be 0x107404c8087001a)) (q (w 0xd5c04b80af0162 0x24c05740978576 0x240c1ab82bb0dee 0x13a44918ced0272) (w 0x6843b3852d0a9e 0x34043178cb300f6 0x221c3b58543088e 0xcec48f887b133a))) (q (q (w 0x24e34f888513ca 0x248c1c880971205 0x14b42a784df09d2 0x10b4317807b0342) (w 0xf7420187991a02 0x3bbc44387cb0126 0x22144f2833b123e 0x24e48a88c90d3e)) (q (w 0x35477780151a65 0x221c39e8915123e 0x22144f2887d13be 0x24e04980158d4e) (w 0x2c415d83911205 0x1ec04481a10f32 0x154c216862f085e 0x1f2c4f2833b0a5a)))))) (q (q (q (q (q (w 0x232434f8887110a 0xf8448a891f002a 0x11ac0f040158126 0x25e00d89028127) (w 0x5404cc6290846 0x3407587be802b 0x17f418282d70566 0x72c48d40af8d36)) (q (w 0x65400d88b10e06 0xd4c491852d19da 0xd8c5dd8cb1093e 0x23240c58119015e) (w 0x240c34f887b133a 0x540c88015032e 0x35040da83688163 0x24a466c82151166))) (q (q (w 0x2e0c149839f032a 0xd5c4968c1f0562 0x65c4828d991776 0x41cc38289310c12) (w 0x150c26f854712ca 0x32c408c869b0316 0x10b424a40b786c6 0x14b40ca854d1166)) (q (w 0x65c4828bbb0562 0x62c08c80af016e 0x21f44b680151196 0x22144f2887b133a) (w 0x540c880b10d3e 0x21c63481fc802b 0x2c5418383750726 0x2e22057c677181a)))) (q (q (q (w 0x2bcc20f81b50192 0x93c1d183b50a2e 0xaac1bf80af0d0a 0x1a6c1ab81190342) (w 0x31ac3178636815f 0x10c446440b1923e 0x182c05880af016f 0x108c481891f123a)) (q (w 0x279443e88870ec2 0x1a9c441882d110a 0x248c34e8015097e 0x74c82440af8186) (w 0x33c0e98ca28273 0x312c7ef8f2305ca 0x182c0de85050dd2 0x2bc48f891d1236))) (q (q (w 0x25b44ef88870e7a 0x21ec4ce8a8d10fa 0x543538883105a 0xb1c1688a92815f) (w 0x184c82482e4819f 0x9545498705036a 0x17fc15b808706c6 0xd5c31e8d250466)) (q (w 0x366c45789031162 0x1cf429683f519da 0x279443d899d110e 0x53e367891f110a) (w 0x440c82986fd0539 0x1a9c08c814e830f 0x27944438761016e 0x247c00a86a7110a))))) (q (q (q (q (w 0xa05bc0af03aa 0x1ac3a287470fa2 0xba40ce85568007 0x61c3a680390006) (w 0x1d843e58299170a 0x20b444289e50f12 0x1cf437481bd1106 0x1a9c43e89df110e)) (q (w 0x18240f18f708007 0x27414d80b1162e 0x14b4354406b923e 0x1ac4588d2506c6) (w 0x6f448f81190346 0xcf42d4846480d7 0x178c32982c92092 0x3d545c582eb09c2))) (q (q (w 0x1ac46480d50e4a 0x248c001890306ae 0x247c48d80dd037a 0x1e2434e80b7096a) (w 0x21f44b688870e7a 0x220c416887b133a 0xe05780150d4e 0x1ae5ea82dd1455)) (q (w 0x3ac2001c0990005 0xbf204cc50b1ffe 0x10bc36b409d8592 0x1f1a057ce5914ee) (w 0x151401686d71b3a 0x247430580af0a52 0x139c2708921001e 0xdb406a819d013a)))) (q (q (q (w 0x18bc7a68044805b 0x31bc5d9832b10ca 0xdb47c084d90342 0x169c14a856f0a5a) (w 0x2474334891b0c16 0x19f425580c70232 0xb449088c9001e 0x28aa016c91f0d36)) (q (w 0xca41988a610e6e 0x95c194832b2212 0x1ada057cf811d1e 0xb449080b78d26) (w 0x229c66e8d30805b 0xe4206ec831109a 0x13d406e87ef0f96 0xb448a414f99b2))) (q (q (w 0x61e21a8b62805b 0x11647048d2f076e 0xb41288acd0946 0x248a016c4df1242) (w 0x10d435841899fda 0x13a448a41978cfe 0xb601681888397 0x74e0de8e1f15f1)) (q (w 0x2d020eac0ef11a5 0x33f414088a70e3a 0xcc41958bd51aa2 0x18aa0f0c19d1f02) (w 0x58c49041fd8956 0x139c27080ae842b 0x2be26f87070cfa 0x93e10a8c1d0059)))))))) (q (q (q (q (q (q (w 0x79439e80dd1455 0x6fc65d86e10406 0x26a206ecbd5037a 0x33141bd8d631d6a) (w 0x2f5406e8281192a 0x67405d83310656 0x13840f040bb837a 0x359c48a40dd89ce)) (q (w 0x16420dfc4df0192 0x36543378e3f03b6 0x20dc4ce80ce83b7 0x2fa457c811d00b6) (w 0x39c28d83a3001a 0x9442518e090d02 0x1a4c4988459159a 0x39e330825280b7))) (q (q (w 0x25d4165817f17d1 0x3c8411f87d90aae 0x1d643e181bd033a 0x16c3838fd30f02) (w 0x248410a824f037e 0x5fe26f802d1fda 0x12147b680e71195 0x137c2a1805b02fe)) (q (w 0x3fb4490824f037e 0x245202dc215005a 0x137c02d817f9cb6 0x128c073405b9242) (w 0x39c3b4892881cf 0x248412785431246 0x76a02dc05b1fda 0x1c1c33e85cd0be6)))) (q (q (q (w 0x3a3c115891b037f 0x76e26f867d0e0e 0x3760ed80dd11b1 0x138432680bb1191) (w 0x201a0edc62909ce 0x7860de8be90cb2 0x3a5c06ec1db01b9 0x354405f90e883b7)) (q (w 0x68446082971f02 0x2bc0ed894f02ae 0x16c27384e101ba 0x3fb44908215049e) (w 0x56c11c402d805a 0x24fc4948c2d09f2 0x3243ba81d280b7 0x359c70483a3076e))) (q (q (w 0x6fc22c82510946 0x19f43838e8f0456 0x8ac0df805b122a 0x16e383867d1d1e) (w 0x31459a8e3d124d 0x247433e870700b6 0x10846fc405b801e 0x2cd426384ff081a)) (q (w 0x353a057c4a3001e 0x250c14c860b0062 0x265c057851b0e12 0x3c48e8acd1ace) (w 0x24fa018c17f122a 0x33441dc40af9486 0x250c30582952066 0x38240c38a43015e))))) (q (q (q (q (w 0x3c48e84590946 0x2bc5408926815f 0xb343f7805b0062 0xc601684df0d9e) (w 0x146c1998081119d 0x2be04088d080b7 0x146c199805b0c86 0x2fc0e9891c817f)) (q (w 0x9446b383a30192 0x2fe199800f159a 0x8443c287c71c6d 0x29c459829700d2) (w 0x24a40de83cf07be 0x190c253842b0e26 0x29e05f89271196 0x1c4c17d83cf14d5))) (q (q (w 0x2fe72d89270856 0x159c06ec55b124d 0x29e05f80a7018a 0x2ba02dc05b1245) (w 0x2352057c51b0666 0x20446940bf8102 0xccc05780bf075a 0x14f429d8f650a36)) (q (w 0x9446b380c900b6 0x16e491800f159a 0x1c4446583871259 0x5fc49180a700b6) (w 0xc601684df0062 0x246202dc1d10439 0x206540802d805a 0x1a4c007800b04e5)))) (q (q (q (w 0xccc35e8562814f 0x15842b5818b0a36 0x1c4c1e783df0882 0x129c26f80af8856) (w 0x5fe702891e817f 0x61e46a836d11e5 0xccc0c3834f123d 0x179c4ce8c5683a3)) (q (w 0x17b404e81d38f82 0xa640c7836d1c6e 0x744469895101aa 0x74635e800f0aee) (w 0xccc0c3817f06b1 0x2524702895082ff 0x2fc00781d102fe 0x20449184ed09ca))) (q (q (w 0x55a05fc02d0062 0x2fe01680bf034a 0xea2057c4a7015d 0x1f0c4ce8a5d068a) (w 0x17b4723809d0f82 0x188446a818f06da 0xdb41b941578666 0x55c147838711a2)) (q (w 0x177c0e941578666 0xdb42f68e47013a 0x234c4a880d5031e 0x1a4c00786bd02ae) (w 0x27605784a70666 0x52c0a681171d29 0x2740d282170566 0x13b401684a7017e)))))) (q (q (q (q (q (w 0xc4040892309ca 0x56c27c402d89be 0xc661682390e1a 0x11645b48c7302d1) (w 0xb449040818942 0xb406d83f8805b 0x1a0447d8902813b 0x2bc0818904815f)) (q (w 0x13a448940af805a 0x31435c40bf9212 0xecc05f41178e2a 0x18a4016809d015e) (w 0x1bcc3398154813b 0x19f434983571d52 0x240c26f802d01b6 0x2fc48240af805a))) (q (q (w 0x128c057810301b7 0xe7204ec02d013a 0x131c35840af86ea 0x2474305840e8207) (w 0x2bc527839906c6 0x2e3433986bb0bba 0xd5c15586f30dea 0x247c33e870b001e)) (q (w 0x274481869309be 0x240a057c919005a 0x31ac54f4155805a 0x247c48e862f0c16) (w 0xe3c1ca858d06d2 0x131c1b18bbb0726 0x3c6688b63064a 0x944566851b1c12)))) (q (q (q (w 0x137c6b389970ce2 0x2d1c22c86930946 0x27648c809d02aa 0x382404e828f1ae5) (w 0x116456682510946 0x248a04ec69309be 0x29f446541558396 0x5d619b817482af)) (q (w 0x24620bfc28b0c6d 0x276057809d02aa 0x2482057c67f098d 0x14f41fd409d813a) (w 0x9c42fb41558a76 0x1e942dc83c5001a 0x15cc5b6843909f6 0x32720e5c46d0d36))) (q (q (w 0xac45dd41d18c26 0x74e0d582a517c2 0x27449081db8e2e 0x1ae20f2c02d1206) (w 0x1c5c0078a31015e 0x79449084a7015f 0x7960168903013a 0xf3c1ef84411e61)) (q (w 0x1c4c25384df0856 0x240c04e892103ca 0xf2c482402d805a 0xcbc19b8b40813b) (w 0x6741b68da683cb 0x2d3c791420381aa 0x2ada11fca5d13be 0xaca127c3330a22))))) (q (q (q (q (w 0x219414e40e381c6 0x2a4a128c60b09b2 0xaca129c2c713f6 0x37e0a5814701be) (w 0x44c65c82b30dc9 0x11840fa411381be 0x12a41e341f58b5e 0x2adc4e288ee84ab)) (q (w 0x41da138c33306da 0x14b4102428b96ca 0x81214ac1910c16 0xa52102c52d0322) (w 0x247c464891d01aa 0x2464251800f122a 0xa56490802d094e 0xec214dc4351659))) (q (q (w 0xc9207cccd101f2 0xa9600783b906c6 0x246c152811d07c9 0x3c48e8693051e) (w 0x240a152c921123e 0xa9448a8daf0406 0x232414a8693005a 0xa3c48d42039242)) (q (w 0x12141018923075e 0x247414a8693005a 0x80e48f8921001e 0xa541e989f71205) (w 0x80c48f800f123a 0xe4c03b42a59242 0xc947108b3b00aa 0x2c407c84591bbe)))) (q (q (q (w 0x14b481588a3105a 0x248c2a186931462 0x3c48e891f0c16 0x2dd455b40558cfe) (w 0x81203bc19d0666 0x240c02a891501aa 0x182c1d7891b00ee 0x2324007891d090a)) (q (w 0x80c1528923123e 0x15614a8921005a 0x32a40e0897d0c75 0xa3c48d8b570ade) (w 0x1a4c4f989230d7a 0x246448f800f123a 0x15414a8921005a 0x154540891880ef))) (q (q (w 0x9c449140b19242 0x2bc48180b101f3 0xa540168919123e 0x156490807700aa) (w 0x2c1c12881a11161 0x248c4f989190232 0x12ac3498485046a 0x30448182170566)) (q (w 0x247448f80c71236 0x154490802d001e 0x2be2ce838880ef 0x2c664b818b03f9) (w 0x3f6c48c8d9101f1 0x240c14c800f123a 0x15403b891f0182 0x2ac921005a)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,7933054781343073476661),(2,16980385985),(7,2040039),(8,563016480385064985),(10,7933054781343073214504),(11,4401592400135800361345715628654616),(12,3320792278522472734741),(13,12953002096),(14,66498889919009148279898245),(15,1153060609405583580),(16,968365190423847046),(17,123709353894041),(18,37782510954681564624494617),(21,12953264180),(22,118205553811509),(24,1139543211977138389),(25,2535600816101699329332411036409881),(29,1261046930004410375),(31,66528037494837),(33,534854476883409773871459901481),(34,2619698892536864374823),(35,130868802688602808906743815),(36,7674638256168252833927),(38,84121834545192),(40,517290349103961355002011551302903629463596),(41,13825794191),(42,131955824721973),(43,4990049712077822334516548802388118),(44,574474002033391397287658618920),(45,70126146939159054117806120),(46,1139547059529613432),(53,945817323322278859434092871724),(56,80274080735272),(57,127003861770292),(58,4362502177),(60,84121834528808),(61,84122371432488),(62,945858736152543379),(63,648593671881523241),(64,1139537714418999509),(65,6491064345282606353390486520332313),(66,8117414157132810461236),(70,77380587633869974691758132),(71,123708816695429),(72,1108002616389042228),(73,72846377589229610902921256),(74,136904298405940),(75,8121090112),(76,419248647505930095806747381927993737068585),(78,9445854467609890291776),(79,52231903109164),(80,139102516093015),(82,20273019115428641263709302696475721769),(83,136903627268137),(84,136904298897601),(85,4612172460519565484064),(87,4381532833944541188706565219549216),(88,616559124972302958442783973436),(90,28715161434176124608938005),(91,1139547611097391144),(92,8120885333),(93,11327886671258733973464501417341474782156974923796),(95,9298167925025503092800),(96,16711688345),(97,68727597703253),(98,136905372803112),(103,14094280837503514296371),(105,108209191496116877589159943),(107,75263933868855918030454837),(108,218254736023556),(109,9298167936027263213632),(110,75264524646607519407145044),(111,972865490711134248),(112,84122639949876),(113,959350843269783592),(114,10000425012),(115,9335174030110433665237),(116,117107988783156),(118,10268876852),(120,84122639835188),(121,134155519828121),(122,117108257234996),(123,7932820611758059298951),(125,14295408692),(126,117107988668468),(127,210014909112367),(129,633900564823282805945487097897),(134,140754468642868),(135,1441187618040913952),(137,7969961819876021706792),(138,117655864877081),(139,1121528812863496232),(143,116551789518869),(146,1607853794032132156),(147,10330568516987066195975),(149,436896998315261972),(156,115456991061158513630101548),(159,841897153395179037689869664260),(160,8486470636347233214504),(161,14020088499305101885472),(167,168798831427554317469128087318331340005408),(168,338961119019499213653508738547189206384681),(169,16443228326),(170,8449622218285445210325),(171,9298113859840010592280),(172,67103352950434544265363508),(174,9445872500154570506385),(175,851249054888763417),(176,567642165837541605569224058171043128639508),(177,2039910),(178,623988277804234894565006475317),(180,8523368657784918917252),(183,7859263318494461083700),(185,68727597178903),(186,11363757328498583478292),(187,9076843010648181899304),(188,864759302471450648),(189,16979640372),(190,73751042726502088359551037),(191,13577312605486631477265),(194,529896369865665727575628357657),(195,594257162650277812787380297752),(196,138544975192117),(198,5608368711287790272536),(203,1153058410315161640),(204,7646777934906346826828010339401760),(207,4612231007313848705041),(212,9187455935386055524416),(214,1044926384022028328),(217,1130522268155822230),(220,13909308957866978517030),(223,626472924403035518565576253481),(226,6247705145133200958469876819853316),(228,95118829191208),(229,1080990919531618344),(230,90718635196456),(231,125905154768936),(232,37783101327068511701778476),(233,140752589430824),(234,1035945022283628568),(235,14906410399175761272864),(236,125905155432500),(237,136904298733608),(238,8412152194057900466201),(239,1026915284114505769),(240,31133566480222945857052692),(242,1783494176009527342),(245,732949363769258257375692136484),(246,11745419304),(247,96218475716648),(248,1040449171868319797),(249,11208286248),(250,4990042280206309279019211041177745),(251,1040426083131023492),(252,1842001386330562566),(255,5699666614769359649473808560234516),(259,1441220604597854240),(260,633901773527669425848832401568),(261,114858873898860501151326246),(263,58337164770964471418699868),(265,520009945222611795616408059296799737085984),(266,983142),(268,792724804889280552),(269,1044931881714614312),(270,8560081975006121230376),(271,34156176249237137269407790),(272,1044931881714384936),(274,141303956250748),(276,9334737114967692730421),(284,9335137992516717682876),(285,1603336997245001773),(286,7139715218935050295962471324303392),(287,126034243351505879311917076),(288,1261054627055607827),(289,1540284404982276118),(291,33854018585800178959499308),(292,32644723786275775565864980),(293,544997684231782487),(294,136903559790678),(295,563000535318700057),(297,1720510307652845619),(298,1013428127551135879),(300,1720571877149515823),(303,8302025743848870977588),(305,911213334036886345598858813481),(308,63140865403075486146672815893079564334),(309,130870278536229392593764366),(310,9445818463007429484711),(311,12819341489),(313,9076834030386760695849),(314,136901815468084),(315,1139533865390080096),(316,1117010369560313872),(317,68725986992193),(318,4021678473083544305710),(321,8264825960890420961304),(322,1387177408666705940),(323,277325772619590373231521382449),(325,1040455223813529753),(329,1720437186572705854),(333,9445854497301805596712),(334,13577312605487772475409),(337,1108003718585065524),(339,97318524297256),(340,132503030849576),(341,17181450385),(342,136903493427296),(343,188022595969046),(345,84122438541352),(346,881497936505247464562423439365),(348,1139537163924217958),(349,106114751537192),(350,132504104607784),(351,132503030603816),(353,1098998720098902164),(354,307045703327864347361570029600),(359,1466420),(361,1108003717578432564),(362,990910679572586548),(364,74054823991683100345270404),(365,990910679573217332),(366,210014103650351),(367,562997786539630617),(368,1139533865389334624),(372,1387137824704372755),(374,12685000756),(375,103365100077108),(376,1031430429486719028),(377,1098981675118002228),(378,1098976176620339252),(379,7859159749997756579892),(380,1139537163924963430),(383,1860048775423967319),(384,12752044182),(388,1008922871139590228),(389,37783396479482237142155324),(390,436896998315573313),(391,125907034488884),(392,436896998315434016),(393,1099002018633785491),(395,130870721258093759498174490),(396,16711024704),(397,1121528813736173784),(398,84120961548340),(400,127008022872199),(401,114859759342613973703311405),(403,114859316620756203868667949),(412,68727597793372),(413,1585320401255964704),(415,4575067281746565644332),(416,210015110283311),(417,12953559214),(419,136904298897432),(420,139100906020916),(421,77380587534781988810170556),(422,1107991623889223720),(424,14020912673427523215380),(426,1139536064412590180),(429,139099831173160),(430,16980090932),(432,1135012671898640437),(434,3791562296360821858172042478981429019592024073),(441,4612194981816908103740),(446,972861642219069573),(447,84122707042437),(448,1153060608197492910),(450,950343644082241588),(451,4612194981814492110873),(454,4612194981816908365865),(456,14906410425564845744160),(461,12986944728738264948768),(464,53332153114649),(469,69288544858817991858380675735959748652),(470,4612194981816908365884),(473,16711688304),(484,1031441424602669108),(485,140754200207513),(486,31572491549344717417292860617721708576),(488,1720437186975457367),(491,224306412503116),(492,37783101291041913840508953),(493,1139534415010627648),(497,1783494178157273166),(500,119696643086577026762129440),(504,125358352932996),(505,11806461178467313885216),(507,15827743312241110491157),(508,140754468937944),(510,7969736621752241520786),(511,959350842195345448),(514,37783027504065619404734508),(515,210015110176847),(516,14094753692918695297071),(517,14905527693099577851948),(520,1860055372493676623),(522,959382182504931380),(523,77380440041898041254002840),(524,1098981675117879348),(525,207266062803009),(527,8117490733720175542417),(529,8120967233),(530,7969961830873352577159),(531,1004369244941246526),(532,123709488275508),(538,136904835899432),(542,4612100396326712680468),(543,68010194893611054184792209),(545,4612122919274396745760),(546,9445872508951267573905),(551,9335174023513430991036),(555,14094897806459651350560),(557,114859316620756205881958445),(558,7969952790685863157800),(559,27381194828),(561,1387176308752285716),(564,136904298897561),(565,132506789388328),(566,128108608659496),(568,63140865403075183620047479161483542572),(569,841829755485587614731245502468),(570,135252682129460),(571,16980549684),(572,16443416628),(573,990910679573102740),(575,73753072152125359902728340),(576,1860113646005968936),(577,9335174029560744943764),(581,16443547700),(583,1098976177224319028),(584,73752887684684622807072900),(585,132506789404712),(587,999917878962077846),(588,136900204724276),(590,1085491219684565185),(604,1040398040685010984),(606,125907034955828),(608,1860040528415645746),(609,972861642084778116),(611,1080992019110461481),(612,1270067325613334546),(613,8892375584755567099944),(614,9076897068137361604660),(615,73752444791660927054290996),(616,1031422181135917108),(617,1139529467276443700),(618,134698496589876),(621,74357424381469331945603206),(622,633899657944414607843815456943),(631,63140865380787426840692800519594786862),(632,9298023772455910957081),(633,139101174267956),(635,1013427027099983912),(637,1044962122311327879),(638,1441187618913386543),(639,77380587557302186171629781),(640,117109935161396),(641,1153060609606852813),(642,13578406981846893895725),(643,4501514517374651056198),(646,136901949448244),(649,7859236316688711581841),(652,117110606078004),(654,1121499673254854708),(656,1139540462594072628),(661,1585329197751590944),(664,188022595969049),(672,14094442994582252863550),(680,1121528813467148328),(682,103373488217656165558485017),(683,6491064339237534456891779808641030),(686,968358592548855860),(687,125906027847732),(690,1040450275608535175),(691,1121528812796551208),(692,1153058408234164276),(694,117108257235078),(696,12618036868861837647879),(698,75566940623003356736667826),(700,127006344921128),(702,567647818768660211167033975728876330328105),(703,77380587606836832525320352),(707,999917878962176135),(708,972895727750684807),(709,75264044945690457300566068),(713,125904013918248),(714,1029992409220328449805249617938),(715,14362288213),(725,136903493189684),(726,3209972179399069605907),(728,1139543212245655604),(729,1121531562716471449),(730,1121531563320549589),(731,9187523500929902125108),(733,1121530463808921815),(734,93097618525725993520513029),(735,98416559464488),(736,1031442525120921652),(737,8117526774614707970100),(738,7261795915662864304941758050148359),(739,37783396483983087184977945),(740,103365099962420),(741,125904350126132),(743,122416283436329223074136068),(744,136896043286552),(745,567642165817259196268135861526082007449641),(746,9076897068137562923060),(747,127005539745855),(748,118206560108584),(749,139096341798996),(754,419248647526212509642303481267949611925510),(759,1139548705977974836),(760,37480722248663321169739820),(762,16979796020),(764,7140101456227307321090841818374152),(766,118210251776040),(768,15504023604),(769,10000318516),(770,44734867556757390949580852),(771,1108019658819272756),(774,15237519568273341603919),(775,13577312601638340780073),(780,972895727750684804),(782,11363577191111498047513),(783,127005338288180),(787,125906698272808),(791,131951059804241),(792,89464237186544165800058885),(799,136904567357480),(800,846760851511083048),(801,1121528813736173783),(802,139099228020788),(803,1153058410315260133),(804,16980287540),(805,9187451443335125827636),(808,74356907868130566590316676),(813,1927607717301207090),(814,1121514519010517044),(815,76473450434699700238286993),(818,16979746868),(822,33854018585813373099032620),(824,9076770979996406718599),(826,8523364120095532040232),(833,140754200231988),(836,9187509991783575789620),(838,1121520016703365172),(839,1085494515601571880),(840,8117553797861739757620),(852,115465550363939856924000292),(853,118208641286196),(854,127008962560040),(855,6490975234153730596468206248296489),(857,116009483796532),(859,1139547611433148456),(860,140754200363224),(863,255046176679849913798575333396),(864,563009331411771440),(867,1107994920008982580),(868,309514329740872973494287368224),(869,117108995465268),(870,963886881375723584),(872,12618036870511105089543),(873,210014103388219),(875,34155475169369098644045873),(878,1013416029232005144),(879,1117010369560707136),(881,1139529467276443801),(883,14295769140),(886,68727597809758),(887,13909353997715435724841),(888,8322211925),(891,869299194304798760),(892,12987070839973862809632),(903,1026875694917255192),(904,116556286443604),(908,4612230989719447871520),(915,1697925786579361840),(916,216055242866692),(917,175926223011872),(918,563016481458995308),(919,213858904293420),(920,222652312633348),(921,224851335888900),(922,66524816048145),(924,63475689939775532546818195),(925,37782658519626953905217568),(926,3547445),(927,12751806599),(928,14020088513050473963612),(932,3252489),(933,4612194981816908029997),(935,9150233644883486449689),(936,3547409),(938,10920927381589449711621),(939,76473634920157584555679894),(941,4464328261162229768199),(942,1035945576267456614),(944,3547417),(946,3318043),(948,626472924403035514162496675893),(949,3547423),(951,3252517),(956,3252519),(958,13209409044479287631951),(959,1720563084278030401),(964,3547433),(965,1026937271394009175),(966,216057927548972),(967,1008923972396040257),(968,115464480452784681483092044),(969,544997683829071889),(970,224854020571180),(971,4575224926977527496780),(972,222657145061452),(975,1098968479300739124),(977,14647120165776485146642),(978,14429765779),(980,29319919505397767626555414),(981,15101075568),(985,224307217989731),(986,1540282755445891091),(987,16980353120),(988,74357793388417197140197542),(990,15089995133836673368108),(997,3547457),(998,15238595925285077114912),(999,609136020865042665328319078550),(1001,3252549),(1002,563017030140862529),(1003,3318085),(1005,37783101291041914176069664),(1007,3252551),(1008,3318087),(1010,1878068121400131634),(1011,1441214007527940121),(1012,115465919339359775612452942),(1014,3318097),(1016,58491711198744486430295590488705859609),(1018,15237506057473787895815),(1021,12987070831177568526368),(1024,1585335794821455904),(1026,13134536681430517702677),(1028,1139527816666292357),(1029,1035890043212275760),(1030,562997786539687968),(1031,15385071001762416197637),(1032,136904768684084),(1033,1153060608197533870),(1035,107605761626495690282967060),(1036,1387144423317872660),(1038,7748766866912326890258617304727596),(1040,66528037625943),(1044,954846692007141400),(1045,1860048775423705126),(1046,3481969),(1047,13577312605488041173069),(1049,762589200042650530363560067078),(1052,1878069770868924493),(1055,1139528367697166352),(1057,18135842833758628912242693),(1059,3449191),(1061,4612194981816908087334),(1064,8782538393676266190182704407060498),(1071,4612194980714644938793),(1078,972865490711134341),(1080,1860053722890649650),(1087,68727597662268),(1092,206725099487356),(1093,67103352950413652806238343),(1096,544971293200973856),(1099,31133160660864922755940356),(1101,66524816048160),(1140,7748727257364504737702727167656012),(1148,3449113),(1202,210015110283326),(1204,14021056788617746849869),(1206,3416421),(1208,1121520016569286852),(1209,33854018585804027250196524),(1210,10330415394599735599109),(1213,3383639),(1214,3416445),(1218,37783433323428041827393568),(1222,68727597793340),(1223,8117549265121833009292),(1226,1540282755446104086),(1227,14295408774),(1230,3383679),(1239,121508719468665),(1242,119305065365528),(1244,119305065463832),(1247,2629753),(1248,2891897),(1249,28413151353713248545480726),(1252,4612194978517433884692),(1254,36876406926330942429200416),(1255,9335174030110970544343),(1258,119307280056404),(1259,37783433282875301464145940),(1260,1855536379099480096),(1261,119307280056406),(1262,7464206541841105018671076584259600),(1263,3416405),(1264,29319919527918515348176916),(1265,103911969529888),(1266,3514721),(1267,29319919527907518755242016),(1272,210015110414430),(1273,1139547611433017560),(1274,37783433354950489835978772),(1275,508963389251788841),(1278,1153060608667197628),(1279,972894628239057032),(1282,1878069770869030957),(1283,1711436585126076507),(1285,544971293200875552),(1286,562997786539589664),(1287,4501500985682430394400),(1292,4612100385331395133472),(1293,3137905),(1295,1720443783642538031),(1296,9150274193224595308596),(1301,3320765255823988736044),(1305,16712114228),(1307,106390084249001693230407705),(1309,14647975849153043570705),(1311,123709353918617),(1312,42540427881791579993145869290943520917),(1315,544997681681211417),(1316,122608030015634),(1317,4464621008333893271569),(1318,16979255381),(1320,13208377720165559361615),(1321,10330352335408188260359),(1327,1153060607593439420),(1339,4058707070319363227680),(1343,88520954478656),(1344,139104932864215),(1346,3088705),(1348,1824004580007124998),(1350,3383655),(1352,14161330326),(1353,210013029646387),(1357,222105241501740),(1358,4612194985664729186352),(1360,4612194981816908103728),(1361,37783101291024319976439840),(1365,10268893316),(1366,1153058410180911257),(1367,122060220833945),(1368,66526292484121),(1370,10268876934),(1372,208915598770236),(1373,563009333357953084),(1374,14020088513050473570349),(1376,9445872508951535780027),(1378,972865490711019653),(1379,14942425702990713929806),(1380,1540284404713799750),(1381,3579082729299831734292),(1384,33854018585810625662386222),(1385,37783433323410446352719904),(1386,3449175),(1387,50033618067481),(1389,136903762026582),(1391,1720437186975481921),(1396,1445708812538994720),(1397,4612100396326712680473),(1402,562997786539589657),(1404,13134545706772720951337),(1405,4501442454832206561312),(1409,73750083410241861267726360),(1413,13134568224772871299149),(1415,3514711),(1417,544953148775776276),(1418,1107991623152009366),(1420,134153036267572),(1424,1531278304836354068),(1426,114852564963774553303449646),(1427,1540282755446259737),(1429,29319919527907518889558048),(1432,37783433354935644885319712),(1435,14020088513050473668653),(1438,1153058410315186260),(1440,217707194990636),(1442,218254266122244),(1449,4501514520122959978537),(1451,131956697178221),(1455,108210667235642776568061984),(1456,188023132839961),(1457,136904768676053),(1458,1040455223410811033),(1459,122603936096318),(1460,1139534415213011077),(1461,1711436586065436741),(1462,15503515688),(1464,141303956250688),(1467,217709342736460),(1470,126035128835757662777286697),(1472,15385147558008749203492),(1478,79172421296209),(1480,193520556703769),(1481,1441187618913329169),(1483,9335178533710396661980),(1484,114860939934234693262360653),(1485,7674638263316085088398),(1493,14161526950),(1496,1720442135448969310),(1498,1153058410315129045),(1499,12886466733),(1501,12953575596),(1502,117657945956485),(1506,118761685827731),(1507,118207634522244),(1509,1787975236655292420),(1513,131957435981998),(1514,4095641104608263618604),(1521,1657386792527913008),(1522,14094924823110016024646),(1528,138552827412575),(1540,127006345150639),(1544,871611341558262914637088686096),(1545,1153027620096704657),(1546,68727597678654),(1551,1080990368634101844),(1553,1035945576267300947),(1554,9076811514592278274198),(1557,1720442135448633391),(1558,1139534415213011092),(1563,127005539614855),(1566,210015110225982),(1570,135255970693295),(1573,1612349146651205670),(1577,1387137825576951828),(1578,1080943079768596521),(1580,1612345298226036774),(1581,1441187619047546897),(1582,562997787680579609),(1583,616562147286739384133644460053),(1587,139104932765792),(1592,134704470204557),(1593,139102718173331),(1594,1860048775423770686),(1598,210015110225985),(1599,66524815949856),(1605,1711436585461653564),(1608,4612122918174616682528),(1609,12953559092),(1610,1819489987478298665),(1613,210013029670971),(1615,66796730625444760787353622),(1618,544997681681211424),(1620,1711436585461653596),(1622,869291495843684413),(1624,210013231210558),(1625,1837530776884428881),(1627,210014103674971),(1635,11806425149670160670752),(1636,2361457992901419450412),(1639,1531274456948449300),(1640,14429642884),(1641,4612122919274463871008),(1642,436899197338763296),(1644,4575211414528975290444),(1647,563003285574426649),(1653,25636356155),(1654,25636380731),(1655,14647975849153043628057),(1656,210014908588079),(1659,66498890031626630177390724),(1660,210013029539887),(1661,66498890031626629103747220),(1665,13134969046239419998249),(1666,193520556802073),(1667,66526963793945),(1670,16175079617),(1675,13134568224769045602309),(1676,4132476041012858945552),(1678,3099395315889445421062),(1680,2324523968508660645906),(1681,563000535318749216),(1683,1612345298024325127),(1684,1612345298225864751),(1685,10330559509787811454981),(1689,544953148775759880),(1692,1639378441399312433),(1693,1603340847884836932),(1696,1603336998922854436),(1698,1612345298225651719),(1699,9003002018100078477460),(1702,9335151509363248971948),(1704,60479649620016),(1707,29319919527918515347783700),(1708,15034212557),(1710,563003285909766176),(1712,8117540287059971874949),(1713,222657614962764),(1714,217709812637772),(1722,130307430326404),(1723,1468220762757849127),(1726,14020088513050138124341),(1732,4612194984565821653040),(1733,4612122914324513988633),(1735,139104932864216),(1745,9999646744),(1748,29319919527919614859411478),(1759,309514329740872988338164072470),(1772,1139547611433148645),(1791,68727597809726),(1795,9003002018649834406021),(1798,139104932864213),(1806,9335065929974743187604),(1808,9076770979996205965462),(1818,9150611986834805940249),(1819,175926222913561),(1825,12987016787982039588881),(1826,563016481458937918),(1827,175926223011865),(1839,1117020816129425449),(1845,1013428673683046548),(1846,9335137994716412084412),(1849,123160269398222),(1857,12987016787981905371153),(1867,1121528813736091801),(1869,127006345150630),(1870,4612172460519766794272),(1872,108209708004949294739423238),(1875,4612181467719021535264),(1878,762589200042650530362150666244),(1880,33853944789819433645621292),(1881,1013431976379072665),(1884,596759038729728526199278665860),(1888,4612231016111485452324),(1900,14093875484396838723671),(1902,1720443784515035223),(1904,1720437186975424577),(1905,103366625956788304536084501),(1906,15238051027667611533399),(1909,136905574121688),(1912,1153058409375604949),(1913,1459226208289464324),(1918,9445746396616225054880),(1920,12986944727638753157145),(1930,8449622214436684710036),(1933,83572547723273),(1935,11363649242107861958661),(1936,10920936384940078211079),(1947,9335174032859749687509),(1949,210013029638203),(1950,869299194305052825),(1958,1657386790648406055),(1959,1139534415213011140),(1963,11363649248705133256724),(1965,210014103625815),(1966,1720563081526566937),(1971,123709689569425),(1973,1585320401457225760),(1977,9482747966750479745108),(1984,53330676514869),(1986,2140029502325107515398),(1995,1697924137312157775),(1996,391859901187923993),(2002,188022327492633),(2005,563016480385065022),(2011,1720443784716410942),(2018,13577366650333441073200),(2021,66524815949849),(2025,1032519373351505834276999733268),(2032,4612122914324849532953),(2033,37782252628212986168188974),(2038,68725986828341),(2039,162179173105668),(2042,13245325257006199382081),(2045,34156176249234388490338350),(2046,4612194981816908169281),(2049,4612194981814492168240),(2050,945823066051981443245023903788),(2052,1720442134777831503),(2053,563016478237302809),(2056,13134536697925339521029),(2059,210014103412795),(2063,11806425149670295044137),(2066,1842020078028251140),(2069,1720443784716410974),(2072,13909408048608216727629),(2073,222105711403052),(2080,1031445275444158597),(2082,1860048775423967270),(2084,4575080794195117850668),(2085,9482743478550726713533),(2088,11363487112520941248532),(2091,9150539871515333632025),(2102,210015110160455),(2103,14020088513049668321325),(2107,15101305038),(2118,1819489987679658030),(2120,1603338098971279396),(2122,14020088513049668362285),(2126,13134644792563807584292),(2128,10330320810210796642311),(2134,16979755060),(2140,14094969864054763257903),(2143,10201260055),(2154,1657386792527601711),(2157,562997787881906201),(2158,831929559901757939104627564577),(2160,123153691451445),(2162,1603372184301789285),(2163,1107994921686679684),(2166,37782363340203724858834988),(2173,3579082729299831341076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac413833b0175 0x1de12481e1047e 0xc6205dc333030d 0x248402a80c78c52) (w 0x3f843b4892281f3 0x93c4914187922a 0x173425189cf0383 0x190c48c4187830e)) (q (w 0x248a0c3c8c9030e 0x2dc0f0c9151fc2 0x31406e41fd8ace 0x159c05b892315d6) (w 0x15205bc8c903fa 0x376490854301ce 0x40cc3c08f210e61 0x28645c080d10196))) (q (q (w 0x1cec19986bd13ae 0x247448d8923037a 0x2dc0c3800f01ba 0x674016892100aa) (w 0x35403b40dd81f2 0x1b3c48e891b122a 0x2dc0c38629001e 0x674016892100aa)) (q (w 0x3e40f080f901ba 0x39c490407781ba 0x70402a803100aa 0x111206ec0f9005a) (w 0x3f4a073c4a70e0e 0xa5c10887810f6e 0x3540738f1b1162 0x246448d8915037a)))) (q (q (q (w 0x70438380b7030e 0x248402a807701ba 0x1de46480f9005a 0xfe205bc0c11205) (w 0x2da06ec4ab0e0e 0x1f3a073c0dd0312 0x1c4c08c8aad0cc6 0x12ac349800f1212)) (q (w 0x46405840c18182 0x30406e89230666 0x248402a807701ce 0x188c02c402d805a) (w 0x2db43dc85b90456 0x1562b9846d0d32 0x149427184eb0149 0x2b542aa40598d7a))) (q (q (w 0x7a42d140778ec2 0x9a44468a8d0fea 0x3e92052cb770ef2 0x2c681588a115aa) (w 0x1af41dd85350a0d 0x22844238d288183 0x149476e80a51b12 0x15bc2ef860b0d7a)) (q (w 0x14dc05840a58182 0x7fc09740b1889a 0x183421789d881bb 0x2db423685b881cf) (w 0x66c85040f98ae6 0x2f5419b906e830f 0x62635e8edd19da 0x22940ba82852009))))) (q (q (q (q (w 0x139440a8b0f0e7a 0x14dc4e18fa509da 0x35422681090d7a 0x3760ce80dc82eb) (w 0x1b447b58d1d15f1 0x214440a88311082 0x67406580d5037a 0x16636a80588383)) (q (w 0x2db418385bf02ed 0x16a0f0c6990926 0x6f41d5405b88d6 0x1b24413825b051a) (w 0x13a41cd8b2b13ce 0xaca0f4c6f10666 0x37c4ff81118222 0x7fe25781a503fb))) (q (q (w 0x21c5cd80490135 0x5b40b28361048a 0x26e1e589148093 0x24520b2c1bb1085) (w 0x1ec4ff41bb9c1a 0x18bc4e6407b835e 0x1bcc0c581a70d76 0xd5c28a870b0afe)) (q (w 0x245c48c89230a4a 0x248448181630d02 0x245c3788915005a 0x390c41f41af805a) (w 0x149417f82ab104a 0x80e00782f90e16 0x53a0d7c1af123d 0x20942a78f6b15ae)))) (q (q (q (w 0x14940ce86f105fe 0x8720a7c1631232 0x81621a8381054e 0x248448b814f035d) (w 0x286c770414f805a 0x68430588b1053a 0x31cc07782b3029a 0x58c37889b51192)) (q (w 0x53c48c8921122e 0x53649181af005a 0x53410a89f71231 0x8f42a7414d835e) (w 0x6be3788914829f 0x5340168217922e 0x544775414d923e 0x8220a8c0ef001e))) (q (q (w 0x812104c34b02b6 0x25c4224858f00e2 0x7c77e856b0a06 0x56c0f786670cd6) (w 0x82422788130536 0x12b463987090a1e 0x290200fc483132e 0x1c24287844f09fe)) (q (w 0x1a5479b84c7095a 0x248c00f8483001e 0x1bc448a8921029a 0x245a00fc02d122e) (w 0x17c1104071805a 0x246c0f1812d086a 0xf5c05285a303f2 0x90c0c8852b0caa)))))) (q (q (q (q (q (w 0x211c09090bf0912 0x227c4be8b990da2 0x22944f285250d7a 0x229c3b088a115aa) (w 0x22c415d860b1dba 0x3b7445289e51c86 0x246430585251206 0x7c0388921042a)) (q (w 0x296292807080bf 0x1c8448d8695032d 0xccc1bc86cf075a 0x7c49080a5042a) (w 0x17e48f891900be 0x179441983bb1dc5 0x1fc4271854b0c1e 0x1b6436d87b50ae2))) (q (q (w 0x2b5441689e5157a 0x22943b0873d12fa 0x229c44f88a11146 0x29629286bd2056) (w 0x64407380590fb5 0x1494052832f066e 0x17c038801f042a 0x232202fc91f1232)) (q (w 0x2de7f680a5816e 0x17c48c801f1242 0x39e0a8847c80bf 0xfc2096c4350d71) (w 0x2ed433589711c0e 0x1a040d587170ad6 0x1c5c0968509095a 0x248402f8903095a)))) (q (q (q (w 0xdac1b38044825b 0x1d2c7fe83731096 0xb449b863f126a 0xb7c1998921001e) (w 0x248402f84ad025a 0x17c4908347003e 0x17c0548902825b 0xe1c10a414d9242)) (q (w 0x231a0a6c01f029a 0x1a04054815181e6 0x234c0ea80e682b7 0x56a073c681001e) (w 0x53407384690176 0x2484256801f025a 0x243a05dc05f0a12 0x3cc46a40a98152))) (q (q (w 0x1a0400f80a905be 0x2ec49c892100be 0xf6448a40a9805a 0x2a448a40bb9232) (w 0x39e0ed890c8153 0x248403880b102c5 0x294054c0a9003e 0x26e431f40f39242)) (q (w 0xccc2a180d71236 0x7c02f80f30152 0x400c10a405f9242 0x3cc14c801f0666) (w 0x105a00fc91f00be 0x314090802d0d2a 0x244a02fc921003e 0x17a054c7070e2a))))) (q (q (q (q (w 0x17e00f892116e2 0x248408b84ad1229 0x3bc448240d7803e 0x31402f871301ae) (w 0x12da02fc921003e 0x119c090811703a6 0x240c490801f005a 0x1a5412940d780be)) (q (w 0x4042cd899d10e2 0x2b2c29281850ffe 0x243435e846f21f6 0x1c4c38a80bf1212) (w 0x1bc422680d501ae 0x3c016805f149a 0x17e038801f1242 0x7c06286951679))) (q (q (w 0x3e6402f40bf9242 0x7c11280bf00e2 0xb7c03840bf9242 0x17e05f805f01af) (w 0x22941c59009050d 0x123440a8b0f0f96 0x34406588970f52 0x13ac22186bd01ba)) (q (w 0x941b383331922 0x2ba40eb40258a4a 0x6fa05fc3d70e62 0x1c1c28a89fd06be) (w 0x37600f85f31242 0x31e49080c7003d 0x37602f80dd1235 0x42c2759025017d)))) (q (q (q (w 0x32442218165020a 0x14940ce8333004a 0x16b47e98594804b 0x3740de81c10a2a) (w 0x854490801f0e0e 0x17c0638525033a 0x18a4012892300e2 0x1c410a805f003e)) (q (w 0x319c4904025818e 0x35c0634025804a 0x1fca012c0251246 0x10ec19783370e5e) (w 0x185c30a8d8b07ce 0x1af44fa89e10336 0x35418884e9030a 0x243448286f1089a))) (q (q (w 0x1494012800f005a 0x7c31483b300e2 0x7a448a40bf9242 0x18a429280bf033a) (w 0x94038805f003e 0x29341ed8276817f 0x24340ba890481af 0x7c314800f0766)) (q (w 0x35c491892100be 0x940168071017e 0x2fe86d86f080bf 0x1c405f80251229) (w 0x297c371402580be 0x1c1c7c083290a2a 0x17e49084b1003e 0x272038c0251191))))))) (q (q (q (q (q (q (w 0xecc038805f0152 0x248c490801f0c52 0x24540128921016e 0x26e04d88c880bf) (w 0x9402f89190e26 0x1532012c01f1242 0x31a02fc54f21ba 0x245c01286f121c2)) (q (w 0x317c35f409d805a 0x12cc226831b1236 0x7c49080710aa2 0x1bc40638333013a) (w 0x8540168917004a 0x184429486fe803f 0xb634c80f8804b 0x255202ac1cb00a9))) (q (q (w 0x1448340718572 0x2a61c78152813b 0x33ac1b78171062d 0x2674443832f0592) (w 0x24c205bc6bd10f6 0x1142d140bf87b6 0x1e6420540458b42 0x27604e893c818f)) (q (w 0x37604e8c2d017d 0x265c70380a919f5 0x1164284856502d2 0x2a63d281ab0942) (w 0x3ce09a81730261 0x1a6c5b48cd10ead 0x7446678a2a81f3 0x1e5422f86ed0c22)))) (q (q (q (w 0x632082c01f050a 0x19dc19041178172 0x132c10d802109f6 0x865b68493057a) (w 0x138c203826715a1 0x2e445cc89f112ca 0x25f435e852d1a0a 0x279443d899d10fa)) (q (w 0x4b600f86a3110a 0x53642e8d650fd1 0x2261ef80890091 0x11f20a9c3311c8d) (w 0x1164250847b18e2 0x46c16b8b1482b7 0x116c56441638d36 0x412c15541658d7a))) (q (q (w 0xd8c2a1869d0dee 0x18e46598cb11162 0x17c46b18e43053e 0x279443d899d0c52) (w 0x1a9c441882d110a 0x1e743ca8a9b003e 0x10cc5c841718f1a 0x1a9c44289e502e2)) (q (w 0x48c0234171803e 0x33b40b841738252 0x7c353887b133a 0x24fc002894e82e3) (w 0x5d4016891c82eb 0x5d402a891c830b 0x1b4a0b8c1710c52 0x14b416e418d86de))))) (q (q (q (q (w 0x7c353887b133a 0x5d20cbc1710c26 0x6143128bd30d5a 0x18a40b88257032e) (w 0x3fec659863882e3 0x6162bd87e482eb 0x3ab40c88107025d 0x1d8482482eb0386)) (q (w 0x7c35388870e7a 0x21ec4ce8ced032f 0x6fe00f86a702e2 0x61c1f7803d0145) (w 0xa7c0cd8e8300c2 0x1d845158cb302ea 0x22144f288870ea2 0x1e543538883105a))) (q (q (w 0x60a051c78d0f3a 0x41c09984c5006a 0x28c28f81911a0a 0x1dac3b08a9b0e62) (w 0x1a9c44289e5110e 0x3440658ced0147 0x21ec4ce8611037e 0x41e00f86a702e2)) (q (w 0x1cf417382c9032d 0x5d600f86a7110e 0x3a0c14f857b0c69 0x2d466c87a10fca) (w 0xb9437f851f1ac6 0x21f405182c90d8a 0x354441882d105e 0x4e40ba80cb01a2)))) (q (q (q (w 0x221c39e888513ca 0x7c353887b133a 0x390c18a89dc8147 0x14a42178293004a) (w 0x21ec4ce81070146 0x220c416888513ca 0x960b8801f0d4e 0x3c7c407821f1525)) (q (w 0x267443e88870e7a 0x28e00f86a710f6 0x1d8409780371a65 0x246201bc6a7110e) (w 0x41e49180b5800a 0x3640c080350265 0x21f40c282e48273 0x24620bac8870e7a))) (q (q (w 0x24ca06ec92301ba 0x35406e409d813a 0x9408340dd8192 0x41e21b817e804b) (w 0x194c3dd833d05cd 0xa4c6158cb10f32 0x21ec4ce88870e7a 0x152415a417f844e)) (q (w 0x3c7c32986570dfe 0x25b4443873d0ec2 0x1a9c43d899d10fa 0xdc0364181803e) (w 0x35942a487491a66 0xb9c3de8cb280db 0x1b437f86530d86 0x5fc12d86370302)))))) (q (q (q (q (q (w 0x21ec4ce88870e7a 0x184c083882f044e 0x7c3538883105a 0x10401e826a80db) (w 0xe401a826a807b 0xb1469c803d0266 0xd635388870ec2 0x3d3431b825d008d)) (q (w 0xd409481230a92 0x21540fc87df077e 0x1e641eb8b770b02 0x32c438280190c9e) (w 0x25b444382931856 0x20bc43d899d10fa 0x1a9c441882d0c26 0x53a01ac0d5003e))) (q (q (w 0xefc0ba86fb02e6 0x1f7c3d18805067a 0x2ddc00c87bb03f2 0x25b4443879907ae) (w 0x1a9c44289e510fa 0x32dc06580d5003e 0x96c31a8637085e 0x1b401a826104ca)) (q (w 0x20b443d899d105e 0x89c00f86a71106 0x2c2c31940198c26 0x20b443e896d0bc2) (w 0x14e406340359106 0x1a9c443873d05ce 0x1c1401a80dd003e 0xdc4329864f0d86)))) (q (q (q (w 0x89c309801901fe 0x21ec4ce8171004a 0x66481801f0d4e 0x246a012c423003d) (w 0x28c06c402d805a 0x1d84097802d06da 0x221c39e8819123a 0x1844304801f0d4e)) (q (w 0xf60408918806b 0x118a01ac18f0069 0xdb406c87010026 0x1cf43b0812f1a66) (w 0x1a9c43d899d110e 0x2d0401a818f003e 0x1a9c443873d1032 0x132409c4013803e))) (q (q (w 0xb8c5a086a9006b 0xb4723836d0656 0x1f2c1c887650e62 0x25b4443876b0ec2) (w 0x1a9c43d899d10fa 0x4c06880cb123a 0x1c12016c18f003e 0x1dac3b0836d006a)) (q (w 0x26743049017110e 0x63c00f86a710f6 0x2a6c5a087650e62 0x32c0168609202e) (w 0x21ec4ce801301a2 0x7a009c01f0d4e 0x6400982891f96 0x7c00d890c8027))))) (q (q (q (q (w 0x8601089028033 0x247c010801b120d 0x660098019003e 0x63c09783651a65) (w 0x2464018891501aa 0x1cf43b087cb1246 0x1a9c43e89df110e 0x9448b891f003e)) (q (w 0x2412009c0190026 0x2fc424040198036 0x121403886a310f6 0x7c0098229003e) (w 0x2e444048b8c8027 0x24642bc801519a2 0x240c0028bbb0036 0x7c351888513ca))) (q (q (w 0x1a8c44387cb02a6 0x4c48e801f0466 0x7c403840139246 0x4e00f8013005b) (w 0x2d02018c0031229 0x53c06c86c301fe 0x14b429589751626 0x221c3b0819119da)) (q (w 0x22144f2887b133a 0x246400f801b0d46 0x130201ac467000a 0x1e5406785770f66) (w 0x3fc04381f7076e 0x5b40b3851319a2 0x53c0d388090d86 0x2e44296852b171a)))) (q (q (q (w 0x351c0c88ced1a0a 0xd406483570a2a 0x267400984670d0e 0x1a8c44289e510f6) (w 0x6c0028919123a 0x1448c8031003e 0x106c01e4005803e 0x155a01ac01f0d46)) (q (w 0x3540c78241006e 0x144818035122a 0x221c3b087cb0026 0x1648e801f0d46) (w 0x3fba01bc18f0105 0x8440f5875b00ce 0x6dc111801f0522 0x414401a811e807b))) (q (q (w 0x1e2401e801b1206 0x1a8c443873d05d2 0x4c48e81b7003e 0x414401b4005800a) (w 0x1449140138c3a 0x35da002c01f005a 0x2f948228f6b0f22 0x6c0c8852d0a56)) (q (w 0x21ec4ce8a8d1206 0x7c351888513ca 0x92c00c402d800a 0xb437880a10a4a) (w 0x7a00cc01f000a 0x9400c402d8062 0xc605a89028033 0x35401d85c518b1)))))))) (q (q (q (q (q (q (q (w 0x2e405080be806b 0xa8201ec2e1013a 0x1941b68e371056 0x18541e04041826a) (w 0x102023c0451d42 0x1f2c0008f85031e 0x20643c6879d0ec2 0x1a8443d88870e7a)) (q (w 0x294c2d24001803e 0xb2c398803b1a4e 0x1db400081c50cae 0x2a343b08a9b0e5e) (w 0x221c39e881910f6 0x3f2a000c01f0d42 0x221c39e800118a6 0x11a000c01f0d42))) (q (q (w 0x1e343bb8a9b0fc2 0x11e00080308083 0x2b7c29c83311039 0xca4736892d183e) (w 0x30b4494836d1c8e 0x11c06489190a1e 0x2a3444387cb0b32 0x7c350887b133a)) (q (w 0x3162023c031090a 0x1d8401d81310072 0x351443d8a8d110e 0x1cf440c8f570082) (w 0x21ec2428a8d110e 0x15bc00f80310d42 0x424477985828073 0x15bc84682e30fae)))) (q (q (q (w 0x11c01c80d11c8e 0x21f44b688870f96 0x64018801f0d42 0x9647e54039800a) (w 0x1a8443d899d151a 0x3d5c020403b803e 0x1874000856f006a 0x121401d803901aa)) (q (w 0x1cf43b080190062 0x1a8443d8a8d110e 0xc2000c01f000a 0x64000801f022a) (w 0x245407c891a8003 0xd46818f4e806b 0x21f44b68919122a 0x4a01ac01f0d42))) (q (q (w 0x3543b087cb0e7a 0x1a840188887006a 0x176c48b4013803e 0x4c2cb801f0026) (w 0x7c00280190002 0x200451540019246 0x14ac07f8abd0df2 0x1af4096819119da)) (q (w 0x21ec4ce887d12fa 0x4351888513ca 0x1840fc4005803e 0x17e41eb8d1906a2) (w 0x2004275902b00d6 0x341c2968b9119da 0x221c39e87610322 0x22144f2887d12fa))))) (q (q (q (q (w 0x1a8c43d899d2012 0x400286bd003e 0x148c3be8552800b 0x221c39e83508027) (w 0x16f200cc87d12fa 0x8448e4035932a 0x127448a4021922e 0x1eac48140399206)) (q (w 0x2dac2f48d3a8077 0xee01d89188083 0x7440e980a91229 0x26343968337065e) (w 0x2db402a8b570672 0x7c48b891d1206 0x1400089190c52 0xe601c8916808f))) (q (q (w 0x860238021123d 0x267455e809f1761 0x21f443d903112fa 0x7c3058e450d42) (w 0x4010803b0d7a 0xfc3f44005800a 0x41b44318731077a 0xd419387951536)) (q (w 0x11541b78371164e 0x3e9461e85370cb2 0x25f439e81090d7a 0x221c3b0899d10fa) (w 0x7c351887b12f6 0xf0a002c001000a 0x114c15784870216 0x7a010c3d50a5e)))) (q (q (q (w 0x40028035a016 0xc4c2c3800c800b 0x246c345904102aa 0xe4284891f0086) (w 0x245c2508459006a 0x400f800508ce 0x43b414c8726806b 0xbac20481bd02c2)) (q (w 0x1f2c39e899d1032 0x221c43e887b0032 0x354351843d09da 0x173a01cc333003e) (w 0x414033806309da 0xec07f80f31536 0x1cf44ef899d050a 0x221c43e887b0ec2))) (q (q (w 0x35435180390032 0x7c2a18035122a 0x6600086bd000a 0x101c68c80690bf1) (w 0x2e442e384eb09c6 0x221c3b08d070a5a 0x22144f2887b133a 0xd648c801f0d46)) (q (w 0x6600280010032 0x150c558803f0075 0x401a801f0032 0x35042be4001800a) (w 0x221c39e878916fa 0x21ec4bd887d12da 0x1600f81bd0d46 0xf7a000c0011191)))))) (q (q (q (q (q (w 0x1e946128169011e 0x2d945b681191522 0x245c34b80010952 0x1e45624019923a) (w 0xd600080df1556 0x201ccd410f2d 0x6448c403b8226 0x26743bf81e08033)) (q (w 0x4350887b12f6 0x2032021c01f0032 0x1ec19988bd0326 0x284257804312b2) (w 0x7c00080191232 0x9e40c98a0a8087 0x1a3c1b6827f057e 0x24b40f08aab00f2))) (q (q (w 0x2e4242869d0086 0x10e00f80190002 0x2aac03c8a7f13fd 0x448c84af03c2) (w 0x11c27b890e808f 0x132a023c0011232 0x124c5b681e10222 0x10c023892d0dbe)) (q (w 0x405c84850d3a 0x7a021c01f0032 0xfe0218019007e 0x40a380e30295) (w 0x1ec39a88ba8087 0x448c875d095e 0x6424280710666 0x2432023c01f007e)))) (q (q (q (w 0xfc3ae804709ee 0x7c00c84851232 0x19d40a440198002 0x12942b2856d0232) (w 0x16640128018807f 0x149425c801e804b 0xea023c5990032 0xfc483403b8346)) (q (w 0x1560238916807f 0xfc02a84a50075 0x960008025008e 0xee00081a30069) (w 0x64012801500a9 0x200cc01f0b32 0x6448e402583fa 0x11e2118902807f))) (q (q (w 0x7fc0004055803e 0x2aaa02ac0551232 0xc0448d813d00b6 0xd0c27181ed0312) (w 0x68c79e8025041e 0x25f44ce89e51732 0xd8c43e887b110a 0xaf435e8fab0d3e)) (q (w 0xfc292824b123e 0x13dc48c801f0002 0x284491800100aa 0x2452012c917003e) (w 0x96012801f0172 0x6a01fc8210f55 0xc8c3ca40558496 0xdb444d845f016e))))) (q (q (q (q (w 0x1f2c199801f0d7a 0x16e43e897d110e 0x2462012c025122d 0x16c60a40618186) (w 0x35f443f83ed06da 0x25f400f86bd0666 0x3bc78a405b90fa 0x3bc261406588b2)) (q (w 0x1294021845d0282 0x46400f8019002a 0x24a021c0250002 0x250c10c8177176e) (w 0x292c13f81f30bfa 0xdb445b80eb156a 0x6940d0814918fe 0xd40c5814114fe))) (q (q (w 0x46434d801f0032 0x6602180250002 0x1f418281ed06ed 0x1a6c16b84610f4a) (w 0x424289da806b 0xec01280190086 0x129400a89188033 0x400f80190952)) (q (w 0xb641614015804a 0x356429f8e7301de 0x388426d80070002 0x2abc34d811908b2) (w 0x278c0b540078002 0xa40a2818b003e 0x135c67b847b1ac2 0x46ac853f1ce6)))) (q (q (q (w 0x2abc00385650ada 0x408c84591c42 0x2412003c9030d36 0x7c00380030846) (w 0xa0427e40079232 0x106c4824019802a 0x1a9c00084a50006 0x1c4ed801f000e)) (q (w 0x1fa001c4850002 0x56c6b083f10092 0x28fc70e86711c42 0x5422c80650a12) (w 0x40d284a9028a 0x10fc20f83de800f 0x9600081a50952 0x8bc20086631a99))) (q (q (w 0x29241ef849b045a 0x2c12a888b009e 0x5b40b3802500fe 0x92005c50f003a) (w 0x316c46081f50516 0x1a6c612801506da 0x40d284a90232 0xca400583330652)) (q (w 0x51434d8c25002a 0x40d284a90232 0x2d9483b80888017 0x16c4608f6703ea) (w 0x46434d8c251726 0x6400081a50952 0x221c3e580030016 0x7600f80150d42))))))) (q (q (q (q (q (q (w 0x31542e98b971171 0x1cf443e80151166 0x252a014c6cf110e 0x118433d85d30ae6) (w 0x34375892d05ae 0x1bc012865f02ba 0xa47b3837d03ea 0x2e4c2a08383203e)) (q (w 0x12a40a28c2506da 0x267439e887d034a 0x408c800710f6 0x1f2c00580190d36) (w 0x7c00a86a1110e 0xc00e850f0d9e 0x6942548618800f 0x400380eb0006))) (q (q (w 0x35840a440039206 0x3564739856d19ee 0x116455784251c42 0xb408c869b094a) (w 0x246400180010a86 0xf7c04580ac800f 0x1e941e282b700a6 0x3d9c5e2827302c6)) (q (w 0x52c2c4807f001a 0x6c42548c2510da 0x1a6c0018015000e 0xe48b80010232) (w 0xaaa003c467042d 0x102402d400b8e36 0x221c43d87cb133a 0x248a00cc3330d42)))) (q (q (q (w 0x7600f80030142 0x6600e8019003d 0x2b440b2859f0415 0x33b440087cd1456) (w 0x221c39e8789032a 0x267476e8a1f12f6 0x27942928b9910f6 0x1a8443e897d110a)) (q (w 0x7c00186bd002a 0x2464012c01d1162 0x19642cf88e88053 0x3ac404c81650416) (w 0x25ec443873d0f12 0x21ec4ce8edd143e 0x22144f286bd1732 0x1494350887d12fa))) (q (q (w 0x7c00a898d0006 0x138c1cb832906de 0x3eac292820f06c6 0x2464481891f0582) (w 0x6842bb801f0006 0x6400e80290002 0xc3c988b0803b 0x2c4814029803e)) (q (w 0x7c00180a10d3a 0x6400e80290c52 0x32b47d5400b9232 0x240c160891b000a) (w 0x2e400a891f1246 0x68400f80030142 0x246400c80250002 0x13ac5e540058016))))) (q (q (q (q (w 0x3b0440b8d1703ca 0x6f442f8263213a 0x2e4491891b16ae 0x20b4443873d0f12) (w 0x21f44b680a11106 0x5400f80030d42 0x246400580050c52 0x40118902800b)) (q (w 0x2e448a8019000a 0x242000c01f0006 0x42fa40038232 0x42588688800b) (w 0x134c33c82f68017 0x5600080fb06ba 0x4491835d0c4d 0x7600086e68033))) (q (q (w 0x43200fc0a70ca1 0x7642e040238002 0x1482012c00109e6 0xd2456040298002) (w 0x4324402d8002 0x245a021c9230077 0x12600089190852 0x40e786cb1191)) (q (w 0x1a6c07a8002809f 0x245c46480038002 0x14644d7825e80a7 0x66202dc0010086) (w 0x50c4489033158e 0x1d419487190026 0xac4818519123a 0x25ec43e897d0c02)))) (q (q (q (w 0x22144f2887b151a 0x232400080430d46 0x4e0298919009e 0x150c23389d500b5) (w 0x1cfa009c0131192 0x7cc10d81ad04de 0x407d8592809f 0x1b9c023804880a7)) (q (w 0x2ac400940478002 0x43738903008e 0x142416d40139242 0x2c46440478002) (w 0x57c179400b8026 0x16e00082cf01f6 0x17345b1800b122e 0x424580430026))) (q (q (w 0x2e00986290632 0x1a5456d801f122d 0x1a0a00fc001059e 0x150c02186cf0e42) (w 0x41bc80130016 0xb3c1e4801e80cb 0x7e00080530026 0x119c245805b1369)) (q (w 0x10c009869d003e 0x240a02dc00100ca 0x16e000805b0dce 0xa6400080751419) (w 0x10c005801f123e 0x16c156890300a6 0xac483400b8026 0x1722009c001119a)))))) (q (q (q (q (q (w 0x196a00fc0011926 0xcd42cd836b1a42 0x334c75380cd07ee 0x14940958c91061a) (w 0x4226819d0d7a 0x191407683fc80a7 0x4649405b8002 0x19e00082f480cb)) (q (w 0xbba034c00105e5 0x407d406d8002 0x1ee00080e080df 0x3c203ec00101d1) (w 0x407e407f8002 0x20e0008a328103 0x11e2044c00108ed 0x4245408b8002))) (q (q (w 0x24600082ce811f 0xd72049c001038d 0x451040998002 0x28e0008274813b) (w 0x1262054c00105d9 0x424740ad8002 0x2de00084ce816b 0x135205fc00109a1)) (q (w 0x423a40c78002 0x33600090ac8197 0x2c62067c00109e5 0x404640d18002) (w 0x3560008d20811b 0x77206cc001067d 0x428040dd8002 0x386000850c81bf)))) (q (q (q (w 0x1472071c0010831 0x42ae40e98002 0x3be000855e81d7 0x16aa078c0010ad1) (w 0x42d840f38002 0x3ee00085b681f3 0x172a07ec0010b85 0x42f741058002)) (q (w 0x4260008178820f 0x180a085c0010639 0x4302410d8002 0x44e00086068223) (w 0x332208fc0010c3d 0x433241238002 0x4b6000817a8253 0x1a0a097c0010851))) (q (q (w 0x42c541318002 0x4d600084148267 0x1a4209cc0010d19 0x425e413d8002) (w 0x50e0008da28283 0x9f20a2c0010999 0x430041478002 0x25600080948293)) (q (w 0x1aca0a5c0011649 0x436341538002 0x56e00086ca82ab 0xe120aec0011021) (w 0x40b7415f8002 0x59600086aa82c3 0xbc2072c00101c9 0x407641678002))))) (q (q (q (q (w 0x3d600080f481db 0x2120b4c00105a9 0x40ac40858002 0x5ae00081ce82b3) (w 0x1ca015c0010055 0x40e640738002 0x1d6000807482df 0x192a0b8c0010391)) (q (w 0x416941738002 0x5de000879e82eb 0x164a0bcc0010c4d 0x428c417b8002) (w 0x606000864082ff 0x17520c1c0010d5d 0x41ad41858002 0x62600085d8830f))) (q (q (w 0x19720c9c0010699 0x41ff41958002 0x666000870e832f 0xca0cdc001061d) (w 0x415140338002 0xcb419a866c8003 0x68e1858c151bfe 0xda074c0c901d1)) (q (w 0xdb40c78323040e 0x25f444387610f96 0x69e35e86a310fa 0x25646480951241) (w 0x2452018c0311245 0x93449d41b18016 0x4140bb800c836f 0x4320bbc16b011e)))) (q (q (q (w 0x320dec17b0312 0x5ec04880ef01ca 0x5ac235804f809e 0x165a072c91f02f2) (w 0x8620bdc1b1037a 0x1340f983cd04de 0x5e4194816b02ee 0x5244a9807501ca)) (q (w 0x1360de817b1276 0x640d880b101c9 0x6f449d814912a6 0x660bd804d11ae) (w 0x64026c435009d 0x1b7a00cc17902d6 0x640bc800b00ca 0x5ac0bc804d037a))) (q (q (w 0x439c0d9808c8033 0x2aac0c284a902ea 0x1a6c048808f020a 0x2ba016c70d005a) (w 0x2aac00084a906c6 0xa6434d8075020a 0x33440a2404d8032 0x1a6c048808f017e)) (q (w 0x108c00288ce809f 0x33b406c408d9246 0x1cac71b828d1232 0x1f2c087887b133a) (w 0x6403a86a3110e 0x33bc1f4408d811a 0x1f2430a88f913ca 0x14b471b8d510f8a))))))))) (q (q (q (q (q (q (q (q (w 0x2482057c36d19aa 0x3e4491408d811a 0x31fa05fc08d123e 0x64072c29900ea) (w 0x2ddc3ef83c081f3 0x79c5f1863707ce 0x14e44158c75105a 0x29dc3e087c70d86)) (q (w 0xa641b68e37141e 0x13446b816b8c16 0x52407c8953011a 0x6405f848500ea) (w 0x18603081b0809b 0x173c22884ed027d 0x3aca05fca890e62 0x1a6c048810521ce))) (q (q (w 0x6141b18b6701f3 0x41634d808f0002 0x1861bc80611192 0x68a05fc577017d) (w 0x2fc790875b06f6 0x1f4c54d89df0f12 0x34ac5a0876f0126 0x1af42bb84710ec2)) (q (w 0x21f44be82070e32 0x1a8c44387cb021e 0x6403a81b100c2 0xa643ad80be827f) (w 0x1dbc3e98093027e 0x43c6958b411536 0x1f2c3b089df040e 0x1a8c443887d0e32)))) (q (q (q (w 0x6c403a857700c2 0x136490804d0032 0x20c451b89691821 0x1d643b089df12fa) (w 0x32545a087ed19de 0xa5c146828109d2 0x2352030c4e91a46 0x24e34d8dd9000a)) (q (w 0x1340d88e970505 0x235439080f0817f 0xde40498923017e 0x37644914093809a) (w 0x2fe48f804d0d36 0x6c403a80611231 0x3c600c80bf0126 0x250430a86bd141d))) (q (q (w 0x246209fc4e907c6 0x2794677813f1a0a 0x38dc3e287c911f2 0x1d40a480f106da) (w 0x2fc00c80930362 0x24c321891e8127 0x50c0274093809a 0x524405404f86f2)) (q (w 0x2fe00c80930532 0x52405f816b1281 0x64049848500ea 0x2a8c48e404f809e) (w 0x13c540892306da 0x24c00c8299009a 0x2452026c14900ea 0x22944f2804f8736))))) (q (q (q (q (w 0x149c03a800b18fa 0x2340268919122e 0xca40808dbe811b 0x355c0648069028a) (w 0x2454378844d09d2 0x2464293808d0d2a 0xde4048800b011e 0x236026891700ea)) (q (w 0x13448b800b035d 0x232c0be880c8127 0x1d4048800b011e 0x1a205fc04d122e) (w 0x23c406832901da 0x2e446b80750122 0x24c0268917017e 0x1a7404a808c8127))) (q (q (w 0x45402e408d8126 0x234026800b1246 0x1340d3893a8127 0x249205fc019011a) (w 0x23405f80f1a0ae 0x3c486d800b009a 0x234026800b0126 0x228427580768127)) (q (w 0x30f44938afb114e 0x191c7b987130d7a 0x24ac492892d0a6e 0x13403a81490016) (w 0xdb40498695011a 0x24cc03080ae80ef 0x24e449b86470e26 0x6404680750292)))) (q (q (q (w 0x13403b80070d2a 0x1dc00390db0126 0x2492030c08d009a 0x524005892b1dc2) (w 0x38dc3e0899d009a 0x6404680610532 0x2a8c57a81b680ef 0x18414c8077000e)) (q (w 0x234026807506da 0x66049869d0032 0x32026c0b911ad 0xac465406181de) (w 0x2c046c90500ef 0x30c08540938032 0x6401589111212 0x30c49140af8126))) (q (q (w 0x3be05788c8817f 0x244401681051225 0xb600c802b121e 0x4164638d0d11a9) (w 0xb600c80ef005a 0x235c4678025017d 0x24c00c80af118e 0xd8c21380f8804b)) (q (w 0x40c2890d1222 0x640a4808f0056 0x27c822408f8d36 0x21ec0f190310bce) (w 0xc0c72286bd0e5a 0x50436e860b0d42 0x23c46388d311ae 0x245c34d802d004a)))))) (q (q (q (q (q (w 0x9600c81490122 0x1214026802b0dbd 0x9404980190016 0x32c08e8060804b) (w 0x5040b381630d36 0x13600c8902805b 0xb648b8091005a 0x24ac482830900a9)) (q (w 0x2e400c81490016 0x1c66f894480ab 0x940058055125e 0x1d7202ac02d090a) (w 0x2c2428149007e 0x2c46868956807f 0x248c01f892f12a6 0x1542a186df01ae))) (q (q (w 0x524005802d090a 0x66a005c0250032 0x2c026814101c2 0x660c0800c8017) (w 0x22c040816f00cd 0x3403e8144804b 0xb60c4802519a2 0x22c00188d701ba)) (q (w 0x24434d8423125e 0x108c49d403f8016 0x244016403f807e 0x2462016c69b0116) (w 0x374463403f807e 0x24244838003005a 0xe005803f120a 0xfe483878f1275)))) (q (q (q (w 0x62026c23701b1 0x3b40af87390152 0x6608c800102ea 0x326c4b28cf90099) (w 0xc7c0b88230809b 0x3403d80eb00da 0x40c480a90302 0x15634d88cf02ea)) (q (w 0x57c07b87390019 0x46407681a106fe 0x22dc34d81750002 0xd8c02a8a0b052e) (w 0x1d434d88cf0002 0x20e46788a2a80ab 0x4b44a386bd065a 0x8dc02685390a66))) (q (q (w 0x24fc1b68e371c8e 0x267444387cb10fa 0x2c0c486a310f6 0xdb41f98036809b) (w 0x1a8c44387610f96 0x2674030cc9b006f 0x154351807510f6 0x1f8c1e08c5880cf)) (q (w 0x34c2c287330402 0x63430d83a50ade 0x14e4299885d16ee 0x38dc1208cef006e) (w 0x2a3443e896d0fce 0x1d84695887b133a 0x1a8c44387cb021e 0x13449f8067006f))))) (q (q (q (q (w 0xc211805500ea 0x30c084404d8016 0x334c133814680ab 0x14b46ae8ea71d3a) (w 0x4b406d89130322 0x3740c4890908ce 0xc026890900aa 0xe01f89210016)) (q (w 0xfe006816f00d9 0xfa026c01d1195 0x58c006403f821a 0x1560c4817102de) (w 0xc00fc189003e 0x1ee01781de80cf 0xc01580dd0099 0x44a026c00b00ce))) (q (q (w 0x249a03ec0c90202 0x136001804d003a 0x15602a810d00d9 0x37446440818326) (w 0x4042047c00b0056 0x304a049c3a71642 0x28ec45b83290316 0x1c6c7cb83e319de)) (q (w 0x18a42ef8ca91916 0x233c4a386bd0036 0x25f444387610056 0x2c49f86a110fa) (w 0x18c01c8472813f 0x1aa410685390a66 0x32c0b2836303c6 0x324049801b19a2)))) (q (q (q (w 0x33c06680e3036a 0x27c367808906ae 0x25b44ce80910d36 0x21f443d878913be) (w 0x24fc46786a1110e 0xac0268067011e 0xe648b800b0006 0x24ec4a280dd003d)) (q (w 0xc015803911ae 0x5bc5e340038016 0x62408680ad0226 0xc00fc6930106) (w 0x6543284039922e 0x13625186930122 0x3b4031c1190225 0xe404180dd1192))) (q (q (w 0xe00580030d26 0x246201cc27b1229 0xac46440038006 0xe001891680cf) (w 0x23e4918005022d 0x248c047800511ad 0x2c48d40938006 0x10143f6805e813f)) (q (w 0x28144f28b992066 0x22141b3861512fa 0x1a7c60a86ed10fa 0x27c35e85250ade) (w 0x65c0c2800c80bf 0x22c4a480730d32 0x47c48e40a98016 0x2440cb80df1556))))))) (q (q (q (q (q (q (w 0x24ac4e0839a815f 0x209402740bf8a4a 0x149403a80bf0902 0x240c02f88c9015e) (w 0xd8c00b8490809f 0x22c29281ed0602 0x2c07a815f032e 0x2440cb8aab01be)) (q (w 0x17ac06a87e4802f 0x36a405988270c2e 0xe6c7538e9d19a6 0x24bc22684e90256) (w 0x1af4292856f002e 0x244403a894d11ae 0x1e40d640178016 0x124c1838aab02de))) (q (q (w 0x5c4a98b6d0d32 0x13c4ab88d70122 0x13c200bc0030126 0x3c4482404f8142) (w 0x13e3788485009e 0xc242803b00b9 0xc00b804f12b6 0x67c2718d188077)) (q (w 0x2e6422b8f010aa6 0x22144be899d13ca 0x674351887d10f6 0x240c35e80030a4a) (w 0x1372027c03b002e 0x11ec3358d7507e2 0x324426f84bb08fa 0x37c03482a90652)))) (q (q (q (w 0x1214045802500de 0x17600580910006 0x14c412848112a5 0x17449784e90ff6) (w 0x13c4ab8911033a 0x48401d86cf0e3e 0x5e0018525002e 0x248c49686950d6d)) (q (w 0xc24280070086 0x5bc0994007802e 0x2c2d980fb0cd6 0x3ae201dc0c51192) (w 0x2aec0b081350bba 0xc0c11083630096 0x324408981ed188a 0x37c03482a90652))) (q (q (w 0x14940378121004a 0x20c34a80910016 0x240c01d819d018a 0x1c00b891f0006) (w 0xee01c80a4804b 0x13a4095807d1b51 0x1a5448a8525089a 0xc01d8083033a)) (q (w 0x12c1d089048097 0x1c01280030076 0x17ec03d4007802e 0x1454014801508f6) (w 0x2640bf40158016 0x5e49180a111ae 0x6e406a40258006 0x3d6c26084870b3e))))) (q (q (q (q (w 0x25ec29284531962 0xa62b7887b133a 0x12e0ce86f1029d 0x5344b986311689) (w 0x12c3618f5b0052 0x326c3e68f011ed6 0x279408781270f6a 0x1d843c4897b133a)) (q (w 0x221c43d88850f96 0x14944ad894f0d46 0x52014c00b033a 0x1214014806f0976) (w 0x244a00ac0030242 0x255a027c9110142 0x13c01480150142 0x560038003004a))) (q (q (w 0x544828423125d 0x84a00ac0030de2 0x21ec4ce8a1f0e32 0x1af444289e51732) (w 0x1494351887d12fa 0xa60018075004b 0x4f40af813b131d 0x9c26f813508f6)) (q (w 0x77c6488009005e 0x1d40ad80b502fa 0xa446b809d0122 0x2c04584670006) (w 0x17741368baa804f 0x2ae401780fd1cbe 0x37c19481df1812 0x2440bf815b016a)))) (q (q (q (w 0x99c4be814b09be 0x3054376887d06c6 0x243c46386a101ea 0x1c29280271222) (w 0x54367871f0006 0xa013c00b0116 0x960ce8921004a 0x9c01280111221)) (q (w 0x4600a8003000e 0x1af401487d5125d 0x121400a80110dbe 0x5a2008c0070006) (w 0x77c080844b193e 0x2b405a811308fe 0x57434a80910106 0x2ef40ef40158016))) (q (q (w 0x1bc07980b50226 0x2da012c0910d2a 0x2440b980150316 0x20c29284b101ea) (w 0x1c0018485004a 0x1e00580110106 0xc0038039035d 0x235a003c0110632)) (q (w 0x740034011822e 0xac41488d6802b 0x6c1d0892e804b 0x1c0018015004a) (w 0x253a003c0070766 0x56005894d06aa 0x21ec00dc48100e1 0x12144ad88890496)))))) (q (q (q (q (q (w 0x18a439185250046 0x82012c003000e 0x1ca402587dd07a2 0x49c3aa87b50f9a) (w 0x1e244bd899d13ca 0x221c43d88850ec2 0xa6424280151112 0x9400b80230a4a)) (q (w 0x18a4391804f00ea 0x6a00bc003000e 0x21ec65284850496 0x241449780750d4e) (w 0xc29286f1002e 0x92c0544017800e 0x2c292894d11a2 0x28ac84a89028037))) (q (q (w 0x322c5038f3b1732 0x25f44ce89e504ce 0x22147cb8c150dda 0x1494353887d10f6) (w 0x2484010c5df0d7a 0x5c00380030036 0x8e0058e348037 0x2e645158b611409)) (q (w 0x99c6458a071e76 0x25f44bd899d13ca 0x22147cb8c150dda 0x1494353887d10f6) (w 0x254a012c5df0d7a 0xca41d68abb0bae 0x37c03781ed00d2 0x8c2ef80250122)))) (q (q (q (w 0x1c00185250036 0x60a00dc08b002e 0x242c468869f150a 0x2aea011c00b129a) (w 0x235c048836d02fa 0x8404584671222 0x119c29280230bbe 0xcc48540218116)) (q (w 0x2a72011c00b129a 0x1b045158611085e 0xa644c280ab15a6 0x945a9891100ea) (w 0x6c01080230bbe 0x1af400380030a4a 0x1e2c4a6401b802e 0x120460f40218016))) (q (q (w 0x1a9c43d80b90dda 0x3a72011c6290a4a 0x9e488892f00ea 0x149401085df0046) (w 0x331c02c87408047 0x25f403a871906ce 0x1b3460a80230f96 0x1a9c443887d1f2e)) (q (w 0x6c01085df004e 0x149424280170d7a 0x26a00bc0070006 0xcb436b401b88ce) (w 0x14941d680c11b12 0x2614055891d0bbe 0x27c2ef8903033a 0x6c35e800f0a4a))))) (q (q (q (q (w 0xc02186cf0e42 0x6e00b80070c52 0x8e00d81af0005 0x4c401d8121096d) (w 0x6c00b8003090a 0x18a401186cf0e42 0x6e00e8017800e 0x2440fd8ee5186d)) (q (w 0x92c43d82f9021a 0x248c29286a7019a 0x80c4974023890a 0x1bc449188cb0046) (w 0xac0038003090a 0x1742011c01b002e 0x4444ce88d71db2 0x272465480c9111a))) (q (q (w 0xde40cc88cb02ae 0x9e00586cf0056 0x24bc74e82ab0e9d 0x1c6c01085df004a) (w 0x9c36786290a4a 0x1c00b801b0046 0xf644a440218006 0x9a012c00b1252)) (q (w 0x5c00d80230176 0x342014c003000e 0x1a544e481930192 0x20c34e80290e22) (w 0x5c00d80230042 0x3a2014c003000e 0x1c444e4809100ca 0x1a740128029071a)))) (q (q (q (w 0x8c0138021001e 0x149400380170036 0x4bc001c9190006 0x5e04185ba800f) (w 0x12a409481a500b5 0x248c48b88c90006 0x68c0208a2a8037 0x305467884130a66)) (q (w 0x25b41b68c7f1bfe 0x1f2c103887b133a 0x21f44be9095110e 0x8604f86bd0d42) (w 0x125a00dc01b00ea 0x39aa011c159026e 0xc254811901da 0x235400b88d6804b))) (q (q (w 0xc00d8917004a 0x6c01280128037 0x13b409788ca8027 0x9e00185e90672) (w 0x6c00180130209 0x63c01b80608027 0x41c5b685748037 0x34230811b0f4a)) (q (w 0x1a6c0c4818701c6 0xa600580890122 0x1f2c72383291246 0xa2017c6a1110e) (w 0xbc00940298132 0x8e400d8914805f 0xc72383291246 0x21ec4ce88870f96)))))))) (q (q (q (q (q (w 0xbc04f80130d42 0x4c0c780208037 0x247c48b80970036 0x6e01489228027) (w 0x43466880350019 0x4c49040218312 0x5e48b8003002e 0x4c4ab801f1271)) (q (w 0x131c0ae402f802e 0x3c0018939094e 0xbc009801712ae 0x1a6c00c40138016) (w 0xa00bc02b0312 0xf44914019812a 0x1aa015c4850a86 0x25ec29b853119d6))) (q (q (w 0x4c351887b133a 0x15bc0208411140a 0x1af443e897d12da 0x4c04f86a310f6) (w 0x33ac1a08246805f 0x4c29b8f5d164e 0xcc32a8a048067 0x25ec43e802f1f4a)) (q (w 0x4c351887b133a 0x23c009402f813e 0x267463e80131562 0xce00986a110f6) (w 0x4c01ac02b0005 0x34340a840378066 0xe601980030116 0x121401c80770dbd)))) (q (q (q (w 0xbc01980130172 0x26e2017c921006e 0x317434e80030a86 0x1bc422687130262) (w 0x1a5400185b5122a 0xbc18c8013005e 0x32940144013923e 0x4c00288cd11ae)) (q (w 0x18447f1400580ea 0x263446584e50c26 0x9c00383390e5a 0x9446888d70bbe) (w 0x4c0028923122e 0x77c01140058016 0x55400b8bb70ab2 0x5d4031805700fe))) (q (q (w 0x20c00781190002 0x57409880910d26 0x60058003094e 0xd8c08e8b0306e5) (w 0x312c0f18303060e 0x2344469860b1fea 0x2444f989230002 0x20c48b8693094e)) (q (w 0x4c0018005001e 0x112000c00b06f2 0x15bc5af8505202e 0x2a3443e896d0c16) (w 0x220c416887b133a 0x6a002c0130d42 0x26fc00080130fce 0x43b448a40079242))))) (q (q (q (q (w 0x37fc29c862d0672 0xdb463f80ff182a 0x1f2c103887b133a 0x21f44be8b37110e) (w 0xb400986bd0d42 0x5e003807506f2 0x5a00dc0491229 0x5e0008013148e)) (q (w 0xca40108009007d 0xde40c4836d1662 0x25342ef86bd00ea 0x142004c00b0026) (w 0x25f4416892f21aa 0x1f0c3e3812f13be 0x1d456980030fce 0x2414c86c10d7a))) (q (q (w 0x2c009894d0bbe 0x1e0008007002e 0xc2538d8f1245 0x3c0b589488013) (w 0x4003801f00ea 0x3f1200bc00b0026 0x25f44168ca903a2 0x2a843e187c71256)) (q (w 0x177c360836d0fce 0x5c56980130532 0x1d400f80a7009a 0x1c00780090d7a) (w 0xc2000c9170002 0x1e00180010a86 0xca40c480551205 0x2600985df131a)))) (q (q (w 0x5e00185430035 0x5b4042808703bd 0x28ec08688b100da 0xf8c48e83210356) (w 0x244818067002e 0x184430588870ec2 0x1cb435084df0652 0x27c2ef8339131a)) (w 0x4c00380010006 0x3c00b0122 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,704577),(1,224),(2,96718530145162463006752800),(3,14429397078),(5,229),(7,2040039),(8,1116976278793805848),(9,112),(10,136353804157028),(12,983064),(14,1745089),(15,16711868456),(21,1013378094000169024),(26,68177841807424),(35,123709555384530),(52,134153036513428),(55,1745045),(56,1035945570361876582),(57,15503401095),(58,532513),(64,1108003718786236456),(65,2040053),(69,2007253),(70,116553870213144),(72,179),(79,100),(81,16711647396),(88,4612194981815968768025),(92,8120885333),(99,16442687572),(113,134153036513413),(114,66528037314601),(115,9187514500323555672104),(129,633900564823282805945487097897),(145,288263915149049900),(146,1607853794032132156),(156,136904298913985),(169,14161313940),(191,14295728281),(196,14429511720),(212,9187455935386055524416),(221,139104932864084),(285,1603336997245001773),(441,4612194981816908103740),(488,1720437186975457367),(573,990910679573102740),(611,1080992019110461481),(631,63140865380787426840692800519594786862),(664,188022595969049),(887,13909353997715435724841),(888,8322211925),(997,3547457),(1046,3481969),(1096,544971293200973856),(1206,3416421),(1213,3383639),(1214,3416445),(1230,3383679),(1320,13208377720165559361615),(1350,3383655),(1368,66526292484121),(1455,108210667235642776568061984),(1461,1711436586065436741),(1462,15503515688),(1553,1035945576267300947),(1573,1612349146651205670),(1582,562997787680579609),(1598,210015110225985),(1605,1711436585461653564),(1653,25636356155),(1869,127006345150630),(1995,1697924137312157775),(2011,1720443784716410942),(2042,13245325257006199382081),(2045,34156176249234388490338350),(2059,210014103412795),(2126,13134644792563807584292),(2140,14094969864054763257903),(2162,1603372184301789285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2696166 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x624040801f1221 0x1ad2004c0010d36 0x3c04181a9098e 0x1a6c31485431222) (w 0x2400980030002 0x4e449040018016 0x245c00380030002 0x405c7fd86ee8003)) (q (w 0x2d7c0028a5107a2 0x21ec3e58a8d133a 0x5403a86a1110e 0x1214009860b0d3a) (w 0x4001802b0002 0x1cc5588010800b 0x1a407180bd001a 0x1d41b188910652))) (q (q (w 0x2db40158e9b060e 0x1a7400180b9018e 0x1403886990122 0x4a002c001090a) (w 0x2002c00501ca 0x31f4002c005006a 0x1a8443d899d0002 0x48c5b5823a800f)) (q (w 0xc05c854309de 0x21f44be896d1f2e 0x1af4441882d2172 0x4c00080050bbe) (w 0x24a2004c87b133a 0x405c890b003a 0x231a006c00b000e 0x46046817f003a)))) (q (q (q (w 0x14dc2988ceb0011 0x4443d899d12f6 0x25f40068c8b0652 0x1400986a510fa) (w 0x1600080b9000e 0x6d419481252139 0x19e40a983a300d2 0x1424037804708f6)) (q (w 0xc256808b0026 0x24a40588948800f 0x26000800f0026 0x248a006c0051241) (w 0x400186f10376 0x1c04f4011801a 0x62003c011001a 0x240064005800a))) (q (q (w 0x28a004c00b0022 0x227c194896d21ca 0xc0c1b18fb706e6 0x182c7fa8c4b03c6) (w 0x177c00686950122 0x317200ac0110026 0x1400480151846 0x3c0008485000e)) (q (w 0x2452004c011001a 0x4400080130162 0x39c000c005000e 0x3400780030012) (w 0xc38b8102800b 0x20c00780130c52 0x2c002800d0d2a 0xc000890c8007))))) (w 0x6800f0012 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h91 h92 h100
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,Z990,(R u101 Z1941 101),Z2798⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z3861,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1187,Z2168,(R u121 Z2975 121)⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,(R (R u91 Z1388 91) u92 92),(R u78 Z2362 78),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u15 Z745 15),(R Z1627 u28 28),(R (R Z2562 u52 52) u58 58),Z3509⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1040 u92 92),(R u101 Z1995 101),Z2842⟩,⟨⟨Z371,Z3883,Z371,Z371⟩,Z1205,Z2250,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z565,(R (R Z4111 u36 36) u100 100),Z565,Z565⟩,(R u85 Z1488 85),(R u15 Z2386 15),(R Z3314 u127 127)⟩,⟨(R u78 Z814 78),(R Z1658 u92 92),(R (R Z2615 u52 52) u59 59),Z3550⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3783,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1102,Z2051,Z2903⟩,⟨⟨(R u65 Z443 65),Z3916,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1228,(R u37 Z2281 37),(R u57 Z3112 57)⟩,⟨⟨Z609,Z4134,Z609,Z609⟩,Z1527,(R (R Z2434 u79 79) u127 127),Z3341⟩,⟨Z901,(R (R Z1787 u33 33) u36 36),Z2674,Z3614⟩⟩,⟨⟨⟨Z146,Z3824,Z146,Z146⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R u121 Z2932 121)⟩,⟨⟨Z488,Z4023,Z488,Z488⟩,Z1296,Z2330,Z3186⟩,⟨(R u78 Z717 78),Z1548,Z2482,Z3439⟩,⟨(R Z934 u81 81),Z1905,Z2765,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),(R u37 Z1961 37),Z2806⟩,⟨⟨(R u78 Z288 78),Z3866,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1191,(R (R Z2193 u44 44) u59 59),(R u121 Z2979 121)⟩,⟨⟨(R u15 Z519 15),Z4070,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R u91 Z1392 91) u92 92),(R u78 Z2368 78),Z3302⟩,⟨(R u15 Z749 15),(R (R Z1631 u28 28) u64 64),Z2579,Z3515⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1999 101),Z2859⟩,⟨⟨Z400,Z3895,Z400,Z400⟩,Z1215,Z2256,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z576,Z4116,Z576,Z576⟩,Z1500,(R u63 Z2390 63),Z3319⟩,⟨(R u78 Z818 78),(R (R Z1734 u33 33) u36 36),Z2623,Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R Z2060 u100 100),Z2909⟩,⟨⟨Z459,(R (R Z3928 u36 36) u100 100),Z459,Z459⟩,(R u57 Z1242 57),(R u37 Z2291 37),(R u121 Z3138 121)⟩,⟨⟨(R Z615 u92 92),Z4141,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1533,Z2444,Z3353⟩,⟨Z920,Z1810,Z2680,Z3618⟩⟩,⟨⟨⟨Z158,Z3828,Z158,Z158⟩,(R u21 Z1145 21),Z2124,(R u121 Z2936 121)⟩,⟨⟨Z495,Z4030,Z495,Z495⟩,(R (R Z1312 u28 28) u58 58),Z2341,Z3193⟩,⟨(R u78 Z721 78),(R u15 Z1561 15),Z2486,Z3460⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1910 37),Z2770,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3721,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1971 37),(R u63 Z2814 63)⟩,⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1195,Z2203,(R u121 Z3027 121)⟩,⟨⟨(R u91 Z541 91),Z4076,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u21 Z1456 21),Z2372,Z3306⟩,⟨(R u15 Z784 15),Z1640,Z2588,Z3522⟩⟩,⟨⟨⟨Z87,Z3764,Z87,Z87⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2020,Z2875⟩,⟨⟨Z405,(R (R Z3906 u36 36) u100 100),Z405,Z405⟩,Z1219,Z2265,(R Z3100 u92 92)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4122,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1511,(R u15 Z2395 15),Z3325⟩,⟨Z822,Z1758,Z2630,Z3570⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1111 85),(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨Z473,Z3932,Z473,Z473⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3166⟩,⟨⟨(R u78 Z650 78),Z4150,(R u78 Z650 78),(R u78 Z650 78)⟩,Z1539,(R Z2459 u64 64),Z3399⟩,⟨Z925,(R u37 Z1873 37),Z2688,Z3633⟩⟩,⟨⟨⟨Z173,Z3833,Z173,Z173⟩,(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨Z499,(R (R Z4038 u36 36) u100 100),Z499,Z499⟩,(R Z1336 u92 92),(R Z2352 u14 14),Z3206⟩,⟨(R u15 Z728 15),(R u63 (R u15 Z1573 15) 63),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3495⟩,⟨Z969,(R u101 Z1932 101),(R Z2778 u53 53),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3742,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1036 u92 92),(R u101 Z1985 101),(R u63 Z2826 63)⟩,⟨⟨Z336,Z3879,Z336,Z336⟩,Z1200,Z2219,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4105 u36 36) u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u85 Z1475 85),Z2376,Z3310⟩,⟨Z794,(R Z1654 u92 92),Z2594,Z3543⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3776,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R Z2033 u36 36),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z420 1),Z3910,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1223,(R Z2273 u100 100),(R Z3104 u92 92)⟩,⟨⟨Z596,Z4129,Z596,Z596⟩,(R Z1521 u14 14),(R u63 (R u15 Z2402 15) 63),Z3333⟩,⟨Z896,Z1765,Z2642,Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3818,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨(R Z480 u14 14),Z3938,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u78 Z700 78),Z4163,(R u78 Z700 78),(R u78 Z700 78)⟩,(R u78 Z1543 78),Z2471,Z3433⟩,⟨Z929,(R u101 Z1889 101),(R Z2698 u100 100),Z3641⟩⟩,⟨⟨⟨Z181,Z3854,Z181,Z181⟩,(R u85 Z1169 85),Z2164,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z503 78),Z4042,(R u78 Z503 78),(R u78 Z503 78)⟩,(R Z1340 u92 92),Z2356,Z3210⟩,⟨(R u15 Z736 15),Z1606,Z2547,Z3501⟩,⟨Z981,(R u101 Z1937 101),Z2793,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,Z992,Z1958,(R Z2802 u117 117)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3862,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1188,Z2169,(R u121 Z2976 121)⟩,⟨⟨(R u15 Z513 15),(R (R Z4067 u36 36) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R u91 Z1389 91) u92 92),(R u78 Z2365 78),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u15 Z746 15),(R (R Z1628 u28 28) u64 64),(R (R Z2563 u52 52) u58 58),Z3510⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u101 Z1996 101),Z2851⟩,⟨⟨Z375,Z3884,Z375,Z375⟩,Z1206,Z2252,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z566,(R (R Z4112 u36 36) u100 100),Z566,Z566⟩,(R u85 Z1490 85),Z2387,(R Z3315 u127 127)⟩,⟨(R u78 Z815 78),Z1712,(R (R Z2616 u52 52) u59 59),Z3557⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3784,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),Z2052,Z2906⟩,⟨⟨(R u65 Z447 65),Z3922,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1231,(R u37 Z2284 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z612 u92 92),Z4137,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u78 Z1529 78),Z2435,Z3349⟩,⟨Z903,(R (R Z1788 u33 33) u36 36),Z2675,Z3615⟩⟩,⟨⟨⟨Z149,Z3825,Z149,Z149⟩,(R u21 Z1142 21),(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨⟨Z489,Z4024,Z489,Z489⟩,Z1305,Z2332,Z3187⟩,⟨(R u78 Z718 78),Z1553,Z2483,Z3446⟩,⟨Z936,(R u37 Z1906 37),Z2766,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1962 37),(R u63 Z2811 63)⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,Z1192,(R (R Z2194 u44 44) u59 59),(R u121 Z2980 121)⟩,⟨⟨Z521,Z4071,Z521,Z521⟩,(R u91 Z1393 91),Z2369,Z3303⟩,⟨Z777,(R (R Z1632 u28 28) u64 64),Z2580,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u101 Z2000 101),Z2862⟩,⟨⟨Z401,Z3900,Z401,Z401⟩,Z1216,Z2259,Z3090⟩,⟨⟨(R Z586 u28 28),Z4117,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1501,(R u15 Z2391 15),Z3321⟩,⟨(R u78 Z819 78),(R (R Z1735 u33 33) u36 36),Z2624,Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3791,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),Z2064,Z2910⟩,⟨⟨Z462,Z3929,Z462,Z462⟩,(R u57 Z1245 57),Z2299,(R u121 Z3150 121)⟩,⟨⟨(R Z616 u92 92),Z4144,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u78 Z1536 78),Z2450,Z3376⟩,⟨Z922,Z1811,Z2682,Z3619⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3829,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1154,Z2135,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z496 78),Z4031,(R u78 Z496 78),(R u78 Z496 78)⟩,(R (R Z1314 u28 28) u58 58),Z2343,Z3197⟩,⟨(R u78 Z722 78),(R u63 Z1562 63),Z2487,Z3467⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1911 37),Z2771,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,(R u37 Z1972 37),(R u63 Z2815 63)⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,Z1196,Z2205,(R u121 Z3028 121)⟩,⟨⟨Z542,Z4077,Z542,Z542⟩,(R u21 Z1458 21),(R u78 Z2373 78),Z3307⟩,⟨(R u15 Z785 15),Z1641,Z2589,Z3524⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,Z1076,Z2025,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z408 1),Z3907,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1220,Z2268,(R Z3101 u92 92)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4124,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1513,(R u63 (R u15 Z2398 15) 63),Z3327⟩,⟨Z823,(R (R Z1759 u97 97) u100 100),Z2636,Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨Z474,Z3933,Z474,Z474⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3168⟩,⟨⟨(R u78 Z651 78),Z4151,(R u78 Z651 78),(R u78 Z651 78)⟩,(R u78 Z1540 78),(R (R Z2460 u44 44) u64 64),Z3412⟩,⟨Z926,(R u37 Z1875 37),Z2691,Z3635⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,(R u85 Z1166 85),(R (R Z2143 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z500,Z4039,Z500,Z500⟩,(R Z1337 u92 92),(R Z2353 u14 14),Z3207⟩,⟨(R u15 Z730 15),(R u91 Z1580 91),(R u121 Z2516 121),Z3496⟩,⟨(R u91 Z970 91),(R u101 Z1933 101),Z2790,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3745,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u92 92),(R u101 Z1986 101),(R Z2829 u53 53)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3880,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1201,Z2220,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4106 u36 36) u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1481 85),Z2382,(R Z3311 u127 127)⟩,⟨Z795,(R Z1655 u92 92),Z2606,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3778,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R Z2034 u36 36),Z2897⟩,⟨⟨(R u1 Z421 1),Z3911,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1225,(R Z2274 u100 100),Z3105⟩,⟨⟨Z598,Z4130,Z598,Z598⟩,(R Z1523 u14 14),Z2409,Z3335⟩,⟨Z897,Z1782,Z2644,Z3603⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R u121 Z2096 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z481 u14 14),Z4017,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1288,(R u101 Z2322 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u78 Z709 78),Z4165,(R u78 Z709 78),(R u78 Z709 78)⟩,Z1544,Z2473,Z3434⟩,⟨(R Z930 u81 81),(R u101 Z1891 101),(R Z2699 u100 100),Z3642⟩⟩,⟨⟨⟨Z184,Z3858,Z184,Z184⟩,(R u85 Z1170 85),Z2165,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z504 78),Z4043,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u91 Z1378 91),Z2358,(R u63 Z3227 63)⟩,⟨(R u15 Z741 15),Z1608,Z2548,Z3505⟩,⟨(R u91 Z982 91),(R u101 Z1938 101),Z2794,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3712,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z995,(R u37 Z1959 37),(R Z2803 u117 117)⟩,⟨⟨(R u78 Z284 78),Z3863,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1189,Z2170,(R u121 Z2977 121)⟩,⟨⟨Z516,Z4068,Z516,Z516⟩,(R (R u91 Z1390 91) u92 92),Z2366,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u15 Z747 15),(R (R Z1629 u28 28) u64 64),(R (R Z2565 u52 52) u58 58),Z3512⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1046 21),(R u101 Z1997 101),(R (R Z2854 u117 117) u127 127)⟩,⟨⟨Z391,Z3885,Z391,Z391⟩,Z1213,Z2253,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z567,Z4114,Z567,Z567⟩,(R u85 Z1493 85),(R u63 Z2388 63),Z3317⟩,⟨(R u78 Z816 78),Z1729,(R (R Z2618 u52 52) u59 59),Z3560⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3786,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),Z2057,Z2907⟩,⟨⟨(R u65 Z450 65),Z3923,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1232,(R u37 Z2285 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z613,Z4138,Z613,Z613⟩,Z1530,Z2437,Z3351⟩,⟨(R Z906 u17 17),Z1808,Z2677,Z3616⟩⟩,⟨⟨⟨Z152,Z3826,Z152,Z152⟩,(R u21 Z1143 21),(R Z2112 u97 97),(R u121 Z2934 121)⟩,⟨⟨(R u78 Z491 78),Z4025,(R u78 Z491 78),(R u78 Z491 78)⟩,(R (R Z1310 u28 28) u58 58),Z2335,Z3188⟩,⟨(R u78 Z719 78),(R u15 Z1556 15),Z2484,Z3447⟩,⟨Z943,(R u37 Z1907 37),Z2767,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3718,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1969 37),Z2812⟩,⟨⟨(R u78 Z290 78),Z3873,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1193,(R (R Z2195 u44 44) u59 59),(R u121 Z2981 121)⟩,⟨⟨(R u15 Z525 15),Z4072,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u21 Z1449 21),(R u78 Z2370 78),Z3304⟩,⟨(R u15 Z782 15),Z1635,Z2583,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),Z2011,Z2863⟩,⟨⟨Z403,Z3901,Z403,Z403⟩,Z1217,Z2261,Z3095⟩,⟨⟨(R Z587 u44 44),Z4120,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1504,(R u63 (R u15 Z2392 15) 63),Z3322⟩,⟨Z820,Z1755,Z2626,Z3568⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3792,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u57 Z2067 57),Z2911⟩,⟨⟨Z463,Z3930,Z463,Z463⟩,(R (R Z1256 u17 17) u27 27),(R u101 Z2304 101),(R (R Z3155 u117 117) u127 127)⟩,⟨⟨(R Z617 u92 92),Z4145,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1537,(R (R Z2456 u44 44) u64 64),Z3380⟩,⟨Z923,(R (R Z1813 u97 97) u100 100),Z2684,Z3620⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3830,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),(R u121 Z2938 121)⟩,⟨⟨(R u78 Z497 78),Z4032,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1331,Z2346,Z3200⟩,⟨(R u78 Z723 78),(R u63 (R u15 Z1563 15) 63),Z2488,Z3488⟩,⟨(R u91 Z967 91),(R u37 Z1913 37),(R Z2776 u53 53),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1025,(R u37 Z1974 37),(R u63 Z2823 63)⟩,⟨⟨(R Z323 u5 5),Z3877,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1197,Z2217,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4103 u36 36) u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u21 Z1462 21),(R u78 Z2374 78),Z3308⟩,⟨(R u15 Z786 15),Z1642,Z2591,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1077 21),Z2026,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z415 1),Z3908,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1221,(R Z2270 u100 100),(R Z3102 u92 92)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4125,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1515,(R u63 Z2399 63),Z3328⟩,⟨Z883,(R (R Z1760 u97 97) u100 100),Z2639,Z3598⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1128,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z475,Z3936,Z475,Z475⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2316 101),Z3178⟩,⟨⟨(R u78 Z654 78),Z4152,(R u78 Z654 78),(R u78 Z654 78)⟩,Z1541,(R (R Z2461 u44 44) u64 64),Z3417⟩,⟨Z927,(R u37 Z1879 37),(R Z2696 u100 100),Z3637⟩⟩,⟨⟨⟨Z178,Z3837,Z178,Z178⟩,(R u85 Z1167 85),Z2154,(R u121 Z2942 121)⟩,⟨⟨Z501,Z4040,Z501,Z501⟩,(R Z1338 u92 92),(R Z2354 u14 14),Z3208⟩,⟨(R u15 Z731 15),(R u91 Z1584 91),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3498⟩,⟨(R u91 Z971 91),(R u101 Z1934 101),Z2791,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3746,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1038,(R u101 Z1987 101),Z2838⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,Z1202,Z2221,Z3052⟩,⟨⟨(R u91 Z558 91),(R (R Z4107 u36 36) u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u85 Z1482 85),Z2383,(R Z3312 u127 127)⟩,⟨Z796,Z1656,Z2610,Z3546⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3780,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1083 21),Z2045,Z2898⟩,⟨⟨(R u65 Z434 65),Z3914,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1226,(R Z2275 u100 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z600,Z4131,Z600,Z600⟩,(R Z1524 u14 14),Z2413,Z3337⟩,⟨Z898,Z1785,Z2645,Z3604⟩⟩,⟨⟨⟨Z139,Z3821,Z139,Z139⟩,(R u21 Z1132 21),(R u121 Z2100 121),(R u121 Z2930 121)⟩,⟨⟨(R Z484 u14 14),Z4019,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1293,Z2325,(R Z3182 u64 64)⟩,⟨(R u78 Z712 78),(R u78 Z1545 78),Z2474,Z3436⟩,⟨(R Z931 u81 81),(R u101 Z1895 101),Z2753,Z3644⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3859,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1180,Z2166,(R u121 Z2973 121)⟩,⟨⟨Z505,Z4046,Z505,Z505⟩,(R u91 Z1381 91),(R u78 Z2359 78),(R u63 Z3231 63)⟩,⟨(R u15 Z742 15),Z1609,Z2551,Z3506⟩,⟨(R Z985 u81 81),(R u101 Z1939 101),Z2796,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1001,(R u37 Z1960 37),(R Z2804 u117 117)⟩,⟨⟨(R u78 Z287 78),Z3864,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1190,(R (R Z2191 u44 44) u59 59),(R u121 Z2978 121)⟩,⟨⟨(R u15 Z517 15),Z4069,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R u91 Z1391 91) u92 92),Z2367,Z3301⟩,⟨(R u15 Z748 15),(R Z1630 u64 64),(R (R Z2567 u52 52) u58 58),Z3514⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),(R u101 Z1998 101),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z396,Z3886,Z396,Z396⟩,Z1214,Z2255,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z570,Z4115,Z570,Z570⟩,Z1496,(R u15 Z2389 15),Z3318⟩,⟨(R u78 Z817 78),Z1732,(R (R Z2619 u52 52) u59 59),Z3563⟩⟩,⟨⟨⟨Z113,Z3787,Z113,Z113⟩,(R u85 Z1105 85),(R Z2058 u100 100),Z2908⟩,⟨⟨Z455,Z3925,Z455,Z455⟩,Z1235,(R u37 Z2287 37),(R u121 Z3137 121)⟩,⟨⟨(R Z614 u92 92),Z4139,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u78 Z1532 78),Z2439,Z3352⟩,⟨(R Z908 u17 17),Z1809,Z2678,Z3617⟩⟩,⟨⟨⟨Z155,Z3827,Z155,Z155⟩,(R u21 Z1144 21),Z2117,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z492 78),Z4027,(R u78 Z492 78),(R u78 Z492 78)⟩,(R (R Z1311 u28 28) u58 58),Z2340,Z3192⟩,⟨(R u78 Z720 78),(R u63 Z1557 63),Z2485,Z3449⟩,⟨Z946,(R u37 Z1908 37),Z2768,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,Z35,Z35⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1970 37),Z2813⟩,⟨⟨(R u78 Z291 78),Z3874,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1194,Z2198,(R u121 Z2982 121)⟩,⟨⟨(R u15 Z530 15),Z4075,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u21 Z1452 21),(R u78 Z2371 78),Z3305⟩,⟨(R u15 Z783 15),Z1636,Z2586,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),Z2019,Z2869⟩,⟨⟨Z404,Z3903,Z404,Z404⟩,Z1218,Z2262,Z3099⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4121,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1507,(R u63 Z2394 63),Z3323⟩,⟨Z821,Z1757,Z2627,Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨Z469,Z3931,Z469,Z469⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2307 101),Z3158⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4146,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,(R u78 Z1538 78),(R (R Z2458 u44 44) u64 64),Z3390⟩,⟨Z924,(R (R Z1814 u97 97) u100 100),Z2686,Z3632⟩⟩,⟨⟨⟨Z172,Z3831,Z172,Z172⟩,(R u85 Z1157 85),(R (R Z2140 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u78 Z498 78),Z4035,(R u78 Z498 78),(R u78 Z498 78)⟩,(R Z1335 u92 92),(R Z2351 u14 14),Z3205⟩,⟨(R u15 Z727 15),(R u63 (R u15 Z1569 15) 63),(R u57 Z2490 57),Z3491⟩,⟨Z968,(R u37 Z1914 37),(R Z2777 u53 53),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1027,Z1983,(R u63 Z2824 63)⟩,⟨⟨Z333,Z3878,Z333,Z333⟩,Z1199,Z2218,(R u121 Z3039 121)⟩,⟨⟨Z547,(R (R Z4104 u36 36) u100 100),Z547,Z547⟩,Z1470,(R u78 Z2375 78),Z3309⟩,⟨(R u15 Z787 15),(R Z1653 u92 92),Z2592,Z3530⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3775,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),Z2031,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z417 1),Z3909,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,(R Z2271 u100 100),(R Z3103 u92 92)⟩,⟨⟨Z592,Z4126,Z592,Z592⟩,Z1518,(R u63 (R u15 Z2401 15) 63),Z3331⟩,⟨Z894,(R (R Z1761 u97 97) u100 100),Z2641,Z3601⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R Z2086 u33 33),(R u57 Z2927 57)⟩,⟨⟨Z479,Z3937,Z479,Z479⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2317 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4162,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u78 Z1542 78),Z2467,Z3432⟩,⟨Z928,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2697 u100 100),Z3639⟩⟩,⟨⟨⟨Z179,Z3840,Z179,Z179⟩,(R u85 Z1168 85),Z2156,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z502 78),Z4041,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1339,(R Z2355 u14 14),Z3209⟩,⟨(R u15 Z734 15),(R (R Z1603 u79 79) u127 127),Z2541,Z3500⟩,⟨(R u91 Z980 91),(R u101 Z1936 101),Z2792,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3747,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1039 u92 92),(R u101 Z1988 101),Z2839⟩,⟨⟨Z360,Z3882,Z360,Z360⟩,Z1203,Z2222,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z560 u79 79),(R (R Z4110 u36 36) u100 100),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u85 Z1487 85),(R u63 Z2385 63),(R Z3313 u127 127)⟩,⟨Z797,(R Z1657 u92 92),Z2613,Z3548⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3782,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1085 21),Z2046,Z2900⟩,⟨⟨(R u65 Z441 65),Z3915,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1227,(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨⟨Z604,Z4133,Z604,Z604⟩,(R Z1525 u14 14),(R (R Z2432 u79 79) u127 127),Z3339⟩,⟨Z899,(R (R Z1786 u33 33) u36 36),Z2646,Z3613⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R u121 Z2931 121)⟩,⟨⟨(R u78 Z486 78),(R (R Z4022 u36 36) u100 100),(R u78 Z486 78),(R u78 Z486 78)⟩,Z1294,Z2329,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u78 Z714 78),(R u78 Z1546 78),Z2480,Z3437⟩,⟨(R Z932 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2764,Z3645⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3860,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1182,Z2167,(R u121 Z2974 121)⟩,⟨⟨Z509,Z4047,Z509,Z509⟩,(R u91 Z1384 91),Z2361,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u15 Z743 15),Z1614,Z2560,Z3508⟩,⟨Z989,(R u101 Z1940 101),Z2797,Z3707⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925283) (lf 57349) (lf 57349)) (lf 88859811120685952352403462) (lf 1925327) (lf 68726792364093)) (node (node (lf 92919001325701) (lf 15772336214) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 1810581) (lf 3309863)) (node (lf 12147925125) (lf 1499191) (lf 17248821457) (lf 3277149)) (node (lf 8117414157133615939724) (lf 4228309039) (lf 139104396091565) (lf 10200834072))) (node (node (node (lf 4630585349) (lf 15771959336) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 15906611405) (lf 909375)) (node (node (lf 1171471) (lf 138553766936676) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 2039961) (lf 3211569)) (node (lf 100615582834835) (lf 855784546461073558) (lf 1062977070777794724) (lf 3309933)) (node (lf 88521357631633) (lf 21475344444) (lf 132507191861423) (lf 86871887822876))) (node (node (node (lf 1543577607) (lf 12214362166) (lf 1543577607) (lf 1543577607)) (lf 8560118005452542083208) (lf 1712209) (lf 3293443)) (node (lf 97316510998665) (lf 97318390276241) (lf 12839492372788972978204) (lf 3473729)) (node (lf 1253401) (lf 12819341499) (lf 1071983720075411622) (lf 3506553)) (node (lf 1351717) (lf 13758931077) (lf 132507057660081) (lf 92369580261406))) (node (node (node (lf 22541666164743) (lf 15302418532) (lf 22541666164743) (lf 22541666164743)) (lf 4094042157) (lf 123709085556881) (lf 3424537)) (node (lf 15944596496403) (lf 1482805) (lf 6510305367) (lf 3539273)) (node (lf 120409073901723) (lf 4094009373) (lf 893035) (lf 83572547584016)) (node (lf 125906229436549) (lf 963883583311200390) (lf 991333) (lf 12080021539)))) (node (node (node (node (lf 1204357) (lf 16644333688) (lf 1204357) (lf 1204357)) (lf 100616656707719) (lf 5436448837) (lf 139105067180253)) (node (node (lf 756688309946753156) (lf 125359358771296) (lf 756688309946753156) (lf 756688309946753156)) (lf 4228243471) (lf 1761367) (lf 3457321)) (node (lf 30238247673875) (lf 170428463505430) (lf 15504023779) (lf 3440993)) (node (lf 88521357615247) (lf 516143) (lf 8855504637150434525356) (lf 100065759117336))) (node (node (node (lf 4630814725) (lf 100067638165556) (lf 4630814725) (lf 4630814725)) (lf 1333091880732508168) (lf 663631) (lf 141304224686305)) (node (node (lf 96217938927759) (lf 136354877866086) (lf 96217938927759) (lf 96217938927759)) (lf 3288703017) (lf 16846119067) (lf 3506485)) (node (lf 118208171548823) (lf 101717107875993) (lf 196819964190758) (lf 3342703)) (node (lf 123705863954577) (lf 565315) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 4764917767) (lf 125356540198966) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 6510223437) (lf 3514795)) (node (lf 7674638247921714299016) (lf 797232803100295312) (lf 139103053766813) (lf 3178821)) (node (lf 153933305790472) (lf 12819325083) (lf 136905372803303) (lf 3375485)) (node (lf 55528894308389) (lf 1630279) (lf 8892402629997261095088) (lf 13087522846))) (node (node (node (lf 22541666164741) (lf 1597547) (lf 22541666164741) (lf 22541666164741)) (lf 12685025453) (lf 1080978823360118928) (lf 3293467)) (node (lf 29138736029701) (lf 101716973740181) (lf 794703) (lf 3260747)) (node (lf 1286173) (lf 103916399665309) (lf 1925347) (lf 100065222246416)) (node (lf 1368103) (lf 4765294601) (lf 827445) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 100066832859176) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 7315497029) (lf 141304224653501)) (node (node (lf 112709673787525) (lf 131956428636256) (lf 112709673787525) (lf 112709673787525)) (lf 11879702671) (lf 118211594469526) (lf 3195179)) (node (lf 30238247673863) (lf 105015777091751) (lf 1603340847750348836) (lf 3539297)) (node (lf 105014032031895) (lf 105015911309471) (lf 7584211047) (lf 123155503644696))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 909391) (lf 141304157569248)) (node (node (lf 113810124955783) (lf 16643981419) (lf 113810124955783) (lf 113810124955783)) (lf 3288670225) (lf 53332555816989) (lf 3473719)) (node (lf 100615985488019) (lf 136901614280873) (lf 131407277777063) (lf 3482023)) (node (lf 1008894837687255184) (lf 1728707) (lf 1657386792661942320) (lf 125354795368476))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 7584096337) (lf 3293455)) (node (lf 1204243) (lf 1080961228892078224) (lf 139103322218701) (lf 3211591)) (node (lf 12416393353) (lf 9224227824150620029082) (lf 132506789388457) (lf 3473789)) (node (lf 88255274414894044026257412) (lf 6912794631) (lf 2056419) (lf 126454441230366))) (node (node (node (lf 1677860873) (lf 16643981379) (lf 1677860873) (lf 1677860873)) (lf 15906218149) (lf 14698602707) (lf 3440925)) (node (lf 99516339626131) (lf 103916265447573) (lf 6107619359) (lf 3178833)) (node (lf 10478164980977407000588) (lf 139100905971885) (lf 62129722662957) (lf 125353990062096)) (node (lf 56628540153895) (lf 180325276237832) (lf 16712016057) (lf 14362632278)))) (node (node (node (node (lf 873787397950718084) (lf 123156577386536) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 15906513101) (lf 1153060609606910140)) (node (node (lf 95118293049477) (lf 15301697636) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 16711950551) (lf 3326251)) (node (lf 47830836371463) (lf 855785096552530086) (lf 1062977070778040516) (lf 3424615)) (node (lf 855771900802187406) (lf 105015844126878) (lf 7449927727) (lf 15771828248))) (node (node (node (lf 11074183301) (lf 15772057652) (lf 11074183301) (lf 11074183301)) (lf 128105521225897) (lf 16040714439) (lf 3195139)) (node (node (lf 10035244958226898321416) (lf 136355548954736) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 91882494582086001678942224) (lf 68725987057693) (lf 3350935)) (node (lf 118208171532423) (lf 1116994424494424216) (lf 1071984270166999238) (lf 3375481)) (node (lf 1351843) (lf 5167947781) (lf 132507192107185) (lf 136349911810076))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 132506252353743) (lf 3277077)) (node (lf 10403094675) (lf 12550856883) (lf 14832738461) (lf 3408201)) (node (lf 87421711769747) (lf 8389107771) (lf 1117020816129425576) (lf 3441023)) (node (lf 99517145063557) (lf 118211393151111) (lf 1859763) (lf 136350046027806))) (node (node (node (lf 92918464454791) (lf 123159664394326) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488437388) (lf 1728709) (lf 3309861)) (node (lf 12147957909) (lf 846777897163571348) (lf 6510321745) (lf 3473751)) (node (lf 121506572230797) (lf 1135011022429847708) (lf 139104396091621) (lf 136349106503696)) (node (lf 56628540137479) (lf 1679555) (lf 16846119099) (lf 15302156388))))) (node (node (node (node (node (lf 155655) (lf 16107044899) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 1794243) (lf 1711436585126035516)) (node (node (lf 684626317392527492) (lf 131955757547606) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228243495) (lf 1613973) (lf 3326247)) (node (lf 6641530511650192507012) (lf 34638307581975) (lf 15101206689) (lf 3293533)) (node (lf 8117414155484147122316) (lf 4228309023) (lf 139104127590605) (lf 10939990040))) (node (node (node (lf 2483134469) (lf 131952670539816) (lf 2483134469) (lf 2483134469)) (lf 10920688686960707141640) (lf 15906480269) (lf 25636487230)) (node (node (lf 9961593097067841052678) (lf 15435915366) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 3288719401) (lf 136354475983000) (lf 3375413)) (node (lf 118207768879251) (lf 101717107974313) (lf 1892455) (lf 3244399)) (node (lf 123705863954589) (lf 21475344432) (lf 131407143362735) (lf 10940022812))) (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123400) (lf 6510223439) (lf 3326211)) (node (lf 97317584773257) (lf 132503030833321) (lf 15101305051) (lf 3506497)) (node (lf 13745439023113) (lf 12685107379) (lf 132506789404901) (lf 3539321)) (node (lf 29140078370853) (lf 125907840311429) (lf 141303419314353) (lf 98966650126366))) (node (node (node (lf 1677795335) (lf 15435874371) (lf 1677795335) (lf 1677795335)) (lf 4094009381) (lf 132505178579089) (lf 3473689)) (node (lf 29138736029715) (lf 33538661720085) (lf 794715) (lf 3162443)) (node (lf 981886983952629915) (lf 8389107757) (lf 909419) (lf 9663963152)) (node (lf 6641602578041397330052) (lf 1035941177349128326) (lf 991285) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 16912449571) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 6241787981) (lf 139105067180221)) (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (lf 91277957943850287122137102) (lf 5839052823) (lf 3506473)) (node (lf 47830433718291) (lf 170427993604118) (lf 8634112179769926238370) (lf 3473761)) (node (lf 88521357582479) (lf 516127) (lf 9298240007368015970476) (lf 10201096216))) (node (node (node (lf 9463472261) (lf 12080144436) (lf 9463472261) (lf 9463472261)) (lf 1333091880732491784) (lf 7449747535) (lf 141303956250849)) (node (node (lf 113810124972175) (lf 138553901154406) (lf 113810124972175) (lf 113810124972175)) (lf 62125695672361) (lf 1126020867820241050) (lf 3522869)) (node (lf 100615582834823) (lf 136901614297257) (lf 196819494158374) (lf 3375473)) (node (lf 123705863938201) (lf 581699) (lf 1657386792662171728) (lf 13087506460))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 7583965261) (lf 3547567)) (node (lf 7674638256168252850316) (lf 1080961229026328744) (lf 15101305037) (lf 3227973)) (node (lf 153933305774088) (lf 16845889723) (lf 132506789404841) (lf 3391869)) (node (lf 55528088969221) (lf 6912860231) (lf 9445818464107209818288) (lf 117658348077086))) (node (node (node (lf 1677795333) (lf 1925315) (lf 1677795333) (lf 1677795333)) (lf 15906250925) (lf 1761491) (lf 3326235)) (node (lf 29139004465157) (lf 103915996995749) (lf 6510207007) (lf 3293515)) (node (lf 33537050976269) (lf 139100906021045) (lf 2056427) (lf 9664225296)) (node (lf 30239724216359) (lf 180325276237892) (lf 2039929) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 11274838056) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 7315628109) (lf 141304224522429)) (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 1843415) (lf 3244331)) (node (lf 47830433718279) (lf 105015777091735) (lf 130307766132901) (lf 3391845)) (node (lf 7010483411371519295630) (lf 105015642808479) (lf 62129856897103) (lf 125354526933016))) (node (node (node (lf 10000375941) (lf 125356405981236) (lf 10000375941) (lf 10000375941)) (lf 101716705222823) (lf 14027448519) (lf 141303889133792)) (node (node (lf 113811198828687) (lf 16644923512) (lf 113811198828687) (lf 113811198828687)) (lf 7583703081) (lf 68725718605853) (lf 3506487)) (node (lf 118208171532435) (lf 833265998702641304) (lf 128108608413863) (lf 3506545)) (node (lf 1335331) (lf 1859779) (lf 1657386792527724592) (lf 126454307012636))) (node (node (node (lf 13355835527) (lf 136351656640566) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 6510223377) (lf 3440913)) (node (lf 1543675923) (lf 12282405043) (lf 123709890863261) (lf 3227975)) (node (lf 6789122479188201341064) (lf 1548349) (lf 136904835899561) (lf 3539325)) (node (lf 99517413531813) (lf 56630687883271) (lf 2056403) (lf 10604077086))) (node (node (node (lf 2751602697) (lf 16644595832) (lf 2751602697) (lf 2751602697)) (lf 12684992653) (lf 14430134419) (lf 3490077)) (node (lf 10537312403) (lf 101716973625493) (lf 712783) (lf 3211601)) (node (lf 10478164998020038606868) (lf 139100905971869) (lf 68727060930637) (lf 126453501706256)) (node (lf 56627600613383) (lf 180325276221448) (lf 140754200363192) (lf 15033172003)))) (node (node (node (node (lf 1089541) (lf 125355600674856) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 14832738501) (lf 1153060609606779068)) (node (node (lf 112710479093893) (lf 15772450916) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 16711868569) (lf 3440943)) (node (lf 47832446984199) (lf 855785096552530070) (lf 1062977070778040484) (lf 3457383)) (node (lf 855771900802154638) (lf 105015575691422) (lf 110620845065368920025317422) (lf 131951596797976))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 13893165199) (lf 3227907)) (node (node (lf 10035389090457605750796) (lf 138554572243056) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 97318524493969) (lf 68725718491165) (lf 3375425)) (node (lf 118209782210711) (lf 1531963) (lf 1071984270166999206) (lf 3424633)) (node (lf 1368227) (lf 6778560517) (lf 132507057856721) (lf 138548935098396))) (node (node (node (lf 7305658333200028598407) (lf 15033172035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 123709085573265) (lf 3277079)) (node (lf 10403111059) (lf 12282388627) (lf 16980353181) (lf 3424585)) (node (lf 102815008792731) (lf 4094074925) (lf 1117024664621465768) (lf 3473791)) (node (lf 125906229469349) (lf 127007486173319) (lf 1728691) (lf 138549069316126))) (node (node (node (lf 92919001325703) (lf 125358687682646) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 1728661) (lf 3326245)) (node (lf 99516339626117) (lf 828761849185206420) (lf 193520556802128) (lf 3490135)) (node (lf 6936696433977169445004) (lf 1564735) (lf 132507057823949) (lf 138548129792016)) (node (lf 88858040197222780681601030) (lf 1794253) (lf 1135045110511911098) (lf 15436374118))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107462768) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 1053962173398220994) (lf 141304224768237)) (node (node (lf 756688309476966532) (lf 136353804124246) (lf 756688309476966532) (lf 756688309476966532)) (lf 3154436111) (lf 14832672917) (lf 3375401)) (node (lf 1237015) (lf 1396149973036613654) (lf 17248821409) (lf 3318163)) (node (lf 8117414157133615890572) (lf 516151) (lf 139104127590573) (lf 92369177608216))) (node (node (node (lf 2483200005) (lf 136350717116456) (lf 2483200005) (lf 2483200005)) (lf 1333091880732508196) (lf 8707854109071898083468) (lf 141304224751857)) (node (node (lf 9961593105864873598982) (lf 15772467302) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62125695688745) (lf 761947) (lf 3391797)) (node (lf 87421443301511) (lf 101717107974297) (lf 61029808136231) (lf 3285391)) (node (lf 88521357598865) (lf 21475328048) (lf 1080995317913600174) (lf 92369446043676))) (node (node (node (lf 4764803079) (lf 117659958689846) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034107016) (lf 7583965263) (lf 3350935)) (node (lf 6493974569610265067656) (lf 132503030833297) (lf 16980353243) (lf 3522881)) (node (lf 153933305790484) (lf 12685107355) (lf 136904835916005) (lf 3187075)) (node (lf 55528357437477) (lf 15369543813) (lf 9445818464107210014928) (lf 100066161770526))) (node (node (node (lf 2751537159) (lf 15436636262) (lf 2751537159) (lf 2751537159)) (lf 7315365933) (lf 132506252353681) (lf 3490073)) (node (lf 15944596496389) (lf 1387141674136010772) (lf 6510272591) (lf 3195211)) (node (lf 981886983818403986) (lf 8389107741) (lf 1941739) (lf 92368640737296)) (node (lf 8412490009117514285188) (lf 1035945575395639430) (lf 1024101) (lf 12214255651)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (lf 127004935774343) (lf 7315529805) (lf 139105067049149)) (node (node (lf 42333143965709) (lf 15033262176) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 188022327394326) (lf 3522857)) (node (lf 30238650343447) (lf 1396149973036613654) (lf 1876069) (lf 3490145)) (node (lf 105014166282391) (lf 4228341815) (lf 9298226494919463764140) (lf 13087473688))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 97318121824421) (lf 5436465167) (lf 141304157634800)) (node (node (lf 113811198713999) (lf 16107044971) (lf 113811198713999) (lf 113811198713999)) (lf 3288702993) (lf 1810525) (lf 3359031)) (node (lf 118207768879239) (lf 136901614297241) (lf 1612349146650951718) (lf 3441009)) (node (lf 123705863938193) (lf 1614019) (lf 1657386792662171696) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 12214689846) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 5436448785) (lf 3383707)) (node (lf 7674638256168252850312) (lf 1080961229026328720) (lf 16980386013) (lf 3293509)) (node (lf 10805780631) (lf 12550824091) (lf 136904835915945) (lf 3416479)) (node (lf 55528894341157) (lf 6912925767) (lf 9445818464106941382832) (lf 123155906297886))) (node (node (node (lf 2751537157) (lf 16107044931) (lf 2751537157) (lf 2751537157)) (lf 12684992677) (lf 1794259) (lf 3375389)) (node (lf 10182836931262867980292) (lf 103915996995733) (lf 794655) (lf 3342667)) (node (lf 51131384569877) (lf 139100906021021) (lf 1941613) (lf 117657408552976)) (node (lf 56628003282983) (lf 1477224662940811272) (lf 3080313) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 100344827939109294114897932) (lf 139104127525053)) (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 2040023) (lf 3260715)) (node (lf 47832447000599) (lf 101717107859607) (lf 128108474179749) (lf 3539301)) (node (lf 720663361889681550) (lf 105015844192430) (lf 62129856897071) (lf 126454038577176))) (node (node (node (lf 11074117765) (lf 126455917625396) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 16040730831) (lf 3162371)) (node (node (lf 927837191354310790) (lf 16912449643) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695639569) (lf 68725987057741) (lf 3522871)) (node (lf 118209782145171) (lf 1116994424628740248) (lf 127008828350631) (lf 3539313)) (node (lf 303139) (lf 1613893) (lf 141303419363565) (lf 15771861020))) (node (node (node (lf 11208417415) (lf 138550679928886) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 7583965201) (lf 3522833)) (node (lf 1812127763) (lf 12550840499) (lf 139103322218653) (lf 3293511)) (node (lf 1269787) (lf 4094124085) (lf 136905372803241) (lf 3359103)) (node (lf 95119098552453) (lf 98531217821735768159698950) (lf 2056371) (lf 15771877406))) (node (node (node (lf 2751668233) (lf 16912449603) (lf 2751668233) (lf 2751668233)) (lf 15906349229) (lf 14698569875) (lf 3522845)) (node (lf 12147925139) (lf 103915996881045) (lf 712735) (lf 3359063)) (node (lf 10478164998020038557708) (lf 139100905906333) (lf 110016824881924623630434348) (lf 15771762704)) (node (lf 30239724199943) (lf 12175328519692063703106) (lf 16980599003) (lf 15033720928)))) (node (node (node (node (lf 872488965) (lf 126455112319016) (lf 872488965) (lf 872488965)) (lf 1384489) (lf 15906480325) (lf 1139548160517701820)) (node (node (lf 112711552966797) (lf 131956697071716) (lf 112711552966797) (lf 112711552966797)) (lf 16040452239) (lf 2040033) (lf 3457327)) (node (lf 84023517546408279781031942) (lf 828762948696850582) (lf 1044961022799544484) (lf 3506535)) (node (lf 855771350710796430) (lf 175926021685296) (lf 132507192058063) (lf 136349643374616))) (node (node (node (lf 7231862348606289805445) (lf 136351522422836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123428) (lf 16040714383) (lf 3252619)) (node (node (lf 10035389090457605750792) (lf 138555109113976) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030849705) (lf 12839492374438441861196) (lf 3408193)) (node (lf 118209782145159) (lf 4228358203) (lf 1044962122311188646) (lf 3449251)) (node (lf 1466531) (lf 11953940561512599404548) (lf 132507057856689) (lf 10603487262))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 132505178595473) (lf 3375385)) (node (lf 7748434236364146507923) (lf 12550824083) (lf 139103053652125) (lf 3457353)) (node (lf 120407194837147) (lf 4094074909) (lf 1117024664621449384) (lf 3506559)) (node (lf 125905424130181) (lf 127008023044231) (lf 137454121795762) (lf 11274616867))) (node (node (node (lf 84122371432581) (lf 126458199326806) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 14161584277) (lf 3211559)) (node (lf 10537312389) (lf 846776247694688404) (lf 15101305041) (lf 3539287)) (node (lf 8117288054694580748428) (lf 4228341815) (lf 132507057823917) (lf 85772107743256)) (node (lf 88859811084653856798556166) (lf 1695939) (lf 2072701) (lf 1925155))))) (node (node (node (node (node (lf 1106053) (lf 16643981347) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 1679437) (lf 141304224768189)) (node (node (lf 756688309946753158) (lf 138552827412566) (lf 756688309946753158) (lf 756688309946753158)) (lf 7449468967) (lf 120960373522580) (lf 3424553)) (node (lf 17044108140563) (lf 170428463505446) (lf 1153045214430625952) (lf 3375457)) (node (lf 1302559) (lf 4228243487) (lf 130307497500845) (lf 98966247473176))) (node (node (node (lf 4630683653) (lf 138549740404776) (lf 4630683653) (lf 4630683653)) (lf 1333088032240467976) (lf 5436465223) (lf 141304224751841)) (node (node (lf 87420906365063) (lf 131956831289446) (lf 87420906365063) (lf 87420906365063)) (lf 7583703087) (lf 16846135515) (lf 3424565)) (node (lf 100615985504407) (lf 136901614297269) (lf 196819964190790) (lf 3309935)) (node (lf 123705863954585) (lf 1597507) (lf 1076488969238724782) (lf 98966515908636))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 62128917192783) (lf 3482023)) (node (lf 7674566190327676371080) (lf 132503030800529) (lf 14832853149) (lf 3547567)) (node (lf 1261021641035644936) (lf 16845873339) (lf 128108608659625) (lf 3219847)) (node (lf 29139809902597) (lf 1026932878448541828) (lf 9445818464107210014896) (lf 10603749406))) (node (node (node (lf 13745036271621) (lf 1925187) (lf 13745036271621) (lf 13745036271621)) (lf 11879686309) (lf 1080987069898670284) (lf 3522841)) (node (lf 29139004497941) (lf 103916265447603) (lf 794711) (lf 3244363)) (node (lf 981886983952621714) (lf 95509714816837451367415836) (lf 1958123) (lf 98965710602256)) (node (lf 8412526040113556504708) (lf 5436399685) (lf 1024053) (lf 12215148598)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 6241755205) (lf 141304224653533)) (node (node (lf 86321394720901) (lf 15772418144) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 14430036119) (lf 3162411)) (node (lf 47830836387863) (lf 101717107957927) (lf 59930162274341) (lf 3514795)) (node (lf 87421577519247) (lf 4228309039) (lf 1957999) (lf 117657945423896))) (node (node (node (lf 11074084997) (lf 117659824472116) (lf 11074084997) (lf 11074084997)) (lf 101716168335525) (lf 647239) (lf 141304157634784)) (node (node (lf 96217938911367) (lf 16108052592) (lf 96217938911367) (lf 96217938911367)) (lf 7583703085) (lf 68725987057755) (lf 3424567)) (node (lf 118209782161559) (lf 101716973658265) (lf 131407277777095) (lf 3457393)) (node (lf 1008894837821505688) (lf 1630403) (lf 13577312605488510795824) (lf 123155772080156))) (node (node (node (lf 13355786375) (lf 15772074038) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 62128917192781) (lf 3211535)) (node (lf 7674638256168252833928) (lf 1080961229026295952) (lf 15101304989) (lf 3342661)) (node (lf 10268893321) (lf 16845856923) (lf 136905372803301) (lf 3441021)) (node (lf 88255274378863047984037892) (lf 5839052807) (lf 9445818463007429755056) (lf 125354929586206))) (node (node (node (lf 22541666230281) (lf 16107724912) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 1728659) (lf 3391773)) (node (lf 99516071190675) (lf 103916265447589) (lf 745559) (lf 3490125)) (node (lf 10478020865789331144716) (lf 103915996946589) (lf 62129722662989) (lf 123154966773776)) (node (lf 30239321546759) (lf 180324605132808) (lf 17249018041) (lf 14362001443)))) (node (node (node (node (lf 1597587) (lf 117659019165736) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 14027432133) (lf 1153060609606910172)) (node (node (lf 112711552868493) (lf 126459138850916) (lf 112711552868493) (lf 112711552868493)) (lf 11745419407) (lf 1761433) (lf 3309867)) (node (lf 47832446984211) (lf 105015642742935) (lf 130307497435301) (lf 3359079)) (node (lf 855771900802187414) (lf 105015844192414) (lf 7584210991) (lf 10201423896))) (node (node (node (lf 13221601413) (lf 12080472116) (lf 13221601413) (lf 13221601413)) (lf 101716168335497) (lf 14027448463) (lf 3187075)) (node (node (lf 1187857) (lf 16913358972) (lf 1187857) (lf 1187857)) (lf 7583703057) (lf 53332555702301) (lf 3277117)) (node (lf 100615985488007) (lf 1116994424628641944) (lf 131407143297191) (lf 3252619)) (node (lf 319523) (lf 6778626117) (lf 132507192107217) (lf 131951865233436))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 101553901350691461298487312) (lf 3227925)) (node (lf 10134659219) (lf 12148170899) (lf 16980353229) (lf 3375433)) (node (lf 10404369013426501148690) (lf 4094124061) (lf 1080992019110461608) (lf 3383707)) (node (lf 125905692598437) (lf 127008023109831) (lf 1859795) (lf 131951999451166))) (node (node (node (lf 84122371432583) (lf 16913031292) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 1810643) (lf 3178789)) (node (lf 99516071190661) (lf 846777897163571364) (lf 1843297) (lf 3424599)) (node (lf 103914386186389) (lf 851282596235411612) (lf 110016824868412175078228012) (lf 131951059927056)) (node (lf 56628540203047) (lf 1695949) (lf 16980598971) (lf 15301640227)))) (node (node (node (node (lf 1409359877) (lf 11275165736) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 13758931085) (lf 1153060608667254972)) (node (node (lf 918828892453707908) (lf 136354743648356) (lf 918828892453707908) (lf 918828892453707908)) (lf 8781505959783715618958) (lf 1843353) (lf 3178801)) (node (lf 87421443301523) (lf 855785096552431766) (lf 1062975421309026468) (lf 3539303)) (node (lf 88521357631641) (lf 175926021685296) (lf 132507192058031) (lf 138548666662936))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 1071971074416623758) (lf 3260675)) (node (lf 10035389090457605734408) (lf 132503030849681) (lf 12839366271999406604316) (lf 3440961)) (node (lf 7895918115861830975622) (lf 4228341787) (lf 1071984270166769830) (lf 3473785)) (node (lf 1859747) (lf 15369609413) (lf 141303419347121) (lf 10940039198))) (node (node (node (lf 13745036271623) (lf 15301640259) (lf 13745036271623) (lf 13745036271623)) (lf 3288703013) (lf 132506252353741) (lf 3408153)) (node (lf 1220629) (lf 6863008549520194945170) (lf 9298167940976811278492) (lf 3490121)) (node (lf 120407194820755) (lf 8389107765) (lf 1925227) (lf 3539327)) (node (lf 125906229502117) (lf 1035945575865442498) (lf 1024121) (lf 11275624488))) (node (node (node (lf 92918464454789) (lf 14362173526) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 1810629) (lf 3227943)) (node (lf 12147990677) (lf 846777897163456660) (lf 15101304993) (lf 3178845)) (node (lf 8117414157133615939732) (lf 516155) (lf 139104396091597) (lf 86871619387416)) (node (lf 88859811120682653817520134) (lf 1794255) (lf 8389369917) (lf 1335403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd7430e84db0f71 0x1cf438448bf86a6 0xb4c18d48c18cc2 0x3ec0ec82fe9187) (w 0x66c02b843e918b 0x94c147829302ce 0x1c4e3a68712918f 0x14aa37ac7570de9)) (q (w 0x191e37c86470e36 0x197437cc7570d59 0x514465c3091193 0x1d2e3a6874a919b) (w 0x60e20f841b0305 0x233e03080690009 0x9241c781eb060d 0x18f433b8693039e))) (q (q (w 0x1431a863b0c6e 0x23462ec853a839f 0x188a469c1150289 0x1bd432e48d58b22) (w 0x23663ab875491af 0x47e08f81250031 0x20ec41f85791065 0x19be3a6866e91b7)) (q (w 0x1a9a46ec74d0d79 0x15e428c46a78e7a 0x2386105853c91bf 0x1b0c471c70f0e19) (w 0xe7446e86a491cb 0x226c12d439d85ca 0x23760dc81d303b6 0x1aea473c7570d75)))) (q (q (q (w 0xe8c18388e98df2 0x23b60e9825a91d7 0xa161448285060d 0x1caa477c6ad060d) (w 0x23ce38b88f18eae 0x186247ac5790c3d 0x192433948f78baa 0x1a5c38286ea8ce7)) (q (w 0xc7247cc24907ea 0xb5c17c48fb8412 0x6247fc0f511fb 0x191434c490181ea) (w 0xdcc30d46998492 0x24162fb825a9207 0x1a92483c37b0745 0x21cc00c49098e9a))) (q (q (w 0x15fc30f48739012 0x6226ec4dd1217 0x82c29f490d82b2 0x2446101831e921f) (w 0x17ca473c8e70ea9 0x67c3e649138662 0x6ec120419f8356 0x1cf439d41ab8372)) (q (w 0x1c5a48ac6bf0e77 0x15e42e247178eae 0x24662fa84aa922f 0x1d5234bc6970491) (w 0x834121475591e2 0x160416185ce91e3 0x239e47388d49237 0x1f263df87c90031))))) (q (q (q (q (w 0x48e094812d0246 0x1fc442c811f0f95 0x23a41d0411f8246 0x4b608089008247) (w 0x24062c685c90c61 0xc1248ec2a10749 0x1934477430591d2 0x23ae1c288ea91d3)) (q (w 0xc1a477c385060d 0x1afa48fc3850246 0x1772490c6870e7a 0x1cf437b49238bf2) (w 0x24961c583a28def 0x1c24493c73d0db5 0x1aba495c3f11253 0x1cc3b046af8e7a))) (q (q (w 0x1a4c39b863a925b 0x120c17f492f800a 0x76c28d851d0c22 0x24ce1b8825a9263) (w 0x1cb4343c73d0d0d 0x24ce1b58932926b 0x24de24a84e70f1d 0xc2a476c8ed05f5)) (q (w 0xbea49cc64d0d5a 0x23a436b493b85a6 0x57426484aa91d3 0x24fe16a825a927b) (w 0x17724a0c3850745 0x96a4a1c2dd0bee 0xe524a2c36d06ea 0x251e0cd81950692)))) (q (q (q (w 0x372321c6450c85 0x9b412d464585ae 0x230c17d82f90722 0xb642ee494985a6) (w 0x1bea4a6c5f91297 0x3c447e494f8e1e 0x254616c825a91fb 0x13ea4a9c8e50741)) (q (w 0x9ac2e2495588a2 0x1bec24649578b9a 0x1bee18686b30c92 0xe8a4acc1a10199) (w 0xacc114495b8566 0x1b7c324868b12bb 0x1d44afc45107e2 0x258e40b888312c3))) (q (q (w 0x24742e649658b9a 0x259e38786de923b 0x192c33349698d16 0x5224b5c14b0ccf) (w 0x18ec002496d820a 0x56c0cb496f8c7a 0x25ce238892292e3 0x5124bac07507dd)) (q (w 0x11042e44977820a 0x8444a8831a92f3 0xb4c17b497b8376 0x1a36325868c92fb) (w 0x6235ac64b0d69 0xbe4462897f85ae 0x2606103825a918b 0x1d44c1c45107e1)))))) (q (q (q (q (q (w 0x1aae32586aa930b 0x24ea497c92f0491 0x24a427d4987864e 0x262622883ea9253) (w 0xfd2349c6930491 0xda412d46e78dce 0xcc4462898b86de 0xbe40ec897e918b)) (q (w 0xd1c476497f85fe 0x1cba476c56b0baa 0x1c2e385872f8e62 0x96c10b85f71295) (w 0x17344ab828d0466 0x57425549578376 0x1a943a6865e931b 0x16cc32587348d4b))) (q (q (w 0xe417c464b8d8a 0x263e13682f88e9b 0x198c36ec7310db9 0x25f24c9c14b1323) (w 0x1afc1d14995864e 0x1d40388764932f 0x1d44c989829333 0x267646084fa9337)) (q (w 0xc9c461499f8296 0x268e2c2851a9343 0x5220e7c1c7039d 0x124d2c30d1192) (w 0x73a31ac6370c6a 0x1cc434441cf8392 0x85a344c6630c6f 0x522462c1bb118a)))) (q (q (q (w 0x233c00289a78222 0x101231dc63d0c76 0x1cf4330463d82ba 0x514467c6bf0cc3) (w 0x25b24d5c3a31353 0xe0c18649ad80ba 0x1f1608787c4935f 0x25924d8c3af07c1)) (q (w 0x25961e4843307ae 0x25944d9c4951361 0x14cc29b805903d2 0xa3410384e7126e) (w 0x26de13a8376936b 0x186c30b8945068a 0x52a4dcc5dd08ee 0x39c3db49bb80d6))) (q (q (w 0x26fe2f487ce937b 0xf821cec0e70739 0x27061d785cd0866 0x1db43d689590f95) (w 0x247c15b835d09da 0x20bc21d843311d6 0x7a424a89b1108a 0xcc410584e700b2)) (q (w 0x14cc2f982370466 0x12544e08882846f 0x14dc02c8233046e 0x8ce27385330be6) (w 0x1f2c3d6838b0739 0x6741a989450392 0x15e44dc861b10f6 0x255c2e285d308ee))))) (q (q (q (q (w 0x25944b082a11106 0x2204417843b0866 0xc3c24a88171362 0x85c19383150622) (w 0xf244da84e70466 0x14dc02c81e90376 0x14cc2f989370a6a 0xe3415581ce8467)) (q (w 0x8a411381090222 0x1ab4345830b060e 0x1b5c36f864d0c92 0x211441780751306) (w 0x215c3f7887f102e 0x251c4d680cc839f 0x1eb43b6865d0342 0xd7415082b70c9a))) (q (q (w 0x247c47582070d5a 0x10cc1c281cf060e 0x211444187cb0876 0xf241d783e1105e) (w 0x13b4273805903d2 0x258a0e7c625092a 0x139c0e7820b092a 0x73e31281e90792)) (q (w 0x24da11bc4e71101 0x19da0e7c233039e 0x24cc4bf430f8e8a 0xc460dd82070662) (w 0xf5c1cec4e712c5 0x1640f483c91366 0x193624a82368c93 0x73c09686490622)))) (q (q (q (w 0x6ec1d782330c4a 0x620e7c93700b2 0x176c16b84870062 0x74c13482fb048a) (w 0x62018c12d12fe 0xbec2ee81d908de 0x137c018893f025a 0xfdc1ff8401118a)) (q (w 0x25fc476849507c2 0x14cc10582070662 0x6ec02c812d0a6a 0x139c40b4031875e) (w 0x13dc01884950467 0x73c2fd4311839e 0x1641d783e107fe 0x19261e2851c89bf))) (q (q (w 0x19242c685c90739 0x137c2ee846f0032 0x7a41e482e705de 0x24dc29a85370a66) (w 0x13dc0e780310376 0xfdc14682530496 0x9541d783e10866 0x192448042e780b2)) (q (w 0x13dc17d82d70032 0xf8421983f7025a 0x24021cec5f3075e 0x11bc26fc01903c2) (w 0xf8421983f70bba 0xe7417585f3075e 0x92c12a828d05ce 0x14dc29a81cf09ee))))))) (q (q (q (q (q (q (w 0xb9e0dd80590a66 0xb9a1cec0750291 0xffc12981cf0bf6 0x16412a83af07c2) (w 0x139c4b242e7892a 0x14dc29981e90bde 0x24dc02c83af07c2 0xbfc16b84de8dbf)) (q (w 0x14cc36f85f305f2 0xc40dd812d0a6e 0xa3412584f7039e 0xf8421983f705ce) (w 0x16412a83af092a 0x137e467814885cf 0xa8403a86df874a 0x640f0858d0b92))) (q (q (w 0x2684318846f020a 0x96c1a383410bba 0xf841fb84010866 0xbe4136849506a6) (w 0xc9c16989870be6 0xc418882e7042e 0x6ec27b83af025a 0x14d429b853300b2)) (q (w 0x1232018c1cf126e 0xd1c1bc412d820a 0x3a40a542e784ea 0xf860e482268623) (w 0x26c229ac15902fd 0x24c06548c580b2 0x5fc047890c91db 0x2406241847f030a)))) (q (q (q (w 0x32a486c9910291 0x139c443493f858a 0x179c24a81cf128f 0xf8603a83e0839f) (w 0x255e23782db0bb9 0x2566079815901b9 0x20ba4b0c46f05b6 0xc40e7896389ce)) (q (w 0x25ac388403187ae 0x16401889b2839f 0x239427d40318942 0x1f603e80c691cb) (w 0x1ab635687570d09 0x5fa3abc6250b99 0xd342ee496582ba 0x1b0c1d2434d869e))) (q (q (w 0x13ec1a7c70d0e1e 0x25ae15883a48e1b 0x17ca182c3050745 0x10ec31e497f864e) (w 0x18f61d7819b032e 0xe924c1c9350451 0xd941d249919352 0x26b6344814a9353)) (q (w 0x8a24dac0750452 0x11541f849b980ea 0x270e05480cc9383 0xe624e2c73d0eb1) (w 0x14f24e3c24b049a 0x4fa4e4c5450a12 0x26524e5c009000e 0x1a3a3a6c2d30e9a))))) (q (q (q (q (w 0xc3e12481d1061e 0xbda4e6c13510e5 0x273e12682d503ca 0x274602b80590639) (w 0x149a4e9c4390b49 0x14ea479c5ad11e6 0x1cf439649d58a12 0x27164e2871893af)) (q (w 0x150238dc7310e35 0x275c36d49d98792 0x11541f985b30db7 0x2a414f49d780e6) (w 0x2776108831893b7 0xd424efc3c90a55 0x56c0bf49e182b6 0x27962bc861893c7))) (q (q (w 0xbda4f3c04f0a79 0x11541f949e98bb2 0x27b62ec82fa93d7 0x14f2321c6430009) (w 0xfca4f7c5090a86 0x2a40cd49f180e6 0xe661a0839893e7 0xbea4fac25306f1)) (q (w 0xa6418c49f783c2 0x230c14a831c93f3 0x1b6c1f849fb85a6 0x27f622a85910b62) (w 0xe6646189fb0731 0xc7a4c7c98f05f5 0x16b24ffc1e906f6 0xac43bb4a018b22)))) (q (q (q (w 0x1b1c36247778566 0x280e1bd83188d8b 0xe4c18f82970335 0x281e01a8184940b) (w 0xe62504c3cd0a55 0xb4c17c89fb1292 0x282e15887788733 0x1c62506c0550631)) (q (w 0x142429c47198e7a 0x283e48a83a28e7b 0x147a508c6c50745 0x285630b8a138ba2) (w 0x6e401a826f03c9 0xb7e0de82de942f 0x169a2fdc56b0bf5 0xebc1ef45a78ace))) (q (q (w 0xf8e1d783e287bf 0xf1a285c3b30a15 0x6ec10b43c7875a 0x86e0dd821a842f) (w 0xf9210cc1bb0431 0x159c2d243e5875e 0x16262b285888b4b 0x16322c5c5650b15)) (q (w 0x6e40f2458d8aca 0x78e0dc81e283cb 0xb9a0f3c1b903cd 0x159c4e942e78c16) (w 0x15de2b0857693a7 0x7fa2bac5610ae9 0x6dc0fd41ff836e 0x8060db820083f7)))))) (q (q (q (q (q (w 0xef20fec1b703f9 0xeac1ea43bd8752 0x166e2b1859a87ab 0x1d320e8c1b503a1) (w 0x68c31e474d864e 0x273e12b89ce8c7b 0x231a4ebc2b513ad 0x27ec4a448c78522)) (q (w 0x24061d689009293 0x12320c6410009 0x18fc00246398c72 0x18fe3478248800b) (w 0x922347c6910491 0x1a7414542498d2a 0xa2e34d828a8d23 0xfd234ac6e307e9))) (q (q (w 0x1ba41fa469b8dca 0x1b8e37583f48d3b 0x10521fac6ed07e9 0x1cc434844158dde) (w 0x199638786648d23 0x19d220ac70f0829 0x1b1c32a46758d8e 0x18fe3a2863e8cab)) (q (w 0x18e234ac7450d29 0x1d1c34746398e8e 0x1a6e3a3869a8d1f 0x19fa32bc7370cad) (w 0x1cdc365467f8e6e 0x1b2e39b86d28d8f 0x922002c7250009 0x1c9434e42498e4a)))) (q (q (q (w 0x194638286508d3b 0x1b32334c7050cd1 0x1c1436a46cd8e0a 0x1b5638287028da7) (w 0x1b8a320c7050c81 0x1ae433d46e38e0a 0x19ae35c866a8cf7 0x62341c6b90d05)) (q (w 0xff400c46b990d6 0xec61d8801887fb 0x621d6c3ad0031 0x21a400c46e58fd2) (w 0xe9e1d380188dd3 0x621d7c3af0031 0xfe400c43b38766 0x100e201801887f3))) (q (q (w 0x62375c8150031 0x21dc00c46ed90c2 0x1c0e43780188ddf 0x62382c8590031) (w 0x219400c470f9086 0x1cc63c680188e4b 0x6239bc85d0031 0x1eac00c4745905a)) (q (w 0x5e00b84048033 0x10123a3c7ed0809 0x4c202400d801a 0x101640087468027) (w 0x142a35cc8010d71 0x6cc372450b837e 0x1ba63ff86e88dcb 0xeca1d3c7eb074d))))) (q (q (q (q (w 0x1f7c37543b3837e 0x1bb63fc86ec8dd7 0x1c0a377c80d0ddd 0x1fc43824703900a) (w 0x1c3e3f3870e8e0b 0x1cc2392c7fb0e49 0x1fd439b47318f06 0x1d163f187448e6f)) (q (w 0xc7a00cc7a30031 0x3c463474792f6 0x1eae0d089008f1b 0xbec4c7802f03c9) (w 0x4c00b88728fd3 0xc223f6c8b3001a 0x20563af88018d6a 0x173c2fb82c306ed))) (q (q (w 0x15442bc861f0c2e 0x162413a861a905b 0x216614782cc9087 0x217641d85911069) (w 0xb4c430c1d905f5 0x210e421861690cb 0x21a62ef85e11141 0x21ae2f085e31065)) (q (w 0x187a437c9350b65 0x163c311487789b6 0xe92463c5d10a82 0xe417b490186a6) (w 0x273e4e782d512f7 0xfca50cca170309 0x24a41f94a1b88a2 0x28762f288869253)))) (q (q (q (w 0x187c30d826b1209 0x7b40f9892e920b 0x287e2c785ac925f 0x9c40f24a218ada) (w 0x175417b82f90072 0xbe2511c61f0c36 0x25ba4e7c2d5139e 0x7c42944a258212)) (q (w 0xfd2514c591144f 0x1872223c447089e 0x3940a54a2b8baa 0x5241818228945b) (w 0x28be31085b08607 0x16b2518c2b30749 0x892519c5610ac6 0x24f251ac1b7036a))) (q (q (w 0x37249ec5f508e2 0xb5c51bc4730266 0xc0a51cc0f102b2 0x28ba181c68d0cce) (w 0x1432d4a3b8e6a 0x196e023811d823a 0x15de37187210aed 0x190a51ec1110c85)) (q (w 0xc2251fc06900c2 0x7bc3218a418212 0x28fc11582290396 0x18dc39f4a3f9482) (w 0x29162fb861a9487 0x9261b382490d6d 0x3fc0c28a1705f9 0x1432c436789b6)))))))) (q (q (q (q (q (q (q (w 0x940768111000b 0x52c0a4822b1482 0x1a3433386b50606 0x1ade20f809e8cb3) (w 0x8a407080e50cb5 0x1a34333814b0292 0x285e01d83c68cb7 0x291e08480e10289)) (q (w 0x217a50bc41d142d 0x178443d4a498bc2 0x1ad43468a3e9497 0x293e0708640949b) (w 0x16ca528c5910a4d 0x11441f9822b0a1e 0x1b141d2450f80ea 0x16aa529c5ed0e86))) (q (q (w 0x24c0624a558ada 0x10c42d54a57814e 0x28960888a2494b3 0x291c0a480e51479) (w 0xdc1e34a3d8296 0x3fc0c28487083e 0x296e1b287b8948f 0x2976099813910e5)) (q (w 0x227a4e6c13d1399 0xa043114a5f8bca 0x37c0a54a6184fe 0xbf4169833694c7) (w 0x11c1134a6585fe 0x1a3433380610292 0x1bc634a86f094cf 0x52a4edc39313b5)))) (q (q (q (w 0xdf434b4a69804e 0x4f409a86ee94d7 0x9fc13e830c94db 0x1600280ec94df) (w 0x14aa538c1c114c9 0x10c42934a738092 0x52a53ac42f0863 0x1a45344a7780ea)) (q (w 0x524069864294d3 0x88611081cb0296 0x1d0a539c04714e5 0x1d41134a798cce) (w 0x1c0407084c094f7 0x29f6373869d12de 0x29fe17e85d50c35 0x121a53cca790bd9))) (q (q (w 0xd4c1d04a8188d6 0x2a1603a83f09507 0x12543c37f0741 0x13ac1fa4a8981a6) (w 0xeb2275c643023a 0x114c1f94a8b8076 0x2a3e0828490951b 0x1d41f783c90292)) (q (w 0x199c4b38a81076a 0x1d0c3a0846b01fe 0x178425c85ed0f62 0x13b43e74a91895a) (w 0x8741b983670342 0x2a4e07a86ec86cf 0x52c06980e509d5 0x217c3fb889900ea))))) (q (q (q (q (w 0x19dc221869489d7 0x12453381d107e2 0xe74275800100c2 0xd9c3d884b1096e) (w 0x1d0c3a0866712ce 0xac415485ed0ee2 0xb4c42f889905c2 0x68452343679092)) (q (w 0xe82275c46b06e6 0x3940b6864114d6 0x13ac3d880750296 0x43408481110f9e) (w 0x1d0c3628667073a 0xa8c15485ed0ee2 0x217c3fb88990562 0x269a1b3c367095a))) (q (q (w 0xd9c45049a780c2 0xef21b3c5e11522 0x1d422483ef14d2 0x29ae23584910792) (w 0x190a548c1050739 0x29a406981d114ce 0xfbc33d81490296 0x29ac1e486cf00ea)) (q (w 0x1fdc1708a910922 0x299e235866710be 0x13aa534c025044d 0xaa45334a6b89b6) (w 0x17b43a089670e86 0x17b43a088e309f6 0x2a021b3c5e106ce 0x1a41154a67876a)))) (q (q (q (w 0x11c5444a958396 0x28d411481490296 0x2a5e08086ee946b 0x2a6631b873f0bd9) (w 0x2a6e0a586890455 0xc8254ec9670e81 0x37c5384a9f842a 0x121a550c14b0456)) (q (w 0x2992551c46b01fe 0x6e45454a199432 0x245648a85ec9517 0x28d2552c35314a5) (w 0x4ec1904aa7952a 0x199c3468aa09553 0x96a550c21d0282 0x117406549cf939e))) (q (q (w 0xf5c21f4aab8156 0x2ab6055845d0b3a 0x414557c1e90641 0x894131830e9563) (w 0x2a84190806903d2 0x21243e782d30276 0xcf41c2838b0712 0x1b1434683a306f6)) (q (w 0x294c2f683530e86 0x1fdc44c836705c2 0x138c1fa430f8bc2 0x2a1a1b3c0d30c86) (w 0xaa434b4a8786b2 0xdcc5324ab38546 0x84429d4ab581fe 0xc3c5254ab78b3e)))))) (q (q (q (q (q (w 0x340098704861f 0x2a1a55cc881002e 0x24841144abb8d8a 0x196c51a4abd8746) (w 0x1c441dd86670d1a 0x28d603a84fb1252 0x2afe0f583811579 0xe82560c30f14bd)) (q (w 0xdfc1ab8ac38d8a 0x12dc1f888f90dc2 0x13ac24887b90792 0x21c4458880708d6) (w 0xa8c1548779095a 0x2a82275c0750562 0x1242550c6c51202 0x1b841f883c908d6))) (q (q (w 0x1d427c84eb1542 0x13b43ec84e309d2 0x24ae49584fa89d7 0x39432181f30a55) (w 0x13143f683d71152 0x34c1da8a8109ae 0x5240a583ef01be 0x1afc38b8661124e)) (q (w 0x1ee41ab83a10d76 0xfd447c837f14d6 0x12441e4892b0892 0x21c4458880708d6) (w 0x1de415482a300ea 0xd8434b4ac58562 0xe8c1d2837f0712 0x8a40238366958f)))) (q (q (q (w 0x198434381490296 0xeec3dc8ac70d7e 0x1de437183ef14d6 0xf2422984490dc2) (w 0x2b142488a351542 0x1f6409d84eb08d6 0xb8427484e309da 0x22f443888b1100e)) (q (w 0x214c03a889f1582 0x89a1b3c30f110a 0x11c53e44eb83d2 0x5240a58a950452) (w 0x2b1c35f86610d0e 0x1a5437186ff0982 0x24cc4e74a3580ea 0x198435f83a0939f))) (q (q (w 0x28f651e8357152b 0x2b1625b83f511f2 0x2b14535ca6b0f71 0xac415182a90ef2) (w 0x1d443888b1100e 0xfcc2078a34958b 0x13e45628aa10dc2 0x22f443888b1100e)) (q (w 0x13a41c28075113e 0x28d627687d909c6 0x199c3738a410c75 0x1c441dd83b70d6a) (w 0x18ee03a84fb1252 0x1de447c8a3d14d5 0x201c15882a30552 0x21c445883f500ea))))) (q (q (q (q (w 0x1be43438a3e947b 0x28f41d186bb0d7e 0x28d431d844907ea 0x13a427184ed0fb2) (w 0x22f443888b1100e 0x22141b38385113e 0x52a187c30f1582 0x17dc30e4367919e)) (q (w 0x198c36e83f2946b 0x28fe1dd83ee947b 0x289c36589a707a9 0x188437386670e2e) (w 0x18ec1db87110e0e 0x1d4495892909f6 0xfd231dc4e309d2 0x7c41134a27876e))) (q (q (w 0x2a8637c830894d7 0x8aa560c5f50fd9 0xa6412d4ac58c6e 0x17442fb853d0a72) (w 0x2b1e30f861b0b02 0x2902564c5f70c31 0x167c29f48c99192 0x2b3608284de9597)) (q (w 0xfba567c495061d 0x4c5454ad1876a 0x2b5600683c695a7 0x1b8a56bc3850611) (w 0x89a56cc4e909c6 0x1a3452689a70442 0xa8c55f42218cce 0x2afe27186e6949b)))) (q (q (q (w 0xedc5128adb89d2 0x2b761c289a50776 0xe1422488e907e5 0x99448f48e995ba) (w 0x72c38a85110aea 0xfd43908a250442 0x138c4748ad915b6 0x2b741c289a509d2)) (q (w 0x25bc46481488443 0xeec1db8adb144a 0x23643114575870a 0xf544ba86d70e2b) (w 0x2b6c39386cb0b36 0x1c86274838515b2 0x1964389821f0a21 0x12dc20986e10db2))) (q (q (w 0x1c84224863b07e6 0x7bc2ba81f1149a 0x1794110421f8442 0x144634481488443) (w 0x25b418e45758452 0x2af435f81e90cc2 0x1cbc287463b8746 0x1afc3608687124e)) (q (w 0x1b1418183a28a1f 0x196621984668607 0x1a260de81b905ed 0x1242368c6d107a9) (w 0x1c4e08286d98792 0x1c8607f81010031 0xeba393caa10d75 0x3d439048c981ea))))))) (q (q (q (q (q (q (w 0x14e414c82168e43 0x19844cb48e98a7a 0x142e2b4850a92db 0xbe24cbc1f11579) (w 0x1ad4477497b92f6 0x28a60f88a290e3e 0xe8a526c5e51175 0x129c2fd48e791ce)) (q (w 0x2b7e333871e95bb 0x21ea570c0950309 0x2a40654a1d943a 0xe4c4ee4ae3857e) (w 0x3fc4c582f893bb 0x2b3c2f2887a95cb 0x215c3f7821e95cf 0x21ec03a85a910fe))) (q (q (w 0x221c312897f108a 0x2b3c18782e115ce 0x2b3c27687ca843f 0xc6431b84ea95d3) (w 0x273c0a483930cc6 0x261c4c781050382 0xc9c169821d1292 0x4dc4fd893289d7)) (q (w 0x40424087051446 0x189457484eb01ea 0x21141938ae7110e 0x1fc4440830f043a) (w 0x882275cacf00ea 0x152443e84eb03e2 0x1fbc18785a9043e 0x21ec03a887f10ae)))) (q (q (q (w 0x196c553421f959e 0xe2c51d86670d1a 0xacc28783a3070a 0x1d410f888308a2) (w 0x21ec42b87ef05c2 0x29c062421f959e 0xc3e24282fc8443 0x1692275c10d0f95)) (q (w 0x1c4546450f886a 0x10be21783ea8cb7 0x273e40d83231091 0x522217c443085d) (w 0xe0c1844a8d80c6 0x10741e34aa7821a 0xfac03183d4959f 0x17411f4ae787e6))) (q (q (w 0x28940fc830a95d3 0x2bae34b86930c82 0x10ae21584270a4d 0x2bb61d583a907d5) (w 0x2bbe066802b0195 0x59a156c2ad0749 0x238c3a0416781b6 0x2bce08d81fc95e3)) (q (w 0x32c066802b013d 0x2bde082831e95eb 0xe5e1cb82530735 0x185a1cdc6290c2d) (w 0x1cbc2d54af98af2 0x2bf621989b095f7 0x14824fec3cd13f9 0x1344f34aff8ada))))) (q (q (q (q (w 0x16c438584fa93cf 0xec28a81e49603 0x2c0e4f6851c83cb 0x121a582c5850c39) (w 0x178c4074b0788da 0x15f40ef851a9613 0x2c362a485f29617 0xc629c80310a75)) (q (w 0x17ca587c5090a35 0x142428c4b118a9e 0xa340624b138a8a 0x27e258ac2170152) (w 0x4dc37549f98536 0x3d43754b178262 0x28344d04b198202 0x18945884a0d85a6))) (q (q (w 0x151428480309623 0x2c762a285f29637 0x16aa57dc56d15f5 0x1c44fe47558eaa) (w 0x27ae03889ea963f 0xfc2590c6f50919 0x133430f4b238dae 0x27164e28622964b)) (q (w 0x1daa593c1150919 0x110423283ed00e2 0x1772594c3a90756 0xb5c5454b2b8a12) (w 0x512596c2ff05f2 0x2cb42434b2f81ce 0x2cc624e885a965b 0x2c9c37ec8010df9)))) (q (q (q (w 0xa740cd4801822a 0xea41d589889667 0x26262f6874112ce 0xe8259ac5e31055) (w 0x18741a98b37870a 0x2cee2bc8a489673 0x141a59ec73b0bd9 0x21b259fc62908ca)) (q (w 0x2cc0cd4b419312 0xcbc0ed82fe9687 0x139c24b8856968b 0xe9a5a3c49f10b6) (w 0xfba5a4c017001a 0x17b25a5c3a90756 0x2d2e5a58b4d953a 0x145c2434b4f80ea))) (q (q (w 0x2d4e1e2848696a3 0x2c9a5aac4db0c39 0x215a5abc7390dea 0xeac1c284931002) (w 0x20065a3878b1082 0x216c273849510ad 0x235c0a24b59893a 0x167c2e44b5b891a)) (q (w 0x2d7e39383a096bb 0x188a5b0c2b10745 0xe1446a4b63870a 0x2d9e09c849096cb) (w 0x2b5a5b4c5790a35 0xbbc28d4b6b8d6a 0x2dbe038814896db 0x1dac43682c70b99)))))) (q (q (q (q (q (w 0x110422984510b1e 0xea41d583eb0a4e 0xdec050819a8753 0x2dc61ec84908143) (w 0x1d625b9c7390bd9 0x4c5a44b75967a 0x2b262bc8ac89693 0x162a5a4c8671691)) (q (w 0x142428e4b7784ee 0x2dee1c2839e96f3 0x16c25bec11515ad 0x162a5bfc2b708aa) (w 0x249c35f4b8184ea 0x2e1615985b09707 0x216a2d7c72f0b5d 0x14aa5c3c80109ce))) (q (q (w 0x120c17d4b898e2e 0x118c04a80ce9717 0x15445a78812971b 0x2e4648a83a0971f) (w 0x2e561a98b93870a 0x21c25cbc3531721 0xbf25cccb59169e 0x218c24283a90c26)) (q (w 0x17442ec85091672 0x204c0ed851b0a42 0x217c2bc8b8f1732 0x259c2ef85e110ea) (w 0x21043a187410d8a 0x200442d8b5910e2 0x2d6443885ed0e2e 0x2cd45ac887116e6)))) (q (q (q (w 0x216c5a08b5910e2 0x20065ac88711002 0x200640084970f15 0x1562420c5a10b8d) (w 0x200442b4559843a 0x2d341f74801970e 0x2ce61058240966b 0x141a483c9070641)) (q (w 0x18a447a4b418882 0x2d6631285f2969b 0xc725c3c2b10455 0x15245ac4b998416) (w 0x76c07782fa9737 0x2e761d58a5081df 0x245a5cfc67f0401 0x21b45948629171e))) (q (q (w 0x163c2738b9d10b6 0x1d0438b89670a4e 0x21d442f85ed0e72 0x1e2c1d585df0bc2) (w 0x1e2a594c857168e 0x24ca5cecb47169e 0xc8c0ed897d13ba 0x21d442f8b9d1026)) (q (w 0x219c3f585df0bc2 0x218c2f1882b05a6 0xbe2594c8011652 0x13d43e34ba18646) (w 0x255a594c8571652 0x2a2c12d8b490bf2 0x146c28c81d7077e 0x2e8e40088670fd6))))) (q (q (q (q (w 0x15ec12d894d1691 0xf742cf8ba30afa 0x14244f7853b07ae 0x152c23588670fd6) (w 0x204c52488010416 0x25365a3878b169e 0xea42e48b3b0c5d 0x11042f0885f171e)) (q (w 0x149c57682c70b1e 0x1c438b89670ed6 0x17b45a587390e82 0x21b4409894d10c6) (w 0x124c42d8989169e 0x2d1c3c585eb0756 0x76c49d43a99652 0x120c28e43ab8646))) (q (q (w 0x134c04a817c8ed7 0x21b614985a490bf 0x25360ed82d505ed 0x25142cf82bd0b8d) (w 0xaf412149898c3e 0x12941fa4a49840e 0xec0f14aed8826 0x2cee28c826d1653)) (q (w 0x23d430b85d10a36 0x7ea5a4c6250af2 0x7ee293852b050e 0xbea143c50911c1) (w 0x2d2e169832701fe 0x28d612d89451469 0x3400980170e61 0x3d43224b4f8f32)))) (q (q (q (w 0x2c1412d4b8f88de 0x2c161c983911266 0x1be45d1c1150611 0x25144de883a974b) (w 0x26f645788051266 0x1fc0ea82c1047d 0x2ea62c3851e974f 0x512143c547050d)) (q (w 0x139c3f74a95952a 0x12743f9c7f3092a 0x2eb6228892a9757 0x6d60da81b714f5) (w 0x23ea430c10110c1 0x177c40348fb827a 0x17843fb4a7b9756 0x2eac4038551175f))) (q (q (w 0x8ec03c87629763 0x294c10282a1056e 0x3d41a989330dca 0x1fdc0ed83ab05ee) (w 0x1ff40d988610bc2 0x202c5d5880705a6 0x2ec4401832314f6 0x1ef409383988ec7)) (q (w 0x1d0c36283a10716 0x3e417c83530bda 0x201c16987fd0366 0x1e040d9c3251756) (w 0x1d0c34681b48fef 0x1d8c3ee81b58bda 0x1d8e5d588070fee 0x1b923fbc3ab175d))))))))) (q (q (q (q (q (q (q (q (w 0x82407a87fd90c2 0x200e19182d3063a 0x202e0ec802d0481 0x4dc3f784f50f79) (w 0xc5c40586e5027a 0xc5e06b83230ec6 0xc5c18c80550ff9 0xc8c169880301ae)) (q (w 0xc5e5d588070fee 0x512372c21113a9 0x6d43c0476394f2 0x1f745d588070366) (w 0x1ab447741b3862e 0xc5e0db88ee836b 0x2dca3c0c5db05f5 0x6cc3f283170df2))) (q (q (w 0xc5c24e8806862f 0x1ef60ef89a2862f 0x201a3eec21d066d 0xc5c3f947ef8bda) (w 0x23bc37c87390fde 0x6ce0d987e5036e 0x89a0dbc4510b61 0x114c27d43179486)) (q (w 0x1fbe1038aca8fcb 0x14ec3f9c4391361 0x4b23fec8e10fef 0x9dc2c4412d8792) (w 0x11fc58948038846 0x27562e984869017 0x130253dc2bb1385 0xb644f04acb8816)))) (q (q (q (w 0x201e2f18806975f 0x171c2e784350b4d 0x15fc22f85ce9763 0x2ed602e83f29767) (w 0x6cc3f08bab100d 0x1e2e5a3878a8367 0x28323f0c42316ed 0xc8c4324807864e)) (q (w 0x28362a58a4890cb 0x2bb242fc1ad10bd 0xcbc0774a498ac2 0x1fbe2a587ee81df) (w 0x15da3c6c3ff0f19 0x152c4c445778ac2 0x21c00380889313 0xb3c12582d0810f))) (q (q (w 0x3be16b80ee8113 0x602167c54f1691 0x293a168c41b083e 0x2d4220fc1b301ca) (w 0x186c30f8a7f0ba6 0x3fc1b984db149f 0x2b4e00b8ad295db 0x187c2e98a17090d)) (q (w 0x3fc1b9890314fe 0x1d44964a1789b6 0x200e4018184925b 0x1841134b478c3e) (w 0xcac2f94b4983e6 0x17d4264890296ef 0x2eae2aa8b589207 0x2c9a5dbc41d0c3d))))) (q (q (q (q (w 0x42c24648d791ae 0x2dda5ddc3cd1773 0xcf41834bbd8aaa 0x2f061408528977f) (w 0x187a5e1c3cd0a4d 0x9025e2c58106e2 0x12325e3c07b0412 0x4044644bc9879a)) (q (w 0x2f2e08b830a9193 0x1f2a5e6c25f03a1 0x18725e7c4ed09ce 0x134c2834bd189aa) (w 0xb4c5d044d388be 0xe14393839e9743 0x13bc27988f88e4f 0x116c0064bd38366))) (q (q (w 0x175c2434bd588c2 0x2f66087814897af 0x18d2497c1b3125d 0x6cc31c46358366) (w 0x190e0d986428c73 0x19024b7c1b312dd 0x6cc34b46418366 0x1a660d986988d2f)) (q (w 0x18fa349c1b30d25 0x6cc347463f8366 0x4760d9811c8d1f 0x2aca47cc1b311f1) (w 0x6cc1244ab38366 0x29f60d98a7c8493 0x2a22002c1b30009 0x6cc5124a898366)))) (q (q (q (w 0x6ce0d98aea944b 0x2bae3ce84971109 0x2f6e24a84a10f1d 0x12843cd4aeb95d6) (w 0x2ef63128bbc97bb 0x2f7e320868103f9 0x2b2c34ec69d0e01 0x2b2e468831c8e03)) (q (w 0x142410585470a75 0x25e6150897897c3 0x2f8e43d81c9102d 0x1cda5f2cac30ebd) (w 0x223c00b800d0026 0x2fa632183f497cf 0xe841d2837d1565 0x106e20d8bb697d7))) (q (q (w 0xbe121802f0479 0x6125dbc5d50c2d 0x260213bc27704ea 0x2fb629f89818376) (w 0x12fe34a86ff097d 0x2fbe125825306ed 0x14f25f8c32312f9 0x1b9a5f9c20d07ba)) (q (w 0x166a5fac4e509c2 0x80c4a8459b8502 0x2546195831f0636 0x3de07b832513ed) (w 0x121a430c32310c1 0x7a44ec4bf78202 0x15942b5861893b3 0x2a144ec89b897f3)))))) (q (q (q (q (q (w 0x26c25fdc5690ace 0x7241154bfd809e 0x11ee23d85dc97ff 0x300629d80590a71) (w 0x1502601c5690ace 0xf745b34c0593a2 0x213c0f889ae96cf 0x414094812f0faa)) (q (w 0x26be0f882288253 0x1772603c3cd07d5 0xb4c2b4856b08d6 0x302e1e4853e9813) (w 0x22dc3dacb550f69 0x146c5948518981b 0x303e2b48565049e 0x223c31584650b89))) (q (q (w 0x15942b380311823 0x177c45b4c138ad2 0x11942e28629182b 0x1d424b87988b8b) (w 0x17b43a1868d0452 0x305c20089b0982f 0x304c45988210542 0x7a412782c90596)) (q (w 0x15a429d82551806 0x159c29c4c138ace 0x178c41c4c178ad2 0x304e6098c169833) (w 0x8aa60bca0f0bd9 0x133c2834a999532 0x30762f0889a9837 0x15242a18c1f9166)))) (q (q (q (w 0x93c1658c131843 0x151c60f4c1384aa 0x146a60fcc130a9a 0x96412a889b11ba) (w 0x20e412cc5690aca 0x304c46ec5e30bc2 0x307c01888b31847 0x307e2b4888f0ace)) (q (w 0x304c61185471839 0x14e424c89b09847 0x308c459854d1806 0x304c2b484010ace) (w 0x17844594401983e 0xb1c46a88ae9807 0x236420088a50eea 0x307e1e68b209827))) (q (q (w 0x3032611c401114a 0x15ac1a9835d06be 0xb4c18c4c0d8aca 0x1ae609b86b8984b) (w 0x309e46e849d1165 0x30a61aa835b0d31 0x22cc613864d111d 0x25bc56d48dd91ba)) (q (w 0x30ae2f4889a984f 0x2202607c839181e 0x19346084c2d892a 0xb2c16485650ace) (w 0x193612a824f11ba 0x1ad4608c1f111dd 0xd8c47c4c2f8e86 0x17144474c3186b2))))) (q (q (q (q (w 0xb2c16485650ace 0x22cc46e8255049e 0x9408e42c98c9a 0x5240a581f301a6) (w 0x1d44d782290456 0x26be1698c0e8b8b 0xc84607c2d31831 0x303441c4c3386f6)) (q (w 0xe7c4d7831d064a 0x17143cc81291866 0x1a3436289250912 0x1ad443382a10cce) (w 0x237441085ed0e86 0x1004452864d1166 0x4a4608884e8253 0x20842f687430d6a))) (q (q (w 0x22cc46e8401114a 0x71c11541298c9a 0xb2409482368c9b 0xdec08283208253) (w 0x1274273888e846f 0x236446a42c9985a 0xe141508c1691bb 0x8aa4d7c2c91166)) (q (w 0x302441c4c0d80ea 0x26be4d7884f0bc6 0x305a608c2c91166 0x22cc150831906f6) (w 0x4145e44c2d8592 0xd4c5fc8c149867 0x30cc190837b073e 0x170c20088a50542)))) (q (q (q (w 0x95412782390596 0x1ce437a87430d8a 0x30444408c2d0bda 0x170e16488b30252) (w 0x1ce25fcc37b15ed 0x2dc16585ed1826 0x22cc1278255059a 0x213c1c2824f8592)) (q (w 0x154460e42cd8b86 0xb2445981291827 0x30bc2f642cd859a 0x213c1668821183b) (w 0x22cc20088a50b86 0x303c42742cd8592 0x229441085ed185e 0xb3416488b30802))) (q (q (w 0x22cc0948c13059b 0x2bdc42745c38592 0x93c1bd83851846 0x22cc2f687390b86) (w 0x8e460888810592 0x146a094c129059a 0x15a42b28235045a 0x7a45c442358252)) (q (w 0x100445283cd0252 0x8e64d7888116e6 0x261a127c59511f1 0x15ac10d82d308f6) (w 0x8b4200856904aa 0x8b609482391166 0x213c0f482a111d5 0x8b6094822d0412))))))) (q (q (q (q (q (q (w 0x30aa12ac2e30749 0x8b61168839046a 0x1a344dc84a10f31 0x12544408a090e3e) (w 0x20840f488a50542 0x22cc2008129045a 0x48c5d141298472 0x8b638b8bc28247)) (q (w 0xb9211ac4ad12a9 0x15bc47c42398382 0x233c5ec42cd8ae2 0xd9c1d244018746) (w 0x170e1c2899688f7 0x28ea0e7c1cf12a9 0x11441d288e70d8a 0x26be02983e2932f))) (q (q (w 0x78a57bc06b1449 0x177c4594b738072 0x9c5444b898592 0x303e3208ab29747) (w 0x30460e282a90455 0x2562378c6f108ad 0x256623782db0262 0x304e0f983d30a55)) (q (w 0xe841a983570f69 0x1ed62b2856b06fe 0x11241f9840f09f5 0x2b6455985c49847) (w 0x1ed4433855f09da 0x199c34686c509ce 0x259c4718c230e86 0x208403a85ed0e82)))) (q (q (q (w 0x223c3cc82c91166 0x22bc5c488b70c52 0x171461088a48b8b 0x9c61345c5915e) (w 0x110454283f30092 0x34c61185c50b92 0x259c47181490296 0x17b43a187410cce)) (q (w 0x159c314888f00ea 0x4a443385650abe 0xb244598799115e 0x17164108b89116e) (w 0xe24171816b0491 0x8ac05f833d04c6 0x19541d283a30296 0x1d0c36286670d1a))) (q (q (w 0xb24459855f0bda 0x11943ba892d0562 0x172c22088211712 0x4a42b285670b8a) (w 0x185a2afc799115e 0x1d0447184fb095a 0x11042af888f0bda 0x159c2b585c50b96)) (q (w 0x22cc45781290aca 0x4a65c488b70592 0x30622afc2c91805 0x22cc44d855104b2) (w 0x18e435042598592 0x159e15c806b00c6 0x4a4457855f04b1 0x9661bf86228253))))) (q (q (q (q (w 0x15942b584cd0c39 0x1b1444783a506a6 0xb2445985ed0e86 0x305409488210566) (w 0xfca2afc2c91166 0x2fec45245c580ea 0x1d0c34685b10b22 0x1cfc397874112ce)) (q (w 0x22cc09487990bda 0xacc09484510592 0x157e09488210abe 0x190a350c2b30b65) (w 0x22ca3bac10b0226 0x20e43dac2c90bc6 0x255c35c88c29043 0xe7a2b4c5690ad6))) (q (q (w 0x15a235cc363055e 0x20e419182d310c2 0x1f542af837b0f6a 0xedc1f5455f89ea) (w 0xd4c2af83a08ad3 0x15942b584cd0c3a 0x1d0c362888f116e 0x157e16488b30bda)) (q (w 0x1ad42af8b7d109d 0xb2445985ed0e86 0xa9c34b455f8f32 0x157c24988808f33) (w 0x10c185455f911e 0x139c2af47b5822a 0xd4c11a861c8fab 0x15942b583850742)))) (q (q (q (w 0x2204604884f0252 0x238c3a186c50faa 0xb2445985ed0e82 0x4a6410855f116e) (w 0x4a22afc68f0cf9 0x4a616488b30bbe 0x1a5a164c55f03f9 0x2b642afc38906fe)) (q (w 0x15ae24f81288acb 0x223a347c37f17a5 0x7a4296456b8ad6 0x24541cf47d5863e) (w 0x1fa63f481529043 0x25ba2b5c4e70ad5 0x125c094411b8236 0x8fa094c56b1102))) (q (q (w 0x2abc112456b83ce 0x213e27783f49073 0x219e1b984d51431 0x89c115827d0401) (w 0x223e037822a9103 0x22b244dc2470401 0x2f3411448a58b56 0x149418648af844e)) (q (w 0x22de15b85b29167 0x7361ad81cd05c9 0x1a4a519c2b31465 0x85429e4aaf973e) (w 0x29a600f8a689713 0x2e7e00f80250455 0xe825fdc0a700b5 0xa240524c0386ae)))))) (q (q (q (q (q (w 0xd4c11c8a149813 0x1e8211cc57911ea 0x1941f74c15834e 0x174428c4c19879e) (w 0x30ae2a185189843 0x78a616c1170611 0x14246154c338b0a 0x20d446d883b1857)) (q (w 0x4a412d48db9066 0x1d1e094874684b7 0x25124a4c1291291 0x4a44c549458252) (w 0x18f6094863c9317 0xe62499c1291265 0x4a400643998252 0x24160948904801b))) (q (q (w 0x5a009c1290025 0x4a456340178252 0x2b560948ad4958f 0x2c12572c12915c9) (w 0x4a44c44b058252 0x28d60948a349313 0x2b4a5eac12917a9 0x4a44a84ad38252)) (q (w 0x2fb60948bec92a3 0x1d12094c1291301 0x4dc18f4981801a 0xb4c19282f8986b) (w 0xe0434b4c37908e 0x219e0d188669873 0x1c9261dc5911709 0x30f600680170026)))) (q (q (q (w 0x2c0a61fc3c90919 0x2602581c1db0aa2 0xbea4c0c0170026 0x1baa620c1bd0372) (w 0x16aa621c00d002e 0x29cc0fd44118822 0x311e047803c988b 0x1a5a5bcc54716f1)) (q (w 0x1e92624c35506b6 0x4c43764c4b86ca 0x15442bc8520989b 0x12361e7848c989f) (w 0x67e0cf8c150f5d 0x2de260ac3591721 0xaec0624c5183b6 0x5f40c2818f128a))) (q (q (w 0xb0c12d418f811e 0x56c12d4c53857a 0x6140bf809318ab 0x4642464c57928a) (w 0x12360ed8bf08233 0x31661c9839104b5 0x316e10280af00b5 0x187a13bc2770c39)) (q (w 0xb6c5cc4c5d84da 0x310e0098c4298bf 0x2e622cac5950b61 0x278c12d4c6185a6) (w 0xa0c0fe49e3928a 0x30d25e5cbcb185a 0x1ec11d4c358412 0x4dc39b4c63840a))))) (q (q (q (q (w 0x165c3114c658262 0x2fc40e98c5898cf 0x31ae1c9891098d3 0x2f82634c93318d1) (w 0x14fa5f0c28713a6 0x11642834c6d8b6e 0x25c412d4c6f8c52 0xdec3ea497198b2)) (q (w 0x31c62cb85ac8fab 0xe4c62c894504ed 0x9de2e885d90642 0x14ec4e983931665) (w 0x2e643fd4b3391c2 0x15e46104c73837a 0x31d657c85511843 0x21ca63bc40b07d5))) (q (q (w 0x14f263cc1370262 0x31ee2a687f78fee 0x90a63ec9d30a75 0x96c1618c7f97fa) (w 0x238414d89d30872 0x176418f854d11a2 0x17ca640c31d05b2 0x75c4d14c838a9a)) (q (w 0x321e2cf853a990b 0x322622d84610fd9 0x234a323c647164d 0x1e452b4c8b8cce) (w 0x32363148af894af 0x323e2bc85510a35 0x96a648c58504b5 0x24cc4a689e91346)))) (q (q (q (w 0x25361208245051a 0x14ea649c6c50e69 0x253264ac6230b1e 0x8f20d5c1db0356) (w 0x23524a6c2070576 0x74c12d4c978eb6 0x326617c82ff05aa 0xfc3204c9b9316)) (q (w 0xb0452b4c9d8e6e 0x327e1e48b2694af 0x328638780f10f51 0x31ea651c00703cd) (w 0x324c1d14ca593ce 0x329e0ae87ec9927 0xadc4b6c96d0291 0xa9c1d14ca980e2))) (q (q (w 0x28f651e81489957 0x233264fc6f5193d 0x1b741f848cd822a 0x307e60f865c995b) (w 0x323c040807b0765 0x76c07785510356 0x96c0948c86995f 0x1bf637e8bc89963)) (q (w 0x31c2659c07b0e05 0x18c0a34c71854e 0x287e50f853a996b 0x294265bc20b1901) (w 0xed457f4cb9879a 0x2fa61e78be895ff 0x254265dc20b18f5 0x2714294495198b2)))))))) (q (q (q (q (q (q (q (w 0x32f64e883ae938b 0x2c8e1e68b211645 0x11ea65fc4590fd9 0xc82660c071056e) (w 0xd9c1d04cc38726 0x3316090831c86cf 0x320a0bec15d02f9 0x19fc5fa4c838656)) (q (w 0x33262e88c84998f 0x332e30e85830fd9 0x96a666c72f0b65 0x2d1a667c2c10576) (w 0x26c42a04cd1928a 0x30e61be8c3899a7 0x335664685d1191d 0x96a66bc3530309))) (q (q (w 0xc842ec82d9190e 0x117c5694cd998b2 0x20b463a85f508b2 0xfc2416cc8d19aa) (w 0xcac65b4ad388a6 0x1fbc4a28ac6996f 0x335615b89fc958f 0x201266dc10f0289)) (q (w 0x27c266ec1b9191e 0x1fcc4744cdf88a6 0x338639781b68fe7 0x338e1e481e91391) (w 0x96a4f0c9e104b5 0x30cc28e4ce5815e 0x15429e4c338a32 0x339e0378a9a80ab)))) (q (q (q (w 0x278263ecc7d0a79 0x18724f0c3210422 0x1a941724ce98b12 0x33ae082819c8d4b) (w 0x27822e7c57f0b9d 0x160412d49e198b2 0x17dc55b861f0b03 0x270a676c61b0ba2)) (q (w 0x4dc4d849c3857e 0x844637853f19b2 0x171a677c9450346 0x2ebc12d4cf1851a) (w 0x33c614c8cf0975f 0x1872679c00703c5 0x96a264c5f50992 0x33d62e885f7156e))) (q (q (w 0x25141ba859f19dd 0x33de62c819a99df 0xb2a587c543161d 0xa4606780c70522) (w 0x312267ccc590e8d 0x23e267dc1eb0c82 0x17dc6484cfd84f6 0x161462c8bae9923)) (q (w 0x1840a44baf8c3a 0x340620c884299ff 0x251430d8c910c3d 0x340668086169923) (w 0x11ea681c2111985 0x8544d8447b80ea 0x34162d2853b0a72 0x31762c28c5d1345))))) (q (q (q (q (w 0x147a683cbd515dd 0xed46194d0984da 0x342e1538c489867 0x286a686cba50cb9) (w 0x25a600f8b9f12d2 0x93a648c4d51921 0x194114424f8b26 0x2bc14e8cd29a1f)) (q (w 0xdc35b4d118166 0x218616988608d6f 0x318207bc2d301ed 0xca45e34c618646) (w 0x2ece3148bb2978f 0x236a66ec1bf19b9 0x310464d48db8bfa 0x32be1978cae9937))) (q (q (w 0x252264cc6891931 0x158416649499882 0x93e2b1824e859b 0xe62688c2971a21) (w 0x7dc5e04c419882 0xe0018bca9783 0x2b1a0c7c00b031d 0xdcc47e4ac78a96)) (q (w 0x2cb40038ace91fb 0x18742ed84870a2e 0xbfc26d82f90baa 0x285a596c37301fe) (w 0x68452b4a1795da 0x2bb64a28bae94af 0x63a13bc1bf04ed 0x1d454d418f8342)))) (q (q (q (w 0x24e649c865c975f 0x26e2466c3851199 0x288429d4bcb8d1a 0x198c0f4851b0e5e) (w 0x2ebc0a589b50382 0xacc03a85450a12 0xe8c38a86ba9443 0x187c2fb8580975f)) (q (w 0x96a2c0c9450c36 0x2bb42e885f7190a 0x34560ed8c8e9a27 0x2cca68bc0710295) (w 0x17541904b338416 0x65c0598ca69a33 0x34645e885830336 0x68c68982030726))) (q (q (w 0xd4c1ae87b909aa 0x29dc4124ca79012 0x344e2af83a294ef 0x25c662c89f312e1) (w 0x2f4a68dc1e9120d 0x18841318b850896 0xe8c1d2837f0712 0x199454d872f0d86)) (q (w 0x29dc15980750cc6 0x347643888b1104a 0x247a508ca110dc1 0x1bc4b64d1f83e2) (w 0x7c41e6864680df 0xb4c09387e89a43 0x141a0d3c1a7064a 0x1ed40a447e98346)))))) (q (q (q (q (q (w 0x1aec35f86f90cc2 0xabc15386989a47 0x349e4998c989a4b 0x2c3a694c5a31361) (w 0x12aa59dc5091676 0x13544c44d2b82c2 0x18a42d48cdd0af2 0x24cc522825a9a5b)) (q (w 0x28345fe8bec948b 0x186a506c2530b3e 0x31641904bed8ba2 0xe8411b81449a5f) (w 0x34c62f4889e846f 0x20c2699c5e91111 0x34de41e8d35893a 0xe8269cc5e91035))) (q (q (w 0x12241194d3b8abe 0x34fe24e88909a7b 0x12744444d419172 0x17a46a2c89f1a87) (w 0x209424e88189a8f 0x34dc2738d469a93 0x10c1004d3789ce 0x15e440582ce9a97)) (q (w 0x353e1e48ad09a9b 0x139c6a68a211a81 0x2cec5a64a219a6e 0x277259dc5430af2) (w 0x3f424389e30bb6 0x202467c8c79078a 0x2cec68e88b89aa3 0x28842738893099a)))) (q (q (q (w 0x135c6214a219a6e 0x34f46a44c43898a 0x139c3c84a219442 0x1e7469bc49d1a3b) (w 0x23040a24a219442 0x35262cf85cc9a7b 0x1d46a9ca790295 0x355e2f188289aab)) (q (w 0xc726acc5e90dd9 0x28826adc1bd0376 0x2c265108b091aaa 0x96a6aec5e30f0d) (w 0x2c246ae4d5f8422 0x342c1d14a219442 0x342e2af8b098742 0x61267ccd5b19f1))) (q (q (w 0x66a6b0c08f01fa 0xefc28f4d638156 0x31cc6404d658b06 0x31ce10585230656) (w 0x153465d805711c1 0xbc13881e69977 0x135c3f64d67847a 0xa3c12d4d69898a)) (q (w 0x6fc18c8341051f 0x8f465d82690bb2 0x82c2a6832b18e6 0x2d541508d669ad7) (w 0xd7436187af0746 0x35b60a28a950cca 0x1fd46328ba718b1 0x79c6b58d6c9adf))))) (q (q (q (q (w 0x1dbc6b789cb138e 0x142418c837b1952 0x32ec08285d10bb2 0x2ef41958d411902) (w 0x139c44987f50a9a 0x3206510820b0912 0x32046a0c4e71061 0x35ae27388469903)) (q (w 0x189c6414c819902 0x2ecc22c8ac09907 0x9d4161891b0c2e 0x20241058ced19b2) (w 0x340c4e94ac19906 0x2fb42ea853b11c2 0x2cca6b6c20b0c36 0x13dc2f48d450a12))) (q (q (w 0x320c08787d9020a 0x142423088429a8b 0x6a459985070ba2 0x1de40d48d449adf) (w 0x43c3ec88b91982 0x35b41a98d459906 0x41441e84cd1582 0x2b06641810f0fb2)) (q (w 0x2b046b8c5471a61 0x34c2560cc83107a 0x12246768cef105a 0x320c41e84cd1012) (w 0x33046b7877899df 0x22e42668d6d06a6 0x82c3fe4d6d9906 0x2a54638868e8ffb)))) (q (q (q (w 0x198c484872f039a 0x21c445881450cbe 0x227c1a9856d080e 0x14245f686171086) (w 0x35b409b87fd0ba2 0x20f42448cef1172 0x7365608c83099a 0xb34347c44b0b55)) (q (w 0x13cc3108bd30e5e 0xe241bf82af09de 0x51454a89910cc6 0x732166c8711162) (w 0x20f427a87d91ae2 0x9dc3fe41cd9906 0x210e105800701fa 0xadc22a8ccd0cc5))) (q (q (w 0x15b452b87791a2e 0x17442ec88bf13c2 0x26461ae87b91012 0x274c436824b0ad5) (w 0x14ec47089e707b6 0x258442188731322 0xd7465387b90346 0x22e4266883d0416)) (q (w 0x295c4b8456b9906 0x20244b0884310e6 0x3512421c1a9099a 0x18a424481050ad6) (w 0x22fa4c8cc83107a 0x3f42e885091006 0x4dc63c81a30ffa 0x20f41ae856b0f72))))))) (q (q (q (q (q (q (w 0x2cca2b5c4cd1906 0x2a541bd83210bb2 0x33043bc81a90416 0x22fe64186291172) (w 0x29ec2d289b10a7d 0x18742c4850107ee 0x2e9c03f85d10a12 0x22fc09b8c790ffa)) (q (w 0x15ac66087790352 0x133410584891322 0x15ae64186291172 0x210c5f78be11a61) (w 0x22e466087790912 0x15ac1a9883d0c52 0xb3444f48439906 0x41409b87fd0a12))) (q (q (w 0x12242b583531086 0xb3664186291172 0x11542b5ccad0cc5 0x35c2421cd1700e2) (w 0xdc4ea48bf9906 0x3f440181850c3a 0xb3201bc4cd0346 0xb36641883d117e)) (q (w 0xb3445fc4f50fb1 0x214a0e6cc83039a 0x288464081cd093a 0x52c1508ae8839b) (w 0x178441942cd874a 0x2786157855e9323 0x63a54ac5e31a81 0x774324418f80fe)))) (q (q (q (w 0x1d144198ac18a12 0x2ba609b81310bc2 0x2382640ca950399 0x2ce2653c3b3075e) (w 0x329c1898c5903aa 0x1d9a189c1370262 0x336448d8d1708ca 0x25dc31487e30416)) (q (w 0x10740bb84869237 0x238414e863d0326 0x17642ed88d1176e 0xdd44a28c591a06) (w 0x5de266820b0346 0x345c3b381a91665 0x29e4284891b15d2 0xa1a0c9c5e310d6))) (q (q (w 0x197441986f5187e 0x1f0c0878cdb0bc2 0x28840e685e30326 0xf6c00941939902) (w 0xa9c2cb828a8c7b 0xd843cc83a28517 0xc8411b837b06ae 0x199c0a281050d8a)) (q (w 0xd5c1b086968b2f 0xe844f083a48f33 0x28842a3886a9237 0x10520c9c1cd0326) (w 0x10562b783b70896 0x13bc1fa856f0d1d 0x246c1238c488adf 0x1a3e32082479a16))))) (q (q (q (q (w 0x64e0e681931aad 0x15a20e6c1371a05 0x122c27786e30896 0x25de03c8bfa8ad3) (w 0x34724f0c1931ab9 0x1e244f0879d1906 0x64e4668a210326 0x1d0a4f0c0f30e89)) (q (w 0x3cc29a4a219916 0xb9412f83a48a6b 0x1be45be4a7986b6 0xfbc0038c3295d3) (w 0x14ec1e484391362 0x222428485451392 0x1e1c2f1879c97f7 0xa61fc1931867))) (q (q (w 0x320634986410cfe 0x64e0c98d37187d 0x2bce56b8af311dd 0x10cc2348bd5078d) (w 0x16043d44469882e 0x2f560dd820b040e 0x14fa61fc5d11929 0x17042db823f17fa)) (q (w 0x16de2a5850718de 0x2b540088c531765 0x14f4243859d1362 0x174c2fb85f50a76) (w 0x17062a584cd0ba2 0x4a456a84350a81 0x141c1ba841708d2 0x328c4d84417968e)))) (q (q (q (w 0x141c6368c6f0b6e 0x105c24344358a96 0xdb42e885d30bea 0x13342838b471a02) (w 0x105e00989b086db 0x11a63d48bef17c1 0x151c5608c7902ed 0x5de42987d91012)) (q (w 0xa1c3fe80571665 0x5da2dbc5470a12 0x10e420b41778bc6 0x4a41df853d0a76) (w 0x174c2fb85f5090e 0x2bf220bc5470a12 0x167c66c85cd026e 0x2b1c2c08375057a))) (q (q (w 0x136c105854b19da 0x2cce2f1889295fb 0x186a5f0c5e3113d 0x142462e8469082e) (w 0x186a234c547099a 0x142462e841702ee 0x2f842348547099a 0x64c06f80e70bd2)) (q (w 0x1ee20bbc4f50912 0x68c21a44698bc6 0x170430b861b06ea 0x13d424489bf099a) (w 0x5dc5ea84691a5a 0x64c07380df099a 0x10d624484a282ef 0x11a20bbc1771665)))))) (q (q (q (q (q (w 0x1ddc3e045c181ce 0x141c0d181ad074a 0x26fe30d8d0106a6 0x1f3c4ee81a319a1) (w 0x17542f488490ff2 0x17b43a186c5137e 0x17544ee49bf899a 0x2d1c28389451a02)) (q (w 0x214c40487d90346 0x35424dfc4cd137e 0x1f6464881a30496 0x26fc2f188531012) (w 0x13d426680df0b82 0x26fe0d48b3e8b83 0x141c5db85bb11a1 0x68c108859f13ba))) (q (q (w 0x214c40487d90b02 0x13d42e084690bc6 0x133419c819301ce 0x95612a822a88d3) (w 0x101400980170759 0x121a2e0c3c5077e 0x3456a80170762 0x334a56ac4050026)) (q (w 0x33e463785d9026e 0x84412581a313ba 0x1843474b3f8b3e 0x128a030c0e301d2) (w 0x5de244817708d2 0x359a234c4f70869 0x11a40bb4bb7857a 0x2d1e0d08b4682ef)))) (q (q (q (w 0x23825eac07517b1 0xfc41da83c917ae 0xed45eb4be187e6 0xfc1e787fd07de) (w 0x2f8422583f50c86 0x44c3474be18912 0x2fa25f7c0e301d2 0x2fa61f983f1076e)) (q (w 0x2745e883c713a9 0x278c01b8803030a 0x66a01bc1a3128a 0x52408282771a22) (w 0x31e40ae8d06813b 0x2a415d89710332 0xe4c12581a31012 0x199c5f7814884ef))) (q (q (w 0x1c45f486e10d8a 0xdc13b877908aa 0x1f640d185b7113e 0x122427784f509e6) (w 0x22c426680e301d2 0x1ee440488b910e2 0x178c42980df01ce 0x9de0bb86330326)) (q (w 0x234409b8d290a79 0x8444ee8a050bb2 0x85409b805a97a3 0xeb404383db0162) (w 0x121c04c80930b82 0x174c2fa81850a6a 0x266576894513c6 0x4dc24383c50759))))) (q (q (q (q (w 0x277450285db05b6 0x2f4401b40998132 0x2660d180990aba 0x133406f8489117e) (w 0x214c07387b91012 0x18cc13b83390bc6 0x2cca058c19302ee 0x2c60bb80b10c52)) (q (w 0x2c20bbc4f70945 0x105441940b188d2 0x1b9c2db816d02d6 0x107c4b781a91236) (w 0x20dc03880630ece 0x20ec07280e11056 0x20cc51383ee84ef 0x5242a3848b0eea))) (q (q (w 0x1224277827717c2 0x384415883701be 0x13cc4b3883b01ca 0x1d0c3a086c50cce) (w 0x133427a87c30bda 0x27fa16dc7a704ef 0x5241d189b9020a 0x1d436286670d1a)) (q (w 0x203c2f682b30e86 0x64c41d82db0672 0xb6e058883d1052 0x20b6266882d10d5) (w 0x122c1fa840907dd 0x1d45f481490eea 0x20ac41b84ef09e6 0x1d04419866712ce)))) (q (q (q (w 0x203c2f68b3b0e86 0x38407282db105a 0x133441e81930f4e 0x16dc1b642db8162) (w 0x2621b6c4890346 0x12241b680998672 0x20a43f1819301be 0x2c426684f50f86)) (q (w 0xce459f436d85b6 0xb6c1b6858115fa 0x20a43f18489099a 0xb6e05884f50f86) (w 0x2c416d84691061 0x107c0898cfe85b7 0xe941d183610abe 0xacc3a186c50cce))) (q (q (w 0x20dc13b880f0bda 0x29ea13bc83b1056 0x17403887670a02 0xdc1c9809d0346) (w 0x82c0d184cd0b6e 0x1d0c33380df0fc6 0x13d43e184890bda 0x1e9c04c82770f4e)) (q (w 0x122431984cd04ee 0x20a43f1819301be 0x2c441e84f50f86 0x18a421a403785b6) (w 0x263201bc2db006e 0x26626d85f508da 0x1fb42d18c0b164d 0xaec05480cb012a)))))))))) (q (q (q (q (w 0x14242a38c8513c6 0x68c26d88091a62 0x13d43ec80991912 0x1ee456b86b3129e) (w 0x22e408a8ca90ef2 0x315c1038893070a 0x32a43bc88930346 0x13d43ec83851172)) (q (w 0x20243dc84db022a 0x33ea04ec5e309ce 0xb8c030822303de 0x1be439386370d76) (w 0x209456b82b30d62 0x2742f188b11172 0xc04400811501be 0x18607180e901ce))) (q (q (w 0x16044c48207176d 0x2762a586291a5a 0x34c2058ccbf0fd1 0x139c449809d1676) (w 0x178c40487b909b6 0x1ce2030c0e700c2 0x2761c285ed174a 0x64c19a8061107a)) (q (w 0x351a01bc0370602 0x211c6398cbb0a12 0x1224273849d0bd6 0x1c4d94061806e) (w 0x1d5c5eb8433078e 0xaf4643857f0af2 0x18dc36182548447 0x1d40a486630cca)))) (q (q (q (w 0x127444882778566 0x7a40e48bfa85b7 0x1a1c40c89b90456 0x50c5f786bf124e) (w 0x216c01b81930912 0xb6c40c82b3111a 0x64c24e88911032 0x351a16dc061006e)) (q (w 0xdc2f582db1a9a 0x3272030c4e700c2 0xd4c6248d610a6a 0x9ec09181a1111a) (w 0x32a43b781a118ae 0x200407180e901be 0x1ebc26d87f50602 0xe1427a87cd01ce))) (q (q (w 0x22440c98061022a 0xb6e2738037093a 0x262456382070445 0x136c2c0859f0a92) (w 0x1ebc3fa83330c4a 0xb6c273849d1736 0x64c073803701be 0x2aca030c0610602)) (q (w 0xe941d0819386fe 0xdc24e8d408447 0xdec5c8403780c2 0xb6e171822a80c3) (w 0x952171c1150f89 0x261212ac6c50d1a 0x9dc12a86e10916 0x13bc0750566))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(23,8560118009301034123397),(24,9187550532977523703905),(27,9335092931777203462169),(42,8560329705973257265287),(48,12818784316),(55,2287612460463764455441),(62,62870046267194771252543621),(67,92369178460297),(68,131953274978448),(76,139102919057565),(78,66526292402201),(80,720663361620533263),(88,42540326499454122677642869551572164728),(119,1031423831812808851),(123,1031424932129742981),(140,188022327074823),(141,119989097627488584571437060),(142,212945636025492529259076435972),(143,689133764974657566),(145,391847256468676633),(148,1040433780048076967),(150,188029844250711),(179,981886983952621719),(187,136353804386401),(190,66499000473372251483439244),(193,7564052382712138514580),(199,5131994374424140835061297017135237),(201,1819512527802212393),(207,725163659088871452),(211,564568666743810303124976115860),(213,76473118411300978417803400),(217,421967749342159459622661945971799740268548),(218,19931783206),(219,1657386792662081584),(230,8523220018653901873287),(231,4169401060401426366472),(232,10773348927599370608644),(241,810742502202318980),(242,1049447026616762533),(243,1026919682631049348),(253,108209708004933900502892550),(254,10847144907794660253702),(255,10847144912192706764806),(256,10847144912193109417990),(267,819750800968704134),(268,1035923583082487942),(269,1035927981531652230),(271,8412530502476195242009),(272,53198639737299335484866695),(273,1819630178432155689),(278,227056533954647),(281,117659019255848),(282,193528878473313),(283,792366256702326462952528617492),(284,6247616059698279057990599152410644),(291,1819630178902294581),(292,307041168527758110209454997532),(295,279808000370424893023302664236),(298,15975119085003753037832),(300,25636487227),(301,102266259734690),(315,34155733464305881229500437),(322,170427993677839),(323,1040457421293019305),(325,15495773962761931112462),(327,860289795288826018),(328,594274089346039146732810502280),(342,175925887344657),(356,262474118076930293647676858374),(358,6491064389714467633450172006211604),(359,76473745654667421699965096),(360,7564052382712339865754),(365,89462761392976722774892552),(367,837769598330101906),(369,819741999438700567),(371,138004615635100),(385,15975128092203007811592),(386,279253416688271382),(391,8154348193072454975652),(392,1261037034399662085),(393,4706091014078297540169694620868744),(395,1697879602057478152),(422,124258908332187),(423,23689920560),(435,279256163923689480),(459,12819284126),(460,6789226077373598974100),(461,9335178533710866424028),(462,153934379556886),(467,80273342496835),(468,991299),(469,1031424932129874068),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(478,1459221259950268420),(483,125358017388676),(490,12027736550504854511622),(495,126458200178887),(496,10920927384338228887577),(497,126457663250566),(498,126458200121478),(506,15053020595190753755202),(508,923326993851793540),(510,932334193106534532),(512,3210012718392718598152),(513,986377388634980484),(514,119860593524899),(520,13577312605486631723077),(522,15827815377532200001548),(523,5132071145447509560596825059434644),(525,1153060606586691772),(527,14942159953224739758086),(533,196819494248527),(535,180326417162308),(536,196819494232134),(538,136354475475031),(547,123314603042287727034376258),(564,136349643186263),(573,270242368672964628),(582,1031427681043259561),(607,262472305979671133941301526556),(612,1139540462795194525),(617,9445818456958303469725),(622,9445872508949925167261),(623,176473294159880),(629,7895918079571503816727),(645,15436906723),(647,131957436063918),(648,163279154626568),(666,8117414157133750182035),(684,1117020816129425449),(687,222108462866476),(690,3911146634576151437356),(691,18610530701354691351287750754771795977),(692,8215188012300763299927267561979927),(693,154486752985096),(695,8276134276315008738099386244513858),(698,1771072099553237975048),(699,307042076661112988414421516332),(704,77380587593326032367927453),(708,1080994217999302828),(709,1135039063399170220),(710,1135037413527748780),(714,13577312601638340788271),(715,71952659818478304598019860944073728020),(717,13503521126143398363185),(722,131957436039342),(723,131407076245678),(727,15680241429891399680048),(736,125908712800453),(737,463901001410486280),(738,1477224662806372377),(743,77380587593332631719747760),(765,138555311210682),(794,1751936540138848260),(795,3481897),(796,1769950938648330244),(797,455617249380587450256148602888),(798,1040451374381850759),(799,1751958533056086060),(800,1823994134176776196),(801,1842008532686258180),(802,7748447747163028619411),(803,3800421130838347137049),(804,1044961022799282309),(805,1445717610041311280),(806,10920711208807335788549),(808,3318031),(810,3547409),(811,3252501),(812,1080987069898653895),(813,1477234008655077393),(816,3449113),(818,3514649),(819,3547417),(820,3318043),(821,3350811),(823,3416349),(825,3514653),(826,3547421),(829,3350821),(831,3252519),(833,3350823),(835,3449129),(836,103366442524835),(838,3547433),(839,792315781208054499549722492932),(840,128452426897000134244352014),(841,1783483730447679532),(842,14352044320389790793794),(843,1819512527466643500),(844,1842030525603495980),(845,14499618272979467206722),(846,12876304794493026664514),(848,1657386792527724585),(850,1265544484197007380),(851,3449141),(853,3547445),(854,2548009),(855,3449143),(858,3547447),(859,108313439338637),(860,1441220607819104301),(866,3547457),(867,3252549),(869,3252551),(870,3318085),(872,14462706768234515324934),(873,3318087),(874,3318109),(876,118211594076231),(877,3023177),(878,3481929),(879,270242367599198216),(881,14942340130748496445506),(882,8781695141208258961583),(883,14610298737421724516418),(884,80273342496875),(885,756685010740740136),(886,1026900988382969956),(887,1134987379439861884),(888,2271892347914856037619194541916176),(890,3383639),(891,3449175),(892,3383607),(893,3210048754887929675798),(894,463918594536169494),(896,2515281262251981717995589676318748),(897,1080944183911415920),(898,963850593599782998),(901,3023201),(902,436899746759016496),(903,819735405523927094),(905,118211593429015),(906,27716862014),(907,3383655),(908,3449191),(909,3481959),(912,99515802632220),(914,1035908187637710950),(915,32989040214038),(919,3481969),(920,684627416702812184),(923,1008886589873487968),(925,3449209),(926,1071984270167023814),(930,810728206269186100),(931,8523251547150365327510),(933,3416445),(934,1121499673590669445),(938,1724940787072729168),(945,66522131382292),(949,1044961022799282325),(954,15089828501747556081668),(955,131951059410985),(960,950360688592978068),(965,548888),(966,62871780369240584889786503),(972,1819512527667970077),(981,59546533321462762991394950),(986,11437373169105750794247),(990,9335097462319832539309),(996,711649014467035166),(1002,886420685468218481171663208511),(1006,1116994424628510761),(1008,138554573168781),(1010,193520556802065),(1012,9445746396615687790749),(1014,1117012568181407864),(1015,1085494517078286505),(1017,591805464999363113123472277638),(1019,8560329705974331129990),(1022,70126220951341721758015622),(1024,1491011),(1025,594282856124500891624589729940),(1027,1121500773102297223),(1029,1121526065091354845),(1034,210560637919254),(1040,66524614721584),(1052,732917933985686871804041568292),(1056,77380144848956864486310063),(1057,508945242477723665),(1063,15053020593541486313538),(1068,1080968925809049744),(1070,1080990366486618164),(1071,8301958157414907936913),(1072,100617462030469),(1074,824258248953725061),(1075,42041865968848336764812812286730371220),(1076,16913301625),(1077,15302295673),(1078,131957436039345),(1079,1337631218984419376),(1081,1116972980930379896),(1083,1153060608666992797),(1088,732949363068065805943653335046),(1095,10920688686960572833809),(1101,10847144912193042309126),(1106,13577884562641187070032),(1111,732948758531360015135107252228),(1113,93695846661227923003334678),(1115,1657386792527724561),(1119,136350046027863),(1120,2892057),(1121,855785096552554646),(1122,117661570228391),(1123,14094443002827449352254),(1124,896315842521899142),(1125,154485544902678),(1126,47832447000596),(1127,2629913),(1128,1071984270166614182),(1129,1261055728110739476),(1130,210014305050686),(1131,1265559328744988697),(1132,3383679),(1133,76471790025011701868167220),(1134,227056735281214),(1135,9335137996365948010692),(1136,8560329705973257527465),(1137,3514721),(1138,176478126571600),(1139,62129319690288),(1140,70126220951332925597876358),(1141,3691380774),(1142,62870636653085369849487502),(1143,20804198438),(1144,70126220762169645747732615),(1145,4169459615997910106160),(1146,9445872508951536042172),(1147,1153060608666992819),(1148,262470492037476332793191841836),(1149,7932928714643804070023),(1150,1139511872942481555),(1151,103366442524819),(1152,21476384816),(1153,1153060607526084765),(1154,77380587498732848208527522),(1155,11806740463773598007344),(1156,3416373),(1157,9445872508950931939516),(1158,180871340670984),(1159,8781695141206178586793),(1160,7010591510958125162646),(1161,1153058409375244457),(1162,2629753),(1163,77380587593335931865440464),(1164,1139531666702352538),(1165,1819630178902294588),(1166,96723511387634440917876796),(1167,4026982438),(1168,2629929),(1169,1017933926403367090),(1170,21475229727),(1171,3449161),(1172,436899746759081992),(1173,436899746759098376),(1174,83572547723273),(1175,2150190453584585897409895756611588),(1176,636377653311096785366513262761),(1177,1139514621721690274),(1178,3023145),(1179,136899399000088),(1180,154485075001366),(1181,828762948898160788),(1182,1139531116677685405),(1183,72845455256526777146785932),(1184,21475287088),(1185,1139534964633067667),(1186,1139514621251829917),(1187,138552827412577),(1188,6789226077373397647508),(1189,1126024165750956215),(1190,70126220762169095992148113),(1192,75262384554053699334561942),(1193,23689936956),(1194,193521630584924),(1195,137454121574547),(1196,100615985537171),(1197,175929444253737),(1198,1333127614860410888),(1199,4169401048307872350216),(1200,824246153520529555),(1201,117659824562228),(1202,66499000599473590939918484),(1203,3514697),(1204,34155733378734739530358789),(1205,175925887311889),(1206,279249566853939208),(1207,1787965337157812228),(1208,453138044166158352911577563281),(1209,1017933926738911410),(1210,1477219165248233497),(1211,59848063818106017361830023),(1212,8892402629997260054577),(1213,846777897163571333),(1214,846777897297813668),(1215,1153058409375260853),(1216,981897982156111924),(1217,1661854653530554376),(1218,12101573072442370629657),(1219,1121496924677243028),(1221,851279847053607069),(1222,9224362949183414722717),(1223,828761849185280148),(1224,125356406153268),(1225,180871340654600),(1226,1121499673590669476),(1227,508963389251747888),(1228,92368640614409),(1229,4169401048307872243732),(1230,154487894016080),(1231,3579082725447514095624),(1232,1121500773102297238),(1233,9335097462319832473764),(1234,2287643984011888607240),(1235,1261038134985170951),(1236,175930249445405),(1237,279249566853939220),(1238,163279154610184),(1239,126457663250575),(1240,117661570228358),(1242,216195324652494868),(1243,1067457028019355804),(1244,1333091880732508185),(1245,153933305774085),(1246,76473413379056670485979157),(1247,9335137992517052784785),(1248,1477242804882251784),(1249,72845455265533977341075592),(1250,60480052248614),(1251,12819210398),(1252,1121523316177813670),(1253,963857191877664901),(1254,9150553435095270719608),(1255,8412548563055132721192),(1256,896317493198864519),(1257,131957435981998),(1258,138003474841748),(1259,508966136084504593),(1260,1071983720074371111),(1261,71937838568131166416920721),(1263,196825936879654),(1264,6641535013599545688116),(1265,5131994375935777747448446611333268),(1266,9445872513900143747260),(1267,1044962122310688903),(1268,1022420481855627428),(1269,1477242804748099601),(1270,1022418282630906004),(1271,1085494519158849702),(1272,1477224662806372369),(1273,7010550965916021211281),(1274,1135011021691650204),(1275,8449437547608159715461),(1276,1076461478293684399),(1277,828762948898250902),(1278,4169428079251954999304),(1280,1657386792527913008),(1281,828762948696850495),(1282,6789226074074929946774),(1283,66497856797758229383905413),(1284,196819494297638),(1285,1116971880478548009),(1286,4888635188481643205669913334481065),(1287,25300549680),(1288,22079324208),(1289,1130533264211607716),(1290,77380587570812985120686244),(1291,140754468380829),(1292,41210692803472468118441934760533229716),(1293,1477242806694608904),(1294,138553767673942),(1295,911193995134991197654536257584),(1296,1697904891965677588),(1297,633901773084911518939671339176),(1298,14647012062339038109700),(1300,62129319632937),(1301,1139540462862303411),(1302,1261023840260128773),(1303,1657386790648537136),(1304,175929444237353),(1305,202317723689001),(1306,76473265944715673285705885),(1307,7932901679850289528979),(1308,968373436358566035),(1309,1945617166800248880),(1310,360325355262885896),(1311,1477236207812411397),(1312,1396149973036507155),(1313,3088681),(1314,77380587498728999716487330),(1315,68916889231285583149793437),(1316,1837528577592639554),(1317,125358687854678),(1318,138554572144741),(1319,77380587539282837779161236),(1320,196820165517382),(1321,8120664112),(1322,1657454962584436816),(1323,6383334645262242160775),(1324,1657386792527724623),(1325,1116978477884440637),(1326,9150553421901131186296),(1327,136354743689336),(1328,25635987503),(1329,153941627314184),(1330,74960337607122626161082516),(1331,120960708673605),(1332,1333088032240345093),(1333,10920936392636995239944),(1334,9298127387684947132540),(1335,1396146124343336982),(1336,74960337607122625355743269),(1337,196819493773319),(1338,24025817167),(1339,10331293666351966789652),(1340,1441321209106374676),(1341,62870599741582824055120008),(1342,168797668150216573936684183442075429158916),(1343,77380587498732848476881044),(1344,120960709066900),(1345,21476384830),(1346,1477224662940590105),(1347,21475860539),(1348,19949194611138482535448580),(1349,108312969494662),(1350,153933305790471),(1351,118211594469399),(1352,153941761663001),(1353,8412530531066719535204),(1354,123157382897751),(1355,9297974246605583335548),(1356,544961945942654984),(1357,1771072098453726330888),(1358,3088713),(1359,8523251546600273789063),(1360,227053312335894),(1361,990910128676315293),(1362,12684566576),(1363,170427993546777),(1364,7932955736241568268447),(1365,72845418376549429549342860),(1366,8892371093253319286929),(1367,262474118076966323544475885574),(1368,855784546460033047),(1369,1819512527466668073),(1370,76473708490929757775700120),(1371,8892375605650314944687),(1372,981902380337037398),(1373,29059162171),(1374,279249567927812104),(1375,14610298741270015213634),(1376,1044962122512277637),(1377,29058646076),(1378,1914056232663285768),(1380,9445872508951535780027),(1381,71939646596753318401589398),(1382,176481749901320),(1383,130307430326404),(1384,180333127974920),(1385,1477234008789229576),(1386,8412706209390170570900),(1387,20804198422),(1388,1824016129711505474),(1389,1783483733065171010),(1390,138555311235258),(1391,2941209),(1392,66498484090639526938181777),(1393,72845455265533977341075596),(1394,6789217068525882196125),(1395,812187196989031197201966596121),(1396,227054990057497),(1397,8053768216),(1399,7674638256168252850309),(1400,3088737),(1401,93702598165064096695042088),(1402,515044718053547161499015979150),(1403,14647012062339038109705),(1404,9445872513900143747292),(1405,1914160141344555088),(1407,1044961018638082117),(1408,4169459609949858037808),(1409,72846230123373860933148820),(1410,5132068668962635908014202881851551),(1411,120960977502356),(1412,14906410425567597281333),(1413,8892375604550803300525),(1414,1153058409979633848),(1415,1085497268072390820),(1416,1139547611097505976),(1417,1121526065091354820),(1418,3691814546196360548097185681571974),(1419,6752265023136403062824),(1420,815243901531111464),(1421,1121527164602982497),(1422,1153058409308528824),(1423,4169428079251955064849),(1424,227054990180374),(1425,463918595743858696),(1426,1153060608667295932),(1427,1540278906014588953),(1428,887308094182588581),(1429,1126026915805282482),(1430,139100570427549),(1431,1261037034668236822),(1432,16710893635),(1433,136354475016245),(1434,66525151657992),(1435,21475328055),(1436,70126220762173494038659208),(1438,3448953),(1440,1153045214430232657),(1441,7637807826662960914582),(1442,8449455562006065258644),(1443,42540427909027167551653806981944344721),(1444,10920936384940078211079),(1445,1121496924677243037),(1446,9335137994716412084412),(1447,981897982155882520),(1448,8744788136213368578196),(1449,1031445275040972933),(1450,1139548160517439645),(1451,1697904892972556313),(1452,1139547611097530552),(1453,391851652166107156),(1454,72846488539946319787458735),(1455,34088887443478),(1456,175926021529617),(1457,25636487223),(1458,210014305050679),(1459,1040449725516734599),(1460,9335137996365948010660),(1461,29058588694),(1462,71335183677961894706487477),(1463,153933305790481),(1464,968389382498336903),(1465,810742502202318997),(1466,3137657),(1467,1153058409375260841),(1468,1040457421158686884),(1469,175925887426608),(1470,170430141227033),(1471,202317723713553),(1472,1135039063399170237),(1473,2695489),(1474,1657386792661942313),(1475,1333088032106094600),(1476,8560329705973257527431),(1477,887310293809905828),(1478,72845344589573134576918664),(1479,99516138307731),(1480,8120680508),(1481,8120664119),(1482,12684566583),(1483,12684566590),(1484,8523224525002509721750),(1485,1139547611097522360),(1486,8120721449),(1487,1333091880732368901),(1488,846777347407683732),(1489,20856405592772658254225414),(1490,1860034479021023257),(1491,8560068465856640852101),(1492,8449626711987856973988),(1493,1139547611097137321),(1494,508960090381402120),(1495,7382482992),(1496,77380144848956866029813934),(1497,9335137996365679403184),(1498,180329101525060),(1500,1540278906014343187),(1501,1540287703248216083),(1502,1139547611097129129),(1503,1396149423549374502),(1504,1612345295138857007),(1505,196819964190807),(1506,9445872508950931742893),(1507,8560113501852780404871),(1508,188023401275414),(1509,1950085029682266137),(1510,10773348927599706152964),(1511,14362591329),(1513,32039744295566358048260140),(1514,1261055727171264537),(1515,124809335308436),(1516,1261055726500126728),(1517,16710811672),(1518,136905304703000),(1519,252559716987521837668862312452),(1521,8412679160296561352741),(1522,25703202876),(1523,1008926177124515936),(1525,14906410421716219519017),(1526,1153060608063275196),(1528,846777347407683748),(1529,8560329705974398263431),(1530,14610298741270619193410),(1531,990907379897245829),(1532,828762947890700311),(1534,117661570228361),(1535,10920927384338698674184),(1536,1071984270166999175),(1537,175926021677085),(1538,589329282504680839952236593287),(1539,1477237308465479748),(1540,9961593115210722435078),(1542,1333091880732491801),(1543,262463237744567271133242507268),(1544,1333121018059104264),(1545,1612345297286275079),(1546,68727597416507),(1547,8120680496),(1548,1477228511097069575),(1549,1153045213624926365),(1550,66527366144041),(1551,154488296628246),(1552,9335183037310225391812),(1553,1585447395251560456),(1554,855785096552554662),(1555,32040113230447829554610180),(1556,1842030525804879918),(1557,1085497268072390852),(1558,1396163717401862163),(1559,207264854499369),(1560,309517049676330112222436499502),(1561,136351522684952),(1562,7010591510957722427527),(1563,67706782689426603701436470),(1564,1819512527802261548),(1565,1657386792192180265),(1566,1035947774888738918),(1567,14094443003379419758654),(1568,828762948898046100),(1569,1139532215585407016),(1570,108209708004933900502892567),(1571,59243416400319521383055493),(1572,1819512527668027438),(1573,756690507694317608),(1574,68915523942520203527618660),(1575,9335137994714465509540),(1576,1040457421158785193),(1577,1085469776657326242),(1578,6420241645857945133211),(1579,5131994375935408803559223275454609),(1580,860288145685758111),(1581,59848285192545700758487175),(1582,77380587552798587014054061),(1583,8523224525001905586323),(1584,1040432131384615062),(1585,55617081744409742328144007),(1586,8264965591174996852832),(1587,210014304714799),(1588,626455392838612595821153370271),(1589,6789226074075533926550),(1591,9335137992517053178016),(1592,202317723697199),(1593,9187518997881305768086),(1594,77380587593330983257538729),(1595,1477231810236170308),(1596,9150409306713055330424),(1597,75264155684703894810968198),(1598,8855482117502895767718),(1599,574468863360720706075104714918),(1600,36997716954740925359774937684648262051865944965124),(1602,9335097462319832473769),(1603,8892375605650314879142),(1604,9150598490336890331256),(1606,9335178533710396661980),(1607,9335137994716478775460),(1609,24763678768),(1611,233104049233982),(1612,6936804533563708219540),(1613,6789217066326523355284),(1615,1860096053349900313),(1616,55012803184930330922893340),(1618,616564265785070718620582330505),(1619,574474000446768720772995268740),(1620,508940844431228945),(1621,175929444253743),(1623,9335137994713458876569),(1624,596757225156504618829234905250),(1625,72541784865505680842326128),(1626,1261021641035644935),(1627,75264155630643656852258966),(1628,196820165517399),(1629,75264155684703895750516887),(1630,60150848751903525773131908),(1632,508939744919584785),(1633,6752310067929776644246),(1634,6789226075724599992467),(1635,10884056438381289766978),(1636,9335183032362221281449),(1637,5132068674705365723200650558799992),(1639,837766848812695697),(1642,508963388580306952),(1643,8117288054694178029629),(1644,4888635188480499354405059534512278),(1645,1261055726500126740),(1646,1139536611148849264),(1647,1477234008655208465),(1648,1914091971422199856),(1649,1121523316176773159),(1650,6862963503626974257287),(1651,1771072098453726330897),(1652,626473226597592430477972045996),(1653,855771350710730775),(1654,5192923329041046992433677113680034),(1656,9445818463007429484711),(1657,810742502202318983),(1658,626473528865958842727098843298),(1659,55314702657001752064344206),(1660,8523224525002106986646),(1662,433311053604868139712348897324),(1665,8523220018653901873302),(1666,594281345077933873674881261742),(1668,8707894651363545030829),(1670,1265559328208117785),(1671,1333091880732508167),(1672,8523413693229088104591),(1673,1819630178432057388),(1674,9335137994716478873769),(1675,153933305774097),(1676,1130507972356915350),(1677,11806740463772523429927),(1678,123155503570968),(1679,56628875812905),(1680,463918594066292761),(1681,11843201538727361036295),(1682,1842034377115516977),(1683,76471347307691621823561876),(1685,9224362949183414952095),(1687,55314924062969931588952214),(1688,136354743648309),(1689,125359358738485),(1690,136901278040116),(1691,136899398918168),(1692,125355600289832),(1693,1819630178432155692),(1694,194065480204308),(1695,136905304703072),(1696,123157382619188),(1697,136904499298400),(1700,77380144830941916288123055),(1701,10847144912193109417993),(1703,180333263233032),(1705,66522131365896),(1706,66523205148692),(1707,100067638714422),(1708,1026900988382969909),(1709,101167352012950),(1710,98966248038424),(1711,8523233532201361793186),(1712,8117414157133615865989),(1713,7637807818416556523665),(1714,1139536614974398628),(1716,1139547059999326328),(1717,123157516836918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcce2f68af112a9 0xcd626284d71301 0xce6349867f15e5 0x30ca1b6c1a118ad) (w 0x9c4b445b7806e 0xdc69b85b68eaf 0x16dc24f8b328b6f 0xacc15b87648f8b)) (q (w 0xca40908c5e905b 0x185c16c89b6929f 0xb6668c83210c36 0x17024b4c43d00b5) (w 0x30fc463855d07b6 0x25a42a049898bea 0x127c2db496987b6 0x21623e2c7c51062))) (q (q (w 0xf244bb4859938e 0x26de05380c69367 0x1f124eecd0304b5 0x27723e2c5b70942) (w 0x186c2c285d50bee 0x176c18c49dd8c3e 0xc3e187851e93ff 0x1de2513c39d0f39)) (q (w 0x15ac0a54ac780e2 0x1a96352814a8ad7 0xfc2576c35d01ce 0x17d42e0490d921a) (w 0x2be2578caf918ea 0x167423f85c10bea 0x2bce2bc8b1b1626 0x8e257ec47f0a41)))) (q (q (q (w 0x121a11cc48701be 0x2822599c51f16e6 0x17844444b3b83e2 0x1dba5b9c893167f) (w 0xac42e58bb788ba 0x34340a44bd18542 0xe145f0c11500ea 0x2fbe2f1883097d3)) (q (w 0x2fee26284d717cd 0x3214629884104b5 0x15442bc85d10bee 0x302e0738d169083) (w 0x2bc21f2c3e5087d 0x7c43234c339082 0x84c1ed854098af 0x178444e4c5f8b46))) (q (q (w 0x31d606b810298db 0x320e5d2865d17b1 0x1772576c1c915d9 0x2db2306c2f90c1a) (w 0x2c4447a82cf0ba2 0x2db62a7857915f2 0x1dde3bb892d0455 0x320a202c4050761)) (q (w 0x327c29f4c83870a 0x26940a481e90cba 0x2f145224c8b822a 0x32565a0890c9923) (w 0x327612582bf15e9 0x13ea5f5c79917d5 0x328e2248c9f896e 0xe04656c2a30745))))) (q (q (q (q (w 0x1cc5c34beb97d6 0x300e1bf8c02970f 0x32fe2f084e71111 0x32b2666c1051a05) (w 0x9cc57a4cad8712 0xbd42434cd18196 0x2cf43844a15942a 0x1b145e883a4967b)) (q (w 0x334e2d085ed0e86 0x20c44998a150b82 0x2be42e985f50bc6 0x20643fa8cbf0af2) (w 0x24ca677c35309ce 0x33bc5fd8bef19a6 0x1fd465f857906a6 0xc825f7c4e71032))) (q (q (w 0xdec1c2884718ca 0x8943e681e90746 0x1b143468bd109ea 0x17b412d87430b42) (w 0xc3c0e081e103be 0x17545fd85e31062 0x279456488f50ba2 0x139c3fa881917de)) (q (w 0x31b2564ccbf0af2 0x285c3db4bd18566 0x31b62f0881a97df 0x128a5f7cbef1075) (w 0x85418c4cd38bd6 0x1a2634487e299df 0x2a9267dc2b314a5 0x139c44888190566)))) (q (q (q (w 0xdec4634aa59592 0x1cfc3978a00918f 0x1cdc62f85ed1116 0x3d40808a4517ce) (w 0x15b42c285830bea 0x187c30d8bed149e 0x49c1cc4a4f8fea 0x305a1ccc0f9064a)) (q (w 0x30da60bc3850566 0x18842d64c3781f2 0x1cfc362872f0746 0xacc2b685ed0e86) (w 0x283e1c28a0e99ff 0x1a3441c4d018bda 0x1f343a18c5918ca 0x340442384f50bda))) (q (q (w 0xc3c0e081df03c2 0x33fc30c85d10baa 0x1fd42f18831149e 0x2b2444882b3154a) (w 0xc3e65f84e71032 0xe941d082af1871 0x52c00e816e9073 0x7633a866701ca)) (q (w 0x1302227c44f193d 0x1dc0a9469d8d3a 0x136c4018b5480ef 0x200e0348a2c82a7) (w 0x22b2188c0690621 0x2a464e4a2d9466 0x3fc1b98a189467 0xaa41d24a1989b6)))))) (q (q (q (q (q (w 0x14242ad4a4f86c2 0x15b40e0851f0a42 0x27c42d9822b076a 0x1b224f8c2b500e6) (w 0x7045874aa58c6a 0x11a62f584689593 0xec264ec4b714f9 0xe046554c9f8026)) (q (w 0x1b8c67fc8390f32 0x45e08b811a9a03 0x46e2b18bc31145 0x15862b085631149) (w 0x20e2452c5e10f9d 0x841de4d078f32 0x2122010c3f107d6 0x312441c4d0b8bc2))) (q (q (w 0x113c6804d0d8dc6 0x2cbe08a8b2e9a53 0x13ec2d584130d39 0x1cfc397874111c6) (w 0x34de2f087929a5b 0x30d26a2c3231659 0x178444b4d4798b2 0x3bc65981aa9a9b)) (q (w 0x3522659c79b065e 0x31326a4cc91057a 0x2a4c6934c4d986a 0x218419182030412) (w 0x206460e88469527 0x342a6a8c4e71116 0xcdc51183531726 0x18a426685eb093e)))) (q (q (q (w 0x17026b3c86b1aa2 0x2e545924d6d98de 0x359c6ab85790c52 0xf344ba4d579aa2) (w 0x204442587891adf 0x17b43a089671726 0x355c24f8a15076a 0x2c941cd83530ba6)) (q (w 0x15e46a884cd0c52 0xac43264d519ace 0x1bcc3638457077a 0xfc4204869b0dce) (w 0x115e27984ef07de 0xe6627387f50731 0x128a326c0df1aa9 0x122427a87cd0732))) (q (q (w 0xe6654a84e70bd6 0x2e441d2841f0325 0x1d0c33386c50296 0x19043cc41938bda) (w 0xe661cc8d508de7 0x31bc03881a90ec9 0x8e41da85c107de 0x1e1440787c1079a)) (q (w 0x17d42e98629103a 0x24b211cc4cd191a 0xed46b7492d8352 0x2cce6848b329aaf) (w 0x31bc0c981a30f65 0x228c3e880751832 0xed42e08d5710c6 0x13d411c8d5d1666))))) (q (q (q (q (w 0xd4c2e885d30bea 0x21ac2bc8b4d191a 0x1d0c3a086ab12ce 0xe64266849f0bda) (w 0xe6424f8d368473 0x10ac321884e9667 0x1024609811b0776 0xef40898aa48237)) (q (w 0x46c3d888030292 0x2eec6b78a850812 0x199c5ce83cd00ea 0x1ce438b86f50e86) (w 0x35342f6874112ce 0x18a450b8c6d1666 0x172a427c3990472 0x316468c85a1051a))) (q (q (w 0x1f7c3e08b171922 0x24b41f74b33978a 0x1e543bf83cd18de 0x1d460c8192925b) (w 0x355c43188a30f66 0x170422c8b33125a 0x285427a83b5078a 0x32341a985d30bea)) (q (w 0x259c4278579169a 0x285c24f85ed0e82 0x18a42668d510472 0x240461b42398732) (w 0xacc27387911676 0x1ce438b87430d8a 0x50425143998bda 0x20644488a950732)))) (q (q (q (w 0x8e427384891116 0x164411643998bd6 0x213e2f68739045b 0x240638b8cb91045) (w 0x115e1e684571075 0xe92496c49f0f35 0x13bc206857704ca 0x16442798a01170a)) (q (w 0x1dd43674b338566 0x200c0a483bd1827 0x346652888229a13 0x2a120d3c0f9034d) (w 0x1e6c5dd8d6f0236 0x13d442887d7034e 0x259c37a889d1676 0x1c5c68c8b9d0e82))) (q (q (w 0x32e41e685ed0e72 0x8e42f687390e2e 0x25c208dc86b0732 0x7041d88777026e) (w 0x2994243826f006a 0x3fc0d18535030a 0x115c68487b706e6 0x35bc54283b50812)) (q (w 0x2144496814100ea 0x139c2f588050fae 0x199c1e6850d099a 0x1d044b387430d1a) (w 0x30bc27a8b9d145a 0x1ce439f872f1202 0x24045ce8b330bda 0x1ce439f86c50e5e))))))) (q (q (q (q (q (q (w 0x14342fe85ed0e86 0x46e1cc82390236 0x35320d3c5690f31 0x127c3ca426f8236) (w 0xe661cc811b08af 0x15a63508aff0b89 0xe8c1bf838917a5 0x228c43188350386)) (q (w 0x1e620e1c81d0566 0x32b460c86a1883e 0x1ecc6848d55074a 0x15a422581c3156a) (w 0x50403a822b0382 0x1cbc137850d0732 0x1b14333868d12ce 0x17b43a187410e7e))) (q (q (w 0x218c45188a70566 0x17ac2ad811b103a 0x4dc190411b8472 0x8e624f8cbe8387) (w 0x404398426f9a6e 0x2d5c45986228733 0x1d0c35a8115070a 0x349a2b4c73911b2)) (q (w 0x319439b891101ea 0x1fd41918861186a 0x24061c98c689167 0x28fa459c7f51166) (w 0x9c1f7491180d6 0x51420f8d06925b 0x74c6a38702947f 0xd4c5d08bf101ea)))) (q (q (q (w 0x1f5c19188611722 0x2bfe40288511076 0x2a4c4808c4d063d 0x178c41989cf10c2) (w 0x17843fc87cf1092 0x9bc2f684f50ad2 0x32323e7c11b043a 0x16a466e84cd1866)) (q (w 0x213c44847f98c52 0x178c3c88831195e 0x20ce273811b0f9e 0x213c3cd4901893e) (w 0x46c41987f91202 0x22cc42348338f9e 0x13d42b4884f8f9a 0x139c2f685e31062))) (q (q (w 0x18e420f89ba9167 0x1c0a480c67d0d02 0xc8c1d580f5186a 0x1f5c41d837b10c2) (w 0x15a41168aff10a2 0x17b439c85e309ea 0x46c3e788b30ff2 0x1f3e6a685699066)) (q (w 0x139c2b484571115 0x5b40b5841488af 0x25bc277891b0dce 0x7c07080630c82) (w 0x1c920b5c1450292 0x2fc407a81d31a8e 0xc8c63589331a4e 0x41408a884b10c2))))) (q (q (q (q (w 0x319c51f44158ff6 0x18c1d5884b070a 0x218c0a2814901be 0x2b5c42547fb9146) (w 0x10543fd87b31a8a 0x13d43e885e3106a 0x1b1435a866711b2 0x229c2f687430e72)) (q (w 0x46c22b87cf0ff2 0x46e27385691116 0x14ea20ac2b5111d 0x2e4222bc539118a) (w 0x24ca2b4c37f06ae 0x1f123e7c61116ba 0x34da3e2c11b09ce 0x17b439c8385174a))) (q (q (w 0x44c0a447fb8472 0x1d41a981938326 0x21343d48a231067 0x17ac3c483371022) (w 0x21862f687430cce 0xa7c3bf818b0a0d 0x2e441bd838b0642 0x62e31485bb0b7a)) (q (w 0x1c4d884591239 0xe6c5eb8353159e 0x33d455b8ced0a7e 0x167c31484cd0912) (w 0x2dbc3b245078422 0x1f0468189db020a 0x2a4419045bb8422 0x1d0c3338b9106f6)))) (q (q (q (w 0x16f41a985bb0bda 0x1d0c333839b0c36 0x8442cf86290bda 0x25d463645bb89ea) (w 0x150424383c9076a 0x141c2dd85d10ba6 0x32442cf821104de 0x1d044b387430d8a)) (q (w 0xb4c08d8bc50bda 0x18a450b87fb10c2 0x21ac65f84cd0472 0x1e8c4198a648a0f) (w 0x6e43ff87df0f06 0x1d0c33385eb0a0e 0x18a450b82390bda 0x288a283c86b197e))) (q (q (w 0x17ac1808337172a 0x32fc3148239099a 0xbc44e845bb90d6 0x8541698ced0a7e) (w 0xe6a419cc910b3e 0x62c67789d1118e 0x1ce446c835305e2 0x167c10a82d30bda)) (q (w 0x18a43c188331922 0x15fc62f8b4e8317 0x186c30f8bed0bea 0x1e0c3988c910316) (w 0x2c5c681418b8c52 0xd4c11b48338f82 0x218e10882d301be 0x15fc2a0863d075d)))))) (q (q (q (q (q (w 0x186c30f8bed0bea 0x32442cf821110c6 0x15fc6aa87de8aff 0x4042dd88610316) (w 0x285c28380df01ea 0x21ac266811b0c52 0x17b43a186670d8a 0x121a0c5ccbf0472)) (q (w 0x9c42e985890836 0x141e1598c0c8837 0x4143eb8d031379 0xe946aa81490566) (w 0x15fe1a98bd500ea 0x162620f89bb0c81 0x246c3cc83891955 0x5ac089810b0b12))) (q (q (w 0x1f0427988670f4a 0x17ac40f881b1046 0x199c0c945bb89ea 0x1ec20c9c5ed0e86) (w 0x1d40c9863d8bc2 0x17b439f872f145a 0x8aa3d8c37306a6 0x1d0c346807517a2)) (q (w 0x1ec453281c10bda 0x21ac2f5826f0b76 0x1d0c33386c50e82 0x62c65f82390bda) (w 0xacc50745bb8752 0x85409b89068f63 0x1dfc3d8878905a6 0x1e6c39882b309ea)))) (q (q (q (w 0x17b43a186c50f0a 0xb4c10a85968f63 0x234c08588110b12 0x208c3d2803f028a) (w 0x37c333881f1632 0x1ec46aa859781fe 0x16ec06f80f50202 0x21ac08d83a90316)) (q (w 0x62e11c85ed0e86 0x70a11cc5e10dd9 0x94c64841c3842a 0xbbc11f425784ae) (w 0x116429f8a0d17fa 0x32446a48c530b3e 0x186c24f87830b77 0x2f1412b81290a96))) (q (q (w 0x29123d8c629099a 0x1744643849f0f06 0x95c094854b0f62 0x1ec631484cd178a) (w 0x95c094854b0b75 0x1f9a2ddc629178a 0x1f9e00881bf0ffa 0x16ec2cf8bed0a75)) (q (w 0x1ce457487e71922 0x95c09487b10bda 0x12242a58629178a 0x21ac65f84cd0236) (w 0xc8c61242578316 0x1ec608585888b77 0x5ac48d87fd8226 0x212442887a909e6))))) (q (q (q (q (w 0x16ea0b5c801109a 0xdcc094816b00c2 0x1d041a9837106d6 0x17b43a186670d8a) (w 0x1845d08d0a80c3 0x62c435811b0ff6 0x17b2030c26f04ae 0x82c2dd47fb9442)) (q (w 0x5143d887988b77 0x1ea40b5803f0f63 0x16ec400884d0e1e 0x1a5a0b5c37b0712) (w 0x200442685bb8b12 0x42c1b082a718c2 0x2e441d181050226 0x199c36281450ad2))) (q (q (w 0x31822b4c5ed0e86 0x1c843d487a1026e 0x1fec0b58aff0ad2 0x3d408080ff19b6) (w 0x1b14333806101be 0x9bc2f687430e82 0x21ac170811b04ae 0x2d4430e40618316)) (q (w 0xbf20b5c5d50bb6 0x3120c5c61d0a2e 0x1f3c0548441176a 0x54458a42579266) (w 0x30fc17c825b0426 0x95c30e85d50bee 0xa84158876f034a 0x1bca0a8c8190fea)))) (q (q (q (w 0xe7c12bc1eb00da 0x30640a882250456 0x30b40e083b50d6e 0x1ef428d85190f9a) (w 0x150c2bc84f5070a 0x216c08d80610a12 0x1b1454a830f111a 0x23643a1868d0d6a)) (q (w 0x17b43a089670e72 0xc040b484e71032 0x54618785eb0c66 0x255c4fd812b0761) (w 0xc9430389330bba 0x211c61b80f705a6 0x1cda137c7f50a12 0x78461f85350426))) (q (q (w 0x2d543e6819f13c6 0x13d41c287bd0a36 0x1fd428485430af2 0xdcc08d806104de) (w 0x54431984e70f5e 0x17b439c88d90bd6 0x1841878a9504de 0x8aa0a8c4e70236)) (q (w 0x67e5bd822504ae 0xa841588bb70b91 0x30b41da8c19033e 0x2c3c1c285190382) (w 0x216c28485430b3a 0x1a3435a86c5111a 0x17b43a089670e86 0x2fec30787af0c66)))))))) (q (q (q (q (q (q (q (w 0x17ac137815109b6 0x2a54187811b00c2 0x29c20a8c4e71032 0x240468188811266) (w 0x52407081050226 0x199c29185eb1aaa 0x1d42f687430d1a 0x544251419f85a6)) (q (w 0x1e420a8c5eb0912 0x2a540a880f90c9a 0x1cda0a8c4e71032 0xcbc07781ab00f6) (w 0x13d4574884e80f7 0x1ec3c885ed0e72 0x5442a38ac1152a 0x1ee08d806109ce))) (q (q (w 0x546532816b05f1 0x147a0b5c3c50a3d 0xdec58289890c0a 0x15e46788c868357) (w 0x542109c5090a86 0x17ac1808337172a 0x1ec3e2849f099a 0xf3c64a415180c2)) (q (w 0x107c0d4811300c6 0x246c3e08237105a 0x13d41698211074a 0x1e143d288111046) (w 0x199c362881f1026 0x1e6a11bc5ed0e86 0x1d0c36282579462 0x17b43e2849f046e)))) (q (q (q (w 0x18403d84cd0426 0x64c3d4426f8236 0x64e3e2837306a6 0x1d40c982d30afd) (w 0x2e74516826f0327 0x1b14333872f046e 0x84c2f687430e7e 0x46c030849f099a)) (q (w 0x24cc1b9835302a2 0x5aa109c07b0f8a 0xb4c419416b83c2 0x1dfa11bc81109ea) (w 0x73627a8731039a 0x14243c482d312ae 0x64c08d87c500c2 0x5ac11b8b9d145a))) (q (q (w 0x1cfc36286670e5e 0x184430385ed0e86 0x142449982130c52 0x18403d87c5093e) (w 0xec20c9c1510236 0x252c58b8957153e 0x96c3e085f70722 0x204411b84f505a6)) (q (w 0x84e08d80610a12 0x19f431c80d10399 0x1e24291827b1a96 0x15b42898a1e839b) (w 0x73412d85f70c3a 0x894036806503d2 0x1e2415982d30456 0x2d3408d85090f36))))) (q (q (q (q (w 0x1d0c34681c1099a 0x2e742f6873f0e5e 0x1840ef81e10426 0x4dc38140658f8a) (w 0x6a43db83210a6a 0x1f5c169819f18b2 0x89c15981e910a2 0x19403a8bd90456)) (q (w 0x1a341098b9d0eee 0x7842f687430cce 0x2d3453281c103be 0x13342f581510326) (w 0x18403d87c5093e 0x165c3c2406d8236 0x1e6a0a8c5ed0e86 0x199c0a888d312b6))) (q (q (w 0x17b41c287430d8a 0xc044008b95169a 0x46c030849f099a 0x1ec3e2806d01be) (w 0x8444fc8c0482a3 0x84c6aa87890e62 0xdc417682f11266 0x37c08d80610a12)) (q (w 0x64e3e2810101ea 0x4dc4ee81ab0641 0xb4c10a84f50efe 0x17ac3c480650e62) (w 0x236408080f50a12 0x64c5a685ed0e72 0x1f1424f806d02a2 0x1ec03084cd0236)))) (q (q (q (w 0x1d0c409859680cb 0x2d340328d550bda 0x1b406f81510326 0x1ec3e2849f099a) (w 0xe92032c11b00c2 0xd4c4408679179a 0x45417e89010b12 0x52406f80e10226)) (q (w 0x199c3468d551006 0x1d43d187430d8a 0x1f7c3c18ab50bda 0x1940de81b90fd6) (w 0xb8428685230bd6 0x18403d87c5093e 0xa4c11f40658236 0x96c4f388d100db))) (q (q (w 0xe1409141518252 0x107c0898a8c8247 0x1b1433382cd1236 0x213442885ed0e86) (w 0x4a45ca87890f52 0x32141a9836b06e6 0x20040ed85090a8e 0xb540a883ac8327)) (q (w 0x64c0c5415185ae 0x133424483ab082e 0x54403d87f9093e 0x32143e281db18a2) (w 0x142403285471582 0x17720c5c11b00c2 0x31440a8851b0c16 0x14242a38c8503b6)))))) (q (q (q (q (q (w 0xd841ab833882a3 0x1ad43978c711722 0x17b41c287430e7e 0x8743cb8cb30efa) (w 0x37c2a38523119a 0x199c3d882cc8327 0x15a43a183890d8a 0x1ea442688510bda)) (q (w 0x123440081930f12 0xeb401f820d02a2 0x37c07a80ff08fa 0x314456087f90316) (w 0x14240ed851b0ada 0x1943e2849f0a8e 0x54608d806100f6 0x5443c1809d0fcd))) (q (q (w 0x19424f85470912 0x18608d806100f6 0x19624482331031 0x1a7a03dc2771335) (w 0x34ca08dc2b90c7e 0x34c20a8cd4109ce 0x544030818b893a 0x64c24e883c8327)) (q (w 0x224a0a8c06102a2 0x67e030819389ce 0x67c0d5c4a11a39 0x52456f8a08839b) (w 0x27ec18c810503d2 0xb4c5e28c9118b2 0x120423b860c8427 0xb4c27a87cd0426)))) (q (q (q (w 0x139c3fa8847064e 0xf3462b80750a16 0x5440cf81cd00ca 0x13942708c9c839b) (w 0x266c0f9892b0eae 0x1ea4159895f08a2 0x315c423884d10a2 0x20040d5806500ea)) (q (w 0x7342ab819f12fe 0xf340a885fd142e 0x6ac31281928357 0x18cc0d5419380c2) (w 0x69c0a441ab8326 0x199c4b38cad074a 0x1c7c38e87af0d8a 0xacc65c84f3165a))) (q (q (w 0x22244238891064e 0x315c273885b111a 0x1942508d1d00ea 0x5441e681930356) (w 0x64e273888a80cb 0xdfc47c406580ca 0x19424f879c834f 0x18845e141ab80c2)) (q (w 0x1b5c36287170746 0x1dd436f41cd8dc2 0xeec37183f50f32 0xac40e68d6f076e) (w 0x13cc27789bf0ef2 0x6ac03a84f50fb2 0x1942668c9104f6 0x1ee440488b110e2))))) (q (q (q (q (w 0x209444f8151142e 0x2d020a8c0611152 0x1f643bc8a850352 0xacc27a8b1f039a) (w 0x54424f88b90f3a 0x18441288a9079a 0x19424e8065099a 0x1b8c2af862282a3)) (q (w 0x13bc22584450ae2 0x1cac3ad8b850b5a 0x164465c87170e36 0x209445488b90566) (w 0x18a443888b1113e 0x18403281510c4e 0x167c6b48c9080cb 0x32420a8c8090b3a))) (q (q (w 0x322c2ce859f17f6 0x1e444238075070a 0x25fc27387f51032 0x1942a484a10b6e) (w 0x67a0d5c19f0c4a 0x4544b641cd8942 0x22441598213870a 0x1d32112c81900ea)) (q (w 0x1f3463282111266 0xdec1c5831b0632 0x211c19382d30c76 0x16dc3c88075044a) (w 0x206444882b3039a 0x67c0d580650fea 0x6ae1c28810833f 0x12740cfc4e7033d)))) (q (q (q (w 0x340c4b48d04839b 0xcdc3ec821518f2 0x21cc5f689e709ea 0x3d408082f105d2) (w 0x1842db84cd0912 0x186c20d8a64844b 0x80211bc4cd164a 0x5244dc81131202)) (q (w 0x38435f86870cc2 0x24cc23d83a504f6 0xacc180823706a6 0x67c2918225066e) (w 0x157445c880910e2 0x1ee4412879d00ea 0x18403285b7142e 0x33e44294201839a))) (q (q (w 0x5243ec8105022a 0xe9435f866117aa 0x288c1a983710566 0x16dc3ce80750402) (w 0x20940cf84cd00ca 0x127c0e680611172 0x26fc5054201833e 0x52433286c3074a)) (q (w 0x1d41698d03020a 0x8945f48852844b 0x13344048c91104a 0x127c2db80610f3a) (w 0x31642de829e844b 0xcdc67a8d110422 0x2c94511861b17da 0x13d43ec822506a6))))))) (q (q (q (q (q (q (w 0x32445e281510912 0x2024032849f0b6e 0x67c2668061039a 0x84c42941518402) (w 0x1f62100c0610f3a 0x198427a8149199a 0xd4c49983a50d7e 0x84e16980751012)) (q (w 0x70463c810114c9 0x18dc27a822b0fb2 0x209408281490cc6 0x346c4dc42258f3a) (w 0x198c33286370d86 0x18841d142378566 0x1a3436087350ade 0x29940e0822b0c6e))) (q (q (w 0x200c0a480df0eea 0x84c112823714ee 0xb4c27988b110e2 0xacc3ce80750402) (w 0x84e2db8061104a 0x8943ec823717a9 0x1ee450c83730346 0x804169889f0426)) (q (w 0x22e4159879d00ea 0x54403088250c52 0x1942db819f039a 0x8f2032c19f093e) (w 0x11442b041518646 0x125443f419f915a 0x80615985ac839b 0x27da109c5e3106d)))) (q (q (q (w 0x125445842258202 0x199c12a814a84df 0x4bc461821284ef 0xba65ba8622859b) (w 0xb362b182cd06f6 0x213416683250425 0x21fa166c49b1162 0x167439e430f8926)) (q (w 0x1f4c09d831a8673 0x158c31184ed06f6 0x89c56488a2882f 0xc841e481e90a4e) (w 0x207c09d80750922 0xdec19185790fa6 0x188c20b819f09da 0x1a3438b88d90e5e))) (q (q (w 0x17b43a187390e7e 0x178445a889908d6 0x158c0e688b10bbe 0x1e5c44682d310fe) (w 0x21fc166830f0426 0x189457941cd909a 0xb3615988f28427 0x73643f81cd04dd)) (q (w 0x22ea137c495105d 0x96a187c8950c56 0xb4c18e4417858a 0xe0e1c184008837) (w 0x259c0a4871307e1 0x10063a187410cce 0xc821cac29b0729 0x1843f8405980b2))))) (q (q (q (q (w 0xbc041824288ef 0x11f621c85ca8107 0x14242a081bb1abd 0x155e2eb85408937) (w 0x1586219801307c5 0x15a609e81350759 0x7e0a4801f0289 0xf4e0fc83d30c8d)) (q (w 0x15be1698c790641 0x190a2bfc38516bd 0x1be43308a41003e 0x22f22cbc6bb0d7e) (w 0x27b432445bd8bce 0x12bc1fa460583c2 0x10c022852a895f 0xc1a303ca730292))) (q (q (w 0x177c377460d84fa 0x18ae22a89f08c23 0x2b2a31dc5450a39 0x92c10887470536) (w 0x1bce60f81488c9b 0x1bca38dc0d7027d 0x37c4a446f3820a 0x1cf60a4814b020a)) (q (w 0x1d1e195854d1671 0x1d5e01782c318b1 0x9045e38081194d 0x2064a783290416) (w 0xca60738c1f0289 0x205a2c6c58d0b91 0x6fc29e4777843e 0x18441747a38376)))) (q (q (q (w 0x1f162c887248f63 0x1f3e0df81bb0a81 0x20223e9c2b30dd5 0x2c3a3f3c7830942) (w 0x443fb47fb8af2 0x31da3fbc1bf0376 0x177c406482d881e 0x213e3f8884d80c2)) (q (w 0x146a430c3651721 0x1f9a431c1bf0372 0xf2c1f547e7909a 0x125c382484d8856) (w 0x219e008800b002a 0x147a440c5830a3d 0x223e0df81b90af2 0x1f9e3c187e710cd))) (q (q (w 0x1cd2433c43307c5 0x1d41598b850606 0x22661c28c968607 0x34343f183310d11) (w 0xd4c4048413094a 0x238c1d085ed12aa 0x1d643ae86c50e76 0x1cbc2d588d50ebe)) (q (w 0xe143ff87eb1132 0x11442c883030fbe 0x324c0db43038fce 0xa9c2748302836f) (w 0xc0e1c28591036e 0x1a261598a111309 0x12d43008a5911f1 0x2e443ff87eb182a)))))) (q (q (q (q (q (w 0xabc39f872f094a 0x1d0c36283a3054e 0x2bdc0a546018bda 0x2fc406f8ca1028a) (w 0x31243cc87e305fa 0x2c0de86e30dce 0x1ffc3f581b90022 0x1f1244cc3530fce)) (q (w 0x34b41e4858f0f9e 0x13a444c84b7105a 0xacc15387df0c02 0x1b1433389670746) (w 0xccc3a18741094a 0x2c00a8b910bda 0x11443ff87eb0022 0x18063e981b68667))) (q (q (w 0x1c3c09d8d5b0656 0x4400580150606 0x1c942c884ed0f7e 0xccc40484e70e0a) (w 0xc0e00880150016 0x15341e486890dd5 0x2c00a853b0a82 0x1f9c0df81bb0022)) (q (w 0x542a686008d13 0x1e8a300c0110016 0x1a242c7860113a6 0x202412885a90606) (w 0x2aa43df43038666 0x541c2838b0e1e 0x6ec008800b037a 0x2c273870506f6)))) (q (q (q (w 0xc0e1818011002a 0x1fd2199c38d0c45 0xe921c6c303093a 0x124c3fa4601856e) (w 0xe34439884f0606 0xc0e00880150016 0x21ca1c6c13b12e1 0xd8c61c46898bbe)) (q (w 0x2a3c3b147c59072 0xebc1d68a8101be 0x238c11a83030762 0x124c5f385ed0e82) (w 0xc0c20183f907fa 0x8d424a87ec846b 0xfe41fe84970e62 0xc2211ac3030806))) (q (q (w 0xa642d246af8d5e 0x121a3e7c53d0a72 0x1c8625684b90e42 0x21cc308c0610c21) (w 0x12742738be68fa7 0xfe41fe82351572 0x121a3f5c3030806 0x1fac3e947ff899e)) (q (w 0xff41fc82351572 0x5a3e9c3030806 0x14241eb85dd0952 0x5245d1814a9073) (w 0x14742a18b80909f 0xf140f0816b14ca 0x147a1d5c5090756 0x332a173c2ef05ce))))) (q (q (q (q (w 0x35a424385d308da 0x22662db82f305de 0x228e5c7846f0699 0x126c2d185c11131) (w 0x20242fb85f504b6 0x186426686329133 0x14f42a185130c3a 0x22644ab8873042a)) (q (w 0xbbc0ef81e10a12 0x15ba44cc1db066e 0x2b122b7c80918b2 0x22e403a86630566) (w 0x22fa453c54317aa 0x78443982150ade 0x22ce27a8884915b 0xe9435f8661144d))) (q (q (w 0x742462c8b90566 0x190433b86811136 0x9408a810b0c6a 0x8ac0a58149008e) (w 0x9615980751372 0x226e03085df0f3d 0x341a001ccc70005 0x23c2463c1090b12)) (q (w 0x144411548cd80f2 0x13ea479c11511e3 0x2526224891d896a 0x2ec24a5c3d70671) (w 0x9c6125826704e2 0x3124adc07511e1 0x146221bc0cf086e 0x25b62a789698af6)))) (q (q (q (w 0x25aa4bac2b3036d 0x522472c45311ca 0x7e603181f91272 0x25ba49cc07514d5) (w 0x2626031806b01a2 0x3724ddc6d907dd 0x11c0a440dd8baa 0x1d4200404780c6)) (q (w 0x15602a88e88bab 0x26f626c84c70019 0xf9e1f483e70801 0x36e06b80db02f5) (w 0xef24e7c41f17d5 0x142431d49d18812 0x1adc21185208c77 0x177c41f49db813e))) (q (q (w 0x2d23d8c7b113bb 0x1c5438340b5853a 0x9be273826e8e2b 0x173a4f3caab0b4d) (w 0x267468b45cf88c6 0x274c565499d88a6 0x40a326c48f0c9a 0x11445c249f1800e)) (q (w 0x1e1a42ec83b10ba 0x11c4274a0b892e 0x1e1c03a85c51372 0x203c15984511056) (w 0x249c39a868d0cce 0x1ccc52a4a0f8e5a 0x16a4507885c8e67 0x9bc69a485d901e))))))))) (q (q (q (q (q (q (q (q (w 0x283e15b8b1e84df 0x16ca508c15d1301 0x15ec61545b38556 0x34f427d4a198b82) (w 0x57c06e84aa943f 0x11ac241847f0b82 0x12ae531848681bb 0x286a46dc8db13b9)) (q (w 0x259c4c2807507ce 0x17b4235880f0e82 0x1e1c24988311076 0x25cc4c043e7892e) (w 0x4a401082dd080e 0x163c31a853b0d92 0xfc42d5806b00c6 0x1d0439f89670e5e))) (q (q (w 0x20ec228850d1056 0x2de40eb83c901a2 0xf5c06e85190ada 0x1f0c099846b0922) (w 0x1e1c249883109da 0x2fcc5608745092e 0x17b41f385470a12 0x37609980dc87cf)) (q (w 0x374364c4ed0f85 0x1434249883111b6 0x3764a585a90a46 0x150c5f98ac10e8a) (w 0x3724c2c50907ce 0x236a06ec3e70a86 0x236e2d485230a1a 0x1b2c12f8a610d25)))) (q (q (q (w 0x8a411388290666 0x7a410a858f07aa 0x17144f78539084e 0xfc1ee807507de) (w 0x236c1da83c50e8a 0x1d0434688d912ce 0x20dc2f687430e72 0x150c28485230912)) (q (w 0xf9c4c2880f01ba 0x12421f3ca0b01bb 0x10f405a44278276 0x1ac031896e816b) (w 0x261659e84fa91b7 0x26144184a0b895a 0x27742568441099a 0x288627e883093bb))) (q (q (w 0x258c4ee84951079 0x1b1c01049639442 0xf9e1f3899093bb 0x252a099c1330e89) (w 0x6841c6494b8a86 0x264607e89e0871b 0x21aa099c1390265 0x131c4c649e1877e)) (q (w 0x27c600789f0931b 0x652510ca250dcd 0x29c52b8c5b18aa 0x1eaa511c1a10272) (w 0x20f43f18a81172a 0x11ac2138829092a 0x1f8c5118a279322 0x13b43e18a0b1447))))) (q (q (q (q (w 0xfcc02e865b0ece 0x171440783eb0792 0x20c42f6874112ce 0x1e1c24a883d0926) (w 0x10bc5104a0b892e 0x1e9c27187631946 0xf2421388291416 0x20ac1f983eb00d6)) (q (w 0x1f0c4b3846b106e 0x17b43a088e309da 0x125441e84970f0e 0x24121f9c4931062) (w 0x246c53d80cf06a6 0x20dc41d86330cb2 0x82c11f442f8fc6 0x33c43389058a96))) (q (q (w 0x1962217c42f058e 0x62466780c9120a 0xf5c4c0891902c2 0xe421781fb106a) (w 0x2a044f881030066 0x20fc0688829084e 0x19fc4b78767144a 0x1ac1f484ad0972)) (q (w 0x2b6c56c805d00e2 0x52c4c2880f0082 0x5a46aa87631946 0x11ac3f188371056) (w 0x1c5c3a186670d8a 0x238c27687c30e72 0x125c3c385ed0e82 0x124c4188495107a)))) (q (q (q (w 0xf20c4c3f3076a 0x24c4c8874503aa 0xe3409d896114ae 0x131c0be41d58fc6) (w 0x258c2198a2282fb 0x5f44c080ab018e 0x1c43b381a100ba 0x125c3c384ed0f86)) (q (w 0x6243d384931062 0x1d141ec8a2287d3 0x2ac0ca815902f2 0x23c09981a100ba) (w 0x125c3c380710ece 0x26042638a8082f3 0x13b43e183e902f2 0xfcc1da84931062))) (q (q (w 0x6520bcc1890f4e 0x4e405383d91422 0x5e424089911446 0x17403887670342) (w 0x125c3c384ed0f86 0x6243d384931062 0x17b43a186670296 0x125441e84970f0e)) (q (w 0x2a14389814682f3 0x11ac0bc880f00ea 0x1d0c33384970f0e 0x20f42f6874112ce) (w 0x1740634179892a 0x4140998147011e 0x2b8c20b41338342 0x1d140478aef0313)))))) (q (q (q (q (q (w 0x12440ac815b07b2 0x1f8c0558133032a 0x199c24b878708d6 0x125441e85ed0e86) (w 0x4cc0ca43e98342 0x24c0be41338342 0x29c054899104b6 0x5744c685f90266)) (q (w 0x1f8c0d083e91302 0x199c24b878708d6 0x125441e85ed0e86 0x1d9c228883b0882) (w 0x124c418817908a6 0x152c5d38cd88267 0x1d141f1815d8416 0xfa63f180a70156))) (q (q (w 0x32404584f902e1 0x354414842707d2 0xb1c4b78a2501a2 0x414020805d00d6) (w 0x1d8c0a586e7101e 0x4cc3d384e31aaa 0x1e1c23588371056 0x1d0c33a8667092e)) (q (w 0x110424a883d0bda 0x114441d84430892 0x20c40bc84530ece 0x124c41886c90926) (w 0x5e613083a28267 0xfa62f68b6b0e85 0x13b43e184271052 0x20c42358105091e)))) (q (q (q (w 0xfce24a883d0926 0x66c0cb80ab1421 0x24c66b8b90882f 0x20a40ea838d08fe) (w 0x1f8c20b837b1482 0x1741ce880f0d6a 0x18c41580050f4e 0x2dbc3b3801f0292)) (q (w 0x1d0c33380df07e6 0x1e1c24a883d0bda 0x20c43648133092e 0x68436440058926) (w 0x2dbc3b387a7000a 0x20c42f687430cce 0x1e1c24a883d0926 0x328c6134005892e))) (q (q (w 0x524031800501c2 0x1e1c41b882b003e 0x238c3a18667092e 0x20c409985ed0e82) (w 0x1624a883d0926 0x2a020afc15f146d 0xf5c2ef883f066a 0x109c1da852b106a)) (q (w 0x11c024882907de 0x2b6c3e1896f144a 0x11ac41b882b09da 0x1c5c3a1866701be) (w 0x50c61180d30e72 0x238c24b8787000a 0x4cc2f6874112ce 0x125441e84931062))))) (q (q (q (q (w 0x4cc24b878701ca 0x195c2218abe83ab 0x402480ed07e2 0x34c0a188371056) (w 0xcd442789ba866b 0x140a18c2303aa 0x199c4b388e307e6 0x4cc2f687430e82)) (q (w 0x125c3c3846b1056 0x125441e84931062 0x37c4f08a80800b 0x1e9c26c8495107a) (w 0x17841de4133800a 0x18c0a4804907de 0x39456d86c712de 0x199c4b3813301c2))) (q (q (w 0x20ac2f687430e82 0x20c424b8787106e 0x101c24a883d0926 0x354c3c34133800a) (w 0x75624a883d092e 0x20dc4158adb11b6 0x124c41884970f0e 0x2b6a19ac005080e)) (q (w 0x1d8c08383bd91b6 0x20f441b882b0f86 0x7540028407092a 0x125c3c384931062) (w 0x4cc19a43f38266 0x20dc4158ada866b 0x124c4188005080e 0xf240fd8834882f)))) (q (q (q (w 0xdec051828a83f7 0x246c16c864f0f32 0x13a456c84ad0d36 0x18cc2ef8955107e) (w 0x7fc3a2815d1076 0x7ec29183dd0416 0x238c41484e3084e 0x41408486c50e2e)) (q (w 0x1d0c39c87410e76 0x105c33f85ed0ec6 0xfcc0c3833501a2 0x355440781d500c6) (w 0x1f8c41b882b02d2 0x20c424b878708d6 0x101c24a883d0926 0x28e09980b7000a))) (q (q (w 0x20f206ec0dd10d5 0x2172099c49507ce 0x118c0ad883b199e 0x6844db80c5032a) (w 0xf8c029804f07e6 0x125c3f1848f0266 0x2541fb84931062 0x14e00280a30f4e)) (q (w 0x4ce41a88d51075 0x4cc23181890195 0x6540cd815b06f6 0x2543f18139014e) (w 0x1ce446c8a270342 0x136424a883d0bda 0x14c00280a30f4e 0x125c3c383f301ba))))))) (q (q (q (q (q (q (w 0x196a002c495107a 0x1d04256896714ce 0x75406f85ed130a 0x143b3807108a6) (w 0x124c41884970f0e 0x2a02002c495107a 0xe145b04053878a 0x32e14d85a48147)) (q (w 0x37628485471909 0x4ce1a08269051d 0x39c3d6415d8476 0x75641781898f1e) (w 0x7ee3c2862b0f35 0x7fe3c7889b0f39 0xa2e24f849d0926 0x28341fb84330b19))) (q (q (w 0x176457282bd0fde 0xcc42aa84950062 0xf040488424851f 0xb6623a89228123) (w 0xb4c17c83150c89 0xf9e14d8320866b 0x26c21f9c2110dca 0xc8421c8417826a)) (q (w 0xd2c007853d0a76 0x1424169846f0bba 0x10bc07a8334885f 0x11bc2ee834d068e) (w 0xbf219ac2d30a12 0x146c13a842f81ea 0x1424108825b03be 0x118e19a801505a6)))) (q (q (q (w 0xbcc28d857d0195 0xfcc190831d04b6 0xcd400a82d301ae 0x118c29d853d0872) (w 0x9d417e431d8a12 0xfca23ac1df0a36 0xc7423a825b082e 0x118c29e853b0872)) (q (w 0x14240078015066a 0x1fec402431d85a6 0x221a19ac1b90606 0x1a2437744178bbe) (w 0xcd619a880c88c7 0x11b42e089690025 0x15c190834b0bba 0x96c16985371362))) (q (q (w 0x1fdc2848ab71616 0x78423144758b3a 0x19241d64463842a 0x25fc231452b8a3a) (w 0x85429585790b6a 0x142418e84750a7a 0x14ac54585190fee 0x142423a853d042a)) (q (w 0x14aa231c7f7063a 0x14e410a83af03c2 0x1fdc18e85090a76 0x14de3e9870288eb) (w 0x18ae295858d83c2 0x14f402b83f313a5 0xb4c284862b042a 0x118c23a87f7063a))))) (q (q (q (q (w 0xc5c2f643f388ea 0x7a403a897f10e6 0x27bc29c87310b6a 0x1bac1d784970a32) (w 0x7040ed81e11516 0xfcc18e852b0c56 0x1d459a43178a12 0x118c0a886ea88c7)) (q (w 0x125c4bf87831012 0x16d42dc83c9076a 0x218c3d1851d0a76 0x6e40dd8303100a) (w 0xfcc18e83170016 0xf745c441518a12 0x54628483f302a2 0x22ea0dcc3031009))) (q (q (w 0x160c2fd41bb8bbe 0x220218bc3fb0696 0xc760f0800d0786 0x147a0fdc1fb0ec1) (w 0xacc23d43c39702 0x11d626f8a3087e7 0x26640a4452b80ea 0xc946628cbc8a73)) (q (w 0xf0a2dcc2d301ee 0x1f621e1c2ef06e6 0x22143ce8825114e 0x2212327c5470a8a) (w 0x196640b878f08c6 0xeba33fc8b30fb1 0x316419080570262 0x1a2616981e103be)))) (q (q (q (w 0x151445c80610375 0x150c44181510a86 0x13d43e041bb82a2 0x1d0c362839f0566) (w 0xdec1c988bf0bda 0x17b459087388d93 0x4141e485450cfe 0xb4c0a885330642)) (q (w 0x6640d484a28dcb 0xebc1e283c302ca 0xa7c04486e50262 0x26c41fb83ff0876) (w 0x1b2418c832100ae 0x1514169850904a6 0x14cc2dc852f0a8e 0x6ec0a885430372))) (q (q (w 0x4c4372408986a6 0x26c41fb83ab075e 0xc6419082f100ae 0x14cc2dc854505a6) (w 0x150c0dc80891266 0x2e0c1f7416582a2 0x1e744128075073e 0x21843d241999042)) (q (w 0x6641598825104e 0x77c13a851f076a 0x5941bd834104b6 0xd4c044898b1266) (w 0xf242a385450a12 0x150c0dc85330b72 0x209a044c1bb02a2 0x20940b2c0610bbe)))))) (q (q (q (q (q (w 0x5442a385450566 0x27c14841998376 0x1ce437a812c853f 0x1d0c36289070bda) (w 0x54429982d30bda 0x1a24327412d8332 0x6e429985b90382 0x52a0ccc1510a86)) (q (w 0x37c0808c79046e 0x1d40cc82fd0cfe 0x224096879d104a 0x16e42a3854505a6) (w 0x5442a181b90a66 0x98c48d40898376 0x1b3c366867b03a2 0x3034542802913a2))) (q (q (w 0x1d04362868d12ce 0x196415985ed0e86 0x205c3c7887f110a 0x1514170850d0112) (w 0x14cc2dc83c90a8e 0x6ec0a885430372 0x129c210800c8113 0x58a096c05302d6)) (q (w 0x121c28f84d90d12 0x20e425483bf062e 0x4d45c788a30642 0x23242ee812d075e) (w 0x2241ee83d708d6 0x6e416985090a66 0x1242044c1510a86 0x4b62358089026a)))) (q (q (q (w 0x2e020b1c2350e05 0x5ac17e86090842 0x12420ccc05303c2 0x4040cc41bb827a) (w 0x66409681628333 0x142423585dd0376 0x2240a8854305a6 0x77c1b882fc825b)) (q (w 0x126c10883e682c7 0x150c0dc82d304b6 0x17ea0ccc08902a2 0x228c254819902c6) (w 0x255c07a82d3171e 0x199c29c41bb8a12 0x28c44678bd48423 0x221441288b90fb2))) (q (q (w 0x8d610887430bda 0x7fa11bc89b0f1d 0x27e424d41ff846a 0x263c11ac34704b6) (w 0x150c0dc82d311fe 0x255c07a808902a2 0xe2c41042f18a12 0x1e143cd877f0566)) (q (w 0x11042e243178f3a 0xed425181ad1836 0xde456e862d090e 0x259c1a380f508de) (w 0x359400b439f8e82 0x13d441943c38bea 0xb4c1cf83e7902e 0x6e41a3825b0012))))) (q (q (q (q (w 0x209403a8a3c873f 0x306c220839f0bda 0x121c1da84a3035a 0xf0c1bc8add0c5a) (w 0x6e412d85a3062e 0x22418a854108de 0x48409880f503fe 0x151c09681bb020a)) (q (w 0xd1c0a885430a8a 0xbc4177850912ae 0x9cc28780c8873f 0x2141cf824b04d2) (w 0xc542a080b50012 0x3c044850905e2 0x414090813103fe 0x15142a3812d0376))) (q (q (w 0xa7a05ac1510a86 0x13fc26584cf09fa 0x14540ef84870946 0xb4c0ff80b505fa) (w 0x11bc09685450a86 0x4840428131020a 0x54400785470376 0x7ea05ac0f50012)) (q (w 0x259c39782910a72 0x1cfc04f86670d1a 0x133c27e87430e82 0x128c2f684ff0996) (w 0x14540ef864f090e 0x2d41a982fd0382 0x4b42a2854305a6 0x214098810508de)))) (q (q (q (w 0x3c2a381bb0242 0x2607a800902a2 0x15042fd83ff0b49 0xb9c0b583ad042a) (w 0x77c17e836f04ea 0xb4c284824b049a 0x2240a885430372 0x1d41f340b58012)) (q (w 0x1d0c18b86670292 0xbf42f6813706a6 0x121c1d58515075a 0x17ec56e810507f6) (w 0x6e42a3819904b6 0xb4c2ee8009025a 0x5442a285430a12 0x1d0c108828a8243))) (q (q (w 0x13fc26785ed15ea 0x145408284870946 0xbf419083f7087a 0xd2c16585a50a1e) (w 0x15040908253068e 0x5442a185470a8a 0xb4c2ee812d0112 0x163417e41218a12)) (q (w 0x14c410a849b068e 0x5442a180b50242 0xb4c2ee80090112 0x121a090c3250a12) (w 0x168c2e08ab909ae 0x58c030849b04b6 0x6e409085f50bee 0x4b404481510a86)))))))) (q (q (q (q (q (w 0x48628482d30bba 0x96c6b285a30fd9 0x17dc0b188990936 0x6e416985090bea) (w 0x221419280890a86 0x6ee0a88545025a 0xfec3ec83ab0add 0x126c29885fb09ea)) (q (w 0x151409688850112 0x8542b741fb82a2 0x7040f0864f10e6 0x2d40fd834705fa) (w 0x151419281210376 0x1774004812d02a2 0xbe205ac50905a6 0x177405a898f046a))) (q (q (w 0x150c0dc82d30a12 0x306a05ac08902a2 0x217c0ff41218346 0x1064251812102ce) (w 0x4141bc862d1702 0x359464f412186a6 0xbbc28f8121063a 0x48623685c10372)) (q (w 0x221a0b3c4d70c39 0x1dfa0ddc5df09ea 0x6ec3e087d70a0e 0x59c2f687430d1a) (w 0xec409b80130c9e 0xbf40e081e10a26 0x27e42d183250242 0x142424d819904b6)))) (q (q (q (w 0x6e42a3854505a6 0x4b404481510a86 0x2d423685d30012 0x1842ef87da8243) (w 0x107c66d41678f96 0x205c3d281190d2e 0x4661d282b3103e 0x7ee4418bd51045)) (q (w 0xe941c3825f0232 0x1d0c33386c51722 0x4662f687390dea 0x1b1408c82570f09) (w 0xda41d485ed0e86 0xcec0e082fd06a6 0x7fe0b288168233 0x199c34681fb0a0e))) (q (q (w 0x46411b85ed0e86 0x5442a1854705a6 0x4b40b38121025a 0xbf41a988c48233) (w 0x193c3ec810f0382 0x464442879d104a 0x151c2a2854305a6 0x9208cc12d02a2)) (q (w 0x26a435f86870cc2 0x22b417e83690f72 0xb4c17085230a1a 0x151c41282b310e2) (w 0x5442a185451172 0x22f444c8d6483f7 0x1424442879d03f6 0x4b404481510a8a))))) (q (q (q (q (w 0x209a0fdc1210012 0xea42ef88bb004a 0x199c17085230a1a 0x1842f687430d1a) (w 0x205c4ae8882804b 0x1e144ae879a8423 0xc840f48211004a 0x784211803d00ba)) (q (w 0x1d0c346812d0a8e 0x70c1d8816b0bda 0x6e405a800905a6 0x5441df85090a86) (w 0x8460ef8ba8804b 0x150c10a85a50a81 0x94c1fb808902a2 0x14241df82110242))) (q (q (w 0x1e14100879a846b 0x163c333872f0292 0x17b42a087430e7e 0x9402e8105062a) (w 0x108c0fd8c59007a 0x5ac4fb81190ada 0x8d41d880f703c2 0x6e42a382d3016a)) (q (w 0x2404481510a86 0x9628483bf0422 0x1dfa01ec2530b49 0x359433f87630376) (w 0x41409b89f905e6 0x150401e819904b6 0x40407c83f9042a 0x1514169802501be)))) (w 0x2240a885430372 0x8441fb8009025a 0x12c509077e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51509735024652564827506471516124807187),(2,14429880372),(4,1040457420286369939),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,15975150599754777567237),(15,153933305790469),(16,12102523333613684621382),(18,1040457421762781365),(23,8560118009301034123397),(24,9187550532977523703905),(27,9335092931777203462169),(30,131957436039355),(35,153934245339143),(41,1031445275376517253),(42,70126220951332925597876375),(44,7342659925882862485639),(48,16979533911),(50,139103523110999),(54,72241877799447149084442760),(55,2287612460463764455441),(59,55616491349509745386070151),(61,34155733464315227883773977),(62,62870046267194771252543621),(64,70126220757662197494333593),(65,574459795310133834047684739206),(67,92369178460297),(68,1040457421360128181),(72,8707854109071897665669),(76,139102919057565),(78,66526292402201),(80,720663361620533263),(81,175925551767569),(88,42540326499454122677642869551572164728),(101,131957436039359),(109,6936696433976968110220),(110,1139537714687090857),(119,1031423831812808851),(123,1031424932129742981),(139,14647106643980540108804),(141,277330607474187983474303238160),(142,212945636025492529259076435972),(143,689133764974657566),(144,69823915529300741966889108),(145,47832782790681),(148,1040433780048076967),(150,1040457422433870005),(153,105016045478050),(168,1044962122512392373),(169,626473226597592412882832957588),(174,472950223541155074972583215240),(175,8080642276071874658451),(177,9335083925129450070164),(178,92367097618472),(179,117658348363806),(181,1062975421308903557),(187,136353804386401),(188,175926021693485),(190,8080394567646874599564),(193,7564052382712138514580),(196,7895909108658213396501),(197,125359426043957),(199,5131994374424140835061297017135237),(201,126458870415447),(207,202326246514785),(211,262470492037476332793527386156),(213,100066832932904),(217,421967749342159459622661945971799740268548),(218,19931783206),(219,508967237542461488),(220,1966243),(225,8523251546600273862791),(230,7181353014),(231,4169401060401426366472),(232,10773348927599370608644),(234,7896017197252722999317),(241,810742502202318980),(242,1049447026616762533),(243,1026919682631049348),(252,463900999866826759),(254,10847144907794660253702),(255,117659019452456),(265,9335174030110903541857),(267,819750800968704134),(268,1035923583082487942),(269,1035927981531652230),(271,8412530502476195242009),(272,53198639737299335484866695),(273,1819630178432155689),(274,1031425481885761669),(278,227056735281239),(281,117659019255848),(284,1026900988382969977),(291,1819630178902294581),(292,307041168527758110209454997532),(295,279808000370424893023302664236),(298,15975119085003753037832),(300,25636487227),(301,102266259734690),(311,16711581748),(312,9445818460808271995045),(315,15975119085003753070600),(322,170427993677839),(323,1040457421293019305),(327,2810232856300132929046583392310570332368117857),(342,175925887344657),(356,262474118076930293647676858374),(358,4169459615997910106153),(359,76473745654667421699965096),(360,7564052382712339865754),(364,1017933924859789459),(365,89462761392976722774892552),(367,837769598330101906),(369,819741999438700567),(372,8121073726),(385,1335409),(386,279253416688271382),(391,9482761497890326970464),(392,1261037035473543173),(393,4706091014078297540169694620868744),(404,3800421121490753363990),(409,210014103363639),(410,127008962273404),(412,8892375605650516467910),(422,124258908332187),(423,23689920560),(435,279256163923689480),(438,626464157218677831915835392145),(449,3209981193195327004680),(454,64986515087325502857519249),(458,131404458836150),(459,12819284126),(460,6678405983749633261592),(461,9335178533710866424028),(462,153934379556886),(467,80273342496835),(469,41875712476804072290849526162107039877),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(478,32040113230447830024470537),(483,125358017388676),(489,463918594066161671),(490,12027736550504854511622),(495,126458200178887),(496,10920927384338228887577),(497,126457663250566),(498,71939572733229025648033926),(500,8120623126),(505,508939745993367572),(506,15053020595190753755202),(508,923326993851793540),(510,932334193106534532),(512,13909813420950976405512),(513,986377388634980484),(514,65894242622850078675615876),(520,13577312605486631723077),(522,10920981420936351916049),(523,138552827387990),(525,828762948898177174),(527,14942159953224739758086),(531,968389381894627487),(533,196819494248527),(535,846776247694688403),(536,196819494232134),(538,136354475475031),(539,7637744768020833730696),(547,123314603042287727034376258),(551,1585329197751574557),(555,8781695141208057888974),(561,544974042382540825),(564,83571004678231),(570,4169234399177667166216),(571,139102583545977),(573,270242368672964628),(574,77380144848943670346965168),(582,1031427681043259561),(597,10331167588657244872712),(599,1010196854899879905402200621122),(607,262472305979671133941301526556),(612,1139540462795194525),(617,9445818456958303469725),(622,9445872508949925167261),(623,176473294159880),(629,7895918079571503816727),(645,15436906723),(647,131957436063918),(648,163279154626568),(661,508939745993367574),(666,8117414157133750182035),(667,131951194325124),(683,1071983719068778662),(684,1117020816129425449),(687,222108462866476),(688,1035947775090065607),(690,3911146634576151437356),(691,18610530701354691351287750754771795977),(692,7932987261437885997188),(693,360326454774497288),(698,1771072099553237975048),(699,307042076661112988414421516332),(703,4026982422),(704,77380587593326032367927453),(708,122414069709916001290829830),(709,1135039063399170220),(714,13577312601638340788271),(715,1012731970867714610003559235590),(717,13503521126143398363185),(722,131957436039342),(723,131407076245678),(727,15680241429891399680048),(729,13577312604387119833129),(731,1139537711398584407),(733,46525129951315658936051423037645537286),(734,138555109081141),(736,125908712800453),(737,463901001410486280),(738,1477224662806372377),(743,77380587593332631518183569),(746,13909813420950976536601),(768,175929444237329),(770,8560320675683117465733),(771,1612442605138944007),(774,1396149973036703791),(776,657599221734514775),(789,594281345004146879235148103814),(794,1751936540138848260),(795,3481897),(796,1769950938648330244),(797,1121523316177797284),(798,125354795540508),(799,1751958533056086060),(800,1823994134176776196),(801,1842008532686258180),(802,7748447747163028619411),(803,3800421130838347137049),(804,1044961022799282309),(805,1445717610041311280),(806,594281345077884325831166582950),(808,3318031),(810,3547409),(811,3252501),(813,1477234008655077393),(816,3449113),(818,3514649),(819,3547417),(820,3318043),(821,3350811),(823,3416349),(825,3514653),(826,3547421),(831,136353804435576),(833,3350823),(835,3449129),(838,3547433),(839,792315781208054499549722492932),(840,128452426897000134244352014),(841,1783483730447679532),(842,14352044320389790793794),(843,1819512527466643500),(844,1842030525603495980),(845,14499618272979467206722),(846,307041169708493860410606764060),(848,262463237855234218180017823750),(850,2213847999418284015624),(851,3449141),(853,3547445),(854,2548009),(855,231451358846998),(858,3547447),(859,108313439338637),(860,1441220607819104301),(866,3547457),(867,3252549),(869,3252551),(870,3318085),(872,14462706768234515324934),(873,3318087),(874,3318109),(876,118211594076231),(877,3023177),(878,3481929),(879,270242367599198216),(881,14942340130748496445506),(883,14610298737421724516418),(884,80273342496875),(885,756685010740740136),(886,1026900988382969956),(887,1134987379439861884),(888,2271892347914856037619194541916176),(889,680100174420451336),(890,3383639),(891,3449175),(892,3383607),(893,3210048754887929675798),(894,463918594536169494),(896,2515281262251981717995589676318748),(898,963850593599782998),(901,3023201),(902,436899746759016496),(903,819735405523927094),(905,118211593429015),(906,23690330174),(907,3383655),(908,3449191),(909,7895918115861831000198),(912,63475837468670134038831197),(914,1035908187637710950),(915,32989040214038),(919,3481969),(920,684627416702812184),(921,1927670940226666576),(923,1008886589873487968),(926,84631596599101415626055688),(931,9187518980837935972488),(933,3416445),(934,1121499673590669445),(938,1724940787072729168),(939,40047699364997350205752611991805223045),(945,66522131382292),(949,1044961022799282325),(954,15089828501747556081668),(955,68916667739741308687400985),(960,950360688592978068),(965,548888),(966,62871780369240584889786503),(972,1819512527667970077),(981,59546533321462762991394950),(984,117659824758836),(986,11437373169105750794247),(990,9335097462319832539309),(994,122113314260296803700695095),(996,711649014467035166),(999,8855482117502896029894),(1001,80273342496881),(1002,886420685468218481171663208511),(1006,1116994424628510761),(1008,138554573168781),(1010,193520556802065),(1011,1335320),(1012,9445746396615687790749),(1013,1121476580557750385),(1014,1117012568181407864),(1017,591805464999363113123472277638),(1020,1139543212245655721),(1021,1139543212379906212),(1022,122414069804511934699216919),(1023,1013425378033901716),(1024,1491011),(1025,1261030437598470149),(1027,1121500773102297223),(1029,1121526065091354845),(1034,210560637919254),(1046,180326148710470),(1056,633901773933556344464017268898),(1057,508945242477723665),(1062,1612468993418453060),(1068,1080968925808935056),(1074,824258248953725061),(1075,126457864577158),(1076,16913301625),(1078,131957436039345),(1079,1337631218984419376),(1081,1116972980930379896),(1083,1153060608666992797),(1095,1139543212245418147),(1106,125354929758238),(1111,732948758531360015135107252228),(1115,1657386792527724561),(1119,136350046027863),(1120,2892057),(1121,855785096552554646),(1123,435607954930828453738943761955108021264390),(1124,896315842521899142),(1125,154485544902678),(1126,70126220762169645747806343),(1128,1071984270166614182),(1129,1261055728110739476),(1130,210014305050686),(1131,1265559328744988697),(1132,3383679),(1133,1787965337627672585),(1134,227056735281214),(1135,9335137996365948010692),(1136,8560329705973257527465),(1137,3514721),(1138,436899745416683537),(1139,62129319690288),(1140,70126220951332925597876358),(1141,3691380774),(1142,62870636653085369849487502),(1143,20804198438),(1144,1771072098453726347272),(1145,26296165934661617118814216),(1146,9445872508951536042172),(1147,1153060608666992819),(1148,262470492037476332793191841836),(1149,7932928714643804070023),(1150,1139511872942481555),(1151,103366442524819),(1152,89168609670513698986409990),(1153,1153060607526084765),(1156,3416373),(1157,9445872508950931939516),(1158,360326454774513672),(1159,8781695141206178586793),(1160,1477236207812550661),(1161,1153058409375244457),(1162,2629753),(1163,77380587593335931865440464),(1165,1819630178902294588),(1166,1585335794821365837),(1167,4026982438),(1168,2629929),(1170,21475229727),(1171,3449161),(1172,436899746759081992),(1173,436899746759098376),(1174,1477219162093846533),(1175,2150190453584585897409895756611588),(1176,636377653311096785366513262761),(1177,1139514621721690274),(1178,3023145),(1179,136899399000088),(1180,10920936392636995239961),(1181,828762948898160788),(1182,1139531116677685405),(1183,72845455256526777146785932),(1184,21475287088),(1185,1139534964633067667),(1186,1139514621251829917),(1187,138552827412577),(1188,193522435891277),(1189,1085494519158989007),(1190,70126220762169095992148113),(1191,1040432130579177619),(1192,75262384554053699334561942),(1193,23689936956),(1194,193521630584924),(1196,100615985537171),(1197,216195324518277142),(1199,4169401048307872350216),(1202,66499000599473590939918484),(1203,3514697),(1205,175925887311889),(1206,9187564042126802657476),(1207,1787965337157812228),(1208,453138044166158352911577563281),(1209,1017933926738911410),(1210,508967237542461481),(1211,59848063818106017361830023),(1212,8892402629997260054577),(1213,846777897163571333),(1214,846777897297813668),(1215,1153058409375260853),(1217,1661854653530554376),(1218,66526963794000),(1219,1121496924677243028),(1220,1788009870600118281),(1221,851279847053607069),(1223,828761849185280148),(1225,180871340654600),(1226,1121499673590669476),(1227,508963389251747888),(1228,92368640614409),(1229,4169401048307872243732),(1230,436899743067701265),(1231,3579082725447514095624),(1232,1121500773102297238),(1233,9335097462319832473764),(1234,2287643984011888607240),(1235,1261038134985170951),(1236,175930249445405),(1237,279249566853939220),(1238,163279154610184),(1239,126457663250575),(1240,117661570228358),(1241,51083240913905368058355783),(1242,216195324652494868),(1243,62870046294216368882516103),(1244,1333091880732508185),(1246,121509860581509),(1247,9335137992517052784785),(1248,1477242804882251784),(1249,72845455265533977341075592),(1250,60480052248614),(1251,12819210398),(1252,1121523316177813670),(1253,963857191877664901),(1254,9150553435095270719608),(1255,6490633536406168386434417777876998),(1256,1459221260285812740),(1257,131957435981998),(1258,138003474841748),(1259,508966136084504593),(1260,1071983720074371111),(1261,70126146921143557438939268),(1262,14648192030184112226374),(1263,196825936879654),(1265,5131994375935777747448446611333268),(1266,9445872513900143747260),(1267,4888652519338559649412119413268620),(1268,1022420481855627428),(1269,1477242804748099601),(1270,1022418282630906004),(1271,1085494519158849702),(1272,810733705035423879),(1273,7010550965916021211281),(1274,1135011021691650204),(1277,828762948898250902),(1278,4169428079251954999304),(1279,950363987329343654),(1280,1657386792527913008),(1281,828762948696850495),(1282,6789226074074929946774),(1283,66497856797758229383905413),(1284,196819494297638),(1287,508963388580372497),(1289,1130533264211607716),(1290,5192923327529778987905855465693365),(1291,140754468380829),(1292,8892371100950639263949),(1293,1477242806694608904),(1294,138553767673942),(1295,3579082725447514112020),(1298,14647012062339038109700),(1300,62129319632937),(1301,1139540462862303411),(1303,1657386790648537136),(1304,175929444237353),(1305,596749970605233053198351302801),(1306,76473265944715673285705885),(1308,968373436358566035),(1309,1945617166800248880),(1310,360325355262885896),(1311,435607954930828453738943761955108021256198),(1312,1396149973036507155),(1313,3088681),(1315,68916889231285583149793437),(1316,1837528577592639554),(1317,125358687854678),(1318,138554572144741),(1319,175924880678941),(1320,196820165517382),(1321,8120664112),(1325,1116978477884440637),(1326,9150553421901131186296),(1327,136354743689336),(1328,25635987503),(1330,74960337607122626161082516),(1331,120960708673605),(1332,1333088032240345093),(1334,9298127387684947132540),(1335,1396146124343336982),(1337,196819493773319),(1338,24025817167),(1340,1441321209106374676),(1342,168797668150216573936684183442075429158916),(1343,77380587498732848476881044),(1344,120960709066900),(1345,21476384830),(1347,21475860539),(1348,19949194611138482535448580),(1349,108312969494662),(1351,118211594469399),(1355,9297974246605583335548),(1356,544961945942654984),(1357,1771072098453726330888),(1358,3088713),(1360,227053312335894),(1361,990910128676315293),(1362,1463706163987136516),(1363,170427993546777),(1364,7932955736241568268447),(1366,8892371093253319286929),(1367,262474118076966323544475885574),(1368,855784546460033047),(1369,1819512527466668073),(1372,981902380337037398),(1373,29059162171),(1374,279249567927812104),(1376,1044962122512277637),(1377,29058646076),(1379,1116971880478351369),(1381,71939646596753318401589398),(1382,176481749901320),(1383,130307430326404),(1384,180333127974920),(1385,1477234008789229576),(1386,8412706209390170570900),(1387,20804198422),(1388,1824016129711505474),(1389,1783483733065171010),(1392,66498484090639526938181777),(1395,812187196989031197201966596121),(1397,8053768216),(1398,3726481016211514793992),(1399,7674638256168252850309),(1400,77380587593330983257620649),(1402,515044718053547161499015979150),(1404,9445872513900143747292),(1405,1914160141344555088),(1406,1062977070777999524),(1408,4169459609949858037808),(1409,72846230123373860933148820),(1411,120960977502356),(1412,14906410425567597281333),(1413,8892375604550803300525),(1414,1153058409979633848),(1415,1085497268072390820),(1416,1139547611097505976),(1417,1121526065091354820),(1421,1121527164602982497),(1422,1153058409308528824),(1424,227054990180374),(1425,463918595743858696),(1427,1540278906014588953),(1428,887308094182588581),(1429,1126026915805282482),(1430,139100570427549),(1431,10330568524685056909337),(1432,16710893635),(1435,21475328055),(1439,125359358943328),(1441,7637807826662960914582),(1442,8449455562006065258644),(1443,42540427909027167551653806981944344721),(1444,10920936384940078211079),(1445,1121496924677243037),(1446,9335137994716412084412),(1449,1031445275040972933),(1450,1139548160517439645),(1452,1139547611097530552),(1453,391851652166107156),(1455,34088887443478),(1457,25636487223),(1458,210014305050679),(1459,1040449725516734599),(1460,9335137996365948010660),(1462,77380587629366377950445736),(1463,153933305790481),(1464,968389382498336903),(1465,136354744500320),(1467,1153058409375260841),(1470,170430141227033),(1471,202317723713553),(1472,1135039063399170237),(1473,2695489),(1474,1657386792661942313),(1475,162730472669201),(1477,887310293809905828),(1478,72845344589573134576918664),(1480,8120680508),(1481,8120664119),(1482,12684566583),(1483,12684566590),(1484,8523224525002509721750),(1485,1139547611097522360),(1486,8120721449),(1487,1333091880732368901),(1488,846777347407683732),(1493,1139547611097137321),(1494,508960090381402120),(1495,7382482992),(1497,9335137996365679403184),(1500,1540278906014343187),(1501,1540287703248216083),(1502,1139547611097129129),(1503,1396149423549374502),(1504,1612345295138857007),(1508,188023401275414),(1509,1950085029682266137),(1511,14362591329),(1513,32039744295566358048260140),(1514,1261055727171264537),(1515,124809335308436),(1517,16710811672),(1518,136905304703000),(1519,252559716987521837668862312452),(1520,391847256133017625),(1521,8412679160296561352741),(1522,25703202876),(1525,14906410421715883859997),(1527,9445872508393927114780),(1530,14610298741270619193410),(1531,990907379897245829),(1532,828762947890700311),(1534,117661570228361),(1535,10920927384338698674184),(1536,1071984270166999175),(1537,21475319837),(1539,1477237308465479748),(1540,9961593115210722435078),(1541,1261037034668236817),(1542,1333091880732491801),(1543,262463237744567271133242507268),(1544,1333121018059104264),(1545,11990775497364351410180),(1547,66528037232681),(1550,66527366144041),(1552,9335183037310225391812),(1553,1585447395251560456),(1556,1842030525804879918),(1557,1085497268072390852),(1560,309517049676330112222436499502),(1564,1819512527802261548),(1565,1657386792192180265),(1566,1035947774888738918),(1567,14094443003379419758654),(1568,828762948898046100),(1569,1139532215585407016),(1570,108209708004933900502892567),(1571,59243416400319521383055493),(1572,1819512527668027438),(1573,756690507694317608),(1575,9335137994714465509540),(1576,1040457421158785193),(1580,860288145685758111),(1582,77380587552798587014054061),(1583,1040455772629491847),(1584,1040432131384615062),(1585,55617081744409742328144007),(1586,8264965591174996852832),(1589,6789226074075533926550),(1591,9335137992517053178016),(1593,9187518997881305768086),(1594,6641530511650326749316),(1596,9150409306713055330424),(1597,75264155684703894810968198),(1598,8855482117502895767718),(1599,574468863360720706075104714918),(1600,36997716954740925359774937684648262051865944965124),(1601,391843406231576584),(1603,8892375605650314879142),(1604,9150598490336890331256),(1605,589329584920166268654061821960),(1606,9335178533710396661980),(1607,9335137994716478775460),(1608,77380587593326032837787810),(1612,6936804533563708219540),(1613,6789217066326523355284),(1617,193520556679197),(1618,616564265785070718620582330505),(1619,574474000446768720772995268740),(1620,508940844431228945),(1622,21475221545),(1624,596757225156504618829234905250),(1626,1261021641035644935),(1627,75264155630643656852258966),(1628,196820165517399),(1629,75264155684703895750516887),(1630,60150848751903525773131908),(1632,508939744919584785),(1633,6752310067929776644246),(1636,9335183032362221281449),(1640,515044718533180521813973803150),(1641,123159664853113),(1642,508963388580306952),(1644,4888635188480499354405059534512278),(1645,1261055726500126740),(1646,1139536611148849264),(1647,1477234008655208465),(1648,1914091971422199856),(1649,1121523316176773159),(1650,6862963503626974257287),(1651,1771072098453726330897),(1652,626473226597592430477972045996),(1653,855771350710730775),(1656,9445818463007429484711),(1657,810742502202318983),(1659,55314702657001752064344206),(1661,66528037273641),(1662,433311053604868139712348897324),(1663,14906410425567597223965),(1664,6490650879657268016648745268994077),(1665,8523220018653901873302),(1669,125356540370998),(1671,1333091880732508167),(1673,1819630178432057388),(1674,9335137994716478873769),(1675,153933305774097),(1679,56628875812905),(1680,463918594066292761),(1681,11843201538727361036295),(1682,1842034377115516977),(1683,76471347307691621823561876),(1684,58492522465415955934092620724577951773),(1685,9224362949183414952095),(1687,55314924062969931588952214),(1688,136354743648309),(1689,125359358738485),(1691,125354527105048),(1692,125355600289832),(1693,1819630178432155692),(1695,136905304703072),(1697,136904499298400),(1703,180333263233032),(1705,66522131365896),(1706,66523205148692),(1708,1026900988382969909),(1712,8117414157133615865989),(1713,7637807818416556523665),(1714,1139536614974398628),(1717,123157516836918),(1718,626470506108656417142776307872),(1719,12101528030948404568089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209445c82b3175d 0x150c2a3837b05d2 0x142410a85410b1e 0x2d60a885450112) (w 0x19fc174838b02cd 0x22428485410b1e 0x70c0a88545025a 0x2261698215016a)) (q (w 0xbf42c2836b0241 0x3dc0f0816b0756 0x9404485370202 0x15142a182d30a12) (w 0x14da004c00902a2 0x2492012c0f101f6 0x704478408989be 0x3c62e08518816b))) (q (q (w 0xe6207bc5e7110d 0xac44d4411981ea 0x1de09280768243 0x49626184cb0fd9) (w 0x3372096c1150df5 0x223c0dc41518606 0x6662a38ac082cf 0x358a08cc0f90231)) (q (w 0x40430241bb8352 0x8062a1833883f7 0x25c20a8c1511081 0xac467342118342) (w 0x1be158806e846b 0x1c0211bca150c3d 0xe3c306424d8816 0x7e608881f884af)))) (q (q (q (w 0x14da12fc3630559 0x92c4fa4269801a 0xa4619e83088517 0x25b400983db0401) (w 0x2f945b142018a12 0x1794424429f870a 0xb2e46d8692855b 0x7741e28bd70a39)) (q (w 0xba6030882685cf 0xbc61f889d107dd 0x2502179c3850df9 0xd4c5af4303856e) (w 0x26e4356830c862b 0xc7655282f0862f 0x2af219cc9b111d1 0xe2c5c843478562))) (q (q (w 0x139c24f889486d7 0x1da1c3c497110e 0x4243b14399834a 0x1b145f58641083e) (w 0x17b43a186671006 0xae42748d28873f 0x107c34f8d5300ce 0x95c3cc863f0c82)) (q (w 0x1ad4471894109c6 0xd8408881090d8a 0xfa43a1874106ae 0x166a033c5ed1726) (w 0x28945ef87230566 0xae608883011002 0x1bbc1ee85570921 0x7a42c782b90036))))) (q (q (q (q (w 0x28e45df825909d2 0xe1452087bb0492 0x41445588b504c2 0xae641f810d0fb6) (w 0xae4033c39f00cd 0x221c1f481110bc6 0x2e4c1808801116a 0x1b144a086b504ae)) (q (w 0x1ce446c84e70e86 0x44403342b98bda 0x19e180880107d2 0x166c223882d1309) (w 0x1a6c369872907aa 0x7f433e86810d06 0x9245df825909d2 0x138c273874112ce))) (q (q (w 0x178c130873911b2 0xc0440083e90222 0x1ad4362894104ae 0x19c5c985ed0e86) (w 0x1dca1b0c5df0a46 0x30f415b83d912ee 0x1a6c39484070b36 0x6c33e86830e4a)) (q (w 0x13a40f48bdf03fa 0x92449e8bbf04b2 0x207451c85df0572 0x21f43e888350f66) (w 0x1ce446c84e309ce 0x178c086810504c2 0xc0440083e90222 0x2904362894104ae)))) (q (q (q (w 0x17b43a183850d6a 0x7f61b080671726 0x247212cc4db1545 0x139427083f5088e) (w 0xd860f889c48573 0xae21cfc35916bd 0x7d41d4c8e30b2e 0xa9c1d183050d86)) (q (w 0xea436141f5822a 0x4546914305822a 0x10c022812c8753 0x45446581150292) (w 0x27246a7863a8087 0x8a460681e90382 0x11603a89270d0e 0x1f144aa84b50dc5))) (q (q (w 0x1c32096c6bf0e12 0x1cb21d5c3650972 0x2c6c2c78b85008a 0x24fa1e1c2b308a2) (w 0x7445a443d58126 0x20f400287b083a3 0xa04296400584de 0x332430e426f84fa)) (q (w 0x190c5e480028503 0x13410d4003822e 0x86e0888cb4822f 0x236c0a182910d25) (w 0x10ec4d742919482 0xd462fc835087b3 0xd821f3c629122d 0x17844424361870a)))))) (q (q (q (q (q (w 0xffe2f4800487d3 0x2b6a205c0f5152d 0x1d044b388e31846 0x150c58544238bda) (w 0x28941ce44478a12 0x35543a180e50cce 0x108e03a84230bda 0x126e4f4876b05fd)) (q (w 0x116e22d878d0199 0x1e4a253c4c712c9 0x254c4aa44a98942 0x137e32a86e08987) (w 0x3ce07e80f30a6d 0x205a27eca2515b5 0x2f0434844ff892a 0xe3c142859903ee))) (q (q (w 0x4f409a8536850b 0x134025831e8a0f 0x14be030887c8a5b 0x21ea298c06110f1) (w 0x179c002453380c2 0x125427388448a73 0x155e24e88468a83 0x139c2ab456f8a82)) (q (w 0x32b462482228aaf 0x163624a89468447 0x5a2cbc0090a71 0x165c2c642d985b2) (w 0x166e1e188168b1b 0x19342dcccbb18e5 0x1424195820b050e 0x1e3c441859b0a8a)))) (q (q (q (w 0x1254004858d0b6e 0x1634109856f0942 0x16dc31842878ade 0x127444a458d90f2) (w 0x15bc14385970b37 0x177624e88788b2f 0x12542cb84a10b6e 0xa1e2b782870012)) (q (w 0x16e22b7c5e70b35 0xc7c2ec88e1091e 0x1534105832b0632 0x16dc0db88828b2f) (w 0x33a22c6c6310b1a 0x349c17b848104ce 0xa840dc86310b1a 0x12540dc8133093a))) (q (q (w 0x274c47085d10bb2 0x163c14d80cb07ee 0x2ddc195859706f6 0x3262133c54d050e) (w 0x271c12d81e70682 0x12c653813101ae 0x99c017823d0486 0x17645cc820b0372)) (q (w 0x165c14d89d311c2 0x99e195854d050e 0x329c42c803500f9 0x5340a7812b0486) (w 0x99c040894f024e 0x10f447085d91732 0xa6c06589d30a1e 0x1534105832b0372))))) (q (q (q (q (w 0x31c42c407d8b2e 0x53c65e8243006a 0x2044a78127029a 0x26aa01ac20b0372) (w 0x18c42db878f03aa 0x165c1bd8081893a 0x36c2a68b770542 0x79c3a380c30182)) (q (w 0x21644e380d71742 0x4cc08289cb027e 0x202060c5970372 0xb4015898f02f6) (w 0x6341898c59197a 0x4cc06081310322 0xdec5bb81b90542 0x10cc21d8035020a))) (q (q (w 0x165c02b848f1362 0x18c2015c54d0656 0xcac57a88fd093a 0x6bc47e86308103) (w 0x271c0f380810a0a 0x8f404183af0262 0x6e401a802b005e 0x165c5bb820b0656)) (q (w 0x26c421d843307ee 0x234402b854d091e 0x82c03e890f1596 0xae2a682870656) (w 0xd66b085350fa5 0x91a03ec2870559 0x1254422408195b2 0xac2a088468107)))) (q (q (q (w 0x21bc20a402b893a 0x95437040c1856a 0x1a62061c07319be 0x17a443d40c786c6) (w 0x208c10f889081af 0x19452640db97ba 0x22741ff889d01b6 0x36e24e802b050e)) (q (w 0x1d403d848b11e1 0xacc45088870392 0x16dc06b407b8bce 0x1ee002807b024f) (w 0x12095c5e5104d 0x87c1ff413f843e 0x36c0a0807a829b 0x1ee14382e1092a))) (q (q (w 0xa1c03d85e90951 0x1ee01582871a72 0x205c40d80650255 0x17ac10f8aea81b7) (w 0x1ec00280db09ce 0x1ee0158287092a 0x225206dc5e51111 0x125443c80db00ca)) (q (w 0x1ec24e82870056 0x1ee1438d328057 0x25fc5cd85e5061d 0x222403d8005064e) (w 0x15242d48287108e 0xa3a03dc49d0056 0xcc42db414f8b3e 0x2d6414380650942))))))) (q (q (q (q (q (q (w 0x1f442a802b0a92 0xa1c093407d8106 0xcb42a4897f000a 0x20e03e802b161a) (w 0x20c14383ff1141 0xac24a854912fe 0x25fc00285e700fa 0x20e015854900fa)) (q (w 0x1e3c40b821f0a71 0x49e03d8287092a 0x4dc2cb8757194d 0x1fc465b87cb0262) (w 0x82c195802b0a92 0x1ec276849500fa 0x1f4250812680fb 0x49e24a888680fb))) (q (q (w 0xac041862500fa 0x10ba015c07b09ce 0x16d428d407b85ae 0x20e1b2852a80fb) (w 0xae434c838103e9 0xdf40bdc3011002 0x1b0c1d4830511c6 0xe7a0c6c3011002)) (q (w 0xa441d0419186fa 0x634180880103ea 0x1c4435a86670292 0x63608a819102f6) (w 0x6341c08c811871 0x199c0a4801f0f6a 0x20040bd87110d6a 0x63608a81910602)))) (q (q (q (w 0x6be25c83650985 0x1e420e4c1db0935 0x756250849d126e 0x2d8a0fac6390da1) (w 0xb74595425591b2 0x1b429d42678bee 0x192036c12904b6 0xbac30e42878a8a)) (q (w 0x17d4262846d1656 0xab626d87ac8523 0xa7a16ec11509d5 0x34202430f86ca) (w 0xcb606d859a8627 0x209a1c0cc4b104d 0x207c40b8823031a 0x16742e08200831b))) (q (q (w 0xc3e18787ac8403 0x206c43d80751915 0xea615989a8873f 0x9a21ffc2b30e4d) (w 0x1ddc43c42698026 0x222410f881a880b 0x9a600b8268843f 0x75420283c31105)) (q (w 0xc346718b26880b 0x1d7c3ac86b50dee 0x75408a838516c6 0xe14015430d8056) (w 0x1d42a48c8a885f 0x125443c8819085e 0x10be24e802b03aa 0x36e2c7830d01b5))))) (q (q (q (q (w 0x127424a8879085e 0x2e2a186c49d1122 0x31440ed8cb10686 0x72628484470392) (w 0x72424e85fd0659 0x12743fa85490662 0x1274448830d000a 0x15e44058b6c8393)) (q (w 0x2e6c312833100ca 0x1444881c90b36 0x72624e849510f2 0xacc02286bf1281) (w 0x14198881900ca 0x75424e849510f2 0x126a022c1c90056 0x23c436f81c106a6))) (q (q (w 0x19414380750566 0x125443c81151032 0x1402281c90056 0x24c2143c1d5093a) (w 0x83463e430d8a12 0x40407a89e90a6e 0xcb64a68d271266 0xaec4d580df1a4d)) (q (w 0xc5447f43438542 0x7641a188cd0a6e 0xe14654876f065a 0x1402282870a9a) (w 0x125443c81150fea 0x16a401581d5093a 0x18c448940458392 0x16a424e80050a9a)))) (q (q (q (w 0x722143c0450392 0xa1c40c807508ea 0xac24a8879022a 0xbfa18ac49d03aa) (w 0x3fc18a8353016a 0x1d415980830f5e 0x45400282871032 0x75424e849510f2)) (q (w 0x1142cd81c90056 0x1d4479802a816b 0x14ea143c2b303aa 0x14444dc81e901b6) (w 0xa1c0e082fd0bb2 0xacc03a85f106a6 0x206404187af01fe 0x4540e480b50662))) (q (q (w 0xac0ea849510f2 0x1424e80450b36 0xcc440c807508ea 0x21e408a81c9016a) (w 0x754015849d092a 0x11540604045800a 0xaac0e28c0c816b 0x36e27380448183)) (q (w 0xae425a800317e9 0x1be4180880109f6 0x4b435c40038dea 0x1984180880102f6) (w 0x199c38886650d86 0x4b6331872f033e 0xd8c157834f0005 0x7c0c6881f00c6)))))) (q (q (q (q (q (w 0x4b40a2839d0292 0x1384272848908a2 0x16ca001c1150322 0x285a00fc0c1126a) (w 0xd42060cb2d0bde 0x96c23682d5069a 0x1fcc2cf82011316 0x1ddc28484471636)) (q (w 0xac18084950fe2 0x1524022800503aa 0x304002412d81b6 0x1424a8404831b) (w 0x71627f804509ee 0x752096c0db025a 0x9440a741c98786 0x141988bab0496))) (q (q (w 0x326a0a7c045025a 0xcc40a7820181fe 0x2c6a0a7c12d000a 0x11428481db00fa) (w 0x1f62a680051226 0x18c20a7c12d029e 0x23f429b425186e6 0x90c5fe863107ba)) (q (w 0xa4c2d1802f0a7a 0xbe07f8c9b040e 0x3fc121c25105f1 0xcc427b802f0bb2) (w 0x4b42a680051226 0x12017c045029e 0x1764121825181fe 0x13dc01782438062)))) (q (q (q (w 0x144898331008a 0xbe0a7812d0a9a 0x17640df898f051d 0x1534022803104a2) (w 0x1f400283311756 0xc42cf82008063 0x802018c0050662 0x244c01882430536)) (q (w 0x13dc002854d0662 0x4aa018c02f008a 0x1ddc1cf8c8b00ea 0x1458d84950182) (w 0xc4017837b008a 0x1dda095c02b03aa 0xc4022849509ce 0x712096c00503aa))) (q (q (w 0x6844cc89a5022a 0x10f402a81e9032a 0x32c4e98c7d0692 0x4b42848397072a) (w 0xbc1bd812b0536 0xac18081d50062 0x1c1c35c817a80ab 0x10c0018191060a)) (q (w 0x2f8440f8823104e 0x12540608777022a 0x200429180550a8a 0xbc1bd8045000a) (w 0xac18081d50062 0x10e0c1896c8007 0xb6402ac0130625 0x6844cc814a8197))))) (q (q (q (q (w 0x25b402182d101be 0x1424595846d0196 0xac180839703aa 0x1416a80310006) (w 0xbc1a4834b0682 0x32e2f2821e8087 0x2d8c3af86670086 0x142c7859d072a)) (q (w 0xac18081d509ee 0x11401780310006 0xc58d80ca8007 0xc40ea84f7000a) (w 0x140608127008a 0x221a001c04509ce 0x163c4418213061e 0x1ddc40b8b1b0392))) (q (q (w 0x140ea802b01b6 0xbe24a8003008a 0x2eac24a84e71439 0x14198804500fa) (w 0x13a46804031805e 0x1aec383844f09c6 0x24a2021c3011002 0x12dc1db869311b6)) (q (w 0x340415782a706ae 0xc0440089410742 0x138c27486f91482 0x1f61c284510086) (w 0x2b9c0a483bb1449 0x113c37386cb11b6 0x1b0c493866111c6 0x13a4271807d0d7e)))) (q (q (q (w 0x114402186f91482 0x139c43d887f1106 0xe1418088010a46 0x10c27387ac8087) (w 0x1e6408885888087 0xc424a804280fb 0xac0ea80450006 0x11427b8631061a)) (q (w 0x153400289130662 0x33aa001c031005e 0xc1c18587cb06f6 0xdc06b402f954e) (w 0xc0ea814105c2 0x8bc67982168063 0x168c58e80439392 0x2ae42c2860f0872))) (q (q (w 0x131426b8b130c76 0x2c6c015830108fe 0xb8401b849d10f2 0xc40ea81410006) (w 0x10e42d18042808b 0xc170802b0602 0x1c0cc83388087 0x17d459540c18a12)) (q (w 0x160c55c40cb88da 0x94c16f80cb01e2 0x8bc63d800f0b4a 0x317402180c103c6) (w 0xdc0158301163a 0x7540a0800305c2 0x31fa007c5450a12 0x169443687cf0532)))))))) (q (q (q (q (q (q (q (w 0xff423782668087 0x168c4e4825b041a 0x3740ee80430872 0x3c2f783c3102e) (w 0x2c6c2a285090fe2 0x127443c82131106 0xc17080370062 0x3e02281d50282)) (q (w 0x83436e85c5102d 0x99c01783ad0d62 0x272412d81e9069a 0xac21c843d0b46) (w 0x220c2288b1b0fe2 0xdc24e88790426 0x7540a0800305c2 0x14242a289a30c92))) (q (q (w 0x3c31d8479076a 0x72440b402b8062 0x50400182e1006e 0x3294036402f83aa) (w 0xac017803d0252 0x84c441800f1346 0x151424e88791636 0xdc3f880310a12)) (q (w 0x7540a0800305c2 0xedc373400f892a 0x125407b402b92de 0x2f5a017c00f0006) (w 0x139c2cd403181be 0x179c017800f007b 0xd4c14f40038006 0xbe1988004801f)))) (q (q (q (w 0x10e3b2899915a5 0x12022c4711a55 0x25ec002406d8e42 0x1ac07481468183) (w 0x36e2f180048197 0x1e6206ec337165a 0x49e1d083a304de 0x23b4062804f10cd)) (q (w 0x36a094c3d90126 0x13e41f540db9192 0x1f7c06d8a81076a 0x1d044b383c9095a) (w 0xf7400188250bda 0xc0a084f70946 0x52c01380ec8257 0x2fd432b88db07de))) (q (q (w 0x5f456a40ed9772 0x2fdc096c0530782 0x11ac37589bd011e 0x205c1eb83dd1472) (w 0x207c40980ff01da 0x1ce437a87430cce 0x238c09584fb0892 0x259c02181a102d2)) (q (w 0xc41285ed0e82 0x2a02076c0050792 0x6844de808f025a 0x20942f180ec811f) (w 0x26241f740ed8006 0x2a0456d83b51516 0xd4c1c08a651886 0x259c1e4881f1026))))) (q (q (q (q (w 0x3b41ee83d70892 0x1d04471812b09f6 0x50400188250bda 0x206c00481aa81db) (w 0x36c0768b910bc2 0x1f7c1ee85e3000a 0x7fc00188250f82 0x36e2768003104a)) (q (w 0x328c3718621024d 0xcdc125821081db 0x3fc596848f06da 0x205c07687a509b6) (w 0x149c53a800505d2 0x1f7c40f88130bc6 0x1d0c36285eb0792 0x1d0447187390e2e))) (q (q (w 0x138c41387c10bda 0x10c06d881d0282 0xf242f6874112ce 0x30aa021c5df09da) (w 0x1f9206dc5790b82 0x268400240ed91c6 0x49e16b800481ff 0xe8a095c74d0009)) (q (w 0x1cbc3a186c5145e 0x18445a412d8e7e 0x53e0738a78828f 0x120bdc36f0009) (w 0xbdc002417d83a6 0x64617d80048307 0x120cac8c30009 0xc9c002419985f2)))) (q (q (q (w 0x3e607c80048357 0x120dfc2fd0009 0xb8408141c585fe 0x3ee07d80048207) (w 0x1207ac0f50009 0xcbc00241018202 0x74e0ec80048393 0x120eac3230009)) (q (w 0xb4c00241d9864a 0x84e17083768403 0x1210fc2eb0009 0xb54002422f85da) (w 0x94e1b480048487 0x120edc1db0009 0x78400241df83be 0x78e17081e283c3))) (q (q (w 0x120f3c2e103cd 0xbd4002426785de 0xa1e1b9800484df 0x12147c3710009) (w 0x25f400242939226 0xae64ca80048557 0x12168c98b0009 0x25fc00242d3930e)) (q (w 0xb5e499800485ab 0x1216ccc410009 0x27b400242df93f6 0xbae51c800485d3) (w 0x12176c8650009 0x291c00242ef94ca 0xbde53f800485eb 0x1217cc8070009)))))) (q (q (q (q (q (w 0xb8416742fb968a 0xbf63228004859f 0x1217fc93b0009 0x2d2c00240ef81de) (w 0xc1e5d08004860b 0x12185c9030009 0xb84594430d942e 0xc4e4648004861f)) (q (w 0x1218acbf70009 0x2c0c002432398c2 0xc9e2468004864b 0x12196cb2d0009) (w 0x3454002432f8f7a 0xde17080368663 0x1219bcd270009 0x5ac0024237846e))) (q (q (w 0xce6648800482d7 0x121a0c73d0009 0xb842db41fb83f6 0xd261708c748687) (w 0x121a5c8ff0009 0x58c002434d8c56 0x46608c800482c7 0x27c2012c0250009)) (q (w 0x89400242e185c2 0x260048004844b 0x121a7c41b0009 0x1e04002425984b2) (w 0xd8e24d800486a3 0x1203dc07b0009 0x111c00243698816 0x16148800486df)))) (q (q (q (w 0xa4611489d907e1 0xdc609b81310e09 0x27921b9c9931435 0x23aa1bbc54f1842) (w 0x2021c0c1f7054e 0x178c44243958d8a 0xdca1cbc879093a 0x23e4074806b0772)) (q (w 0x236452083330366 0x164427184e90df2 0x16ac6148a4886e7 0x1c1c39583a112aa) (w 0xabc27483730d76 0xe142c88381036e 0x94c0df437388a2 0xba428e42538486))) (q (q (w 0x121c210851e8703 0x87e1df85db043e 0xe8a063c359018d 0x2d92050c0bd0142) (w 0x34dc3ce40bd902a 0xe7e2f288bc86b3 0x221a1ddc1a309a5 0x4fa1e0c8950926)) (q (w 0x174c17a43c38012 0xa1c12884db02a6 0xd74156888687bb 0x128444242ad86be) (w 0x101615b81b687d7 0xe846568a4f034d 0x102e16b82aa834f 0x2a6220dc3c50629))))) (q (q (q (q (w 0xe643b682b100e6 0xd2c0e081e10e0a 0x10861f580f9038a 0xd141bd89f304b5) (w 0x1c1423782fd0742 0x25ac3b681a500ee 0x47c2f687430d8a 0x3e43f8826d03c2)) (q (w 0x1f2c210835307d6 0xbf652983ea80ef 0x1c141cc876d0562 0x185420b43458f96) (w 0xd141e2816b062a 0xba41a88191024e 0xfac210835300ee 0x162a03bc7cb01f2))) (q (q (w 0xc5419282750c2a 0x87c1a883c502d6 0x87e0ed82e90322 0x221c1508c6305ad) (w 0x87c38285df05fa 0x76c17d80ef06a6 0xfac3f88077102e 0x13b443c407781f2)) (q (w 0x165203bc077093e 0x133429840ef854a 0x9d62ef8894843f 0xb7617182dd1089) (w 0x156237846d00a9 0x16213ac53104e9 0x77c290405780ae 0x160c2de40598afa)))) (q (q (q (w 0x5bc01182e485c7 0x7fa011c66f1212 0x77c0df41ff8926 0x6ce0d982c885f7) (w 0x196a164c4d915c1 0x109a17ec5ed153a 0x11ac27687c10086 0x59440b84970f0a)) (q (w 0x37218ac1ff1032 0x177c41384970bd6 0x37618a8165102e 0x19c02184271021) (w 0x10e40f84ed0f82 0x1e92002c0050ff5 0x205c23580dd0086 0x10e0ff881902ca))) (q (q (w 0x205c02184970f09 0x1254412404382ca 0x2f9446a40dd8086 0x10c24e882482cb) (w 0x206406e82328087 0x77c15c40438086 0x6ac16f82d704b6 0x7fe3128b6c81bb)) (q (w 0x2e42119c4450b55 0x1c2c4aa417982f2 0x37c0df43158b56 0xd16268890a864b) (w 0x127c3c780610f39 0x18c3504351893a 0x5241d0894114c2 0x199435d875f11a6))))))) (q (q (q (q (q (q (w 0x200435986f90d6a 0xc241c281150602 0x22c43dc83850733 0x105e1868061022a) (w 0x105c210c3e910f5 0x1ee21a8c351093a 0x1de40d483dd0732 0xe1427a8ca90fb2)) (q (w 0x1e7445888b9022a 0x189c24f842100c2 0x62c1a8c3510c52 0xbca0c5c3510bc6) (w 0x190411142f3822a 0x1e443943518622 0xacc062804300fe 0x3f404740c58542))) (q (q (w 0x5760ae8318811f 0xe6637386f113b9 0x330a1eec7991a75 0x10a20bc13d041e) (w 0x10ee1a9842f864e 0x18d2039c073068d 0x18621a3c1090222 0x153c312851b0ba2)) (q (w 0x28a4441443d8af2 0x472223c00310fa 0x35c09f444f8092 0x1e3c24e88790a9e) (w 0xc3a236c5eb07d6 0xc21e837704e2 0x11b41a980d70c4a 0x1a4352430f843a)))) (q (q (q (w 0x2d241a8406981d2 0xdde36286670d1a 0x62426d82cf01ad 0xb3e2f583eb043a) (w 0xfac3c780750d49 0xb3e167830f0bd6 0xc3e2bc8afd03fd 0x87416781c117c6)) (q (w 0xc3c09f42cf88da 0x21e42f583eb0f1e 0x11b4167821d093a 0x1d44d68938861f) (w 0x136c4e787ac887b 0x18dc33286c1134e 0x70449c843d0d16 0xb540ff8845061e))) (q (q (w 0x87423682cf027e 0xc43e885710fe 0x17ac1f5878f0c4a 0x13f20ffc49d10f2) (w 0x52c0a28ca300d6 0xa4a167c66511c6 0x7fc02185550c4a 0xe401d89d485ab)) (q (w 0x23d430d827103ce 0x18940018353055a 0xb540ff80430aaa 0x9c606b82d483cf) (w 0x9c457c815115e1 0x7fc021862502a3 0x242435e8b3684e3 0x9c426d818905ca))))) (q (q (q (q (w 0x21140e082d503ce 0xfac0ff8043177a 0x11fc62741e78bd6 0x7fc02181e701ae) (w 0x10c2aa86250526 0x10c312815103fe 0xb6c1a0415183fe 0x199c3468a310296)) (q (w 0x1d44ba8a3b0d8a 0x1cd20f3c2b308a2 0x1f2a0ffcb85072a 0x21f42c884ed03ce) (w 0x54444180430006 0x79e2f583eb0f1e 0x10c15984511601 0x21f40a888830b22))) (q (q (w 0x249c2e242718006 0x2e140ff872d081e 0x215c43f827109f2 0x17ac1f5878f0086) (w 0x21f40a888830b22 0x79e0f381ab0006 0x52c2928ce10cc5 0xacc03a899b136a)) (q (w 0x79e0f385dc83ff 0x21140218151088d 0x1c544aa41e783ce 0x220c2c8849d10f2) (w 0x12b4001887d02a2 0x15b4541861e84e3 0x1d6c362872f0b56 0x21e422886230ebe)))) (q (q (q (w 0x220c2c8849d04e2 0xdec001887d02a2 0x80c118840a8527 0xbc5bb82010632) (w 0x21142c8800e8463 0x21f43f882930462 0x79c0a888830006 0xab63aa8622801f)) (q (w 0x1644138861f0ada 0x21f424e887908a2 0x3c0a888830006 0xa4c1188845070a) (w 0xdc2007c1e70fe2 0x21143e580ff0256 0x8c61bd83850716 0x3fc29b81310e35))) (q (q (w 0x31645e7427185f2 0x4ac183817d04e2 0xfac3f888450572 0x2f4441412b8bd6) (w 0x4ac118800310fa 0x5440f3862710f2 0x26cc3b640bd801e 0x1b1438c830314a2)) (q (w 0x9416787ac8527 0x1db40f483c912ee 0x1c64181852914a2 0x1d7c3ac875d0d8a) (w 0x37c2c8885710fe 0x8c42c886231106 0x21f42f583eb0f1e 0xa4a012c8830006)))))) (q (q (q (q (q (w 0x1fac3af8759040a 0x6640e9812711aa 0xb740128337038a 0x4ac18080bd020a) (w 0xc43e87f10462 0x220c2f583eb0f1e 0x21e40f3802f02a2 0x592012c00f0c4e)) (q (w 0xdc45e740bd870a 0x21f405e884505be 0xd4c43c802f0006 0x59614f88448257) (w 0xc43e859105a6 0x4ae0e9812a8463 0x57462c804b0e35 0xbc101827105be))) (q (q (w 0x2f443e404b845e 0x220c01283530006 0xb40ae40bd82a2 0x2f442282030096) (w 0xb5c0958231045e 0x189c0128353051e 0xfac3f8802f001e 0x79c0a888830bd6)) (q (w 0x1c446518080804b 0x12e33286670d86 0x39c4a88105028a 0x9142a980d6817b) (w 0x174025814a8257 0x1db405e82c10256 0x1fc442b887f1982 0x39c1a984ed0f96)))) (q (q (q (w 0xcac2f583eb0f1e 0x215c43f80bd04da 0x17ac1f5878f0fe2 0x16440b284ed0f96) (w 0xd4c001887d1106 0x215c43f83728097 0x544441800310fa 0x17ac1f5878f004a)) (q (w 0x1db40388a3c817b 0x3f4243818f076a 0x4141b8845109b6 0x80c1c98c6b13fe) (w 0x251405e88450656 0x13b43e5804b0f5a 0x17ac1f5878f0fe2 0x940f381511106))) (q (q (w 0xa02025c025072e 0x2bec29040bd8b0a 0x5141e281dd0cc6 0x1fc44a8810506e2) (w 0x154c2f583eb0f1e 0x62426d82e68257 0x2544095837101be 0xdcc42284510fe2)) (q (w 0x2f3c012887f10ae 0x220c001887d0b22 0x17ac1f5878f02a2 0x2f2095c1e70aa6) (w 0x4ac2c281d715fa 0x35c0f3804b0aa6 0x960128397004a 0x25aa025c455116d))))) (q (q (q (q (w 0x1f2c0d4876d122a 0x133447a835306d6 0x2e5c47a40bd8c52 0x133442283851496) (w 0x35b44ea40d78c52 0x1e3c2fa8d5501be 0x1fe424f8af90086 0x18a40128885099a)) (q (w 0x1fe405e80428257 0x2f60958025110a 0x358a095c3eb1496 0x9140214151834a) (w 0x6262ec819882cb 0x10a0c1c1c10305 0xad44fe418f83b6 0x696448888b0ede))) (q (q (w 0x172a0edc4ed0fb1 0x90402141e78afa 0xdfc1548698845f 0x32b461483a1074a) (w 0xb5c101815c8463 0x80417680c1005a 0x1e72016c1d303aa 0xf5c134415d8bbe)) (q (w 0x91662c81948483 0x1eb2136c1d905b1 0x141c191428180c2 0x12241e18043005a) (w 0x6541bd88dc8527 0x16a43df802d0a0e 0xdec2838194853f 0xacc1a983a30182)))) (q (q (q (w 0x1f4414f804319f6 0x1d0c39c86c50526 0x16a43df82010bda 0x65424a87d8832b) (w 0x17b45e58742832b 0x78419242938566 0xc840828507028a 0xe8c1bd829303d2)) (q (w 0xd4c3a186c50cce 0xacc09f8cfb0bda 0x7540d580430fb2 0x122424987cd032a) (w 0x6562d487db0402 0x1f6424e84e70f99 0x1f6c0ca87cb00c2 0x1f2c24c87cc832b))) (q (q (w 0x2c440218065027e 0x28d2149c1ab177a 0x110415085c90b42 0x17040f285c5181a) (w 0x70426d8259076a 0x1efc14384c905de 0x1a342bc80df0086 0x17b43a089670e86)) (q (w 0x1f640a080610f96 0xe74539811c83cb 0x7943d0880301c2 0x1d0c39c86670e2e) (w 0xf0c0b185ed0fa2 0x37c24987cd027e 0x1f2c3e382010602 0xa4c3ec804300c2))))))))) (q (q (q (q (q (q (q (q (w 0xa4c3ec80431aaa 0x7963ed81950fae 0x5f4285894304b5 0xc8c16b82ab064e) (w 0x1f2409a847305be 0x7940ea88fb005a 0xa4c3ec80610f96 0x1f6c3df81950fae)) (q (w 0xcc411c402d8402 0x7963148344832b 0x1872149c0611089 0x154446f429f9426) (w 0x184424e88088553 0xad61d684930e0a 0x8e416ac4951011 0x1cda16dc705075a))) (q (q (w 0xb9e15a82dd89ce 0xb9c38242db85b6 0x138c0d342e7892a 0x308c1a982870032) (w 0x1b144b388e3037e 0x1d0c3a083cb01be 0x1d42f684631aaa 0x323c3f387250086)) (q (w 0x177c2f1880d066a 0x1cdc16d82e710e6 0x2a2c1d681bd056a 0xecc3748537076a) (w 0x53439b41bd874e 0x1bb43f384890926 0x1c120a6c1bd02ce 0x5340de816700ca)))) (q (q (q (w 0x8e2032c6ef0086 0xb5437781bd02ce 0x139c0c58736829b 0x11dc4048bbd0e1e) (w 0x14dc032814d0e0a 0x19637781bd02ce 0x1284382806110e5 0xb720a6c6ef092e)) (q (w 0x1843f68167893a 0x1941fc83fd0806 0xebc24842398dde 0x65402142b58762) (w 0x125443983b31aaa 0x1bbc29b814d0e62 0x5220cac2390e0a 0x199c15a8105077a))) (q (q (w 0x17b44c287430892 0x125443983a70dd2 0x1cc407084930e6e 0x1c1412c8019029a) (w 0x37c24384ad0472 0x1941d886ef032a 0xddc3a14019837a 0x35542f6872501c6)) (q (w 0x147c0218c2b0382 0x1ba429b82a90af2 0x35640de83a70766 0x8e4382849510e6) (w 0x1bbc0a687310032 0xde0a080368033 0xdc2022c5f90089 0xfdc50c40658276))))) (q (q (q (q (w 0x6560dc834c829b 0x116a01ac1a10069 0x3ac01140ad815a 0x7e2b8801e8047) (w 0x10a061c2b10185 0xb0402140eb8aaa 0x6f616180428373 0x10a0bec17d0085)) (q (w 0x154402142398aa6 0xad62a380428553 0x10a160c54b0085 0xb1c02142c38656) (w 0xaf615e8042858f 0x10a15dc2bb0085 0x1e4021407f80fe 0x74e0e9804280f3))) (q (q (w 0x10a0eac1d50085 0x81402142038406 0x81e1038042840b 0x10a106c20d0085) (w 0x75c021420b8416 0x7760ee804283af 0x10a104c2090085 0xbc02141c98392)) (q (w 0x8f611e8042805f 0x10a11dc23b0085 0x87410b4043847e 0x86610e8218842f) (w 0x21a0f1c21d03c5 0x8742ae4087843a 0xb5610e855a847f 0x62042c21d0109)))) (q (q (q (w 0x63c28e421d8bbe 0x87424a887285b7 0xb7615482da843b 0x21ca10ec21d0e09) (w 0x177c0b3c21d02ce 0x298408d40198032 0x87623787fe8237 0xb9e0de81d70085)) (q (w 0x1722176c9011889 0xa6c0ce42ef8552 0x17242d380d9053a 0x25416381030692) (w 0x336c68b87d90ef2 0xd7c17286a90cca 0x37c22f879d07ee 0x270206cc39b117a))) (q (q (w 0x10520cec779158e 0x1b84290868d0382 0x1de42d4819d05aa 0x3c40188a9a8537) (w 0xfdc45c82d50566 0xc603a83bf07f6 0xfc4259842b0731 0x1c5c36e836502ea)) (q (w 0x197433188bd0cde 0x9bc0a581e50cbe 0x22c427b840701be 0x16a403a83cd10e2) (w 0x12cc214839884df 0x19bc36e817507e2 0xf340a5865f0cc6 0x4140f48d2e82eb)))))) (q (q (q (q (q (w 0x2f540a482270fb2 0xbc437086670d1a 0x39407086430d9e 0x22f401f836502ea) (w 0x121c1cd846f0762 0xc42d4826f13aa 0x101c0e081e30402 0x2024458850d09ee)) (q (w 0x214c03a83cd10e2 0x22a424f879d1a42 0x132c1df8493110a 0xd940ba4031893a) (w 0xe6c2d480df117a 0x147c50982d517ae 0x25c3dc80310a42 0x244212808b012a))) (q (q (w 0x22c428684f7080e 0x124c44288a910e2 0x1e7403a84cb077e 0x118405b849d093e) (w 0x7cc014831c8063 0x1a1c5dd89b90456 0x35bc03a83cd0dee 0x22e450088a88053)) (q (w 0xa649380288123 0xacc014872d0121 0xc42b6857b1172 0x127c3ce88710a1a) (w 0x127424988851152 0xa6c2b6804a8063 0x1de444288a9079a 0x23c408780a48123)))) (q (q (q (w 0x6fc0b381c1007e 0x94404d8651043a 0xd7c3dc86970402 0x79445e812104be) (w 0xe8c1a9833d0512 0x10b415888b112d6 0x109404580b9017e 0x24445c845f0af6)) (q (w 0xa435f86530e5a 0x214c01887790562 0x21c428680751a42 0x2214454849f0f3a) (w 0x127426583bf0926 0x77406c818e8063 0x14842e88bd70382 0x15ec154842501e2))) (q (q (w 0x127c1fd83f708be 0x132c1df8493110a 0x16ea048c031093a 0x44c15782a7067e) (w 0x5140b783a50742 0x19cc35e87b91776 0x242404a86f50cca 0xb943bc86a30d52)) (q (w 0x1e7443888b11086 0x180204dc08b079a 0x2963bc819d1706 0x26c07387b9012a) (w 0x1e740e0818f06be 0x234c176409b879a 0x1c5c3308bbb028a 0xf3435d86bf0dea))))) (q (q (q (q (w 0x214c0ea831a816f 0x2d6c2ec8105022a 0xfc05b83a106f6 0xf3443880f502ce) (w 0x1ee42f3836501be 0xcc4218779012a 0x26c28f8bd701be 0x22a41e6849f0f3a)) (q (w 0x24445c8031110a 0x22f426583bf0926 0x2843ec4033893a 0x41408786c50caa) (w 0x67415b890d0dc2 0x140c6448779158e 0x19bc0b8409b8882 0x65c0aa814b0cbe))) (q (q (w 0x6a43dc8c5901ca 0x33543bc8095012e 0x414085877511b6 0xfd4373808b1012) (w 0x21c445884f309de 0x1e7427a87d9080e 0x246c123843a8117 0x12f40458b210d76)) (q (w 0x214c37186950dfe 0x17f417984f309de 0x13dc20384250066 0x26c01888711162) (w 0x22a41e680911172 0x124c442849f0f3a 0xfec24e84cb077e 0xa9c5438bd28067)))) (q (q (q (w 0x1d4c36289a9055e 0x22f43dc88711162 0xde421788528117 0x22f419d837d0bce) (w 0x16ac36d8020812f 0x1a5c12784450d9a 0xabc153809711f2 0x22c428689a90742)) (q (w 0x22f43dc836510e2 0x26e2c98232812f 0x236c0a580e505e1 0x2eec04d86e70d8e) (w 0x1bd449386610e5e 0x25c35d86bf0d82 0xf3443888b10a1a 0x22c30184b30f72))) (q (q (w 0x22e45e87b906ca 0x6fc1a984a50c05 0x63c12884870bb6 0x41410840978bce) (w 0x2f240ce87d910a6 0x1bd449384f1164e 0x202404b87490e9e 0x22141e6849f0f3a)) (q (w 0xbc204bc49d0926 0x1b1c46d814b125a 0x1cbc5dd809b0dce 0x1d4433386f5124e) (w 0xf343a987490e9e 0x1b3c22280208143 0x18c46d86430dce 0x9440c240b780d6))))))) (q (q (q (q (q (q (w 0x2e630185e706a6 0x2dc1f88445097e 0x22c427b819d035a 0x2e205bc16910e2) (w 0x26c3bc84bf035a 0x21c445884f70096 0x2eec05b404b82d2 0x1cac39686f5124e)) (q (w 0x22c04b80a10096 0x1e7443888b10a1a 0x124c44283cd093e 0x1f842c3849d117a) (w 0x101c019856d0b06 0x24445c80311152 0xc626583bf093a 0xb6a019c2090631))) (q (q (w 0xfdc15a80f105c6 0x127401883fb0a12 0xdc2de404b877e 0x20c3dc40378f3a) (w 0x35940e288bd04a2 0x23c436f81c106a6 0x2442987dd022a 0x12c03a82b3006e)) (q (w 0x127c3ce8493110a 0xc40a688b90a12 0x1e7a018c49d07f6 0x774324403780c2) (w 0x59a025c2b50a12 0x66c0ac815b19ca 0x112c2bb408b832e 0x2462c88a010b62)))) (q (q (q (w 0x164438b87d511b9 0x26e0c782fe812f 0x1284449848904e9 0x5f463282448143) (w 0xb5a05bc7f503a6 0x2dc63282b905be 0x3ac5ac40b98fea 0x2e408082d281b3)) (q (w 0x2de27a87cd016e 0x2e604b86bb048d 0x414089810b0c82 0x216c07e87af0652) (w 0x22440508791111a 0xc44583cd01b2 0x2f5a07ec01b016e 0xf142f985210c1e))) (q (q (w 0x22240ee82390c92 0x3f605b80fd0bd2 0x136c0d08a0506d9 0xca43fe80b882ab) (w 0x2dfc3b781550f5e 0x319404b865d0e56 0x216c2c884f50f9a 0x2843c8888d0fea)) (q (w 0x1e41104155879a 0x59c0dc809302df 0x5c60d089590422 0x2e406881130b11) (w 0x5c43d781030652 0x31943b780970cba 0x13d406f87cd1086 0xf3405b80fd02aa))))) (q (q (q (q (w 0x1fd442d80d91122 0x17ac0508791111a 0x8f204bc0031116 0x188a05bc3190266) (w 0x25a05cc3890b32 0x10cc23e40978586 0x96c0be816481b3 0x2a0207ec205009a)) (q (w 0x1242081c5c109b2 0x81c643415581b2 0xec0f141718582 0xaa40c785208077) (w 0x3f607e823c82eb 0x5c009800d0031 0x75c2be8b0e801b 0x16140eb851a8027))) (q (q (w 0x5f60be82aa802f 0x61610480790475 0xd3a0cec6411611 0x4f60ea8209027a) (w 0x5f60ea828f02f9 0xfd20d6c0a110f1 0x30a41fa41d79a4a 0x2004520819c83bb)) (q (w 0x72403b419d8602 0x78e055800c8393 0x5400580110031 0x9e420c84668017) (w 0x4604980cf086e 0x2e0200ac1ad0f21 0x7cc68741e5883a 0x87614b8218840f)))) (q (q (q (w 0x3ee07d8a07037d 0x25ca0bdc17b05f5 0x19dc45742218486 0x8ce53483470286) (w 0x2dc2028c0510439 0x1c42b341398272 0x1e403f8536843b 0x9165e087988477)) (q (w 0x5ba127c4c50019 0x23c0068019012a 0x63c1548042811f 0x23e0d0808e812b) (w 0x29b212fc8c7147d 0xda416c819103a6 0x9be09e81d50402 0x684094c129084d))) (q (q (w 0x17045404275871a 0xa0c4978aae84f3 0xe8c5cf833d04c6 0xacc51889b9181a) (w 0x78c06642639aaa 0x7320f1c1a1171a 0x32141c56316c6 0xb1c5c681e308ba)) (q (w 0xa3e2288c3a8513 0x117405583d519ed 0xa5e00581a10276 0x138c224823107e9) (w 0x1b143558a788463 0xa260d082888537 0x345c0a5877900ba 0xaae38f8a74853b)))))) (q (q (q (q (q (w 0x187451a85d1002d 0x2c4a2889f0af2 0x2b1c5478a3c802f 0xbbc22e85610573) (w 0x1f6449e87ed0b42 0x15e400b82bd09da 0x103c2f4889f0552 0x138c34e824d080e)) (q (w 0x22c40b485fd09d2 0x125c3ce846b10e2 0x13a434e4017895a 0x2ab41eb82b8849b) (w 0x76c15cc93d0fda 0x934203840f0892 0x5a42fe801709c6 0x1e7423588711162))) (q (q (w 0xa5c0474017892e 0x1f62047c959058e 0x13b4150877904ea 0x22a42c881b7080a) (w 0x1b1412341b78016 0x130415586d504eb 0x249c41642d58d3a 0x16ac213872d0792)) (q (w 0xe2c3ec82d50826 0xdcc2c88853036e 0x21c445881691152 0x2d1a0dbc45108d6) (w 0x2d7c025877906a6 0x12440828a5d1952 0x2d9c13480f307ae 0x13b420387d9127a)))) (q (q (q (w 0x17f42568385049a 0x11ac43888b102d2 0x125c3ce84f70c66 0x109a126c0171172) (w 0x13b43ec893d0482 0x5a4274869d080e 0x6dc23588711162 0x17f424b879d1172)) (q (w 0x17f40db824d10a6 0x5c45c84970f3a 0x1b0a00bc49509c6 0x33da120cb37059e) (w 0x2c16381bd0362 0x34c42bc82ee837b 0x109c1f188670872 0x93627687d910a6))) (q (q (w 0x17d402282130c39 0xaa42bc827905ce 0x4e4104804f1a62 0xf640de824d05c2) (w 0x214c213813b09ee 0x21c41ae80e70482 0x13b43ec846b1162 0x4c69840458f72)) (q (w 0x114160820b19b2 0x39c12088530276 0x22c42448aeb092e 0x13b43ec835d10e2) (w 0x82009c00b0f72 0x1afc1e489270bd2 0x2b6c04084270d8e 0x39c120845110a6))))) (q (q (q (q (w 0x21c4458848915d6 0x13b43ec846b06ba 0x12dc3dc80131172 0x125400b84ad0f72) (w 0x5e15a851a8027 0x17ca009c0130b79 0x125400940218472 0x252c0a687ec8027)) (q (w 0xf84029889e808b 0x47401f804702ce 0xe740a580df01c6 0x122434386610622) (w 0x1b82023c07510e2 0x2a041da85c504ee 0x22e407982b308a2 0x103c15c408180ea))) (q (q (w 0x13e4274869d080e 0x1f645b3808109c6 0x4c25688a909da 0x22f423588711162) (w 0x212040c7b90bce 0x16840f1843f009e 0x14c15f80b308ba 0x2c49e836d04f2)) (q (w 0x37c06187791a62 0x171437086670296 0x6dc34e88b9081e 0x1f6427184f909d2) (w 0x4c256807509da 0x179c45e88711162 0x20429187b90282 0x1b0c51888b880a7)))) (q (q (q (w 0x70444f86650ff6 0x1d43528aed0296 0x69a040c0e706ba 0x199433386c30556) (w 0x21c445880750296 0xd7407380811152 0x4c02984b70962 0x2baa009c5e7117a)) (q (w 0x125400980538912 0x2da401d85188027 0x153c2bc8af90ba2 0xe4008403b8c4a) (w 0x5bc0ac823b0032 0x92c0d0836d0302 0x2c04981b906ea 0x11c4094838c8023))) (q (q (w 0x224a01cc00b0342 0x125400980818926 0x14e0a080528027 0x62059c5910559) (w 0x30e2358b670096 0x3ce46d8a250291 0x4a631b86dd0521 0x53626c84c70019)) (q (w 0x1de45638453133d 0x190461c8b0882b3 0x52c10d810900d6 0x1b142288a1f0536) (w 0x4264aa87110cce 0xe1456b81110339 0x1c4436286b501d2 0x224c45c810912aa)))))))) (q (q (q (q (q (q (w 0x1e7400988b110e2 0xcfc06a82ca8213 0xe9450f814b04fe 0x39c1d0814f02e6) (w 0x441c6416786ba 0x1f642de800b09b6 0x22c41238641020e 0x255438886c510e2)) (q (w 0x1ac00988931172 0x56450f814b0082 0x1aac33a81670f72 0x255438886c50cce) (w 0x21c444988b908a2 0x2eb2008c0131162 0x1a3c03181490092 0x214c00880e901c6))) (q (q (w 0x255438886c50cce 0x22c443888931172 0x463ce81090026 0xd7443888b10481) (w 0x1263ce87b901ce 0x53c1d08ca30ac9 0x199c48486c30e22 0x18e1ae865f0cca)) (q (w 0xe841d2837f0235 0x236435386bd029e 0x5cc33686710cde 0x104035811d01aa) (w 0x13b403181450296 0x1224073899d06ba 0x16a443888b10026 0x224c3ce87b90092)))) (q (q (q (w 0x11240ee40418022 0x250427d84e904fa 0x1c4447784e30742 0x199433386f90d86) (w 0x13ea024c3850cba 0x1b0c56d88e30892 0xe145af83a1144a 0x112467e836c80d7)) (q (w 0x13ec274877909c6 0x2c43888b10fca 0x298408881b281ab 0x23644a08ad711de) (w 0x1c4438386c50d6a 0x1ac1ad835501aa 0xa7406f80e901c6 0x179c45e84db127a))) (q (q (w 0x4c27687d90092 0x41e44988711162 0x16f4047c93d011d 0x4c0ac84ed0fb2) (w 0x2dbc22783ec8213 0x1c443848667124e 0x1de456387e508a6 0x21c42448187011e)) (q (w 0x16f426d8a6710a6 0x3a407184ed0fb2 0x224c009810901be 0x44020810710a6) (w 0x18c0a540118f3a 0x4443888b100ea 0x1ee43ce80e71126 0x13ec22182308083))))) (q (q (q (q (w 0x199c361871100c7 0x4c03a814b0cca 0x224c3ce88711162 0x238c06a408f8022) (w 0xd441ad83550d86 0x22c4024806b134e 0x1c24031404990e2 0x214c4ac80470d7e)) (q (w 0x22c400984db0092 0x32009c18710e2 0x4c2de40478206 0x37c07480e303b6) (w 0x224c3ce8041011e 0x14419040118022 0x4e1ec84270bb6 0xb42020c00b04b5))) (q (q (w 0x2c3d540498016 0x18e00582d680a3 0xc4a047c00b1469 0x2c62c40d58016) (w 0x3a6005858081c7 0x842081c00b13c5 0x2c1b641078016 0x46e00583388213)) (q (w 0x4ca0a2c00b0ad1 0x2c06e41338016 0x22e005808a81bb 0x2da07ec00b01f9) (w 0x124c008400b8016 0x2de009819a8023 0x4a2008c0530021 0x7b44c140538b1e)))) (q (q (q (w 0x2da077c0ef054a 0x298411440b78276 0x1254008412983da 0x8f408b81648023) (w 0xe41628106822f 0x32e413a871e8073 0x1b8c00888851162 0xd0c45488b909e6)) (q (w 0x22c40088885117a 0x1044603415990e2 0x1c7438b89670e56 0x56429381658896) (w 0xd0c45483cd0b22 0x4444288b9117a 0x566008888509de 0x4541c781eb062d))) (q (q (w 0x179c0ac4167854a 0x5e284801682b3 0x23c20b7c64b0749 0xa245634173820a) (w 0x44251418180ba 0x19040ab80228337 0x157c277837f0cd2 0x199448486c3029e)) (q (w 0xd9c089810b0cbe 0xd7407383291816 0xd0c45488b110e2 0x1de45638187110a) (w 0x66c00884cd137e 0x2c2011c79d02b2 0x8c3dc80990776 0x5640cd8629099a)))))) (q (q (q (q (q (w 0x2c60c588528047 0x221445e8023117d 0x2d0a011c5e70022 0xdfc607414f8726) (w 0x44273888482b3 0x42626d81088337 0x66c449849f0045 0x66e17988468047)) (q (w 0x179c4a3419d9116 0xd741f980968367 0x442738024836f 0x235c59741b98046) (w 0x6f40db8846837b 0x5444883cd01ce 0x4401280031116 0x6de0dc87af0046))) (q (q (w 0x6dc2b780110366 0x9407b41b38046 0x1a207bc0230022 0xfac3c74069838e) (w 0x6e624e8022836f 0x9444341b38366 0x64e0018192804b 0x64c27380970335)) (q (w 0xf40088023004a 0x64e0088023004a 0x8c0cdc4e70049 0x440c981bd802a) (w 0x8c008819a8327 0x2ffc36382f0838f 0x1a1436b86e70196 0x2c84277844b0cba)))) (q (q (q (w 0x1d41e684f31646 0xc445888d10b6 0x8c00880250566 0x1cac5ff80908197) (w 0x41c12e822d0d0a 0xacc27981a509de 0xc03a888b10b6 0x45408788470f9a)) (q (w 0x6cc0e380cb020a 0x64c0118011004a 0x2242065c011037a 0x32c008802509ce) (w 0x32e011849d0046 0x62083c0290d7d 0x179c06541318262 0x64e16185f28197))) (q (q (w 0x1e42d0845d07c9 0x3a4144800d0152 0x136c16385cf0132 0x1ebc3e6876f0b36) (w 0xca427a8b6f0bce 0x45406580eb0022 0x139c001888b0cca 0x8c07b8b7d0d66)) (q (w 0x2be42e88b688133 0x2646b580f681d3 0x32c07581930372 0x179c01e40998046) (w 0x3dc06580990c4a 0x139c07b403d8046 0x26424e888a8133 0xea075c0230006))))) (w 0x189426d887706ea 0xee06585790046 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,76473450484245344326213684),(4,127008962437172),(5,574461306762619314506298589224),(6,14631420108),(7,9445872513348574822452),(8,14429388853),(9,569517404844666206934417924137),(10,123159664394264),(11,1062976521021718568),(12,9798992004),(14,15975150599754777567237),(15,4169419068204208431129),(16,1153058409173942312),(17,16643981365),(18,136903559970902),(20,1042376646607885932362908114969),(21,2150185509078721655943252760641540),(22,6752219967892031258649),(23,136901613223976),(24,125909182554232),(25,7010591510958326210600),(26,66497856770734981546819697),(27,684615321202122776),(28,4888630233094745395196537099960465),(29,9335083911931417239593),(30,65974254764057),(32,12483674284),(33,8560081975006121230376),(34,74962293187207959471120504),(35,8449590688689067106452),(36,103915527053364),(37,127008962027560),(40,7268863929193220677766),(41,1052318857197084243358136999944),(42,14161658060),(43,896320791733747847),(44,8892375604548789968948),(48,16979533911),(49,139100905914420),(50,824246153117728854),(51,4464589500728217935897),(52,270245117452034053),(53,262472608174124453163104935940),(54,63475837256996001871011892),(55,279245718563242001),(57,34087612235793),(59,8449572657244570042420),(60,79723788034088),(61,103365100068916),(62,46525129951316565962466534535553277970),(63,79723788017704),(64,136353871233120),(65,4612194947727215501334),(66,684622468900487209),(67,83572548509737),(68,216189826221916168),(69,470469204642362195765718188152),(71,9335115471767049961629),(72,61147003104702565368812894654262804524),(74,72846230033291969760231464),(75,76473745578080930944966696),(76,8053858357),(77,8449437548705657290792),(78,66526292402201),(80,123155570753623),(81,175925551767569),(82,74958714018894319572189209),(86,557135586046667267725002342535),(88,76473708702630279699153016),(89,508966138433634366),(90,4169450571960519172113),(91,69521167583577417905856553),(92,25636429871),(94,9335137994716412035158),(96,846777896961876020),(97,8523427204576652181544),(98,5030433766649328198130347639971889),(99,1842040974185308206),(106,109411407282228),(107,76473450434696399421382742),(108,9445818463005751959728),(109,9335137995816192131278),(110,76473745600600584188248116),(113,105015642783903),(116,77380587593332633129156772),(117,8053899317),(118,235851754471441),(119,4169428075403597389832),(120,8707908163813708087502),(121,119996218070701036592578564),(122,10000425012),(123,8053768245),(124,10268876852),(125,66497856856305024539598900),(126,574460400068223070638363279400),(127,1121500773102043188),(128,10000310324),(129,626464157218722868461999202452),(131,794788638750809877383083270169),(132,9334836215053907296401),(139,574473698252265859756737200168),(140,81922609283096),(141,9445872508950931685428),(142,212945636025492529259076435972),(143,689133764974657566),(144,1441220602986995729),(145,47832782790681),(146,1117016417478754424),(147,12013690932),(148,14094645594431802384392),(149,9335137992516650082390),(150,207265525792816),(152,824246153117745284),(153,12819341489),(156,968389382498410631),(158,968374534258720808),(159,8412152194057900466201),(162,968382234062151812),(163,68177841971287),(166,14832746653),(167,7637776301465569321110),(168,7637807817866398056593),(169,626473226597592412882832957588),(170,633898146602578074329534562454),(172,262463237929034711870338023428),(174,136349643415576),(175,8080642276071874658451),(177,9335083923479846879284),(178,13245271212161403379789),(179,4169356004065664114713),(181,1062975421308510260),(183,508966136889966640),(184,1085494518957334568),(185,5571132905584802865160),(186,8892393618947298459688),(187,136353804386401),(188,175929981124653),(189,8449410521610939695156),(190,1139511322648936488),(192,5030634334696873759175264235102217),(193,846777896961212453),(194,55617340003327623834951720),(196,1022420481855356980),(197,1139536065151549495),(198,139104932306996),(199,125905154768936),(200,828760198978109492),(202,72544109497576520995094580),(204,846777896961998900),(205,136903559970913),(206,8486511180284926025753),(207,202326246514785),(211,6490633543660572011995913737543709),(213,136901614297140),(214,123159664861280),(215,563012082338349085),(218,19931783206),(219,117655797940248),(221,8301967182756440096913),(223,846774597487591476),(225,8523251546600273862791),(226,846777896022474804),(228,8449572640197643239464),(230,7181353014),(231,4169401060401426366472),(232,49187358562692026742142920777399328772),(233,90718635196456),(234,101717106917416),(235,279806488733480985624857493553),(236,101717107744820),(237,136350046027873),(239,125905692565556),(240,125905155432500),(242,1135039063399112893),(243,77380144857962414540718253),(250,252565762797351157964002607108),(252,56628540022791),(253,1044961019980455988),(254,36573917212506650956857369),(255,4169428084749043441684),(256,12282388532),(257,100617059360808),(258,96218475716648),(259,1333122117772058631),(260,100616522227752),(262,127004801294376),(267,819750800901324841),(268,1035923583015108649),(270,2271793298505211346592743012057097),(271,1139532216121892960),(272,1017933926738911284),(273,1819630178432098345),(274,1031425481684066356),(279,8560118003803140194344),(281,49183464248426962298819205536252354581),(282,184667377609375761),(283,633901773380099974109601497140),(284,136904835899432),(285,1080944184649654312),(286,8560118009300832780328),(287,1117024664621449257),(288,262472607214866736981920129044),(289,12550823988),(290,1000363754514616419356468715549),(292,307041168527758110209454997532),(295,139103053660364),(296,10537312308),(297,842263300809064500),(298,27716862007),(299,170427993694255),(300,1139528916379344948),(303,53174799185892145231804658441785647110),(305,435610613549096643650116988835962625867782),(307,103916265316404),(310,824242854515867700),(311,9298127387683134537768),(312,5050914267212664854467792319053876),(320,1139528363938881564),(321,25636462678),(322,15681344921750932480047),(323,139100905775156),(325,138551150108828),(327,1657386792192319529),(329,1139528365683712054),(331,72845713664078841734471825),(335,76473265985273360310304932),(340,132506789388328),(341,28991873103),(346,128108608659496),(349,97318524297256),(350,132503030849576),(356,7564011834922329342097),(358,4169459615997910106153),(359,1062184593820041681650153889812),(361,1121496923536261172),(364,828762946817654836),(365,8560320698773867495464),(366,8892362092100639424552),(367,828762948495392820),(372,1022418281489924148),(373,968361341596360756),(376,12102523333613012975620),(377,56630687752217),(378,68916889231285581740482612),(379,77380587498732847335899188),(380,1121500773101920308),(382,544988885789384721),(385,175929444196369),(386,1121496923536334900),(389,1153060607525888052),(390,140754468184116),(394,4169459615997507633232),(395,18740379562070184911118358),(406,139100570230836),(407,9335097462319832473652),(409,210014103363639),(416,84631596599089313817501704),(421,103366442246196),(428,136354743910424),(432,60480052191273),(433,8560320677882342178868),(435,279256163923689480),(436,1134989028707237940),(439,1085494519158644788),(448,70126147029240944149037108),(449,3209981193195327004680),(451,16912687228),(460,446469076742395287898642715249637266571280),(462,153934379556886),(463,138555109081189),(468,1441220607818932253),(469,563003285104361501),(480,138546787385430),(483,125358017388676),(489,463918594066161671),(494,14906410421715279904797),(495,126458200178887),(499,76473450493253093336817872),(500,136353803968598),(501,117658012811350),(505,508939745993367572),(506,15053020595190753755202),(511,508939746933022742),(512,13909813420950976405512),(523,7932924208295196221575),(525,1031445275040849972),(527,14942159953224739758086),(528,136354744418390),(529,299613529620247432313098706969),(531,968389381894627487),(533,196819494248527),(535,1031427681042202664),(536,196819494232134),(538,136354475475031),(542,3800276999706077503508),(551,212947147625596995554257289220),(555,8781695141208057888974),(561,544974042382540825),(564,83571004678231),(573,270242368672964628),(595,8080520668986331078804),(597,10331167588657244872712),(599,1010196854899879905402200621122),(609,508960090381336636),(612,1139540462795194525),(622,9445872508949925167261),(623,2695441),(638,262472607583828640053606932484),(662,855785096552194183),(663,1139537163924217958),(665,1139536064412590180),(666,8117414157133750182035),(683,136901412184118),(684,1117020816129425449),(687,222108462866476),(693,360326454774497288),(695,138555175993397),(698,1771072099553237975048),(703,4026982422),(708,122414069709916001290829830),(709,1135039063399170220),(717,138555176222816),(723,131407076245678),(727,15680241429891399680048),(736,125908712800453),(737,463901001410486280),(738,1477224662806372377),(746,13909813420950976536601),(750,136903559741526),(771,1612442605138944007),(795,3481897),(798,125354795540508),(800,1823994134176776196),(803,3800421130838347137049),(804,1044961022799282309),(808,3318031),(813,1477234008655077393),(816,3449113),(818,3514649),(819,3547417),(821,3350811),(838,3547433),(841,1783483730447679532),(843,1819512527466643500),(846,307041169708493860410606764060),(848,262463237855234218180017823750),(855,231451358846998),(858,3547447),(859,108313439338637),(866,3547457),(876,118211594076231),(878,3481929),(879,270242367599198216),(881,14942340130748496445506),(883,14610298737421724516418),(888,2271892347914856037619194541916176),(889,680100174420451336),(890,3383639),(892,3383607),(905,118211593429015),(907,3383655),(919,3481969),(921,1927670940226666576),(933,3416445),(945,66522131382292),(965,548888),(972,1819512527667970077),(1006,1116994424628510761),(1012,9445746396615687790749),(1014,1117012568181407864),(1021,1139543212379906212),(1024,1491011),(1025,1261030437598470149),(1062,1612468993418453060),(1075,126457864577158),(1076,16913301625),(1081,1116972980930379896),(1106,125354929758238),(1119,136350046027863),(1120,2892057),(1129,1261055728110739476),(1130,210014305050686),(1132,3383679),(1133,1787965337627672585),(1137,3514721),(1138,436899745416683537),(1139,62129319690288),(1143,20804198438),(1144,1771072098453726347272),(1147,1153060608666992819),(1158,360326454774513672),(1160,1477236207812550661),(1165,1819630178902294588),(1167,4026982438),(1168,2629929),(1171,3449161),(1172,436899746759081992),(1173,436899746759098376),(1180,10920936392636995239961),(1182,1139531116677685405),(1184,21475287088),(1188,193522435891277),(1189,1085494519158989007),(1194,193521630584924),(1196,100615985537171),(1197,216195324518277142),(1199,4169401048307872350216),(1203,3514697),(1207,1787965337157812228),(1210,508967237542461481),(1212,8892402629997260054577),(1227,508963389251747888),(1234,2287643984011888607240),(1235,1261038134985170951),(1237,279249566853939220),(1243,62870046294216368882516103),(1244,1333091880732508185),(1249,72845455265533977341075592),(1254,9150553435095270719608),(1258,138003474841748),(1259,508966136084504593),(1261,70126146921143557438939268),(1263,196825936879654),(1267,4888652519338559649412119413268620),(1269,1477242804748099601),(1271,1085494519158849702),(1281,828762948696850495),(1282,6789226074074929946774),(1284,196819494297638),(1287,508963388580372497),(1298,14647012062339038109700),(1301,1139540462862303411),(1304,175929444237353),(1305,596749970605233053198351302801),(1310,360325355262885896),(1312,1396149973036507155),(1313,3088681),(1317,125358687854678),(1319,175924880678941),(1325,1116978477884440637),(1326,9150553421901131186296),(1327,136354743689336),(1328,25635987503),(1335,1396146124343336982),(1342,168797668150216573936684183442075429158916),(1344,120960709066900),(1347,21475860539),(1348,19949194611138482535448580),(1357,1771072098453726330888),(1360,227053312335894),(1363,170427993546777),(1364,7932955736241568268447),(1368,855784546460033047),(1369,1819512527466668073),(1373,29059162171),(1377,29058646076),(1379,1116971880478351369),(1382,176481749901320),(1383,130307430326404),(1384,180333127974920),(1388,1824016129711505474),(1389,1783483733065171010),(1397,8053768216),(1399,7674638256168252850309),(1408,4169459609949858037808),(1411,120960977502356),(1416,1139547611097505976),(1429,1126026915805282482),(1432,16710893635),(1435,21475328055),(1439,125359358943328),(1441,7637807826662960914582),(1446,9335137994716412084412),(1449,1031445275040972933),(1450,1139548160517439645),(1455,34088887443478),(1459,1040449725516734599),(1460,9335137996365948010660),(1465,136354744500320),(1470,170430141227033),(1472,1135039063399170237),(1475,162730472669201),(1480,8120680508),(1482,12684566583),(1486,8120721449),(1494,508960090381402120),(1497,9335137996365679403184),(1501,1540287703248216083),(1513,32039744295566358048260140),(1517,16710811672),(1527,9445872508393927114780),(1532,828762947890700311),(1536,1071984270166999175),(1537,21475319837),(1540,9961593115210722435078),(1542,1333091880732491801),(1544,1333121018059104264),(1545,11990775497364351410180),(1547,66528037232681),(1550,66527366144041),(1557,1085497268072390852),(1560,309517049676330112222436499502),(1567,14094443003379419758654),(1571,59243416400319521383055493),(1583,1040455772629491847),(1586,8264965591174996852832),(1591,9335137992517053178016),(1596,9150409306713055330424),(1598,8855482117502895767718),(1601,391843406231576584),(1603,8892375605650314879142),(1604,9150598490336890331256),(1605,589329584920166268654061821960),(1606,9335178533710396661980),(1617,193520556679197),(1620,508940844431228945),(1622,21475221545),(1628,196820165517399),(1640,515044718533180521813973803150),(1641,123159664853113),(1656,9445818463007429484711),(1663,14906410425567597223965),(1665,8523220018653901873302),(1669,125356540370998),(1673,1819630178432057388),(1675,153933305774097),(1679,56628875812905),(1680,463918594066292761),(1684,58492522465415955934092620724577951773),(1691,125354527105048),(1695,136905304703072),(1697,136904499298400),(1706,66523205148692),(1717,123157516836918),(1719,12101528030948404568089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x35bc11184090dc5 0x198c33286dd0d86 0xf3403a890d0292 0xd9a065c4f309de) (w 0xd7423d806902b2 0x1eba034c07501ce 0x8c01e803b093a 0x42c08980691a86)) (q (w 0xf407584e70196 0xee2f4802301ee 0x15f404989e70b8d 0x15ba01ec24b058a) (w 0x3dc27380230076 0x1a659880228077 0x1a401d849d1119 0xee07b802309ce))) (q (q (w 0xec04c849d0029 0xb3a008c0230022 0x42011c3011002 0x17542f640118bc6) (w 0x14bc455403b88a2 0x50c60982f080d3 0x2665b380188127 0xfba065c4530801)) (q (w 0x27ba073c149089e 0x89c23181e90792 0x1fec61581c1076a 0x1d0c34680750af2) (w 0x1c406540eb8bda 0x1a5c303864080e3 0x1ce438b87430cce 0x31bc00640cb8bda)))) (q (q (q (w 0x50e030889481ef 0x2b620acc29310a9 0x252c06d41939946 0x69626b824e81b7) (w 0x7320d9c0e31551 0x51c43f41b9828e 0x2f605e8882828f 0x221a0dec4b5095d)) (q (w 0x32095c1ad0256 0x69a006c4a70592 0x9b20e3c1930f32 0xa540a8412f825e) (w 0x17dc61f80f10082 0x47c23f861d0bea 0x1fec615816b04ce 0x1a42a1850906de))) (q (q (w 0x28c3e5876d183a 0x4ac0ac838509da 0x23643a186c50af2 0x1dc0ec85ed0e72) (w 0x125c1c380610392 0xa1c5aa40f18022 0x305c441411f8022 0x127c0d6412b80c2)) (q (w 0x564078812a82a3 0x1840e4807703b2 0x1de0088497070e 0x1dc0a884e707d5) (w 0x14945684077892e 0x23bc16e821d0666 0x29042ec8a610492 0x259c0df894102f2))))) (q (q (q (q (w 0xd4c36286b511b2 0x2e443a187390e82 0x22d443a85ed00ce 0xe142d480770f3e) (w 0x882078c011031e 0x1704020812b8022 0xdbc4a5817105ba 0x1eea0a8c0110a12)) (q (w 0x22ac03380f104a2 0x22d403b879f02a2 0x22aa078c011110e 0x1040d0800d18be) (w 0x90c3bd89390032 0x28c0e081df03c2 0x1a340e281990312 0x1d0c1a982eb0d8a))) (q (q (w 0x17b406f8b910f76 0x3c46aa87dd0846 0xc0427683850fb6 0x1e7c45a88750bd6) (w 0x28e008888700ee 0x2414b8039008d 0x74201cc0110276 0x293c0c9811d0cf2)) (q (w 0x34c01c87bb1006 0x238c016877b0292 0x37c36286670d1a 0x1d0c3a084ed00e2) (w 0x9bc2f680751aaa 0x28c42a80091156 0x1e7c45a88750a1a 0x44443846b00ee)))) (q (q (q (w 0xe1446a81fc808f 0x28c13788548147 0x1ce409688d90566 0x11c45d85ed08a2) (w 0x1dc3cf88b5110e 0x13dc66940478022 0x1dc234804681e3 0xc24520807c808f)) (q (w 0x1ad4333894104ae 0x17b45c887430d8a 0x11c1e0407d870a 0x1dc3cf809d008f) (w 0x1d8c1048bf8813b 0xd4c06f83690742 0x1b140ea842f0136 0x2740ac85ed0e86))) (q (q (w 0x1dc3cf80470912 0x9c049416b8022 0x35bc6aa83cd0292 0x259c3a1866700ea) (w 0x1a40b585ed0e82 0x122404e81590012 0x1dc3cf850d008e 0xe8a023c01110ea)) (q (w 0xe140c98b37048a 0x1df4362871711c6 0x47c3a187390e82 0x1e443ca85d10bda) (w 0x15e4154815116d2 0x1e5c3c5818f0926 0x24e00880610f1e 0x138c1868d290ef9)))))) (q (q (q (q (q (w 0x17ac3c8863309d2 0x443cd87970f16 0x1b14030878f0926 0x17b43a088e30e86) (w 0x1dc0238093013b 0x4f408c809a8127 0x1e3c049878903aa 0x44023806100ee)) (q (w 0x46624281be8127 0x49c03d860b1655 0x1872061c0170186 0x2e5408cc0110232) (w 0xaa45b485d10bb2 0x440c7857902ea 0xc3405187b682d7 0xa0c2f584f70c66))) (q (q (w 0x1842f6873911b2 0xc343d741718022 0x5e624980110c66 0x2364141807d02e2) (w 0x1842f585ed0e72 0x11c0b583011002 0x51416f416b8126 0x2520a2c01103aa)) (q (w 0x4415e820500f2 0x55c00e80e680f3 0xfd4373866b11b6 0x2e441bf8ca309c6) (w 0x259c3a1866709da 0x64068874111c6 0x1c5c4b3884d00f2 0x1c439c87410ed2)))) (q (q (q (w 0x212c3d488470bda 0xd4c03181451002 0xed41e2811f0232 0x2da40ba85d10bb2) (w 0x124c2bc82a902a2 0x44235818f00c2 0x89407a8018803b 0x8040ea813d0136)) (q (w 0x1e6448d40718022 0x4b43d482a70326 0x13dc2288633061a 0x1d0c36288511002) (w 0x256008874111c6 0x17ac04a8493108d 0x7403880d18bda 0x24c023816b0372))) (q (q (w 0x1dc06b84a2803b 0x11c03085eb003a 0x2bc06640d78602 0xd411d85010576) (w 0xc3408481a30a6a 0xa043b68251050e 0x1b1442b807d0606 0x18444185ed0e86)) (q (w 0x3c443c821f0022 0x1d0c35a8aa70f96 0x1dc06b80610bda 0x740a38093008e) (w 0x2e445fc8762819b 0xd4c03180df0406 0x5640ea842f0136 0x11c049801d019a))))) (q (q (q (q (w 0x1406d401d8022 0x262002c0110af2 0x6c2049c46b078a 0xbac14686b70192) (w 0x219c00c80850432 0x109c05b801300ae 0x38c09d846b078a 0x15e00882010366)) (q (w 0x6cc0f489df084d 0x1c5c100846b02c6 0x26600885ed0e72 0x2740028c1d0f29) (w 0x64c52783dc813b 0x1dfc04c82510efa 0x1e5c3c584ed195a 0x1d0447187430d8a))) (q (q (w 0x1e2400487950bda 0x740238011013a 0x124c3c8409d80ee 0x1eca04ec077013a) (w 0x108c196823303e2 0xa0c3ee8d55073a 0x199c5ce80610bd6 0x1ce446c87430d1a)) (q (w 0x143400883010bda 0x11c04c802c819b 0x7404e8d5501be 0x157c5c840998022) (w 0x2e740c98a4f0f32 0x1b14656874111c6 0x1ea206bc5ed0e86 0x36e00887dd065a)))) (q (q (q (w 0x58c3d9805704b1 0x36c100802d0132 0x13b46aa80df01ae 0x3340dc84f70bd6) (w 0x11c00e809d01d6 0x2fba04cc01100ee 0x17ac06b86330076 0x1cbc0cf84f708d6)) (q (w 0x26400885ed0e7e 0xee00e809d008e 0x1f43ee832d0f5d 0x441808b9d0bd6) (w 0x17144bc8c0c8133 0x17042d081c10a2a 0x132404781bf076a 0x15e426d828704b2))) (q (q (w 0x32a047c01102c6 0x1ebc4018a4f1806 0x52406f80d3011e 0x1b145ce80751aaa) (w 0x259c3a1868d0cce 0x3ac44585ed0e82 0x211c00882010926 0x3ac44580b90132)) (q (w 0xec14180770926 0x2742f6873911b2 0x23e0238061003a 0x236414184930131) (w 0x1dc03085ed0e72 0xec00e809d008e 0x32c1ab8a308133 0x200c445889101a6))))))) (q (q (q (q (q (q (w 0x124c6aa8149195a 0x1d40688a4f0012 0x1d0c33386c5173a 0x17ac0bc80110bda) (w 0x236401d82830132 0x7404e85ed0e72 0xee047804700c2 0x13dc03b85eb0946)) (q (w 0x215c0a3807c811f 0xc043ee832d0f5a 0xec3c785eb003a 0x4403b804700c2) (w 0x17b45218c0c80fb 0x94414381bf0382 0x81c13140998022 0x1d0c07086c50d1a))) (q (q (w 0xacc42b85ed1aaa 0x80403480990f5a 0xacc03e81590012 0x51c0478879017a) (w 0x1dc00e803b0f1e 0x76008804700c2 0xee00e84951179 0x11e244801d15d5)) (q (w 0x138c65180f30dcd 0x384072866111c6 0xe8412086bf0d86 0x47c08c87b906a6) (w 0x2da42e885d909d2 0xe142bc82a902ea 0x20040c788b11172 0x1254429801100e2)))) (q (q (q (w 0x44453e406180e2 0x130c2bf80e5096e 0xc52034c3530482 0xbdc47b84ad0ada) (w 0x1f60088451037e 0x12041678733053d 0x114403e80df0906 0x22a42c884e300d2)) (q (w 0x1ee41c284e91162 0x16a427b8633061a 0x11c24a885300c2 0xec0c780711002) (w 0x1f640618011003a 0xec0c7846b09da 0x204008801d092a 0x247a030c01d092a))) (q (q (w 0x7140e0843d0d42 0x269408885c30546 0x4403a838503e2 0x10f4515818280d3) (w 0x4403480df0902 0x2cdc490823280d3 0x1ee403483530482 0xe143ee89a5065a)) (q (w 0x1dc286830103e2 0x11c03a88711162 0xec00288a90af2 0x1a60088061003a) (w 0x9640bd805703b5 0x1427b807704a2 0x214c10080610076 0x1f6008801d00d2))))) (q (q (q (q (w 0x322047c01d03b5 0x21410c81b1057e 0x4e405b801310ce 0x135c0d2809f084e) (w 0x15c0d980e3090e 0x58c0f089cd011e 0x1842358077037e 0x80401d800509ee)) (q (w 0x1f400e806910a6 0x328c0e340138022 0x1c44155812909c6 0x199c46c86370d86) (w 0x23e32e86630cca 0x69430980d9084d 0x15c0d98487051a 0x4c03184ed0fb2))) (q (q (w 0x23c0a580df02c6 0x214c100807d0f72 0x15e400288a900d2 0x22c401d846b00ee) (w 0x13dc030807510e2 0x16008801d008e 0x12dc0b686c5034d 0x13a42718b010e6a)) (q (w 0xacc0ff8591051e 0x14c360401388a2 0x14e1c2894112ea 0x22a4284800910a6) (w 0x18cc18687b90026 0x13dc03a88711162 0x4445c84510566 0x257c38985748027)))) (q (q (q (w 0x1a6159807503e2 0x7401d80050025 0x74040804700c2 0xaa40744005892a) (w 0x4e008818f0c52 0x8940318c791409 0x8040ea842f0352 0x1de427a88530fb2)) (q (w 0x22e44548a0f05e6 0xee00884cd0026 0x34081823b0159 0xa1c29a805102fe) (w 0x11e00881a9099a 0x8ec4398501136d 0x4c0c7807b05ee 0x14600881a9099a))) (q (q (w 0x276c02883530afd 0x63c2668013008e 0xb6c00488530096 0x4428482b5065e) (w 0x21cc05380c4808f 0x94407a89ab13b6 0x12c0c7804701be 0x6a428482b5065e)) (q (w 0x214c1c28ca90ef2 0x133400988b90012 0x45427a87d90022 0x224c01d800910a6) (w 0x221403b879d09ce 0x4400e88bd000a 0x1403b81768027 0x22a408383a48077)))))) (q (q (q (q (q (w 0xf9c2e585430542 0x8dc2e084590b42 0x46c1a985d30bea 0x15e43148b4d191a) (w 0x1dc3ce88710a1a 0x13340098005110a 0x7445e803b1126 0x994518403b8022)) (q (w 0x1afc39685ad0122 0x22a4014859109de 0xacc438850d0012 0x1b7a023c01109e6) (w 0x1ee40f789ab0d42 0xe140b3832d062e 0x11c42987dd022a 0x1444288711162))) (q (q (w 0x1dc3ce8075117a 0x4c01d88b90566 0x162009c011003a 0x140cd401d8906) (w 0x2c4201dc0130b36 0x52023c011005e 0x66c00a404b89ce 0x1460028013093a)) (q (w 0x9c403182950015 0x63c100842f0136 0x2e0088239005e 0x7ec00584e70339) (w 0x1dc0178239008e 0x1401280510006 0x4401d8013093a 0x3fc1c880dc8017)))) (q (q (q (w 0x8040d5822518ca 0x348427a88470f9a 0xc00584e71116 0x1274002802500a2) (w 0x16008803b0026 0x2e008802f0041 0x12009c3651a3d 0x177c1f540218bbe)) (q (w 0x28201dc005092e 0x57401d84e7093e 0x49c0af403b800a 0x5c0f2851c808f) (w 0x63c00285fd056a 0x31c0de40518022 0x440f0864880b3 0xf1403f8c4680c3))) (q (q (w 0xf402080790032 0x94417582530342 0xf600882a9031e 0x1de09380f50321) (w 0x24a437085ff1585 0x345c54480270cb6 0xf43bc8ac708a6 0xc04400810d0fb2)) (q (w 0x7e43dc8385000a 0xec01081511152 0xf40ed40278022 0x5440138149158e) (w 0x9e01087b90076 0x138c1d089491861 0x1b0c3888285007b 0x199433386f90e2e))))) (q (q (q (q (w 0x2004013865d0cc6 0x13a41c288b10602 0x8400281511152 0x1c4405c803c804f) (w 0x199433388d90d86 0x1aa01ec4e90cba 0x12e41b2824101ca 0x20042fe862f004e)) (q (w 0x1401d88b10602 0x8445c80211126 0x1d7c55d81d6804f 0x239c46a857309c6) (w 0x13a445888a90166 0x24c16d406b88a2 0xbac0358509056a 0xe143ec81af0f72))) (q (q (w 0x14180880109da 0x440108893004e 0x9e01088850926 0xec01381410869) (w 0x1de008807680d7 0x5241a984a70301 0x68c35d865d0742 0x13d41c287d91542)) (q (w 0x1e60088251022a 0x45403c8a5b16bd 0xe1401d8027000a 0xea035c02100d6) (w 0x84454802705e6 0xadc2c785ae80f3 0x1de429f866308aa 0x17411d804f0292)))) (q (q (q (w 0x9ac0ca820d0086 0x15b420e858b00f6 0xad400b805105b6 0x142fe80790a12) (w 0x9c01d8115031e 0x44010806b1172 0x52c0da8232802f 0x20040f8803d134a)) (q (w 0x441c280750602 0x21cc28b8076804f 0x167c6438c0119e2 0x7ec0958b070082) (w 0xdbc2a18045029a 0x9c45485091296 0x142fe850d0c5e 0x124c44982511162))) (q (q (w 0x5c18087dd0042 0x1ee4008803b0282 0x1d4029403d8042 0x22a428482b308a2) (w 0x5c01d846b00d2 0x124c449803d1172 0x4c002403d8042 0x62009c017007a)) (q (w 0x2d9c24880d5008e 0x150c022806114ba 0x10e008850908d6 0x199c4d384e903e9) (w 0x73c38880e101ca 0x10c45c8955175a 0x1d4180880103b6 0x1425c803b002e)))))))) (q (q (q (q (q (q (q (w 0x221400988a9007a 0x8444280810042 0x1341ed853e8027 0x5040bb403d810a) (w 0xec00980438912 0x19742c78254808b 0xe1408a81491916 0x14ec4e18216808f)) (q (w 0xf622b8c01007a 0x167c2ce80490019 0x68c3bc8465007a 0x320c1c287d900de) (w 0x45403a81410602 0x14242a1806104a2 0x22a402288930912 0x5c01d80131a42))) (q (q (w 0x129a01ec0110042 0x1de41ff8c8906a6 0xe14316806f0fd2 0x133c12881150bfa) (w 0xacc1c187d90346 0xf400888b900ea 0x4c00280451126 0xf601080170076)) (q (w 0x22a42a18075008d 0x5c01d80131a42 0x20c45c40458042 0x45401e87b9008a) (w 0x1400b80210026 0x3e409740138076 0x4cc29640178022 0x8240ea823d045e)))) (q (q (q (w 0x21c02d403d8022 0x83c05783df001a 0x5fc0ad8041029e 0x4dc0d184cf04a2) (w 0x4cc0c2400d8022 0xaa445c80a50066 0xd4c43983cd007a 0x10bc03b8225110a)) (q (w 0x8040c781d500e2 0x4c42980091152 0xce008803b0042 0x105c3bc806d11c9) (w 0x13b43ec803900ae 0x94c0df804106a6 0xec23580330282 0x2400284931126))) (q (q (w 0x84429820102f6 0x11600882510026 0x2e1c25680ed0d15 0xe402b87791502) (w 0x1140e084ed0fb2 0x8043dc825102f6 0x224c00480330282 0xec00988530926)) (q (w 0x169a01cc0110042 0x15f416281e702aa 0x80400482190366 0x144c2e540458022) (w 0x6cc0df82990b9a 0x114125828b057e 0xfc1e8892b0882 0x37c070811d020a))))) (q (q (q (q (w 0x200c1ce87d90ef2 0x23c27688e50296 0xe40b483650972 0x21c445885fd0c5e) (w 0x22a401980750402 0x224c01d846b0012 0x4c42988850926 0x22e400880050042)) (q (w 0x16458040398042 0x11442c8899709d2 0xe4159845101de 0x1d443888b1000a) (w 0x224c00488a90066 0x4c42988850926 0xe600880210076 0xfe01c80430075))) (q (q (w 0x80400680fb10e5 0x440d18959099e 0x22c02a841a801b 0xc40d184cf1686) (w 0x3402486f30022 0x804128817b01c6 0x1d40a080091152 0xec01c84890066)) (q (w 0xfc449801310a6 0x1fb2006c0110042 0x41c090404382c2 0x6ec02140458562) (w 0x180a021c1a9032e 0x1bc43a584bb081a 0x243432f84f309de 0x10c02040478292)))) (q (q (q (w 0x2d4c042404181c6 0x2ac067812500aa 0x6fc6688273014e 0x28cc02081df058a) (w 0x8442982010062 0x119401d81410026 0x35ba018c0110352 0x13bc21583990772)) (q (w 0x2acc38b86dd0c82 0x15ac32e866306fe 0x37c0a5836708f6 0x41408581130062) (w 0xd940228779008e 0x13d43ec800d0f72 0x21c445880050a1a 0xf3401d803300ea))) (q (q (w 0x214c00488a90072 0x8401f88930026 0x23c2018c0110b52 0x6fc3ec81c1021e) (w 0xd4c3dc8251001a 0xa435f8a310752 0x143401888b90566 0x1d41008871000a)) (q (w 0x214c00488a90066 0xec01080390026 0x365ed80098022 0x4e013856306c1) (w 0x3f2010c4950011 0x2c28d82430b7e 0xd9c06f82e90322 0x29044a48adb11b6)))))) (q (q (q (q (q (w 0x1aec36186f911c6 0x1443f83850742 0x1dc11c81fb0032 0x440c78009005e) (w 0xefc5c0851a8017 0x142fe838105d2 0xa8408b40278022 0x9443d6828b0756)) (q (w 0x2c4418451004e 0xbc11c836306a6 0xc00285fd031e 0x127443c88451002) (w 0x4400680210012 0x21f424e88790026 0x142868021108a 0x2e00680090006))) (q (q (w 0x2424e84890095 0x48c00540138016 0x63c1b1801306a6 0x44004802f0472) (w 0x24005849d1ad6 0x1274690888a8043 0x24001801309ce 0x2a009c0210016)) (q (w 0x2e00480130aae 0x4e00484e717b5 0x10bc03b803d0031 0x6ac1008225031e) (w 0x1f2a010c0110012 0x94427682d900ca 0xd043e540278022 0x9c3d6808f09da)))) (q (q (q (w 0x215c0e6887d00ea 0x4c27380110602 0x8942a784950042 0xc00581ab0402) (w 0x82009c0110012 0x5ca010c0090472 0xb4c013c2d90382 0x220c15981ff01be)) (q (w 0x1d4001849510fa 0x8400481ab0026 0x36008800b001a 0x6ac1828251004d) (w 0x139c00640138022 0xb6400e80e2801b 0x13d43e68c6501fe 0x153c24e849510f2))) (q (q (w 0x240d58201044a 0x76008800d0016 0x2424a800d0bb9 0xbe409880fe804f) (w 0x239c27a837b0efe 0xbe00880030f2a 0x1e8401486bf0751 0xa615987d10f8e)) (q (w 0x26e41d181e91405 0x198c33286370d86 0x4c27a80290682 0xc286802f00ea) (w 0x8940138d3f0566 0x3400e81ab0402 0x8400280090942 0x642002c0110016))))) (q (q (q (q (w 0x440df40098022 0x3600880f48017 0x802009c0110201 0x44143401d8022) (w 0x9e00882d28043 0xbd2014c01100c5 0x44544402f8022 0xce008813e8063)) (q (w 0xc2a01cc0110181 0x44186403b8022 0xfe00882d8807b 0xd02020c0110235) (w 0x440c640438022 0x11e008834a808b 0x6aa024c01104b1 0x44138404b8022))) (q (q (w 0xb6008802c809b 0x74a007c011001d 0x440ea404f8022 0x14e008817c80a3) (w 0x22e2008c0110279 0x166c45e40558932 0x1661bd88e680af 0xd6202dca4b036d)) (q (w 0x1402d8005092e 0x1762ef8a5e80b7 0x18600284ed1149 0x18e0028b7303b6) (w 0x34da032c00510d1 0x1dc2034c005092e 0xed42f0800505fa 0x84024802f0342)))) (q (q (q (w 0x1ae002846b09b6 0x236414180670c79 0x1ac00285ed0e72 0x1960028d0b00ca) (w 0x19e4a48ad90d2d 0xc2035c00514bd 0x101c0a583c70036 0x1b8434e81110cce)) (q (w 0x138c2748929147a 0x6843bc84530cb6 0x1240178181076a 0x11ac0b484db127a) (w 0x6e00288bd1162 0x16240a480011449 0x29843cc821d0d26 0x98435a86671482))) (q (q (w 0xe141d083571282 0x64c53087988003 0xe844a080010e22 0x13f45374001870a) (w 0x64c65180e50f32 0x1d7435a88e30046 0x6c3dc80010ebe 0x250403588b91162)) (q (w 0x61c283a106a6 0x328c07280f315b5 0xfb200dc8e30046 0x1de408284530db2) (w 0x6041da81a10292 0x8449e8049005e 0x290400d87b909b6 0x1b0c37c89270cc2))))))) (q (q (q (q (q (q (w 0x22f400086bb0d7e 0x22c445c838500d6 0x2004235806510a6 0x14031805b0066) (w 0xba000c0050842 0x8e002802109b6 0x6002800116e5 0xbe00280171a6d)) (q (w 0xc602380390031 0xe600680130031 0xcc0288011007e 0x184002813b005e) (w 0x4c0278008805f 0x64006803e8013 0x1440088009139a 0xbc00b879d0066))) (q (q (w 0x60028001003a 0x80c10480290061 0x7402980e3063e 0x4210403180a2) (w 0x4d401f4001800a 0x440048019001a 0xa2006c01d00a2 0x45b940119a06)) (q (w 0x2a1c0334001800a 0xa0c051809510aa 0x236447182af054e 0x1ce43a0812d0d8a) (w 0xcc2f684510e86 0x440085a900d2 0x23040c94019800a 0x6a023ccff04be)))) (q (q (q (w 0x1b0c37c86611482 0x1aba00dc6bb0d7e 0x64c02387090222 0x6c4a08cff054e) (w 0xf41cf401b870a 0x227c575801b0f72 0x18cc00c88531162 0x1400088010b52)) (q (w 0x145b980050842 0x140178b3e8003 0x224c019879c8033 0x400680170032) (w 0x60028421000a 0x2fc05d805f1811 0x5e24a8000801b 0x1443d85e50049))) (q (q (w 0x139c000c001002e 0x6601b879c802f 0x1444f85331141 0x7dc35088d28037) (w 0x191c5af83d30cba 0xe1408a83cd1542 0x1224446885b002a 0xbe3d780031116)) (q (w 0x50c4498625007a 0xce00b88950002 0x35bc48881f30055 0x2eec2778a090862) (w 0x198c37a87170dba 0x13d43e680430cba 0x12c04b8075079a 0x544448033108e))))) (q (q (q (q (w 0x222c446885b0912 0x40a188930006 0x22440028017112a 0x114017402b802e) (w 0x40a18893112a 0x164026402f802e 0xacc2d480a10026 0x222c0178847012e)) (q (w 0x50c44988950006 0x5c01580010912 0x704082895a8027 0xacc0098027007e) (w 0xbc423804b012e 0x22540158489002a 0x5c00081431126 0x1400b88890bca))) (q (q (w 0x4249887a8003 0x127400d4013800a 0x177c00080130912 0x5624e80008027) (w 0x4e0028013113e 0xec07b40178bc2 0x200dc62909aa 0x3c44240278926)) (q (w 0x13dc02b8629004e 0x4c2f280170002 0x400b8054801f 0x4a007c00f1106) (w 0x127c000402b8bca 0xce00b879d005f 0x18a401084dd0035 0x1402880b08037)))) (q (q (q (w 0xdc01588bc806f 0x5c000800f0912 0xc663c8030806f 0x214c00e8009117e) (w 0x427b80570316 0xdc01580050912 0x6a015c00f002e 0x140c5401b8346)) (q (w 0x12240098001073e 0xde007801710a6 0xee00b88bf001d 0x740398ab100dd) (w 0x70c2ac403d8726 0x270c5778bb3010a 0x6a415f80a91466 0xe4c00d801d08ca))) (q (q (w 0x72c11a403f800a 0x1a4c2af896f083e 0x2484527404386fe 0x137c00640459822) (w 0x11341db808d0b8a 0x157c32884f317a6 0xac401e837f008a 0x9ec3dc803f0ef2)) (q (w 0x18a426680410036 0x50443888b1001e 0xdc000803b030e 0xcc00b80750026) (w 0x5c009839f0056 0x22e2006c001093a 0x424e800d002e 0x21ec01283e8801b)))))) (q (q (q (q (q (w 0x21ec2f28005004e 0x1e4a007c005004e 0x1d7c35a802f16fa 0xc1c2889711aa) (w 0x3c006889f1092 0x2c2001c005002e 0x3c2448001093a 0xa009c005002e)) (q (w 0x13dc00980570bca 0x3a001c0170002 0x2401887d909ea 0x15c001801d00a2) (w 0x2600b800109ee 0x1b8c36285711a25 0x13bc38f8165059a 0x22c42c88cb9079a))) (q (q (w 0xacc279889f10e2 0x3c00b800d0012 0x43c0444013800a 0x2b3c255401b801e) (w 0x175c35f861d0cc2 0xa463e83a30ba2 0x8540e18d0306f6 0x342d48007026e)) (q (w 0xc00084cd003a 0x1a840a54007800a 0x1b143338a31195a 0x8c37081130f72) (w 0xed423c89eb147a 0x6403a88711162 0x427b8057005e 0x5c22a8009001e)))) (q (q (q (w 0x840a94023801a 0x15b405a4021800a 0x34005861d0382 0x42668003003a) (w 0x3841e78042804b 0xfcc052827b007a 0x1ee401283530052 0x22c401189d50042)) (q (w 0xb4003803910e2 0x4c45480030036 0xacc2d4823f00ea 0x343bc8455003e) (w 0x13340178019113e 0x2400784f700ae 0x7e00280170002 0x15b408280110c3d))) (q (q (w 0xc00e89d7147a 0x46006845500ea 0x185c1a9856d02dd 0x441da89d50c36) (w 0x1de422a801f0a0a 0x6c01680070072 0x1d400988a90006 0x3415985a9047e)) (q (w 0x133401780190012 0x3c00084f700ae 0x340a008c005002e 0xd4c0148a31159a) (w 0x7e001801d001a 0x18dc20f86c11a25 0x23c41158a9b0226 0x2c3dc81c1008a))))) (q (q (w 0xe4008801f006a 0x22a400d802d000e 0xacc11f80750026 0x133401780190012) (w 0x16a400084f700ae 0xc00e800f001a 0x5c44f88711162 0x54002805d000a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h47 h52 h58 h63 h64 h106 h108 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4008,(R u1 Z3 1),(R u1 Z3 1)⟩,Z962,(R u101 Z1896 101),Z3178⟩,⟨⟨Z181,Z4128,Z181,Z181⟩,(R u21 Z1133 21),(R u108 (R u106 Z2156 106) 108),Z3505⟩,⟨(R u106 Z505 106),Z1341,(R u108 Z2478 108),Z3746⟩,⟨Z721,(R u32 Z1558 32),Z2794,Z3920⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1001,(R u101 Z1939 101),(R u63 (R u47 Z3231 47) 63)⟩,⟨⟨Z300,Z4146,Z300,Z300⟩,Z1182,(R u108 (R u106 Z2265 106) 108),Z3546⟩,⟨Z541,(R Z1393 u123 123),(R Z2593 u122 122),Z3816⟩,⟨Z805,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2842,Z3940⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4051,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1039,Z2011,Z3325⟩,⟨Z391,Z1220,(R Z2354 u42 42),Z3617⟩,⟨Z565,(R u85 Z1475 85),(R Z2646 u123 123),Z3863⟩,⟨Z883,(R u106 Z1756 106),Z2901,Z3963⟩⟩,⟨⟨⟨Z149,Z4088,Z149,Z149⟩,(R u21 Z1078 21),Z2052,Z3434⟩,⟨Z460,Z1288,(R u47 Z2383 47),Z3660⟩,⟨Z660,(R u32 Z1514 32),(R u37 (R u21 Z2710 21) 37),Z3895⟩,⟨Z929,(R Z1813 u100 100),(R u58 (R u57 Z2948 57) 58),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,(R u37 Z1906 37),Z3192⟩,⟨⟨(R Z193 u100 100),Z4133,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1143 21),Z2170,Z3512⟩,⟨Z515,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u121 Z2516 121),Z3760⟩,⟨Z752,(R u63 (R u32 Z1562 32) 63),Z2802,Z3924⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4034,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1014 u28 28) u52 52),(R u47 (R u37 Z1960 37) 47),Z3304⟩,⟨⟨Z334,Z4151,Z334,Z334⟩,(R u32 Z1193 32),(R u101 Z2322 101),Z3569⟩,⟨Z545,Z1428,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3825⟩,⟨Z812,(R u37 (R u1 Z1666 1) 37),Z2859,Z3945⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),Z3337⟩,⟨Z402,(R Z1229 u96 96),Z2365,Z3632⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u85 Z1487 85),Z2678,Z3873⟩,⟨Z898,Z1765,Z2908,Z3968⟩⟩,⟨⟨⟨Z155,Z4093,Z155,Z155⟩,(R u85 Z1104 85),(R Z2060 u100 100),Z3447⟩,⟨Z473,Z1317,(R u63 (R u47 Z2390 47) 63),Z3666⟩,⟨Z671,Z1532,(R u101 (R u85 Z2745 85) 101),Z3902⟩,⟨Z936,(R u36 Z1822 36),(R u58 (R u57 Z2955 57) 58),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,Z980,(R u37 Z1911 37),Z3199⟩,⟨⟨Z286,Z4137,Z286,Z286⟩,(R u85 Z1158 85),(R (R Z2222 u111 111) u123 123),Z3519⟩,⟨Z520,Z1372,(R (R Z2564 u49 49) u52 52),Z3764⟩,⟨Z762,Z1591,(R u63 Z2811 63),Z3931⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,(R u47 (R u37 Z1972 37) 47),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z344,Z4156,Z344,Z344⟩,(R u32 Z1199 32),Z2333,Z3577⟩,⟨Z550,Z1435,Z2627,Z3830⟩,⟨(R Z829 u96 96),(R u101 (R u65 Z1703 65) 101),(R (R Z2884 u52 52) u64 64),Z3953⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),(R u36 Z2028 36),Z3388⟩,⟨Z406,(R Z1234 u96 96),Z2369,Z3644⟩,⟨(R u108 Z611 108),Z1496,Z2686,Z3877⟩,⟨Z908,(R u36 Z1775 36),(R u121 Z2939 121),Z3974⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4097,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1109 85),(R u121 Z2102 121),Z3454⟩,⟨Z491,Z1326,(R u47 Z2395 47),Z3689⟩,⟨(R Z693 u16 16),Z1544,Z2766,Z3910⟩,⟨Z945,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u108 Z3098 108),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4025,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z985,(R u101 Z1934 101),(R Z3206 u122 122)⟩,⟨⟨Z290,Z4142,Z290,Z290⟩,(R u85 Z1168 85),(R u108 Z2255 108),Z3525⟩,⟨Z530,(R Z1389 u123 123),(R Z2588 u122 122),Z3787⟩,⟨(R Z774 u111 111),(R (R Z1603 u96 96) u127 127),(R u63 Z2824 63),Z3935⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4045,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1033,(R u101 Z1996 101),Z3319⟩,⟨⟨(R Z374 u16 16),Z4162,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1205,Z2345,Z3613⟩,⟨Z556,(R Z1446 u96 96),(R Z2641 u123 123),Z3858⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1725 36),Z2889,Z3958⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),Z2045,Z3417⟩,⟨(R u65 Z437 65),(R u121 Z1274 121),(R u106 Z2373 106),Z3653⟩,⟨Z645,(R u32 Z1504 32),(R Z2697 u100 100),Z3883⟩,⟨Z923,Z1809,(R u121 Z2943 121),Z3978⟩⟩,⟨⟨⟨Z173,Z4124,Z173,Z173⟩,Z1128,(R u108 (R u106 Z2145 106) 108),Z3495⟩,⟨(R u106 Z501 106),(R Z1337 u122 122),(R u47 Z2437 47),Z3721⟩,⟨Z706,(R Z1550 u96 96),Z2790,Z3915⟩,⟨Z956,(R u101 Z1890 101),(R u121 Z3150 121),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4009,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,(R u101 Z1898 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z189 u100 100),Z4129,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1140 21),(R u108 (R u106 Z2158 106) 108),Z3506⟩,⟨Z506,Z1358,(R u108 Z2479 108),Z3747⟩,⟨Z722,(R u32 Z1559 32),Z2796,Z3921⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1010 u28 28),(R u101 Z1941 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z322 u5 5),Z4148,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u32 Z1187 32),(R u108 (R Z2274 u100 100) 108),Z3563⟩,⟨Z542,Z1422,Z2594,Z3821⟩,⟨Z807,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2851,Z3942⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4052,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1040,(R u36 Z2016 36),Z3327⟩,⟨Z396,Z1221,(R u106 Z2356 106),Z3618⟩,⟨Z567,(R u85 Z1478 85),Z2674,Z3864⟩,⟨Z894,Z1757,Z2903,Z3964⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4089,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1081 21),Z2053,Z3436⟩,⟨Z462,Z1305,(R u63 (R u47 Z2385 47) 63),Z3661⟩,⟨(R Z668 u69 69),(R u32 Z1515 32),(R u37 (R u21 Z2716 21) 37),Z3898⟩,⟨Z930,(R Z1814 u100 100),(R u58 (R u57 Z2950 57) 58),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,Z971,(R u37 Z1907 37),Z3193⟩,⟨⟨Z247,Z4134,Z247,Z247⟩,Z1154,(R u47 Z2188 47),Z3514⟩,⟨Z516,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2537,Z3761⟩,⟨Z755,(R u63 (R u32 Z1563 32) 63),Z2803,Z3926⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1961 37),Z3307⟩,⟨⟨Z335,Z4152,Z335,Z335⟩,Z1195,(R Z2325 u111 111),Z3570⟩,⟨Z546,Z1429,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3826⟩,⟨Z816,(R u37 (R u1 Z1672 1) 37),(R (R Z2880 u52 52) u64 64),Z3948⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),(R u36 Z2023 36),Z3339⟩,⟨Z403,(R Z1230 u96 96),(R u106 Z2366 106),Z3635⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u85 Z1488 85),Z2680,Z3874⟩,⟨Z899,(R u36 Z1771 36),Z2909,Z3971⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4094,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1106 85),(R u121 (R u106 Z2093 106) 121),Z3449⟩,⟨Z476,Z1319,(R u47 Z2391 47),Z3668⟩,⟨Z688,Z1533,(R u101 (R u85 Z2746 85) 101),Z3904⟩,⟨Z941,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3052,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,(R u37 Z1913 37),Z3200⟩,⟨⟨Z287,Z4138,Z287,Z287⟩,(R u85 Z1159 85),(R u108 (R u106 Z2250 106) 108),Z3521⟩,⟨Z521,Z1373,Z2580,Z3776⟩,⟨Z771,Z1596,Z2812,Z3932⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1020,(R u101 Z1985 101),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z346,Z4157,Z346,Z346⟩,(R u32 Z1200 32),Z2339,Z3578⟩,⟨Z551,(R Z1441 u96 96),Z2630,Z3831⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),(R (R Z2885 u52 52) u64 64),Z3954⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u36 Z2029 36),Z3394⟩,⟨(R u1 Z408 1),(R u121 Z1265 121),Z2370,Z3645⟩,⟨Z612,Z1500,Z2688,Z3879⟩,⟨Z920,Z1785,(R u121 Z2940 121),Z3975⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4098,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1110 85),(R u121 Z2106 121),Z3456⟩,⟨(R u106 Z492 106),Z1328,(R u63 (R u47 Z2399 47) 63),Z3690⟩,⟨(R Z694 u16 16),Z1545,Z2767,Z3911⟩,⟨Z946,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z3100 u122 122) u123 123),Z3999⟩⟩⟩,⟨⟨⟨⟨Z35,Z4026,Z35,Z35⟩,Z988,(R u101 Z1936 101),(R Z3207 u122 122)⟩,⟨⟨Z291,Z4143,Z291,Z291⟩,(R u85 Z1170 85),(R u108 Z2259 108),Z3539⟩,⟨Z532,(R Z1390 u123 123),(R Z2589 u122 122),Z3789⟩,⟨(R Z775 u111 111),(R (R Z1604 u96 96) u127 127),Z2829,Z3936⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1036,(R u101 Z1997 101),Z3321⟩,⟨⟨(R Z377 u16 16),Z4163,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1214,Z2349,Z3614⟩,⟨Z557,Z1447,(R Z2642 u123 123),Z3860⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1728 36),Z2897,Z3959⟩⟩,⟨⟨⟨Z139,Z4085,Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),Z2046,Z3427⟩,⟨(R u65 Z443 65),(R u121 Z1277 121),(R u106 Z2374 106),Z3654⟩,⟨Z647,(R u32 Z1511 32),(R Z2698 u100 100),Z3884⟩,⟨Z924,Z1810,(R u121 Z2944 121),Z3979⟩⟩,⟨⟨⟨Z175,Z4125,Z175,Z175⟩,Z1129,(R u108 (R u106 Z2147 106) 108),Z3496⟩,⟨Z502,(R Z1338 u122 122),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3722⟩,⟨Z718,Z1553,Z2791,Z3916⟩,⟨Z957,(R u101 Z1891 101),(R Z3155 u127 127),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,(R u101 (R Z1904 u69 69) 101),Z3186⟩,⟨⟨(R Z191 u100 100),Z4130,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1141 21),(R u106 Z2161 106),Z3508⟩,⟨Z512,(R (R Z1362 u25 25) u28 28),(R u108 Z2480 108),Z3756⟩,⟨Z723,(R u63 (R u32 Z1560 32) 63),Z2797,Z3922⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4031,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1011 u28 28) u52 52),Z1957,Z3301⟩,⟨⟨(R Z326 u5 5),Z4149,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1189,(R u47 (R u37 Z2278 37) 47),Z3564⟩,⟨Z543,Z1423,Z2613,Z3823⟩,⟨Z808,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2856 u127 127),Z3943⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1041,(R u36 Z2017 36),Z3328⟩,⟨Z400,Z1224,(R u106 Z2361 106),Z3619⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u85 Z1481 85),Z2675,Z3866⟩,⟨Z896,(R u106 Z1758 106),Z2906,Z3965⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4090,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1085 21),Z2057,Z3437⟩,⟨Z470,(R (R Z1309 u25 25) u28 28),(R u47 Z2387 47),Z3663⟩,⟨(R Z669 u69 69),(R u32 Z1516 32),(R u101 (R u85 Z2736 85) 101),Z3900⟩,⟨Z932,(R Z1815 u100 100),(R u58 (R u57 Z2951 57) 58),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,Z972,(R u37 Z1908 37),Z3194⟩,⟨⟨Z262,Z4135,Z262,Z262⟩,(R u85 Z1156 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3515⟩,⟨Z518,(R (R Z1366 u28 28) u59 59),Z2541,Z3762⟩,⟨Z756,(R u63 Z1566 63),Z2804,Z3927⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1016,(R u37 Z1962 37),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z336,Z4154,Z336,Z336⟩,(R u32 Z1196 32),Z2329,Z3572⟩,⟨Z547,Z1430,(R (R Z2619 u52 52) u59 59),Z3828⟩,⟨Z818,(R u101 (R u65 Z1692 65) 101),(R (R Z2881 u52 52) u64 64),Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u36 Z2024 36),Z3341⟩,⟨Z404,(R Z1232 u96 96),(R u106 Z2367 106),Z3639⟩,⟨(R u108 Z598 108),(R u85 Z1490 85),Z2682,Z3875⟩,⟨Z901,(R u36 Z1773 36),Z2910,Z3972⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4095,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1107 85),(R u121 (R u106 Z2096 106) 121),Z3451⟩,⟨(R Z484 u42 42),Z1320,(R u63 (R u47 Z2392 47) 63),Z3670⟩,⟨Z690,Z1536,Z2753,Z3908⟩,⟨Z943,(R (R u36 Z1840 36) u44 44),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,Z1931,Z3204⟩,⟨⟨Z288,Z4139,Z288,Z288⟩,(R u85 Z1166 85),(R u108 (R u106 Z2252 106) 108),Z3522⟩,⟨Z522,Z1375,Z2583,Z3783⟩,⟨(R Z772 u111 111),(R (R Z1601 u96 96) u127 127),Z2813,Z3933⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R u101 Z1987 101),Z3317⟩,⟨⟨(R Z352 u69 69),Z4158,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1201,Z2343,Z3579⟩,⟨Z554,(R Z1443 u96 96),Z2636,Z3832⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,Z2887,Z3956⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u36 Z2030 36),Z3399⟩,⟨(R u1 Z417 1),(R u121 Z1268 121),Z2371,Z3649⟩,⟨Z618,(R u32 Z1501 32),Z2691,Z3880⟩,⟨Z921,Z1791,(R u121 Z2941 121),Z3976⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4099,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1111 85),(R u121 Z2109 121),Z3458⟩,⟨(R u106 Z495 106),Z1331,(R u63 (R u47 Z2401 47) 63),Z3716⟩,⟨(R Z697 u16 16),Z1546,Z2777,Z3913⟩,⟨Z953,(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4027,(R u1 Z36 1),(R u1 Z36 1)⟩,Z989,(R u101 Z1937 101),(R Z3209 u122 122)⟩,⟨⟨Z293,Z4144,Z293,Z293⟩,(R u85 Z1171 85),(R u108 (R u106 Z2261 106) 108),Z3540⟩,⟨Z538,(R Z1391 u123 123),(R Z2591 u122 122),Z3791⟩,⟨(R Z776 u111 111),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2838,Z3937⟩⟩,⟨⟨⟨Z87,Z4047,Z87,Z87⟩,Z1037,(R u101 Z2000 101),Z3322⟩,⟨⟨(R Z378 u16 16),Z4165,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1215,(R Z2350 u42 42),Z3615⟩,⟨Z558,(R u21 Z1449 21),(R Z2644 u123 123),Z3861⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1737 u42 42),Z2898,Z3961⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,Z1076,Z2047,Z3432⟩,⟨Z455,(R u121 Z1280 121),Z2375,Z3656⟩,⟨Z648,(R u32 Z1512 32),(R Z2699 u100 100),Z3885⟩,⟨Z925,Z1811,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3981⟩⟩,⟨⟨⟨Z178,Z4126,Z178,Z178⟩,(R u21 Z1130 21),(R u106 Z2152 106),Z3500⟩,⟨(R u106 Z503 106),(R Z1339 u122 122),(R u108 Z2472 108),Z3724⟩,⟨Z719,(R u32 Z1554 32),Z2792,Z3918⟩,⟨Z959,(R u101 Z1894 101),Z3158,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,Z1905,Z3188⟩,⟨⟨(R Z192 u100 100),Z4131,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1142 21),(R (R u106 Z2168 106) u122 122),Z3510⟩,⟨Z513,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2485 u111 111),Z3758⟩,⟨Z724,(R u32 Z1561 32),Z2798,Z3923⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4032,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1959 37),Z3302⟩,⟨⟨Z331,Z4150,Z331,Z331⟩,(R u32 Z1191 32),(R u101 Z2310 101),Z3566⟩,⟨Z544,Z1424,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3824⟩,⟨Z810,Z1659,(R Z2858 u127 127),Z3944⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),Z2019,Z3335⟩,⟨Z401,Z1227,(R u106 Z2362 106),Z3620⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1482 85),Z2677,Z3868⟩,⟨Z897,(R Z1761 u100 100),Z2907,Z3967⟩⟩,⟨⟨⟨Z152,Z4092,Z152,Z152⟩,(R u85 Z1103 85),(R Z2058 u100 100),Z3439⟩,⟨Z471,Z1315,(R u63 (R u47 Z2388 47) 63),Z3665⟩,⟨(R Z670 u69 69),Z1525,(R u101 (R u85 Z2742 85) 101),Z3901⟩,⟨Z934,(R u36 Z1819 36),(R u58 (R u57 Z2953 57) 58),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,Z979,(R u37 Z1910 37),Z3198⟩,⟨⟨Z284,Z4136,Z284,Z284⟩,(R u85 Z1157 85),(R u108 Z2205 108),Z3517⟩,⟨Z519,Z1369,Z2560,Z3763⟩,⟨Z761,(R u63 Z1571 63),Z2806,Z3930⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1017,(R u47 (R u37 Z1969 37) 47),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z343,Z4155,Z343,Z343⟩,(R u32 Z1197 32),Z2332,Z3575⟩,⟨Z548,Z1434,Z2626,Z3829⟩,⟨(R Z826 u96 96),(R u101 (R u65 Z1698 65) 101),(R Z2883 u64 64),Z3952⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),Z2025,Z3384⟩,⟨Z405,(R Z1233 u96 96),(R u106 Z2368 106),Z3641⟩,⟨(R u108 Z600 108),(R u85 Z1493 85),Z2684,Z3876⟩,⟨Z906,(R u36 Z1774 36),Z2911,Z3973⟩⟩,⟨⟨⟨Z158,Z4096,Z158,Z158⟩,(R u85 Z1108 85),(R u121 (R u106 Z2100 106) 121),Z3452⟩,⟨Z488,Z1325,(R u63 (R u47 Z2394 47) 63),Z3677⟩,⟨(R Z692 u16 16),Z1543,Z2765,Z3909⟩,⟨Z944,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u108 Z3097 108),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4024,(R u65 Z32 65),(R u65 Z32 65)⟩,Z983,(R u101 Z1932 101),(R Z3205 u122 122)⟩,⟨⟨Z289,Z4141,Z289,Z289⟩,(R u85 Z1167 85),(R u108 (R u106 Z2253 106) 108),Z3524⟩,⟨Z528,Z1384,Z2586,Z3784⟩,⟨(R Z773 u111 111),(R (R Z1602 u96 96) u127 127),(R u63 Z2815 63),Z3934⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,(R u101 Z1988 101),Z3318⟩,⟨⟨Z353,Z4159,Z353,Z353⟩,(R u32 Z1202 32),Z2344,Z3602⟩,⟨Z555,(R Z1445 u96 96),Z2639,Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1724 36),Z2888,Z3957⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),Z2035,Z3415⟩,⟨(R u65 Z434 65),(R u121 Z1271 121),(R u106 Z2372 106),Z3652⟩,⟨(R Z644 u5 5),(R u32 Z1503 32),(R Z2696 u100 100),Z3881⟩,⟨Z922,Z1808,(R u121 Z2942 121),Z3977⟩⟩,⟨⟨⟨Z172,Z4100,Z172,Z172⟩,(R u85 Z1112 85),(R u108 (R u106 Z2144 106) 108),Z3488⟩,⟨Z499,(R Z1336 u122 122),Z2435,Z3719⟩,⟨Z703,(R Z1547 u96 96),Z2778,Z3914⟩,⟨Z954,(R u101 Z1889 101),(R u121 Z3138 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4028,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,(R u101 Z1938 101),(R Z3210 u122 122)⟩,⟨⟨(R Z298 u69 69),Z4145,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1180,(R u108 (R u106 Z2262 106) 108),Z3545⟩,⟨Z539,(R Z1392 u123 123),(R Z2592 u122 122),Z3792⟩,⟨Z804,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2839,Z3938⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z1038,(R Z2009 u111 111),Z3323⟩,⟨(R Z379 u16 16),Z1218,(R Z2351 u42 42),Z3616⟩,⟨Z560,(R u21 Z1461 21),(R Z2645 u123 123),Z3862⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1755 106),Z2900,Z3962⟩⟩,⟨⟨⟨Z146,Z4087,Z146,Z146⟩,(R u21 Z1077 21),Z2051,Z3433⟩,⟨Z459,Z1282,Z2379,Z3658⟩,⟨Z657,(R u32 Z1513 32),Z2700,Z3886⟩,⟨Z927,(R Z1812 u100 100),(R u58 (R u57 Z2947 57) 58),Z3982⟩⟩,⟨⟨⟨Z179,Z4127,Z179,Z179⟩,(R u21 Z1131 21),(R u108 (R u106 Z2154 106) 108),Z3501⟩,⟨(R u106 Z504 106),(R Z1340 u122 122),(R u108 Z2474 108),Z3742⟩,⟨Z720,(R u63 (R u32 Z1557 32) 63),Z2793,Z3919⟩,⟨Z960,(R u101 Z1895 101),(R u58 Z3177 58),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1864857 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 15906513101) (lf 3277077) (lf 141838207991812)) (node (lf 47832446984199) (lf 15101272217) (lf 105563585773596) (lf 47832446984199)) (node (lf 1900680) (lf 55531981545509) (lf 1900680) (lf 1900680)) (node (lf 105565801316508) (lf 141303419347177) (lf 105565801316508) (lf 105565801316508))) (node (node (lf 10268844169) (lf 1712209) (lf 3227973) (lf 10268844169)) (node (lf 972865490711134356) (lf 123709890978005) (lf 2080894) (lf 972865490711134356)) (node (lf 35737416622097) (lf 468430992672604198) (lf 35737416622097) (lf 35737416622097)) (node (lf 12886466742) (lf 17114783975) (lf 12886466742) (lf 12886466742))) (node (node (lf 46730922074131) (lf 5839151123) (lf 3293533) (lf 46730922074131)) (node (lf 1318945) (lf 6510338135) (lf 123158187999296) (lf 1318945)) (node (lf 33538661834789) (lf 16175145189) (lf 33538661834789) (lf 33538661834789)) (node (lf 14295867589) (lf 140753327849660) (lf 14295867589) (lf 14295867589))) (node (node (lf 98966516727957) (lf 51682885648406) (lf 100065222246416) (lf 98966516727957)) (node (lf 106113677893785) (lf 1843297) (lf 106113677893785) (lf 106113677893785)) (node (lf 12752183446) (lf 62129856897103) (lf 12752183446) (lf 12752183446)) (node (lf 1044953874094915720) (lf 17248952513) (lf 1044953874094915720) (lf 1044953874094915720)))) (node (node (node (lf 2483200005) (lf 1695823) (lf 3211559) (lf 2483200005)) (node (lf 14362787991) (lf 8255152219) (lf 126454307012636) (lf 14362787991)) (node (lf 3288703013) (lf 468429893160960036) (lf 3288703013) (lf 3288703013)) (node (lf 69823350956091) (lf 9445818463007429755056) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 112710479126669) (lf 62128917192721) (lf 3293511) (lf 112710479126669)) (node (lf 10404369013426366930962) (lf 15101305045) (lf 125356405981236) (lf 10404369013426366930962)) (node (lf 62126769446929) (lf 135255501365446) (lf 62126769446929) (lf 62126769446929)) (node (lf 35738289143840) (lf 16577781943) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 29138736029701) (lf 1744981) (lf 3309933) (lf 29138736029701)) (node (lf 2214797329) (lf 6376087639) (lf 139650862661696) (lf 2214797329)) (node (lf 29140413874196) (lf 1941613) (lf 29140413874196) (lf 29140413874196)) (node (lf 1630279) (lf 69827176415294) (lf 1630279) (lf 1630279))) (node (node (lf 1677910035) (lf 8191327264458147414166) (lf 1245208) (lf 1677910035)) (node (lf 123705863905425) (lf 436900847076114464) (lf 123705863905425) (lf 123705863905425)) (node (lf 135252682399894) (lf 13503521126143398363182) (lf 135252682399894) (lf 135252682399894)) (node (lf 1695949) (lf 3162371) (lf 1695949) (lf 1695949)))) (node (node (node (lf 2617319431) (lf 6375989319) (lf 3195179) (lf 2617319431)) (node (lf 17593863946260) (lf 53332555817045) (lf 1490998) (lf 17593863946260)) (node (lf 7315365933) (lf 15571132612) (lf 7315365933) (lf 7315365933)) (node (lf 4362592303) (lf 811091) (lf 4362592303) (lf 4362592303))) (node (node (lf 6493974569610265067656) (lf 15101206733) (lf 3244363) (lf 6493974569610265067656)) (node (lf 51131384569883) (lf 14832804045) (lf 105565330604086) (lf 51131384569883)) (node (lf 16174817457) (lf 7047274597) (lf 16174817457) (lf 16174817457)) (node (lf 106115691323553) (lf 8523833403) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 46731190509573) (lf 50583239688212) (lf 3342703) (lf 46731190509573)) (node (lf 6510092321) (lf 123710025195735) (lf 125359358771296) (lf 6510092321)) (node (lf 1482900) (lf 1639370194458083372) (lf 1482900) (lf 1482900)) (node (lf 1468229558850871302) (lf 9445881521099734106302) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 5838675991) (lf 14564384981) (lf 123155503644696) (lf 5838675991)) (node (lf 1315106069726666756) (lf 9445746397716005191888) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 33539064504349) (lf 131957436235982) (lf 33539064504349) (lf 33539064504349)) (node (lf 5436448837) (lf 3252619) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 4765048839) (lf 16040730831) (lf 3211569) (lf 4765048839)) (node (lf 88520954929301) (lf 53332555702301) (lf 1835104) (lf 88520954929301)) (node (lf 4228243495) (lf 56631493189671) (lf 4228243495) (lf 4228243495)) (node (lf 8523341883) (lf 2056439) (lf 8523341883) (lf 8523341883))) (node (node (lf 3025491222364862709779) (lf 5839167571) (lf 3178833) (lf 3025491222364862709779)) (node (lf 8117414157133615939724) (lf 53332690034775) (lf 126456051843126) (lf 8117414157133615939724)) (node (lf 3557187603) (lf 15638257893) (lf 3557187603) (lf 3557187603)) (node (lf 46734412128261) (lf 17249034429) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 99516339658901) (lf 990909030104334484) (lf 3342715) (lf 99516339658901)) (node (lf 53328528744465) (lf 140202833862863) (lf 131956697071716) (lf 53328528744465)) (node (lf 34088551858214) (lf 15906676941) (lf 34088551858214) (lf 34088551858214)) (node (lf 127008023109831) (lf 17249067201) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 5838659603) (lf 14564384921) (lf 139648178307096) (lf 5838659603)) (node (lf 1324114368627269638) (lf 9445746397715736690848) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 33538661785629) (lf 508967238281003088) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315497029) (lf 3350935) (lf 7315497029) (lf 7315497029))))) (node (node (node (node (lf 1409359877) (lf 14832738501) (lf 3326235) (lf 1409359877)) (node (lf 118209782161559) (lf 1008925627905638552) (lf 116558702215196) (lf 118209782161559)) (node (lf 15570698376) (lf 57731139018789) (lf 15570698376) (lf 15570698376)) (node (lf 1564735) (lf 141303419347153) (lf 1564735) (lf 1564735))) (node (node (lf 10268844169) (lf 62128917192783) (lf 3342661) (lf 10268844169)) (node (lf 972861642219094152) (lf 15101305051) (lf 100067638165556) (lf 972861642219094152)) (node (lf 62126769446959) (lf 1108016365787996358) (lf 62126769446959) (lf 62126769446959)) (node (lf 1581121) (lf 17114783959) (lf 1581121) (lf 1581121))) (node (node (lf 46732801122323) (lf 14430150867) (lf 3342685) (lf 46732801122323)) (node (lf 2214830105) (lf 69825498701903) (lf 125357211287616) (lf 2214830105)) (node (lf 33538661720085) (lf 16175145189) (lf 33538661720085) (lf 33538661720085)) (node (lf 15369609413) (lf 2089087) (lf 15369609413) (lf 15369609413))) (node (node (lf 116558702772373) (lf 47834259308566) (lf 131951059927056) (lf 116558702772373)) (node (lf 123705863938201) (lf 53332690051153) (lf 123705863938201) (lf 123705863938201)) (node (lf 16510337207) (lf 62129856897071) (lf 16510337207) (lf 16510337207)) (node (lf 1044953874766020744) (lf 17248821441) (lf 1044953874766020744) (lf 1044953874766020744)))) (node (node (node (lf 4630683653) (lf 5436465223) (lf 3227943) (lf 4630683653)) (node (lf 1253401) (lf 6376087635) (lf 131951865233436) (lf 1253401)) (node (lf 7315267629) (lf 486444291670442020) (lf 7315267629) (lf 7315267629)) (node (lf 35738356211759) (lf 1007715) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 13691388045) (lf 12396716465226540220432) (lf 3342663) (lf 13691388045)) (node (lf 1278107) (lf 123709890928797) (lf 126455917625396) (lf 1278107)) (node (lf 11215908654132681342992) (lf 135255904018630) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 292768064666468384) (lf 16577650871) (lf 292768064666468384) (lf 292768064666468384))) (node (node (lf 46730922074117) (lf 50583239802948) (lf 3342701) (lf 46730922074117)) (node (lf 4362346521) (lf 69825364418639) (lf 131955623329876) (lf 4362346521)) (node (lf 32988905898004) (lf 62129722662989) (lf 32988905898004) (lf 32988905898004)) (node (lf 56630687948871) (lf 69826371108926) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 30238247673875) (lf 9076798002144061571222) (lf 98966247473176) (lf 30238247673875)) (node (lf 123708011454617) (lf 53332622934048) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228358203) (lf 13503584176538181550126) (lf 4228358203) (lf 4228358203)) (node (lf 1794253) (lf 3187075) (lf 1794253) (lf 1794253)))) (node (node (node (lf 4764803079) (lf 7449731143) (lf 3244331) (lf 4764803079)) (node (lf 13745371906056) (lf 53332555816989) (lf 1572928) (lf 13745371906056)) (node (lf 3288719399) (lf 15839568068) (lf 3288719399) (lf 3288719399)) (node (lf 69823350956079) (lf 811059) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 7674638256168252850312) (lf 16175079633) (lf 3260747) (lf 7674638256168252850312)) (node (lf 103914654638235) (lf 14832803997) (lf 116560447045686) (lf 103914654638235)) (node (lf 16174686353) (lf 7584161895) (lf 16174686353) (lf 16174686353)) (node (lf 1153027620231151776) (lf 1702429936633724986) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 46732801187861) (lf 990910679573217476) (lf 3252619) (lf 46732801187861)) (node (lf 35736342732825) (lf 140202833862875) (lf 131956428636256) (lf 35736342732825)) (node (lf 12617949332) (lf 16175177957) (lf 12617949332) (lf 12617949332)) (node (lf 14430101703) (lf 9445881521099733975230) (lf 14430101703) (lf 14430101703))) (node (node (lf 30238247673863) (lf 119311441764505) (lf 125354526933016) (lf 30238247673863)) (node (lf 56628540203047) (lf 8302034753247350751392) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738221977645) (lf 139654084813006) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241787981) (lf 3260675) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 1122313) (lf 14966972615) (lf 3244337) (lf 1122313)) (node (lf 119307280507029) (lf 51132995575837) (lf 1867876) (lf 119307280507029)) (node (lf 7449468967) (lf 61029808136231) (lf 7449468967) (lf 7449468967)) (node (lf 4228309039) (lf 2023635) (lf 4228309039) (lf 4228309039))) (node (node (lf 1220629) (lf 6107603027) (lf 3211601) (lf 1220629)) (node (lf 8117414157133615890572) (lf 69825498701915) (lf 131953610063926) (lf 8117414157133615890572)) (node (lf 3959873587) (lf 16175145191) (lf 3959873587) (lf 3959873587)) (node (lf 55531042021381) (lf 140754267504860) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 117108525703317) (lf 990910679573102740) (lf 85771570872336) (lf 117108525703317)) (node (lf 53330676293657) (lf 140202699612375) (lf 131956831289446) (lf 53330676293657)) (node (lf 34088551858198) (lf 131957302001868) (lf 34088551858198) (lf 34088551858198)) (node (lf 126458200178887) (lf 141304358904033) (lf 126458200178887) (lf 126458200178887))) (node (node (lf 47832446984211) (lf 15101272277) (lf 1277980) (lf 47832446984211)) (node (lf 1441928) (lf 9445746396616225063072) (lf 1441928) (lf 1441928)) (node (lf 12953559221) (lf 508967238281003056) (lf 12953559221) (lf 12953559221)) (node (lf 7315628109) (lf 3178761) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 2483101701) (lf 15906480325) (lf 3178789) (lf 2483101701)) (node (lf 12215058583) (lf 6376104027) (lf 123155772080156) (lf 12215058583)) (node (lf 385069) (lf 486445941139456068) (lf 385069) (lf 385069)) (node (lf 35738356244535) (lf 9445818464107210014928) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1187977) (lf 62128917192781) (lf 3211591) (lf 1187977)) (node (lf 972865490711134344) (lf 14832853205) (lf 105565196386356) (lf 972865490711134344)) (node (lf 35737416605713) (lf 135255904026855) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738221944865) (lf 17114783927) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 29139004497941) (lf 14698586323) (lf 3318163) (lf 29139004497941)) (node (lf 4362346525) (lf 8523620447) (lf 126456722931776) (lf 4362346525)) (node (lf 32988906012708) (lf 1908965) (lf 32988906012708) (lf 32988906012708)) (node (lf 15369674949) (lf 69827176546398) (lf 15369674949) (lf 15369674949))) (node (node (lf 116560313417877) (lf 51682885550102) (lf 139647641436176) (lf 116560313417877)) (node (lf 123705863938193) (lf 53332689952801) (lf 123705863938193) (lf 123705863938193)) (node (lf 135252682399894) (lf 69826438291535) (lf 135252682399894) (lf 135252682399894)) (node (lf 1044953874766004360) (lf 141303419248833) (lf 1044953874766004360) (lf 1044953874766004360)))) (node (node (node (lf 4630814725) (lf 6376005711) (lf 3309863) (lf 4630814725)) (node (lf 18143619768341) (lf 9224371956933029675162) (lf 139648446742556) (lf 18143619768341)) (node (lf 4094009381) (lf 129757943210180) (lf 4094009381) (lf 4094009381)) (node (lf 4362592311) (lf 1007699) (lf 4362592311) (lf 4362592311))) (node (node (lf 1687695) (lf 15101206735) (lf 3162443) (lf 1687695)) (node (lf 1786011) (lf 15101305037) (lf 131953475846196) (lf 1786011)) (node (lf 11216124826914795126800) (lf 1908841) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 35738289045536) (lf 2056315) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 46732801155093) (lf 50583239802900) (lf 3285391) (lf 46732801155093)) (node (lf 6509830169) (lf 6376054863) (lf 139652204838996) (lf 6509830169)) (node (lf 1540277) (lf 62129722662957) (lf 1540277) (lf 1540277)) (node (lf 56630687883271) (lf 572024230268092478) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 47830433718291) (lf 9076798002144061472918) (lf 100065759117336) (lf 47830433718291)) (node (lf 55528894341157) (lf 53332622835744) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548349) (lf 140203907735783) (lf 1548349) (lf 1548349)) (node (lf 14631420108) (lf 3195139) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 2617434119) (lf 7449862223) (lf 3309867) (lf 2617434119)) (node (lf 17593863946248) (lf 53332555767885) (lf 1736788) (lf 17593863946248)) (node (lf 4228259887) (lf 129757943210180) (lf 4228259887) (lf 4228259887)) (node (lf 8523358271) (lf 679987) (lf 8523358271) (lf 8523358271))) (node (node (lf 7674638256168252833928) (lf 15101206673) (lf 3293515) (lf 7674638256168252833928)) (node (lf 103914654638229) (lf 14832738461) (lf 123157516910646) (lf 103914654638229)) (node (lf 3691421747) (lf 7584161893) (lf 3691421747) (lf 3691421747)) (node (lf 1613893) (lf 2089211) (lf 1613893) (lf 1613893))) (node (node (lf 46732801122309) (lf 990910679573217428) (lf 3187075) (lf 46732801122309)) (node (lf 53328528777241) (lf 123710025162959) (lf 139653010145376) (lf 53328528777241)) (node (lf 12617949332) (lf 132507057823949) (lf 12617949332) (lf 12617949332)) (node (lf 15503843527) (lf 17249067249) (lf 15503843527) (lf 15503843527))) (node (node (lf 47830433718279) (lf 15101272279) (lf 126454038577176) (lf 47830433718279)) (node (lf 56628540137479) (lf 9445746397716005191840) (lf 56628540137479) (lf 56628540137479)) (node (lf 35738221977629) (lf 139654017630414) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315529805) (lf 3293443) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 13745036271621) (lf 16040714439) (lf 3350935) (lf 13745036271621)) (node (lf 720660063086346376) (lf 12839366271999406604316) (lf 1884262) (lf 720660063086346376)) (node (lf 7449600047) (lf 495453140528414790) (lf 7449600047) (lf 7449600047)) (node (lf 8523341879) (lf 2056403) (lf 8523341879) (lf 8523341879))) (node (node (lf 15944596496403) (lf 5704933395) (lf 3178845) (lf 15944596496403)) (node (lf 6375858209) (lf 53332690001999) (lf 139650191573046) (lf 6375858209)) (node (lf 3691405331) (lf 16175145191) (lf 3691405331) (lf 3691405331)) (node (lf 1459212463857246212) (lf 140754267373756) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 117110136316053) (lf 1761367) (lf 1179664) (lf 117110136316053)) (node (lf 53330676293649) (lf 140202699579599) (lf 139653412798566) (lf 53330676293649)) (node (lf 30239925518358) (lf 1957999) (lf 30239925518358) (lf 30239925518358)) (node (lf 14564253893) (lf 141304358772929) (lf 14564253893) (lf 14564253893))) (node (node (lf 5838659591) (lf 123709622493337) (lf 98966515908636) (lf 5838659591)) (node (lf 1900720) (lf 6913040483) (lf 1900720) (lf 1900720)) (node (lf 12953559197) (lf 508967238012370992) (lf 12953559197) (lf 12953559197)) (node (lf 14027432133) (lf 3211529) (lf 14027432133) (lf 14027432133))))) (node (node (node (node (lf 4630585349) (lf 15906480269) (lf 3227941) (lf 4630585349)) (node (lf 14362542231) (lf 6241869907) (lf 125354795368476) (lf 14362542231)) (node (lf 163831125229612) (lf 486445941139456036) (lf 163831125229612) (lf 163831125229612)) (node (lf 4362592315) (lf 9445818464107210014896) (lf 4362592315) (lf 4362592315))) (node (node (lf 1253513) (lf 53331750395921) (lf 3227975) (lf 1253513)) (node (lf 972865490711117960) (lf 123709890928845) (lf 123157382692916) (lf 972865490711117960)) (node (lf 62126769446957) (lf 130857454854342) (lf 62126769446957) (lf 62126769446957)) (node (lf 35738289143856) (lf 16577781975) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 46731190542357) (lf 14698602707) (lf 3178861) (lf 46731190542357)) (node (lf 6509830173) (lf 69825364451415) (lf 131954281152576) (lf 6509830173)) (node (lf 32988906012692) (lf 1974505) (lf 32988906012692) (lf 32988906012692)) (node (lf 125358554316997) (lf 69827176546366) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 1237015) (lf 9076798002144061571270) (lf 85772107743256) (lf 1237015)) (node (lf 123708011454621) (lf 53332622934096) (lf 123708011454621) (lf 123708011454621)) (node (lf 16510279830) (lf 69826438291503) (lf 16510279830) (lf 16510279830)) (node (lf 181425459019852) (lf 1157564758318907584) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 1543577607) (lf 7449747535) (lf 3162411) (lf 1543577607)) (node (lf 13745439023113) (lf 1810525) (lf 1474612) (lf 13745439023113)) (node (lf 7315234853) (lf 15839592677) (lf 7315234853) (lf 7315234853)) (node (lf 69823350956087) (lf 1007667) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 44533509398543) (lf 132506252353743) (lf 3195211) (lf 44533509398543)) (node (lf 1286173) (lf 15101304989) (lf 139650057355316) (lf 1286173)) (node (lf 12953460881) (lf 62129454243941) (lf 12953460881) (lf 12953460881)) (node (lf 35738154827808) (lf 8523833435) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 29139004465157) (lf 46734747664404) (lf 3309935) (lf 29139004465157)) (node (lf 4362346513) (lf 8523604055) (lf 139652339056726) (lf 4362346513)) (node (lf 12617949332) (lf 1639371844329504812) (lf 12617949332) (lf 12617949332)) (node (lf 1468220762757849094) (lf 9445881521099734106334) (lf 1468220762757849094) (lf 1468220762757849094))) (node (node (lf 3691192343) (lf 123709622509781) (lf 105563317338136) (lf 3691192343)) (node (lf 55528894275589) (lf 53332488618016) (lf 55528894275589) (lf 55528894275589)) (node (lf 35738222026805) (lf 140203907735759) (lf 35738222026805) (lf 35738222026805)) (node (lf 1679437) (lf 3227907) (lf 1679437) (lf 1679437)))) (node (node (node (lf 4764917767) (lf 14966989007) (lf 3326251) (lf 4764917767)) (node (lf 17593863929864) (lf 53332555767837) (lf 1753174) (lf 17593863929864)) (node (lf 7449485359) (lf 1892455) (lf 7449485359) (lf 7449485359)) (node (lf 4228341815) (lf 67076786634802) (lf 4228341815) (lf 4228341815))) (node (node (lf 1543675923) (lf 1728595) (lf 3342667) (lf 1543675923)) (node (lf 121506572181645) (lf 1826911) (lf 125356540198966) (lf 121506572181645)) (node (lf 3959857203) (lf 15638257893) (lf 3959857203) (lf 3959857203)) (node (lf 55531042086981) (lf 2056411) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 83418980840616371454885892) (lf 972894631594852500) (lf 3219847) (lf 83418980840616371454885892)) (node (lf 53330676293661) (lf 140202833862871) (lf 126459138850916) (lf 53330676293661)) (node (lf 1499191) (lf 16175177933) (lf 1499191) (lf 1499191)) (node (lf 15503909063) (lf 17249067233) (lf 15503909063) (lf 15503909063))) (node (node (lf 47832447000599) (lf 123709622509721) (lf 131951596797976) (lf 47832447000599)) (node (lf 1324087980348203014) (lf 9445746397716005126304) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 35738221912093) (lf 1974385) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241755205) (lf 3326211) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 1188959098322862084) (lf 16040845519) (lf 3178821) (lf 1188959098322862084)) (node (lf 7969714099905612644488) (lf 12839352759550854397980) (lf 1966192) (lf 7969714099905612644488)) (node (lf 1450033) (lf 495453140528414758) (lf 1450033) (lf 1450033)) (node (lf 140200686117047) (lf 16779231442) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 29138736029715) (lf 6107619411) (lf 3277149) (lf 29138736029715)) (node (lf 423372451980984334) (lf 69825498701911) (lf 116561118134336) (lf 423372451980984334)) (node (lf 1482805) (lf 1908967) (lf 1482805) (lf 1482805)) (node (lf 1459221259950268420) (lf 137454792966332) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 117110136348821) (lf 51682885648454) (lf 98965710602256) (lf 117110136348821)) (node (lf 88521223381137) (lf 1144036915530088654) (lf 139654083887216) (lf 88521223381137)) (node (lf 34088551759894) (lf 69826572574823) (lf 34088551759894) (lf 34088551759894)) (node (lf 1044953874766020804) (lf 17248952545) (lf 1044953874766020804) (lf 1044953874766020804))) (node (node (lf 5838921751) (lf 14564368537) (lf 100066027552796) (lf 5838921751)) (node (lf 15570698376) (lf 1876069) (lf 15570698376) (lf 15570698376)) (node (lf 12685058205) (lf 508966138500743216) (lf 12685058205) (lf 12685058205)) (node (lf 14832771277) (lf 3326217) (lf 14832771277) (lf 14832771277))))))
set_option maxRecDepth 65536 in
private def p1864857 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1386062818d0351 0x138e0e582bd04bd 0x139625c83330975 0xf22273c23904c1) (w 0xf7417d44e9871a 0x13b6160826489d7 0x99a277c04d028d 0x3c2278c3a305ba)) (q (w 0x41f483eb080a 0x13d603b809089e7 0x98227bc35f078d 0xe7412a44f9872a) (w 0x4d40ad44fb8776 0xeea27fc07f09fb 0xe8c1354501876a 0x141616782608a07))) (q (q (w 0x9b2283c23900fe 0x74c134c2690736 0x1c4276426d85aa 0x142617e831c89db) (w 0x142e1da83d90779 0xef2286c3530a01 0x5ec285450f876a 0x144e199837c8a23)) (q (w 0x14560eb83a70651 0x94a28bc38d0789 0x8e412745198382 0x147613f84b28a37) (w 0x143a28fc18f0791 0x4d40a4452187ae 0x149611982fa8a47 0x79c20a84450869)))) (q (q (q (w 0xfe420b4527820e 0xe940b24417820e 0x14ae0bf83bc8a53 0x952296c35f0795) (w 0xd5c1e0452f8566 0xcd42394531856a 0x5fc0a7453388ee 0x129c07584a48a6b)) (q (w 0x14e61d783c88a6f 0x127a29dc3b70519 0xbc229ec101068e 0xe940b3453f855a) (w 0x105620a81068a83 0x9822a1c2af0a55 0xeac0b3454589d2 0x4c408145478922))) (q (q (w 0x6340d34103868e 0x152e0e283108a93 0x6b22a6c2c104bd 0x1546068854f832a) (w 0xfba2a9c3b5079d 0x4209855588a6 0x42aa84308aaf 0x4d40a2455583ce)) (q (w 0x156e22984308ab3 0x5622aec2bf04bd 0xb141e4455f826a 0xfe41fb4561832a) (w 0x60c1d683c887ef 0x158e0c7855e87f3 0xbaa2b2c3b7073d 0xb4019456781b6))))) (q (q (q (q (w 0x11f6023847c8ad3 0xfbe1f883ef0001 0x41a1f8c2390499 0x104c08345578aae) (w 0x10c621881e68827 0x11f22b5c0470915 0xe3c28f447d809a 0x15b61c783c88a3f)) (q (w 0xfa61f583e90001 0x9921f5c29705d5 0xec048456f80ce 0x15ce0c6815e8ae3) (w 0x133a2bac3b507a1 0xb0417645778582 0x15ee0c6855e8af3 0x98a2bec027014d))) (q (q (w 0x344175457f80ce 0xb3c0ca83c88b03 0x16161c983068b07 0xf3618e838b0799) (w 0xf12230c0c908c1 0xb54133458786be 0x91c16882668b13 0x67c16b83d28b17)) (q (w 0x8741b9458d8756 0xd941b38526843b 0xab411882fa86e7 0x163e04185468463) (w 0x58e1d2819f02c5 0x16322c8c35d0645 0xb3c27343dd87ba 0x164e1d3832a8b1b)))) (q (q (q (w 0xc921fbc3f70001 0xbf418f45958742 0xf2c0c181608b2f 0xdee1af837a82c3) (w 0x9522c7c1570b1d 0x7242c845998552 0x79c2ad84208b23 0x9d41364421837e)) (q (w 0x156e03f857284db 0x21fac3f50001 0xfcc00043ed87da 0xfce20781068003) (w 0x79a083c411020d 0x10bc0f3440f885a 0x10b621981e68823 0x79a217c43503cd))) (q (q (w 0x11641d941e7886e 0xfce22a83f28767 0xfb2207c455081d 0x115c08343ed88ae) (w 0x104622b8410820f 0x102a203c453080d 0x114c213440b88a6 0x62268000884f)) (q (w 0x10a2216c44d0859 0x11142204429888a 0xfd622283f48867 0x100a217c445085d) (w 0x10741ff4403883a 0x10760c684fe87ff 0x4e609c81370aad 0x10d60c6807f02b5)))))) (q (q (q (q (q (w 0x58221bc3a90651 0x8141ad416186be 0xaa4220c4fb04b6 0x11360ce84fe888b) (w 0x6a2229c135028d 0x5d40d74455832a 0x11661a381e288af 0x5d422a44fb8466)) (q (w 0x6540c684bc8aaf 0x166e09481ac8ae7 0x167625683350951 0x167e198833509b5) (w 0xbc22d0c35b0775 0xc92117c2d9045e 0xacc1e045a386da 0x95e13882568b4b))) (q (q (w 0x8f611e823b0aa9 0xfba2d3c3b507a5 0xaec29c45a980d6 0x88c11281e68a73) (w 0x16b61a583788b57 0xd46217844906a1 0x1ac09ec13d02b5 0x1126148824a80d7)) (q (w 0x2422d7c2bb05d5 0x1002034c04100d2 0xa4c2d740018002 0x67416283ca8803) (w 0x13c60e984f08b5f 0xc722d8c2b10a31 0x5622d9c2fd06be 0xf642d3438f871e)))) (q (q (q (w 0x16de11282ee8b6b 0x16a20ccc1990791 0x1bc0ad407380e6 0x16e613882548b53) (w 0x16ee08a8117078d 0x16f608a81170795 0x16fe2078447069d 0x454089838f0b75)) (q (w 0x8ac2078438871f 0xe9c0eb82668873 0x1706085834e8b77 0x2c0de83f70845) (w 0x108e1ea8552837b 0xc82000c00100ad 0x44c2cb4057802e 0xbf41834113822e))) (q (q (w 0x84410a831c8643 0x17160bd814e8b87 0xc1200ac01500ad 0x5ec0a6405785fa) (w 0x10401e829e8b8f 0x10c421683ef087e 0x16e612185b88b93 0x112e2e084170895)) (q (w 0x17060c483b10791 0x522e5c1fb0609 0x5b40d4401585fa 0xbb410783c48b9b) (w 0x60c1e445cf8586 0x174e0c881ac8ba3 0x143a2a9c36f0aa5 0x147c0ad450f87aa))))) (q (q (q (q (w 0x9c412185ba8a3f 0xb0c15d842e8b77 0x8ee11d84488587 0x147a224c56503d9) (w 0xac4280451f831e 0x4842e942b186ae 0x174e08981ac8243 0x1756037818d02b5)) (q (w 0x73a2e1c5c305d9 0x3cc0ac45d78032 0x82c18e418b8316 0x174a107c5c3041e) (w 0xcf42d145c38322 0x6ec02582508b47 0x35e06b83ea8ba7 0x76a17cc22d05f1))) (q (q (w 0xf7c1dd43eb8436 0x176e154825a8bb3 0x14b22eec3530775 0x139a2efc195058a) (w 0x107c0df45e180fe 0x3442bc41bf87d2 0x5f4159850a883f 0x178e08785be8af3)) (q (w 0x94a2f2c24304a5 0x16322f3c27b038a 0xaa41e0458d80e2 0xbf419783068bd3) (w 0xa14145824c8bd7 0x17b603b82628517 0x3542f7c0450121 0x35e15f80d68be3)))) (q (q (q (w 0x17ce119827505e1 0xf3e1d0836d079d 0x17d616a822d05e5 0xf022fbc053028d) (w 0x9c05145f982fa 0x17f61a380fc8bf7 0xacc1df45ff8262 0x180e1da85428c03)) (q (w 0xeea2eac1350ba9 0x16a2302c28f06ae 0x181e0ce85a9826a 0x16c212bc24304ad) (w 0x14ba2d8c24304e2 0x90c139860980b6 0x1836147850a8c17 0xbd2307c28105e9))) (q (q (w 0x6a2308c3e301d6 0x18560c686138196 0x71412d461782da 0x14ee168853a8c33) (w 0xeea0d3c18f034d 0x7f41008253073a 0x186e16082ea83fb 0x179230ec0d10351)) (q (w 0x91c13545e5838a 0xf761da83dc84d7 0x5a230fc23303c9 0xaa412946218756) (w 0xaa41eb85008c47 0x189e02e81508c4b 0x2922abc0c50aad 0xb642a94629804e))))))) (q (q (q (q (q (q (w 0x154e27c815c85b3 0xc8a315c23904c5 0xa140f3462d8742 0x14ac252462f83f6) (w 0x18c6023804d0902 0x18ce021805507ed 0x14ee15182470a75 0x51a2f7c0c30bdd)) (q (w 0x1c413041398272 0xce421b46358472 0x18e615385188c6f 0x2040ae801904c5) (w 0x18ee10581d08103 0x1c416781950a89 0x18fe06281a88c7b 0x982320c2b704c1))) (q (q (w 0x5b427045178a2e 0xdb41d085748c87 0xd240b683be8c8b 0xbbc1bf81af051e) (w 0x191e094822901ba 0x149230dc0cd0c35 0x81c1ad45258502 0x15f6140857c840f)) (q (w 0x16da04ec0270139 0x9c04f45b7852a 0x192613f8608813f 0x85c17d464b873a) (w 0x19360f9829e842f 0xbea2b3c2bf0acd 0x1572327c23304f6 0x173e2e7820b071a)))) (q (q (q (w 0xe1c1c4821906e9 0xe1e1ea86448433 0x8ba1c4c2710bc9 0xcc400a422f87b6) (w 0xf6e1d085a2802b 0x17d20fec1ff03f9 0xcbc2d941ff84ea 0xc861988320865f)) (q (w 0x79a090c0cf0241 0x14d22d1c291052a 0x81c05d405f80be 0xf022d9c3c1040f) (w 0x8d417d43c1840a 0x17d611982f68bcb 0xbc2322c0770125 0xbea328c23304f6))) (q (q (w 0x8cc13d82ab01ce 0x72c2aa42ab87ca 0x1556162857687cb 0x1fc167819d0a89) (w 0x194e17e83088aef 0x188a10bc21705e9 0x42c1a8462384de 0x149a1a8c37906fa)) (q (w 0xc2418381f9069a 0xe9c0eb858a8cab 0xebc16383c48b17 0x1c41678516858f) (w 0x1c416482608caf 0xfdc21581d08cb3 0x244009804b0cb7 0x93a32ec069012a))))) (q (q (q (q (w 0x10441f6804b0372 0x1ac00c81d1084a 0x17b432e80bd02be 0x1c411c84e70592) (w 0x6e609b84ee80d7 0x13be03880cb0129 0x197617681f305d5 0x3e232fc06704c1)) (q (w 0x10fa330c3f5081a 0x19963268663885a 0x149a30ec1950c39 0x1974333c439024a) (w 0xfa41fd466985da 0x102c07b43fb803e 0xb2c1e540f78826 0x102e2bc84668597))) (q (q (w 0xf02335c28f077d 0x11424142038406 0x2427943c1809a 0x242004c145028e) (w 0x10c2279c0cb00e2 0x17da336c2bd0572 0xea40b345f782ea 0x19c613f825a8cdf)) (q (w 0x19ce09a807702b5 0x19d6218842703a1 0x15ba33bc05d0af9 0x17b22b7c1690392) (w 0x9821cac15d072a 0x32c2a7467980f6 0x5662b681588a9f 0xc1a2b6c2430c45)))) (q (q (q (w 0x6b2088c10d0222 0xd8c293430781b6 0xd341a585268c47 0x1b403a83f68697) (w 0x19f61af86568cf7 0x1dc00980110729 0xe5600c83f68023 0x79c1ff80c9003d)) (q (w 0x1a060f9837e8cff 0x6260c981890829 0x147e167807f0a3d 0x17e61f182af0bf1) (w 0xc7a341c18309fd 0x161e1af85870716 0xb0403f84f90869 0x46408e831e8d0b))) (q (q (w 0x18a613c86288d0f 0xdf2344c05507dd 0x169a106c215041a 0x43420a421587ae) (w 0xfdc0e68262821b 0x172c125468b8cf6 0x10fc14e45cb836e 0x110c14e442d885a)) (q (w 0x98c12f867b0516 0x8e4126824f03ee 0x110e31d825e887f 0x10fc21e8211081d) (w 0x93c0fb828b053a 0x19fa14ec239049a 0xa2c0fb81bb0022 0x93412784f50c8a)))))) (q (q (q (q (q (w 0x139c11c85ed0422 0x17d42d9443f80ee 0x16ce07383e3055e 0x24c10880070841) (w 0x1c04b45f584c6 0x139c14585f48cff 0x8e4126824f03ee 0x16ca346c0710beb)) (q (w 0x8d401545b382fa 0x5f417b80bb06b2 0x39c1f182af0bf2 0x2ee06d82ee8057) (w 0xbde0b980ed0295 0x11e423383d70c05 0x14d22fcc46b08e2 0xe040ef460380b2))) (q (q (w 0x19ac29583e70706 0x119c0bf82e1051e 0x14ac2434297852e 0xe061da83d50a1a) (w 0x6ce1de83f90365 0xe641d685d102c9 0x11fc1eb85428707 0xde21fcc3b5096a)) (q (w 0x662286c20b0426 0xebc0f341998762 0x14ae1e583c90426 0xf2c1d782130859) (w 0xd040ef43c98792 0x14922a1c2810466 0x5f425845d181c6 0x67c249466b88fe)))) (q (q (q (w 0xc52348c5290d1f 0x1a561a986938682 0x1a5e26a8511094d 0x1a661eb83d509a5) (w 0x13022e8c2af0ba1 0xdfa34dc3df07c2 0x7ec34041f983f2 0x8361068285085a)) (q (w 0x7e62d581f903cd 0xdfe1d2819f0b69 0xbd22dac3e309a9 0xf5c2604681855e) (w 0x16d4264469d87b2 0x1ec01c45b58d3a 0xe940cf83d28073 0x1ee03d813c833f))) (q (q (w 0x4f607080eb0909 0x130234ec1630921 0x26c17a46978d2e 0xf5c0a885410132) (w 0x1a0614086808137 0x1040db868b03cd 0x8e42e9824d0496 0x134126406b80d6)) (q (w 0x128a2e9c4af08f2 0x2020b1c04d02c6 0x1a2e3198081826a 0x187a34fc03b0af9) (w 0x15fa350c027068e 0x9c27d80a30392 0x14c09e457f8502 0x4240fc413d8a6e))))) (q (q (q (q (w 0x2040a286330012 0x260218239026a 0xed40cf83f902c5 0x1aa0b1c04707b2) (w 0x11a40b182cd0592 0x1ae16083f1056e 0xec02385b30919 0xb0426a83f108f2)) (q (w 0x1ae15b82ff00d6 0x12a4253802b08f9 0x11a42e2804d0076 0x8e4160824d0076) (w 0x1262015c06b056e 0x171c09e806b8afa 0x8e4160824d0076 0x1a3c1e9402b8056))) (q (q (w 0xac249413d874a 0x128c026846c8057 0x67e11c868a82c7 0x1cc04a801107dd) (w 0x58c0cf846b0082 0x7c4172866d03ce 0xb9600582b9057a 0xf4e1fb801304c5)) (q (w 0x36c020867b012a 0x69400445378472 0x79a004c19f03f2 0x2c05d853703e2) (w 0x2ee1f882390496 0x10403883d309dd 0xe5413141f18472 0x63403f855b00f6)))) (q (q (q (w 0x7e616682c903ce 0x27a164c3390621 0xc6407c409f8502 0x5bc0b984148673) (w 0xf4e0f881e6872b 0x129a20ac0e30af9 0x13ea29bc471009a 0x2ea27dc281004e)) (q (w 0xc4205dc2bd0572 0xec0a845b3868a 0x1a2e11c824d0cf7 0x11da347c2810d41) (w 0x6dc23980090d2a 0xbbc235819f03ce 0xaf415c82e50176 0x9340b1824b036a))) (q (q (w 0x13425640098472 0x14c23540bb88ee 0x7e215ec47d08ce 0x13fc23542e5836e) (w 0x14840b6818d0c2a 0x14dc15e82af02c6 0x1a2c12685d30012 0x1a02004c2390056)) (q (w 0x14c1eb847f01c6 0x93415b84a3096a 0xb0400482390d16 0x8e417284a882c7) (w 0x934125800b083a 0x58c11c802b0d16 0x12b40e48542857b 0x63403f859b04c6)))))))) (q (q (q (q (q (q (q (w 0x6d406080e908be 0x2411c802b0496 0xb0425382bd02c6 0xec253857d0d16) (w 0x2411c868b049a 0xac0b1841d0582 0x12bc20e84bc8013 0x26004802b0d16)) (q (w 0xfc4247804d08d1 0x38c2bf848a82c7 0x14c01d82390932 0x123c126803b00d6) (w 0x1a2c16081630472 0xaf6345848e80d7 0x38c074859b08b5 0x169c0c1857d0182))) (q (q (w 0xaf4029849907ae 0x58c03583f10076 0xac15b83a50582 0x1352004c0090d16) (w 0x14c2468555082a 0x174c257824d0076 0x8e412e868b0012 0xae0bf814c8013)) (q (w 0xf4a035c2390bd9 0x2414284f30096 0x441fb4163859a 0x13d404a80690096) (w 0x10fc2fa406980fe 0x57c00c83ef0096 0x1ac03480bd00f6 0x30c048406980fe)))) (q (q (q (w 0x12c414d8162817b 0xa3c288846d07f2 0x11441b540c38012 0x156c0f881170636) (w 0x16d434c8379041a 0x12c0f981fb00d6 0x10b40fb8239049e 0x1ae0048285059a)) (q (w 0x1ac31886170779 0x17e421681f7049e 0xed416082850472 0xb34004828f0a22) (w 0x45e0dd824e80d7 0x11c423786430a41 0xa6c21881e700d2 0x144416680c300d6))) (q (q (w 0xb040048285051e 0x1ae301848480d3 0x134401383450201 0x7e4028824f0376) (w 0x12d4035829b0d2e 0xb04004828f0472 0xe4c21a405180d2 0x166c24583810b96)) (q (w 0x10b4240845b031a 0x124a035c28f0472 0x5dc27040c381d6 0x4ec33a80f30a4e) (w 0x156c21a82630032 0x1ac14d80c301e7 0x30407580e301d2 0xb3400482850472))))) (q (q (q (q (w 0x1a7c127406b80fe 0x30e11c842d03ee 0xa6c07985110925 0x124403f806b0186) (w 0x8e403482cd00a2 0xb040048285051e 0x1a601d84f280a3 0x59a035c2c10931)) (q (w 0x9741d280c3810e 0x9c14080a281e7 0x1ac04d80f28277 0x2414782b700a2) (w 0x26e14080a480a3 0x17d2028c051091d 0x17ba052c43f00ee 0x64429340f380e2))) (q (q (w 0x6bc0d481370212 0x5d402985f70296 0x45c14e415f818a 0x8e402680710bea) (w 0x11a403582e100a2 0x11b41bf846e822f 0x5fe03880bc82c7 0xb340bf815f02c5)) (q (w 0xadc08b80530536 0x45e0288009050a 0x183a0b1c0e308f5 0x58c14782b707ae) (w 0x45e004806b022e 0x124a0afc2cd02bd 0x57c15b849106fe 0x2414281170536)))) (q (q (q (w 0xce41cb411780a2 0x67c1f683b30812 0x7dc12780550086 0x574131819b032e) (w 0xb3403f84ff085a 0x1ac1708009050a 0x45c09a82390102 0xc04078406b80a2)) (q (w 0xfa41d98405072e 0x2c40bc803907ee 0x51c127800d02e2 0x4d403580530a46) (w 0x8e402881170102 0x262508009050a 0x14f2006c63508d1 0x5442534039804e))) (q (q (w 0x1ae2a0849080a3 0x178400484e700ce 0x8422e40098012 0x45e0e4825e8163) (w 0x5160b980ed0289 0x12820afc33f0201 0x58e16780098012 0x5c624e833f086d)) (q (w 0x123c0cfc5c70925 0x103421481d083e3 0x84c18d811b01f2 0x5c0c783cb02b2) (w 0x24273823904be 0x10402583f681f3 0x12e29a84868083 0x79c0db85b308e5)))))) (q (q (q (q (q (w 0x2e0da800b07ee 0x146033813b00a1 0x55209dc16309ce 0xbc0aac1ab02da) (w 0x654054822b017e 0x19d4201843b0bbe 0xbb410585a30822 0xa54148809d0182)) (q (w 0xdc09d80d70b02 0x97c00b80670b82 0x7c40b184e70472 0x19a40aa402f8012) (w 0x177c0ca83cb06ce 0x304176820b0cea 0x7dc0288291013a 0x170401783f1049e))) (q (q (w 0x8e412f801700ce 0x240f8816309ce 0x3a427d8462805f 0x126405881c90136) (w 0xdcc0bb81ab024a 0x84c06286750a5a 0x6541d783cb0792 0x5c03385c10b06)) (q (w 0x24273823904be 0x35c23d405183ee 0x1641f8824f00a2 0x8e40b1802f0076) (w 0x11d2017c00903e2 0x172a028c46d0cde 0x19ec127409b85fa 0x72c005409d8472)))) (q (q (q (w 0x18f42c18051075e 0x97c03380170012 0x7c427380370472 0x2e0b1809d005e) (w 0x6ec1ef85dd08e5 0x14ac29683f708ee 0x6542388051075a 0x5c033863d0b06)) (q (w 0xbc273823904be 0xfc40fb828f02c6 0x27400481f10016 0xde0b184e700f2) (w 0xf0c2368383052d 0x72427380670346 0xb84141823904be 0xdc31e824904ba))) (q (q (w 0x2740da800b07e2 0x240f88163005e 0x123c0f8816301f2 0xbe337849c8017) (w 0x139c033803902c2 0x107a01bc1630012 0xdc00640398416 0x27a006c49102c6)) (q (w 0x1134004403781c6 0xc3a004c00d0016 0xb7a005c3530686 0xbc40e3821b03d6) (w 0xf7c34784fb0466 0x3415681c6801b 0xb7c178400d8d1e 0xeec0f481eb0402))))) (q (q (q (q (w 0x70c18a40518b42 0xd74193409d86aa 0x15f4071848a813f 0xb9a054c03b0176) (w 0x1341f840b18886 0x3160e683e4817f 0x27a06bc21d086d 0x3742cd409f8392)) (q (w 0x3e60ca852c81bb 0xb22092c3730799 0x14c246413b836a 0x2e005849e82ab) (w 0xca20acc2950499 0x5f4285416183aa 0xf4410f85a682c7 0x88c2e44177876a))) (q (q (w 0x6ee283846c8357 0x93405886330855 0x6d418840b18472 0x4c407e41d18a36) (w 0x406013810081fb 0x2423481d5865a 0x146c33f81be83e7 0x146a0dfc07500da)) (q (w 0x7e600485230606 0x1284247860d017d 0x2fe0a681f30b1a 0x5f423e817f08f5) (w 0x2fe0f980bf02f6 0x7ce26c833309ad 0x124a09dc13b0a35 0xabc29040bf817e)))) (q (q (q (w 0x86e1b88574841b 0x86a100c2010b41 0x8041dd421b82ee 0x48e09183948403) (w 0x162a10ec3610c45 0xd0404e422b84ea 0xa0e1eb82d8813b 0x112a142c3df0ba1)) (q (w 0x8fc32c42978216 0xa76199837a8537 0x32080c33f0201 0xb3c07c400d8502) (w 0xedc151805081f3 0x4361fa810c80a3 0x11ea156c5910795 0x12ba15ec469008e))) (q (q (w 0x14c244415582aa 0x14d42b542c98956 0x1572166c03b08ee 0x19d201cc2390072) (w 0x5c05882950522 0xe4058c23904c2 0xe611c82bf0aba 0xafc2ae809f0795)) (q (w 0xcb402981d085b3 0x45c31642df8012 0x7241944117856e 0x24196862b05cb) (w 0xc0e1d0830180fe 0x97a16cc18f05b1 0xab60ca82cf055a 0x107c12f820b0161))))))) (q (q (q (q (q (q (w 0x8e412e84af0aaa 0x45c1e740b189aa 0xed41ea811786da 0xcb405f82390162) (w 0x11e2058c3170012 0x12bc0aa804d050a 0x6d4347847882ab 0x2fc0aa851b09e6)) (q (w 0x5541da811682ab 0xcb411c80b107be 0xcc424e40b18012 0x2c408bc49b0012) (w 0xea4172855c8163 0x92c317830a82ab 0x50c0f3838b036e 0xb1c1e582cb078e))) (q (q (w 0x19841c7811b034e 0x20403d80550c66 0x12d40c7856303f2 0xe618b82390072) (w 0x1ee25182d9094d 0xe426882d9096d 0x24196823900f6 0xcb411c82ac8073)) (q (w 0x2c401c80090752 0x342344039817e 0x2fc124825d0c7a 0x45c01c80b10786) (w 0xe620e84b4801b 0x361bb800b0019 0x1ee24e83310935 0x11d2040c36d0b29)))) (q (q (q (w 0x10da058c4730662 0x24196862b0392 0x1ec08bc66f00ce 0x204250411b8012) (w 0x46c05284908103 0x14d415e40a588d2 0x75400680a50076 0x361bb800b0012)) (q (w 0x167416683350095 0x13cc01d804d008e 0x340048533017e 0x12e2cf81f2808f) (w 0x11c052c1d50011 0x127c19a849a808f 0x72411c854c8237 0x6fa0d3c0470c6e))) (q (q (w 0x7dc23a85f501b6 0x6de28d8239049a 0x11dc21080db0cfd 0xa440db833309c6) (w 0xbfc0068009034e 0x8e412681f7008e 0x11c20dbc0bf0a36 0x11c17f81b70d1a)) (q (w 0x12ac0268474836f 0x2ec29b8333034e 0x2ee0068009036e 0x69e25683330955) (w 0xba052c0a50175 0x1a14248402f80ce 0x123c01c80bf014a 0x139201cc0bf014a))))) (q (q (q (q (w 0x2fa052c1a7083a 0x8b40ed40bb89e6 0xa0401381e503c2 0x97405d8477036f) (w 0x146c0da8039065a 0x6fe004800d022e 0xccc05d81b708e9 0x97428d81b5037e)) (q (w 0x2408b8039065a 0xb2420a84748177 0x13402980a90666 0x45c0d380bb0076) (w 0x14e01c800d0012 0x11e2054c13b008d 0x2a402680530376 0xdc03385048177))) (q (q (w 0x2ec20e847f097a 0x14c16f80390472 0x2a401d80bf008e 0xe841808490806f) (w 0x12ba01bc053006e 0xdc25185070606 0x3400480a500a6 0x742006c0bf00a6)) (q (w 0x260048047065a 0x26004867b0019 0x242006c06d0121 0x3bc09c403780ea) (w 0x97a01cc2f70296 0x10a4217863b050e 0xa1c03a8260808f 0x88c029c42f008e)))) (q (q (q (w 0x8fc1fb85aa80db 0xbb4111865b0aba 0x173c17640a5857e 0x5ac002810c8153) (w 0xf7c1ea84d4800b 0x6a409181ac8177 0x9ec2f240bf8312 0x45e19b854a821b)) (q (w 0xc9a091c1270311 0xf140c1835d0ade 0xafc0aa838d09d2 0xabc241413b8752) (w 0x35c19241558552 0x48c0d740d78752 0xea406141238352 0x4141ca40c384ba))) (q (q (w 0x12c205fc0bf0246 0x1182082c0c309e6 0x30415483e3021a 0x1c400484b30122) (w 0x52408e8004821b 0x9042748013028e 0x98413284f90a2e 0x11fc2bc84bd057e)) (q (w 0x12cc048809301aa 0x43425a80710012 0x11a406184a3020a 0x7241ae832a800b) (w 0x4161d482650a2e 0x14322801b02bd 0x52c08481ae800b 0x14234410d82e6)))))) (q (q (q (q (q (w 0x48e13d8618800b 0x11120a4c2b30881 0xec17f814b84f6 0x62631e84c282bf) (w 0x6220d3c63d0961 0x1401d815f0246 0x9ec2cc415f8552 0x27c1324189873a)) (q (w 0x57c19e80710cae 0x27c31e84c0813f 0x18f425f409f859e 0x2fa04fc009013e) (w 0xafc06d865d00da 0x84c009867480db 0xa6c32b80950cba 0xc5c03880cd09da))) (q (q (w 0x1b417640bf857e 0x1b606d82bf05d6 0x27a0afc0db0351 0xcf409d409f817e) (w 0xf0c19f80d6817f 0x18f434d40d7834e 0x196a06bc09f01ae 0x99428b82130026)) (q (w 0xafc01f8049011e 0xf9c05f81a6811f 0x27c06b83c305c2 0x2fe1678104813f) (w 0x6241de40d780e2 0x11fc25a866b0566 0x11404f81a301ae 0x41209dc0050076)))) (q (q (q (w 0xc8a082c2bf00e2 0xf141ae833f03ba 0xe741d682590a5e 0x19ac15983bd0732) (w 0xafc0d1810508fe 0x1d404680a4820b 0x4ea046c03f0092 0xec022809f020a)) (q (w 0x2960048495000a 0x2941f180d70969 0x33404a4105813e 0x982046c08d011e) (w 0x23425d408f846e 0x4141f083170186 0x23604f80a5000a 0x15dc04680d70945))) (q (q (w 0x11ec2bc84a0811b 0x9ec0918444813f 0x123424283d70552 0x35e04684a0814b) (w 0xacc13d81230291 0x35c091c3d7020b 0x130206bc0050076 0xe540d7413b8196)) (q (w 0xfd41fd81290242 0x14bc0ee81708243 0x4c131823704b2 0x25415983170242) (w 0x130425a803f0092 0x23405280d70276 0x1c4002803b008a 0x48e09184a081af))))) (q (q (q (q (w 0x35c09185d50981 0xec0468045014a 0x1a6408240d7800a 0x27c06b84df09a6) (w 0x114046803b014a 0x27e0048495000a 0xd5c052c2d303d9 0xe8431283cf0506)) (q (w 0x2ec24c84a1076a 0x2424a808d013e 0x13b40098120813f 0x88c33a40bb89de) (w 0xbb432e80950026 0x1554038829b09da 0x137c18b825d019a 0x11ea046c09f011a))) (q (q (w 0x36c05d40d7808a 0x1242bc8493093e 0x1404f80d7007e 0x4c0d5403f811a) (w 0x186c04a82ed0cba 0x33416084ed0536 0x2401f84cb00e2 0xfe04f80050092)) (q (w 0x4c046c20b0b91 0x186c04a82ed0cba 0x1c406684ed0536 0x12c205dc25d0aaa) (w 0x15e406683bd0b9a 0x60c339847f0566 0x2ec1da83d5070e 0x1402480450186)))) (q (q (q (w 0x2424a803f013e 0x19e2002c469091e 0x19c05f403f8482 0x1261d481670942) (w 0x11ec04fc17508a5 0x155c23f40bb8922 0x27c25e40bf8aee 0x12f204fc0bf091a)) (q (w 0x2fe2b980bf09fe 0x27e01d805b013d 0x27c05080e3017d 0x27e002827d0092) (w 0x18440b682b70365 0x124c22980eb07c6 0xaa402484910942 0x1401d809f04fa))) (q (q (w 0x12c42bb84c8817f 0x9f405040c381d6 0x1404f80bf0186 0x15dc251409f8092) (w 0x27e024809f095e 0x27c024825d0111 0x135422684b48113 0x1260248089094e)) (q (w 0x2261ef82a90a49 0x5b41de83ad0b05 0x240248494813f 0x2fe00484948143) (w 0x30e1a981c50d25 0x15e424580f308ed 0x1c42f840d7898e 0x4862bc847b020b))))))))) (q (q (q (q (q (q (q (q (w 0x1ea091c0f30911 0x23c297413b8016 0x3cc04884810076 0x52603f82c1019a) (w 0xc1418482990bc5 0x71411084c305d2 0x7840f180c7036a 0x182401383470902)) (q (w 0x72c18c8237047e 0x154c13282610392 0x59e03f82c106ee 0x59c19880c30985) (w 0x17fc262814908de 0xd240da80568187 0x124c061869c8293 0x30c34183868187))) (q (q (w 0x40e01381028187 0x11a20b3c07f04c9 0x119a082c27f020a 0x41413f85790242) (w 0x4862e3848e820b 0x5c60f68245073d 0x14042d0820504b5 0x3ac0444189876a)) (q (w 0x6ae1ce8252834f 0x16640d9c0c10ae1 0x6de154827b0c9e 0xaa413d822f0941) (w 0x9f407584ea8377 0x9f402e8188837f 0x29430841d18552 0x18941ac82a904fa)))) (q (q (q (w 0x1440fe81ec814b 0xaa413e80eb05f6 0x9f4075821680a3 0x6fc052820083b7) (w 0x622052c3b50552 0x1dc13d82310366 0x1a741da82a90b42 0x107424741b388d2)) (q (w 0x26403581d10926 0x80413e818905f6 0x169a035c2a9076a 0x9641cd82370c82) (w 0x19cc22981830076 0xec0bf409980ee 0x52e02f84810296 0x96401d81470949))) (q (q (w 0xadc13084f9046e 0xed4258813d00e2 0xaa40ed8050827b 0x5ec1ad85e880a3) (w 0x148405a8180828f 0x31c23340b58552 0xbba0bfc2eb0c36 0x741fb41818532)) (q (w 0x3401b81e70872 0x19742008045012e 0x11ea006c2bf05da 0x151201bc46901aa) (w 0x197a06ac19d00fe 0x6ac1de419d846e 0x6fe0a6848e8357 0x384103864b0c01))))) (q (q (q (q (w 0x3860be82b300b6 0x19920eec2250301 0x198c14f41e18536 0xd840e5850883c7) (w 0x7ce15f80a883cf 0x13a41e2811d06d1 0x5c33a411d871a 0xbaa00bc25f04c2)) (q (w 0x19c20fbc2b90526 0x11ea0fcc05b038a 0x4bc07d41fd818e 0x127c114802708ba) (w 0x40c07081fd05da 0x7f6342849281c3 0x7f2103c6490919 0x6f418241fd81c2))) (q (q (w 0x1e403e83910072 0x199c105826504be 0x240c382970936 0x7dc32e82ed06ee) (w 0x5d40d48457022a 0x103a01cc0e10926 0x193421e82fd041e 0x1474013845880f3)) (q (w 0x14a41cd820680fb 0xa5c190416582ca 0x6a40d681410226 0x4dc03e81650306) (w 0x97c1cb80670392 0x1e411f828904c2 0xbac1bb800905fa 0x1e617682210cba)))) (q (q (q (w 0x514076810b0b09 0x61c1ca83f3035e 0x1f6219843d0322 0x6a40b6850f0941) (w 0xbb4004864d00fa 0xe4175828f0936 0x98203ec0e10926 0x124403e823f005e)) (q (w 0x7f4249849b00f2 0x124c068803901c2 0x189c247402f81c2 0x199a017c02f0073) (w 0x6542a885390b7a 0xbb432e84930332 0xbc1bb80e10152 0x1e60688492805f))) (q (q (w 0x149a017c0e1005e 0x61c24f8223024e 0x5d422b81a9022a 0x9540ce80a280fb) (w 0xbac147827f004e 0x28c02e848e8147 0x124c32e81f700fa 0x176070802f05da)) (q (w 0x984033827f0bf5 0x11ea03ec1e3047e 0x127c111807d00b6 0x174175865d05da) (w 0x38403c802f0012 0x13e0278452805f 0x9fc013834503c9 0xbb402dc221038a)))))) (q (q (q (q (q (w 0xa3c02d82e680bb 0x17602e802e80b7 0x31c02d81f908f5 0xbe160802f00ba) (w 0x124a02dc0c301ad 0x13a02dc05b020a 0x82c29380c502f2 0x66c0cb84750526)) (q (w 0x3cc0bf803f05da 0x2bc16084ff02ce 0x16c09f800503ba 0x8fc0f1404f805e) (w 0xbac32e82610416 0xb0403f816705da 0x176205846e80b7 0x13e004804f00b5))) (q (q (w 0x13c06380cd00b9 0xa4c2e4404f805e 0xbac32e82650416 0x89c0c0405b85da) (w 0xff400f805b0cda 0xc01e83ef07da 0x4160803e807b 0x2540018011007a)) (q (w 0x33403b80090122 0x1a14017804f08d2 0x11e415f80d4807f 0x232027c02f007e) (w 0xbb4175865d047e 0xc2aa826504c2 0x1dc04880950022 0x33401f825d009e)))) (q (q (q (w 0xbc2344011809e 0x13b40e58664807f 0xbac32e80f30536 0x13e01f800905da) (w 0x15e4091405b891e 0x78202ec03f098a 0x1374054807981e6 0xbb4175865d00ba)) (q (w 0xfc004805b0956 0x5c202dc02f000a 0x5b40af818302ee 0xfc1ea82b10a1e) (w 0x202ec3a5076a 0xc009803d0482 0x254048826104ca 0x24001c0710003))) (q (q (w 0x1e2009c03f009e 0x2402e84db0446 0xbac14782ed0cba 0x4425c803f00b6) (w 0xbc00280130956 0xb1c0c983688023 0x113c332803d8a72 0x7cc0368053001a)) (q (w 0x4c255801109ba 0x16c17682eb0cba 0xbc002803f0012 0x4fc001400d8582) (w 0xe01f8009001a 0xa006c3450a95 0xe01f80cd0582 0x5a008c1c50619))))) (q (q (q (q (w 0x11c227811d007a 0x4176865d00ea 0x60f982bf0ace 0x11a2009c00d0095) (w 0x46c00140178c4e 0x4e0098002805f 0x4201ec07b0005 0xc196803d06a6)) (q (w 0x4040cf80048023 0x754002403d8022 0x128201fc0110006 0x75401b84690002) (w 0x2401f813f00be 0xc5c01e83770006 0x4c000c01107b6 0x45c000802e8007))) (q (q (w 0x23c0db40018006 0x1c41548651056e 0x4604f84548007 0x74410080b505f5) (w 0xaa41da83d70312 0xbe00084988027 0x46407b80ed0ca9 0xb1c2968199039a)) (q (w 0xb3c226832f0b2e 0x124a01bc2fd06be 0xbc234803d834e 0x76c0528050807f) (w 0xda023c2a907c6 0x130c263803783ce 0x13e12e80470992 0x4c02786270949)))) (q (q (q (w 0xbc12e827d008e 0x11ca027c03f0096 0x6cc23c8477006e 0x7040d5403787c6) (w 0xdc235814702f6 0x13c23783e304f6 0xbc154803f0096 0x434d8002806f)) (q (w 0x16d201fc037005e 0x19f4250404f8cfa 0xf8c04581b3093e 0x14601f8037005e) (w 0x5b409f80990279 0x426082a90a42 0x14c0a584a480a7 0xed431285a1040a))) (q (q (w 0x14e00084c10552 0x131c029867d0991 0xfc02884c7009e 0x18fa01bc001006e) (w 0xadc0b3403f82ea 0xf7c27d86510392 0x166c232404f8552 0x12bc33b80c101d2)) (q (w 0x10740c6851f09be 0xdc0d1804f0026 0x13e234802f04fa 0xed415883a502e1) (w 0xf7c0dd84910942 0x19441f584fa80a3 0xf7c154801080a7 0x4601b80890182))))))) (q (q (q (q (q (q (w 0x14e1ef82a900a5 0x17640e4814903bd 0x97c13d83470466 0xb3c2c184e9075a) (w 0x4423982a9032a 0x13c017803700a2 0x9f400984a08023 0x4401780370346)) (q (w 0x3e424f401388d2 0x4601b80110026 0x4402580530161 0x14a2008c25d005e) (w 0x4e24884a1010e 0x4401783df0005 0x13e0c680368007 0x97404581830025))) (q (q (w 0x184a009c011009e 0x13e154852102da 0x44c0b781430ca9 0x13cc14d81ad0352) (w 0x137c0f382fd0196 0xc025802f009e 0xe00980370022 0x6a40b68069029d)) (q (w 0x12bc02f848d01a6 0xbc0098003009e 0x18f424d80370022 0xe00680370022) (w 0x1272006c3d700d5 0x3402440038006 0x412e803d008e 0x460178003000a)))) (q (q (q (w 0xc1e180810019 0x419f80a1005e 0x440d18003000a 0x5c2002c19f0003) (w 0xe6c1ce81c102c2 0x9ec19f85990bb6 0x4002801700d2 0xc08b802f0006)) (q (w 0xe0ba861c8003 0x5a2002c20306b5 0x2cc055400d8106 0x179c1004011877a) (w 0x91415183b70466 0xedc008853a8027 0x2424b82a305ea 0x5e00484968023))) (q (q (w 0xa8c17880130929 0xb401840118022 0xb4413a80108027 0x405f402f87c6) (w 0xbc01bc4970063 0xf60008494805f 0x1662023c1d304cd 0x126121826f00c2)) (q (w 0x80c025c21703d9 0x124154817d01ce 0x125c24a826f0ada 0xf401785c707c6) (w 0x3ec00d8092807b 0x117406480908093 0x1340338049025e 0x68c0cf848f0a8e))))) (q (q (q (q (w 0x125c234803d02ae 0x11a01ec03d0012 0xbe2023c2d504ea 0x125a024c27505aa) (w 0x171c032404f8b1e 0x3ac15482af0afa 0xa04118804b007a 0xf4075802f07c6)) (q (w 0x461688010805f 0xf8c118804903da 0x9b2024c27701d6 0x12401781ed010a) (w 0x12e1f182750022 0x12842e28607091d 0x39c03184690922 0xf8c02585b10462))) (q (q (w 0x12e13a8049005e 0x1461d182d70429 0x93400780070479 0x14e048809704a2) (w 0x60c0c780510941 0x17611285ac80b7 0x104a02fc515092d 0x143408481cf084e)) (q (w 0x1272030c5eb053a 0x40c080849f06be 0x1a6121839e80cb 0x60c006818d0921) (w 0x1b61da806880d7 0x60c0c7800d0921 0x1ae0358496801b 0x1272038c1d70b25)))) (q (q (q (w 0xc25040758202 0xa9424c81ed09e2 0x9cc12185b90b32 0x125c305847b0b62) (w 0xeac22984908007 0x1f60e9844880f3 0xb540d480d10931 0x1f413381ed001a)) (q (w 0x1a403683b70942 0x5d4001803b00f2 0x124c2d8860b08f6 0x125c24a82730486) (w 0x361d1806c8007 0xe24a80030071 0x124201cc151091d 0x6fc0b6849309c2))) (q (q (w 0xe4247805908f6 0x125c234858f08d2 0xd6418940398062 0xb740f640598386) (w 0x13c0d0406d85b6 0x14c203cc4690062 0x5b406e849f07aa 0x37c22e8453031a)) (q (w 0x126203ec4910176 0x127a03ec07d00a2 0xc5c199807b013a 0x14ac29c812480ff) (w 0x128424c818f0586 0x7bc29883d507be 0xc7410885268103 0xd7c296838b075e)))))) (q (q (q (q (q (w 0x1172041c18f09ee 0x63405c80dd0052 0x1f40288499015a 0x20424f80830942) (w 0x11ec15a8395082e 0x5b40ba816f02e6 0x62c0f581ef08a6 0x1f6248813500fe)) (q (w 0xe541fa80f50af5 0x3d400a815c80ff 0x104c20383ef01e2 0x840148012802b) (w 0x47c094845d01be 0x4d42fb847b03d2 0x13c24880030926 0x152423480310072))) (q (q (w 0x10c02a807f093e 0xc09a818b00fa 0xe4027849100f2 0x11a403a8031092e) (w 0x106c09640138926 0x6a407a83ef019e 0x42400a81850abe 0x10c02a807f0ab2)) (q (w 0x1e409a818b00fa 0xc249849700ea 0xc401c804f0922 0x1524009837708d2) (w 0x1f4021805500fe 0x125c03a80790316 0x124409a80030926 0xe42348031009e)))) (q (q (q (w 0x7b413c826a8027 0x29a00ac06d0746 0xcc01681ff016e 0x9dc11a8023006a) (w 0x33c24c802188ba 0x6a423d80c101a2 0x152408f818d09c2 0x13c2488493092e)) (q (w 0x82011c4690062 0xd7c289811f0252 0xf7c11084a1093e 0xb4400882f307ae) (w 0x124c13b807503da 0x38c0ff80e3055e 0x6942894021855e 0xa61af85ab0b6e))) (q (q (w 0x1ec04d838d0ac1 0x149c014800b0936 0x105c18b818f0a72 0x12640c5816f02e6) (w 0xc0ba847b0042 0x13c248813500ea 0xc424b80130046 0xa601c849308d2)) (q (w 0x8dc12680430d11 0x157c03380f50a06 0xe8c036806b09fa 0x8242d180290942) (w 0x12640c584170826 0xc0ba847b0042 0x13c248813500ea 0x4c011816f02e6))))) (q (q (q (q (w 0xe42348031092e 0xd942d740038926 0x19c00a84a10052 0x1264248818d09fa) (w 0x8c0ba847b0042 0x4c03a8039009e 0x11a42498031092e 0x4c13c80028027)) (q (w 0xe2348031092e 0xc23480650b5d 0x12442c780368027 0x484001401588d2) (w 0x4e00980148043 0x9c31481b101f5 0x11a40c1815b00ce 0x86a00ac1350006))) (q (q (w 0x125c1d180150206 0xc5c010803107b2 0x11a400984a10d3a 0x12424b40138006) (w 0x11a400984990062 0x87c2dd40138006 0xebc1a5401580e2 0xf1429681990232)) (q (w 0x6d417e8587060a 0xa3c1c482530936 0x9c415b80cd05d6 0xccc00982090486) (w 0x8600a849d06be 0x99c13483ab0109 0x1274009808b0042 0x90c13881d3002a)))) (q (q (q (w 0xc424b800d0942 0x5ec229848e802b 0xeac1df849102da 0x1a401d835b07ce) (w 0xedc2dc83890b42 0x3400a81ed054a 0x125c17083770b62 0xd7c2d740158062)) (q (w 0x12441d5839e8043 0x125c12383b70042 0x36409540218062 0x83c20c837d01b6) (w 0xd341a581070446 0xec41d7801300c2 0xc7400c852d0d0e 0x161c1af83c50716))) (q (q (w 0x1040ac40238666 0x73c213842b0862 0x126c02c81ed0412 0xebc18e80190046) (w 0xf142c3838b071a 0xd7c19980130062 0x8625082c50042 0x10ac20880410515)) (q (w 0x6410881cf084a 0x4c284805d0b2e 0xaf429a848e8033 0x8e045803b009a) (w 0xa2c171829506a1 0x7b41048023049a 0x1641cf8237048e 0x4c24b80190936)))))))) (q (q (q (q (q (q (w 0x93c0da85b28033 0x125c1d1839f046e 0x9e01083b50062 0xa618f85d70639) (w 0xbf424d8023004d 0x16dc21884270052 0x4c06682ed0446 0x841d183b50032)) (q (w 0xa440188333092e 0xe8c199801905d6 0x4c01080cd076a 0x7a00cc031092e) (w 0x8dc323824f000e 0xe8c288839f0926 0x244007828f076a 0x14c2d183ff012e))) (q (q (w 0x8406685b70046 0xccc01884970026 0x872003c01906c2 0x4c08683950372) (w 0x7e1b0842f06c6 0x7c348806f0921 0xa440338007091e 0xd8401180530122)) (q (w 0x8406685b70032 0xcfc02f40078026 0x5424a8007093a 0x140d540078062) (w 0x15b40e282a90bd2 0x160a9806304de 0x125c00684550941 0x54200ac16d0062)))) (q (q (q (w 0x1400a801980c6 0x125c003849906ee 0xc069808b0062 0x6a2002c47b0346) (w 0x140cf401580b6 0xeac00a8490800b 0x5b4018849700d2 0x34c0a683b90032)) (q (w 0xf8c24980030116 0x11ec0038499000a 0x19c0c18528800b 0x185404881a90922) (w 0xac00240158196 0xa9c15081ec800b 0x12440c185a88033 0x1241ee805108d2))) (q (q (w 0x142478031092e 0x11ea00fc0070932 0x540b68175041a 0x7c2498003009a) (w 0x1264002848f092a 0xc424b800d000e 0x7e0248468802b 0xc424b80070932)) (q (w 0x5425086070043 0x1242013c005091e 0x840458027007a 0x15a2010c0070932) (w 0x8d401280e503fe 0x47c23d845d055e 0x153c0ca803f0b36 0x124c00384990196))))) (q (q (q (q (w 0x542508031092e 0x840018005091e 0x1622003c49f000b 0x9aa00ac3a703b2) (w 0xe8c211402185a2 0x1592012c36f05ba 0x17fc24f4027848e 0x1409d4029800a)) (q (w 0x2e002800a8057 0x8dc0f686050499 0x1424f839f004e 0x12540118009092e) (w 0x125c1d1800d004a 0x127c1da803107aa 0x1a013c003000a 0x9ec31c402d81fa))) (q (q (w 0xce19880568063 0x17ca01ac3df0a7d 0x11c0f6801905a2 0xcec02f40198486) (w 0x34c022810c8073 0xfe288848e807b 0x1462020c2430061 0x62021c24304ea)) (q (w 0x10c1d5800707be 0x10e115849c8033 0x90c13a80150939 0x5402181ec802b) (w 0x7b200ac2430062 0x9d402380850042 0x7b4168828c8043 0xe64042826d0156)))) (q (q (q (w 0x10400c82430042 0x5404580128063 0x153c08f85fc802b 0x1c25082ab0926) (w 0x5401883a308d2 0x6412180150042 0x25a00ac2a90082 0xd40f640198182)) (q (w 0x8cc25082d7004a 0x1c1f182750022 0x2400084cc8043 0x114a004c021099e) (w 0xfc0b1816d0782 0xf0405e40258a42 0x1dc15781550242 0x8424b80170002))) (q (q (w 0x2424b8001004a 0x7c01b40098042 0xf0c02540098012 0x15dc24b40178012) (w 0x1272004c0170012 0xdd41c240138026 0xf408a8138802f 0x2440d7800f0352)) (q (w 0x3e0228175012e 0x125401180190461 0x6600383df0b62 0xf7c01a82d7002d) (w 0x8cc13a834703d2 0xe400a81c7040a 0x56005825d000e 0x2601780090921)))))) (q (q (q (q (w 0xc00a863d092d 0x9a00ac0090926 0x5425040098012 0x83c2df40098012) (w 0xbf407e849301b6 0x194c02b8347021e 0x4c24e807b0476 0x6d400280070072)) (q (w 0x12640e381ef0936 0x5605f84950012 0x3c0b685a508f5 0x4c424980db035e) (w 0x2424c8007023e 0x3c1a38218801f 0xcc1a48015000e 0x6d424e865301de))) (q (q (w 0x17041f9400f8936 0xd3c2df84470576 0x7d40fd82ee802f 0x36c2e1820f002e) (w 0x3c1f08493002f 0x43c17e8005000e 0x6d424e80330ca6 0x2424c84a10936)) (q (w 0x3c00b81f0801f 0xbf40198653021e 0x126c0da8005093a 0x125c00a800d0942) (w 0x1c01c80090932 0xcb402f802a800b 0x17c03d4005800a 0xcf40164009865a)))) (q (q (q (w 0x1c00280130006 0x140008014800b 0x1cc24840018016 0x5ac00e84130c42) (w 0xc1c22e81110306 0x3fc08f8133035e 0x24404b80670036 0x1252002c0db000e)) (q (w 0x2e01d802304ae 0xbf406d85c30009 0x74c00c81ec800b 0x187c00881df0036) (w 0x12641ef82750466 0x1274004800b000a 0x126c0038039068e 0x124c12e80010b66))) (w 0x1480370006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1864857 : (runProg 5 (evenMask 217) (s1864857,get4 s1864857 0) p1864857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h60 h62 h64 h79 h81 h92 h100 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u84 := (R u81 (R Z3982 u20 20) 81)
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u126 := (R u81 (R Z4014 u62 62) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1864857 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1934 101),Z3417,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z532,(R u100 Z2267 100),Z3946,Z532⟩,⟨(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92),Z2551,(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92),(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92)⟩,⟨(R (R Z1547 u86 86) u93 93),Z2896,(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩⟩,⟨⟨(R u84 Z184 84),Z2011,Z3635,(R u84 Z184 84)⟩,⟨(R Z614 u92 92),Z2356,(R u81 Z4016 81),(R Z614 u92 92)⟩,⟨Z1190,(R (R Z2618 u59 59) u179 179),Z1190,Z1190⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R u121 Z3036 121),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩⟩,⟨⟨Z463,(R u57 Z2080 57),Z3747,Z463⟩,⟨Z777,(R u15 Z2389 15),Z4070,Z777⟩,⟨Z1293,(R u100 Z2685 100),Z1293,Z1293⟩,⟨(R u100 Z1749 100),(R u126 (R Z3210 u122 122) 126),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3902,(R (R Z506 u66 66) u73 73)⟩,⟨Z815,Z2435,Z815,Z815⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z2812,(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨(R u100 Z1868 100),(R u126 Z3305 126),(R u100 Z1868 100),(R u100 Z1868 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1958,Z3500,(R u1 Z43 1)⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u37 Z2284 37),Z3954,(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u21 Z1077 21),(R (R Z2565 u58 58) u178 178),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1557,Z2911,Z1557,Z1557⟩⟩,⟨⟨Z288,Z2031,Z3649,Z288⟩,⟨(R Z643 u5 5),(R u126 Z2367 126),Z4042,(R Z643 u5 5)⟩,⟨Z1202,(R (R Z2644 u83 83) u113 113),Z1202,Z1202⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z3040 121),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z473,Z2117,Z3816,Z473⟩,⟨(R u15 Z782 15),(R u15 Z2395 15),Z4078,(R u15 Z782 15)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2753,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1765,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1765,Z1765⟩⟩,⟨⟨(R u15 Z513 15),Z2218,(R u81 Z3921 81),(R u15 Z513 15)⟩,⟨Z821,(R (R Z2457 u44 44) u176 176),Z821,Z821⟩,⟨(R (R Z1393 u83 83) u89 89),(R Z2829 u53 53),(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨(R u101 Z1889 101),Z3317,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u37 Z1969 37),Z3519,(R u1 Z91 1)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2330,(R u81 Z3986 81),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1085 21),(R (R (R Z2591 u82 82) u113 113) u122 122),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u15 Z1561 15),(R u57 Z2926 57),(R u15 Z1561 15),(R u15 Z1561 15)⟩⟩,⟨⟨Z400,(R u100 Z2048 100),Z3665,Z400⟩,⟨Z681,(R u126 Z2372 126),Z4050,Z681⟩,⟨(R u84 Z1226 84),(R u60 Z2649 60),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1640,(R u57 Z3118 57),Z1640,Z1640⟩⟩,⟨⟨Z477,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3825,Z477⟩,⟨(R u15 Z787 15),Z2409,Z4133,(R u15 Z787 15)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R Z2778 u53 53) u62 62),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R (R Z1788 u33 33) u36 36),Z3259,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R u15 Z519 15),(R u100 Z2251 100),Z3931,(R u15 Z519 15)⟩,⟨(R (R Z906 u17 17) u20 20),Z2482,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1506,(R (R Z2855 u87 87) u117 117),Z1506,Z1506⟩,⟨(R u37 Z1906 37),Z3322,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u101 Z1987 101),Z3546,(R u1 Z104 1)⟩,⟨Z592,Z2344,(R u81 Z4000 81),Z592⟩,⟨(R u21 Z1140 21),Z2610,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u15 Z1569 15),(R u121 Z2935 121),(R u15 Z1569 15),(R u15 Z1569 15)⟩⟩,⟨⟨(R Z429 u137 137),(R u57 Z2067 57),Z3689,(R Z429 u137 137)⟩,⟨Z721,Z2383,Z4058,Z721⟩,⟨(R u57 Z1245 57),(R u84 Z2677 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1730,(R u126 Z3188 126),Z1730,Z1730⟩⟩,⟨⟨Z497,(R Z2168 u122 122),Z3872,Z497⟩,⟨Z795,Z2416,Z4144,Z795⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u126 Z2796 126),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1808,(R u126 Z3294 126),Z1808,Z1808⟩⟩,⟨⟨(R u15 Z525 15),(R u100 Z2258 100),Z3939,(R u15 Z525 15)⟩,⟨(R (R Z959 u17 17) u20 20),Z2486,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1517,(R (R Z2880 u64 64) u184 184),Z1517,Z1517⟩,⟨(R u37 Z1911 37),Z3328,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u101 Z1936 101),Z3449,(R u1 Z37 1)⟩,⟨Z548,(R Z2272 u124 124),Z3950,Z548⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u92 92),Z2557,(R (R u84 (R Z1040 u83 83) 84) u92 92),(R (R u84 (R Z1040 u83 83) 84) u92 92)⟩,⟨Z1553,Z2899,Z1553,Z1553⟩⟩,⟨⟨(R u100 Z185 100),Z2019,Z3641,(R u100 Z185 100)⟩,⟨(R Z615 u92 92),(R u126 Z2358 126),Z4034,(R Z615 u92 92)⟩,⟨Z1191,(R Z2641 u113 113),Z1191,Z1191⟩,⟨Z1606,(R u121 Z3037 121),Z1606,Z1606⟩⟩,⟨⟨Z469,(R u121 Z2093 121),Z3749,Z469⟩,⟨(R u15 Z778 15),Z2390,Z4071,(R u15 Z778 15)⟩,⟨Z1305,(R u84 Z2686 84),Z1305,Z1305⟩,⟨(R u100 Z1750 100),Z3211,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3914,(R (R Z507 u66 66) u73 73)⟩,⟨Z816,Z2437,Z816,Z816⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),Z2813,(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨(R u100 Z1869 100),(R u126 Z3306 126),(R u100 Z1869 100),(R u100 Z1869 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1959 37),Z3501,(R u1 Z44 1)⟩,⟨Z565,(R u37 Z2287 37),Z3957,Z565⟩,⟨(R u21 Z1080 21),(R (R Z2566 u58 58) u178 178),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1558,(R u57 Z2923 57),Z1558,Z1558⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R Z2034 u36 36),Z3651,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93),Z2368,Z4043,(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R Z1203 u20 20),(R (R Z2646 u83 83) u113 113),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z1630 u64 64) u160 160),(R u121 Z3041 121),(R (R Z1630 u64 64) u160 160),(R (R Z1630 u64 64) u160 160)⟩⟩,⟨⟨Z474,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3817,Z474⟩,⟨(R u15 Z783 15),Z2399,Z4120,(R u15 Z783 15)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2765,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨Z1782,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1782,Z1782⟩⟩,⟨⟨Z515,Z2219,Z3923,Z515⟩,⟨Z822,(R (R (R Z2458 u44 44) u64 64) u176 176),Z822,Z822⟩,⟨(R u21 Z1449 21),(R Z2832 u53 53),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1891 101),Z3318,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u37 Z1970 37),Z3521,(R u1 Z92 1)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2333,(R u81 Z3988 81),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1130 21),(R (R (R Z2592 u82 82) u113 113) u122 122),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1562,(R u57 Z2927 57),Z1562,Z1562⟩⟩,⟨⟨Z404,(R u100 Z2054 100),Z3666,Z404⟩,⟨Z700,(R u126 Z2374 126),Z4054,Z700⟩,⟨(R u84 Z1227 84),(R u60 Z2652 60),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1655 u92 92),(R (R Z3129 u53 53) u62 62),(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨Z478,(R Z2164 u122 122),Z3854,Z478⟩,⟨Z789,Z2411,Z4137,Z789⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u126 Z2790 126),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u100 Z1796 100),Z3260,(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨Z520,Z2253,Z3932,Z520⟩,⟨Z954,Z2483,Z954,Z954⟩,⟨Z1511,(R (R Z2856 u87 87) u117 117),Z1511,Z1511⟩,⟨(R u37 Z1907 37),Z3323,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨Z141,(R u101 Z1995 101),Z3547,Z141⟩,⟨Z595,Z2347,(R u81 Z4002 81),Z595⟩,⟨(R u21 Z1142 21),Z2613,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u15 Z1570 15),(R u121 Z2937 121),(R u15 Z1570 15),(R u15 Z1570 15)⟩⟩,⟨⟨Z459,(R u57 Z2070 57),Z3690,Z459⟩,⟨Z723,Z2385,Z4061,Z723⟩,⟨(R u57 Z1248 57),(R u100 Z2679 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1732,(R u126 (R Z3205 u122 122) 126),Z1732,Z1732⟩⟩,⟨⟨Z498,(R Z2169 u122 122),Z3896,Z498⟩,⟨Z796,Z2420,Z4150,Z796⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2802 u86 86) u117 117),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3298,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z528,(R u100 Z2260 100),(R u81 Z3942 81),Z528⟩,⟨(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92),Z2487,(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92),(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92)⟩,⟨(R u126 Z1539 126),(R (R Z2881 u64 64) u184 184),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u37 Z1913 37),Z3351,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u101 Z1937 101),Z3488,(R u1 Z38 1)⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u37 Z2278 37),Z3952,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u21 Z1044 21),(R (R Z2562 u58 58) u178 178),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1554,Z2906,Z1554,Z1554⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z2025,Z3644,(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z616 u92 92),(R u126 Z2361 126),Z4035,(R Z616 u92 92)⟩,⟨Z1196,(R (R Z2642 u83 83) u113 113),Z1196,Z1196⟩,⟨Z1620,(R u121 Z3038 121),Z1620,Z1620⟩⟩,⟨⟨Z471,(R u121 Z2096 121),Z3756,Z471⟩,⟨(R u15 Z780 15),(R u15 Z2392 15),Z4072,(R u15 Z780 15)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 (R u84 Z2689 84) 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u100 Z1752 100),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3917,(R (R Z510 u66 66) u73 73)⟩,⟨Z818,Z2444,Z818,Z818⟩,⟨(R (R Z1390 u89 89) u92 92),Z2823,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u100 Z1870 100),Z3310,(R u100 Z1870 100),(R u100 Z1870 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1960 37),Z3505,(R u1 Z45 1)⟩,⟨Z566,Z2325,Z3960,Z566⟩,⟨(R u21 Z1081 21),(R (R Z2588 u113 113) u122 122),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u15 Z1559 15),(R u57 Z2924 57),(R u15 Z1559 15),(R u15 Z1559 15)⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u87 87),(R u100 Z2042 100),Z3661,(R (R (R (R Z352 u67 67) u69 69) u79 79) u87 87)⟩,⟨(R (R (R (R Z670 u69 69) u73 73) u79 79) u93 93),(R u126 Z2369 126),Z4046,(R (R (R (R Z670 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R Z1205 u20 20),Z2647,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3105,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z475,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3823,Z475⟩,⟨(R u15 Z784 15),(R u15 Z2400 15),Z4123,(R u15 Z784 15)⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z2766,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1785,(R (R Z3237 u59 59) u191 191),Z1785,Z1785⟩⟩,⟨⟨Z516,Z2221,Z3924,Z516⟩,⟨Z901,(R (R (R Z2460 u44 44) u64 64) u176 176),Z901,Z901⟩,⟨Z1500,Z2837,Z1500,Z1500⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3319,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u37 Z1972 37),Z3524,(R u1 Z102 1)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2340,(R u81 Z3996 81),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1131 21),(R (R Z2593 u82 82) u122 122),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u15 Z1563 15),(R u57 Z2928 57),(R u15 Z1563 15),(R u15 Z1563 15)⟩⟩,⟨⟨Z405,(R u100 Z2055 100),Z3668,Z405⟩,⟨Z709,(R u126 Z2375 126),Z4056,Z709⟩,⟨(R u57 Z1239 57),(R u60 Z2658 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1712,(R u126 (R u121 Z3132 121) 126),Z1712,Z1712⟩⟩,⟨⟨Z479,(R Z2166 u122 122),Z3866,Z479⟩,⟨Z790,Z2413,Z4140,Z790⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z2791,(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R u100 Z1797 100),(R u126 Z3292 126),(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨Z521,(R u100 Z2254 100),Z3933,Z521⟩,⟨Z956,Z2484,Z956,Z956⟩,⟨Z1512,(R (R Z2858 u87 87) u117 117),Z1512,Z1512⟩,⟨(R u37 Z1908 37),Z3325,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨Z152,(R u101 Z1996 101),Z3613,Z152⟩,⟨(R Z612 u92 92),(R Z2353 u62 62),(R u81 Z4004 81),(R Z612 u92 92)⟩,⟨(R u21 Z1144 21),(R (R Z2615 u59 59) u179 179),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u15 Z1572 15),(R u121 Z2940 121),(R u15 Z1572 15),(R u15 Z1572 15)⟩⟩,⟨⟨Z460,(R u57 Z2074 57),Z3742,Z460⟩,⟨(R u15 Z734 15),Z2387,Z4064,(R u15 Z734 15)⟩,⟨(R u57 Z1251 57),(R u84 Z2680 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z1734 u33 33) u36 36),(R u126 (R Z3207 u122 122) 126),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩⟩,⟨⟨Z501,Z2170,(R u81 Z3899 81),Z501⟩,⟨Z797,Z2425,Z4153,Z797⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2806,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1846 100),Z3300,(R u100 Z1846 100),(R u100 Z1846 100)⟩⟩,⟨⟨(R u15 Z530 15),Z2262,Z3944,(R u15 Z530 15)⟩,⟨(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92),(R u57 Z2490 57),(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92),(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92)⟩,⟨(R u126 Z1542 126),(R (R Z2884 u64 64) u184 184),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u101 Z1932 101),Z3352,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u101 Z1941 101),Z3491,(R u1 Z39 1)⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u37 Z2281 37),Z3953,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2563 u58 58) u178 178),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u15 Z1556 15),Z2907,(R u15 Z1556 15),(R u15 Z1556 15)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z2026,Z3645,(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z617 u92 92),Z2366,Z4041,(R Z617 u92 92)⟩,⟨Z1197,(R (R Z2643 u83 83) u113 113),Z1197,Z1197⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z3039 121),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z472,(R u121 Z2102 121),Z3810,Z472⟩,⟨(R u15 Z781 15),Z2394,Z4075,(R u15 Z781 15)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 (R u84 Z2692 84) 100),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨Z512,Z2217,Z3918,Z512⟩,⟨Z819,(R (R (R Z2456 u44 44) u64 64) u176 176),Z819,Z819⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z2824,(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3315 u124 124),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u37 Z1961 37),Z3517,(R u1 Z90 1)⟩,⟨Z567,Z2329,(R u81 Z3984 81),Z567⟩,⟨(R u21 Z1083 21),(R (R (R Z2589 u82 82) u113 113) u122 122),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1560,(R u57 Z2925 57),Z1560,Z1560⟩⟩,⟨⟨Z363,Z2045,Z3663,Z363⟩,⟨Z671,(R u126 Z2371 126),Z4049,Z671⟩,⟨(R u84 Z1225 84),Z2648,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z3117 57),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z476,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3824,Z476⟩,⟨(R u15 Z785 15),(R u15 Z2401 15),Z4132,(R u15 Z785 15)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2777 u53 53) u62 62),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R (R Z1787 u33 33) u36 36),Z3258,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩,⟨⟨(R u15 Z518 15),Z2250,Z3925,(R u15 Z518 15)⟩,⟨Z903,(R (R (R Z2461 u44 44) u64 64) u176 176),Z903,Z903⟩,⟨Z1501,Z2840,Z1501,Z1501⟩,⟨Z1905,Z3321,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u101 Z1986 101),Z3525,(R u1 Z103 1)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2342,(R u81 Z3998 81),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1133 21),Z2594,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u15 Z1565 15),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u15 Z1565 15),(R u15 Z1565 15)⟩⟩,⟨⟨(R u1 Z408 1),Z2064,Z3670,(R u1 Z408 1)⟩,⟨Z715,Z2382,Z4057,Z715⟩,⟨(R u57 Z1242 57),(R u100 Z2676 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1729,(R u126 (R u121 Z3137 121) 126),Z1729,Z1729⟩⟩,⟨⟨Z484,(R Z2167 u122 122),Z3868,Z484⟩,⟨Z793,Z2414,Z4141,Z793⟩,⟨Z1341,(R u126 Z2793 126),Z1341,Z1341⟩,⟨(R u100 Z1799 100),(R u126 Z3293 126),(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨Z522,Z2256,Z3936,Z522⟩,⟨(R (R Z957 u17 17) u20 20),Z2485,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1514,Z2859,Z1514,Z1514⟩,⟨(R u37 Z1910 37),Z3327,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R u101 Z1998 101),Z3632,(R (R Z164 u20 20) u36 36)⟩,⟨Z613,(R Z2354 u62 62),(R u81 Z4010 81),Z613⟩,⟨Z1182,(R (R Z2616 u59 59) u179 179),Z1182,Z1182⟩,⟨Z1586,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z1586,Z1586⟩⟩,⟨⟨Z462,(R u57 Z2076 57),Z3746,Z462⟩,⟨(R (R u15 Z748 15) u143 143),Z2388,Z4068,(R (R u15 Z748 15) u143 143)⟩,⟨Z1288,(R u100 (R u84 Z2683 84) 100),Z1288,Z1288⟩,⟨(R (R Z1735 u33 33) u36 36),(R u126 (R Z3209 u122 122) 126),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨Z504,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3901,Z504⟩,⟨Z814,(R Z2434 u79 79),Z4164,Z814⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2811,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1865 100),(R u126 Z3304 126),(R u100 Z1865 100),(R u100 Z1865 100)⟩⟩,⟨⟨(R u15 Z531 15),(R u100 Z2264 100),Z3945,(R u15 Z531 15)⟩,⟨(R u84 (R (R Z1038 u82 82) u83 83) 84),Z2541,(R u84 (R (R Z1038 u82 82) u83 83) 84),(R u84 (R (R Z1038 u82 82) u83 83) 84)⟩,⟨(R u126 Z1545 126),(R (R Z2885 u64 64) u184 184),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u101 Z1933 101),Z3359,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1864857 ok1864857)

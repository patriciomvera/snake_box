import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2722820 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117659824472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957412) (lf 1513254010252525584) (lf 8523849851)) (node (node (lf 112711552966797) (lf 136353669906516) (lf 112711552966797) (lf 112711552966797)) (lf 3557187605) (lf 14967087323) (lf 3375389)) (node (lf 47830433718279) (lf 139101174472877) (lf 13134568226422340206628) (lf 3457383)) (node (lf 86441664234464075638292494) (lf 1630279) (lf 1957999) (lf 98966515908636))) (node (node (node (lf 13221568645) (lf 12214689846) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 14430134419) (lf 14020088513050138345532)) (node (node (lf 936845489248256140) (lf 15435915366) (lf 936845489248256140) (lf 936845489248256140)) (lf 3691307031) (lf 14832853149) (lf 3522871)) (node (lf 118209782161559) (lf 140200686117051) (lf 61029808365607) (lf 3391869)) (node (lf 35736342732817) (lf 12101532530700077023300) (lf 16040960177) (lf 100066161770526))) (node (node (node (lf 13355786375) (lf 139650862661696) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 990910679573102740) (lf 1148555360443547838)) (node (lf 15944596496389) (lf 8120623129) (lf 52232641437727) (lf 3342673)) (node (lf 119307280490633) (lf 9371806279240076607646) (lf 66527500755017) (lf 105562780467216)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 811059) (lf 12885426211))) (node (node (node (lf 92919001325701) (lf 16913031292) (lf 92919001325701) (lf 92919001325701)) (lf 11879686289) (lf 9076798001593970114710) (lf 3350935)) (node (lf 99516339658901) (lf 9224227824150620029082) (lf 14967087321) (lf 3277149)) (node (lf 981871590655615122) (lf 1728707) (lf 1941739) (lf 100065759117336)) (node (lf 100617059360903) (lf 5436465223) (lf 16712130775) (lf 1376328)))) (node (node (node (node (lf 1204359) (lf 15772057652) (lf 1204359) (lf 1204359)) (lf 385069) (lf 14027432081) (lf 16980599003)) (node (node (lf 43433863667727) (lf 126458199326806) (lf 43433863667727) (lf 43433863667727)) (lf 11363464594523139899412) (lf 9224371956933029675162) (lf 3522847)) (node (lf 47830836371463) (lf 139100905971869) (lf 130307766132933) (lf 3211631)) (node (lf 855771350710796430) (lf 47833655336967) (lf 13503516619794991923246) (lf 10469572636))) (node (node (node (lf 13221666949) (lf 139650191573046) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 51132995510293) (lf 139104999932092)) (node (node (lf 1812111379) (lf 139653412798566) (lf 1812111379) (lf 1812111379)) (lf 135801968320663) (lf 14832803997) (lf 3375433)) (node (lf 100615985488007) (lf 106115691307167) (lf 13208364209916567142438) (lf 3539325)) (node (lf 319523) (lf 12101532530700077006856) (lf 15906709681) (lf 116558836432926))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 1540282755446358038) (lf 8523849849)) (node (lf 46732801155093) (lf 8120705049) (lf 17114587355) (lf 3473749)) (node (lf 118757524684936) (lf 532513) (lf 16712016103) (lf 117657408552976)) (node (lf 810742502202318980) (lf 7315628109) (lf 2023651) (lf 14362001443))) (node (node (node (lf 756688309476966532) (lf 14362001480) (lf 756688309476966532) (lf 756688309476966532)) (lf 12953460881) (lf 14564384921) (lf 3358983)) (node (lf 117110136316053) (lf 68723570810909) (lf 14899970264) (lf 3293535)) (node (lf 1286173) (lf 55530505183301) (lf 1941613) (lf 10201137176)) (node (lf 1035923583082487942) (lf 7449862223) (lf 17114783927) (lf 15436415078)))) (node (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 6107603027) (lf 16846119099)) (node (node (lf 113810124955783) (lf 138552827412566) (lf 113810124955783) (lf 113810124955783)) (lf 103366241173652) (lf 68725718605853) (lf 3260711)) (node (lf 87421443301523) (lf 9298010295745849426076) (lf 1062977070778040484) (lf 3359091)) (node (lf 18144022470681) (lf 127008023109831) (lf 16040911023) (lf 126454307012636))) (node (node (node (lf 1006706695) (lf 116561118134336) (lf 1006706695) (lf 1006706695)) (lf 15906218125) (lf 1531270608053633044) (lf 8523735135)) (node (node (lf 10403094675) (lf 16913358972) (lf 10403094675) (lf 10403094675)) (lf 1107986125593821334) (lf 139103053717709) (lf 3162443)) (node (lf 7896026205551422750854) (lf 140200551866551) (lf 9076870068535266394278) (lf 3506559)) (node (lf 55528894341157) (lf 1679555) (lf 130857723297968) (lf 10604077086))) (node (node (node (lf 40133852209159) (lf 15302418532) (lf 40133852209159) (lf 40133852209159)) (lf 106114751783057) (lf 122610110881991) (lf 211114689265728)) (node (lf 83417800140907063963435012) (lf 12819341499) (lf 14967038111) (lf 3408215)) (node (lf 50029859676187) (lf 12953567408) (lf 15638241449) (lf 136349106503696)) (node (lf 56628540137479) (lf 14832771277) (lf 2056403) (lf 16643981347))) (node (node (node (lf 42333143965709) (lf 1925192) (lf 42333143965709) (lf 42333143965709)) (lf 3691405331) (lf 16711884953) (lf 3178765)) (node (lf 7822122132367603810436) (lf 139101174472891) (lf 1859683) (lf 3375461)) (node (lf 85837127663781805736230924) (lf 55531042086981) (lf 15906676941) (lf 126454038577176)) (node (lf 128104447402149) (lf 16040730831) (lf 2039929) (lf 16912810108)))) (node (node (node (node (lf 78582687194285503361908741) (lf 116560447045686) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128655344124076) (lf 14430150867) (lf 68727732019293)) (node (node (lf 927837191354310790) (lf 15772450916) (lf 927837191354310790) (lf 927837191354310790)) (lf 1499191) (lf 68725718491165) (lf 3391797)) (node (lf 100615985504407) (lf 69823350956063) (lf 1892455) (lf 3449251)) (node (lf 35736342749209) (lf 963883583311200390) (lf 140203773452495) (lf 138548935098396))) (node (node (node (lf 79187223900077411688054791) (lf 12885778496) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879702695) (lf 990910679573217476) (lf 140204310257855)) (node (node (lf 7748434236364146507923) (lf 139654620758136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421721) (lf 1826911) (lf 3293515)) (node (lf 10330320810210796666888) (lf 140200551833759) (lf 9076870067985174806694) (lf 86871082516496)) (node (lf 99517413531813) (lf 1794255) (lf 129757943038128) (lf 139648580960286))) (node (node (node (lf 84122371432583) (lf 1925315) (lf 84122371432583) (lf 84122371432583)) (lf 97318390276241) (lf 8191327264458147414166) (lf 3227907)) (node (lf 99516339626131) (lf 12819325107) (lf 140202699612375) (lf 3539287)) (node (lf 120407194837147) (lf 680003) (lf 893035) (lf 86871619387416)) (node (lf 127005338443943) (lf 13758931085) (lf 1728691) (lf 12215189558))) (node (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 6241869851) (lf 3375385)) (node (lf 47830433718291) (lf 106115557138605) (lf 1053968771944571074) (lf 3506533)) (node (lf 990895282651824268) (lf 125908377182341) (lf 15906480301) (lf 138548666662936)) (node (lf 128104984289445) (lf 16040714383) (lf 16712122584) (lf 12080144436))))) (node (node (node (node (node (lf 1106053) (lf 125356405981236) (lf 1106053) (lf 1106053)) (lf 1044928033423917192) (lf 1712335) (lf 8389615707)) (node (node (lf 1171471) (lf 138552693194836) (lf 1171471) (lf 1171471)) (lf 29140480991253) (lf 14832853203) (lf 3440925)) (node (lf 47832447000599) (lf 139101174472861) (lf 13134550210374361710628) (lf 3506535)) (node (lf 86441664369572614550798358) (lf 47834058006599) (lf 69826438291535) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 15772074038) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 14698569875) (lf 139104127525053)) (node (node (lf 936845489248256136) (lf 15772467302) (lf 936845489248256136) (lf 936845489248256136)) (lf 30239992635415) (lf 139103053766869) (lf 3211577)) (node (lf 100615985488019) (lf 106115691372719) (lf 13208364209916567371846) (lf 3416479)) (node (lf 35736342700049) (lf 12101424440460528091144) (lf 16040927441) (lf 105563719991326))) (node (node (node (lf 11208351879) (lf 589891) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 1761367) (lf 1148555359906676926)) (node (lf 29139004497941) (lf 4362510361) (lf 69825364418591) (lf 3375445)) (node (lf 84122707067016) (lf 1581121) (lf 66527500738633) (lf 13087408144)) (node (lf 99517413499013) (lf 1679437) (lf 679987) (lf 1597475))) (node (node (node (lf 92919001391241) (lf 17046683715) (lf 92919001391241) (lf 92919001391241)) (lf 106114751733905) (lf 14564384981) (lf 3391749)) (node (lf 117108525703317) (lf 1548349) (lf 14967054545) (lf 3342685)) (node (lf 981886983952629915) (lf 1859779) (lf 1958123) (lf 105563317338136)) (node (lf 127005875364007) (lf 6376005711) (lf 16712130743) (lf 14228455508)))) (node (node (node (node (lf 1597575) (lf 136351522422836) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 1712273) (lf 16980598971)) (node (node (lf 87420906365063) (lf 14362173526) (lf 87420906365063) (lf 87420906365063)) (lf 103915996995733) (lf 1810525) (lf 3326241)) (node (lf 47832447049751) (lf 139100905906333) (lf 130307766132901) (lf 3285391)) (node (lf 999886538786652302) (lf 56629748359175) (lf 13503584176538449985582) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 1531274456545771588) (lf 139104060407996)) (node (node (lf 1812127763) (lf 16643981419) (lf 1812127763) (lf 1812127763)) (lf 855784546461073558) (lf 16980353229) (lf 3408201)) (node (lf 118209782210711) (lf 140200686117039) (lf 13208364209366475784230) (lf 3359103)) (node (lf 417827) (lf 745551) (lf 15906513073) (lf 117658348077086))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715618958) (lf 1540278906820018198) (lf 8523849793)) (node (lf 46731190509573) (lf 1405189058732671028) (lf 14967070879) (lf 3490133)) (node (lf 118757524668552) (lf 106115691421873) (lf 15638257833) (lf 125353990062096)) (node (lf 1026915284316102788) (lf 7315496973) (lf 2023635) (lf 15301640227))) (node (node (node (lf 1155085) (lf 15301640264) (lf 1155085) (lf 1155085)) (lf 1466419) (lf 136903762043033) (lf 3383707)) (node (lf 99516339626117) (lf 68723570745373) (lf 14899970256) (lf 3318163)) (node (lf 51129237069845) (lf 55531042054213) (lf 68726792429645) (lf 116558433779736)) (node (lf 1035927981531652230) (lf 7449731087) (lf 16577781975) (lf 1376363)))) (node (node (node (node (lf 1409359877) (lf 12214362166) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 5704933395) (lf 9372081034554964132026)) (node (node (lf 113811198828687) (lf 139652339056726) (lf 113811198828687) (lf 113811198828687)) (lf 99517749035156) (lf 68725718556749) (lf 3309863)) (node (lf 100615582834835) (lf 1564735) (lf 1044961022799544484) (lf 3391859)) (node (lf 18144022470673) (lf 118211393151111) (lf 17114718415) (lf 10469859356))) (node (node (node (lf 2617368583) (lf 117660629778496) (lf 2617368583) (lf 2617368583)) (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 8523735103)) (node (node (lf 14161191059) (lf 17046683755) (lf 14161191059) (lf 14161191059)) (lf 1107989974220062870) (lf 139103053717661) (lf 3195211)) (node (lf 1253401) (lf 140200551866527) (lf 8781695141208057757862) (lf 3309953)) (node (lf 55528357404677) (lf 1794253) (lf 1071986469257216176) (lf 15771877406))) (node (node (node (lf 40133852209157) (lf 15435874371) (lf 40133852209157) (lf 40133852209157)) (lf 12953460911) (lf 119311441649815) (lf 3162371)) (node (lf 86321931657363) (lf 12685107379) (lf 17114587343) (lf 3424599)) (node (lf 10404369013426366930962) (lf 12953551024) (lf 136904835899561) (lf 138548129792016)) (node (lf 10846928735012479320070) (lf 15906513101) (lf 2056371) (lf 16912449571))) (node (node (node (lf 24740957888517) (lf 16643981384) (lf 24740957888517) (lf 24740957888517)) (lf 12282405043) (lf 1117012018962530456) (lf 3522835)) (node (lf 7822230220957683957892) (lf 103916399665309) (lf 6913040483) (lf 3391845)) (node (lf 846763051944411276) (lf 55531042021381) (lf 15906676909) (lf 10201423896)) (node (lf 128104984289447) (lf 14966972615) (lf 991337) (lf 17047027838)))) (node (node (node (node (lf 9463472261) (lf 117659958689846) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 14698586323) (lf 8389501021)) (node (node (lf 44531361898505) (lf 136354743648356) (lf 44531361898505) (lf 44531361898505)) (lf 3691405351) (lf 12839492372788972978204) (lf 3424565)) (node (lf 118208171548823) (lf 69823216672799) (lf 61029942616163) (lf 3187075)) (node (lf 35736342749201) (lf 1035941177349128326) (lf 140203773452463) (lf 139648446742556))) (node (node (node (lf 9597689991) (lf 15772155968) (lf 9597689991) (lf 9597689991)) (lf 12819243183) (lf 990910679573217428) (lf 140203773386943)) (node (node (lf 1220629) (lf 139654889193596) (lf 1220629) (lf 1220629)) (lf 8120623157) (lf 69825364451415) (lf 3342667)) (node (lf 84122774184073) (lf 140200551768223) (lf 1908841) (lf 11275468816)) (node (lf 125905692598437) (lf 1925327) (lf 1007715) (lf 1376291))) (node (node (node (lf 92918464454791) (lf 16643981379) (lf 92918464454791) (lf 92918464454791)) (lf 11879686313) (lf 9076798002144061571222) (lf 3252619)) (node (lf 117108525670547) (lf 12819325083) (lf 140202699579599) (lf 3359067)) (node (lf 120407060603027) (lf 811075) (lf 909419) (lf 10200834072)) (node (lf 100616656707719) (lf 15906611405) (lf 1126035161941164210) (lf 12886278208))) (node (node (node (lf 112710479126669) (lf 125358553464916) (lf 112710479126669) (lf 112710479126669)) (lf 12282388627) (lf 8255168603) (lf 3408153)) (node (lf 17044108140551) (lf 106115557138589) (lf 1876069) (lf 3359079)) (node (lf 1302559) (lf 954875284410613892) (lf 139104127590605) (lf 139648178307096)) (node (lf 128104447385737) (lf 8781650092566125265038) (lf 136905708339416) (lf 13087703092))))) (node (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (lf 1044931881915957384) (lf 14027448465) (lf 8523833435)) (node (node (lf 25840603766799) (lf 139652204838996) (lf 25840603766799) (lf 25840603766799)) (lf 4094074917) (lf 16846135515) (lf 3522845)) (node (lf 47830836371475) (lf 103915996946589) (lf 13134568226422339960868) (lf 3178861)) (node (lf 86441664369572614550765582) (lf 56630151028807) (lf 69826438291503) (lf 105563585773596))) (node (node (node (lf 13221601413) (lf 136351656640566) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 8043744303020015894674) (lf 139105000063196)) (node (node (lf 936845489248239752) (lf 136354877866086) (lf 936845489248239752) (lf 936845489248239752)) (lf 11437260579116744491030) (lf 14832804045) (lf 3350935)) (node (lf 118208171532435) (lf 106115691372703) (lf 13208364209916567371814) (lf 3441021)) (node (lf 10625612834976674545680) (lf 12101532526851584983048) (lf 16040927409) (lf 13087522846))) (node (node (node (lf 11208417415) (lf 1597512) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 52232641372183) (lf 1148553160883421374)) (node (lf 46731190542357) (lf 8120705077) (lf 12913288357382577569822) (lf 3391829)) (node (lf 118757524684948) (lf 532543) (lf 15638257893) (lf 9664266256)) (node (lf 125906229502117) (lf 6241787981) (lf 1666398938913718322) (lf 589859))) (node (node (node (lf 684626317392527492) (lf 17047249022) (lf 684626317392527492) (lf 684626317392527492)) (lf 12953460905) (lf 136903762043093) (lf 3416479)) (node (lf 99516071190661) (lf 35738221977629) (lf 14832836817) (lf 3211615)) (node (lf 981886983818403986) (lf 1613893) (lf 1925347) (lf 10201096216)) (node (lf 127005875298439) (lf 7449747535) (lf 17114783975) (lf 14362673238)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 1728595) (lf 17114816731)) (node (node (lf 96217938927759) (lf 15772336214) (lf 96217938927759) (lf 96217938927759)) (lf 103915996881045) (lf 68725718605909) (lf 3178789)) (node (lf 47832446984199) (lf 7084401006900703232156) (lf 128108474179749) (lf 3342703)) (node (lf 999903581552459926) (lf 56630687948871) (lf 17114718439) (lf 117658213859356))) (node (node (node (lf 7231862348606289805445) (lf 13087801408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992653) (lf 12544200348022960848916) (lf 2089087)) (node (node (lf 82814444134824463330082835) (lf 16644923512) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1107989974220161190) (lf 14832738461) (lf 3457353)) (node (lf 118209782145159) (lf 140200686117023) (lf 131407143297191) (lf 3383707)) (node (lf 811043) (lf 12175328519692063703106) (lf 15638077617) (lf 125354929586206))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 1540282755446259734) (lf 8523817025)) (node (lf 46732801187861) (lf 1531963) (lf 14967038159) (lf 3539285)) (node (lf 17044376608787) (lf 106115624304816) (lf 136904835915945) (lf 126453501706256)) (node (lf 1026919682631049348) (lf 100344827939109294114897932) (lf 2023603) (lf 15435874339))) (node (node (node (lf 15944059559941) (lf 15435874376) (lf 15944059559941) (lf 15944059559941)) (lf 3691421747) (lf 16711885013) (lf 3178761)) (node (lf 117110136348821) (lf 106115557187765) (lf 14899937488) (lf 3514795)) (node (lf 51129505521685) (lf 46734143692805) (lf 13429788191944845393964) (lf 117657945423896)) (node (lf 97318121824421) (lf 14027448519) (lf 16577781943) (lf 1925288)))) (node (node (node (node (lf 2483134469) (lf 13087719478) (lf 2483134469) (lf 2483134469)) (lf 1925295) (lf 6107619411) (lf 2072701)) (node (node (lf 783713206245908614) (lf 126459138850916) (lf 783713206245908614) (lf 783713206245908614)) (lf 846776247694688404) (lf 51132995575837) (lf 3244331)) (node (lf 118207768879251) (lf 35738356211743) (lf 1062975421309026468) (lf 3506547)) (node (lf 35736342749213) (lf 127008023044231) (lf 17114718383) (lf 15771861020))) (node (node (node (lf 2617434119) (lf 125357211287616) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 1531274456545656852) (lf 8523604031)) (node (node (lf 10403111059) (lf 17047576702) (lf 10403111059) (lf 10403111059)) (lf 9076653868811560468630) (lf 139103053652125) (lf 3244363)) (node (lf 1677910037) (lf 105015642808479) (lf 9076843046387410583718) (lf 83572547584016)) (node (lf 55528894275589) (lf 1925325) (lf 130857723101360) (lf 136350046027806))) (node (node (node (lf 40133852274697) (lf 15436636262) (lf 40133852274697) (lf 40133852274697)) (lf 11879702673) (lf 122609976533143) (lf 3187075)) (node (lf 99516071190675) (lf 12685107355) (lf 14966972575) (lf 3473751)) (node (lf 87421711769747) (lf 565315) (lf 16712016041) (lf 139647641436176)) (node (lf 100617059377319) (lf 14832738501) (lf 1859795) (lf 17046683683))) (node (node (node (lf 9887797121270329483268) (lf 16912449608) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550840499) (lf 1794139) (lf 3178773)) (node (lf 1237015) (lf 139100906021045) (lf 106993846205060452603936802) (lf 3424613)) (node (lf 990878240020267148) (lf 125908377247941) (lf 16980484301) (lf 15771828248)) (node (lf 128104447402121) (lf 16040714439) (lf 136905708339416) (lf 100067638165556)))) (node (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 14295916691) (lf 8389500989)) (node (node (lf 44532435656713) (lf 138553766936676) (lf 44532435656713) (lf 44532435656713)) (lf 3691405335) (lf 14832853205) (lf 3522869)) (node (lf 100615582834823) (lf 106115691405495) (lf 57731273482279) (lf 3219847)) (node (lf 18143888220177) (lf 1035945575395639430) (lf 9372022478413690945710) (lf 11275583518))) (node (node (node (lf 10134560903) (lf 136352327729216) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 972894631594852500) (lf 1148555360443678942)) (node (lf 46731190509587) (lf 4362526745) (lf 52232909938719) (lf 3391821)) (node (lf 119307280507029) (lf 7084410014100092207262) (lf 66527500755045) (lf 98965710602256)) (node (lf 99517145063557) (lf 1794243) (lf 1007699) (lf 12080021539))) (node (node (node (lf 92919001325703) (lf 16644595832) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766673) (lf 9076770979996205891734) (lf 3293443)) (node (lf 117110136283283) (lf 16845889723) (lf 140202699579551) (lf 3391835)) (node (lf 120407194820755) (lf 1614019) (lf 876643) (lf 11275534360)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 17114800375) (lf 1376323))) (node (node (node (lf 112711552868493) (lf 126458065109076) (lf 112711552868493) (lf 112711552868493)) (lf 1482805) (lf 6376087579) (lf 3522841)) (node (lf 30238650343447) (lf 139101174472885) (lf 59930162520101) (lf 3408231)) (node (lf 34636696870935) (lf 1026932878448541828) (lf 139104127590573) (lf 86871887822876)) (node (lf 128104984289417) (lf 1712209) (lf 16712007896) (lf 12080185396))))) (node (node (node (node (node (lf 1597573) (lf 12080472116) (lf 1597573) (lf 1597573)) (lf 1044931881915941000) (lf 1712333) (lf 17114833147)) (node (node (lf 43432789811215) (lf 125358687682646) (lf 43432789811215) (lf 43432789811215)) (lf 3557072917) (lf 14832853147) (lf 3440927)) (node (lf 47832446984211) (lf 139100905971885) (lf 130307497681061) (lf 3342701)) (node (lf 87421577519247) (lf 56630687899719) (lf 69826438094895) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 138550679928886) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 1744981) (lf 139105000063164)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 16980353237) (lf 3547567)) (node (lf 118209782145171) (lf 140200686117047) (lf 13208337187768711561254) (lf 3506557)) (node (lf 303139) (lf 12101532530700077023240) (lf 15906709713) (lf 10603790366))) (node (node (node (lf 13355901063) (lf 14227767363) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 1540282755446358086) (lf 9408965512754617893054)) (node (lf 46730922074117) (lf 8120606745) (lf 14967070935) (lf 3424597)) (node (lf 972861642219094152) (lf 532541) (lf 128108608659625) (lf 116557896908816)) (node (lf 125906229436549) (lf 6241755205) (lf 2056439) (lf 14227767331))) (node (node (node (lf 756683911430455428) (lf 14227767368) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879653521) (lf 16711885015) (lf 3547567)) (node (lf 117108257235077) (lf 68723839311901) (lf 122060556402896) (lf 3277151)) (node (lf 981886983952621714) (lf 46734412161093) (lf 2056427) (lf 13087473688)) (node (lf 819750800968704134) (lf 6375989319) (lf 17114783959) (lf 15302197348)))) (node (node (node (node (lf 106662426886276) (lf 139650057355316) (lf 106662426886276) (lf 106662426886276)) (lf 1532077) (lf 5839167571) (lf 17114816699)) (node (node (lf 113810124972175) (lf 136353804124246) (lf 113810124972175) (lf 113810124972175)) (lf 103366241173668) (lf 51133398294557) (lf 3227941)) (node (lf 84022336846697872777953286) (lf 9298023808194401632412) (lf 1062977070778040516) (lf 3482023)) (node (lf 999903581552427150) (lf 56630687883271) (lf 16040911055) (lf 125354795368476))) (node (node (node (lf 1105927) (lf 12885491776) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 1531274456545771540) (lf 8523833455)) (node (node (lf 10134659219) (lf 16912449643) (lf 10134659219) (lf 10134659219)) (lf 1107989974220161174) (lf 16980353181) (lf 3490121)) (node (lf 7895918115861830975622) (lf 105015911309471) (lf 9076870068535266394310) (lf 3441023)) (node (lf 1351717) (lf 1695949) (lf 130857723298000) (lf 126454441230366))) (node (node (node (lf 40133315338247) (lf 15301640259) (lf 40133315338247) (lf 40133315338247)) (lf 11879702697) (lf 12617996332616565440534) (lf 8389599297)) (node (lf 46732801122309) (lf 4228341787) (lf 17114587351) (lf 3359063)) (node (lf 32437673631771) (lf 12953567420) (lf 16712016101) (lf 15771762704)) (node (lf 1368103) (lf 14027432133) (lf 2056419) (lf 1925155))) (node (node (node (lf 24740957921293) (lf 876616) (lf 24740957921293) (lf 24740957921293)) (lf 3557187603) (lf 14564368537) (lf 3211529)) (node (lf 117110136283269) (lf 106115557187741) (lf 14765719760) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 55530236715013) (lf 16980484325) (lf 125354526933016)) (node (lf 92919941079177) (lf 14966989007) (lf 16577650871) (lf 16644374648)))) (node (node (node (node (lf 2483200005) (lf 12214403126) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 5839151123) (lf 8389615725)) (node (node (lf 927837190414786694) (lf 15301697636) (lf 927837190414786694) (lf 927837190414786694)) (lf 103366241058964) (lf 68725718556701) (lf 3309867)) (node (lf 87421443301511) (lf 69823350956087) (lf 1062977070777794724) (lf 3252619)) (node (lf 18144022437905) (lf 1035945575865442498) (lf 16040714415) (lf 136349911810076))) (node (node (node (lf 4764917767) (lf 126456722931776) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 121510330671253) (lf 14093884496544365527102)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 4362526773) (lf 9298154428528259072156) (lf 3260747)) (node (lf 1677910025) (lf 140200551833775) (lf 9076870068535266164902) (lf 85771570872336)) (node (lf 10773132750418740527108) (lf 1695939) (lf 130857454665904) (lf 138549069316126))) (node (node (node (lf 9739988966106397196292) (lf 1925187) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 106114751766697) (lf 9076798002144061571270) (lf 3195139)) (node (lf 117108257235091) (lf 16845873339) (lf 17114587295) (lf 3490135)) (node (lf 102815008792731) (lf 581699) (lf 1117020816129425576) (lf 85772107743256)) (node (lf 96218610196615) (lf 15906480325) (lf 1859763) (lf 12080971828))) (node (node (node (lf 86321394720901) (lf 17046683720) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 6376104027) (lf 3211543)) (node (lf 17044108140563) (lf 139100906021021) (lf 15504023779) (lf 3457381)) (node (lf 990895282651873428) (lf 125907840311429) (lf 16980484269) (lf 136349643374616)) (node (lf 97318121808009) (lf 16040845519) (lf 16712122600) (lf 105565196386356)))) (node (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 7315234829) (lf 14698602707) (lf 8389369917)) (node (node (lf 936828446616682632) (lf 139653278580836) (lf 936828446616682632) (lf 936828446616682632)) (lf 4228309031) (lf 16980353243) (lf 3506487)) (node (lf 118207768879239) (lf 106115691405471) (lf 61029942616103) (lf 3375485)) (node (lf 35736342732825) (lf 57729259970569) (lf 16040960209) (lf 98966650126366))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 990909030104334484) (lf 1148555360443678910)) (node (lf 46732801122323) (lf 8120705079) (lf 69825364418639) (lf 3178833)) (node (lf 119307280507017) (lf 9371810785588751483038) (lf 57731273498697) (lf 100065222246416)) (node (lf 125906229469349) (lf 1925339) (lf 811091) (lf 12214255651))) (node (node (node (lf 84122371432581) (lf 16912449603) (lf 84122371432581) (lf 84122371432581)) (lf 12953460909) (lf 9076798002144061472918) (lf 3326211)) (node (lf 86321931657349) (lf 16845856923) (lf 9371950412022486253726) (lf 3178845)) (node (lf 837756402579759250) (lf 1630403) (lf 1007723) (lf 98966247473176)) (node (lf 127004935774343) (lf 1695823) (lf 16712130791) (lf 1597608))) (node (node (node (lf 112710479093893) (lf 15772319828) (lf 112710479093893) (lf 112710479093893)) (lf 3557187621) (lf 104576584825608357357961242) (lf 3162395)) (node (lf 47830836387863) (lf 106115557073053) (lf 13134568226422340206660) (lf 3424615)) (node (lf 52228882915351) (lf 1026937276495052932) (lf 9298226494919463764140) (lf 11275567132)) (node (lf 792726454291169416) (lf 44535388905489) (lf 2056315) (lf 116560312827956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaca45ec2bf0fb1 0xa5a155c2ab0b9a 0x70e07581c3060a 0xa5a159c273055d) (w 0x112245fc0eb037a 0x8a40b948c1881e 0xcac10c48c3844e 0x1c8c37948c58642)) (q (w 0x179c26d8456918f 0x232e39686ce9193 0x1c8c39048cd8d52 0x233e12480968e43) (w 0x23462e685d70a61 0x234e2e585d10c79 0x10ec2b7802906f9 0x106c30486250872))) (q (q (w 0x5e416a816691ab 0x232c33c48d782ea 0x18942e8843a91b3 0x2376303862491b7) (w 0x1caa46fc40f085d 0x42c225472b8e5a 0x172c22f48e1881e 0x1c2c348445988b2)) (q (w 0x20342b7880288bf 0x238e2e386248d23 0xca410c48e58bf2 0x13cc291431f863e) (w 0x239e23888728653 0x181c31448e98ed2 0x23b6074843a91d7 0x23be367872d0d85)))) (q (q (q (w 0x10b62078447085a 0x1f8a478c56f11b9 0xbf447548f388de 0x23de477843091eb) (w 0x171247cc40f088e 0x18a2335c66b0e22 0x862388c607060e 0x1c6434d48fb8676)) (q (w 0x23f638786d48d37 0xce415548ff8e02 0x17a419c82ae9203 0x241639186c49207) (w 0x1f6c41e85531069 0x21044818810920f 0x242e38c86c69213 0x5c4219890d8d06))) (q (q (w 0x24463038626921f 0x6e40df88990431 0x43e33b810e9227 0x1e2a33bc1b90431) (w 0x86248ac78101d2 0x9941a9491784ae 0x1f8c07487d69233 0x202c07488809237)) (q (w 0x247e2b7862a923b 0x248640780e91109 0xeb434b86eb0d71 0x17842fc46978416) (w 0x248e0ed82b08d73 0xa42492c5e30bf1 0x24a606e892784ee 0xd32495c8c506a1))))) (q (q (q (q (w 0x6e414b492d84ca 0x24c617e8628925f 0xaba499c32d06a1 0x76c15549358bd2) (w 0x12e0ed804a926f 0x86249cc3090c51 0x38c3ff493b8c16 0x86248ac91501c2)) (q (w 0x1c8c34c493d8442 0x217642e800e8d33 0x12d449fc5750c55 0x1bdc38786c8896b) (w 0x250e28184311283 0xaaa4a2c3090521 0xcc410c494783aa 0x1b2e37686ca9293))) (q (q (w 0x11624a5c5dd0bed 0x1cb437d494d89a2 0xac24a8c6f1129f 0x139a4a9c5cb0bb2) (w 0x15bc2d849558956 0x25662f482b092af 0x13ba4adc5dd0bf1 0x135c276495d8916)) (q (w 0xb4411f834092bf 0x258e257893892c3 0xd424b2c3d70b5d 0x96c2dc496784ca) (w 0x1e9400749698aee 0x25ae2f782b08f4b 0x3a4a2c2731289 0x2194414811d0226)))) (q (q (q (w 0x25be181835292db 0x52a4b8c7190e49 0x18442ed497381be 0x1cbc38c86d28c23) (w 0x25d6303863c8e5f 0x8624bbc7170cb1 0x1ad24bcc2f5060e 0x25de1d6800112ee)) (q (w 0xa4a33bc6770525 0x1c8c355497b84e6 0x25fe1d0897d8d8a 0xbde17b830b0431) (w 0x1ac232fc6610cbd 0x19861d686710e36 0x1bcc21585bf09fd 0x862332c6650d8a))) (q (q (w 0xa4c148832f044e 0x1b5a338c2730566 0x1a7e34f86f38dda 0x2512493c0d9124d) (w 0x9e410c498181b2 0x261607589449307 0x17da4c3c6090bb5 0xc741a749898bbe)) (q (w 0x20d41b5882e9317 0x263e2078446931b 0x16c41f685790781 0x16ba4c8c35f0b6e) (w 0x15fc4c9c5b7044a 0x183c10c49958b5e 0x1abe37686ae932f 0xc7a33ec6670cf9)))))) (q (q (q (q (q (w 0x26661a9835105fe 0x1e024cdc36b0855 0x242c392499d818a 0x196c32c80009217) (w 0x8fc11c834c8cb3 0x267e1fe85ae8cb7 0x16c42db83d30afd 0x268e0ab818c9343)) (q (w 0x200a4d2c41f0c21 0x205a4d3c7fd06d6 0xaba4d4c81d06d6 0xa3a4d5c1e31306) (w 0xb742ed49ad84e6 0x1a8633386a0935f 0x1a724d8c1d90431 0x1a5410546678cce))) (q (q (w 0x1a5635a83ac8417 0x86234ec2ed0431 0x1e1435ac30505e6 0xb5c33b49b39076) (w 0x1aaa33bc5670ba6 0x9c14849b5918e 0x26e61138290936f 0x26ee16182bd0fe9)) (q (w 0x26ec40882b90fed 0x26fe38786ac937b 0x10c24cec0c91339 0x15f428849c192fa) (w 0x2716482867a9387 0x194e32a86530001 0x265a32ac3270c7d 0x271421749978ace)))) (q (q (q (w 0x1f6415e87da938f 0x272e0ee87da9393 0x1e824e6c6070c7d 0xde428949cf81fe) (w 0x19fe38d867e93a3 0x176a130c2610141 0x2e24e9c41d04f6 0x36e06d89d582aa)) (q (w 0x20424ebc3330c8d 0x1cb435449cb9396 0x276e03180a293b3 0x275a4eec04d074d) (w 0x1a7c22549d78c1e 0xbe434e469f854a 0x277e113830e8d3b 0x17f24edc26713b5))) (q (q (w 0x10842ed49e188e2 0x279639686f093c7 0x279e18d810b0d3d 0x27a62db83d30b61) (w 0xd4a4f5c2410131 0xa4401381cb0442 0x148c2dd863693db 0xe1c261844c93df)) (q (w 0x112c2df852293e3 0xd3c128869c93e7 0x3143c149f586a2 0x27e624b88de93ef) (w 0x172c21c49fb818a 0x27f623684a70bf2 0x1734313850b051d 0x142e2fe85f90b8e))))) (q (q (q (q (w 0xd3c1a9825d1189 0x1ae623386b893ff 0x174c500c221051d 0x4e2501c2250c4e) (w 0xc7a46cc9f111b2 0xa3c1a789ed038a 0x281624b842e93db 0x281e0a781510d2d)) (q (w 0x18da504c9c50271 0x17e2397c8c10e5e 0x15242fb4a0b88da 0xcfa507c5df141b) (w 0x4ba508c20d041e 0xea2097c0050006 0x2824218497d92fa 0x1bd2509c191018a))) (q (q (w 0x26dc4d6497192e2 0x108422e49b784e6 0x285e093885c942b 0x28661a98221052d) (w 0x10ba50dc4c31171 0x1a7250ec8c111de 0x86250fc2fd1162 0x1902177c2ef05fe)) (q (w 0x12840b34a2189ae 0x4e2511c17302f2 0x263421849c7938e 0x242648487a2944b) (w 0x14a4513c8ff0895 0x3d407f89089453 0x9d40e5828e9213 0x23f42254a2b841e)))) (q (q (q (w 0x1c8c37e46ad8d5a 0x11c02482b091fb 0x28be0d78296945b 0x1a5a518c9b50749) (w 0x72a2c2c5830b0a 0x1ab41d24a338056 0x233646683a48d5b 0x1ab6207898d0d59)) (q (w 0x112a51ac03f0291 0x103c1c388df11de 0x52c00f8292946f 0x94c1a84a3981ca) (w 0x1bb438185269477 0xbba36bc6d70b82 0x1bb61a883530646 0x94c10c82ef1315))) (q (q (w 0x1a7a4c5c6ed04be 0x27b236bc44b0dae 0x11fa4f6c31f05f2 0x242c3104a3d82a2) (w 0x1bd251fc4331217 0x143414946f58e32 0x29064a084fe8a1b 0x189a521c15102dd)) (q (w 0x1cb43404a458ad2 0x54451e816f0db6 0x97c18f4681882a 0x1c0236dc34f06a6) (w 0x125c51b47018e1e 0x23f647e86c4947b 0x291e20789a70861 0x13b2524c40309d9))))))) (q (q (q (q (q (q (w 0x13a2525c403099a 0x4740f44a4d8942 0x293e15682af0472 0x224445d84c30f6d) (w 0x73c07a82b094a3 0x10ac30d850494a7 0x1bda52ac6c30de2 0x740a246f78e1e)) (q (w 0x15242fe470f8292 0xa4416889de94af 0x8e41a849df8526 0xbe434e831f14b3) (w 0xd4c12e831e94b7 0x2341254a5d869e 0x1a7452d831f04a2 0xd4a52dca5d05f2))) (q (q (w 0xcac462869d04ba 0x174c1484a5f93ea 0x122c05d862914c3 0x1412531c42b0862) (w 0xa440d785d3148a 0x97c10c4a45852e 0xd3c1a9831d0646 0x299e52c82ac94cb)) (q (w 0x862534c3230bd2 0x55c1704a6b863a 0x17a419382ac82af 0x7400f829694db) (w 0x29c62b7862694df 0x29b2539c4690291 0x27943674a7584e6 0xe1c1b5844b0a06)))) (q (q (q (w 0x8ec49e49e589e6 0x3845028796927b 0x10429a4a778176 0xa5c13a893c94f3) (w 0x10f253dc3530522 0x175c1474a7d81d2 0x2a062eb829294ff 0x23141a8823d0c7d)) (q (w 0x197e32f80009507 0x5bc0b8806f140d 0x131c22c4a858326 0x2a262678458950f) (w 0x21450382eb1509 0x1a1c0c28183010e 0x1a72042c1930d06 0x1924414408784a6))) (q (q (w 0x281e1918a6685d7 0x1a72533c1e50561 0x2a161a983510646 0x63a545c3870dad) (w 0xb4419f4a8d811a 0x111c0bf816e951f 0x1c8c38c86d10d06 0x2522341c6c50d8e)) (q (w 0x84c18746c5866e 0x25260e382928d8f 0x60a548c5810c7d 0x10c42158a9382d6) (w 0x1cb438c86c30d0e 0xdac22486cf0da6 0x90c1564449881e 0x181c19b863f0487))))) (q (q (q (q (w 0x8fc15846878bd2 0x864367c2730566 0x1492369c5c70c16 0x17b41594a9589e6) (w 0xacc3678a8e952f 0x26e64dc8292951f 0x2a6600280030261 0x63a4e0c9c10749)) (q (w 0x2a6e19a82ab0482 0xaca54ec2390555 0x4f41158a9f8d8a 0x25e4148828f1222) (w 0x2a862f482730d0e 0xe1c551c4f30a4d 0x1b3c3388a8e954b 0x2a7a553c2730522))) (q (q (w 0x17a41594a9f8bd2 0x1a1c4bc4aa9864e 0x265c31f4aab84e6 0x2abe0628a3c955b) (w 0xd42504ca090869 0x103c36b4ab1863e 0x27641d24ab3870e 0xc07846fb8df6)) (q (w 0x1c6437f49d98012 0x1c6611e89968dff 0x86255ac4b909d1 0x281255bc30105e2) (w 0x84c1884a05819a 0x8f44e64ab9841a 0x13dc2974abb956e 0xc8c54e8350957b)))) (q (q (q (w 0x28762078a1c953b 0x52c55fc0210879 0x111a560c5cb01ce 0xc941554ac3870e) (w 0x1a263538688958b 0x265a55ac48b1569 0x2b1e32286410b2a 0x15dc2b78a330525)) (q (w 0x23b422088db0bb2 0x28ce074846f094e 0x2b2613981191205 0x16344eb88fb158d) (w 0x42c41348fb8bca 0x21c5324acb8f6e 0x97c1a94087950a 0xccc3204acd85f2))) (q (q (w 0x189a567c9970432 0xa4453d85d30ac2 0x191253dc2fd069e 0x18a2321c6430b8e) (w 0x2272322ca031276 0x72a568c87506d6 0x233a011c0230452 0x10c4f548cf87f2)) (q (w 0x184e2b386128087 0xe5a2cec5630b39 0xd7c1cd439786be 0x13e61b184f88737) (w 0x10921ccc35f0731 0xd741bd442586c2 0xdf61ae837c86f7 0xe721bfc35d06fd)))))) (q (q (q (q (q (w 0x15842bf439d86be 0x27ae2f182b28aff 0x15b2569c5e30bed 0x6a40e9456d8ab2) (w 0x6de0d381b683a7 0x16222c5c55b0b15 0x157427a45898ab6 0x2a9629f8aa489eb)) (q (w 0x280a4f8c0ff13e1 0x17b44d54a03860e 0x84610889909357 0x2352484c1031211) (w 0x12f434048d5877a 0x16162ad85848d03 0x2338c6cf0ce1 0x195c000465d8cba))) (q (q (w 0x6633180188003 0x2b201cc6690071 0x1ac41d640ad8ce6 0x198e35983ac8caf) (w 0xeb2334c6b70759 0x1af41e643ad8d76 0x11fe36e847e879b 0x171227ac6ef09e9)) (q (w 0x1c542e246738e26 0xe639680388b8b 0xf3200cc7230031 0x1c8c23f43cd8e46) (w 0x19ce391867288ff 0x2b2342c6a70d09 0x1c6c32b40ad8d4e 0x638e80008caf)))) (q (q (q (w 0x1a3a331c71d0cc5 0x1c2c334468f8e2e 0x1a9e37586e88cd3 0x1a2a32ec6eb0cb9) (w 0x2164007468b8d4a 0xede1db800e8d4b 0x3a1b0c361001d 0x1f0c007435d86ba)) (q (w 0xd7e1af800e8d63 0x3a1b1c363001d 0xef400743b18762 0x1ace3ef800e877b) (w 0x3a35bc851001d 0x212400746bb908a 0x1b76416800e8d7b 0x3a374c861001d))) (q (q (w 0x213400746eb90ca 0x1c2e40a800e8ddf 0x3a389c855001d 0x1fec00747158ece) (w 0x1c6e3a1800e8e2f 0xf02007c787001d 0x1c1e0400d801a 0x2e00583c0800f)) (q (w 0xaaa1e0c1ad09e9 0xecc46a44f59356 0xd2e1a58aba8e3b 0x1b72391c53f13c9) (w 0x72a396c11d0226 0x1d0e14989b9003e 0x1c005800d10b9 0x44c1ae4767915a))))) (q (q (q (q (w 0x44c42e4787823a 0x17b429a47c3823a 0x96c18647df83ba 0x18ac31285b90c16) (w 0xc3a186c5510ade 0xa4c28882750ae6 0x15440df8a81052e 0x28143418a368ff7)) (q (w 0xe1c20780cd05d2 0x101c2d74683892e 0x134c00548158ae2 0xc3c148482d8992) (w 0x21162e9860f1372 0x21260df82770525 0x1aca426c6c51269 0x1fd2428c0d701ce))) (q (q (w 0x201242ac2bf058a 0x16c242cc7fd070e 0x21962a588618b1a 0x25d432082470679) (w 0xb1440648d58c0e 0xffc1e649918c9e 0x15ac24c836900e2 0x227c1b58876879b)) (q (w 0x12660de829287ff 0x150c44f49ab84e6 0x150c3d349e590ee 0x193445d4abb8f5a) (w 0x76c1b04ad58c9e 0x100c2734ad792a6 0xd7256dc4d315b3 0x150c43a4add883a)))) (q (q (q (w 0x1b44874adf913a 0xcc449e437386e6 0x23441028203055a 0x7742f4858d0a96) (w 0x16342a588d0921f 0x47408986b295c3 0x474089871695c7 0x16340ee853095cb)) (q (w 0x17a42a884f715cf 0x1c66111871895d3 0x2bae1a786410c86 0x2adc1a5832b06a1) (w 0x94412e8a6a8697 0xd42576c353069e 0x2adc1288aef8646 0xd2c1a74af195da))) (q (q (w 0x2bce013828e8697 0x864515ca2b04ea 0xd4c1a78a030476 0x8c0bc4af594f6) (w 0x104c208897695ef 0x104e06284348823 0x18ac31482251275 0x178423285f8844b)) (q (w 0x25de30386409277 0x72a57ac2fd15e9 0xa3c14880270456 0x2be631586290ba6) (w 0x28ae13a8a2b0521 0x94612e82510431 0x2e20abc27502ad 0x55413b8421024a)))))))) (q (q (q (q (q (q (q (w 0x179c4bb412581b2 0x20a419687a084bb 0xc9419387b895f7 0x182c3144afb95f6) (w 0x2bfe077843a95fb 0x1c005800d0db9 0x1c00586ea9603 0x4b450b4b03916a)) (q (w 0xd641aa842a942f 0x2c1e2bb8910960b 0x156432b87050ad9 0x2c2613982908e0b) (w 0x2b1a585c33912ed 0x2c36193834d05f2 0x19962b583710cc9 0x1e62587c0370a4d))) (q (q (w 0x2c22588c2fd05f6 0xd45874b1385fa 0x2c562c685b6961f 0x26b258bc4f309fd) (w 0xf242824b1985fa 0x16343214b1b878e 0x2c7e2798b0e963b 0xd72590c5690c49)) (q (w 0x17bc1594b238056 0x2c9e07786e8964b 0x6040c282cf02a5 0xb3e41d8b0082a7) (w 0x2c062ac855d09fd 0x2c1a594c59312e9 0xc2414b4b2b860e 0x16440f18530965b)))) (q (q (q (w 0xc9c5758b0c965f 0x2c3774aeb8bd2 0x2c36446800d000e 0x1902598c3230699) (w 0x2cce3038b2b0d8a 0x2ab259ac8c5158d 0x2ab612f8253118a 0x2c2259bc36f0749)) (q (w 0x1d9a59cc2fb01da 0xf541be4b3b8c12 0x37459ec43b087a 0x182c3134b3f800a) (w 0x25d41238ace9683 0x72a12ecb2b04ba 0x14da5a1c9ad136e 0x15dc3134b458b22))) (q (q (w 0x2d0a5a3c21912f2 0x27ae4f58a8f1422 0xf545a4c00706f9 0x14ba5a5c43b087a) (w 0x2b1a5a6c63d0b9e 0x2d3e18286b50676 0x2c0a5a8c9050861 0x2c02581c8b5001a)) (q (w 0x4ac4814b53918e 0x27d4123869c96ab 0x86252dca5d14b6 0x22d252ec25f04a6) (w 0x2d5e2b185670c7a 0x13fa5acc59b0c85 0x8c0b94b5b918e 0x159427c4b5d852a))))) (q (q (q (q (w 0x2bce579829089f3 0xd825afc5811529 0x9cc5aa4b618842 0x2d8e2c9899496ab) (w 0x2d962ba84b111b9 0x95612a808d0141 0x2d9e2ca833b0c7d 0x2da607686b50521)) (q (w 0x13fa5b5c0fd0f55 0xdf25b6c3690ad6 0x1b2c2154b6f87ae 0xf842914b718df2) (w 0xe041d043e187ca 0x162e384858a87cb 0x1c260ea83370559 0x6e051801b0141))) (q (q (w 0x115a5b9c1d50559 0x8740db4b7589b2 0x2b9e2a58ae6836f 0x11c1f984550731) (w 0x184e16e861288ab 0x11ae2f0846b0bf1 0x44408b8a390d65 0x2de62a787e696ef)) (q (w 0x25a5bdc0e10521 0x132c0c6818b048a 0xb743134b7d8772 0x280c10c8b7f8ade) (w 0x1fb417e83530476 0x2e0e32487f29703 0x286646282f91431 0x1fc25c2c5e91399)))) (q (q (q (w 0x192c3f94b878c9e 0x2e2e32687ee9713 0x9cc426822b1221 0xcfc1574b8d935a) (w 0x9cc2e3860b0d9e 0x2e462f18b8a971f 0x127c28384250bb5 0x189c31480d51456)) (q (w 0x2a3c553833f135a 0x9cc3f686cf055e 0xd0c2138b91171e 0xcfe3f9844302f6) (w 0x141e479891b0289 0x52406a803f0d65 0x11a41588aa71472 0x2a3e13987ed0bde))) (q (q (w 0x2e3e1398b910561 0xfc0a484711715 0x35407286b3171e 0x2e2c5c886709717) (w 0x1fcc3f6833f0f3a 0x141c1a18a8f0fca 0x1fb4043433f84fa 0xcfc5558b8c8a0f)) (q (w 0xcfe3f685070fb6 0x65418c84c30891 0x1dfc3f387db0fe6 0x1f945898aa111e6) (w 0x39451c89851292 0x46457181210f3a 0x1fb4139833f01ea 0x11c4492433f8fc2)))))) (q (q (q (q (q (w 0x19c625384408a0f 0xd2a547c56f0c49 0x2bba550c3270bd2 0x29941788ab714ba) (w 0x1fbc16287db1717 0x1fb419f87d70a0e 0x2bd45c0834e867f 0x2de25c0c7ed05fa)) (q (w 0x1b0c150894f154a 0x1f943f488df146e 0x17e42fe86b90bbe 0xaec06687ef08e2) (w 0x12bc3bf8b810fae 0xcfc3ec87e10916 0x23942d384ee971b 0x19125c7c4710bfa))) (q (q (w 0xbf41a783530476 0x2e3c3f782bb0fae 0xcfc3ec87ed171a 0x17f42d388e48c8b) (w 0x28cc3eb82bb0fde 0x1f8c47984a709de 0x191619f87d90c8a 0x239627785a70c49)) (q (w 0x253c22582a11549 0xdac21586c31196 0x2394245854f0fce 0x1fa43f1840f070e) (w 0x177c51985c70fca 0x11c42fc85fd0d72 0x22f415b87ef0fae 0x1f643f086450fb6)))) (q (q (q (w 0x256c5c4433f867e 0x22f63a1814a8c8b 0x299a472c7d71236 0xcfc5c34a678bda) (w 0x19162388644970f 0x1fa25c4c4710bf1 0x141c3ec4b8d94ae 0x2e1c32287ee971f)) (q (w 0x1882322c33f0fe2 0x16ec14288c1156a 0x1bdc39384ff0a0a 0x1b0c36486cb1196) (w 0xa161b5840f0862 0x16ee2dd85bf147d 0x16f437c86cb0865 0x16f62dd862109fe))) (q (q (w 0xe6251fc1210289 0x17cc3f74ab587da 0x2ab25c3c53b13c2 0x1fba5c8c5e50b1a) (w 0x1f644f08b938576 0xb4c5568a4f0b4a 0xc841a7869d0fae 0x1f6c5c8825314ba)) (q (w 0x1f62169c7ed0c8a 0x17742f487ef0576 0xd3c34e87d705a6 0x1fb41298a5d0642) (w 0x256a169c6450fb6 0xaec3f7832188e2 0xcac34e87d90fae 0xb4c1a88353064e))))) (q (q (q (q (w 0x2ab632287db0fda 0x46c3bf8a3d0fc9 0xb443f6834105de 0x186c51b4a3d81ea) (w 0x1acc08f87e5050a 0x1f8451e8ab901be 0x2ab45c3833f0fe2 0x19143ed835306a2)) (q (w 0x52405780f50176 0x1fc2142c7d70296 0x2e5619f8a3d8c92 0xd025cbcaad0fe6) (w 0x214407181171572 0x1dfa5ccc2d101d2 0x28dc142849705f6 0x1f9c3f28b990fc6))) (q (q (w 0x178405d80f50fd2 0x52452b854f0bc6 0x11c44f08b890296 0xd441a98b970fde) (w 0x1f6c19f87f10fc2 0x1f92142caad0c8a 0x122c51b8b978d72 0x295c2d687e909de)) (q (w 0x2e6607a80bb13c2 0x2e645cdc6490fdd 0x1fcc19f87f10fc2 0x5240a58285155a) (w 0x2db40d885849733 0x1a6c37a85230512 0x18820d8c4f30dfe 0x6c439280850ad6)))) (q (q (q (w 0x13bc1c3848b0d02 0x153c2d687e90fce 0x130c3f789e114ae 0x64c15d826d0636) (w 0x1f643ce87e505d2 0x2b8c08b811f0efe 0x246c073885101c6 0x2ec07a8b990fc6)) (q (w 0x1f743dd814b0292 0x18045c387e10fd6 0xcfc3f88aad0fe6 0x297416682690e76) (w 0x19143ed87ed050a 0x16162388b9a850b 0x1fc455687f3050a 0xaec3eb4285867e))) (q (q (w 0xcfc2c287f08b5b 0xff44ae86208b0b 0x1c9c14483a909fa 0x1b2c333866b137e) (w 0x10c436686c30d92 0x9b434dcb7906d6 0xd3c17189250fb2 0x1a6a37fc40f0c02)) (q (w 0x1b6c207860105c6 0x1bfc19287d904da 0x1a6e3f0804d0fda 0xd3c26582d502c9) (w 0xec4f6818f0312 0x3542fc80670b9a 0x1a6c3eb80e114b6 0x2ec5ca87ef13c2))))))) (q (q (q (q (q (q (w 0x1fc43f681450e1e 0xa1432287db067e 0x17342fc41898b0a 0x13cc5bc469b96ee) (w 0xe1c22586d10ce6 0x1a6c3eb826d171a 0xcfc3f8860113c2 0x3d42c2840f0fc2)) (q (w 0x2e6c0c481190fb2 0x1f620c4c33f0fe2 0x2e3c3f74585924a 0x1a6e19f87f10c92) (w 0x26fc1c3836b0749 0x153c36a87e90fce 0x1a6c08588c114ae 0x19243f7847113c2))) (q (q (w 0x1f840c4879d0986 0xa14026833f0fe2 0x1334020839a8313 0x2e5a34dc45b08ba) (w 0x16b43ec41898312 0x1fc40c48b9a8b5b 0xfc53c4189867e 0x6265c381888dff)) (q (w 0xc9c195869d0b59 0xb4c3f6835106a6 0x62455687f285a7 0x191416987da8313) (w 0xcfc3f887ef1706 0x23942868a7c85a7 0x14363f187d71236 0x12942d6c54f06f9)))) (q (q (q (w 0xf3c2d648e58876 0x172c472843709de 0xa2221bca0b1582 0x60a2d6c1af0cce) (w 0x1c9434481b1029e 0x6c2394c2e90e52 0x16d40428a5d059a 0x1ca431085690ad6)) (q (w 0xc6c08581930d02 0x12e41fb84d50f3a 0x153c20187e709da 0x1dfc02c82e90e76) (w 0x12a405d88510016 0x10f4245849d094a 0x143413684370872 0x1f643f48601070e))) (q (q (w 0x178c2ef87e50fe6 0x14ec2e585cd0bba 0xb4c4f08a0b1276 0xa140c487e311e6) (w 0xcfc3f886450fb6 0x1f743dd87ed0fc2 0x48422d40858fd6 0x6c60f082aa8313)) (q (w 0x11720f0c05f0295 0xbba142c12112a6 0xd3a166c2ff1506 0x2302169cacd118a) (w 0x15043f443f78216 0xf40a544378fc2 0x2a04289443d828a 0x191646786468a1b))))) (q (q (q (q (w 0x191204bc097031d 0x71428846458ba6 0xbf451e46818ae6 0x214646588c08e53) (w 0x231c21882870a05 0x13dc28848cf920a 0x23ce2a785f691cb 0x2a92121c2470485)) (q (w 0xdac209491b839e 0x24ee1c3844c8827 0x1aca4aec04503d1 0xabc15680af008a) (w 0x113447f852293db 0x15bc47188f2947b 0x295e347869491c7 0x190c3208243132d))) (q (q (w 0xdac4a14a5b8d8a 0x2a0e279853f14f3 0x2c22556c8f50fe1 0x27b61398af313da) (w 0xb043ec827314d1 0x1fb434e80850eba 0x29a439487f294d3 0x29a64f8879c8e53)) (q (w 0x27ce465894f13e5 0x14c1b780c10031 0x1a5c32f81b300e6 0x53c1f583ad03a2) (w 0x148c552814d02a2 0x1c040c1818516da 0x1b4436a8689118e 0x27c4261831b0db2)))) (q (q (q (w 0x2ac4279879d0322 0xe1c2a782530fce 0x1f643f481030fc2 0x24942ef87f30a76) (w 0x11b4505895b0bfa 0x1d743f587dd0f76 0xbec3bf82f9010a 0x1fc43f6869d046a)) (q (w 0x1fbc35c87e505fa 0x2ac453440198e52 0x283c12987e10fd2 0x10bc36188cb0fda) (w 0x1d740628497081e 0x1ce35c87e5010a 0x3d40818aa90fb1 0x1f840ce80550272))) (q (q (w 0x1cc3f98a5f0e76 0x103c21786cd0cfa 0x643f18497018a 0x1ca43f786b90fca) (w 0xbe417e877f0fe2 0x1d743f682fb0d3a 0xcac1a74019810a 0x174c500899680e7)) (q (w 0x17dc2d2863c8183 0x6403980c10bba 0x4e4428867880e7 0x1e7405d80ff032e) (w 0x12e426b834f1432 0x2143ae80550032 0x3063f68a5f0e76 0x6ce19385e913d9)))))) (q (q (q (q (q (w 0x1fbc1a980c100e5 0x640d987d90582 0x1f943f080850eba 0x1f6416087ef0d72) (w 0x2143ae80190366 0x1cc23687e280e7 0x1f6416087ef12b6 0x64042875d0366)) (q (w 0x1540cb813880e7 0xa4439d867d0176 0x230416c82690db2 0x640bd84c30682) (w 0x40c14c80730fe6 0x1ce11d80850eba 0xd4c03986db0f39 0x1f8400c87ed069e))) (q (q (w 0xd4a039c6b90fca 0x26b44f6831d127a 0x1fb403987d90bc6 0xc7449e40738032) (w 0x1fb41a78a850183 0x1fbc16087d9135a 0x2143ae87e300e6 0x153c0e540738032)) (q (w 0x1734579828f0442 0x1cc2368a0b0bfa 0x26b2039c01906a6 0x1cc3f740c18182) (w 0xd4c06087d90582 0x2143ae87ed069e 0x129c31540198032 0x6ce520843080e7)))) (q (q (q (w 0xb1c3f782b90b09 0x2143ae80190fae 0xe9409b844a8397 0x233c35586d1026f) (w 0x1fa41b584f3070e 0x14ec2a785490fce 0x119c3f2840f0fc2 0x1f642f18a0b0fc6)) (q (w 0x1f5c16387ef0572 0x17dc042875d0032 0x1fbc15c87d90bc6 0x1d7400c87d7058e) (w 0x26fc09b4019810a 0x10c436186c91196 0x640e54137881e 0x25ec0d787228033))) (q (q (w 0xdac09b80bb026a 0x1f845bc8387081e 0x1f942f18a0b0fc6 0x2724569853b0d72) (w 0xb243f782c30fae 0x2143ae80190fb6 0x72c50787e88397 0x643ed82c90fde)) (q (w 0x252200cc0850eba 0x40c22541cb81d6 0xd345988a6a846b 0xd3c16d893c85b3) (w 0xa421d43eb86a6 0x1844b945858872 0x1a5e29d85f68b4b 0x17dc394c5550fb9))))) (q (q (q (q (w 0xd641ab82348e77 0x233e2ca86428f3b 0x27263218249031d 0x13aa476c46f11d9) (w 0x6fc14b49ed8816 0x17942c6863c9403 0x235e03f88d694bf 0x190a534c4cd15b1)) (q (w 0xb6c535c59309a6 0x12ac0b08163001a 0xafc4154161895e 0xfae1f5829682c7) (w 0x25ba542c3030c55 0x9944994ac184ca 0x2b8e26b864295b3 0x258a598c39b08c1))) (q (q (w 0x101c2774b778c0e 0x2e0e3038b6696f3 0xfce22d83f308b9 0x50a5c3c4710289) (w 0x99c0524b8d80c6 0xb7c16d8640971f 0x2e564df83a485bf 0x27825cbc7290bf9)) (q (w 0x11b42fe4b998e52 0x2e7635783a49737 0x2e7e22b804708b5 0x17da1c9c39308b1) (w 0x1ca63948ba18bc2 0x1cea5d1c56f0a21 0x324218473b8bbe 0x213a5d2c35506b2)))) (q (q (q (w 0xa4c0d781bf0e46 0x2ec2aa85f70b9a 0x40c1aa83590862 0x24145d287f90fba) (w 0x11b4423879d0da2 0x1e7642184710eca 0x139a3eec54f0bf9 0x1e745cb48438972)) (q (w 0x1ca439d884b10a6 0x17410247299026 0x1e7602e81428e77 0x19ca12ec5e704b9) (w 0x47c0a4484784da 0x214e2458624909f 0x24625cbc2c11025 0xcfc3fc8ba585fa))) (q (q (w 0x994495433f8576 0x19243fc8863159a 0xcfc42f82bb010a 0x2e5c3b2816310ae) (w 0x5d43fd40859026 0x15bc1bd80e5004a 0x6fc289851107ae 0xcfe26784e682c7)) (q (w 0x93c100823f06a1 0x24ae2b78b409027 0xe4a5cbc23b0b69 0x18342444393823e) (w 0xfc43214ba78992 0x107c5cf4ba987de 0x2eb62aa85fc9757 0x216a2fdc54d0bf5))))))))) (q (q (q (q (q (q (q (q (w 0x247a042c0850e52 0x15542fb47298612 0x2ec60d78206975f 0x16c25d9c1af0a2d) (w 0xe6c22b4bb58b2e 0x2ee60708176976f 0xac25ddc41f08b5 0x7741014bbd84f6)) (q (w 0x99413c8a4e977f 0xc9c1a88b9114ba 0x217c32488630bd2 0x293e04288571716) (w 0x19025c8c5e311e5 0x2f0619c89030ba6 0x2f0e27f848b1641 0x20aa5e2c2830ce5))) (q (q (w 0x216c3278bc7949e 0x17641574bc99732 0x2f3625384389797 0x2f1a5e7c4a711b9) (w 0x2f1e5cc885b058a 0x23ac264816105c1 0x2aac5998b470d8a 0x181c56486871656)) (q (w 0x217c32688630bd2 0x215c5278bc91056 0x1fe41398b9910b6 0xac20b0c085178e) (w 0x3a4149468783ba 0x8401481468ff3 0xfc0208284828f 0x178c50542858bde)))) (q (q (q (w 0x293e2eb82b090bf 0x2e660df80d50525 0x2ca25e3c4cf0c79 0x56c05c4b2989a6) (w 0x73c29540b98846 0x14ae0df897a82b7 0x2d8e1d7840316c5 0x2c003800d0d79)) (q (w 0xccc0ab4bc990fe 0x35407286bc82af 0x116c1ca8b6097a3 0x5d25b0c5eb08b2) (w 0xa3a5e9c4ad00f6 0x245a5eac1bf04ea 0x93c2d84917849a 0x2f5e31582f70b22))) (q (q (w 0x2f660ec824f0409 0x14ba5edc5ed0559 0x17ac1cc4bdd8bca 0x14da5efc5310a66) (w 0x7225f0c58d0bca 0xc243c241c98056 0x149c11b81d297c7 0x13dc3ef41d38a46)) (q (w 0x2fc067865e97cb 0x2c006871497cf 0x5925f4c775000e 0x1b145c2416585b6) (w 0x2e16168821885b7 0x2fae3148625045e 0x2fb6013801d03fd 0x2dd62f3841f16e9))))) (q (q (q (q (w 0x26e20b2c1650315 0x11a422c4bef81ca 0x151c5f24bf18242 0xb342e98a0697cb) (w 0x17a4193834f05de 0x1c8e2078722859b 0xe1c55288ff0899 0x2fd611181fe97e7)) (q (w 0x1eec5fbc5e3175d 0x289e513852697f3 0x149a5fdc32316e5 0x149e0d681a9070e) (w 0x12625fec12108b9 0x4b44914bff81de 0x300632487d09247 0x1b141564c0397f2))) (q (q (w 0x1f3c14989b903e2 0x2fc20f8c5e904e6 0x193c3e84c05899e 0x140a604cbf9180f) (w 0x6b40d38c0b86d6 0x7cc34e834c981b 0xc9c53687bb03aa 0x300c3ea8c090f82)) (q (w 0xb62601c2730f9e 0xbf458c81b903f2 0x300e60187d30f9e 0x1ac40ed811d0561) (w 0x17a40f880d501ca 0x300c3dd41f184e6 0x302607289aa9807 0x7c4607c64d0fa9)))) (q (q (q (w 0x47408986b083e3 0x1d6c0f887ba9823 0x1f4460187c10592 0x19343e041f197f2) (w 0x80c14680c11807 0x76c02e82ab040a 0x1f3c06a80e50d62 0x1f540f88bf90fa2)) (q (w 0x2c4c3e94c138bd2 0x304c32686490f82 0x17a43ea8bf90fa2 0x304407284989827) (w 0x1f02609c2731826 0x30246084c158c9e 0x1a7460a87d29823 0x86418e8aa6982b))) (q (q (w 0x1f3c4bd81b9153e 0x304c60882b30d9e 0x35407286b0982f 0xac40ed8c171833) (w 0x30461398c131822 0x6fc10c84f9135d 0xa3a4d7c7cf0372 0x1f52609c27305a2)) (q (w 0xc1c60a4c178c92 0x26bc6098219051e 0xacc36787cf0166 0x1f4413982b103ba) (w 0x88c57949af97f2 0x741038c130432 0x76c4d786b1037a 0x1f3c15886cf0566)))))) (q (q (q (q (q (w 0x80a4d7c1f104e6 0x1f02609c1bd003a 0x6e406086c5181e 0xf41018205051a) (w 0x1f3c1538c130d62 0x2bc0f88bf90fa2 0x303e32787d28183 0xb2460ac2650f81)) (q (w 0x1ac40de801d040e 0x2bc06082ad008a 0x2fe43e88273135e 0x306608875b03e2) (w 0xf4102864d1829 0x2bc1548c130d62 0x3042f487d503e2 0xb620f8cbf90fa2))) (q (q (w 0x1f3c14681b904ca 0xb6619189468553 0x1f3c154828f0d3a 0x1f5460181f104e6) (w 0x2fe43e880c10bd2 0x1f3c4bc8c0e8183 0x9cc1488bf90fa2 0x1f542f487090182)) (q (w 0x2fe43e882730c9a 0x1f3c34e829083e3 0x7c43e080c104e6 0x7545368c168553) (w 0x1f0458987d30552 0x1f4413980c103e2 0x28a060c7bb17f2 0xa140a441f18816)))) (q (q (q (w 0x1745bf8a2a8553 0x8ec08f81490432 0xd4c1a78c191406 0x1c263e782fd14f6) (w 0x1f424d7c5751221 0x133c4bb4a0388d6 0xafc3e04b138bce 0x280c06087bf0e12)) (q (w 0x14ec29387c48e13 0x1f1460687c69407 0x15542a78a330f96 0x280c37e88c70a76) (w 0x17e42fe85df0f9a 0xa4a384c7090f92 0x2e943e04a038bb2 0x3043df87bb057e))) (q (q (w 0x1c245bfc7d11467 0x2c00686b08e13 0x11c45bf46b1800e 0xe1c34f47098e12) (w 0xd3c3e2840f0626 0x1f3423681030f8e 0x17842ef85fd0f92 0x6ac0d482fd0bee)) (q (w 0x1c243ad80c10f7e 0x1f025bfca330fa2 0x14ec5bfcb7f057a 0x1c243ad80c10f7e) (w 0x3045bf87be9807 0x27f25bfc7090eb6 0x103c28187c706ca 0x1c0c46386f3046a))))) (q (q (q (q (w 0x1f2455283870dfa 0x1ae43e287cb0f9a 0x2dfc3dd85530a9a 0x1d6c51987d11806) (w 0x6b40d381a90e12 0x2e8a0d3c0c10f7e 0x17944e64709837e 0xf5c1bd49fd8b1a)) (q (w 0x2dfe2aa87ba9467 0x8d2601c5e10bee 0x180420786730da2 0x177423687d50f8e) (w 0x27842fb85fd0eb6 0x3043df81ad0356 0x1f141c381a70fa6 0x300c3e48a0f0f9a))) (q (q (w 0x1f4c60380c196fe 0x7645a241ab834e 0x14cc1f68bde835b 0x2f7e1768bd4968b) (w 0x2b3434e88c51475 0x19243ea82d385a6 0x1f440d387d30f9e 0x3060d587c10182)) (q (w 0x1f540d3c32712cd 0x6ae3dd87c10c92 0x1f423cec11d0f39 0xae43de4a3b858e) (w 0x25446064c038182 0x1f2c3e68aa5180f 0x6a42a785490f8a 0x2dfc4f041a98a76)))) (q (q (q (w 0x152415d87d08a93 0x2782606c0c10f7a 0x15243e84c0f8aaa 0x1ef416281aa8a93) (w 0x152460687bf0182 0x6ac601875a8357 0x15245fc87be8a93 0x1ef40d5875b1476)) (q (w 0x1f3c5c541ab8182 0xb143e082bb0f7e 0x1f4c2a4c0c10f7a 0x266a3e0c7d10356) (w 0x301c2934a3b9282 0x154c3e687cb0f8a 0x178c2fb853b0a9a 0x17f2293c7bf0f76))) (q (q (w 0x1d6c3e084710352 0x6a63e085271806 0x2dfc0d48b9b0f8d 0x149e2ca8ab68353) (w 0x1efe27483ef09dd 0x1f423e0c6050ce5 0x1f4c0d485498a92 0x15545d041a98356)) (q (w 0x1eec0d487c90357 0x1f16030814a8f77 0x1672358c7cf0d61 0x1f1e2d885b907e2) (w 0xdea2a4c7bb0a91 0x15dc31547cb8056 0x15d420385b88f9b 0x1d6e163875a8f9f))))))) (q (q (q (q (q (q (w 0x1f4a5bfc40b09d9 0x1eec60045498a92 0x16341cd45498a92 0x18345ba8bab0c7a) (w 0x13b452584070d62 0x1f542f384cf08d2 0x1d6c0d487c90a92 0x3043de87bb0fa2)) (q (w 0x5860b087648183 0x2f420d4c35b0781 0x1794506435b81d2 0x152629e8aa28783) (w 0x2b9a358c53d163d 0x1774320475b8bca 0x1eee2f789228ecb 0x2ee23dec54b17b1))) (q (q (w 0x152c0d647c985f6 0x1c76251871c835b 0x2d8a3e8c6071089 0x17a459947d38776) (w 0xdce06583728fab 0x2f5a422c5e914b5 0x15440b149238a96 0x14cc2e4853682c7)) (q (w 0x14de2ee88f28a67 0x2cfa506c2771731 0x124c3324a5b883a 0x27ae2f189ea8ccb) (w 0x2c6250ac0af1429 0x12bc3944aa38372 0xc2453089388e53 0x10c2259c4b301da)))) (q (q (q (w 0x25f42154ae7978a 0x2c7e207836b1633 0x2be2599c4af0f09 0x24e448f85c7175e) (w 0x15543ed49398612 0x2d8e27c85da967f 0x18aa49cc4af1271 0xff41d34b9987ae)) (q (w 0x2e6e59f8b9a9773 0x1b4448287091449 0x20bc1c3840f046a 0x177c2f088371066) (w 0x2b4c40885f70b92 0x2e6c41880c5167e 0x1f6c3b189390f0a 0x14441ea87ca8e13))) (q (q (w 0x24e62b788e30a1e 0x1c2659f89e10e11 0xe1c20b80f90895 0x2e6e23984e8967f) (w 0x1cb2585c5e91615 0xe1c2914bc581ca 0x176a5e8c4f30a47 0x18aa5ebc6070bd2)) (q (w 0x1eda5ecc577060e 0x1de441388bb1592 0x76c1014bf9901a 0xc0794c0180ba) (w 0x1b942624c038012 0xe1c22546e58cc6 0x194c33a80d0980f 0x3940f040d18182))))) (q (q (q (q (w 0x45406a814483c3 0x3036237814a8ceb 0x7fa608c37d087d 0x4340684c1583ae) (w 0x118260bc103020e 0x13aa60cc5e7099e 0x2f3260dc407095a 0x7745364c1d88c6)) (q (w 0x9141168b84983f 0x6340c5817502ee 0x3744248a5a82eb 0x102420280068317) (w 0x2e162be86249093 0x2329c0c10ca5 0x30420840018182 0x197e060865e8823))) (q (q (w 0x197232cc0c10cb1 0x304105465d8182 0x3060608be68417 0x8125f3c3fd0b71) (w 0x2252610c05d03b6 0x1d82611c54d0aa6 0x37c42e4c2597ee 0x1f0c1584c2781a6)) (q (w 0x7745df88d100c2 0x2a40c14bbf8bda 0x234415840a9814e 0x7742a385309853) (w 0x16742d94c2b89ee 0xac40ea82188b3b 0x30b62e385d30c16 0x2b4c2fb85dd1051)))) (q (q (q (w 0x29e62798a78985f 0x30c62ee85df1151 0xd4a32fc65f0759 0x13f42dd4c3385de) (w 0x199c33585bb8512 0x10ce21986cd0d86 0x2e622ddc5c10b75 0x149c4e64b9987aa)) (q (w 0x81400f82008a4f 0x30de2e98624986b 0x5e261cc46909dd 0x14ca118c231045e) (w 0x28c427f4c3b9362 0x2d841cd84589463 0xe2406081a888b3 0x40874b61870e))) (q (q (w 0x21340ea8982821f 0x3944a449838556 0x30fe1b3865e987b 0x14e2343c5ed0d0d) (w 0x9943f64c4183ba 0x311632488b09887 0x311e45a85e516ad 0xe62615c5ed1855)) (q (w 0x15142984c498082 0x313605986a49897 0x189a627c1210561 0x1eca628c5610ace) (w 0x232c19684b907ee 0x192436188b516ae 0x2bc0a54b5793f2 0x4743524c538292)))))) (q (q (q (q (q (w 0x25741574c558226 0x39c606495d855a 0x22c450f8c50981b 0x39c0a54c51842a) (w 0x31661c383a098af 0xdea62dc5e50c7d 0x9ec3524c5d8052 0x14440e4850e98bf)) (q (w 0x318e06f814298c3 0x1a9606a80e50d49 0x22d251ac0451469 0x193c4584c658c9a) (w 0x123c24a86949163 0x1892633c65901a2 0x1442634c5610ace 0x85c10a88991226))) (q (q (w 0x311a635c5650ac2 0x311e621883b0c9a 0x22b4636c54d1311 0x3072623c7ed188e) (w 0x254c22d4c1d8832 0x31be2a587ec92a7 0x22d4638c64d1159 0x14c42f28c738bbe)) (q (w 0x15942b1804918de 0x311a63acc431076 0x310c41d8c65099e 0x31942fe88ac98cb) (w 0xe64623845118de 0x3102228c3bb18ea 0x31062b285630bda 0x311e2b18c6f0a65)))) (q (q (q (w 0x7cc2978bdd18e5 0x20ec2b28563188e 0x114622887ed1886 0xaaa623c1190291) (w 0x9cc1564c658232 0x159c2f38bc698df 0x31541584bc78ac6 0x1dd41398c090bd2)) (q (w 0xb1416488231012 0x193445a8c73857e 0x22b263acc431076 0xe8263bcc7515a6) (w 0x31ac29f836b133e 0x1b544df82b91012 0xe1c63b8823046a 0x1dd44468871081e))) (q (q (w 0x11b4238846710fe 0x31d445685610ac6 0x22b42fe84511146 0x288263ac7ed18ea) (w 0x22c263bc5e90672 0x310c41d8561179e 0x20ec639801898f3 0x15543f64c739886)) (q (w 0x31d463988ad18f7 0x31d663d8c7498e7 0x31c263dc5cd051d 0x20ec63988b518ea) (w 0x193441d4c719886 0x223263acc4318e7 0x31e445a4c7d978e 0x1241cd4c7998ea))))) (q (q (q (q (w 0x22341c3887098ff 0x4845444c8188d2 0x122c1fe88429513 0x1bcc4cd83a1088e) (w 0x1bf438189050d5e 0x2234552840f070e 0x21c463f836b1512 0x31e443f81cf0776)) (q (w 0xafc4118c75116a 0xb144048c6b0a7a 0x20ec00c8c7103e6 0x210e22888a31886) (w 0x8741f1864f0e09 0xe8422384770792 0x1bcc4cd850309fe 0x1c0c48288c70d5e))) (q (q (w 0x1524207836b0dfa 0x11a4640888d10e2 0x31ac29e84f31086 0x6416281f31012) (w 0x73c621883b10ae 0x21fc22888a318e2 0xb243ba421d98f2 0x876621883b043a)) (q (w 0x114410a8ad303d5 0x31c40f9821d115a 0x40c29f8ab28793 0x11b43ba887110fe) (w 0x1ae42fe888d08e2 0x31ac0e784511146 0x22b44a588b5062e 0x76c41181f3043a)))) (q (q (q (w 0x310c41d8c710792 0x8744f088ac8793 0x1dd20f9cc7103e6 0x310c41d81f30586) (w 0x7ce3f683c91012 0x7cc2b085630b61 0xf264658c06843b 0x11460e9865d0d25)) (q (w 0xe82382c5550439 0x1fb2421c4ff136a 0x138431247058e0a 0x158443287ec89c3) (w 0x29d4411485783e6 0x253c55281cf0582 0xe1c02a83a70d52 0x2f1c205888d0e9e))) (q (q (w 0x154444c887107fa 0x1c1445688571146 0x158c2da85b10a76 0x19523a7c1f30ac2) (w 0x19562b185670bd2 0x1d3c42bc2c71011 0x1d3e3f68705115a 0x1d3c45a864918a1)) (q (w 0x20ec42b8705115a 0x1d3e38288ad0eea 0xea4281804d1761 0x140c0db84fe8fdb) (w 0x111408181d2836f 0x36a358c4f30d62 0x36e20e827b0246 0x1c1445682c90e9d)))))))) (q (q (q (q (q (q (q (w 0x105c32c441d8eea 0x1d3e2538c68882f 0x228a3bac0470731 0xc941a848579882) (w 0x22b46288c72936b 0x1c1445686490e0a 0xa14626869a94eb 0x11a40a4870f028a)) (q (w 0x1a6e20e81210bde 0x1a92542c4af1509 0x10740a2814900ba 0x241442988de8d4b) (w 0x15842b384470da2 0x320442b4853881e 0x214a42bc41d0702 0x1e543d980cd0986))) (q (q (w 0x7cc2b08a85136a 0x215c20e846f10fe 0x1c144568809188a 0x154458f889890a7) (w 0x5242d88871009a 0x122c1fe8a1d01ea 0x33426184e909da 0x1e5443f87b309be)) (q (w 0x158c542874f136a 0x7cc2b083bf0776 0x214c221841d0c5a 0xb1441d82bb1046) (w 0x29d438288ad1012 0x1c144568c450032 0xa1462f86868777 0x48438781490d36)))) (q (q (q (w 0x208c1dd888d08d2 0x6453a88090576 0xa1620e8705115a 0x158c2b384e112e9) (w 0x1c1445688b10ac2 0x1f121ddc5e91076 0xeec3528c5501ca 0x20ec00c82bf1046)) (q (w 0x22d420e8705115a 0x179445143bb850a 0x1c144568b57146e 0x138c2da44e1892e) (w 0x15860f985610ac6 0x228c0d787231225 0x18f42e685e50526 0x6427080bb0ac2))) (q (q (w 0x159c237887110fe 0x314410b82150ac6 0x24cc3d9810b06a2 0xbec3ca86551046) (w 0x85620e81f306a6 0x12dc2ed863909d1 0x354074828b084a 0x15941df83b50ace)) (q (w 0xff458c4217883a 0x103c24b84ef0517 0x226443f84b706d6 0x6450688710316) (w 0x5140a58131009a 0x1e5410a8217087a 0x24cc1a8835305f6 0xeec62886550c2a))))) (q (q (q (q (w 0x10740f983bf076a 0x7ce2218285116a 0x7cc40482c51075 0x208a10ac705115a) (w 0x22d410a86550576 0x22b40f98809050a 0xa1445a8c7d0e0a 0x7cc29d821c83e7)) (q (w 0x8560308c6283e7 0x7fa10bc02106f5 0x275210ec1cf035e 0x135c585428584f6) (w 0x19a4370849a876b 0xefe26a82ce8777 0x1e1220ec2fd17c5 0x10963cd87831552))) (q (q (w 0x2e6a25bc2fd15f1 0xbf41a944e1895e 0x209c47a88288ac3 0xbec193834e8ac7) (w 0x1e3c40e889f0acb 0x1e0c575879a8acf 0x19560e386b28c73 0x19a63cf8903101d)) (q (w 0x1e7c40683b5101d 0x3438b469b8fea 0x1de2352c0070016 0x1d7c3bd875716ee) (w 0x21043888a9e8dc3 0x1c160f9883f1022 0x200a3a7c0e11289 0x1e56406880f11e2)))) (q (q (q (w 0x1ece1b683830cbd 0x20263cd874f1051 0x14d2369c1f30da5 0xc8c10c482383ca) (w 0x20ee0f982af063a 0x32c24784950cbd 0xff41d4882e8197 0x258c3c1485389d6)) (q (w 0x9cc4ac48578c0e 0x193c56a882710e3 0x209c43888ba90ff 0x18142c48636911b) (w 0x299440e45898756 0xd3a44cc91f03e6 0x2e2c40e48a3864a 0x171c41d48ad83e6))) (q (q (w 0x1e0c2b78a8f186e 0x22b444c83030602 0x1934324883e9133 0x20a447889a89163) (w 0x163427b8bdc916b 0xc0c40848df8a8a 0x7cc16d49138f06 0x1b160f986c485b7)) (q (w 0x1236249848d0d29 0x20743c782cd1069 0x21c440849d583e6 0x2c040654a758fee) (w 0x103c1c1836b1336 0x22b64568834950b 0x20a2212c4250f01 0x2a260f9879b1316)))))) (q (q (q (q (q (w 0x1eca559c4af0f25 0x21021b3c3670712 0xc0c48f47b39512 0x2be63d187ad0efa) (w 0x244c16781191131 0x247c20384030c12 0x226645684eb151e 0x2be444c84e10ead)) (q (w 0x17a4193897689c3 0x22bc55088209133 0x244e0f988b31072 0x20fc41382cd0f31) (w 0x227a57cc1f31176 0x163462d49d593aa 0x13dc2c68c4a9617 0xc9c3204b198bca))) (q (q (w 0x1f544594b578bd2 0x2a3c369882896ef 0x1ba25d8c8f117b2 0x2a7c0898bc7823a) (w 0x22ec13989491372 0x20343bc889d104e 0x2ca43524be383e6 0x203c3ca849f0956)) (q (w 0x2ddc41046a583e6 0x173c2874b7783e6 0x310e05e80ca9883 0x25e42f2859b12e9) (w 0x312e2a2850e988b 0x23d44758c45106d 0x28641a74c4583e6 0x13dc6254c4d83e6)))) (q (q (q (w 0x23160f988c49897 0xc7a10cc1f30431 0x7cc27a431f83e6 0x26660f9899889eb) (w 0xbda4d0c1f31341 0x7cc35a42f783e6 0x1a760f9869c8d6b 0x2652177c1f305dd)) (q (w 0x7cc376499583e6 0x1b6e0f986da8ddb 0x21a47dc1f311f5 0x7cc49e408783e6) (w 0x29960f98a64927b 0x2ada558c1f31561 0x7cc4bc4ab783e6 0x2b3e0f98ace92f3))) (q (q (w 0x2aaa553c1f3154d 0x7cc54f4aab83e6 0x27d60f989f4953f 0x243a426c1f31099) (w 0x7cc003490f83e6 0x2bd60f98af4800f 0x27fa576c1f315d9 0x7cc11249ff83e6)) (q (w 0x9460f98250844b 0x32005c1f30015 0x7cc416400d83e6 0x1f560f987d4905b) (w 0x2d1a12ec1f304b9 0x7cc5a54b4783e6 0x2cd60f98b349697 0x2d225a7c1f3169d))))) (q (q (q (q (w 0x7cc5b44b4983e6 0x28660f98a1896d3 0x29721a5c1f30695 0x7cc1694a5d83e6) (w 0x2e2e0f98b8a85a7 0x262a550c1f31541 0x7cc422498b83e6 0xfae0f983ea908b)) (q (w 0xb32578c1f315e1 0x7cc5f542cd83e6 0x245e0f9891697d7 0x2122491c1f31245) (w 0x7cc0ba484983e6 0x30ce0f98c3282eb 0x26c261dc1f31875 0x7cc29349b183e6))) (q (q (w 0x260e0f989828a4f 0x43a0f9c1f31859 0x1a72053c161014e 0x190c6268351047a) (w 0x1c38b423d9432 0x30b609482aa9433 0x1e0c3be8ac90f35 0x314617d834e989b)) (q (w 0x1c2a62acc430861 0x190262dc007001a 0x1c4462fc5e90d8a 0x1de43b08c638c0e) (w 0x1ba2634c75f0ef6 0xc244754c6b801a 0x34005871298e3 0xcec4bc4c73800e)))) (q (q (q (w 0x23ac275859f0c86 0x20da2cfc6070c4a 0xd3a63ac81f15d6 0x9cc2f48a070d3a) (w 0x1dec3ac8761065a 0x4d42254a078ec6 0xfa419487030de6 0x2c141b886e507ce)) (q (w 0x4d6207842f0856 0xdc427f856b0ca1 0x1ac422583570dca 0x1b9c353845f0e66) (w 0xd5e279840f098a 0xd5c1f383e90651 0x1b24465894f0dee 0x314209ac1350d86))) (q (q (w 0x2bec58e4357865a 0x9cc19c8bda86e3 0xdc43d188111396 0x12e409a837198ea) (w 0x117e13289b4826b 0x2462262c3570f06 0x13143be865185f6 0x2d3c4978844898b)) (q (w 0x20443c282730bd2 0x2ec06284c50f46 0x1a9e57d8966898b 0xab432181cf16bd) (w 0x1e8c40885e90672 0x253c335826b0d4e 0x103c262842f0d86 0x4d423d837109e6))))))) (q (q (q (q (q (q (w 0x21c42041358972 0x6450381351052 0xd3c1768916826b 0x1dec3ac832d06a2) (w 0xd5c3cc426b8ec6 0x9aa1b8c83f0f6e 0x4d600c81350582 0x21140dc82f91359)) (q (w 0x534056426b84e6 0x11ee1698762815b 0x11cc02a8b7f0e7d 0x3140c889c7102e) (w 0x109c57586510c72 0x3fc2f8840f0886 0xa5a239c01908f6 0x131605d80c51366))) (q (q (w 0x2f8231cca37105d 0x1ac60ee86a78a96 0x112c1c0863918ea 0x131421786c31196) (w 0x103c422820d0372 0xb04239881104e6 0x6425c847b01fe 0x21c4144135826a)) (q (w 0x4d43bd88410582 0x11ce1638762826b 0xb1c3bd447b8fee 0x241450244c5901e) (w 0x30cc54a87570dfa 0x90c48b8771039e 0x183c2c08c1f14da 0xc9c5ab86430ba6)))) (q (q (q (w 0x1d7c15d87610bd2 0x103c23d80190ef2 0x1cce12682ee8dcf 0x1fd41938351069e) (w 0x2a52503c0c9133a 0x16045368805039e 0x2d5c32185d30b1a 0x253c16387f5064e)) (q (w 0xb04503842f0d86 0x4d423d84c50dce 0x4d625c840f0032 0xd443cf82bb15f5) (w 0x1e7a373c2651266 0x1b9c00c4a0795b2 0xf8c1d046e785a6 0x2f4441b4ad987ce))) (q (q (w 0x26e2575c5810b1a 0xa5c33b863d0b9a 0xcec19982190372 0x1b0c4a78aeb0c86) (w 0x1f6c207882f1336 0xce457586428cef 0x1b0c4a782bb1022 0x1fdc417840f1336)) (q (w 0x1e8c25c80bb0cee 0x73c5528836960b 0x17410381ff0a96 0x6e406a80e50dba) (w 0xaec12d87f70cee 0xcec19988110432 0x20bc57586430672 0x2c1421786c3129e))))) (q (q (q (q (w 0x103c37387db0f46 0x2ac2373c1350972 0x1fcc582c265159a 0x33415d8a88963b) (w 0xaec4da8828969f 0x210458e880f04ca 0x1b9e37387f30f72 0x231258ec54b1699)) (q (w 0xd441a98b5f85f2 0x1a74462834e983f 0x307e60f824d04ae 0xd441a982ff1189) (w 0x301a628c26505ff 0x10ac08588ef91de 0x269c3fe87f5100a 0xaec3c14c75881e))) (q (q (w 0x8bc4328c75019a 0x99427d8c33118a 0xd441a9832b064e 0x15a44324c7984ca) (w 0x13ec4d38c750b7a 0x103c21786cb0e4e 0x140c13f843298eb 0x10ce2de85bb0c2e)) (q (w 0xb8c63a82bb1352 0x9941a88353064e 0x1b2c33386f70e4e 0x31e421786cd0d92) (w 0xc4263ac4fb081e 0xd3c63cc60f04ae 0xc9c5ab816906a2 0x203415d882715f2)))) (q (q (q (w 0x12e4169801918ea 0x152c4544c758dce 0x91c4658c071342 0x20a434e86c30216) (w 0x2464566899b06a2 0x103c43b8265010e 0x10ca63ec7f309f6 0x9941a983ff05c6)) (q (w 0x1b2c33386f70e4e 0x2d3c21786cd0d92 0x1fcc45d8c7d101e 0x1b9c27d840f18ea) (w 0x2d3e4cd882e8867 0x29d640881db14e9 0x20dc2a581df17c1 0x42c4708a370702))) (q (q (w 0x32064dc86c498eb 0x2c72641c64304e6 0x301c1c088370bca 0x320c408810b11c2) (w 0x1b0c465894f15d6 0x1f6c207882f169e 0x204408e8a74963b 0x232c4178c7514eb)) (q (w 0x39421786dd0d86 0x9f458e80bb01aa 0x20da58ec7db081e 0x140c27884f30eb6) (w 0x1bdc15d82871022 0x20bc4c6899b0d92 0x21043ed84fb081e 0x29e413f85c498eb)))))) (q (q (q (q (q (w 0x17fc3ad883709e6 0x20bc575863d0b9e 0x253c15d88110bd2 0x31d421786c30d96) (w 0x1f6c4208b1d0fee 0x103c09a86e70866 0x154428641358972 0x75434e427f837e)) (q (w 0x20a410089ad0867 0x2f7c0df8551122e 0x307c3bd889f0582 0x2862286c019026a) (w 0x2312373c00d0016 0x1d6e1a7835304ae 0x89c58ec5730a21 0x2d5c1a68b350b9e))) (q (q (w 0x9942a885e9064e 0x1d7c15d8761166b 0x2c7263ac0190ede 0x1fd258ec5510376) (w 0xb1c1608803166a 0x6428684c518ea 0x9fa262c1350972 0x1740f5450d86ca)) (q (w 0x2cd6103820110ca 0x154446281bb0ae6 0xcac19382651006 0x15cc2a88b3498eb) (w 0x15cc28b4b358376 0x1a72641c5510376 0xd42642c1bf1026 0x321e60f826518ea)))) (q (q (q (w 0xcac4628b351039 0xaec1328351064e 0x1341454b35990e 0x320c10385b906ca) (w 0xc440dd85731913 0x203c15d88291316 0xd4443b8c8505a2 0x227c2a8826506a6)) (q (w 0x103c2628019166a 0xb0440844c5826a 0x1d8c05d852b166b 0x131441a847b0fb6) (w 0x18e441b4c8b826a 0x20441398ae91212 0x1d8c23d8c8b0582 0x210409a88350fb6))) (q (q (w 0x4645e04ae9898a 0x165431e4bc18bd2 0xa4c35a85cd0ba6 0x322e0df8a010ff6) (w 0x32362f486c5158d 0x323e1bd8061040d 0x240c5c68645031d 0x17a43ce81190672)) (q (w 0x17242d085108c8b 0x2f5416886410c86 0x75c12d8219132e 0x1b7402e8203040e) (w 0x28340df8c8b01ca 0xa2c4174c8b8aa2 0xd9410385b9009a 0x6ec641825b0ae6))))) (q (q (q (q (w 0x1fdc15d8811191a 0x210457485511916 0x4d426287db106a 0x1d6a09ac4b9081e) (w 0xbc448b428b85fa 0x1c00686b2898b 0x231448b835095d3 0x32463ad830105e2)) (q (w 0x245a649c1350032 0x32561a9834f063a 0xbc455b891715dd 0x20a464bcc9515df) (w 0x1fcc5d2880f0576 0x2112649c1351926 0x9cc55589ad0372 0x1d8c23d82c11022))) (q (q (w 0x324c42087db0972 0x2d9c5674845826a 0x326e19d88ce9933 0x32642e6829112f2) (w 0x2c2264cc6071656 0x9d446a4c9d9556 0x2e0c5674c9f8b9a 0xa5c2e68c9f0372)) (q (w 0x20d25c1cc9d0522 0x6fc07a8ca18e46 0xa4c41b818f035e 0x190c2e685e50492) (w 0x20da651c33b12ee 0x17940d781bf1942 0x327c46a810b0526 0xbd44bc8ca30f46)))) (q (q (q (w 0x3274408882f1706 0x328605d87db0972 0xc2c62f82bb1021 0x3343c28b3311d6) (w 0x181c25c8ca10fee 0x2440b2818e8617 0x26342824091822e 0xa3c0d781bf106a)) (q (w 0x29d414c8091193e 0x3942b482cf0dba 0x244424f84ab01aa 0x9f43ed86291706) (w 0x18e20b2c60712c6 0x92441b818f01ea 0xcec4bb86430bca 0xe1c41746399082))) (q (q (w 0x42c2f2844b106e 0x204431c87a311aa 0x59417a8aab12f2 0x1bdc36188cb0972) (w 0x2114185842f0d92 0x103c09a8c931082 0x12ac59482ce82cb 0x1b143e6830b893e)) (q (w 0x20442f486070c82 0x189231cc4b90576 0x20442f486070616 0x1b1431c822f0576) (w 0xaec40885e90c82 0x181c25c81650fee 0x4d664981351082 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(12,168),(13,936845489248256133),(17,125355601207437),(28,124824173590529663033212935),(33,113260906135695),(37,59848580340445931772117127),(57,139104060350652),(66,1491011),(67,12953510069),(72,549711271537546043973914738823),(75,549707644132965457223742521478),(83,16321605477540953281576964),(84,86441664369572614550757395),(86,1072080858845255452864521863187),(92,8080475631340185878675),(96,15089819494550180372486),(101,2150165700526935801809428260470790),(104,163423802254450952530827460612),(109,959367336615452819),(135,163424406791147737239764647940),(146,968373436358566035),(151,963857191877664901),(154,2555883223589989105891431940792384),(155,257517825444211009154460098580),(163,972885831676248197),(169,47525620721578901624694724067850338318),(171,77078245219249011094184093),(173,13208620918393862373446),(176,548888),(177,4645231414632731882050678007480473),(186,67103500272163014149587092),(196,74357129233564152391721113),(197,972894629648474259),(211,140200686051497),(212,224307217989731),(213,16711868585),(214,1108012515215138985),(216,855784546259615879),(217,267426484283635822124312592404),(219,881501563393400308432514744324),(225,99517413433477),(228,887308094182588581),(229,1031423832416821381),(233,886453928013460644046087569414),(240,972877035583185029),(248,96766755192968),(249,9335183005420361162902),(261,1783483730447679532),(264,8781695134059420057773),(266,761194658957279365),(267,116561924366473),(268,12483674284),(270,792726452276879397),(274,1139531664621707438),(280,1067474069576982676),(282,12617964804669589348377),(286,1148539963723653268),(289,1108016912255041711),(296,106115355779217),(298,936844940431990924),(302,9408979010357816631455),(304,936843839980814476),(309,9408839382824302059689),(319,1031432078955454612),(322,63475357754257671850197139),(325,1148557006153883817),(340,7969961814377993781383),(341,104465886920854),(345,1107989974220185750),(358,140200686051485),(359,981897982156210240),(361,17114341557),(364,869295345141883030),(365,1148557009173799084),(367,1148553159809392795),(373,1144014369299832886),(375,106115557081245),(379,139100905914525),(383,140200685994141),(390,626466878999079603339101806748),(399,106115691282591),(400,17114800281),(404,13208364209916567396422),(415,1148538865755807952),(421,1148557009710751934),(427,1148524019999563933),(429,815235655193903188),(430,108311694327940),(431,109411205955716),(432,116008275722372),(433,124804368744580),(435,2150158273491421285300415744196626),(440,77078318974665466071728156),(441,2048751176628746425861783922286597),(445,116561924366468),(446,125358017388676),(447,125358554259588),(457,8191327264457945718919),(459,126458200178887),(460,117661570228358),(461,126457663250566),(462,126458200121478),(470,15053020595190753755202),(472,112709740839044),(474,140204712583327),(475,113809252466820),(477,307041169708493860410606764060),(478,120406322233476),(479,8228229753756299026496),(480,17114800359),(484,15237474523479968129046),(486,126035128835749417312296977),(496,13208337187768711651407),(498,12101960385859286540356),(501,869298094323490964),(505,9076770979996205965462),(507,12617996332616766644255),(511,1144039658134085701),(520,262468981064678267941168398340),(521,102762421323924269040902169),(523,14647106653327127003140),(526,1139514621720789020),(530,47153641555681391724101660),(534,28413151353713249686683668),(537,7121294493398921978023),(539,126455112474729),(542,118757524668551),(548,16783410208714565355257269412828520470),(552,59485062437019034444379789088444694532),(554,14966907031),(556,67103352950438941372235908),(559,106115154387103),(565,16711868569),(569,864774699459543093),(573,864790094703173696),(575,126035018123768025208995866),(582,119688268305299409180672066),(588,815249400431542405),(601,139102516584605),(602,139101979771037),(603,9335079442971306139816),(610,1139516821281841321),(624,2821381864612648941406656441893912172608847896),(634,1040435979809554582),(636,15436906723),(643,16711606425),(645,9335174023512826806453),(646,1031423831812767813),(657,108202919607636519910301769),(659,9408979023550479843517),(661,1031424932129874068),(665,1071984270166769830),(667,17114800357),(676,13208413748962578186278),(688,139101174407344),(689,66498041341771702936240182),(690,1148524020133961885),(691,68915892976467123343114268),(694,1639378441399271468),(703,1135037413527748780),(706,990910679573217413),(708,945896811412457682159788343342),(709,1765480330611507246),(718,628944875140655635248625090734),(719,9408979010358152175775),(722,972870438781919365),(726,15975623494759893843988),(733,51177813389013529809865595747207389204),(734,63140865368410444705342629295335899156),(738,1927607717301207090),(765,1121531562649387177),(776,9076816018191502762162),(777,1144052860663316671),(801,140203706269886),(802,77077212179052988141346964),(808,106115020169373),(809,1751936540138848260),(810,8449424029661579591814),(811,14352044320389790793794),(812,1787965337157812228),(813,106115489980583),(814,1823994134176776196),(815,262470492037476332790507159556),(816,9924825742699498405954),(817,14499618272979467206722),(818,15385147564608570695757),(819,3547445),(820,55314997876959025681563678),(821,1860053722890649650),(824,1139529467276329108),(825,1878068121400131634),(826,972895729159970963),(827,2843647215459623652587268043906519576106147904),(830,3547417),(831,3186971),(832,1044961022799421613),(833,2535556242401824443232662807896093),(834,3547421),(835,1040432131183288470),(836,3547423),(837,3350817),(839,3252517),(840,1067452076055625780),(842,14610298737421724516418),(843,16712122473),(844,3416373),(845,6641395388261832491038),(846,106115557138606),(847,215426352397781691466688806934),(848,3547447),(850,76473634699426770881118260),(851,1148544911861424294),(854,37886892360031828942690908244428374024),(855,3514697),(856,1148544911861538985),(857,92368775725188),(858,103915996954781),(859,1026900988382969956),(860,2040023),(861,80273342496840),(862,954843394345042004),(866,140200551833772),(867,9298023808193663434908),(869,3514709),(871,1107986125795221654),(873,9335183005420965167254),(875,2109625640725028670359478737354774),(877,12953551007),(878,864771401797632064),(880,5608377720133963186200),(882,311992929939422357805041467422),(883,981897982156111924),(884,1134987379439861884),(885,1143994578694602878),(886,106115154444445),(887,963850593599782998),(889,3514711),(890,3449189),(891,3481957),(893,13245230659421577183240),(895,9076843046387410083975),(896,3481959),(898,544751652403305787060518387766),(900,1139547607808778304),(901,819735405523927094),(903,118757524684933),(904,1148557007965823149),(905,1035908187637710950),(906,684627416702812184),(907,810728206269186100),(908,1148555909729329329),(909,657604719426961424),(910,139102919524565),(912,3416445),(913,31133566489239492302766102),(916,139103590326429),(917,3383679),(918,7084373967159050666048),(919,314473646274691918429740843030),(921,869298643810984093),(925,8560081976655523029127),(929,8412530547011919970441),(935,1139511323186667673),(941,140200686092457),(946,1148555360644874430),(947,1117012568181407864),(954,117661570228375),(963,887309742174822532),(970,8117378109642684268596),(974,824251650810216583),(978,711649014467035166),(985,1143983578880065564),(989,968374537145360519),(990,127005338443912),(991,14765719759),(992,15385156568508619440178),(993,9150409303414520447096),(994,972870438513442949),(995,9372008966515296960686),(996,8117436686676624883865),(997,116561924366501),(999,139103791849648),(1000,9408969986663605567636),(1001,1148556459015700687),(1002,1148557008100057269),(1006,16711983320),(1007,8560329705973257527465),(1014,484616593549198387544603745687694238883908),(1020,959366238378950809),(1021,76170776109298042581254292),(1028,76776124413265903276703772),(1033,1044941228167471268),(1034,130857454837965),(1041,74357498236005667501957255),(1046,140202699489415),(1053,9076667379610442629270),(1057,267426484283635819374929559620),(1059,15385134050509878386741),(1060,119860794368133),(1062,1148518522240204950),(1063,972895727280783495),(1064,1860038328989687830),(1065,812155769271630212992848101384),(1066,100067638714433),(1067,9408978988365301334044),(1068,1035926876180766772),(1070,1116972980930379896),(1071,16711852215),(1072,1148547662922703024),(1074,1148547662855143593),(1080,1148518522441482390),(1087,76169005104756330500464694),(1094,76169005104756330836492342),(1100,1148557008100139191),(1105,106115490046111),(1110,1139536056761712694),(1112,138551351042169),(1114,76472675477742134621675574),(1118,68916741526723105849024660),(1119,846776247090651269),(1120,1540282755446382614),(1121,779213455781740692),(1122,140200686117036),(1123,3416421),(1124,9408812373322977894598),(1125,3383639),(1126,12654934849062871531528),(1127,140202632265903),(1128,1071984270166614182),(1129,140203706269907),(1130,631425893670432554441829171358),(1131,544759511306613043529272934533),(1132,21103583736698346516996984514950627336),(1133,9335115471769868869780),(1134,140204713017564),(1135,140203236565190),(1136,12617964806318856790047),(1137,139104932896988),(1138,1062977070912282788),(1139,119307280253000),(1140,119305065267224),(1141,140204712886460),(1142,990909030104211609),(1143,12581143376865792696342),(1144,140204712960220),(1145,16712122597),(1146,1148557007965921461),(1147,1544781406935744532),(1148,3468379745758919294996),(1149,1148544913472061599),(1150,2941269),(1151,2941271),(1152,1148518521434792086),(1153,1148518522240098454),(1154,3416405),(1155,1049444274347475008),(1156,58035006949893827085934615),(1157,12581242475300793319484),(1158,2793757),(1159,1148544910854791304),(1160,140204713017532),(1161,567521729950777398),(1162,689132662241525788),(1163,106115355779241),(1164,12953551017),(1165,13208620914545437368393),(1166,9150274193224595308596),(1167,139103590645948),(1168,9371635122109512581172),(1169,9335115477817450897565),(1170,16711876791),(1171,103366241001619),(1172,117110606307475),(1173,139103590383803),(1174,106115624304809),(1175,846776247359185044),(1176,1139548159443738805),(1177,140200685994143),(1178,1148522370866495638),(1179,855784545856962695),(1180,9335174025162966974676),(1181,12618036868861838041110),(1182,105015844151461),(1183,139102986543292),(1184,2924885),(1185,257522057164249056065618214932),(1186,1139511323186667668),(1187,855784546259771542),(1188,1031423832416747653),(1189,17114800360),(1190,972895730300870806),(1191,3383655),(1192,2941285),(1193,74357129233564150579642518),(1194,1139532766012637389),(1195,1139541563179573424),(1196,1148518522240155798),(1197,17114800344),(1198,74357424264358147099312296),(1199,140202229760159),(1200,9371806280889343991966),(1201,139104999612573),(1202,1071984268623323333),(1203,12953567401),(1204,1139538263033618601),(1205,968374537145335958),(1206,9371635123209427206198),(1207,139101174366365),(1208,3121509),(1209,972863841443577989),(1210,1148557009711120606),(1211,1148557009710989502),(1212,139100905971886),(1213,100617461989524),(1214,12581147876616525348872),(1215,12581147876616525365316),(1216,1139511323186667667),(1217,9408695262137929769110),(1218,1139511323186667653),(1219,9335160511064878760114),(1220,16712007911),(1221,12953510045),(1222,1026926273861558336),(1223,1540282755446382662),(1224,138550545686593),(1225,130857454665901),(1226,9298230997419579539660),(1227,140204578291884),(1228,106114684543133),(1229,12544240884268099321929),(1230,810733700538114069),(1231,130857723297873),(1232,9298230997419579277484),(1233,8191210155471250104470),(1234,9076816018191838306482),(1235,1026919676791791668),(1236,1026920776303419446),(1237,824258248953725061),(1238,103366375415972),(1239,140204712763580),(1240,1040433780048076967),(1241,7084401004151520624668),(1242,106115154444447),(1243,103366375415941),(1244,99517749108884),(1245,100067638255641),(1246,105565331554329),(1247,3481929),(1248,257517220870620737397615394824),(1249,9335097462319832473764),(1250,2793753),(1251,227806659927586938473215590408),(1252,9408839381174497566870),(1253,1040437078246555702),(1254,1148557009711120574),(1255,6715326459403781218327),(1256,8560320698775009263749),(1257,9224480046622218576019),(1258,8412282806144481017884),(1259,9408947493956987871391),(1260,954848893111279751),(1261,936841641494454414),(1262,12101681162682389569606),(1263,76169411045732989051043988),(1264,16712007833),(1265,9224480046622352752787),(1266,1144039658134380649),(1267,314463067140644518311135330335),(1268,130857454641328),(1269,5152348602382944499075917903282326),(1270,14899970193),(1271,7748766872050519959116362566647870),(1272,103367843513964111937658905),(1273,124825649627337670324174870),(1274,106115624247441),(1275,6715317451105014849557),(1276,12544348967910376710164),(1277,12544348967910376710169),(1278,140204712976574),(1279,140200686092433),(1280,1031427680908943508),(1281,116010624778388),(1282,12544348966810663952413),(1283,9408708771287342153758),(1284,227806659411078104409348145160),(1285,16712122581),(1286,1031423831812808851),(1287,2040039),(1288,1144019871287582878),(1289,210474592166713568188476604424),(1290,9076770979995400183955),(1291,9150553435095270719608),(1292,65894058146388948185825332),(1293,9372062948129113825311),(1294,3468402264857574031380),(1295,869298644079460476),(1296,1148555360443285663),(1297,56826376422338053885018252),(1298,102767107247278954608328724),(1299,257522661627167870579594543126),(1300,272378244514514778272773226518),(1301,1026924081684324520),(1302,1107994922022486151),(1303,103366240927781),(1304,267426484283635815526437519368),(1305,130306356584580),(1306,118758464233607),(1307,31133234447846165530722324),(1308,972877037260972165),(1309,13171430182774224076873),(1310,272378244514564324466885181462),(1311,972895729294188692),(1312,12581165904211053658180),(1313,703177750965524787600768081940),(1314,881489779466072385641662685252),(1315,102767107193236858792738836),(1316,14899937487),(1317,14497276111),(1318,122060489293981),(1319,1108010315185176726),(1320,9372081014208897974367),(1321,1107986125592780823),(1322,1020100375140393981307286749220),(1323,10810269458237556883522),(1324,106115624198311),(1325,1026939476591943827),(1326,12953534641),(1327,140204511650014),(1328,138001327235220),(1329,102768029566521018336034884),(1330,12953551031),(1331,1040432131183132807),(1332,120960776331471),(1333,17114456254),(1334,1148524020133937318),(1335,103366240837765),(1336,139105000005820),(1337,118207768871048),(1339,6896633338210592205112012689809490),(1340,257522661737839327822798422036),(1341,139101174407316),(1342,7969952822025031950489),(1343,124807187701924),(1344,124806717800596),(1345,31133566480230643780583444),(1346,32522202698870588043303341353592679073664773275654),(1347,986407080079966358),(1348,1144020416680345628),(1349,2109625640725028683870277619466262),(1350,8191210148874180280465),(1351,139105000005852),(1352,1148555360443285615),(1353,5801001907481576239178095651897365),(1354,13208364209916567396390),(1355,1040435979809628310),(1356,963870386419851397),(1357,999899734335545494),(1358,106115154436246),(1359,1148518522441531542),(1360,140204712665271),(1361,9334921796642577686697),(1362,13208332683068834390054),(1363,76775866208404963610247316),(1364,1148524020133961878),(1365,1148557005885464757),(1366,9408830375624912994428),(1367,309516142871316460353938989078),(1368,106114684649631),(1369,139103052849180),(1370,117661771554950),(1371,139101174472878),(1372,1135011022027219100),(1373,1026907584580100126),(1374,9076870068535266418886),(1375,7969952822021810364549),(1376,139101174309021),(1377,12618036868861838114889),(1378,869295344537821334),(1379,1148553159809417388),(1380,1148518522441425049),(1381,9297978755151536250903),(1382,12953493677),(1383,9408947485157673500831),(1384,1135032458745126981),(1385,16712007863),(1386,139654889152577),(1387,7785350250756039655556),(1388,12101532538946816909380),(1389,140202498261199),(1390,959382732328190084),(1391,1135032458745421929),(1392,1148544910586355878),(1393,140203706007711),(1394,6752319063033396625460),(1395,8458606640825314068308624958464037),(1396,981897982156013702),(1397,7261734059767735295841604593066048),(1398,106115490046097),(1399,1139516821281890473),(1400,139101174423697),(1401,103366241173637),(1402,1139536063003795624),(1403,68916889132195395157598356),(1404,9297726534876679028764),(1405,869299739899117598),(1406,139102986404027),(1407,8117540287063797440645),(1408,1603340298196131908),(1409,1144034165945630846),(1410,106115020169375),(1411,140204712624301),(1412,103366375415956),(1413,140204511649982),(1414,981902380337037398),(1415,13208337187768711176199),(1416,869298644079050780),(1417,140204712845502),(1418,1148545463832150192),(1419,13134568226422474448964),(1420,140203236565158),(1421,13134550210374026240036),(1422,125909249401001),(1423,257522056942897136030431387656),(1424,139104999932013),(1425,108312969494662),(1426,968378385771700374),(1427,76170185763930494244798588),(1428,140204713099471),(1429,140204712566957),(1430,1139510222534189204),(1431,9076843046387410460847),(1432,609136020754357694537386868870),(1433,1139532214645030940),(1434,864791192133959705),(1435,99135754586070623149162501),(1436,959372835784401053),(1437,9335183041156771053688),(1438,8412688192243149996164),(1439,12618036865012607426579),(1440,139104060145851),(1441,8412562074958963245224),(1442,71939646596776409890603142),(1443,1139548157161939118),(1444,1026940575633998021),(1445,68916815471344631917691028),(1446,77078097870501145153880262),(1447,102765778671881929922068544),(1448,1878047779361161236),(1449,1878059875465732164),(1450,1148536114761867423),(1451,1148555358832697527),(1452,1148544913472209071),(1453,15385071003414905503812),(1454,564557484106178380711255556244),(1455,1148524020670898357),(1456,2028486098790218399601680219283477),(1457,9224480048822248685746),(1458,140204712829133),(1459,1148555360443162783),(1460,959366238379032733),(1461,7895918079571503816727),(1462,107599010100150317097787465),(1463,130307430326404),(1464,1607835650211070020),(1465,9076653868811560542377),(1466,1148538315999994054),(1467,9335052399928568274998),(1468,14765719757),(1469,846776247694631065),(1470,8080390061297998364806),(1471,14899937425),(1472,139101174407336),(1474,1139548160047939757),(1475,136899466543252),(1476,16712122521),(1477,16980123831),(1478,761192459732680849),(1479,936841640957542536),(1480,16711983287),(1481,136350716583989),(1482,15680200877151237996552),(1483,1071986467646464175),(1484,139101979844796),(1485,9150584980637855940760),(1486,15827774829740914409480),(1487,9076798002144061571207),(1488,16712007895),(1489,1139538264443338916),(1490,139101174407337),(1491,1148538865957093530),(1492,140201759989950),(1493,9076798003793396162695),(1494,16711876777),(1495,16712122537),(1496,76473007690302488165990454),(1497,1062977070777794597),(1498,1062977069301235887),(1499,609136020754362200886062203014),(1500,12102005421855090458632),(1501,9076798003793396162710),(1502,1107986124788383891),(1503,5030626911290534863811967796322424),(1504,1148539963052384409),(1505,881489781753121847771413585988),(1506,58035191665068833410031680),(1507,76169078833186381616939132),(1508,981901280825409620),(1509,1108001519562055830),(1510,1139529467276443844),(1511,140204713017557),(1512,108202919607636520111628361),(1513,923324245609709713),(1514,1031427681311695017),(1515,9408979012556504359090),(1516,139102986346669),(1517,1040435979809603750),(1518,9408911461862038323398),(1519,1031430430090764457),(1520,1148545463832068262),(1521,623966514704295407736429379608),(1522,1040457421293019305),(1523,129757942775889),(1524,981897982155882520),(1525,1139548159443722414),(1526,792726454291046533),(1527,815249400700018821),(1528,999917328065290393),(1529,31133566520765789206003734),(1530,6973648475517619568776),(1531,16711606441),(1532,76166975773704256911294488),(1533,9076667379610442653865),(1534,74356907868128918665355417),(1535,959366238378991749),(1536,8560113501852780404871),(1537,954862087519248519),(1538,1148536115768516761),(1539,12618036865013211799574),(1540,824258248953766021),(1541,107598235323386772274618404),(1542,117108257128581),(1543,16711491737),(1544,68916889244808478203216004),(1545,8560104494653659848837),(1546,6494042136800291520647),(1547,215421516141055859897210675204),(1548,1148536116573946006),(1549,14899847325),(1550,139102651064516),(1551,140200686035113),(1552,8560113505701406646407),(1553,1121524411662123108),(1554,1121489226148790296),(1555,9150292209824074612856),(1556,74357719601440899416244374),(1557,1071983720276615337),(1558,855784545655709831),(1559,136904767946806),(1560,136905774579814),(1561,106114684666013),(1562,1044931881915957381),(1563,139104060407987),(1564,120960709165209),(1565,71939646596761015184359593),(1566,1031423832416788613),(1567,17614096571487847391846150224063021060),(1568,1130533264413204676),(1569,262471398990104467994314973190),(1570,77078356052853982623481920),(1571,972878135497531528),(1572,117661570228361),(1573,129757876101316),(1574,54709649410832983379918876),(1575,9076766458802244731033),(1576,140200685936797),(1577,118757524660360),(1578,56494339986559451681841626718876704774),(1579,972894627769155717),(1580,99135754595085519656919108),(1581,8043708269823003770934),(1582,116561924366485),(1584,71335183677961894102401192),(1585,9408979010358152192181),(1586,855784545655709849),(1587,144295177574126863061208438789530416365572),(1588,549711873971165366793917595672),(1589,76170370343991457789018236),(1590,16711999657),(1591,1107989974220185766),(1592,1148557007965823133),(1593,1035947774888738918),(1594,631407757753807323065209356340),(1595,140204511256735),(1596,5172638446578192265074828335456412),(1597,135802303979684),(1598,42208100511290762892171477672987893791),(1599,126457663250599),(1600,9408699765738161193108),(1601,125907236135081),(1602,8560320680631456932009),(1603,9408708765238954852404),(1604,2631803753515837673407105083295069474304704585),(1605,5172638439930170181861991129489472),(1606,140202632208556),(1607,574468258824014910867908100249),(1608,140204712665257),(1610,106115490046121),(1611,139101174423721),(1612,9408979010355534749844),(1613,140202632143007),(1614,1148557005482795156),(1615,631425892784853725417055871134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722820,get4 s2722820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5963fa80c90ec1 0x26520e9cb0f03a5 0x2c635430b8b1a 0xafc4134639800e) (w 0x4d23e6c1350c9e 0x1ad445f48458c9e 0x229a53ac1d50dd2 0x1ac61c083870d62)) (q (w 0x1a1c0e78549114d 0xa6422580f510fe 0x1ac443a454984e6 0x232c4a785490d63) (w 0x13ec568842b0d86 0x22ec3f88135081e 0x1ba22a4c7cd108a 0x1de45068c3d1802))) (q (q (w 0x22740df85510592 0x1f3409a82730a92 0x4d44c888450fe2 0x1f362ca89788a93) (w 0x4d4422c2bf0ec1 0xc2453089629323 0x4d41648990961f 0x15442b785169323)) (q (w 0xb243ea877a9707 0x152409a84b91322 0x30061c4844a9323 0x13ec09a82bf1351) (w 0x31ae279850298bf 0xa4c2f281af103e 0x326417a8c9f11aa 0x53432c4c93948a)))) (q (q (q (w 0x11f623e86950dca 0x11f25c7c40b171d 0x2e3c39f837300e2 0xbc02e881715b2) (w 0x5bc0b8870b00d6 0x324c05d80d501ca 0xd1c1a4882910ae 0x26fc37b8019057e)) (q (w 0x10ac36686c90d0a 0xd0c25c840f18be 0x4cc0b08549026a 0xcec4bb43739322) (w 0xa4c4bc85cd193e 0x80a62fc1bf1402 0x29c42a8897903ae 0x317c072870b00ba))) (q (q (w 0x207430381bf141a 0x32861a188290fb2 0x27724e4c33b1391 0xafc65049dd87fa) (w 0x152409a84b906e6 0xffc21543739322 0x1bdc1ff85029943 0x227c2798ca10d92)) (q (w 0x103c149852b035e 0x328613986871152 0x130422580ab021d 0x1b4038847d07ce) (w 0x5c40358b8f0eaa 0x232c1a3834902de 0x1b0c017805d0d0a 0x35421786eb0d9a))))) (q (q (q (q (w 0x20244b68ca10176 0xa6400c8c090faa 0x2644099816106e6 0x152409a84b9081e) (w 0x1d5c066875e80d7 0x3243b740ab933a 0x215409a410f9006 0xb243af434780d6)) (q (w 0x10ac47e8bd086e7 0x13ec20789a70ffa 0x1854352858d100a 0x25d416285810bd2) (w 0x152403583470bd2 0x23aa1a3c4b9026a 0xb14407447d85ee 0x4d403583470a93))) (q (q (w 0x23d4638878480d7 0xd1e1648844826b 0x1d563d083571021 0x2e6a422c64f0ec5) (w 0x12e42f88443084e 0x267603589918916 0x1e0c5fc864f0ea9 0x1d564ce813310ae)) (q (w 0x1d5424b859f104d 0x1ac24584b90f42 0xafc09a83708eab 0x122c3728493026b) (w 0x1d54042806b08ee 0x2e3e11e87da86e3 0xd5e41783570f4d 0x5c2828c8b1069)))) (q (q (q (w 0x112c60b861b05a6 0x1aac35488c71196 0xd5c30a84290742 0x1e9e20780e1171e) (w 0x3843e482fb07d5 0x26344bf8a2487d7 0xd5c3d383eb1916 0x122c20780e1171e)) (q (w 0x307c3c243578c2a 0x12e432783570efe 0xdc409a83e307ce 0x2674042806b0916) (w 0x2ab43ed41358eaa 0xe841b58c8686af 0x1b544df8875107e 0x317c194883486e3))) (q (q (w 0x1c041b888f5188a 0x20fa1b8c3570daa 0x27244bc423d847a 0x181c47a86290f46) (w 0xdc422580f5047a 0x307c41f423d881e 0x25e408b89c886e3 0x23d431487a30dba)) (q (w 0x35407283710c0e 0xfa415f8357047a 0x125437283e707c6 0x12e43aa8135092e) (w 0x21403584770916 0x193c5c74135933a 0x125c25c877f01c2 0xd5e3278784847b)))))) (q (q (q (q (q (w 0x20dc1c384f31085 0x2634167860d14be 0x322c60d8403106a 0x20bc27583fd0c36) (w 0x193c24583eb0c2a 0x1ac4ce84b9047a 0xd5e60f835686e3 0x1ac24b823d06e2)) (q (w 0x1c8c40b423d933a 0x317c149881d035e 0xf8e11d8ba886e3 0x75c1e981ff0016) (w 0x310c4a14755974e 0x26a40d7810909e6 0x317c1498371103a 0x1f642608085081e))) (q (q (w 0x179440f8c9f10ae 0x122c47582f511aa 0xdc625c817b00d6 0x57c275805d0ea9) (w 0x354072828d0e16 0x25e446a85cb06e2 0x23ac0b4862505ea 0x209c2b1860710ae)) (q (w 0x1ac24584b90fb2 0x8f409a817b133a 0x6bc391882e86e3 0x311462f8293106a) (w 0xb3c1f181fe8eab 0xfac638883e87c7 0x1e6447a87848f4f 0x122c15f87a78f4e)))) (q (q (q (w 0x2e9c0eb83e28f93 0x5042e5815f0dba 0x235406a80e5051a 0xf4c17a89790eaa) (w 0x23ac64f84eb09d2 0x307c41f86070c4a 0x643e48169057e 0x5ec11e83710216)) (q (w 0x122c25c899d026a 0x193c36e413580d6 0x26cc3628b72847b 0xdc62f48273060a) (w 0xf4e0dc825b03fd 0x2d415681db0db9 0xa5c1148a9f0d8a 0x17a4139817902ee))) (q (q (w 0x1ad44974177917e 0x1cd2114c3370d8a 0xdc40bb43e38336 0x3841f5864f02ef) (w 0x1f265fa82968eab 0x1f2247ac1db12b1 0x23d23e4c1b900c2 0x1d541ab492f823a)) (q (w 0x122c24b8019133a 0x1fc21abc13500d6 0xb2441f475598c6 0x2dce55588ea955b) (w 0x31a46318c1f1559 0x19025c7c7550532 0x29d25cdc5e9054e 0x1e7415982ad0226))))) (q (q (q (q (w 0x17a413980e10452 0x1b143e486e894eb 0x9cc4ac82ad0226 0x1345ce47c98bd2) (w 0x2a941c381430e06 0x73c0ee88a71736 0x1f4443a836b0f92 0x4cc14c8be30f3a)) (q (w 0x24bc37447c994ea 0x307c3e480d501ca 0xd5c3aa8b8f18c6 0x122c25c813504e6) (w 0x193c3fb413580d6 0x125c3c087d718a2 0x1fda1abc13500d6 0xd5c40682bf1922))) (q (q (w 0x11f23aac1350fae 0x17a43038641066e 0x190419b8bea8f93 0xd5c406892f8c0e) (w 0x4d43aa87f50bd2 0x4d6035848b0972 0x8621abc11d126d 0x1d8a3aac24f04b6)) (q (w 0x174c5ab493798a2 0x24de49b875694eb 0x1f643c18c511021 0x1dfc16687da971f) (w 0x34c06f86dc9737 0x1e8c19c864506ae 0x2f043be464598a2 0x19165c78b9b0c8a)))) (q (q (q (w 0xe841d2804f0801 0xe2422586d5137e 0x10a40608109105e 0x124c0998161081e) (w 0x2ea6641898c973b 0x20da60bc365191a 0x1b2452f89bf18b2 0x305c16784310c1a)) (q (w 0x20bc1fe84070806 0x2e3c5cd840f09d6 0x122c6288b9d182f 0x2e765c78b9b0c8a) (w 0x32545ab8c7906a1 0x2e743c28c59864e 0x124c1d686570d7e 0x9f403584770c2a))) (q (q (w 0x13040998161026a 0x2e3c5cd84b90c8a 0x1f243c24493933a 0x2e3c2498af91132) (w 0x124e035848b0972 0x124a322c1091801 0x209a249c135058a 0x1f6a35fc8111922)) (q (w 0x22663f887d91132 0x17a44978c59107d 0x122c25c88990d7e 0x125c09a816904fa) (w 0x4d4162806b0926 0x1e24628882e8927 0x4d415d84929133 0x124e0df89ac826b))))))) (q (q (q (q (q (q (w 0x24be19a832f0431 0x22a25cec64f1081 0x112c603838117ca 0xdb41ff8659020a) (w 0x3006207864510c6 0x4d403584971511 0x203a544c135173a 0x21041f58b9d8576)) (q (w 0x1ac24b879b0916 0x4d454482c10ef6 0xc0c64a43eb8c9e 0x131626289b49513) (w 0x31664148c971081 0x103c621864510ed 0x25fc218464590c6 0x13ac1c38c0107fa))) (q (q (w 0x1a54372864510ee 0x11dc24584b9081e 0x1ac404849510c6 0x30244b686871152) (w 0x9cc4ce83eb1176 0x11de09a88290fe6 0x124c632833512f1 0xca4294889f039e)) (q (w 0x21dc1ff8ad88c8b 0x191438186af1762 0xf9c1f484c10f72 0x30244b686871152) (w 0xf9e41487f304e6 0x7cc1d08a8f07fd 0x13ac5ec838707fa 0x11dc36a89bf10ee)))) (q (q (q (w 0x25b434388a907ce 0x122c25c82731812 0xfac45d899d1052 0x152409a806b0fe6) (w 0x1fcc1f588bb18b2 0x174c4b1406b826a 0x21021f3c30916f6 0x6fc5c143e9974a)) (q (w 0x1fcc15f83e888ef 0x1ac09a83eb1176 0x1ae09a806b173a 0x29a09acaa91211) (w 0x32743fb40a7819e 0x1cb21f5c83f1022 0x1afa260c1450b4a 0x1b144c145a5834e))) (q (q (w 0x1f6c55087f08c8b 0x15dc46e46e58fb2 0x1d542ca85b49013 0x189c1e882f512f2) (w 0x218e30385750c4a 0x17a407082290565 0x1fc44138799101a 0x260e0dc89ac92ff)) (q (w 0x20d24cec169171d 0x1fda2b3c8030ace 0x27dc3b04b7b98a2 0xd342198a6c93ef) (w 0x1e14219c32704ca 0x19444c64b9d84e6 0x2ec4ce8b7b0a56 0x31421987629763))))) (q (q (q (q (w 0x2ac4fb8273173a 0x10ac50e80191762 0x1ac46086d1120a 0x9cc09a4433881e) (w 0x24dc5bd813581ea 0x1fd25cec169133a 0x1d8a5d8c811183e 0x4d607a8aa9026a)) (q (w 0x19a43cf85d31441 0x1d7c3fb80ff064e 0x3d45d885e9026a 0x2952219c0190866) (w 0x5a41f58371145e 0x10a429585670aca 0x15964ce81690176 0x28922b3c2fb1929))) (q (q (w 0x159c1b886698926 0x26740b4840f0aca 0xdc600c8b7b0032 0x1e0c3fa84970ac5) (w 0x20fa2b1c48b1022 0x307c3c2849716e6 0x324440645658916 0x1fdc055878113f2)) (q (w 0x24141b885630aca 0x6446086d11196 0x1d7c07f869a86e3 0x2ec42128135092e) (w 0x10cc1b880f5173a 0x1d8a09ac01900d6 0x4d4160875f183e 0x2d3c41a41358032)))) (q (q (q (w 0x24142958c1f06e3 0x230450e86d10176 0x109600c8bb1081e 0x9cc2f48c810565) (w 0x35407286dc8867 0x256455481db0866 0x2ec4139842501ea 0x69c3fb44258032)) (q (w 0x5da219c0191762 0x1c120bbc16901c2 0x1e1424b83eb178a 0x122c5d88c1f02ee) (w 0x5de00c8433084a 0xfae1b2827f1319 0x10ac1b2827f06e1 0x14542bd82ce86e3))) (q (q (w 0x317c54084d30992 0x307c1b84425837e 0x287436880bb120a 0x20d2219c40f1182) (w 0x17436e8a0d0cee 0x145626b814300c2 0x17940ef83d3159d 0x232c2238387106e)) (q (w 0x10bc36e86c300ba 0x145405d80d501ca 0x1e8c26b882f1392 0x10cc07a810b183e) (w 0x166c4e643d3881e 0x60c41b83130bca 0x10c427f816b09e6 0x14c2219c497107e)))))) (q (q (q (q (q (w 0x1ad42f281d90a96 0x13c42798297106e 0x2bac52a84ff035e 0x59c0b14515881e) (w 0x2a0417984d70992 0x6fc5068a011916 0x1e141f58515106a 0x109c30a84970c36)) (q (w 0x26320b1c82f0916 0x31121f5c365084a 0x10cc27987a309ae 0x25e4312856909fe) (w 0x5b424586070c52 0x132416744258862 0x317c219c57b09a6 0x18941f58425106a))) (q (q (w 0x58c41f87a70c0e 0x232c60f848b081e 0x231c48286d90d12 0x230436a87010da2) (w 0x75c12781fe82c7 0x10964bc828d07d7 0x17441f86070c52 0x3943c286dd092e)) (q (w 0xa640b180e101aa 0x1ac1e98c1f0916 0x14560aa817482c7 0x28942238a850f0a) (w 0x1aa448288c71196 0x20d44c688530d56 0x18402e86dd141a 0x5842078143009a)))) (q (q (q (w 0x18a22b1c82f0266 0x125c41f860712f2 0x27242b180e10f0a 0x41c08687a309ae) (w 0x307c0b180f50216 0x5dc00c83d30916 0x10aa0b1c06b026a 0xf4e48284fb134e)) (q (w 0xfdc1a886d118ea 0x1e0424b8a0704ca 0x1fdc6488c51101a 0x4d40bb801902c6) (w 0x1de209ac06b081e 0xb241a380bb193a 0x135c64c4163943a 0x1de4595864482ef))) (q (q (w 0x58c07a82c9068e 0x1ac09a80190c9e 0x364075871482c7 0x2dcc3bc45658eae) (w 0x122c32782c9068e 0x4d41b9813502c6 0xdce301847e82c7 0x26a223fc27311e9)) (q (w 0x2b422b3c36504fe 0x15ee2b3852b193a 0x1b4405d89050856 0x230450e8019057e) (w 0x2c3594603881e 0x134c26484ab01aa 0x1f5438889b917de 0x1f643f88273153e))))) (q (q (q (q (w 0x13244168c5a8cef 0x179452f8b290e0b 0x181c1c38863103e 0x1ac23d3c827102e) (w 0x232c22387a7193a 0x103c2bd842b0d86 0x76c59586e88d63 0x17a41398a9f0562)) (q (w 0x1b0c46584470f4e 0x2ec06a80e5085e 0x3d420786770d62 0x58c32782bf0c06) (w 0x1a92301c06b026a 0x103c46086d107a6 0x266c35243d3901a 0x19de3fe880d081e))) (q (q (w 0x216434381dd15c1 0x19dc36188cb088e 0x3d43eb85e9081e 0xafc3fa85e907a6) (w 0x1ac09a864f0c06 0x47424c86e887a7 0x126641382730226 0x180e64984d70f41)) (q (w 0x207440b85670892 0x181c64e8857151e 0x1b4446380190932 0x2f1c41344999182) (w 0x1d542d382068acf 0x189447582f5051a 0x4ec27785670c0e 0x126406a80e5027a)))) (q (q (q (w 0x112443a413d8032 0x4cc5fc897f17c6 0x60c301881c8933 0x327442b816b151e) (w 0x15ec21884990c0e 0x1b643448019081e 0x230436888c7120a 0x1ba20b5c48b027a)) (q (w 0x209c43f849983b6 0x1c4432288b48acf 0x35407284310ace 0x241409e816b0176) (w 0x23041a283490da2 0x122c00c8343081e 0x1c0c3798446827b 0x229c552838702d7))) (q (q (w 0x223443a81cf03ba 0x159e099882717c6 0x231c64984d30e09 0x218c54786d1103a) (w 0x103c2bd87a7088e 0x159c00c8c9d0c0e 0x122c00c8343081e 0x193c1e9813d01ea)) (q (w 0x159e0b1806b026a 0x126641384991119 0x25e4385805d07d5 0x12644758aab051a) (w 0x3d42b380d501ca 0xf4c2458019027a 0x1ac09a81630c9e 0xfae26b859e827b)))))))) (q (q (q (q (q (q (q (w 0x4f609a82bf0279 0x2fcc054803301a1 0x20143fe8449148e 0x2b940088061121e) (w 0x1b44482813302c2 0x230436c8689030a 0x2a440486448153 0xd2434d8795151e)) (q (w 0x1f5c15f8855068a 0x3152054c80d0c0e 0x123c207838306ce 0x21640b58aa4868b) (w 0xac40e788050ffa 0x96c3ca8c3710ca 0x1fd42f486450aee 0x3d440687d7081e))) (q (q (w 0xf4c245813d0152 0x1ac09a81630c9e 0x2b2054c135057e 0x32443bc40ad84de) (w 0x1d8c49b8905140a 0x103c46082c70da2 0x95c1a841358032 0x58e1938645027b)) (q (w 0x5ae16387630ec2 0x3d44848afb1269 0x3d40b5434981fe 0x2a400c806b026a) (w 0x2a416280a90576 0x2b445f288a6826b 0x12bc4e4847c82d7 0x20dc166879086cf)))) (q (q (q (w 0x12344cd89d517ca 0xe1c1c183890cb2 0x4cc0b0840f0702 0xf4e4cb8a90859b) (w 0x754153825b1452 0x7041018207039e 0x20dc39189d50aa2 0x1304396813f121e)) (q (w 0x22642f4840f18a2 0x2ea223ecb8f1736 0x191402683a506ca 0xa1c23e44998286) (w 0x69c3c2849901ea 0xb3422386d5137e 0x103c5c78b9b1132 0x33c05f80bb00d6))) (q (q (w 0xaec09a80a9019a 0x9ec34342cd8152 0x69c23ec6dd106e 0x22643ce8061070e) (w 0x3d400c8b8f0286 0x232c46084470576 0x1ac20782cd0d86 0x4d405480cd0176)) (q (w 0x44c46b872c859b 0x237411886448933 0x134c26482cf0932 0xed459987850f92) (w 0x1b945c78af91542 0x2ec06682cd0576 0xb2166c1350152 0x18406f800700fe))))) (q (q (q (q (w 0xd940e084d30992 0x1e145128c170dba 0x122c48281a70862 0x4744608a1d0da2) (w 0x2e6c20780f50226 0xd94641402d971e 0x1fe2078431144a 0xe1c41b89cb0d4d)) (q (w 0x232c22383810933 0x103c628807f0d86 0x1fe5c78b9b1132 0x1e1209ec3270279) (w 0xb4322813d00fe 0x2192016cb8f1736 0xd4440f88c5045e 0x1d6c40b8265070e))) (q (q (w 0x1264417407f82c6 0x111c1c0801900fe 0x1b0c50e88cb01ea 0x103c0168a05092e) (w 0xb3409a80a900d6 0x2e12016c0a90576 0x1fe2178a250916 0x127c2558599059d)) (q (w 0xaac2eb8beb0a72 0xe1c41b89cb0d0e 0x1b0c46584470702 0x10cc312413580fe) (w 0x1fc51286c512ee 0x24142d2883f0c0e 0x230450e86d10916 0x1b9435f85e9081e)))) (q (q (q (w 0x20bc303813480ff 0x1914106813d107e 0x1afc2f4807f01ea 0xb415d840f0dca) (w 0xb6054806b059a 0x237203fc1ad17d5 0xd9a09ac4af0462 0x96c2d8413d89ae)) (q (w 0x2ba20b1c54b0b1a 0x2c62d41ad8016 0x5ae0b588268463 0xb605482c50059) (w 0x227a054c31d0431 0x31f405d842b0a1a 0x1e6c3dc89f9092e 0x1b443288b05120a))) (q (q (w 0x22ec3f9840f1182 0x42c58287b8859b 0xfa416680871052 0x21043f9806b101e) (w 0x28143d942cd805a 0xd9c57788ba86cf 0x1b444148c95120a 0x1fcc20788c10576)) (q (w 0x152c3ef43e99082 0x22a4219c6870bae 0x12663f98381070e 0x111c368890506cd) (w 0xaec20788290932 0xb341f480f510ee 0x2ada1b3c02d00d6 0x20a224ccc95153a)))))) (q (q (q (q (q (w 0xd9c45d84990576 0x210416683e901ea 0xb3601687f300d6 0xb41b3c2c90ef5) (w 0x9cc34343e9859a 0x143601688768983 0x32822b3c2bf0599 0x20a4604896d0176)) (q (w 0xb42b383e90fe6 0x232c56188768af7 0x15ec21485030de2 0x6bc26088a909e6) (w 0x3024149889f12da 0x159c41482730a56 0xfa4035840f0176 0x25b22bdc02d0fe6))) (q (q (w 0x167e41487f31812 0xffc0df8b8315a9 0x14341c388f906ca 0x20a42cf84c11152) (w 0x1fcc035857b0ace 0x15241f482cd005a 0x1e12016c02d059a 0x1ae408883f128a)) (q (w 0x2f6a166c5690a01 0x192401643e983ba 0x14365d287788a03 0x14040438ba5104d) (w 0x140428682c10032 0x48c36e450d8032 0xcd415581290a93 0x26ac584897903aa)))) (q (q (q (w 0x15ee1278bec8acf 0xcd415580af01e2 0x30b22cfc97903aa 0x2c40c645a583b6) (w 0x24bc2d286dd015e 0x9cc4d68af30372 0x180c184859e8c07 0x1e8c16088110ace)) (q (w 0x109c2868763107e 0xb426184b90032 0x131464a459f8a02 0x1e7c16087f5098b) (w 0x167c3fb875f101a 0x140401684c30032 0xbf453089308b3f 0x314324806a8c07))) (q (q (w 0x7ca035c2c10176 0x2bcc31486dd015e 0x2fb42a4467784e6 0x25e40ea824f0556) (w 0x2f6449785a50cee 0x15262b38a1d0916 0x75405882e10431 0x7cc2d282ab0dba)) (q (w 0x26b457981b9125e 0x251a058c56704e6 0x19de1838979125e 0x2c62a480f50162) (w 0x1526408852b1449 0x93c09c804d03fd 0x25e4146819103aa 0x24142a48669083a))))) (q (q (q (q (w 0x230436c86d10cfa 0x20fc05887a301fe 0xb04408806b0a02 0xb4207850d0ec6) (w 0x2032035c59f0032 0x1fdc05586491512 0x2c63af82c10fea 0x19f409c80550ff9)) (q (w 0x1e7c07f88c10db2 0x1cf43c0819d098a 0x14044068af11512 0x1d7c16087f50162) (w 0xb42cf806b0fee 0x2c14528406b8032 0xb43168443174a 0x50a058c0190a02))) (q (q (w 0x1452286c05d022e 0x9dc36e45158222 0x152614b8291037a 0x1bdc2dc85690a09) (w 0xdc458f86c907fa 0xe24356459f881e 0x6bc2cf8c43021a 0x2634149804d03f6)) (q (w 0x283413b8143106a 0x20bc09981610222 0x159c408841d049e 0x14342a48979097e) (w 0x20fc01684c30f46 0x73c54546698a02 0x1ef40ff80f5106e 0x93c03081bd0286)))) (q (q (q (w 0x26fc24588528d37 0x7ec0d786c90b3e 0x26341498a25009a 0x9dc3348143106a) (w 0x1a6c36e8111141a 0x15244bc8635049e 0x14342b3882f1022 0x130c3d184b9081e)) (q (w 0x159e280883f005a 0x11de1b284771319 0x1ef4313860b0431 0x2f4428288370ad2) (w 0x6bc0dc81bf106a 0x2d1c3aa8c148c6b 0x18d414785d304ea 0x1b244a786f7084a))) (q (q (w 0x18c423b84310d86 0x39436e805d105e 0x20fc2b380bb01aa 0x6420780b10a02) (w 0xc7a058c02d00d6 0x95e1a7835304ae 0xbc4212c9171561 0x95e12b85678602)) (q (w 0x95c31ac6491019 0x130c05887f70f3e 0x2a2058c019005a 0x1c8c44e40a98646) (w 0x1ef40d781bf114e 0x2834374466983fe 0x64c224889d00c2 0x19a4031805d0ea6))))))) (q (q (q (q (q (q (w 0xc4c11f87b71596 0x245c04383511562 0xbe41768a1f10ea 0x140448c82fd1622) (w 0x64e00c806b0162 0x20d41898449105d 0x3024295872d128e 0xdc454984308cd3)) (q (w 0x204434489050636 0x230433486d90da2 0x298a334c477081e 0x1e8c1fb86d1120a) (w 0x2c244c6850d1022 0x15262078a010a92 0xe1c27985691461 0x1340fd88370b62))) (q (q (w 0xaac0a184c1048e 0x754149872d106a 0x1a961398c090a56 0xa7c41b83871451) (w 0x18434d87bd0c66 0x1ab41c48a84853f 0x28340a18835009a 0x143414f86dd0222)) (q (w 0x2f40b686690f46 0x241446383710862 0x58420788c10da2 0x132c1df40bd8266) (w 0x167c3e7848b0ac6 0x20d414981af03f6 0x17436e8a0d04ee 0x50c3d1804d00c2)))) (q (q (q (w 0x3d4085810d020e 0x1d543528811017a 0xbd420e897908ee 0x20bc280883f0a92) (w 0x6403580b10326 0x16845a040bd805a 0x14cc4bc82050eaa 0x20dc0ef87bd0a96)) (q (w 0x23e41c0882f070e 0x1b7441f805d08ee 0x2ec06a80e50a02 0x1ac00c8193017a) (w 0x15440e6406b8162 0x16c205ec1ff040a 0x64e40186910aa2 0x266c224816d148d))) (q (q (w 0x1b44482819309f6 0xc4c123810b07ee 0xd443fa8781156e 0x2e2c3cf896f06a6) (w 0x1924406825704ca 0x1ac3fb840f0ffa 0x1ae01680190162 0x2c22058c36d187d)) (q (w 0x24bc632416d92f2 0xa7e19a89468327 0xdb64bc823b03fd 0xdc60ef85470405) (w 0x1ae016864d00d5 0xefe3db8b8b0f45 0x229a20ec8ad1139 0x22c223bc837098a))))) (q (q (q (q (w 0x2b1463285d317d6 0x2a6c23b81dd0d0e 0x151e08c86490c9a 0x10c42948035014d) (w 0x1aa4482894f13e6 0xe1c1fe83a10d56 0x18c41df854709d6 0x103c099864d0c92)) (q (w 0xb426184b900d6 0x95c40840358916 0x204412b8826814f 0x1e8432686490a93) (w 0xb42618991006a 0xe1c2198476806b 0x152c4b445638702 0x3194562892f1162))) (q (q (w 0x25a22cfc11903ba 0xcbc45882190aa2 0x10740e78c65158a 0x167c23b8bd10a52) (w 0x2a6c2b183a107fa 0x130c25c83bf0232 0x1de22cfc6310c92 0x167c23d8759098a)) (q (w 0x253c16384c304fa 0xb1436489bf0d86 0xd4215864900d6 0x1e8201ac02d081e) (w 0xb1432480350a92 0xd601684c300d6 0x21d423dc4c5105d 0x130c03582c5077e)))) (q (q (q (w 0x152601680350c92 0x20ba2cfc0bb0285 0x13143b1445f88be 0x1d82334c7590ef2) (w 0x152440b469b858e 0x100c2754035806a 0xd601a80188a93 0x1a9649789a30431)) (q (w 0x25a356c64d0059 0x1340a18c03125e 0xff4201840b074e 0x46454d8c8309d6) (w 0x25e08c8563083a 0xe041c38be508ed 0x26342628ad08d63 0xcbc64182188d7f))) (q (q (w 0x151c29481cf18ca 0x25c354894f0c62 0x1ac425c81191536 0x5a435686bf012f) (w 0x109c1b585010776 0x122c1b2806b04fa 0xb425f84bb078e 0x11ea197c03506aa)) (q (w 0xcbc32488750d5a 0x1ab41df432f805a 0xcbc01684c30a02 0x554497818c865f) (w 0x12bc56886e91906 0x1e7408c836509d6 0x2e0c0f7819282ab 0x5543cc878f1906)))))) (q (q (q (q (q (w 0x22c20aac06106ca 0x139427080971316 0x3342cf814502aa 0x17c422184270176) (w 0x4cc1b2806b04fa 0x12e4261864d0d7e 0x4641b5802d0a02 0x14a423b4097806a)) (q (w 0x24bc0c984f5039e 0x1b0c4a781191906 0x1afc2b18097085e 0xd94207864d0c62) (w 0xd419781190a02 0x193422f4035805a 0xefa01ac02d006a 0xd428080978c9a))) (q (q (w 0x266201ac02d0986 0x1934053415584ca 0xd43d08501104e 0x1aa01ac02d0986) (w 0x130c3568669058e 0x1a6c2808035005a 0xd600c806b006a 0x1e4441b8a89114d)) (q (w 0x233422340a783ba 0x228a197c563031b 0x21d43c4882f0606 0x4640a1804d065e) (w 0x1e144918836865f 0xc4c4b3864d1162 0x15a42b682090b12 0x181433981a90a0a)))) (q (q (q (w 0x3041dd87070e1a 0x103c1c48383070e 0xa1c066802d0916 0x1b44463806b0502) (w 0x6a646086f30e62 0x11e404e809b0301 0x1b8c337849b00ae 0x2fc0b080c10002)) (q (w 0x54a000c0cf019a 0x1b8c33f868b034a 0x69204dc49b0dbe 0x10040c086c10d16) (w 0xc404d83ab08f2 0xe941d08001009e 0xb432681610352 0x1a2403580cd017e))) (q (q (w 0x230436a89bf0db2 0x17fc54788a68003 0xe041c3867317ca 0x2c6c1d08b61083a) (w 0x14042078001078a 0xb432681610916 0x231c0358281050e 0x230436a89bf0da2)) (q (w 0x2a2443a4001806a 0x3d40008789105e 0x33419783bf0266 0x103c01a80bb00d6) (w 0x601685010c9a 0x1264018c98b0f31 0x63204dc47d009f 0x1264417409d870e))))) (q (q (q (q (w 0x26c04e815390ea 0x40a1804d00c2 0x103c05d80cd0f3a 0x1934280803500d6) (w 0x17b403f4001805a 0x22c441b8a1103e6 0x13c03fc64d0c5a 0x13e32680a70556)) (q (w 0x193403f835708f9 0x26e21988a680ff 0x1964008807f0932 0x13c24a848f0d2a) (w 0xe0c1c383bf020a 0x4cc0b0848b0ac6 0xdc07a83810c9a 0x230401bc0f502a6))) (q (q (w 0x10c447c86c31196 0xb4207864d0002 0x14ca000c501006a 0xe041c3881f0a96) (w 0x8fc066824711f2 0xd4440b8783156e 0x2044132896f06a6 0xd4035802d0c9a)) (q (w 0x62808001104e 0x2ac3bc8a890ec5 0x1da2027c27d0192 0x3d42198771070e) (w 0xe0446588c1058e 0x13c21888f90d86 0x1ac016840f0c9a 0x1a6c0008501006a)))) (q (q (q (w 0x20da000c06b0002 0x22b45f287911512 0x25c08c8562809f 0x5ac0278345015a) (w 0x103c1b58389070e 0xe04326842906aa 0xc65c58030809f 0x13c4178b8b10e9)) (q (w 0x230436c86d1120a 0xde32680370c9a 0x2a3c2a8856f1881 0x19344588a25009f) (w 0xd4418e831080ff 0x5a457782651906 0x1fc20e8c950062 0x1fe326836506d6))) (q (q (w 0x1fc4178c9710e9 0xdc22386d1120a 0x9f4016840f0c9a 0x122c280803500d6) (w 0x1dba01bc0010852 0xdac1638779009e 0x1fe1b2848b00d6 0xdc03f82c70ed1)) (q (w 0xde000850100d6 0x20bc43a8ac10f11 0x122c02789a880ff 0xdc413800106ca) (w 0x2b0441340018a02 0x10cc41b40379022 0x26e04d8499012f 0xb1404d838702a5))))))))) (q (q (q (q (q (q (q (q (w 0x230422380f50702 0x1ac20786c31196 0x13a04dc501006a 0x107401888b11666) (w 0x334326807f06d6 0x26c215842f06ca 0x1ac0008501005a 0x152c61d4031881e)) (q (w 0x111c1c38381103e 0x91c36188cb102e 0xc041788ab7085e 0x1e0c1a98351019a) (w 0x1934408803704ca 0x14040008031104e 0xd4035802d081e 0x1f6c5c587f08003))) (q (q (w 0x43ec864d0c92 0xaec0354001805a 0x2e9445740018002 0x1fac32686491072) (w 0xb600088070002 0x73c0ee85251141 0x22ba018c55d0ab6 0x9ac41c864f16ee)) (q (w 0x1fac25c88211166 0xd60008807005a 0xde3278b2b115d 0x29b415688390d8a) (w 0x20e2035c2730bd2 0x3d45548a9f006e 0xc438186f31182 0x1fac410803500d6)))) (q (q (q (w 0x401688b3100e 0x193c60f88388063 0xb445988070fd6 0x148c43740358002) (w 0xc615f8030806f 0x22bc018828b1071 0x22cc40387eb006a 0x1f22016c001005a)) (q (w 0x1ccc3764031895e 0xb140164035992a 0x1fe09a864480d7 0x26e3248b8b115d) (w 0x281424b82e91215 0x31443c98913014f 0x26c459855f0ab2 0xaec410806b1072))) (q (q (w 0x43f5802d081e 0xb60fd814a8003 0x2172035c1190289 0x2a9204dc1290246) (w 0x1dda09acc0711fe 0x2c220a9c797018a 0x8a415681d50d6a 0x5ae13988b90bd2)) (q (w 0x21dc3918a0f1151 0xab407a8337113e 0x6bc35a81d50d9e 0x5ac2f1897b0522) (w 0x60600082730a56 0x252a0c6ca2d0a69 0x1f0c54f41a58aa6 0x8261e088048353))))) (q (q (q (q (w 0x9cc4dc883b154d 0xa065fd869c84d7 0x31ea197c6b51305 0xdb21a2c1b917ea) (w 0x6f40d4436d851a 0x23d442e41a98372 0xeae07280d50f86 0x3c21dfc0b10861)) (q (w 0xf160578003023a 0xf1e148897913bd 0x30d2140c2730501 0x812200c555049e) (w 0x24141df441d9892 0xeae13983aa877f 0x2172214c1bb1385 0x14c222fc111022e))) (q (q (w 0x12843b3447b8b22 0x1014204876688fb 0x125602683a4880b 0x73c36a81ff137e) (w 0x1c8c09a8c07035e 0x26842a588a5070e 0x42078595049e 0x268224dc36b09f6)) (q (w 0x55a270c595049e 0x265a0abc219132e 0xaf43bb44f59326 0x1d9c4bc893e8a03) (w 0x276c26a84cb011a 0x1d9a282c9ed0816 0x87409a452589aa 0x103c3de88a50e46)))) (q (q (q (w 0x2ad42db421d849e 0x1c8c45285911876 0x35414981af03f6 0x18402e885d04ee) (w 0x25e417a824f043a 0x15222a3c8730886 0x15d43b3856389aa 0x151c314862b0c12)) (q (w 0x305442e456d97b2 0x50c06a80e5051a 0x18160ae8b7c8b13 0xa4c3b381fb0f9d) (w 0x217413b80d50c0a 0x93c2c4806100ba 0x1d9a2c4c8b712f2 0x18a431586090aea))) (q (q (w 0x162645b85630b12 0x151c13a81ed051d 0x25a461d85b70a66 0xe04452854b0b1e) (w 0x1b0c465844b180e 0x1d9c20188731336 0x103c2b6849f0956 0x22dc282858883db)) (q (w 0x93c2cb85b48a0b 0x21722c4c9790c46 0x181606a80e50122 0x13542018589148a) (w 0x141424f84ab0ece 0x266a1f3c8b707ce 0x323a334c40f11de 0x1ad428883d7049e)))))) (q (q (q (q (q (w 0x38414b8a8104fe 0x21ca13fc551037e 0xfc42e466f870e 0x112c33788a48cff) (w 0x1b0c02e88cb06e2 0x1fec0728a7710ba 0x6fc207842704fe 0x21721b8ca0d0c2a)) (q (w 0x1436286814300c2 0x1a2e2b785510a21 0x1d9a356c57d0431 0x270c10c46b18c0a) (w 0x1b061ea837a8d7f 0x25e45ea8a7f0d7d 0x1afe10182070472 0x1baa36fc555185d))) (q (q (w 0x17437446e380ba 0x1ad414b46e580c2 0x4c63346ed81c2 0x263c1d2899b15b2) (w 0x1be446586af0d96 0x140c083810d0de2 0x13cc1c38a790e46 0x140a009c36b081e)) (q (w 0x6fc35f46af96e2 0x1be60e782028d7f 0x2f441d08581133d 0x27dc09b4705870e) (w 0xdac5d785c712c6 0x31b440f83870ec2 0x17ee2ef85fa8e0f 0x1c3615e8ba5105d)))) (q (q (q (w 0x2ec0628b0f0f1d 0xa4c2e68bae8e23 0xa4519472d837e 0xa4c014c5130a22) (w 0x1b5a399c5c90b9a 0x86236bc38f03a2 0xa4414b82750372 0xd4a3adc6b50e7b)) (q (w 0x301a3cacab1044e 0x1ff44028859119a 0x4d40d786f88f4f 0x10aa09ac40f0e46) (w 0x70436046f99482 0x23cc2e4868b0a1e 0x13ec30a869111c6 0x2f0c21546c18aa6))) (q (q (w 0xf3c0e0837a8f67 0x18942e7850f0a22 0x26fc1d348538aa6 0x2156325883c874f) (w 0x1e5c070816b006a 0x1cc44f7416b892e 0x111c36a86f30e02 0x215e1c684bf0b06)) (q (w 0x6ca432c3ab1939 0x42443980cb0162 0x226c2798547020a 0x18a43128a8f0ad2) (w 0x14145ec87b50da6 0x229443288b910ae 0x1e5c3e1848f0982 0x5ac45b874f1812))))) (q (q (q (q (w 0x416000840f0916 0x22e41d581a90525 0x42613980010c96 0x4240b5c0871079) (w 0xdac35741098002 0xa4c44d81af09e6 0x10b20d4c2730a56 0x124c261889b06d6)) (q (w 0xd140c9836d0f6a 0xd5c0ed805d0562 0x6a405d80d510ba 0x2294139840f070e) (w 0x460487c30982 0x22dc43288b910e6 0x20943bb81050212 0x3092082c1610002))) (q (q (w 0x3540b641a9981e 0x30243e1885d128e 0xc4c1ab8109116e 0x6a44128777020a) (w 0xdac43941058002 0xcdc19786c48213 0x76c2f4816d855a 0x60406c80eb10ba)) (q (w 0xd441e864b1172 0x9cc00084970f2e 0x5ae325816a865f 0x3d407f89030f69) (w 0x21740ed816c868b 0x9cc0c080d901d6 0x5b600088b90bd2 0x243c4528a3710e5)))) (q (q (q (w 0x54c0cf89c7009a 0x20f41a2816d0f2e 0xcbc0b588b9183e 0x9cc0008133081e) (w 0x3d401e821c82d7 0x1b4c44d88730432 0x258c394885d0c16 0x5b65ec89851302)) (q (w 0x4e445283c90cf1 0x7fc100804d0a96 0x13c42f6847a8303 0x29e44a181fb114a) (w 0x6fc44d836b043a 0x1d540ea8181035e 0x420782f512f2 0x3c405786d28303))) (q (q (w 0x9cc5848af30c52 0x3fc33b87b483f7 0x40c0821d81ea 0x54c0cf81fb10e6) (w 0x109c5ec816d0f2e 0x5b600088b70266 0xbf45518a8903f5 0x6040b6883c8303)) (q (w 0x445b8133084e 0x1bdc27982cc82db 0x1b4c36488a50c4e 0x3c4057842f0982) (w 0x2bcc44d81af0372 0x109c2498b09135a 0x16220c0c15304e6 0x1d9c0c081fb8806))))))) (q (q (q (q (q (q (w 0x122c257849f0956 0x20940b588b702da 0x5ae0998001081e 0x192c36f416d97ee) (w 0x3fc58287a08303 0x27dc3c18497146e 0x60440881330ca2 0x31b40b6881f102e)) (q (w 0x1ccc2fb416d82d6 0x20740c0c553037e 0x2fdc41388170e0e 0x414099816b02da) (w 0x186c5ad4105884e 0x42c5b387b482d7 0x83424d85cd0ba6 0x407086ed0526))) (q (q (w 0x17141518aa482db 0x1b0c3658617129e 0x125c4cd86690df2 0x4c0d7816d0f2e) (w 0x226c452836b09e6 0x21420785510a96 0x192c45c86150532 0x4e09981050002)) (q (w 0x5b43ad81b909c1 0x5b6000889b01c2 0x13cc38285690df1 0x26fc361894f06d6) (w 0xa8e207899b0d92 0x9d457081d90679 0x18fc52f89df09ae 0xb362c685e50fa2)))) (q (q (q (w 0x16bc5f083fd07c9 0x16f442e856903be 0xb3405d80e501aa 0x1c9c15188a50b1a) (w 0x266c36486cb137e 0x5b43cb849705ce 0x4207889b06d6 0x5b61a186150532)) (q (w 0x28841998755040d 0x173c1b187b500ba 0x1ccc014810b01ca 0x283413f83710ff6) (w 0x109c009816d037e 0x192c45c86150686 0x14040008873020a 0x3212009c001020a))) (q (q (w 0x24144cd889b0aa2 0x130c08588c10da2 0x246458288b90f6a 0x125c2078873183e) (w 0x4c41e86510f2e 0x7b2009c001020a 0x151a0b6c56d0916 0x241453181df860e)) (q (w 0x1ed426188c10da2 0x28ea0f6c40f02da 0x1ed428283e70916 0xdac0f680f50216) (w 0x9fe00088b7081e 0x1a2c030805d06c5 0x6fc50685510d7e 0x12e452f88a4859b))))) (q (q (q (q (w 0x65424584490cd2 0x77c3da88eb062a 0x1e5c166889b02da 0x1ac20b6c60712c6) (w 0x135c2828177093e 0x5b407a810b0f6a 0x22e4303886312c6 0x22dc166889b04fe)) (q (w 0x443985010002 0x51e54c814682ef 0x22dc0bb8ba51079 0x4e00081050026) (w 0x1d9a0bbc4ad08f9 0x16da0efc4c909a6 0x125409a427f849e 0x26fc1c3889d15a2))) (q (q (w 0x103c43a8c070daa 0x6fc014872c865f 0x15542e4832f067b 0x1de44538baf0206) (w 0x303c63684270c96 0x13cc30d84fe868b 0x21dc44f83ff1336 0x1b4448288c7067a)) (q (w 0x22ec0818877180e 0x17242ee8c310ef6 0xcf620784270bee 0xcf20b5c16b0da1) (w 0xd1660783450aaa 0x2d421abcc0f0025 0x301c36b86d11886 0x1dc43ab88570546)))) (q (q (q (w 0xdac14c8085081e 0x6ca1b6c317057a 0xa8c065848b1642 0x1dc43ab885709e6) (w 0xdb40818107021a 0xa64042840f06d6 0x1c343b440cb862e 0x258c2aa8c6d0196)) (q (w 0x1dba065cbaf0b8e 0x32e065836d857a 0x172406581bf0d15 0x4c1a28357175e) (w 0xaf43bd40cb820a 0x4c2aa83571296 0x1eba065c0cb020a 0x31450e84c3160a))) (q (q (w 0x40c3288791092e 0xd163b888a7106e 0x1d8c24b86510ead 0x5ac19743578ef2) (w 0xa8c1ab8103046a 0xdac1a2838709e6 0x2abc3c7432f881e 0x1dbc44a86510206)) (q (w 0xcbe197889d106a 0x253c335829b1529 0x10bc50e86c30c62 0x18043c48497018a) (w 0x21ac08184f30ca2 0x1da4436882f10ea 0x103c2138181065e 0x303c19e855518da)))))) (q (q (q (q (q (w 0x32c00981050aaa 0x4145d28708820b 0x20da065c0130196 0x1545094105974a) (w 0xcf62ee8bae865f 0xd160008bf71015 0x20143d3804d0269 0x269c40187fd081e)) (q (w 0x2f44ee85b6826b 0x834123823f0802 0x27ec3c08c3306a2 0x1b4436a8905137e) (w 0x31b44028859180e 0x1d7c1a287f50206 0x9942aa89e10ffa 0x202c207864b0fee))) (q (q (w 0xcf440743458002 0x2034000880b068a 0x5ac60343458196 0x4d20b5c4f30cd2) (w 0x303c3af86c10206 0x1fd42aa842718da 0xd14000880b17ee 0x12ac37340cb8196)) (q (w 0x15f418f4135893e 0xd162b38627069e 0x1c8c368890515cd 0x13cc1b5840f180e) (w 0x10c4141850286af 0xa0e48288c70ce6 0x9ec6108c3510b9 0x4640c9868704b6)))) (q (q (q (w 0x1d5420e419383ba 0x10cc13c88d107ea 0x28f21b8c1dd0d0e 0x14321c6c4bf071a) (w 0x65434143ab8a2a 0xf9633986fc8793 0x1baa1f3c5c90a25 0x22921ffc1170222)) (q (w 0x10060e781dd154a 0xd7a20ec54d10d9 0x8e40f5447d945a 0x48c09486e8892b) (w 0x13862a985f48937 0x22da280c27b10b9 0x13fa281c0010c96 0xdac1ab86690c32))) (q (q (w 0x301c36888c709e6 0xf4c294450d881e 0x73c0ea82a704b6 0x15440e08203040e) (w 0x1b54380850d1136 0x243c4528387180e 0x3d42f48001081e 0x32c3e1806110e6)) (q (w 0x20f428188b9116e 0x2f021e9c0010eee 0x29e444d451589ae 0x30840ff8551035e) (w 0x2ec069885d03b6 0xf243cb82150286 0x96c207890f114a 0x10021e4c0010c8a))))) (q (q (q (q (w 0x14a6000836b0df6 0x16e42a3c40706f5 0x14a444d85731906 0xac445281f5070e) (w 0x17442e827b0d0e 0x96c1e4804d00c2 0x1ed432285e9084e 0x22dc06580010a2a)) (q (w 0x441e85031172 0x43bb83d310e6 0x20f415b80ca8793 0xf261e48001104a) (w 0x13ac0ac84030ecd 0x20920bacc1b02ea 0x192c45c43d3856e 0xf2416180ca8a07))) (q (q (w 0x32221e4c001107a 0xa2427e889b0aa2 0x1b34361866b0cce 0x281424b80a704da) (w 0x1e5c412822f019a 0x5544da8ab10f2a 0x14a6132835305c6 0xe041c384331149)) (q (w 0x232c07a8433888e 0x281424b86c3143a 0x103c4c58797019a 0x16dc2018c488a9b) (w 0x22942a587bd1876 0x1cc415286370a42 0x1b4437986a10ce6 0x83412388c10db2)))) (q (q (q (w 0x20941a0826d0216 0x14a43da84c30a9a 0x103c22188b90c02 0xc4c1a982d10002) (w 0x2292152c26506a2 0x33424b8163146e 0x20943cb822f0216 0x69c62888c50f6a)) (q (w 0xd4c1a882a51266 0x443982650002 0xf2400088b70196 0xf26325882e854b) (w 0x1d82294c27d1379 0x303c0658bf7056e 0x303c3b182a50a9b 0x9f45fb89bd054a))) (q (q (w 0x6ca2b3c2a50196 0x15b627987050ad2 0x1c122bec3311279 0x154c2fb45898aaa) (w 0x17d660787708b8b 0x1d5c24b85550545 0x2eb230bc507006a 0x31b42fa461991d2)) (q (w 0x430c86170beb 0x18c612389a08c2f 0x52405d804d1381 0x1d5a328c471170e) (w 0x15541518155092e 0x19443b0810b0eb2 0xe1c1b58617081e 0xa8e2fa850d01ea)))))))) (q (q (q (q (q (w 0xa8c4748bad0549 0xa942b380cb0002 0x14362b48be68547 0xba405385bb0fda) (w 0x26fc3668667092e 0xdac21886c90dee 0x31b401a87908b77 0xd4410686308beb)) (q (w 0x31b43c846179866 0x32420786010b76 0x2eba2ddc55504ca 0x185c2b685bb1862) (w 0x253c27d855504ca 0x10c436489bf0d86 0x159c064840f06d6 0x15b606582a3054a))) (q (q (w 0xae42ddcad3102d 0xa8c15286178aaa 0x1dba151c56d0196 0xff41d3456d981e) (w 0x8142db86d5009a 0x8fc12388e1074f 0x55461983510eb2 0x6bc144463184ca)) (q (w 0x1b342b486670a22 0x1d5c50282e9014e 0x9b41c386310156 0x103c60787610ee2) (w 0x17246368bf704fa 0x447485550bee 0x1dea318c5550bfa 0x14dc318860113c2)))) (q (q (q (w 0x159c06585550ada 0x1dba2b6c2a3054a 0xae440e463193c2 0xe9c4f8465197ee) (w 0xd443d0823f048e 0xe1c13281551866 0x14443ca87a0874f 0x29c51b856901fe)) (q (w 0x207c1d38783092e 0x99430080c9081e 0x17dc2e480cb0572 0x19442a98bf718da) (w 0x15b415182a50ace 0x15b415286170196 0x12e453a43a78196 0xe1c60384470692))) (q (q (w 0x232c40e8c6d112a 0x1e3c50286c30572 0xd0c207889f18a2 0x154c15c8c2e8693) (w 0x177443b43498692 0xd2443585530bee 0xa942b380cb074e 0x1de2151c56d0546)) (q (w 0xd2615182a5181e 0xa945fb82b9104d 0xa8e06583490546 0xa9610a85010d0d) (w 0x301c1c08be51149 0x4641d543498896 0x1f2445c84c30f6a 0x22e21d3c4af0972))))) (q (q (q (w 0x1f0c2618061121e 0x152c0c983710f6a 0x1b0c4658c07114a 0x110c439836b0862) (w 0x170414443ab881e 0xe9c1e9444b9286 0x32c05d80cd0f2e 0x140600087770546)) (q (w 0x159e24f84ab0ecd 0x140400083ab0eed 0xeae00080cb07a6 0x95c6488a1b0f69) (w 0x5d43da456d907a 0x12bc1d388250216 0x405d80cd0f2e 0x189a2e0c0f50972))) (q (q (w 0x1d542d481f305a2 0x6bc0ff820304b6 0x12bc3cb82e50896 0xaac1fe804d09d6) (w 0x26fc20083a1074a 0x1b0c3648667129e 0x21cc1b584310d9a 0x111407a84b9081e)) (w 0x43bb856d0b82 0x32c2b683ab07a6 0x1d5c0010546 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,614072969614363113974894600244),(12,168),(13,936845489248256133),(17,125355601207437),(20,8560320698774942154901),(22,8597155608787969843348),(24,1148557008100057245),(26,106115154387101),(27,108202919621147868883861591),(28,124824173590529663033212935),(33,113260906135695),(37,59848580340445931772117127),(39,1139536614571671721),(53,972878135497531540),(57,139104060350652),(63,77078355877185557999304852),(66,1491011),(67,12953510069),(72,549711271537546043973914738823),(75,59848912444900099224289344),(77,9150409306713055330424),(78,257522661479593917990119702536),(83,37783433354946641343717405),(84,106115691372716),(85,810733705034899477),(86,1072080858955935917306779172883),(88,2150158272886700121074969509773318),(92,8080475631340185878675),(94,54408155911284314405404804),(96,15089819494550180372486),(101,6235476935654773530676),(104,163423802254450952530827460612),(109,959367336615452819),(130,9335088428728472879168),(132,1116958685064241221),(135,8412526029114077519893),(146,968373436358566035),(151,963857191877664901),(154,1139532215585505332),(155,257517825444211009154460098580),(158,1148557003871985814),(163,65289890352962715876794501),(169,9150287705672744869909),(170,106114214781085),(171,77075957791451526288629917),(173,13208620918393862373446),(176,548888),(177,1148547662855119017),(178,6715425574331791884309),(181,20771297059784266967696001725559767062),(182,23295503726819064579780289707207642615560005935126),(186,614085362985820779363846750328),(187,1117014217448464504),(192,1121522215525195945),(196,74357129233564152391721113),(197,972894629648474259),(198,609136625549358419929361334407),(201,614088385706306278547124330616),(210,140204444524713),(211,140200686051497),(212,136900539498520),(213,16711868585),(214,119860593524904),(216,855784546259615879),(217,267426484283635822124312592404),(219,881501563393400308432514744324),(225,99517413433477),(228,887308094182588581),(229,1031423832416821381),(233,886453928013460644046087569431),(239,1148554259388268664),(240,972877035583185029),(246,2821381857799320909064802629623489551428780054),(248,96766755192968),(249,9335183005420361162902),(253,9335047910626820530345),(260,1148554806257565748),(261,1783483730447679532),(264,8781695134059420057773),(266,761194658957279365),(267,116561924366473),(268,12483674284),(270,42041865872276319979451679392716234775),(274,1139531664621707438),(276,77076068480927015890034836),(280,981897982156128310),(282,12617964804669589348377),(286,7084207323526202368121),(289,1108016912255041711),(296,106115355779217),(298,936844940431990924),(299,139101174309023),(302,9408979010357816631455),(304,936843839980814476),(309,9372053975570247237780),(319,1071984268623077545),(320,9076667382909313130665),(321,8458066893528130193255825274339381),(322,63475357754257671850197139),(325,1148557006153883817),(335,824254950418931862),(337,9297920179767735935061),(338,5030609565318356064841384489697400),(340,7969961814377993781383),(341,104465886920854),(345,1107989974220185750),(358,1139536611954204825),(359,981897982156210240),(361,17114341557),(364,869295345141883030),(365,1148557009173799084),(367,1148553159809392795),(373,1144014369299832886),(375,106115557081245),(379,139100905914525),(383,140200685994141),(389,77078319204407881947021516),(390,626466878999079603339101806748),(399,106115691282591),(400,17114800281),(404,13208364209916567396422),(407,1724207860542239893189139798081553),(414,17114800297),(415,1148538865755807952),(418,9335178527110910517407),(419,100065759666241),(420,56829527424418711765394402637217603606),(421,1148557009710751934),(427,302088503152122026567689216022),(429,815235655193903188),(430,108311694327940),(431,109411205955716),(432,116008275722372),(433,124804368744580),(435,1143997876692525121),(438,1026904284635602999),(440,8560329699375181013142),(441,126035128804232467466305562),(445,116561924366468),(446,125358017388676),(447,125358554259588),(454,314470019275912684101796749334),(457,8191327264457945718919),(459,126458200178887),(460,117661570228358),(461,126457663250566),(462,126458200121478),(467,42041865857416807382142707155096821847),(469,5030456037479264321142633945276440),(470,15053020595190753755202),(472,112709740839044),(474,140204712583327),(475,113809252466820),(477,307041169708493860410606764060),(478,120406322233476),(479,567608602120696846113410996416178353750022),(480,17114800359),(482,7822243731756700311687),(483,58035486812987758201766036),(484,105561640116296),(486,126035128835749417312296977),(489,1116992771199606837),(496,13208337187768711651407),(497,5608458752490387791896),(498,1616859343012642866),(499,1112516666678870180),(500,1040435979809603753),(501,1148557007965823135),(505,9076770979996205965462),(507,12617996332616766644255),(511,9371662145907978174590),(512,7261716711681375559422779744510025),(514,1117012568382251128),(520,262468981064678267941168398340),(521,102762421323924269040902169),(523,14647106653327127003140),(526,1121524411662123080),(530,869296994207998111),(532,9335097462319832473769),(534,28413151353713249686683668),(537,56829527310523996209794495192050057289),(539,126455112474729),(542,118757524668551),(548,16783410208714565355257269412828520470),(552,59485062437019034444379789088444694532),(554,14966907031),(556,67103352950438941372235908),(559,9150301217023463555192),(565,16711868569),(569,864774699459543093),(571,69519986897367911763853376),(573,9076843046387410395302),(574,9076694401208206639236),(575,9408663735840825065607),(582,119688268305299409180672066),(585,1031427681043259561),(586,1035927981732978822),(588,1139516820879122582),(589,9297983259302731743356),(601,139102516584605),(602,139101979771037),(603,9335079442971306139816),(608,1040432131384615062),(610,1139516820879122591),(624,1121531562515169449),(634,9408970011955795984558),(636,15436906723),(640,41209495859030133097403498497317208085),(641,1144050653183541313),(642,5030582330033028885675221376270456),(643,16711606425),(645,9335174023512826806453),(646,127555160875089),(650,140200014766233),(657,108202919607636519910301769),(658,9150589483137300160632),(659,9408979023550479843517),(660,105565330513945),(661,1031424932129874068),(665,1071984270166769830),(667,17114800357),(675,116562259910788),(676,14899970255),(678,616545220591176260804527267864),(688,139101174407344),(689,14765645983),(690,6678405983748827086872),(691,1139547059999326328),(694,76473708436860169337102400),(701,788222854663676037),(702,1148522920622301349),(703,1135037413527748780),(706,990910679573217413),(708,487338852829515411319103394396088543289412),(709,1765480330611507246),(718,628944875140655635248625090734),(719,84122706968597),(722,855784545857036423),(726,15975623494759893843988),(733,136904767504438),(734,63140865368410444705342629295335899156),(738,136905708314793),(762,9187347844052095385628),(765,136904701575337),(769,1139531664957284500),(770,41210571104068828448880504870070820984),(776,9076816018191502762162),(777,1144052860663316671),(780,1121489224001454104),(792,1121523865865715736),(794,1135006070667681844),(796,1135026966690889852),(801,140203706269886),(802,1148518521837527190),(809,1751936540138848260),(810,8449424029661579591814),(811,14352044320389790793794),(812,1787965337157812228),(813,106115489980583),(814,1823994134176776196),(815,262470492037476332790507159556),(816,9924825742699498405954),(817,14499618272979467206722),(818,15385147564608570695757),(819,3547445),(820,31133566511758590756855830),(821,1860053722890649650),(823,1116958685198475335),(824,1139529467276329108),(825,1878068121400131634),(826,972895729159970963),(827,76471531784143406464491670),(830,3547417),(831,9150337241971252297848),(832,1044961022799421613),(833,2535556242401824443232662807896093),(834,3547421),(835,1040432131183288470),(836,3547423),(837,1139536614974103716),(839,3252517),(840,1067452076055625780),(842,14610298737421724516418),(843,16712122473),(844,3416373),(845,819738703185756213),(846,106115557138606),(847,215426352397781691466688806934),(850,67102135280663800726134934),(851,1148544911861424294),(854,1139541013222080686),(857,92368775725188),(858,103915996954781),(859,1026900988382969956),(860,2040023),(861,80273342496840),(862,954843394345042004),(866,140200551833772),(867,9298023808193663434908),(871,1107986125795221654),(873,9335183005420965167254),(875,257522661221316971963724513287),(877,12953551007),(878,864771401797632064),(879,136900540088374),(880,5608377720133963186200),(881,76773025234156882953797758),(882,9297920205609078169724),(883,981897982156111924),(884,1134987379439861884),(885,1143994578694602878),(886,815247201072816281),(887,963850593599782998),(889,3514711),(890,3449189),(891,3481957),(895,9076843046387410083975),(896,3481959),(901,819735405523927094),(903,118757524684933),(904,76472970621129420695609365),(905,1035908187637710950),(906,684627416702812184),(907,810728206269186100),(908,1148555909729329329),(909,657604719426961424),(910,139102919524565),(912,3416445),(913,31133566489239492302766102),(917,3383679),(919,314473646274691918429740843030),(921,9113736533434378395812),(925,8560081976655523029127),(926,846776247426293908),(929,8412530547011919970441),(935,1139511323186667673),(938,12483698857),(946,1148555360644874430),(947,1117012568181407864),(954,117661570228375),(963,887309742174822532),(970,106114684592287),(974,824251650810216583),(978,711649014467035166),(985,59157542458167219491669574446014414916),(989,968374537145360519),(990,127005338443912),(991,14765719759),(992,15385156568508619440178),(993,9150409303414520447096),(994,972870438513442949),(995,9372008966515296960686),(997,116561924366501),(998,1148557009240957109),(999,139103791849648),(1000,9408969986663605567636),(1001,1148556459015700687),(1002,1148557008100057269),(1006,16711983320),(1007,8560329705973257527465),(1020,959366238378950809),(1028,140204712886445),(1033,1044941228167471268),(1034,130857454837965),(1041,74357498236005667501957255),(1046,140202699489415),(1053,9076667379610442629270),(1057,267426484283635819374929559620),(1058,864774699728445464),(1059,15385134050509878386741),(1060,119860794368133),(1062,1148518522240204950),(1063,972895727280783495),(1064,1860038328989687830),(1065,626472924218568077831166369961),(1066,1116998269227999352),(1067,38387232159450403762200638),(1068,1035926876180766772),(1070,1116972980930379896),(1071,16711852215),(1072,1148547662922703024),(1073,1148557006959190185),(1080,1148518522441482390),(1112,138551351042169),(1118,68916741526723105849024660),(1119,846776247090651269),(1120,1540282755446382614),(1121,779213455781740692),(1122,140200686117036),(1123,3416421),(1124,9408812373322977894598),(1125,3383639),(1127,140202632265903),(1128,1071984270166614182),(1129,140203706269907),(1130,631425893670432554441829171358),(1131,544759511306613043529272934533),(1132,21103583736698346516996984514950627336),(1133,9335115471769868869780),(1135,140203236565190),(1136,12617964806318856790047),(1137,139104932896988),(1138,1062977070912282788),(1139,119307280253000),(1140,119305065267224),(1141,140204712886460),(1142,990909030104211609),(1144,140204712960220),(1145,16712122597),(1147,1544781406935744532),(1149,1148544913472061599),(1150,2941269),(1152,1148518521434792086),(1153,1148518522240098454),(1154,3416405),(1155,1049444274347475008),(1158,2793757),(1160,140204713017532),(1162,689132662241525788),(1163,106115355779241),(1164,12953551017),(1165,13208620914545437368393),(1166,9150274193224595308596),(1167,139103590645948),(1168,9371635122109512581172),(1169,9335115477817450897565),(1170,16711876791),(1171,103366241001619),(1172,117110606307475),(1173,139103590383803),(1174,106115624304809),(1175,105015642783903),(1176,1139548159443738805),(1177,140200685994143),(1180,9335174025162966974676),(1181,12618036868861838041110),(1182,105015844151461),(1183,139102986543292),(1184,2924885),(1187,855784546259771542),(1188,1031423832416747653),(1189,17114800360),(1190,972895730300870806),(1191,3383655),(1192,2941285),(1193,74357129233564150579642518),(1194,1139532766012637389),(1195,1139541563179573424),(1197,17114800344),(1198,74357424264358147099312296),(1199,140202229760159),(1200,9371806280889343991966),(1201,139104999612573),(1202,1071984268623323333),(1203,12953567401),(1204,1139538263033618601),(1205,968374537145335958),(1206,9371635123209427206198),(1207,139101174366365),(1208,3121509),(1209,972863841443577989),(1210,1148557009711120606),(1211,1148557009710989502),(1212,139100905971886),(1213,100617461989524),(1214,12581147876616525348872),(1218,1139511323186667653),(1219,9335160511064878760114),(1220,16712007911),(1221,12953510045),(1222,1026926273861558336),(1223,1540282755446382662),(1225,130857454665901),(1226,9298230997419579539660),(1227,140204578291884),(1228,106114684543133),(1229,12544240884268099321929),(1232,9298230997419579277484),(1234,9076816018191838306482),(1236,1026920776303419446),(1237,824258248953725061),(1238,103366375415972),(1239,140204712763580),(1240,1040433780048076967),(1241,7084401004151520624668),(1243,103366375415941),(1244,99517749108884),(1245,100067638255641),(1247,3481929),(1250,2793753),(1251,227806659927586938473215590408),(1253,1040437078246555702),(1254,1148557009711120574),(1255,6715326459403781218327),(1256,8560320698775009263749),(1257,9224480046622218576019),(1259,9408947493956987871391),(1260,954848893111279751),(1263,76169411045732989051043988),(1264,16712007833),(1265,9224480046622352752787),(1266,1144039658134380649),(1267,314463067140644518311135330335),(1268,130857454641328),(1269,5152348602382944499075917903282326),(1270,14899970193),(1271,7748766872050519959116362566647870),(1272,103367843513964111937658905),(1273,124825649627337670324174870),(1274,106115624247441),(1275,6715317487940734992405),(1277,12544348967910376710169),(1278,140204712976574),(1279,140200686092433),(1281,116010624778388),(1282,12544348966810663952413),(1284,227806659411078104409348145160),(1285,16712122581),(1287,2040039),(1290,9076770979995400183955),(1291,9150553435095270719608),(1292,65894058146388948185825332),(1294,3468402264857574031380),(1295,869298644079460476),(1296,1148555360443285663),(1297,56826376422338053885018252),(1298,102767107247278954608328724),(1299,257522661627167870579594543126),(1301,1026924081684324520),(1306,118758464233607),(1307,31133234447846165530722324),(1308,972877037260972165),(1310,272378244514564324466885181462),(1311,972895729294188692),(1313,703177750965524787600768081940),(1316,14899937487),(1317,14497276111),(1318,122060489293981),(1319,1108010315185176726),(1320,9372081014208897974367),(1321,1107986125592780823),(1323,10810269458237556883522),(1324,106115624198311),(1325,1026939476591943827),(1326,12953534641),(1327,140204511650014),(1330,12953551031),(1331,1040432131183132807),(1332,120960776331471),(1333,17114456254),(1334,1148524020133937318),(1335,103366240837765),(1336,139105000005820),(1337,118207768871048),(1340,257522661737839327822798422036),(1341,139101174407316),(1342,7969952822025031950489),(1343,124807187701924),(1344,124806717800596),(1345,31133566480230643780583444),(1347,986407080079966358),(1350,8191210148874180280465),(1351,139105000005852),(1355,1040435979809628310),(1359,1148518522441531542),(1362,13208332683068834390054),(1363,76775866208404963610247316),(1364,1148524020133961878),(1366,1135012667536121881),(1368,106114684649631),(1369,139103052849180),(1371,139101174472878),(1372,1135011022027219100),(1373,1026907584580100126),(1374,9076870068535266418886),(1375,7969952822021810364549),(1376,139101174309021),(1377,12618036868861838114889),(1379,1148553159809417388),(1380,1148518522441425049),(1382,12953493677),(1384,1135032458745126981),(1385,16712007863),(1386,139654889152577),(1387,7785350250756039655556),(1389,140202498261199),(1390,959382732328190084),(1391,1135032458745421929),(1393,140203706007711),(1398,106115490046097),(1400,139101174423697),(1401,103366241173637),(1402,1139536063003795624),(1403,68916889132195395157598356),(1405,869299739899117598),(1406,139102986404027),(1407,8117540287063797440645),(1408,1603340298196131908),(1409,1144034165945630846),(1411,140204712624301),(1412,103366375415956),(1413,140204511649982),(1414,981902380337037398),(1415,139100368904340),(1417,140204712845502),(1418,1148545463832150192),(1419,13134568226422474448964),(1420,140203236565158),(1421,13134550210374026240036),(1422,125909249401001),(1425,108312969494662),(1426,968378385771700374),(1427,76170185763930494244798588),(1428,140204713099471),(1429,140204712566957),(1430,1139510222534189204),(1431,9076843046387410460847),(1432,609136020754357694537386868870),(1433,1139532214645030940),(1434,864791192133959705),(1435,99135754586070623149162501),(1436,959372835784401053),(1437,9335183041156771053688),(1438,8412688192243149996164),(1439,12618036865012607426579),(1441,8412562074958963245224),(1442,71939646596776409890603142),(1443,1139548157161939118),(1444,1026940575633998021),(1445,68916815471344631917691028),(1446,77078097870501145153880262),(1449,1878059875465732164),(1450,1148536114761867423),(1451,1148555358832697527),(1452,1148544913472209071),(1454,564557484106178380711255556244),(1455,1148524020670898357),(1457,9224480048822248685746),(1458,140204712829133),(1460,959366238379032733),(1461,7895918079571503816727),(1462,107599010100150317097787465),(1463,130307430326404),(1466,1148538315999994054),(1468,14765719757),(1471,14899937425),(1472,139101174407336),(1475,136899466543252),(1476,16712122521),(1477,16980123831),(1478,761192459732680849),(1480,16711983287),(1481,136350716583989),(1482,15680200877151237996552),(1483,1071986467646464175),(1484,139101979844796),(1487,9076798002144061571207),(1488,16712007895),(1489,1139538264443338916),(1490,139101174407337),(1491,1148538865957093530),(1493,9076798003793396162695),(1494,16711876777),(1495,16712122537),(1497,1062977070777794597),(1498,1062977069301235887),(1499,609136020754362200886062203014),(1500,12102005421855090458632),(1501,9076798003793396162710),(1502,1107986124788383891),(1503,5030626911290534863811967796322424),(1508,981901280825409620),(1509,1108001519562055830),(1510,1139529467276443844),(1511,140204713017557),(1512,108202919607636520111628361),(1513,923324245609709713),(1515,9408979012556504359090),(1516,139102986346669),(1517,1040435979809603750),(1518,9408911461862038323398),(1519,1031430430090764457),(1522,1040457421293019305),(1524,981897982155882520),(1525,1139548159443722414),(1526,792726454291046533),(1528,999917328065290393),(1529,31133566520765789206003734),(1531,16711606441),(1534,74356907868128918665355417),(1535,959366238378991749),(1537,954862087519248519),(1538,1148536115768516761),(1539,12618036865013211799574),(1540,824258248953766021),(1541,107598235323386772274618404),(1542,117108257128581),(1543,16711491737),(1544,68916889244808478203216004),(1545,8560104494653659848837),(1548,1148536116573946006),(1550,139102651064516),(1551,140200686035113),(1553,1121524411662123108),(1555,9150292209824074612856),(1556,74357719601440899416244374),(1557,1071983720276615337),(1559,136904767946806),(1561,106114684666013),(1562,1044931881915957381),(1563,139104060407987),(1564,120960709165209),(1565,71939646596761015184359593),(1566,1031423832416788613),(1571,972878135497531528),(1572,117661570228361),(1573,129757876101316),(1574,54709649410832983379918876),(1575,9076766458802244731033),(1576,140200685936797),(1577,118757524660360),(1579,972894627769155717),(1582,116561924366485),(1584,71335183677961894102401192),(1589,13134550211474074664996),(1590,16711999657),(1591,1107989974220185766),(1593,1035947774888738918),(1595,140204511256735),(1597,135802303979684),(1599,126457663250599),(1606,140202632208556),(1608,140204712665257),(1610,106115490046121),(1611,139101174423721),(1613,140202632143007),(1615,631425892784853725417055871134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c6a222c1190b3d 0x60c23c83bb050e 0x11143da83190336 0x19b402b82b7104a) (w 0xe241c1804d0ca6 0x26fc4cd83a10752 0x1b543448905118e 0x22e446086d90da2)) (q (w 0xeac42d8615081e 0x13ac1fe80cf017e 0x12bc27488e906d6 0x32c06687970546) (w 0xf4a02bc0010eee 0x1e5c15180570062 0x15e00080cb019a 0x134152809d1149))) (q (q (w 0x30d42d08532813b 0x152c49187c308aa 0x18bc1ab40bf854a 0x22942798387147a) (w 0x1e744398401017e 0x1b5438082b7104a 0x12bc05d88b91182 0x32c06687970546)) (q (w 0x235c3e140cf8002 0xf4c257807f0226 0x135c26984c90ece 0x3343cb8057019e) (w 0x1ddc15180cb0176 0x10c202bc0010756 0x1b4448280cf8212 0x15c000840f1182)))) (q (q (q (w 0x2b043cb40578756 0x24140678109819a 0x15c41e88c10da2 0xeac15180cb081e) (w 0x2740a140578002 0x1f04368409d8f3a 0xe1c42b898f075a 0x15d449188a509e6)) (q (w 0x5d426587670786 0x4343da80c10ac6 0x2094136810b062e 0x216c20788b9013a) (w 0xa8c25780bb0756 0x21cc1b580cd0f2e 0x32c3bb805701ea 0x1fc41240c18002))) (q (q (w 0x3d409e87b50216 0x304084883c80ff 0x2ec066879700fe 0x15c00082a30196) (w 0x1b0c465843280ff 0x306207836b0862 0xf4c00080f510e6 0x15c00083ab0196)) (q (w 0x2ca43b3407f80fe 0x862067c49f0956 0x42c41241098aee 0x20f412b84990f6a) (w 0xa8c02b80f500fe 0xcec4e640578002 0x13a03fc5e50b36 0x10bc09ec3650916))))) (q (q (q (q (w 0x5d636889050862 0x21cc000840f0692 0x15c44d8001104a 0x140415b82a30002) (w 0xe9c3cb42878196 0x2cea152c0bb019a 0x13ac2b18a8f080e 0x63a18bc0011136)) (q (w 0x25a42d7892f07f2 0x1d9c2a8856f0806 0xc5c24f84ab0633 0x226c45c84c30f6a) (w 0x10ba18bc0010972 0x5fc245816f121a 0x1ed45f582e5032a 0x14544bb820d0f2e))) (q (q (w 0x181c2f486450062 0xa9418b80f50972 0x3d4000840f104a 0x1ddc0658287056e) (w 0xc600082a300ae 0xa1e54785cf0d15 0x40668797095e 0x28742458286854b)) (q (w 0x20943e181c1054a 0x13a152c0010eee 0x4f421842e586ca 0xb9404e413d943a) (w 0x3343cb8873095e 0x4412840f0176 0x23043688905027a 0x43bb82a5081e)))) (q (q (q (w 0x4f60668796813b 0x189414381bb03e5 0x19bc22342a58ade 0x1b0c2c788cb114a) (w 0x334201842f0b5e 0x127c25587970ece 0x15bc152848b095e 0x3d4000840f0aa2)) (q (w 0xadc0008825013a 0x15c44d80cb0062 0x892018c0010546 0x2764b78303049a) (w 0x1e5c06682e50861 0x15c44d840f013a 0x230436889050196 0x1ed464b88250216))) (q (q (w 0xc42b6883d04ae 0x287202bc0010546 0x15c24584af027a 0x1ed464b88250216) (w 0xc441e856d04ae 0xc600082a30196 0xa8a02bc0cb0586 0x402b883d192e)) (q (w 0x4f615c8824813b 0x40658031013a 0x27623884ec8063 0x32c161854d0061) (w 0xa8e5fb8816844b 0x1eca172c41d0b75 0x1b442ff8905118e 0xdac2078c0706ae)))))) (q (q (q (q (q (w 0x17fc3d9430389e6 0xa0e48288c70506 0x197437e869303a5 0x6d414180f90202) (w 0x29e41b584f30606 0x6d61c380c9081e 0x2f4425c858112e9 0xa0c36886fd131e)) (q (w 0x177420784f306d6 0x15a42c441d3870e 0xa0c0d986ab0dfa 0xc0e20784f306d6) (w 0xa0e279836b0505 0x186218bc31f069d 0x2b41df433b8be2 0x215c36c86d1091e))) (q (q (w 0xc6c4708a370dae 0x171c1a287590216 0x2ac181876f0b8a 0x32c13e840f0eae) (w 0x31b43b8838702c2 0x6940e9876e815b 0x1dc456080ad0ef6 0x6a419d8c6d0ec6)) (q (w 0xae4056cc0f0196 0x2fdc3d041a98196 0x325c471881c83a7 0x1b44482842f0916) (w 0x3242078387088e 0xe1c22386d10506 0x95c0e94303881e 0x6a415183030986)))) (q (q (q (w 0x241a0e9c0ad0196 0x20ac4178ad3036a 0x6a42f881d31022 0xcba0dac0ad0196) (w 0x308c3a680ff06d6 0x17d45698af10f5e 0x20dc40f82e508ee 0x74e6368615081e)) (q (w 0x6a40e981b50dbd 0x178c40f40ad815a 0x1f5a0d4c5f71312 0x2bc15841b585fa) (w 0x2c2151c1e903a7 0x2b400c40b186aa 0x6ce1b581b2815b 0x21bc47982e5912e))) (q (q (w 0x3242ae8559081e 0x180a181cb890ee6 0xcbe05d80c51566 0x6cc44b81810fd5) (w 0x103c213886f065e 0x2e243b9855d0ab2 0x6cc18188068367 0xda0d9c0ad1072)) (q (w 0x157c20788470dfa 0x2bd201bc55d0ab6 0xbf42388ba50a16 0x130c18d872e8607) (w 0x1dcc08183170f62 0x31ec313822b0606 0x208401b880705fa 0x177c2f188b31142))))) (q (q (q (q (w 0x20e40d985c70bba 0xde056855f0ab6 0x14fc3f040ad8d2e 0xc0e4f087708367) (w 0x14fc18bc8e90bf9 0xdc29d85f10606 0x18c2181c0ad0bbe 0x14ec21383031272)) (q (w 0xc0e05685c9006e 0x1fa408282b91009 0x2b42f185df103e 0x2e943fe41058606) (w 0x14fc0d988170572 0x2b42f18037020a 0x24e440e41058606 0x178c2e484270572))) (q (q (w 0x2b418181050a76 0xbf453841b3806e 0xc0e2e387e70fae 0xc0c49c8ba51005) (w 0x172401b853b084e 0x41605681050366 0x20ba0d9c53b1271 0x177c41b80370a7e)) (q (w 0x20d2181c105015a 0x172408283030366 0xde01b8427015a 0x2e62056c4810ecd) (w 0xac0e4837b0602 0x15bc2a2850f0a22 0xc43f7410589ee 0x1ed20d9c0370002)))) (q (q (q (w 0x16b436c41c98216 0x2adc46080cd1026 0xd4c085879705c6 0x15b413287b512de) (w 0x209413687ef04ae 0x6cc01b853b1716 0xc0e5cc837a84af 0x2e943f7432f838e)) (q (w 0xdc12b833b9016 0x16c42b781cc868b 0x26c42c88201186a 0x246418082f1156e) (w 0x14ec3f0827d04ca 0x325c40f43498366 0xd141a487e90576 0xd562cd85308693))) (q (q (w 0x1f5c5158a5d06a5 0x143c19787fc86af 0xd5c27b856f0a22 0xd240d9853b084e) (w 0x6d648c8349036a 0xd240da82fd0ff9 0x20145d287e8836b 0xcba0dac349036a)) (q (w 0x414288850f05fa 0x10dc3f384f70ade 0xc0c28741058a76 0x13dc345856f0382) (w 0xcbe48c81048607 0xe621a4c4270a86 0x15bc1f6876f0e76 0x16442db85b11876))))))) (q (q (q (q (q (q (w 0xc044d88265156e 0xd421abc44305e2 0x2adc2b785b1048e 0xd241ab889504ca) (w 0x109c0da8543020a 0x6ce1a281b30a76 0xd5c18141b590de 0x6d42a187eb112e)) (q (w 0x22ac45080010a76 0x6ce01b84270366 0x1f820dac03710e5 0x325c40b43459232) (w 0x1ff40da87e10576 0x1fba0dac34505fa 0x255a1a2c0371232 0x14fc1a8889b048e))) (q (q (w 0x1fbc01889170a76 0x6cc1a282f1156e 0xbc601b88ab036a 0x6d417885410001) (w 0x22ac12b41b38366 0x1ed2178c03704af 0xbc419d4345864a 0xf403242f1806e)) (q (w 0xd2657b8b2c8677 0x95e01b82571015 0xc0c2d88591156d 0x99440e881f0ade) (w 0x429d8427192e 0x42a181050a82 0x6cc12b82c1084e 0x24ac52e4105836a)))) (q (q (q (w 0xbf4213832e8367 0x41417880010a86 0x248c1864105836a 0x7041bd83cf07aa) (w 0x6d627b868b0a1e 0x150441a88370ade 0x95e3ed853b0a86 0x20ba0b1c57702c5)) (q (w 0xdc41e800104ae 0xd5212bc105084e 0xbc62f282191362 0x20f40008543105d) (w 0x20ba181c037020a 0x144427b88370a82 0x20d42b787db037e 0x20f4000853b0606))) (q (q (w 0xde12b8037020a 0x4162e7842903e5 0x16ba0f9c5ed1851 0x2b432042578b2e) (w 0x15d416d86c50b26 0x181c48886290aee 0x89c28840ad8bd2 0x171c2e48a7118c2)) (q (w 0x33a181c54f0ade 0x1442067c8f10bd2 0x23ca110cc610442 0xe0442143038606) (w 0x862186c3fd0ad2 0x12e404e432f965e 0x1b441d0844707fa 0x14fc1c382830d56))))) (q (q (q (q (w 0xb0c3ae8a0f0fd2 0x1f5c01b840f06d6 0x27418187e6813b 0x1514472409d8fc2) (w 0x27604e87ee8507 0x18a4315860b0d59 0x2ffa17bc4af05ee 0x9cc61e430384e6)) (q (w 0xd5e2f68b2e86ab 0x9721acc3590821 0x584068425d89ba 0xe062f7895281a3) (w 0x327a0abc6b502ad 0x24048438384e6 0xe262a789388123 0x18121b8c54b06e1))) (q (q (w 0xc2449343a78772 0x14242c2837c8757 0x172c21c83d70bfa 0x171c253862508da) (w 0x14fc5e843ad9416 0x2461dc80908777 0x10c21d3c0e1074d 0x17241c443bf86d6)) (q (w 0xccc5a3438991e6 0x83400482a28667 0x26dc1488b4301e2 0x892078c2730bc6) (w 0x14ec11242a390de 0xa8e29d82a28787 0x18a4315860b0211 0xf561bd85168213)))) (q (q (q (w 0xdc00c82a30b75 0x104656987608803 0x100418b82bd006d 0xa8e00c80370546) (w 0x8942ac855d05c9 0xc5e580822485cb 0x6a2200c53f0449 0xdc112841d8a7e)) (q (w 0x214c12785b8885f 0x2b4c1c4881c8863 0x2082217c427085e 0xb92217c42f15a6) (w 0xb96207853b0aa6 0xdc17282bd085d 0xdc172841c885f 0x2eb42388410883b))) (q (q (w 0x10ce217803705ca 0x1d7a222ca0f1009 0x278401b8447856e 0xa8c172842f0866) (w 0x1dc2217c0370032 0xdc20e853f057a 0xefc36486f7062e 0xc5e01b840f06d6)) (q (w 0x31b418b836d1039 0x10bc0c08ad313c2 0xdc00c82a305ca 0x132c29242e5884e) (w 0x1ddc1618036862f 0x22921b6c2e51016 0x64e29d853f0326 0x127c25583170631)))))) (q (q (q (q (q (w 0x64c44d8105151e 0x14ec1b6811910e6 0x22ac01b809d00ae 0xdc40583d305ca) (w 0x3d4428410585ca 0x103c1df80c10d86 0x27441288730183 0x4143da88b90986)) (q (w 0xfd43ba419385ca 0xc666158be506e2 0xc6445281751585 0x130c207844310e6) (w 0x64c44d809d104a 0x4143da88b9056e 0x416172880b006e 0x1f0c61a857d177d))) (q (q (w 0xdc40ee858d13fa 0x226c439853f114a 0x33e412853b019e 0xdb402b8105056e) (w 0x22ac221880b013a 0x1fba082c03705ca 0x30d404d417585ca 0x25e433b81d5049e)) (q (w 0x1ed404d8af30327 0x30445284c30982 0x22ac02b853b0a7e 0x9cc17288b9006e) (w 0x21cc41287ef020a 0x7ec2b340c185ca 0x5d40df8493050e 0x209408280c11136)))) (q (q (q (w 0x2a3435240c185ca 0x16444bc4319925e 0xdec2038b990b5e 0x13dc141850f038e) (w 0x1cf21b6c56f0a8a 0x7ec2c783a704fe 0x127c18b87670806 0x22943da85050956)) (q (w 0x14fc0f680f50216 0x1854166889b06d6 0x22ac01b80570a76 0xaf400c877704ff) (w 0xb9445c80c110e6 0xb6a060c105006e 0x2b659580ad0f9a 0x181c03f833313f9))) (q (q (w 0xcce172887280ff 0xb34452853f1135 0x40c3da877700fe 0x1fe05688250216) (w 0x209415e816d0eed 0x15c19980ad00fe 0xdc08280c102ea 0x1dfa02bc2e51156)) (q (w 0x1c443b740ad818a 0x12bc18483488183 0x17e42e688bc820b 0x2b43ae417588e2) (w 0x15c05d810502ea 0x2762138389013a 0x2b65f5823b0b6d 0x12ac2b383171491))))) (q (q (q (q (w 0x13a42038316820b 0x1fba082c10509de 0x14fc222409d813a 0x27440380cb021e) (w 0x43e02b80c90ffa 0x1324416800d1431 0x1a44218417589a6 0x13ec25784270c2a)) (q (w 0x14ec08780ab05ee 0x27406488070196 0x111c0b2410f80ae 0x1dcc112853b15a6) (w 0x43c02b809d006e 0x1e42087c09d181e 0x1dca0b2c771018a 0x14fc39182250206))) (q (q (w 0x27dc0d781650182 0x171c2e689630526 0x2ec4f085f715a6 0x109c0c0803700ae) (w 0xa8c04e810f18da 0xdac5a986fc8183 0x156c45088970776 0xa8c060853b044a)) (q (w 0x109c01b818118da 0x1cf2060c09d021e 0x16ac275410f92f2 0x7743e180bf186a) (w 0x2fe257892306e2 0x13c143802b0f85 0x229429f889b054a 0x12bc29d879d017e)))) (q (q (q (w 0xdc22183d310e6 0x3343cb88ab0062 0x3243bb80bb013a 0x30440580c100ae) (w 0x15c05d8b0e817f 0x3d42604165817e 0x22e413f81ed104a 0x21cc29f88a506d6)) (q (w 0xb3444d88ab0062 0x15c0b28153013a 0x33a0f6c0c1017e 0x21cc0f6807f02da) (w 0x27401880370886 0x5940a980bf1156 0x1f9a02bc0570182 0x15c00087e10a86))) (q (q (w 0x88443087f280ff 0x15bc02b80010a76 0x10dc1b6807f09ee 0x1fc02b8001084e) (w 0x1fe02b80370c9a 0x2764fe81630d89 0x2fe3aa821105e1 0x30602b89e50001)) (q (w 0x34067c2bb0e2d 0x1324118882d000e 0x101c2ba85ae82c7 0x1794594809d02c6) (w 0x304303858d14be 0x1fc02b80010a76 0x150c29e886c813b 0x58e02b80010183)))))))) (q (q (q (q (q (q (q (w 0x59644a854110d5 0x15c000809d02c6 0x3060608164813b 0x15c01b864d0139) (w 0x14ec21381b4813b 0x15c01b83430002 0x27604e856f00fe 0x58e02b82c5006d)) (q (w 0x59640285410ff9 0x15c000809d02c6 0x25e457e8218813b 0xd8c1af8bdc82c7) (w 0x134c416800d000e 0x163452f88630992 0x193429d89e50c0e 0xdc04e807f0002))) (q (q (w 0x312461d403780ae 0x5b610985910f7a 0x15c00080370181 0x340038362806f) (w 0x173c53881fb0016 0xa1c345849f0956 0x1fc04e8037037e 0x110203fc7e3006f)) (q (w 0x944050409d804e 0x61c424809e8183 0x23c0c7418782b2 0x12ac5e4408f89aa) (w 0x8ac0e6418f893e 0x1d9a0dac201186a 0x8620e6c4a30962 0xd7c3ef41ed8476)))) (q (q (q (w 0x1dc0c341fb86c6 0x2c006835c830f 0x10fa110c37906ea 0x1c5a4800d06c2) (w 0x40c4e7423b8016 0x9fe045809e84a3 0x341b0835d1799 0x1c74203800b000e)) (q (w 0x11bc25384ef0f7e 0xa8e1be8bcc850f 0x1d9a152cbad0fc1 0x172c2c981cd0912) (w 0x2d9430389770c86 0x172c2ec82ac839b 0x16c42b781b4859b 0x732172c54b1362))) (q (q (w 0x20245f5821905aa 0x6e414741cd8c0e 0x1d4402a887285e3 0x834107834085ef) (w 0xc0446285268667 0xc0458388c48603 0x2dbc21f43018bba 0x15dc11185b48693)) (q (w 0x40c3ac436d87de 0x3d45f943758216 0xabe15682af039e 0x8821bcc5cf14e1) (w 0x13e547804f0c12 0x1d721c4c3d70881 0x1f5c14387ef058e 0xb6c1b68974874f))))) (q (q (q (q (w 0x297a16dc5930bd2 0x155c056436d8992 0x134c2c985e50c86 0x2b620184a71652) (w 0x1fca20ec64d0fb5 0x10be20e84a711e2 0x10c61d384a7096d 0x57c00280dd0691)) (q (w 0x2b40d6841b174e 0x181c5b28bcf07d6 0xbd425384b30fe6 0x10743f984a711d6) (w 0x2b63f78431074e 0x2b448f82fd085d 0x2b63f784a7074e 0x2a92084cab70211))) (q (q (w 0x232c4a7844d14a6 0x2ed410c41ad870e 0x173c30584290eaa 0x1d7a1a4c5510ade) (w 0xe9e15d82870582 0x2f220ec2870d35 0x7544a3812f0676 0x9942628af10152)) (q (w 0x10743fa412f841a 0x129c084812f074e 0x2b45d28443050e 0xe9e15c880a8677) (w 0x209220ec40709d5 0x129c084812f074e 0x2e9414387770886 0x8ea084c0ad0676)))) (q (q (q (w 0x4be38e88db0aea 0xcee15d82870ebd 0x25da1d3c40709cd 0x17a43628be90992) (w 0x1dec3b08b651012 0xcee19d8287094e 0x10a616382c90fed 0x374608433b8676)) (q (w 0x2e9c0afc15f000a 0xb2438a442f8836 0x8ec005800d01d2 0xfac21782cf000e) (w 0x58c10984b316ca 0x4ba11dc4a717b2 0x4be253846f01d2 0xcec11d884106ce))) (q (q (w 0x1fdc14384728477 0xf446c80968677 0x1b740ff8041009a 0x10fc05d80dd051a) (w 0x204418181d506fa 0x20bc07f81910582 0x24bc2d286dc812f 0x57416088110606)) (q (w 0x25c3d184cb0912 0xecc304841b0c52 0x58c12784b30f0a 0x204204bc4a717b2) (w 0x16d42e382c10486 0x15d42038625186e 0x4bc3b18097059e 0xcec5ec8163049e)))))) (q (q (q (q (q (w 0x25e11d864d094e 0xb6c097c2bb0ec1 0x5763af877b11d6 0x57211dc4d30a91) (w 0x57625382870852 0x19c42ec8bff06f9 0x129c23788ed01d2 0x8ec1b38840851b)) (q (w 0xebc253815d051a 0x129c2c282a282bb 0x5440a6865e8547 0x60c1b783690066) (w 0x231c31984ff030a 0x1b445f98a3d0d12 0x27c407f81910db2 0xce1c384f30986))) (q (q (w 0x75c125892f1669 0x135404983fb073a 0x152c41b80330f46 0x165c2da85b70ad2) (w 0x58c3c28763049e 0xcec2598bd9051a 0x129c221882f0a86 0x20e420183df075e)) (q (w 0x57432688351056 0x169c2754093812e 0x12cc2174097836a 0x326c321823f012e) (w 0x73416a824f0b2a 0x1d9c20d84c9174e 0x129c5b28bcf11d6 0x137c1d38766812f)))) (q (q (q (w 0x129c23781050e3a 0x5761618776820b 0x1ddc41e82c31015 0x60e2218097020a) (w 0xe1c51e85830065 0x14ec2a588a509e6 0x3fc3cb88ab10b6 0x6d61c38a3c8067)) (q (w 0x164445284f30a7e 0x15a401985b70b02 0x182438e862509c6 0x226c3da84df01fe) (w 0x4143bb88b910e6 0x93c2598443012e 0x24c0c18bd902c6 0x12e405684a70212))) (q (q (w 0x40c10e8824839b 0x22942798387147a 0x16d429d854b0b02 0x15d420387cf00e6) (w 0x226c25c81cd062e 0x25c082877710e6 0x2f640b1824f0886 0x129c08480930306)) (q (w 0x57c2444073815a 0x57e3b386090836 0x160445284f30369 0x1f3c2da853b0a96) (w 0x3fc0af8575080e 0x21cc44d87b50986 0x58c12782130966 0x20920afc4a717b2))))) (q (q (q (q (w 0x169c0c981b5857a 0x1824312862909d6 0x10743b34193894e 0x60c039815f0326) (w 0x25c45c81050eee 0x24c41e84a70886 0x572039c109015a 0x24c405883d050e)) (q (w 0x1ed204bc0ad0212 0x1ddc25c84d50066 0x15a411d88b90a92 0x93c2cb85b70b6a) (w 0x12cc5ec828d02c6 0x226c2538873012e 0xebc08480ad0126 0x13a019c0730806))) (q (q (w 0x129c0198a8f0692 0x1fc019c3ad015a 0x1b142648ac6809f 0x18942ba822f1792) (w 0x2ca40c786070c52 0xaec3ff40738bd2 0x1fe01b80330516 0xdc03f82bf1061)) (q (w 0x2e943ff407f8066 0x20c401b82bb0127 0xcc03f88850c9a 0x1cc40c407f806e) (w 0x1ce019803700fe 0x22143268b8b1061 0xcc03f881900e6 0xcc440804f006e)))) (q (q (q (w 0x2f640b14073806e 0x25e507887c80ff 0xaf415c80931061 0x2fdc60788190ed6) (w 0xdc0198073009e 0x156c1dd88a08067 0x198c11b858a809f 0x13e02783bb154a)) (q (w 0x1dea039c00706c1 0x35c37140939242 0x4163878149015b 0x1142084c053166d) (w 0xe620afc387167e 0x58e29785310092 0x60e0ee85ed18dd 0x57a0c9c3010695))) (q (q (w 0x25220afc8cb129e 0x2f2c22d41cd81de 0x8de12185b4843b 0x1d211dc58f1579) (w 0x1240f340758796 0xfda0f3c5310a5e 0xbb452e428b8986 0x2b3436d8ab1051b)) (q (w 0x146c423880a85ab 0x204c4d088a5037e 0xd04117840302da 0x14ec16885b10b6e) (w 0x994018835106a6 0x1cc431b85810fde 0x192c36886f3107a 0x1ed418d84c30516))))))) (q (q (q (q (q (q (w 0x18b4221840f1156 0x15c45b88250c02 0x15e11f8a588063 0x4ba0b6c49f09d1) (w 0x1934449412f858e 0x223c60787e485b7 0xcee01988788603 0xd064ba824717d5)) (q (w 0x1ce21a4c2c91669 0x1d021a5c1a30332 0xda61a587a3032e 0x2c5a1b7c4cd0a91) (w 0xfd42da439d86d6 0xf2e2f78bfc874f 0xfae58680371791 0x17ac22b85d50a71))) (q (q (w 0xfde2f3897487eb 0x2e2c3ec846b1725 0xd7460e441d8fae 0x2bd417e81b28853) (w 0x10765c0841c8367 0x4ec1cd8a870019 0x2f41728c0301e6 0x8345d28469050e)) (q (w 0x91c4b780570426 0x4ee20e824d06a2 0x4ec25584071871 0x1c2c067885c8277) (w 0x4ec0a2843d022a 0x2e9423584691716 0x2fb43e240cf883a 0x11a41268057019e)))) (q (q (q (w 0x131c0b640cf883a 0x33c55b89188277 0x33e2348a4b083a 0x5b62cc839117b9) (w 0x12646f80491631 0x84e0e38a8113a1 0x2062143c64d0dd5 0x1bfa172c81b006e)) (q (w 0x9e452e441d949e 0x1f8a217c95d06a2 0xbbc1a7443197ee 0xebc1e7859c8867) (w 0x10de34e873c875f 0x13b2222c0331001 0x133c1fb444788d2 0xf841c283a08897))) (q (q (w 0x17442c98b308743 0xf862f386410c86 0x111a228c3ed0735 0x12a42204447899e) (w 0x11561e884e88883 0x131c22bc49d09d1 0x11a408d894c88b7 0x11e61398bd688ef)) (q (w 0x123e139869d0521 0x12661a7893d06a5 0x190c1a88719069d 0x1c5c60f86b28947) (w 0x12c6236895a895f 0x242220c46f0881 0x131c5cf409189aa 0x183c05f8bdc8967))))) (q (q (q (q (w 0x16342a585cf0c1a 0x76c0ff40bf94be 0x2aa40228a6c896f 0x193c448404584e6) (w 0xb146048800898b 0xb243b682bf1036 0x39437744dd8032 0x47423f44df81aa)) (q (w 0x44c08e86ee88ff 0x13ee074829089c7 0x131227fc0e10285 0x138c06a86cf021e) (w 0x17a423f84dd0dde 0x1db440d880105b6 0xb2400c82bf058a 0x17403086ee821f))) (q (q (w 0x14c028815e85b7 0x2eb4236888482bf 0xe4411d44c59172 0x131626287f28477) (w 0x143a015c02b0139 0x2b40a2409d8ae2 0x52a056c3ff0292 0x2b605680e7003e)) (q (w 0x8621ffc46d1759 0x2de226ec83b04f2 0x116c5814501894a 0x14164428a4b0a02) (w 0x1412284cad51081 0x512282c88508c6 0x2d40b94105820a 0x121c0b3450b815e)))) (q (q (q (w 0x2a44b387f282cf 0x32543f94487844e 0xb044144487890e 0xcc28484c5090e) (w 0x121e26285051126 0x412013c0270f89 0x296c098410592da 0x24c0df8145087a)) (q (w 0x41414c82bb101e 0x221423780ad004e 0x121c3bd8505098a 0x131c5dd40278fe6) (w 0x2b607184408127 0x1fc2082c4d108b1 0x8456e4441981e 0x2b421e814b0876))) (q (q (w 0x15442dc443b8952 0xf4437344598ae2 0x1f5a1f7c48107de 0x12b446b4481981e) (w 0x92404c43b38766 0x121e12382188493 0x2002262c0331019 0x13163eb84c50356)) (q (w 0x292c09a8b790dcd 0x101c37345058276 0x17ec3eb451b8806 0x149e0d587d68a4b) (w 0x2c229ec5550fad 0x19423a8271005e 0x102c28d89e70746 0x13428f858307fa)))))) (q (q (q (q (q (w 0x70405e86370b6e 0x15c18d84c3048e 0x1e7c1a8820d1026 0x27ec3c081551866) (w 0x24144df873104ca 0x1b4436a86f31006 0x103c06582350a7e 0x17f43fa846d0ffe)) (q (w 0x201c56987fd10b2 0x1d7c2628601100a 0x14f429388010902 0x8bc243402f8fae) (w 0x2f616885b90b6e 0xbe4078a0f005d 0x32c401853f0411 0x5562ee88070b8a))) (q (q (w 0x826405833d0fad 0x876192812b0439 0x266436d825305dd 0x202c104802e846b) (w 0x8262f5823a805f 0x8ee5ba8bab0735 0x94e09585ef08c1 0x1962124c3f90491)) (q (w 0x1412029c05300a2 0x622138c44509ca 0x1241cc41898bde 0x192440742ef91be) (w 0x5943eb80bf0747 0x596138880d07de 0xe8a1fcc49d0a35 0xfbc28d848514be)))) (q (q (q (w 0x11421d1c271101a 0x179c5ba84830966 0x192440784e50a36 0x9c61d18271101a) (w 0x1ffa1d1c8d31191 0x9c4400800107f2 0x192c3fb416582ca 0x59440584c5005e)) (q (w 0x640aa87fc84e3 0x9c4407849d0ffe 0x55628d81651016 0xe8e1f883ed0745) (w 0x2eac5ba852508a1 0x55440083a30dce 0x1394138880f0bba 0x59440583d107de))) (q (q (w 0x164c26d83f682ab 0x8262a2820882cb 0x556276815509d1 0x31e06383590855) (w 0x17bc13d81270561 0xd6620b869484e3 0x1902073c0e7157d 0xeca1a0c6070682)) (q (w 0xdea002c00501be 0x1af2012c02507b2 0x7b21d9c11d0226 0x13a0f6c2d10446) (w 0x3ec32c404f8a32 0x108c30840f781ee 0xf661688b088447 0x2cc1ec80b7152d))))) (q (q (q (q (w 0x2c240578a968167 0x2cc2ed82d705ba 0x2ce13984f70bda 0x13dc0f186810431) (w 0x9cc0e940b78166 0xa520e9c5ed016e 0xf660e28511045e 0x74c1ec82430431)) (q (w 0x17b405980b70a62 0x2522059c27309ee 0x221205bc1c70052 0xa41ec41d38c92) (w 0xf6613984f7038a 0x13dc2f681e50319 0x7ec359418d84e6 0x13dc05b80b3031a))) (q (q (w 0x27400540b784e6 0xb742ed841b0442 0x14b41cc8047056a 0xd5c340821904e6) (w 0x163c2f680b709ee 0x144c4e8835c808f 0x71c5f286b2813b 0x11c29a81e5013a)) (q (w 0x17b405b84f70166 0xd7c0e3809c808f 0x13dc298852f03ca 0x11c2f680b70166) (w 0x2740df8654808f 0x208a04ec4f70166 0x1a05bc5ed072a 0x6361ae83770b1e)))) (q (q (q (w 0x26940c686550a25 0x14bc0f183d90432 0x9cc2f6853517ca 0x11c05b809d0166) (w 0x2694197418d89ee 0x71c2898377000e 0x9cc2f683d906be 0x13dc05b809d0166)) (q (w 0x1514023818d0722 0x27620f8986808f 0x299a059c1990ef9 0x213455340b7823a) (w 0x223a0c6c2731372 0x24f20f1c881006e 0x2fc3ed41e584f2 0x1a1c1cd845c83f7))) (q (q (w 0x10d215ac7bb0bde 0x11c462340c7818e 0x1274252876685bb 0x63e253818e865f) (w 0x138a03ac21f00e9 0xbe4178421f8242 0x84e077821285e3 0x4a1abc4db0745)) (q (w 0x7b405e401384fa 0xaa608e82a8817b 0xeba1bbc5830719 0x1504453438d87ae) (w 0x17cc000439590ea 0xebe32487788747 0xf5e3bc86490ef5 0x79a1ecc0a907d1))))))))) (q (q (q (q (q (q (q (q (w 0x79e2d985310472 0x2e21b6c60d06d9 0x25944ca40b984f6 0x265c11c853087d3) (w 0xfea1f7c5e50b9e 0x193c3bc43f18806 0xfe631a880e87ef 0x1c2a20bc20d0d8d)) (q (w 0xd7e1af83610796 0x2cc21e5c57907b9 0xf762f78009024e 0x20f441883a31065) (w 0x179c2678b9e8847 0x6fc2a381e68857 0xa0c27b85eb038e 0x2e820e3c5451896))) (q (q (w 0x10408241e78a9e 0x11dc234870f0292 0xcc3cc41058236 0x220c1d188908237) (w 0x1176237846908a3 0x13b222bc4cb08ad 0xf44276446186ae 0x23dc603447589d2)) (q (w 0x103c1df4483881e 0x60415c880c877f 0x21d43bc853f113a 0x121415c80ca890b) (w 0x2fdc5078827114e 0x22bc44184410ef2 0x1fc41ff88910fe2 0x101c31c44418d72)))) (q (q (q (w 0x5642508488890b 0x2ab4131835082b3 0x121e15685e3116e 0x1b940c5867508a1) (w 0xe8c45b445188ba 0x2ae432d44898882 0xe3c0868a268967 0x39c2ec8a38821b)) (q (w 0xe3e50f89ac81cf 0x131608f81150dd1 0x106e20d849d11d9 0x22dc3f884510295) (w 0x1146074844108de 0x9cc07280d508f9 0x52c33a86e489c7 0x114444184891122))) (q (q (w 0x220c244889108d2 0x1b9453944e588a2 0x139407280d5098a 0x114444184891122) (w 0x1316139896a88a3 0x12da272c4510fe1 0xb6616c86e9007a 0x284052803b0491)) (q (w 0x14040ba81548077 0x296121895c8143 0x17c401789bb0fed 0x1f5c5fb84810ebe) (w 0x5d603c8260805f 0x17a426781350681 0x2034407844502ca 0xbc405864f0c9a))))) (q (q (q (q (w 0x90e0d387d6826b 0x203a124c0ff0899 0x2e2c40686490486 0x4d43fb802f1016) (w 0x28623780a0826b 0x2004267846902a9 0x202c05087ff0746 0x11a428240a1805e)) (q (w 0xfc0f54155888a 0xbc160880a8487 0xfe209ac1350fea 0x4d43af80a102aa) (w 0xd42017c02f1016 0x6ca050c34f051a 0x134c524413584ca 0x6ce64887e482ab))) (q (q (w 0x6ce0d9810f1065 0x62130c2d3005d 0xaec40d428d92ce 0x307c0d3802f05a7) (w 0x224432788330fca 0x132427441b38366 0xfe634e802e869f 0x1f92169cb8b05a5)) (q (w 0x2244169802f174a 0x224c32686491066 0xbf401741b38366 0xe3c06e82d885a7) (w 0x2f7c48b852b0606 0xe3e160877885b3 0x2c9a222c03308a2 0x10de34e84371252)))) (q (q (q (w 0x6fc22282d9104d 0x20c12542d98066 0x24b41328185143e 0x1b642c086330d12) (w 0x29440ce89f1147a 0x3d424d87530f6e 0x22ec05482ab090e 0x2ce453682f10236)) (q (w 0x1de422182730606 0x21d41c3839508a2 0x229c16c889d09e6 0xb0441340838066) (w 0x11443bc80830237 0x13941c740838066 0xbc41ec41858066 0x13943bc811b04e6))) (q (q (w 0x76c21b411b8066 0x20c0c2882703aa 0x1a02041c0330236 0x116a08dc4f70a8a) (w 0x172c0c6418588c6 0xb663e8802e8497 0x239a073c13f01cd 0x1a72178c2a50be2)) (q (w 0x60448c89a1048e 0xdc3f082650aaa 0x2b3443386b910d2 0x286152846d0142) (w 0x60644884891105 0x91e17e813506a5 0x64a050c0a1005d 0x2ae421741938bba)))))) (q (q (q (q (q (w 0x28415c876885fb 0xf0417e42f185e2 0x262c53281a7064e 0x21dc40b85dd0326) (w 0x64e050827d05e2 0x1f1a0d3c0c91439 0x1f84132855518da 0x21a420780a70ad2)) (q (w 0x219c30082a508ce 0x282c43a87891572 0x178c5c5898b14ca 0x64c31682f1102e) (w 0x1e0a050c0a104fa 0x132c0ac4193892e 0xa962678c8c82b3 0x2c9415584b309b9))) (q (q (w 0x15fa178c0a90bde 0xe8c44242fd87b6 0xd945d9438f9126 0x19241c743958ad2) (w 0x1e2a1ecc1810783 0xba1edc78d0746 0xf41554087810e 0x9a4051442f807e)) (q (w 0x60404187f084d3 0x13943bc40839122 0x11160198886886f 0x1102111c2230019) (w 0x1284003444d8c96 0x8bc2bf4451895a 0x27fc5af89f488b7 0xa46148802e8903)))) (q (q (q (w 0x2daa222c4451139 0xac50144878206 0x1ca015caff01de 0x20ba039c2230016) (w 0x2841e442238142 0x21a401b844c8793 0xffc4338bad08ce 0xcf40508877105e)) (q (w 0xdc1e4844087ff 0x11b4433846710d2 0xba1e4c33d10ee 0x120401742fb85f6) (w 0x13e5b6804e889b 0x10e2240ca4b0209 0x2bcc017449b8442 0x28c00d80688943))) (q (q (w 0x14e0298bb88037 0x2552034c0ed005d 0x2e5c31f40a3880e 0x295c0db40ed8b2a) (w 0x386070802e895b 0x8ee1dc84d90475 0x111a13bc277005d 0xc14017435786ae)) (q (w 0x6e60dc802e860b 0xba147c28f005d 0x70c01742938526 0xace159802e8387) (w 0xba176c2ed005d 0x3a401742f985f2 0xa5614a802e81d3 0xba14bc297005d))))) (q (q (q (q (w 0x3ac01743b9917e 0x3ce13e80f281d7 0xba06cc0d9005d 0x37401740d581aa) (w 0x396072802e81bb 0xba077c0ef005d 0x9cc01741bd837a 0xc4613e831084e7)) (q (w 0xba13ac275005d 0xbd401742f385e6 0x6fe0df802e85eb 0xba0e2c1c5005d) (w 0xc1c01743098612 0x12ce4d6802e860f 0xba265c9b3005d 0x1ad401744dd930a))) (q (q (w 0x14464bd802e8a0b 0xba28dcacd005d 0x29bc017451f9552 0x149e564802e8a4b) (w 0xba296ca7d005d 0x277c01745319372 0x14f64bc802e8a6b 0xba2a3ca9f005d)) (q (w 0x252401745498d9e 0x153e53f802e8a9b 0x2ae22abca81005d 0x494017455984fa) (w 0x156e4d5802e824b 0xba2aec743005d 0x974017455f8faa 0x158e5b4802e84bb)))) (q (q (q (w 0xba2b6c9eb005d 0x2d54017457796ba 0x15fe498802e8afb 0xba0e5c1cb005d) (w 0x304c017435b86b6 0x16163fc802e8b07 0xba295c52b005d 0x78401745898cea)) (q (w 0x62e0c5802e83c3 0xba181c303005d 0x1b4c017435586aa 0x16763a7802e8b17) (w 0xba2b0c561005d 0x9ac017459f90e2 0x168654b802e84d7 0xba1c1c383005d))) (q (q (w 0x9f405542818502 0x9f62b2802e8157 0xba260c4c1005d 0xf1c017415782ae) (w 0x1596493802e878f 0xba249c493005d 0x29ec01745a7983e 0x8a6114802e8b53)) (q (w 0xba2d5cc4d005d 0x1bb401740138026 0x16ce399802e8b5b 0xba078c0f1005d) (w 0x60c01743ab8756 0x1fe03f802e8307 0xba109c213005d 0x13fc01742d585aa))))))) (q (q (q (q (q (q (w 0x13ee27d802e89ff 0xba23fc47f005d 0x114017448f891e 0x11e623c802e808b) (w 0xba0c6c18d005d 0x73401745bb8d02 0x11e023802e839b 0xba20dc41b005d)) (q (w 0x131401741c7838e 0x1396272802e898b 0xba271c4e3005d 0x91c0174437886e) (w 0x137e26f802e848f 0xba041c083005d 0x39c017424b8496 0x4d609a802e81cf))) (q (q (w 0xba08dc11b005d 0x6cc447402b8056 0x25e04b8880805f 0x22e211dc4690475) (w 0x145a018c88f0062 0xf3e2b885b9079e 0x122c1ce89410825 0x170631386290ad2)) (q (w 0x174630782750bb5 0x60a1ffc3ff0031 0xbcc14a45df8452 0x534329429584ea) (w 0x106424d42f38d1a 0x11bc21d449b88c6 0x2c5c4b885bc8877 0xd7e1af87148b7b)))) (q (q (q (w 0x209a214c4290dd1 0x192437542eb85d6 0x183426c863c8be7 0xdc24444d98bce) (w 0x129424e82ce8beb 0x624090824a8bef 0x17362e682928bf7 0x1e5a230c4cf08c1)) (q (w 0xdc43f743db87b6 0x3342218a1d01ea 0x2b0c45285f5092e 0x103c50286c31196) (w 0xdc62fa898b0f2e 0x22e419384a316ad 0x21c1b884b90986 0x3021b8c3a3104a))) (q (q (w 0x1d9c033840900fa 0x5241f98099056a 0x83421084690126 0x217413d883b041e) (w 0x19e0bd81210bde 0x5a4079879d0fdd 0x1fba004c009084e 0x19c0048797006a)) (q (w 0x484234870e8013 0x102c00d40098012 0x2094004888e8037 0x1154223400986e2) (w 0x159c2774035899e 0x17342fc40679496 0x24e0d9830080fb 0x142204cc8c50c85))))) (q (q (q (q (w 0x121c40d40c19162 0x71428b417b84a2 0x37414942b58ae6 0xfce362863e86e3) (w 0x223a12bc2570a79 0x3ac0bc44098066 0x11a40c4417980ee 0x111e32585f48313)) (q (w 0x17444d284ab00e5 0x163446a834109f2 0x112c2af825d0706 0x1ce26785e71652) (w 0x6ca225c4ab127d 0xde01b8301006e 0x6222ac3330699 0x24ec447424d849a))) (q (q (w 0x1ae444d448790e6 0x1d9c5078c728a13 0xc0415c876c8abf 0x131c3b345d18066) (w 0x17f615c87768bf3 0x174435c85d1019e 0x3a419d45d18576 0x174406780370b52)) (q (w 0x91e2e88246806f 0x20ca19dc1bd052d 0x16a63b68247057a 0x174601980930066) (w 0x2172301c3010ed9 0xa7c28285650942 0x156a14fc5a504e6 0xa7e14f809b01d6)))) (q (q (q (w 0x6e438a858b13c5 0x124c25984a109f2 0x9cc3dd86870a7a 0xb141fb85ef0a92) (w 0x16963b183470032 0xfda302c64f0be9 0x16943b6860b8066 0x182c3b145a58ec6)) (q (w 0x49c25087148c17 0x64305810f0f76 0x1d8c1a382c504e6 0x7542bd460b8b4a) (w 0x21143bc853d0ab6 0x43c3dd81270e2a 0xb1413980190c0a 0x182c2d28763068e))) (q (q (w 0x9c43dd87148af7 0x14f401981d5021e 0xd1c162830304e6 0x17a411482ac821f) (w 0x43c1fb434784e6 0x1dac3b180190c16 0x60c00c410f8af6 0xfde326877a8307)) (q (w 0x6ec00c457b8ec6 0x16965d780188377 0xc9c3bd8b8b075d 0x181642f8777075f) (w 0x182e27b8b1d0031 0x62308c6490eed 0x2e443bb45518aa2 0xe1c21643af875e)))))) (q (q (q (q (q (w 0x1dc40d5876d0986 0xdac0558019141e 0x3c2055c757092e 0x262c05583f9175e) (w 0x1dac50785e30142 0x18141d786110ede 0x1dec3ac8b8b0ef2 0x2ae1938323064a)) (q (w 0x2112078c4c10031 0x124c00c40ab8156 0xc8e0ee80188357 0x2fe26780bf0031) (w 0x206a1cec53f0739 0x7ea1d7c8190746 0x11a43e2442d899e 0x17c418085a88927))) (q (q (w 0x13065fb80188603 0x206a180c3011036 0x622d4c2471716 0x18462db86058a96) (w 0x620dec1bd0031 0xcec00c4617840e 0x39424980188677 0x192427244938126)) (q (w 0x1ae442e80cf0c33 0x12ba313c4690b12 0x1baa257c4690b12 0x11a42c484af0c4e) (w 0x189e0dc8018895f 0x124e0498493095d 0x52402ec05d0031 0x6fe0df8018895f)))) (q (q (q (w 0x62314c5d70521 0x11a4257462b9232 0x124e0498493023e 0x18be06a82770525) (w 0x2172318c1e10ea1 0xb8208fc115023e 0x7fc00c42e184ea 0x7660ec801883ff)) (q (w 0x62319c5d30521 0x138400c433d867a 0x18d622183c089c3 0x110c31a80311101) (w 0x126413a82908c6b 0xe8c0184499852e 0x74c44040318886 0xbe4212803083a7))) (q (q (w 0x1f2212c49305da 0xb64f08471005a 0x2ac4098818b03a5 0x1f617c844303ee) (w 0x18d20e9c81307f1 0x124c22181310316 0xd4418f82d309ca 0x51403e81d303fa)) (q (w 0xbe4249843d0296 0xb421282d309ca 0x18d203ec4990032 0x1f423789171562) (w 0x139417682f90926 0x64016849905a6 0x62016c0190b4e 0xa0400c407d8196))))) (q (q (q (q (w 0xb6043802c8263 0x21c40c80370c31 0xb407484930746 0xdc130838e806f) (w 0x124c01680e90886 0x24741908884806f 0x14ec03e418b81d2 0x22e4459849313c2)) (q (w 0xb401b818b04c2 0x62e607801880fb 0xc20e9cbad0031 0x62c48e82d5010e) (w 0x18b401b802d0926 0x155400c402d80fa 0x1f66288018806f 0x1e820fbc4a30ec9))) (q (q (w 0x14744f741fd846a 0x211c38087310a42 0xa0636886d50de6 0x10ea0a3c14706f9) (w 0x99422c40e381c6 0x80c00c42ed8032 0x5b42e78a5e8407 0x97c119416d89b6)) (q (w 0x97e23483568467 0x9cc15681d50a09 0xc0e1818018863f 0x2b8c29d82250149) (w 0x9cc1d187771296 0x29619c87730bd2 0x9cc250841712b9 0x12c43278776844b)))) (q (q (q (w 0x4ac3b680a50ed6 0xce415983b5086e 0x142c51140a58bd2 0x1e6107830500f2) (w 0x86438a80b505c1 0x75403c83b90c66 0x8a41a382b3063e 0x83e3ab85e904fa)) (q (w 0x1b1412c81b9096d 0x83c0ed805b055a 0x6540cd87350032 0x17a413980a50eb2) (w 0x2960908a7280b7 0x1e2c3c980cb0f1a 0x32c05287aa841f 0x83c0ca87b10f52))) (q (q (w 0x81c2c285ad0a76 0x9cc10682590372 0x10c0f840a580c6 0x10e03183b704ce) (w 0x10c065c0e50ab5 0x1b142a382ad0226 0x149c2f48273014a 0x1e92021c05b08fe)) (q (w 0x632052c71b0336 0x29408980d50bd2 0x11fc29383430196 0x6840ca8738814b) (w 0x16c02180a48197 0x1ea41d187b48087 0x10c00c405b8f56 0x296318885c8087)))))))) (q (q (q (q (q (q (q (w 0x3c3c380ad0765 0x1d1a056c113023a 0x52c05681e101ce 0x784377418d922a) (w 0x2940c683a30e92 0x44c08e8121124a 0x1df419c82b2831b 0x10c0cf81990bd2)) (q (w 0x70c06c87a483e3 0xac42a3822903b6 0x7c400c82b31206 0x10c0cc85e904e6) (w 0x55c0dc84b283e3 0x9cc18f82ad03aa 0x55e00c83390bd2 0xf2421884010f59))) (q (q (w 0x1ec449284b1034a 0x7541a341a58f56 0xe8c3d480690ac6 0x1eac00c81a50f6a) (w 0x27b20d2c7af04e6 0x29ac22841b9899e 0x3ac03c86c50372 0x694093812d0f4a)) (q (w 0x6640f881570696 0xf0c11241578086 0xd0c3c583db1296 0xc0c3c687930bd2) (w 0x4ac0948123001e 0x55c3be8339076a 0x10c0cc819f03e2 0x10c19c81828087)))) (q (q (q (w 0x20420383ca82af 0x11f42c1855a8103 0x17a413986a70a96 0x60e021801903ba) (w 0x1b1428288c3052d 0xf8c3ac41a5866e 0x134c0068bd306d2 0x14142cd86430992)) (q (w 0x2d42ef81a50aee 0x9cc0c180af0226 0x55c02180470686 0x67c0ca8758816b) (w 0x60c05987568307 0xf6c237818c8167 0x10c50781950336 0x6360ab80b50166))) (q (q (w 0x1ce43d4846f03c1 0x1eac3d281a10746 0x63405985ab0f6a 0x2d405980b70226) (w 0x283c31682730532 0x191a05ac1570086 0x11440b385990c1e 0x2de03b817902e6)) (q (w 0x2de05b8b590a09 0x1b8413e87350156 0x6640cd87770e2a 0x10c50785e90c5a) (w 0x60c0968127099e 0x55c05a81210166 0x1e436280b68157 0x1d643d2834b01d6))))) (q (q (q (q (w 0x49c09680b30156 0x55c05a8121099e 0x10c07880430bd2 0x3c0ca87a48087) (w 0x1eaa03cc0e501aa 0x16a055c7a90746 0x11c423483db032a 0x17c39c405b88de)) (q (w 0x2ce3be87a50342 0x66c007805f0e6d 0x52c08980b3032a 0xf6a007c145087a) (w 0x131402c85e30196 0xf1451a81490562 0x16c00780e900f2 0xe8c3a3400f84e6))) (q (q (w 0x68402dc7490ea2 0x178c1e380e907b6 0x10bc01f83350562 0x41408c827300b2) (w 0x16600780910686 0x16c045804b0031 0xb7407483db0342 0x4141cb80590286)) (q (w 0x464139809114ce 0xe8c26f404b801e 0x3541ad846910ba 0x50c0a482dd01ca) (w 0xe8c3b340598232 0xd7c1de850709be 0x5041ad83b1076e 0x4cc14c80e501aa)))) (q (q (q (w 0x16c5c6801880f3 0x11c423483db0342 0x16403c806b08de 0x3e00781190096) (w 0x8541d1879d0d79 0x11bc27f801905b6 0x92c142806b08d2 0x3c08c80e10686)) (q (w 0x10bc298892e8097 0x1734159405984e6 0x21740e1801f125e 0x92c142804b00b2) (w 0xd0c08c8b8709fe 0x4a025c00f01c2 0x1ed43d487ab1576 0x18c02d819b0f62))) (q (q (w 0x11bc5c3804b0a56 0x3c070814508d2 0x66c05240138032 0xe8c05640598f6a) (w 0x66c0554063843e 0x18c02f80e700b6 0x44c09f850700b2 0x5a40098121023a)) (q (w 0x2b52009c04b001e 0x140c007859d0086 0x1394009814b08e2 0x10c007859d01c2) (w 0x4e2f1826a801f 0xfda025c7bb0031 0x1660cc800f0086 0x1ee2025c2730095)))))) (q (q (q (q (q (w 0x16602c80430c9a 0xcd459181290361 0x158c06d843f0b9a 0x172c13984a900d2) (w 0x18e326838e80bf 0x17bc021805900be 0x14940c3817280bf 0xfc13f406b80ee)) (q (w 0x18e021806280f3 0xa4419a831f0031 0x9cc03180690ac6 0x62031c05f00b2) (w 0x70c23e825315ae 0x134409282b3125e 0x16402f80630256 0x8e400d405984e6))) (q (q (w 0x6e046812903aa 0x153403b855d013d 0x26c202829f01d6 0xb342e385e302b2) (w 0xcd4046801b055a 0x3ac035401b84e6 0xfac309895c80bf 0x283c2f18bf70bb6)) (q (w 0xd841d883b706c6 0x141402f809b077a 0x4a409582730ac6 0x1dda00dc01b0246) (w 0x6c26087b50332 0x6e00780590086 0x9f438a855b0031 0x66c3ac81290246)))) (q (q (q (w 0x6c0b4800f0e6a 0x282c391843080bf 0x14443a581af0e8a 0x1c6c3a680eb0a9a) (w 0x48c50785e30e92 0xd2c3a8812b0252 0x3d400d805f0346 0x6200dc05904e6)) (q (w 0x36438d805f83b6 0x178c00982b101d6 0x10c13981a30ea2 0x9f2031c01b00b2) (w 0x178c00982b100be 0x9cc03180138eee 0x1640b4800f0086 0x9cc00940638036))) (q (q (w 0x1640b4800f0086 0x8c03c40138036 0x2fdc47981e90ada 0x152428284b30816) (w 0x9cc50785e30562 0x18c00d80430686 0xc5c03d827e8047 0x5d44978319085e)) (q (w 0x1d9a034c40b0116 0x7a40ac825500f6 0x23c14f85c70b96 0x102c15985a10556) (w 0x159442e406b80d2 0xcd449785050386 0x8c3da806900d6 0x6c03180130332))))) (q (q (q (q (w 0x67c3bb401380b2 0x19343cd401b8f2e 0x15ec0098043033e 0x8e00780430686) (w 0x6a021c6270965 0x3c00980230982 0x12fc0588136801f 0x3fc5618afb0976)) (q (w 0x28dc465810101f2 0x1e0c4fd84970d86 0x122420783871042 0x9bc02940138192) (w 0x160414482650b6e 0x215c4f7861f091a 0xf9c61781af0986 0x199c4df87010e62))) (q (q (w 0xd944d485530b8a 0x6436c86d50de6 0x3fc6038a370906 0x2084042801303fa) (w 0x283c40f83870626 0x4e0648489081e 0x160439f840b0b6d 0x1cc409c8637032e)) (q (w 0x1b64379839f0cfa 0x5ec26189f10906 0x2c743008ab10f42 0x17141328c2f0b92) (w 0x14ec29f881d0032 0x206424480c90026 0x207c3b0881b05ca 0x11c4233881708da)))) (q (q (q (w 0x4ba009c313141e 0x4c41283af08de 0xd3c22b83328027 0x1c2a00dc49d08de) (w 0x1ba2011cb8b048e 0x10a437740538066 0xa1c36e405380a6 0x8c16286dc80b3)) (q (w 0x1ae43b340238dd2 0xef402983eb0046 0x8e1db83b10dd2 0x1ba41de86b907d5) (w 0x18e02983b70762 0x17d2034c0330601 0x102c134406b93f6 0xd6234803480ef))) (q (q (w 0x8ea03cc42107b9 0x17a41f9407b8bce 0x23601685fa8117 0x432047c6830be9) (w 0x188c12b409183a2 0x14fc207816a8137 0x6204fc36b0bea 0x98c00c40a584b6)) (q (w 0x2b613280188157 0x62058c2670031 0x7e400c40b3849e 0x1860308018816b) (w 0x6205bc1f50031 0x75c00c40cb83aa 0x36e0e0801881ab 0x62073c1ef0031))))))) (q (q (q (q (q (w 0x81400c40f18402 0x3e629f85c08033 0x8c123807300b1 0xec41db83bd07d6) (w 0x18c42e80530dd2 0x1c2c23c828680a7 0x8c1b0836300a6 0x166031885d0dd2)) (q (w 0x1c2c02c80870db9 0x143a011c02300a6 0xd8c011856f0aa2 0x144a011c6e906ba) (w 0x17c36e4053837e 0x193c01140599022 0x2a944a88c0a80c7 0xb44188407389e6))) (q (q (w 0x8c056823c8203 0x1c2c19385f2821b 0x1b741a880230576 0x8f2031c10d00c6) (w 0x4360118063005a 0x2172029c55100a5 0x1c2a086c10d0316 0xc9414641258572)) (q (w 0x1c5456981248257 0x18c42e8037021a 0x496081809e80c7 0x14c56986b70e16) (w 0xd8c1ae86bb006e 0x1c4c031810d0e2a 0x8ac0784053941e 0x16040e785b11342)))) (q (q (q (w 0x4de23681d2821b 0x14e42e80530d7a 0x217402986b90ddd 0x1b7413086ea80a7) (w 0x18c011864f0c92 0x17bc627402380a6 0x1e5c0a98a42827f 0x283c0c587708283)) (q (w 0x566052861682af 0x59e05280b30431 0x17405b8bbd0045 0xdac2de40b780c2) (w 0xe1c1244169892e 0x17e20b5c873111e 0x160404c4173899a 0x9244f988b90972))) (q (q (w 0x232c1c380ff13e2 0x5d620382ec8133 0x52a0bcc2410a71 0x35c0a2418380c2) (w 0x6360308c0c830f 0x314c0a4811d0045 0x61e0898186823b 0x4740cbc05d0045)) (q (w 0xcc3bc4199831a 0x68602e884e833f 0x4b602f812d0555 0x8a06bc0d70045) (w 0x59a088c1170222 0x45e09f801904f2 0xcea08ecc570239 0x1254101413f81ca))))) (q (q (q (w 0x65404741a38c2e 0xac40f28018811f 0x32c10c41958556 0x213436282790556) (w 0x9ec02f8052834b 0x1442029c9031202 0x181400c41b1837e 0xf40ff41b98646)) (q (w 0x65410141c18562 0x70e0d7828e832b 0x2a20eac3ed074d 0xf4407641d78c4e) (w 0x15d44d786250a7a 0xc9c09640ed8c0e 0x8643138616825b 0x3c201fc0d5007e))) (q (q (w 0x76423d41db8c4e 0x3401141dd8c0a 0x127c0f0c0070016 0x5941a081e58956) (w 0xcc0d984cf0bce 0x2e8c3e787ca83d3 0xb5c2e781670a1e 0x15442b7891f151e)) (w 0x3df 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(2,923324795566891141),(3,119860593524869),(4,5030515472806618623608389731000351),(5,119860593524871),(6,119860593524883),(7,100609676443681),(9,65592121789856924073115701),(12,127555161342088),(13,8080633276020989206681),(17,9798992004),(18,14228693133),(19,139649050722388),(20,8560320698774942154901),(21,990910679572586548),(22,12953264180),(23,16644751446),(24,9372062982218202144853),(25,2072663),(26,140202162626713),(27,2040041),(28,124824173590529663033212935),(29,8818480512723286368396),(31,8560127016500154392628),(33,103366375350324),(34,1148524020133584948),(35,127008962437172),(36,140203236565127),(37,118209782014004),(39,32705068839447375470939411342793713010855155146818),(41,9408663723744921944184),(43,12953444519),(44,7084301905715446415414),(45,1117010369560313872),(46,10268778631),(47,12282290311),(48,10268778629),(49,80273342496821),(51,9335169512766306910328),(52,16980582614),(53,1531271707766267929),(57,257522661737848336671320621092),(58,1207024624592855044),(59,106112604029064),(60,8486502191234995904659),(61,1148544363515273369),(62,17114341533),(63,139102986289204),(64,990904631118110877),(65,9298122889581065871412),(66,1491011),(67,12953509940),(69,1148555359906357420),(70,67103352950426297189957684),(71,255041945365640245854876196893),(72,31435871780660140451487751),(73,14362550358),(75,116556286443604),(76,562187680136190615183453407257336675033113),(77,76473118375285377283366964),(78,9335160511064878801074),(79,3800484190580992712726),(80,16711688264),(81,139103120851149),(82,1450157),(83,37783433354946641343717405),(84,106115691372716),(85,12953460881),(86,1581233),(88,1450129),(89,1450159),(90,15637815461),(91,9076847523593859547273),(92,8080498149338322731155),(94,127557309030589),(95,17114652887),(96,139654889734265),(99,6896281736338326593711902633959430),(101,12282355879),(103,139102650900633),(104,15717068780756244143063044),(106,11745419399),(107,959350843269759108),(108,86321663205428),(109,15369281669),(110,117107988783156),(112,86321931657268),(113,14295474329),(114,84122639835188),(115,11208532105),(116,117108257234996),(117,86321663090740),(118,1148557009710850100),(119,117107988668468),(120,127555161342116),(121,7822122130718134927413),(123,14647012049144898576388),(124,5132068656566829313473156024082457),(128,9298019304593834606645),(130,118211325714585),(132,99135754586070623149301765),(134,9298203973619301605415),(135,105563317805080),(136,87421443301508),(139,8560257624737571872904),(141,127008962355252),(142,972894629782560904),(143,9150553418602596302968),(146,31133566489239492302921753),(149,12953510047),(150,1148536115432972423),(151,100065759666229),(152,1107991623890296884),(154,139101174374452),(155,2040021),(157,139102919524567),(158,1116992771199508505),(159,103364361756724),(160,386601978054487695099226113023435073650719),(163,564565947804517901515216896153),(169,9150287705672744869909),(170,17114529999),(171,16710942744),(172,127554959999112),(173,13208620918393862373446),(174,1116976278525190197),(175,68623504908040331697814292930874253321),(176,548888),(177,74357719601440902302318798),(178,140204712845519),(179,1523889),(180,20771378191899166632367094494142898196),(181,846825948167763167173962620953),(182,1148545463832207567),(185,1117015317564457080),(186,15369609409),(187,1117014217448464504),(188,74357719596934552016511119),(189,963870386418819095),(192,138552828133500),(193,118757524668549),(194,14698602709),(195,972894629782560915),(196,999917328870596761),(197,2039961),(198,14295441541),(199,139103053660244),(201,6715317473097865142326),(202,9076843019995104592008),(203,84122438541444),(204,972894629782560914),(207,83571205922840),(208,118761685459079),(209,8560325178182092259462),(210,140200014872726),(211,28413151353713248545480726),(212,136904767750198),(213,125906699345972),(214,8377244288122392044371283758735433),(216,125906363514932),(217,14362288214),(218,1116992771199606809),(219,881501563393400308432514744324),(220,127005875372168),(221,15369347237),(222,11074052148),(223,15369281588),(224,74355690216368173776928903),(225,103366038814757),(226,125905692565556),(227,589330793846625478553500041268),(228,9150296695277598728215),(229,1031422181739896884),(230,1031441424602669108),(233,2040024),(234,129756265242800),(235,869299743725232180),(236,15503581351),(237,1044931882184392756),(238,135255434215599),(239,1148554259388268664),(240,14631420108),(241,1139547059529613432),(242,16980353230),(243,16711983319),(244,17114833017),(246,12819341489),(247,139103590645972),(249,8781695141205171814550),(251,1148554809076883646),(253,1148544913472225344),(255,96768164659336),(257,127554490237064),(260,127008962699471),(261,1783483730447679532),(264,8781695134059420057773),(265,1044961021926613044),(267,116561924366473),(268,12483674284),(270,74357129233564151250870431),(272,1031444175731146949),(273,16710697024),(280,981897982156128310),(281,8707732500884695056524),(282,12953313437),(283,74357645706351824906617007),(289,1035927981531652233),(291,16980123703),(292,12617996332615759814681),(294,12953460911),(296,819741999438700567),(302,1148557007630098484),(303,140202162643097),(304,17114341428),(312,118209782268051),(313,12282388532),(314,12550823988),(315,12013690932),(320,466888511384669673117611231649598252949543),(321,129757876101284),(325,12618144951404469870623),(326,1581246),(327,103366039732276),(329,97867541938228),(330,842263300809064500),(331,103365100077108),(337,9335079440773625299148),(338,140202162446508),(340,972895729294188679),(343,4989943235028163120981304092057673),(346,1044961020786090036),(359,981897982156210240),(361,139101174472756),(362,12953313332),(364,9408969986661927780404),(367,1148553159809392795),(373,1144052856032010294),(375,1148544913942167758),(376,76170259604968678054133910),(377,88556251396616849887117316),(378,139100906020916),(379,1116971880478351369),(380,106115557072948),(381,106115556941876),(382,1135037413527888044),(383,140200685994141),(384,139104932773974),(387,139100905906228),(388,139100905775156),(389,77078319204407881947021516),(390,586846752337617685906125824068),(392,9298010295745312423989),(401,15503646887),(404,13208364209916567396422),(407,1117014217918627960),(409,1144019320927789214),(414,2089209),(415,1148538865755807952),(418,9150454360303662465054),(420,105565331071001),(426,1031424930250530868),(428,2150158273491347520844867620093956),(435,1143997876692525121),(438,17114652891),(439,14765711567),(440,959364588171845684),(441,126035128804232467466305562),(442,711652309847171095),(443,38387232159456451411697686),(444,139103590703292),(445,116561924366468),(447,125358554259588),(448,8191327264456335212694),(449,77078356052838589326934068),(452,8744747601617900642452),(454,76775349870719781284741294),(457,8191327264457945718919),(458,1044961014946766885),(460,117661570228358),(461,126457663250566),(462,13134568225872584286281),(464,886464203882927368394676707396),(465,8120885333),(469,139098758209588),(470,16980582613),(471,963886880704634934),(477,13208364209366677250121),(479,12544240881519320178708),(480,1144031967324381305),(486,126035128835749417312296977),(487,1044961021390094500),(489,1116992771199606837),(490,71335183677954199131553924),(491,1144052854018744344),(492,1144052858180239481),(493,1117010369560412188),(496,77077507502623843809411206),(498,1616859343012642866),(500,9298230997419579539653),(503,77078282337941882249027756),(504,1071978770998018190),(506,71939609662750368669941926),(508,106115557081140),(511,2039880),(516,139104865665144),(520,1121523860765065240),(521,102762421323924269040902169),(525,120410818682932),(526,609136625549164755797656281223),(529,1117010369560707136),(533,1148536666665402503),(534,1148544913002463296),(535,104465886683271),(536,136903426236500),(537,106115624190109),(539,138546787024920),(544,16913473660),(546,125358687879268),(547,69824827531329),(548,16783410208714565355257269412828520470),(549,16980222140),(550,140200685740084),(554,76773910835518201797124254),(555,120411020501151),(557,1135037413527748797),(558,1135026413377650809),(559,9150301217023463555192),(560,140202229817551),(565,16711868569),(569,864774699459543093),(570,14899937485),(571,118210788843673),(576,118761685508249),(578,1135026966892232828),(579,103372308125947652242915350),(583,869295345074602036),(589,8449599697538193727694),(592,103366039478324),(598,3969676942344038108339192898737519368664940548),(599,118757524684935),(600,17114800341),(601,103366375276596),(602,139101979771037),(608,2039991),(610,968374536339898420),(613,7084401000295847854108),(620,140203706245335),(622,1139511321575858228),(624,136905708314840),(625,9076694401206528942132),(626,138548733771828),(634,9408970011955795984558),(636,15436906723),(637,959370086669557812),(640,14497259725),(641,1144050653183541313),(642,103915527053364),(644,125358754955364),(646,127555160875089),(648,100616321007668),(650,140200014766233),(653,12953428020),(655,1148524020133707828),(657,108202919607636519910301769),(658,103363288014900),(660,105565330513945),(662,7969952822025031721012),(664,97868145918004),(665,1071984270166769830),(666,76169411045731338307141684),(667,17114800357),(670,139100905914420),(676,1107986125392363572),(679,124807187562548),(680,1908965),(683,124805576818740),(684,1135011021691519029),(687,981897982155620454),(688,139101174366260),(689,959364588843016244),(691,1139547059999326328),(702,1148536114761687092),(703,1139548159443738676),(706,959364588171894836),(708,972895727280873524),(709,9335183005420361007156),(719,1148518521434718260),(722,2040054),(724,139102583791702),(726,783716505653289012),(729,9113736533434378256436),(733,1044961022799355956),(742,135800693096500),(744,16980295735),(762,8322211925),(763,995412629463236672),(766,1116976278525108277),(769,117655797940248),(770,1908967),(773,15504023725),(776,130857387557040),(779,127555161325704),(787,11611185204),(788,124807187431476),(789,1581244),(791,90170222338100),(796,1135026966690889852),(801,140203706269886),(809,1751936540138848260),(811,14352044320389790793794),(816,9924825742699498405954),(817,14499618272979467206722),(818,15385147564608570695757),(819,3547445),(820,31133566511758590756855830),(821,1860053722890649650),(824,1139529467276329108),(825,1878068121400131634),(830,3547417),(831,9150337241971252297848),(834,3547421),(839,3252517),(842,14610298737421724516418),(844,3416373),(845,819738703185756213),(847,215426352397781691466688806934),(860,2040023),(866,140200551833772),(889,3514711),(890,3449189),(891,3481957),(896,3481959),(903,118757524684933),(912,3416445),(917,3383679),(919,314473646274691918429740843030),(947,1117012568181407864),(970,106114684592287),(993,9150409303414520447096),(1001,1148556459015700687),(1006,16711983320),(1034,130857454837965),(1066,1116998269227999352),(1070,1116972980930379896),(1071,16711852215),(1112,138551351042169),(1122,140200686117036),(1123,3416421),(1125,3383639),(1127,140202632265903),(1128,1071984270166614182),(1129,140203706269907),(1133,9335115471769868869780),(1135,140203236565190),(1145,16712122597),(1149,1148544913472061599),(1150,2941269),(1154,3416405),(1165,13208620914545437368393),(1177,140200685994143),(1191,3383655),(1199,140202229760159),(1200,9371806280889343991966),(1209,972863841443577989),(1214,12581147876616525348872),(1221,12953510045),(1222,1026926273861558336),(1225,130857454665901),(1227,140204578291884),(1229,12544240884268099321929),(1232,9298230997419579277484),(1234,9076816018191838306482),(1247,3481929),(1250,2793753),(1251,227806659927586938473215590408),(1253,1040437078246555702),(1257,9224480046622218576019),(1259,9408947493956987871391),(1260,954848893111279751),(1268,130857454641328),(1272,103367843513964111937658905),(1282,12544348966810663952413),(1284,227806659411078104409348145160),(1287,2040039),(1290,9076770979995400183955),(1291,9150553435095270719608),(1296,1148555360443285663),(1298,102767107247278954608328724),(1306,118758464233607),(1307,31133234447846165530722324),(1310,272378244514564324466885181462),(1311,972895729294188692),(1316,14899937487),(1317,14497276111),(1318,122060489293981),(1327,140204511650014),(1332,120960776331471),(1333,17114456254),(1334,1148524020133937318),(1345,31133566480230643780583444),(1351,139105000005852),(1362,13208332683068834390054),(1368,106114684649631),(1377,12618036868861838114889),(1384,1135032458745126981),(1385,16712007863),(1389,140202498261199),(1391,1135032458745421929),(1398,106115490046097),(1409,1144034165945630846),(1413,140204511649982),(1417,140204712845502),(1418,1148545463832150192),(1419,13134568226422474448964),(1420,140203236565158),(1433,1139532214645030940),(1438,8412688192243149996164),(1442,71939646596776409890603142),(1445,68916815471344631917691028),(1446,77078097870501145153880262),(1451,1148555358832697527),(1457,9224480048822248685746),(1462,107599010100150317097787465),(1463,130307430326404),(1468,14765719757),(1471,14899937425),(1477,16980123831),(1480,16711983287),(1482,15680200877151237996552),(1488,16712007895),(1489,1139538264443338916),(1491,1148538865957093530),(1499,609136020754362200886062203014),(1517,1040435979809603750),(1528,999917328065290393),(1529,31133566520765789206003734),(1538,1148536115768516761),(1539,12618036865013211799574),(1541,107598235323386772274618404),(1548,1148536116573946006),(1550,139102651064516),(1555,9150292209824074612856),(1561,106114684666013),(1582,116561924366485),(1589,13134550211474074664996),(1595,140204511256735),(1599,126457663250599),(1606,140202632208556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11a409d8b791605 0x29a432680330366 0x6cc164877b08d2 0x2320f8c64d0066) (w 0x17bc5f8808d89c6 0x11a415f82c51052 0x6cc0f284cd0c9a 0x7c432683670066)) (q (w 0x16c418685b683e3 0x774059853309e2 0x7d630281d90b22 0x11dc1fa82410129) (w 0xfc42348b7f0726 0x7c204ac4cd0722 0x2e2c40c41e983d2 0xb3a0f8c831048e))) (q (q (w 0x292c27781f9880e 0x11a4067813b03fb 0x8060f480330366 0xb3c2ba80b3046d) (w 0xd242f78273013a 0x1fc0f480330366 0x1aac463839c840b 0x15431283a90ad2)) (q (w 0x102c16787410c12 0x7c410283fd080e 0x16d2102c54103d2 0x9141fd420782ce) (w 0x9cc2a482ad08a6 0x165c1a480cb0bde 0x814266840314d2 0x7bc27c8835131a)))) (q (q (q (w 0x20dc3b182c700fe 0x7c401981b3105e 0x8c20f7c20103d2 0xb4c304844b06de) (w 0x91c5c5869b0afe 0xcc0d9820103de 0x7942348a4a83df 0x81a100c0330366)) (q (w 0x188c17a853d0b2e 0x80610081ee840b 0x6fc04d83791745 0x70c635409b8aa2) (w 0x3e436485d30dee 0x20d44c682050826 0x8043b182c70136 0x20bc41b8b330a82))) (q (q (w 0x100c24581e903e2 0x158207cc1ef03ca 0x2e2c3b080ad058e 0x6cc07c8247019e) (w 0x7a40fe40f98066 0xcc0d984690276 0x71a0e1c1e908e6 0x7d20e3c56f008e)) (q (w 0x71c41a898d0a86 0x20bc0e1807f0b22 0x3e42f581e903e2 0xfea0e1c0330366) (w 0x1334201839102f2 0x18242c8844b0462 0x15fc03f82d30b9e 0x91c0678b8b0d36))))) (q (q (q (q (w 0x6cc07c85eb0386 0x2e2c34d407f8066 0x2540f48473048e 0x3e403f81e50b1e) (w 0x14ca0bcc0330366 0x1d8c16086051396 0x70c09a86108387 0x163c1c8809502f2)) (q (w 0x3e403f81e50806 0x1fe0f480330366 0x29a411085010545 0x4ec60e84a70832) (w 0xcc0d9807f08c6 0xcfc56d848480ff 0x16e204ac46900f6 0x3e62a88573014a))) (q (q (w 0x1fc06084cf09d5 0x5e61648778826b 0x1fc060864f012a 0xcfc56d81f8812b) (w 0x32320e1c46900f6 0x3041a481c781f2 0x132c25941e980fe 0x198403a41ef841a)) (q (w 0x5bc0b88151002a 0x175c62e829280eb 0x7160e285bb056a 0x186c1c58385018d) (w 0x19944a78b170652 0x1aac3548905118e 0x7144c688350752 0x16542d182df0432)))) (q (q (q (w 0x136402a8ba70b02 0x102c1678741083e 0x4d41fe8403080e 0x15040e18763058e) (w 0x20e4417883f106e 0x179c26780951062 0x139204ac07f0182 0x31e03f864f058a)) (q (w 0x4d603f864f02f2 0x70e2a881bf0a2d 0x5bc00a81510959 0x31ac58b861d02e2) (w 0x253c4df86f70742 0x1b3436186c90d0a 0x2eda00ac4f3086a 0x7162f384cf0856))) (q (q (w 0x1ec5248475059d 0x1fc06084cf08d2 0x1bdc5b641f1826a 0x104c0c886c9002a) (w 0x263441a84f3018a 0x5641788391056 0x14442038c5d0569 0x7bc00a81e90aa2)) (q (w 0x15f464687a30c4e 0x20fc06084cf0692 0x20bc2a0883100fe 0x20dc0f88763058e) (w 0x5604a848b026a 0x540c0864f0845 0x71200ac07f0be2 0x30420c846308c2)))))) (q (q (q (q (q (w 0x13a204ac01500fe 0x71c408413588de 0x2f414b41c58576 0x7140748551037e) (w 0x71600a807f0182 0x6b437a84bd009d 0x188438f8725129e 0x81c2e985ff0ad2)) (q (w 0x20442f483310c7a 0x4cc0b082e90576 0x20d4279882f0a82 0x9cc29a404f906e) (w 0x13c29680e9028e 0x257c46987a3038a 0x100c53585930f0a 0x17dc25284a907be))) (q (q (w 0x22c406081350916 0x1fc41f801508de 0x13e06380950366 0x134c2648501059d) (w 0x30423780c7009e 0x67a027c01500fe 0x6cc027864f0592 0x1640e040c7812a)) (q (w 0x189c07780dd0046 0xb1c1398531014a 0x17a414c8015191a 0x13c06387630692) (w 0x70a02cc07f0182 0x81a09ac2210ae2 0x160419886c50af2 0x4d441a83bb055e)))) (q (q (q (w 0x1b5438082c704e6 0x1e8c1678249080e 0x12e426b84d30992 0xe1c1a485e900b2) (w 0x31c41788370ec6 0x5403f80c1009e 0x18e200ac0950366 0x13e2a28209102a)) (q (w 0x59c2978211132d 0x17942c6860503ea 0x227456f860f0b9e 0x297c2c6804f15a2) (w 0x21d44418181099e 0x30400a836d0c9e 0x8fc27a405980fe 0x2c64027839907da))) (q (q (w 0xdb42a2804911be 0x1262c6864314be 0x139c231860502c5 0xdb431c84a5080e) (w 0x173c02c85e50b1a 0x30400a864f14be 0x18143e9404f80fe 0x543278049009e)) (q (w 0x5e2024c07f0182 0xfa42ea843908de 0xbbc2f2858d02c6 0x101c02c84a5099e) (w 0x193c02484d30c72 0x1fc060801506da 0x2052024c0150c0a 0x10b4211404f8a8a))))) (q (q (q (q (w 0x3042f880150092 0x264c1f7405980fe 0x30204ac58d162a 0x12403f801503f6) (w 0x11bc1a48762818f 0x2542ea808b0872 0x18144c983e902c6 0x17dc17785e50b1a)) (q (w 0xb3c20384cf00b2 0xdb402480c709a6 0x5603f80c1002a 0xd42024c01d00c9) (w 0x2c03140598156 0x52003c007001a 0x1ec003400b851a 0x1ee097800d84be))) (q (q (w 0x1ee03d8035025d 0x32045c2bb075d 0x1ec045400d806a 0x233c1fc834c806b) (w 0x7fc292806480f7 0x30cc14b89d903d6 0xcac31382f9089a 0x54056802d118a)) (q (w 0xd4056807b006a 0x1daa03dc4cf002a 0x6cc1d783a30582 0x5401a802d00f6) (w 0x6c0aa8006806b 0xd4428082d10622 0x11bc01682ff06a6 0xd40978007815a)))) (q (q (q (w 0x3c201ac07f002a 0x146c462403f807e 0x2e00a80350016 0x27a401ac40303c1) (w 0xdb430280ad162a 0x54005807b8b1a 0x22e23784ec8017 0x5400583270519)) (q (w 0x11a41e0845c8017 0x1fc1ec40ab80fe 0xccc52683108183 0x11d424082d103c2) (w 0x1fc05583531496 0x54056800b0182 0x4be03f83d6818f 0x78209ac50103c1))) (q (q (w 0x14042748403093a 0x782045c46f0116 0xb1c09741479496 0x58603f82ea82ab) (w 0x4ba0bcc00b0576 0x5840bc802d0582 0x3ca0b0c00b002a 0x28fc387839b142a)) (q (w 0x2ac09082a91496 0x262c00580c10bde 0x2c0aa8161002a 0x11bc0c3819881e7) (w 0x3cc0b0877902ab 0xec103417980fe 0x2a4192822f045a 0x102c5768351063a))))))) (q (q (q (q (q (q (w 0x292c0c281348077 0xb1c0bc40a988c6 0x5840aa877a826b 0x2c09a864901e6) (w 0x21c0b040f3858e 0x3ce00a80f3026b 0x4c41a681d70965 0x6240634161815a)) (q (w 0x101c0f084c7083e 0x2b41a98351017a 0x30407980150c0a 0x304063ca4b0016) (w 0x2c097807f08ba 0x6c071831082f3 0xb4405e840303c2 0x2b41a9815506a2))) (q (q (w 0x117428080f30c0a 0x78200dc01500fe 0x5e203fc45709aa 0x6e005812f0036) (w 0x4bc06080ab018d 0x25841a840ab8016 0x2b41a9815501e2 0x22c280807f0c0a)) (q (w 0x2ac213802708de 0x54097801b0c92 0x185a005c0f30016 0x6e28b837b0042) (w 0x2682005c2c70015 0xfe42c881dd09ee 0x2b4302851b06a6 0x14cc02080188043)))) (q (q (q (w 0x17242c881d9168a 0xd4c01083f9017a 0x66056860506a2 0x2e00a800b0269) (w 0x5602e806100c5 0xc1c021402184f6 0x185c03080228083 0x16b414a80b3007e)) (q (w 0x6fc317855101c2 0x10e2b983d4807f 0x3012031c62702b1 0x1fe26785e7011a) (w 0x22e15381ed03fd 0x2361a8824d0865 0x2ae23481210701 0xcc400a81670371))) (q (q (w 0x23440f98bdb0226 0x3062c686050646 0x163426c816d03c1 0x3b426c81e0818f) (w 0x9d414940f382ca 0x6fc0ee80290432 0x46e30284f70236 0x31a090c5e51699)) (q (w 0x2b42c6860513d2 0x2ae26780aa818f 0x23ec09081670421 0x16342f284d713ae) (w 0x76a090c36d0c0a 0x2f6c19886c502ce 0x4be30282730646 0x1fa09ac2751349))))) (q (q (q (q (w 0xb43b0407f88d2 0x18340f041599022 0x133c2f38a6b0c82 0x20d4016876e82db) (w 0xdb402781e082f3 0xd24087404f8b1a 0x45c1388014830b 0x145a08bc6050646)) (q (w 0x15cc0dd8233004a 0x6260548880804b 0x5ca0ccc6b902b9 0x19e03384e9080e) (w 0x22dc27484cf0a05 0x122c0cc846900ce 0x29a40f041738d72 0x622051c0a30276))) (q (q (w 0x11a40334189892e 0x66650b81a480cf 0x67e1238b8b1049 0x6b626384cd0935) (w 0x67c45b81890f2d 0x4f20c4c173107a 0x20f43bb81891316 0x5209ec6b902e6)) (q (w 0x4f40a58145022a 0x35e0c680d68313 0x12ba0d0c4690342 0x1e5c06f8c27023e) (w 0x6240d08881092e 0x4f406788b708d2 0x4f42358173107a 0x17bc268821c81bf)))) (q (q (q (w 0x10d41ca8620827b 0x1a6448287210512 0x4e44e3867b0b86 0x15cc113801a82e7) (w 0x5cc07a82f1004a 0x262c05681750aa2 0x1a542c38636804b 0x1bc03880f70416)) (q (w 0x53c0be817f00da 0x4e40b781710282 0x1b0c33e86850e56 0x9444d84130d9a) (w 0x4ac3da80a91102 0x216c45580df0c02 0x22dc17480c310e6 0x1d440ce82f7033e))) (q (q (w 0x262c3cb80ad0076 0x1ddc41e85fd104a 0x4e44e28412804b 0x22040ba80f51136) (w 0xc9c054816d07c2 0x22e426780bf025a 0x1d4417b819d004a 0x262c3cb80c30076)) (q (w 0x37c43985fd104a 0x9641e80ad0eee 0x118c25381ad0145 0x1ddc161802480db) (w 0x185c02e81ea804b 0xccc080406f81e2 0x2b41a8810506a6 0x1c62348a4b019e)))))) (q (q (q (q (q (w 0x3641e8025001a 0xa6409e80090f69 0x1c2051c02508d2 0x2204051800d018e) (w 0x21cc012883d0152 0x19c5258566801b 0x1c6012846900cf 0x31fa051c2b70019)) (q (w 0x133c60280ab1492 0x1c445b864b1172 0x11a40518825001a 0x45c1e94071804a) (w 0x36006802500e2 0x5240a280d30029 0x47c00a897280e3 0x940068071022a))) (q (q (w 0x10d2006c02508d2 0x1784270402592fa 0x145c1c6821680e3 0x2942b981bb0c2e) (w 0x1ae400640a3841a 0x3c41218616801b 0xbdc0ce81388157 0x4ac41240c78ea2)) (q (w 0x29b2067c83d0bfa 0x190c2e9858102b6 0x16fc25c832716ae 0x27c460384871172) (w 0x31c33c88cb129e 0x262c01d87970186 0x22941c385fd104a 0x223c06787b501fe)))) (q (q (q (w 0x2b44398777001a 0xf420e40c3907a 0xec078801f00ca 0x20942f683230372) (w 0x2b406186050572 0x7e0ae883d0eee 0xc8c15880210329 0x512010c5ed0c0a)) (q (w 0x11bc22f84af01ae 0x1f40184065831a 0x12f40a883728063 0x5d42a8801a8187) (w 0x19ac14484fd1136 0x281436686c30cce 0x220420780cd014e 0x22e4199860100ca))) (q (q (w 0x2094136800d111e 0x8bc3cb82e3116e 0xd441688311044e 0x7c0568353033e) (w 0x19a444d401b907a 0x1ed42a884970216 0x24cc452806f1102 0x89c00d807b000e)) (q (w 0x223c3cb85590622 0x67c45b8825001a 0xd4c1a882d110e6 0x1e41e801f015a) (w 0x38c11a80311101 0x34447883d000e 0x1e41282b7003e 0x220414680090689))))) (q (q (q (q (w 0x1c14c801f02aa 0x1c237811c8013 0x61c00a401b803e 0x7c003846f0036) (w 0xc6541889a8037 0x22042fa800910a9 0x21cc006888f0036 0x15440d7803080cb)) (q (w 0x309c02f819503fe 0x23c3cb81430176 0x14540d287b5014a 0x229403288b90bd2) (w 0x20f400f80070042 0x6c440840f0012 0xc6006888f10e6 0x185c0ef80a51919))) (q (q (w 0x1e5c2a880db000a 0x229404f808f1136 0x1ed432588b90182 0xc407a81190f86) (w 0x2441e801f000e 0x21cc00d88810bea 0x10a002c00d111e 0x2043b34031879e)) (q (w 0xc41bf87d302ee 0x23c3cb8c270172 0xac43da80a501ce 0x17a428a81a5016e) (w 0x8445280651172 0x174030811304f6 0x22040f18005002a 0x21cc004883d0036)))) (q (q (q (w 0x7c003800d111e 0x1e25381e2800b 0x1daa004c18b0ef5 0xc0444840158316) (w 0x14c09180228037 0xe9200fc0530252 0x4dc002402182be 0x10e00688790063)) (q (w 0x1e54558820d0155 0x3415c881a80a7 0x154286802480cb 0x14fc1748169092e) (w 0x221c3c6874906d6 0x1945c8898b0076 0x222441980a1015a 0x324006801b141e))) (q (q (w 0x192c00280370086 0x96002800d0036 0x34012833d1125 0xae440c4025800a) (w 0x140e9846d0862 0x69c04681928087 0x1e8412884c30026 0x17d401b8a0f00a6)) (q (w 0x1415c800d03a6 0xdc5698025015a 0x28dc40f4013800a 0x3242fa84970572) (w 0x20a403e878280cb 0x14c12880650572 0x2b40098ad3141e 0x9400280370142)))))))) (q (q (q (q (q (q (q (w 0x19602185290027 0x1b241c3815f1729 0x20bc279853f0d86 0x23cc41a898d144a) (w 0x20dc03282990bc6 0x1450780131056 0x9402180c9081e 0x2a3c2e78ba28027)) (q (w 0x4e1618012804b 0x17d422083ad1031 0x1401880148087 0xa0434f40318026) (w 0x9b4261831b0516 0x1d84300875906ea 0x28c5c880091562 0x103c2fa84270a6e))) (q (q (w 0x1dc41c380370062 0x1d8c0568603141e 0x4c002800d0316 0xa64029837480cb) (w 0x1dbc04f841100a7 0x180c3b180ad00ca 0x62c3b880370062 0x4c0028a0f001a)) (q (w 0x62c01b8411056e 0x4c3b480050026 0x1600580050316 0xab2006c5a91065) (w 0x3444840138196 0xc62038034801b 0x297a006c0330019 0x13c20184d3012a)))) (q (q (q (w 0x13e0028134806b 0x2c45b846500e1 0x1544012406580da 0x1022012c005037e) (w 0x1b600588b700ca 0x194034406f8882 0x1db2032c06f00da 0x16ec18740698126)) (q (w 0x1b60028551007e 0x1b2037c00b0eed 0x1854016858504ea 0x6fc2ab829700ca) (w 0x196037800501d2 0x1b620a84910185 0x1c6002827706e1 0x84c30b867f01e1))) (q (q (w 0x6fc0388551015a 0x140a03dc83d000a 0xaf403d4035806a 0x10ba032c0650582) (w 0x17c078820303da 0x217403ec55100f7 0x6fc0d58071039a 0x2c032882504e6)) (q (w 0x140434065800a 0x11b43ee806480e3 0x1840d1406580ca 0xb441940818046) (w 0xa2043c0050eda 0x19417d82970a9e 0x2360028551037e 0x1f72047c5f50035))))) (q (q (q (q (w 0x1943b5809388e2 0x28e00588808143 0x26a050c0650142 0x1401281e50806) (w 0x2de002828e814f 0xbe205cc0050525 0x1414b40c1800a 0x32600280dc8187)) (q (w 0x3ba066c00501c9 0x1416540cf800a 0x35e002827281a7 0xc2206dc00504e9) (w 0x1425940dd800a 0x39600284dc81bf 0xfe2073c0050a09 0x1428d40ef800a))) (q (q (w 0x406002851e81ef 0x1522082c0050a79 0x1416c4113800a 0x45e002825c822b) (w 0x98208cc0050ac5 0x14250411d800a 0x4a6002857c8247 0x1612095c0050395)) (q (w 0x14068412d800a 0x4d6002858881a3 0x162a09bc00506a9 0x142cf413d800a) (w 0x54600283828287 0x16ca0aac0050b59 0x141d5415b800a 0x57e00284fa82bb)))) (q (q (q (w 0x1120b6c005091d 0x140db4045800a 0x11e002804682e3 0x10da0b9c0050989) (w 0x140414175800a 0x5de002841a8107 0x38206cc00501b1 0x1407440e1800a)) (q (w 0xae002802a81d3 0x3aa0bec00505f5 0x1416a40eb800a 0x62600285cc830f) (w 0xb20c6c005037d 0x14314402d800a 0x65600281bc8327 0x189a007c005001d))) (q (q (w 0x14317419d800a 0xfe002803e8343 0x6aa076c00501d9 0x140d841a3800a) (w 0x4fe002813e834f 0x18a020c0050081 0x1400c4063800a 0x26e002809a8033)) (q (w 0x12a0b0c00502c1 0x14098404b800a 0x5e600281788263 0x562079c00501e5) (w 0x1408d4159800a 0x1fe002807e8237 0x5d2002c005025d 0x11a451a412f814e)))))) (q (q (q (q (q (w 0x684040805d0406 0x72451b41ab831a 0x22e40ad88731442 0x108c1d184970c96) (w 0x62c0d5806907b6 0x2e416882d70176 0x185c0b380db016e 0xfc0d0808100ba)) (q (w 0x63428c8065005a 0x2e84037403f8aa2 0x284097803f0aa2 0x2060ad88f280bb) (w 0x1743b683a30eee 0x1940c68551007e 0xd201fc12f0142 0x229409780930a8a))) (q (q (w 0x20f40058093007e 0xd6016800b0126 0xd43b88a0f00dd 0x100c04d4035807e) (w 0x1944418025031e 0x29c00588b6804b 0xaf401a403f83ce 0x15c4027855e80bb)) (q (w 0x17ac0ee82830432 0x229427b860b0412 0x3ac011404f831a 0x63403280808127) (w 0x15c05540818aa2 0x13c056851901e2 0x6342a8800b107a 0x108a027c1e700ba)))) (q (q (q (w 0x271a02bc0650102 0x1ed402684970322 0x185c1ed8153081e 0x223c440818700a6) (w 0x154404080ad011a 0x91c0c08133031a 0x146402b805380ca 0xd402e804f0016)) (q (w 0x20dc507842280af 0x14c0ad811a811b 0x234032818d0aa2 0x13c005806500ae) (w 0x209201ac03500ba 0x13e01a81e70016 0x13c1d780811049 0x22da01ac03500ca))) (q (q (w 0x1ae4440404f8882 0x60404781e280a7 0x176005883c80af 0x23e26b832d03ed) (w 0x9401f800b00ad 0x684011402580ca 0xfe01a818d026e 0xd4025805780de)) (q (w 0x1ec02b406f83ce 0x6342f880010a76 0x603480350346 0x6343bb807d007d) (w 0x404080350346 0x2202000c0a100de 0x1942a8800b15a6 0x102c024403f806a))))) (q (q (q (q (w 0x22e415280f900c6 0x12c0f385510c96 0x4cc0128035034e 0x8a024c00b0002) (w 0x69c06b812b01b2 0x31dc3da4057806a 0x28dc56185cf02fe 0x232c0b788730052)) (q (w 0x1b3436188b90d0a 0xf6c24b806b0c96 0x103c2a8807b00ae 0x11c032888f114a) (w 0x2ec0d182e3031a 0x9401a800f034e 0x401f800b0092 0x32c07840018102))) (q (q (w 0x172012c0ad01de 0x68c2f7813103ce 0x108a014c001006a 0x1942a88081004a) (w 0x401a81a3031a 0x33c01140018052 0x65405c40258192 0x3940114029819e)) (q (w 0x364049403582ba 0x11e3258174807f 0x22da024c033107d 0x176459e40578106) (w 0x2fcc0868a3c80c7 0x41c384f30a7e 0x1a6000844480cb 0x4443800b0a11)))) (q (q (q (w 0x1ee005889a80df 0x1a6037844300d1 0x5140a580610221 0x1f60be862a80c3) (w 0x18dc2c080f71341 0x1eb439884c30636 0x301c0c380ad0de6 0xaf4081840f106a)) (q (w 0x2b4c236881d10f6 0xdc0e9886b0ede 0x226c50788950316 0x1854300806f0016) (w 0x65a034c00100d2 0x1202037c1490e1e 0x4ec0a3408188d2 0x20e23480dd096a))) (q (q (w 0x19e23486b900cd 0x20f2049c0c108a9 0x2d8a04dc02d08d6 0x49c138813d0646) (w 0x10409180230842 0x406b85ef0096 0x20c08787768083 0xd2041c07d02ea)) (q (w 0x13c41280358096 0x612050c2c9057a 0x28441e883f006a 0x192c03e80830266) (w 0x1dda01ac07d00ba 0x176023800b00ce 0x174005809b0eed 0x1dc12280ee80bb))))))) (q (q (q (q (q (q (w 0x4e402c804d06a6 0x104c366867d018e 0x14c0a9849710e6 0x67c05688b70152) (w 0x209415e80fd107a 0xd43cb81910266 0x740ff40358f6a 0x44c50b81950172)) (q (w 0x10408280b30196 0x762f780d7009e 0x2c01a807110aa 0x7201ac06900ba) (w 0x20f415e88250c96 0x2040c3800b0eee 0xd6017801d806a 0x2db402a861d00e9))) (q (q (w 0x4e41d0839d1816 0x1a144a789bf0dee 0x1b3436186c90cfa 0x6440628497086a) (w 0x61c3c687ab02f6 0xaf41b5883300fa 0x13cc236881b10f2 0x222c00d886915a6)) (q (w 0x222430181d31096 0x283c2f886b9006e 0x282200dc069006a 0x22040a9849706d6) (w 0x7201ac7970266 0x14fc434401d8d72 0x740178a0f1112 0x18200dc0690036)))) (q (q (q (w 0x2dba00ec46f01d2 0x1c33888db0056 0x11c00080e908de 0x1ddc016883d0886) (w 0x1c2238880800f 0x2c3bb802d107a 0x15c02440078036 0x13a006c443001a)) (q (w 0x6c005864b0066 0x10c2e884408057 0x10e01b8ad30886 0x6a440c809f102d) (w 0x2b4032404795a6 0x1eba024c0971062 0x6d2026c7a9013e 0xf94552404f8592))) (q (q (w 0x13cc04f82a1053a 0x1dc43b58053881e 0x1dda02ac7690ec2 0x3202bc83d005a) (w 0x19ca02bc0570c92 0x1b40848b6d06b2 0x1aa4378829b03a2 0x2645f983770da2)) (q (w 0x13cc29f838702d6 0x22ac03486010886 0x6c26188730206 0x16400c88a480b3) (w 0x2b43cb87b50126 0x209441e807d030e 0x18b400686150016 0x6c0158057010a))))) (q (q (q (q (w 0x1b41e686628033 0x14fc0b583770da2 0x3fc3a888a509e6 0xec2f688730986) (w 0x58435187970f6a 0x34c03e8187015a 0x2c455885b107a 0x110c034800d000e)) (q (w 0x6414c802b0036 0x20440298830800f 0x122006c443011a 0x130c18d85810e5e) (w 0x24c023804d1342 0x340c380ad04a2 0x1854300846d00aa 0x10c0e9822315a6))) (q (q (w 0x283c2f8818b006e 0x1a4316802b000e 0x60a003c0010036 0x4d4037811f019a) (w 0x66000807a801b 0x40af813f00c5 0x7840a8809c8037 0x2c4c0b280ed0c76)) (q (w 0x13e41a185e701e6 0x223c45b88b90a32 0x22e408b8001000e 0x1c005888f116e) (w 0xae00588b70066 0x1ddc44784690019 0x21ca006c04f0016 0xbf41c44033813e)))) (q (q (q (w 0xee000845b045e 0x103437984b9089d 0xcbc5a5870309ce 0x22e42c085930a46) (w 0x443983870062 0x36c0964043800e 0x16bc2da8207016a 0x1ddc0bb80310086)) (q (w 0x6c3da803b0216 0x13cc074846f003a 0x2094006802b0c2a 0x2c439853f0eee) (w 0x125c068401d8032 0x24141df899b002e 0xa8455280730dfa 0x103c04f8091020e))) (q (q (w 0x21cc29f801d0146 0x34015801909e6 0x36027800b104a 0x5e011811513a5) (w 0x17a406b83370025 0x17a401280168027 0x67404580de802f 0xac4156803d0d8a)) (q (w 0xa408c801700be 0x5e00985e901ae 0x1dda00cc1050081 0x2c00688b900fe) (w 0x6540cc401d800e 0xa600388b9033a 0xae01f80e70185 0x306405281d500f1)))))) (q (q (q (q (q (w 0x14fc0b48569099e 0x8c0d2842110e6 0x4cc0a9889b142e 0xac3cb82e7003a) (w 0x6445b804b0052 0x5c0518013005e 0x13e4006800b1172 0x400383430a32)) (q (w 0x3ec02880388077 0x195c3298089070a 0x53c346868f0416 0x5040b78171029a) (w 0x1b242b586850dee 0x104c0b486cd0d86 0x86c439853f06d6 0x3c0b981a5039e))) (q (q (w 0x226c279885b1156 0x4cc0a981290f6a 0x1e5c24b82e7003a 0x22dc02580290056) (w 0x28c009802f0032 0x3400588b9002e 0x441a1851909f2 0xe600080070076)) (q (w 0x1bdc0b782f302e1 0x1b3436480510d0a 0x14fc1b58413006a 0x4401c80f510e6) (w 0x54c17384970076 0x4cc014802b0f2e 0x1ed400c88b7003a 0x3c01781290096)))) (q (q (q (w 0x28c00984f310b6 0x13e400688b9002e 0x2c44d83430a32 0x266a007c001000e) (w 0x125c4398aa511fa 0x73c0ce81550f2e 0x226c3e18143034a 0x28c20785f50026)) (q (w 0x22e428c84f9002e 0x246a008c001000e 0x3d43618143129e 0x125c439809f1336) (w 0x4409f80e70f2e 0x17d4009889b0eee 0x5c051800f081e 0x13e4006800b1172))) (q (q (w 0x400383430a32 0x1ed407f80328023 0x28c008889b003e 0x3400588b9002e) (w 0x3c1a1851909f2 0x8200cc001000e 0x21cc29f838706d6 0x1ac36186c9137e)) (q (w 0xc0ca802b0f2e 0x28c00780110032 0x22e42798013002e 0xa64005885b1136) (w 0xd0c28c84f9001a 0xc2a001c001000e 0x16341b6803113d2 0x2292006c0010c0a))))) (q (q (q (q (w 0x223c45c8003017e 0x6a007c0070016 0x1634018863f017a 0x11bc07485e50c0a) (w 0x38c074811502ee 0x229445c83430eee 0x13c003800b0006 0x64c07087968023)) (q (w 0x66c43981630892 0x2c2c02d84b9017a 0x2c4085831514be 0x343e987b5012a) (w 0x1634090836d0062 0x22942f2889b0c0a 0xc04b88251172 0x3c221801103c6))) (q (q (w 0x1c000800b0eee 0x360058825057a 0x2c45c80051149 0xe0038003001a) (w 0xcf4003877b0316 0xaf441440058006 0xc19e8007000a 0x419e889e800b)) (q (w 0x494449400d800e 0x1c50788a90d72 0x20a2006c00d067a 0x36003800d067a) (w 0xe00184c10009 0x16003800b1171 0xc005811d1079 0xcf44204005800a)))) (q (q (q (w 0x2e0038003000a 0x2ac07880d50049 0xdc2d280ad0312 0x9c0058005141e) (w 0x8a007c007110a 0x4c4091816d015e 0x35c0098101008a 0x4600285dd0016)) (q (w 0x12009c33d0009 0x27c00a401787fe 0x23c258815906ea 0x5e404381570022) (w 0x1ae401680030012 0x400b80050016 0x217c0074001800e 0x1c0028013110a))) (q (w 0x342f181608007 0x400b800b000a 0x6 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h64 h80 h81 h92 h100 h112 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722820 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4040,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1037 u92 92),(R (R Z2035 u48 48) u56 56),(R u57 Z3106 57)⟩,⟨⟨Z293,Z4121,Z293,Z293⟩,(R u28 Z1291 28),(R u101 Z2304 101),Z3451⟩,⟨Z521,Z1541,(R Z2563 u58 58),Z3789⟩,⟨Z746,Z1765,Z2806,Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R u121 Z2106 121),(R Z3183 u58 58)⟩,⟨⟨(R Z403 u80 80),Z4148,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u28 Z1349 28),(R u112 Z2359 112),Z3579⟩,⟨Z548,Z1583,Z2607,Z3874⟩,⟨Z791,(R Z1839 u44 44),(R u120 Z2889 120),Z3965⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R Z2169 u122 122),(R Z3260 u128 128)⟩,⟨Z470,(R u28 Z1404 28),Z2400,Z3696⟩,⟨Z606,Z1605,Z2655,Z3903⟩,⟨Z925,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z3987⟩⟩,⟨⟨⟨Z181,Z4100,Z181,Z181⟩,(R u120 Z1224 120),Z2222,Z3328⟩,⟨Z497,Z1496,(R u112 Z2462 112),Z3746⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3924⟩,⟨Z979,(R u37 Z1959 37),(R u121 Z3028 121),(R (R Z4022 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1044 21),(R u112 Z2052 112),(R u121 Z3137 121)⟩,⟨⟨Z320,Z4126,Z320,Z320⟩,(R Z1313 u58 58),Z2325,Z3467⟩,⟨Z530,Z1545,Z2579,Z3820⟩,⟨(R Z771 u80 80),Z1774,(R Z2829 u56 56),(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),Z2135,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4153,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1387,(R u112 Z2368 112),Z3652⟩,⟨Z555,Z1587,(R Z2619 u59 59),Z3879⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1844 u44 44),(R u120 Z2898 120),Z3970⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),(R (R Z2193 u44 44) u59 59),(R u64 Z3265 64)⟩,⟨Z475,(R u28 Z1413 28),(R u112 Z2411 112),Z3712⟩,⟨(R (R Z616 u80 80) u92 92),(R u64 (R u28 Z1625 28) 64),(R u120 Z2678 120),Z3908⟩,⟨(R Z930 u81 81),(R u37 Z1913 37),(R u121 Z2936 121),Z3997⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4104 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u120 Z1228 120),(R u112 Z2256 112),Z3340⟩,⟨Z501,Z1519,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3755⟩,⟨Z671,Z1724,Z2753,(R Z3928 u100 100)⟩,⟨(R Z985 u81 81),(R u37 Z1972 37),(R u121 Z3038 121),(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4050,Z35,Z35⟩,(R u85 Z1064 85),(R u57 Z2070 57),(R u121 Z3150 121)⟩,⟨⟨Z344,Z4131,Z344,Z344⟩,(R (R Z1337 u92 92) u122 122),Z2339,Z3503⟩,⟨Z539,Z1551,(R Z2589 u122 122),Z3833⟩,⟨Z778,Z1808,(R u120 Z2839 120),Z3954⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4068,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1112 85),(R (R Z2141 u44 44) u58 58),(R u64 Z3219 64)⟩,⟨⟨(R u65 Z437 65),Z4159,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1391 u92 92),Z2372,Z3661⟩,⟨Z564,Z1592,Z2642,Z3885⟩,⟨Z901,(R u101 Z1890 101),(R (R u120 Z2907 120) u128 128),Z3975⟩⟩,⟨⟨⟨Z150,Z4088,Z150,Z150⟩,Z1216,Z2201,(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨Z480,(R u85 Z1475 85),(R u112 Z2415 112),Z3718⟩,⟨Z622,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u120 Z2686 120),Z3915⟩,⟨Z956,(R u101 Z1933 101),(R u121 Z2940 121),Z4011⟩⟩,⟨⟨⟨Z262,(R Z4109 u100 100),Z262,Z262⟩,(R u57 Z1251 57),(R u112 Z2268 112),Z3372⟩,⟨Z507,Z1530,Z2488,Z3775⟩,⟨Z697,Z1729,(R u120 Z2791 120),Z3933⟩,⟨Z1019,(R u101 Z1987 101),Z3052,(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4054,Z61,Z61⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u121 Z2093 121),Z3166⟩,⟨⟨(R Z352 u69 69),Z4143,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1341,Z2349,Z3564⟩,⟨Z544,Z1563,Z2594,Z3861⟩,⟨Z783,(R Z1813 u100 100),Z2849,Z3959⟩⟩,⟨⟨⟨Z113,Z4073,Z113,Z113⟩,(R u85 Z1156 85),(R Z2164 u122 122),Z3256⟩,⟨⟨Z455,Z4166,Z455,Z455⟩,(R u28 Z1397 28),Z2382,Z3668⟩,⟨(R Z587 u44 44),Z1598,Z2646,Z3897⟩,⟨Z920,(R u101 Z1895 101),(R (R u120 Z2911 120) u128 128),Z3980⟩⟩,⟨⟨⟨Z172,Z4094,Z172,Z172⟩,Z1220,Z2218,Z3321⟩,⟨Z491,(R u85 Z1484 85),Z2420,Z3724⟩,⟨Z648,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3919⟩,⟨Z969,(R u101 Z1938 101),(R u121 Z2944 121),(R Z4018 u20 20)⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,(R u121 Z1274 121),(R u37 Z2285 37),Z3432⟩,⟨Z516,Z1537,(R Z2537 u81 81),Z3782⟩,⟨(R Z723 u80 80),Z1758,(R u120 Z2795 120),Z3938⟩,⟨Z1028,(R u101 Z2000 101),(R (R (R Z3101 u92 92) u122 122) u128 128),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1039 u92 92),(R u120 (R u112 Z2045 112) 120),(R u57 Z3111 57)⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,Z1296,(R u101 Z2307 101),Z3454⟩,⟨Z522,Z1542,(R Z2565 u58 58),Z3791⟩,⟨Z747,Z1770,Z2823,Z3945⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u121 Z2109 121),Z3204⟩,⟨⟨(R Z404 u80 80),Z4149,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1355,Z2361,Z3582⟩,⟨Z550,Z1584,(R Z2615 u59 59),Z3875⟩,⟨Z794,(R Z1840 u44 44),(R u120 Z2891 120),Z3966⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4079 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),Z2170,(R Z3261 u128 128)⟩,⟨Z471,(R u28 Z1406 28),Z2401,Z3707⟩,⟨(R (R Z612 u80 80) u92 92),Z1606,Z2661,Z3905⟩,⟨Z926,Z1905,(R u57 Z2928 57),Z3990⟩⟩,⟨⟨⟨Z184,Z4101,Z184,Z184⟩,Z1225,(R u112 Z2250 112),Z3330⟩,⟨Z498,Z1500,(R u112 Z2466 112),Z3749⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3925⟩,⟨Z980,(R u37 Z1960 37),(R u121 Z3029 121),(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4047,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u120 (R u112 Z2057 112) 120),(R u121 Z3138 121)⟩,⟨⟨Z331,Z4127,Z331,Z331⟩,Z1320,Z2329,Z3475⟩,⟨Z531,Z1546,Z2580,Z3823⟩,⟨(R Z772 u80 80),Z1775,(R Z2830 u56 56),Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4065,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R (R Z2138 u44 44) u58 58),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1388 u92 92),(R u112 Z2369 112),Z3653⟩,⟨Z557,Z1588,(R Z2620 u59 59),Z3880⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1879 37),(R u120 Z2901 120),Z3971⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,Z1180,(R (R Z2194 u44 44) u59 59),(R u64 Z3268 64)⟩,⟨Z477,(R u28 (R Z1416 u20 20) 28),(R u112 Z2412 112),Z3713⟩,⟨(R (R Z617 u80 80) u92 92),Z1634,(R u120 Z2680 120),Z3910⟩,⟨(R Z932 u81 81),(R u37 Z1915 37),(R u121 Z2937 121),Z4001⟩⟩,⟨⟨⟨Z247,(R Z4106 u100 100),Z247,Z247⟩,Z1235,Z2259,Z3341⟩,⟨Z502,Z1520,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3756⟩,⟨Z678,Z1726,Z2770,Z3929⟩,⟨(R Z988 u81 81),(R u37 Z1974 37),(R u121 Z3039 121),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4051,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u57 Z2074 57),Z3155⟩,⟨⟨Z346,Z4132,Z346,Z346⟩,(R (R Z1338 u92 92) u122 122),Z2346,Z3505⟩,⟨Z541,Z1553,(R Z2591 u122 122),Z3835⟩,⟨Z779,Z1809,(R u120 Z2840 120),Z3955⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4069,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1128,(R Z2142 u58 58),(R u64 Z3220 64)⟩,⟨⟨(R u65 Z441 65),Z4160,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1392 u92 92),Z2374,Z3663⟩,⟨Z565,Z1595,Z2643,Z3891⟩,⟨Z902,(R u101 Z1891 101),(R u120 Z2908 120),Z3976⟩⟩,⟨⟨⟨Z156,Z4089,Z156,Z156⟩,(R u120 Z1217 120),Z2205,Z3317⟩,⟨Z486,(R u85 Z1478 85),(R u112 Z2416 112),Z3719⟩,⟨(R Z643 u5 5),(R (R (R Z1658 u80 80) u92 92) u128 128),Z2688,Z3916⟩,⟨(R Z957 u20 20),(R u101 Z1934 101),(R u121 Z2941 121),Z4013⟩⟩,⟨⟨⟨Z264,(R Z4111 u100 100),Z264,Z264⟩,(R u121 Z1265 121),(R Z2273 u100 100),Z3410⟩,⟨Z510,Z1532,(R u57 Z2490 57),Z3776⟩,⟨(R Z718 u80 80),Z1732,(R u120 Z2792 120),Z3934⟩,⟨Z1022,(R u101 Z1995 101),(R u64 (R u28 Z3070 28) 64),(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u121 Z2096 121),(R u64 Z3172 64)⟩,⟨⟨Z360,Z4145,Z360,Z360⟩,(R u28 Z1343 28),(R Z2353 u48 48),Z3566⟩,⟨Z545,Z1572,Z2595,Z3866⟩,⟨Z785,(R Z1814 u100 100),Z2850,Z3960⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1157 85),(R Z2166 u122 122),Z3257⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,(R u28 Z1398 28),Z2394,Z3670⟩,⟨Z593,Z1599,Z2647,(R Z3900 u20 20)⟩,⟨Z922,(R u101 Z1896 101),(R u57 Z2923 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z173,Z4097,Z173,Z173⟩,(R u120 Z1221 120),Z2219,Z3322⟩,⟨Z492,(R u85 Z1487 85),Z2425,Z3733⟩,⟨Z651,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3920⟩,⟨Z970,(R u101 Z1939 101),(R (R u121 Z2945 121) u122 122),(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z288,Z4116,Z288,Z288⟩,(R u121 Z1277 121),(R u37 Z2290 37),Z3433⟩,⟨Z517,Z1538,Z2541,Z3784⟩,⟨Z724,(R Z1760 u100 100),Z2796,Z3939⟩,⟨Z1031,Z2009,(R (R Z3102 u92 92) u122 122),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1040 u92 92),(R u112 Z2046 112),(R u57 Z3117 57)⟩,⟨⟨Z308,Z4123,Z308,Z308⟩,(R u28 Z1299 28),(R u101 Z2310 101),Z3458⟩,⟨Z525,Z1543,(R Z2567 u58 58),Z3810⟩,⟨Z749,Z1771,Z2824,Z3946⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4062,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),Z2112,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z405 u80 80),Z4151,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1367 u59 59),(R u112 Z2366 112),Z3613⟩,⟨Z551,Z1585,(R Z2616 u59 59),Z3876⟩,⟨(R Z803 u48 48),(R Z1842 u44 44),(R u120 Z2892 120),Z3968⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4080 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),Z2188,(R Z3262 u128 128)⟩,⟨Z472,(R u28 Z1407 28),(R Z2406 u48 48),Z3708⟩,⟨(R (R Z614 u80 80) u92 92),(R u64 (R u28 Z1613 28) 64),(R u120 Z2674 120),(R Z3906 u100 100)⟩,⟨Z927,(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4102,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u120 Z1226 120),Z2252,Z3331⟩,⟨Z499,Z1512,(R u112 Z2472 112),Z3752⟩,⟨(R Z669 u69 69),Z1712,(R u101 (R u85 Z2745 85) 101),Z3926⟩,⟨Z982,(R u37 Z1961 37),(R u121 Z3036 121),(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),Z2064,(R u121 Z3143 121)⟩,⟨⟨Z334,Z4128,Z334,Z334⟩,Z1331,Z2335,Z3488⟩,⟨Z532,Z1547,Z2583,Z3825⟩,⟨(R Z773 u80 80),Z1782,(R u120 Z2837 120),Z3951⟩⟩,⟨⟨⟨Z87,Z4066,Z87,Z87⟩,(R u85 Z1110 85),(R Z2139 u44 44),Z3211⟩,⟨⟨Z429,Z4157,Z429,Z429⟩,(R Z1389 u92 92),(R u112 Z2370 112),Z3656⟩,⟨Z558,Z1589,Z2639,Z3881⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2904 120),Z3973⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,Z1213,(R (R Z2195 u44 44) u59 59),(R u64 Z3271 64)⟩,⟨Z478,Z1447,(R u112 Z2413 112),Z3715⟩,⟨Z619,(R (R Z1654 u92 92) u128 128),Z2682,Z3911⟩,⟨(R Z934 u81 81),Z1931,(R u121 Z2938 121),Z4003⟩⟩,⟨⟨⟨Z258,(R Z4107 u100 100),Z258,Z258⟩,(R u57 Z1239 57),(R u112 Z2261 112),Z3351⟩,⟨Z504,Z1527,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3763⟩,⟨Z684,Z1727,(R Z2777 u56 56),Z3930⟩,⟨Z1016,(R u101 Z1985 101),(R u121 Z3040 121),(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4052,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1068 85),(R u57 Z2076 57),Z3158⟩,⟨⟨(R Z347 u69 69),Z4141,(R Z347 u69 69),(R Z347 u69 69)⟩,(R Z1339 u122 122),Z2347,Z3521⟩,⟨Z542,Z1559,(R Z2592 u122 122),Z3840⟩,⟨Z780,Z1811,(R u120 Z2841 120),Z3956⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R (R Z2143 u44 44) u58 58),(R u64 Z3221 64)⟩,⟨⟨(R u65 Z443 65),Z4161,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1393,Z2375,Z3665⟩,⟨(R u28 Z568 28),Z1596,Z2644,Z3895⟩,⟨Z903,(R u101 Z1892 101),(R (R u120 Z2909 120) u128 128),Z3978⟩⟩,⟨⟨⟨Z159,Z4090,Z159,Z159⟩,(R u120 Z1218 120),Z2214,Z3318⟩,⟨Z488,(R u85 Z1481 85),(R u112 Z2417 112),Z3721⟩,⟨Z645,(R u37 (R u1 Z1666 1) 37),(R u120 Z2691 120),Z3917⟩,⟨Z967,(R u101 Z1936 101),(R u121 Z2942 121),Z4015⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4112 u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1268 121),Z2276,Z3412⟩,⟨Z512,Z1533,Z2511,Z3778⟩,⟨(R Z719 u80 80),Z1755,(R u120 Z2793 120),Z3935⟩,⟨Z1025,(R u101 Z1996 101),(R (R Z3099 u122 122) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4057,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u121 Z2100 121),(R u64 Z3173 64)⟩,⟨⟨Z371,Z4146,Z371,Z371⟩,(R u28 Z1344 28),(R u112 Z2356 112),Z3570⟩,⟨Z546,Z1580,Z2598,Z3868⟩,⟨Z788,(R Z1815 u100 100),Z2858,(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),(R Z2167 u122 122),(R Z3258 u128 128)⟩,⟨Z466,(R u28 Z1400 28),Z2395,Z3672⟩,⟨Z595,Z1600,Z2649,Z3901⟩,⟨Z923,(R u101 Z1898 101),(R u57 Z2924 57),Z3983⟩⟩,⟨⟨⟨Z175,Z4098,Z175,Z175⟩,Z1222,Z2220,Z3325⟩,⟨Z495,(R u85 Z1488 85),Z2427,Z3735⟩,⟨Z657,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),(R Z3922 u20 20)⟩,⟨Z971,Z1957,(R u121 Z3026 121),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z289,Z4117,Z289,Z289⟩,Z1288,(R u37 Z2291 37),Z3439⟩,⟨Z518,Z1539,Z2548,Z3786⟩,⟨Z736,(R Z1761 u100 100),Z2797,Z3940⟩,⟨Z1034,Z2011,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4038 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1041 u92 92),(R u120 (R u112 Z2051 112) 120),(R u121 Z3132 121)⟩,⟨⟨Z309,Z4125,Z309,Z309⟩,(R u28 Z1302 28),(R u101 Z2311 101),Z3463⟩,⟨Z528,Z1544,Z2574,Z3817⟩,⟨Z761,Z1773,Z2826,Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),Z2117,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4152,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1384,(R u112 Z2367 112),Z3620⟩,⟨Z554,Z1586,(R Z2618 u59 59),Z3878⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1843 u44 44),(R u120 Z2897 120),(R Z3969 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),Z3263⟩,⟨Z474,(R u28 Z1410 28),(R u112 Z2409 112),Z3710⟩,⟨(R Z615 u92 92),(R u64 (R u28 Z1619 28) 64),Z2677,Z3907⟩,⟨Z929,(R u37 Z1910 37),(R u121 Z2935 121),Z3995⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4103 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u120 Z1227 120),(R u112 Z2255 112),Z3339⟩,⟨Z500,Z1516,(R (R u112 Z2482 112) u128 128),Z3754⟩,⟨(R Z670 u69 69),Z1723,(R u101 (R u85 Z2746 85) 101),Z3927⟩,⟨(R Z983 u81 81),(R u37 Z1969 37),(R u121 Z3037 121),(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4049,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1062 85),(R u57 Z2067 57),(R u121 Z3144 121)⟩,⟨⟨Z335,Z4130,Z335,Z335⟩,(R (R Z1336 u92 92) u122 122),Z2336,Z3491⟩,⟨Z533,Z1550,(R Z2588 u122 122),Z3830⟩,⟨(R Z775 u80 80),Z1785,(R u120 Z2838 120),Z3953⟩⟩,⟨⟨⟨Z88,(R Z4067 u100 100),Z88,Z88⟩,(R u85 Z1111 85),(R (R Z2140 u44 44) u58 58),(R u64 Z3213 64)⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1390 u92 92),(R u112 Z2371 112),Z3658⟩,⟨Z560,Z1591,Z2641,Z3883⟩,⟨Z883,(R u101 Z1889 101),(R (R u120 Z2906 120) u128 128),Z3974⟩⟩,⟨⟨⟨Z148,Z4087,Z148,Z148⟩,(R u120 Z1215 120),(R Z2196 u59 59),(R u64 Z3277 64)⟩,⟨Z479,(R u21 Z1461 21),(R u112 Z2414 112),Z3716⟩,⟨Z621,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u120 Z2684 120),Z3913⟩,⟨Z936,(R u101 Z1932 101),(R u121 Z2939 121),Z4006⟩⟩,⟨⟨⟨Z261,(R Z4108 u100 100),Z261,Z261⟩,(R u57 Z1245 57),(R u112 Z2262 112),Z3352⟩,⟨Z505,Z1529,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3774⟩,⟨Z694,Z1728,(R u120 Z2790 120),Z3932⟩,⟨Z1018,(R u101 Z1986 101),(R u121 Z3041 121),(R Z4031 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4053 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),(R u57 Z2080 57),(R u64 Z3160 64)⟩,⟨⟨(R Z349 u69 69),Z4142,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1340 u92 92) u122 122),Z2348,Z3524⟩,⟨Z543,Z1560,(R Z2593 u122 122),Z3854⟩,⟨Z782,(R Z1812 u100 100),(R u120 Z2842 120),Z3958⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),Z2161,(R Z3237 u59 59)⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u28 Z1395 28),Z2380,Z3666⟩,⟨(R u28 Z573 28),Z1597,Z2645,Z3896⟩,⟨(R Z904 u20 20),(R u101 Z1894 101),(R (R u120 Z2910 120) u128 128),Z3979⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4092,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1219,Z2217,Z3319⟩,⟨Z489,(R u85 Z1482 85),(R u112 Z2418 112),Z3722⟩,⟨Z647,(R u37 (R u1 Z1672 1) 37),(R Z2697 u100 100),Z3918⟩,⟨Z968,(R u101 Z1937 101),(R u121 Z2943 121),(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z284,(R Z4113 u100 100),Z284,Z284⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3424⟩,⟨Z513,Z1536,(R u121 Z2516 121),Z3780⟩,⟨(R Z720 u80 80),Z1757,(R u120 Z2794 120),Z3937⟩,⟨Z1027,(R u101 Z1998 101),(R (R (R Z3100 u92 92) u122 122) u128 128),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1086 21),(R u121 Z2102 121),(R u64 Z3174 64)⟩,⟨⟨(R Z401 u80 80),Z4147,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u28 Z1346 28),(R u112 Z2358 112),Z3578⟩,⟨Z547,Z1582,Z2601,Z3873⟩,⟨Z789,Z1834,(R u120 Z2888 120),Z3964⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4077,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R Z2168 u122 122),(R Z3259 u128 128)⟩,⟨Z469,(R u28 Z1401 28),Z2399,Z3689⟩,⟨Z600,Z1603,Z2650,Z3902⟩,⟨Z924,(R u101 Z1901 101),(R u57 Z2926 57),Z3985⟩⟩,⟨⟨⟨Z178,Z4099,Z178,Z178⟩,(R u120 Z1223 120),Z2221,Z3327⟩,⟨Z496,(R u85 Z1493 85),Z2434,Z3742⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3923⟩,⟨Z972,Z1958,(R u121 Z3027 121),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z291,Z4119,Z291,Z291⟩,(R u28 Z1290 28),Z2299,Z3441⟩,⟨Z519,Z1540,(R Z2562 u58 58),Z3787⟩,⟨Z737,(R Z1762 u100 100),Z2804,(R Z3943 u20 20)⟩,⟨(R Z1036 u92 92),Z2024,Z3105,Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

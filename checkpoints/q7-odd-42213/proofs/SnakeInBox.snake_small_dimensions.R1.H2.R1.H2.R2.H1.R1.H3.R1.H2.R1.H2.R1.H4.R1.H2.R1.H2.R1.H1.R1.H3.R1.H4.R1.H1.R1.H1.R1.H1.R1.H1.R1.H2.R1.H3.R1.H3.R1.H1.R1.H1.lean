import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2755771 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 86441664369572614550798350) (lf 123159530176596) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570810925) (lf 136903761928345)) (node (node (lf 92919001325703) (lf 3277149) (lf 92919001325703) (lf 92919001325703)) (lf 88255274378863047984037892) (lf 869299194305118384) (lf 123709890896033)) (node (node (lf 1220629) (lf 86871619387416) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 128106595147913) (lf 139104127590573)) (node (node (lf 119307280507029) (lf 105564391079976) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447573) (lf 14027448521) (lf 3252619))) (node (node (node (lf 2483134469) (lf 3178813) (lf 2483134469) (lf 2483134469)) (node (lf 35736342749201) (lf 15033262176) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472861) (lf 53332555816989)) (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (lf 56628003282983) (lf 55530236715013) (lf 130307766132933)) (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 1695939) (lf 1071986469257216176)) (node (node (lf 7969822190145161560200) (lf 116560312827956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954128022) (lf 14295916691) (lf 3244301))) (node (node (node (lf 1543577607) (lf 3195205) (lf 1543577607) (lf 1543577607)) (node (lf 123705863954589) (lf 138555109113976) (lf 123705863954589) (lf 123705863954589)) (lf 1432179870104141854) (lf 139103053766813)) (node (node (lf 9961593105863934074886) (lf 3449251) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318121808009) (lf 7822338331541218279556) (lf 66527500738601)) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 14832771277) (lf 136904835801273)) (node (node (lf 51131384569883) (lf 12885778496) (lf 51131384569883) (lf 51131384569883)) (lf 101716973658265) (lf 990910679573217428) (lf 3162391))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7084274890716363292816) (lf 1564831) (lf 53332690001999)) (node (node (lf 7674638247921714299016) (lf 9663963152) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 876603) (lf 927851487757353094) (lf 1941739)) (node (node (lf 14429642899) (lf 136350046027806) (lf 14429642899) (lf 14429642899)) (lf 12953460881) (lf 14027448519) (lf 1711436585126035516)) (node (node (lf 121508719763613) (lf 1925187) (lf 121508719763613) (lf 121508719763613)) (lf 16845889723) (lf 119311441764505) (lf 3522845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105014166282391) (lf 15772319828) (lf 105014166282391) (lf 105014166282391)) (lf 95509714816837451367415836) (lf 9150593986187708924056)) (node (node (lf 92918464454789) (lf 3277151) (lf 92918464454789) (lf 92918464454789)) (lf 125905692598437) (lf 869298094524989600) (lf 123709823844512)) (node (node (lf 46732801122323) (lf 105563317338136) (lf 46732801122323) (lf 46732801122323)) (lf 11611185293) (lf 8560226109437932765320) (lf 1648378493627121710)) (node (node (lf 119307280507017) (lf 116559507521576) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163571348) (lf 123709085556937) (lf 3318163))) (node (node (node (lf 78582687194285503361908741) (lf 3162431) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 35736342732825) (lf 15301656676) (lf 35736342732825) (lf 35736342732825)) (lf 139100905906333) (lf 53332555767837)) (node (node (lf 95117487743109) (lf 3178861) (lf 95117487743109) (lf 95117487743109)) (lf 11342766215) (lf 97926681079912863791333380) (lf 1044961022799544484)) (node (node (lf 86321931657349) (lf 98966515908636) (lf 86321931657349) (lf 86321931657349)) (lf 11745419407) (lf 1053962173398220994) (lf 2056419)) (node (node (lf 10404224882845128286226) (lf 12080431156) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526453) (lf 1744981) (lf 3162383))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (lf 123705863954577) (lf 12953575611) (lf 139103322218701)) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (lf 6789194545579406164104) (lf 1630279) (lf 15638241481)) (node (node (lf 47830836387863) (lf 98966650126366) (lf 47830836387863) (lf 47830836387863)) (lf 97318524493969) (lf 13758931085) (lf 136904768684216)) (node (node (lf 85835946946058649289785356) (lf 13422362691) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 136902151184553) (lf 1761367) (lf 3375385))) (node (node (node (lf 40133852209159) (lf 3260753) (lf 40133852209159) (lf 40133852209159)) (lf 8265006124671490523280) (lf 35738356260897) (lf 1843297)) (node (node (lf 1204243) (lf 9664225296) (lf 1204243) (lf 1204243)) (lf 1925293) (lf 44535120453701) (lf 1941613)) (node (node (lf 14429642887) (lf 12885426211) (lf 14429642887) (lf 14429642887)) (lf 12148170899) (lf 13893165199) (lf 139105000063164)) (node (node (lf 8117414155484147122316) (lf 16912449603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026805) (lf 136903762043081) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 855771350710796430) (lf 125358687682646) (lf 855771350710796430) (lf 855771350710796430)) (lf 103916399665309) (lf 1558297154291458074)) (node (node (lf 110512261111941) (lf 3440993) (lf 110512261111941) (lf 110512261111941)) (lf 99517413499013) (lf 1630403) (lf 128658163130562)) (node (node (lf 29138736029701) (lf 116558433779736) (lf 29138736029701) (lf 29138736029701)) (lf 15906218125) (lf 647245) (lf 16040714415)) (node (node (lf 119307280490633) (lf 11275124776) (lf 119307280490633) (lf 119307280490633)) (lf 12819308723) (lf 123709085556881) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401632412) (lf 68725718556749)) (node (node (lf 112711552868493) (lf 3342701) (lf 112711552868493) (lf 112711552868493)) (lf 26940786663433) (lf 112713432342661) (lf 1908841)) (node (node (lf 117108257235077) (lf 109961632350236) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715618958) (lf 7315529805) (lf 1859763)) (node (node (lf 102815008792731) (lf 12885450816) (lf 102815008792731) (lf 102815008792731)) (lf 12953526441) (lf 186922681532436) (lf 3457297))) (node (node (node (lf 10134560903) (lf 3457353) (lf 10134560903) (lf 10134560903)) (lf 123705863938201) (lf 106115691307167) (lf 121510330736797)) (node (node (lf 927837190414786694) (lf 3441021) (lf 927837190414786694) (lf 927837190414786694)) (lf 8560118009301034123400) (lf 47833655336967) (lf 128108474212521)) (node (node (lf 118207768879251) (lf 109961766567966) (lf 118207768879251) (lf 118207768879251)) (lf 11879702673) (lf 8707854109071898083468) (lf 16980598971)) (node (node (lf 85837127663781805736230924) (lf 14362001475) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1531963) (lf 118761685926086) (lf 3490073))) (node (node (node (lf 40133852209157) (lf 3391829) (lf 40133852209157) (lf 40133852209157)) (lf 29140078370853) (lf 1441187619047702560) (lf 53332555735073)) (node (node (lf 10134659219) (lf 117657408552976) (lf 10134659219) (lf 10134659219)) (lf 3288703013) (lf 12101532530700077023300) (lf 13429788191944845393964)) (node (node (lf 10330320810210796666888) (lf 14362001443) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33538661720085) (lf 44535523123217) (lf 16779165886)) (node (node (lf 52228882915351) (lf 123158724870216) (lf 52228882915351) (lf 52228882915351)) (lf 68723570860061) (lf 136904298930389) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 53328528793629) (lf 136353804124246) (lf 53328528793629) (lf 53328528793629)) (lf 106115557138589) (lf 1126020867820241050)) (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (lf 810742502202318980) (lf 46734412161093) (lf 1603340847951945796)) (node (node (lf 46732801122309) (lf 10201382936) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 12175328519692063703106) (lf 16040927409)) (node (node (lf 7969714099905612644488) (lf 105565196386356) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416508055) (lf 15101206673) (lf 3358983))) (node (node (node (lf 13221666949) (lf 3506497) (lf 13221666949) (lf 13221666949)) (node (lf 53330676293649) (lf 16643981419) (lf 53330676293649) (lf 53330676293649)) (lf 35738356244511) (lf 139103322218715)) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (lf 10920940892388331929608) (lf 125908377247941) (lf 66527500755017)) (node (node (lf 117110136348821) (lf 125354795368476) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622097) (lf 5167947789) (lf 991319)) (node (node (lf 837756402579759250) (lf 117660629778496) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622825) (lf 121510599237829) (lf 3195157))) (node (node (node (lf 13355835527) (lf 3195211) (lf 13355835527) (lf 13355835527)) (lf 106113677861009) (lf 1564859) (lf 9298167940976811278492)) (node (node (lf 82209907356971112272592904) (lf 3383707) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 876589) (lf 118211393167559) (lf 136904835670185)) (node (node (lf 118207768879239) (lf 125354929586206) (lf 118207768879239) (lf 118207768879239)) (lf 12953460909) (lf 7449747535) (lf 68726792364093)) (node (node (lf 103914386186381) (lf 15301640259) (lf 103914386186381) (lf 103914386186381)) (lf 12819341499) (lf 118211594469526) (lf 3293467))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 40134926082057) (lf 40134926082057)) (lf 55528088969221) (lf 106115691421873) (lf 1585320401457250336)) (node (node (lf 10403111059) (lf 15771762704) (lf 10403111059) (lf 10403111059)) (lf 7315234853) (lf 12101532530700077006856) (lf 16980484301)) (node (node (lf 1261025489527685128) (lf 1925155) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136010772) (lf 53331750363153) (lf 3162371)) (node (node (lf 52231030431759) (lf 15772221512) (lf 52231030431759) (lf 52231030431759)) (lf 35738221912093) (lf 136903762026649) (lf 3424553))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 155653) (lf 155653)) (node (lf 86441664369572614550765582) (lf 125358553464916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723570810909) (lf 9150593986187843240136)) (node (node (lf 110511187370119) (lf 3293533) (lf 110511187370119) (lf 110511187370119)) (lf 88255274414894044026257412) (lf 869299194305118368) (lf 123709622460577)) (node (node (lf 15944596496403) (lf 10200834072) (lf 15944596496403) (lf 15944596496403)) (lf 11879686285) (lf 119310502109321) (lf 130307497500845)) (node (node (lf 88520954929289) (lf 11274838056) (lf 88520954929289) (lf 88520954929289)) (lf 101716973625493) (lf 15101206735) (lf 3260675))) (node (node (node (lf 4630618117) (lf 3195197) (lf 4630618117) (lf 4630618117)) (node (lf 53328528793617) (lf 15772418144) (lf 53328528793617) (lf 53328528793617)) (lf 103915996946589) (lf 68725718605909)) (node (node (lf 9887797121270329483268) (lf 3539301) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56627600613383) (lf 55531042086981) (lf 128108474179749)) (node (node (lf 99516339626131) (lf 86871887822876) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 1794255) (lf 130857723101360)) (node (node (lf 17044376608787) (lf 117659824472116) (lf 17044376608787) (lf 17044376608787)) (lf 101167016493206) (lf 14698602707) (lf 3260685))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (lf 88521357598865) (lf 1432179320012783646) (lf 123709890928845)) (node (node (lf 87420906365063) (lf 3473785) (lf 87420906365063) (lf 87420906365063)) (lf 101716168319113) (lf 8412634141899923931268) (lf 57731139051561)) (node (node (lf 17044108140563) (lf 138548935098396) (lf 17044108140563) (lf 17044108140563)) (lf 11215841098488869093392) (lf 15906513101) (lf 16712007896)) (node (node (lf 51129237020685) (lf 15772155968) (lf 51129237020685) (lf 51129237020685)) (lf 136901614280873) (lf 972894631594852500) (lf 3227927))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (lf 8264866511433774596240) (lf 12819226783) (lf 53332690001951)) (node (node (lf 7674638256168252850316) (lf 92368640737296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 10994736881380318609442) (lf 963880284776317062) (lf 1958123)) (node (node (lf 10671546503) (lf 138549069316126) (lf 10671546503) (lf 10671546503)) (lf 7084346957107568115856) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 6936696433977169445004) (lf 1597547) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16845856923) (lf 123709622509769) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 720663361889681550) (lf 136353669906516) (lf 720663361889681550) (lf 720663361889681550)) (lf 106115557187765) (lf 1794139)) (node (node (lf 110510650499205) (lf 3293535) (lf 110510650499205) (lf 110510650499205)) (lf 99517145063557) (lf 565315) (lf 123709823778976)) (node (node (lf 15944596496389) (lf 10201096216) (lf 15944596496389) (lf 15944596496389)) (lf 15906218149) (lf 8560262138234951729288) (lf 1958095)) (node (node (lf 88520954912905) (lf 117659019165736) (lf 88520954912905) (lf 88520954912905)) (lf 828761849185206420) (lf 14027432137) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3211583) (lf 9463472261) (lf 9463472261)) (node (lf 53328528777241) (lf 15301697636) (lf 53328528777241) (lf 53328528777241)) (lf 7084401006900703232156) (lf 68725987057741)) (node (node (lf 112709673787525) (lf 3195245) (lf 112709673787525) (lf 112709673787525)) (lf 11745419399) (lf 97926681115943859833552900) (lf 1062975421309026468)) (node (node (lf 99516339658901) (lf 105563585773596) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 1679437) (lf 2056403)) (node (node (lf 10404369013426366930962) (lf 12080472116) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12416622761) (lf 51132995510293) (lf 3244303))) (node (node (node (lf 4765048839) (lf 3342663) (lf 4765048839) (lf 4765048839)) (lf 123708011454623) (lf 12953575599) (lf 123709890863261)) (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (lf 8560118009301034123428) (lf 47834058006599) (lf 15638241449)) (node (node (lf 47830433718279) (lf 105563719991326) (lf 47830433718279) (lf 47830433718279)) (lf 11879702697) (lf 15906611405) (lf 136904768684216)) (node (node (lf 85837127537679366701088780) (lf 13423370312) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 136902151184537) (lf 1540282755446259734) (lf 3408153))) (node (node (node (lf 40134925950983) (lf 3293521) (lf 40134925950983) (lf 40134925950983)) (lf 303139) (lf 35738221944865) (lf 53332690051153)) (node (node (lf 1543675923) (lf 13087408144) (lf 1543675923) (lf 1543675923)) (lf 1532079) (lf 44535120453641) (lf 68726792429645)) (node (node (lf 7895918115861830975622) (lf 1597475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1532083) (lf 16040714383) (lf 139104999932092)) (node (node (lf 8117414157133615890572) (lf 16913031292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026781) (lf 119311441666201) (lf 3326245)))) (node (node (node (node (lf 1597575) (lf 3260721) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 14362132566) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 16846135515)) (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (lf 125906229502117) (lf 1728707) (lf 1876069)) (node (node (lf 46730922074117) (lf 117657945423896) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488437388) (lf 630851) (lf 16040960233)) (node (node (lf 119309428072601) (lf 11275165736) (lf 119309428072601) (lf 119309428072601)) (lf 12416606359) (lf 14027432081) (lf 3457285))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 35736342700049) (lf 876646) (lf 35736342700049) (lf 35736342700049)) (lf 9298010295745849426076) (lf 68725718556701)) (node (node (lf 112710479093893) (lf 3162479) (lf 112710479093893) (lf 112710479093893)) (lf 26940786647049) (lf 125908377215173) (lf 66527500755045)) (node (node (lf 117110136316053) (lf 116558702215196) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 5436448781) (lf 1728691)) (node (node (lf 120407194837147) (lf 13087801408) (lf 120407194837147) (lf 120407194837147)) (lf 12953526425) (lf 1531274456545656852) (lf 3490065))) (node (node (node (lf 11208302727) (lf 3490121) (lf 11208302727) (lf 11208302727)) (lf 106113677893777) (lf 12953575599) (lf 139103053717661)) (node (node (lf 927837191354310790) (lf 3473789) (lf 927837191354310790) (lf 927837191354310790)) (lf 8560118009301034107016) (lf 56629748359175) (lf 16712016073)) (node (node (lf 10671562903) (lf 116558836432926) (lf 10671562903) (lf 10671562903)) (lf 97318390276241) (lf 1695823) (lf 2056411)) (node (node (lf 88521223397525) (lf 14362894422) (lf 88521223397525) (lf 88521223397525)) (lf 4228358203) (lf 118761685926038) (lf 3522841))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 22541666230281) (lf 22541666230281)) (lf 55528357437477) (lf 11806208975238779502624) (lf 1585320401457348688)) (node (node (lf 10403094675) (lf 123154966773776) (lf 10403094675) (lf 10403094675)) (lf 4094042157) (lf 12101424440460528091144) (lf 16980484325)) (node (node (lf 10330320810210796666888) (lf 15033172003) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 169328817643556) (lf 53331750412305) (lf 2048190)) (node (node (lf 52231030431771) (lf 125357748158536) (lf 52231030431771) (lf 52231030431771)) (lf 35738221977645) (lf 123709622493337) (lf 3260711)))) (node (node (node (node (lf 1409359877) (lf 3473717) (lf 1409359877) (lf 1409359877)) (node (lf 18144022437905) (lf 138552827412566) (lf 18144022437905) (lf 18144022437905)) (lf 139101174472885) (lf 1810525)) (node (node (lf 6198790635083801870468) (lf 3391845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1026915284316102788) (lf 55530505183301) (lf 1603340847951945764)) (node (node (lf 83418980840616371454885892) (lf 10201423896) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288719375) (lf 1695949) (lf 15906709713)) (node (node (lf 7969822190145161576596) (lf 12080144436) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12013854871) (lf 8265082710607389065360) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3522881) (lf 13221798021) (lf 13221798021)) (node (lf 88521357631641) (lf 16644923512) (lf 88521357631641) (lf 88521357631641)) (lf 35738356146207) (lf 123709890977949)) (node (node (lf 17043571204103) (lf 3375481) (lf 17043571204103) (lf 17043571204103)) (lf 10920940892388331913224) (lf 117111747289221) (lf 66527500754985)) (node (node (lf 117110136283269) (lf 10469818396) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605737) (lf 7315628109) (lf 843863)) (node (node (lf 981886983818403986) (lf 123158187999296) (lf 981886983818403986) (lf 981886983818403986)) (lf 16711622809) (lf 121510599237781) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3244363) (lf 11208417415) (lf 11208417415)) (lf 123705863905425) (lf 12819325087) (lf 9298154428528259072156)) (node (node (lf 82209907429036952849072136) (lf 83572547584016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 385059) (lf 113812943986823) (lf 1117020815994978472)) (node (node (lf 14429659287) (lf 10604036126) (lf 14429659287) (lf 14429659287)) (lf 11879686289) (lf 5436465167) (lf 208915598770268)) (node (node (lf 121506572230797) (lf 15302418532) (lf 121506572230797) (lf 121506572230797)) (lf 12685107355) (lf 123709622509781) (lf 3391773))) (node (node (node (lf 84122371432583) (lf 3359063) (lf 84122371432583) (lf 84122371432583)) (lf 55528894341157) (lf 106115691389089) (lf 1585320401323032608)) (node (node (lf 12013723795) (lf 136349106503696) (lf 12013723795) (lf 12013723795)) (lf 7315365933) (lf 119310502125765) (lf 16980484269)) (node (node (lf 1261025489527668744) (lf 16643981347) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136010772) (lf 12396576851988690042896) (lf 3187075)) (node (node (lf 86440483642843358226989070) (lf 136352864600136) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 68723839311917) (lf 136904298930377) (lf 3457321))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 286725) (lf 286725)) (node (lf 88521357615255) (lf 14227914836) (lf 88521357615255) (lf 88521357615255)) (lf 68723570745373) (lf 8265118743802991411352)) (node (node (lf 110512261111943) (lf 3162463) (lf 110512261111943) (lf 110512261111943)) (lf 99517413531813) (lf 869299194305052832) (lf 123709823844560)) (node (node (lf 29138736029715) (lf 92369177608216) (lf 29138736029715) (lf 29138736029715)) (lf 15906250925) (lf 8560262142083443769540) (lf 139104127393965)) (node (node (lf 119307817394327) (lf 13087604776) (lf 119307817394327) (lf 119307817394327)) (lf 103915996881045) (lf 123709085573265) (lf 3285391))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 53330676293663) (lf 136354475212896) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971885) (lf 53332555767885)) (node (node (lf 9887797121271134789636) (lf 3359079) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10847144907794593103878) (lf 55531042021381) (lf 1062977070778040516)) (node (node (lf 117108525670547) (lf 10469269532) (lf 117108525670547) (lf 117108525670547)) (lf 11879702671) (lf 1925327) (lf 130857454665904)) (node (node (lf 32437673631771) (lf 123157382692916) (lf 32437673631771) (lf 32437673631771)) (lf 104465954029718) (lf 14430134419) (lf 3293453))) (node (node (node (lf 1543626759) (lf 3293509) (lf 1543626759) (lf 1543626759)) (lf 106113677910169) (lf 12953575611) (lf 139103322218709)) (node (node (lf 96216999387271) (lf 3506553) (lf 96216999387271) (lf 96216999387271)) (lf 128105521160357) (lf 8412670170696942895236) (lf 66527500509225)) (node (node (lf 47830433718291) (lf 10603487262) (lf 47830433718291) (lf 47830433718291)) (lf 11215908654132681342992) (lf 14832738501) (lf 16712007864)) (node (node (lf 51131384569877) (lf 136352327729216) (lf 51131384569877) (lf 51131384569877)) (lf 136901614280857) (lf 990909030104334484) (lf 3277079))) (node (node (node (lf 22541129293831) (lf 3211601) (lf 22541129293831) (lf 22541129293831)) (lf 8265006124671624773784) (lf 1581121) (lf 53332689936415)) (node (node (lf 7674638256168252850312) (lf 98965710602256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433773) (lf 963883583311200390) (lf 1925347)) (node (node (lf 118208171532423) (lf 11274616867) (lf 118208171532423) (lf 118208171532423)) (lf 1482931) (lf 14027448463) (lf 139105067049149)) (node (node (lf 8117288054694580748428) (lf 16643981379) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227824150620029082) (lf 136904298930391) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 855771900802187414) (lf 138552693194836) (lf 855771900802187414) (lf 855771900802187414)) (lf 106115557187741) (lf 6376104027)) (node (node (lf 92919001325701) (lf 3318163) (lf 92919001325701) (lf 92919001325701)) (lf 125906229469349) (lf 581699) (lf 123709555343520)) (node (node (lf 29139004497941) (lf 13087473688) (lf 29139004497941) (lf 29139004497941)) (lf 12684992653) (lf 8560262142083443769480) (lf 1958063)) (node (node (lf 101715631349909) (lf 123156577386536) (lf 101715631349909) (lf 101715631349909)) (lf 846776247694688404) (lf 114912724066449) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3244351) (lf 10000343173) (lf 10000343173)) (node (lf 35736342732817) (lf 15772450916) (lf 35736342732817) (lf 35736342732817)) (lf 9298023808194401697964) (lf 53332555702301)) (node (node (lf 95118293082253) (lf 3244397) (lf 95118293082253) (lf 95118293082253)) (lf 95668787273862) (lf 117111747322053) (lf 1062977070777794724)) (node (node (lf 117108525703317) (lf 10469531676) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 5436448837) (lf 2056371)) (node (node (lf 10404369013426501148690) (lf 136351522422836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12416622745) (lf 186923151433796) (lf 3260687))) (node (node (node (lf 79187223900077411688054791) (lf 3408201) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88521223381137) (lf 12953575583) (lf 139103322218653)) (node (node (lf 113811198713999) (lf 3391869) (lf 113811198713999) (lf 113811198713999)) (lf 8560081976655523119240) (lf 56630151028807) (lf 136904835899593)) (node (node (lf 10256777031044682629126) (lf 10603749406) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 106114751783057) (lf 14832738445) (lf 2072827)) (node (node (lf 85837127663781805736280084) (lf 14227767363) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 119311441649815) (lf 3424537))) (node (node (node (lf 13745036271621) (lf 3342673) (lf 13745036271621) (lf 13745036271621)) (lf 319523) (lf 11806208975238779502624) (lf 53332690051105)) (node (node (lf 1812111379) (lf 109960827043856) (lf 1812111379) (lf 1812111379)) (lf 128655344124076) (lf 57729796874309) (lf 68726792429613)) (node (node (lf 1253401) (lf 13422362659) (lf 1253401) (lf 1253401)) (lf 1466515) (lf 1712209) (lf 139104060407996)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (lf 68723839311931) (lf 136903762043033) (lf 3162407)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 18144022470673) (lf 14362173526) (lf 18144022470673) (lf 18144022470673)) (lf 139100906021021) (lf 14832853147)) (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (lf 125905692565637) (lf 1859779) (lf 59930430971973)) (node (node (lf 46732801155093) (lf 123155503644696) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 745549) (lf 16040960209)) (node (node (lf 119309428007049) (lf 136350717116456) (lf 119309428007049) (lf 119309428007049)) (lf 12819308711) (lf 15101206729) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 53328528744465) (lf 16643981414) (lf 53328528744465) (lf 53328528744465)) (lf 9298023808193998979228) (lf 105181121517887267174711324)) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331929636) (lf 117111478853765) (lf 57731273498697)) (node (node (lf 99516339626117) (lf 117658213859356) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622121) (lf 6241755205) (lf 137454121795762)) (node (node (lf 120407060603027) (lf 109964048269376) (lf 120407060603027) (lf 120407060603027)) (lf 16711688377) (lf 1531274456545656852) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3539273) (lf 13355786375) (lf 13355786375)) (lf 123705863938193) (lf 12953575583) (lf 139103053652125)) (node (node (lf 44531361882121) (lf 3506557) (lf 44531361882121) (lf 44531361882121)) (lf 385069) (lf 98530627489893313900199942) (lf 16712016041)) (node (node (lf 118208171548823) (lf 117658348077086) (lf 118208171548823) (lf 118208171548823)) (lf 11879686313) (lf 5436465223) (lf 2056379)) (node (node (lf 103914654638235) (lf 15033172035) (lf 103914654638235) (lf 103914654638235)) (lf 4094124059) (lf 972895731106496662) (lf 3244315))) (node (node (node (lf 40133852274697) (lf 3473749) (lf 40133852274697) (lf 40133852274697)) (lf 29139809902597) (lf 1441187619047604256) (lf 12986944728738600452128)) (node (node (lf 12013707411) (lf 125353990062096) (lf 12013707411) (lf 12013707411)) (lf 3288702989) (lf 12101532526851584983048) (lf 15906676941)) (node (node (lf 1261025489527685140) (lf 15301640227) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 169328817643540) (lf 53331750395977) (lf 1949886)) (node (node (lf 52228882882575) (lf 13422608456) (lf 52228882882575) (lf 52228882882575)) (lf 35738221977629) (lf 136903762026697) (lf 3326247)))) (node (node (node (node (lf 2483101701) (lf 3506485) (lf 2483101701) (lf 2483101701)) (node (lf 35736342749209) (lf 125359358771296) (lf 35736342749209) (lf 35736342749209)) (lf 106115557073053) (lf 53332555817045)) (node (node (lf 7379382255801213173892) (lf 3424613) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1026919682362613892) (lf 55531042054213) (lf 1603338648727093284)) (node (node (lf 86321931657363) (lf 15771828248) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 1679555) (lf 130857723298000)) (node (node (lf 7969822186296669536392) (lf 13087703092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819161239) (lf 14430150867) (lf 3178765))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88521357631633) (lf 16912449643) (lf 88521357631633) (lf 88521357631633)) (lf 1432179870104240174) (lf 139103053766869)) (node (node (lf 25840603766799) (lf 3408249) (lf 25840603766799) (lf 25840603766799)) (lf 92919941079177) (lf 125907840311429) (lf 57731273269289)) (node (node (lf 6641530511650192507012) (lf 10469859356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 26941055115281) (lf 7315496973) (lf 2039929)) (node (node (lf 981886983952621714) (lf 125357211287616) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288703145) (lf 121510330671253) (lf 3293461))) (node (node (node (lf 13355901063) (lf 3260747) (lf 13355901063) (lf 13355901063)) (lf 123708011454617) (lf 12819226783) (lf 53332690034775)) (node (node (lf 6493974569610265067656) (lf 85771570872336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 483375) (lf 118210990497927) (lf 893035)) (node (node (lf 10671546515) (lf 10604077086) (lf 10671546515) (lf 10671546515)) (lf 12953460905) (lf 6375989319) (lf 208915598770236)) (node (node (lf 88521223348365) (lf 835651) (lf 88521223348365) (lf 88521223348365)) (lf 16845873339) (lf 119311441764553) (lf 3440925))) (node (node (node (lf 92918464454791) (lf 3391835) (lf 92918464454791) (lf 92918464454791)) (lf 55528894275589) (lf 106115557171361) (lf 123709890961617)) (node (node (lf 14161207443) (lf 138548129792016) (lf 14161207443) (lf 14161207443)) (lf 7315234829) (lf 110514274869385) (lf 15906480301)) (node (node (lf 88520954929301) (lf 16912449571) (lf 88520954929301) (lf 88520954929301)) (lf 99517816152213) (lf 12396644407632502292496) (lf 3195139)) (node (node (lf 86441664234464075638292494) (lf 138551887888456) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 68723839311901) (lf 123709622395033) (lf 3506473))))) (node (node (node (node (node (lf 286727) (lf 3260715) (lf 286727) (lf 286727)) (node (lf 105014166282395) (lf 14227955796) (lf 105014166282395) (lf 105014166282395)) (lf 95507501207548606221221916) (lf 9150562459341049888920)) (node (node (lf 84122371432581) (lf 3211615) (lf 84122371432581) (lf 84122371432581)) (lf 95119098552453) (lf 869299194036617376) (lf 1013430876934635680)) (node (node (lf 46730922074131) (lf 98966247473176) (lf 46730922074131) (lf 46730922074131)) (lf 12684992677) (lf 7969930299079227113608) (lf 9298226494919463764140)) (node (node (lf 101715094462601) (lf 109962437656616) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163571364) (lf 14027448465) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3309885) (lf 4630683653) (lf 4630683653)) (node (lf 18143888220177) (lf 138553498501216) (lf 18143888220177) (lf 18143888220177)) (lf 139100905971869) (lf 68725987057749)) (node (node (lf 86321394720901) (lf 3408231) (lf 86321394720901) (lf 86321394720901)) (lf 11745435815) (lf 97926090784102505085681668) (lf 1062977070778040484)) (node (node (lf 117110136283283) (lf 92369446043676) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 1794243) (lf 129757943038128)) (node (node (lf 50029859676187) (lf 125356405981236) (lf 50029859676187) (lf 50029859676187)) (lf 104465551376534) (lf 14698569875) (lf 3326221))) (node (node (node (lf 2617434119) (lf 3342661) (lf 2617434119) (lf 2617434119)) (lf 106113677910161) (lf 106115691405471) (lf 123709890928797)) (node (node (lf 113809185431687) (lf 3539321) (lf 113809185431687) (lf 113809185431687)) (lf 128105521160329) (lf 8412670172895966150788) (lf 16712016101)) (node (node (lf 17044108140551) (lf 92369580261406) (lf 17044108140551) (lf 17044108140551)) (lf 106114751783081) (lf 15906480325) (lf 16711876792)) (node (node (lf 51131384569869) (lf 138551351017536) (lf 51131384569869) (lf 51131384569869)) (lf 106115288604825) (lf 990910679573102740) (lf 3293463))) (node (node (node (lf 22541666164743) (lf 3244369) (lf 22541666164743) (lf 22541666164743)) (lf 8265006124671624773776) (lf 35738356260913) (lf 12913148743045081579550)) (node (node (lf 7674638256168252833928) (lf 105562780467216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532077) (lf 1646665) (lf 2056427)) (node (node (lf 14429708439) (lf 12080021539) (lf 14429708439) (lf 14429708439)) (lf 12550840499) (lf 16040714439) (lf 139105000063196)) (node (node (lf 8117414157133615939732) (lf 16644595832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 123709622509721) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 855771900802154638) (lf 123159664394326) (lf 855771900802154638) (lf 855771900802154638)) (lf 139101174472891) (lf 6376087579)) (node (node (lf 110511187370117) (lf 3408225) (lf 110511187370117) (lf 110511187370117)) (lf 125905424130181) (lf 1614019) (lf 1013430876934635680)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (lf 15906349229) (lf 8560262142083443753096) (lf 16040714415)) (node (node (lf 119307817394325) (lf 125355600674856) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163456660) (lf 15101206733) (lf 3416479))) (node (node (node (lf 11074084997) (lf 3277119) (lf 11074084997) (lf 11074084997)) (node (lf 53328528777233) (lf 136354743648356) (lf 53328528777233) (lf 53328528777233)) (lf 9298023808194401697948) (lf 68725987057693)) (node (node (lf 112710479126669) (lf 3309933) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 125907840344261) (lf 13208364209916567142438)) (node (node (lf 99516071190661) (lf 13087506460) (lf 99516071190661) (lf 99516071190661)) (lf 16040452239) (lf 6241787981) (lf 1859795)) (node (node (lf 87421711769747) (lf 138550545711156) (lf 87421711769747) (lf 87421711769747)) (lf 16711622837) (lf 186923151433748) (lf 3408145))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (lf 106113677893785) (lf 1581247) (lf 139103053717709)) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (lf 8560118005452542083208) (lf 56630687899719) (lf 136904835899561)) (node (node (lf 10268893331) (lf 13087522846) (lf 10268893331) (lf 10268893331)) (lf 12953460911) (lf 15906480269) (lf 16980599003)) (node (node (lf 85837127663781805736280076) (lf 14228676692) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9150449853405299277976) (lf 118211661586583) (lf 3473689))) (node (node (node (lf 22541666164741) (lf 3375445) (lf 22541666164741) (lf 22541666164741)) (lf 1351717) (lf 1441187619047702576) (lf 53332689952801)) (node (node (lf 1812127763) (lf 116557896908816) (lf 1812127763) (lf 1812127763)) (lf 1417261) (lf 44535120437257) (lf 13429720636300764741676)) (node (node (lf 18143619751945) (lf 14227767331) (lf 18143619751945) (lf 18143619751945)) (lf 1482805) (lf 53331750412361) (lf 2048238)) (node (node (lf 34636696870935) (lf 117661166649416) (lf 34636696870935) (lf 34636696870935)) (lf 68723570860085) (lf 123709622493385) (lf 3211559)))) (node (node (node (node (lf 106662426886276) (lf 3391797) (lf 106662426886276) (lf 106662426886276)) (node (lf 35736342749213) (lf 15772336214) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138605) (lf 16846119067)) (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (lf 125906229436549) (lf 1613893) (lf 59930162274341)) (node (node (lf 46732801187861) (lf 125354526933016) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 745551) (lf 16040960177)) (node (node (lf 6789122479188201341064) (lf 138549740404776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308695) (lf 14027399313) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3473729) (lf 11074183301) (lf 11074183301)) (node (lf 53330676293657) (lf 16912449638) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 123709890978005)) (node (node (lf 918828892453707908) (lf 3482023) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940888539839889416) (lf 125907571875973) (lf 57731273498665)) (node (node (lf 117108525670533) (lf 123155772080156) (lf 117108525670533) (lf 117108525670533)) (lf 26941189333009) (lf 7315497029) (lf 991335)) (node (node (lf 120409073885339) (lf 116561118134336) (lf 120409073885339) (lf 120409073885339)) (lf 12416524441) (lf 119311307530389) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (lf 123708011454621) (lf 12819325087) (lf 9298167940976811344076)) (node (node (lf 44533509398541) (lf 3539325) (lf 44533509398541) (lf 44533509398541)) (lf 483373) (lf 98531217821735768159698950) (lf 15638012073)) (node (node (lf 10268893319) (lf 123155906297886) (lf 10268893319) (lf 10268893319)) (lf 106114751766673) (lf 6376005711) (lf 2072701)) (node (node (lf 121506572230805) (lf 15033983072) (lf 121506572230805) (lf 121506572230805)) (lf 4228341787) (lf 118761685827734) (lf 3277083))) (node (node (node (lf 40134926016521) (lf 3490133) (lf 40134926016521) (lf 40134926016521)) (lf 55528894308389) (lf 1441187618913386528) (lf 1585320401457348640)) (node (node (lf 14161191059) (lf 9664512016) (lf 14161191059) (lf 14161191059)) (lf 7315267629) (lf 12101532530700077023240) (lf 15906676909)) (node (node (lf 1261021641035644936) (lf 835619) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 169328347742228) (lf 53331750395921) (lf 16779165886)) (node (node (lf 52231030431767) (lf 13422649416) (lf 52231030431767) (lf 52231030431767)) (lf 68723839311925) (lf 119311307448473) (lf 3408169)))) (node (node (node (node (lf 1409392645) (lf 3522869) (lf 1409392645) (lf 1409392645)) (node (lf 53328528793625) (lf 15033221216) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472877) (lf 68725987057755)) (node (node (lf 7379454317793297612932) (lf 3457381) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1368103) (lf 46734143692805) (lf 13134568226422339960868)) (node (node (lf 99516071190675) (lf 136349643374616) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 1794253) (lf 130857723297968)) (node (node (lf 7969822190145161576584) (lf 109963242962996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954128038) (lf 14698586323) (lf 3195149))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 106113677910173) (lf 16913358972) (lf 106113677910173) (lf 106113677910173)) (lf 1432179870104240158) (lf 121510733455517)) (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (lf 128104447402149) (lf 125908377182341) (lf 66527500738633)) (node (node (lf 7822122132367603810436) (lf 15771861020) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605713) (lf 14027432133) (lf 25233924200)) (node (node (lf 1286173) (lf 12885737536) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 990910679573217476) (lf 3326229))) (node (node (node (lf 13356032135) (lf 3293515) (lf 13356032135) (lf 13356032135)) (lf 123708011454609) (lf 1564847) (lf 53332690034719)) (node (node (lf 7674566190327676371080) (lf 86871082516496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 876591) (lf 118211393151111) (lf 909419)) (node (node (lf 118208171532435) (lf 15771877406) (lf 118208171532435) (lf 118208171532435)) (lf 11879653521) (lf 6375989263) (lf 208915598639164)) (node (node (lf 103914654638229) (lf 1597542) (lf 103914654638229) (lf 103914654638229)) (lf 12819325083) (lf 136903762043093) (lf 3490077))) (node (node (node (lf 110510650499207) (lf 3244381) (lf 110510650499207) (lf 110510650499207)) (lf 88253503491431971867082756) (lf 7121298999747529801888) (lf 123709890961569)) (node (node (lf 7748434236364146507923) (lf 85772107743256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686309) (lf 114912455614601) (lf 139104127590605)) (node (node (lf 84122774184073) (lf 98967321215016) (lf 84122774184073) (lf 84122774184073)) (lf 103916265447589) (lf 123709085573321) (lf 3227907)) (node (node (lf 86441664369572614550798358) (lf 117661971955796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33538661785629) (lf 136904298930329) (lf 3522857))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290e3e688c11121 0x4d41488423071d 0x291e1b283a0948b 0x292609a828b071d) (w 0x292e224845305d9 0x172a44dc8cf1135 0x5e43e4879b10f6 0x198c2e5479b8cc6)) (q (w 0x293608a83748b97 0x233243dc8d910f5 0x29464478a4f919e 0x130a529c72b0edd) (w 0x16fc2e086f30072 0x29562cf874f0ece 0x3ce0e980f30371 0x7940f583db0379))) (q (q (w 0x296643d87c894af 0x296e3b3872b0b81 0x174a52ec74d0ecd 0x13642eb4a5f82aa) (w 0x4ec25a85c294c3 0xdd2532c72b14c7 0x5242e54a67821a 0x1fce45a87f28b97)) (q (w 0x269a534ca5d135d 0xbb2535c9af0de6 0x27b2223c44708a2 0x282a228c5f90c02) (w 0x114622889fb0bee 0x247c48785f51221 0x17fc4f8445188a2 0x17f44fd4a6d8c02)))) (q (q (q (w 0x2452536ca6d144a 0x29b448f890f0bf6 0x1f6e46787da94db 0x1702537c74d0ed5) (w 0x23043ee4a718266 0x233c41947dd9032 0x29d6465885894e7 0x29ba53bc5950d09)) (q (w 0x17dc5004a798836 0x17cc4f64a7b93e2 0x206253dca7b0bfa 0x137403048199182) (w 0x29fe23083a494fb 0xe8236cc6d90e95 0x233c4384a8188c2 0x1a92542c88f1507))) (q (q (w 0x1b443524a878de6 0xecc1db89809513 0x24141d889089517 0x225c44a4a8b9516) (w 0x205a546c839112b 0x205c1bb4a8f94e6 0x2a4e46088729523 0x1da254ac4ad0b7d)) (q (w 0x13742eb4a978e9a 0x1e163c287ac9533 0xdea3d6c6b31439 0x2a6e23688351032) (w 0xbb254ec6d30e95 0x4cc4994a9f850a 0x12b42e34aa19252 0x2a9611d820a9547))))) (q (q (q (q (w 0x1f1a553c6f30ed9 0x1e543ef47898f12 0x2024446885e8f2b 0xbb23e3c2e30a32) (w 0x27ea3efc6e30e1a 0xda41c44aa98e8e 0x137400b4aab824e 0x2abe142838e955b)) (q (w 0x1daa558c41b0ed5 0x72c0e4861b07ce 0xb8c3c6880a8393 0x2ace2ce85c09017) (w 0xbb255ac4270ed5 0x2ade22c845f0df6 0x1f0a55cc75105d9 0x4b44d047c39172))) (q (q (w 0x1702550caa10256 0xd941c44abb8ca6 0xeb41db897e957b 0x142c29f850c957f) (w 0x2b0e17f82ec9583 0x5a562c8cf102d 0x1be43b649e793ce 0x2072564c655158f)) (q (w 0x2b3643b8acb912e 0x2862567c5b106ee 0x27ba568c5eb0c02 0x2b4656889fb0bda) (w 0x2b4e44f88b710e9 0x171a56aca850cf5 0x2b5e2568651024a 0xe2256cc74d1569)))) (q (q (q (w 0x11641764adb884e 0x2b7e547847695bb 0x21da56acad50b69 0x189c4904ae1912e) (w 0x2ab62488aac95c7 0x22fa572c35d05a5 0x2ba641a8ae79182 0xe8a452c8d91149)) (q (w 0x1d3c30c4aeb8e66 0x2bbe324868495db 0x2ad2404c80905c5 0x6d430c4af18c9a) (w 0x253c00b4af38b4e 0x2bd631781d0929f 0x122256dc36515b5 0x234257bc24f0842))) (q (q (w 0x2be61ba88199032 0x18bc2018afb8ebe 0x23044684afd821a 0x2c0640c875e95ff) (w 0x184c39a4b0386f6 0x2c1e3288aa2960b 0x11da584c0950331 0x170a585c3330426)) (q (w 0xebc4834b0d897e 0xeec4884b0f8776 0xc9c190847e9623 0x29ce53988cc9627) (w 0x233c3fb4b1588e2 0x206640c8372962f 0x20d258cc1290341 0x1aa258dc7f91182)))))) (q (q (q (q (q (w 0x162c2874b1d8966 0x1d7c0808af8963f 0x8944804b218b82 0x213e460884e9647) (w 0x2c9e27b8b259122 0x1d343b74b298cf2 0x2cb603b88da9657 0x2014597c8b90efd)) (q (w 0x10941764b318012 0x1fe646087f89667 0x216a209c4131665 0x2cbe28c8009165e) (w 0x23363c788cd0ebd 0x19ec528ca510ebd 0x2a7e54f838a9667 0x213259ac3650715))) (q (q (w 0x16b259bc871119e 0x190430c4a85950a 0x2bc06f4b398366 0x105421482ec9677) (w 0x2cf613b869c882b 0x215a3c5c78d0f15 0x1e3628c879d1192 0x2cfe3c788710b59)) (q (w 0xc1c1764b41909a 0x291c1c5838908ae 0xdac39a4b4386ca 0x2d1e0918ada968b) (w 0x2b6a5a4c2770569 0x1d3c39a4adb826a 0x18a408b85ae9697 0x1e4443985ac969b)))) (q (q (q (w 0x1d7c439c8d10f23 0x9dc361869c969f 0x21ce24e887296a3 0x26d25a9c4450905) (w 0x1a925aac9bd093a 0x2c543af4b578dea 0x2d665478470962b 0x294433b4b5b86ea)) (q (w 0x1c94182871c94a3 0x2d7e2ef874296bb 0x2d7638e8b5d0e0d 0x1d725b0c75505d9) (w 0x2d8e1fb847714e6 0x214a3cdc1490f35 0x1e5c3e94853912e 0x111a5b2c17b0fa7))) (q (q (w 0x8fc2448487083a 0x2da60a0817896cf 0x24a25b5c49d0b59 0x2a4c4684b6d821e) (w 0xfdc5808a4c96df 0x2dce57085ae96e3 0x2dde3af8b7591aa 0x2de608a862707ee)) (q (w 0x1dfe3c0877f0011 0x20723c0c3f715f5 0x2dee1bb8b7396e6 0x16d415b8b1710e1) (w 0x120258bc49d0d86 0x1d125bec3270642 0x150c3834b7f876a 0x1d125c0c71f0e4a))))) (q (q (q (q (w 0x1b0c27a4b83875e 0x1b0c5a084f4970b 0x1ba43ad4b4180f2 0x2e260d8820c970f) (w 0x5e25c5c3e70ebd 0x1e45c24b8d80e6 0x267c24e89a6970b 0x2e4631385ac971f)) (q (w 0x11d25c9c5370eb5 0x1e44984b958666 0x4042da4b97924e 0x2e6e1b283869733) (w 0xdda3ffc7970ffd 0x6c41764b9d822a 0x1e5e3cb881e973f 0x2e6a598cb3105c5))) (q (q (w 0xebc59a4ba18526 0x2e96592867a9747 0x2e9e4c08b7112fd 0x1d6a402c80505c5) (w 0x1e427a4b7596ea 0x216e42d85189753 0xbb25d5c40b05d9 0x24ac5d6c4230822)) (q (w 0xf7454f4baf9386 0x13c254fc6e70e5a 0x2d125d8c67b164a 0x6cc30c4b458ea2) (w 0x18c0bd4bb38ea6 0x2ede37986a6976b 0x205c5dcc8cf0f95 0x2ef644d884c9777)))) (q (q (q (w 0xe225dfc89b0fed 0xbc04f4bc1806e 0x2f1618383889787 0x1f3c428c8b710a1) (w 0x2db608a8b6c978f 0x5ea5e4c0ad0625 0xebc5cd4bcb978e 0x2f3e41a8474979b)) (q (w 0x2f4603c807511c5 0x5ec5e9ca430cf5 0x2f5e1d78a4697ab 0x24aa5ecc7010d4d) (w 0x1f2a5edc2370456 0x18942d64bdd9506 0x1dec3bc800897bf 0x5ec5dc8a908ef3))) (q (q (w 0x21c42d7477b84ee 0x22dc3fd48718f1e 0x2f5a548c7cf0ff7 0x2d825dcc141086e) (w 0x2f740ba4b618dce 0x2f742d74be18b5e 0x2e761358b9c97c7 0x1e6a5f2c8cd1065)) (q (w 0x23043e6479b843e 0x5d25f3c8350f9b 0x1d343b84be98202 0x2fb61da89b897d7) (w 0x5e25f7c4bf0d51 0x2fc603c847717ce 0x1dda5f9c07902f1 0x4440bd4bf588c2))))))) (q (q (q (q (q (q (w 0x9dc36182b697ef 0x2fee05680e297f3 0x1e3e3c7881706e9 0x1f4440bcacb06e9) (w 0x2f1e5e381789597 0x171a5fec35b01c5 0x1e44a34bff897e 0x1e45fc4c0192a2)) (q (w 0x16841b687349807 0x4940d780fe980b 0x302640e8374980f 0x1d22605ca8d0cf5) (w 0x6cc0f34c0d8bf2 0x100c08b8afa83cf 0x2d665ac8372981f 0x3032608c59d0ba5))) (q (q (w 0xeec3a44c138776 0x21da60bc5ed182b 0x100c5a68117102e 0x146453a8886902f) (w 0xca406e48778cce 0x10b61ed842c94eb 0x30663aa84590eed 0x11da068c32901a1)) (q (w 0x5b45874c1b8682 0x17b460fc749183b 0x2eae20b8baa9843 0x10d2611c3070861) (w 0x1a2a217c42f05ce 0x170a21ac61b0426 0x8a423b4c258b3a 0x18cc6074c2787fa)))) (q (q (q (w 0xeec0a983a0981f 0x20f440f83769853 0x2dde3198b76903f 0x30ae39285430e3d) (w 0x34a616c5df0e91 0x1e415c4c2f8652 0x30ce31985ae9863 0x1d1a61ac6c70e89)) (q (w 0x1cc43554c378bca 0x296652c81729873 0x39261dc34f090d 0x2f740b94c3d8192) (w 0xd64389831282e7 0x31062f88746987f 0x310e006800b02d5 0xa7414d83071579))) (q (q (w 0x2cdc27c4abd9886 0x311657f889c966f 0x2f045e64c478eba 0x168c2e84bc186ca) (w 0x312e2d285d49893 0x12742d84c4d82c2 0x31460b089e6989f 0x23b2629c44f0ee5)) (q (w 0x2eaa62ac07900e6 0xbb262bc41b147e 0xbb2206c40d083a 0x2a044a54c5986b2) (w 0x2106465884098b7 0x52462d4c5d90ca 0xa6c1c34c5b8282 0xe8a62fc2e706ce))))) (q (q (q (q (w 0x143a630c05d00be 0x17ec54e4c638b2a 0xe8419382ac98cb 0x67a633c73315d6) (w 0xbc1c54c6980a6 0xde2635c12f0342 0x31b608b83798806 0x121c244844b0819)) (q (w 0xbb42068b5298df 0x2d4e6378359069e 0x2272638c34f1755 0x311434d489d9182) (w 0x230637682730ec2 0x732639c8971141 0x8c0514c75834e 0x12241ac84468047))) (q (q (w 0x160c3464c778906 0x163c325868e98f3 0x31f631d868898f7 0xab263fc6d313d9) (w 0xe7c1d0832102ae 0x2c660478b189903 0x31b23b0cc450ec1 0x5041d14c459036)) (q (w 0x22dc44f4c6d853e 0x67c016819a9907 0xe241ec8c22990b 0xc842434c238716) (w 0x11142258c58990f 0x2d4262cc4830912 0x127462288b7113e 0x2bfc45f489f84ee)))) (q (q (q (w 0x6c41f248bf8ebe 0x3116227839e95ff 0x27d2644c5db1821 0x1da2645c6c50d76) (w 0x179c0cf4c8d8de6 0x2b0e1918ac2991f 0x1d6a648c1330b85 0x1dc25b7c5ad16de)) (q (w 0x16543924c938e52 0x1e2c0044c958d92 0x325e03b84f88f17 0x321e2258c87073d) (w 0x1224243844b1755 0x326e064820e9933 0xab264ec0c301c9 0x117c56e4c9f8e1a))) (q (q (w 0x3286175843095bb 0xe7a651c2970715 0x117c3b88ca58656 0xc9c1d14ca78e9a) (w 0xbb4193c365148e 0x2f141c54ca98ea2 0x20ee41e883a978b 0xca41074cab88e6)) (q (w 0x32be19083a4995b 0x291a658cadd148d 0x329c2094cb3889e 0x2d843b84cb586ca) (w 0x31ce63987d0996f 0x3720b9c1730b69 0x1cd265cc05300ae 0x2c09f40f781ee)))))) (q (q (q (q (q (w 0x16c1cf4cbb8022 0x32fe32285c0997b 0x103c176844b1875 0x103c1764c3b883e) (w 0x45c619440f883e 0xb9417584329983 0x330e39687708867 0x32be2258caf090d)) (q (w 0x170a0f7c1ef0399 0x20f43f24cc58062 0x331e57484748fcb 0x1dd43b9870d16c1) (w 0x28dc1fe893a9993 0xd940a98a809997 0x32646388c58999b 0x326639486aa98e3))) (q (q (w 0x116c3b94ccf8ece 0x28c2668cb6105da 0xa6a669c9fd093a 0x30ba66ac0330612) (w 0x15c0684c2f80ae 0x139624884e481a3 0x1a42270c49109c1 0x123c2634691892a)) (q (w 0x130624784c0898f 0x1312261c48f0985 0x178c53044c5891e 0x138e24884e294c3) (w 0x32ca383c6e10e0d 0xeb46664cb38752 0x1bc636e86f0999b 0xa92377c6dd0ddd)))) (q (q (q (w 0x122c25542a584da 0x12a624584a88957 0x135a26ac48d09a9 0x9ac13f44d7891a) (w 0x1b7e36f870884ff 0xa02253c48b094d 0x9ac141428184d6 0x1c262f18a988507)) (q (w 0x2f0266bc1651531 0xefc3a34bc1875e 0x29562938a5499b3 0x225a1c3271685) (w 0x1df400447878f0e 0x263c180088efb 0x132014c7930051 0x2004171404d8f32))) (q (q (w 0x1e4e40182e28f07 0x1462171c80705c5 0x216428c479990ae 0x200e42e85189003) (w 0x1462403c85f0a31 0x21f4308451990c2 0x1f8e46c87e28c23 0x1842026c8d90099)) (q (w 0x22dc3d84611919e 0xa645b80288f63 0x1f423d9c8970f65 0x20f43f047d1912e) (w 0x1ed641e87b48fc3 0x1ea2414c8c91051 0x23243e047a99192 0x1fb646487ec8f83))))) (q (q (q (q (w 0x221241ec8c91091 0x232445948499192 0x1e0e464878290af 0x1e7a3ccc8c90f31) (w 0x232c3dc479f9196 0x208e46588228f73 0x1df242cc8cb1155 0x232c3c9477d9196)) (q (w 0x200646588008f27 0x1fc23f4c8b90fd1 0x22e442147f19172 0x1e8e45a87a29087) (w 0x21a2409c8b51025 0x22d4004485d916a 0xb8e45a82e28013 0x1e92401c8b51005))) (q (q (w 0x22343de47a5911a 0x1f6644687d88f7b 0x21aa422c88d1089 0x2234441485f911a) (w 0x21a6446888a90c3 0x201a3c3c88d0f0d 0x20c43f54807911a 0x1fd641887f48fd7)) (q (w 0x1e9a3dfc8310f7d 0x148400b47a79062 0x124e24980168a43 0x5a247c48f002d) (w 0x278c00b483192d6 0x1246248801690d7 0x5a24ac495002d 0x149c00b451d8a3a)))) (q (q (q (w 0x21f64c280168a4f 0x5a441c9db002d 0x273c00b48859396 0x22364d980169117) (w 0x5a44bc9eb002d 0x277c00b48ab93a6 0x22d648680169167 0x5a45bc9d7002d)) (q (w 0x23ac00b48b9933a 0x5e49780169193 0x14a200ac0150a51 0x4c294400f801e) (w 0x14a628f8a548027 0x124a465c27706ed 0x294c3858013001e 0x53c44648cf8b42))) (q (q (w 0x9dc34f48d982ae 0x243613b837291d7 0x167c37086f9119d 0x233e32285c114b6) (w 0x24be36286c113e5 0x25ae36484b30a1d 0x2b1448649858b2a 0x4c00a89e6933b)) (q (w 0x143a4d9ca3b001e 0x272e3648595096e 0x273e0ab814f13cd 0x1d545e284310711) (w 0x2b741d049d38e5a 0x276e574847093af 0x277e090813110f9 0x1b7417b85370f8d)))))))) (q (q (q (q (q (q (q (w 0xe2a4f1c69b0d3a 0x1a124f5c3650516 0x320c34d4a558b06 0x194c3b64cdb9036) (w 0x2b7e56f837299bb 0x120a66fc4970b89 0x32e41d14c3b9876 0xe1a671c16919c3)) (q (w 0x317c1b38ce5806e 0x339e66a81ea98bf 0x43c2da4ce9871e 0x2f2e5e584f899d7) (w 0x5ec676cbdd0b69 0x33c6314810f19df 0x5d25d2cba509f1 0x20ec3e984751772))) (q (q (w 0x33ce5f1817a9773 0x1db43b583051571 0x33d62ef87469573 0x33de15082a31661) (w 0xa6a67cc74d0ee5 0xe1c1c480370616 0x33ee3b6876b0e5a 0xe7c137829f0569)) (q (w 0xe2267ec3651736 0xbb262fc36718be 0x39a1abc357069a 0x9bc66a82bb00c6) (w 0x42c0bd4cff855e 0x340e32f86769a03 0x1d4457fc36715fd 0xad2682c48506ae)))) (q (q (q (w 0x2ce2683c26d04d6 0x3fa59cc74f0b46 0x6bc1b485a502be 0xd5c47d4d098246) (w 0x34244414d0b9476 0x243e24d0d814e 0x11c687c14d0f8b 0xae408981071a23)) (q (w 0x341c3e9817b02f2 0x43c2d74d138ffe 0x33f268bc6291a2b 0x11341d04cfd8752) (w 0xd941d48d1982ce 0x1e2a68ec9611a37 0x344c0898107028e 0x347e3e9817b02f2))) (q (q (w 0x1cfc690c7fb1185 0x34964bd8d071a47 0x5d2693c61d0b59 0x2a5a636c2b518da) (w 0x276434c8d298dd2 0xb742204d2b8916 0x1874681443f887e 0x34b60a181748883)) (q (w 0xea45cd4d2f820e 0x19dc438888e9a63 0x34d6137838c9a67 0x34e61b28d378202) (w 0x209269dc7510ed5 0xaea69ec40905c6 0x1fe43e6817b1a6e 0x3506061848e9a7f))))) (q (q (q (q (w 0x1eea6a1c45519f1 0x5942474d458012 0xa6a6a3c3690ba6 0x351c1c68cff05fe) (w 0x167415785c3096a 0x33fe2ee88c70ffe 0x123a6a3c549016d 0x34426a4c4dd024e)) (q (w 0x5e415c81030216 0x34463ff87d302f6 0x1a6434d8279094d 0x9bc0808c6c9a97) (w 0xd941d48b9b0712 0x353608181ca98db 0x151c1c6803b0985 0x17042e2872d0bba))) (q (q (w 0x194c09c876b0eda 0x4ec4464d4f8b3a 0x34f617d8d3c9aa3 0x17426a9c4db0a0d) (w 0x193c54a4d5589b2 0x355e09d85c0952b 0x3c00980151119 0x1e424e84f89ab3)) (q (w 0x29c04580e69ab7 0x357e242894a9abb 0x29f264ec07f1939 0x12126b0c07f0186) (w 0xea423f4d6388aa 0x359e1d483a09acb 0x253a6b4cd1b17b5 0x2b6c5a38cd519c6)))) (q (q (q (w 0x237c1b283a91736 0x26f25a3c9231296 0x11346b24d6b9a36 0x35be19482ac9adb) (w 0xe9c1078d718186 0xa26b9c16708c2 0x9e40378113094a 0x19c0a381788053)) (q (w 0x9ac34d89749aeb 0x35e61378b9a9aef 0x122c4ec869d0752 0x35f60b3894a9af7) (w 0x5d424781411531 0x16fc08081270276 0x35a44914d7f8b82 0x19ea6b4c22b043e))) (q (q (w 0x1d7451e4d818c4e 0x152c1894d838dba 0x3c09a81eb0522 0x6c44418d0d05da) (w 0x30c06580c90366 0x3424516820f041a 0x343614883128a97 0x130a6c2c737146d)) (q (w 0x7ac2e28549006a 0x17742e04d878272 0x26d46c5c1391b13 0x129a6c6c59d1256) (w 0x363e15d869f00de 0x279a1f8c3f10ebd 0x26ca6c8cd5d193a 0x17046aa863f0ca2)))))) (q (q (q (q (q (w 0x364e09c859d0bba 0x36560af816513cd 0x16b2628c16918a1 0x35b45a34d978916) (w 0x34a62138d28968f 0x35746848c9d1119 0x35b6473894b0b2e 0x1de2694cd291ad1)) (q (w 0x5e415b826d008e 0x1cc08981070d2e 0x217c2bd85af0b5a 0x155c37888a9115e) (w 0x365c33d86770a62 0x357464e88969b33 0x258c47e8d090b2e 0x8d46948c9d9286))) (q (q (w 0x3664109822b043e 0x1ffc3e9833305ee 0x225445e8a83118e 0x34a6273873f118a) (w 0x2a5a6cdc4271ac5 0x257c5258d9d8df6 0x8dc1098d9b1abe 0x84c6b68427043e)) (q (w 0x35a411a821f046e 0xb6416f834492bf 0x366e0a38b2e9abf 0x2a5c37d8a4b19f1) (w 0x3686080817a9b3f 0xd9413782b3071a 0x200417082df13c6 0x226c46387d310ca)))) (q (q (q (w 0xd9469a42e1917a 0x1e2c02382b71a6b 0x270408081070a32 0x1cc1a0817b02f2) (w 0x1ffc3e982e10af6 0xd941c64da3918e 0x5e402382b69b4b 0x369e3ff87d300ce)) (q (w 0x36a66d2826f0d35 0x2a0c21385af0202 0x1cfc45e8d291136 0x36b62278cf89b57) (w 0x24f4051810f03a1 0x21943cf880105b2 0x43c49542d98af6 0x36be039834102f6))) (q (q (w 0x1f846d183e705b1 0x36bc45e8a831b2e 0x33e216cc8c70fa6 0x345c4918da388c2) (w 0x36ac6d682d90882 0x257c33d86770aae 0x2a0c46288950666 0x128c44d8d7709ce)) (q (w 0x22f46948b3f094a 0x8d464e42d98e7e 0x257e109822b043e 0x110464ecd1b12c5) (w 0x34a651e88651002 0x5e46d5c1411965 0x34a42bd80731b5f 0x8f46b94d298aae))))) (q (q (q (q (w 0x2004220896306ca 0xd0447e857b10ca 0x345c4a18d29138e 0x257c33d86770aae) (w 0x2cfc25182d9147a 0x1f4c19982af09ce 0x365c4628895118e 0xb6639f88bd1506)) (q (w 0xd143788859101d 0x12746a189509a53 0x87c39f88bd167e 0x350c5aa8b3e9a87) (w 0x350e11b873f117a 0x2a0c6a18cd30b59 0x1bc26a1c73f117a 0x14c46b9c7991152))) (q (q (w 0x36626d8c6dd05ee 0x25426ccc2f716d6 0x109c17084411b46 0x36b45aa83410af6) (w 0x155c2518d171262 0x226c6bb867b0cee 0x366459f849d1b2e 0x1ffc54188c5112a)) (q (w 0x1cfc45e88c70fa6 0xb646a18b3f19a6 0xada16cc73f117a 0x1b746b942e180de) (w 0x2d1e20d8b4699a7 0x350e20d8d4f12a5 0x8dc1158213168d 0x12126b9c235043e)))) (q (q (q (w 0x36326ccc6fb088e 0x8ac4db8bdb0ca6 0x257c2738d73046e 0x35a468d8d429ae7) (w 0x109c6c34d43843e 0x26dc5ed859d0ca6 0x350e11b82131a86 0xada6d9c2f719a5)) (q (w 0x1e0c4064db584de 0x9c34f4db7868a 0x350c64e89c69b73 0xabc11b821f1ae6) (w 0x218a6a1c2d90666 0x36ee2bd8d738f32 0x15ec43288411a95 0x36fe17b86f09b7b))) (q (q (w 0x15ec43288591b7a 0x226c27385571b83 0x14c434c4dc3917a 0x22f444d8dc30a5a) (w 0x1e2c4234dc38e7e 0x37162458027094e 0x371e1b283a90711 0x370c039817b0202)) (q (w 0x19dc46387d30836 0x1cfc46288950cf6 0x16742ee85d29b93 0x5ea6e6ca051b97) (w 0x5046e54dcf804e 0xd040bc89b71ba3 0x1f4c6e48dc300e6 0x19dc33d82d9118e))))))) (q (q (q (q (q (q (w 0x1cfc46288951a86 0x371c6008da09b87 0x14b46e04da19a36 0x5ec6d8869f00f2) (w 0x2e6c080865f04de 0x35ec1d48dc71b42 0x226c46387d3055e 0x35ee20d8557117a)) (q (w 0x3686246848b1709 0x35ec2bc89f91b3d 0x225433b867b0836 0x26d26bdc73f118a) (w 0x1cd26d8c3410af2 0x16743a683650d22 0x37264f689f91b83 0x369c02486971709))) (q (q (w 0x22a432f87c1029a 0x368417b86f119a6 0x5ec07588c510a6 0x231c3e9807902f2) (w 0x21dc6d1895c9ba7 0x26dc4e18dc092bb 0x11c41f38da89b83 0x1f124aec95d03ee)) (q (w 0x369c34f814d0942 0x214c6d088bd1136 0x5e40bd80eb118a 0x1f1646387d300f2) (w 0x2fac371832b0825 0x10dc1b28da9874e 0x9bc6d283e708e2 0x37044ae865f0f8a)))) (q (q (q (w 0x4040a08dd31aee 0x15d46d0817b02f2 0x1f4c41d8dc900f2 0x214c45e889b118e) (w 0x35ec2ab873f118a 0x19ec33b82d91b86 0x1cfc46288951a86 0x120420b8cc885b3)) (q (w 0x225a3e2c3a9089e 0x298c4aec16902c2 0x350e2ce85dd1b96 0x36126bdcd9b10ed) (w 0x10646b242d985b2 0x35b44da4d65889e 0x8dc1098d691aca 0x356c6b6c235043e))) (q (q (w 0x1cfc46288530666 0x59c2ec4d9b8cde 0x252c264859d1b87 0x359403c84f7136e) (w 0x8dc1098d691ada 0x1b743ad4dc9843e 0x19bc6cd8dc89ba7 0x1cfc46288530666)) (q (w 0x9b413582b68cdf 0x1bac5b5857a9b37 0xd1440a885f0eb6 0xbcc3b14dc98aae) (w 0x15ea6ebc6ed1bab 0x16b4412849d10ba 0x293c3af8d17080e 0x231444a867b0aae))))) (q (q (q (q (w 0x376639f88bd1506 0x37626edc4a3167d 0x375c5418dc905ba 0x231444a867b149e) (w 0x372639f88bd1bb6 0x15ea6ecc49d167d 0x16b4404849d10be 0x155c6e9875f07da)) (q (w 0x377e1f6875e9bbb 0x25da6eecddd0cf5 0x215c26a86df0d5e 0x1e42bd8863107a) (w 0x377413680071b36 0x231c3ff8dc9066a 0x375c45d88a51506 0x225433d8557149e))) (q (q (w 0x1cfc45e8ddb118a 0x1a5c6d38d0e800f 0x35ec3ad84410b5a 0x5e46cd8029020e) (w 0x1c03980d702f6 0x1f4c4618d971bb6 0x374c54188c70ffe 0x19ec2ab88bd149e)) (q (w 0x1e39f88c5112a 0x197c014c0010299 0x5e440080eb0236 0x15ec03c8da102f6) (w 0x1f0442f875b0dd6 0x203440a83f10f72 0x1f4c1a28db7101e 0x375c6e98853118e)))) (q (q (q (w 0x19ec2ab88bd149e 0x135639f88c5112a 0x1f4c0bd8d39056d 0x101a36fc8c70ffe) (w 0x208c3be80a31a9a 0x19c2bd88650f3e 0x1b7c203c07900de 0x21dc3af860f07ce)) (q (w 0x374c46387e106de 0x155c39f88bd149e 0x2eac1238d628dbf 0x27844d888e9129a) (w 0x9e43bf42478dbe 0x5e415b8143028e 0x216c431857b00f2 0x1abc4ee46df8f32))) (q (q (w 0x1e7e45d88a5091a 0x1f4c123865f0dbd 0x293c6e988c70ffe 0x19ec3cf8557117a) (w 0x91e39f88c5112a 0x91a36fc6eb0eb5 0xc5416e831d062e 0x375c199836f09aa)) (q (w 0x22f4527866f0dbe 0x211440a42478e7e 0x1a741a28079094e 0x1413582db1b36) (w 0x375c46387ff048e 0x22f444d8a4f0dbe 0xa408d42478e7e 0x3ac32f875f07fa)))))) (q (q (q (q (q (w 0x36840bd81790f8e 0x1e2442f857b00f2 0x231c3e988090f7a 0x1b7c2ab8dd310a6) (w 0x377c46288950cf6 0xa639f88bd149e 0x129c16dcc5d0af5 0x9ac6cd869d00f2)) (q (w 0x91c19a8029000a 0x375c46387ff06de 0x19bc33d86df0aae 0x226c52788c5112a) (w 0x46a002c73f117a 0x372c6d842479a8a 0x5046598341136e 0x1c002807302f2))) (q (q (w 0x1f4c1b7866f0cf6 0xb644628895118e 0x2dac6b640058e7e 0x1cfc45e8a830666) (w 0xadc5d78d34800f 0xe9c107829f0192 0x4e4230836502ce 0x1e44db894b11ce)) (q (w 0x84c6b48d6d1aca 0x8d410f82370456 0x1433b800705b3 0x231c46287ff112a) (w 0x256a002c3330e7e 0x368c4a540079a36 0x1e003831d938e 0x1356037811302f5)))) (q (q (q (w 0x19be1d48c57071d 0x25a43c4c41b1b3d 0x373a3cfc97912fa 0x3ac3c547b980de) (w 0xacc13c817b02f2 0x20566e089c68f83 0x208e20d84191285 0x231a41ec41b1b8d)) (q (w 0x11843b948578fa6 0x230e29684a6914b 0x802474c77f1159 0x1e415b494d8356) (w 0x317613c8db893c3 0x22c43bc87c105c1 0x104c1c642e19152 0xd9433789c71386))) (q (q (w 0x26c420d8d2a8cdf 0x106c5cd4d2b93d2 0x35d43e04d358752 0x5ec080866e8f83) (w 0x80c2ad80c09a8b 0x20441a282d7087a 0x10f23d5c82d0f56 0x2034417834505ae)) (q (w 0x156c06087a90f0a 0x1dfc07681ff03fa 0x5e40ba806f0f56 0x14542bd40c19aea) (w 0x117c5f547858a2e 0x19bc65989c70e1a 0x270c55b8a968cdf 0xe8c1d4837f138e))))) (q (q (q (q (w 0x10f23d4c365074e 0x7f41eb82e3105e 0x113c24047ab8406 0xb5c29d8cd29a9b) (w 0x1a7a4f1c9e30d36 0x18d26b1c5350a76 0x22046b2c1070206 0x220642d88030efe)) (q (w 0x252a694c2f71a51 0xe9c1cf81670752 0x16746c44d9f86ca 0x70e0e180a49b63) (w 0x36e66a585ab0d31 0x1db26e0c6fb088d 0x1cb43b54d999b32 0x14ec6d94dc9871a))) (q (q (w 0x375e40588b09b9f 0x157c3d381c301b1 0x36fc6d98d291162 0x27020e1c60d0a76) (w 0x20526d9ca3d14f2 0x70c34c85ab1966 0x22f444d87b50cd6 0x5e40bd814105e2)) (q (w 0x1cfc46387d30566 0x35126eec2790cda 0x9bc1598ddd062a 0x1cfc46387d30cda) (w 0x373c62e8d7a9a8b 0x36262ec0eb0c1a 0x70e0e18d29003e 0x70a6bdc5ab1b89)))) (q (q (q (w 0x13dc6bd869f05ee 0x3ac62e855d0abe 0x70e6b1817902f6 0x14644408d2d0f15) (w 0x1a6a2afc60d10ee 0x36cc0e180731a52 0x1ed43e9866b0c36 0x19b46d388c510a6)) (q (w 0x226c6a28d63118e 0x1a0e1c73f117a 0x1bc2af86650e6e 0x358c0e18317056e) (w 0x186c6d98d451b4e 0x231c3ff87d30cda 0x34ac39f88bd1136 0x1cfc45e889b0f3e))) (q (q (w 0x35b46ad82d88387 0x231c3ff88c510a6 0x1419986710e7e 0x19b66c689b68abf) (w 0x1e7e1d48823071d 0x1d343b583811969 0x19bc65989c71386 0xc6418d82028cdf)) (q (w 0x215e42b873e8407 0x19bc62ec14102f2 0x34ae13782b30c36 0x351633688231b8d) (w 0x35b630d861d0c42 0x2204312862d1a89 0x1bc03381011ada 0x186c0bc817500f2))))))))) (q (q (q (q (q (q (q (q (w 0x2ec15282b69a8b 0x1eac69487ed00e6 0xbdc6df82031152 0x358c39b869b000e) (w 0x1f3c44d87e30ff6 0x186c6d987cb0f92 0xc7441e8c9c800f 0x210c43f86348177)) (q (w 0x16ac6bd84a70206 0x10f40d581fe8b57 0x1f54408834505ae 0x18a4083877f105a) (w 0x36c450641ff8406 0x36c44da420393fa 0x7fc101883d136e 0x16ac34e88a30fca))) (q (q (w 0x40428885170176 0x1e4037806700e6 0x1c0bc81751a8a 0xada003c61b1b66) (w 0x113c6b340bb9a46 0x19b20ffc365063a 0x187431082d79966 0x18b416b431d8c36)) (q (w 0x1e2c18e85190c4a 0x36cc05d807900de 0x7fc6ba81430c36 0x23a46df40bb8282) (w 0x226c34e869b0f72 0x165c070431d8fee 0x1cc65988e7136a 0xc7415b806300f2)))) (q (q (q (w 0x2ec2a98511185e 0x1ea414f83331aea 0x50c0f6861b0cde 0x36fa05dc14103fe) (w 0x1bc3bf869b115a 0x226c3fd8d63056e 0x2ec0a387cb0f9e 0x1ea414f81ff0286)) (q (w 0x1c0a0866f19aa 0x70c695861b055e 0x25a2003c0050abe 0x26c205dc97d14f2) (w 0x2ec00389e914f2 0x258a003c0050c36 0x36fc6dc40bb88c2 0x15ec432884110b2))) (q (q (w 0xc762ce85c48387 0xf9c23884371b51 0x28dc1b28dc90abf 0x20ec30d81410e6e) (w 0x5e40bd810104de 0x1cfc46387d30566 0xf54100466f846e 0x1dfc402843908e2)) (q (w 0x19bc00243d59aea 0x18344f1466f800e 0x1ea40e186788f53 0x226c6b188c5112a) (w 0x5e403c8175117a 0x70e39f88c70fa6 0x22bc17088611ac9 0x145c2d5869f1b7e))))) (q (q (q (q (w 0x1e403782b10386 0x1ffc3e9817902ea 0x226c6b188c71b4e 0xa920e1c73f117a) (w 0xf9c23842b18e6e 0x1d342af876a85c3 0x186c39b8365146e 0x50439f88c71076)) (q (w 0x8dc1a083350386 0x145e3dc869c8387 0x1c002866f0385 0x1d343748766800f) (w 0x157e4be8d770387 0x122c4f481c30d31 0x22f444d855f000e 0x1e002861b0e7e))) (q (q (w 0xd1425386ed0d3d 0x1a6a0e1c80d107e 0xbcc3ae43458dba 0x16746c542f38dda) (w 0x273449689c9094f 0x4e466f455f9b42 0x249434e85ab8b3a 0xb62337c26b12de)) (q (w 0x1cfc46387ff0666 0x15e416b47a98c4e 0xd946b347ab81b2 0xb5e30d82d68f93) (w 0x1e6416b856f09ed 0x204c05287ab1abe 0x1eec02480450f46 0x3ac08d82470f6e)))) (q (q (q (w 0x1ea40bc817b0282 0x1f4c30f862b06de 0x226c33788c70f6a 0x2314429855f117a) (w 0x186c313862f0e7e 0x11613c82b305e2 0x189c052cdcd13e9 0x1e6418e8a0685af)) (q (w 0x13dc5c2856f092e 0x1edc024873705ae 0x404075811b048e 0x8dc0bc817b0282) (w 0xdbc1598279008a 0x231c3e9861f0c56 0x157c45e889b0cde 0x18bc39f88c510a6))) (q (q (w 0x91a022c61b0c4e 0x156c33c42b381d6 0x146433283d505af 0x1e8e11b878b1a1e) (w 0x175c4fa85dd1409 0xec24747a980be 0x254c25389228f57 0x1cdc05247b792a2)) (q (w 0x5ea3ddc1410c4e 0xacc3dd87d580f2 0x157c3e9836f0a2e 0x226c33788c510a6) (w 0x186c313862f117a 0x1cfc46382371b4e 0x1edc0b380a48f77 0x29630d86270c5e)))))) (q (q (q (q (q (w 0x1f8e1f6843908e1 0x199433c855b03f9 0x2920fec7e30f8e 0x91c07681fd0e6e) (w 0x5e40ba807900de 0x187c315836f0f76 0x22543f287d31076 0x19bc46288530abe)) (q (w 0xd1430d86270c5e 0x8dc6d388bd1136 0xcd419d873f118e 0x2960028007008a) (w 0x25320fecd1b0f6d 0x199416e83190636 0x1de43eb85190386 0x7f40a180090f16))) (q (q (w 0xacc0bd80790cda 0x145c1a2866f06de 0x3ac28b824685bb 0xdbc16e807302f6) (w 0x30433c42dd8cde 0xd140e187990cca 0x5e4039806f00f2 0xc6418d81fa8183)) (q (w 0x91c0fe80ed0182 0x5d403c806f0cda 0xb646d382dd02f2 0x1ffc3e9833306de) (w 0x13e2060c66f0fca 0x29406040ed8af2 0x214c44a855f008a 0x231c45e88c51136)))) (q (q (q (w 0x18ac30f862f0e7e 0x1430d80070c4e 0x151c36d8726800b 0x12415980190986) (w 0x15b4338817902f6 0x27cc03c84f909ea 0x214c18e85dd092e 0x167409c85c10fa6)) (q (w 0x280c49c88c7118a 0xdbc313862f0e7e 0x27644ba8333055e 0x353a003c61b000a) (w 0x49c4414045884e 0x175453185c109ba 0x1e8a052c59d0bba 0x1e40bd80eb0216))) (q (q (w 0x28ac0a080a513e6 0x27ca060c9d912ea 0x5d403c81011b12 0x1e620e1c59d02f2) (w 0xa0c27b87e70ade 0x19c0248da713e6 0x50406080a50002 0x24e4310862d0386)) (q (w 0x1f944298895008a 0x231c462883b0fa6 0xdbc19a833b0e7e 0x11630d89d91456) (w 0x3063b686fb0535 0x106c69a883d006e 0x186c1578045137a 0x3940618882808b))))) (q (q (q (q (w 0x2564031823d1aba 0x3a4083814302f6 0x369c69b817a83f7 0x7ea16cc7d300ce) (w 0x5ec03c89f30b2e 0x25d451587a3020e 0xf520fdc4d513b2 0x8f405c89590cca)) (q (w 0x165c66a80e701c2 0x220408389f3071a 0x5d403180790202 0x135416c81fb02f2) (w 0x20ec3e987e5112a 0x1cfc47a88c7118a 0xabc1a083350676 0x27644ba8a2b0666))) (q (q (w 0x24e4213861d0c4a 0x2e61b28a310c52 0xea469a8adb0181 0x186c15780b9137a) (w 0x28c43148939084e 0x11651880451406 0x109c3b68dc11a09 0x24e44de895911ea)) (q (w 0x8ac11b821f046a 0x1c51880450426 0x1e0028a2d0c36 0x15d427a87b90955) (w 0x17644f984c900f2 0x116501859d1b96 0x1e44f985dd14c5 0x5a40b081791106)))) (q (q (q (w 0x1e2a05cc59d0282 0x1ee407582831b4e 0x13d43f5817902f6 0x27cc264884700f2) (w 0x2e46e585d9008a 0x1f4c4ec897506de 0xada022ca030b3a 0x8dc02240c1804a)) (q (w 0x231442988c70676 0x41c2d740458e7e 0x1fa41418da683f7 0xb7640488050f0e) (w 0xf9c67c8ab70ed1 0x28b40fb84710e9a 0x109c08789388637 0x343c03382d902f6))) (q (q (w 0xb746ef8a310636 0x25d4515836f03f6 0x1f4c26a883b13b2 0x16b218dc365046e) (w 0x1dfc433857b0a5a 0x5d403c8067020e 0x27644ba831b02f2 0x155c19d83350682)) (q (w 0x11411b87d309aa 0x293c44a86770cf6 0x231c45e88c51506 0x220a022c2370e7e) (w 0xc6e00780150026 0x37521eac7c51379 0xccc1ea455b85ee 0x160028007008a))))))) (q (q (q (q (q (q (w 0x352a003c1f70885 0x20ac00386790ade 0x1f1c3c18793107e 0x231444a88bd1136) (w 0x11d41e987ff1a0e 0x1cfc463883b08ee 0xe9c3d482ac800f 0xf5639b804586ca)) (q (w 0xc5418f82b900f2 0x1ffc1578141000e 0x231c41d8475086e 0x20fc6a540078e7e) (w 0x1cfc45e889b0f06 0x1edc0b383d48cdf 0x1e433783150876 0x1f4c157800702f2))) (q (q (w 0xf4c21b87ff1a0e 0x20ec23b83fb08ea 0x1a62003c73f118e 0x1c503893d0b56) (w 0x18ac30f862f0eb2 0x11dc45e889b0c36 0x1e39f88c71076 0x9cc15a8da70561)) (q (w 0x20ac41787930fe6 0xf4c22187ff1a0e 0x231c41d847508ee 0x1fd442342b18e7e) (w 0xaea1eacd8f054a 0x1a337c27900de 0x214c30d862f0abe 0x34b2003c73f118a)))) (q (q (q (w 0x20843c384090206 0xf52081c7831012 0xaec6b1873700f2 0x40c13982fb056a) (w 0x226c3e982b11aea 0x11d41e98d07117a 0x1ffc337883b08ee 0x27da158c73f118e)) (q (w 0x36942ee81010faa 0x167413784970b7e 0x1b7450383450d32 0x18343c2867887ab) (w 0x14bc33386788f47 0x21843d186350a22 0x2094413884910ba 0x27f2288c4091042))) (q (q (w 0x72231aca0d1a86 0x7140e086350e9a 0x1e40398511038e 0xb5421d831f0572) (w 0x22543f087ff06de 0x11dc23a83d3118a 0x70639f88c71076 0x1a641fc8dd70de1)) (q (w 0xac424585130abe 0xdbc00383d50382 0x22f444d87d30c36 0x1ffc68388c510a6) (w 0x11dc23a83d307ce 0x1e39f88c71076 0x186c39b8a6f146d 0x231c41d847707ce))))) (q (q (q (q (w 0x1400386270e7e 0x5ec02382b2800f 0x70668382b902f2 0xad4080826f0715) (w 0xe7c0a0829f02ea 0x113c1d483650f92 0x157c0e080790cda 0x1f4c3ff88530cde)) (q (w 0x18bc39f88c7118a 0x5d20e2c61b06de 0x35242ea41c78fa2 0x177453185c10b7e) (w 0x7264db89b50b3a 0x12d418e42b18f92 0x20f444689b7136a 0x80e101816902c2))) (q (q (w 0x5d216acd51136d 0x80c080851190ae 0xac603c82b10282 0x5a40b082d50405) (w 0x348c15c42038392 0x31741b283a7053e 0x1f3c3fd82b885ab 0x31b23d1c179053e)) (q (w 0x231c3d4c7d30ffe 0x1f2641187bb8e7e 0x348415d47ed8cda 0x4e46d2826f0e7e) (w 0x271c4db892b084e 0x5ec54882ba8feb 0x2e6c080826f101b 0x208c1d488119b8e)))) (q (q (q (w 0x1fb63f680790fea 0x13e4409c8531189 0xc742b784970e7e 0x5ec02381011102) (w 0xae442b861b02f2 0x27044b489b10cde 0x26dc1018d2300f2 0x1eea101c1c50c36)) (q (w 0xac6158844b18ae 0xb542258c571021 0x186c10183a90562 0x1fb4310862d038a) (w 0x1c30d8005038a 0x23b41298d86838b 0x10642ce85c10bba 0x3424061888a8407))) (q (q (w 0x80e09c82028563 0xaea16acad9138d 0x24aa3f6c17b1a72 0x18a4313861b05aa) (w 0x1fdc44d869c85ab 0xb52413c2bb1023 0x189c00380050f92 0x6f2003c1c50c52)) (q (w 0xd3c17641c5847e 0x1e42d584f885ab 0x8ac5ed866d136e 0xac407245ab846e) (w 0x27b42cb83611aba 0x35023e4c20311de 0x17042df80e5024e 0x165c1b0859d14c6)))))) (q (q (q (q (q (w 0x24c446e89330bba 0x18c03c87b70f92 0x167409c85c48f93 0x35a420c8d30905b) (w 0x1f24420c2bb04de 0x19c446288530b56 0x84c115821f046a 0x1cfc46387ff0c36)) (q (w 0x36922d5c007000a 0xc8455c47c999ce 0x1fc2cb8a7d01ca 0x4d444680c302ca) (w 0x26d468484270f92 0x270c4a588e7138e 0x87c11b821317b6 0xd846cc4861846a))) (q (q (w 0x27f44fc88ed12a2 0x23f41b0895e90ff 0xb545a34881846a 0x2ad437086fb0ea2) (w 0x84c15788230eda 0x21fc44082371ad2 0x87c11a822b1046 0x356c43086e18426)) (q (w 0x231442985ab0c4e 0x186c00386710e7e 0x129c4764007855e 0xa4466444a791de) (w 0x5a43d5882d1116 0x9bc15a829f074e 0x4041238da501d2 0x1edc0fb817506ca)))) (q (q (q (w 0xf9c68384a7047a 0x20ec23a843708ee 0x1cc03388950cee 0x2314429855f0382) (w 0x231c3ff866f0fa6 0x3a61b7866d0e7e 0x16fc0938cd7091d 0x16742d5ca630b82)) (q (w 0x24c449982650bba 0x3a6334816d01d2 0x7dc3db82b1041d 0x4e409a81750282) (w 0x10dc3e484a70202 0x17742ce8d7e8563 0x3a415889311266 0x19dc1f381c100e6))) (q (q (w 0x11dc23a866f0abe 0x1f4c3ff8853112a 0x1cfc46388c51076 0x14157836f0cda) (w 0x2ba439f40e9800e 0x702253c4770563 0x1cfc46387d30ffe 0x36941f384a71362)) (q (w 0x125c413826f04f2 0x19c61b78139105a 0x1ffc3d5c66f0381 0x1ede39f88c70fa6) (w 0x24b43db4823939a 0x3a403c88230ce2 0xe9a074c00506de 0xa7c1b2867182ce))))) (q (q (q (q (w 0x1ffc6d2826f056a 0x1ede41d8475086e 0x208e1d3805f0bb1 0x11d421b888506ca) (w 0x5046e588279076 0x40409d812702ea 0x1cfc46387d30f6e 0x17742d547b78b3a)) (q (w 0x16ae2ce87b7136a 0x25446d3843b0205 0x36942ee826f1392 0x1f4c2ce836f0b82) (w 0x253c2ee8a988f6f 0x5d40a081f7104e 0x1edc080813b024e 0x341c33783d50cee))) (q (q (w 0x1ffc44d889508ea 0x22f4462883b0fa6 0xfe41f583fd118e 0x16ac2ce84a70e7e) (w 0x14440a081c887ab 0x26d42ee85c10202 0x175a0e4c59d07aa 0x231c3e981750282)) (q (w 0x22341eac4dd0e7e 0x298c2e08101024e 0xf9c25389b50bba 0x254a0e4c59d0392) (w 0xc7c1d3810302ce 0x281c4e6896f053e 0x368c4a94103886e 0x3694080817503ee)))) (q (q (q (w 0xb6408182b504de 0x11d4337867706ca 0x20ec3e987ff112a 0xff446388c5141a) (w 0x1cfc1f383f907d6 0xdbc0e489b7094e 0x19dc0fb8d108207 0x11d40bc8d071b42)) (q (w 0x1f4c3ff8853112a 0x1cfc46388c51076 0x1ffc3f641c980f2 0x231c39f43eb8fa6) (w 0x28c0e7451187d6 0x1e2c28c87a10c1e 0x15d42b785790efe 0x19dc02380eb04e6))) (q (q (w 0x19bc15d82b90cf6 0x1f8444a817902f6 0x231c46287d30ffe 0x35622d5c0790e7e) (w 0xf9c2d547a19386 0x26c44b489c10a22 0x3a408180790392 0x123a074c007000a)) (q (w 0x16fc080812707aa 0x24c42ee8a630b82 0x157c0e080730406 0x1f4c3ff88530cde) (w 0xdbc39f88c7118a 0x10643d441038b3a 0x70403c81031266 0x1ffc429866f0abe)))))))) (q (q (q (q (q (q (q (w 0x1cfc46388c50fa6 0xd5c3e2410386de 0x17042ee89f918aa 0x80e3dd840b0b3a) (w 0x7c468d8dcb12a1 0x4040ba81cd0282 0x231c3f087d30406 0xf9c46288950cee)) (q (w 0x1f4c6d787bb0e7e 0x202a101c73f118e 0x1d8c18a85190dda 0x254c1f38bab0cbe) (w 0x1b7c1f88d1b18da 0x281c4e6896f1412 0x1ffc45e8a4f0fa6 0x19ec33b8557118e))) (q (q (w 0xd5e39f88c5112a 0x80c1ab8a791419 0xd5e26485d88407 0x50418e849709ea) (w 0x214c0bd81790202 0x1cfc46388c50fa6 0x40c101859d00f2 0xf56002800701d2)) (q (w 0x9bc1c687330ba5 0x5e415d81010282 0xf9c3e987ff02f6 0x1e439f85ab118e) (w 0x25bc4e68a070c12 0x40c10184e707aa 0x1c002866902da 0x1dfc43340e981d2)))) (q (q (q (w 0x1cc2d7857b020e 0xfaa081cd9700ce 0x376c08182039716 0x231c3e984d5149e) (w 0x155c39f88bd1506 0x14462968b3e87ab 0x129c4958427138d 0x135408183eb07ce)) (q (w 0x219c2bd455f8fa6 0x157a3d4c0730efe 0x155c1ea85111a2a 0x2a0c44a867b0cee) (w 0x349446388bd118a 0x13242eb43d58e7e 0x18240bc84f50282 0x1e424e87d310a6))) (q (q (w 0xf5446388c509ce 0x14334816d0e7e 0x3a41eac5a9000e 0x16b434b875a8abf) (w 0x135408187b78576 0x43c3cf47ed8aae 0xaec0bd826f0202 0x14442ab87ed0206)) (q (w 0x225426a867b0cee 0x1f4c3ff8a83149e 0x349446388bd118a 0x3a400380050e7e) (w 0x2cfc45e455f8abe 0x157c3cfc49d0e7e 0x19b2074c00701d2 0xf9c45f41fd83fa))))) (q (q (q (q (w 0x1fd409c87c90e7e 0x1e41578bdb136e 0x8ac11b821f03fa 0x1ffc420455f8426) (w 0x7f403c873f118e 0x157c1158237043e 0x7f6002800701d2 0x5dc44681411ac1)) (q (w 0x157e6848101026a 0x35820b7c16f0b5d 0x7ac053888d02ce 0x1a5c3b1466d9a12) (w 0x157c33683e7167e 0x5bc15d82b9053e 0x1f4c3ff8a83149e 0x218439f88c7117a))) (q (q (w 0x2f6c10982af136a 0x8dc473821f1296 0x1eda2afc79f046a 0x2a0c46387ff02de) (w 0x1b8439f88bd149e 0x3a40fe879f0abe 0x3692074c007000a 0x1140a081750202)) (q (w 0xc7c39b82b504de 0xfec21b8793062a 0x129c23a8ddf07ce 0x341c3e9883b055e) (w 0x293c6e988c70ffe 0x33fa022c73f117a 0x1d7c11e813907ce 0x26d4473894b1256)))) (q (q (q (w 0x15b40028045136e 0x293c36f857b10ca 0x19ec33b8557117a 0x1c39f88c5112a) (w 0x5be1fe84a6808b 0x2004202860f080d 0xfc40b789b10ebe 0x341c3f0836f008a)) (q (w 0x374c00288c70ffe 0x1b7c039857b10ca 0x19dc2ab88bd149e 0x1cfc46288950cf6) (w 0x10ec23a4045800e 0x1bb44d8802903fb 0x11432f8dbd0f32 0xdbc039857b10c6))) (q (q (w 0x231c3ff8d071076 0x374c33b8557000a 0x231444a867b0dbe 0x1cfc45e889b149e) (w 0x1f0c0a64029800e 0x11d46ef831f100a 0x11c6e98d071076 0x5ec07587ff0572)) (q (w 0x231a022c7d302f2 0x1cfc45e8a4f0406 0x53403c8028829b 0xb6a014c007000a) (w 0x34f20a6c8c30a5a 0xad41a2869f063e 0x1ffc68388bd1136 0x199a101c3d3118e)))))) (q (q (q (q (q (w 0x2094424885d0f0a 0x80c13984091042 0x21b2101c3d30aae 0x14cc051857b0f4e) (w 0x24289857a85b7 0x183c0d687d710ba 0x5d416d81cb01de 0x1a741378da50202)) (q (w 0x1cc0a6820307f2 0xf9c1e983eb00ce 0x20ec1b784a708ea 0x22f444d87e10fa6) (w 0x231c3ff866f1a0e 0x225433d86770aae 0x1482004c73f118a 0x13642eb815f02ca))) (q (q (w 0x18f42ee87a114c6 0x252c4e3859d0c9e 0x2600489b7136a 0x5346d2826f0d39) (w 0xfac0ba80730202 0x129c23a83e703ee 0x19bc45e889b1076 0x231c3e985570ffe)) (q (w 0x1400488150e7e 0x225433b867b01d2 0xa4003873f118a 0x7244e085aa8013) (w 0x36841f581c107ce 0x1c1b7800900f2 0x341c46288530fa6 0x1cfc46387ff0cde)))) (q (q (q (w 0xf9c6364009800a 0x231c3ff87d30ebe 0xa639f88bd149e 0xa43dd841b0c69) (w 0xa403c8dae8053 0x1cfc46387d30012 0x1962004c007000a 0x2caa014c5c30a8a)) (q (w 0x329c156414d8e16 0x7fc6cf896302d2 0x113c1b283a91a36 0x36ac3d18c44835b) (w 0x36720e4c3a906ca 0xf5400441cb884a 0x35d469787a883ff 0x135415781ad0392))) (q (q (w 0x14442ab87ed08ca 0x22546cb867b0cee 0x1f4c3ff8a83149e 0x349446388bd118a) (w 0x1c002873f0f3e 0xf2003c1ff0012 0x1e84031826f0a8a 0x76c15c82b5111a)) (q (w 0x15c065861503ae 0x367c107820d053e 0x252c684816708c2 0x239c5ed821f0426) (w 0x231c3ff8235046e 0x1c07480050e7e 0x113c20c8cfc8013 0x1cfc46387ff1ad2))))) (q (q (q (q (w 0x1e0028009000e 0x26065858701c5 0xf60e181410149 0x1354697843b05b9) (w 0x59444140a58fa6 0x8f4684854b1aba 0x3a41ad8cc881d3 0x2564022807311ea)) (q (w 0x19ec49c856d014a 0xdbc313816f07f6 0xf9c4ec89751456 0x231444a88bd149e) (w 0x20ec23a83d3086e 0x8dc253873f118e 0x1f4c01e8a03014b 0x29bc518873f118e))) (q (q (w 0xf611b84a707ce 0x3a60a0829f074d 0x4c0d6c0150921 0x19445318d550ba2) (w 0x280c2ce85dd0c7e 0x28b40b780a51272 0x28c201ec237007a 0x1e44f9803d19f2)) (q (w 0x10dc25383e707d6 0x1cfc463883b08ea 0x1c4de8005046e 0xf6298875a800b) (w 0x8fc66483590909 0x34bc59740a588aa 0x5be26a84411aea 0x5bc20c80a512b1)))) (q (q (q (w 0x155c01e8d171272 0x28ac313867b0cee 0x32ca0e1c9d912ea 0x1f4c0e18a030172) (w 0x22f45278a83118e 0x2e639f88c5112a 0x28b405c87891461 0x201c45786ee8173)) (q (w 0x25642328d6a8387 0x1c00280b9043e 0x35d46978b30800b 0x20ec3e987e309aa) (w 0x1f1a003c33b066a 0x11046ef803d0aae 0x226446b867b0cee 0x189c19d8335000e))) (q (q (w 0x2e63748726800f 0x34bc21d83fb1661 0x11dc3f184d51aea 0x226441d87d308ea) (w 0x28a20e4c6270cee 0x140ebc6c10d76 0x76e5218178800b 0x20220ffc7371425)) (q (w 0x7fa101c3350676 0xd646644005800a 0x22aa16dc44f0f8a 0x285c00a800f0026) (w 0xf565258cc885bb 0x145a1f5c44b0901 0xb646d2824704de 0x3ac426889b06de))))))) (q (q (q (q (q (w 0x21543e9817902f6 0xaac2a984e0880b 0x117c0fb83a710ee 0x10141f38bad08e2) (w 0x1f4c0bc81410bb2 0x19ac27c88551076 0x18ac317862706ca 0x382203c0790c3e)) (q (w 0x4404f840981a6 0x147c47d823d037a 0xb9417382ff0a36 0xa6c261856d0af2) (w 0x335401d84f903d2 0x5b43e48da5080a 0x28bc4f2897b055e 0x1e4416849706ca))) (q (q (w 0x16742e085dd13f6 0x186c31789410272 0x143138a0b1432 0x19e459284f8880b) (w 0x1f0407482b68a27 0x20d43e687f902f2 0x8f464d40e98fc6 0x1f1c074896102ce)) (q (w 0x25ec1a0833b11f6 0x28e428c845f062a 0x1fe43d540e993ca 0x152e23b88350f9a) (w 0x101c074856f0a25 0x279451d8a3912f6 0x187c3158365138a 0x27ec03c882d092e)))) (q (q (q (w 0x4e42ce85c10bba 0x286430d862f1282 0x2eb42a586271416 0x27ec03c840507ce) (w 0x167409c85c10bba 0x189c3178a0b1282 0x279451d836f0c36 0x144e28a19145e)) (q (w 0x101611e8d9081d3 0x282c00389611a12 0x28e44bd85971b26 0xd0447d833313ca) (w 0x1ee4075811a880f 0x356c5d2817902f6 0x6fc20389fb00f2 0x213c44c87d306de))) (q (q (w 0x377c10187bd1122 0x28e433d888f149e 0xff43af451392f6 0x223c52785131282) (w 0x29cc3f1455f8cf6 0x1f1c43b85ab9bbe 0x39c65c8bc28c6b 0x1bf4189466b99aa)) (q (w 0x19ac17689b3015a 0x83c0d880c90196 0x118411e820d074e 0x182c32f896102ce) (w 0x101c4fd85750c6a 0x28e44bd82af02da 0xd9450c89e51476 0x23ec19d83350666))))) (q (q (w 0x155c2b680050682 0x372c68b8a0a8cd7 0x258446881671526 0x25ec31a865f0ebe) (w 0xff450c89e51472 0x199c43482028cdb 0x11c40e781f307ae 0x1d8c46b883b0fc2)) (w 0x155c28a86eb0a66 0x1cf87fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,614087174935532993782779027481),(3,1393940870750352041390638252023289298980954137),(4,7637744768021773295756),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(17,9887797135016103903245),(20,5111721884059016084216892993274004),(30,1711436584052203597),(34,324043779047536609959060906634589670407768268324675592),(38,124824173590529663033212935),(82,106115489849501),(92,127557308907629),(93,138551283908638),(96,89464347758918367367462917),(104,113260906021007),(116,2765602774041572489921795037230759928635064345),(118,99135754568056224505536520),(121,837758051981418645),(123,1126024163603161235),(129,3791251921785923362949871938720859820407201796),(166,2072783),(183,32156158269903500675845639862292422335080144560153),(185,227806659411078104409348145160),(214,70730204155725630864932996),(224,27040902536520921145841920936957273349279398821892),(225,269902968788186869195566759980),(226,65893578449967793822720146),(227,1932061834005889044),(228,11419163613188379689935629776353675937587967287321),(229,16980025517),(231,93545788363842059109961793291535880359406539634901021),(235,125352446599209),(237,1589788262325731336),(243,66499000599473590939918484),(247,5760432127447098322723087904333844),(253,1531274456545304595),(254,11806208967541325561887),(255,14362288214),(257,122105418783587037975224354),(291,1703885830509216145507382959587332),(319,10773132750418941878276),(320,10773348923201055662084),(321,10773348927599370608644),(338,1324114368627269638),(344,21542936680),(345,1703885830509216145508482672541700),(362,1053948428160475308),(363,12986944728737727643663),(364,8782748878546405443401636015972359),(365,1581237),(366,981902380337037398),(368,1441255788969967648),(369,14794766160564486242338),(377,1711436584655921197),(397,8634103167071704154212),(398,990910129817288852),(403,101167217893526),(418,1603340298196131876),(427,118211594076231),(444,11363757328497979400212),(490,15705055404),(501,869298094524989615),(504,1711436584052023325),(514,5030552625516973389041000359534712),(515,22655672982354937246631817397481480691944024965145),(516,4219251282054889266484086431613062),(518,1053948428361777309),(519,1139539361538744494),(521,1139539361270243502),(522,1139539361270186141),(534,9298023808193998979227),(535,1135012671898681500),(537,1135011022027219100),(538,123709017530401),(543,174826644299806),(544,12986944727088862855199),(547,1053948428495978655),(552,977347095474798616),(583,108311694327940),(584,109411205955716),(585,116008275722372),(586,124804368744580),(595,4464580475937112850464),(596,11953940561512800755716),(597,11953940565911115702276),(608,954875284611965060),(609,1026932878649892996),(610,1026937276696404100),(611,1026937276964839556),(618,10330559509787811454981),(619,12027736550504854511622),(624,113263121064070),(625,117661167575174),(626,117661570228358),(648,1878051627853291597),(649,12455087924626941413374066841042819480845239143269487264137241),(651,7221231096757792220829790918352901),(652,15053020595190753755202),(654,112709740839044),(656,113809252466820),(659,120406322233476),(660,9335043413626075128008),(677,9500886944629237499698341005953483151334449553416),(685,1711436584051941421),(687,1520396475173830365518281673444247284532845716928632979481),(725,4612100385331193577503),(741,12618009843414641926169),(776,1878052727834763290),(794,93545788296935739793659866231195766618583693047119904),(821,12455167619635280917063381548939729147830736436091199816990745),(822,12455002062969097943265559579607806822881306049128439216316441),(823,89464348029139843910148101),(824,968378385436033183),(840,15705342179),(876,1121515067961442473),(879,1711436584656273485),(887,1639370194458083372),(888,1639378441399271468),(899,1135037413527748780),(900,1013428127148458119),(944,1607853793696514108),(956,14351864145614343290884),(957,30527332484806378459922440),(958,14499438098204019703812),(959,14647012050793696116740),(960,563000535318700052),(961,14352044302795457003554),(963,14942159955973048942596),(965,15089733908562725355524),(966,9924825742699498405954),(967,229252201357332),(968,231453372358724),(969,14499618255385133416482),(970,3514653),(971,3547445),(972,14352044320389790793794),(973,3579060201952221798408),(975,4464580495730469937225),(976,981897982156210240),(978,3318029),(982,8412724170455587283040),(984,3481873),(985,3514641),(986,3547409),(990,3318037),(991,3350805),(995,2150158270771006118241827568320546),(998,3449113),(1000,3514649),(1001,3547417),(1002,10330505466592283009044),(1004,3318043),(1005,3416349),(1006,2531613),(1007,16040542380),(1008,3547421),(1009,11806479192865621934111),(1010,3547423),(1012,3252517),(1013,3350821),(1014,1280737349442921090707301909435853281693585733261452676063395884302361),(1016,3252519),(1017,3285287),(1020,3449129),(1021,3481897),(1023,3547433),(1024,14499618272979467206722),(1025,14794766178158820032578),(1026,14610298719827390726178),(1027,14942340130748496445506),(1028,14905446625006743552034),(1029,15089914065743839068194),(1030,257506036793989633953746812936),(1032,1337626270712234020),(1033,3088713),(1035,563003285439946781),(1036,209460992057380),(1039,238047824478228),(1041,7933045812082406244487),(1044,3187007),(1046,8117535783463230546077),(1048,80273342496803),(1053,3547457),(1054,139101174407316),(1057,3252549),(1058,3318085),(1063,3449161),(1064,3481929),(1065,3514697),(1067,18858582120),(1068,3219821),(1069,14610298737421724516418),(1071,3318097),(1077,80273342496875),(1080,229254349103124),(1081,1715926989540073545),(1083,262472003637517751443241058334),(1085,3383639),(1086,756685010740740136),(1089,1026900988382969956),(1090,900800198816596040),(1093,954843394345042004),(1094,864771401797632064),(1098,3514721),(1099,1134987379439861884),(1101,3416421),(1102,3449189),(1103,37782658488106155097006109),(1106,2048159),(1109,963850593599782998),(1113,80273342496870),(1114,684627416702812184),(1115,1008886589873487968),(1116,810728206269186100),(1120,37782769240638637222502441),(1124,657604719426961424),(1125,1387164214124421140),(1126,229256563753020),(1127,1139534415280119956),(1132,864775251229179968),(1141,107598382910851808959569961),(1158,1387164214594281513),(1175,1026930674324283433),(1191,711649014467035166),(1198,1135025313731870844),(1205,8449581680390435315848),(1218,8449622214436684636296),(1230,1878056573977665577),(1241,1117012568181407864),(1253,8449622214435878797445),(1255,1116976830361927800),(1257,76171587766038935874273428),(1259,1053943479821238422),(1261,1697892797807820832),(1263,7859069664260307075112),(1264,89464347903035205851840537),(1267,1116972980930379896),(1269,828761848581095557),(1314,828761848849604741),(1315,104465954152598),(1316,6936804533563372576901),(1317,128655814025388),(1318,1387155418501259289),(1319,3416445),(1320,4612122919274463854624),(1321,1949907),(1322,123709823844559),(1323,544759509646406076895413289100),(1324,12654610563498200170504),(1325,9335115471769868869780),(1326,16980476124),(1327,972895731106177177),(1328,1013428127551529110),(1329,7969952822025367494789),(1330,9261238419633185661061),(1331,1387141674135953433),(1332,1062970470419103796),(1333,1067452076055625780),(1334,977347096280104984),(1335,16980345020),(1336,8117540287063797440665),(1338,53199193175658590463164552),(1339,123709823844553),(1341,977365238222061640),(1343,101166211129494),(1344,101167016435862),(1345,3416405),(1346,194069977014340),(1347,1139538264443338948),(1348,8707894651363880632489),(1349,101709120864280),(1350,2892097),(1351,2629941),(1352,2433305),(1353,3449173),(1354,9335025395928628043977),(1355,16980476092),(1356,972895730502123655),(1357,160950945671151468505186172948),(1358,136903694819512),(1359,75867068878839691840135316),(1360,689132662241525788),(1361,8117540287063462060180),(1362,5866771765253798805646),(1363,139103590645948),(1364,972887483023818824),(1365,959370087072440467),(1366,968384434159108228),(1367,6936804533563641110676),(1368,1139548159443738805),(1369,990910679707459732),(1370,1139548159443640477),(1373,9335025395928627650708),(1374,4624919283586181550880148700717204),(1375,101715093651496),(1376,8560262140434176327816),(1377,1053947328648847525),(1378,3416373),(1379,139102986543292),(1380,139101979771037),(1381,154485410668564),(1382,2793781),(1383,382843355278901268),(1384,977365239832690760),(1385,2924885),(1386,29319845709414273399390228),(1387,7969952819276588228755),(1389,1139511872942481541),(1390,15705039020),(1391,2398346974700163596320),(1392,3514709),(1393,9297843613625530097688),(1394,8560158546095726952584),(1395,3449209),(1397,116010826121366),(1398,1139531666702352538),(1399,1139534415280079053),(1400,1139548159779184797),(1401,1126020867819806867),(1402,703187724824897537175839735820),(1403,9334921797191997825177),(1404,209460992057364),(1405,563000534983155732),(1406,563003283292266521),(1407,75564874335441879479607453),(1408,169882935853116),(1409,4612100382582011887636),(1410,1017935026519163058),(1411,7969952819276588228756),(1412,65289410570967669760229521),(1413,1441249198342676540),(1414,8449581680390569099397),(1415,136901613223960),(1416,1121512867863625752),(1417,7121289990348647751840),(1418,4612100385331395133472),(1419,2048751176628414298903363234988040),(1420,65289410679057909577621637),(1421,2629929),(1422,8560320698775009566884),(1423,8560262140434176311432),(1424,544758907139085310978716827701),(1425,5829855727766254919704),(1427,13023869734385554604040),(1428,257520848090832965900962103304),(1429,2072814),(1430,5608458756888971116553),(1432,2150098843603384418178676142686212),(1433,4612122918174146920480),(1434,101167217803412),(1435,12581147876616525348872),(1436,1139531116677685405),(1437,62871706505693199774892168),(1438,13134550210372348321833),(1439,229254349103172),(1440,250091696365773245791533867033),(1441,8633904988343980179604),(1442,139103389237435),(1444,89464348029142593159110694),(1445,1139534965237235890),(1446,1531277205324603421),(1447,563000536661000252),(1448,13134536684180303421481),(1449,1053948428026118301),(1450,8412616123095850721344),(1451,1044961022799618244),(1452,2398355985748044578848),(1453,2398355985748044546068),(1454,76171108339870595209101516),(1455,136904768676053),(1456,16845750444),(1457,4612172442924828983328),(1458,1950076232515354632),(1459,8633945522391034880157),(1460,1261090910939324424),(1461,1531279404817883209),(1462,810733700538114069),(1463,563009333223923780),(1464,4612100396326712680473),(1465,169880721203220),(1466,563009333223923732),(1467,562996686692261908),(1468,4612122914324849532953),(1469,414377898519330836),(1470,869298094524981415),(1471,16712007873),(1472,76171108339870595208839340),(1473,16712007861),(1474,99135643779503741924089881),(1475,208923115102300),(1476,7010605009111549714582),(1478,10330361346455935041553),(1479,8412616116498780954676),(1480,1531292599292960836),(1481,1711436584052170821),(1482,1441249191900200992),(1483,7379454319985005109257),(1484,1531305793096949828),(1485,103366442524836),(1486,1387155418031349785),(1487,8633859947399904207003),(1488,1031427681110368429),(1489,136901345706132),(1491,475423382946137693177195593753),(1492,99135754459968184181399577),(1493,1053948428361834670),(1494,1053946228801650845),(1495,7084401004151520624668),(1496,257520848017045989606124191776),(1497,990912328638914717),(1498,1261083214357930004),(1499,1139538264443338916),(1500,1072131336331424443777830559764),(1501,2531609),(1502,2924873),(1503,2924841),(1504,136901815607429),(1506,828761849185280148),(1507,1481701871268839432),(1508,71333560125763489279221905),(1509,257515709381282286892631621640),(1510,136901815607460),(1511,1891547581784653856),(1512,756683907134595081),(1513,1265564827779727392),(1514,29319845686869884097691656),(1515,136901949825174),(1516,9335097462319832473764),(1517,864776896871931929),(1518,2793753),(1519,1531277205324800068),(1520,3394583733124747935764),(1521,154487558414356),(1522,176480005619772),(1523,2629913),(1524,1261089811427696662),(1525,16980492478),(1526,1121513967375269952),(1527,8560320698775009263749),(1528,180758892994059742028757147670),(1529,10330505466592283009046),(1530,16779165855),(1531,10330415389651463372805),(1532,89464237222577360865640456),(1533,62870636653085369849487502),(1534,7674624745369370738828),(1535,8449599696438547349637),(1536,7379454321084650954761),(1537,89464237222577360865640473),(1538,137454121820307),(1539,64383048328718116948459667),(1540,235299515310100),(1541,1445708812874547232),(1542,1121523864859771033),(1543,68725181423645),(1544,118761685950614),(1545,136904768659609),(1546,136904768684185),(1547,136904768675993),(1548,1949883),(1549,11806208974137992675345),(1550,136901614051380),(1551,1121523865060843572),(1552,1121523864993734708),(1553,623979815286658158755778363540),(1554,972895731307806868),(1555,11806479192864883712025),(1556,1121500772766572697),(1557,130857454641328),(1558,1121523864994226360),(1559,113260906135695),(1560,89464347903039054343880729),(1561,1531292598487195668),(1562,16711983288),(1563,136904298913976),(1564,1062975419295621284),(1565,9335106449725462085792),(1566,62870636662092569238446216),(1567,72241914774010535626440844),(1568,136904298897592),(1569,963857191877664901),(1570,106115221569702),(1571,196271215050812),(1572,120411020517574),(1573,972895730300797075),(1574,118761685827731),(1575,1531279404348022804),(1576,1117010915222388856),(1577,2048193),(1578,900799093062967305),(1580,1053948428294750368),(1581,58035228545009892223819799),(1583,8412562077158187901096),(1584,109413756452999),(1585,8560302678878136598664),(1586,136904298799288),(1587,950360687720448134),(1588,65288783413198209519108231),(1589,65288783476258500376731781),(1591,8633945522391034888349),(1592,1053948428026290336),(1593,2924825),(1594,703177750965524787600768081940),(1595,8633945524590595014815),(1596,123709555335328),(1597,1013428677172789405),(1598,1013430327178428573),(1599,1121524414547656776),(1600,7010591508209480302745),(1601,3481957),(1602,7969822190145161576581),(1603,869295895099072672),(1604,123709488275606),(1605,109959283810345),(1606,139105000005820),(1607,68010010282024888819695752),(1608,7969952822025031950489),(1609,15973769406),(1610,1071982620496699568),(1611,99135754491495030840434705),(1612,1130533264211607716),(1613,7010550965916021211281),(1615,131402915176582),(1616,9298023808193663434908),(1617,8449437547608159715461),(1618,1076464776895676591),(1619,139100570402991),(1620,76473819410093777517641878),(1621,15975173135897138167840),(1622,7010550969764379091094),(1623,869295894897623190),(1624,1053943480022565014),(1625,12953493654),(1626,1139539361270268085),(1627,130854635815084),(1628,6494006103054195196039),(1629,954848893111279751),(1630,855785096216764551),(1631,9335065929974743187604),(1632,1531292598487392285),(1633,15973466291),(1634,7969952822021810364549),(1635,1697892797807722528),(1636,1556652),(1637,1134992874849968189),(1638,12148007065),(1639,9335115476717939490980),(1640,128654538801311),(1641,37480722203628425615786028),(1642,125355601207437),(1643,972895730502197383),(1644,136903694753973),(1645,1391671665465532452),(1646,1139540462392541341),(1648,455615738149967364520397602951),(1649,532369834048249402894339637383),(1650,6936804533563976491141),(1652,4624934140076169162931527503552660),(1653,12544200348022021005337),(1654,1265562078530797588),(1655,27808430103891370167140360),(1656,29319587378409656903999496),(1657,3394583733124747919368),(1658,136903627808952),(1659,17614360195764927671581866039235985412),(1660,2072766),(1661,76472970796818191319736488),(1664,10330320812410021150725),(1665,12986944727639021322271),(1668,968373436358566035),(1669,9150454357554480742416),(1670,71333560148283137287356549),(1671,212945635287622766310694371332),(1673,589386341215508318294681836407439069749256),(1674,1531274456545337369),(1675,1531277205324406809),(1676,968380035106226335),(1678,9150553440594842026014),(1679,4828668054715871008368285203902465355012055048),(1683,1531277205727518788),(1687,10330559504839942021139),(1689,3579091739247865233428),(1693,139102986404027),(1695,69954436819374779583022021798088876040),(1699,887303695062114436),(1702,106115490054320),(1705,65289669037080275546341511),(1706,972895731106570441),(1707,8117540287063797440645),(1709,812120101569144593535388164121),(1710,62871559003799854209179781),(1716,7932915188996078051353),(1719,92370185085062),(1720,756696557290659983),(1721,12433582936723997425730),(1722,10330361346456337719303),(1724,103366442524709),(1726,968379483134885918),(1728,12987070831176964505632),(1729,208924121587772),(1730,16912449657),(1736,41210287108235046039926376339363471480),(1737,74961333875435937635475576),(1738,9150553421901131186296),(1739,186923151433795),(1741,1333122667058061320),(1745,2072735),(1750,2072769),(1752,990910129817329812),(1754,10921215642751927107592),(1755,262462633281657466569179283472),(1757,262470492148165809933201719312),(1761,118211594469535),(1764,9335043396581295685780),(1765,118211795820694),(1768,118211795820567),(1769,208915598762076),(1772,1878056576125411401),(1773,1878056576125411405),(1775,1711436584052072507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755771,get4 s2755771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3ac08582d91a1d 0x235c3e9817902f6 0x197c4fd875f00f2 0xff40e786350cda) (w 0x157c2ab866b1282 0x28e44bd83350676 0xd945178a1913ca 0xd445cf410b800a)) (q (w 0x8f46c8820d06b6 0x59c03988fb0b2e 0x28ec4b080451a12 0xfec4478a4f1432) (w 0xff44a08475086e 0xb6644c883b08ee 0x197c332843b0f8d 0x364c5058ddb05b2))) (q (q (w 0x28644f28a3912f6 0x223c5278ddf08ea 0x11dc1fe894107f6 0x702335c8991076) (w 0x19ac4fd80791ab6 0x213c23b866f07fa 0x224441d87d30ffe 0x27941b7867b1132)) (q (w 0xfec21d86348d3f 0x1f3441a847708ea 0x1e4a0b7c87702de 0x2a4c43288d11bbe) (w 0x1bc03981030af6 0x110e41784428207 0x377c41b82e308ea 0x344c15c88d70ff6)))) (q (q (q (w 0xd6c5cf41038206 0x28ec11e8d91041a 0x1f4468781788dc3 0x33cc3fe8113020e) (w 0x23ec01f80730572 0x25ec15786e1055a 0x28644b0816713ca 0xfec4604785853e)) (q (w 0xa7c3c283150206 0x34240b38461074e 0x25ec0b7865f12c2 0x15b41b289e51472) (w 0x282c335869f0aae 0x40e50c89fb1b26 0x221c37083150f25 0x25843338d0902ce))) (q (q (w 0x15b450c8a3912f6 0x10ec598466b8aae 0x10dc3358d751a5e 0x11d426a83ed07f6) (w 0x23ec41987cb08ee 0x40c28a85771bb6 0x28e44bd8d931416 0x27ec34f8a1913ca)) (q (w 0x372c5318c508207 0x1fb4505859d0bba 0x293c3e687f90dbe 0x11dc41988351506) (w 0x27ec081894107fa 0x40e34f8a1912f6 0x29c37e835b1a19 0x6c44f389b305da))))) (q (q (q (q (w 0x83406180c90196 0x118411e860b041e 0x258443b8d0902ce 0x28644f28a3b1472) (w 0x1f1c41a81fc8cd7 0x152c1f683fb1a7e 0x279451c897b06de 0x5bc68f88988a97)) (q (w 0x19ac32f85190a96 0x279451c897b037e 0x5be34f855706ca 0xff423b8d3f1069) (w 0x15e447d816f1282 0x1a7c08180790aea 0x141b28a2f0216 0x28642af869e8207))) (q (q (w 0x25040e7866c8217 0x286451c897b080e 0x5be19d83350aae 0x73e5d6823d1959) (w 0x73c32c851b09c1 0x282c2ce831d0bb2 0x12427a8497093a 0xadc13c8d0f007e)) (q (w 0x5e40bd829f01d6 0x1ffc42783a70702 0x59c2308a810fa6 0x1d7c4b088d711a2) (w 0x15d431a860b0cbe 0x23ec0b789fb00f2 0x19a41a083350676 0x279451d8a3912f6)))) (q (q (q (w 0xf9c1b28a190eae 0x11da085c10b0aae 0xf9c085816f97ca 0x40e0028a2f0206) (w 0x42e07581a90c21 0x1c08d82790a2d 0x5ec40380eb0216 0x1b7c03c856f02f2)) (q (w 0x2504203851313f6 0x1ef43ec8a5107fa 0x28e44bd836f0406 0x22643e98a1913ca) (w 0x223c5278ddf1136 0x1451781030cee 0x282c0e482d88217 0x279451c897b1b26))) (q (q (w 0x11dc1fe89411432 0x6a633b88991076 0x1e402281c90381 0xff41fd81a913f6) (w 0x293c08584770cde 0x223c41d87d30ffe 0xdbc08186771132 0x28bc4f28a3912f6)) (q (w 0x144e280e9000a 0x28bc35b8a34808b 0x1752022c005008a 0x1742074c4dd02d2) (w 0x42e26e81038b3a 0x1d340e58add0ee5 0x7062ce85d88353 0x6a20e4cb270cf5)))))) (q (q (q (q (q (w 0x140228a411476 0x1f3441a8470808b 0xb665f3817a839f 0x13e2022c2db0089) (w 0x15e41c0c7cf10a2 0xbc434d440782f2 0x32da289c89b05ee 0x145e1ac834f1496)) (q (w 0x152e34e8bbf056d 0x293c3ad86950b59 0x162c4d9455f9506 0x34744e2460b8b02) (w 0x28640228237043e 0xebc67a4005800a 0x16bc5dc8878808b 0xebc1b283890202))) (q (q (w 0x108c22f8cc88c23 0x2a0c68b4635975a 0x11dc31a8833172e 0x189c003861107ce) (w 0x27e44fb896d055e 0x27f2308c0791392 0xabc60086110352 0x184603c89f9136a)) (q (w 0x4fc11e80ad19c5 0xbb4008800b06b6 0x2d0c1d18457055a 0x18440b38bd7064e) (w 0xabc0b6804513da 0xd9403c89f918aa 0x15142614611875e 0x1da2335c5c10b86)))) (q (q (q (w 0xcb4668466d8ea2 0x19be0e58cf91656 0xab2308c6110009 0x291c1cf870d02d2) (w 0x5ea34ac3650eea 0x2f1441a81010f9a 0x1a5421b8add08ea 0xabc0d489fd000e)) (q (w 0x27244fc89f712da 0x26d44a883af06ca 0x2e0a34fc04513da 0x2e6c13782b70d62) (w 0x1fec41a847107ce 0xa7c0bd87cf0f9a 0x2d0c1d184370202 0xd944fc816717ae))) (q (q (w 0x1d3439a46e1875e 0x26d4370869e8f0b 0x1b8659f88328d3f 0xe241f3878988e2) (w 0x1e4e3138cef0202 0x40434e8c7302f5 0x18d45cd838904de 0x1e8e1b28943147e)) (q (w 0x1e9e59586e30351 0xa6c5cd47a38f46 0xb823d4cadb084e 0x222c3e68bc1106a) (w 0x5040b4816102f2 0x18d46bc82b685c3 0x2c3e7813f0ff6 0xa7c156817b0022))))) (q (q (q (q (w 0xb845e283a30202 0x1a5421b845f15ba 0x28241b282af02da 0xa6a170c3af19ea) (w 0x18d61d78b9b1782 0x1a543d184370f25 0xb8424e8cf106ca 0xb861d782af0d86)) (q (w 0x4043d1c2d908e9 0x10dc5188bc5000e 0xabc34a81a915ba 0x25d45158a2d06ca) (w 0x25640228a0313b2 0x2f32003c3af05c2 0xadc238826f07ce 0x1f3c3e687fb106a))) (q (q (w 0x1b0c5a1810102f6 0x2f5c21b8a031412 0xd941d783a3053e 0x5ec54882b685c3) (w 0x2d0c5cd810104de 0xc9c4a18a3f175a 0x1eae1b283a3053e 0xbb420986fb0ed1)) (q (w 0xba43d4893e8f6f 0x31842ec872b0f6e 0x33c43c987ab055a 0xe8c19386c3093a) (w 0x115c21b8365075e 0xabc02282e117ae 0x1af451442e182ce 0xf9c5cd826f056e)))) (q (q (q (w 0x1f343fd883508e2 0x2d0c080817b0f9e 0x10dc14f82e1145a 0x1c0b38bd70746) (w 0x1dfa003c365075e 0xb866ba8d2f09aa 0xba60bc8bdd0b59 0x1430880070d3d)) (q (w 0x1fec6da8ba2800f 0x22343e781350f27 0x5a40b0829f02f2 0xd94523839f0282) (w 0x2f1456e47a9875e 0x270c3138cef0202 0x6a44e347ab86ca 0x24ac3d489c30f56))) (q (q (w 0xebc4db8b5519e2 0x1c4de86c3008a 0x1e00286110d3e 0x3322022c00f0985) (w 0xff458a41a988c6 0x2a0c2d846118c5e 0x1ea658d846c8d3f 0x1eae13588111b35)) (q (w 0x1ede2ce85df0b81 0x5e23dcc1671501 0x19da3ddc2b91522 0x15dc33d47bd8c4e) (w 0xabc22786948aef 0x1f0631786768d2b 0x1a5216ac35905a9 0x1b9c3b74695877e))))))) (q (q (q (q (q (q (w 0x1a5400346e38dc6 0x5041ab4007800a 0x32c2b080de8d2b 0x1e842e880a70062) (w 0x1edc2a2863f0986 0x16742ef81390b86 0x2e6c1378b168dcf 0x2d0c5d7829f0202)) (q (w 0xd940b383270746 0x4ec00b47c39386 0x1b9c47347c58272 0x33d41df8bdb1296) (w 0x8d410f82370426 0x189c67d89c68dcf 0xc9c3e18baf0c36 0x26f415783af02ce))) (q (q (w 0x26d44a589b700f2 0x1b9c10f82370456 0x1f0e1b084888dcf 0x1f2649188df0832) (w 0x122463b836111f1 0x1f5c20c8d688faf 0x87c11582130f92 0x1c37383bf046a)) (q (w 0x13740d64007800a 0xd4407141ad89b2 0x1f2609384908dcf 0x143a3ebc59d14c5) (w 0x1fd62c687ed8962 0x204656084c70a15 0x2f3a3e2c1270f89 0x22c3fa48158f9a)))) (q (q (q (w 0x1a4637286908feb 0x1b9628680310a09 0x12410c4c70a09 0x49c2e14825875e) (w 0x21066728388904f 0x1c2f488251539 0x1b4c3a14007800a 0x13740b485d6904b)) (q (w 0x21761b287b89093 0x1dc2430c70b16b9 0x193c52e48638e1a 0x1f840e648678df2) (w 0x184408088d703e6 0xff44e9875f14a2 0x2af44eb48698c5e 0xebc1b28ba3178a))) (q (q (w 0x24d4434873490ff 0x255443f81390b6e 0xd9450d89b9142e 0x4ec3c945b7875e) (w 0xa7c0bc88ab0f9e 0xe7c0a0816302ba 0x18142db84611502 0x5b41b283af0e8e)) (q (w 0x1e411b82af0cd2 0x28444dc89ef0d86 0x1dc22dbc005000e 0x16da3c9c70d08c6) (w 0x32d431a45b78d22 0x16dc31ac1cb075e 0x140038a17055e 0x4e45d68388800f))))) (q (q (q (q (w 0x1c3698b828b6f 0x30c06e4005800a 0x21a61df8744800f 0x135a002c2db0009) (w 0x1d407644d79096 0x13c42ae867881db 0xce40fe455d8ade 0x126c37586989097)) (q (w 0x22066cb89cc90ff 0x130a443c4c90ba1 0x211445748bf8a8e 0x1b7a422c6ef0952) (w 0xac07146df949e 0xcfc23b48c181ca 0x23a63758b6e9187 0xe7a47cc6650cf1))) (q (q (w 0x2a0c619492d854e 0x25360fb8676927f 0x1cfa13fc2f904fd 0x223c4488ae70abe) (w 0x129408985b492a3 0x270e1fb875c92bf 0x1d1a4f1c56709c1 0x225446249f98bda)) (q (w 0x28ee2fa8a9c942f 0x28fe11a85790cf1 0x38c072802b016d 0x290e0958388816f) (w 0x682539c57f0d19 0x1d1a53cc08f025e 0x19142e34a7d8bfe 0x2ade3798766953b)))) (q (q (q (w 0x2d3a55cc44f1875 0x2b842d94abd893a 0x2b060ad819a8b67 0x13d256cc9e30edd) (w 0x1bd43934adb893a 0xe8c029819c95d3 0x2c960ad85d2962f 0x103c2408717152d)) (q (w 0x1db238bcbeb0e1a 0x2a0c6604b278df6 0x189c33b888f165f 0x2d0e02f8c9e9663) (w 0x17525a3c0870341 0x28a575c15b15d6 0x20c249478d8f1a 0x2d762d285d2969f))) (q (q (w 0x2dbe4c386b91321 0x2e2e3bc883f0951 0xe2c5cbcbc50535 0x2e9605680e6973f) (w 0x2ee637b82930d4d 0x1a725dfc7130edd 0x65a5e1c8751906 0x3725e7c129010e)) (q (w 0x3292600c0c90642 0x16742ea4c33865a 0xd9465e8bd69877 0x1d3465a876a98af) (w 0x31b624e8cea98bb 0x1202639c05b0559 0x1fa442d4c9d860a 0x1dcc6198b60993f)))))) (q (q (q (q (q (w 0x1202652cadd0eea 0x12cc2df4cad869e 0x176c5594cb78bde 0x32f62228ac29567) (w 0x2e6a660c3210559 0x19143b64cbd997a 0x338e2ca872699bf 0x30ea5d0c4231741)) (q (w 0x12742da4ce582d2 0x33ae2ad847699cf 0x16543464cfb87f6 0x207267fc5e319fb) (w 0x34161ba81c7838e 0x341e2df80390b81 0x278a678c22b19e1 0x8ac33d4d0d8da6))) (q (q (w 0x344e3138d969a23 0x16d268bc23702e9 0x209268dc10f0c52 0x16cc6044d1d8c02) (w 0x347e38687748b67 0x1a122f9c5f314e1 0x171a538c5950bc6 0x1a2a690c137096a)) (q (w 0x23c4e54d238b32 0x2c563198b149a4b 0x295a694c6c10d39 0x204c27a4a578166) (w 0x34b638587749a57 0x13d2698c11706e9 0x1236245848d0d8a 0x34a624582771a51)))) (q (q (q (w 0x1db269ac30b0531 0x10843b54d378842 0x1234409873e9a73 0x170a246c0790d8a) (w 0x1cdc4ee4d3d8966 0x208637288209a7f 0x1d346a0c41f0ed1 0x1d343c94d438e02)) (q (w 0x35262c2868c9a8b 0x174a6a5c7971145 0x90c5844d4f8bbe 0x35661e283889aa3) (w 0x1f761ba87dd0399 0x170a6afc3cb13f1 0x17026b0c5c10a8a 0x235c3af40298052))) (q (q (w 0x359611286769ac7 0x1a726b3c34108e9 0x1a2a6b4c2770d6e 0x1b1c3a14d6b84ae) (w 0x35d6124868c9adb 0x35de2e8805d0ba5 0x35da26fc4df0bad 0x1d0a6bcc59d0bbe)) (q (w 0x16c2ea4d7b8bca 0x361e2c7868e9aff 0x362624581150b61 0x1d0a1bfc37f0d4d) (w 0x1a8652d8a9d0d42 0x296e37986f90985 0x2a5254ec07502f1 0x2aea54ac59d0bba))))) (q (q (q (q (w 0x362e2ce85e1025a 0xe326c6c5810a1d 0x35da162c389058a 0x12cc2e34d8f8e56) (w 0x169407f4d918266 0x364e0a8811f06d2 0x19b26cbc5a10b81 0xc8c391466d8de6)) (q (w 0x137e0ac84de9b33 0x34f254cc1591531 0x35dc2484d9d8b42 0x16fc39587669b3f) (w 0x1d1a6d0c53f0a86 0x168c6bb4da5878a 0x36a62f487469b4f 0x39a6d5c3f706e5))) (q (q (w 0x36ce2c98daf815e 0x14126dac5810e49 0x13642c086c90966 0x36f615786da9b73) (w 0x1c926dfc23108e1 0x4c45864dc18e16 0x371627085d0961b 0x174a6c8c5f71b21)) (q (w 0x1cbc3524dc78b46 0x373e69f89e49b9b 0x34d43524dd5982a 0x375e3978d358d52) (w 0x67a6cec1211b39 0x55c58b4ddb8106 0x373c3638dd4962f 0x377639d89dc9bab)))) (q (q (q (w 0x37566ea85ed13a2 0x373a6f0c6f70d59 0x1d3455b4dd59baa 0x37962fc87469bc7) (w 0x34a444d88bd0e7d 0x266c4f289830d82 0x34a61d683bb076e 0x379e0ad85e11821)) (q (w 0x27926f4c44f0749 0x27646948d3f13f2 0x34a66ee89d11baa 0x29726eac6450b7d) (w 0x4cc1c54ddd8c8a 0x14c02a8aea9bd7 0x37be36a8c0c9bdb 0x379264ecc9d152d))) (q (q (w 0x18043a34df18776 0x18043668c149be7 0x37d61848298982b 0x6d62d381b501fd) (w 0xe226fbc461074d 0xa3459a4df98756 0x12344854dfb8756 0xfdc238448d9a52)) (q (w 0x37fe04585069bfb 0x3806508873b1451 0x218628d858310c1 0x4c00780151115) (w 0x116c57f4a099412 0xbb45b08bad15ff 0x222a701c35b06a2 0x792702c11f025e)))))))) (q (q (q (q (q (q (q (w 0x305a703c64b015e 0x1542724e098d8e 0x382e282850f0ace 0x131e01c85bd098d) (w 0xa622dec5f10e85 0x1a9c35283070076 0x1bcc55387670e52 0x8e411288de9c1b)) (q (w 0x2c8e11b8b229c1f 0x22d2708c627167d 0x24740078013002a 0x18e42d18aec9c27) (w 0x3856395877295db 0xbb270bcadd17d5 0x1dac3b3830f07b2 0xdc01682c89c33))) (q (q (w 0x56c2f385d69c37 0x387e38186aa9c3b 0x10041b982f90ec5 0x36aa710ca4f158a) (w 0x30dc4b94dab84d6 0x328c1458965000a 0x25c40b481611062 0x388e1d783651746)) (q (w 0x2f041c480f11061 0xe7c15384131c4b 0xd944bc8bd718ae 0x1cec4bb4e27875e) (w 0x38ae1d78c349c53 0xe1c56e82850c69 0xd944bc845f0826 0xf8407b4e2d875e)))) (q (q (q (w 0xaa417688310d22 0x3de1b28979050a 0xf861d78c351c59 0x389c4bc8e2b0c69) (w 0x1cec4b843e187c2 0x58c09a88309c4f 0x8741148945124a 0x31944b94e2d81e2)) (q (w 0x16bc24e862712da 0x5d43e58a830b62 0x315c56e8ba112ea 0x4e409a896f1062) (w 0xf844be83af12f2 0x38b407881010282 0x73e0e781749743 0xff471681010282))) (q (q (w 0xf844be8ba1124a 0x38be1d78c57086e 0x1f2a70dc3011c35 0x25bc0ba893f927e) (w 0x249471788310276 0x4040788e2d1742 0x2e860a083e112fa 0x30dc716ce2912e1)) (q (w 0x17247114e2f875e 0x38bc0b685a90c0a 0x2e861d787471742 0x2e844b78cf51c4d) (w 0x25b44bb83af09ce 0x366a5d0cb830da6 0x133c3cd4a919522 0x25e4652479b80f2))))) (q (q (q (q (w 0x388e2f28cd89b37 0xebc1b284171b35 0x16c7128ba112d2 0xd9462283af06ca) (w 0x2e865d08969075e 0x1d126cdc44b1259 0x38be1d78e258daa 0xf9c21b8b1512f9)) (q (w 0x2f5c5d689250452 0x25e45d5896907c2 0x2c561d78ba1064e 0x5ea713cc2d1c4d) (w 0x25b4548c0791522 0x389c3588e318da6 0x259458a896f12ee 0x308c11481011c5e))) (q (q (w 0x2eac5d68969124a 0xd9419383e112f2 0xf865d08bd7075e 0x25b2548c1011521) (w 0x2a463588a910da6 0x2b0c41883091971 0x238422b812305da 0x8a41198945124a)) (q (w 0xc264bc8213043a 0xafe15f8a9112c9 0x1e8a07bc28d01ed 0x3823d1c0730682) (w 0x1d120eec0e503ba 0xe1c1d18309057e 0xd941f083891782 0x2e845eb83af064e)))) (q (q (q (w 0x1ac41098e30857f 0x25a465e8b830912 0x40407b8965057e 0xf845e08389070e) (w 0x2e845eb83270746 0x3de1d7836512f2 0x240c1d789f91c59 0x56c2ea40f781ee)) (q (w 0x9ac13689e0857f 0x25ec39b897684db 0x1f5a07bc0f70613 0x127434e43e18bba) (w 0x11c2418c26b0faf 0x17dc53148e1842e 0x25de22f839e928b 0x25e62cc825b01c9))) (q (q (w 0x67a4bdc07302f5 0x1be454b49e19bda 0x2c56399838a9523 0x2e862ce85dd1a79) (w 0x176265cc3c513f1 0x174a713c7770e56 0xf146f24e2d8e56 0x38be31385ae878b)) (q (w 0x1762718c5790cf5 0x89c0bd4e338282 0x36d63858db49c6b 0xb4a71bc2530909) (w 0x17d44124e39850e 0x38f61dc87489c77 0x25d271fc5fb0e85 0x2daa720c96d1062)))))) (q (q (q (q (q (w 0xeec53e4ad395a6 0x390e386840e94fb 0x1a3a418c6c31061 0x1d12585cce31616) (w 0x1f52722c6d50772 0x240c4b68115046e 0x17942f685e912e6 0x3dc4b38e2912e2)) (q (w 0x1b1c3698e4092e7 0x1f444b987430d62 0x259440d881d1906 0xeec4fc49739c8a) (w 0x25cc5ce89031c83 0x3dc4b38e2912e2 0x9b41dd890292e7 0x391e40d87fb04db))) (q (q (w 0xfd40808abb1249 0x36ac1b9837712fa 0x1ac4369896d1c8e 0x259c1358cf516be) (w 0x25bc2ef859d01ee 0x2496714897112e6 0x25944bec6d51c79 0x25cc4b785df124a)) (q (w 0x1d12492ce2912e2 0x25a44b9c6d50792 0x2dfc4b44dab924a 0x1ac41364e3d924a) (w 0x25b441888a30ffe 0x25d46d589650da6 0x259a136ce3d0d8e 0x240a5cec0f7173a)))) (q (q (q (w 0x1e5c1368b9d13f2 0x25d44b688311146 0x25c471e86c70da6 0x9b66d589651c52) (w 0x125c418c1010b85 0x1e472387ab06ee 0x1b4c481897512da 0x2d7c6af86b10d8e)) (q (w 0x25bc2ce85df19ea 0x25a46d5896504da 0x3dc4b3826b124a 0x2bea07bce2912e2) (w 0x3dc184426b8c4e 0x9b601d84c081ef 0xc2637c858f0e4d 0x96c3d5c5990d19))) (q (q (w 0x16742ed8cbe84b7 0x24962108ac89207 0x242a4b2c70d17d5 0x1514263490b9a52) (w 0x259e1d78c56898f 0x242a4b4c59d1a9d 0x4cc702496d9b12 0x25c62fb8d9c92df)) (q (w 0x27aa4bac5ef1309 0x15046d049858756 0x2e762fe8d2493d7 0x381a62bc3b71bdd) (w 0x17746dc4d2584aa 0x14a631e85289a53 0x1b7a4e9c74d13a5 0x88442546df8c62))))) (q (q (q (q (w 0x2a662f58a989097 0x31c2292c52510c1 0x1b0c6ad48618752 0x184611886109a9f) (w 0x3172085c5dd0215 0x8cc3d14c5d875e 0x144629785108f47 0xf26adc6c71c19)) (q (w 0xe4408403d8c62 0x2144f340398a16 0x3c46254811932a 0x187431285189897) (w 0x2dbe6458b6e8c3b 0x2cb662a8b2d121d 0xada13ec27d06ed 0x2e2a62ac2a300ce))) (q (q (w 0xd6c3934b8b81ee 0xdea6cec6fb1b13 0x186c1f385af159a 0x6f26d0c7670ed2) (w 0x7a40f5800d0482 0x2ad266accd50536 0x1cd26d5c74f0c82 0x217c4574db98d22)) (q (w 0x151e2a3876c9bdf 0x1a72702c3af0e8d 0x28d2703c3771a96 0x38a639c8e0d8e76) (w 0x1db218dca2d0635 0xc6a71ec6fb084a 0x332218dc6390c92 0x2cac386830f1c32)))) (q (q (q (w 0x53418d8a6f0ece 0x1a1218dc74d145a 0x96a516c5950bde 0xf04521425b8bce) (w 0x1f2609d87c89487 0x1f242e284fb0b81 0x39262d185d89c8f 0x16b2725c6230b59)) (q (w 0x293c54186311726 0x393e17882829c9b 0x66a5a3c12f168d 0x37aa728c151023e) (w 0x24ea5cbc133172e 0x395649a8e538e76 0x286c72bc73b146d 0x283c39c8a249cb3))) (q (q (w 0x237c11789229cb7 0x86411188dc845f 0x192c3454223845e 0x176c6ea422f8b1e) (w 0x37e61b28df89cbb 0x230a72fc3fb0ebd 0x12d46ff48c38466 0x398639785c49bff)) (q (w 0x398e0a4821d02f1 0x14be33c852f0ced 0x1de267bc0f719ed 0x3dc3be477981ee) (w 0x1e2e07b878a8efb 0x1e1a3bfc0f70efd 0x3dc404478781ee 0x202e07b880a9013))))))) (q (q (q (q (q (q (w 0x1e0a402c0f71009 0x3dc171478381ee 0x343e07b8d0e85c7 0x80a3e3c0f70f8d) (w 0x3dc6db420381ee 0xb8607b82e09b6f 0xaca123c0f7048d 0x15b439340f781ee)) (q (w 0x39962b787c68567 0x2862733c7371321 0x244a734c91f0bc2 0x39a673485df0bf2) (w 0x39ae4ff85ed1221 0x39b608e812913cd 0x1f1a737c7871011 0x39aa19fcdbb067e))) (q (q (w 0x2d6a735c73d1cd2 0x9dc4c54e71822a 0x6f40f44e739422 0x39d600680370066) (w 0x39de18582ff0e41 0x540078013116d 0x1e2c28c4a239446 0x19543208e129cf3)) (q (w 0x15bc26584f09cf7 0x1f0611887c09cfb 0x24760e5891d07a9 0x39fe2d281610ba5) (w 0x151a740c6f30e4d 0x390c5f545478a8a 0x3a0e2a085069c87 0x12b46b08d07005a)))) (q (q (q (w 0x86c11389229d0b 0x3a1e0868932844f 0x179c3474e89822a 0xeb41934e8b84ba) (w 0x56c1d983a09d1b 0x13842eb4e8f8e66 0xb94175842a9d23 0x3a4e1d58b9a8857)) (q (w 0x328a584c5eb1611 0x1dda74ac12f075a 0xfd46984e9795ba 0x3a663138d649a63) (w 0x12d409885f70b8d 0x171c01685069d37 0x207c4634e9d896a 0x3a7e13b82ba903f))) (q (q (w 0x682750c15b0745 0x3712751c19f01e2 0xdea752cd790b3a 0x31cc1d04ea784ee) (w 0x16c6344c73873e 0x2b061d98ac098d3 0x3aa60a881210339 0x1242755c15b033d)) (q (w 0x9340cc8129023a 0x331e663873e9d5b 0x2e5e1b283ad172d 0x341a72ec59d1cb9) (w 0x202a757c6450b3a 0x1432758c3e907e6 0x9dc56f4eb3812a 0x37166bb8dc49d6b))))) (q (q (q (q (w 0x3aca75bc3fb0f8d 0x127459e4eb38bd6 0x3ae611b8474967b 0xe9275dc6230eb5) (w 0x2b9c39f4ebd82b6 0x35fe02f8d7e95cf 0x11da75fc05f09c1 0x9bc1bd4ec186e2)) (q (w 0x2dce5b983749d87 0x1d6a762c1150f1d 0x2c6c15d487390e6 0x1642704b1b88ee) (w 0x3b2624e8cee9d8f 0x1a62765c115189d 0x39e213fc69d04fe 0xbcc7374e79820a))) (q (q (w 0x39be24e8e4a85e7 0x11da766c7831151 0xcec15d4ecf8406 0x35cc2be427384e6) (w 0xdb40ae8c069ae7 0x14d433d4c078b42 0x203a29ac57509f2 0xd0c03880690efa)) (q (w 0x203e03c84f88687 0x3b460a2814b0f15 0x291a769c3ef0eb9 0x8dc6fe4ed58756) (w 0x3b5e312867a9bfb 0x2ffa068c0d1041d 0x13f43564bff826e 0x18ac2bb44fd8a02)))) (q (q (q (w 0x15de4ed873e8a03 0x1f1a4edc49d16a1 0x11fa2b9c84b0ae6 0xecc6f4447f889e) (w 0x3b663138dd89097 0x176276dc2391acd 0x1e5c6984edd80aa 0x3b865418b4c9dbf)) (q (w 0x35ba771c1190efd 0x11846b7c20f00ae 0x248a772c2411bee 0xc5c1524ee79bee) (w 0xdea774c2b70576 0x3322775c27707ea 0x2960528eed883a 0x1462777ce5f0ddd))) (q (q (w 0xeb46584ef18996 0xeb41d14ef38dc6 0x3bde14182b49deb 0x248277cc3ed0eb9) (w 0xe8248ec907123a 0x3bf61d98efb889e 0xe82654c6e31951 0x30277fc6e31496)) (q (w 0xd9477a401b8036 0x1fbe3f78ee88183 0x2562774c3371009 0x1b8c70b4f019b46) (w 0x2b763718adc9c2f 0x3c0e318862310b5 0x1ab219ec33d1dd1 0xdca774c6f30d92)))))) (q (q (q (q (q (w 0x10ec4024f0587de 0x3b0c6674f078872 0x333e3798aa707ce 0x3b0e107856b0eed) (w 0xdea6fac0331be9 0x1bba1ffc27107fe 0x3c2e3b18f098a6e 0x1346268806b09e9)) (q (w 0x3c364848ccd1295 0x292a787c7010531 0x1b8c1764a4b8dc6 0x111e371844685db) (w 0x2e025b3c6e316cd 0x1b8c20a4b818dc6 0x2eb63718bac882b 0x10325d5c6e31755))) (q (q (w 0x1b8c637440d8dc6 0x31de3718c7698df 0x2b0a430c6e310c1 0x1b8c62c4ac38dc6) (w 0x103e371840e98b3 0x3342209c6e30825 0x1b8c65a4cd18dc6 0x32c63718cb0996b)) (q (w 0x3a4ebc6e313ad 0x1b8c009400f8dc6 0x5637180148027 0x145a337c6e30cdd) (w 0x1b8c1ea45178dc6 0x116371804487ab 0x1c5a2dbc6e30b6d 0x1b8c16a47178dc6)))) (q (q (q (w 0x18d6371863485ab 0x31c262ec6e318b9 0x1b8c55c4c718dc6 0x2d4e3718b529573) (w 0x32920d6c6e30359 0x1b8c65e4ca58dc6 0x38663718e18997b 0x3a5a701c6e31c05)) (q (w 0x1b8c7214e978dc6 0x2eac1d4838e8dc7 0xbee17d86ee9c87 0x248a45cc00f1171) (w 0x4c4594f11999a 0x390a789c00f002a 0x1c3464a4e438516 0x5400988b8992b))) (q (q (w 0x1b2c1448de09173 0x3c5639687729bc3 0x3c5e0a984611502 0x21f278ccadd1991) (w 0x347a78dc00f002a 0xfdc3b14f1d88c6 0xfa41f988089e3f 0x3c8e1fe89269e43)) (q (w 0x3c9648a81151349 0x241a793c23311b9 0x3ca65b688ff022e 0x3cae11d824311b9) (w 0x3cac491824d11bd 0x3cb620a876c9e57 0x108c5d78add1259 0x2eb4557492d86ca))))) (q (q (q (q (w 0x3bd2557c45f15ba 0x4a445b4baf8552 0xa347494ef5823a 0x117422b82ec9e5f) (w 0x13942b3876e88af 0x297637d8a5c9e63 0x1c54796c70d1e59 0x3cd61428e929e67)) (q (w 0x3c00a8013002d 0x3cde183876c802f 0x23fc09181351169 0x2ebe1b28bae9e73) (w 0x3cee2ca86d70e49 0x316a79ec0510591 0x3c6a62dc1411df6 0x382c79d4efb8026))) (q (q (w 0x1e2a705c35d0dae 0x1a2a78dc1070226 0x2e241764f3b8b06 0xb542424f3f88ae) (w 0x3d0e12b8b529e83 0x247a7a2c73b1351 0x22ca7a3c941021e 0x2eb46fc4f498e76)) (q (w 0xd94557839f054e 0x2eb415389769bf3 0x3d2e1808adc92ef 0x141a7a6c39f0592) (w 0x32c27a7c5890962 0x26147a38f51939e 0x26160808365178a 0x1a4439a80fd0925)))) (q (q (q (w 0x32c456e896701fb 0x2e8c5e2828b13a6 0xd946fd8df9130a 0x3d1423281010e72) (w 0x273c1538e42930b 0x27147a38cb3188a 0x390e1b281011bf2 0x24b60df84191259)) (q (w 0x32c408788d91211 0x366c5d548d99256 0x2f14145892d11b2 0xd947218ba30712) (w 0x25cc4cc48d98202 0x1ce44c288d9135a 0x115c5d68f3491b3 0xff45bb492d88ba))) (q (q (w 0xd944bb8a42930b 0xc8c79e816a92ef 0x2eb4153839f125a 0x24b6091838506ca) (w 0xe7c39a82a716c1 0x58c22b84950926 0x366e56e89669487 0x2f341428a4302d6)) (q (w 0x48c1b285c9125a 0xa14658492d826a 0xc9c5d68a43979a 0x38a44bb8df9125a) (w 0xa9c54f80fc925b 0xe7470d845681fb 0x2f1456e839e92ef 0xe246fd80fd06ca))))))))) (q (q (q (q (q (q (q (q (w 0x366c5d1828b06ca 0x3d3207ec365178a 0x5fe1c2836502fe 0x5fc09f897702d5) (w 0xa1456e416b81e2 0xd941cf816b179a 0x1cec5bb893a82d7 0x5fe2098e5707ce)) (q (w 0x236407e816b054e 0x16a42e48e29125a 0x5ac5e08f4882d7 0x5ae71480fd01e2) (w 0x3c40058157027d 0x38a42d480fd02d6 0xc9c0bf40fd925a 0x38a449680fd1486))) (q (q (w 0x1cec4df40fd91b2 0x3f607e8f44827f 0x26b20b5c2ef0f8d 0x1ce407e83b90756) (w 0x5fe31d89b281fb 0xe161768b6115fd 0x1a3a46cc2391c61 0x1b543a5492d8b32)) (q (w 0xe3a521c5ff12ef 0x146254fc12b175a 0x189c5f04aff9e36 0x18ec32580149783) (w 0x205640a817897c3 0x348a1c0c38102f1 0x6a46684d9b84aa 0x5fe325817e8353)))) (q (q (q (w 0x37e637a84af0d59 0x103420e870d1701 0x143c2b084e49703 0x16244d94dfb8a16) (w 0x35963318d649c37 0x34c2718cc610921 0x188c3e34acd959a 0x1b3c3a44e438c62)) (q (w 0x37a61d88de89e6b 0x2e22766cecd0ddd 0x1dfc783445b88b6 0x117622e83a69713) (w 0x5d479ecec50f95 0x3d562c587269ea7 0x290a16cc2d908e1 0x8747a94a43879a))) (q (q (w 0x1cec48c4f538292 0x3d6610e81749eaf 0x21e27adc73b13e9 0x2b146984b6596ca) (w 0x6cc0f24f5d8f96 0x30a62308c289ebf 0x1d127b0c3f71579 0x1ba41594f638d9e)) (q (w 0x3d9639d8a1e8567 0x26ca7b3c22902f5 0xbb27b4c6390c92 0x10545374f6b8df6) (w 0x3dbe56e8cf89edb 0x1bec7b8ca4b0901 0x287a7b9c3b106ba 0x5247ac4f7594fa))))) (q (q (q (q (w 0x1da437d8cd09eb3 0x1e4e3a68793082a 0x2b3e13b849d159d 0x325a5bdc27716f5) (w 0x1b1c5144f778af2 0x1dcc6a18a4a9ef3 0x145e38c85169a87 0x2efe3a68bbf152d)) (q (w 0x259620a8add12c9 0xeec3a34f7b8852 0x29ae3498a6a9efb 0x25ea5c6c2351719) (w 0x17ec4124f7f846a 0x3e0e39d89909f03 0x31ca7c2c7971195 0x336a5bec39f16fa))) (q (q (w 0x9dc6d0837b0dd2 0x3e2619583a49f0f 0xed438bc44f0e2d 0x1d347bd8c8c9f17) (w 0x3e3e7c5813e9f1b 0x5da7c8c6cd1c7d 0xc1c14c4f939776 0x33e06782ec9f2b)) (q (w 0x3e3e7c787391469 0x1aa27cbc6291281 0x279a787c6a51e1e 0xa5c3544f998106) (w 0x1cec7c74f9b896e 0x3e7656288ca9f1f 0x3e7e43c87d31efd 0x3d027d0ca4b073d)))) (q (q (q (w 0x4c4424447888e 0xdea7a0c015001e 0x19b416a4bbb9776 0x1b8e22786e28cdb) (w 0x3e8e2b6835f0e4d 0x1daa7d2c6f90e4d 0xd443924fa78c82 0x30f61a88c3c9f53)) (q (w 0x3dba7ccc08f1f31 0x385a7d5ca970df6 0x287a7d6c6fb0e26 0x3dec7944faf8bf6) (w 0x24ea7d9cda11f63 0x207420a8ae1169a 0x45470b837b0e1a 0x3ca270bc3e71232))) (q (q (w 0x228c3cb837b12ca 0x1bec70b86b70d36 0x259613b83e70dd2 0x9dc4b2874d1f65) (w 0x17243a283bb1c02 0x24c408b8f8692cb 0x1b4c4f9874d1ef6 0x25961f389650d62)) (q (w 0x27d270bc6b70d35 0x320c70b4f879f5e 0xdec6d0881b0dd2 0xc6c50e4faf84ee) (w 0x4547c38faf1f67 0x3eba7c3ca6d0e9a 0x27cc4fa81150e9a 0x1d0c1dd86d3121e)))))) (q (q (q (q (q (w 0xf9c4b28f870e8e 0x25967148f451f56 0x3d647c3cda312b5 0x1d141dd8f8f1232) (w 0x16bc43c87d30d8e 0x24627accd5b0c36 0x1d141dd8f59022a 0x8a449b4f598d8e)) (q (w 0x259439d8f589f5f 0x25967c18e291e8a 0x1d143a183bb0c09 0x17245678e009eb3) (w 0x3ed65df8f589c03 0x16a42e484e70cd2 0x3edc7bd8e529f6f 0x25947a28e01022e))) (q (q (w 0x3ca43268a6e9c03 0x2b3c18d4fb794fa 0x17242d48fb51f6e 0x2cb427a431b89ce) (w 0x3dd67ba89189f6b 0x2d962d7822916c9 0x3ec453e8f7b126d 0xc6c7d98acf022e)) (q (w 0xc6e7a28e0112ca 0x1a94353854704d9 0x1b1c3798c8d0e52 0x3c2b580de8a8f) (w 0x1ab426080350062 0x3684180836304de 0x3ca4215871d0e4e 0x18e4326867d0cfe)))) (q (q (q (w 0x17247ac83bb0c92 0x1d0c3798f8f08ca 0x151c3b286c70e8a 0x19f62738d5b0b52) (w 0x3d1233fc457041d 0x3e0c4b2831b0cfa 0x54c0cf431b9c52 0x1cc119880c8cfb)) (q (w 0x2596419846e8ecb 0x1bfe37f86550ecd 0x1db26d0c06702f1 0x1c1620a82ed0e0a) (w 0x2f663808f3717b1 0x1dca700c27106e5 0x1ac15c4f379c32 0x351e01a8d469eb3))) (q (q (w 0x3aba74ac3651d29 0x1b246fc4eaf8bb6 0x3aa62f08ea89bf3 0x32f2124c2491a45) (w 0x122c5c5447988f2 0x2e2e2ef8ea48917 0x2aba1c2cbad0709 0x11540524aaf8756)) (q (w 0x11e61d48478814b 0x2e0265ec3b31571 0x1b4c3a24b818842 0x2b743808a969a47) (w 0x329c6398635196a 0x391418d8365075e 0x1db43a88f6a8637 0x1c3c39247018ed6))))) (q (q (q (q (w 0x5ea752c581194f 0xe9a7b5c23300ea 0xc6c7144f8f8e5a 0x115c64d8f3e8637) (w 0x3cfe11481749937 0x23fa7d8c1b30419 0x14227d9c231046e 0x8cc40a4fb780a6)) (q (w 0x26743fb481580e6 0x1c7c19187749f73 0x104c38686f30d92 0x3d42191c74d191a) (w 0xeb41b28e95178a 0x3eee04381989ea3 0x37243a8830b19a9 0x249a66acdab0eda))) (q (q (w 0x24ea7dec905021e 0x335455a4fbf822e 0x24ea55ac4270c9a 0x261a66ac919021e) (w 0x1acc4c84fc1925e 0xc6a7e1c1d7131e 0x1afc4c7431b8e72 0x287a7e0c92f1f82)) (q (w 0x1acc48c47ad8f5a 0x1acc49c4fc5922e 0x104c69d82ec9f8f 0x1afc35989f49a77) (w 0x27cc35c8a289f93 0x544a74fcb9f92 0x5400784949f9b 0x3e743e54fcf8026)))) (q (q (q (w 0x3f4e03c877a9fa3 0xdda7eac4eb0cf1 0xa920a2c145038e 0x193c77d40438086) (w 0xed462041c78c7a 0xdde3298d36854b 0x171a7ebc25318dd 0x12fc5f78fd9806e)) (q (w 0x215e42b817a9fb7 0x80a7eec0790d8a 0x80c23a4fdf87d2 0x3f8e065820e9fc3) (w 0x26ca221c2e30885 0x2fda7f2c63d0c9e 0x193c00b4fe78fa6 0x3fa632980178c7a))) (q (q (w 0x130a0ecc1d901b9 0x4944f34feb8a7e 0xdec17884769fdb 0xd0415d42f187e6) (w 0x4c00a848e9fdf 0x17127f8c4bf0972 0x3c02280150926 0x1df43f740458026)) (q (w 0x52e0a58da08efb 0x2b223f7cec10575 0x1ffc3f74da19ef6 0x1ce448f47ef9076) (w 0x3fce06180de9d83 0x1db43a886fb088d 0x130c6ea44478ed6 0x1b246e68d3c9bab))))))) (q (q (q (q (q (q (w 0x16fa6e6c6f30966 0x26fa7fac63d0b3e 0x4346824ff78e6e 0x3fee565817a9ff3) (w 0x111e329823f088d 0x27d27fcc1491ff1 0x12027fec8f70af2 0x27ea7ffc35d077a)) (q (w 0x253a800c8fb00ea 0x4c70982311ff2 0x5c3d08015001e 0x10ac67c8e190c7a) (w 0x1d344338df11ef6 0x3445f401787ce 0x53400b8faa9ff3 0x35143a68f36802f))) (q (q (w 0x34b439d8f129e6f 0x118479b863d10ce 0x1d342318e189e6f 0x2eee5dd817a88c7) (w 0x34e27d5c3f5021a 0x2f1c27b4d398ca6 0x4345658d16978f 0x125c4754d1787ea)) (q (w 0x1dac39586e90b8a 0x4044ce83e719be 0x23ae44d86451f3a 0x400e322847d0d11) (w 0x3dba6a5cd4b06f5 0x1e47314f6f94ba 0x9e4250869ca00b 0x103c38042798d86)))) (q (q (q (w 0x1c062c786848943 0x37563228d071ba9 0x4f2803c57f0d09 0x1624342500981e2) (w 0x7140f445898bde 0x8a413b8faa838b 0x356c394837ea017 0x1bcc55b8c35154e)) (q (w 0xed43a3437f8d8e 0x1be43958dd49ab7 0x19148018cdf0ed6 0x37767d68ddc9bab) (w 0xd04120892d11ed 0x24ec73182bb12b6 0x23ac80587cb0fee 0x27d44c8807904ee))) (q (q (w 0x23ae2f886450e76 0x19162f886450d41 0x34ea350c3b11a99 0x1641074d3b9c7a) (w 0x3ea63868fa880b3 0x14627d6c4571a59 0x111a801c5750ade 0x201c10144478842)) (q (w 0x403e2b78806a01b 0x404649d822b1231 0x18b62ba862d0cf5 0x2da7f7c0771fdd) (w 0xbb205bc0e3061a 0x17dc2df501386a2 0x17dc69e50158966 0xb8e171882ea02f))))) (q (q (q (q (w 0x2fda680c06f1a01 0xcec23b501980de 0x188433b43f987f2 0x285c39f46218cba) (w 0x1b442598508942f 0x26fc35989bc8a13 0x26fc35c89b4a037 0x246435c890ea03b)) (q (w 0x2ea62678ba8a03f 0x3852810c1311bad 0x167c5d9446388c6 0x143c02a85049767) (w 0x23861fa88e0a047 0x40962c0858b001d 0x3f72813c02709e9 0xbac69d50298452))) (q (q (w 0x304e6098e2885d7 0x304e6098df10db5 0x1ce44ca8f8b1301 0x40b66d689c4a057) (w 0x1e6c4a5502f8e72 0x40bc7c589091e6e 0x26ea3cdd02b1826 0x26fa815ca251f16)) (q (w 0x40ac3cd8a351f16 0x3e2c4da479b8e72 0x1e6e39c879b13f6 0x38a400bcf37002d) (w 0x3dba79bc79b08ca 0x402c49b8f8b8ca6 0x28744c6891500f2 0x304e3cd8c131e6e)))) (q (q (q (w 0x1ce44fd8465002d 0x3d143cd8c1313e2 0x26fc4758f74802f 0x17c462086c31baa) (w 0x1cec51a8a291322 0x1e6e00b86690e72 0x26d46f888eb121d 0x17c462086b71baa)) (q (w 0x27ec4fa89f3130e 0x3d1400b87390f36 0x1ce431a8a34802f 0x243200bc73b002e) (w 0x29d4164479b951e 0x29c1458a9f0692 0xd261e08093049a 0x2dd2475c969140d))) (q (q (w 0x2dd608a8a8f8c4e 0x270a475c11511d5 0x9dc1a28c8311a6 0x1b4c2704c138dba) (w 0xe5c3ba85671af6 0x37562e985d11aee 0x28ca651c13b1945 0x30d45154f378e6e)) (q (w 0x27dc7228993159e 0x281c08a87470bd2 0x317451e4f7599ea 0x28aa62ec61b0c4e) (w 0x2f140808c3519ce 0x374c4688a93194a 0x2efa62ecc5d06ca 0x28f2815cb83196a)))))) (q (q (q (q (q (w 0x27dc503902b18ba 0x26ac3a385e90bbe 0x28e461b8a211eea 0x24f262eca151e6e) (w 0x1f2c5628d311f1a 0x2b3c03c8a2b02f6 0x2de451e8115046e 0x3cde2f48824927b)) (q (w 0x3e1249ec93d13ee 0xd141c988a311d6 0x28ac34882770f0a 0xebc4d583b91326) (w 0xd146098a3c868b 0x2d7c35886c71456 0x270449e8a070b3a 0xebc1da89931356))) (q (q (w 0x1cdc51c43458772 0x285462e83450727 0xe4a1a2c91b1466 0x3c43548eb876a) (w 0x371c70c86490026 0x21ae67c874d1cfe 0x288449ec5e50725 0x159c22f886a93ef)) (q (w 0x21ae2eb8b2b19f2 0x2be2515c3af0725 0x26ac4e1811507ee 0x27dc4358a3d1456) (w 0x270436e8c89140e 0xe4a435ca2111d6 0x173e2e685cf1baa 0x23ae2ce85db0ba1)))) (q (q (q (w 0x173c1cb8e150ba1 0xd14510886b127a 0x28cc50a891b18ba 0xe4e1dd8392868b) (w 0xe4c39b89f91471 0xd1650a8a33068a 0x16fa1c9c5e51ab5 0xe8a2e7c5c72042)) (q (w 0x8e433c486b86ca 0x27de20582d4927b 0x3e41ed81d50371 0x165429441b9840a) (w 0x14a631c8a76840b 0x1d9c38dc71b0e85 0x1dca515c74f0c72 0x1d3c31c8689040e))) (q (q (w 0x81c2318618840f 0x371a103c6390e9e 0x118e18d81ff02b6 0x148c53bc5a31b89) (w 0x9847998b2a9827 0x166423182070d12 0x213262ec6390d0a 0x3dcc27889051f3a)) (q (w 0x17440dc84c90eda 0x2bb435f849d1b8e 0x244c48b89070b46 0xc6c342856d121e) (w 0x2ac47948ab70a52 0x1a2462e82570e9e 0x2f2a6eac4630c72 0x27bc03a86bf093a))))) (q (q (q (q (w 0x375460988f11422 0x317455882571e52 0x84c3a78ab70b32 0x18e4342856d0d12) (w 0x118e29484630636 0x2862294c71b0d09 0x18e43428c131456 0x1a142ca84630636)) (q (w 0x3df450c44638c72 0x371c0dc876a8e37 0x18e4344874f15da 0x81439c89fe8373) (w 0x6e423186390d0a 0x18641ed80f28373 0x18e43a7859f197e 0x282c294876681e7))) (q (q (w 0x1d3c0dc876b01e6 0x118c10386390d12 0x5e434a84f681e7 0x231c46287d310a6) (w 0x50c0a3878a8373 0x10dc67c42058a32 0x8cc10e88de840f 0x118e02f83a687b7)) (q (w 0x1212294c41f164d 0xc6c4d146959496 0x2b2c0b84a2b9342 0x2c9e79e817a9563) (w 0xaea5e5c73b1409 0x9dc03c8bf9062e 0x23ac73f8d9e862f 0x31762ce85db1d5e)))) (q (q (q (w 0x1c8a65fc49d0d31 0x5046824d9f8ace 0x336e66d88ca9bab 0x2b3a70ac5e31aa9) (w 0x1b942494f33822a 0x136470a88491cfe 0x29ca2bfc5e30afe 0xc6c50446e58bc6)) (q (w 0x163c7454a0985ba 0x76e03c81da94e7 0x1ab25d9c63f1765 0x138a745c4b30da2) (w 0x58424744e38b9a 0x100c53345cd82d2 0xcec1fd8b1a9eeb 0x10047004b1b846e))) (q (q (w 0x3e1630f85189c03 0x2aca19cc3391b75 0x58407f4ab38272 0x174207fc5a506da) (w 0x34362f287431a1a 0xf9c1fe8aa10711 0x1ea415d4f8d86de 0x2d4a3d4c34100ee)) (q (w 0xb52810c3bb049e 0x31cc243902f86d6 0x2f2c72089fea063 0x40d62068482a067) (w 0x2b9281bc2331835 0x1b1c69a4ae58daa 0x40e62f3868c9a6b 0x13c281dc3fd0aed)))))))) (q (q (q (q (q (q (q (w 0x1d34646503d899a 0x15a42b58e26a07f 0x4247714e27841e 0x410608485ae9dc7) (w 0x1762821c4e111d5 0x1cac385904589c2 0x1382823c7730eea 0x1cdc4f350498ac2)) (q (w 0x19ce3328672a097 0x1a22826c5410d11 0x148c821504f8c6e 0x41460b38df6a087) (w 0x2aca4bdc23312f5 0x59c64d4ab38c8e 0x41562f285d0a0a7 0x170a3c2c3650f09))) (q (q (w 0x191c2df50578bbe 0x18bc3e285c4a0b3 0x2f7462747c58c36 0x416e12e868897bb) (w 0x41761d582a90591 0x125282fc1310b85 0x174c6bb8151161a 0x3112586c72f0bc2)) (q (w 0xd941d48cb300b6 0x47c09788aaa0c3 0x2ebe0ab8baea0c7 0x41960a781571155) (w 0x3fca833c1330711 0x8e460d4ff380fe 0xd0411084769837 0x15d4315867aa0d3)))) (q (q (q (w 0x41b636385bca0d7 0x23327d5c2291f55 0xec7ec506f87ee 0x41c62598dd69fb3) (w 0x41ce11b83f71775 0x1596073856501b9 0x2d5a83ac3b51869 0xd342064b578d8e)) (q (w 0xf2e1e58de4869b 0x306a838d0711a79 0x143a605c5791816 0x167482b5077a04a) (w 0xec01b9056a0f3 0xdac17650578b3a 0x159c2eb507b9dfe 0x1a40238178a0fb))) (q (q (w 0x420603c81b8a0ff 0x420e328863f001d 0x78a6c3c6431b0d 0xde2842c0f101f2) (w 0x18540de4379821a 0x209e2d08826a10f 0x19ec33b85570af5 0x79421681eaa113)) (q (w 0x14b629684aa885b 0x381a4f0c3b313c1 0x12d482f4e0784ee 0x422e31f85c0a0bf) (w 0x122a76fcedf1131 0x7ec03380790a72 0x34040bd81d10b6a 0x43c3e8879515c2))))) (q (q (q (q (w 0x7ee1108d6680cf 0x1dd2245c3b9186d 0x34343ba4539872e 0x1cac6c785d3072e) (w 0x33ba680cc370bca 0x186c32580791e52 0x2684342899f171e 0x22e42c786c70da6)) (q (w 0x41f410e89691b8e 0x1dcc3b78949072e 0x2c3c4cc8d01114a 0x179461b83bb076a) (w 0x122e6bd848b12fe 0x201c3e3820303f9 0x19ec22085750ade 0x20e444c8ddf19f6))) (q (q (w 0x1f2c3e887d3149e 0x3bbc3ad41fd8c4e 0x15d42b7885b1cde 0x293c54188ad0c4e) (w 0x343678384749a03 0x19ec44c883b19f6 0x293c6ef82031a02 0x11048014d018c4e)) (q (w 0x1e2c680888f0cf6 0x13545f981470f0e 0x8dc0fe82e11a5e 0x2e4c54241fd8c4e) (w 0x2e4e313803d0cf6 0x1962680c6fd1ea9 0x3a6b3c51b0a46 0x19e20d6c1ad09b2)))) (q (q (q (w 0x192c52b41db83b6 0xcbc069451f8a3e 0x295e39d89a2865f 0x36e2777c6c716bd) (w 0x26bc67a874d0722 0x26bc67c8eef0b3a 0x3bbe7a289a28723 0x1e467843918722)) (q (w 0x1ab458784971eab 0x26844cf86c7186a 0x1d0a801ce4512fe 0x28ac80185e90d9a) (w 0x2caa366c9af0722 0x105432088b90e22 0x2a5c36689290dfe 0x1b364d7874d14d2))) (q (q (w 0xf64196c32d05d9 0x1b341838cf91656 0x1b364d78a6b152e 0x28ac366848b1349) (w 0x28aa366c9af0722 0x1c464d783910916 0x1954320814d1171 0x241c58789f89173)) (q (w 0x267c5c789291eaa 0x1d3470c8f371172 0x26bc1c88a2b1342 0x25fc38889a50d9a) (w 0x26bc67c845f1c8a 0x1b3678d8f6a8723 0x3daa388c5931f49 0x4f245cc57917a6)))))) (q (q (q (q (q (w 0x40243354a2b8016 0x363c4f1905494d3 0xc3c1964a6b8e56 0xcb61ec87270e4a) (w 0x32fa1ecc1671911 0x1ad439386e915a6 0x320c13787d69c33 0x3c546394ae595ca)) (q (w 0xd847eb84810866 0x107478c4f15889e 0x121620684849f4b 0x113c3968fa516f9) (w 0x400e81784809faf 0x1dc4386840d18e6 0xabc1da844f1fae 0x2e043504fd7935a))) (q (q (w 0xf241ae8f630daa 0x1a864d68fd712fe 0x2b9236cc5e90db1 0x31b4678887500c6) (w 0x26a42f686b5120e 0x269c4cf8b8f12ee 0x26943178f630db2 0x268435089290916)) (q (w 0x1b664d6839119ea 0x2e3c7aa89f9120d 0x25fc3508929186a 0x33d44d084e70db2) (w 0x1a864d6848b134a 0x26b43508da9133d 0x1a8677789ad076a 0x8fc63b834f0819)))) (q (q (q (w 0xd343e146d996ce 0x1324724434d98de 0x25de39b89a89253 0x19b24fcc58b15d1) (w 0x1cd2207c34f081e 0x15ac19740fb81f6 0x1c4034877e865f 0x285e50b867a8cdb)) (q (w 0x2b960b3823f0419 0x1742574c5eb1649 0x158c2b08b6794a6 0x36400f817a8ac7) (w 0x177c081401f80da 0x148c2b0865700db 0x5546a840d98a82 0x1ccc1cd85d88207))) (q (q (w 0x195e0d685d68737 0x15425a7c08f169d 0x38da059c4b10166 0x12645ef4c6f86c2) (w 0x31de11e905297bf 0x33c61b681610745 0x142604284db0a11 0x1752098c1311989)) (q (w 0x1f1a662c59d00aa 0xc443834d518cbe 0x25a407884909b53 0x28aa7aac06d1af2) (w 0x18fc7af4a2b8022 0x2a7611a8a9c9ebf 0x3ada7b1c4bf0639 0x1f8c75c84770876))))) (q (q (q (q (w 0x3d543db4eb7846e 0x3f5e2ce85df1a0e 0x3f5c4bbc9771359 0x15bc47c502f8c36) (w 0x1f7e3ef8e9691f3 0x25a43a389e30a71 0x177c036c06d1af2 0x223a6bcc9ad0a73)) (q (w 0x39a42e04ee19dc2 0x3fce2c68ff2a0a7 0x24d282ac6c50e7d 0x1542846c913021a) (w 0x2e22055c4bb0156 0x1dfa5c4c143028e 0x2c12847c143028e 0x34ac82a45a78b4e))) (q (q (w 0x2d2a582c0790d8a 0xa4c70f4b4b8b46 0xd945e289d69a57 0x244418d89129c3f) (w 0x262418d898aa123 0x11fe1d9847ea127 0x4256479822112ad 0x24d284bcff10d49)) (q (w 0x37d42a85099981e 0x16fc31f8a2a9beb 0x2b0a84dc59f0b86 0x14c43e3509d86d6) (w 0x11dc23887630632 0x38d284fccfb1bbe 0x187c7324e35821a 0x14be29786770cf2)))) (q (q (q (w 0x26ca732c64d1edd 0x138a850c6370c86 0x56c83244e380ba 0x16263218588a0cb) (w 0x40e2851c64d1b35 0x1d4c629503984ba 0x401e2f19006a14b 0x27e282cc5f120b1)) (q (w 0x195438249f98d92 0x2b6e35f8ada8e0b 0x2ea228fc00d0a3d 0x3d2c1964ba98d7a) (w 0x27860ab89e0865b 0x326a572c44d15c9 0x1adc7034c9b847a 0x1d961a08764a14f))) (q (q (w 0x51240ac3411029 0xb7c19c4145820a 0xce611a88b885bf 0xcfa45cc2391815) (w 0x45434f42df85be 0x1a7e6e9909e867f 0x34a551c1251545 0xc9607380df064a)) (q (w 0x302e4fe86b9146d 0x374e4ad86b312b1 0x1ace51b86b31461 0x427e4908115135d) (w 0x37d637a8df51bf1 0x230a0dac36d0369 0xe543b948c387f6 0x1d4c16682d3072b))))))) (q (q (q (q (q (q (w 0x163c260800f0062 0x378414487270b06 0x2dbc7e583550dee 0x1ae449d4b6f8d62) (w 0xb946504de19262 0x124424982be9943 0x42a636a8868857f 0x3b5a306c60d0ebd)) (q (w 0x1bf42a84ed78aea 0x58482250ab816a 0xea47d050458022 0x34008809e9f43) (w 0x3fce0578ff2a15b 0x35ea6cbc1251b2d 0xed45a950af8d8e 0xefc20c8482a163))) (q (q (w 0x4136826868ca167 0x24b2373c5990dcd 0x1934344492d8c9a 0x3cc2c18f12a16b) (w 0x1ce451a85f113d6 0x27ae509831b140a 0x27ac34781df14dd 0x1ce451a85f10c9a)) (q (w 0x27ae509831b140a 0x38ec00b86d50b79 0x281451a89eb0c8a 0x1916509831b0e72) (w 0x3c4a4f5c64d0e01 0x193407989eb14aa 0x163c79d8f1293d7 0xcfc3e550b78c9a)))) (q (q (q (w 0x4545148f6b093a 0x1d3c6d589a9156e 0x246434589f5216e 0x178c2ed8a050bce) (w 0x428c47b89eb0c8a 0x36b44df433f8c9a 0x19346f1433f867e 0x42e65ee8f6aa16f)) (q (w 0x3c4c1a582c5194d 0x2b243968e750536 0x36ac1758e3d1b92 0x26a469d842715e2) (w 0x28a485c8101022a 0x26fc120864d216e 0x179c48c868304ae 0x428c47b85db140a))) (q (q (w 0x19144f585e313ea 0x14b427a42c5867e 0x8ec7d842eb89ee 0x109e3698d7a867f) (w 0x265a296cae1189d 0x1b0c74f46459c8a 0x321c1568c448d07 0x151441049eb82ae)) (q (w 0x3ccc51848218a0a 0x317c561838e95e3 0x3962561d0b30912 0x38141c84c5f8bca) (w 0x248432289fd1e66 0x321e5188c5f14fa 0x125c5a88bbd1751 0x191c3db85c71436))))) (q (q (q (q (w 0x28dc4d7810d1286 0x29f449086451c0a 0x28345188c5f13fa 0x271a5a8c101190e) (w 0x191c3444ba99ab6 0x402c40689430426 0x1e470289af04ee 0x28c43618a7d1242)) (q (w 0x28345d489fd0c8a 0x1a265a88c5f190e 0x9542cc86470d1d 0xd0480588fd1286) (w 0x1e47028689135e 0x29f4490864513fa 0x321c5068ba91462 0x3e0462f8d6d18be))) (q (q (w 0x6cc31d86188c8b 0x167c31b8cb68c33 0x40e2f581028d13 0xb4a406c0911c71) (w 0x6144f549af851e 0xed470283651966 0x2d463a9877293d7 0x2ea65a18fb70559)) (q (w 0xd6c056805301b9 0x1ccc6354bbd80ae 0x18dc2f941318262 0x409428345f38b3e) (w 0x4bc08f8e308a0f 0x19944034c5f86ca 0x5642f58dda990f 0x32de332885a994f)))) (q (q (q (w 0x34ee2f3815116b9 0x290472b8cb91435 0x107c64e4dab9b0a 0x8a463889b8883f) (w 0x13ac56a4c718426 0x14b629688a0993b 0x31c63198c7119dd 0x48c22f89671155)) (q (w 0x31c449a8bad026a 0x2f3481581011436 0x268c137849d1746 0x1a4c36d874104ee) (w 0x1b6e15784e700f2 0x1d125eecbdd02f5 0x181c361869d0db6 0x127427385a902da))) (q (q (w 0x3ccc4d183af0a5a 0x139c2d4816d0c0e 0x188c3188d728a5b 0x10641df8ac28c0f) (w 0x186c3cf46db84ae 0xea420c869319d2 0x283c12b86db1432 0x1b0c34982af000a)) (q (w 0x24d408a89a30202 0x152a20cc9b9021e 0x310c22b839f053e 0x387c5cf8bc504de) (w 0xabc1d783651746 0x12478d454b8d26 0x35cc119897b02f2 0x39bc6a785550a32)))))) (q (q (q (q (q (w 0x231454186df10a6 0x1b0c39f8b05117a 0x152c50c8079093a 0x12743618a1513a2) (w 0x268c002807902da 0x4043e986931e66 0x84c3d588f08a97 0x152c296817b12f6)) (q (w 0x268c0028a0f00f2 0x152e3e986931e66 0x8a4478892d1269 0x14b40bd897b0426) (w 0x268c0028a0f00f2 0x286c3e986931e66 0x2ad449a452d8a96 0x286c2968101021e))) (q (q (w 0x1450782af0a96 0x14b63498f331346 0x24d40028ab5141d 0x40408a810f1346) (w 0x2f722a5c693055e 0x36b450d46db80f2 0x14b443c8c4e8f57 0x152c3d589b9125b)) (q (w 0x84c430454b9436 0x313c43c87d302f6 0x268c03c892d1372 0x3c0c5b547ab9e66) (w 0x2e142aa80490efe 0x14b442a88791a9e 0x274408381130832 0x41e2a5849d142a)))) (q (q (q (w 0x44e269887f15fd 0x1eea26bcf1b09ad 0x21942be82330682 0x135c025887f1002) (w 0x2e1473785550226 0x215443c88a31a9e 0x1064083852d000a 0x3ccc4d1854b0f56)) (q (w 0x1a4c50a89d100f2 0x1dda083c49d0d86 0x1d0c4d641139686 0x3bbc4d685e90da6) (w 0x153c3834419933e 0x13c19743118622 0x234226bc0e301ce 0x3602296c75f15ce))) (q (q (w 0xb84686454b846e 0x15f61708f068a9f 0x1eae313902f1341 0x404a400cc3318e5) (w 0x122c4d1486586b6 0x390c3ad448b9e8a 0x24b604887ec90ff 0x122c4d287ab0721)) (q (w 0x16747aa866a8f57 0x137404a8eac8cd7 0x106255ac5d7135b 0x2d0220cc4e70e7a) (w 0xba2561c5d70992 0x26845c78ac30282 0x266411b80791af2 0x25fc3d5873d0d42))))) (q (q (q (q (w 0x269420c899f12fa 0xba636389a70916 0x1ccc5878c6118cd 0x241c0ad85d30bae) (w 0xba63a1897d05d2 0x1cbc6eb802f1639 0xba61748eee8833 0x25f617485ed1ddd)) (q (w 0x2ca2561c88f1dad 0x2b0a265c56f0996 0x3e8c4724ac38dbe 0x223c37480ed0a96) (w 0x21d4541887310a2 0xe4424589a51cde 0x1d0439e86a11332 0x13345d8474185d2))) (q (q (w 0x134c68748738ade 0x2fcc5c28cef01d6 0x214403c81fd09aa 0x21e443a897f0fa6) (w 0x266c4d58e6f0e82 0x269448382370722 0x1cf435089990916 0x327467747418d6a)) (q (w 0x1ef2573c4d31e36 0x2e1433388511126 0x2b9c1dc897f03fa 0x1d0428c88031112) (w 0x26845c78ac310e6 0x26ac2e485df0f56 0x241c11b82e91336 0x266424589a512fa)))) (q (q (q (w 0x1ad41c8873d0d42 0x295c4d4899f134e 0x2a142a546679352 0x1b541af8e188e83) (w 0x2fcc6ec87ca9007 0x7f43dc89489113 0x15e4472880312fe 0x26845c787410ada)) (q (w 0x3d144d185df0f56 0xba44cd89ab0cce 0x122c4d2897d120e 0xe4439e86a11332) (w 0x199e4d4899f134e 0x21d442883571709 0x8dc444814116d6 0x320c05c869886af))) (q (q (w 0x1b541af85ad10ea 0x15e4472835712fe 0x26845c787410ada 0x241c17485df0f56) (w 0x266424589a512fa 0x1ad41c8873d0d42 0x1ccc4d4899f134e 0xd5e4d48a570cce)) (q (w 0x3344333c6f71b11 0x15e447286c71e3a 0x1af44a481c90ada 0x39144bf807903fa) (w 0x8dc4cf899b1356 0x122c4d2897d120e 0x26a439e86a11332 0x177c4d087ab06ae)))))))))) (q (q (q (q (q (w 0xe441748f451346 0x3aec67d86ee9007 0x22c428c883b11aa 0x16b4573887915c2) (w 0x133411b857509d2 0x14643778eba89d3 0x3c6c5ef88899162 0x2a0c52785af19f6)) (q (w 0x152c44c888f1076 0x1334269823709d2 0x1a4c3d585df1342 0x266424589a505d2) (w 0x266c1c8873d0d42 0x3d144d188031356 0x25f448389a906ae 0x17a47774357933e))) (q (q (w 0x2ff2174c2e906ae 0x18bc6884357815a 0x122e19a88048723 0x5ec0bc81471e35) (w 0x34bc28c885b0cda 0x1a862b7867889d3 0x2ad2174c2e912ed 0x23e427447ab8bd6)) (q (w 0x3eea274c4411dae 0x59c6e541298252 0x239634f867a9007 0x44a483c03d1b75) (w 0x3bf442585d90e5a 0x44e227815b1d1e 0x26ba274c21f09d1 0x1c427c49498122)))) (q (q (q (w 0x25f62b48ec692ef 0x25fe24189f7090d 0x266674a9065148d 0x160c3ba8f4b0e45) (w 0x18e432482dd0e16 0x1d3455b86f3191a 0x267e5d582e89337 0xba24d0c5951c15)) (q (w 0x41c4ff441b8836 0x269600d82469347 0x76a4d3c5db209d 0x28324d4c21f0cc6) (w 0xeb470f49ab8c52 0x79e31f81e6935f 0xba24fbc26f0625 0x60c09849d393a6))) (q (q (w 0xeb46f541318312 0x3b8433d418386ca 0x42a44f541898c4e 0x18047ad8ad093d7) (w 0x261a300cd5b0e7a 0x17248548c35000a 0x243c1df89f10c0a 0x21a6369886894af)) (q (w 0x9aa542c86105d1 0x3e7c717426b822a 0x2b9e78485b4956b 0x40c257fc10519ed) (w 0x391455c8433089e 0xdbc1da90b118b2 0x3d6c4f74a85950a 0x303c4f64b0f99ea))))) (q (w 0x3e744f94b29961e 0x23b47bf8c350f96 0x24c412b825313e2 0x2c3c4f681151652) (w 0xed45428973130e 0x12e7 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8412530502476195242009),(3,53198639737299335484866695),(4,7637744768021773295756),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,9335079439123485098071),(13,10920940888539839766533),(15,693328631907169929454030012421),(17,9887797135016103903245),(20,623989487689483388551901184148),(28,574473094970082794893888102536),(30,1711436583582441549),(33,1324114368627269641),(34,564567156877952006079993413780),(38,124824173590529663033212935),(44,7342659913237203697799),(51,8701401335782853755795872046882841),(54,1121515068901204168),(82,12953313437),(85,71334740884036637108084869),(89,71334740861516989435453573),(91,515044718533180521813973803150),(92,127557308907629),(93,138551283908638),(96,99516943638678),(103,837764099362381959),(104,62266690225090521499615376),(108,76171514123198172359172303),(116,972895731106521223),(118,99135754568056224505602065),(121,139103322202328),(123,207993875794555024665588318212),(125,1126024165750661267),(126,92914571714612),(127,118207835963539),(129,7933005262641651941521),(131,64681257979041852273532953),(133,118211795820679),(137,118210453373081),(148,65287897924442826694860933),(152,64382089111533783996244101),(159,12885614656),(162,3209972179399069605907),(165,10330568516987066195975),(166,2072783),(181,428359293447726618612752400430),(183,4612100385331260817440),(185,227806659411078104409348145160),(191,9150598491985956544632),(193,117110136406169),(196,37782510914157413711216669),(212,1409183),(214,981902929958609095),(218,986374640124461203),(220,7647000798266015276209788128796680),(224,118211795796118),(225,269902968788186869195566759980),(226,36558191927280464109599749622318907532),(227,9335047913926496157736),(228,257520848017045989606123896840),(229,16980025517),(231,19647332235236435579551764),(235,125352446599209),(236,467994533489602041545992814728),(237,240188780329932554224498057238),(238,62870636581021727692275848),(243,66196547783641049131622548),(247,5760432127447098322723087904333844),(253,11806208975237504294929),(254,20771337609743357579739415999789916185),(255,14362288214),(257,14905446628855839596585),(258,2150158270771006118226982751887364),(259,2072639),(273,711654512695975969),(275,711654505246302225),(279,123708816752797),(291,207993875794555023565875363844),(292,123709823377553),(301,123709487784081),(309,4612122914324513988633),(310,954875284611965093),(313,89464348029149190027550728),(316,1603336997580382213),(318,1387164214124249093),(319,881501563393400291938766487556),(320,10773348923201055662084),(321,10773348927599370608644),(338,136904298897601),(344,21542936680),(345,127555160875089),(351,7969961797884849471620),(354,139103321694310),(362,12953534641),(363,12986944728737727643663),(364,19647332235236435579535368),(365,1581237),(366,981902380337037398),(367,17614096561584327188257083269163991089),(368,983009019136208714960300400665),(369,1436706559140151340),(372,1474612),(373,6653432566578965862610439078215684),(374,12483674284),(376,96725429056282854917668884),(377,517249969057446105599272303691146228449284),(381,1639370194458083389),(388,1139538264174731440),(392,138554371768461),(395,732891939054826197901163962393),(397,16979255381),(398,990910129817288852),(401,139103590490293),(402,515045321926098099812703469702),(403,101167217893526),(406,127557309030589),(407,131402243891334),(412,29319845655362828647956497),(414,14610298719827592028177),(415,8080529675635695755414),(417,12130544221903226470881691335905116169),(418,876630),(420,6678482549341814923397),(422,869295893890965649),(427,7674624745370176069774),(443,1139540462392582301),(444,11363757328497979400217),(447,1139547610292125864),(448,257515709381282286892631638024),(450,815247201609703581),(456,12987070831176628543513),(457,136904298913985),(458,16778731687),(461,118210789007527),(482,136903493329049),(485,136903493427353),(490,1581228),(492,123709488275615),(493,711647910324084761),(496,968391031363379333),(501,869298094524989615),(504,1711436584052023325),(508,11806208965891655467037),(511,11363433064927097757716),(514,5030552625516973389041000359534712),(515,2109610781212800197153784948989960),(516,4219251282054889266484086431613062),(518,106115557081245),(519,139103590424753),(521,139100905971886),(522,139100905914525),(524,4706086068968265568331064403099785),(525,139101174472756),(527,1139516821349007533),(531,136904298913993),(533,864795044384989340),(534,5111711971772587458231506138464396),(535,1135012671898681500),(537,1135011022027219100),(538,123709017530401),(543,174826644299806),(544,12986944727088862855199),(545,3910993502291873857566),(547,1139527816666407069),(552,977347095474798616),(555,12819202207),(557,842261101920100502),(558,801736952080752790),(561,896320791397974151),(572,106115691356337),(575,869298093987987609),(578,7121298993149788815517),(581,119687567144357779625836585),(582,66525352976425),(583,108311694327940),(584,109411205955716),(585,116008275722372),(586,124804368744580),(592,139102986444974),(595,4464580475937112850464),(596,11953940561512800755716),(597,11953940565911115702276),(608,954875284611965060),(609,1026932878649892996),(610,1026937276696404100),(611,125359158239381),(613,257520848090864494397089906696),(616,99135754523020228232028167),(618,10330559509787811454981),(619,72240992360230262313984140),(623,972895730904801415),(624,113263121064070),(625,119310435016855),(626,117661570228358),(628,7140101458947501073167453675315225),(638,8707894637619850805385),(640,12987070831176427241489),(643,65894427067769522454855813),(644,69218862422775455957721223),(648,229253879308365),(649,1878058225996537901),(651,15637946545),(652,15053020595190753755202),(654,112709740839044),(655,68009641239055924328562821),(656,113809252466820),(658,1135034664748851407),(659,120406322233476),(660,139102986444973),(662,563016480854868028),(663,479138343962291102634094280808997119688736),(666,871608923411475771952847912968),(668,136903627808968),(675,9335174023512558469308),(677,106390084249001693230407705),(679,3568500365629846266118971612470086499058311193),(685,1711436584051941421),(686,871608923411475773052359835680),(687,15385147565158326566997),(689,118761685917903),(690,7637744768020833730696),(697,3568263527607189246879915393821370851401130001),(699,4464580475937247166496),(702,381133864946563473257242248670869387993113),(703,1044958823038181577),(708,123709353992393),(723,1017935026518900883),(725,4612100385331193577503),(729,3394583752918306299924),(731,7859141737249454276765),(734,136904768757973),(741,12618009843414641926169),(742,118210721669252),(743,4706086071084070274140598082797721),(761,1013430326977274009),(768,136902150922312),(771,2535563672762438451610998977085456),(773,1117012568382709880),(774,1711436584253612092),(776,563003284097843229),(780,9224385467181551575197),(782,123314344747336099095494722),(784,12986944727088997072925),(790,12986944719391476154397),(794,1139547610224697512),(802,138555177050236),(811,8043753311868068372630),(819,1044961021591396497),(821,75264044959204008988835972),(822,14647043593583743614985),(823,16980025503),(824,968378385436033183),(825,12986944727638283509791),(830,7969822190145564254344),(831,774707107509485710),(833,89464237222577361335427080),(836,1031448024424554697),(840,1868003),(842,869298093988085920),(847,517282369375186869726752533728843304239136),(848,12986944728737727979552),(857,1135032458745421929),(870,8296198800007900205067312054804486),(876,106115221414045),(877,30528513220547232219209748),(879,1878069770868924493),(880,176477790969924),(881,16980123837),(882,1013428127551529120),(883,8301823051074750234764),(887,1639370194458083372),(888,1639378441399271468),(895,1139548160047816861),(896,123709823844557),(898,1139523418150256797),(899,1135037413527748780),(900,1013428127148458119),(904,1139538262832316561),(907,16980123832),(909,972895177524838486),(928,309514329667054482998180716569),(944,1607853793696514108),(946,31434469571377318393446417),(956,1751936540138848260),(957,30527332484806378459922440),(958,49183545467200383874201322732220628996),(959,1787965337157812228),(960,563000535318700052),(961,1751958533056086060),(962,139103389237429),(963,1823994134176776196),(964,27808430103909514592354336),(965,1842008532686258180),(966,2150158270771006118234128973406212),(967,229252201357332),(968,231453372358724),(969,16979845277),(970,3514653),(971,3547445),(972,14352044320389790793794),(973,1445711009750097961),(975,4464580495730469937225),(976,981897982156210240),(977,2398355975300804935697),(978,3318029),(979,2072757),(980,2109551357672841624852033526038545),(981,7933005261542140330129),(982,1026943868463816800),(984,3481873),(985,3514641),(986,3547409),(987,1121517267924459668),(988,118209849475231),(989,257506036793998641153001570312),(990,12987070831177568526368),(991,3350805),(992,12987070831177568362525),(993,869298094524858513),(994,527425932573040667241065750621),(995,262470492037476332793191841836),(996,959376134184804486),(998,3449113),(1000,3514649),(1001,3547417),(1002,10330505466592283009044),(1003,13134550210373489336356),(1004,3318043),(1005,3416349),(1006,27807507699133690547486740),(1007,16778739884),(1008,3547421),(1009,11806479192865621934111),(1010,3547423),(1012,3252517),(1013,3350821),(1014,70125667467949770584162437),(1015,8782540869556344792471200375939080),(1016,3252519),(1017,3285287),(1018,8560262140434175893637),(1020,3449129),(1021,3481897),(1023,3547433),(1024,1076464776895676584),(1025,118211795820703),(1026,1783483730447679532),(1027,14942340130748496445506),(1028,1819512527466643500),(1029,1842030525603495980),(1030,70125113957525223443341445),(1031,99135754491495030840434713),(1032,74960817064825511073480744),(1033,3088713),(1034,2398355975300804952081),(1035,563003285439946781),(1036,209460992057380),(1039,207261498900500),(1040,574473095154568256077478568134),(1041,7933045812082406244487),(1042,16711876809),(1043,972894630655205523),(1044,3187007),(1046,8117535783463230546077),(1048,972894631594852373),(1053,3547457),(1054,139101174407316),(1056,846777897163571333),(1057,3252549),(1058,32946918275626545650696196),(1060,118761685852295),(1061,106114013405334),(1063,3449161),(1064,3481929),(1065,3514697),(1067,4464580457792821952520),(1068,3219821),(1069,14610298737421724516418),(1070,118209849499807),(1071,3318097),(1072,12953493664),(1073,16778772655),(1074,12483698833),(1075,16980287693),(1076,136902688121013),(1077,101167217819798),(1080,229254349103124),(1081,257522661590296898781246423072),(1083,262472003637517751443241058334),(1085,3383639),(1086,756685010740740136),(1087,63140865368411048577893565410402746412),(1088,186931204554819),(1089,1026900988382969956),(1090,900800198816596040),(1091,118761685925959),(1092,67798335410197147198151780023988142124),(1093,954843394345042004),(1094,864771401797632064),(1098,3514721),(1099,1134987379439861884),(1101,3416421),(1102,3449189),(1103,37782658488106155097006109),(1106,2048159),(1109,963850593599782998),(1113,80273342496870),(1114,684627416702812184),(1115,1008886589873487968),(1116,29319845655362830996938769),(1119,1067478469435760772),(1120,7674638256168252850309),(1121,11806479192864682352657),(1124,657604719426961424),(1125,1387164214124421140),(1126,229256563753020),(1127,1139534415280119956),(1132,12986944727637813633041),(1136,11806208975238309601309),(1138,4237620758465098451033610514185888561751359520),(1140,4612140932572992086084),(1141,123709488275654),(1148,12986944720490987782175),(1153,1139534415213011092),(1155,63140865363454452717487103190998990864),(1157,548888),(1158,1387164214594281513),(1166,869278299288141848),(1170,139101979811997),(1172,120410952876103),(1174,70125667467949770584432773),(1175,1026930674324283433),(1182,12986944728737795022865),(1183,1265580220472336404),(1186,7859258841835083341957),(1188,70126147051758943091368069),(1190,106389051208803469509255191),(1191,711649014467035166),(1192,13023964332519596982357),(1198,1135025313731870844),(1199,12544240884268098854917),(1202,1873533183275270192),(1203,136901949825159),(1204,136903627808918),(1205,8449581680390435315848),(1206,186922681524277),(1207,815235655193903188),(1208,1031441426146336915),(1209,75263011837903602337619993),(1210,1031448024021803144),(1211,99135754491495030840303621),(1212,8301827550826086908040),(1213,10330469437794794242065),(1214,13423403151),(1215,869299194036658336),(1218,562996687027806228),(1228,8449464570855392747606),(1229,1139536614907363414),(1230,1878056573977665577),(1231,106115557081140),(1232,68010047310643567934316713),(1233,64685353223780759960363033),(1234,402911604102222175156457729655256865980422),(1235,1013430327111753888),(1236,240186664709748228623375212566),(1237,9298113844446847803421),(1238,534855084150575985353580265617),(1239,99516071198868),(1241,1117012568181407864),(1249,1711436585125814325),(1253,8449622214435878797445),(1255,1116976830361927800),(1257,9261130317296189997108),(1259,101167016542358),(1261,13134536690777708732457),(1263,7859069664260307075112),(1264,7969961819876021706887),(1265,131405062922374),(1267,1116972980930379896),(1269,136902151151769),(1275,8707709976289488240677),(1276,125907840344240),(1284,9335034403677772824780),(1291,4464580493531446640672),(1297,1008926177124515936),(1301,810733705035423879),(1302,123709823819977),(1309,136903493492920),(1311,12986944728737324933137),(1313,136904298537113),(1314,828761848849604741),(1315,104465954152598),(1316,6936804533563372576901),(1317,12953575596),(1318,1387155418501259289),(1319,3416445),(1320,4612122919274463854624),(1321,1949907),(1322,123709823844559),(1323,5050874654038913820332946449694792),(1324,12654610563498200170504),(1325,1139541011276013700),(1326,16980345005),(1327,972895731106177177),(1328,1013428127551529110),(1329,7969952822025367494789),(1330,9261238419633185661061),(1331,1387141674135953433),(1332,37887379407770423859180202151822680196),(1333,75869282735850708566466760),(1334,977347096280104984),(1335,16980345020),(1336,123709823836361),(1337,8302025743298578620569),(1338,53199193175658590463164552),(1339,986407080080031944),(1340,65289410679069454651039877),(1341,977365238222061640),(1342,16711950489),(1343,101166211129494),(1344,101167016435862),(1345,3416405),(1347,1139538264443338948),(1348,8707894651363880632489),(1349,101709120864280),(1350,2892097),(1351,563009333559468052),(1352,16980222140),(1353,3449173),(1354,1139528917520589001),(1355,16980476092),(1356,118210990121095),(1357,160950945671151468505186172948),(1358,10330613570575056158737),(1359,6789217066326187810969),(1360,689132662241525788),(1361,66498890031623881197068435),(1362,5866771765253798805646),(1363,139103590645948),(1364,972887483023818824),(1365,959370087072440467),(1366,968384434159108228),(1367,860287045972762772),(1368,18135842793220184280825864),(1369,1013428127954018461),(1370,37782510914135971355328529),(1371,139105000005852),(1372,139101174431904),(1373,9335025395928627650708),(1374,4612140932572992053308),(1375,101715093651496),(1376,7969961819876021706900),(1377,37782658542155949306093600),(1378,3416373),(1379,139102986543292),(1380,139101979771037),(1381,154485410668564),(1382,1535774206540029981),(1383,3726625148993387438100),(1384,977365239832690760),(1385,1607840598483181641),(1386,29319845709414273399390228),(1387,7969952819276588228755),(1388,137452376875142),(1389,99136381775375726545518600),(1390,1564844),(1391,2398346974700163596320),(1392,3514709),(1393,9297843613625530097688),(1394,968380033428332698),(1395,901323111316264702221071253524),(1396,118211594494105),(1397,7969961822626411495577),(1398,1139534415481462938),(1399,1139534415280079053),(1400,623990693146725068796143673369),(1401,1126020867819806867),(1402,703187724824897537175839735820),(1403,9334921797191997825177),(1404,209460992057364),(1405,563000534983155732),(1406,563003283292266521),(1407,144296838723706290205792430200727596605444),(1408,169882935853116),(1409,4612100382582011887636),(1410,4464440867097980248089),(1411,7969952819276588228756),(1412,64987179116064012466552977),(1413,53173907054535285133682388721201586236),(1414,1031449123667746969),(1416,1121512867863625752),(1417,7121289990348647751840),(1418,950360688592978068),(1419,7969822200040766210183),(1420,65289410679057909577621637),(1421,2535558721303479567159450793091080),(1422,8560320698775009566884),(1423,8560262140434176311432),(1424,544758907139085310978716827701),(1425,711652310518341665),(1426,118761685926041),(1427,25691887514808089223266312),(1429,2072814),(1430,900803498021822473),(1431,1878069769794920477),(1432,37782510954692559136620573),(1433,4612122918174146920480),(1434,101167217803412),(1435,12581147876616525348872),(1436,1139531116677685405),(1437,62871706505693199774892168),(1438,107598235323379624643567657),(1439,229254349103172),(1442,139103389237435),(1443,65288783476248604302254213),(1444,89464348029142593159110694),(1445,1139534965237276850),(1446,1531277205324603421),(1447,950370032562618505),(1448,1794238),(1449,106115221422237),(1450,8412616123095850721344),(1451,1121522216464916676),(1452,2398355985748044578848),(1453,2398355985748044546068),(1454,118761685434515),(1455,136904768676053),(1456,16845750444),(1457,4612172442924828983328),(1458,27808430090378922017587208),(1459,130856380981446),(1460,1261090910939324424),(1461,1531279404817883209),(1462,810733700538114069),(1463,8301989706253074374761),(1464,4612100396326712680473),(1465,414377898989232148),(1466,4612172460519162552345),(1467,562996686692261908),(1468,4612122914324849532953),(1469,3726656680787848798228),(1470,7121298999747529818280),(1471,16712007873),(1472,8560316177031829520541),(1473,16712007861),(1474,99135643779503741924089881),(1475,208923115102300),(1476,2150098845719631791801134525636612),(1477,1121514519011115208),(1478,10330613552982870114321),(1480,1531292599292960836),(1481,14020088499304699371552),(1482,1441249191900200992),(1483,8412674663849263308932),(1484,1531305793096949828),(1485,103366442524836),(1486,1031448023216103557),(1487,68915560935102388437680260),(1488,1031442526463664276),(1489,136901345706132),(1490,62870636653085369849487496),(1491,475423382946137693177195593753),(1492,591805464150700285846007120039),(1494,103915996954781),(1495,99517144965255),(1497,120410818732189),(1498,1261083214357930004),(1499,1139538264443338916),(1500,1044961022799421613),(1501,18135842811238431282331656),(1502,6383325638612743233671),(1503,16980451516),(1504,37782510914131023553019924),(1505,1535784654316535844),(1506,828761849185280148),(1507,257515709381291294091886379016),(1508,71333560125763489279221905),(1509,14227791956),(1510,136901815607460),(1511,55616491367525793297211525),(1512,756683907134595081),(1513,1265564827779727392),(1514,29319845686869884097691656),(1515,136901949825174),(1516,9335097462319832858797),(1517,864776896871931929),(1520,1013431426018943123),(1521,154487558414356),(1522,176480005619772),(1523,2629913),(1524,1261089811427696662),(1525,16980492478),(1526,1121513967375269952),(1527,8560320698775009263749),(1528,180758892994059742028757147670),(1529,10330505466592283009046),(1530,16779165855),(1531,10330415389651463372805),(1532,89464237222577360865640456),(1533,62870636653085369849487502),(1534,7674624745369370738828),(1535,8449599696438547423365),(1536,52896666541324006669254792),(1537,89464237222577360865640473),(1538,137454121820307),(1539,117108659953811),(1540,235299515310100),(1541,1135017065582633065),(1542,1121523864859771033),(1543,68725181423645),(1544,118761685950614),(1545,120411020517576),(1546,136904567234713),(1547,136904768675993),(1548,1949883),(1549,11806353092076122742801),(1550,136901614051380),(1551,1121523865060843572),(1552,1121523864993734708),(1553,623979815286658158755778363540),(1554,972895731307806868),(1555,11806479192864883712025),(1556,136901144338585),(1557,130857454641328),(1558,1121523864994226360),(1559,113260906135695),(1560,89464347903039054343880729),(1562,16711983288),(1563,136904298913976),(1564,1062975419295621284),(1565,972895731307823254),(1566,7674633752569565028488),(1567,72241914774010535626440844),(1568,136904298897592),(1569,963857191877664901),(1570,106115221569702),(1571,196271215050812),(1572,120411020517574),(1573,972895730300788883),(1574,118761685827731),(1575,1531279404348022804),(1576,1117010915222388856),(1577,2048193),(1578,89464348038143194538647559),(1579,136903493230745),(1581,6789203507691837923351),(1582,139103322169557),(1583,896317493064442005),(1584,109413756452999),(1585,8560302678878136598664),(1586,136904298799288),(1588,7969822193993922060423),(1589,65288783476258500376731781),(1590,102762421323924269040902169),(1591,869299194304897169),(1593,855785096216953000),(1594,703177750965524787600768081940),(1595,968368488556241041),(1596,123709555335328),(1597,1013428677172789405),(1598,1013430327178428573),(1599,1121524414547656776),(1600,7010591508209480302745),(1601,3481957),(1602,7969822190145161576581),(1603,1002763471934474052088797610015),(1604,123709488275606),(1605,109959283810345),(1606,139105000005820),(1607,68010010282024888819695752),(1608,7969952822025031950489),(1609,15973769406),(1610,1031448023216292015),(1611,99135754491495030840434705),(1612,1130533264211607716),(1613,774706557619454097),(1615,10810269458237556883522),(1616,1135012671898640540),(1617,8449568153646822473861),(1618,12349489324),(1619,7933005276386017091719),(1620,9335183005970720981142),(1621,15975173135897138167840),(1622,869299194305118383),(1623,869295894897623190),(1624,101167217868950),(1625,12953493654),(1626,139100905996469),(1627,980480551227337207140613373983),(1628,136903627546777),(1629,954848893111279751),(1630,139101174235289),(1631,13134568226422340100169),(1632,97318054715526),(1633,15973466291),(1634,7969961830870466764935),(1635,4464580475937247068192),(1636,1556652),(1637,1134992874849968189),(1638,12148007065),(1639,93096623194273017586163732),(1640,11678351519),(1641,37480722203628425615786028),(1642,702645111599308821),(1643,972895730502197383),(1644,136903694753973),(1645,32644834507255021478117396),(1646,1139540462392541341),(1647,1139540463198052540),(1648,455615738149967364520397602951),(1649,1062977070509400240),(1650,972895731307823239),(1651,12544240884268099248148),(1653,940931148534558564588571697184),(1654,1265562078530797588),(1655,27808430103891370167140360),(1656,118209849376915),(1657,3394583733124747919368),(1658,136903627808952),(1659,2150190453584585897409895756611588),(1660,2072766),(1661,114859759342597481028755488),(1662,123709555286176),(1663,123709488177312),(1664,1044947826982125741),(1665,12986944727639021322271),(1666,2213847997219260776468),(1667,990910679573217413),(1668,968373436358566035),(1669,9150454357554480742416),(1671,25994340227052891329839108),(1673,1531292599292960835),(1674,1531274456545337369),(1675,3578961113414436593686),(1676,968380035106226335),(1677,12544222866020157857817),(1678,16711753881),(1679,1556655),(1680,8117540287063193264261),(1681,16711753912),(1682,8301958157414907936913),(1683,1531277205727518788),(1684,1031442526463713481),(1685,8449626711987857039533),(1686,1695934),(1687,10330559504839942021139),(1688,1387155418836803613),(1689,3579091739247865233428),(1690,75264081897717705106325636),(1691,1139540462862344349),(1692,1139548158973976733),(1693,123709487784083),(1694,8449581680390569533588),(1695,991299),(1696,1139548160517480621),(1697,139105000005825),(1698,16979976351),(1699,108313439338637),(1700,1013428677307007121),(1701,1607818055877165076),(1702,106115490054320),(1703,99135643833552435346219033),(1704,17614238573113873849913672600012554271),(1705,65289669037080275546341511),(1706,972895731106570441),(1707,8117540287063797440645),(1708,9187325324955051303060),(1709,16711876801),(1710,62871559003799854209179781),(1711,136903627645081),(1712,972894631594926228),(1713,237502900961340),(1714,12986944727638753157151),(1715,1135030266232430748),(1716,13134545706772720951337),(1717,1013430876397641885),(1718,16711983320),(1719,7010519444566987497622),(1720,756696557290659983),(1722,1013428677374107793),(1723,118761685926023),(1725,136904768757975),(1726,968379483134885918),(1727,972895731106242695),(1728,12987070831176964505632),(1729,208924121587772),(1730,16912449657),(1731,1013428677710028960),(1733,1139528917520195737),(1734,8560262141533687939208),(1735,138003206561927),(1736,8449599694788474871961),(1737,968373436022988947),(1738,9150553421901131186296),(1739,990910679572783251),(1740,1071986467646464175),(1741,123709823361169),(1742,1139538263033618577),(1743,1062963875161890992),(1744,16980222109),(1745,2072735),(1746,136903694655641),(1747,120411020517511),(1748,1135037413527748749),(1749,138550613057660),(1750,2072769),(1751,62871706577752443885592712),(1752,990910129817329812),(1753,7563957791726800871560),(1754,127557242003632),(1755,32038895664264827462058000),(1756,137454256013490),(1757,262470492148165809933201719312),(1758,1117020815994978345),(1759,11806353092076257116189),(1760,127557309161648),(1761,118211594469535),(1762,972895731106562248),(1763,120411020517526),(1765,118211795820694),(1766,9335083944373252595860),(1767,2031683),(1768,118211795820567),(1769,1026907584580100126),(1770,5571186955377132642324),(1771,70126147096801536703266948),(1772,1878056576125411401),(1774,139103859122389),(1775,1711436584052072507),(1776,900805695502098460),(1777,16980418780),(1778,136903493353625),(1779,14430150809),(1780,106114214838422),(1781,7859141737249454194841),(1782,7969961814927749488775),(1783,2990417),(1784,16711852185),(1785,136902688047257),(1786,567043036587551853609265561768),(1787,97867676246166),(1788,125907840344228),(1789,70125667494969168989585542),(1790,96718677692073663508422681),(1791,65289853509024612403519621),(1792,1387177408263987241),(1793,815248850004713617),(1794,16711876789),(1795,3837377668280903606292),(1796,136904567349401),(1798,16643981399),(1799,711647912471830561),(1800,1878069770600489028),(1801,981897982155882520),(1802,1013428127752904905),(1803,13134568225872583925796),(1805,74961702832839809687953528),(1806,123709488152729),(1807,101167217688724),(1808,1878069770264682541),(1809,1121520016703365301),(1810,16711614633),(1811,7933032301282316247190),(1812,2031703),(1813,16711983285),(1814,138003206561942),(1815,1531292599292960788),(1816,896317492863058052),(1817,118211594469399),(1818,10330415388002196004872),(1819,7121298999746992775313),(1821,16711852233),(1823,136904768757961),(1824,16711868569),(1826,2039977),(1827,66498779337646440900370566),(1828,120410953269398),(1829,1531292598890307652),(1830,229256563695693),(1831,10773348927599706152964),(1832,65289927187903518518485139),(1833,10469695516),(1834,14362574876),(1835,16912449623),(1836,16913186940),(1837,136354475982944),(1838,1139534415213011140),(1839,1711436584052072493),(1840,1022438075987951764),(1841,10330568530181138620424),(1842,16980385949),(1843,11275280424),(1844,977398225181523992),(1845,1121515609998917656),(1846,9150292209824074612856),(1847,12544348975607361216585),(1848,25692072022796618007052313),(1849,8412679160296561352741),(1851,1071984268623061157),(1852,17614096554156082120614521895129235460),(1853,9335047910074916995096),(1854,99135754568063921825587268),(1855,14497276051),(1856,1139538264443191472),(1857,66801121450496542247518344),(1858,65289853518034010883276933),(1859,7822122094977765023765),(1860,954848886466486293),(1861,8707894644217054830756),(1862,99517547618454),(1863,968389931314954393),(1864,7969961827025531617414),(1865,103366241099940),(1866,125906229338245),(1867,16779165868),(1868,106390084249006641368277023),(1869,990909029500002437),(1870,66498890031625530464845957),(1872,968375086901149849),(1873,7969822190145161552008),(1874,1044948926493753519),(1875,11363649245956354154516),(1876,7933059319581075726472),(1877,7969961814928219381896),(1879,1139534415213011077),(1880,15089914069593136472110),(1881,70125630574459423940616337),(1882,30527775292244086824968224),(1883,3568289390562598732611920067987327424508715033),(1884,11806353092076257017881),(1885,1711436585126027349),(1886,968378385838686361),(1887,113263121064103),(1888,136349643104280),(1889,9224304386441984860310),(1890,1878047777884643353),(1892,250091696365773224897927086088),(1893,12544240880419003080729),(1894,32947139744644019507281964),(1895,1000352269719158943043914375200),(1896,15089828501747556081668),(1897,1711436585125765173),(1898,104465752727702),(1899,12986944723789791436832),(1900,15385147562959034818633),(1901,11806353092076256960529),(1902,968389378673025159),(1903,1589817402068475933),(1904,1589824000480419869),(1905,14647097636781151133702),(1906,8301836566272618504342),(1907,6567788573550717419548),(1908,1139536613296603300),(1909,93091014645392451370721300),(1910,106115624312989),(1912,1010191111911895880212456988738),(1913,99517346291862),(1914,8264848494286016135264),(1915,49187358565167906820731697376048496644),(1916,1711436585125814331),(1917,981897982156013608),(1918,106114818711702),(1919,869295895099048086),(1920,139103522553886),(1921,119688268305299409180672066),(1922,1387177408666705956),(1923,14610298723676822274079),(1925,940944446718610369150523506732),(1926,864790638552662040),(1927,626467786025566774630070681732),(1928,815237304728928284),(1929,119860593524838),(1930,9298028309044847247505),(1931,12349333657),(1932,172),(1933,15089819494548301324294),(1934,1433759),(1935,14020088505352482988085),(1936,14905446628856040955950),(1937,6198808639032118452264),(1938,8264952076524132671509),(1939,5756032705080064180249),(1940,810733705034899477),(1941,725163654659670032),(1942,1139542113203749021),(1943,125906699329705),(1944,137453316399238),(1945,3726625148993387438105),(1946,1121522215793655977),(1947,16711868617),(1948,6678405983748827086872),(1949,123709823770784),(1950,1265558228562255897),(1951,10330469431197724491796),(1952,981897982156275784),(1953,123708011643037),(1955,9150287705672744869909),(1956,80273342496855),(1957,12819341489),(1958,57128534180344007165771912),(1959,68010047270111171421732997),(1960,9150616484390676627576),(1961,215427258907669953401432776724),(1962,1121514519010648196),(1963,10201260056),(1964,89464347903039054343880711),(1965,13422485576),(1966,1265558228897800221),(1967,66196547657539709675143308),(1968,37782658519637950900740149),(1969,8449599695888791535749),(1970,15033172055),(1971,10330469431197724475400),(1972,9335169517714511872120),(1973,10330505479785952739345),(1974,139102986289309),(1975,2072796),(1976,869298094524989612),(1977,1139541010806177961),(1978,1387177408263856153),(1979,99135754568056224505733137),(1980,136904834859108),(1981,16980091037),(1982,16711876761),(1983,10330613552982870097937),(1984,16711950537),(1985,11275001896),(1986,1010196854899879905402200621122),(1987,16979378206),(1988,1076464776895651990),(1989,16980287645),(1990,455616644918087512841735643197),(1991,138001461330070),(1992,136904567431369),(1993,1391626030229389320),(1994,851279296895164548),(1995,9150287688079015387221),(1996,9150490368207477612664),(1997,8560320698774204096645),(2000,869294245831606438),(2002,12953559197),(2003,1139548159376588957),(2004,127557308899473),(2005,2398315440155648008200),(2006,13892944031),(2007,8264843959344669401113),(2009,702645111263600673),(2010,6653125571957956327228293180325929),(2012,1337624618693206057),(2014,6198808653876867432469),(2015,702617622667501589),(2016,1026930677478531177),(2017,125355600846953),(2018,1026904286045216792),(2019,8412417925680926089244),(2020,109959283810405),(2021,125357748330601),(2022,65894058146376852752597022),(2023,124809201172684),(2024,1265567024185417748),(2025,30528070408617470642561044),(2026,106389051217816168939388937),(2027,136903963369685),(2028,990910679572848773),(2029,70126147164368727669645445),(2030,4464440851152645595156),(2031,122105418783588687511167017),(2032,1000352269719158944143426002976),(2033,7637807818416556523665),(2034,9335169515514951745656),(2035,15975119076206586167301),(2036,1139532216055480348),(2037,1026935627428962436),(2038,74961259836229473207877752),(2039,89464347903048400192700433),(2040,1031444175731146949),(2041,61964864567030738534408327),(2042,1139531116745236676),(2043,12885893184),(2044,1067478469435760787),(2045,2213847997219260760072),(2046,900799097157197905),(2047,869299194305093801),(2048,9150485859658302169097),(2049,869299194305118387),(2050,84628017435291377369079833),(2051,1013430876867518665),(2052,6641530511650326749316),(2053,30527775260712291088408584),(2054,2150158270771006118245676664365097),(2055,1002763471934451529142858489922),(2056,702645111599407137),(2058,8449599694789079015577),(2059,8449568167941815607444),(2060,10330415394599735599109),(2061,1026926276277772352),(2062,900825486711398464),(2063,900803496478842904),(2064,136902150955161),(2065,8560262142083443753095),(2067,99135754459968181027012613),(2068,36572699560733811843211284),(2069,139104932528309),(2070,139104864895040),(2073,136903425990740),(2074,7121298997547835326621),(2075,11806208974137992618001),(2076,1013428127618572441),(2077,37783396443433098956505117),(2078,99135754595081671299113028),(2079,16980418748),(2080,1531274456545533971),(2081,8302021239699488178310),(2082,968389382431637651),(2083,968383883799347334),(2084,114912388505734),(2085,1116972980930379879),(2086,123709555318944),(2088,118209446723743),(2089,66498779337617298539855896),(2090,206716306792489),(2091,1121514519010779269),(2092,9187491975735597891741),(2093,1013430876934512793),(2094,6678514081137014407303),(2095,7969952822025367265413),(2096,12953493639),(2097,7896021699202881994838),(2098,84122774044758),(2099,7859159753297432559769),(2100,11806208974137992667153),(2101,12987070831176427577376),(2102,136904567431381),(2103,1878069770264780853),(2104,4706086069875033720009534223843460),(2105,309514328670786163637647212552),(2106,16711983297),(2107,70125741290952663082532997),(2108,1121514519011033236),(2109,869295894830612630),(2110,1076479072627450006),(2111,10330505465492771381255),(2112,7647000798266015276209788732833817),(2113,995412629462950021),(2114,6936696433976968110220),(2115,995397782834733202),(2116,871611341004838065631303827472),(2117,8080646798916378140820),(2118,7895909108658213396501),(2119,14647012049144898576388),(2120,1139528367697231896),(2121,1139528367697362984),(2122,8264852992934283845665),(2123,71335183677961896652873934),(2124,7895909093814806683701),(2125,66196658576715274691739783),(2126,105015374389413),(2127,9297969744653746610197),(2128,9150598491986426708088),(2129,139103321694353),(2130,1794241),(2131,3800484180133484503060),(2133,8117504253867792375965),(2134,900812294652584073),(2135,136904567431383),(2138,1139534415279685789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ce4b98dad13f9 0x2dfa542c11517c5 0x25ce4b98b0f8da6 0x25cc1da8d23121d) (w 0x21a417449738c02 0x295a594c9731eb6 0x27bc5548e2319ea 0x2ca443483bf0e7a)) (q (w 0xefe300897305d2 0x18063a98af31559 0x21a634b85371089 0x38ba26dc4db0a09) (w 0x25ce45e8a83022a 0xba252bca831c5d 0x20343834aa98752 0x1b5c6718949125a))) (q (q (w 0x16546d683b106ba 0x20368018b7c8e0f 0x24b680388eb0cb5 0x314c3ba872d1001) (w 0x1c1e2f18707089e 0x31e4347864b001d 0x24b24a4c25718fa 0x24b628d852309b2)) (q (w 0xde4579c7371275 0x3a1a594c7cb158a 0x2ca40ba82e916da 0x1cdc48c4b2985d2) (w 0x9bc6c28b291683 0x15342e98c3f0282 0x84c23e8d010b12 0x1a14007872b06b2)))) (q (q (q (w 0x314c3ba8f1919fe 0x2524496844f214a 0x178c38383a90766 0x7fa1d4c5951b5a) (w 0x42644ff447d8e72 0x1cdc50247078e72 0x262c66d8a109293 0x252439c81151ce6)) (q (w 0x2cc6fa86e91f86 0x16541d887070c96 0x36b41d48e590962 0x3d0c38340b386de) (w 0x36b41d48e590166 0x1c1e39c89128167 0x17f404784e51e9d 0x32ca2fec51b0016))) (q (q (w 0xba4430824b1886 0xea42fe87070166 0x190c2728e9c8167 0x165428d80b30bde) (w 0x3a059c3a90016 0x92e22790a51a5a 0x92a1d4c115103d 0x1ce449a40b38166)) (q (w 0x17f63648ce28497 0x4294696873905b9 0x1441d2481f889e 0x371c0d6486180a6) (w 0x2ca62f18161189a 0x5a46d38a610025 0x1cdc4594b438bc6 0x207c5a18b2916db))))) (q (q (q (q (w 0x5a4384481f8166 0x1c245ae851c8e13 0x58428e47098bc6 0x284a384c70902d2) (w 0xb6c1744b298e72 0x207c384847c9687 0x1cdc4fa40b38166 0x121a059c0b30e13)) (q (w 0x3fe40e2481f889e 0x1cac30b83e30b8a 0x31419841c583d2 0x197c28c40c58556) (w 0x15ec6f786ee83d3 0x36ac49043318a62 0x189c317893287c7 0x12047ff8cc08a63))) (q (q (w 0x185e03388388af7 0x29325bec1111cf1 0x40cc4884a4d87d2 0x19163228a26971f) (w 0x1a3a5d5c0791f55 0xfec40545918b22 0x24cc18d89349763 0x27fc79989ee97bb)) (q (w 0x2f7e8498a112122 0x26f44db8f331369 0x43c1148cee9867 0x3c6c7784c3f8c66) (w 0x14ba5c2c4d1170a 0x1f8c23b833b066a 0x2daa626c663044a 0x2dae40e8ae10c4e)))) (q (q (q (w 0x24e262cc3f71339 0x2f1a633c9311e66 0x1e42e98141110e 0x107e227841e910f) (w 0x26a2002c00505d1 0x421c0f149a98292 0x30ce6198908978f 0x3a5e5cbcb13fd)) (q (w 0x2c2a638c64b0c76 0x1d7c4e1861b0dd2 0x2b143cb883311ae 0x1f2a585c3f70b2a) (w 0x3c1264ec3f7133a 0x2de40024cc1958a 0xdce5b5837299b7 0x664094807b0925))) (q (q (w 0x16742ef85be8253 0x33a61018eb88333 0x1f44527883919d5 0x622675c3fb0f96) (w 0x163c3d04d0d8af2 0xc6c00b89529a23 0x35e66ec884c9ae7 0x422a6c4c1550bad)) (q (w 0x35641744da78b3e 0x261c24e89889ab3 0x27bc56789fe9b93 0x31c45f084909bb3) (w 0x376e007849297c3 0x2c526f7cf23132d 0x355e6ab813b1fb2 0x24d26f7cdef1301)))))) (q (q (q (q (q (w 0x28426fac9b907fa 0x9542c849a39346 0x128e25188e88b23 0x23a64dd85e51371) (w 0x27f26edc0131bb5 0x27ba705ce590bd2 0x309a70cc5f50bbe 0x262a30bc3fd0c2e)) (q (w 0x27fa613c9870bd2 0x386670c89ed0bd2 0x19b2711cb7913fd 0x3daa71cc179020a) (w 0x1d7271ec1150f96 0x19b40bc4af995f2 0x4342018af89c87 0x1dcc535877495f3))) (q (q (w 0xf0c1744a6b8bca 0x1a34128865a8787 0x39d6291851b0d0a 0x57e2d2815f0ba5) (w 0x39e62018b011ee9 0x1642743c2291e4d 0x352463e8efb0c96 0x219446045918bca)) (q (w 0x238c5e884069183 0x352639d898a880f 0x189c08a8bd119dd 0x37241748f15131a) (w 0x33d416d8c371312 0x265c1098f831316 0xed42278717090e 0x1b1c4c783bf0da6)))) (q (q (q (w 0x357c4828b7f0a2e 0x45c20185b285b7 0x2dfe7c1898a8e2f 0x1db44cb42db85b6) (w 0xf9c30d86e90eb2 0x226c76285b5197e 0x2f4608a86b51506 0xe1a677c59d1c29)) (q (w 0xba270ac293082e 0x53477d43c5878a 0x1c8a32ac6550c82 0xd846d74b87970e) (w 0x1774551436184a6 0x1f141744aa38ca2 0x36be19780dc8f8b 0x2652420c84105d1))) (q (q (w 0x3a7e16d8e9d9cce 0x41226c4c4d91b11 0x2b45fd80dd00aa 0x186c7b7405592fa) (w 0x12ec7af80449d5b 0x420c053831d1ec6 0x183434f4045847a 0x3843638da89d8f)) (q (w 0x36a643287250e46 0x173e2fb84b30b9d 0x35847428c4b10f9 0x1447414c4b8b3a) (w 0x30ec2568c4b0b7e 0x16742ee8d551df6 0xba2256c5dd1892 0x4e41744ab39566))))) (q (q (q (q (w 0x164612a85908273 0x3bec577c58f15dd 0x36643b84c3b829a 0x390448247718e1a) (w 0x262416d898116f2 0x358670282e89897 0x327c13f4d999896 0x2a0c44d8e6f12be)) (q (w 0xf9c4fb87d692bf 0x1bf443a8abd1906 0x334469380b106b6 0x1ef44a388771e3a) (w 0x257c3e5888f09d2 0x21cc3a0857911c6 0x264c4c18dc90d6a 0x261c31385c91322))) (q (q (w 0xba465c8905046e 0x14ac4c48f371896 0x263a3a0c2db1302 0x312c17487411c56) (w 0x1d0471d8b8a8e83 0x26446a489970a36 0x257e3368bf68e83 0x2b2a350c6610d41)) (q (w 0x189c837499387ee 0x4ae09582e893ef 0x26242ce8d7713bd 0x371c26f8efa93bf) (w 0x4bc08f887d02b2 0x277c313878105d2 0x265c7c1898b0bda 0x4043a082db1302)))) (q (q (q (w 0x265c2d48d9889bf 0x359c4128b8a93bf 0x5a443e81371a0e 0x26242ce866901e2) (w 0x26242ce85d313be 0x2f5c17440f193be 0x8440e9820e93bf 0x20ec5ca81dc83a7)) (q (w 0x38bc77d88790b0e 0x14c02b85d90b46 0xc9c1568cbb18c2 0xebc1b2843710d6) (w 0x260411b810117ae 0x26243138ba716fe 0x238c0a0890505b6 0x26044c486270672))) (q (q (w 0x1724613810105b6 0x24145bf80f10bbe 0x2f044cb874109be 0xb6c4c082370202) (w 0x2dfc07885df1312 0x3c64cb84df120a 0x4a65ae81290ba5 0x238c48281550bda)) (q (w 0x8e411b8947124e 0x260410982250462 0x17b46cc41dd85b6 0x2f1478c4327932e) (w 0x189c5d383af06ca 0xc9c482898905b6 0x21f2193c0f1132e 0x13743a98dc701f6))))))) (q (q (q (q (q (q (w 0x12d425686911df6 0x3ee2ce8ba11aaa 0xce62ef8d6d0cd5 0x7742038c191b51) (w 0x159c0a0866901b2 0x263c35a80310ad2 0x16742e88339097e 0x1edc6098efb12d2)) (q (w 0x3ec4c38991092e 0x3c419385df20f2 0x56c48240d98e82 0x366193896901b2) (w 0x2e7a078c36905d1 0x355c58a87490d46 0x3ee2e087330b8e 0x35220eec61f14a1))) (q (q (w 0x2d42193c99101b2 0x158c81c433988c2 0x358c3f081d086d3 0x108c17444078c66) (w 0xa4614882e88847 0xba2142c28505d1 0xe2c1744387870e 0x12b652282e88717)) (q (w 0xba226fca4705d1 0xebc17443898712 0x102e20582e8875f 0xba220bc41705d1) (w 0xe3417441338266 0xe3e1c782e8871b 0x4f2335ca4905d1 0x4d4174413d86de)))) (q (q (q (w 0x48e09182e8826b 0xba208fc11f05d1 0x4bc1744127824e 0x4ee09d82e8825f) (w 0xba21c1c38305d1 0xf0417443bd877a 0xa2e14582e88783 0xba21d5c3ab05d1)) (q (w 0xd9417443ad875a 0xdf61be82e886cb 0xba21b3c36705d1 0xa3417444118822) (w 0xa4e14982e8851b 0xba214bc29705d1 0xdbc1e746a394ca 0xa661b78298879f))) (q (q (w 0x10ba14ec36f0539 0x1094174442f86de 0x1d065cd82e8884b 0xba243ecbcd05d1) (w 0x2e8c1744969975a 0x291e5c182e8948b 0xba2524ccb305d1 0x32441744a65999a)) (q (w 0x2c565e282e89597 0xba25aecc2305d1 0x32d417444138826 0x2e2e65882e89707) (w 0x10ca5cacc6b05d1 0x3424174443386de 0x20f641e82e89737 0xba23d3c7a705d1))))) (q (q (q (q (w 0x19bc17441cb8396 0x20b641682e88cdf 0xba2531ca6305d1 0x259c17445b78b6e) (w 0x18d631a82e892cf 0xba253cca7905d1 0x3644174485d90ba 0x11e623c82e8973f)) (q (w 0xba25d1cd9305d1 0x25bc1744ba79972 0x2eb66f582e892df 0xba25e2c36f1bad) (w 0x251417443e187c2 0x2cd659a82e8928b 0xba25e6ce0305d1 0x39441744bd79c8e))) (q (q (w 0x2d1e5a382e89833 0xba23e4c7c905d1 0x2e5c1744c239d26 0x309e74682e8972f) (w 0x10aa625ce9505d1 0x3b54174442b86de 0x324665482e898d7 0xba264fcef305d1)) (q (w 0x3c3417440c18182 0x32c61b78f249953 0xba2659c36f1e51 0xe141744cb59e72) (w 0x32e679782e8870b 0xba2557caaf05d1 0x2a7c1744cbb9e22 0x33361b78f0e953f)))) (q (q (q (w 0xba2668cf5105d1 0x33641744d099f36 0xc8e19182e899b3 0xba21a4c34905d1) (w 0x40ac1744d499f1a 0x34d61b78d349b23 0xba26c9c36f2011 0xdbc2164d99a0ce)) (q (w 0x36a61b78f94885b 0xba25d7cbaf05d1 0x209c1744dd7a0ba 0x2aae55582e8904f) (w 0xba2534c36f14d1 0x1e141744deba0c2 0x380e1b7909e8f0b 0xba2702ce1f05d1))) (q (q (w 0x2ee41744d2b9a56 0x387e1b7909a9773 0xba2515c36f1455 0x17cc1744ca39946) (w 0x38ae7d082e88be7 0xba2435c86b05d1 0xdbc20c4dab9b56 0x317e62f82e88833)) (q (w 0xba24ccc99905d1 0xf8c17441838306 0x25fe4bf82e887c7 0xba2723d06305d1) (w 0x4c417449af935e 0x15ee2bd82e88263 0xba2728c36f20e1 0x369417449eb93d6)))))) (q (q (q (q (q (w 0x355e6ab82e89b4b 0x173a70ace1505d1 0x3ec174436f86de 0xba62f38c1281f7) (w 0x173e34281930d15 0x66c0cf80831c8d 0x32be65790349d07 0x38d2742c27106f5)) (q (w 0x194c4ff4e3580ea 0x2fb62328bec9d1b 0x1bd4393853f0d59 0x3a4e53e8a188a7f) (w 0x3a56009800f1f99 0xe3276ac26f071d 0x1de2208c3670822 0x2502777c7e70346))) (q (q (w 0x386c3474ef184ae 0x1b942f1817f18fa 0x1f563ea89fa8dcb 0x3fb25d8c3ed1761) (w 0x18ec6cd4e1b9a42 0x1d863b086989de7 0x3c262ce85dd1aa9 0x22d2786c3ad09bd)) (q (w 0x1cdc7894f0f857e 0x190c2138cef2142 0x6b2213ca2d0c6e 0x8ba321c6390c92) (w 0xf041c74cef8482 0x1d4c3b743c1825e 0x13f428185d09e23 0x3abc52d8e5c89fb)))) (q (q (q (w 0x395a281c42719be 0x56c4d74a5b8636 0x3abe080838a99bf 0x3bf2125c24b1281) (w 0x56c4f38f1386da 0x44c1548de89e2b 0x7aa089cf1502b6 0xb9c20e8bc7978e)) (q (w 0x37a45258cae9bd3 0x7b473681970056 0x36005800d0766 0xe945898ab90865) (w 0x207a015ca4b20f6 0x3434685481f8602 0x207c65e847f1482 0x250410c802b05ce))) (q (q (w 0x32142f38a25001a 0x36089815b0766 0xecc20f81891481 0x15e412789410426) (w 0x974512825911f6 0xe941958cc28057 0xac525907b1dfe 0x28641d9815b001a)) (q (w 0x150482d400d9c52 0x1b24352402ba072 0x1bba089c4af0dea 0xfdc3af89c30a76) (w 0x14544228eba883f 0x15d432f880688ff 0x41da28ac67b0cee 0x391450c453b8d92))))) (q (q (q (q (w 0x27bc5688824903f 0x3ddc47848459432 0x228449a8853049a 0x36446ec89db022e) (w 0x64c61a8a11093a 0x5b438d8e6b1cd2 0x1af42738e93141e 0x207c4c58a1b108a)) (q (w 0x325a38dca191426 0x21162bc849d1af2 0x30d41df8a110d7a 0x27fc2988bed1426) (w 0x93c12c8de511e2 0x262c7498a0f17da 0x275a12cca19103e 0xd940c78185162a))) (q (q (w 0x80a0c2c3bb1b4a 0x2dac782888f0a2a 0xfdc739899d1d6a 0x1af424e8873030a) (w 0x27fc4f78a110c4e 0xeec6f88df3186a 0x274450a82591372 0x3a4c5078a191426)) (q (w 0x1c6c109881f1316 0x28641dd8f16830b 0x2efa0c2c18512aa 0x2b3c08b89351ef6) (w 0x2b443a28c351422 0x5b41dd87471cd6 0x63e40f898b1432 0x9665f58f4b0e3d)))) (q (q (q (w 0x37cc4ff837313dd 0x3a4c50783bb1be2 0xfdc5088e731432 0x63e40f818f1436) (w 0xd6c35685450859 0xdce6d986f5015e 0x63c28ac3bb1869 0x9bc757418f9432)) (q (w 0x286c61a86348e37 0x28640c78c1d103e 0x27fc73580fa8c6b 0x186c31786271542) (w 0x207c7498a0f02da 0x27fa07dca19183a 0x1d7a1e2ca19078a 0xf9c34e8c8311a6))) (q (q (w 0xd941c58d5904de 0x307461a8a11093a 0x207c4c586bd01f6 0x18d41e28a191426) (w 0xd921e2c18f0256 0x1c6c3eb469d831e 0x2e545cb471b99ce 0x227438d89ff1cd6)) (q (w 0x28443af88d11526 0x3ec60e818502da 0x207c4c586bd031e 0x23c238dca191426) (w 0x32ac199834101ba 0x358c20380570142 0x4040c88e471cd6 0x10dc5ae8c1f0746)))))))) (q (q (q (q (q (q (q (w 0x312c4cc86c720ca 0x207c4c5816d0e36 0x1d5c50c8c1d030a 0x11946fa818f01f6) (w 0xf1449a82310c6a 0x28634e8e93141e 0x2b447418a7920c9 0x30740c280a113de)) (q (w 0x1222050ca19031e 0x2fb40c2848308f2 0x3ee05089b91432 0x2fb40c2844b12fd) (w 0x26e407d899f1432 0x39ac3a340fb8142 0x2844dc8bed02da 0x32f450d41919432))) (q (q (w 0x283c07d8191102e 0x2844dc81851d26 0x28481089b881f7 0x28607d89351432) (w 0x2fb471240fb83fe 0x10348468fd2830b 0x262c489870d133e 0x120424382130eea)) (q (w 0x1d1428b8a11089e 0xefc5f68c35030a 0x61607d847d1432 0x4b480b41919372) (w 0x2d3c2fb896a83ff 0x1b241b743c592e2 0x15042c08dda86df 0x25c42cf83c50897)))) (q (q (q (w 0x120e201878e88f3 0x376a1b7c47906dd 0x2a2428585430ac2 0x1cbc2fb84b30da2) (w 0xf144b88b4f0b3e 0x112c5cf436f86de 0x25c42cf83c506de 0x1414041849086df)) (q (w 0x26469a43c58a1e 0x12444f384950a16 0x417c2598acb12e2 0x112e36485f706de) (w 0x137460a8e290141 0x1b2422580830a16 0x11f2225c4b30bee 0x1b24041850b09ba))) (q (q (w 0x112e25985f70896 0x142c32c80991999 0x112c2488527092a 0x1b241e285410b2a) (w 0x2b2c0ff901520be 0x12cc4b885f706de 0x3f3c379909683ff 0x1c543b7436f8cb2)) (q (w 0xb0c15e83a2878b 0x364c07a83c51d16 0x34f4016813d0136 0x16041b7859f0c26) (w 0x14142a085950b2e 0x1b240ff84b30a16 0xaf66b384e481eb 0x7fc225cafd1681))))) (q (q (q (q (w 0x2a547fa836e88f3 0x122669486c90966 0x19a457984791b0a 0xb404d447988fa) (w 0x1a3420c825f1a7a 0x1b240ff84b31342 0x34f22a1c9750b2a 0x12cc048802d0832)) (q (w 0x18d616082988833 0x109c34ec737143d 0x250223cc47908fa 0x2d7c48f8a4115f2) (w 0x12cc01b86ad0dd2 0x1c565d086c903fe 0x29045128afd1281 0x7fc38a8f55123e))) (q (q (w 0x109c24484271742 0x1ba478f448988f2 0xb043cb872111ae 0x39dc4e2829906f2) (w 0x10646b385670a86 0x12cc6fd84e509fe 0x122407a861b0d92 0x9bc4a081ff123e)) (q (w 0x1c82160c4791482 0x159c6fd8e770c6a 0x1bcc7f2860b006e 0x12cc1608ff51b9a) (w 0x122423c80f50d92 0x1ba41998b62806f 0x150c4e282290e4a 0x290427f8d670ace)))) (q (q (q (w 0x3ba43568dfb09ca 0x12cc48f8941006e 0x11e407a86c903fe 0x196201bce3b0912) (w 0x1cbc042811312ea 0x387c69e8dcd1ca2 0x12cc01b800b1456 0x4f201bc6c903fe)) (q (w 0x171c39785a11fb6 0x7fc25980370b7e 0x363400940378d92 0x2f142498113010a) (w 0x2ffc6cb872f0b3e 0xdc36484b30b7e 0x124c2c0850881eb 0x12cc2d08ddb178a))) (q (q (w 0x160426d42c18d92 0x2db44f344798026 0x26c1618a3b0913 0x142c2828b1d0b2e) (w 0x34f40928491092a 0x18fc23c81ff0582 0x1b2401b80f50ca2 0x106429d409b8966)) (q (w 0xdc07a863f0136 0x148201bc6c90966 0x1cbc6ed84791a12 0x4e45838d3d1b4e) (w 0x12cc01b88270d92 0x16fc2ca836e8137 0x147429084930a0a 0xdc41386c90922)))))) (q (q (q (q (q (w 0x408a07ac09b0966 0x298a160c4790b16 0x3d2161cd090e5e 0xdc16184b30582) (w 0xe0c71840f58d92 0xb0c3988d3d0d5a 0x12cc01b88270d92 0x184c1e280f50b3e)) (q (w 0x1b2416185272046 0x12cc01b85bf104e 0x23ca160c0f50b3e 0x84c10582270446) (w 0x82c5e98f7e8417 0x204448f8a2511f6 0x142c028804f08fa 0x7fc6bb87430582))) (q (q (w 0x34f408086890136 0x167c2df86150c36 0x149c81185970ada 0xdc41382c301ea) (w 0x1cd204dc4b30d92 0x184c04d8b1d06fa 0x3d42cf8d3d0b7e 0xde36484b3006e)) (q (w 0x26e01b85dd08f9 0x3d62d0859f1bb5 0x1ab202ec05d08c5 0x6420ffc6f70526) (w 0x1c2c649420b8e72 0xb067148a18844f 0xdc2fa85dd0136 0x108c148838c806f)))) (q (q (q (w 0xa46149838c8137 0x22161c5791279 0x270a1b7cbcd014e 0xbde1fb847705ee) (w 0xdf639f881301d9 0x71e7b7814d038d 0x1d1c644839714d5 0x3644c684270bbe)) (q (w 0x2dfc7338995038e 0x1d0c363801681b3 0x3dbc19340179c76 0x26520e3c737132a) (w 0x263485783838e6e 0x4547b541c7838e 0x10661fb8ec4878b 0x2c92231ce9f1301))) (q (q (w 0x5640cb44798bce 0x179453b407b80f6 0x12642ba84f08923 0x12ce08b88708933) (w 0x3ada26dc1550f55 0x71c4c844e585be 0x148c24841c796fe 0x13fe1498f188923)) (q (w 0x14162d281610bb1 0x142674e90af16fd 0x26343ab83271d39 0x1c3412c450b8a12) (w 0x1b1c64686f30826 0x142c4cb853b8e9a 0x81c6df45439d3a 0x45c1fa88711066))))) (q (q (q (q (w 0x3a7c4c080d91312 0x81c32a8926840f 0x26340e3861b0a86 0x71e28589970a12) (w 0x14262ab83f71d8d 0x3a72285cb990719 0x1c2c5b345439e6e 0x3cb45954581835a)) (q (w 0x46413e45a18c9a 0x2b243208efa84fb 0x17d60a68f7b14de 0x19045374613864e) (w 0x17d470889968c2b 0x26547e0873f117a 0x71c4c78dc90c26 0x17d606c89890a86))) (q (q (w 0x71c4c786b51321 0x31ec77d4613930e 0x17942a1849118f2 0x38f231ac5f5131a) (w 0x37244c3898917a2 0x35840e3898f01b2 0x238c31a8251120a 0x17d44c685e50b22)) (q (w 0x2b6a1c1c3830a86 0x26422a1c4f90aaa 0x1d642da43838706 0x2dfc1c184628b23) (w 0x37bc2d98d608707 0x372416d83831312 0x17940e3898f01b2 0x179461d8f831316)))) (q (q (q (w 0x118e7c1898b0922 0x118c3198c3b132d 0xe0c49380d91312 0x3e0c4c584910bca) (w 0x3ef408b8ba688c7 0x3644c484630beb 0x3e0c4c58383124e 0x3642fa898888c7)) (q (w 0x3e0c4c58383124e 0x251c103866e8beb 0x1f5c17c8cd30882 0x15d4641888f197e) (w 0x339c56a88751506 0x8c43ab88730bea 0x118c4c683270c52 0x260c4c38dc90c26))) (q (q (w 0xe0c49380d91312 0x263c4c882db1302 0x3e0c4c58f37038e 0x1b147ac40d99d3a) (w 0x81e3248ac6838f 0x244216dc3c701b1 0x2f0a17cce891966 0xc9e673849d0d6a)) (q (w 0xe7a022c1370089 0x11721c1c365155e 0x21fa1e3c1690556 0x32e406c445d9df2) (w 0x17d630d8b8688c7 0x14be29788f91aa1 0xb4391830f03c5 0x42b404f832f037a))))))) (q (q (q (q (q (q (w 0x2b45fd80e7009e 0x245447f8ef30b32 0x7b41098b23042e 0x1ad465f41bd90ca) (w 0x14c44d5894283c7 0x184e20c88bc8a63 0x21c449a87cb1ecd 0xdfc03c861b0c9a)) (q (w 0x17ec08a8bdf13de 0x291c2de874313fe 0x36439e80a11226 0x18d66d689b91c8a) (w 0x1b4c4f78ddd1345 0x391406c86350d8e 0x18d639e80a11226 0x28448058f7b1269))) (q (q (w 0x1436989ef00f2 0x1cf405089130d8e 0x194c5378635141e 0x1e45ef900b126a) (w 0x1415786d313de 0x1b1c5088635141e 0x195639e80a11226 0x1ffc0bd8aff17f1)) (q (w 0x1ba434d88a30fa6 0x28544d1807919ba 0x1cf4050891313a2 0x9dc50986b70d26) (w 0x45471d89fe8cb3 0x27bc39e80a11226 0xd4475282dc8cdf 0x2b243b58f6d0e9e)))) (q (q (q (w 0xb7430d8b7a85bb 0x19bc4f7897b11e2 0x196432a87431c32 0xfa41f983f5126a) (w 0x284489823707ce 0x3f4431a8a0f0e7a 0x283c11b86590cde 0x1cf405089130c6a)) (q (w 0x24d41f983e907ce 0x3f4480c42dd87ea 0x40fc50882dd0222 0x18d4507823707ce) (w 0xb7639e80a11226 0x1be088806f1775 0x1e457085af1c31 0x8dc1bd8bbb103a))) (q (q (w 0x1d0c4898635141e 0x39cc16e873d0142 0xd461578655207e 0xd4408a8e8d2119) (w 0x1cf405089130c36 0x3dec846435194de 0x19661a8873d0142 0x346c1d384971751)) (q (w 0x1054176893506d6 0xcb46ce8fa917d6 0x38640ba85970282 0x1f4457088f113de) (w 0x2eec40e807300f2 0x18d4507823706f6 0xabc32a87431226 0xd4416e873d0142))))) (q (q (q (q (w 0x16cc4ff43518cb2 0x1ab430d84970b72 0x9bc73986f306fe 0x1d0c16e865906a2) (w 0x19545238655055e 0xd4672280d885bb 0x2fb47b842dd85ba 0x26e4250834f0a52)) (q (w 0x1e45dd434f85ba 0x8ac71280d91ce6 0x106c210908d126a 0x2fb461a834f07ce) (w 0x283c16e89b9077e 0x1cf405089130c6a 0x41d47e98a10869f 0x1cf40508913211a))) (q (q (w 0x20f21bfc3bf01b2 0xdfc66c86050b76 0xefc27389350456 0x18d450782dd1372) (w 0xd3c39e80a11226 0x30d44d1437f9c8a 0x391406c837f0ca6 0x26e45f683bf069e)) (q (w 0x1cf4050891305ba 0xd3e02584f485bb 0x293c463883b11c9 0xdfe4628895117a) (w 0x362169c2d301b1 0xa3406c435d86ba 0x47c078838a851b 0x106e0ad8a48882b)))) (q (q (q (w 0x13d64f686291261 0x17ac6538c1913cd 0x16e62bc8b328b67 0x309a2ddcb4711f5) (w 0x5644f3463582b6 0x1b0c422415182a2 0xd9e1b383e48cab 0x19da0c2c41b0309)) (q (w 0x296a1f2ced710ee 0x2e941c2441b9722 0xe2232ccc3d179a 0xb546a643898e5a) (w 0xb9c2248cc88cdf 0x3cd406c44498cde 0x24dc10a88f28cdf 0x61210ac22312ae))) (q (q (w 0x282a0c2c9eb1c52 0x20406c4223971e 0x1a2636a80d88103 0x36238acc0f0309) (w 0x4084729471b9486 0x192c53947158e2a 0x1cd66af80a08e43 0x1cd238ac73d0e2a)) (q (w 0x40cc39e871514b6 0x35fc42543cb8796 0x1c8a0acc2bf02b2 0x3aa40ac47158dee) (w 0xb3e16780d882b3 0x3af239ac2851845 0x56c64f476b8766 0x1f5e1ac83128f57)))))) (q (q (q (q (q (w 0x35021b4c5e706d1 0x292c40648118df6 0x2552406c5291ee6 0x2dda409c21d114a) (w 0x2d141764817821e 0x1be4386869101ea 0x207e11b8bf081eb 0xd941cf82a712d1)) (q (w 0x29944ad48278756 0x21c06e483d9232 0x53c194894f014e 0x209c640839f02ae) (w 0x2c54702896915ba 0x4ac39b89611ab2 0x29941d68cbb11be 0x3002422c83d06ca))) (q (q (w 0x22d41c280a7005e 0x32d40ae8a45162a 0xebc4b389df073e 0x1c1a425c46106ca) (w 0x21fe425891f10ba 0x83c17280c30559 0x1c1c44ec46118ee 0x247c2308365074e)) (q (w 0x22840b387069143 0x212c48f887f0756 0x211459188db1f66 0x84c11882250472) (w 0x212e1d78c40908b 0x24640b3873b1225 0x31ac6b783a690ff 0x84c1b2846110fe)))) (q (q (q (w 0x2286195877490ff 0x234e1b283a7055a 0xab448f83af0745 0xd94469845f1682) (w 0xebc17f8ce091a7 0x108c056891f10fa 0xbfe1b28add1682 0x34b42cc8b3b0025)) (q (w 0xbb41b381b711c7 0xaac4b48bbd16c2 0xbfc1d3805300ae 0x6de47f836511a6) (w 0x319456e84590379 0x1ce448f83af12ce 0x236c0db81691226 0x21fc48082170442))) (q (q (w 0x6f61098845122a 0x108c0569085178d 0xebc65242ab85ce 0x166406f42ff86ca) (w 0x244c17f8ec091a7 0x234c05388b502c2 0x234e383891e85ff 0x1c1c48f8a6d1ac1)) (q (w 0x22d404f816109ce 0xe3437389688e0f 0xbfc38380a7005e 0xbe155891506ca) (w 0x1d4c5b080cd1c25 0x147e28f82ff9d2e 0x22d407c8d2505fd 0xaac017832f0a3e))))) (q (q (q (q (w 0x84c0db81bd196a 0x85c47f8845122a 0x21fc480822111b6 0x22d407c8366805f) (w 0xaac335838905da 0xe0c26f8827054e 0xeac47f8cb5155e 0xd4c1428dd681f3)) (q (w 0xaa403e839f15ba 0x236c01783ab01f2 0x21fc48082170442 0x323a017c21306ca) (w 0x3f449a80f982b6 0x6de1d68933126e 0x254c07e80f912a9 0x2a7c0db821712ae))) (q (q (w 0xd941728285175a 0x3e604983ad0426 0x20f407ec73b12a9 0x299407c87ab042e) (w 0x92a0dbc02f108a 0x6f61a4828b148a 0x14841af8c2f12f1 0x6f217fc093116e)) (q (w 0x53c0db82ff025e 0x2b743d58b8b073e 0x2994422836501f2 0x3e60178baf075a) (w 0x56c1ce88270495 0xf040cb8a451e9a 0xd94097828b011a 0x253a0dbc3ad0426)))) (q (q (q (w 0x26ba0dec8c90442 0x6dc0de814f023e 0x237a0dbcbaf14ca 0x3e40db822d042e) (w 0x258207cc02f14ca 0x17fc4aa81b78e72 0xab402f8c691c3a 0xeb45328c270182)) (q (w 0x2d1c2ff81b6837b 0x55c0a78955129e 0x255c46f81bd02b6 0x2114109822d042e) (w 0x3e401783ad14ca 0x6f40ad80fc836f 0x6f65328957107a 0x22aa10bc5bb13cd))) (q (q (w 0x85c39c88f1168e 0x55c0ad83ad1ac2 0x56c07d4217829e 0x56c23e422d805e) (w 0x85c2ff822d1c1a 0x211407c81bd0442 0x31ca10bc02f0426 0x2b74640839f14ea)) (q (w 0x4ac05382ab010e 0x85c49b88f3116e 0x29941b28157029e 0x6dc0de8221075a) (w 0x84c422802f01f2 0x38742ff824a810f 0x31a40cb812b126e 0x304156805300be))))))))) (q (q (q (q (q (q (q (q (w 0x3e40db8087184e 0x84c422802f075a 0x83c6358d70805f 0x3a1c4918ee708c2) (w 0x8a410e821306ca 0x117c4504087805e 0x294c2ec40f9855a 0x25541ab856b0ad2)) (q (w 0x192c74a85850e72 0x2b744b08d9b0c76 0x3e41d183a7075e 0x21c77283db0426) (w 0x3e6017821d06ca 0x4c2c280c717f9 0x366c056863b0c96 0x392447141b795ba))) (q (q (w 0x15c4b0873912aa 0xe9c4ef805d00a6 0x3b941ed80f9036e 0xbc10e821306ca) (w 0x48c4a740f9810e 0x2e2c55782a9095a 0xeac6358a810746 0x8741b2808701f2)) (q (w 0x227472d4087805e 0x11846fb89df18d6 0x21c49b88f312ae 0x8dc119821306ca) (w 0x21e0178229043a 0x59c07ccf65141d 0x1cd41c241b792ae 0xeac413839f054e)))) (q (q (q (w 0x10120dec46106ca 0x2f3404f8739075e 0x16643ba86591002 0x11841b288c91156) (w 0x2d4400741bd837a 0x27ba10bcd2d19de 0x85c0de4107820e 0x11840b3816302ba)) (q (w 0x8dc10e8087036e 0x84c017816d0466 0x3f607e895a82bb 0x2b746cd8d2d18e1) (w 0x5a44a781350556 0x5741ed80fd02c2 0x8dc10e8087036e 0x395207ec213005e))) (q (q (w 0x21c07e892302ce 0xbe017821d0452 0x2c8c4ab821d1229 0x3f60ad8167010f) (w 0x57611882251245 0x58e7d98faf1229 0x247a0dbce0f2129 0x255a0dec9410452)) (q (w 0x35cc0028955186e 0x348c7228c3501b2 0x1cdc4ad4217875e 0x258c10b89610443) (w 0x8a624689c8842f 0x2a1a116c2e11009 0x178415f42338d96 0x181c36685188497))))) (q (q (q (q (w 0x772155c5ad1c96 0x1cec45542ff8c1a 0xd9e7a488aa8693 0x3dfa1c1c10d1fa5) (w 0x3d454b43899fa2 0x292c3718beb207e 0x225c290874d1022 0xf0600280d881eb)) (q (w 0x26cc62b85f9002d 0x148412588ab0e72 0x5e44b851d0a4e 0x92e2df86530279) (w 0x1b1c36a83c10b86 0x225a1e0cb5f0bbe 0x36a481f43db8f4e 0x125411986f30d56))) (q (q (w 0x3fa42e24405891e 0x29ba28fc101021a 0xdd41f383f51fd2 0x1afc39f88c70f2e) (w 0xf044f384051106 0x3d244558e5d116e 0xf6c28f80f5111a 0x124c2908017116a)) (q (w 0x309207ac48f112e 0x3d47a085dd0496 0x5c7a488ab07b6 0x14842498897091e) (w 0x122200bc51d0a4e 0x149c00b8a091e6e 0x3d644b85210a3a 0x3d02125c6d701b1)))) (q (q (q (w 0x149c28e852101ea 0xf060aa85d881eb 0x2db44d985ed057d 0x225c29380171412) (w 0xd421edc5210a3a 0x149c5b689b31e66 0x222c07a85210a3a 0x5e1ed88b5002e)) (q (w 0x220a07ac2331a69 0x2db44d980f5002e 0x225c293848f092a 0x22da00bc5210a3a) (w 0x546ed40f5800a 0xf6e0c2891c8467 0x2f3a202c5eb1b11 0x8f47f9451f849a))) (q (q (w 0x4c60c381308ad7 0xaa0c3c59306c1 0x114c656402b8bce 0x114e229886286c3) (w 0x410a2c2c7bd14b5 0x1b0c18b45bb884e 0x94e129834c862f 0x38aa1a6c74d1a85)) (q (w 0x169482245c386ca 0x19ae1d68c5e8bf3 0x3b32366c3ad1331 0xfdc6a446d58dba) (w 0x70e36e81c28daf 0x132a36ec5eb1359 0x189c30344cb8cc2 0x150e35f85428c0f)))))) (q (q (q (q (q (w 0x3620e2c1c503d5 0xf363a581eb879a 0x3621a9c35301b1 0xa1c06c435586aa) (w 0xa1614280d8850f 0x3621a3c34701b1 0x1b2c06c46618d9e 0x1b2e36880d88d7f)) (q (w 0x3621dcc3b901b1 0xec406c43c98792 0xef61de80d88763 0x3621afc35f01b1) (w 0x24c06c434b8696 0x25e04b80d88127 0x36204cc09901b1 0x22406c408d811a))) (q (q (w 0x1f603e80d88113 0x362042c08501b1 0xedc06c428b8516 0xeae1d580d8876f) (w 0x362163c2c701b1 0xa2406c42a7854e 0xa3e14780d88513 0x362048c09101b1)) (q (w 0xf0c06c42a98552 0xb2e16580d88787 0x362164c2c901b1 0xb3406c42d185a2) (w 0xab615782ac81b3 0xa6214dc2af0535 0xabc14e4299855e 0xb361578362853b)))) (q (q (q (w 0xf3a04fc2af013d 0x12543c242af855e 0x5e44b80170926 0x216c1b1c61f1a05) (w 0x1b3e3638488879f 0x2232368c28d0d51 0x2ee478c46e796f2 0xa62383c6cf092a)) (q (w 0x1aa635286a90616 0x125424786cf0e0e 0x1cd61ae82d08e0f 0x30d444583c90dcd) (w 0x5c39b89e70bbe 0x1d0c82546e7916a 0x1b3c36888b30dce 0xf32368c495091e))) (q (q (w 0x1c1c36843cd8bda 0x148429390af1446 0xf3228ec9e70a3a 0x279c28e8c210d52) (w 0x2db4367848f092a 0x189c4a88d80879b 0x62c0c682d28a3b 0x636661839e8317)) (q (w 0x14861b283ad1b31 0xd22293c3cd1155 0x2db44f388b30bda 0x2db44f38da50693) (w 0x3d2415f818e8d9f 0xf2c44683490d9e 0x22da0c7cb6d13ce 0x17a44468b791616))))) (q (q (q (q (w 0x22d400b83bf0da6 0x232c8258885031e 0x63c45a81151e66 0xd2636386a8857f) (w 0x123c15f88832096 0x3b1215fc8b3092a 0x45424e81e30b22 0x13e22c8c89b1506)) (q (w 0x320c03181e30566 0x2134137887505a6 0x12742c8832719ce 0xd741df83c90d6a) (w 0x5c5bc8627111a 0x1a240c788b5022a 0xee43a542b39166 0xacc45b85e509f3))) (q (q (w 0xafc34483cd1106 0x30b2159cb6d13ce 0xacc44586890772 0xacc5af888a857f) (w 0x41cc6ad888c879b 0xf34369888500f2 0xafc1a4888304ee 0x40409e9059116e)) (q (w 0x123c00b85df20f2 0x16740c788b5092a 0xbca00bc2b31116 0xc5c3418f05008e) (w 0x11e03c82771806 0x2eaa09ec0170911 0x4f41b342b384ee 0xafe1d88486827b)))) (q (q (q (w 0x4f434483c30e89 0x3d2429342f393ce 0xebc61b80f48693 0x4f40c788b51156) (w 0x279c1a482f31e92 0x63e2f185d281eb 0xdfa179cb6d01e9 0x155c45e8a4f0c1a)) (q (w 0xd2646288950cf6 0x129a1b3c57b1889 0xec439a437f846e 0x12261db8ea0879b) (w 0x168c11980c700c1 0x257428285d9112e 0x118471380d080c3 0xbca063c1671bee))) (q (q (w 0x4d404d40d18552 0x13ec2e9409b8e5a 0x12dc6ca86ad0bb2 0x3d1c63a42338d5a) (w 0x10847d3448f9282 0xf2c4df44958e9e 0xd5416943cb9232 0xd541a582ec896f)) (q (w 0x1ac1a782b68697 0x195a1a7c84d0fee 0x146c2e489fb15a2 0x189c78f44fb8a46) (w 0x13741548aea8a0b 0x17ac0ad819d1cda 0x1432293c3b70132 0x1d82286c0990496))))))) (q (q (q (q (q (q (w 0x386a2bdc633093a 0x194c2ee8abb01d2 0x4dc2e2460d8b3a 0x3d225dc59d0976) (w 0x124400a8013001e 0x1cf48268c7919fe 0x179452a45c58bca 0x1bd425c86ac8caf)) (q (w 0xd7435f87268973 0xab2354c58f0dea 0x13c07146cf8186 0x55c179404f81ce) (w 0xbca071cea3033e 0xbca368c0e30102 0x32144f086e7823a 0x56c1d9824f1582))) (q (q (w 0x56604081588e0f 0x1cd615481690749 0x67c0cd8ded0dcd 0xbca0cdcc8502b6) (w 0x113c15f41218242 0xafe8418d20833f 0xafc624863f0c01 0xecc5a946019e12)) (q (w 0xe8422f82ac8767 0xbcc1b683a199e2 0x67404780990106 0x1a2427c408382b6) (w 0x13e66b68a1c811f 0xe7a036c06d1449 0x2c5c5ae8ca1055a 0x6141d683650a42)))) (q (q (q (w 0x164c07046e78266 0x99c1a980b10ec3 0x30bc2a480e08f0b 0x92c1af82d10a1e) (w 0x2006133858d0a36 0x364a408c35f05a5 0x12fc61248279a0e 0x218e1e48cf4907b)) (q (w 0x2c2ce82db02b1 0xb441b5834a82b3 0x2c7a244c3b70912 0x276a257c4af0d92) (w 0xe3a43fc2771a96 0x3d2441c12f0516 0x2912442ce3119ca 0x3312445c13b20ae))) (q (q (w 0x5841d0488d80a2 0xdc4f843a186da 0x7ac3448c0c912f 0xe8c84e82d083d7) (w 0xa9c17642d1874a 0x275c56e836b074a 0x6c406780f4913b 0x33e106820f035e)) (q (w 0x65a0d8c28d1669 0x1b045a441978126 0x22861f78374841b 0x3c4a421c8430955) (w 0x1f400348b3829e 0x22d616882ce800f 0xb2a45bc6890e89 0x2042464c39f1e96))))) (q (q (q (q (w 0x3e4c1bd48118112 0x1bb413d869a91c7 0x9ee20086ed188e 0x287c3d686b9112d) (w 0x1bb62b08d9e8d37 0xb6e1ae82db15ed 0x2aa41b28deb06cd 0xa9c2e14367889e)) (q (w 0x1dc22e1c417133e 0x2a443b384130a82 0x3c4244bc74d0df2 0x225c20987a10e1a) (w 0x3fda3d0c6e3029a 0x1122472d03f0dc6 0x18242eb49058762 0x392248ec4e10382))) (q (q (w 0x168c574815b09c2 0x24f62278c6e924f 0x251e22783b10e69 0x21412582a90799) (w 0x3fc4328831c810b 0x1cb422982ac879b 0x113c3b5815b1dfa 0x1c2c2b1872488a7)) (q (w 0x105c14283868ac7 0x1c2c3b783d50e5a 0xa9c0c643bd877a 0xdc605418d8e1a) (w 0x10cc1b044178d66 0x71601a81c486c3 0x3c009801505e5 0x18e632486390867)))) (q (q (q (w 0x1a945db830904d9 0x2adc1ee87290696 0x9b635f86f3154e 0xd2a184c66b19bd) (w 0xf7638e87231b7a 0x1c9a14cc03b0531 0x192635f86f706aa 0xba43428a551a21)) (q (w 0x192478c471d8bce 0x12ce25989428ed7 0xbca4a7c5831ce9 0x196a4aecb9d1532) (w 0x2ab463184b1124e 0x92c286809909ba 0x94469d85950bc6 0xb6016809c8963))) (q (q (w 0x2765068af11241 0x1c0c14a84bd1931 0x1dd42b38dc4852b 0x12f62ce85db11d6) (w 0x3c00a80130279 0x24ec2c88938801f 0x95c11740159266 0xda4174800e89bb)) (q (w 0x1d4c007402b8056 0x36f2007cd2d0ee6 0x160c38587250e2a 0x121612b848486d3) (w 0x10ca31bc6370d15 0x5a441147038b06 0x1c9c6de8295027a 0x1cac3968f190dfa)))))) (q (q (q (q (q (w 0x10cc2c78c530bf2 0x1c56852844f1a5a 0x30ac39186f51b79 0x170c4cf82d50e1a) (w 0x10ca205c3670816 0x32436746f59b0e 0xc3426b83dc8193 0x292c22686bf061e)) (q (w 0x1f0c243832d088a 0x38d447e825f0b32 0xd741d88f431286 0x31e44d386f484bf) (w 0x1c8421943dd8bb6 0x111612e8c7918fa 0x4f226bc5ef19f9 0xb4a040c081011a))) (q (q (w 0x342046c3050616 0x1d02168c2d1050e 0x47c7024305850a 0x2e54368414f829e) (w 0x342367c365157e 0x53c70280c1025e 0xa2c1c540d1957e 0x24647658a288da3)) (q (w 0x1bd639b89f5140a 0x281448c84e912b5 0x2472390c9dd13ea 0x175c399856700ba) (w 0x159e23085d317ea 0x27444f784e913fd 0xaa40b4886a8f87 0x109418248238756)))) (q (q (q (w 0x13a44b143058756 0x10964f489fd07c6 0x1cac6c789e30ba1 0x1da24b5c7730eea) (w 0x33e421b857707ce 0xedc0ad889d0df6 0x29423b4c47d0e9a 0x1cfc1fb86270692)) (q (w 0x242c3b489719b0a 0x2a7c49c476982da 0x1eac31a8463050a 0x38a31aced9157e) (w 0x180c6fa8093049a 0x1c2446c863511e2 0xd241f383fd1106 0x1e9c6d586270cee))) (q (q (w 0x231444a8769157e 0x242c39e873f117a 0x3a52071c73902da 0x5746d08a5d0c82) (w 0xedc0ad8da3113a 0x19f231ac225029a 0x23c44aa83b70126 0x84c39e86350c06)) (q (w 0x1ee2301c2250472 0x36cc28f80610736 0x23f44b180550126 0x56c44e83551286) (w 0x1fa44564061876e 0x189c46642818502 0x22f44fb80608737 0x180c422873f08fa))))) (q (q (q (q (w 0x84c11c8231044a 0x1860b6873901c6 0x3b7c33d856d0ed5 0x40fc30d8f7b1bc2) (w 0x38e7e587a71bc6 0x53c0c0817d0d9d 0x3461db81b101a2 0x27d446884ed0f21)) (q (w 0xfdc39b875f1666 0x3440718c0b0c4e 0xc6c30140e39f96 0x23dc0ad819682fb) (w 0x1e0439b847d0202 0x8e40be8c0b0c4e 0xedc06880e30426 0x10ca030c0611f96))) (q (q (w 0x1bfc49d40e39a5a 0x304c21987370dea 0x22f4541874d029a 0x1e4c4aa417d8e7e) (w 0x5f448987c317ba 0x231c3e98739068a 0x34c439f88c5112a 0x231c3cb873d0c12)) (q (w 0x10ca0bec0610e7e 0x6060a68c13112e 0x1cf4304817d08fa 0x25b44b8417d80c2) (w 0x65e39f88bd1506 0x21c07e8e2d0acd 0x182423e873d032e 0x3f60be80610e7a)))) (q (q (q (w 0x1c820cbc3ab10b9 0x1f4c1d5885d0e6e 0x225439c8345118e 0x384218dc73f118a) (w 0x39bc50844ed892e 0xd241f283e708c6 0x1ef42a586270aae 0x28544e887c3046e)) (q (w 0xc6c48989ef1cb2 0x2a0c44a817d01fa 0x231c45e88c50fa6 0x3f603087390e7e) (w 0x1504324832d1991 0x378c81f814d0866 0x2d020becfcb0d62 0x304c0be431b96f2))) (q (q (w 0x284c35c89ee82fb 0xc6c6058a5b02fa 0xc641eb86d482fb 0x11dc0e682f50a7a) (w 0x20ec3f08af508e2 0x25a46b18a8f1bc2 0x6c41f382a70202 0xbc1b284631192)) (q (w 0xa347e486b10756 0x60460586271f96 0x11f439e860902fa 0x1864a4806101fa) (w 0x19ca07ec42f0625 0x1847fb417d8ade 0xedc75540618d3a 0xb8e171843c8303)))))))) (q (q (q (q (q (q (q (w 0x23fa17acaef0865 0x10dc48085a111c2 0x248467c8da30df6 0x23844ad432d9e32) (w 0x33e46d1893b086e 0x20ec39b8a37058a 0x18e21ebc73f118e 0x10be7b783e5829a)) (q (w 0x9b21ebc3d700c1 0x1847e58c0b07ca 0x18e43b643d787ae 0x2bb221ec14d0df6) (w 0x1c3421982ed07be 0x2cac0a68207087a 0x192c219420799f2 0x9448268432887b))) (q (q (w 0xba62f382e9129e 0x253c3998c6109c1 0x179c1db84791c3a 0xa06140841e8a3f) (w 0x147c5a086130e7d 0xf5e03083d70eae 0xf5c2b3cb6f1e31 0x36121ebc47d00c2)) (q (w 0x2d4421945a18f4e 0x168231acd2d0c07 0x147c03045a187ae 0x10ca28fc5a10eae) (w 0x2d418946398196 0xa143a984330dfa 0x19066968cc90ee6 0x14fc21985831b81)))) (q (q (q (w 0x190229fc6bf051a 0x15dc49d84370846 0xbca320c355102e 0x332c1c784ad0246) (w 0x1cdc48c864107ce 0xeac0178f19050a 0x16843ab83d71046 0x18603085670a3e)) (q (w 0xf5e3a985a30c31 0x160c38585f51e75 0x90467783d70866 0x2524030847c8483) (w 0xb4416940619fee 0x56c82343d7913a 0x12b6030844f128e 0x248428fc6e31209))) (q (q (w 0x1cdc28f8a368acf 0x24140c6840c8b43 0x119454588ff089e 0x24141f3826a8beb) (w 0xd9a30cc7371232 0x12b42d086190b86 0x17d2256c69d00c2 0x522b3c567181e)) (q (w 0x113c00784850d52 0x22f43e9825f181e 0x1cf42b3873f118e 0xf545b782e506ba) (w 0x184256802b1b5a 0x565a18060801f 0x252400a800f0e11 0x1ee4400400f88fa))))) (q (q (q (q (w 0xe41b6811d035a 0xd540c5828905a2 0x20c44e8dc70496 0x2641db815b0302) (w 0x10ca00ac00f0bd6 0x17ac20281551b8e 0x18611e88f68057 0x3dec0a68e7b14dd)) (q (w 0x1854219411d9242 0x62e0a68da11ef6 0x34c412fca371276 0x97a202c73705a3) (w 0x20745708737169a 0x3fdc5a08b79080a 0x12c200ac0150d3a 0x1a3428684d90c86))) (q (q (w 0x97e2f1859514e2 0x23fa202c00f002a 0x15fc6078f0f18e2 0x178c49088491cfe) (w 0x12143098d84890b 0x29c41f2824b0e7e 0x29c41f28d84890b 0x2dc43b58fc4895b)) (q (w 0x29c430d8595095a 0x3c00a8405090a 0x110a00ac9491fee 0x3f8c21944058632) (w 0x11f2121c243067e 0xff440b4015802a 0x10cc1b28b4a867f 0xc8c44b8691090b)))) (q (q (q (w 0x19ac01c4323829a 0x2642f580d10106 0xa1425b40398756 0x12c62ab84e481a3) (w 0x22543f187bd0882 0x22f4462883b1c9a 0x189c39f8a17118e 0xbc51b891912b6)) (q (w 0x92c1918039032e 0x139c39b8a1f13ba 0x1ce41a28015001e 0x387225bc47d1fee) (w 0x1cc428543098612 0x142e35686a7092e 0x143600a8323001d 0x38c45f0881104c1))) (q (q (w 0x165412585251042 0xeac73f82850c92 0x208c1b281971e32 0x97c2ca8a7119fe) (w 0x3c00a850d0bc6 0x18ec2c084328a1b 0x15fe53885e30c96 0x12da2c0cd151285)) (q (w 0xa9c4b444b78a1a 0x1b2c14684631192 0x11f22d0c3ab06ca 0xe45a044b7896e) (w 0x5400784b70d62 0x1f8c25184e48073 0x3a642ab855f1066 0x28a44a8851d0882)))))) (q (q (q (q (q (w 0x1acc313873713ba 0x16841a28dd30f5a 0x139c1918197005e 0x3c00a84b70b92) (w 0x7bc79f44a38072 0x20ec3e987e11b7e 0x33544ad86271ac6 0x1cdc50f893b1996)) (q (w 0x128c0b181971b0a 0x5401c832302da 0x3540bc4163801e 0x19940f885331b76) (w 0x295c44787bd1b02 0x1f4c3f081cd034e 0xf9c08084071ac6 0x6c44a5892b17b6))) (q (q (w 0x65c1d585a108c6 0x26ec4e3901b0c4e 0xc8c0b189b11382 0x5400784e70072) (w 0x5623e850d096e 0xb2201cc2310c41 0x252206ac39d1e96 0x13f43564015802a)) (q (w 0xf5414486f705a6 0x36d44fc84330b46 0x10ca0b1c24b06ba 0x11540d48b511a02) (w 0x56c1eb41979b6a 0x7be1d880991166 0x82c1ae824b0ace 0xb2600a800f08ca)))) (q (q (q (w 0x25c07083110e4d 0x58c06982630b2e 0x92c1ae8db5032e 0xb240b6847d012f) (w 0x63424386e3081a 0x113c1d88085120a 0x2cc00a835d001e 0x252400a800f09ce)) (q (w 0x24da007c0151686 0x10ca00ac9bb067e 0x2160a688971e22 0x8f4056835301cd) (w 0x117c7c48e9682c7 0x3f7c2bb418d85ca 0xa8c0e34197998e 0x7b4043854e838f))) (q (q (w 0x1ddc83e891c8593 0x175c395873300ba 0xcac15643118ba6 0xcae02e8777074e) (w 0xcaa1a9c3290559 0x3b8c1ba439d8e66 0x2124097849286eb 0xeb459280831cfe)) (q (w 0x27c19243d78bd6 0xa462118290864b 0x250c4e3810f2051 0x175c395832a821f) (w 0x124155432b8ba6 0x353c0bc8adb0a86 0xad2024c079093a 0x55c14f8e471daa))))) (q (q (q (q (w 0xd941d684df073e 0x2ba41ce85d68557 0x41ac297439d82b6 0xc46304831088ab) (w 0x201a1a9c05706a5 0x121e2208ed711f2 0x16c446586250951 0x1e5c00181092082)) (q (w 0xe45e8a83118e 0x10dc249ccf9146d 0x3efc0c58a368947 0x75c00744a98e6e) (w 0x128e39b84a2896f 0x414438680570559 0x139639587330eee 0x13941e08ae912f9))) (q (q (w 0x56c11d83c1841e 0x33e44b189431242 0x3b0c19c843289cb 0x1d346d081530476) (w 0x3964489893512aa 0x3e1c51b44e589ca 0x361227ec00f0d76 0x239451b450d99f2)) (q (w 0x12de00786bb096e 0x27c228ec18b1271 0xfc0e38ef51612 0xdd61ba8f068a87) (w 0x38041ba8543143d 0x21c0db893702b6 0x11dc4b68213044a 0x20ec3ff87971506)))) (q (q (q (w 0x303c39f88c7117a 0x7b425183f7001e 0x5ba0dbc5c9068a 0x150e1fb82250c4e) (w 0x150c0db86bb143d 0x150c07c84a3001e 0x189c29641b78946 0x1ccc063452d87ee)) (q (w 0x24ec11d810315d2 0x1aec48c895b1916 0x150e1fb816e8207 0x6dc60781030a59) (w 0xfdc57d810116f2 0x40e251800f0c4e 0xdcc3af826f1031 0x28440a980950486))) (q (q (w 0x244c49a895513de 0xfdc232875711e2 0x1b0439c8b790c4e 0x40c29686b10d8a) (w 0x4042a182130472 0x303c21b862715f6 0x6dc25183f7001e 0xd8c64341038d3a)) (q (w 0x20246898b931d32 0xfec5418a4f112a 0x1cfc25388bd118a 0x1b340eb4153844a) (w 0x3c2e486bb1232 0xd8c258867a836f 0x20e444c8b931d32 0x1f2c3e887d3149e))))))) (q (q (q (q (q (w 0x5bc1fd8f0705c2 0x1aec36281b713ba 0x10e421d822502a6 0xd14313800f086e) (w 0x1fac77b42438b92 0x155c2218889063e 0x1ef434983fb1726 0xdfc11b84d51b02)) (q (w 0x1ffc3e9834519b6 0x344c4628895118e 0x22f45278ddf1506 0x21a21b9c6270e7e) (w 0x349c75d801d09de 0xc7c43b82b50572 0x2e4c33b84430aae 0x377c0178a1719f6))) (q (q (w 0x2a0c52788951a26 0x22f4462883b0ffe 0x189c007873f118e 0x40c12185c9068a) (w 0x74c148437f8946 0xc54156838500ae 0x332c221816720a2 0x336c1fd83ed12b6)) (q (w 0xd9401781b702de 0xd14121837f0d76 0x3c3ab84370b92 0x5be25186270206) (w 0xd140a986bb1425 0x54e21c843b0e72 0x244a121c1130865 0x1ce41b9895514ca)))) (q (q (q (w 0x2ca20a9c00f02a6 0x5bc0a9800f0d76 0x40e34e81030946 0x24ec0a9c24f0765) (w 0x22f20b7c9bf1232 0xdc4717424f8736 0xfbc171831f056a 0x231c3ff824f0802)) (q (w 0x93e39f88bd1506 0x189c5e081f71a65 0x1aec0b78115043e 0xd140078c0f049e) (w 0xd8c65b424f8b92 0x87c17087bd1726 0x56c78643739a26 0xdcc5a1890906ff))) (q (q (w 0x1f4c5418a4f112a 0x1cfc46388bd118a 0xe6e2e48345001e 0xe6c35d8b43137d) (w 0x93e21b800f049e 0x2d2415d831f0085 0x1004573404384ee 0x5bc1358b75022a)) (q (w 0x1ffc54187370086 0x189c39f88c7117a 0x20bc3f9882b10b2 0x303c081824f087e) (w 0x24ea15dc4a3001e 0x1aec4ad89bf014a 0x93c0078c0f0576 0x3fda127c4a30206))))) (q (w 0x40c12782bb9686 0x40e34e81030416 0x3842127c5370da9 0xece3138a4f1e16) (w 0x27d447b84db1275 0x2a3a258c95b1232 0x26dc62715ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,933504716191616708091046076435),(2,8412152194057900466201),(3,53198639737299335484858408),(4,7637744768021773295756),(6,614076595801589187452196003871),(7,14228070440),(9,119860593524871),(10,67706930150773806041047065),(11,9187446902900583858229),(13,10920940888539839766533),(15,693328631907169929454030012421),(17,9887797135016103903245),(20,623989487689483388551901184148),(21,968386083560874137),(22,7379382258550462029958),(23,4362502177),(27,15369674953),(28,12986944727088997343261),(30,1711436583582441549),(33,6004321182859829149759622894452777),(34,532378599793567362925697572997),(35,284377895766299539827196684444626906325016880376594436),(36,17075727563933681782454784433281144314121088962908804142596121),(38,124824173590529663033212935),(39,7674638256168252833927),(42,60453633577601448048566417),(44,7342659913237203697799),(46,109414159106183),(48,725166961717985296),(51,8701401335782853755795872046882841),(54,67707815860250107605614688),(55,18135842833758628912242693),(61,64986551926765506207555719),(62,79723788034088),(64,689131016530862120),(65,7969961824275678830740),(66,16980492340),(67,1008893188150665249),(68,79723788017704),(70,8744801627218558124072),(71,16711876648),(72,110510113595432),(73,84122371432488),(75,2810198823742699305647183928098142572751405096),(76,110511187370024),(77,1130498624762978356),(78,623990696393653794982947364905),(79,7379382251952721133609),(80,117658012811350),(82,12953313437),(85,71334740884036637108084869),(89,123708011126856),(91,515044718533180521813973803150),(92,127557308907629),(93,138551283908638),(96,91269733990452),(98,8781505959783715446919),(99,968371787158249616),(100,752188558677237801),(103,470469204642362195765718188152),(104,8560118007649551155240),(106,57733181584610906826932264),(108,8560081975006121230376),(113,14631403710),(116,972895731106521223),(118,99135754568056224505602065),(120,12013690932),(121,139103322202328),(122,80273342496888),(123,207993875794555024665588318212),(124,15034138720),(125,14362550358),(126,5111751585853697020953511817478197),(127,118207835963539),(129,8265096174669039919152),(131,64684910501922991736430617),(133,118211795820679),(135,5111642636247988835343375425413145),(137,125909249663177),(142,86321864343576),(143,84122639949876),(144,959350843269759108),(145,86321663205428),(147,117107988783156),(148,534855082637753817925822873745),(149,86321931657268),(151,84122639835188),(152,7859002109165579575348),(153,117108257234996),(154,86321663090740),(156,117108525670452),(157,117107988668468),(158,80273342496821),(159,12885614656),(162,3209972179399069605907),(165,10330568516987066195975),(166,2072783),(167,101165338615860),(168,9150553418602596302968),(169,12953297049),(172,65289927318514504312086568),(174,711654509541597217),(175,118761685508243),(177,62870525909568882736169000),(181,428359293447726618612752400430),(183,56079388213272),(185,227806659411078104409348145160),(190,12986944727638216351775),(191,9150598491985956544632),(192,7969961801733609947176),(193,117108995465268),(194,12953264180),(195,923344037020311688),(196,37782510914157413711216669),(197,2072733),(198,137451302936726),(199,1013428127752855702),(200,14362001472),(203,8194393093405153348624284020711456),(204,1121517267924459716),(205,65289927187891973445066902),(207,106114684551208),(212,1409183),(214,981902929958609095),(216,1031425479670136872),(218,986374640124461203),(219,64987585079524027691073560),(220,7647000798266015276209788128796680),(222,9150287705672744706081),(224,118211795796118),(225,32946918338680239438708780),(226,2799066147986894791331911963036175998576132229),(227,89464975227459293654884359),(228,257520848017045989606123896840),(229,16979959860),(231,19647332235236435579551764),(233,7010478906672111853710),(235,125352446599209),(236,467994533489602041545992814728),(237,240188780329932554224498057238),(238,4612122919274396745760),(241,13134568225872584286281),(243,66196547783641049131622548),(244,1010191112170186327141122588703),(245,136903493099560),(247,70125630542929827026116648),(253,11806208975237504294929),(254,20771337609743357579739415999789916185),(255,1044961020786090036),(257,14905446628855839596585),(258,2150158270771006118226982751887364),(259,139103322169532),(261,14362288192),(262,89464975218441099283865638),(266,1008893188419747873),(267,711636914335367193),(272,10604191774),(273,116556286296088),(275,15235408062),(276,109959283499049),(278,381133864946563471140994875046762207502361),(279,123708816752797),(281,41210855092472251018873273622220497016),(288,114856254866593628474810493),(289,1031448574113202377),(291,207993875794555023565875363844),(292,123709823377553),(293,15638011944),(295,4021840605968463151148),(297,106115221397649),(300,1139541563448033469),(301,123709487784081),(303,8302003223650905563176),(309,4612122914324513988633),(310,76473007712841930940940328),(313,89464348029149190027550728),(316,1603336997580382213),(317,563007134804385837),(318,1387164216272003077),(319,881501563393400291938766487556),(320,7707625164622999911978964070211588),(321,10773348927599370608644),(322,95118829191208),(323,95118829854760),(324,125905692565544),(325,90718635196456),(326,125905154768936),(327,125905155432488),(328,8449410521610939695156),(329,125905692565556),(330,1130529414310109317),(331,125905155432500),(332,887303695665373225),(333,1026915284114505769),(334,1026911433608568873),(338,136904298897601),(339,11745419304),(340,11208286248),(341,49185776750171108842050086173885726761),(342,95668719894569),(343,9150449853403419287593),(344,21542936680),(345,30528070462667263844786201),(349,8120696884),(350,76170591772479838634606726),(351,7969952819826344042629),(352,16644751480),(353,12986944728737325260817),(354,139103321694310),(355,128105520898088),(356,29233155155864110894540176063082547909818365239321),(357,8560118009300832780328),(358,7084346957107567919145),(359,8560118003803140194344),(360,11363752851839675539509),(361,8560118009300698333224),(362,12953534641),(363,12986944728737727643663),(364,19647332235236435579535368),(365,1139516819134160936),(366,139104932773974),(367,17614096561584327188257083269163991089),(368,983009019136208714960300400665),(369,3910998008641085620268),(372,76170628638945288844976281),(373,6653432566578965862610439078215684),(374,12483674284),(376,96725429056282854917668884),(377,9798992004),(378,1139534415414362318),(379,114859759342582636816474144),(380,954848893110493205),(381,1639370194458083389),(383,14020088499305101885472),(386,139099831173160),(388,123709487783988),(392,614085967264501860363773608086),(395,89464237222577361268318233),(397,45943793376363222957301813),(398,990910129817288852),(401,139102650966068),(402,283149160955990372486338690967632228679721),(403,31133566511757490439618580),(405,7969961818227962200105),(406,96722367288618820718469144),(407,131402243891334),(408,32946918298147842523758608),(412,1794207),(414,14610298719827592028177),(415,562996687027806233),(417,12130544221903226470881691335905116169),(418,876630),(419,106114751782952),(420,7646777934906457516293054781685792),(421,12483698728),(422,16980418753),(423,125732122491488924701327367),(424,2039848),(425,11208351785),(426,11879686184),(427,7674624745370176069774),(430,12953460776),(431,11879456808),(432,9298028309044511604789),(433,12987070831177366765599),(434,1466420),(435,12953550900),(436,74961702783295263971057705),(439,62567814839319308994125876),(441,517287690648353550209147937499632948731929),(442,419245490041708581165140276767419340677126),(443,1139540462392582301),(444,11363757328497979400217),(446,36573843402999164714557457),(447,118210251923508),(448,257515709381282286892631638024),(449,30528070408617470642593817),(450,783720903834050612),(451,846777896962129972),(452,30528955852333008231235601),(453,828760198978109492),(454,846774597487591476),(455,846777896022474804),(456,12987070831176628543513),(457,136904298913985),(458,16778731687),(461,292678063947862725126616241902882132492319),(462,75565833687738599500619817),(464,968375084820512809),(468,1697903792319922201),(469,12415565864),(470,12416393268),(471,16711622708),(472,12953526312),(473,1032552009625728512242911510572),(475,12416393256),(476,16711622696),(478,113812405911592),(479,16711688264),(480,64986773287697689592643625),(481,136901613223976),(482,84627943648315083336130577),(483,968371788164882567),(484,136902151184424),(485,136896043286552),(486,567042432382932494873013756052),(487,65803925509050871031312208170699718687),(490,1581228),(491,118210990121012),(492,123709488275615),(493,106111194005528),(494,123709488275616),(496,968391031362986036),(497,138546787024920),(498,16980386013),(501,869298094524989615),(504,1711436584052023325),(508,11806208965891655467037),(511,11363433064927097757716),(514,3910993502292075184158),(515,37782068079683264107937804),(516,4219251282054889266484086431613062),(517,9150521921995795865652),(518,106115557081245),(519,139103590424753),(520,842263300809064500),(521,139100905914420),(522,828752501658509364),(523,1135024212408213609),(524,15385147554160794050585),(525,1531277205459083332),(527,114861382656080365515874348),(529,103915459944500),(530,58491711513207552796028237817227943988),(531,123709488275657),(533,864795044049289269),(534,5111711971772292256281481385705525),(535,2072801),(537,14631420108),(538,123709017530401),(542,1013431426824650909),(543,174826644299806),(544,12986944727088862855199),(545,3910993502291873857566),(546,8302007728899263537305),(547,1139527816666407069),(548,12953551032),(549,5608373214888088477725),(552,977347095474798616),(553,968380033025490985),(554,479138343962291096286975437379767795712031),(555,12819202207),(557,842261101920100502),(558,63140865368411048577893565410872508460),(561,125906698272808),(572,123709488251033),(574,1753209),(575,7707625164623959286801380151754756),(577,1878069767647240212),(578,9335070433024144932916),(579,8215247431306696700396243467370527),(580,8560257615390850482216),(581,119687567144357779625836585),(582,66525352976425),(583,386601978054487695099226113023435073650719),(584,1121520016971981000),(585,12751700070),(586,139102919336093),(588,99135754568062822179741766),(592,139102986444974),(593,8322490431),(595,4464580475937112850464),(596,558512879952109589),(597,11953940565911115702276),(598,1013428127148245113),(599,1031443075682607240),(600,64983526264353022613323792),(601,126039814556467958842564661),(603,954831298844500032),(604,1044961021927202980),(605,8117535783463834329221),(606,1013428127954174142),(608,954875284611965060),(609,1026932878649892996),(610,1026937276696404100),(611,125359158239381),(613,31435650370187261385113608),(616,99135754523020228232028167),(618,10330559509787811454981),(619,123709353959584),(621,901323111906560515328555974676),(622,123708817023133),(623,104465953898548),(624,113263121064070),(625,119310435016855),(626,57428551611557275723071512),(628,7140101458947501073167453675315225),(630,1878109354898235477),(634,7822320292946741272648),(636,1121519467013898336),(637,74961333848387949511508040),(638,954831298844499998),(639,15369281588),(640,12987070831176427241489),(641,1139534415213011132),(642,114852565035850290759737397),(643,65894427067769522454855813),(644,63144820480370397701593152072028954656),(645,6896603643066257636832965005320244),(646,12751700089),(648,229253879308365),(649,1878058225996537901),(650,16711983257),(651,15637946545),(652,15053020595190753755202),(654,139103522553884),(655,16980123688),(656,117110606078004),(658,1135034664748851407),(659,74961333821368550971867176),(660,139102986444973),(663,3925101313739088668212658934113614508121653279),(664,1135023664799686749),(666,871608923411475771952847912968),(668,136903627808968),(669,139104932896820),(671,8449622215533712015400),(675,9335174023512558469308),(677,106390084249001693230407705),(685,1711436584051941421),(686,871608923411475773052359835680),(689,1044953875235856560),(690,7637744768020833730696),(693,7564070381167729320071),(697,3568263527607189246879915393821370851401130001),(699,4464580475937247166496),(701,309517654655852341340592898077),(702,381133864946563473257242248670869387993113),(703,123709488177309),(704,102767992528886347229470745),(706,12986944728738264948768),(708,123709353992393),(712,1032479775496354295908254785561),(723,1017935026518900883),(725,4612100385331193577503),(729,5030569956677818536771427964485684),(731,7859141735599918260276),(732,37782510945678763281874961),(733,1013430327111753862),(734,136904768757973),(737,106115556081704),(738,136904298913952),(741,12618009843414641926169),(742,118210721669252),(743,1013430876397576345),(761,1013430326977044532),(764,118211326050451),(766,1062975421241958576),(768,8080646800016091455645),(769,13826097342),(771,309517049787042104611669819408),(773,1117012568382709880),(774,76473708644076886600949880),(776,563003284097843229),(779,20771215902906334981634086399901933593),(782,123314344747336099095494722),(790,12986944719391476154397),(794,1671358),(795,1013430326977495200),(796,981896879624298639),(802,138555176222816),(804,125908041441320),(810,30528956027997586175893521),(811,1121520017039089871),(812,62870046294222966287826996),(816,136904835899432),(819,1044961021591396497),(822,14647043593583743614985),(823,1121522215793655848),(824,968378385436033183),(831,774707107509485710),(833,89464237222577361335427080),(836,16712015912),(840,1868003),(842,869298093988085920),(845,1008923422640382048),(846,15033376864),(847,517282369375186869726752533728843304239136),(848,12986944724889437282336),(849,9261238419633185267764),(863,15638241320),(870,1031428778540843060),(872,6789203541231573303336),(874,4021840609816753848364),(875,55617155432282650738958397),(876,106115221414045),(877,30528513220547232219209748),(878,64987179291706597158600849),(879,1878069770868924493),(880,176477790969924),(882,74961702819324609671962744),(883,76170296588513973337751593),(886,129756265242800),(887,1639370194458083372),(888,1639378441399271468),(896,123709823844557),(897,123709689569484),(898,1139523418150256797),(899,972895729965310105),(900,13422764104),(904,1139538262832316561),(906,614086269495902716976307806249),(907,4612100396326914007069),(909,136904298405928),(910,68010194889099207213523008),(922,968378385838432296),(928,103366442385460),(944,7563957783479456989320),(946,31434469571377318393446417),(952,137454792868015),(956,1751936540138848260),(957,30527332484806378459922440),(958,49183545467200383874201322732220628996),(959,1787965337157812228),(960,563000535318700052),(961,1751958533056086060),(962,37222542251367660101591111394470723624),(963,1823994134176776196),(964,27808430103909514592354336),(965,1842008532686258180),(966,2150158270771006118234128973406212),(967,229252201357332),(970,3514653),(971,3547445),(972,14352044320389790793794),(973,1445711009750097961),(975,4464580495730469937225),(976,139100905013300),(977,2398355975300804935697),(978,3318029),(979,2072628),(980,2109551357672841624852033526038545),(981,118209043963956),(984,3481873),(985,3514641),(986,3547409),(987,1121517267924459668),(988,118209849475231),(989,257506036793998641153001570312),(990,12987070831177568526368),(991,3350805),(992,12987070831177568362525),(994,527425932572828993108897931316),(995,262470492037476332793191841836),(996,959376132037197876),(998,3449113),(1000,3514649),(1001,3547417),(1002,693321382779867144933582512148),(1003,8707732500884695056524),(1004,3318043),(1005,3416349),(1006,27807507699133690547486740),(1007,16778739884),(1008,3547421),(1009,11806479192865621934111),(1010,3547423),(1012,3252517),(1013,3350821),(1014,70125667467949770584162437),(1015,8782540869556344792471200375939080),(1016,3252519),(1018,8560262140434175893637),(1020,3449129),(1021,3481897),(1023,3547433),(1025,118211795820703),(1026,1783483730447679532),(1027,14942340130748496445506),(1028,1819512527466643500),(1029,1842030525603495980),(1030,9335119975367952531640),(1031,99135754491495030840434713),(1033,9224335854458395435033),(1034,2398355975300804952081),(1035,562996686692261913),(1039,240182432915918712263783161878),(1041,118206560108584),(1042,16711876809),(1043,4462664967283387007182228157538357),(1044,3187007),(1046,8117535783463230349364),(1048,972894631594852373),(1053,3547457),(1054,8449581681490282053765),(1056,846777896961876020),(1057,14647165200672710238212),(1060,118761685852295),(1061,136904298897460),(1063,3449161),(1064,3481929),(1065,3514697),(1067,4464580457792821952520),(1069,14610298737421724516418),(1070,118209849319476),(1071,3318097),(1072,104465953792135),(1073,1121514519011008552),(1074,12483698833),(1075,16980287693),(1077,101166211055668),(1080,229254349103124),(1081,257522661590296898781246423072),(1083,262472003637517751443241058334),(1085,3383639),(1086,136901815468084),(1087,30528513220557678989090836),(1088,186931204554819),(1089,6936804518167793008680),(1090,534855084593230300672601129080),(1091,4381532852078096337954281275785241),(1092,67798335410197147198151780023988142124),(1093,1121514519010517044),(1094,972895731307323527),(1098,3514721),(1099,16980222004),(1101,3416421),(1102,101166613708840),(1103,37782658488106155097006109),(1104,1387177408666705940),(1106,2048159),(1109,963850593599782998),(1114,8560118003802200670248),(1115,16711614504),(1116,29319845655362830996938769),(1119,1067478469435760772),(1120,7674683292164526555269),(1121,11806479192864682352657),(1124,70124671235668553455927336),(1126,229256563753020),(1127,1139534415280119956),(1129,136353804386328),(1132,12986944727637813633041),(1136,11806208975238309601309),(1137,18135842811234582790307848),(1140,9187455935386055524416),(1141,123709488275654),(1148,12986944720490987782175),(1153,1139534415213011092),(1154,12953550888),(1155,63140865363454452717487103190998990864),(1157,548888),(1158,1387164214594281513),(1166,614085967264474838763459231878),(1170,139101979811997),(1171,986406529719804038),(1172,120410952876103),(1174,9298172441277165543580),(1175,1026930674324283433),(1182,106115489833105),(1183,1265580220472336404),(1186,7859258841833204129844),(1187,118210453102632),(1188,14228070484),(1190,106389051208803469509255191),(1198,8449622213886123122834),(1199,8052809881137044388154088483864581),(1202,1873533183275270192),(1203,136901949448244),(1204,103915527053364),(1205,118761685844158),(1206,186922681524277),(1207,689132665597231156),(1209,13909408034862441865241),(1211,99135754491495030840303621),(1213,10330469437794794242065),(1214,13423403151),(1218,562996687027806228),(1225,1265580219130355732),(1229,1139536614907363414),(1230,1878056573977665577),(1231,106115557081140),(1233,68916667879307815548166169),(1234,402911604102222175156457729655256865980422),(1236,29319661219451688064376857),(1241,1117012568181407864),(1249,1711436585125814325),(1253,8449622214435878797445),(1255,1116976830361927800),(1257,9261130317296189997108),(1261,13134536690777708732457),(1267,1116972980930379896),(1275,15385147560759206092853),(1276,125907840344240),(1291,4464580493531446640672),(1301,702645114753835061),(1302,123709823819977),(1311,12986944728737324933137),(1315,16712007732),(1316,12953239604),(1317,12953575596),(1318,11363577191111498047513),(1319,3416445),(1320,4612122919274463854624),(1321,1949907),(1322,123709823844559),(1323,1878069770600488980),(1324,12654610563498200170504),(1325,8322211925),(1327,972895731106177177),(1328,1013428127551529110),(1330,10671562804),(1331,1387141674135953433),(1332,37887379407770423859072113561675268149),(1333,1121520016703422654),(1336,123709823836361),(1341,977365238222061640),(1342,16711950489),(1343,101166211129494),(1345,3416405),(1346,1265562078530674713),(1350,2892097),(1351,563009333559468052),(1354,1139528917520589001),(1357,160950945671151468505186172948),(1358,10330613570575056158737),(1361,7933059331129169125523),(1362,5866771765253798805646),(1363,139103590645948),(1364,12953526324),(1365,959370087072161844),(1366,968384434159108228),(1368,18135842793220184280825864),(1369,1013428127953821748),(1370,37782510914135971355328529),(1371,139105000005852),(1374,4612140932572992053308),(1377,37782658542155949306093600),(1378,3416373),(1382,1535774206540029981),(1383,3726625148993387438100),(1384,977365239832690760),(1385,1607840598483181641),(1386,29319845709414273399390228),(1387,7969952819276588228755),(1388,137452376875142),(1390,1564844),(1391,2398346974700163596320),(1392,3514709),(1393,9297843613625530097688),(1394,968380033428332698),(1396,118211594494105),(1399,139103322177741),(1401,10469974044),(1406,563003283292266521),(1408,169882935853116),(1409,4612100382582011887636),(1410,4464440867097980248089),(1411,7969952819276588228756),(1413,765117070277910379577909714997),(1414,1031449123667746969),(1415,16711753921),(1416,1121512867863625752),(1418,828760199582089268),(1420,65289410679057909577621637),(1421,2535558721303479567159450793091080),(1424,544758907139085310978716827701),(1425,711652310518341665),(1426,118761685926041),(1427,25691887514808089223266312),(1428,14362288230),(1430,900803498021822473),(1431,1878069769794920477),(1432,37782510954692559136620573),(1433,4612122918174146920480),(1435,12581147876616525348872),(1436,1139531116677685405),(1438,107598235323379624643567657),(1439,229254349103172),(1440,10201538584),(1441,1581108),(1444,89464348029142593159110694),(1445,1139534965237276850),(1449,106115221422237),(1450,8412616123095850721344),(1451,1121522216464916676),(1452,2398355985748044578848),(1453,2398355985748044546068),(1454,623979815286658157105034461236),(1455,136904768676053),(1456,16845750444),(1458,27808430090378922017587208),(1460,1261090910939324424),(1464,4612100396326712680473),(1465,414377898989232148),(1468,4612122914324849532953),(1469,3726656680787848798228),(1470,2150158270771006118239077379776518),(1472,8560316177031829520541),(1473,139100905996340),(1474,245448422574926069058695310666755232196014489836134421),(1476,2150098845719631791801134525636612),(1477,101166613708852),(1478,10330613552982870114321),(1479,136903425425432),(1481,14020088499304699371552),(1482,65288783462737805420044340),(1485,968361341596360756),(1489,968358592548855860),(1496,15089999660526313381934),(1497,120410818732189),(1498,1261083214357930004),(1499,1139538264443338916),(1500,1044961022799355956),(1501,18135842811238431282331656),(1508,71333560125763489279221905),(1509,14363033684),(1514,29319845686869884097691656),(1515,66498779337646440899985460),(1516,9335097462319832858797),(1521,154487558414356),(1522,176480005619772),(1523,2629913),(1524,1261089811427696662),(1527,8560320698775009263749),(1529,10330505466592283009046),(1531,10330415389651463372805),(1537,89464237222577360865640473),(1538,137454121820307),(1539,117108659953811),(1540,235299515310100),(1543,68725181423645),(1544,118761685950614),(1545,120411020517576),(1547,136904768675993),(1549,11806353092076122742801),(1554,972895731307806868),(1556,136901144338585),(1558,1121523864994226360),(1559,113260906135695),(1560,89464347903039054343880729),(1561,564564738362135384879714967593),(1562,16711983288),(1563,136904298913976),(1564,1062975419295621284),(1567,37782068115730203068801032),(1569,963857191877664901),(1573,125904350126132),(1574,3925366737142386083887481578132847604015636511),(1575,1531279404348022804),(1576,1117010915222388856),(1577,2048193),(1578,89464348038143194538647559),(1580,15385147562956887072809),(1581,6789203507691837923351),(1582,139103322169557),(1584,109413756452999),(1586,136904298799288),(1587,564561109960881122918252380185),(1590,102762421323924269040902169),(1591,869299194304897169),(1592,1013431426018943109),(1595,968368488556241041),(1596,123709555335328),(1599,1121524414547656776),(1601,3481957),(1604,123709488275606),(1605,109959283810345),(1608,9335183005970116821044),(1609,15973769406),(1610,1031448023216292015),(1612,1130533264211607716),(1613,774706557619454097),(1614,10367633174907889033257),(1616,1135012671898640540),(1617,8449568153646620778548),(1620,864726316317130776),(1624,8264825944947502260245),(1625,702645110458195989),(1626,5608481308422950846488),(1632,1878069768050090020),(1635,4464580475937247068192),(1636,1556652),(1637,1134992874849968189),(1639,93096623194273017586163732),(1640,9150616468997178064948),(1641,37480722203628425615786028),(1642,702645111599308821),(1643,972895730502197383),(1645,564538440425052069116923682841),(1646,1139540462392541341),(1649,1062977070509400240),(1651,12544240884268099248148),(1652,8194885793540530675556662273974297),(1653,10367633169960086642720),(1654,1265562078530797588),(1655,123708816744605),(1657,3394583733124747919368),(1658,136903627808952),(1659,2150190453584585897409895756611588),(1660,2072766),(1661,114859759342597481028755488),(1663,123709488177312),(1664,1044947826982125741),(1666,2213847997219260776468),(1667,990910679573217413),(1671,25994340227052891329839108),(1673,1531292599292960835),(1675,3578961113414436593686),(1676,968380035106226335),(1678,16711753881),(1679,1556655),(1685,8449626711987856973876),(1686,1695934),(1687,10330559504839942021139),(1688,1387155418836803613),(1691,1139540462862344349),(1692,1139548158973976733),(1693,123709487784083),(1695,991299),(1698,16979976351),(1699,108313439338637),(1701,1607818055877165076),(1703,99135643833552435346219033),(1705,65289669037080275546341511),(1706,972895731106570441),(1707,8117540287062052216884),(1709,16711876801),(1710,62871559003799854209179781),(1712,16711876660),(1713,237502900961340),(1714,12986944727638753157151),(1715,1135030266232430748),(1716,13134545706772720951337),(1717,1013430876397641885),(1718,16711983320),(1722,1013428677374107793),(1723,118761685926023),(1725,136904768757975),(1726,968379483134885918),(1729,208924121587772),(1730,16912449657),(1731,1013428677710028960),(1733,1139528917520195737),(1737,5756068781163868618805),(1738,9150553421901131186296),(1739,990910679572783251),(1741,123709823361169),(1745,2072735),(1750,2072769),(1751,591788537418144567137638875270),(1752,990910129817329812),(1753,7563957791726800871560),(1755,32038895664264827462058000),(1756,137454256013490),(1757,262470492148165809933201719312),(1758,1117020815994978345),(1759,11806353092076257116189),(1761,118211594469535),(1762,972895731106562248),(1763,120411020517526),(1765,118211795820694),(1767,2031683),(1768,118211795820567),(1770,5571186955377132642324),(1775,1711436584052072507),(1776,900805695502098460),(1777,16980418780),(1779,14430150809),(1781,12953116724),(1784,16711852185),(1785,136902688047257),(1786,7896071240446439505981),(1787,97867676246166),(1788,125907840344228),(1790,96718677692073663508422681),(1791,65289853509024612403519621),(1792,1387177408263987241),(1793,9297843628468399939605),(1794,101165137297460),(1795,3837377668280903606292),(1796,136904567349401),(1797,1135044009858662472),(1798,16643981399),(1800,1878069770600489028),(1802,8449478081654073696308),(1803,13134568225872583925796),(1805,5030582340612753309935096401281144),(1808,1878069770264682541),(1809,529902414494705247877689942041),(1812,2031703),(1816,896317492863058052),(1817,118211594469399),(1819,7121298999746992775313),(1820,8052809881137044388154088483897365),(1821,16711852233),(1823,136904768757961),(1824,16711868569),(1825,983009018693486852242999001106),(1828,120410953269398),(1830,229256563695693),(1831,10773348927599706152964),(1835,16912449623),(1836,16913186940),(1839,1711436584052072493),(1840,1022438075987951764),(1841,10330568530181138620424),(1842,16980385949),(1844,977398225181523992),(1845,1121515609998917656),(1847,12544348975607361216585),(1848,25692072022796618007052313),(1852,563000534513197081),(1853,9335047910074916995096),(1854,99135754568063921825587268),(1855,14497276051),(1856,1139538264443191472),(1858,11363464594522804396052),(1860,954848886466486293),(1863,968389931314954393),(1864,7969961827025531617414),(1867,16779165868),(1868,106390084249006641368277023),(1869,990909029500002437),(1875,11363649245956354154516),(1878,2072669),(1880,15089914069593136472110),(1881,70125630574459423940616337),(1883,3568289390562598732611920067987327424508715033),(1884,11806353092076257017881),(1887,113263121064103),(1888,136349643104280),(1890,1878047777884643353),(1892,250091696365773224897927086088),(1895,1000352269719158943043914375200),(1896,15089828501747556081668),(1897,1711436585125765173),(1900,15385147562959034818633),(1901,11806353092076256960529),(1902,968389378673025159),(1903,1589817402068475933),(1904,1589824000480419869),(1905,14647097636781151133702),(1909,93091014645392451370721300),(1910,106115624312989),(1911,88556251396616849887117316),(1912,9150598476589773553692),(1913,123709756252305),(1919,869295895099048086),(1920,139103522553886),(1921,119688268305299409180672066),(1922,1387177408666705956),(1923,14610298723676822274079),(1924,118211795869897),(1932,172),(1933,15089819494548301324294),(1936,14905446628856040955950),(1941,725163654659670032),(1944,137453316399238),(1945,3726625148993387438105),(1947,16711868617),(1950,1265558228562255897),(1951,10330469431197724491796),(1953,123708011643037),(1955,9150287705672744869909),(1957,12819341489),(1961,215427258907669953401432776724),(1963,10201260056),(1965,13422485576),(1966,1265558228897800221),(1968,37782658519637950900740149),(1969,8449599695888791535749),(1970,15033172055),(1972,9335169517714511872120),(1973,10330505479785952739345),(1975,2072796),(1976,869298094524989612),(1978,1387177408263856153),(1980,136904834859108),(1982,16711876761),(1983,10330613552982870097937),(1984,16711950537),(1986,1010196854899879905402200621122),(1989,16980287645),(1991,138001461330070),(1992,136904567431369),(1995,9150287688079015387221),(1996,9150490368207477612664),(2002,12953559197),(2005,2398315440155648008200),(2006,13892944031),(2010,6653125571957956327228293180325929),(2012,1337624618693206057),(2015,702617622667501589),(2018,1026904286045216792),(2019,8412417925680926089244),(2020,109959283810405),(2021,125357748330601),(2024,1265567024185417748),(2025,30528070408617470642561044),(2026,106389051217816168939388937),(2027,136903963369685),(2030,4464440851152645595156),(2032,1000352269719158944143426002976),(2035,15975119076206586167301),(2037,1026935627428962436),(2039,89464347903048400192700433),(2040,1031444175731146949),(2043,12885893184),(2045,2213847997219260760072),(2046,900799097157197905),(2048,9150485859658302169097),(2050,84628017435291377369079833),(2053,30527775260712291088408584),(2054,2150158270771006118245676664365097),(2055,1002763471934451529142858489922),(2056,702645111599407137),(2060,10330415394599735599109),(2062,900825486711398464),(2063,900803496478842904),(2067,99135754459968181027012613),(2070,139104864895040),(2073,136903425990740),(2075,11806208974137992618001),(2076,1013428127618572441),(2077,37783396443433098956505117),(2078,99135754595081671299113028),(2079,16980418748),(2080,1531274456545533971),(2083,968383883799347334),(2084,114912388505734),(2088,118209446723743),(2089,66498779337617298539855896),(2090,206716306792489),(2100,11806208974137992667153),(2101,12987070831176427577376),(2102,136904567431381),(2105,309514328670786163637647212552),(2106,16711983297),(2111,10330505465492771381255),(2112,7647000798266015276209788732833817),(2113,995412629462950021),(2116,871611341004838065631303827472),(2119,14647012049144898576388),(2120,1139528367697231896),(2128,9150598491986426708088),(2129,139103321694353),(2130,1794241),(2131,3800484180133484503060),(2133,8117504253867792375965),(2135,136904567431383),(2138,1139534415279685789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755771 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7c3ae86310da9 0x366c24b8fb489df 0x243c47f8d2b099a 0xb8422e89171232) (w 0x1a1453885e71b9e 0x270c1fe84690c36 0x3c1c36a84ef0eb6 0x14ac39e84390876)) (q (w 0x293c46387d30b1e 0x1cfc4628853117a 0x11dc21a875e88bb 0x22f452788c71076) (w 0x366c1248922886b 0x186c53885cf165a 0x1fac45886ef0eb6 0x9bc00e83870506))) (q (q (w 0x110c18f82b50572 0xf9c1fb83fd07da 0x1ffc527845d086a 0x3c39f88c7117a) (w 0x33242518739068a 0x163c295872d0e52 0x34b43b987530866 0x243a00ec103086e)) (q (w 0x373c170891903c6 0x1d643428a710bce 0x2462141c73d0c36 0x2204170873708f2) (w 0x1ce41a28f070506 0x226c54188c70fa6 0x1cfc21a8469117a 0x332c677895a8507)))) (q (q (q (w 0x1cfc21a82830e6e 0x10cc00e858f0eae 0x3c3b9872b0ea6 0x128c21b81031a5a) (w 0x22f452784ee803b 0xa0e21d84390e7e 0x11a415582e11225 0xa0c155c3e707ee)) (q (w 0x1ce44e884371e0e 0x1cfc46387ff0fa6 0x37d421a4283801e 0x255431a8cef0b1e) (w 0x10dc39f8283056b 0xa0e23281030e72 0xaae4e884370555 0x2d2402182a306e9))) (q (q (w 0x1fc41558477005e 0xad44e883451e0e 0x20ec3e987ff0f2e 0x3c21b873f118e) (w 0x128c00e828308ca 0x760818739068a 0xd64021c4e70e29 0x1cf44e380b31686)) (q (w 0x137447f4283801e 0x20a421f82e11212 0x22b42f38dcf0426 0x1bbc342868b1152) (w 0x1d7c3ae861b0c66 0xa8e2c7852b0e7a 0x2cc4de81131369 0xae423c8b4100f2))))) (q (q (q (q (w 0xa8c1e982e3063e 0x10cc3958729068a 0xa0c69687730ea6 0x64421b8cf91992) (w 0x1ffc3e9801d0e72 0x1cfc45e8a4f118e 0x1312151c00f0206 0x30cc49585510136)) (q (w 0x36f439383590606 0x18cc3428a710bce 0xaae37e858f0c36 0x83439b8367137d) (w 0xf9c1e982e3063e 0xa8c34982ab0ebe 0x231c45e87ff149e 0xd14007873d0e7e))) (q (q (w 0x34b43b987530866 0x10dc67c8cc90506 0x40c00e87390322 0x1ca43a98242803b) (w 0x3c3b981d71916 0xbbc78c41039a5a 0x7621b8103003a 0x3ae4118822509c9)) (q (w 0x836007869d08ea 0x834121c3f7005d 0x20ec23a846f041b 0x1ce400e873f118e) (w 0x5ba155cff70547 0x303c39f873712e6 0x1434155869d1686 0x1cdc0b742a38546)))) (q (q (q (w 0x12c413e8cf68557 0x41047808b3d1692 0x40fc37d876d0c36 0x1e5c3ff8739068a) (w 0xf9c45e889b1506 0x20ec23783e91216 0x74007873f118e 0x89456e80bb0396)) (q (w 0x11d475c8edb0462 0x3c39f88c71076 0xad6151869d003a 0x271a15cc44f1fed) (w 0xad415c42e3889e 0x90c23742b58546 0x1cfc463883b08ea 0x7415a82b90487))) (q (q (w 0x118410642a38546 0x11d4112895508de 0x231c41d8a0f0322 0x1ce400e82a30e7e) (w 0x11bc1f9802e841b 0x1cfc463883b08ea 0x1432151c20d003a 0x189c71042b58572)) (q (w 0xaec39f88bd056a 0x83610682a30d3a 0x87447e825b0659 0xf9c10380bb03f6) (w 0xbd2151c47508de 0xa8a17ac14d01e6 0x83400e850d0562 0xbc66342a3801e)))))) (q (q (q (q (q (w 0x331a151c01d0546 0x1d3407d89131026 0x1ce400e82a31cb2 0x3322121c01d0486) (w 0x1e82141ccf90506 0x378c538871d1866 0xa8e6d683e5040e 0x3c15182e30505)) (q (w 0xd6402180b28507 0x3324007873d1fee 0xa8e1218ff68087 0x90c0c880431686) (w 0xa8a106c20d0e72 0x2592106c20d089e 0x2d6a121c9f707ee 0x12a4112903f07ce))) (q (q (w 0x7412184fd146e 0x83435d8a1f03ae 0x11fc43b42a3801e 0xdcc26a867b0aae) (w 0x225472f86770b5a 0x2a0c5278e4d0f9a 0x20cc41a88390c4e 0x33e40178eb9146e)) (q (w 0x1b0400e82a3036e 0x287c2e483450d8a 0x3c10686bb13ba 0x90e12182d0836f) (w 0xc8c0ff84ed146d 0x11d44198ac50486 0x322c50f895b044a 0x1aec358801d03ae)))) (q (q (q (w 0x118456e800f041a 0x23da00ec47d036e 0x9ac1f38c6f156a 0x303c49d816f022a) (w 0x26fc2278b43096e 0x6de00786bb143e 0x272a00ec20d003a 0x257417982610116)) (q (w 0x2cc23088491cfe 0x322c2bf85e319fe 0x1b1435d8b2903ae 0x741068103001e) (w 0x2ce69d895c803b 0x40e21c84871011 0x139408a807910ad 0x1ce41a28197090e))) (q (q (w 0x34c44b688c5112a 0x231c3cb88bd1506 0x13920ffc00f0e7e 0x3aca106c225046e) (w 0x93a121c15b0dba 0x189c2828e111bbe 0x9341e0424f949e 0x93c34e42a382b6)) (q (w 0x22f419d83350d26 0x121c0cb424f8e7e 0x25b44628895044a 0x65e39f88bd1506) (w 0x1184491818b0175 0x165c121811c8177 0x23f44fe82e10d92 0xfa481f88051286))))) (q (q (q (q (w 0x8940cb857707ce 0x143469884370176 0xd144b6824f0d3a 0xcec19a83410e72) (w 0x231c3cb87d3003a 0x3c39f88bd1506 0x357406182f2823b 0x2e6c11e8c7706ae)) (q (w 0xb5c10040c38b2e 0x225446387e50cca 0x14c42854201918a 0x109418986c9015a) (w 0x72c14983e711fa 0x118456e85770dee 0x1a742868437005e 0xd0439c83450666))) (q (q (w 0x2a0c46387d3003a 0x1cfc4628895117a 0x22220e5c11d001e 0x2e4c33d90890ade) (w 0x217c45483b308d6 0x377c40487831016 0x293c5418d130c4e 0x59c0618310849f)) (q (w 0x8b63f1822c8563 0x245400a82b112ae 0xccc39e86cd002b 0x1f4c41d84650e72) (w 0x93c47989d5118e 0x1cfc45e88c5112a 0xd0434983350676 0xac6017801d001e)))) (q (q (q (w 0xa4c49b83e71791 0x2b7481d85770dee 0x23cc01782b1086e 0x225408e81cb049e) (w 0xcec39f88bd118a 0xccc0078341066a 0x1a4c39c8345003a 0x72e1f7875e823b)) (q (w 0x5bc67b8065056d 0x45408c83711dc6 0x36dc45484db0766 0x1ffc60788050f06) (w 0x2a0c820896d118e 0x293c0e5801d0ab6 0x189c007873f117a 0x5be313875e80cb))) (q (q (w 0x23dc49d8e37137d 0xcdc0b783e70e6e 0xd1400e833300ca 0x22f45278c0f0e72) (w 0x19615c800f0e7e 0x47415a86930576 0x1474518411d8d3a 0x1874288867a82df)) (q (w 0x11040d58201100e 0x1f644628895117a 0x139462a84928357 0x7fc00187870356) (w 0x25b469887ff041a 0x119c13b8a8304fa 0x3ac44238f2107d2 0x22f44638797121a))))))) (q (q (q (q (q (q (w 0x7400783350e7e 0x6aa0ffc739068a 0x11ac05d81970006 0x3ac4790884703fe) (w 0x5bc486846707d2 0x1ce41a28d3112da 0x231c3cb801d066a 0x3c39f88bd1506)) (q (w 0x53444b84848007 0x1a74001800507c6 0x4743488739001e 0x217c01790888007) (w 0x27dc36f8ed90406 0xd14313824f1bbe 0xcec19a83410e72 0x231444a88bd149e))) (q (q (w 0x316450e40bb8e7e 0x1cf41bf8014832f 0xcec19a84650666 0x1cfc46387d31076) (w 0x3c1a088f313aa 0xab200ac02f003a 0xeb412680c100f6 0x8b448a815b0256)) (q (w 0x117c81d8957126e 0xbc00a843708c2 0x2ec4ea88f3032e 0x22f441d87d30006) (w 0xcd419d873f118e 0xd1400e800f0682 0xaaa001c11d0e72 0x19439f82770752)))) (q (q (q (w 0x32a200ac00f181e 0x1415c839b1686 0x1a7439c800f002a 0x11f408e8003056a) (w 0xc6c121893a8007 0x1b543ad4015981e 0x1965278e4d1bbe 0x335411680c312b5)) (q (w 0xcc41eb8a8f1232 0x223c33d86770aae 0x28cc19988330f96 0x23dc19d833513ba) (w 0x189c00e800f0682 0x189c032407b805e 0x11f400a807a80cb 0x165c7408a3700ca))) (q (q (w 0xd0419a833b11ee 0x75c64581b7143e 0x1ac435d86c50d82 0x74199800f0006) (w 0x21438684128007 0x378c6c24015a07e 0x12cc31d843c80cb 0xda4032861b07ca)) (q (w 0x7400783330e7a 0xc25680031e32 0x3c0421b88e080cb 0x194518816f19f2) (w 0x3f74080829080cb 0x1c9c36489fd021e 0x23f41f186f70b32 0x1e9c01783651462))))) (q (q (q (q (w 0xd0423280030666 0x19203dc01d001e 0x1cfc46388bd1076 0x3962032cf1900f6) (w 0x1ce40328a111336 0x276c4fe40658006 0xfd410389430afe 0x231c3cb890d07ce)) (q (w 0x2e203dc8bd1136 0x1a4c27381e31b7a 0x29c430d8580810b 0x166404289fd0afe) (w 0x1e9c51b88fd07c6 0x22f4541889b00f6 0x3c1a083330e7a 0x1cfc0018065003a))) (q (q (w 0x201452687a680cb 0x231c3e9879705c2 0x42444aa88130e7e 0x39643a680fb1b46) (w 0xcd419d806513a2 0x1ce41a2800f003a 0x1ce4141819080cb 0xf946f1407b8006)) (q (w 0x1aec3608a371452 0xc007807b00ca 0x13c638832480cb 0x9546cd8241015a) (w 0x24c403dc25b0b32 0x3c39e88ed06d2 0xc032801d0666 0x23dc03d893a810b)))) (q (q (q (w 0xccc39e83690e6e 0x22f4527801d0682 0x303c00780030e7e 0x1bdc2fe407b80ca) (w 0x1ec2bf89390173 0x741998c0f1e32 0x236a03dc00300ca 0xc4c08080ad1fba)) (q (w 0x236a05dc4230522 0x13ba061c8dd067e 0x23fc31983f107fa 0x21419f890e821f) (w 0x74007834100ca 0x43c40b893a810b 0x21405d87371996 0x1d5c27f86f70bfa))) (q (q (w 0xc2478c833b066a 0x22f45278365005e 0x19400783410e7e 0x1ec00e83330006) (w 0x24e412089588177 0x276448b833f045a 0x1ec184802f0176 0x22f441d87d3149e)) (q (w 0x194199873f118e 0x3c00e833b066a 0x1ee0018739068a 0x18cc46d8d9b11fd) (w 0x12343cf80490c36 0x1f4c00e83410cd2 0x22f436f8a83118e 0x1cfc462885300ca)))))) (q (q (q (q (q (w 0x1022024c00f0006 0xbcc6ba80a90116 0x212449680c31cfe 0x2142bf85950bc6) (w 0xc2401782e50092 0x22f45278c591e32 0x1943ab83330e7e 0xd1400e800f0682)) (q (w 0x12603d80030e72 0x27d451480b91e31 0x12435d86c50d82 0xc00e8333001e) (w 0x7612a868c801f 0x10a007c00f08f9 0x1ce40c882bb0572 0xe4a48003001e))) (q (q (w 0x10ca007c4390a5d 0x954779822f06d2 0x812021c35b0afe 0x1f4c5f988f920d6) (w 0x225410f8363118e 0x231c03c8fe7118a 0x154c3e34049843e 0x3c641ac871480cb)) (q (w 0x34b4219858f0816 0x3a203dd0a5089e 0x21622784531d1e 0x13242758b690381) (w 0x1d603a83428173 0x3dbc05dc63d0865 0x4f2061c867029a 0x1f404481e5035e)))) (q (q (q (w 0xd7c6d98651015e 0x1f04317834880fb 0x43e462889507fa 0x16e75f805b0bb1) (w 0x6e407b80b9204d 0x16742d4817910ae 0x214c46387d30006 0x379c5a040f7918a)) (q (w 0x8c4087411d8006 0x2ab456b81ac821f 0x3c242ee82bf0c02 0x84400881ba8357) (w 0x6de4be84e309c2 0x2f5c07885a70051 0x1a4455687c90356 0xdc1f08d770ba2))) (q (q (w 0x30c014c59d0bba 0x37842068bc88373 0x2c342cd901f15fa 0x1c7c35384b90e16) (w 0x3f2c37b82890c92 0x1a6c06184170d62 0xf54172835d0006 0x2bf47e3893a8377)) (q (w 0xdc2e88fc50356 0x30c20b859d0bba 0x4dc7b141d78006 0xc0618d8483cb) (w 0xc64007822083ff 0x20ec17b84a70aee 0xfdc45e8a4f118e 0x1cfc462889520d6))))) (q (q (q (q (w 0x34fc38485c9068a 0x7fc0018de7010e 0xec420e84808403 0x8161ae83d5089e) (w 0x2bf439b89bf1276 0x7fc10082079682 0x80634e80031bce 0x246449d837d00c1)) (q (w 0xa0434b873713ea 0x3c144508ed3004a 0x1e5c52782f70886 0x231c45e83191076) (w 0x1cfc08784a70aee 0x81c10981ed07ee 0x373c2e483451bce 0x370c4be820f0e7a))) (q (q (w 0x59c23080030b3a 0x186100869d03fe 0x1f4c2e38be911fd 0x285c463861b0c5e) (w 0x15b40018de70e7e 0x165c10a8d850d3a 0x6ac25a80910a1e 0x174473f8141027a)) (q (w 0x17746e588031aee 0x30c2ce80610496 0x3afc1d340618006 0x3a5c3ef870b06d6) (w 0x3e3c1538b608403 0x1c2c75f42018402 0x1a9c3988c93074e 0x176410086f70512)))) (q (q (q (w 0x2fbc1139082840f 0x40409e828f1ec6 0x5040b481611a0a 0xa0209ec59d040e) (w 0xbbc4198025149e 0x2b746fe8b5916b6 0x8dc6f0813d086e 0x407c80e8afd07ee)) (q (w 0x75c7e48fcb0376 0x379c06184170d36 0x9603086b10006 0x167470287c90bb1) (w 0xbcc09d86d080c3 0xeac411806102c2 0x96001802506ca 0x29a4054808901c1))) (q (q (w 0x379c1a5864904c2 0x116456e8461089e 0x25f425e83dd1912 0x191c4758d772092) (w 0x109c2ce8dc514aa 0xd407040618bb6 0x14fc2b182c70986 0xd2c4e98c2504c2)) (q (w 0x8243aa87c91bce 0x1dbc3238061077a 0x412428d870b14aa 0x37142dd84bd12fa) (w 0x176c6bb88eb07ba 0x167401284271912 0x11c42140258006 0x4142b78b0510b6)))))))) (q (q (q (q (q (q (q (w 0x420405c906b05fe 0x8dc5f98fdd2032 0xc2ce85a907ee 0x1e5c3ff87d30d8a) (w 0x225445e8a4f118e 0xd60129055118a 0x1cb402f818d0559 0x11e6e187b914fe)) (q (w 0xd4024894b1afa 0x17241a2859d1682 0x1cf415781ff0452 0xc6f3802520aa) (w 0x4f602a8dc2806b 0x6da01ac0350e11 0xf541738dc3014a 0x1c2c4b58c530ea6))) (q (q (w 0x8820c6c44f0eea 0x1cfc1148b410092 0xd40c687091916 0x379c012859d03fe) (w 0xd62e483450006 0x6ac6c2844b15e5 0x379c01a85dd0ba2 0xd600180c30b3a)) (q (w 0x1a72023c167008d 0x393c62a4035806a 0x211c3bc87eb038e 0x2c1401384ab107e) (w 0x1ffc0bc80b901d6 0x420446385750fa6 0x41543498a371fba 0x271c0028079005e)))) (q (q (q (w 0x1b1406183e313d2 0xc2ce85a90b92 0x1e9c4fe4027804a 0x3612013c035004e) (w 0xf6c2e48005069a 0x6e401a8027004a 0x1572013c0350006 0x187c4168877092e)) (q (w 0x172450b86790c36 0x225483588530006 0x112024c73f118a 0x3b720d5c23d06de) (w 0x19640d582f302ca 0x15b42bc88db047a 0x211a0b2cb9b0b3a 0x4175811b0f7e))) (q (q (w 0x2fcc07b80eb0172 0x60878fdd2102 0x129c23a843b1761 0x23e428c88070406) (w 0x20ec36283630fc6 0x231444a906b118e 0x59402440b9a0aa 0x43c47f80b91202)) (q (w 0xd144849055005e 0x242c01286c50b92 0xd43ab80291bce 0xd45a180270006) (w 0x16a401780008093 0x1e436280030b3a 0x1f4c2e480050d26 0x41544628853118e))))) (q (q (q (q (w 0x941148ff7004a 0x1d5c01480491686 0x1c2401a8003004e 0xc01387570052) (w 0x5da000c69d006a 0x415446387d31062 0x4745828079092e 0x5042ed80250b3a)) (q (w 0xc47584c91912 0x421387090002 0x9346d940018006 0x289c6c58936804b) (w 0x252a013c3f707ea 0xa60ae892b0432 0x39201ac44d0e69 0x12611e8db30c72))) (q (q (w 0x10ca072c42118dd 0xd7c6d980490b0e 0x236c79988f481ef 0x32c1ab867e8237) (w 0x32e11e81670b0e 0x20e43e6889509d1 0xbc4081411d906a 0x10ec11b8115023a)) (q (w 0x1f4c44c87cb158a 0x2b422b80ce8207 0x1e5c17840a7814e 0x8f407b40cf9076) (w 0x3dac0bd88fb00c6 0x5766c98c10823b 0x59648f812d20a5 0x282c2ce89410b92)))) (q (q (q (w 0x6ae5468dfc82ef 0x423a0dbce39039d 0x216c0db814312be 0x20e43e6889511f2) (w 0x8dc1fb8dfd106a 0x8042a9816a836f 0x26ca0b5c1c1123a 0x1dcc3a9827b00ca)) (q (w 0x3d8c25d8a2f0d6a 0x28d44f28a39026e 0x3e3c3b9406593f6 0x31440e0816b00be) (w 0x10dc21d843900ca 0x28e43348961036e 0x282c30f862b13ca 0x5dc4fd816d1282))) (q (q (w 0x3ab452086270c5e 0x154c48e405f8c36 0x4146878877007e 0x47454e8bf7147e) (w 0x215442887d31126 0x15e418e849709e6 0x74c11e88fb2002 0x370c264897d041e)) (q (w 0x7b45d9846102ce 0x279451c86690b92 0x27ec11b816d0b3a 0x250430f862b00be) (w 0x189c31781771416 0x17e30d8ead1482 0x180470d8b071365 0x16742ee810b1aaa)))))) (q (q (q (q (q (w 0x282c30d805f00cb 0x290431789410c4e 0x216a02fc3511d5a 0x5ec278866d099a) (w 0x42e3e5884d1a5e 0x1f4c0ed90191711 0x1f1c44c856f0cca 0x10e421d8237001e)) (q (w 0x9c456f411d836e 0x28e41fb811d0676 0x2c6a09bc23713ca 0x11c4b0416b84e2) (w 0x5b4157859d026e 0x3d8c517413788ca 0xfc83f80f51806 0x5ec08081051a1e))) (q (q (w 0x1fe43e6901917e6 0x5de03c89e50b92 0x17240b2813713f5 0x282c4a080650b3a) (w 0x9dc6a58d68826f 0x6e64c9817a82cb 0x1af403c816b0239 0x281c4e689ed12a6)) (q (w 0x3e3a0ddcfd7140a 0x1dcc823872b00b6 0x71e23081671a5a 0x18ac30f81370376) (w 0x186c02f86270c5e 0x18ac30f81371e6e 0x186c02f86270c5e 0x24ec09689188377)))) (q (q (q (w 0x245c0968938839f 0x4040e781651ada 0xfdc0cc87b7092e 0x4dc0dd8e6b0446) (w 0x189c317862b0c3e 0x4b602f861b0b92 0x186c0968f6f1481 0x6ee0c58a40826f)) (q (w 0x66e2f683bb0335 0x1ca45db82990d49 0x28da0e7c6f3156e 0x66a0ebc12d1d5a) (w 0x76e11d819b82b6 0x5ba0ffcf6f1419 0x125c08086c7214e 0x7fc0cc87b716be))) (q (q (w 0x4dc0eb861b037e 0x5720b7c05f025a 0x177c3db815d9a0e 0x2f6417641ff8b3a) (w 0x2adc21587290ea2 0x7fc50185470d8e 0x7fc50642019e6e 0xeec61642018402)) (q (w 0x390410042078d8e 0xacc27a420188ca 0x3cdc0ff89111266 0x82630d82010c36) (w 0x1edc24b81011c0d 0x1d1c58886b70332 0x80410485ed02da 0x4b402f861b02de))))) (q (q (q (q (w 0x73a0b7c1d7026e 0x40c67441cf8d8e 0x1f4441c8237090e 0x2b1452687d31132) (w 0x71c081c9630f96 0x3cdc705807902f6 0x248436382370e86 0x27a451e8e031462)) (q (w 0x18c3bd42019d5a 0x165c85384970a1e 0x27f470588fd0da6 0x248404e82370eca) (w 0x9dc35b8ead1c06 0x39042d482010d26 0x4b409b81d702de 0xb1450f405f80be))) (q (q (w 0x4de5388490825b 0x195c09b87010865 0x28040b7c5e5026f 0x17c30d8fd703af) (w 0x73c7998a1c8403 0x8365f390368413 0x1fd42b58e7f05e5 0x25ea10ac0cb0866)) (q (w 0x371c10a420d841a 0x143a10ac6d302ce 0x165c3e88087176a 0x23cc40e82150da6) (w 0x1d941bd849713e2 0x9dc35b816510fe 0x287c32283f709f2 0xe8210ac9151962)))) (q (q (q (w 0x21c7fd40118022 0x17a44f88079038e 0x32c432283f7042a 0x4f463b4215922a) (w 0x1d2a09ec23d0b46 0x1a241dc81c70bd2 0x22d414f86ae8433 0x155403181410ab2)) (q (w 0x5ec0ba8f6b0c0e 0x12743e588a70216 0x17a44f885910d6a 0xee461a874b143a) (w 0x1a2410c8957010e 0x19143188623042a 0x32c450f89d51442 0x17c1008ead122a))) (q (q (w 0x20cc70481968217 0x93447983f720d2 0x65e0ed89570336 0x42c0cb8689182d) (w 0x42e02f8ead0c8a 0x4de2f2861b026d 0x7fc0eb410b8216 0x1b1c3948bd8832f)) (q (w 0x3ccc37d8a1d0ece 0xd4479b89f10412 0x24dc48a86330c8a 0x2c2c753419b8c36) (w 0x65c09b819a83af 0x4de085805f0c36 0x287c0b282071439 0x4040f58497004e))))))) (q (q (q (q (q (q (w 0x5bc50081990f6e 0x1b1c5678a1c804f 0x17b479b874313e2 0x17b449b808f022e) (w 0x4dc013861b02de 0x9e02f861b0216 0x240c28181df07b9 0x42e52a8dc4811f)) (q (w 0x176c213859d0c36 0x17c0138a251416 0xf1485188fa826f 0x2f9c3ea4197923e) (w 0x3cf41e2419b88ea 0x62c20c8a4083b7 0x27ec47d83c50f96 0x4dc48f857f1b36))) (q (q (w 0x9c02f8a250c36 0x26cc2d18478826f 0x94434385830b1e 0x289409b81df8bce) (w 0x4de013861b00be 0x178c5058f5d0fa9 0x6f402f8a250bb6 0x4dc4a0891f021a)) (q (w 0x295421941eb804e 0x42a079caef01e6 0x18cc505859d084e 0x25040f580f31482) (w 0x9c02f8a25026e 0x184505410b8c36 0x25040798a410c66 0x9c02f8a25026e)))) (q (q (q (w 0x39c2079c10b0c36 0x2904085ccf9086e 0x3cc2ed8a0b0c66 0x250448f81bd07ea) (w 0x9c02f8a25026e 0x4de41385c081e7 0x16542c78c130865 0x179c0f5c68514aa)) (q (w 0x17c0138a2501e6 0x15e444340278c36 0x221a02fc91711ea 0x17c85383cb1ffa) (w 0x189c4e3405f89ce 0x1f2a079c9b71376 0x22da100c17b0b22 0x412406f42078792))) (q (q (w 0x189c50240df92fa 0x2b8c4884209946e 0x8662008e84842b 0x3ce30d8fd701e5) (w 0x1f5c34a821300bd 0x145c391870d081a 0x130c7f58549030e 0x2d7c71d86b1117e)) (q (w 0x125c6b683bf053a 0x341c00b888d0332 0x1edc08081ff1b2e 0x5e2ce85df0c36) (w 0x14c41da8fa50891 0x13342698b7c80bf 0x5e00b805e830f 0xd7461a8b811209))))) (q (q (q (q (w 0x14c402fc3c90d12 0x3ab4079801710c6 0x2c3c0364017804e 0x80450e406d8bbe) (w 0x2cb461a821313e2 0xed41298b53161e 0x17c48a8115143e 0x1b45008633126e)) (q (w 0x5c4dd8f6f0c8a 0x2a9a00bc0270c36 0x17e30d89c50842 0x1f4c2b08e3317e5) (w 0x385c6de88a30e4a 0x26cc10f870f146a 0x111c49282d512c2 0x1ba424a859d0942))) (q (q (w 0x27ec69c875106ee 0x28bc13b8a2f0c1a 0x2714512861b00be 0x1bb42ec405f804e) (w 0x1d3c25f8ff10b9a 0x1bcc2078ab7199e 0x1f2c562859d0c36 0xdc4fd807902f6)) (q (w 0x27ea036c027138a 0x5746d840f39fa6 0x28bc079815d8bba 0x2504115810d00da) (w 0x247c512861b00be 0x57202fc0170b3a 0xec41f5406d8b3a 0xec440640f3868e)))) (q (q (q (w 0x271430d83770842 0xec401a415d804e 0xf9c6ea83a4806b 0xec452580f3054e) (w 0x25040868a250456 0x14a448f805f02ba 0x5c4e2861b0942 0xec47b8405f804e)) (q (w 0x3ce294842106ba 0x292c072838911f5 0x14a45538a2f01e6 0x108448f81150c36) (w 0x17c50586291282 0x9c00b89c5144a 0x16602c8dc280bf 0x2502072c1b50359))) (q (q (w 0x17c520862f040a 0x5c01389c5144a 0x576628889c81e7 0x704396805d208d) (w 0x7942278c5118a6 0xa743eb419980ca 0x26cc05a86fd0976 0x314c3ba87530e16)) (q (w 0xf5420e8199089e 0x25040798027138a 0x29043138a0b0c5e 0x5c30d8a2500be) (w 0x17e24f8976802f 0x170409b8a2b1d21 0x282c2ed8a550b3a 0x290430d89410c66)))))) (q (q (q (q (q (w 0x9c4e280171b5a 0x3ce1d88f42816b 0x271400b84e7016a 0x18cc77840b5804e) (w 0x178c2ca8a0b0d1e 0x36b4520861b084e 0x282c2ed81ea826f 0x290430d89410c66)) (q (w 0x5c01389c51b5a 0x6ce0d98ae48333 0xa8419b908f0f75 0x13dc2668f030f8e) (w 0x214410c88a100be 0x1f543e587cf158a 0x26cc0d989610436 0x366c2b6858311f6))) (q (q (w 0x28e430d84dd1ad6 0x247c08a807913ca 0xf7450586310c46 0x36b4520819904ae) (w 0x4dc4fd80b50d7a 0x28d400b8027138a 0x5e30d801702de 0x414c68381590241)) (q (w 0x1724505859d1cd2 0x186c16d8f9702da 0x341c0a885d280bf 0x25043148a0b1cd2) (w 0x2a9c55b84210e56 0x27140b6861b0b92 0x125c8538a34816b 0x39a482985bf0202)))) (q (q (q (w 0x186c2e48a0b0b3a 0x2502090c01702da 0x28bc090862902a6 0x5c520805f016a) (w 0x17e5128027138a 0x282c4a08e690e0d 0x289402f86270c5e 0x271400b816d0b92)) (q (w 0xf74505405f804e 0x36b4520825d0c66 0x17c01389c5002e 0x25042f38444816b) (w 0x9c4e2805f016a 0x5e00b8e41002e 0x634125809105a5 0xa9c07a82ed050e))) (q (q (w 0xe94399836d06d6 0x59c01a844d1a32 0x26ca013c3b106ba 0xc34385832f0ec2) (w 0x314c1ea87750ea6 0x98c8238c510112 0x251c2278361012e 0xd74013819f0892)) (q (w 0x10ca01ac51f0762 0x2f5202fc6510c7e 0x27ec47d90010af2 0xfbc2008804812f) (w 0x36c0fc8674816b 0x180432884328243 0x1962ee80651e12 0x12d429184d90a0d))))) (q (q (q (q (w 0xd209bc2bf0122 0x3bc3ee4035840a 0x30c52040ef9a1e 0x5463e584830187) (w 0x279400b85c901dd 0x18b40be81e881df 0x2e246df41538cee 0x54c44c883b019e)) (q (w 0x1c407781430f16 0x54479f817b0082 0x8dc4f28a39002e 0x1064e2810d07ea) (w 0x29041fa82370215 0x25040208a0b16f2 0x289448f8035138a 0x142433d404193f6))) (q (q (w 0x293c41c88990cee 0x1c63e587d10fa6 0x10cc6ca80a70011 0x8f4024807d0112) (w 0x31da004c35f1766 0x7dc2b6896102c6 0x18c6fe86770cf6 0x5d40bd8833111e)) (q (w 0x1c41fb80970f1e 0x12600b89e5046e 0x19ec47d856d0011 0x1012004c01711b2) (w 0x37f423b81cb19f6 0x2264447883b149e 0x28e400b81ed0012 0x62c52083f7046e)))) (q (q (q (w 0x216c0fb8e428013 0x41ac0be8363036e 0x1f611b80710cee 0x10ec03a8b8902f1) (w 0x293c6fe847719f6 0x1f444c888f1076 0x444082800912c2 0xfdc03880490202)) (q (w 0x28e400b818b1482 0x28944e2823713ca 0x2de40dd400993f6 0x2403aca0b0093) (w 0xd40208a25138a 0x374479f4009923e 0x10608689c502a2 0x5c0208b731415))) (q (q (w 0x10608689c507ea 0x17540928aa301c9 0x4dc0748c5105e6 0x1044a0859d0bba) (w 0x1044a089c500ea 0xd4512891f0012 0x1e40a8817a8013 0x2894115800913f6)) (q (w 0x28ba01ac91f021a 0x314203ac0371fa2 0x18f40d685d31bfe 0x1cc47d859700da) (w 0x246e8807502e2 0x434512822b0b3a 0xd454a85dd123e 0x2c041bc406d9282))))))))) (q (q (q (q (q (q (q (q (w 0x9dc0368a410806 0x250401a8037145e 0xd6004891f002e 0x1134022805901e9) (w 0x167460380cb02ce 0x8d4022c8fb047e 0x1b6052803480b3 0x25c1ea841d1279)) (q (w 0x5c0368961043e 0x19401a8a25123e 0x2902036c035138a 0x1e40bd80711f16) (w 0x8dc4f2801713f6 0x289448f806d00ca 0x1762036c0350012 0x1944219820f0ad2))) (q (q (w 0x22441f3817703ce 0x167400b867b1666 0x59c60381ed13f6 0x1cc2bc804480e7) (w 0x8fc4fd8101089a 0x1644e284471482 0x7142614045938a 0x2a9c69b831d1a72)) (q (w 0x16649286530842 0x36c05e80b51199 0x2fcc0e5908f067a 0x223c3e987b5149e) (w 0x4442bc867b1132 0x31ba039c21f00f2 0x113c03988fb1dda 0x1144b080591482)))) (q (q (q (w 0x279451c801713f6 0x289403289c50202 0x1661e68432808b 0x3b3a023c59d008d) (w 0x20ec3c380738fc6 0x1f45f98899028e 0x3e2c520807107ee 0x5c4fd804712c2)) (q (w 0x19411b89e51472 0x4140228465055e 0x247c01a806d0222 0x1f5201ac009144a) (w 0x8ac08a804597c6 0x303c8168a40808f 0x102032c0351416 0x5c023806508ca))) (q (q (w 0xd45058a250012 0x24f447d4041923e 0xf9c54281151efe 0x27140c58a4104d6) (w 0x282c5128009002e 0x1044a0891f006a 0x282c02089410092 0x26512891f006a)) (q (w 0x74413a81a70f19 0xffc3ed8bbb039a 0x4340bd87cb158a 0x1dfc02584f6806b) (w 0x144c6db88050af2 0x3c1418b86831806 0x1f3c56287fb10a2 0x1b0c13b80790f96))))) (q (q (q (q (w 0x36c0fa86748083 0x1a0c3fe87b3112a 0x197c0c340478af2 0x3b427b86750936) (w 0x1fec42888950efa 0xcf4782881b103a 0x87c03c8579008e 0x51c3618277020a)) (q (w 0x2ac2023c111211e 0xe9a024c403021a 0x25f46e1873306a6 0x5c73c89408097) (w 0x247c4e28dad1482 0x1e5c533891e80cb 0x100c00b875f11ae 0x2714079806480db))) (q (q (w 0x1ec4e240758012 0x1b9203ac0750012 0x271403a806504ae 0x2dc450540658012) (w 0x1c9c1af88fa80eb 0x3da43e58583078a 0x3174505826d1d8a 0x247c03280090de6)) (q (w 0x2203dc6bf13f6 0x290403a806180c2 0xfd448f801700f6 0x31b203dc0651282) (w 0x22648f89fb159a 0x28bc04480611415 0x19400b894100f6 0x1934047826c80c3)))) (q (q (q (w 0x176c3238b2080f7 0xfdc00480170b3a 0x1d6520807500ca 0x194004801700f6) (w 0x65a03dc061123e 0x282c08a849d19da 0x2448f8017011e 0x1ec517807500ca)) (q (w 0x247c032801700c2 0x114505406193f6 0x1ee62e8008808b 0x290464481410091) (w 0x6f4086804500f6 0x19400480171282 0x247c4fd806100f2 0x1147328008808b))) (q (q (w 0x19400b804500ea 0x178c17a4045923e 0x2502024c009008a 0x1260248a4100da) (w 0x122030c35b01c1 0x2600480450afe 0xe72022c04b041d 0x17ac2308a5f0e56)) (q (w 0x3401389608093 0x91422680450012 0x379c505800d12c2 0x2714004815b13f6) (w 0x6043c2889c801b 0x22013c15b076e 0x24c2cd40659bce 0x192414482d30a82)))))) (q (q (q (q (q (w 0x1b61aa86bf1bc6 0x334c03ac56f2079 0x74434c81a70a7a 0x1f844288c83039a) (w 0x127435a887910ea 0x25840368a2f19ce 0x27943ab814d1b46 0x22741778a2513f6)) (q (w 0x1e62036c15b076e 0x28c0e6879d0c1e 0x15bc2bc80210fc2 0x2c0c5988d630aea) (w 0x1b45208189080e 0x28e41db889d05de 0x8c451a83f513ca 0x1944fd8a0b022e))) (q (q (w 0x2504006815b144a 0x26ca010c0170012 0x39c4be85411c92 0x484236406d81ba) (w 0x1ee1a0857900ee 0x1b60c9819500d9 0x1514355872f1649 0x1bcc0a68c130866)) (q (w 0x130461c40899bc6 0x249c724800b18c2 0xab2047c15b1366 0x1cc439783a300b6) (w 0x1b404785450d56 0xc1c03d88fb0112 0x10ac78c8301061a 0x1bcc6f1903f12c2)))) (q (q (q (w 0x8c4232814d1b46 0x28bc770800902b6 0x21c43d7883310fe 0x28944fd80170042) (w 0x282c08b800d07ea 0x2902010c94100ca 0x282c010805b981e 0xbd2010c94100ca)) (q (w 0x1b600480210bce 0x240ad8c890041 0x282c036805a8043 0x7ba010c9410042) (w 0x24010824b06ba 0x17ac4e28085138a 0x279a02dc0090042 0xac0af858b0fda))) (q (q (w 0x26412585eb19ae 0x30bc01389b28057 0x56c24484fb1b8e 0x139c12580990056) (w 0x119400480210bd6 0xc1c166402780b6 0x37e481f89f9012a 0xcd45a4402b895e)) (q (w 0x68c4548cf70f06 0x74417e86f1034a 0x320c3ca8e17039a 0x206c40e84a50ff6) (w 0x9dc35b8eeb02ca 0x1be43b8802b145e 0x28e44f287570e9a 0x45c29583f508ca))))) (q (q (q (q (w 0x7443d280228057 0x1e5483483f91012 0x302441984390876 0x290438b8b2f0c22) (w 0x19450581170056 0x258430589b30a56 0x56c02484fb1b8e 0x16c1fa8231004e)) (q (w 0x250451c8017146a 0x2401085eb09ce 0x1ccc1954023944a 0x2a6c0ad8ae9086e) (w 0xfdc109834104ee 0x33fc47d89c5145e 0x97c81c80b31482 0x242f582f504b6))) (q (q (w 0x109c50581170b2a 0x864a080210046 0x6bc2ec897d1549 0x21c2011c1550b4a) (w 0x236444c888f0fde 0x1af403b83410472 0x351438289b2804f 0x37a015c14d1672)) (q (w 0x3dc0538e49000e 0x2cca003c45b0696 0x1c47d85790472 0x2040158a4107ee) (w 0x8ec0aa845b0046 0x344fd8021002e 0x8942dc40078012 0x15944d9402387ee)))) (q (q (q (w 0x1540568db31c92 0x8c47d8093049a 0x56c1db889d06aa 0x5c00389610376) (w 0x2400689fb0042 0x23ec23082a2800f 0x28d40108017004e 0x242f08a0b13f6)) (q (w 0x1ca011c00d000e 0xfdc11288cd1066 0x72417f900e8057 0x1ac527884f0932) (w 0x1e1c447889109a6 0x42408c802b090e 0x8940dd83f70f02 0x1c35e802312c2))) (q (q (w 0x279400b85e11416 0x28d401080091472 0x282a011c00d13f6 0x4a202ac0091bce) (w 0x40447d815b049a 0x1540dd8781004e 0x27ec0068023000e 0x28d40108009002e)) (q (w 0x1c1c4e24007944a 0x2400385eb0042 0x842938008801b 0x8c02480088047) (w 0xccc0124027800e 0x20cc60d847711f6 0xfdc2578a2f133a 0x23ec5f29068804b))))))) (q (q (q (q (q (q (w 0x8400b8025012a 0x8941fb80090bd6 0x13ec6e389b2804b 0x2584012815b0093) (w 0x8c0c58a41004e 0x1c27385eb001a 0x1e0108009144a 0x77c85a864705d1)) (q (w 0x8400382510bce 0x56c530400d8012 0x1c00681df02fe 0x121a003c0210012) (w 0x2601589f7111e 0x16d2006c1670089 0x4545b24021966e 0x15b403180208047))) (q (q (w 0x1ba41af872705a6 0x320c07681e311ce 0xc9c43a826f10a2 0x26f45aa86b519ce) (w 0x26dc08a83b9186a 0x81c4da8909137e 0x26ea010c68916be 0x1a2401082071af6)) (q (w 0x24ea010c007002e 0x2812012d0110706 0x356a013ca291e66 0x94c659402b8bbe) (w 0x19541da83270236 0x28747998a00808b 0x16e10f8fd280ab 0x254a032c02b000d)))) (q (q (q (w 0x5ea02dca0300b6 0x21c44ac87cb043e 0x1ae03c805b1e66 0x87c477804717e5) (w 0x280c4a9804104a6 0x4447448105139a 0x71c1da806b022a 0x172483a809d068a)) (q (w 0x112020cdad077e 0x244483a891704ee 0x5c03280411232 0x10600383bf0042) (w 0x17144b5847b186d 0xac02a40458bca 0x10483a8045122a 0xae0108007077e))) (q (q (w 0x252c08a821f19e5 0x177c47481c7136e 0x242403c85c91ada 0x14e46194041936a) (w 0x5c010802b0082 0xd6c64d4021800e 0x2de44fe402b827a 0x402c49d404193da)) (q (w 0x28da022ca29025a 0x30d2023ca0516f2 0x50c03e40658772 0xfdc3c78175111e) (w 0xd2035c23700e2 0x125c40780750aea 0x20e444c86ad00f6 0x1f4c13787b110a2))))) (q (q (q (q (w 0x5ec5dd87cf0fa2 0x254c49980790d7a 0x8dc4f68a05139a 0x19c40e8d30806b) (w 0x1f2c0bd80791262 0xf9c17c803510e2 0x8dc2a386f30316 0x71c36386930a72)) (q (w 0xd62e48351068a 0x20ec3f787e30405 0x1f40a388990f0e 0x1c4088810517e6) (w 0x2734506895300d6 0x40a035c079046e 0x4545bc817b13d2 0x11c03c86bd00d6))) (q (q (w 0x71c1a280350082 0xd4429c82370b92 0x16e02d89ec806b 0x8c03c8b7b13e5) (w 0x62c17c805b18ce 0xd41a88539038e 0x16e00b80070042 0x336c0e38a0700d5)) (q (w 0x104023809d0d7a 0x17241a8803500b6 0x5c00380210a72 0x71c0438cf2806b) (w 0x27c4658806500f2 0x10629c90af1402 0x3f2023c05513e1 0x4c14e864b0a9a)))) (q (q (q (w 0x1c4c38587190016 0x175c3958a5315b2 0xbd478c83970ba6 0x5bc6bd896b0e8e) (w 0xd4402385e50922 0x5c29c80350082 0x4e003802108ca 0xbe447f8acd19cd)) (q (w 0x24440a68f6f1cf6 0xd47b08920806b 0x24444878065122e 0xc46d740358a72) (w 0x1c4435684c10016 0x3c641808307061a 0x20cc3d7807b11b6 0x23fc13288711dbe))) (q (q (w 0x62c1f3825905f2 0x19a448885470de6 0x2404363890f0a72 0x119401a81c71646) (w 0x2c00489208017 0x242c0e389011646 0x14e4488890f1236 0x2b4c4ed4009806a)) (q (w 0x243c01a8009122e 0x236a004c5391222 0x227c3d488ff04aa 0x10dc109827707ee) (w 0x245c35886891242 0x35ec17a8a6b0b8a 0x2448a85e5215e 0x4c48785391222)))))) (q (q (q (q (q (w 0x3cdc00380170042 0x1e0038e41000e 0x261cc80c9041d 0x5ea005c0070581) (w 0x8dc086862f00e2 0x1f2c5628f748027 0x11846778634802f 0x5e00b817a8043)) (q (w 0x26cc06c87530729 0x3404292830b011a 0x92c1aa864919c6 0x28b2018cf190b2a) (w 0x8dc0dc40358c8e 0x40dc5f38b8c8083 0xb0c5468c1a808f 0x1d7419a86d480ab))) (q (q (w 0x1f8c23b890d1c02 0x223c41d8797149e 0x107a02dc3f71132 0x293c457890d1c02) (w 0x1a844198807158a 0x2944315805b189a 0x16e1fb866303ba 0x17dc74d82bd1bfd)) (q (w 0x3ee4341406b8b2e 0x1ce1ad836880db 0x5a03acdf12065 0x5e115810d00f2) (w 0x244a037c27500dd 0xb7450d40778142 0x20615289be80f7 0x2a042ce23141d)))) (q (q (q (w 0x1c0c8408786a2 0x10603c80408113 0x10cc7f88e6116ad 0x23619c84611a5a) (w 0x2fcc6878fb918a9 0x2345088277193a 0x18ac30f811d12aa 0x8dc1fb806f0c36)) (q (w 0x285402081050202 0x1af403c816b13a2 0x284c4ff8e3b13de 0x2c03d80870112) (w 0x1bf4216408d800e 0x164c05788ab0156 0x343c219805f007e 0x11846038d2d047a))) (q (q (w 0xb744e881ed0672 0x6aa01fc0070016 0xfc4aa807d1712 0x1c445c8bf311e2) (w 0x404082816b011a 0x1bc00b89350082 0x38ec4f786bd00f2 0x284c50a89d1046e)) (q (w 0xfdc232808713fe 0x1c005807b0112 0x23c42cc801c802f 0x1ec1fb806d0682) (w 0x76003800b0be2 0x1e400e8fab1269 0x16f43638a1104ee 0x27fc00b8a0f0112))))) (q (q (q (q (w 0x5e04380070016 0x27fc00b8e3b13dd 0x268a00bc0070016 0x2c4dc83bf20ea) (w 0x21c00b85a9000e 0x196c2a28b56803b 0xce401082490e52 0x874593403f914a)) (q (w 0x76c478803f12aa 0x45416e89a300f2 0x7404283f7010e 0x2c03d80170b52) (w 0x75c508403f800e 0x27bc36985fb1f22 0x741fb8085007e 0x5c2d48115010e))) (q (q (w 0x5e005800700f6 0x7608a8f5312b5 0xfe2198ff116ad 0x5244ad86d90049) (w 0xed4043801702da 0x9600590751452 0x194c66e8429039d 0x10ca020c6f30016)) (q (w 0x41d44df406d8b26 0x9e043800b004e 0x238c0868fa51275 0x112451483e704ee) (w 0x26fc1da9075004a 0x1cec04380790016 0x20450f4025802e 0x2f2c01280718e76)))) (q (q (q (w 0x960058017000e 0xefc4da8e3b136d 0x9a012c00b004a 0x9400b85a90e76) (w 0x941df813e804b 0x3982012c0170016 0x41cc49d810100be 0x12e451b826f0026)) (q (w 0x10cc01f8ff110ce 0x942308d2d0672 0x2c5148f7913ba 0x10402d8a368027) (w 0x256c0a48d171276 0x1e400b8a290026 0x27740128237010e 0x330410140139466))) (q (q (w 0x1df423b87870fee 0x3274037879b0296 0x24ec7c58a3707ee 0x9dc361900b028a) (w 0x27745198a050026 0x8dc0438079002e 0x4e00b873b004a 0x256c4ce87cb2009)) (q (w 0x402c1fb893b0042 0x41b40228a290c8a 0x2c00b8a05143e 0x4c0438079004a) (w 0x8a009c0170e76 0x8400e40238c66 0x2de41fb8a1f1276 0x4c00b8a5b0046)))))))) (q (q (q (w 0x1cec043802500f2 0x38ec4fa4013802e 0x4c39d801d940a 0x3d6a011c0170016) (w 0x3d92009c0170026 0x2de400986d31c7e 0x8c012801714b6 0x1cec03b40138016)) (q (w 0x8e0038013002f 0x1c03b873b0795 0x2462012c00b0026 0x1cec005801300ea) (w 0x9e003801300ee 0x4c0038f5700ed 0x246428a8a28807f 0x189c1fb8abd0016))) (q (w 0x1c009807714b6 0x1dc39d8027004a 0x3d5a020c0070026 0x10407c80770e36) (w 0x11600580070026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761401),(1,1736825),(2,8412152194057900466201),(3,14429388853),(4,57430802479191267705233449),(5,16643981365),(6,7933000776084924653609),(7,32154429962150614369998101988517061029858499624991),(8,118209849221161),(9,8053497881),(10,16980418612),(11,117655798079512),(13,10920940888539839766533),(14,136896043450440),(15,693328631907169929454030012421),(16,15100797085),(17,8053907509),(18,8053588021),(19,8053751861),(20,864778000343506977),(21,66196621624659989608186001),(22,7379382258550462029958),(23,4362502177),(24,76171477234202624148832296),(26,123709353959581),(27,15369674953),(28,12986944727088997343261),(30,1711436583582441549),(31,10201530421),(32,65977207824437),(33,74961702819309216307748905),(34,65975597047848),(35,29318849472622859036835857),(36,614083549412826576467197362248),(37,64987142357687152403406889),(38,124824173590529663033212935),(39,7674638256168252833927),(42,29319919442339125835145233),(44,69219046921744689315160212),(46,109414159106183),(47,121510330744989),(48,7674624737122832187528),(50,16711983144),(51,8701401335782853755795872046882841),(53,41875225656878787500975886538978148485),(54,119860794867857),(56,1121513411646775360),(57,74961702783295263769501737),(59,117655797940248),(61,136903559970902),(65,7969961824275678830740),(72,110510113595432),(76,110511187370024),(77,1130498624762978356),(79,7379382251952721133609),(91,515044718533180521813973803150),(92,20771641868173959839391464044267569183),(93,1139532216055480524),(96,91269733990452),(97,136353737048184),(98,8781505959783715446919),(99,968371787158249616),(101,968387730009727121),(104,8560118007649551155240),(106,57733181584610906826932264),(113,14631403710),(120,12013690932),(124,15034138720),(125,14362550358),(127,118207835963539),(131,64684910501922991736430617),(135,13909408034861166895133),(137,125909249663177),(143,84122639949876),(145,86321663205428),(147,117107988783156),(149,86321931657268),(151,84122639835188),(152,7859002109165579575348),(153,117108257234996),(154,86321663090740),(156,117108525670452),(157,117107988668468),(159,12885614656),(165,10330568516987066195975),(166,2072783),(167,101165338615860),(174,74961333744815602234490920),(185,227806659411078104409348145160),(193,117108995465268),(194,12953264180),(199,1013428127752855702),(200,14362001472),(205,41210124648378379154775272483060916244),(212,1409183),(216,1031425479670136872),(224,118211795796118),(225,32946918338680239438708780),(228,257520848017045989606123896840),(233,7010478906672111853710),(236,467994533489602041545992814728),(245,123709823844567),(253,11806208975237504294929),(254,20771337609743357579739415999789916185),(257,14905446628855839596585),(260,1135023661175808093),(261,14362288192),(262,2398346968101550194705),(266,9298113859840010592280),(267,711636914335367193),(276,109959283499049),(281,41210855092472251018873273622220497016),(291,207993875794555023565875363844),(293,15638011944),(313,89464348029149190027550728),(316,1603336997580382213),(319,881501563393400291938766487556),(322,95118829191208),(325,90718635196456),(326,125905154768936),(328,8449410521610939695156),(329,125905692565556),(330,1130529414310109317),(331,125905155432500),(333,1026915284114505769),(339,11745419304),(340,11208286248),(342,95668719894569),(352,16644751480),(356,29233155155864110894540176063082547909818365239321),(357,8560118009300832780328),(359,8560118003803140194344),(364,19647332235236435579535368),(367,17614096561584327188257083269163991089),(368,983009019136208714960300400665),(374,12483674284),(377,9798992004),(381,1639370194458083389),(383,14020088499305101885472),(386,139099831173160),(388,123709487783988),(398,990910129817288852),(403,31133566511757490439618580),(412,1794207),(418,876630),(421,12483698728),(423,125732122491488924701327367),(424,2039848),(426,11879686184),(430,12953460776),(433,12987070831177366765599),(434,1466420),(447,118210251923508),(448,257515709381282286892631638024),(450,783720903834050612),(453,828760198978109492),(454,846774597487591476),(455,846777896022474804),(456,12987070831176628543513),(457,136904298913985),(469,12415565864),(470,12416393268),(471,16711622708),(472,12953526312),(481,136901613223976),(483,968371788164882567),(485,136896043286552),(487,65803925509050871031312208170699718687),(492,123709488275615),(494,123709488275616),(497,138546787024920),(515,37782068079683264107937804),(520,842263300809064500),(521,139100905914420),(522,828752501658509364),(525,1531277205459083332),(531,123709488275657),(535,2072801),(537,14631420108),(544,12986944727088862855199),(545,3910993502291873857566),(548,12953551032),(552,977347095474798616),(554,479138343962291096286975437379767795712031),(555,12819202207),(561,125906698272808),(574,1753209),(579,8215247431306696700396243467370527),(581,119687567144357779625836585),(583,386601978054487695099226113023435073650719),(595,4464580475937112850464),(610,1026937276696404100),(611,125359158239381),(613,31435650370187261385113608),(616,99135754523020228232028167),(619,123709353959584),(623,104465953898548),(624,113263121064070),(637,74961333848387949511508040),(640,12987070831176427241489),(643,65894427067769522454855813),(648,229253879308365),(652,15053020595190753755202),(656,117110606078004),(666,871608923411475771952847912968),(669,139104932896820),(677,106390084249001693230407705),(697,3568263527607189246879915393821370851401130001),(699,4464580475937247166496),(701,309517654655852341340592898077),(702,381133864946563473257242248670869387993113),(703,123709488177309),(706,12986944728738264948768),(708,123709353992393),(725,4612100385331193577503),(729,5030569956677818536771427964485684),(731,7859141735599918260276),(737,106115556081704),(741,12618009843414641926169),(761,1013430326977044532),(764,118211326050451),(769,13826097342),(779,20771215902906334981634086399901933593),(794,1671358),(795,1013430326977495200),(804,125908041441320),(816,136904835899432),(819,1044961021591396497),(822,14647043593583743614985),(823,1121522215793655848),(824,968378385436033183),(840,1868003),(846,15033376864),(847,517282369375186869726752533728843304239136),(849,9261238419633185267764),(863,15638241320),(875,55617155432282650738958397),(877,30528513220547232219209748),(880,176477790969924),(883,76170296588513973337751593),(886,129756265242800),(897,123709689569484),(900,13422764104),(928,103366442385460),(956,1751936540138848260),(958,49183545467200383874201322732220628996),(964,27808430103909514592354336),(965,1842008532686258180),(972,14352044320389790793794),(977,2398355975300804935697),(979,2072628),(981,118209043963956),(984,3481873),(988,118209849475231),(990,12987070831177568526368),(994,527425932572828993108897931316),(996,959376132037197876),(998,3449113),(1000,3514649),(1001,3547417),(1002,693321382779867144933582512148),(1008,3547421),(1009,11806479192865621934111),(1012,3252517),(1021,3481897),(1023,3547433),(1026,1783483730447679532),(1034,2398355975300804952081),(1039,240182432915918712263783161878),(1041,118206560108584),(1042,16711876809),(1054,8449581681490282053765),(1056,846777896961876020),(1060,118761685852295),(1061,136904298897460),(1063,3449161),(1064,3481929),(1065,3514697),(1069,14610298737421724516418),(1070,118209849319476),(1071,3318097),(1072,104465953792135),(1074,12483698833),(1077,101166211055668),(1081,257522661590296898781246423072),(1083,262472003637517751443241058334),(1085,3383639),(1086,136901815468084),(1089,6936804518167793008680),(1090,534855084593230300672601129080),(1093,1121514519010517044),(1098,3514721),(1099,16980222004),(1101,3416421),(1116,29319845655362830996938769),(1120,7674683292164526555269),(1121,11806479192864682352657),(1124,70124671235668553455927336),(1127,1139534415280119956),(1129,136353804386328),(1148,12986944720490987782175),(1155,63140865363454452717487103190998990864),(1157,548888),(1166,614085967264474838763459231878),(1172,120410952876103),(1174,9298172441277165543580),(1175,1026930674324283433),(1183,1265580220472336404),(1186,7859258841833204129844),(1190,106389051208803469509255191),(1203,136901949448244),(1204,103915527053364),(1207,689132665597231156),(1214,13423403151),(1218,562996687027806228),(1230,1878056573977665577),(1231,106115557081140),(1234,402911604102222175156457729655256865980422),(1236,29319661219451688064376857),(1241,1117012568181407864),(1255,1116976830361927800),(1257,9261130317296189997108),(1267,1116972980930379896),(1302,123709823819977),(1315,16712007732),(1316,12953239604),(1319,3416445),(1323,1878069770600488980),(1324,12654610563498200170504),(1325,8322211925),(1330,10671562804),(1341,977365238222061640),(1342,16711950489),(1345,3416405),(1364,12953526324),(1365,959370087072161844),(1369,1013428127953821748),(1377,37782658542155949306093600),(1383,3726625148993387438100),(1384,977365239832690760),(1386,29319845709414273399390228),(1390,1564844),(1392,3514709),(1416,1121512867863625752),(1418,828760199582089268),(1420,65289410679057909577621637),(1421,2535558721303479567159450793091080),(1439,229254349103172),(1440,10201538584),(1441,1581108),(1445,1139534965237276850),(1454,623979815286658157105034461236),(1473,139100905996340),(1474,245448422574926069058695310666755232196014489836134421),(1477,101166613708852),(1478,10330613552982870114321),(1479,136903425425432),(1482,65288783462737805420044340),(1485,968361341596360756),(1489,968358592548855860),(1496,15089999660526313381934),(1500,1044961022799355956),(1509,14363033684),(1529,10330505466592283009046),(1538,137454121820307),(1556,136901144338585),(1559,113260906135695),(1560,89464347903039054343880729),(1562,16711983288),(1563,136904298913976),(1567,37782068115730203068801032),(1569,963857191877664901),(1573,125904350126132),(1575,1531279404348022804),(1576,1117010915222388856),(1581,6789203507691837923351),(1586,136904298799288),(1590,102762421323924269040902169),(1596,123709555335328),(1599,1121524414547656776),(1601,3481957),(1604,123709488275606),(1608,9335183005970116821044),(1610,1031448023216292015),(1612,1130533264211607716),(1616,1135012671898640540),(1617,8449568153646620778548),(1626,5608481308422950846488),(1637,1134992874849968189),(1640,9150616468997178064948),(1651,12544240884268099248148),(1653,10367633169960086642720),(1658,136903627808952),(1660,2072766),(1663,123709488177312),(1678,16711753881),(1679,1556655),(1699,108313439338637),(1703,99135643833552435346219033),(1705,65289669037080275546341511),(1707,8117540287062052216884),(1712,16711876660),(1713,237502900961340),(1714,12986944727638753157151),(1715,1135030266232430748),(1729,208924121587772),(1730,16912449657),(1731,1013428677710028960),(1741,123709823361169),(1745,2072735),(1756,137454256013490),(1757,262470492148165809933201719312),(1761,118211594469535),(1775,1711436584052072507),(1777,16980418780),(1781,12953116724),(1784,16711852185),(1785,136902688047257),(1787,97867676246166),(1794,101165137297460),(1798,16643981399),(1800,1878069770600489028),(1802,8449478081654073696308),(1812,2031703),(1816,896317492863058052),(1821,16711852233),(1824,16711868569),(1828,120410953269398),(1835,16912449623),(1841,10330568530181138620424),(1845,1121515609998917656),(1847,12544348975607361216585),(1854,99135754568063921825587268),(1855,14497276051),(1868,106390084249006641368277023),(1883,3568289390562598732611920067987327424508715033),(1884,11806353092076257017881),(1888,136349643104280),(1892,250091696365773224897927086088),(1896,15089828501747556081668),(1911,88556251396616849887117316),(1919,869295895099048086),(1932,172),(1933,15089819494548301324294),(1941,725163654659670032),(1944,137453316399238),(1947,16711868617),(1955,9150287705672744869909),(1957,12819341489),(1969,8449599695888791535749),(1970,15033172055),(1980,136904834859108),(1982,16711876761),(1984,16711950537),(1986,1010196854899879905402200621122),(1989,16980287645),(1996,9150490368207477612664),(2006,13892944031),(2015,702617622667501589),(2026,106389051217816168939388937),(2030,4464440851152645595156),(2032,1000352269719158944143426002976),(2039,89464347903048400192700433),(2050,84628017435291377369079833),(2054,2150158270771006118245676664365097),(2084,114912388505734),(2088,118209446723743),(2090,206716306792489),(2100,11806208974137992667153),(2101,12987070831176427577376),(2116,871611341004838065631303827472),(2128,9150598491986426708088),(2133,8117504253867792375965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755771 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1fdc0d080630ef9 0x3efc4ce834f04a2 0x9dc08081090232 0x1ac47bc8acf093a) (w 0x11448583bb0e96 0x9c52d802507ee 0x2c01f85ff00ee 0x1c009804101f2)) (q (w 0x1c00980770e76 0x1c68e89f4800f 0x1e011803f0016 0x284a005c2a7073d) (w 0x1ce400380138002 0x44dc4023800e 0x9e0008a0e804b 0x198c10f8fd502f1))) (q (q (w 0x1c0a01fc1490b96 0x1cdc01140418b1e 0x44894007800e 0x11632780ba8047) (w 0x3e1202dc4570ce1 0x1cdc00940638c56 0x11842c480e28027 0x18dc219406f8672)) (q (w 0x16203acc791b0e 0xae0b380cb0056 0xc846a380e104d1 0xbcc04f82ad1736) (w 0x34025805d2092 0x59c2ce84bf1b86 0x1c1b2805b08ae 0x378c0a68044801b)))) (q (q (q (w 0xf0c33740459b0a 0x44442404b800e 0xd941d7888b0023 0x11452085df0096) (w 0x4ec41e404b800e 0x1c00a804a80b3 0x11602280c28097 0x1140258e5700f5)) (q (w 0x114003853a8097 0x3ec48940458096 0x3c4093838a8097 0x166003805880b7) (w 0x269202dc00700b5 0x1ce4025407d800e 0x20611280b88097 0xb2c1678f4b10c1))) (q (q (w 0x21600382a90756 0x5a417940878d7e 0x176c644805902c2 0x4e39c801280b3) (w 0x1c009813319a1 0x279a044c013123e 0x118c02d8ca3010e 0x4c1b2828d0756)) (q (w 0x7c3c5405b800e 0x51c0fa87cd0f62 0x20dc332806301d6 0x22e4023820d106a) (w 0x7e2bc906900aa 0x7842c380cd1181 0x1c09c8f6300be 0xca40ea81d8808f))))) (q (q (q (q (w 0x279c04f83a701fe 0x2194062804718a2 0xf9c386801f11f6 0x114208838d05da) (w 0x5b44fd89e51472 0x22402c8a2500b6 0xa4456e802f006e 0x1c009813906ca)) (q (w 0x1f8c8068eb6803f 0x20dc29a836311f2 0x1ff43fd8853112a 0x31441d3829f056e) (w 0x28e400f826f052e 0x16c35e807913ca 0xdc0448a3513f6 0x11402c8a25005e))) (q (q (w 0x4e41b2829115ba 0x72200fc0070026 0x132402e87c50af2 0xac0e0800d11f6) (w 0x2b7400f896102ce 0x5b41b281390522 0x27ec02d86bd00f2 0xdc044859d146a)) (q (w 0x164512802f08ca 0x7e00380450026 0xd9456e805d0381 0x26ca015c00702d2) (w 0x161c2c981c91252 0xd6c186804f0ada 0xbc03c81690056 0xae00388b911f6)))) (q (q (q (w 0xcd4023c89908a9 0x2fcc40f87d319d6 0x10c41d383d10282 0x11941b2875715ba) (w 0x2da027c007005e 0x24744be90490a36 0x32643b940558bb2 0x1546288397097e)) (q (w 0xab402786f706b6 0x28e43ab8ca10056 0x167451a86bd13ca 0xff431788b911f6) (w 0x16c4fd80451282 0x7b41328037144a 0x5b40098059003e 0x11a015c4650112))) (q (q (w 0x1f4c675843b0872 0x18bc1fe817b05b2 0xd94015838c808f 0x7c4a080470202) (w 0x1e402c8a25005e 0xdc4fd808900b6 0x1140098a3913ca 0x23e40e1402b800e)) (q (w 0x22543b1853506c6 0x1fdc3fe8a4f10a6 0x31441d3829f056e 0xa4c14b8b1b15ba) (w 0x2794349802b04de 0x16c35e807906ca 0xdc0448a3513f6 0x250431783fd005e)))))) (q (q (q (q (q (w 0x1645128045003e 0xc72015c0070026 0xab46b382e5001a 0x70402e84e10f92) (w 0x1d5c0b3846120a2 0x5b41b28037008a 0x3600380590112 0x4046518c511c09)) (q (w 0x344b080470056 0x28e4022801f1282 0x16c03c836513ca 0x286402c8a2513f6) (w 0xbc23280370112 0x3142006c0070026 0x2aa470a8eff1946 0xd9450c800d138a))) (q (q (w 0x3671480070026 0x1c00683af1869 0x1cf42ef8010801b 0x4600383af06ca) (w 0x7e2f584e70091 0xae3ad82fb0ebd 0x1f5201bc72f0465 0x3eb43014045927e)) (q (w 0x1c0898bb908ae 0x12652d807a808f 0x13e03f808b05e5 0x137a02ac0070715) (w 0x1c1c64059800e 0x176003838e80b7 0x47a02fc0070271 0x1c0934063800e)))) (q (q (q (w 0x226003812e80f7 0xd92045c0070275 0x1c149408d800e 0x24e0038296811f) (w 0x1d0204ac0070d45 0x1c43e4097800e 0x27e0038968813b 0x291a050c007133d)) (q (w 0x1c52440a3800e 0x29e0038a64814b 0x2d72055c0071629 0x1c20940ad800e) (w 0x2ce0038b82815f 0x2e6a05ac0071729 0x1c4e940b7800e 0x2ee0038b428173))) (q (q (w 0x1205ec007048d 0x1c2db4005800e 0x31600389668187 0x2172064c0071081) (w 0x1c5d140cb800e 0x33e0038944819b 0x324206cc0071895 0x1c06040db800e)) (q (w 0x37e0038cb48183 0x1e9a071c0070709 0x1c66840e5800e 0x3a60038ab281cf) (w 0x2aaa076c0071ac1 0x1c6f540ef800e 0x3ce0038e0481e3 0x21aa07ac00704fd))))) (q (q (q (q (w 0x1c0c140f7800e 0x3ee00383e281f3 0x17ca07ec0070261 0x1c09140ff800e) (w 0x416003896e8207 0xeba084c0070759 0x1c095410b800e 0x4460038132821b)) (q (w 0x4d2089c0071aad 0x1c1464115800e 0x4660038184822f 0x16ca08dc007042d) (w 0x1c145411d800e 0xbe003802e823f 0x2e2a090c0071095 0x1c3d54123800e))) (q (q (w 0x49e00383aa824b 0x1052094c0070509 0x1c44b412b800e 0x4be0038462825b) (w 0x1482098c0070361 0x1c4414133800e 0x4de003814e826b 0x34209cc0070609)) (q (w 0x1c37340d1800e 0x4f600388228277 0x222a0a1c0070b85 0x1c04d4145800e) (w 0x5600380148137 0xc220a7c0070521 0x1c1bf4151800e 0x45608a82f2800f)))) (q (q (q (w 0x11c04786f7006d 0xbb201bc6c90352 0x1654324834b192a 0x1464311802a808f) (w 0xe4c505402b9162 0xc5054153936e 0x5660138a2482ab 0x5620afc0031431)) (q (w 0xc48f41639eca 0x9601289c482cb 0x3448880870209 0x49c098812f022e) (w 0xa9c35f88c8820b 0x45c0468a41015e 0x4c032812f024e 0x36409582f280cb))) (q (q (w 0x592095c127022e 0x30d409e812b001a 0x21c0954165824e 0x21e0978117123e) (w 0x214095898501bd 0x59402580870cc2 0x4040978117020a 0x12e03281270262)) (q (w 0x340098c351415 0x19b416f4085824e 0x6940d1847302f2 0x216c43b81f303e2) (w 0x7342ab85330c1e 0x223c3f083910f7a 0x101c6b188330f96 0x28944a0862714ae))))))) (q (q (q (q (q (q (w 0x4c408083e713ca 0x194042804b005e 0x27c2e483450026 0x45c35f88c9054e) (w 0x30d4097808d024e 0x16640164065824e 0xb9c32480d1008e 0x4f403286bf1e32)) (q (w 0x12c0b681270262 0x49c61a82c0805b 0xb2a016c02d0026 0x49c1ae80a1054e) (w 0x3400189c4808f 0x45c09786bf008e 0xb60938c35005a 0x30d2023c00d02a9))) (q (q (w 0x11e023804b8216 0x2902032cf1b0fa9 0x11d200ac013002a 0x15f417087e30916) (w 0x3842c3806c810b 0x11cc52b883280db 0xc3403688fb0682 0x250404b83fd1e96)) (q (w 0x23c724805700a6 0x3041798101021a 0x4dc07381251c62 0x36408489cf000e) (w 0x11c017802d011a 0x14e00a8013144a 0x22642a5803d2111 0x1b63e587d3149e)))) (q (q (q (w 0x80c402885f05c2 0xd0419d83350c4e 0x21e31385ab03fa 0xff4033883908e1) (w 0xb4313802f0d26 0x11840049050811f 0x23ec4b0823d0196 0xb40468341010e)) (q (w 0x11c2e48345005e 0x28600989e5002a 0xaa060c2e1079d 0x38c17f83151762) (w 0x53c060896110ee 0x155c01e85af0202 0x1f3444a854b0cee 0x20d441c8a83149e))) (q (q (w 0x25040508eb91066 0x1a4c029891f011e 0xd14017802d011a 0x289431389e50b92) (w 0xae02380150026 0x25046ef806711a9 0x21c05084670886 0xbc34983350676)) (q (w 0x189c4f285c9068a 0x247c0168015144a 0x4c0158437000e 0x14042b9403d808e) (w 0x1f4c44c854b06c6 0x2e32029c8c3010a 0x20e43e68895129a 0x10e43138053106a))))) (q (q (q (q (w 0xb24436806c80a7 0x189c23b83fb1762 0x155c483406783fa 0x22542a5867706c6) (w 0x19c4198839149e 0x189c0fe843b00a6 0x15c0e9814e80a7 0xb404682ad01c6)) (q (w 0x24c0ea805a80af 0xca417981d30422 0x9a405b8057078e 0x41440b38007018e) (w 0x185c4a04057811a 0x414402b8009047a 0xf402989610196 0xac21b8007123e))) (q (q (w 0x2343498a250c4e 0xd140178465005a 0x279402380150b92 0x199c13040098026) (w 0x15fc364859519fe 0x2502015cf1902a2 0x23ec0218f47008a 0x3c6400a802f0682)) (q (w 0x240a8891f008e 0x3d1a00ac02d0026 0xf60468101029e 0xb401780150335) (w 0x54478c803d123e 0x11602380130012 0xe9a015c0370055 0x30c414a829f18a2)))) (q (q (q (w 0x10dc3fd86350ee6 0x1f5402286bd0f9e 0xf401589fb002a 0x240a88f19123e) (w 0xbc232802d011a 0x12c0098a35008e 0x56714815e8013 0x260258009001a)) (q (w 0x92006cca10559 0x12c71480090176 0x3bc06482f28013 0x1ec04582f2804b) (w 0x22c08f80548057 0x18c04482f2805b 0x56c2f58099033a 0xbb201bc13d024e))) (q (q (w 0x33402e83df0252 0xf609a82f300c6 0xbcc045811f00b9 0x40c08a404581de) (w 0x2c640f08112808f 0x14e055829a8097 0x36e202bc10114b1 0xbcc2d2816101b6)) (q (w 0x49c09e81390192 0x353a033c009011a 0x3c6c42785190ae2 0x20543d18835028e) (w 0x18c46cd88fb03f6 0x1b64f2861b0c46 0x1ee24e86e103f5 0x282c7a386331d91)))))) (q (q (q (q (q (w 0x5ca042c94102da 0x282c7a38633093a 0x152043c94102da 0x247a029c00900a6) (w 0x9202ac9c50232 0x234062839f001a 0x50c022400d8216 0x10cc0468b4a804b)) (q (w 0x3012022c14d025a 0x2a045c2f30172 0x2e093808d08be 0x25a045c02b0115) (w 0x14456e812901aa 0x22c15483a3073e 0x49c046802d0186 0x2bc033402d8016))) (q (q (w 0x189c24e878880a3 0x10dc0b189fb07ce 0x1c0a88037007a 0x554517802f123e) (w 0x4f42328691005a 0x2c0288a41024e 0x57201bc0090e6e 0xf60938129023e)) (q (w 0x11e023809f00b9 0x199429980d71b75 0x11cc74c84410a96 0x295c2038833111e) (w 0x63c0ac405d87fa 0x17e2033c4e700ba 0x1ba42ec83550dda 0x19c4fd86b50af6)))) (q (q (q (w 0x16409185a5086e 0x28e40178c5105e6 0x32c4b08a2f13ca 0xff401b816d1e8e) (w 0x4f401e80471282 0x57c0288a41024e 0x1cdc01681550016 0x19e00484650d22)) (q (w 0x24402e803102b1 0x279451c802f09ce 0x5547a380cb12c2 0x11c4a0803702da) (w 0x144520813d007a 0x1194348802d02be 0x16421b80670016 0xc60048737024e))) (q (q (w 0x13340a380690099 0x20143cc8779017e 0x68c0d287e70fd2 0x320c24781cd01ea) (w 0x21bc43a86eb0fc2 0x1274636857b10f2 0xbbc01889fb0d6a 0xbc07b8123053e)) (q (w 0x258451789e51472 0xdc0b68f470196 0x11c4a0863307fa 0x2904093813d007a) (w 0x554005815f00a2 0x11943488737005a 0xc600480670032 0x24412580d11e31))))) (q (q (q (q (w 0x3d2026c067024e 0x1f8464181cd1dde 0x21c43c887500d2 0x27ec35a849d18da) (w 0x640188141009a 0x3d1c1fe863300ce 0x5b401e80471282 0x25840288a41006e)) (q (w 0x49c0af80cb027a 0x55400589e5005e 0x28bc2328691005a 0x2e39d80090e6e) (w 0x24348802d0005 0xd440058a3508ca 0x1a046a990a08017 0x3c401240198bde))) (q (q (w 0x5540938691005a 0x50c22440258012 0x16a400189c50762 0x2e1a8800b004a) (w 0x24444f68b111be5 0x8c48f402582aa 0xb67be890e8047 0x2542cf8f310a0d)) (q (w 0x3f44f785f7019e 0x14c01d815702b6 0x44408480f901e6 0x8e011800b011a) (w 0x99a018c5f70095 0xc605a803100d6 0xde01287390045 0x11444fd8cf90061)))) (q (q (q (w 0x2ac0ab8add006e 0x29c09980f300a6 0x23408c81110212 0x2c01280230b92) (w 0x8e01280231d82 0x11443a486d30059 0x8e011873d0216 0x3fc128804100e9)) (q (w 0xb4467813a805b 0x8c334811114f6 0x2094469402d8016 0xb448784270bde) (w 0x12011c0250046 0x38ec51240258e72 0x2c0128022805b 0x38a2012c69d0012))) (q (q (w 0x2c01180051c76 0x38a400240318012 0x271201bc0090016 0xf671d803b8176) (w 0x9601280310059 0x1cec002402d8e12 0x27ec00e89f10046 0x240058025005a)) (q (w 0x30c22f8d1e803b 0x11f2012c10b011a 0x16a016c01d084e 0x1c2c391830b061e) (w 0x28b478c90a106b6 0xc62ca8121011a 0x10600484c71459 0x1fc02080191459)))))))) (q (q (q (q (q (q (w 0x98401680310056 0x5b426b803500de 0x119400e81210046 0x64105803c8033) (w 0x27ea00cc01d084e 0x7400c81210e12 0x55463f80a28033 0x3cac06e40198032)) (q (w 0x204199832911be 0xcc6c184a7073e 0x1b5c7f78add01fa 0xc1c07980530186) (w 0x424053813304de 0x24bc017808d01f2 0x293c46387ff09ce 0x17c0df9055117a))) (q (q (w 0x3ec5a080090016 0x1cf40b1890b1f16 0x41ac0078922803b 0x2cc07d8d83021e) (w 0x129c2bb833b066a 0x424053813307ce 0x139c497802f1216 0x231444a88bd149e)) (q (w 0x2d04005800920aa 0x3e39e8163003a 0xc1c0928e0d00ed 0x7607c81331be2) (w 0x8e076873b1cd5 0x3c00e891f1232 0x9e405e400f8032 0x1401f814b12b2)))) (q (q (q (w 0x22f444d84e70452 0x231444a88bb10f6 0x231c3e9817901d6 0x647ee807920aa) (w 0x76004800b005e 0x1f4c013900512ad 0x9e0059055118e 0xfc08d810f0039)) (q (w 0x139c1148027000a 0x22ec43d88c70fa6 0x6482a88c5112a 0x760058009001e) (w 0x3b4403e80390a31 0x1426585350296 0x231444a88530452 0x1e43e9817901d6))) (q (q (w 0x415446387ff0036 0x2c273892f1fba 0xf9c6c1869d0012 0xa7c15b826f00b6) (w 0x50400e8da31bee 0x1f4c3ff8a4f02f2 0x3f7446388bd0202 0x1e4273892f20aa)) (q (w 0xbc046800f0032 0x3ada00dc0090016 0x1f8c1b18455066a 0x1fec41c889904e6) (w 0x1f3c3e887d30aea 0x1b0c73189a90996 0x28bc4f289611482 0x2c00280791472))))) (q (q (q (q (w 0x1cec665401d8012 0x1e4002802f05b2 0x2b4080800b0012 0x42c012800d086e) (w 0xbc0468465003a 0x1cec507401d8016 0x28940858a1f19ea 0x3200ec0e5003a)) (q (w 0x119401b8027804a 0x2c00e846101ca 0xb40138a24805b 0x6c072801d08c2) (w 0x2c00c8465001e 0x6000820a801f 0x8c1e5401b801e 0x6e007801b00aa))) (q (q (w 0x271400581450021 0x15c2e540118176 0x3401484cf015a 0x1e4046894b137e) (w 0x14a00ec00b0216 0x2940788c430056 0x42c62d816d003a 0x3200ec00b011a)) (q (w 0x3600584610176 0x94006801d00e1 0x39400881910076 0x64007801b0002) (w 0x2f2c2e48004801b 0x340aa8a01171e 0x2442006c00b0012 0x3c62007c15514fa)))) (q (q (q (w 0x23408881090156 0x445a0891e8023 0x3e006800f0242 0xf7413080732141) (w 0x3c642ed83d903d6 0x46005812101d2 0x4450c81211c19 0x5b427381210026)) (q (w 0x342328019001e 0x460858c36801f 0x3400781551796 0x484000803a801f) (w 0xc0a98bca8003 0x6006800f0002 0x2c004800502b1 0x3e2d48000801b))) (q (q (w 0x99c058858d00c1 0x18c617811d1f32 0x7c27d810d0112 0x56c092808301ee) (w 0x247c5688109014e 0xc4fd8a19001a 0x3f82009ce29001e 0x223c243800b0fc6)) (q (w 0x29043138b3f1066 0xbc4f28a3901ca 0x25845128a2f093a 0x247c0038437014e) (w 0x40018a19001a 0x4c4e28009001e 0x247a003c00f0006 0x1974053851900ca)))))) (q (q (q (q (q (w 0x13446b2858512c2 0x1f4c428888f1cfa 0x2b0c43c88751506 0x1c52d841b0c4e) (w 0x271401789e51472 0x28bc361849d09ce 0x40018a250026 0x1e004800f0016)) (q (w 0x34c054804f00c1 0x33fc156905104c2 0x15fc78c892d05ca 0x544046859501ca) (w 0x178c4248e7f05e6 0xc4fd800b000e 0x360078015001e 0x3c001842f1481))) (q (q (w 0x28e4036807a8027 0x240058001145e 0x131432590aa8033 0x18d43b9858f0136) (w 0x23ea00dc009001e 0x6c21b80190086 0x1e4042802112c2 0xbc0a88f19123e)) (q (w 0x3427389c50026 0x2c0038003145e 0x52001c009001e 0x2e12001c003001e) (w 0x2a0c4288c4f1cde 0xe043e587cf0a22 0x11041f3869e800f 0x20cc44788d5013a)))) (q (q (q (w 0x2cfc56a8ae104de 0x1274673832710e6 0x243c07d8901042a 0x242c48a89171232) (w 0x240078001005e 0x287436d89f0801b 0x404017800d000a 0x4046810b0156)) (q (w 0x3c6435880090016 0x23408587b90146 0x1a4479b80451c82 0x3600485c90006) (w 0x17240028e411211 0x2400689bb0006 0x1600180110016 0x3600186d30145))) (q (q (w 0xc002873d002d 0x5b430280ec8023 0x3400180050022 0x35944ad4011801e) (w 0x18147088c29111e 0x82404680ed093a 0x287c50989f51452 0x1243ab800d0022)) (q (w 0x3c0008003000a 0x4fc4dc400d8012 0x360068005001f 0x1dc5088f81020d) (w 0x3400180050e7a 0x4600480010016 0x1c80240138e76 0x24ec010895b0292))))) (q (q (w 0x27d424e8079187e 0x24643a28c650d62 0x28a453e802f0216 0x4400989dd1466) (w 0x3400180050092 0x3c004800b0002 0xbb000a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h91 h111 h115 h120 h122 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755771 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z748,Z4115,Z748,Z748⟩,Z1518,Z2269⟩,⟨⟨Z175,Z3746,Z175,Z175⟩,Z906,(R Z1654 u128 128),Z2476⟩,⟨⟨Z459,Z3919,Z459,Z459⟩,(R u85 Z1104 85),Z1854,Z2797⟩,⟨⟨Z595,Z4019,Z595,Z595⟩,Z1326,(R u120 Z2043 120),Z3322⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z785,Z4135,Z785,Z785⟩,Z1542,Z2333⟩,⟨⟨Z247,Z3782,Z247,Z247⟩,Z943,Z1728,Z2579⟩,⟨⟨Z489,Z3938,Z489,Z489⟩,(R u85 Z1156 85),(R u101 Z1894 101),(R u120 Z2908 120)⟩,⟨⟨Z617,Z4039,Z617,Z617⟩,(R (R u91 Z1390 91) u123 123),(R u121 Z2100 121),Z3375⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z807,Z4165,Z807,Z807⟩,(R (R Z1578 u27 27) u63 63),Z2365⟩,⟨⟨(R Z323 u5 5),Z3861,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1027,Z1760,Z2662⟩,⟨⟨Z512,Z3958,Z512,Z512⟩,Z1199,(R u101 Z1933 101),Z3098⟩,⟨⟨Z681,Z4073,Z681,Z681⟩,Z1434,(R Z2166 u122 122),Z3422⟩⟩,⟨⟨⟨Z139,Z3670,Z139,Z139⟩,Z824,(R u127 (R u91 Z1598 91) 127),Z2387⟩,⟨⟨Z402,Z3898,Z402,Z402⟩,(R u21 Z1057 21),(R Z1814 u115 115),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u91 Z554 91),Z3978,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u120 Z1228 120),(R u101 Z1985 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z713,Z4092,Z713,Z713⟩,(R u85 Z1488 85),Z2253,Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z756,Z4119,Z756,Z756⟩,Z1525,Z2275⟩,⟨⟨Z179,Z3754,Z179,Z179⟩,Z922,(R Z1658 u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z469,Z3925,Z469,Z469⟩,(R u85 Z1108 85),Z1867,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z600,Z4023,Z600,Z600⟩,(R Z1337 u122 122),Z2048,Z3326⟩⟩,⟨⟨⟨Z61,Z3606,Z61,Z61⟩,⟨Z789,(R Z4141 u115 115),Z789,Z789⟩,Z1546,Z2342⟩,⟨⟨Z285,Z3810,Z285,Z285⟩,(R u91 Z970 91),Z1735,(R Z2591 u122 122)⟩,⟨⟨Z496,Z3944,Z496,Z496⟩,(R u85 Z1167 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121)⟩,⟨⟨(R Z639 u5 5),(R Z4043 u115 115),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u91 Z1421 91),Z2117,Z3382⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,Z812,(R u127 Z1583 127),Z2369⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,Z1036,Z1765,(R u120 Z2685 120)⟩,⟨⟨Z519,Z3964,Z519,Z519⟩,Z1214,(R u101 Z1938 101),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z692,Z4079,Z692,Z692⟩,Z1438,Z2170,Z3432⟩⟩,⟨⟨⟨Z150,Z3692,Z150,Z150⟩,Z829,Z1609,Z2435⟩,⟨⟨Z406,Z3904,Z406,Z406⟩,(R u85 Z1064 85),Z1819,Z2753⟩,⟨⟨(R u91 Z558 91),Z3987,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u121 Z1271 121),(R u101 Z1997 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z722,Z4099,Z722,Z722⟩,Z1501,Z2257,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z776 u111 111),Z4125,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1532,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z183,Z3760,Z183,Z183⟩,Z926,(R u101 (R u65 Z1698 65) 101),(R (R Z2537 u81 81) u115 115)⟩,⟨⟨Z473,Z3929,Z473,Z473⟩,(R u85 Z1112 85),(R u37 Z1873 37),(R u127 Z2852 127)⟩,⟨⟨Z606,(R Z4027 u115 115),Z606,Z606⟩,(R u91 Z1368 91),Z2052,Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z793,Z4146,Z793,Z793⟩,Z1550,Z2346⟩,⟨⟨Z289,Z3817,Z289,Z289⟩,Z995,Z1751,Z2647⟩,⟨⟨Z500,Z3949,Z500,Z500⟩,Z1180,(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨⟨Z647,Z4065,Z647,Z647⟩,(R u91 Z1425 91),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3395⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R u65 Z116 65),(R u65 Z116 65)⟩,Z816,Z1587,Z2373⟩,⟨⟨(R Z349 u69 69),Z3876,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1040,Z1774,Z2689⟩,⟨⟨Z542,Z3969,Z542,Z542⟩,(R u120 Z1218 120),Z1957,(R u121 Z3138 121)⟩,⟨⟨Z697,Z4083,Z697,Z697⟩,Z1447,(R (R Z2217 u111 111) u123 123),Z3437⟩⟩,⟨⟨⟨Z156,Z3708,Z156,Z156⟩,Z894,(R (R Z1629 u28 28) u64 64),Z2450⟩,⟨⟨(R u65 Z434 65),Z3908,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1077 21),(R Z1839 u44 44),(R Z2777 u56 56)⟩,⟨⟨(R Z586 u28 28),Z3997,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1305,Z2018,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z737,Z4105,Z737,Z737⟩,Z1510,Z2261,Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨Z781,Z4130,Z781,Z781⟩,Z1538,(R Z2325 u111 111)⟩,⟨⟨Z187,Z3764,Z187,Z187⟩,(R Z930 u81 81),Z1723,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z479,(R Z3933 u115 115),Z479,Z479⟩,(R u21 Z1131 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2892 120)⟩,⟨⟨Z613,Z4035,Z613,Z613⟩,(R u91 Z1375 91),(R u120 Z2057 120),Z3340⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z797,Z4156,Z797,Z797⟩,Z1556,Z2358⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,(R Z1014 u28 28),Z1755,Z2655⟩,⟨⟨Z504,Z3953,Z504,Z504⟩,Z1190,(R u37 Z1912 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R Z665 u69 69),Z4069,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u91 Z1429 91),Z2154,Z3413⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R u65 Z127 65),(R u65 Z127 65)⟩,Z820,(R u127 (R u91 Z1592 91) 127),Z2379⟩,⟨⟨Z375,Z3881,Z375,Z375⟩,(R u21 Z1048 21),Z1796,Z2693⟩,⟨⟨Z547,Z3973,Z547,Z547⟩,(R u120 Z1223 120),(R u37 Z1961 37),Z3178⟩,⟨⟨Z705,Z4087,Z705,Z705⟩,(R u85 Z1475 85),(R (R Z2222 u111 111) u123 123),Z3447⟩⟩,⟨⟨⟨Z161,Z3715,Z161,Z161⟩,Z899,Z1634,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z443 65),Z3913,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1083 21),(R Z1844 u44 44),(R u120 Z2793 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4006,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1313 u25 25) u58 58),Z2029,Z3317⟩,⟨⟨Z744,Z4109,Z744,Z744⟩,Z1514,Z2265,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z749,Z4116,Z749,Z749⟩,Z1519,Z2270⟩,⟨⟨Z176,Z3747,Z176,Z176⟩,Z908,(R Z1655 u128 128),Z2479⟩,⟨⟨Z460,Z3920,Z460,Z460⟩,(R u85 Z1105 85),Z1859,Z2798⟩,⟨⟨Z596,Z4020,Z596,Z596⟩,Z1328,(R u120 Z2045 120),Z3323⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3599,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z786,Z4136,Z786,Z786⟩,Z1543,Z2335⟩,⟨⟨(R Z270 u5 5),Z3783,(R Z270 u5 5),(R Z270 u5 5)⟩,Z946,Z1729,Z2583⟩,⟨⟨Z491,Z3940,Z491,Z491⟩,(R u85 Z1157 85),(R u101 Z1895 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z619,Z4040,Z619,Z619⟩,(R (R u91 Z1391 91) u123 123),(R u121 Z2102 121),Z3376⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,Z808,(R (R Z1579 u27 27) u63 63),Z2366⟩,⟨⟨Z331,Z3862,Z331,Z331⟩,Z1029,Z1761,Z2663⟩,⟨⟨Z513,Z3959,Z513,Z513⟩,(R Z1205 u56 56),(R u101 Z1934 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z689,Z4074,Z689,Z689⟩,Z1435,(R Z2167 u122 122),Z3425⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,Z825,(R u127 Z1599 127),Z2389⟩,⟨⟨Z403,Z3900,Z403,Z403⟩,(R u21 (R Z1059 u5 5) 21),(R Z1815 u115 115),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u91 Z555 91),Z3979,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1229,(R u101 Z1987 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z718,Z4093,Z718,Z718⟩,(R u85 Z1493 85),Z2254,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z772 u111 111),Z4121,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1527,Z2276⟩,⟨⟨Z180,Z3755,Z180,Z180⟩,Z923,(R u37 (R u1 Z1666 1) 37),(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z470,Z3926,Z470,Z470⟩,(R u85 Z1109 85),Z1868,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z602,Z4024,Z602,Z602⟩,(R Z1338 u122 122),(R u120 Z2049 120),Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3608,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z790,Z4142,Z790,Z790⟩,Z1547,Z2343⟩,⟨⟨Z286,Z3811,Z286,Z286⟩,(R u91 Z979 91),Z1737,(R Z2592 u122 122)⟩,⟨⟨Z497,Z3946,Z497,Z497⟩,(R u85 Z1168 85),Z1905,(R u121 Z2940 121)⟩,⟨⟨(R Z643 u5 5),Z4044,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1422 91),Z2135,Z3385⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R u1 Z104 1),(R u1 Z104 1)⟩,Z813,(R u91 Z1584 91),Z2370⟩,⟨⟨Z335,Z3868,Z335,Z335⟩,Z1037,Z1770,(R u120 Z2686 120)⟩,⟨⟨Z521,Z3966,Z521,Z521⟩,(R u120 Z1215 120),(R u101 Z1939 101),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z693,Z4080,Z693,Z693⟩,Z1439,(R (R Z2192 u41 41) u44 44),Z3433⟩⟩,⟨⟨⟨Z151,Z3694,Z151,Z151⟩,(R u21 (R u1 Z836 1) 21),Z1620,Z2437⟩,⟨⟨(R u1 Z408 1),Z3905,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1066 85),Z1825,Z2770⟩,⟨⟨Z560,Z3990,Z560,Z560⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2000 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z723,Z4100,Z723,Z723⟩,Z1503,Z2258,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z777,(R Z4126 u115 115),Z777,Z777⟩,Z1533,(R u101 Z2310 101)⟩,⟨⟨Z184,Z3761,Z184,Z184⟩,Z927,(R u101 (R u65 Z1703 65) 101),Z2541⟩,⟨⟨Z474,Z3930,Z474,Z474⟩,Z1128,(R u37 Z1874 37),(R u120 Z2886 120)⟩,⟨⟨Z610,Z4028,Z610,Z610⟩,(R u91 Z1370 91),(R u120 Z2053 120),Z3334⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z794,(R Z4148 u115 115),Z794,Z794⟩,Z1551,Z2348⟩,⟨⟨Z291,Z3818,Z291,Z291⟩,Z1001,Z1752,Z2649⟩,⟨⟨Z501,Z3950,Z501,Z501⟩,Z1182,(R u37 Z1909 37),(R u121 Z2944 121)⟩,⟨⟨Z648,Z4066,Z648,Z648⟩,(R u91 Z1426 91),(R (R Z2142 u41 41) u58 58),Z3397⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R u65 Z117 65),(R u65 Z117 65)⟩,Z817,(R u127 Z1588 127),Z2374⟩,⟨⟨(R Z352 u69 69),Z3877,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1041,Z1775,(R u120 Z2690 120)⟩,⟨⟨(R u91 Z544 91),Z3970,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1220,Z1958,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z698,Z4084,Z698,Z698⟩,(R u21 Z1449 21),(R (R Z2219 u111 111) u123 123),Z3439⟩⟩,⟨⟨⟨Z158,Z3710,Z158,Z158⟩,Z896,(R Z1630 u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u65 Z437 65),Z3909,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1078 21),(R Z1840 u44 44),(R u120 Z2790 120)⟩,⟨⟨(R Z587 u44 44),Z3999,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2020,(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z740,Z4106,Z740,Z740⟩,Z1511,Z2262,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3568,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z782,Z4131,Z782,Z782⟩,Z1539,Z2329⟩,⟨⟨Z188,Z3776,Z188,Z188⟩,(R Z932 u81 81),Z1724,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z484,Z3934,Z484,Z484⟩,(R u21 Z1132 21),(R u101 Z1889 101),(R u120 Z2897 120)⟩,⟨⟨Z614,Z4036,Z614,Z614⟩,(R u91 Z1381 91),Z2059,Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z804,Z4157,Z804,Z804⟩,Z1561,Z2359⟩,⟨⟨Z305,Z3858,Z305,Z305⟩,(R Z1015 u28 28),Z1756,Z2656⟩,⟨⟨Z505,(R Z3954 u115 115),Z505,Z505⟩,Z1193,(R u37 Z1913 37),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z669 u69 69),Z4070,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1430 91),Z2156,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R u65 Z128 65),(R u65 Z128 65)⟩,Z821,(R u127 Z1595 127),Z2380⟩,⟨⟨Z378,Z3895,Z378,Z378⟩,(R u21 Z1049 21),Z1798,(R Z2697 u115 115)⟩,⟨⟨(R u91 Z548 91),(R Z3974 u115 115),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u120 Z1224 120),(R u37 Z1962 37),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z706,Z4088,Z706,Z706⟩,(R u85 Z1481 85),Z2250,Z3452⟩⟩,⟨⟨⟨Z172,Z3716,Z172,Z172⟩,Z901,Z1638,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z446 65),Z3915,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1085 21),Z1846,(R u120 Z2794 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4011,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1314 u28 28) u58 58),(R Z2034 u56 56),Z3318⟩,⟨⟨Z745,Z4111,Z745,Z745⟩,Z1515,Z2266,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z751,(R Z4117 u115 115),Z751,Z751⟩,Z1520,Z2271⟩,⟨⟨Z177,Z3750,Z177,Z177⟩,Z920,(R Z1656 u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z462,Z3922,Z462,Z462⟩,(R u85 Z1106 85),Z1865,Z2799⟩,⟨⟨Z598,Z4021,Z598,Z598⟩,Z1331,Z2046,Z3324⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z787,Z4138,Z787,Z787⟩,Z1544,Z2340⟩,⟨⟨(R Z272 u5 5),Z3784,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z962 u27 27),Z1732,(R Z2588 u122 122)⟩,⟨⟨Z492,Z3941,Z492,Z492⟩,(R u85 Z1158 85),(R u101 Z1896 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z621,Z4041,Z621,Z621⟩,(R (R u91 Z1392 91) u123 123),(R u121 Z2106 121),Z3378⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R u1 Z99 1),(R u1 Z99 1)⟩,Z809,(R u91 Z1580 91),Z2367⟩,⟨⟨Z332,Z3863,Z332,Z332⟩,Z1030,Z1762,Z2667⟩,⟨⟨Z516,Z3961,Z516,Z516⟩,(R Z1206 u56 56),(R u101 Z1936 101),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z690,Z4076,Z690,Z690⟩,Z1436,(R Z2168 u122 122),Z3427⟩⟩,⟨⟨⟨Z147,Z3690,Z147,Z147⟩,Z826,Z1606,Z2391⟩,⟨⟨Z404,Z3901,Z404,Z404⟩,(R u85 Z1060 85),(R Z1817 u115 115),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z556,Z3981,Z556,Z556⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z1988 101),Z3194⟩,⟨⟨Z719,Z4097,Z719,Z719⟩,Z1496,Z2255,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z773 u111 111),Z4122,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1529,(R u37 Z2278 37)⟩,⟨⟨Z181,Z3756,Z181,Z181⟩,Z924,(R u37 (R u1 Z1672 1) 37),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z471,Z3927,Z471,Z471⟩,(R u85 Z1110 85),Z1869,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z603,Z4025,Z603,Z603⟩,(R Z1339 u122 122),Z2050,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3609,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z791,Z4143,Z791,Z791⟩,Z1548,Z2344⟩,⟨⟨Z287,Z3813,Z287,Z287⟩,(R (R Z985 u81 81) u115 115),Z1749,(R Z2593 u122 122)⟩,⟨⟨Z498,Z3947,Z498,Z498⟩,(R u85 Z1170 85),(R u37 Z1906 37),(R u121 Z2941 121)⟩,⟨⟨(R Z644 u5 5),Z4047,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u91 Z1423 91),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3386⟩⟩,⟨⟨⟨Z113,Z3653,Z113,Z113⟩,Z814,(R u91 Z1585 91),Z2371⟩,⟨⟨Z336,Z3874,Z336,Z336⟩,Z1038,Z1771,Z2687⟩,⟨⟨(R Z538 u27 27),Z3967,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1216,(R u101 Z1940 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z694,Z4081,Z694,Z694⟩,Z1440,Z2205,Z3434⟩⟩,⟨⟨⟨Z152,Z3696,Z152,Z152⟩,(R u21 (R u1 Z842 1) 21),(R Z1627 u28 28),Z2439⟩,⟨⟨(R u1 Z411 1),Z3906,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1830,Z2771⟩,⟨⟨Z565,Z3993,Z565,Z565⟩,(R u121 (R u91 Z1277 91) 121),Z2011,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z724,Z4103,Z724,Z724⟩,Z1504,Z2259,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z779,Z4127,Z779,Z779⟩,Z1536,(R u101 Z2311 101)⟩,⟨⟨Z185,Z3762,Z185,Z185⟩,Z928,(R u101 (R u65 Z1704 65) 101),Z2553⟩,⟨⟨Z475,Z3931,Z475,Z475⟩,Z1129,(R u37 Z1875 37),(R u120 Z2888 120)⟩,⟨⟨Z611,Z4031,Z611,Z611⟩,(R u91 Z1372 91),(R u120 Z2054 120),Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z795,(R Z4151 u115 115),Z795,Z795⟩,Z1552,Z2354⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,(R Z1011 u28 28),Z1753,Z2650⟩,⟨⟨Z502,Z3951,Z502,Z502⟩,Z1187,(R u37 Z1910 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z651,Z4067,Z651,Z651⟩,(R u91 Z1427 91),(R (R Z2143 u44 44) u58 58),Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3660,(R u65 Z118 65),(R u65 Z118 65)⟩,Z818,(R u127 Z1589 127),Z2375⟩,⟨⟨Z366,Z3878,Z366,Z366⟩,(R u21 Z1044 21),Z1787,(R u120 Z2691 120)⟩,⟨⟨Z545,Z3971,Z545,Z545⟩,(R u120 Z1221 120),(R u37 Z1959 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z700,Z4085,Z700,Z700⟩,(R u21 Z1455 21),(R Z2220 u123 123),Z3445⟩⟩,⟨⟨⟨Z159,Z3712,Z159,Z159⟩,Z897,(R (R Z1631 u28 28) u64 64),(R Z2457 u44 44)⟩,⟨⟨(R u65 Z440 65),Z3910,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1079 21),(R Z1842 u44 44),(R u120 Z2791 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4001,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2022,(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z742,(R Z4107 u115 115),Z742,Z742⟩,Z1512,Z2263,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3569,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z783,Z4133,Z783,Z783⟩,Z1540,Z2330⟩,⟨⟨Z189,Z3778,Z189,Z189⟩,(R Z933 u81 81),Z1726,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z486,Z3935,Z486,Z486⟩,(R u21 Z1133 21),(R u101 Z1890 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z615,Z4037,Z615,Z615⟩,(R u91 Z1384 91),(R u121 Z2093 121),Z3372⟩⟩,⟨⟨⟨Z87,Z3620,Z87,Z87⟩,⟨Z805,Z4158,Z805,Z805⟩,(R (R Z1575 u27 27) u63 63),Z2361⟩,⟨⟨Z308,Z3859,Z308,Z308⟩,Z1018,Z1757,Z2657⟩,⟨⟨Z506,Z3955,Z506,Z506⟩,Z1194,(R u37 Z1915 37),Z3052⟩,⟨⟨(R Z670 u69 69),Z4071,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1431,Z2161,Z3418⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R u65 Z129 65),(R u65 Z129 65)⟩,Z822,(R u91 Z1596 91),Z2383⟩,⟨⟨Z400,Z3896,Z400,Z400⟩,(R u21 Z1050 21),Z1800,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u91 Z550 91),Z3975,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u120 Z1226 120),(R u37 Z1969 37),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z708,(R Z4089 u115 115),Z708,Z708⟩,(R u85 Z1482 85),Z2251,Z3454⟩⟩,⟨⟨⟨Z173,Z3735,Z173,Z173⟩,Z903,Z1644,Z2472⟩,⟨⟨(R u65 Z447 65),Z3916,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1086 21),Z1848,(R u120 Z2795 120)⟩,⟨⟨Z592,Z4013,Z592,Z592⟩,Z1322,(R Z2035 u56 56),Z3319⟩,⟨⟨Z746,Z4112,Z746,Z746⟩,Z1516,Z2267,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3522,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z753,Z4118,Z753,Z753⟩,Z1521,Z2273⟩,⟨⟨Z178,Z3752,Z178,Z178⟩,Z921,(R Z1657 u128 128),(R Z2483 u111 111)⟩,⟨⟨Z463,Z3923,Z463,Z463⟩,(R u85 Z1107 85),Z1866,Z2804⟩,⟨⟨Z599,Z4022,Z599,Z599⟩,(R Z1336 u122 122),(R u120 Z2047 120),Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z788,Z4139,Z788,Z788⟩,Z1545,Z2341⟩,⟨⟨Z284,Z3786,Z284,Z284⟩,(R u91 Z967 91),Z1734,(R Z2589 u122 122)⟩,⟨⟨Z495,Z3943,Z495,Z495⟩,(R u85 Z1166 85),(R u101 Z1898 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z622,Z4042,Z622,Z622⟩,(R (R u91 Z1393 91) u123 123),(R u121 Z2109 121),Z3380⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R u1 Z102 1),(R u1 Z102 1)⟩,Z811,Z1582,Z2368⟩,⟨⟨Z333,Z3864,Z333,Z333⟩,Z1035,Z1763,(R u120 Z2684 120)⟩,⟨⟨Z517,Z3963,Z517,Z517⟩,Z1213,(R u101 Z1937 101),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z691,Z4077,Z691,Z691⟩,Z1437,(R Z2169 u122 122),Z3428⟩⟩,⟨⟨⟨Z149,Z3691,Z149,Z149⟩,Z827,Z1608,(R Z2408 u63 63)⟩,⟨⟨Z405,Z3903,Z405,Z405⟩,(R u85 Z1062 85),Z1818,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u91 Z557 91),Z3983,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u121 Z1268 121),(R u101 Z1996 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z720,Z4098,Z720,Z720⟩,Z1500,Z2256,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z775 u111 111),Z4124,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1530,(R u37 Z2291 37)⟩,⟨⟨Z182,Z3759,Z182,Z182⟩,Z925,(R u101 (R u65 Z1692 65) 101),(R Z2487 u128 128)⟩,⟨⟨Z472,Z3928,Z472,Z472⟩,(R u85 Z1111 85),Z1870,(R u120 Z2842 120)⟩,⟨⟨Z604,Z4026,Z604,Z604⟩,(R Z1340 u122 122),(R u120 Z2051 120),Z3331⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z792,Z4145,Z792,Z792⟩,Z1549,Z2345⟩,⟨⟨Z288,Z3816,Z288,Z288⟩,Z989,Z1750,(R Z2617 u49 49)⟩,⟨⟨Z499,Z3948,Z499,Z499⟩,(R u85 Z1171 85),(R u37 Z1907 37),(R u121 Z2942 121)⟩,⟨⟨Z645,Z4048,Z645,Z645⟩,(R u91 Z1424 91),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3393⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,Z815,(R u127 (R u91 Z1586 91) 127),Z2372⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,Z1039,Z1773,Z2688⟩,⟨⟨(R u91 Z541 91),Z3968,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u120 Z1217 120),(R u101 Z1941 101),(R u121 Z3137 121)⟩,⟨⟨Z695,Z4082,Z695,Z695⟩,Z1446,Z2211,Z3436⟩⟩,⟨⟨⟨Z155,Z3707,Z155,Z155⟩,Z883,(R (R Z1628 u28 28) u64 64),Z2444⟩,⟨⟨(R u1 Z417 1),Z3907,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1076,Z1831,(R Z2776 u56 56)⟩,⟨⟨Z576,Z3995,Z576,Z576⟩,Z1288,Z2016,(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z736,Z4104,Z736,Z736⟩,Z1507,Z2260,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3564,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z780,Z4128,Z780,Z780⟩,Z1537,(R u101 Z2322 101)⟩,⟨⟨Z186,Z3763,Z186,Z186⟩,Z929,Z1712,Z2560⟩,⟨⟨Z478,Z3932,Z478,Z478⟩,(R u21 Z1130 21),(R u37 Z1879 37),(R u120 Z2889 120)⟩,⟨⟨Z612,Z4032,Z612,Z612⟩,(R u91 Z1373 91),(R u120 Z2056 120),Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z796,(R Z4152 u115 115),Z796,Z796⟩,Z1553,Z2356⟩,⟨⟨(R Z298 u69 69),Z3830,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1013 u28 28),Z1754,Z2651⟩,⟨⟨Z503,Z3952,Z503,Z503⟩,Z1188,(R u37 Z1911 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z654,Z4068,Z654,Z654⟩,(R u91 Z1428 91),Z2147,Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,Z819,(R u91 Z1591 91),Z2376⟩,⟨⟨Z369,Z3879,Z369,Z369⟩,(R u21 Z1046 21),Z1791,(R u120 Z2692 120)⟩,⟨⟨(R u91 Z546 91),Z3972,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1222,(R u37 Z1960 37),Z3158⟩,⟨⟨Z704,Z4086,Z704,Z704⟩,(R u21 Z1461 21),(R (R Z2221 u111 111) u123 123),Z3446⟩⟩,⟨⟨⟨Z160,Z3713,Z160,Z160⟩,Z898,(R (R Z1632 u28 28) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z3911 u115 115),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1080 21),(R Z1843 u44 44),(R u120 Z2792 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4003 u115 115),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2026,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z743,Z4108,Z743,Z743⟩,Z1513,Z2264,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3570,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z784,(R Z4134 u115 115),Z784,Z784⟩,Z1541,Z2332⟩,⟨⟨Z191,Z3780,Z191,Z191⟩,Z936,Z1727,(R Z2567 u58 58)⟩,⟨⟨Z488,Z3937,Z488,Z488⟩,(R u21 Z1140 21),(R u101 Z1891 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z616,Z4038,Z616,Z616⟩,(R (R u91 Z1389 91) u123 123),(R u121 Z2096 121),Z3373⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨Z806,Z4159,Z806,Z806⟩,(R (R Z1576 u27 27) u63 63),Z2362⟩,⟨⟨Z320,Z3860,Z320,Z320⟩,Z1019,Z1758,Z2661⟩,⟨⟨Z507,Z3956,Z507,Z507⟩,Z1196,(R u101 Z1932 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z671,(R Z4072 u115 115),Z671,Z671⟩,Z1433,(R Z2164 u122 122),Z3420⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R u65 Z130 65),(R u65 Z130 65)⟩,Z823,(R u127 (R u91 Z1597 91) 127),Z2386⟩,⟨⟨Z401,Z3897,Z401,Z401⟩,(R u21 Z1052 21),Z1809,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z551,Z3976,Z551,Z551⟩,(R u120 Z1227 120),(R u37 Z1973 37),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z709,(R Z4090 u115 115),Z709,Z709⟩,(R u85 Z1487 85),Z2252,Z3456⟩⟩,⟨⟨⟨Z174,Z3745,Z174,Z174⟩,Z904,Z1653,Z2474⟩,⟨⟨Z455,Z3918,Z455,Z455⟩,(R u85 Z1103 85),Z1851,Z2796⟩,⟨⟨Z593,Z4017,Z593,Z593⟩,Z1325,Z2042,Z3321⟩,⟨⟨Z747,Z4114,Z747,Z747⟩,Z1517,Z2268,Z3515⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2510315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214632502) (lf 57349) (lf 57349)) (lf 55528088969221) (lf 12175328519692063703106) (lf 62129856946225)) (node (lf 92919001391241) (lf 1925293) (lf 123709085556881) (lf 3244301)) (node (lf 83418980840616371454885892) (lf 3691421747) (lf 14832853149) (lf 3342675)) (node (lf 33537319477269) (lf 12819292335) (lf 1892455) (lf 131951596797976))) (node (node (node (lf 873787397950718084) (lf 876611) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 7315497029) (lf 1007715)) (node (lf 13892722831) (lf 12685025453) (lf 51132995510293) (lf 3326235)) (node (lf 10268893331) (lf 34638307581975) (lf 123710025195735) (lf 3178861)) (node (lf 8117414157133615890572) (lf 565315) (lf 130857387475110) (lf 139648446742556))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 8486322024707295297670) (lf 6375989263) (lf 69827243532351)) (node (lf 1204243) (lf 12819243183) (lf 122060287959190) (lf 3162411)) (node (lf 1253401) (lf 4228358203) (lf 9371954918371161194702) (lf 3309947)) (node (lf 1318945) (lf 97926681115943859833552900) (lf 16175177933) (lf 16107462768))) (node (node (node (lf 2751537159) (lf 16107044964) (lf 2751537159) (lf 2751537159)) (lf 128105521160357) (lf 62128917192783) (lf 141304291786976)) (node (lf 46730922074131) (lf 3288702993) (lf 14967070875) (lf 3227973)) (node (lf 7969822190145161576584) (lf 33538661785629) (lf 8302034753247350751392) (lf 131951059927056)) (node (lf 15100813457) (lf 1035941177349128326) (lf 110621361578709332567638062) (lf 548916)))) (node (node (node (node (lf 548871) (lf 131953610063926) (lf 548871) (lf 548871)) (lf 88253503491431971867082756) (lf 1925325) (lf 62129789829168)) (node (lf 9887797121270329483268) (lf 1532067) (lf 1008921229322190992) (lf 3277077)) (node (lf 1237015) (lf 3691405331) (lf 14832738461) (lf 3277149)) (node (lf 2213753419977885646860) (lf 1144019321196298414) (lf 60480052543526) (lf 10469408796))) (node (node (node (lf 4630585349) (lf 16107044931) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 15906513101) (lf 811059)) (node (lf 927837190414786694) (lf 15906218125) (lf 50583239688212) (lf 3326241)) (node (lf 12282175639) (lf 34088551759894) (lf 140202833862871) (lf 3342701)) (node (lf 14966546583) (lf 1614019) (lf 1925227) (lf 548899))) (node (node (node (lf 10134560903) (lf 15772336214) (lf 10134560903) (lf 10134560903)) (lf 26940786663433) (lf 14966989007) (lf 69827176415294)) (node (lf 5570207763) (lf 11745419407) (lf 15034163414) (lf 3309867)) (node (lf 18143619751945) (lf 8254906427) (lf 53332689952801) (lf 10939924496)) (node (lf 2214830097) (lf 6912860231) (lf 1080994218401956012) (lf 11274838056))) (node (node (node (lf 2751537157) (lf 131956831289446) (lf 2751537157) (lf 2751537157)) (lf 6789194545579406164104) (lf 5436448785) (lf 3219847)) (node (lf 15944596496389) (lf 7583703057) (lf 53332555816989) (lf 3227975)) (node (lf 1270064576834273307) (lf 1564735) (lf 9445746396616225063072) (lf 92369177608216)) (node (lf 123705863905425) (lf 5436383241) (lf 132507192058031) (lf 15033172020)))) (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (lf 94569074278532) (lf 1794243) (lf 132507192107217)) (node (lf 112710479126669) (lf 3288703013) (lf 5839167571) (lf 3277079)) (node (lf 47830433718279) (lf 33538661720085) (lf 53332690001999) (lf 3244383)) (node (lf 103914386186381) (lf 4094042145) (lf 131407277777095) (lf 10469670940))) (node (node (node (lf 9463472261) (lf 14362001492) (lf 9463472261) (lf 9463472261)) (lf 96218610196615) (lf 1695823) (lf 8523833403)) (node (lf 2951695242168969035784) (lf 4228259887) (lf 51682885648454) (lf 3309861)) (node (lf 118209782161559) (lf 104465954168998) (lf 17114603743) (lf 3285391)) (node (lf 14966841495) (lf 6778626117) (lf 1007723) (lf 1335380))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 26391030841352) (lf 16040714439) (lf 140754603065534)) (node (lf 3025491222364862709779) (lf 8781505959783715618958) (lf 6376104027) (lf 3244337)) (node (lf 17593863929864) (lf 104466222637210) (lf 53332622835744) (lf 9664225296)) (node (lf 6509830169) (lf 6912794631) (lf 62129856897071) (lf 123156577386536))) (node (node (node (lf 2751668233) (lf 17046683755) (lf 2751668233) (lf 2751668233)) (lf 8560118009301034123400) (lf 6510223377) (lf 3293443)) (node (lf 46730922074117) (lf 132503030849681) (lf 53332555702301) (lf 3195211)) (node (lf 14698127515) (lf 8523341879) (lf 59930162520101) (lf 13087473688)) (node (lf 811043) (lf 5369266184) (lf 140203773452463) (lf 1925172)))) (node (node (node (node (lf 1335431) (lf 819267) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 5436448837) (lf 9445818464107210014896)) (node (lf 918828891648401540) (lf 4094009381) (lf 5839151123) (lf 3195163)) (node (lf 10256632912558071889926) (lf 32988905898004) (lf 69825364418639) (lf 3162467)) (node (lf 6936696433977169445004) (lf 34088887386144) (lf 130857454854310) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 876628) (lf 13221798021) (lf 13221798021)) (lf 127004935774343) (lf 6375989319) (lf 140753327849660)) (node (lf 7674566190327676371080) (lf 7449468967) (lf 122610110881991) (lf 3227943)) (node (lf 12282159239) (lf 101717107875993) (lf 140202699579599) (lf 3162491)) (node (lf 999903581619568790) (lf 6778560517) (lf 62129722662989) (lf 1335396))) (node (node (node (lf 7305658333200028598407) (lf 139653010145376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716168335497) (lf 1712209) (lf 17249067249)) (node (lf 84672462880915) (lf 3288719377) (lf 8255168603) (lf 3326269)) (node (lf 119309428007061) (lf 33539064504349) (lf 123709890961617) (lf 123154966773776)) (node (lf 10805813393) (lf 127008023109831) (lf 69826438291503) (lf 15771959336))) (node (node (lf 92919001325703) (lf 10994736881380318609442) (lf 132506252353743) (lf 3211529)) (node (lf 46732801187861) (lf 132503030800529) (lf 12839352759550854397980) (lf 3342667)) (node (lf 981886983818403986) (lf 11732696719070832541742) (lf 59380406698020) (lf 10201366552)) (node (lf 29140078370853) (lf 647235) (lf 9372026984762365821102) (lf 13087719478))))) (node (node (node (node (node (lf 155653) (lf 126456051843126) (lf 155653) (lf 155653)) (lf 29140078338053) (lf 1695949) (lf 62129856716849)) (node (lf 756688309476966532) (lf 1433763) (lf 132505178579089) (lf 3244303)) (node (lf 86321931657363) (lf 3959857203) (lf 15101305037) (lf 3178845)) (node (lf 51129505521685) (lf 140200551833775) (lf 56631493189671) (lf 139648178307096))) (node (node (node (lf 1089541) (lf 1925187) (lf 1089541) (lf 1089541)) (lf 56628003266567) (lf 7315628109) (lf 1007699)) (node (lf 11745222791) (lf 11879686285) (lf 50583239802948) (lf 3178785)) (node (lf 100615582834835) (lf 34088551858214) (lf 140202833862875) (lf 3244397)) (node (lf 10805797015) (lf 581699) (lf 132506789404841) (lf 11275624488))) (node (node (node (lf 2617434119) (lf 14362116182) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 7449731087) (lf 69826438225983)) (node (lf 1543675923) (lf 11879702671) (lf 118761685827734) (lf 3195179)) (node (lf 18143619768341) (lf 4094124083) (lf 1843297) (lf 3342715)) (node (lf 18143888220177) (lf 13222035588) (lf 16175177901) (lf 17046986878))) (node (node (node (lf 13745036271621) (lf 17046683748) (lf 13745036271621) (lf 13745036271621)) (lf 128105521225897) (lf 53331750412305) (lf 3162371)) (node (lf 29139004465171) (lf 7583703085) (lf 122060556427418) (lf 3293509)) (node (lf 7969822190145161560200) (lf 11658617006051033448476) (lf 9445746397716005191840) (lf 139647641436176)) (node (lf 88521223381137) (lf 5436399685) (lf 110621361574202983892762670) (lf 1597492)))) (node (node (node (node (lf 548883) (lf 139650191573046) (lf 548883) (lf 548883)) (lf 88255274378863047984037892) (lf 1695939) (lf 508967238280806448)) (node (lf 86321394720901) (lf 1925307) (lf 1080978823360118928) (lf 3326229)) (node (lf 30238247673875) (lf 92484965266054652776169490) (lf 1826911) (lf 3293533)) (node (lf 3394471143134332141580) (lf 4228358193) (lf 56631426072614) (lf 100066027552796))) (node (node (node (lf 2483200005) (lf 16107724912) (lf 2483200005) (lf 2483200005)) (lf 88859811120682653817520134) (lf 14027432077) (lf 679987)) (node (lf 1187857) (lf 8707709976289488437388) (lf 1761367) (lf 3178789)) (node (lf 14429659287) (lf 105015777091751) (lf 15101321431) (lf 3211631)) (node (lf 12819062927) (lf 1630403) (lf 893035) (lf 1335363))) (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 26940786647049) (lf 16040730831) (lf 69826371108926)) (node (lf 1812127763) (lf 12819226767) (lf 14564376728) (lf 3326251)) (node (lf 17593863946260) (lf 4501284810151336230938) (lf 53332555735073) (lf 92368640737296)) (node (lf 6509830173) (lf 5302181895) (lf 1957999) (lf 13087604776))) (node (node (node (lf 22541666230281) (lf 139653412798566) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123428) (lf 62128917192781) (lf 3227907)) (node (lf 29139004497941) (lf 91882494582086001678942224) (lf 51133398294557) (lf 3293511)) (node (lf 1270064576834265106) (lf 4228341815) (lf 6913040483) (lf 10200973336)) (node (lf 303139) (lf 5369282628) (lf 140203907735759) (lf 819252)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 1925339) (lf 132507057660081)) (node (lf 95118293049477) (lf 4094042157) (lf 6107603027) (lf 3293463)) (node (lf 47832447000599) (lf 32988906012708) (lf 69825498701911) (lf 3293535)) (node (lf 121506572230797) (lf 34088887386144) (lf 128108608413863) (lf 117658213859356))) (node (node (node (lf 10000343173) (lf 15033172052) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 5436465223) (lf 8255135803)) (node (lf 114908697043081) (lf 7449485359) (lf 51682885648406) (lf 3326245)) (node (lf 12282159251) (lf 104465954168982) (lf 140202699612375) (lf 3309935)) (node (lf 14966841487) (lf 5167947781) (lf 1941739) (lf 14362632278))) (node (node (node (lf 11208417415) (lf 15033262176) (lf 11208417415) (lf 11208417415)) (lf 26391030824968) (lf 13893165199) (lf 140754602934462)) (node (lf 10134659219) (lf 1450033) (lf 6241869907) (lf 3277107)) (node (lf 101715094462601) (lf 1548349) (lf 53332488618016) (lf 13087408144)) (node (lf 6509830161) (lf 56630687948871) (lf 69826572574799) (lf 11275108392))) (node (node (node (lf 79790579942186610048679940) (lf 17047576702) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 385069) (lf 7583965201) (lf 3318163)) (node (lf 46732801155093) (lf 97318390276241) (lf 51132995575837) (lf 3244363)) (node (lf 120407060603027) (lf 8523341871) (lf 55531981545509) (lf 10201235480)) (node (lf 1351843) (lf 647245) (lf 140203773255855) (lf 16107044916)))) (node (node (node (node (lf 1597575) (lf 1597540) (lf 1597575) (lf 1597575)) (lf 30239321546759) (lf 6241787981) (lf 8892402629997261095088)) (node (lf 1216014781417381894) (lf 3020201997) (lf 102157552558725185994768402) (lf 3244315)) (node (lf 10256777027746147745798) (lf 1499191) (lf 12913153249393756520526) (lf 3228003)) (node (lf 8117288054694580748428) (lf 4161142816) (lf 1071984270166769830) (lf 10469859356))) (node (node (node (lf 1105927) (lf 1925204) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 7449731143) (lf 2089087)) (node (lf 7674638256168252850316) (lf 4228243471) (lf 122609976533143) (lf 3260711)) (node (lf 14429642887) (lf 12416630952) (lf 14967038159) (lf 3187075)) (node (lf 999903581619568782) (lf 55531042086981) (lf 62129722662957) (lf 15436374118))) (node (node (node (lf 1122313) (lf 15435874404) (lf 1122313) (lf 1122313)) (lf 128105521160359) (lf 6510223439) (lf 17249067233)) (node (lf 1220629) (lf 7583703087) (lf 6376087579) (lf 3326271)) (node (lf 6789122479188201341064) (lf 4094074925) (lf 141302345441489) (lf 9664495632)) (node (lf 15100813469) (lf 118211393151111) (lf 69826438094895) (lf 131952670539816))) (node (node (lf 84122371432581) (lf 1433773) (lf 123709085573265) (lf 3260681)) (node (lf 46732801122309) (lf 797232803100295312) (lf 12839366271999003951132) (lf 3178833)) (node (lf 1286173) (lf 12819325111) (lf 486444291670442020) (lf 126454038577176)) (node (lf 55528357437477) (lf 745551) (lf 9372022478413690945710) (lf 12214501430))))) (node (node (node (node (node (lf 548869) (lf 12214689846) (lf 548869) (lf 548869)) (lf 55528894341157) (lf 1679555) (lf 62129722499121)) (node (lf 1155085) (lf 1532079) (lf 132506252353681) (lf 3178773)) (node (lf 86321931657349) (lf 3557187603) (lf 123709890863261) (lf 3195229)) (node (lf 51131384602653) (lf 17114325175) (lf 61029808136231) (lf 10940022812))) (node (node (node (lf 1409359877) (lf 1597547) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 3984911095072614285324) (lf 1007667)) (node (lf 13892706439) (lf 15906250925) (lf 50583239802900) (lf 3211553)) (node (lf 118207768879251) (lf 34088551858198) (lf 15101321435) (lf 3260781)) (node (lf 14966595735) (lf 680003) (lf 15638249640) (lf 1335348))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 26940786663461) (lf 4058707078566841466894) (lf 69827176546398)) (node (lf 1812111379) (lf 16040468655) (lf 122060220711062) (lf 3244331)) (node (lf 13745439023113) (lf 8254890043) (lf 53332690051153) (lf 83572547584016)) (node (lf 2214830105) (lf 1630279) (lf 132507057627309) (lf 11274715176))) (node (node (node (lf 22541666164741) (lf 15435915366) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289417) (lf 6510223437) (lf 3187075)) (node (lf 46731190509587) (lf 3288670225) (lf 1810525) (lf 3342661)) (node (lf 1270046982634954770) (lf 12685107357) (lf 9445746397716005126304) (lf 85772107743256)) (node (lf 123705863938201) (lf 4765294601) (lf 140203907735783) (lf 688180)))) (node (node (node (node (lf 9518817198302440767492) (lf 688195) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274414894044026257412) (lf 1794255) (lf 62129789599792)) (node (lf 95117487743109) (lf 1053944579064430754) (lf 1080987069898670224) (lf 3211543)) (node (lf 47830433718291) (lf 33538661834789) (lf 53332690034775) (lf 3342685)) (node (lf 86322065875085) (lf 4228358177) (lf 60480052314150) (lf 10469531676))) (node (node (node (lf 4630683653) (lf 17046683715) (lf 4630683653) (lf 4630683653)) (lf 88859811120685952352403462) (lf 15906480269) (lf 67076786634802)) (node (lf 26939175837705) (lf 1433647) (lf 52232641470487) (lf 3195173)) (node (lf 100615582834823) (lf 105015642742935) (lf 140202833862863) (lf 3244399)) (node (lf 14966841499) (lf 1613893) (lf 909419) (lf 1597603))) (node (node (node (lf 13355786375) (lf 139652339056726) (lf 13355786375) (lf 13355786375)) (lf 26391030841380) (lf 14027448463) (lf 572024230268092478)) (node (lf 3422740499) (lf 16040583343) (lf 15034163352) (lf 3178801)) (node (lf 13745371906056) (lf 12819341499) (lf 53332622934096) (lf 9664102416)) (node (lf 2214797329) (lf 6912925767) (lf 69826572574823) (lf 11274977320))) (node (node (node (lf 1677860873) (lf 16107044971) (lf 1677860873) (lf 1677860873)) (lf 8560081976655523119240) (lf 53331750395921) (lf 3252619)) (node (lf 46731190542357) (lf 97318524493969) (lf 53332555767885) (lf 3342663)) (node (lf 10537361555) (lf 8523341883) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 319523) (lf 4698177544) (lf 140203907735727) (lf 15435874356)))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 1053962173398220994) (lf 141303419314353)) (node (lf 112710479093893) (lf 3288702989) (lf 5704933395) (lf 3326231)) (node (lf 47832446984211) (lf 32988906012692) (lf 69825498701903) (lf 3318163)) (node (lf 121506572181645) (lf 4161241136) (lf 131407143297191) (lf 123155772080156))) (node (node (node (lf 10000375941) (lf 819284) (lf 10000375941) (lf 10000375941)) (lf 100616656707719) (lf 6376005711) (lf 13946306040904549089338)) (node (lf 114910844559501) (lf 4228243495) (lf 47834259308566) (lf 3162407)) (node (lf 14429642899) (lf 101167352037526) (lf 14967070935) (lf 3342703)) (node (lf 855771900466610318) (lf 6778691653) (lf 1958123) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 15772418144) (lf 13355901063) (lf 13355901063)) (lf 101716168335525) (lf 16040714383) (lf 1153061708313116862)) (node (lf 10403094675) (lf 3288719401) (lf 8255152219) (lf 3309875)) (node (lf 119309428007063) (lf 4094124085) (lf 123710025179345) (lf 9664364560)) (node (lf 10625756950164750401552) (lf 56630687883271) (lf 69826572574767) (lf 126455112319016))) (node (node (node (lf 84122371432583) (lf 139654083887216) (lf 84122371432583) (lf 84122371432583)) (lf 483373) (lf 62128917192721) (lf 3326211)) (node (lf 29139004465157) (lf 132503030833321) (lf 12839366271999406669852) (lf 3260747)) (node (lf 120409073885339) (lf 69823216705591) (lf 59930162274341) (lf 117657945423896)) (node (lf 1368227) (lf 630851) (lf 9372026984762366017710) (lf 17046683700)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 7315529805) (lf 9445818464107209818288)) (node (lf 9731956871) (lf 7315234853) (lf 51132995625029) (lf 3277083)) (node (lf 10256777044238889312262) (lf 34638307680279) (lf 12913288357932669026382) (lf 3309923)) (node (lf 8117414157133615939732) (lf 4026925088) (lf 127558852591782) (lf 15771861020))) (node (node (node (lf 1543577607) (lf 16107044948) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 5302181903) (lf 69827243663455)) (node (lf 7674638256168252850312) (lf 7449600047) (lf 122060287959238) (lf 3309863)) (node (lf 14429905047) (lf 12416630936) (lf 17114587351) (lf 3219847)) (node (lf 999903581619536014) (lf 46734412128261) (lf 13429734148749316948012) (lf 1335403))) (node (node (node (lf 22541666164743) (lf 876644) (lf 22541666164743) (lf 22541666164743)) (lf 128104447402121) (lf 7583965263) (lf 141304358904033)) (node (lf 15944596496403) (lf 3288703017) (lf 4501428942933745877018) (lf 3350935)) (node (lf 7969714099905612644488) (lf 4094074909) (lf 141302345441441) (lf 126453501706256)) (node (lf 10805780625) (lf 127008023044231) (lf 110621361578709332567834702) (lf 139649252048936))) (node (node (lf 92918464454789) (lf 1417379) (lf 132505178595473) (lf 3326217)) (node (lf 83417800140907063963435012) (lf 1080961229026328744) (lf 15101305051) (lf 3211601)) (node (lf 18143888236565) (lf 140200551866551) (lf 55531914428452) (lf 10201423896)) (node (lf 29139809902597) (lf 745539) (lf 1974385) (lf 117659958689846))))) (node (node (node (node (node (lf 155655) (lf 15772074038) (lf 155655) (lf 155655)) (lf 55528894275589) (lf 1794253) (lf 62129789829200)) (node (lf 9887652997286160605188) (lf 1925295) (lf 1080987069898670284) (lf 3227925)) (node (lf 83572884127876) (lf 3959873587) (lf 15101304989) (lf 3244381)) (node (lf 51131384569877) (lf 17114325167) (lf 60480052543558) (lf 92369446043676))) (node (node (node (lf 2483101701) (lf 1925315) (lf 2483101701) (lf 2483101701)) (lf 88858040197222780681601030) (lf 14832771277) (lf 811091)) (node (lf 13892968591) (lf 12684992653) (lf 46734747664404) (lf 3293473)) (node (lf 10268893319) (lf 30239925518358) (lf 123710025162959) (lf 3309933)) (node (lf 10403111055) (lf 811075) (lf 16108036264) (lf 12215148598))) (node (node (node (lf 4765048839) (lf 14362173526) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 14027448519) (lf 69827176546366)) (node (lf 3422724115) (lf 12819226791) (lf 123709622509721) (lf 3260715)) (node (lf 18143619768329) (lf 4228341787) (lf 53332690051105) (lf 85771570872336)) (node (lf 53328528777241) (lf 5839118407) (lf 15906480301) (lf 100066832859176))) (node (node (node (lf 1677795333) (lf 15772467302) (lf 1677795333) (lf 1677795333)) (lf 128105521160329) (lf 7583965261) (lf 3195139)) (node (lf 46732801122323) (lf 7583703081) (lf 53332555817045) (lf 3211591)) (node (lf 1270064574820999186) (lf 12684992669) (lf 9445746397715736690848) (lf 10939990040)) (node (lf 123705863938193) (lf 5436399625) (lf 132507192058063) (lf 14362001460)))) (node (node (node (node (lf 1106053) (lf 1597524) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 1925327) (lf 62129655382064)) (node (lf 95118293082253) (lf 1417261) (lf 1080987069898653840) (lf 3227927)) (node (lf 30238247673863) (lf 29140480991253) (lf 69825498701915) (lf 3211615)) (node (lf 103914386186389) (lf 4228259873) (lf 495452590436827174) (lf 13087506460))) (node (node (node (lf 4630814725) (lf 17047249022) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 8707854109071898083468) (lf 8523833435)) (node (lf 2951695242168969052168) (lf 3288719399) (lf 52232641372183) (lf 3227941)) (node (lf 118207768879239) (lf 855785096552431766) (lf 15101321423) (lf 3260783)) (node (lf 12819030159) (lf 5704884293) (lf 876643) (lf 688163))) (node (node (node (lf 11208351879) (lf 15033204832) (lf 11208351879) (lf 11208351879)) (lf 22542538801160) (lf 14966972615) (lf 140754603065566)) (node (lf 5570224147) (lf 16040452239) (lf 1794139) (lf 3211569)) (node (lf 17593863946248) (lf 12819325083) (lf 53332622934048) (lf 100065222246416)) (node (lf 53328528744465) (lf 5839052807) (lf 62129856897103) (lf 117659019165736))) (node (node (node (lf 2751602697) (lf 16108052592) (lf 2751602697) (lf 2751602697)) (lf 8560118005452542083208) (lf 7584096337) (lf 3260675)) (node (lf 29138736029701) (lf 132503030849705) (lf 53332555767837) (lf 3162443)) (node (lf 12550643867) (lf 4228309039) (lf 59930162520133) (lf 10201096216)) (node (lf 417827) (lf 5369282568) (lf 140203773452495) (lf 876596)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 25841275035655) (lf 1679437) (lf 9445818464107210014928)) (node (lf 112711552966797) (lf 7315267629) (lf 6107619411) (lf 3162395)) (node (lf 47832446984199) (lf 29140413874196) (lf 69825364451415) (lf 3342687)) (node (lf 121508719730829) (lf 4161241120) (lf 130857454854342) (lf 10469802012))) (node (node (node (lf 13221666949) (lf 15435874388) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 7449747535) (lf 2105565)) (node (lf 6493974569610265067656) (lf 3154436111) (lf 51682885550102) (lf 3211559)) (node (lf 118209782145171) (lf 104465886920854) (lf 17114587355) (lf 3252619)) (node (lf 999887088542466190) (lf 5704818693) (lf 1941613) (lf 819235))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 128104984289447) (lf 8781650092566125265038) (lf 140203706269886)) (node (lf 10403111059) (lf 62125695688745) (lf 6376087635) (lf 3277117)) (node (lf 119307280490633) (lf 4094124061) (lf 141302345490649) (lf 117657408552976)) (node (lf 10805813401) (lf 98531217821735768159698950) (lf 69826438291535) (lf 11275165736))) (node (node (lf 92918464454791) (lf 876603) (lf 101553901350691461298487312) (lf 3350935)) (node (lf 46731190509573) (lf 132503030833297) (lf 12839366271999406604316) (lf 3293515)) (node (lf 14698373275) (lf 69823216672815) (lf 59380406698052) (lf 123155503644696)) (node (lf 1351717) (lf 745549) (lf 8855513644349823500462) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 56627600613383) (lf 6241755205) (lf 9445818464106941382832)) (node (lf 11745239183) (lf 7315365933) (lf 51132995624981) (lf 3293467)) (node (lf 10256777044238822162438) (lf 30239992635415) (lf 12913288357382577635406) (lf 3342691)) (node (lf 8117414157133615939724) (lf 1597507) (lf 1071984270166769830) (lf 131951865233436))) (node (node (node (lf 2617319431) (lf 17046683732) (lf 2617319431) (lf 2617319431)) (lf 8486285992611741450374) (lf 7449862223) (lf 69827243663423)) (node (lf 7674638256168252833928) (lf 4058562945784431820814) (lf 999917878962077846) (lf 3326247)) (node (lf 118209782145159) (lf 12416516248) (lf 17114587343) (lf 3277179)) (node (lf 999903581216882830) (lf 55531042021381) (lf 13429720636300764741676) (lf 1925283))) (node (node (node (lf 1677795335) (lf 1925220) (lf 1677795335) (lf 1677795335)) (lf 128104984289445) (lf 5436465169) (lf 17248952545)) (node (lf 29138736029715) (lf 62125695672361) (lf 14967087323) (lf 3178821)) (node (lf 7969822190145161576596) (lf 4094009373) (lf 9445746397716005191888) (lf 15771762704)) (node (lf 15100813465) (lf 963883583311200390) (lf 110620845065368920025317422) (lf 12214255668))) (node (node (lf 92919001325701) (lf 1532077) (lf 132506252353741) (lf 3178765)) (node (lf 83418980732527781374738436) (lf 1080961229026328720) (lf 123709890977949) (lf 3293521)) (node (lf 51131384569883) (lf 17114325179) (lf 59380406452260) (lf 15771828248)) (node (lf 55528894308389) (lf 876635) (lf 62129856946257) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c231ac5b10c69 0x14442584877879a 0x1244259487987a6 0x21f631184a290f7) (w 0x115a43fc6230c91 0xb1429781bd00aa 0x3cc18a48818582 0x12f2442c3011107)) (q (w 0x3cc0a548878a72 0xddc10a83229113 0x1aac362820b04f2 0x198c33586650cda) (w 0xb3c054488b801a 0x223e089814a911b 0xc92448c5cd0c8d 0x225632488938c4a))) (q (q (w 0xc9244bc62b0965 0x124425248998602 0x227609584c09137 0x227e09081270041) (w 0x58235dc7310d75 0x15ac2c348a183be 0x229639e86f09147 0x1c9638487310e49)) (q (w 0xcba453c53d0981 0x189c2be48a9870a 0x22b61c283329157 0x1912457c52b0981) (w 0x22ce25888b18c46 0x16245ac3710c91 0x1cf434c48b78472 0x46245cc70f0d33)))) (q (q (q (w 0x1a3408d48bb8d1a 0xaec15b8322917b 0x22fe0eb81b6856f 0x12fa460c301062d) (w 0x19cc34948c38a7a 0x1b2438a86f68ce7 0xcd2349c2790802 0x110c45948c5846a)) (q (w 0xda4199443d887a 0x9e433b86ca8887 0x22ce314857c8d97 0x2272463c3690735) (w 0x75c0ae489d8a7a 0x1a3e39b868e9193 0x232e3e283390fbd 0x23363c383390f15))) (q (q (w 0x18e234ac6770d29 0x234628488cf8b82 0x18e21bec37d0519 0x124425348d38b6e) (w 0x235e29584be91ab 0x157a46cc62f0c91 0x18ac25348db8a06 0x1b26364827891bb)) (q (w 0x159a46fc5070ad1 0x192a470c1df0a62 0x5cc27148e38b9a 0x239643f84b282e7) (w 0x4ac3d98813113d 0x203c3d8889e91cf 0x7d419a87a6913f 0x23ae1b8832291d3))))) (q (q (q (q (w 0x58a476c1ff0625 0x13842a048ef820a 0x13860de81b5089e 0x1caa478c62b0629) (w 0x23ce2ef8401114a 0x23d647586251169 0x19aa47bc06f0e89 0x3436288f98e6e)) (q (w 0x3447c86f291f7 0x19a445d48f98802 0xc4a334c00d0cce 0x144c25848fd8602) (w 0x24061da84a291ff 0x240e0b8850109c5 0xc8a482c3710735 0xc0419149078c52))) (q (q (w 0xd941b3828c9213 0x10ba485c1a106cb 0x15f2486c5c7006e 0xd3c1c4490f83fe) (w 0x19d2488c1bd036e 0x189c2bb46758cee 0xfaa489c4a30cef 0x7fc1264915876a)) (q (w 0x246624884b0922f 0x129248dc3711211 0xc5a48ec4ef01f2 0x11bc2a8491f83ee) (w 0x248e29e864e9243 0x154a492c1d10a9d 0x24a60e8892788de 0x2f2495c3850ca1)))) (q (q (q (w 0x113c1ef492d83b2 0x1c423783ee925f 0x24ce29a84c09263 0x12a249ac07107dd) (w 0x3b43c44937876a 0x24ee49b88009273 0x19ae336866b0019 0x19b618b862b0949)) (q (w 0x6e249ec1d102a1 0xed41f6493f82de 0x1fac4a1c0711283 0x251e28584c0928b) (w 0x1faa4a4c07107d9 0x1b2c39a494b876a 0x253e084814a929b 0xf0a4a8c3b51001))) (q (q (w 0x11c43a640398072 0x25561b4864692a7 0x23024abc16f033d 0x23ec13c495981e6) (w 0x256e312831491f7 0x9e24aec46f07d5 0x1bcc20046c58d8a 0x257e0b884e28de7)) (q (w 0x11bc48a49618a6e 0x259608484c092c7 0x245a4b3c4ef0951 0x3cc18b496985ce) (w 0x24e6079893892d7 0xd424b6c08b0341 0x1894324435182de 0x128a4b8c8eb12df)))))) (q (q (q (q (q (w 0x198c006497389da 0x7440a746638cca 0x25d627784a48ccb 0x153a4bbc07102a1) (w 0x44c25a497989de 0x25f608484b692f7 0x142c4bfc3850cad 0x260e087814e9303)) (q (w 0x1e2a4c2c3e90aa1 0xeac1ef498789de 0x177c1b6894c87bf 0x25363228649057a) (w 0xc9a4c4c06702a1 0x7fc127498b8602 0x263e3018550931b 0x53a4c8c62b0969))) (q (q (w 0x3bc0a8499380e2 0x265e02b83de932b 0x1a5a4ccc08f0175 0xbdc05d46978e76) (w 0x2676038898c9337 0x121a4cfc16d01b1 0x78c05b80bd0122 0x268e0ee80bc9343)) (q (w 0x2e24d2c12902b5 0x5b40da49a780f6 0x26ae07c83149353 0x24ba4d6c0d5036d) (w 0xe7225dc3ab0976 0x11bc2a6492f85ca 0x1004452870e935f 0x269a4d8c51f114b)))) (q (q (q (w 0x42425a49a78116 0x26d623885529367 0x22b24dbc2e90739 0x175432249b98252) (w 0x26f618088ec9377 0x193a4dfc49112f5 0x14ac2b049c18a52 0x271631184a69387)) (q (w 0x15824e3c4910969 0x1c40a649c9888e 0xc5c31485789397 0x273e0388250939b) (w 0x19362c386210c99 0x12d44e8c6270b0d 0x275604f80bc93a7 0x6824ebc5cd0c89))) (q (q (w 0x17c414649d9811e 0x277609b84c293b7 0x16224efc5310ca5 0x15c19a49e18ad6) (w 0x11442fc49e380aa 0x175c2ec869293cb 0x27a6313858a93cf 0x161a025c04b02c1)) (q (w 0x252c25349eb8c42 0x159a4f7c49113db 0x4c447449f18a56 0x11e4293856691d3) (w 0x27d61e285a093e7 0x172c32749f78b96 0x130c2c9833493f3 0x584019815e93f7))))) (q (q (q (q (w 0x27fe23983f093fb 0x1672500c09f05a1 0x8ec1984a03878a 0x281e4f484b4940b) (w 0x672504c3cd096d 0x173441b4a0b82de 0xf3425a4a0d907a 0x28462148568941f)) (q (w 0x12fa33ac6750019 0x1bc1f84a138a52 0x285e1e6858c942b 0xdf250cc09f0379) (w 0x1734306437d8706 0x14a42604a1b88e6 0x287e1b4832e943b 0x17343044a218426))) (q (q (w 0x28962e586569447 0xb943b04a2786d2 0xda41984a2985ce 0xcbc16481bc9457) (w 0x11cc3074a2d8702 0x28c61be8332945f 0xf34519c56b0b15 0x28de2398744946b)) (q (w 0x194a474c31b11d1 0xdfc3294a3986d2 0x11544464a3b851a 0x17ee2da85fa911b) (w 0x17d22fbc5b50bed 0xeac1f045f58b6a 0xf0e1d483c287c3 0x8fa120c1f50481)))) (q (q (q (w 0x16d42fc423f83ea 0x17262d985c88bf3 0xe2108c1f30421 0x16d44f240398752) (w 0x16fe2d585be8753 0x8aa2dec5ab0b79 0x7b4113422b83da 0x8b60f6822c844f)) (q (w 0xc2a0f6c1ed0451 0xe9424d41ef83de 0xc2e1d083c08453 0x8221e0c3a307ad) (w 0x16b42f0420983d6 0x126e2d685e287af 0x177a2eec5ad0bb9 0x16bc2b645df8b5a))) (q (q (w 0x82e0f5820a8adb 0x269a106c1eb0419 0x146421e45e183c6 0x178e2d689e6887b) (w 0x222a161c2c31101 0x19c4006488183d6 0x199e333800c8ce3 0x9e2006c66f0019)) (q (w 0x1b0c13c466f8d82 0x9e636382788d83 0x7ba361c6d303dd 0x1bbc20041ef8daa) (w 0x1b4e37884008d8f 0x100236ac6f50801 0x1be420046ef8dee 0x8a638082288803))))))) (q (q (q (q (q (q (w 0x15b2378c71b0ad9 0x1c742b646f58e3e 0x15b638c856c8def 0x18d237cc73f0c69) (w 0x1d0431a47018e86 0x18d639c86348e33 0x19ba35ac73b0d69 0x1cec363466f8e76)) (q (w 0x15b639d856c8d8f 0x1ab231ac73b0c69 0x1cf438246ad8e7a 0x199e39e86668e0b) (w 0x1b4a360c73d0d81 0x1cdc34346d38e7a 0x1abe39b86ae8d0f 0x1b8235cc7370d71))) (q (q (w 0x1cdc37446e18e6e 0x1bc639b86f08dd3 0x19ea38dc7310e5d 0x1cc4006467b8e62) (w 0x9e63988278801b 0x1a7a36ac7310da9 0x1c54353469f8e2a 0x1b8e38a86e28d4f)) (q (w 0x1bfa375c7150dd5 0x1c5438546ff8e2a 0x1c4e38a87128e17 0x1bba338c7150ce1) (w 0x1b7436d46ef8e2a 0x1ace36e86b28db7 0x1afa350c6dd0d41 0x1b7433e46bf8dba)))) (q (q (q (w 0x1a2e36e868a8cfb 0x1aa236cc6dd0db1 0x209c01046a98dba 0x102e20580208dbb) (w 0x8238ac8250041 0xeac010439f873e 0x101620280208757 0x82208c4110041)) (q (w 0x206c010471d8f96 0x1cbe40780208e3f 0x82398c82f0041 0x204c01047379056) (w 0x1cee3fc80208e73 0x8239ec81f0041 0x205c010473f8ee2 0x1d0e3f180208e83))) (q (q (w 0x823a9c7530041 0x7c20a40218f1e 0x1dc63d68414803f 0x105200ac0150829) (w 0x1efc3b8401b8036 0x1b763df86dc882b 0xe7a38ac7bd0e29 0x7c437a439f8f56)) (q (w 0x1bde0f886f68deb 0x1bc22b6c1f10ad9 0x1e8c38e46f183e2 0x1c7e3dc871e8e3b) (w 0x1cc2397c7b10e5d 0x1f0439b47318f86 0x1ce63d987388e6f 0x1cf239dc7a70e75))))) (q (q (q (q (w 0x1d9c39f473d8f76 0x1d063da87408e7f 0x1d4a3a1c7a50e85 0x1e1401047498e92) (w 0x1d4e31483168043 0x15fa3b8c1ff1399 0x22cc189478f83fe 0x23ea3e5c1ff0f5b)) (q (w 0x7f43f1c3050606 0xe723fcc319062a 0x8dc2ce480f86ba 0x205e18083149027) (w 0x1fb240dc0f9094d 0xf3c335481f879a 0x209625984b70932 0x209e3f985cd0fd9))) (q (q (w 0xe6a415c3b510c5 0x48c38e482f85d2 0x8dc2cc488b825a 0x273631888b4934f) (w 0x2da4f2c1090985 0x183a4f3c2c10596 0xb9c1ce4a3d88de 0x125424988f8947f)) (q (w 0x290623783f091f3 0x1312521c46b0aa5 0x237418a4a458a16 0x86410f88fa948f) (w 0x292e085866a9493 0x2362526c509033d 0x11ac2004a4f8a1e 0x18fc3164a5188c2)))) (q (q (q (w 0x294e06581668c7f 0x54252ac5b90c0d 0x8744f04a5781d2 0x34348811e94b3) (w 0x2976190825094b7 0x172c52fc50b0c9d 0x16ac2d6860894c3 0x240e29a890294c7)) (q (w 0xc92532c4e70801 0x1c9c2df4a678286 0xc241924a698dde 0x129a536c10b14d7) (w 0x139c2514a6f81b6 0x29ce287854e94e3 0x14f43294a7589ce 0x29e627288d294ef))) (q (q (w 0xc9253dc5730c59 0x14f432b4a7d8c56 0xd8c13c86d694ff 0x290e2768a428daf) (w 0x29ca344c00d0d11 0x8742c54a7389d2 0x2a0e06e86709503 0x2a162b585cd0b0d)) (q (w 0x2a1e12985750c1d 0xc8a544c08b017d 0x13b43494a8b8c4a 0x19242a685d30c62) (w 0xfc2546ca4f0c96 0xc9a547c071076a 0x6c3984a918436 0x2da549c873002a)))))) (q (q (q (q (q (w 0x2a5e04e8a95811e 0x191a525c10f1495 0x128a54cc2b10566 0x192a54dc3a50742) (w 0x16f254ec2b10566 0x107454fc6c70e42 0x244a550c5ab052e 0x16ac54f4aa3876a)) (q (w 0x2a961e283ee953f 0x2a62553c297153d 0x2a2e15882af1516 0x15fa554c66f0d99) (w 0x1b1c37d4aab805a 0x2ab614b85bc8df7 0x193a500c3811401 0xe143294aaf8cb2))) (q (q (w 0xe8c1d089489563 0x2ad62d785789567 0x162a55bc6590ca5 0xabc1944ab98c52) (w 0xac41914abb8562 0x2afe1dd8912957b 0x162a080c6890201 0xabc4f04689808a)) (q (w 0x3c40a84ac18566 0x15ac2bc4ac380ca 0x12a41dd88f8958b 0x161a563ca9b094a) (w 0x1a22564c439087e 0xe1453b46898086 0x2b362b585769597 0x15fa555c2011555)))) (q (q (q (w 0x13e2567c41f0846 0x19ac38480e101ba 0x1ca2568c6f30daa 0x2b4e2d58aad0d96) (w 0x2b562d885ad0c89 0x2b5e1b686310c91 0x15da56cc6290aed 0x15ac3444adb8846)) (q (w 0x2b7e32c8a7695bb 0x14542a884370c89 0x2ad62d58ab495c3 0x59a571c53d1015) (w 0x1744c14ae58d32 0x2ba6015824e95cf 0x2bae07080cf0949 0x5400f801b0e3d))) (q (q (w 0x2bbe2f2865695db 0xcda578c0db0339 0x142c25f4af3827a 0x106420e891295eb) (w 0x2bd61e28af495ef 0x192257cc72d0bbd 0x16bc2bb4afb8a2a 0x18c43234afd8b56)) (q (w 0x62e0b5818a95ff 0x2ea580c5eb0c9d 0x84c19b4b038326 0x2c1e39a85de960b) (w 0x2c2604785c30555 0x2c2e1e086e90de5 0x2c3616a82dd0d91 0x1ce2587c3730735))))) (q (q (q (q (w 0x212400f80150036 0x2c4e1be86529623 0x128a58acad70d25 0xee41f64b178926) (w 0x2c6e10e824e9633 0x15ac52c843b0b15 0xda443f4b1d843a 0x2c8621a854e963f)) (q (w 0x193a455c8ab0945 0x143c3774b238bca 0x143c3794b258a2a 0x124c5384b278a2a) (w 0x21cc00f8a9294e3 0x2ca629e883e9527 0x20b2595c5cb0c95 0x4f44564b2d8a7a))) (q (q (w 0x2cc61098334965f 0x154a599c447090d 0x1542236c4ed08da 0xf142624b3588e2) (w 0x7c00d8736966f 0xdc444a4b3990de 0x2cee28481a0912b 0x194c32782cd0bed)) (q (w 0x2cfe04881a0967b 0xbc45a0c09f0175 0x2d161c386509687 0xe045024b478bda) (w 0x2d2604e80b6940b 0x116c1f584390aa1 0x2d36560839a9697 0xfaa5a7ca9b1019)))) (q (q (q (w 0x15425a8c3a30742 0x2c842a94b539592 0x2aa655482ea9643 0x2d561b782210645) (w 0x292c5abc225064d 0x2d6636486c50ce2 0x2d6e21b84330b0d 0xf141f54b5396a6)) (q (w 0xe841d3857696bb 0x2d8639583d696bf 0xc605e80310175 0x12f25b1c2e10739) (w 0xa741044b658a66 0x164422883e096cf 0x12ee02a84ba96d3 0x25e25b5c1cf1669))) (q (q (w 0xba45174b6d8396 0x149c02683e0945f 0x22ba5b7c4c10986 0x1302457c4c70256) (w 0x4c42614b718262 0x130422783e096e7 0x49c0b04b758986 0x161a5bbc07503ba)) (q (w 0x2fa5bcc5cf0792 0x18c43494b7b811e 0x192c324843b0baa 0x27a443b4b7d8962) (w 0x424197821313d3 0x56a5bfca0906d2 0x19125c0c10500f6 0xa7454f4b838ba6)))))))) (q (q (q (q (q (q (q (w 0x4340888674970b 0x2e1e3798401104a 0x174c1e3843d0889 0x11161da857c887b) (w 0x1b44ff4b898ad6 0x2e2e174860c93ff 0x66a33bc677094d 0x153a0d2c1a50352)) (q (w 0x135c25241a98a1a 0xe8c4bd44d789a2 0x3cc2534b8d874a 0x52a5c7c3a1074a) (w 0x1fc4774b91838a 0x259e07689669727 0x52a5cac0eb0295 0xe8c1f64b9783a2))) (q (q (w 0xc043164b998742 0x6f25cdc3a7074a 0x25725cec655059e 0x1be24aec3a10746) (w 0xdac1488b9f84f2 0xc4c1ce836f06e2 0x1ea41ae81cb072e 0x2e8618083fd1042)) (q (w 0x15925d1c45916a1 0x2e9e32f8ba5890a 0xe940b8881b0f19 0x2ea640687e10742) (w 0xf5c2c78aef1039 0xe9c1fc83a31052 0x27c485458f905a 0x242e41187ab0116)))) (q (q (q (w 0x26ca5d5c95d1051 0xe724d9c3a50746 0x3f42c782e306b6 0x1be4342871b04f2) (w 0xc74190862d0c6a 0x12d427785470a16 0x203446a8b4f1232 0xda41b7837106d6)) (q (w 0x20843d483a50746 0xe9c1d0800b000a 0x6f22c7c14107fa 0xa3400a8387014e) (w 0xe7c0d08093012a 0x5bc0eb816d06a6 0x142c084878d072e 0x13942778547105a))) (q (q (w 0x2d3c47f8919096a 0xe8c40688d501b6 0xe841d288230f56 0x2563fb8ba90b1e) (w 0xd5431682af173d 0x18ec3f083011212 0xe9c41087a9074a 0xe6c1cb829307fa)) (q (w 0x46c34786c4814f 0x20843d4889906aa 0x2a2c3f0800b0012 0x5041cb839b0526) (w 0x163c053882c8b1f 0xd9417880b6814f 0x139441481a11216 0x22c03d8b4f12ba))))) (q (q (q (q (w 0x1d440b6839f020a 0x7040e581d30f1a 0x2eaa2c7c8230f56 0xdc44168b2d156e) (w 0x20542c780a706d2 0x1fdc40a80951022 0x29e29389c8812b 0x163e1d283a30969)) (q (w 0xe841d1805b07d9 0x19ec23980728c6b 0x13dc32f87091052 0xff41fa8009000a) (w 0x1f8440d867b8a86 0x1a3e0a083a1074a 0x1e3238dc65b1059 0xe540c1835312da))) (q (q (w 0x197c41482e70736 0x1bc3a8871b06e2 0xe8c1f68b510d1e 0xfaa38dc7f70742) (w 0x2d3c38d856508b2 0x142c1d083a311aa 0x203446a80db101a 0xe841d283a30962)) (q (w 0x254457881103be 0x18b438987188e37 0xdc41b5831d0a3a 0x2d3c0c38183072e) (w 0xe841d283f911aa 0x12c440683fd074e 0x150c1d283a3063b 0x1c6c1cf816d0f1a)))) (q (q (q (w 0x25445788110b1e 0x13945a740958fee 0x17ac296865487f3 0x7c00a839e8e37) (w 0x2561fc80949217 0x27261d383a1121d 0x1952596ca331039 0x14fc32a4b9f8a62)) (q (w 0x2e3c3f04ba98bd6 0x2ebe3b78bad901a 0x113c2614095812a 0x2040ad444f8982) (w 0x7442a94bb183ba 0x2ed6172839a9767 0x191a5dbc34f0ca5 0x1542604bb986e2))) (q (q (w 0x76c2b14bbb897a 0x2efe1b88324977b 0x2e343b74bc18602 0x2f1609381bc9787) (w 0x20a417c809d1345 0x1164238846f0ea2 0x36c18a49a380f2 0x2f261ae8314978f)) (q (w 0x2d425e5c3db0989 0x20644e487c91346 0x15324d1c0950fc2 0x268c5d74bcd88b2) (w 0xe8c18e858e9347 0x268c3fb878d074a 0x142c5d18564863b 0x141c1d283a30962)))))) (q (q (q (q (q (w 0x268c40a831d03ca 0xb0e16180bc979f 0x7b41888a8b0729 0x20644e48a850afa) (w 0x1ad434580fd1212 0x2d3c27b87030e1a 0x2354416882906e2 0xe8c5e7865b0cbe)) (q (w 0xe840058009000a 0x1fdc1fe83f5074e 0xc740bd89a3102a 0x1fdc5e1880d0282) (w 0x2e2958bba8013 0x2a18eca110c71 0x244088baf098e 0x264d18815012a))) (q (q (w 0x1a3c005c2430675 0x16c0ef815b0aca 0x36c285810908b2 0x24642c78b5107da) (w 0xe941d18b4f094e 0x203426388110742 0x2565d6876f07f2 0x5421fac0db11a9)) (q (w 0x197c2b4406b80d6 0x208c00d890a87fb 0x242e29084e28d1f 0x29ba4d1c05b02b9) (w 0x284640683a1074a 0x1e340f28ba307f9 0x2d3c25384e501f2 0xe841d28b8f0ede)))) (q (q (q (w 0xff604a880d0fc2 0x204429085270d1d 0x2e8c2b0850b0962 0xe52347c3a50746) (w 0xba44168a6f86e2 0x2442b087510a62 0x6741a9868f0856 0x3e43c681e50336)) (q (w 0x1dbc5a784a709ca 0x241d083a5171e 0x254508880d0fc2 0x2561fe88290fee) (w 0x15821fec091033d 0x2f02347c50503b6 0x11cc30647518226 0xe8c2c34a1185d2))) (q (q (w 0x18325d1c5cd074e 0x4241924bc385ce 0x120c04880be979f 0x2d1e32c8b4697a3) (w 0x1ea641087a91551 0xe5a554c2430b49 0x4ac0ae4bd38396 0x2f5e1f084bc97ab)) (q (w 0xd925afc5b716bd 0xd4c4d5878d168e 0x1eac32c8639101a 0x1fdc18083f91046) (w 0x129c0eb8af0968f 0xe945cd8ba10f1a 0x25440a80090742 0x1fdc1fc8bad0ede))))) (q (q (q (q (w 0xa443d44009901a 0xe5418989c903a6 0x18c41b282ad072e 0x1eac4d58b9b0f1a) (w 0xc0404a88151046 0x2d1c41683710bfa 0x241a987f716be 0x25440a8bab101a)) (q (w 0x247a004c8190fc2 0x16dc307409581b6 0x1ea61c2833687f3 0x2cb23fbc2b907ad) (w 0x1f24109891f846e 0x4243f089c91152 0xe8c47f84b5105a 0x2bc640c8009074a))) (q (q (w 0x1f22596c30f0c59 0x2d1e19c87e11392 0x2bc640c800915e2 0x1f825a3cb470011) (w 0x247c3e44b5f9392 0x84c00483a316be 0x240988009066a 0x20645788811168e)) (q (w 0x2bc602b83e0923f 0x94a5a3c1310665 0x22bc40a4b5f85ca 0xce44504b9b923e) (w 0x2431a89c90f92 0x26cc40c891f102a 0x159231acb9b1022 0x11643c6867b03ca)))) (q (q (q (w 0x2d4427280f90a16 0x129c4e484b107da 0xe841d283a3169e 0x203426388110282) (w 0x206448f88150c6a 0x19ee11b83348c6b 0x2dca31ac6350fc1 0x110c1cb478d809a)) (q (w 0x22862968b009033 0x287248fc3490729 0x1ae411649b3898e 0x11dc37f86bc9603) (w 0x1dbc5c7880c969f 0xa742de4b518c6a 0x2e8631a8bae9737 0x2ace31a8ab30edd))) (q (q (w 0xc9a5d5c0f3111d 0x7c3974bad912e 0x2ebe41d801b002a 0x22de1ee809d116d) (w 0x2f6608181050e5d 0x2f6e28280910335 0xc9c1b580c311f5 0x17e25eec32316aa)) (q (w 0xbbc30c42c5858a 0x17e631c83650bd2 0x2f7e21184d10801 0x1a4a2cfc5e50b3d) (w 0x89a5f0c37506ee 0x2f8e2c3858b0572 0x2f9607380fb0ce9 0x5400d801f0e7d))))))) (q (q (q (q (q (q (w 0x7fc2df4be78efe 0x26b606989ac97d3 0x277a485c4fd1215 0xdf43284beb8cb6) (w 0x44c44b832497db 0x2fbe1a6828c912f 0x2ce643780151671 0x23223f1c7e30629)) (q (w 0x13240af48c9824e 0x2fce1f1854c97e3 0xc04182802f0cd1 0x19a625083150632) (w 0x2fd609884c7097d 0x1abc08b8a910415 0x2fde36486c50ce2 0x17da5fcc4d90e01))) (q (q (w 0x12d25fdc2cf08aa 0x2ff608b8327008e 0x23961b8851311c9 0x12da5ffc6ef0e31) (w 0x4fc4624c01878a 0x7c40f58444918b 0x7c609e833483d7 0x300e32b850b0965)) (q (w 0x29da458c8b10965 0x17943284a7786d2 0x22de03b88b6980b 0x29fa603c46f0c19) (w 0x1e40ad4c098b96 0x7ac3db4c0b825a 0x1ede1a988d283d7 0xaa621682a90b91)))) (q (q (q (w 0x2752216c4c902b9 0x11242b445c985da 0x24962898924981b 0x2b84219862311fd) (w 0x108c20d860e981f 0x304e0e8839c9823 0x29e20f5c1eb0f5d 0x170c31c47af86a6)) (q (w 0x8dc19c833494f3 0xc76281831c982b 0x305e0f484850acd 0x30662e585b70c2d) (w 0x1bda31ac6350edd 0xe9c37846f7874e 0x1bd61d386f48de3 0x18d21d3c3a70ad9))) (q (q (w 0x2e3c31a456d971a 0x2e3632c8c048edf 0x2f6a45bc13b116d 0x16ac5ef4b8f83ce) (w 0x2f7e19c8c0a97b7 0x29a2302c6051541 0xa645f44a698b56 0x10f628c843c9543)) (q (w 0x12322fcc5a30bf1 0x2bda246c48f0806 0x117421e448f8836 0x2bde0ff88c0887b) (w 0x23e45f28a650945 0xfb4232845b00c2 0x29960f580fb07d6 0x2fa627384ed0801))))) (q (q (q (q (w 0x2a0a602c56b121d 0x23da541c1eb01d2 0x2cb425348f780e2 0xfc54f88f90c5e) (w 0xfb420e829d004e 0x15f45428a3307d6 0x2a160f5856b0aee 0x1f2c48087af0f1d)) (q (w 0xaa615481a08f5f 0x1a2447d4b2d8c72 0xc4c15883410186 0x2424193824d062e) (w 0x23ee0f5821d0602 0x23ec12682930625 0xc5a47dc21d0602 0x2418088fb004a))) (q (q (w 0xf942be48fb8636 0x29642d688fa9817 0x306e2b5821d049e 0xc5a60ec6f50c59) (w 0x12444804c1f840e 0x308e32d864e9843 0xc9a5d2c65d1749 0x11641f74c25843a)) (q (w 0x129c5f28be8984f 0x12d2614c1eb1202 0x30ae1e68499021a 0x1f8a616c4cb0ac5) (w 0xc5410286251376 0xc8a4ddc1eb0632 0x1622617c3410686 0xacc1588907920e)))) (q (q (q (w 0x30ce1e685869863 0x44c0a64c358ad6 0x2bb642f8aec986f 0x30e629484c7182d) (w 0xce409888e91461 0x1e411a826e9877 0x1b4c387851c987b 0x31064168871187f)) (q (w 0xec4621c5b90aed 0x75c0bc4c458c4e 0xc9a0bcc1bd037e 0x126a0dfc1150612) (w 0x1a1407e4c478572 0x832624c1eb0cc6 0x1aac1064c4b8522 0x11bc2388760989b))) (q (q (w 0x31462f88656989f 0x276e2d085b513b5 0x189c2be8b9b0aed 0x303660685629737) (w 0x44c08a81171891 0x315629484c498a7 0x315e23f85050ac9 0x316615782b90c19)) (q (w 0x29a262dc6231705 0x3176303860d052e 0x1abc335805d0415 0x7345b14c5f83d6) (w 0xb2c1538bee96c7 0x6e445f819b033a 0xc8c021811a854f 0x15c25f42cb864a)))))) (q (q (q (q (q (w 0x16ec3494bef80a6 0x7ac2be85790842 0x18bc28b864498c3 0x31960f081b698c7) (w 0x1a4a633c8930c8d 0x31a60f585170a32 0x52441c3031105 0x2ac2635c48108f6)) (q (w 0x106c2a74c6d8cb6 0x7ac4a64c6f8aa2 0x178e0f585e2929b 0x1fe2546c1eb1519) (w 0x7ac52447f983d6 0x198e0f586629493 0x199a006c1eb0019 0x7ac47c466783d6))) (q (q (w 0x19d60f5867491f3 0x19c2335c1eb0cd5 0x7ac364467183d6 0x1b2e0f586ca8d93) (w 0x19ba362c1eb0d89 0x7ac360466f83d6 0x9e60f582788d83 0x2b1a412c1eb1049)) (q (w 0x7ac52d4ac783d6 0x2c560f58b1494b7 0x2c32349c1eb0d25 0x7ac36b4b0d83d6) (w 0x2b460f58ad08daf 0x2b4a080c1eb0201 0x7ac5254ad383d6 0x2d660f58b589497)))) (q (q (q (w 0x2e1a5bec1eb16f9 0x7ac5ee4b8783d6 0x2f860f58be097bb 0x1f8a334c1eb0cd1) (w 0x7ac5f247e383d6 0x7ae0f58bf697cb 0x21a25fbc3b10aed 0x7b2638c5d30bae)) (q (w 0x1c22639c6710d7a 0x19c43644c758daa 0x177c335872c98ef 0x21dc47f843b079e) (w 0x210c0ff87ce98f3 0x82c33886b098f7 0x1b1435c822698fb 0x2b1c26a8bfe98ff))) (q (q (w 0x144c3254bff8c5a 0x5400d87409903 0x1002641c855003e 0x14045f34c858cea) (w 0xdac5864c878a12 0x1622644c397073a 0x1302645c3270c52 0x7fc18b4c8d826e)) (q (w 0x28de51b8780991f 0x324607980eb0f21 0xc4c18a802b18f9 0x129c188857e9927) (w 0xf1c2584c95876a 0x2f9437a4c978a32 0x22ea64cc3cd079e 0xa443f148bb8cce))))) (q (q (q (q (w 0x54418c8111004e 0x8141894c9b8296 0x327e0618c48993b 0x3286288850d0de5) (w 0x26aa651c2b30bbd 0xebc64249ab86ba 0x27d610989f4994b 0x329e18081130649)) (q (w 0x1dfa654c2370b41 0x36c079810902be 0x1682655c89b10f6 0x84c2cc4cad8426) (w 0x16cc2728638995f 0x32ce02683de9963 0x91c0ad80db1181 0xc0419289090212))) (q (q (w 0x7fc1294cb580b6 0x166402b8596996f 0x278c2d040578b6a 0xcd24f1c5b5047a) (w 0x4b436e4cb98262 0x8744844cbb8246 0x32fe08b8c84997b 0x53252fca5f10e5)) (q (w 0x16d45cf4cc181e6 0x331610e82509987 0x166a663c1ff0631 0x16d42cb4cc9878a) (w 0x33364e787d89997 0x25f619b83c512f9 0x18ac4bd4ccf8b42 0x1bc65b4cd1864e)))) (q (q (q (w 0x104c207840915da 0x1bc6378862c99a7 0xcca66ac10502b5 0x4542594cbb9976) (w 0x14c027817899af 0x14c0254017802e 0x336609881608097 0x260266dc3b510bd)) (q (w 0x7fc42f49818b6a 0x93466fc7f119bb 0x84c3ec8ce185a6 0xeaa671c5b50b32) (w 0x78c0ae81050206 0xb4c40787f099cb 0x21542958c1699cf 0x185417d8ce70396))) (q (q (w 0xa1c14082fd19c6 0x339e65b87f0982f 0x305c3ce8ce500b6 0x1f6416987bf0262) (w 0xa1c140885f05f6 0xb4c6734c1787ba 0x305c3bf807110be 0x250c41d4c178fb2)) (q (w 0x1fc24a1c4c70efe 0x119422d88f91852 0xfb41f5806100d2 0x250c42a883b076a) (w 0x208c2d483c5182e 0x1fc24a1c85f0fb2 0x338260bc24d03fe 0x16d44a185a10426))))))))) (q (q (q (q (q (q (q (q (w 0x339c3ec49438fb2 0x22ec25a4ce190be 0x339e21a8c8499cb 0xfac061841b09a2) (w 0x129c25184b1096a 0x208c2d48491076a 0x3384034883b19d3 0x103c1e283df0076)) (q (w 0x212442f87d905a6 0x16841098c1699c3 0x16d44a18ce1182f 0x250e42f87d905a6) (w 0x217c16985b5182d 0x32b41284c178fb2 0x23ac61c887299c3 0x15f422d824710aa))) (q (q (w 0x16a4315862711f2 0x1a403083b51046 0x30e43d787f09873 0x1a42478ce91092) (w 0xfb41f5877f00c2 0xed460b83c51292 0x250c403861505f6 0xa0417e8ce310be)) (q (w 0xbee41d87d9050e 0xe6a02bc05707bd 0x2414403461585a6 0xbec1698599046e) (w 0x231c32b49438b6a 0x16d4169894310e6 0xf1466d83ea918f 0x231c2a485971287)))) (q (q (q (w 0xf1448a48c78b6a 0x11bc2da85a1182f 0x168c12b885f10de 0x215417d883b118e) (w 0x30e61da883a918f 0x33a61e28ce387d6 0xa2c3df828113b6 0x21bc237885f04ae)) (q (w 0x33ae42a82fb0b46 0x16ec3658be91075 0x301c30785d30baa 0x33ac4398ad70a9a) (w 0x168c42f886f08de 0xbec16988230b52 0x269a675c8c710aa 0x33ac2cc4ced8b6a))) (q (q (w 0x84c4b84cef8b6a 0x231c439837119de 0x33ac17d8ced100e 0x84c48487f0918f) (w 0x231c32b859906d2 0x16d46758ced100e 0x29f44bd48c785f6 0x32bc4844ceb8226)) (q (w 0x21ca677c5b5195f 0x16d41b483710cae 0x33c467787f099e3 0x56c1fa884899df) (w 0x51c2b0877f098e 0xed448a83ed08b2 0x1e7408485071076 0x704180835d064a))))) (q (q (q (q (w 0x16d42d083c50fe2 0x98c12b8265118e 0x33bc1ca885f0736 0xfd667882d305f6) (w 0x19ec1fa813d100d 0xfd44038ced04c6 0x278c1ef48c785f6 0x33b42d08263118e)) (q (w 0x16d41fa8807046e 0x20ea1fac2fb081e 0xf1428584b10922 0x231e1ee884907ea) (w 0x278e35b82990d81 0x188431781ed18c2 0x22d402185d30baa 0x22545378ad70c96))) (q (q (w 0x208c2d4837112e2 0x142c121858105a6 0x168c437885f07ea 0x14f44394cef85f6) (w 0xfd2679c3f519de 0x23d44394cf58a7a 0x84c1fa850b19ea 0x33ce67985b50b32)) (q (w 0x201c676826313f5 0x231c1ef84b919e6 0xfd417d840f0976 0x12ee2da8ca887eb) (w 0x166c4ed8cef10e5 0xa2c3df85b50502 0x231e17d84bb100e 0x16d446382570b2d)))) (q (q (q (w 0x30ca12bc3f505f6 0xbee2e688910c42 0x219c3af82f910de 0x4a419743f584ae) (w 0xf344e948c78672 0x27ee12b88670b9a 0x12cc31684d90df1 0xc9c112866b0932)) (q (w 0x9e4362856b1046 0xc845ee4ca98b52 0x8141038ca9022e 0xe54189831506d6) (w 0x2d5416988230b52 0x32a612b88670602 0x21bc3818b790d8d 0x16a42a1865f09ee))) (q (q (w 0x17446034b799046 0x208c2d48693153e 0x33be12b886705a6 0x33ce1e48b5b07d5) (w 0x15ac5bc885519de 0x18e4211825710ce 0x129c254849309ca 0x16cc2be85770622)) (q (w 0xd4c12b88670ad6 0x20ec1aa835b06ba 0x217c41d83b516f3 0xdc453f887299df) (w 0x1dfc463880719eb 0x33de1b485b503a2 0x33e62da85290cad 0x201a67dc09d07c1)))))) (q (q (q (q (q (w 0x33e44398a6f15e6 0xe741b48cf710aa 0x33de1698cef072a 0x20ec079894f066d) (w 0xdc44038369071a 0x27842dd8c7e929f 0x27ec2e68a230222 0x7343af82f910de)) (q (w 0x231c3bf894f073a 0xdb41b88373100e 0x219c12182d30b52 0x195a4a7c36904ae) (w 0x253c43989fb8a62 0xfd267ec5b506d2 0x197c43982ff0156 0x1e7428386390cb6))) (q (q (w 0x33f41ca835306ba 0xb4c2d982870502 0x33f607d8c1e85ff 0x2d543628cff8cd6) (w 0x201c56e81150602 0x16a42da88c71806 0x124412b88671046 0x1b1408a8cfe9807)) (q (w 0xc045aa832517fa 0x12446018385100e 0x1dfc1fa883b10e6 0x7440e9835b06aa) (w 0x208c2d4839b072a 0x215412b886705a6 0x231c3bf43f585fe 0xe7465481d1100e)))) (q (q (q (w 0xfd41b4894f19de 0x33dc42482ff10aa 0xca217fc2d310be 0x42450743f5895e) (w 0xbfe17f87f0929f 0x300e2da836919e9 0x301a654c5b51381 0xd6c3654cef8b9a)) (q (w 0x21fc43b4cf586aa 0x33fe094833499ef 0x340618183051491 0x2f32681c66b164d) (w 0x2a3c42f4bcd89ca 0x4f425f4d059076 0x14ac5dd8bd69a0f 0x23aa5ebc257081e))) (q (q (w 0x1bb255cc21d1572 0xed46024d098cea 0x1fc441d885f1a17 0x95c43382ff0fb2) (w 0x22f633388bc85ff 0x34361b48109066d 0x281a4f4c3cd13d1 0x24aa503c3d5022e)) (q (w 0x7441cd492b8b6a 0x344608186dc9a1f 0x344e08181211761 0x1b1268ac50b1241) (w 0xe144ef4d178d5e 0x346e1b48b9e9a33 0x4f42624d1d8b6a 0x34860e0839a9a3f))))) (q (q (q (q (w 0x2bca691c07104a5 0x39c45d4d2586d2 0x2ae41fa89709a4f 0x9021fac21d06e2) (w 0x1cd2196cbef065a 0x2f5c4244ab98d96 0x95c433885f146a 0x18e25ebc2ff0426)) (q (w 0xd4c3ce85070cbe 0xb4c2d9839d101e 0x131c1e688489a53 0x73469487f09a57) (w 0x2f5c5198d2b0efe 0x173443782f90ebe 0xbfc109885f13c2 0x3332694c25710ce))) (q (q (w 0x34a416982ff0426 0x34ac519885e999b 0x84c5eb8ccd0efe 0x2f5e12b886705fe) (w 0x14a45f78bf50481 0xf1469583cd1092 0x84c143885f1466 0x21cc12b886705fe)) (q (w 0x196c654424197ae 0x2f5c43984cb17df 0x284a120c8550482 0x21242948cf9065a) (w 0xa1c5198af1079a 0x219c17f8213081e 0x21545eb887304ae 0x217a120c85f0482)))) (q (q (q (w 0x1744349432d96f2 0x74c0e880729427 0x199c1ce83f10cf2 0x23e424a832d08ca) (w 0xf442be8c29040e 0x208c2d48243076a 0x10ec2b5883b05a6 0x217c1208a3313c2)) (q (w 0xbfc109825710ce 0x84c16989170fb2 0x9063f8885f05fe 0x235212bc3110739) (w 0x19c435e42ff876a 0x189c619432d97c6 0x144c2a64b7990ee 0xed42bb4bd788de))) (q (q (w 0x33360798a469953 0x34a62dd85b90d25 0x129a696c05107c1 0x19c5254d2f876a) (w 0x34ce1a983149a63 0x230418a82990d89 0x16a403381451496 0x52a69ac3011046)) (q (w 0x2d9c2bb4d378216 0x16d453f4b678afa 0x3cc1da8a469a73 0x125c28b84b09a77) (w 0x19bc3904d3d879a 0x35061828a5a9a7f 0x94a6a1c6711619 0x11da6a2c1fb05ba))))))) (q (q (q (q (q (q (w 0xefc2be46fb8df6 0xf545194d478402 0x14642004d49843e 0x2154242875e9a97) (w 0x154a6a6c1d1039a 0x353e23283f1083e 0x26326a8c5810b49 0x2aac3f8866b0086)) (q (w 0x143c28a8b27153e 0x30c03888230b52 0x2c345874d5390be 0x253431786ef162a) (w 0x354c56b855108b6 0x16a46a8885f1a8a 0x53c32c88731046 0x1f640388d4f02a2))) (q (q (w 0x197c42a877f03a2 0xb46814d5190de 0x24d41f88551008a 0x353c6a8861b08b2) (w 0x1c40a781510186 0x197c439885503a2 0x16cc2d485b50cb2 0x1dfc43782411046)) (q (w 0x11646824d038fb2 0x16d43ec8d030c3a 0x1dfc43782410b66 0xee4015857c9a07) (w 0x54456e80c30cd6 0x34162b58823029e 0x23e41da80e1094d 0x19ac41d88230b52)))) (q (q (q (w 0x2c9c682806700be 0x154a6a8c8230b52 0x354e23283b115b6 0x52a6aaca751075) (w 0xf9c5688be31496 0x1af4682806700be 0x153c6aa86ef0de6 0x2d4c6a98d510aa2)) (q (w 0x74441185a90ad6 0x341633386ce87cf 0x3546175806700be 0xf14545829307de) (w 0x2ac1cd839714da 0x116424483711996 0x168c676861b100e 0x16d442f83e710ce))) (q (q (w 0x208c2d9840f0812 0x196443982430482 0x21bc32f885503a2 0x1b461c83f08913) (w 0x186e22c84850ebe 0x21541f38a5f0aa1 0x3534433885f0c36 0x186430e85a308b2)) (q (w 0x21bc68182430912 0x1dfc12085b30b6a 0x12261b68afe87cf 0x186e2198c5b0961) (w 0x1dfc0388cdf04a5 0x297e1f387d905ce 0x1832575caeb14b5 0xfc261cc4350ba6))))) (q (q (q (q (w 0x86c3354ccb80e2 0xb9c3074ced8d8a 0x353617383949a07 0x44c403838513f5) (w 0x226a4fdc5b510f6 0x19d26aac87b0286 0x333a6abc10d0222 0x18342e68867046e)) (q (w 0x333e52f83e70b6a 0x356643383c50975 0x125c4eb8d5b8962 0x357652f83e70c5e) (w 0x2e1c07782030631 0x119c41185a90d26 0xe343f88ccf0c36 0xdb41b9836907ce))) (q (q (w 0xdc4403877f1aba 0x1a4c2dc885e999f 0x183c306829f0ba6 0x357e1f388230b52) (w 0x1a4a6b0c35b0fe1 0x357c30d8d6108ce 0x16a46ae8ccf073a 0xdb41b983e71046)) (q (w 0x347230dc371100e 0x186c4398ccf8cb6 0x17346ad461b90aa 0x225c325887f100e) (w 0x34763bf8a5f07ce 0x27ee43989fb1075 0x1dfc42a861b1a3a 0xf14671885e8c37)))) (q (q (q (w 0x18342e688670976 0x1f404580bf08b2 0x1d7c0b6809d0dba 0x7340dc81bd0f3a) (w 0xf9c12081c1038a 0x21cc295813d14be 0x12ea68ec77f19f2 0xfdc43385bf19d2)) (q (w 0x183c3068d5f0b9a 0x1b2c3948a5f07ce 0x34944034ce98b52 0x10742df4d259806) (w 0x219c2e68a2313c2 0x33a46928213046e 0xe746b086cb0e52 0x297c1f385a91a3a))) (q (q (w 0x33e4439836d06e6 0x33e61b48c03100e 0x192c48a85ff1929 0x217c43983c510fe) (w 0x1fc441d8c6d098a 0xf9c1ca813d0a56 0x292c2ea86c49a3b 0x21cc1928c1f0c96)) (q (w 0xd54180885f01e6 0x14ac3f8883b1846 0x16a42da83951ac2 0x201c3bf83e71046) (w 0xd4c31c4d1d9a3a 0x33e468e4d2589ca 0x186e42a861b1092 0x18840888c7f0b11)))))) (q (q (q (q (q (w 0x34762e689d71162 0x12c421e8c450d25 0x219c25d83c510be 0x16a41b68d5d1a3a) (w 0x297c12183e71046 0xdc4403831b0efe 0x356a6aecccf10e6 0x16a456b887f1a3a)) (q (w 0x225c403824307ce 0x35744fd877f14be 0x1dfc1f382e305b6 0xc144dd8c5e93f7) (w 0xc5418c8029007a 0x3cc666814b02a2 0xf9c3bf88230b52 0xdb436287f11076))) (q (q (w 0xe3c1c58ccf10e6 0xf9c16d82e30b52 0x1a4c5fb885e9377 0x188431785d30c02) (w 0x16a4324864b15ae 0xf9c16d82e31046 0x21245f788731376 0x180642a861b13f6)) (q (w 0x12ec197805507bd 0x2da30dc40f046e 0xb8c1ca49bb8356 0x2fde0e8892093f7) (w 0x18061f386010efe 0x183462fc2970c0d 0xb8c6b0839c999f 0x258e4b1885e9a3b)))) (q (q (q (w 0xf9c52f84bb078a 0x24ae495887294bf 0x1fc26adca0910cd 0x7143bf4d5d81e6) (w 0x44401486749abf 0x357c0a58151021a 0x1b54200870909ee 0x208c2d485190a2e)) (q (w 0x357e20f877f0c02 0x357c439865b1985 0x330e3bf88551aba 0xd5c6afc2db18d1) (w 0x7141cb839b1ac2 0x146436a870909ee 0xf9c3bf88230b52 0x308a6b1c3690c02))) (q (q (w 0x358c6614d658b6a 0x357446a889b083e 0x359443985170efe 0x330e300850b10aa) (w 0x20ea6b1c3b107d5 0xe3c67c4cc39986 0x183c1c88ccc9acb 0x359e20d8423083e)) (q (w 0x2bfc17182db0d91 0x1c2c36385d31872 0x16a46b384f70e06 0x180426b83e71046) (w 0x1dfc0e287f11aba 0x33a420c86929873 0xe441aa85d50ba6 0x188c18a86471ac2))))) (q (q (q (q (w 0x30e425284a90c56 0xf9c41185a90fe2 0x35946ae860109ae 0x21543bf8bef10e6) (w 0xc6401787e299d3 0xe2c17187f1148e 0x208c2d48cf906e6 0x35745f7887307ce)) (q (w 0x119c3774cf98efe 0x217c1e28ce3086a 0x1fc41aa86c9098a 0xe5c1cd8d6105b6) (w 0xf9c41185a919f2 0x42430084d70a16 0x35740a58151007a 0x330c4248ce90efe))) (q (q (w 0x2b1c4404ce390aa 0xbc6b083550ba6 0x25ac18a86470086 0x188c3f88323064a) (w 0x30e425284a90c56 0x208c2d4837114da 0x2fbc4398d5d07ce 0x1dfc42a8cc31092)) (q (w 0x34d261ccce3100e 0xe6c54587f106aa 0x52c0a88371072e 0x1dfc40388731aba) (w 0x21245f78ce31872 0x2fbe41d88551986 0x2606289898110e5 0xd4c16d88830d91)))) (q (q (q (w 0x32c468e860d164a 0x208c2d4854509da 0x19843bf81d10c02 0x150c1f385fd0c76) (w 0x11ac01788f89873 0x154c25284a90cda 0x16a428a85cd1872 0x180452f88671046)) (q (w 0x3cc0a58151007a 0x1dfc1f381d10fe2 0x30e6276855294bf 0x16d452f897f10e5) (w 0x19aa52fc6010a16 0x53c07080f10082 0x3284089888f12f6 0x180441185a90922))) (q (q (w 0x34d40a846018efe 0x1fc4079888906aa 0x300c1cb839b05b6 0x297c40386011092) (w 0xf9c3bf81d11486 0x2dc0c981b687cf 0xf9e1f38bee8327 0x44c020803f19a1)) (q (w 0xf9e1f3883a8c03 0x1ada1a3c34702d1 0xe3c306477f8d82 0x2fbe2858cf094bf) (w 0x17543bfc77f03d9 0xdcc1b686c89987 0x2242671cb2519a3 0x22bc1f349eb93d6)))))))) (q (q (q (q (q (q (q (w 0x2b744e34ce99092 0x45c013866a938f 0xca40df824d04a2 0x1cac2ef8ca30572) (w 0x208c2d486f30da6 0x84c2cc886699e3 0x217c2d389171a16 0xd74663885e99f3)) (q (w 0xf9c06d81050f3a 0x1d7c1728cd2998f 0x16d432f861d090a 0x20ea669c2410b66) (w 0xb9c3ec85b519f2 0x1f64669886f19f3 0x21543f883e70672 0x1fc41218cf89a3b))) (q (q (w 0x287c4484cf98bfa 0x30cc2c686210426 0x287e1f385cd1a56 0x219c25d8cf90fb1) (w 0x12ac20783df143e 0xe546af896e8977 0x32ec42f8369040a 0x226c18c830309e6)) (q (w 0x1e7441d835d1356 0x57c36e80db0206 0x208c2d484bb13fa 0x2a1225dc7f107ce) (w 0xed46198a350b0a 0x1244433856b192e 0x1f6441d85a310be 0x16d432f8cd30c32)))) (q (q (q (w 0x90441185b30b52 0x84413449fd8fe2 0x219c3ec823d00f2 0x9041408a1f19f2) (w 0x219a50fc00f07ce 0x1f641728a1b0b42 0x13403a80790ebe 0x12ec50f81610096)) (q (w 0x347409483e70b6a 0x21544fe886f07ce 0x12ee0ef83e68097 0x754362847318b1) (w 0x29bc1cd8d6106aa 0x246c1b881410b52 0xc041f3883b1356 0x18c44484a1b8fe2))) (q (q (w 0xb6c17181ed0d8a 0x19ac35186b71436 0x208c2d486630cce 0x286e3f8891b06e2) (w 0x286c07d83b711a9 0xc9408a81171076 0x90c3f8830106e2 0x286e42a89fd10de)) (q (w 0xd540fe81ff1101 0x32d453782531ac2 0x286c3ec833b05ce 0xdc41928117022a) (w 0x12ec02588070602 0x208c2d489fd10de 0x12e42a87f107ce 0x33a225dccc30c95))))) (q (q (q (q (w 0x3342025c8550096 0x1bc1ca825303f2 0x10ec20049fd85ca 0xcbc109858c9437) (w 0x2a161098328943f 0x330e43385a70b2d 0x16d4669c5311845 0x12e42a804b10e6)) (q (w 0x21562a884710ebd 0x16cc2a78d250739 0x11ac5464ce98096 0x17541ad883b16fa) (w 0x21fc3258a4f072a 0x12c28988230b52 0x1b7403d8a8896fb 0x1d7c04e816d090e))) (q (q (w 0x33a40e581d30f3a 0xf9c120840f0812 0x6e40de804b0a86 0xb9c3308b7d06d2) (w 0x103c2a185410bfa 0x144c3f884ab0826 0x2a263ec804b10e6 0x1b74663807b0859)) (q (w 0x1e743af816d013a 0x150c1f381cb03a6 0x2df63ec87f10096 0x331e41d8a750d25) (w 0x12c41185a906b6 0x125c43b894c99d3 0xe7416e86930c5e 0x1544637845b19d2)))) (q (q (q (w 0xdcc0de81b916fa 0x150441185a906d2 0x12ac209840f0a86 0x2a24025851315ae) (w 0x150643987f10fb2 0x217c4c681ff1815 0xf1443385a10426 0x192447f88770c42)) (q (w 0x12c28985b510fe 0x302e1da87ca96fb 0x1fc4439854116f9 0x15061f381290fb2) (w 0x1e743af82e5101d 0xf9c0e081d703ba 0x11941d983f096fb 0x23fc21d8cf118f2))) (q (q (w 0x192c5278cb51512 0x454084821510fe 0xfd444a891b06e2 0x2df42a088070676) (w 0x144c1f388230fb2 0x15063f8804b10e6 0x275c544c6210b11 0x27a44334cb58b9a)) (q (w 0x12ac463861b0426 0x356230dc3e70672 0xda443f88ff10ee 0x186e02585130c36) (w 0x199c1ad82030625 0x16140f686b70d82 0x21fc32588ff0572 0x246c1b88115022e)))))) (q (q (q (q (q (w 0x208c2d48301112a 0x33a6025851315ae 0x90c674861b100d 0x15063f888730a82) (w 0x165a30dc1151049 0x21dc661405780ae 0x20ec24884b1078a 0x24ac4c085b50cb2)) (q (w 0x24ae02585410c76 0x24ac4c0c3391371 0x154a495c54107ce 0x30044ed4cc38396) (w 0x1efc14082130642 0x8744f44c018516 0x36c57b885e99d3 0x186c0f54cf18fb2))) (q (q (w 0x7e41b5836f0d8a 0xc4c1ca81fd03fe 0x201c18088230b52 0x2fc230dc7f11256) (w 0x150c1f3838d179e 0xc4a67cc04b0602 0x33c467c8d1d99ba 0x2df419d83010956)) (q (w 0x1fc43ec892b100e 0x15442308be899e3 0x12c41185a90a9e 0x1444286840088c3) (w 0x20ec3658a4308c2 0xe6c1ad835506de 0x16a41738cf1073a 0x1fc449588071046)))) (q (q (q (w 0x1186025886f0fb2 0x2eb4678c1170cd5 0xdac3624bad837e 0x9145d6890919f3) (w 0x186c0fe81f905aa 0xc0441185a90626 0x186e3f8892b100e 0x196465884c91955)) (q (w 0x2df430d83531076 0x1f6425585430676 0x1504495804b0fe2 0x142c557461b88c2) (w 0x15042da84610c36 0xc846008d5a88c3 0x186e49588070a82 0x1b14171829d1479))) (q (q (w 0xdac1b7861b175a 0xc4c01588230b52 0x201c180804b062a 0x109230dc7f11256) (w 0x2fa452885b90776 0x18b443c86330de6 0x21c07f856b0922 0x19fc34286c903da)) (q (w 0x19d4338866b0d6e 0x45464986670cc6 0xba416d81cb022e 0xe5c484832505c6) (w 0x208c2d4861b072a 0x118412183e70282 0x12c18a83130056 0x1fc449588070602))))) (q (q (q (q (w 0x16d42d18056810f 0x74c1754057881e 0xe541cb86cf0522 0x282408a83210cce) (w 0x219c5aa89e9044a 0xac043886f00ae 0x12ac41183150626 0x1fc449588070602)) (q (w 0x15e02584610486 0x2fa433880fb0949 0x2d5443c86cb0d92 0xc0402588230b52) (w 0x13240b040878922 0x165c12d825d084b 0x454043886713b6 0x75c5fe83c50212))) (q (q (w 0x1e74248891910f6 0xd6c1ae83551076 0x1efc2da828100ae 0x12ac2a183e70516) (w 0x24ac40383010a82 0x15e230804b0fe2 0xa741ce85490c1d 0x894503408785c6)) (q (w 0x201c5f7805684bb 0x2afc07f461b9256 0x324c65086850b72 0x45c08a866b0cc6) (w 0xe5c19281cb0a8e 0x16a443780870c36 0x90c1f381411046 0xc4c015805708c2)))) (q (q (q (w 0x201c180804b062a 0x1952043c7f11256 0x142c2da83690cb2 0x45468282ea8c37) (w 0xabc14881d3022e 0xe541cb8909064a 0xac04385fd0c36 0x150441183150626)) (q (w 0x1fc449588070602 0x12c02b84610486 0xe345218692810f 0x12c41185a906de) (w 0xc94257896288c3 0x1434288830108c2 0x20ec1aa835b0096 0x186e557886e88c3))) (q (q (w 0x15042da808708c2 0x142c3f8892b100e 0xaf42c4405780ae 0x2c141264087856a) (w 0x150619c833288c3 0x331a33fccdf0fb1 0xe3c16e8ae118de 0x19fc18984610c4a)) (q (w 0x16a44398ad706e6 0x21241f381311046 0x1fc4025836900ae 0x21242da8a7f0fb2) (w 0x4c42a0836900ae 0xda402b884907ce 0x21cc4b78d1c8a83 0x15c4248d390cff))))))) (q (q (q (q (q (q (w 0x1efe3ec87f10a82 0x1fc43df83850cfd 0x1b7233fc7d90a82 0x2ec46898105118a) (w 0x72c0e9879d0ebe 0x2124098804b072e 0x1efe1f3833900ae 0xc4a2a0c5410cfe)) (q (w 0xc041ca8909048a 0xb2c00686908cff 0x10c061802b10df 0x205c44c89090626) (w 0x50441187f10602 0x15c4248c0307ce 0x15062a088071233 0x16841e28cdb07d9))) (q (q (w 0x16d4109821d10ce 0x6845e680be9257 0x2b4a4b1c6dd0116 0x84c126896905aa) (w 0x299427683c50b42 0x219c31387530946 0xed4685890f0afe 0x208c2d485b503fe)) (q (w 0xd541ad885f0096 0x1f643f885411076 0xf9c19c88c493b7 0x1b1462c85bc918b) (w 0x15dc335845b0e46 0x13b4313849511f2 0xed449b8c1f094e 0x300c180890910be)))) (q (q (q (w 0x1b7401d88c5100e 0x16a406d81050206 0x15c42483e71046 0xd743ce835506b6) (w 0x1b72503c04b1076 0x215251ec8c5133e 0x12c1f381c103c6 0x28f403f815a90ab)) (q (w 0x28f642a83e70672 0x139407d83b70951 0x5b4346819d0cce 0xf9c0a088230236) (w 0x2abc4884a658182 0x27402c89a10972 0xa1c2da81d30ebe 0x150c1f38241081e))) (q (q (w 0xabc34944b98096 0x31bc1cd84e708b6 0x208c2d4854f0aa2 0x12e44b14abf8096) (w 0x29943af808102ba 0x84c0218abf03a6 0x201c60189091132 0x9045038855147a)) (q (w 0xd4c02b884907ce 0xd743ce835506b6 0x1fc402585411076 0x300c44c454193b6) (w 0x15040848131100e 0x15c42483e70fe2 0x215614f860e8a83 0x7fc2b588fb049d))))) (q (q (q (q (w 0x924690815a91f7 0x300c1f3892b00b6 0x1182124c0571092 0x11862a9838f19ba) (w 0x68405f84e508b2 0x2a403d81050116 0x90420782870dba 0x6f40dc816d07ce)) (q (w 0x1504285836916fa 0x5c19b492b8096 0x142c1f384130516 0xb7434940178a82) (w 0x16a42a384ed073a 0x118402585411046 0x22c1a980bf08b2 0x1b74054892b00f6))) (q (q (w 0x6e40de816d002e 0x14541b6837316fa 0xda432b88730a1e 0x90420782870b6a) (w 0x12c2a0850b07ce 0xf9c0828d108517 0x18642c983e08827 0x16d431b84c5066e)) (q (w 0x142c12085b3081e 0x121c02b88490a82 0x2dc05f81990356 0x1024045807b0342) (w 0x12c2a18241081e 0x267c36e83e703ae 0x74c5da44618826 0xcac4a180588b27)))) (q (q (q (w 0x2dc22c818d02b6 0x27400b81b7017a 0x142c120846100ea 0x1d7c1f381d70a82) (w 0x1f643f8828b0b26 0xf8426240178096 0xd4c605885e8483 0x5e3f887d9002e)) (q (w 0xa2e4d5862b1239 0x219c20983dd0b41 0x242465e82130492 0x5c403833b1806) (w 0x16d43f8828b0f3a 0x12c3ec80571092 0x231420940179076 0x11c427285528493))) (q (q (w 0x2643af81a103a6 0xa040ad807f0102 0xa0602583e70812 0x32ea195c1d707cd) (w 0x1fc1a987bf06d2 0x924195815b0502 0x15c42483e70672 0xc442be4249802e)) (q (w 0xa0648089370c4e 0x684272885f076a 0x2442195c3530116 0x2a40e9882f0c36) (w 0x16d436e832b0ebe 0x1504285840f050e 0x2424021835314ca 0x300c44c83e703ae)))))) (q (q (q (q (q (w 0x201c48c8a071092 0x1fc400b804b0492 0xed410540a980ae 0x33c07384a71182) (w 0x1a3435582cb0006 0xe6c15786c10cde 0x2a403c88c90972 0x2264484821303ae)) (q (w 0xc041ad8355140e 0x92440389191806 0xf9c0a085a90fe2 0x5c12180571092) (w 0x1e7414587f0802f 0x4ac41d804b002e 0x5e1f380571092 0x19aa025c4c91191))) (q (q (w 0x11c128405781f6 0x10fc21a860c8153 0xa1e0e6882e8493 0x3342195c09d0e95) (w 0x327a1f3c39d06be 0x124443d84b1008a 0x16ec63444098c6a 0x190c3068609091e)) (q (w 0x103e531836d06e6 0x104e012820104a5 0xe52230c53118d9 0x194a0c0c39b0302) (w 0xa6436444b98cb6 0x94c33882b50682 0x4441cd839d04a2 0x12d22a0c143028a)))) (q (q (q (w 0x16a66ab867507aa 0x16ce1dd8adb0945 0x16c413b86c30c59 0x16d626a862c84ef) (w 0x13da30dc3d5138d 0x13da361c6d50e12 0x12c46ab84d70e1a 0x129c20f83a1096a)) (q (w 0x13da36ec491094a 0x14c45d243fb87f6 0x12d402e80a88ebf 0x2e32054cd570cea) (w 0x328c57f479d870a 0x9de2d782768f7f 0x1efe39687bf0d89 0x123c57e84d115a1))) (q (q (w 0x2a3c1da8901079e 0x1f6621c80f10922 0x139c37947f1896a 0x12c4637854f0866) (w 0x128a403c4910aa2 0x2fa420088238776 0x16b4642483b8cea 0x212610e8a59037e)) (q (w 0x25ec2b687d905fd 0x1f66089887b0922 0x93c12982af0459 0x1c0c21c86c690bf) (w 0x107c26b84f70dba 0x1b7624884a5094e 0x14440a58d5717d1 0x219e24884a50a8e))))) (q (q (w 0x355c33a805d0299 0x2316023824e90e7 0x2326088805d096a 0x7ba48cc49b0c0d) (w 0x217c316820d04ea 0x2e1c35b86b109aa 0x19c437a8071078e 0x4340898d570cce)) (q (w 0x107c25883a30222 0x1ae416e86c483df 0x93c42f8253055e 0x2b5c0f78029005e) (w 0x9d6088811315aa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1491011),(5,12416630825),(6,1805979735667294212),(10,1053962173398220933),(11,235),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,7674638256168252850309),(28,1613989),(37,67707741812032045541556359),(43,119989023840511190087385094),(53,184665178586120209),(67,56631426015279),(74,90719708946482),(83,68010194893611054185111712),(84,8295720954245783348075209745907716),(128,207993875794555023565875363844),(185,999920078253432979),(188,549711270910478341008260219022),(192,34088081924117),(197,5719867316400044381368080398434316),(201,4503242154706674700492680543191176),(210,8228238735114278961292),(212,436899747497435168),(223,47832447107091),(245,1182075622925584638699248678375628351238979588),(246,10847144907794660253702),(247,9683585821450923978685007977199935364042043088900),(248,118209849516198),(260,10773132750418941878276),(261,10773348923201055662084),(262,10773348927599370608644),(264,11544076420),(275,10846928735012546469894),(276,15052948535398095282194),(277,10847144912192706764806),(278,10847144912193109417990),(287,1035923583082487942),(288,8486502191234995634310),(292,62128782958640),(299,238717171012993045),(302,56630687752199),(314,1416236171929655036477947304704596780681207831),(315,14757877189211370979346),(316,1806001728584532012),(320,3726656680788855595061),(323,62126567923729),(325,53332018634781),(339,38884422116383384638197439641393741972),(340,72544293924463971663061140),(347,30239925592079),(353,4564057206446336809721012212007047),(354,1144046262788145329),(357,84023517582450822507331602),(381,572019281995948094),(383,55531176370196),(389,11953940565911115702276),(398,9445746394416463446176),(405,756683361539653648),(406,2089330846582459044890558647549956),(419,1270064577169817627),(424,104466222637213),(434,1053946228331790493),(446,9408893424920318804130),(463,80273342496835),(467,213861857525859),(468,1144046262788087982),(469,896305396087570564),(480,12027736550504854511622),(481,1613956),(491,13503584177088541343790),(495,117661570228358),(496,126457663250566),(499,122106193731488467210469405),(506,572013783363805225),(508,130299711848496),(509,12839366271998668406812),(510,66498484090639526938230929),(512,15053020595190753755202),(514,923326993851793540),(516,232759024658408804971605827588),(517,932334193106534532),(519,2576145824641522858286720846651440),(520,986377388634980484),(521,454889953395122181),(522,119860593524899),(530,67707741933633084106915976),(534,67707741825542844557983880),(542,69826572378191),(545,101167351906367),(546,55531914567716),(551,118761685901462),(560,17114603703),(566,436895898266763281),(580,8523726907),(582,131956429430928),(583,55531042119757),(589,13503584176538181550126),(604,140202833854654),(605,172882219891465187543234767806448686915590),(619,52232909922324),(624,628941247698974383220416757902),(672,17614035677208246819553515477017968644),(694,5839020087),(711,5839020054),(713,53330475032593),(719,9408924972660920205478),(724,1012666085185398941849200246788),(729,454917444139106381),(730,441403896880578610),(734,1639371844329504812),(735,1639370194458083372),(740,7674633757517434462344),(750,13503584177088541540430),(751,13503521126143398363182),(752,7674552683927042113669),(753,314470321470415540720478142508),(762,1144046262788341934),(763,1080995317645164718),(764,5192893616969020655765086629281949),(765,1144045712428351662),(768,391843405828792327),(770,4021795576570601553969),(778,11878776864),(781,463926292795531271),(794,548888),(799,4685972948162437439538),(806,4685968447312394502206),(817,1751936540138848260),(818,53327991848968),(819,1769950938648330244),(820,1886474563802689492889026456379398),(821,1787965337157812228),(822,414377898519330836),(823,1751958533056086060),(824,1823994134176776196),(825,3318039),(826,1842008532686258180),(827,486444290798026772),(829,1040432681274646678),(830,3350793),(831,279256165937225769),(835,3252501),(836,56631425687559),(837,3350805),(839,8302034751047790600349),(841,262470492037476332793191841836),(842,3350807),(843,3186971),(844,3219739),(847,3318043),(848,3350811),(851,3318049),(852,3350817),(854,3219749),(855,3252517),(857,3350821),(858,3186983),(860,3252519),(861,3285287),(863,3350823),(864,1769972931565568044),(865,262472305979671133941301526556),(866,1783483730447679532),(867,14352044320389790793794),(868,1819512527466643500),(869,1842030525603495980),(873,14499618272979467206722),(874,14794766178158820032578),(875,32038784983802034472189980),(876,3350845),(877,3350847),(878,17614218290706990613378758401092386820),(880,3252549),(881,3318085),(884,3252551),(885,3318087),(887,14942340130748496445506),(888,14647264289761727758386),(889,14610298737421724516418),(890,224307217989731),(891,222108194734179),(892,1801509128435875898),(893,2271892347914856037619194541916176),(895,3318097),(896,1837537925454839866),(898,3219805),(901,3318109),(905,3318111),(906,80273342496875),(908,1819523526945357882),(909,9445881516150522241214),(910,756685010740740136),(911,80273342496868),(914,2990429),(919,80273342496852),(920,1143994578694602878),(923,1080944183911415920),(924,963850593599782998),(925,819735405523927094),(926,1035908187637710950),(927,684627416702812184),(928,1008886589873487968),(929,80273342496820),(932,657604719426961424),(936,572004985123282969),(937,54429382639636),(943,9408924968811890999441),(951,5704802357),(952,486444288650321940),(959,262474118076930293647676858374),(966,7969961814377993674887),(967,486444289657053225),(974,140203907670199),(980,140200014823574),(982,454900949786730532),(983,77374979080490209377689641),(987,140752253198397),(991,65799361934703608568514365931156521004),(997,454900949786730537),(1004,3726634162789846163481),(1009,2150098844208105591415719610859524),(1016,16783430491124169338987106032760832021),(1019,13503584177088541343783),(1020,2150098844208105591415721020260358),(1027,980480551227332701892322541600),(1031,29140279623709),(1033,1044962120432017577),(1035,32989040254996),(1036,828762946816933920),(1037,382851052867067933),(1039,126449676247092),(1041,454914145604223053),(1042,14647138180723541983236),(1043,1080990362929848372),(1045,139646433140805),(1047,62126567981073),(1053,144296507045541279525348927843585333706756),(1060,140213118500505720982149428001397092171780),(1066,508950742452011053),(1071,88859811120683203371794438),(1075,2150175607069896760870261315764228),(1079,1744450652739608897723787269685252),(1081,1012661248707172562111654150148),(1083,56631157776466),(1084,463924093772251215),(1085,51682885672982),(1086,67626139820100),(1087,69825297276990),(1088,1416241616446957777358985134688689933623803908),(1089,382838957635182617),(1090,382838957366747161),(1091,1148536666665377990),(1092,382835107532316694),(1093,6752265019837868179496),(1094,131401304367238),(1095,391843406298685460),(1096,572024230469492798),(1097,67624126308374),(1098,69825297047574),(1099,423386197889835033),(1100,34088551882774),(1101,50583374045204),(1102,140202229817497),(1103,84122774044756),(1104,1153061708514468047),(1105,60480052568134),(1106,12950091770787864870978),(1107,140202229817494),(1108,1148519072331514006),(1109,454914145604108324),(1110,140200082071702),(1111,15101255833),(1112,572017632124526614),(1113,55529901023268),(1114,69827176415287),(1115,1040449722765156487),(1116,2875675),(1117,19949268380100378662846468),(1118,25994340200031293565616132),(1119,8191061518541202309262),(1120,30240126828564),(1121,1148536666665304214),(1122,319778115947659271),(1123,855784545857093785),(1124,3210102786537310855175),(1125,833250047327371304),(1126,6825997952930667626524),(1127,1153054010523623612),(1128,1153054009516851357),(1129,140752253845613),(1130,47834460618772),(1131,1013428677844189334),(1132,69825297342526),(1133,9445746397715736690893),(1134,46733808001044),(1135,9445746394416664543389),(1136,9445881507353825247385),(1137,572019281996005438),(1138,572010484828921878),(1139,84122774044758),(1140,968375087236669593),(1141,69822679760934),(1142,454896551270432809),(1143,65288783381671362859958405),(1144,45633759518740),(1145,2271904730338006202848682145497134),(1146,69825297047590),(1147,83572547723273),(1148,262468981064678267941168398340),(1149,32040334703960659788636198),(1150,32989040255012),(1151,572010484829143110),(1152,55531511914578),(1153,14698602653),(1154,69822679744544),(1155,495452588020785190),(1156,34088551882790),(1157,123709756727450),(1158,66498594847672309149433989),(1159,454917442998018089),(1160,76774980719648480066453646),(1161,486444291267928132),(1162,55531042111558),(1163,454892702644117542),(1164,906210194089666827543739220014),(1165,69822679785510),(1166,436895898602479645),(1167,67623992123440),(1168,62128917299232),(1169,140754603065559),(1170,572010485164728345),(1171,62128917282848),(1172,62128917282841),(1174,7674638254518985408648),(1175,32988100558865),(1176,508960088904769561),(1177,120411020517526),(1178,43985163067417),(1179,55531511914516),(1180,85767611424789),(1181,819705715421003796),(1182,53327991832584),(1183,8191210155471317213334),(1184,55531042029576),(1186,382844454723461145),(1187,118761685434463),(1188,38487470710809),(1189,5704818740),(1190,314473646348532946167048814636),(1191,83020040822866),(1192,100061262946358),(1193,79171347423284),(1194,105011884277870),(1195,8117414171977224265868),(1196,382836208453320729),(1197,67623992074260),(1198,7584096323),(1199,122060556427421),(1200,140202498285725),(1202,122060287959063),(1203,436895897662758937),(1204,508962286787174438),(1205,382835108740366361),(1206,66497856775238581375606917),(1207,69825297104947),(1208,572008833883758630),(1209,436895898602676292),(1210,436895898602283028),(1211,22542136057876),(1212,436900846605959197),(1213,391858252256043033),(1214,7342659925882056720471),(1215,140203706269879),(1216,140200014848153),(1217,247715573369208839),(1218,436900845532217353),(1219,6715317457704702353462),(1220,17593863929861),(1221,30240126844950),(1222,454892702174330888),(1223,4169464113549619372064),(1224,47833453846550),(1225,22542136057878),(1226,238708374114467845),(1227,117661570228391),(1228,62870636653085369849487502),(1229,72845455256526777146785932),(1230,454892702174330905),(1231,86321730322579),(1232,4868332964280174423327107244474504),(1233,7969714099905612644361),(1234,6789226065828122886280),(1235,1071984270166646953),(1236,7010483410271739207822),(1237,46732801359901),(1238,999887088206897294),(1239,62128917299292),(1240,311992929939422362203222278210),(1241,1148541614467260566),(1242,53332488224785),(1243,62126433763345),(1244,140200082071705),(1245,57732701861173651116753032),(1246,454896551404675113),(1247,391859901523484697),(1248,1153061708313141463),(1249,8302025743849005645984),(1250,67625669918740),(1252,55529833930793),(1253,22541666271252),(1254,69825297080375),(1255,26391030841369),(1256,60480052420678),(1257,495452589698629654),(1258,7674638264415596716168),(1259,572024230469492830),(1260,66497856833787026402869393),(1262,972895730301067411),(1263,140754602959038),(1264,60480052568102),(1265,10884056418588134064165),(1266,118761685827607),(1267,7047444454062500708488),(1268,56631157776422),(1269,4685981961960171290686),(1270,46734747533332),(1271,47834460487700),(1272,9445746394417134698656),(1273,77380144799408473029337248),(1274,130857386434599),(1275,127004733988935),(1276,140754602934383),(1277,62126568210477),(1278,122106193731486818278645777),(1279,62126970576913),(1280,8781474434586324025489),(1281,127558852329543),(1282,127005942538415),(1284,56631157776406),(1285,8117414171977224265876),(1286,1080990362929848404),(1287,56630687973398),(1288,7584202769),(1289,18777597050402363529304283675741339692),(1290,43985028849681),(1291,60480052453414),(1292,8191210148874247389329),(1293,123314529255307582965866562),(1294,1148541614534877334),(1295,57430765657755213477240902),(1296,828762946816958503),(1297,572019282331623472),(1298,140202632265839),(1299,140202631618623),(1300,131951059410985),(1301,101167352037439),(1302,8191183131675536392342),(1303,7584186385),(1304,77077654905422054251839638),(1305,56631627399206),(1306,56631627538470),(1307,1080947483116970008),(1308,140754602934335),(1309,77380661348778229326250146),(1311,62126433837088),(1312,62128917086216),(1313,508960089911697440),(1314,118210788769887),(1315,382843355748802580),(1316,2150190453584585897409895756611588),(1317,14647012062339038109700),(1318,7564011834922329391244),(1319,69825498669118),(1320,123314603042287727034376258),(1321,1270064574820999191),(1322,508967237811044429),(1323,144131132672245765),(1324,495452590638030889),(1325,25994340335139282386731012),(1326,2324537477657939599368),(1327,508967236401618977),(1328,140754602025055),(1329,7584178224),(1331,2287643990609495269397),(1332,32946918338680239438708780),(1333,34088551628819),(1334,34088551653395),(1335,69823015346224),(1336,53332421550148),(1337,572010485097168925),(1338,572010485097603104),(1339,140754602876991),(1340,1153054010523484333),(1341,4501460462632102674469),(1342,45633893752854),(1343,140203706212542),(1344,463924642386993193),(1345,14942159953224739758086),(1346,91813382119446),(1347,34155881006742070077235208),(1348,67627347927078),(1349,69822679752751),(1350,172882219891452808143690563322378241556524),(1352,247725470047715335),(1353,1144034165945630846),(1354,53199119357155448965939336),(1355,53199119357155448965890183),(1356,69827176046639),(1357,6174711875),(1358,69825296998447),(1359,33853944744784538091667500),(1360,110016271317446433922424869),(1361,59380406648917),(1362,13355319304),(1363,33853944744784538091667505),(1364,15638249513),(1365,486444287844851717),(1366,1639371844329504817),(1367,140203907727582),(1368,140754602934455),(1369,548905),(1370,7181475876),(1371,140203907596478),(1372,1652879341253935148),(1373,30239858483222),(1374,247725470584791078),(1376,56631627227183),(1377,382828510462550021),(1378,59380540940324),(1379,262473817100029646078455365636),(1380,56631426277455),(1381,140754602877111),(1382,59380540940356),(1383,55531578957860),(1384,17614157431096058850378155918396276740),(1385,33853944681723146380099628),(1386,8523702366),(1387,8523595835),(1388,59380406452275),(1389,454917444675936324),(1390,56631627014151),(1391,140203907539134),(1392,572024229395554336),(1393,1004420926618452022),(1394,1769964133459124242),(1395,247720521641435143),(1396,184668476852469765),(1397,1866194634914819644647154707906564),(1398,119860593524836),(1399,1148550411634589886),(1400,126457663250599),(1401,118210252169382),(1402,972895727079120967),(1403,454893802491289620),(1404,14610325770565971460142),(1405,572024229395554366),(1406,7181475908),(1407,69826370846779),(1408,14647174191377277050886),(1409,547232368000732618430704918670),(1411,15053047628335000698926),(1412,72844717400281775747604625),(1413,2150187984959095415146879673450502),(1414,1819512527466668073),(1415,69822209974304),(1416,981902380337037398),(1417,77380661348778229930229922),(1418,2576128491365168170659189658861612),(1419,50583642480708),(1420,55530034888709),(1421,463901000940683272),(1422,463926292258414633),(1423,105011884048467),(1424,53332488609824),(1425,1153061708514517214),(1426,122408425186410819356295234),(1427,119688342092277903713206338),(1428,122609975935060),(1429,131400163115070),(1430,77380107883386930619195540),(1431,140202162454711),(1432,101167351906343),(1433,1080987069898653895),(1434,53332622442513),(1435,122060220317767),(1436,1080983771162443888),(1437,7564011834922329342092),(1438,9445881515601102094542),(1439,66498484090639526938181777),(1440,7674638264415596716172),(1441,8892267488468502978700),(1442,140754603065519),(1443,968378385838825625),(1444,6493974569610130817159),(1445,53331616104480),(1446,463926291117498400),(1447,89162411699641512257749008),(1448,548917),(1449,463924644199129120),(1450,56628540227631),(1451,463901001544548359),(1452,144296838723706290810476723457673614475268),(1453,56631426162767),(1454,13355319364),(1455,22542404427784),(1456,14462814868921438027822),(1457,32988368936977),(1458,1148538315999994054),(1459,88255311515560969450618884),(1460,131407277514886),(1461,53332622385169),(1462,53332622876701),(1463,8486515702584237539465),(1464,999917878961954969),(1465,972895730301067417),(1466,1035946675980648582),(1467,972878684850626695),(1468,60480052510807),(1469,62870636653085369849487496),(1471,55617339674526364237086783),(1472,55616491367525793297211525),(1473,572024230469419087),(1474,33853944744784538091667493),(1475,2150168177918503742550628370685956),(1476,56631627522084),(1477,62129789599761),(1478,140203907670206),(1479,8301958157414907936913),(1480,15944596504596),(1481,65288783422205409042309253),(1482,238708374383042582),(1483,53327991848980),(1484,548872),(1485,13429734144349726933060),(1486,77380661294717441678770326),(1487,1153061708313141438),(1488,67),(1489,69826572509251),(1491,8892344075504718184593),(1492,1153061708514320574),(1493,3210116305033915269145),(1495,119860593524820),(1496,6789163011584847675537),(1497,53332488618009),(1498,34087612186641),(1499,1153061707239088283),(1500,69827176546359),(1501,122060287959175),(1502,9445746397716005191837),(1503,69822679760918),(1504,69822679785494),(1505,62129789599785),(1506,8191210140627440353415),(1507,81917643235378),(1508,29140413816852),(1509,999917328668999815),(1511,83017289097266),(1512,72845344589573134576918664),(1513,53330475188253),(1514,7969961801733610045576),(1515,572019281593335895),(1516,707149264137011284),(1517,15053034108739421585474),(1518,17614360195764021198591594200123359236),(1519,6752269527285920596103),(1520,2576128490155799620174094440783916),(1521,88859848212345678522023942),(1522,15089819494550180372486),(1523,981897982155882520),(1524,123314344747336099095494722),(1525,17114603710),(1526,77380661366799225509478562),(1528,67707741933633084106915988),(1529,436900847076040773),(1530,8302034750497363517593),(1531,62128917299225),(1532,1837537925454880826),(1533,131957436235919),(1534,391858251249369095),(1535,94294077202159563629329497809289752055072775804600324),(1538,463926291520200745),(1539,62129789739056),(1540,140202162503791),(1542,9445746396616225054880),(1543,4685909891720273322016),(1544,62128648724528),(1545,53330340872217),(1546,1040432130579177622),(1547,109408185655376),(1548,9445818460806795092077),(1549,3800484172986658922532),(1550,15053092659383337893938),(1551,454892702778163205),(1552,55531511930965),(1553,140203706294494),(1554,463901001544704022),(1555,14026326024),(1556,17614319707706164455336192668613386246),(1557,56630687506451),(1558,77379554490089514397335704),(1559,33539064520742),(1560,463901001477644326),(1561,60480052543575),(1562,60480052568151),(1563,391843405828882440),(1564,436895898468458528),(1565,77077655045033642700382361),(1566,70124486763719268796407943),(1567,311992929976338370547801489474),(1568,76771438557433324471173196),(1569,508962289807368260),(1570,62129185644621),(1571,13503584176538181550119),(1572,163423802254450952530827460612),(1573,10773348927599706152964),(1574,14315123789751604518916),(1575,131951059804241),(1576,1148544913472209071),(1577,215421516141055859897210675204),(1578,1148541614467629206),(1579,77380144799411770892746909),(1580,62127776063527),(1581,572019281391935567),(1582,279807698028289527123580387394),(1583,508967236401504301),(1584,18777495625973433720823837405930176548),(1585,69826371084375),(1586,8302034716959037333646),(1587,572017629976780822),(1589,8634089656273022886021),(1590,140202833854647),(1591,53332622811168),(1592,1080990362929848399),(1593,252559716987521837668862312452),(1594,12876304794493026664514),(1595,262463237744553761983627837444),(1596,172882053839365383047538598449724981919748),(1597,963862685005815845),(1598,247607956756593339174915981316),(1599,262460819745340580137078677510),(1600,572017632325853246),(1601,1008926177124515936),(1602,262470492037476332790507159556),(1603,995408777883877400),(1604,14905446626106859135008),(1605,495452587550883862),(1606,999917878961954963),(1607,454892702778335252),(1608,85765463941141),(1610,3984951630218375176245),(1611,69824827506767),(1612,247617931981227830882779701269),(1613,17614035677211874039842316169750192148),(1614,454896551270432813),(1615,163423802254450953630540414980),(1616,119687567288493311217205314),(1617,13503521126143398363185),(1618,2150158272886700103058918511525892),(1619,391847256133115929),(1620,59380406698069),(1622,130857387474983),(1623,8781695141197050732597),(1625,117661570228361),(1626,572019281996005414),(1627,454892702644117512),(1628,968375087236694169),(1630,463904850171043881),(1631,17614096576439607659654618920056406020),(1632,382835107062530056),(1633,53332488618013),(1634,463901001410486280),(1636,1071984270166507591),(1637,43985028849689),(1638,382843355748802585),(1639,62129789599789),(1640,1819524075560099884),(1641,17114710241),(1642,55616491367525793297137797),(1643,423386199232012307),(1644,65289927187904618030112904),(1648,8781690619454541864968),(1649,314468810091802611547632033836),(1650,1764772678842775185929809761976324),(1651,2150170653798360943369593620054020),(1652,463922444504588329),(1653,391851654649405465),(1654,17613609726801645310645872814238875652),(1655,572019281996030000),(1656,119989097627488584571437060),(1657,56631426146372),(1658,1842030525804879918),(1659,572013783833829438),(1660,14610298722576773791788),(1661,1035941177348726927),(1662,454910295165779973),(1663,101167352037529),(1664,2150190453584401461496005454520324),(1665,62129655382057),(1667,999917878962077879),(1668,1472713363241877508),(1669,463926292661051433),(1670,100616454529047),(1671,53330475089945),(1674,122603130593312),(1675,1319612968828518444),(1676,140754602959031),(1677,1153061708313141311),(1679,122060220711095),(1681,26391030824985),(1683,1724168240718031684000146964660228),(1684,2292182188181463838263381710028846),(1686,126457663250575),(1687,55531042127892),(1688,14647012062339038109705),(1689,103907406004244),(1691,247715573369307155),(1693,454910295635566617),(1694,69825901322327),(1695,1643872141999194156),(1696,212945636025596127444004290564),(1697,262463237744567271133242507268),(1698,55528357437448),(1699,454917444138770437),(1700,463926292795170823),(1701,1010197459362780703868869771330),(1702,62126568210473),(1703,53331481591816),(1704,18610530701354691351287750754771795977),(1705,454917444944371744),(1706,3468402264857574121497),(1707,15089828501747556081668),(1713,55530706542662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510315,get4 s2510315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c006827703dd 0x12c41d18111021a 0x944139822c83df 0x9de42f8c4b041a) (w 0x19c456b8b0d0a81 0x7ba495c10d0222 0x21b20f7c4b1079a 0x312c46449438c0e)) (q (w 0x2a635980a90cea 0x18b2464c41b1995 0x1ac413b47198e32 0x258e33386710d6e) (w 0x271e03883cd079e 0x12d24edc3af0801 0x3c4070858f138e 0x16b44ed49c78922))) (q (q (w 0x163c28b837118ce 0x281e24884b50872 0x94251ec56110a5 0x532532c24f1896) (w 0x542547c4b507ca 0x219c2a38abf8052 0x219e24884a7094a 0x2a3e2488a8f094d)) (q (w 0x2c1620083cf0ce9 0xe525bec8ad0fe9 0x1b2458689cf056a 0x13543168303061a) (w 0x21cc38684f707fe 0x7e433886f702f6 0x199c35b83cd10be 0xe8c088810d07ca)))) (q (q (q (w 0x7bc089841f0962 0x124443d84a7094a 0xf9c1cd43ff85fe 0x1fa423087f487cf) (w 0xc625d6c7df174b 0x2fbe0ff8bcd86ba 0x13543d08cd10c91 0x1e6c3ca84f708c2)) (q (w 0x217c0fc81c50f16 0x7bc1f28151079a 0x1c3435b83ff05fe 0x44c43986670ce2) (w 0xe8c43d8111021a 0x1294253841f0962 0x161432543ff8922 0xe4418c8bad04ea))) (q (q (w 0x21ec08984b1071e 0x94c24884a7094a 0xa40178ac3049e 0x124425383ff077e) (w 0x1f7c4958b7c84eb 0x9d407980f10fde 0x21ec0898109067e 0x50424884b10746)) (q (w 0x70451e840084eb 0x132c0a88459086a 0x12bc6ab8071126a 0xe8428581410956) (w 0x107c27284d7151e 0xffe24884a5094e 0x1fbc6ab8d4b1759 0xffe1ff827490e7))))) (q (q (q (q (w 0xb54173856b0f7d 0x334443985410b66 0x2eb46a285170a32 0x4440a286710cd6) (w 0x1fbc3f080e10922 0x12443f887d901e6 0x1fca3dfc0f30fc2 0xb94173874d174e)) (q (w 0x1fbc3f081db0a82 0x128a2a0c7e90a0e 0x1efc4e347d99192 0x38428589390a82) (w 0x1f64200454181e6 0x10e40898517140e 0x30b23ecc49112f6 0x1fa428587f183b6))) (q (q (w 0x15043ec87f50cb6 0x24e40a084ab0a0e 0x1efc05487e90fde 0x124407080f30fc2) (w 0x1b0a1ffc3ff04ea 0x22a40e287f50a32 0x1f7c3f78141067e 0x2b0c61b84d7000a)) (q (w 0x424252841f04ea 0xbc1278213029a 0x19424880f1094e 0xe4418c400587fe) (w 0x129c0178253000a 0xffc07880651586 0xbfc0f740058922 0x124425284a710f6)))) (q (q (q (w 0x7bc0e88ac283df 0x9d61dd897283df 0x19ac3f78143100d 0x43408881ef01e2) (w 0x124425883a310f6 0x355c1e3840083df 0xf9449e43ff8746 0x7bc07984a70a83)) (q (w 0x19920f7c4910962 0x10043358d5700ba 0x3c428685111942 0x7bc3f7886701c2) (w 0x9d624882750fc2 0x2fa425184191765 0x38413a80a90802 0x1f843f7886701e2))) (q (q (w 0x7bc28685110922 0xcfc45640a9800a 0x2eac0a588050212 0x1294433854710e2) (w 0x144c054876f01e6 0x504248800503de 0xd6c1028318800b 0x192c26a8a1a8153)) (q (w 0x7be3388cd10c92 0xffc26a84430c91 0x1f1c084841f0fae 0xe344b742758226) (w 0x9d4017896b0632 0x22b43ee83e502a2 0x3cc25284a7067e 0x42424884b10f8a)))))) (q (q (q (q (q (w 0x50443d81130f8e 0x71427b4275800a 0x355c3818029132a 0x1f7428c84010d8e) (w 0x42408987c7115a 0x1f5c3e4833f151e 0x124425284a7083e 0x1f14079827509ae)) (q (w 0x34ba13ac141000a 0x1504258444381e6 0x3cc253827510ce 0x143e287c90fae) (w 0x11843b642758922 0x1efe2f88b448a83 0x9da3eccbc30fe5 0x1b1c37986ab0d72))) (q (q (w 0x18b418f8a64900f 0x1aac35f827690e7 0x166a13bc3a70dea 0x135440348ad9656) (w 0x258c06682770c5a 0x1ac426a8872819b 0x19d433884010dea 0xf941e680cd022a)) (q (w 0x107c31a8491078e 0x19cc08c40cd808a 0x21ec1db80cc84ef 0x3212066c4910962) (w 0x129a403c3b7078e 0xbfc24884a5019a 0x16fc30340cd84ea 0x21ce1738a6285ff)))) (q (q (q (w 0x7ba066c7ef0199 0x2c0436241ef8cea 0x24ae1a2862c9193 0x271e65a8a2111c5) (w 0x3dc27584f31909 0x28860128ae89437 0x28f6012802b04a5 0xb9c16e8ab91945)) (q (w 0xae450d8409147a 0xdc432589710876 0x114061863507ea 0x2b5443d84910962) (w 0x9dc5864ae995ae 0x1140618a3d04ef 0x1d402c4b019176 0x3dc45d4b2b813a))) (q (q (w 0x1d7e0ef875e968b 0x2df62d885af0c59 0x181a600c6b710bd 0x22ea601c4330876) (w 0x302e31a84b1008a 0x2994403832111b1 0x19c435883b5075e 0x21ec24884b1008a)) (q (w 0x7e41ad831894cb 0xc5c0ff8778986f 0x25ba625c1ef060a 0xc5c18c82530716) (w 0x312c634c029005e 0x18d4253841f186e 0x21ec24884b1008a 0x349a625c76b0efa))))) (q (q (q (q (w 0x32ae31a8c9381f6 0x1146558c4b0949 0x1dac43d84910962 0x107c63481ee9897) (w 0x29ba658c4a7186e 0x19c43628b0d06b6 0x31a42534cbb8cd6 0x246c10a8cbb01f6)) (q (w 0x1dac56b8c4b022a 0x11413a86350efa 0x312e43d84910962 0x30c02286351601) (w 0x16c5324b0195ae 0x128c0ef802d02b6 0x2c0418d8ae90676 0x1fbc3f480db0186))) (q (q (w 0x42413a8635019a 0x2ba643d84910962 0x192421d862f0801 0xe2c3658b018c96) (w 0x10ec3614c6985aa 0x331e324864b0c5e 0xf941e6822d04a1 0x331c1b986c50d72)) (q (w 0x2362634c9ab18d2 0x7e4440880706ea 0xc0408a88c103fe 0x107c43d84b1008a) (w 0x236624884a5094e 0x32c41828c690629 0x18d446c8ad7186e 0x2b5443d84b1008a)))) (q (q (q (w 0x124425284a7083e 0x31a40018cb098d3 0x12c40228635094a 0x31a656a887b0922) (w 0x2b5c48d82151975 0x12c402282750c6a 0x3ec56a887b0922 0x31a46558ae901ce)) (q (w 0x11413a8c4b15d2 0x2ba643d84910962 0x258e01683b512c5 0x124425883e514c9) (w 0x23040fe88d894cb 0x312e31a88ba91b3 0x12446054c69808a 0x17543254c0b90f6))) (q (q (w 0xc040fc88809977 0xc14658488183fe 0x1146494cb1862e 0x16266ec63519b7) (w 0x18d45a24cdf813a 0x21e442f4b458186 0x1a3434886d30d76 0x128c53884ed0232)) (q (w 0x1024012802d0056 0x11456a8635168a 0x21ec06184910962 0x13bc53284a28d77) (w 0x11456a8635193e 0x21ec06184910962 0x1ccc65148798d76 0x18c436586ef05be))))))) (q (q (q (q (q (q (w 0x192c3248b010876 0x2a74190821d09da 0x28f412784a314e2 0x21e4012802d0056) (w 0x9d431a80cd0d76 0x2b5424884b110f6 0xd0432442df95d2 0xae432546bb8c62)) (q (w 0xf9454e825119a2 0x139c56a86ef0d26 0xc541e386bb09da 0x7f40fc8c0b060a) (w 0x129425384b10c6a 0x18d42528cb10922 0x1244258804515aa 0x11431a8c9310f6))) (q (q (w 0x21e643d84910962 0x10ec2ef84ed17ad 0x24243258b01042a 0x2f9439a8371197a) (w 0x18d416f887911b2 0x12c40228ad504ea 0xb7e574887b0922 0xb5c12882b90c15)) (q (w 0x213c23088628c17 0x7f445d48799002 0x94a46cc0450c6a 0xc0c634802904ee) (w 0x129c02288d9062e 0x9de43d84910962 0x1b1a46cc1ff10f1 0x107c27b8703078e)))) (q (q (q (w 0xf3437786f694cb 0x1bbc38c4ae9878e 0xc5a5a2c3c715d2 0x9de13b830511b2) (w 0x9dc2d5877110b9 0x9de16f8275019a 0x1e5a46cc4230b7d 0x258a605c84f0a0e)) (q (w 0xfea4b1c3cd07ca 0x9d466e43fb87e6 0x21ec24884b104ee 0xb9c20d8b4e98d3) (w 0x28f41f8885f05ca 0x286c20480250056 0xf344b184a30fde 0x258e31a8491078e))) (q (q (w 0x12c402280c31895 0x30c13a8962969f 0x1244258804504ee 0x16d213bcc6910f6) (w 0x7fc20f88070dee 0x2df446084a5094e 0x258e1e684910602 0x2424634c24707e1)) (q (w 0x1c0427b836b0836 0x7fc64c862d09aa 0x128438683010922 0x93410a86c49927) (w 0x85415b82be9963 0x18cc0f58b0d06de 0x128c31683af100e 0x17744b18c931932))))) (q (q (q (q (w 0x12445be83c7079a 0x26ac33a87350ce2 0x17760fc81ff0602 0x1c02319c21d17b9) (w 0x230264cc4d5068a 0x258a682c0fb03fa 0x2972688cd050ce2 0xb9c251839507ca)) (q (w 0x12442ee83111926 0x344407c8d050cea 0x32c22eec115022e 0xc4c1ad8355161a) (w 0x2df42ee8a5d8602 0x19c433584910602 0x177608a81171a0a 0x128a649c2471211))) (q (q (w 0x18d42ee4cb193b6 0x2bf450d45dd84ea 0x1faa688c3b51202 0x21ec25882df0bba) (w 0x3442689c49104ee 0x45c2048491078e 0x33413a8635022a 0x21ec24884b10bba)) (q (w 0x344668982df04ee 0x1fd43f4875f0fe5 0x139417282e70e9a 0xb451e84a30ed6) (w 0x12c42ee80cd1a22 0x9d4248827710f6 0x2df45a2427785be 0x139c334830d06aa)))) (q (q (q (w 0xf8c1d782530a9a 0x12c4022863507ca 0x21745f4430d8922 0x128c2eec4a717ca) (w 0x21ec0228635061a 0xc3624884b1078e 0xf8c2a883910cd1 0x12442ee80450c6a)) (q (w 0x17761e380450c6a 0x17743afcbf30945 0x24ac18a45dd8922 0x2ba44038305168a) (w 0x2f94253892b8922 0x124427384ed17d2 0x17741864ae9878e 0x9d4248887b0962))) (q (q (w 0xb7e3f5827705be 0x153c01681cb0811 0xc3613a84910946 0x19c43358a5d1175) (w 0x21ec24884b1008a 0x34bc07d80e70c6a 0x124413a81ff156a 0xe442a845dd85be)) (q (w 0x8b41908a530696 0x10cc39086970d6a 0x1145538aad15a6 0x15ac1738297055e) (w 0x2aac12786290c42 0x9401584131a8e 0x139c27684ef0812 0xb7c13b82750c6a)))))) (q (q (q (q (q (w 0x12c443d85dd019a 0xc3413b422d8922 0x3362ee80cd045a 0x8b632d865910ad) (w 0x24aa13bc3031619 0x196455842df879e 0x10264008861061b 0x10222eec4c91345)) (q (w 0x201a34bc8630a16 0x195a403c3af079e 0x268e0de892b88aa 0x332529c65d1561) (w 0x1c2c1fd46978d2e 0x2a7c1ae87270a22 0x30dc18c8acf0b7a 0x1244252877109ae))) (q (q (w 0x2ac43ff4aa783fe 0x231602088c4968b 0x8b45f9c3b50f5d 0x2c8c4014d118922) (w 0x32843358d491562 0x124432c87af0776 0x344e0ff8ab50a16 0x2ce428480970341)) (q (w 0x17c422a8365051a 0x195c0b8816f17f6 0xe140eb81b9037a 0x1f04404879f0252) (w 0x18d46888d130f02 0x3ec07c80db0a16 0x93a688c01701ce 0x34445534d13807a)))) (q (q (q (w 0x344613a8635019a 0x1ebe32f882b0f5d 0x231425a80431a25 0x1444286883b118b) (w 0x344443a87af10b2 0x2ad455380fb01ce 0x18d4248869703fe 0xe5234bc0cd04ea)) (q (w 0x13dc1ae89ab04ee 0x1bbc36a8cd10e12 0x30dc20f885d04ef 0x11da384c4a5094e) (w 0x23141f7831113fa 0x2f9437e880700c2 0x124420086ef0da6 0xb940ea47af81ce))) (q (q (w 0xc446688395072e 0xebc3d7483b83f2 0x1d6a4fec6350f5f 0x142c50a81df174e) (w 0x124425184e5019a 0x75c2ee83f09a23 0x34443ff87950252 0x197c3f845dd8956)) (q (w 0x106c2ee87770eca 0x27f425184e50d86 0x36c28584ab10ba 0x145c28c870901f2) (w 0x18d434b80cd0a26 0x1eba2eec49104ea 0xe0417e47af90da 0x2f405c81bd0546))))) (q (q (q (q (w 0x16c3b0847b0142 0x106c59c83f1142a 0x1ebc25186c3082e 0x141c0f282a702e2) (w 0x215c404879f0252 0x177443687810f82 0x1c2407c80db0a16 0x33428985170a32)) (q (w 0x124413a86350d2e 0x2b3c41142fd802e 0x3ec07386750802 0x7fc5538ab5118a) (w 0x1a5c28b851905fa 0x33413a86350922 0x151413b851c85fb 0x29a4369860f0e1e))) (q (q (w 0x129c26b8c37083e 0xb9c1248873094a 0x1776210860e84ef 0x1e0a34bcc110d85) (w 0x2d1442c45418a82 0x92426886968e13 0x29442ee84008d2f 0x183c2108a688bbb)) (q (w 0x7e4188839d0a92 0x21cc2ee8be5118a 0x124413b82e70492 0xc4446247af8a1a) (w 0x2fa42a38be5073a 0x92443987af0946 0x1ebe248827705ce 0x1084534835b0729)))) (q (q (q (w 0x9245e1860f0c86 0x20ec462482385ce 0x100437786a917ca 0x128c28b88230832) (w 0x3e43d7869710f2 0xb9c439824904ee 0x33413a86350922 0xd8418c427785fa)) (q (w 0xc1433a42fd83f2 0x1dc418b83bf17b6 0x1ebe0ff84a5094e 0xefc182843919c9) (w 0x124425383170f5e 0x13da3d7c1ff0c6a 0x128c56784d11942 0x2f94335870d076a))) (q (q (w 0x1ebc07c80fb01ce 0x9dc0ff8ab5118a 0x33413a86350922 0x12d408a866284ef) (w 0x107c27b8a650e06 0x208e08a80d08f5f 0x18b421f858d0ded 0x1be44b18401042a)) (q (w 0x19c433a888103d6 0xd640bf8823001a 0x135c5fe8b7d1a0a 0x129c20f8301062a) (w 0x23040fc8491094a 0x258e08a84b48df3 0x144c650866b05be 0x135c20f86f90f5e)))))))) (q (q (q (q (q (q (q (w 0x2df468284a5094e 0xb7e248830117fa 0x10d41b58c9307dd 0x1c5c28e87010872) (w 0x1bd4316883b09b2 0x2df452e81f90c66 0x19ac3388be501f2 0xb7c07386630d46)) (q (w 0x18d4248830117fa 0x190460e46339a0a 0x1a8e1938325043a 0x9d413b86330199) (w 0x2fa41d784a28c67 0x2df46508be50a22 0x341416f80e70cd6 0x18cc248830117fa))) (q (q (w 0x9dc06682750c6a 0x2b3c26884f685bf 0x19c43358a5c8c67 0xb7c0ff88c101ce) (w 0xc046828b7d17fa 0x9d431a849104ee 0x10e408c84b484ef 0x2f9400684010d22)) (q (w 0x39c07d86350922 0x46610e858c801b 0x1fca16fc87310d9 0xf9a37cc7e90cbe) (w 0x1faa1f3c2e50392 0x28543a647af84ee 0x1ffc32f88089077 0x27f60728a1a90e7)))) (q (q (q (w 0x308a0c2c1850735 0x4545354a158be2 0x28f40c08c489437 0xfc252ec63505ce) (w 0x10d41f54a6b804a 0xca410d8674954f 0x281e1b88a1b140e 0x1cac51e82dd0d81)) (q (w 0x29744fe85df1892 0xc1c10d82150b5a 0x18d4192832918ce 0x60c1cb4a5d86e2) (w 0x5c1464183830e 0xa3600b8364830f 0x28ea1b2c01706f9 0x5c518437d802e))) (q (q (w 0x5600b80149463 0x7a00dc0170035 0x5c589401f802e 0x2c4e00b8bec9477) (w 0x31aa2fcc0170bf1 0x5c1534b39802e 0x5e00b8c3a854f 0x28860df8a2101f9)) (q (w 0x1b125a2c0150e85 0xdbc36446f18de2 0x1ebe12187ae97db 0xed43d74c119842) (w 0x31ae1da8afc9877 0x2122649c9fd094d 0x2c746a485b31a8e 0x1431a84910ad6))))) (q (q (q (q (w 0x1f62424c7af0486 0x2ac432b86590b96 0x15143ef87f5070a 0x144c28582771822) (w 0x2aaa672c243019a 0xd8a209c413155a 0xdac2bf8363853e 0x3f41f88a1b048e)) (q (w 0x28846238bc30826 0x1ccc6448c3b094e 0x1bbc34586d90e4e 0x15142a384ed17d2) (w 0x33944248c1109de 0x124428885130a1a 0x1431a8277019a 0x1cea209c2430f5e))) (q (q (w 0x2802345c015003e 0x280611d82f10bd2 0x90c20982771759 0x103c0c283949443) (w 0x1431a80cd05ce 0x20ea0c2c2430f5e 0x108c68187f3174e 0x139436183bb091e)) (q (w 0x2e9c3a6440f8fd2 0x61437787f307ce 0x1dac0ef840f09e6 0x134451085190fd2) (w 0x18d413b8c1109ca 0x1ebc066850b000a 0x1cf20c2c4130486 0xf9e00a801f0036)))) (q (q (q (w 0x103e329838706f9 0x11642e585e50fb1 0x196c0ef85651846 0x1fa43b587f50fda) (w 0x304427284d11092 0x3342858277000a 0x1f660c284130486 0xefc1dd8cbf140d)) (q (w 0x145c3d780050c6a 0xdc450d80cd0a32 0x20ee0c282430fb2 0x1b0c629802b159d) (w 0x128c2538a5d0306 0xdc41fa8a1b1076 0x6143ec85170a32 0x9dc06684910826))) (q (q (w 0x1ebc12180050c6a 0x1da2002c7af18d6 0x1292066c00504ea 0x1fd43c1818581e6) (w 0xfd61808bfc84ef 0x2f92209c439154d 0x6c5a247af87ea 0x7c38e47d9803e)) (q (w 0xe1c0c3483b802a 0x308c3088b2c9093 0x1db2503c5650c72 0x1dea510c7df01e6) (w 0x12443d74a5d8c36 0x2a9e3448be28f5f 0x53c33a80410969 0x12440e880e11aae)))))) (q (q (q (q (q (w 0x2aac20c84009557 0x128c0168a9b1766 0x7b2556c89b0922 0xc9c1b78b458b06) (w 0x1b225fec4af064a 0x1fa2608c35506b6 0xcda61dc77701e6 0x2ab2635c385046e)) (q (w 0x1c62556c5110a1a 0x286c25a8bfd06d6 0x3f46298007018e 0x15ac2be47198c6a) (w 0x32fe5fd81bc97fb 0x216a5cec3871739 0x1ebc4ed4ce5941e 0x14442868aad0ed6))) (q (q (w 0x129451084a30012 0x3cc3f949db8922 0x3e43b54d118f02 0x1592689c9390eca) (w 0x196c3f84d1d83b6 0x344c28584ab0a0e 0x3cc3bc4d219876 0x3482693c7eb1a4b)) (q (w 0x1244252827713b6 0x31461c38c5093b7 0x348600e80130e75 0x5b40c380930e75) (w 0x34840d0819d02de 0x5b4025873a9a43 0x75c0d0819d0116 0x12444a884a28097)))) (q (q (q (w 0x1ae43d787189a57 0x328437784010d0e 0x1a1e28685110922 0x24002817b075e) (w 0x124425284a3005a 0x1c664ed8d2b0282 0xeec20087af1295 0x124425284a30012)) (q (w 0x1e5a69ac50d0a22 0x34d43f58d398516 0x339238ccd2b0e32 0xa345ce8c510212) (w 0x1ee4605865b140e 0x5ec0eb8c21109e 0x124425280db0a16 0x1e5a38cc71913b6))) (q (q (w 0x1c644a580f91202 0x1c6624884a50946 0x1e5232ac5cb0ca9 0x218a4edc1d703be) (w 0x1c6624887191202 0x7642a984750e89 0x25c5f34c218382 0x6740b78171030e)) (q (w 0x17bc1468c870342 0x6f2672c76718a2 0x33943bd8bfb129e 0x196432b8d111842) (w 0x142c6898ab1070a 0x253e248889b01b6 0x308618d88cb1371 0x2ac432c89810fb5))))) (q (q (q (q (w 0x253c28580051a57 0x7743a34d35955a 0x154c23a8d4983ae 0x22c59d44758382) (w 0x1e8c38e828d002a 0xb3c4468bf10672 0x105c006488d88aa 0x5c4446803b0036)) (q (w 0x36c18d84ab02da 0x26e222ac4550252 0x195c22a8b3b919a 0x4a41c281b9037a) (w 0x14342a1831b0a16 0x3e423a845581f2 0x226c4a78d351842 0x29e223ac005155a))) (q (q (w 0x141c3b38365051a 0x344c61d8d1101e6 0x194c1c18ba5094a 0x1d324a7c491045a) (w 0xa341438a0703ce 0x196c28387a50ed6 0x79c417874494f3 0x1d9c1468a070382)) (q (w 0xda41c18a7901e6 0x30ec283865b0ca6 0x253c44d80db1a26 0x18e42808c82929f) (w 0x17ac14685c311a2 0x1ed442b879506ca 0x1a4a1b2c383045a 0x26043e8438386b6)))) (q (q (q (w 0x11d44a78461000a 0x2fc223ac7190a16 0xce42a1812903ae 0x1fc0b68730929f) (w 0x2f7c094815b054e 0x253c42c81e50a0e 0x129406d80f90f42 0x1f0c13b87f50672)) (q (w 0x12ac38c84750fba 0x9de28580050922 0x3c40a7860115a1 0x1c660788aaa88eb) (w 0x1e1a53cc0251481 0xdac5ff4aab83ae 0x6c00a871c955b 0x13b423a8866974b))) (q (q (w 0x10e408984d10a8e 0x76c6894475937e 0x11d43f481c1111e 0x30b413b87e10ed6) (w 0x1dac23a87e90cb6 0x9dc272850b0956 0xdac1b144758fc2 0xba4417839d0c1e)) (q (w 0x26fe17680b686c7 0x66c0d081a7051a 0x2ab450d4c218116 0x13245c94aad8612) (w 0x12ac09081270e86 0x1f14277878903ae 0x9dc3f48475000a 0x11d40eb84ab17e2))))))) (q (q (q (q (q (q (w 0x9dc3f484ef0f12 0x19ac2b58aac9727 0x196459183bf0fda 0x129c3f087f30fd6) (w 0x185405b4aad8922 0x22fc0de818d06d2 0x2ab41b1874d013a 0x1d0c01d8079024e)) (q (w 0x142c06d8103020a 0x13b437985470a8a 0x14445f486d909a2 0x13bc3c481d70fc2) (w 0x9dc23a80050f8a 0x2c8c30d87ec8c2b 0x1fcc3f58aad0cb2 0x3084343874d06c6))) (q (q (w 0x48409387430046 0x1e94272850b02a6 0x1bcc2a385450282 0x2fa436c84d109da) (w 0x1e240eb87e10a22 0x11d400287c509de 0x1fa430a8b9304ee 0x12ac03f842c8047)) (q (w 0x1f14277878903ae 0x185413b8475000a 0x1fb20a9c0230fd2 0x1284343802b17fa) (w 0x1fac55686591646 0x144437981410fe6 0x1426884ed0fc2 0x5b40a987430076)))) (q (q (q (w 0x13942858023054e 0x1e9430a847503ae 0x1fa413b84ef0f12 0xa344ec8186885b) (w 0x1d3404e81bd070e 0x54c3a1842d06c6 0x8c153816f02da 0x1e2436c81d70c2a)) (q (w 0x13bc2a2854717d2 0x139428587e90a22 0x11d43d287e104ee 0x283c0848b9c8047) (w 0x196c2488a150fda 0x196c1468a0682a7 0x10b62688c3e86c7 0x252c209461589e6))) (q (q (w 0x150c3f087890c2a 0x27ba30ac02304ee 0x1854343c36301b6 0x11d401181df02a6) (w 0x1e9413b84e50a16 0x54e38c88668047 0x6f423ac23717f5 0x54c3b58129118e)) (q (w 0x1834174874d03b2 0x196432b87f30b96 0x2fa43c48ab1070a 0x142c28884ef0a8a) (w 0x143e287e104ee 0x9da30ac0230fbe 0x18545d6442d885a 0x4143a040238046))))) (q (q (q (q (w 0x26043ff46158206 0x2884433876c8db3 0x286c1a3882293b3 0xc5c253802f0cd6) (w 0x12441fa83010f5e 0x172c5c543478d42 0x19643a286570f02 0x27be558838503b2)) (q (w 0x219c4f74a2181e6 0x27642a2850b1442 0x32842888be9068e 0x1dbc26884ef09da) (w 0x31724f7c02304ee 0x1e042e58ce514ba 0x2ac41c286590cae 0x142c06d80f317ca))) (q (q (w 0x2fa41a389d90a8a 0x13bc2768ca10a22 0x8c13b876f09a2 0xc0c63049ef93de) (w 0x15d42b782db062e 0x1e0462e86070c1a 0xe1432b86590b96 0x124425388671562)) (q (w 0x15be3b785110a16 0x27642b789ef1a25 0x1dbc6508be9068e 0x1444277854509da) (w 0x15be011827709a2 0x213a433c113151d 0x124425386dd077e 0xb6c64d49d9902a)))) (q (q (q (w 0x8b40e2835d101e 0x276440a850b0e12 0x15bc3bb8c3b10ce 0xa34690422d8046) (w 0x186c400456f8f4e 0x75c2b78c511006 0xde230dc03b0f16 0xe743068341057a)) (q (w 0x1152384c2e9105e 0x2f9430d800503ae 0x13b4379834701b6 0x50431a851117d2) (w 0x8c11684ef09a2 0x2cec285827709ca 0x1406d8be50c36 0x1bcc1a384e50a16))) (q (q (w 0x18d42888be909da 0x8c277822d0282 0x2ffa22ac27709a2 0xc542b5886786aa) (w 0x19ac59183051006 0x102440483bf0cb2 0xc52204c4a70c6a 0x15ac335830510ce)) (q (w 0xde2433c4a7077e 0xd4c1cb83150606 0x219c62e85d10096 0x1bcc27284910956) (w 0x9dc26881410c6a 0x12e00287c70102 0x23c1bcc16f030d 0x219e14681a1033a)))))) (q (q (q (q (q (w 0x1e9c025880318a2 0x1c243a7878b03ae 0x142c27284550812 0x15142a386db0922) (w 0x2fa427686f3068e 0x8b40a086350a22 0x9dc268802309de 0x61c17980b68097)) (q (w 0x6f40b7818d070e 0x1cec093809d036e 0x2040258103020a 0x124420487090e9e) (w 0x1b6c2a385450a16 0x1e2c0eb87a708aa 0x1bcc1a380050f8e 0x18d42888be909da))) (q (q (w 0x1344277822d0282 0x1cea025c02304ee 0xec30d8103020a 0x1394285878b0096) (w 0x2fa427686f3068e 0x8b40a086350a22 0x9dc268802309de 0x5c4195888c8097)) (q (w 0x6f432b870902da 0x4a41c28d2b054e 0x12ac4c087a31556 0x1b6c2a3854509ca) (w 0x13b437983470096 0x50431a851117d2 0x9dc268802309de 0xcae002850b045a)))) (q (q (q (w 0x1f6c04e87090e95 0x2ac41c28659037a 0x1026555871d1116 0x22a40de84750cad) (w 0x4a40eb83850cb2 0x41420483391562 0x151c2a2832b0206 0xd1c002804b0db6)) (q (w 0x14445f484ed0de6 0x13bc26881410c6a 0x8c285822d04ee 0x1e644f08c5c8657) (w 0x1e7c10982370b96 0xe1432c88a90cae 0x1e1c4668ab10252 0x1bcc1a3804b0656))) (q (q (w 0x13bc2a284ed17d2 0x134428580050a22 0x50431a802304ee 0xba434b404b845a) (w 0x1f4436c822c8657 0x129a204c04b000a 0x147420f871717ca 0x1c1a22ac4d1187e)) (q (w 0x11541fd870d068e 0x11d624883f509a2 0xc044d581410c6a 0x9dc116804b0812) (w 0x1aac105404b8046 0x19bc11582be845b 0xe441c6835b0d6a 0x10fc38183030b0e))))) (q (q (q (q (w 0x1d4c18c84390882 0x1b0c27b8151062e 0x107c014802f0002 0x3cc3b784a70dba) (w 0x134400284910a82 0x12c2a1802304ee 0x22416c880e8813 0x5ac0c4829b0fc6)) (q (w 0xbc33586810d36 0xd740e288830632 0x10e425a8111021a 0x15043b784a7187e) (w 0x12c2a184d10922 0x1024279802301f2 0x150c4ed440984ee 0xfac02084548883))) (q (q (w 0x200a22ac41307e2 0x36c1e68363142a 0x11644a884a707d6 0x12443d3865b0aca) (w 0x102422084e50a16 0x12c23082770096 0x23344dc878a8883 0x11062048441000a)) (q (w 0x13ce00284610f8d 0x206c279898112a1 0x8c24884090882 0x2d1431644098096) (w 0x150c23a82768883 0x102418d80090096 0x15cc105404b8046 0x198c38086ab0c5a)))) (q (q (q (w 0x5fc1b088230cea 0xc54253802f06b2 0x2402580f91182 0x102418d83f50602) (w 0x134400284910046 0xdec0c3402384ee 0x15ac5f1404b8702 0x14440a98be882ff)) (q (w 0x1b741df886282a7 0x8c13b882d02a6 0x102624880f3094e 0xe4c14d80ad0111) (w 0xcdc0b583690312 0x19ac11b86810d36 0xc642c3802910d6 0xd74314830302a2))) (q (q (w 0x43420489ab038a 0x10fc25a81090222 0x129c20f842d0872 0x1e0c0a987f501e6) (w 0x1f7413b84d10922 0x8c405882d000a 0x2b603c84248113 0x75c08281030e62)) (q (w 0x13bc09487a1129e 0x202c19c84ab0a86 0x8c00287dd0112 0x107c22a408984ee) (w 0x20b42688c410836 0x8c3fa80890922 0x20ac22a415384ee 0x54c21a8089105a))))))))) (q (q (q (q (q (q (q (q (w 0x124413b80230fea 0x32841a387f48113 0x144427784ed17d2 0x8c416827709a2) (w 0x26ac23a41538112 0x2240a987f50602 0x8e13b8023105a 0xb40228d551175)) (q (w 0x128c54d84b10a9e 0x124443d889b0186 0x355c55f84a68113 0x2fa20a9c4910e32) (w 0x54e0a985510866 0x12c41d1876b03a2 0x8c248808910f6 0x114655889a8113))) (q (q (w 0x9de43d84910962 0x23541a3c3b515d1 0x1dbc13b8cab0727 0x21ec24884b1008a) (w 0x61213bc0230112 0x12c413b81d102a6 0x1244044887b0ede 0x44c43d40898046)) (q (w 0x22413bc76b02a7 0x12443af44098046 0x1ebc1e38be8885b 0x10b41c9831b0012) (w 0x21ec08b84b10812 0x1244044831b0012 0x1adc0bf40898046 0x15cc64c862c8727)))) (q (q (q (w 0xd1c61444098cea 0xd1e2488ae9078e 0xc5c18a8c1f0811 0x1d7c2584409894e) (w 0x8d4454442d8922 0x2fc408281030e86 0x150c25587df03ae 0x232c3e287890212)) (q (w 0x11d640384a688ab 0x15ac2db85f90fd9 0x3124015857d0afe 0x1e9427286350942) (w 0x1fcc3f5865913da 0x45424884b1008a 0x1427784550f8a 0x8c43d8141085a))) (q (q (w 0x28c02c44f38112 0x29e462440a38462 0x12c402286350942 0x13bc22a81150922) (w 0x21ec0028141085a 0x12c431a84f308ea 0x115408a84e70922 0x21ec0a0842d09de)) (q (w 0x8c600280890046 0x5400f801b0041 0x13bc118878888ab 0x12c2118c023085a) (w 0x13ce248847599ba 0x11421683470461 0x50431a887b0962 0x22601184910112))))) (q (q (q (q (w 0x2eb2118c16d054d 0x8c13b861b8112 0x1e40b6874284ef 0x1e940ad82a700fe) (w 0x12444a584a28d03 0xf1c4038c928db7 0x1e2236ec4eb0922 0x2e7425886dd0d0e)) (q (w 0x45408b853103be 0x196c43d81090c36 0x1b6c27287a50fd2 0x124413b81410c6a) (w 0x213a13bc0890046 0x30ec253861b876a 0x1f42343c0890922 0x22434380050db2))) (q (q (w 0x2fc405686148db3 0xd6c64e40ad8956 0x1c062e58a108db7 0x1d642cf859b10ae) (w 0x99c040825910a2 0x36c264815d079a 0xf1400287d10956 0x167e18089ab13b6)) (q (w 0xf3426a86751839 0x23042048807005e 0x2b42cf84a5094e 0x4544d5879513b6) (w 0x12c402286d90602 0x1f44343887b0212 0x8c0028491102a 0x32aa056c2770112)))) (q (q (q (w 0x1244258804501e6 0x167e13b802310f6 0x12943b784090ef1 0x15062a080ac8d0f) (w 0x196c25587f10f15 0x1143b786dd0a62 0x124425284e50962 0x1504230887b021a)) (q (w 0x8c13b80ad0b3e 0x141c5ce83628a83 0x42406d865b0b3f 0x1d940ed85310ece) (w 0x21ec05683011356 0x8c2a0815304ee 0x54c18081150d0e 0x21ec25880450a82))) (q (q (w 0x54e13b80230922 0x33722a0ca1506c5 0x14c42cf46878282 0xdbc484459f8cb6) (w 0x150236cc49b188e 0xdac48445418a0e 0x752381c1ed0d92 0x1cdc1b483971422)) (q (w 0x281c591865306a6 0x4c00c87bb0a62 0xf1c36c859f003a 0x1cd432d8507079a) (w 0x3ec33386a517ca 0x39c0a08635008a 0x1a1c4ed80db0212 0x21ec05684910962)))))) (q (q (q (q (q (w 0x22413b80f90046 0xabc1cd470982a6 0x2844484870303aa 0xdf43cf8369051e) (w 0x1e6436c8b2313be 0x14c41e683c7173a 0x276c38487850cb6 0x1cd435286b70d0e)) (q (w 0x3ec5f286670ce2 0x18d400280e701f2 0x12c402281090282 0x54c011887b0922) (w 0x2b60448277015a 0x20ea343c35d0cd1 0x6c34547098036 0x129c1da88788d17))) (q (q (w 0x22605680890922 0x1c66017835b18f9 0x45446083150812 0x129425380890602) (w 0x21ec2588045015a 0x9dc0a981410c6a 0x22601180050922 0x1fd2056c4ef0f41)) (q (w 0x174430641538112 0x102641584a684ef 0x12443c1815301e6 0xd1c21641538112) (w 0x12442588045105a 0x8c04487f510f6 0xdbc16d839a868f 0x1bdc36d8703085b)))) (q (q (q (w 0x119c20084d50c5a 0x28440ea807307e2 0x282c0c346f78602 0x1b6c38182ad051a) (w 0x197c2fc85c310c6 0x21ac18087c30fba 0x1bdc43a47038a0e 0x216441584a30e06)) (q (w 0xf341e386d9068e 0x54c0a0800503ae 0x19c407c87a101b6 0x1a9433c8be50e6a) (w 0x11407d86670d6e 0x8c43d84910962 0x2243fa80e7105a 0x21ec0a9814109e6))) (q (q (w 0x102401180890fea 0x7b2011c4910112 0x10cc2004089856a 0x154453a8c6f1aae) (w 0xe8c289814301e2 0x19041bb844082a7 0x32c21a3c325064e 0x8c2204c9fd0cea)) (q (w 0x39420442318242 0xb8c34b40e581ee 0xef42ef84a30dba 0x1b4c33386c10e6a) (w 0x11c0f686b70d7e 0xca42c282b9060e 0x124425a8c67064a 0x129c01283ec81ef))))) (q (q (q (q (w 0x141c1184409876e 0xedc652444183be 0x129c2338a6a89e7 0x199c39a83bd0bbe) (w 0x7b435b86bf0da6 0x18bc21d85850572 0x22d408a864b12e2 0x12c4022800506e2)) (q (w 0xef6011887b0922 0x1b6607080f10ce9 0x13ca37bc2910739 0x1407b47038742) (w 0x15b428c85170a26 0x3de01183711436 0x191a2b6c41b07d5 0x7411847538baa))) (q (q (w 0x12d401e83ec8ebf 0x39462947af879e 0x12442798409094e 0x45c01183711436) (w 0x16ca07bc0f7095e 0x4a434047f18ad6 0x1a063ef87c51196 0xb8c3f582090c65)) (q (w 0x1c3435586f90d2e 0x3c436c85630cc6 0x1a043b584cb01c2 0x1ebc072878903b6) (w 0x142c00287e10956 0x144c3f485190a2e 0x128c27284a701b6 0x3964a584910046)))) (q (q (q (w 0x15f41b486210c91 0x8dc3f5802b065e 0x1f8436e881f193e 0x11408487df0f8a) (w 0x129c06184a30962 0x8c072887b0922 0x18ce00288cb0282 0x2e1c63185cb0b41)) (q (w 0xfc440f841b046e 0xfec25883c50fc2 0x3b40a286d90e1a 0x18cc3b5815301e2) (w 0x1f143f084a70946 0x12c402287df000a 0x8c072887b0922 0x146407b40e59296))) (q (q (w 0x1f8407283bd0a2e 0x16c4d240e58046 0x344ed841b07e2 0x1ebc25380db01f2) (w 0x145c28980e50922 0x3de0a083390046 0x1cc32f832b0f01 0x106c33c856307e2)) (q (w 0x30ec006866703b6 0x39c07c80fb1a26 0x1dbc3d784a701e6 0x142c07280050922) (w 0x139401185170a26 0x15ba0a9c4ab0996 0x166a2b7c2330472 0x168c2fc86338c22))))))) (q (q (q (q (q (q (w 0x1e9c43988090aca 0x1cc2b7832b0ffe 0xfc433c83c51006 0x1e2c33384b5141e) (w 0x3e407d8cab0836 0x129c00680db01ce 0x39400284910f5e 0x18d427285170a16)) (q (w 0x144c3ff81df0282 0x128c011815301ee 0x276c0ad40f78922 0x15920a9c0db01f2) (w 0x1f6a195c65f08f2 0x1cc5d2832b145e 0x105c20d867907e2 0x2f94006866717b6))) (q (q (w 0x8c415381710f5e 0x3e407d84e50f0e 0x129c25180db01ce 0x1f1c3e8812903be) (w 0x9d43e487a3019a 0x394002849101ee 0x146428b85130a16 0x24fc0c340f78046)) (q (w 0x182423b42318096 0xf40e4864307de 0xa6c25a8189072a 0x201c0b5829d0522) (w 0xc14181820b09e6 0x12441ae89ab0632 0x128428980e5000a 0x1b5434e86d30dfa)))) (q (q (q (w 0x145c20f84010d66 0xedc1d080230a32 0x107c28986c3076a 0xe8401185190a2e) (w 0x287a0c4c0f702d7 0x197c2b2427586d2 0xa9e28381df0537 0xa9c3e084410e6d)) (q (w 0x1fc3cb81df17be 0xa9c239875a854f 0x201c02d83ef08b2 0x39c07c81531762) (w 0xe84072889b01b6 0x142c1da83390252 0x145c07b81890a26 0x276c5f842a78046))) (q (q (w 0x5ac44d80db01f2 0x12ac19c82a70252 0x3dc011851301ca 0xa9c4a880f6854f) (w 0x15be2ea8608854f 0x12d42b0803d184d 0x124425588070996 0xeec69346818742)) (q (w 0x145c340800c8dbb 0x141c0ed80e701ee 0x61444d87771a26 0x144c15381890922) (w 0x1b74072850b0046 0xa9c07b81891136 0x62620f86c2801b 0x22c04f828d0341))))) (q (q (q (q (w 0x1f6c239874b0bc2 0xfbc22c85650cbe 0xec25a871d007a 0x141c22084f3100e) (w 0x36c07380f90f0e 0x1f440ef816b094a 0xe8400687a3019a 0x144c28b851901ee)) (q (w 0x8c00284910a16 0x3ec63b400d81ca 0x3cc66d40cd81ce 0x1dbc43d84a70962) (w 0x3de00680e50922 0x22ec1ad83050de1 0x29941b9862f0cd2 0x107c1d08491198e))) (q (q (w 0xed41db8ad7008a 0xe84343416b879a 0x355c5838c62854f 0x331c0b58a6506e6) (w 0xf341db841f0742 0x13ac1ff82a68883 0xa9e1db8045083e 0xc641ffc29d0c1d)) (q (w 0x7bc1c6838f0d03 0x5ac220810d02a2 0x325c1f282a7198e 0xe8401183b707c6) (w 0x12c4022841f0942 0x394006887b0922 0x7be07b854302d7 0xd6c182820b062d)))) (q (q (q (w 0x2fa433488bb0d66 0xe84072800502d6 0xedc43d80450942 0x12c40118c97076a) (w 0x50407b800d0922 0xa9e2f1864a82d7 0x213c2738b870ef1 0xedc1da8491192e)) (q (w 0x7bc0b5841f0742 0x3de011800d01ee 0x614006847510f5 0x39407b8491094a) (w 0x3de14c820a801b 0x32720b5c317062a 0x2f6c31686f5192a 0xad432083750d82))) (q (q (w 0xc9c19286b70d7e 0x124425783cd068e 0x146418d80090602 0x13cc2b68400830b) (w 0x12d420481150cea 0x12441fa8005030a 0x394006831b0012 0xef401185190a2e)) (q (w 0x16006831b0012 0x8c28b851909e5 0xc6c00483f50946 0x124400284a501ce) (w 0x241de80e5001a 0x2172002c00d0636 0x362d785ab1952 0x4243d44005800a)))))) (q (q (q (q (q (w 0x39602583328047 0x28920c2c2cd0751 0x144c43d41ef8a16 0xef62f48598868f) (w 0xcaa1fac1d31369 0x10a42b244098a5e 0x11d603b8a968883 0x1c7a248c2c10379)) (q (w 0x13bc48044b58242 0x17a656c832489e7 0xd1a23ac2f308e9 0x8842c446698226) (w 0x7a43a646878ba2 0x3e00782108dbb 0x84627f8505003d 0x31ca282c2b90c8d))) (q (q (w 0xb3414646f198b2 0x1ebe2838bbc8dfb 0x1d32403c5ef1845 0x140c3ec481b80da) (w 0xb6c2b7481f89fa 0x20ee02f814c9047 0x166a43cc5cd1869 0x2fec32b487b8b96)) (q (w 0x19ac388488b837a 0x22360178a468e23 0x226e1f6803f0b15 0x24fa45dc573094d) (w 0x7344db48d586fe 0x253e1c08336927f 0x2ef24c0c47f0ad1 0x89463b49a58a62)))) (q (q (q (w 0x26de0948c14936b 0x2f3a43dc3c510f5 0x27b61b889d98602 0x275a4f7c1d31669) (w 0x20ba4fec5170c5e 0xebc3614a0b83a6 0x61a50fc4a7094a 0x82a510c2f305da)) (q (w 0x1c644b54a259a2e 0x222238cc0f3062a 0xdac5f64a5d83a2 0x29ae1a981a094cb) (w 0x15a253cc4cb0f5d 0x12c19b4a8f8996 0x2a6e0138318952f 0x1932555c3011355))) (q (q (w 0x119c3614aad8bc6 0x278e4f181ec957f 0x32f2440c1fd1101 0x1441ef4ad986e2) (w 0x15e60ff857895d3 0x2892035c1cf00d5 0xbf43fc41cf8532 0xc643db8770944b)) (q (w 0x28ae515896e966b 0x2cee4ac80f71109 0x18625a2c5c3030d 0x27525c5c5c30542) (w 0x4e41ef42f185e2 0x5d60ba84e293ab 0xa341b385ed1625 0x2e760e287949727))))) (q (q (q (q (w 0x212243dc21310f5 0x12c0de484986fe 0x2c4c2f8828c974b 0x118c2a84b1386ce) (w 0x2ec6094816088c7 0x25a25dec6711821 0x10745344bcf842a 0x2f8e10a891a97bf)) (q (w 0x1a4a5f6c1d112ed 0x87c1284bff8606 0x171c31c4c1d80c2 0x253a610c28d030e) (w 0xb6c608423b8476 0x309e46a8186929f 0x25fa509c5cf1425 0x30a61c28129197e))) (q (q (w 0x9424b6c10512d9 0x7942a04c4180c2 0x311e0fc86c88a83 0x30f2624c5330989) (w 0x196c4504c3d8672 0x23e61d288f89143 0x2e4a569c29715a5 0x76c2cf4b938cb2)) (q (w 0x6261d081888b3f 0x284a629c5ab1a51 0x8846184a138b5a 0xd8e28383629863) (w 0x306a503c507140d 0xe8c5804c1b83fe 0x253656a894c8747 0x1a5a2eec3a10bb9)))) (q (q (q (w 0x76423a469794c6 0x1d7e081875e88eb 0xe8a503c65b140d 0x298c2ee43a395aa) (w 0x2c062328a9e8bbb 0x5425efcbdf0c19 0x31f60e68c6180da 0x8c2649c29f0c11)) (q (w 0x32b250cc04b1432 0x2ae424d4c958b96 0x2ae60b881b88937 0x1d9264cc1fd062d) (w 0x1b5a64dc1cb03a2 0xe5c16a82dd0d76 0x244235dc1d11a1e 0xb6c36544918922))) (q (q (w 0xe344ad4c9d85c6 0x25c443d864a92b7 0x297243dc51311fe 0x5dc27149718212) (w 0x329650188fe993f 0x7d43e185e50b31 0x32ae0e9875a9953 0xc5a59ac1ff1669)) (q (w 0x81c3f14cb1860a 0xe5a65fc0a90632 0x1e7441f4cc799a2 0x92c18c4cdb907a) (w 0x25dc3e6424b873a 0x2c3266ec1d1000a 0x7d419a4ce586aa 0x349e4bb87c69a43)))))))) (q (q (q (q (q (q (w 0xa32694c0050ee5 0x33746944d2b940a 0x34d616a8b0e99bb 0x92c2308c11107e) (w 0x203441c88330ce2 0x444086800500ca 0x352e00287cd02a2 0x253e1cb894f0735)) (q (w 0x33746a54d5599a2 0x352c4bb87c49a97 0x1dc2693c14b1a4e 0xd9c31c88350b6e) (w 0x71407287910a0e 0x1dc619f8d211066 0x20f41738b3104a1 0x1d4a690c8330cbe))) (q (q (w 0x34843b84d4b86e6 0x349c0a3800519ba 0x143f2833f0212 0x2ce405c41479396) (w 0x1f320d3c171034e 0x143fd8005028e 0x1dc605081bc828f 0x140c5d749cb8a5e)) (q (w 0xa443074b3989fa 0x51c6944cdd853a 0x34861608186828f 0xe0a693c4670c0d) (w 0x21fc18a8ae106e6 0x31bc3158623092e 0xe0e2898ca515ae 0x7145c88d0d072d)))) (q (q (q (w 0x35661718cd09a1b 0x2b5465283a50705 0xd7468643838a26 0x172c4be859a874b) (w 0x188c43f864506d2 0x20fa4bec513194a 0x7441c1814b0046 0x8dc00287e51066)) (q (w 0x141c3c84023828e 0x2ebc2928c2c8707 0x34361d58812994b 0x197c2fc85c11949) (w 0x17e60ed8b390f62 0x17e41d489d50475 0x11441d2879108c2 0x8c3f285991026))) (q (q (w 0x51c11b80050956 0xfac1d88ca08047 0x44425780670cd6 0x24840a58151021a) (w 0x20d441e81d108de 0x1440688391066 0x23c4dd819e821b 0x12c1318267051a)) (q (w 0x8dc19b83350476 0x22c0ed81a688a3 0x204e6088cbe834f 0x204c16d85d5057d) (w 0x1af4341822b0136 0x32fa04dc6710cd6 0x34ca115c373071a 0x1b2204dc09b060a))))) (q (q (q (q (w 0xe72341c35706be 0x67a4ddc3971ab2 0x22c0d3822b0136 0x1cbc02d806700be) (w 0x4e4099814b029a 0x76c228843d0212 0xe0c3c88755107e 0x20f41d28c7d08c2)) (q (w 0x203441c87b1106a 0x1604002810d0fca 0x51c2d182370486 0x16e469340238046) (w 0x1b2204dcc630802 0x22ca086c35906c2 0x4e61038c1f0772 0x1bca0a3c30501a1))) (q (q (w 0x12cc4128497188a 0x8ae00287fa834f 0x35544dd82731821 0x8aa228c67106c3) (w 0x119c6b140238046 0x12be25785170dde 0x22c2459c3030629 0x1dca4ddc4b713ee)) (q (w 0x33aa011c0050046 0x44c63385cb1992 0x205a4eac113150a 0xc04192814b071a) (w 0x143f24a858226 0x8e0118a851673 0xc62542c47b175d 0x340a37bc35b0dee)))) (q (q (q (w 0x2b5c25d4ca188de 0x8e0118d288977 0x21ee289887f10f5 0x18441368cb30b35) (w 0x168c2b2832b0c26 0x184400783de8c23 0x168c2b286330656 0x18460f38ba6801f)) (q (w 0x3bc0a4805d08a1 0x69411d461381be 0x2cb41468a8f0856 0x29e42978525175e) (w 0x140ed87b10956 0x69420485f8834b 0x69600281db0956 0x50c4dd850b1859))) (q (q (w 0x9441888213073a 0x12ac173861304a6 0x1e440ed8839101a 0x34ac46845f981d6) (w 0x17e441e8409194a 0x76c0d2833f0f9a 0x20cc3d887910706 0x36c00284ab0ff6)) (q (w 0x25f20d2c02301d6 0x144c49045f9846e 0x7441cb461383a2 0x17e62d185f88c67) (w 0x170c0c3804b06a1 0xcfc502828d0c72 0x20f42a784e50bf2 0x1ec43c881d10c26)))))) (q (q (q (w 0x140d285130ff6 0x11420d2c02301d6 0x37c07781110286 0xfbc1d88b048bf3) (w 0xfa4303497d87e2 0x16ac2d6885d15fa 0x26ee02f867106c2 0x2df442e830f1569)) (q (w 0x26ec0a784ad0bf2 0x163a4ddc0df01de 0x163e4dd8b99028a 0x22c4412843b15f1) (w 0x17c0a74825896e 0x163c0a4897c9377 0x145c2b08459106a 0x203406f80ef0a16))) (q (w 0x3ac3c881db1072 0x20d22c7c83d087a 0x132c21e858f034e 0x20342fc80ef0956) (w 0x3ac1c1883d1072 0x18ec3308023000a 0x1a7834a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(4,1491011),(5,12416630825),(6,876629),(7,2854823456996696715682048081604763418778452128),(10,119860593524869),(11,9408807852128614031513),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,127003794268180),(24,7674638256168252850309),(28,1613989),(37,105015642783906),(43,119989023840511190087385094),(53,436871705521192977),(67,56631426015279),(68,10847144917140509089798),(74,90719708946482),(77,8275537589216073184806884866637890),(81,7305698876042572267655),(83,68010194893611054185111712),(84,55528894341140),(86,9371648620262064889941),(102,2150145887743171664255145149112326),(114,828762948294164630),(123,10773348932546904498180),(128,207993875794555023565875363844),(134,14905446626656480772125),(140,495452588557656105),(156,55528894136325),(163,3025504733163744821267),(169,455608181404255965173260918805),(181,88255274419400942389723140),(185,999920078253432979),(186,999920078253678749),(188,549711270910478341008260219022),(191,88859848225856477404135430),(192,34088081924117),(193,51131451678741),(194,1144046262788087999),(195,102266259734690),(196,32040076413534073967386652),(197,5719867316400044381368080398434316),(201,4503242154706674700492680543191176),(210,633895121188579648975950749721),(211,594281039931447480179178774553),(212,436899747497435168),(223,47832447107091),(231,262473513724754995070386872324),(245,1182075622925584638699248678375628351238979588),(246,10847144907794660253702),(247,140200484135007),(248,118209849516198),(260,10773132750418941878276),(261,10773348923201055662084),(262,10773348927599370608644),(264,1013431426018943123),(275,10846928735012546469894),(276,15052948535398095282194),(277,12214526006),(278,14315123785353289572356),(280,549700692219197857197966205078),(285,127005875363990),(287,1035923583082487942),(288,8486502191234995634310),(292,62128782958640),(293,2213848002167532847113),(299,238717171012993045),(302,56630687752199),(314,55617339886204343890264127),(315,508963388110798895),(316,1806001728584532012),(320,3726656680788855595061),(323,62126567923729),(325,53332018634781),(326,103915527094429),(333,8892344075504718577824),(339,2576121063724932449364843182899244),(340,72544293924463971663061140),(347,30239925592079),(353,4564057206446336809721012212007047),(354,1144046262788145329),(357,84023517582450822507331602),(367,16107003945),(376,8892267488468502978696),(381,572019281995948094),(382,238715522013962260),(383,110016419044542853218402348),(389,11953940565911115702276),(390,140203907596471),(398,9445746394416463446176),(405,8892344075504718569632),(406,2089330846582459044890558647549956),(419,572010484829167638),(424,104466222637213),(432,14905541230839514701856),(433,631417430304035347223014514836),(434,631421661618267547455279857692),(444,783720904035377307),(446,9445881505701738938530),(449,123709889871900),(457,118478530806414892184436742),(463,80273342496835),(465,15053115172981817532478),(466,6752255957654843891732),(467,213861857525859),(468,1144046262788087982),(469,896305396087570564),(478,1085495069048692902),(480,12027736550504854511622),(481,1613956),(491,13503584177088541343790),(495,117661570228358),(496,126457663250566),(499,1035947774888738918),(506,6510313489),(508,130299711848496),(509,1567305453124837404),(510,66498484090639526938230929),(511,508950741579571237),(512,15053020595190753755202),(514,923326993851793540),(516,1085491220020060320),(517,932334193106534532),(519,1153061707238965410),(520,986377388634980484),(521,6375989316),(522,119860593524899),(530,67707741933633084106915976),(534,62126098341920),(542,69826572378191),(544,77379997225459182223335584),(545,454910297111961625),(546,55531914567716),(551,118761685901462),(552,2576145826151610068497204550615044),(554,981897982155915292),(560,17114603703),(561,436900846203306001),(566,436895898266763281),(570,779215654804922503),(580,8523726907),(582,131956429430928),(583,55531042119757),(584,76774980719650129333895310),(589,311994441502579288907440308268),(599,67294743432437518967284996215858020375),(602,689133765109252196),(604,140202833854654),(605,21103786607844871526273767670148292614),(619,52232909922324),(624,628941247698974383220416757902),(633,454916894383292445),(642,572024227046481959),(672,631419243803661406390946308244),(694,51132458647620),(695,572019282331172911),(700,486444291670319145),(713,53330475032593),(719,9408852876579008856212),(724,1012666085185398941849200246788),(729,454917444139106381),(730,441403896880578610),(734,1639371844329504812),(735,1639370194458083372),(740,7674633757517434462344),(750,123314603001751481291939888),(751,13503521126143398363182),(752,7674552683927042113669),(753,314470321470415540720478142508),(756,3984951620871184113686),(762,1144046262788341934),(763,1080995317645164718),(765,1144045712428351662),(768,391843405828792327),(770,4021795576570601553969),(773,4169450593401734242312),(776,8892344075504718160017),(777,572019281593294873),(778,8264848494286016135264),(781,123151745458245),(793,53330475188249),(794,548888),(799,4685972948162437439538),(806,4685968447312394502206),(810,1153061707239112815),(817,1751936540138848260),(818,53327991848968),(819,1769950938648330244),(820,4685909891720541560857),(821,1787965337157812228),(822,414377898519330836),(823,1751958533056086060),(824,1823994134176776196),(825,3318039),(826,1842008532686258180),(827,486444290798026772),(829,1040432681274646678),(830,3350793),(831,279256165937225769),(832,34155106153410185635667988),(833,1819512527667970077),(835,508963389318815791),(836,56631425687559),(837,981897982156128310),(839,8302034751047790600349),(841,262470492037476332793191841836),(842,3350807),(843,34155696606868522739826716),(844,3219739),(847,3318043),(848,3350811),(849,8275537585286510760625446454632470),(851,3318049),(852,3350817),(854,3219749),(855,3252517),(857,3350821),(858,3186983),(860,3252519),(861,2576128492272010037251961360973849),(863,3350823),(864,1769972931565568044),(865,262472305979671133941301526556),(866,1783483730447679532),(867,14352044320389790793794),(868,1819512527466643500),(869,1842030525603495980),(873,14499618272979467206722),(874,14794766178158820032578),(875,32038784983802034472189980),(876,15089819494548301324294),(877,55528894382125),(878,1013398437112479760),(880,3252549),(881,3318085),(884,3252551),(885,3318087),(887,14942340130748496445506),(888,2292164849161604518157858751168516),(889,14610298737421724516418),(890,224307217989731),(891,29140078297108),(892,141294761148468),(893,2271892347914856037619194541916176),(894,1076465326986903709),(895,3318097),(896,16039944209),(897,32039855016569794759639046),(898,3219805),(900,981897982156013608),(901,3318109),(904,1580799754298769412),(905,3318111),(906,80273342496875),(908,16617074122983433456269816873816834054),(909,9445881516150522241214),(910,756685010740740136),(911,80273342496868),(914,2990429),(919,80273342496852),(920,1143994578694602878),(923,1080944183911415920),(924,963850593599782998),(925,819735405523927094),(926,1035908187637710950),(927,684627416702812184),(928,1008886589873487968),(929,80273342496820),(932,657604719426961424),(936,572004985123282969),(937,572024230469156911),(943,8191345248616529993875),(951,5704802357),(952,8191286718314249896081),(959,262474118076930293647676858374),(966,7969961814377993674887),(967,486444289657053225),(974,140203907670199),(980,140200014823574),(982,454900949786730532),(983,1153045214564909213),(987,140752253198397),(991,140754603008175),(997,454900949786730537),(1004,119860593524788),(1009,2150098844208105591415719610859524),(1016,463926292661289037),(1019,13503584177088541343783),(1020,2150098844208105591415721020260358),(1027,1148544913673797839),(1031,29140279623709),(1033,1000287592003346619396503273478),(1035,32989040254996),(1036,828762946816933920),(1037,79168327065609),(1039,123709890871348),(1041,69826572550191),(1042,2576143349063638848931234219999236),(1043,1080990362929848372),(1045,139646433140805),(1047,62126567981073),(1053,13745371906055),(1060,140200551743650),(1066,508950742452011053),(1071,88859811120683203371794438),(1075,66497340275413366634348689),(1079,1744450652739608897723787269685252),(1081,1157525167309324342),(1083,56631157776466),(1084,572019281996062807),(1085,70126220505421030774784055),(1086,67626139820100),(1087,69825297276990),(1088,21103644531929143198848045331077283846),(1089,382838957635182617),(1090,382838957366747161),(1091,1148536666665377990),(1092,382835107532316694),(1093,77077876473537963310186646),(1094,3136216737647807332357),(1095,391843406298685460),(1096,572024230469492798),(1097,67624126308374),(1098,69825297047574),(1099,423386197889835033),(1100,34088551882774),(1101,463924642387099655),(1102,140202229817497),(1103,84122774044756),(1104,140203907621071),(1105,60480052568134),(1106,12950091770787864870978),(1107,140202229817494),(1108,1148519072331514006),(1109,454914145604108324),(1110,70126220825214540153864254),(1111,15101255833),(1112,572017632124526614),(1113,32989308690452),(1114,69827176415287),(1115,1040449722765156487),(1116,2875675),(1117,3726688205987186515988),(1118,25994340200031293565616132),(1119,8191061518541202309262),(1120,30240126828564),(1121,1148536666665304214),(1122,391858250309730311),(1123,855784545857093785),(1124,262474118076966323544475885574),(1125,833250047327371304),(1126,6825997952930667626524),(1127,1153054010523623612),(1128,1153054009516851357),(1129,140752253845613),(1130,9408839379524223475862),(1131,1013428677844189334),(1132,1639370194458222636),(1133,9445746397715736690893),(1134,46733808001044),(1135,9445746394416664543389),(1136,9445881507353825247385),(1137,572019281996005438),(1138,572010484828921878),(1139,84122774044758),(1140,968375087236669593),(1141,69822679760934),(1142,454896551270432809),(1143,65288783381671362859958405),(1144,45633759518740),(1145,2271904730338006202848682145497134),(1146,69825297047590),(1147,83572547723273),(1148,32039670540121858879045636),(1149,32040334703960659788636198),(1150,32989040255012),(1151,572010484829143110),(1152,55531511914578),(1153,14698602653),(1154,69822679744544),(1155,495452588020785190),(1156,34088551882790),(1157,123709756727450),(1158,66498594847672309149433989),(1159,454917442998018089),(1160,76774980719648480066453646),(1161,486444291267928132),(1162,55531042111558),(1163,454892702644117542),(1164,906210194089666827543739220014),(1165,69822679785510),(1166,436895898602479645),(1167,67623992123440),(1168,62128917299232),(1169,140754603065559),(1170,572010485164728345),(1171,62128917282848),(1172,62128917282841),(1173,1148539964663251087),(1174,7674638254518985408648),(1175,32988100558865),(1176,508960088904769561),(1177,120411020517526),(1178,43985163067417),(1179,55531511914516),(1180,85767611424789),(1181,819705715421003796),(1182,53327991832584),(1183,62126433706001),(1184,55531042029576),(1185,1080924390957080656),(1186,382844454723461145),(1187,118761685434463),(1188,38487470710809),(1189,5704818740),(1190,38387896282777701094899756),(1191,14905478176593488027680),(1192,100061262946358),(1193,79171347423284),(1194,105011884277870),(1195,8117414171977224265868),(1196,382836208453320729),(1197,553977392339886100),(1198,7584096323),(1199,122060556427421),(1200,140202498285725),(1201,391858252256043027),(1202,122060287959063),(1203,436895897662758937),(1204,508962286787174438),(1205,382835108740366361),(1206,66497856775238581711151237),(1207,69825297104947),(1208,680096875751579673),(1209,436895898602676292),(1210,436895898602283028),(1211,22542136057876),(1212,436900846605959197),(1213,391858252256043033),(1214,17614319690375608294463698737041571844),(1215,140203706269879),(1216,77380144799410672119685280),(1217,247715573369208839),(1218,436900845532217353),(1219,6715317457704702353462),(1220,17593863929861),(1221,30240126844950),(1222,454892702174330888),(1223,4169464113549619372064),(1224,47833453846550),(1225,22542136057878),(1226,238708374114467845),(1227,117661570228391),(1228,62870636653085369849487502),(1229,72845455256526777146785932),(1230,454892702174330905),(1231,86321730322579),(1232,4868332964280174423327107244474504),(1233,9408839390521353044118),(1234,9445881507354093748381),(1235,1071984270166646953),(1236,7010483410271739207822),(1237,46732801359901),(1238,999887088206897294),(1239,62128917299292),(1240,311992929939422362203222278210),(1241,1148541614467260566),(1242,17614360195764928077432756408097587204),(1243,127005875314841),(1244,140200082071705),(1245,17593863946247),(1246,454896551404675113),(1247,52896740328292604724740232),(1248,1153061708313141463),(1249,8302025743849005645984),(1250,67625669918740),(1251,55617339886213690410459230),(1252,55529833930793),(1253,8301967182756507205777),(1254,69825297080375),(1255,26391030841369),(1256,60480052420678),(1257,495452589698629654),(1258,70126220505415531538866201),(1259,572024230469492830),(1260,83017289097269),(1261,88520954478620),(1262,972895730301067411),(1263,140754602959038),(1264,60480052568102),(1265,2150187976193350061137708989063174),(1266,118761685827607),(1267,7047444454062500708488),(1268,56631157776422),(1269,4685981961960171290686),(1270,83021651173429),(1271,6510329873),(1272,9445746394417134698656),(1273,77380144799408473029337248),(1274,130857386434599),(1275,127004733988935),(1276,140754602934383),(1277,62126568210477),(1278,572019281995980887),(1279,62126970576913),(1280,1085494516071653521),(1281,127558852329543),(1283,77077323035168261293711508),(1284,56631157776406),(1285,62128917037073),(1286,1080990362929848404),(1287,56630687973398),(1288,7584202769),(1289,279808000370424893023302664236),(1290,1148544913673797807),(1291,60480052453414),(1292,549700692145365843807141281937),(1293,47832917008403),(1294,1148541614534877334),(1295,2150173129678587115110931150110740),(1296,837766848812695697),(1297,572019282331623472),(1298,2150098844208105591414070947512326),(1299,140202631618623),(1300,131951059410985),(1301,6789226069124912496691),(1302,8191183131675536392342),(1303,7584186385),(1304,9408668240540165488790),(1305,56631627399206),(1306,56631627538470),(1307,1080947483116970008),(1308,140754602934335),(1309,9445881505702342918306),(1310,26391030702085),(1311,62126433837088),(1312,62128917086216),(1313,508960089911697440),(1314,118210788769887),(1315,382843355748802580),(1316,2150190453584585897409895756611588),(1317,14647012062339038109700),(1318,7564011834922329391244),(1319,69825498669118),(1320,123314603042287727034376258),(1321,1148550411231936695),(1322,508967237811044429),(1323,144131132672245765),(1324,495452590638030889),(1325,25994340335139282386731012),(1326,436895896656093206),(1327,508967236401618977),(1328,140754602025055),(1329,7584178224),(1330,1819512527802261548),(1331,2287643990609495269397),(1332,32946918338680239438708780),(1333,8117288054694178029629),(1334,34088551653395),(1335,69823015346224),(1336,53332421550148),(1337,572010485097168925),(1338,572010485097603104),(1339,140754602876991),(1341,4501460462632102674469),(1342,45633893752854),(1343,140203706212542),(1344,463924642386993193),(1345,14942159953224739758086),(1346,8302016732800721494100),(1347,34155881006742070077235208),(1348,67627347927078),(1349,69822679752751),(1350,172882219891452808143690563322378241556524),(1352,247725470047715335),(1353,1144034165945630846),(1354,53199119357155448965939336),(1355,824253300950188182),(1356,69827176046639),(1357,270245116042616837),(1358,69825296998447),(1359,33853944744784538091667500),(1360,110016271317446433922424869),(1361,59380406648917),(1362,13355319304),(1363,88859848212345678522023959),(1364,15638249513),(1365,46732935602205),(1366,21103583754034646625214811952111894572),(1367,140203907727582),(1368,140754602934455),(1369,548905),(1371,140203907596478),(1372,8191340761509778399382),(1373,30239858483222),(1374,247725470584791078),(1375,2292174757518618429041630098505756),(1376,56631627227183),(1377,382828510462550021),(1378,59380540940324),(1379,262473817100029646078455365636),(1380,56631426277455),(1381,140754602877111),(1382,59380540940356),(1383,55531578957860),(1384,17614157431096058850378155918396276740),(1385,4132561606655657517102),(1386,8523702366),(1387,8523595835),(1388,572013781216305193),(1389,454917444675936324),(1390,56631627014151),(1391,140203907539134),(1392,572024229395554336),(1393,1004420926618452022),(1394,1769964133459124242),(1395,247720521641435143),(1396,117661570228367),(1397,1866194634914819644647154707906564),(1398,119860593524836),(1399,1148550411634589886),(1400,126457663250599),(1401,118210252169382),(1402,972895727079120967),(1403,454893802491289620),(1405,572024229395554366),(1406,7181475908),(1407,69826370846779),(1408,277331515607583399023986884652),(1409,547232368000732618430704918670),(1411,15053047628335000698926),(1412,72844717400281775747604625),(1413,2150187984959095415146879673450502),(1414,1819512527466668073),(1415,69822209974304),(1416,981902380337037398),(1417,77380661335249289106178205),(1418,2576128491365168170659189658861612),(1419,50583642480708),(1420,55530034888709),(1421,463901000940683272),(1422,463926292258414633),(1423,105011884048467),(1424,53332488609824),(1425,1153061708514517214),(1426,122408425186410819356295234),(1427,119688342092277903713206338),(1428,122609975935060),(1429,7305658334849832984711),(1431,140202162454711),(1432,101167351906343),(1433,1080987069898653895),(1434,9445723813186206244884),(1435,122060220317767),(1436,712756),(1437,722987209224346665920328048644),(1438,9445881515601102094542),(1439,66498484090639526938181777),(1440,7674638264415596716172),(1441,8892267488468502978700),(1442,1085497814807855266),(1443,968378385838825625),(1444,6493974569610130817159),(1445,53331616104480),(1446,463926291117498400),(1447,232759024547737345529512894468),(1448,548917),(1449,463924644199129120),(1450,56628540227631),(1451,463901001544548359),(1452,144296838723706290810476723457673614475268),(1453,56631426162767),(1454,13355319364),(1455,22542404427784),(1456,14462814868921438027822),(1457,32988368936977),(1458,1148538315999994054),(1459,88255311515560969450618884),(1460,131407277514886),(1461,53332622385169),(1462,53332622876701),(1463,8486515702584237539465),(1464,999917878961954969),(1465,972895730301067417),(1466,1035946675980648582),(1467,972878684850626695),(1468,60480052510807),(1469,62870636653085369849487496),(1471,55617339674526364237086783),(1472,55616491367525793297211525),(1473,572024230469419087),(1474,33853944744784538091667493),(1475,2150168177918503742550628370685956),(1476,56631627522084),(1477,9445818464106941227181),(1478,140203907670206),(1479,8301958157414907936913),(1480,15944596504596),(1481,9408924949018198687901),(1482,238708374383042582),(1483,53327991848980),(1485,13429734144349726933060),(1486,1008892084880678937),(1487,1153061708313141438),(1488,67),(1489,69826572509251),(1490,67102135271651103980306574),(1492,1153061708514320574),(1493,3210116305033915269145),(1494,69275675443252),(1495,119860593524820),(1496,7969822202790015082632),(1497,53332488618009),(1498,34087612186641),(1499,1153061707239088283),(1500,69827176546359),(1501,122060287959175),(1502,262463237855265752722788368388),(1503,69822679760918),(1504,69822679785494),(1505,62129789599785),(1506,8191210140627440353415),(1507,81917643235378),(1508,29140413816852),(1509,999917328668999815),(1510,29139474292756),(1511,4169419054460850004009),(1512,72845344589573134576918664),(1513,53330475188253),(1514,7969961801733610045576),(1515,572019281593335895),(1516,707149264137011284),(1517,15053034108739421585474),(1518,17614360195764021198591594200123359236),(1519,2292184664968199880246755970121772),(1520,2576128490155799620174094440783916),(1521,571987392802971689),(1522,15089819494550180372486),(1523,981897982155882520),(1524,123314344747336099095494722),(1525,17114603710),(1526,53329065615380),(1527,454892702174257172),(1528,67707741933633084106915988),(1529,9445187876036402389033),(1530,8302034750497363517593),(1531,62128917299225),(1532,1837537925454880826),(1533,131957436235919),(1534,56631627382820),(1535,2150158270771006118239079124811820),(1536,118478493701241618152095750),(1537,62129655373895),(1538,463926291520200745),(1539,62129789739056),(1540,140202162503791),(1541,121502746542108),(1542,9445746396616225054880),(1543,4685909891720273322016),(1544,1819512527668027438),(1545,53330340872217),(1546,1040432130579177622),(1547,109408185655376),(1548,9445818460806795092077),(1549,463926290647785513),(1550,56628070391815),(1551,454892702778163205),(1552,77379369946068889254510749),(1553,140203706294494),(1554,463901001544704022),(1555,631416521838774197975761789078),(1556,77077876473537962840424601),(1557,56630687506451),(1558,77379554490089514397335704),(1559,33539064520742),(1560,56628540219439),(1561,60480052543575),(1562,60480052568151),(1563,29140078370836),(1564,436895898468458528),(1565,1008889885857849365),(1566,8560113501852780404871),(1567,311992929976338370547801489474),(1568,26391030841351),(1569,508962289807368260),(1570,62129185644621),(1571,122105418752059091603234853),(1572,1148538315932745878),(1573,1992356458997280194564),(1574,14315123789751604518916),(1575,131951059804241),(1576,140203236507823),(1577,279807395833728110513388732462),(1578,1148541614467629206),(1579,77380144799411770892746909),(1580,62127776063527),(1581,572019281391935567),(1582,279807698028289527123580387394),(1583,508967236401504301),(1584,17593863929873),(1585,69826371084375),(1586,8302034716959037333646),(1587,572017629976780822),(1588,360325356336767013),(1589,1148544910854791318),(1590,140202833854647),(1591,53332622811168),(1592,1080990362929848399),(1593,252559716987521837668862312452),(1594,12876304794493026664514),(1595,262463237744553761983627837444),(1596,172882053839365383047538598449724981919748),(1597,963862685005815845),(1598,1677885457),(1599,262460819745340580137078677510),(1600,572017632325853246),(1601,1008926177124515936),(1602,262470492037476332790507159556),(1603,995408777883877400),(1604,14905446626106859135008),(1605,495452587550883862),(1606,999917878961954963),(1607,454892702778335252),(1608,85765463941141),(1609,508967235126427693),(1610,127006881472551),(1611,69824827506767),(1612,238718270792957957),(1613,85772108308513),(1614,1842034377115516977),(1615,122060556427451),(1616,62129655521321),(1617,13503521126143398363185),(1619,391847256133115929),(1620,1085495069048594558),(1621,79171548880929),(1622,130857387474983),(1623,8781695141197050732597),(1624,29139474219027),(1626,572019281996005414),(1627,454892702644117512),(1628,968375087236694169),(1629,572019281391763503),(1630,463904850171043881),(1631,262473816140686350512724017158),(1632,382835107062530056),(1633,53332488618013),(1634,463901001410486280),(1635,14905541226988136923168),(1637,43985028849689),(1638,382843355748802585),(1639,62129789599789),(1640,1819524075560099884),(1641,17114710241),(1642,55616491367525793297137797),(1643,423386199232012307),(1644,65289927187904618030112904),(1645,1040432127693160532),(1646,62127776047141),(1647,7305658333200229924999),(1648,8781690619454541864968),(1649,314468810091802611547632033836),(1650,14905446626656480796713),(1651,2150170653798360943369593620054020),(1652,463922444504588329),(1653,391851654649405465),(1654,17613609726801645310645872814238875652),(1655,572019281996030000),(1656,119989097627488584571437060),(1657,56631426146372),(1658,1842030525804879918),(1659,572013783833829438),(1660,14610298722576773791788),(1661,1035941177348726927),(1662,454910295165779973),(1663,101167352037529),(1664,2150190453584401461496005454520324),(1665,62129655382057),(1666,382836208453361669),(1667,999917878962077879),(1668,1472713363241877508),(1669,463926292661051433),(1670,574474000446768720772995268740),(1671,53330475089945),(1672,1080947480969519125),(1673,85772108210197),(1674,122603130593312),(1675,1319612968828518444),(1676,140754602959031),(1677,1153061708313141311),(1678,9445746397716005126301),(1679,122060220711095),(1680,860289795288826018),(1681,26391030824985),(1682,684602124646391829),(1684,10201260056),(1686,126457663250575),(1687,55531042127892),(1688,14647012062339038109705),(1690,69822142816288),(1691,247715573369307155),(1692,702616523961442357),(1693,454910295635566617),(1694,69825901322327),(1695,1643872141999194156),(1696,212945636025596127444004290564),(1697,262463237744567271133242507268),(1698,55528357437448),(1699,454917444138770437),(1700,88520953921552),(1701,69827176570927),(1702,62126568210473),(1703,53331481591816),(1704,18610530701354691351287750754771795977),(1705,454917444944371744),(1707,15089828501747556081668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217a2c7c0051065 0x197c2c745f983fe 0x31e20d3c1a5034e 0x125c6318a4f06e6) (w 0x1544637845b170e 0x17f4406883903a2 0x69c2a185130cc2 0x3bc31d8005034a)) (q (w 0x30020d2c02301be 0x5b439741a78cce 0x217e0ce81a10116 0x2ce2502c41907d9) (w 0x4444dd41a5834a 0x12cc15e887e9377 0x2392259c8251162 0xac2bd48258226))) (q (q (w 0x31cc3f58c53005a 0x1d4c28b8629060e 0xf3c19283291436 0x16046758895087a) (w 0xdc4449831b0012 0x4022bdc2430226 0xca450d8a3d0436 0x15ec3e282e70302)) (q (w 0x2408980050fe6 0x2752080c3710636 0x1b022bdc3710b46 0x177c038872b1a8a) (w 0x146418382150fd6 0x2254192832918ce 0x4042fe857b0f8a 0x16043a887ef06e2)))) (q (q (q (w 0x4060d281130046 0x6960ff81f903d5 0x2c320f5c25704a5 0x95e1ce839706da) (w 0xc6c00483010349 0x196c1c189a4834b 0x20fc3c888330996 0x3ac08080050956)) (q (w 0x5cc00f457b8046 0x1d4e5c988d08ea3 0x93402e82b51779 0xb4202ec31104a6) (w 0x8cc176809f070e 0xe1e0ec88670be2 0xe1c4bf87010ea9 0x24a449084e50a16))) (q (q (w 0x2462380c7b103a2 0x17e418584210c16 0x199c36f86b70e56 0x332c1e383cf0cc6) (w 0x1c043e680711262 0x20fc406858108de 0xe722fcc31b000a 0x744173839b00ba)) (q (w 0x17e202ec0df01de 0x1e4406f80ef01b6 0x19922fcc0eb000a 0x31ca300c1130c02) (w 0xc9c15a860100ba 0x1fec0898301194e 0x203441c883d0bf2 0x3bc0808581000a))))) (q (q (q (q (w 0x8e2bd802301be 0x142c44b8cdb0ff5 0x19645c68b2306d2 0x1401185fd107e) (w 0x170c41e40238202 0x1401187e480bb 0xc4c0fc86c48203 0x17e60808d288af7)) (q (w 0x145c24b8b4f0965 0x9140f644b38c6a 0xd740c083131516 0x199c34286b701fe) (w 0xdc418086350cc6 0x1a1407f41819236 0x335a07fc6350cc6 0x76443345178932))) (q (q (w 0x182e27886928c03 0xc5451286251a95 0xce4091867a8dbf 0x219e04e80b88e03) (w 0x145c35182b50d95 0x126408a81bf1436 0xa641808af71102 0x2a42351c8c1102e)) (q (w 0xc043518893822e 0x325c4628c848d47 0xc1401683b10966 0x23b43e583190c56) (w 0x2c1a259c63503fe 0xac0c048b18d96 0x239618088170626 0x246607180f50ce1)))) (q (q (q (w 0x169c2cc81850b39 0x20d448b8213066e 0x4a44db87cd05ce 0x17e43f28005107a) (w 0x5c45d74185800a 0x2cd406d819d0812 0xe0c3c888d1106a 0x197c002835306ba)) (q (w 0x24c425988349263 0x6142fe8c150f9a 0x5042c0831b0252 0x1f9441988390bf2) (w 0x7520c2c005107e 0x1754508809b0d52 0x18d42578c1106c2 0x50441a851906ba))) (q (q (w 0x20e425d883d1072 0x45c472835b1236 0x20fc1b88a1b1782 0x1441e85810282) (w 0x1a8c51e81808137 0x18d441e809b05ce 0x45c47283551072 0x20fc1b88a1b1782)) (q (w 0x26e00285810282 0x2ebc2e18525001d 0x102431c88d10f9a 0x1e4404d865f1262) (w 0x23941a9835d0706 0x246c50d81170426 0x6143fd83711782 0x17e40a085810956)))))) (q (q (q (q (q (w 0x1441f88330fca 0x26e48c810c801f 0x20cc2fc81df001d 0x30345d7400f800a) (w 0xd4c1ae831d0706 0x60609488a8821b 0x44c0c2c3011849 0x12be10e8a34863b)) (q (w 0x12ce10083b90af9 0x1cb225dc0eb102d 0x172c5bc46a38d72 0x274c1b486548d53) (w 0x201a472c11319d6 0x142c25b48078a5a 0x23ea472c11311ca 0x172c61a48fb843a))) (q (q (w 0x21dc190887e9233 0x3222498c9e91412 0x13c42a949a58d06 0xe6a4dbc46509e3) (w 0x26964d2836f05aa 0xf5a4eac06f16bd 0x27a63958a59163a 0x21da512c6251705)) (q (w 0x29924ebc9d70c46 0x29e61ce839705c6 0x13e2278c46b09e1 0xee45204a8f98ea) (w 0x1946ab406980d2 0x295e0328a569523 0x1542032c0651329 0x2b544384ab5981e)))) (q (q (q (w 0x2c1622d855095f3 0x2c1e1af82dd0739 0x2c7632282bd0bbd 0x153a596c62310fe) (w 0x1a0a59ac50d09d2 0x2d3e3778a79085a 0x219208ac11519e1 0x250a5afc5ad186a)) (q (w 0x2d824a1c5ab0b5a 0x30d451a86d30572 0xdac3604b5f96be 0x258e24c896296c3) (w 0x199a042c0850341 0xa4039867912c6 0xf3412e83eb07de 0x72c3d049638c6a))) (q (q (w 0x17cc16789a096fb 0x1bbc6088a789707 0x13c62788b4e94f3 0x2e525c9c35d072d) (w 0x125c5474b998226 0x30062118a8e974f 0x303e07780df0ce9 0xe9260ac5f90ef5)) (q (w 0x208433743a581d6 0x44410586ab0cc6 0xc641588303060a 0xe5c18a814b0dee) (w 0x20861ae80eb073a 0x208454dca9b02a1 0x2522410c35d01d6 0x7a42b04c63879a))))) (q (q (q (q (w 0x18f4256862c98eb 0x12b62b58c3519ee 0x12b231eca7d141d 0xc7e51a863d063e) (w 0x2d5a256c60312c5 0x29943628671022a 0x7145c9463d86d6 0x2c660338b1894fb)) (q (w 0x2e4e08883d5096d 0xcb61e68c2b0659 0x20825d1cba31051 0xf544e94821838a) (w 0x19c1f643d58222 0x30fc38786670766 0x125c2d6843f0a3a 0x25ec00489d3096e))) (q (q (w 0xf3418d811304ba 0x44465f43b39856 0x3ac1ae8b9506e6 0x166228ec1c514fa) (w 0x4024cbc597132e 0xd5c1cb41018282 0xdcc1ca4b9586da 0x2a0c4c48670987f)) (q (w 0x31e606180fe9313 0x26e647809b11d9 0x1b32642c51313ad 0xa32644c2eb0cde) (w 0x2804300423b8476 0xb9c5438a409403 0x74c3a34a8788de 0xdc43e34c978396)))) (q (q (q (w 0xd541894ca58fba 0x31cc35b82070d82 0x45c659c6db03da 0xc044848a1b064a) (w 0x24c62898930997f 0x250a2bcc57910b9 0x11124a1c86d08de 0xed441c4cc983fe)) (q (w 0x315242ec85d15fa 0x4c44d94cd7878a 0x16c44aa8b469367 0xf6426249558b5a) (w 0x4140d08509002a 0x8c411f87150126 0x1ef4164804f051a 0x13e0eb89030262))) (q (q (w 0xcda049c1d3125d 0x6e40de816d009e 0x214c145879b03ae 0x142c1b48839115e) (w 0xce43f78ad50c8e 0x4c42d685b112aa 0x16b42c4404f900a 0x16b42c3423f8b5e)) (q (w 0x23c425242c98b5e 0x24be2858d0691e3 0xcda4aac21519d9 0x189c2584ad58262) (w 0x2cf25a3cb5b086a 0xf1c4be4b3d8cb6 0x54406e80e907de 0x1d54406806d106a))))))) (q (q (q (q (q (q (w 0x1441c87910ee6 0x12fa06ec459099e 0x1b448581a3154a 0x11643b987551062) (w 0x76c0ef81e101ba 0x13f42af85630382 0x1dd40768c6081d3 0x68c26087570f26)) (q (w 0x78406e80e909c6 0x7042af81db03be 0xf8206ec4fd0ac6 0x240c61640e99776) (w 0x35020d1c4fd03b6 0xc5401e80670602 0x30b21e3c14b02a2 0x92c410497d8382))) (q (q (w 0x118441f851d06ba 0x25f40a88b990ff6 0x1dcc3f2879101d6 0x13f44188839101a) (w 0x3ac1e3424b8346 0x147640684ab0fca 0x71428e835d0fc9 0x68c12587730f22)) (q (w 0x92e4fc8bc28347 0x2c8c41a8c1b106d 0x20da125c24b107a 0x2c8c66988351232) (w 0x242462c8cbe8a3b 0x258c4ef883506d2 0x147441e848b0156 0x18d4203840d0496)))) (q (q (q (w 0x131c41888390282 0x77c2b2845901ba 0x2ae3f284fd0346 0x20d418f800f106d) (w 0x150c055883f06e2 0x3740d184c71062 0xcd419c85a48157 0x61c41e82131716)) (q (w 0x20d40bb8879146a 0x20dc09487b109c6 0x21e402e81868497 0x18e4271883502ee) (w 0x1ec420685fb0496 0x1d5202ec837107e 0x6f43e6809f00de 0x17451683810672))) (q (q (w 0x3c41b83cd07de 0x77c094856508b2 0x20c405587fb08c2 0x13f42a181a3098e) (w 0x19dc3f5405d81ba 0xb341c440ab9296 0x1f9400287e682ef 0x92e03687548347)) (q (w 0x1ecc18fc0050e5d 0x740098019080f 0x263415782528917 0x2b3228ec1ff00e2) (w 0xd404c45a5876a 0x2eba01ac19f033a 0xf8204ccb11000a 0x3720cec4470036))))) (q (q (q (q (w 0x174c32545fb8a42 0xf642cb46778a2a 0x940a548218bde 0x14a425c4919829e) (w 0xf401488f88973 0x52c0a884a9094a 0xfc020858a92fb 0xe6a4efcadd029e)) (q (w 0xfc63b49f99576 0xca448c814f060e 0x246653689f9064a 0x1cc24fcc3ab0979) (w 0x28b62e585e50c8e 0xda41b884b90e61 0x8ae11587fc954b 0x16fa55dc52500b9))) (q (q (w 0x29525adc6cb0e52 0x7743aa446b88d6 0x274c53084b694ab 0x30f403f8d0c94c3) (w 0x1c0419c823704de 0x252c66587c484df 0x189c69747018fca 0x11143974b8b9992)) (q (w 0xda42cc8a2d0c42 0x9325ccc1f515aa 0x7ee0fd8ac5052e 0xc7a5ddc1f50b41) (w 0x30b600c8013003a 0x30c4aa86210965 0x230436d8a2d15fe 0xc041b8891b1782)))) (q (q (q (w 0x740ff8b990e76 0x1ef43d580190026 0x1e940fa85990b96 0xea438f87c30e3a) (w 0x1ce42cc859d0506 0x4c00e81f5063e 0xce447444b38032 0x104c2a286c291d3)) (q (w 0xed448085b307d6 0x188c3a187b11356 0x28b426c86250c42 0x23a439d83710c96) (w 0x1f0c1d4871f0966 0xf143de87ab0506 0x1ce42cc85cb0b3a 0x6400e8013063e))) (q (q (w 0x131c46f44b383ea 0x11643da87850cb6 0x301c18089ab0382 0xb4c3a1839b0c1a) (w 0x5c040873b04da 0x1ce40fa81f304fa 0x745088749063e 0x159a00bc0190026)) (q (w 0x1ed4294865b098e 0xe6c60384590382 0x5c38e82e71786 0x74009831f0e72) (w 0xebc5ad40178032 0x181c1f5891505c6 0xdbc1b5846f180e 0x2b5425c873b0f6a)))))) (q (q (q (q (q (w 0x1f043d8801706d2 0xf142e584b30bca 0xc7c39c859d0b32 0x6400987bd03ea) (w 0x22bc3da4017803a 0x5e00b87ba84fb 0x12ce24b84d10961 0x1cba26cc41f0ad9)) (q (w 0x15b600c801d0026 0xdc446fca7f0e61 0x7d41b48ad50e76 0x7400c80130916) (w 0x29fe48a87b8945b 0x19643da87c108de 0x1cc429e864f1846 0x1eec5dd856d078a))) (q (q (w 0x122c009801d0032 0x34d41498b149733 0x152c2a283970736 0x1c9c38e8b9b1202) (w 0x123c39b86ef0b46 0xed41f5846f08b6 0x4c00e8a4f0e3e 0x9f43de87ab0032)) (q (w 0x229428d427d878a 0x15b413e8b98914b 0x5c24587bb1776 0x14a4611427d945a) (w 0xdc456a873a945b 0xdc46334ad586d2 0x2eee47384c49733 0x9f400b8b690956)))) (q (q (q (w 0x2b5200bc0190026 0x7d400c8013003a 0x192c285801695ab 0x9f42e587c315aa) (w 0x10c0618cb2802f 0xc0419188171132 0x23a439d871f0e86 0x2f0c16d83910f46)) (q (w 0x742378c071242 0x1ef43d580190026 0x158c213841495ab 0x131c0f485fb0ace) (w 0x104c4d841e98cb6 0x12ac3de87ab15aa 0x181c38f85b90c76 0x74009801908de))) (q (q (w 0xe3c5a58a7895ab 0x16e43a18a7115aa 0x23a439d871f076a 0x2f0c30382db0f46) (w 0x7a43da846f180e 0x1ec450887490a7a 0x5c2f285ef0f82 0x7400987bd0f56)) (q (w 0x1eec13e80190b96 0x64009801d080e 0x7a60168d00802f 0x9f629985390829) (w 0x15b400b8d0b0f71 0x4c39c88e90e3a 0x1ee2203c01d0032 0x4c203873b1836))))) (q (q (q (q (w 0x1c7400b801d0032 0x1c7600e80190026 0xc0407380fb10dd 0x5c2c0824091d3) (w 0xe2429e812b0806 0xa0c3d284070512 0x4c00e8c2d0e72 0x2ab2120c7670032)) (q (w 0xdc459283a3149e 0x196432f87c30f6a 0x105c3de87ab11a2 0x161c21c8692955b) (w 0x173447186210c5e 0x1ef43d583711122 0x2ab43e085f711be 0xd6c3c28c110d96))) (q (q (w 0x205c1a9835d06aa 0x100c2c087bd0506 0x1cec1808b55082e 0x2b5600e80190026) (w 0x8942fb891b11bd 0x30443658671155a 0x741a9835506b6 0x1eac14180190026)) (q (w 0x17de20185810f7a 0x82c1128add064d 0x1eac36286af0cd6 0x14f444548df8f7a) (w 0x242411288e8955b 0xa4446f836b16d3 0x23f438e82430f56 0x3ec4d587850bee)))) (q (q (q (w 0xc045aa8ad501ce 0x15b439c80170482 0x30b43d284070e76 0x7400c80130ece) (w 0x237c36d87b8987b 0x23f461e839506d6 0x39c07d87850bee 0x9045aa8ad51356)) (q (w 0x1ce400b871d0486 0x101c39d83010ada 0x640098767185a 0x3122120c7a5003a) (w 0x17de00c841507c2 0x17dc206892b02f1 0xda41b8873104fa 0xa2400c8013003a))) (q (q (w 0x1eac5b4881682f3 0x90447381790ada 0x1ce43d284070e76 0x7400b8581185a) (w 0x9f63b380190026 0x12fa2fbc9030829 0x17dc29380a713b2 0x131c552850703ca)) (q (w 0x7400c80130e76 0x15e07380568e3b 0x9f41ae85f70f09 0x30b439c82410f4a) (w 0x17de00c8013003a 0x23a40018ac702d5 0x32f448482250596 0x1b143578c110ce6)))))))) (q (q (q (q (q (q (q (w 0x1ef436587ab17d2 0xc045aa85f70862 0x1c743da80170e76 0xd6c203835d0f0a) (w 0x9043d2827d06aa 0x1d9c616856d0e72 0x9f600c8013003a 0x90413e88e702f1)) (q (w 0x1ce43d284070e76 0x7400b8581185a 0x5e3b380190026 0x1d220bcc4950949) (w 0x111c1f04241967e 0x190c32b87c284fb 0x101e1b4850b0b96 0x15b63de87ab1361))) (q (q (w 0x1ec42b6843914fd 0x108c0e8892109a2 0x5c494846f0c0e 0x6400e8013063e) (w 0x1ef43d58ce28adb 0x181c17184230ada 0x24842378407180e 0x101e00b892903a2)) (q (w 0x1eac3778c110f49 0x24543d8456d8f7a 0x4c00e84390e3e 0x1cba2fbc46f0032) (w 0xb6c2fb856d09da 0x248449484d11a1e 0x64009801d072e 0x1cea2b6c01703a2)))) (q (q (q (w 0x4c00e837115e6 0x17de1b481f50032 0x2bfa203c4070ad9 0x3cc5c5456d86ea) (w 0x1d9e07987a48e3b 0x1ea246fc4270ac5 0x146a495c1f5027a 0x1cea53fc6cb0e2e)) (q (w 0x4c00e88171256 0xba43a4492b8032 0xda40e081e70736 0xd743c284b9140e) (w 0x3cc083892b06a6 0x1d0c3d880170282 0x4c61687390a52 0x101c3da8019003a))) (q (q (w 0x234e46985769257 0x33344ff83530481 0x6400e80130e86 0x10543d88107076a) (w 0x141c48181db1396 0xa1c08487850e92 0xe241b88bc114fa 0x1ed414482830e76)) (q (w 0x30b439c8141080e 0x4c3a1892b0f86 0x90600b8019003a 0x311443f84130d85) (w 0xed469784a90926 0xe942fb87b101e6 0x1eac0fa871f0482 0x30b439c84070f7a))))) (q (q (q (q (w 0x4c3a1892b0f86 0x90600b8019003a 0x1cf2141c13d1431 0x172c2e682130b42) (w 0x4f439d8c670652 0x9041d584c50212 0x4ac46b42898a56 0x41c1b14389898e)) (q (w 0x131c39f81c508aa 0x14a459e8a1513f2 0x10442fe82890e62 0x70412084050816) (w 0x1d0c60883948513 0x13b454686ef05c6 0x19dc325854d0baa 0x1cc4397846f149e))) (q (q (w 0x1c54262850b0a7a 0x102c64183ab073e 0x239c1208411080a 0xa2464181d117ce) (w 0x904202840b0822 0x8ec31c42898956 0x17342db873d0477 0x1534603860f09ca)) (q (w 0x72c22a866108de 0x1314285852b1906 0x1cc41b8873b027a 0x102c1d584110bfa) (w 0xa241c78241080a 0x105629e84c4880f 0x7445f3845591ce 0x12e464147858956)))) (q (q (q (w 0xa241b484070f0a 0x101420583ab0822 0x345426242898482 0x324a203c2410756) (w 0x2224397478585c6 0x105408487430512 0x11523d5c2410756 0x115612084ab0756)) (q (w 0x115622a87ab0e7d 0x320a3d5c9211905 0x142c295864b131e 0xb8c48c8109098a) (w 0xe7c38a83710736 0x101420583ab0822 0x115439882890482 0x14ac2038c8288ab))) (q (q (w 0xeac208813d098a 0xa2412084050816 0x1eaa203c4550e76 0x101c5f38289098e) (w 0x904208840b080a 0xeac09584c28513 0x102c202840717ce 0x142c14482410822)) (q (w 0x12ac1d58bba8513 0x10142038be70512 0xa2612084110816 0x101e233845d1149) (w 0x38607080f10ce1 0x30ca22ac0711981 0x8dc2d347ab8b9a 0x2c423dec5a10b2e)))))) (q (q (q (q (q (w 0x1014144c289063e 0xc7e12084110816 0x3723e1c65d1645 0x32ec36440dd8cb6) (w 0x3ec10548d799a2 0xd541818313062a 0x48c09687389257 0x4b61da88308247)) (q (w 0x1ce64d580f911b9 0x1b5a4c7c0df0ccd 0x21c5a64a07868a 0x120454940878ad6) (w 0x17c1964a8d88f6 0xb9c603432d80ce 0x2fc22680b69527 0x2a96173824c889b))) (q (q (w 0x53a563c0711635 0xe7256ac05f0086 0x260a58dc29f052e 0x35c0cc498380be) (w 0xb7469140d781a6 0x1d7e0eb875e969b 0x234a5b4c4190615 0x333425383530c4e)) (q (w 0x2afe22e8abe91a7 0x2eee14982910631 0x137c22484270fb1 0x4bc0928742985b) (w 0x312628087d8987b 0x2442649c4831685 0x305c3f54cb38142 0x1fcc4138a92982f)))) (q (q (q (w 0x290403083c09527 0x1f62664c46f122a 0x17ec4f9881f1302 0x11e423f87d899b7) (w 0x288c1488ac488f3 0x19c1f84ce38b76 0x33b61e2894499d7 0x1f62678c46f0c0d)) (q (w 0x3a45b24d078906 0x19c02f866a81d3 0x343626381a296cb 0x30b468ac12b0989) (w 0x68c0e8876b088e 0x349e27284590aa6 0x1dac08481c30295 0x1f943c48d130e9a))) (q (q (w 0x141c23d8389097e 0x30b469387e90ab2 0x330a0e1c1a3088e 0x14043c484e508b2) (w 0x207c3f484270fb2 0xebc25441c38386 0x221e22388868ab3 0x34fa4f5c5cd13d5)) (q (w 0x30b654f85bd0bb6 0x30b433b85d518a5 0x30b62bb857d053a 0x1dac68981c512f9) (w 0x336a661c7890fde 0x336e0d18d0d03be 0x1f7a5abc68916ad 0x14a459e4d279a3e))))) (q (q (q (q (w 0x34ae05087d8967b 0x140431c81751689 0x1e9414688d10fb2 0x17ac29c8aae968b) (w 0xedc01584a69a67 0x2b5c153420d841a 0x25ce1d78972854f 0x191431883730d95)) (q (w 0x1ca41f5843b0c96 0x2a7c2de851508b6 0x34fe2fe87ef0fc2 0xf04104811b1849) (w 0x1bb4358868d0fbe 0x19d433886671a3e 0xac2858041078a 0x12a42a683f107d6))) (q (q (w 0x13b4247862b092a 0xa7469f83f30b66 0x12ac3f084450aee 0x19222d9ca710346) (w 0xfac2a28b1d963a 0x1cac07e80070782 0x1bcc36986850dd2 0x10ec1f540fd8d8e)) (q (w 0x1a1628a845b0c8a 0x401283c107d9 0x1a1437980fd0dd2 0x25cc4808d2f09de) (w 0x16cc31086270ad6 0x1fbc3f0894b14e2 0x1fac2fe81a30956 0x16ce03a886681fb)))) (q (q (q (w 0x504363c0fd0fc9 0x1fa437c8cda9a83 0x157a66dc5fd1a82 0x207c29480dd08f2) (w 0x37632c81a31a1a 0x119422d8a9f1225 0x61c14781cb0aa6 0x1f8426784e3176e)) (q (w 0x2abc2f687a50bfa 0x181223cc4ef0cb2 0x116c489839914e2 0x18e41a981cb0aa6) (w 0x13bc23c87d90b82 0x17b41b48b450f12 0x19643f08aaf156e 0x1f944a5853d0733))) (q (q (w 0x1fd406e87e90346 0x68a23cc7eb19b6 0x2e122afc7f50a7a 0x119448988ab14e2) (w 0x72c2a78553086a 0x2abc2f68b450f12 0x13943f2894b0abe 0x196406e87e908f2)) (q (w 0x1fac3f08cdb0fea 0x259c3c440dd8bfa 0x196455785ed168a 0x105c62444798ed6) (w 0x12a414e8d3f1272 0x1fd448988ab14e2 0x1fa43f2894b08f2 0x1dac3f584e5103e))))))) (q (q (q (q (q (q (w 0x123c5d9447981ba 0x244c455829d1a7e 0x1142a5814e8abf 0x17c1f683f10c0b) (w 0x3c4310868515a2 0x1f8469f80ab0aee 0x1dac3f58a710fde 0x19125d9c4ed1296)) (q (w 0x17c2ef83f10a8a 0x1a143698ad10e56 0x16942bb80f10c42 0x29c43f787e10156) (w 0x177e276894b0fd6 0x177c14f82971825 0x29c42af8bb304e6 0x1fac4a583990fea))) (q (q (w 0x11e406e876b0bfa 0xfc402083c084e7 0x764141429787d6 0x145422d854c8507) (w 0x159c0e1856288f3 0x3c447c84a28abf 0x177e09d81bc8acf 0x1a1c235856d0d25)) (q (w 0x1a1e2e6856b19c6 0x157a5d9c1370669 0xa642bf4bb783be 0x28c1bc81b69827) (w 0x76409d809d08ea 0x31261b886328147 0xe6a66dc1090989 0xe6a54eccd1153a)))) (q (q (q (w 0x24646248ce38526 0x317269fc1d106e2 0x209c23786770d0e 0x1fb43f787e10fe6) (w 0x27405d4687949e 0x350626c8a8e98bb 0x31da6aac3710b25 0x2b062b58ac113be)) (q (w 0x2d1a4c7c0ef131d 0x144c55a4b478866 0xd341508d20956b 0x23021a6c2690543) (w 0x34864ca80ef004e 0xfb430183c519c1 0x942301c0711996 0x32561738bc3192a))) (q (q (w 0x2a9a5afc58116bd 0x2a9e25b84b10c4e 0x13d627d83f709e9 0x1cda27dc005107d) (w 0x9043e04737863e 0x1dcc002877499c3 0x1f3400287ce9ab3 0x23dc51482509ab7)) (q (w 0x24661af891891ef 0x28a65ca89b70d25 0xed425484e511a5 0x1ec43b387a50f72) (w 0x90612087c10cb2 0x1f0651987f71145 0x2261928089064d 0x198c07084951a5d))))) (q (q (q (q (w 0x17c03386ab0d62 0xf1426c84008fef 0x1ef420984d10db2 0x189c32284a3094e) (w 0x1fac3fb8b670c42 0x1c4033805f1296 0x1fb23dec7e10fde 0x2f0c1e28585192a)) (q (w 0xb9c4e7807107de 0x180c2c287ec9467 0x331469346038b96 0x183c1f18602972b) (w 0x17fc51946038c12 0x1b6424984a69467 0x325637386ed0da6 0x32541e0852b1729))) (q (q (w 0x1fa4233845d07c6 0x180c5198c070c1a 0x273c4a283c5008e 0x143f087ef05ce) (w 0x180e3b580710346 0x6ea2b3c5670951 0x32a46704a3382de 0x48e0988122972b)) (q (w 0x272a4b6c1e312d9 0x141c30849cb83c2 0x30862848c208c23 0x2d6a4d1c53f1345) (w 0x16b44584b5b8b56 0x28660ec8a189163 0x32c2455c3b51155 0x76442f4c9581be)))) (q (q (q (w 0xcb6038832c90bf 0x23a21d0c3a10e31 0x3cc46947198c6a 0x13c60e584f091a7) (w 0x23a627f85251a39 0x1cda654c5310f85 0x2dcc39d4cb1802a 0x30144284b738756)) (q (w 0x1441a4c05909e 0x1b62693c8431a3b 0x35760a8814f021e 0x1454593840116ca) (w 0x30e62328c389abf 0x17c5258ad1172d 0x1bcc2008d5d00ce 0x2b4627684e703a2))) (q (q (w 0x17c33a86d91a6d 0x10ba6aecd5d00ce 0x9322e2c0970b8a 0xd041924abd957a) (w 0x7245da43438686 0x14ac46f89f0976b 0x358624083e691bf 0x21126b1c005106d)) (q (w 0x35826b2c0051206 0x240442d4d6188f6 0x21fc3178c710d86 0x219440e86490c96) (w 0x35844e14649882e 0x21140f385071aca 0x14ac42249c3800a 0xdc39e4d65800a)))))) (q (q (q (q (q (w 0x180421780d5013a 0x9ec2e381b9037a 0xdc44018283027a 0x5ec3dd864906d2) (w 0xde0488005108a 0x122406acb5b0c0d 0x31c41da82db05c6 0x1926209845d0492)) (q (w 0x2292638c0f30fd9 0x359401b864909ae 0x20744348b3d10d6 0x100c283854310ca) (w 0x1dec0f38c71082e 0x1442289c3098e 0x100e2958610806f 0xde0028845006e))) (q (q (w 0x6f422b82cd0be9 0x6f22fac13b07b6 0x33040d081090542 0xc405c805b0066) (w 0x5b463240318116 0x1fb4018873d026a 0x159432d80a10bea 0xdc1f385270c22)) (q (w 0x79c28387bb1ac2 0x21144e184c70ef6 0x144228903000a 0x358c4224031906e) (w 0x1ebc324c52b006f 0xa1c1b888028f5f 0xe2425f877b027a 0x240c2b083e7088e)))) (q (q (q (w 0xc43ae850703b6 0x21ac32f8869006e 0xf9a143c7af0cb6 0xdc14385270a42) (w 0xf1448a885a850f 0x1a3c41b84590712 0xa1e1438649006e 0x7340368c7102a1)) (q (w 0x20dc14383e78ef6 0x31f2143c0310eba 0x131c1f3464981e6 0x1d741438037106e) (w 0xd4c46840318062 0x66415081ba850f 0x16321f3c9ad02da 0xfb2347c2b5057a))) (q (q (w 0x2ae23d7c3ef16d2 0x29aa3ddc53703ae 0x35144aa486589ca 0x26b61928329060e) (w 0x270e0b884ff09c5 0x345a535c34917f1 0x2a925b4c16b06b6 0x2d5431e4aa5843a)) (q (w 0x2fe629b86528c7b 0x33da5d5c1d11755 0x2dfe1e6851316fe 0x2c065518b010aa5) (w 0x129424984950e05 0x10ec1f74c718952 0x34d45838a289ac3 0x28a65b681cb0a2a))))) (q (q (q (q (w 0x49626381251439 0x26943388a831a6d 0x13c24d2c1c514ae 0x54403182eb0cee) (w 0x19bc3388a830d9a 0x24145278a8b0d06 0xd5c1af810f0216 0xdc40e88c491a7e)) (q (w 0x246908bbc80c7 0x269403143578636 0xc6c0048d3f021e 0x294426c855280c7) (w 0x1bac39a83c11946 0x1adc35e86bf0da6 0x30bc2448afb03da 0x293c41286d7068a))) (q (q (w 0x34fc08783570526 0x2414545831b0012 0x744624837114da 0x108c47c406380c6) (w 0xd161da84a91a5e 0x124c36143578b4a 0x1a54165435f8836 0x124c24a840117c2)) (q (w 0x2a440a8441b8c56 0x7bc30644f18296 0x28141f741ef8a9a 0x1cac39686d316ca) (w 0x14c42af43d787ae 0x281c48f46cd83be 0x15ac2e88a130c5a 0x1ba427980c71992)))) (q (q (q (w 0x100437988f90cea 0x2454538843b068a 0x16e42dd87e5076a 0x1a46818bc300c2) (w 0x1f843f7846f150e 0x1a617381a30956 0x180c3f488af0345 0x93a034c7e500d2)) (q (w 0xc92063c201195a 0x1a43f942019322 0x17463148a8089e7 0x1fca36bc37117a5) (w 0x26ec33a472d924e 0x247e2888b04904b 0x2f24c8c08f1335 0x11bc02d87e903c2))) (q (q (w 0x250416282cf08b2 0xf141ec83a9122a 0x2fda162c7f30fca 0x5043f484cd125e) (w 0x36c3008938859f 0x24be2958d1e8753 0x27fc3a682c5059e 0xb163f981010fce)) (q (w 0x17242ff83a90155 0x207c22c805b0f7a 0xf141ec89151282 0x8dc3d281e10b42) (w 0x252c4ff874d0fd6 0x2d721d4c7f30fca 0xea43f482cf08de 0x1fcc3f5894b058a))))))))) (q (q (q (q (q (q (q (q (w 0x1fd408087e70fca 0xb3e2d189a6858b 0xea63f28a031281 0x191c69780e119a1) (w 0x2d9a2d0c6210c4e 0x17c3fb85a11296 0x2a5c14783a900ce 0x1e9416785cb027a)) (q (w 0x90c3f287e10fde 0xb143f585a3046e 0xb163fa81010fce 0x2e6c1e086051201) (w 0x1bbc37987270dd2 0xb3e247843314e2 0xea631784d11299 0x1bec3618cd11769))) (q (q (w 0x2a7a1d4c3a90dde 0x35141d48aa3162e 0x2524219848f059e 0x1a44a5870100e2) (w 0x1f9416287c50fd6 0x16043f087ef0202 0x149c5fa42c58fea 0x37427942cf87b2)) (q (w 0x68c16785278fd6 0xb3e3f482c50ed6 0x1f943f580fd09e5 0xb3e3fa82c5059e) (w 0x13ce51481cb14e5 0x1dac18d88cb0cf5 0x4a416787c5058a 0x31ac162c2c50ed6)))) (q (q (q (w 0x10cc1e042cf827a 0x1b641f683f10dda 0x189c5b343c1828a 0x54469780670fee) (w 0xb3e16781a28b43 0x1f143f986030fc9 0x165432b4603859e 0x30245e14595898a)) (q (w 0x68c3f982c508de 0x2872167c2cf0f8a 0x4c416787e91a1a 0x2bbc0d182c50c06) (w 0x68c162853d058a 0x195c2e58c06859f 0xb141c282ce8c07 0x344c2ac8cc2858b))) (q (q (w 0x139440f85070862 0x16dc4a58acc859f 0x1be416786390fd6 0x372167c5430bfa) (w 0xed41cc40dd9a66 0x1fd427287eb1a66 0x231c54987c48733 0x209c3f6858d0426)) (q (w 0x232a2acc2c50bfa 0x142c29d89c70a4e 0x1fb40d181290636 0x347c0d14527858a) (w 0xda42ac45278a4e 0x1fa429383c513d6 0xb143f681a3115e 0x172c508874c8a4f))))) (q (q (q (q (w 0x14f4614897f03ba 0x17f40d185270fea 0x254c2a94527858a 0x347a2acc1c103ba) (w 0x195c29e85eb07c2 0x6f41fa874d013a 0x1fcc09483990ab2 0x1fd429e83850a4e)) (q (w 0x131c5db4399858a 0x1fa22acc53d0cba 0x1fcc3fa85590732 0x3f43f443998a4e) (w 0xe6429387f30282 0xe660d188af0346 0x68c3fa853d0619 0x25043fb8b668a4f))) (q (q (w 0x1fac4a5856b1632 0x1f122acc7e10486 0x13141e28559128a 0x1fa429581a30fda) (w 0x4f41cc876b058a 0x142c15345598346 0x1f842668c390982 0x1dac0e88a750a86)) (q (w 0x1e941b4804b051e 0x1fb42ac81a3027a 0xa9e2938399058a 0x130c2278af1066d) (w 0x68c266813d058a 0xa9c1cc85590a86 0x149e4a38920854f 0x1dac2a181d1099a)))) (q (q (q (w 0x68c09e87f30732 0x272c67d4399854e 0xf144f58369037a 0x28443a68d1f03c2) (w 0x1fa45d6852b104e 0x1fcc3f6831b0732 0xb1415381a3027a 0xacc2c642a78fca)) (q (w 0x1a3c1cd82c5855e 0x15661d78cca8733 0x1562302c75f0e85 0xdbc337455988ca) (w 0x15645368d5e8cf7 0x1f843f781d10d76 0xa9c3ef8371149e 0x1f843f784f30d8e))) (q (q (w 0x9ca279c7c50fca 0x13cc3fa8d330a7a 0x13ce3f287e90346 0x13cc3f980690fd5) (w 0xbc12944f38f8a 0x52420d45598052 0x16e448085bb1482 0x1fbc3f5894b126e)) (q (w 0x12ac15387df0fc2 0x11bc2a984790fca 0x2c0220dc7e90fe6 0x240414e862b14ce) (w 0x1fac07e89371156 0x17f415387df0fc2 0x293c23c87e50836 0x2a8c3f5441b8fd2)))))) (q (q (q (q (q (w 0x1f7c1b887e50836 0x11f4683441b854e 0x7445a58ad08d77 0x1f843f780fd1296) (w 0x1f7c3f4841b0fca 0x160458540fd854e 0x1f843f786870cee 0xdc43f982a70fbe)) (q (w 0x252c48a8a410082 0x3f43f9846f0fd6 0x1f9420d84ed09ce 0x1fa415387df0956) (w 0x24469540fd8346 0xbe404080bf017a 0x1f9a20dc6bb03ae 0x3f43fa8b3901ba))) (q (q (w 0x1d7c082874281bb 0x14f43a68387116e 0x1394277878913de 0x3743f9846f0a9a) (w 0x3f43fa84f30f4a 0x2ce43f387e90fca 0x13944b6860481bb 0x21242a6836708ea)) (q (w 0x106c3f9888b08de 0x37427987a51206 0x1e244f7874d03c6 0x14f43f487e516da) (w 0x1f9c09580fd0fea 0x116c56840dd9672 0x1f843f7854f0aa2 0x1f940e882a70fbe)))) (q (q (q (w 0x3763f480dd0ed6 0x3f43fa8d3304e5 0x3742858b390fce 0xb8c17f42738fd2) (w 0x104c124843f076a 0x1fcc493846f15a2 0x357461c872904e6 0x1f843f781d10fca)) (q (w 0x1dac06e87e90fbe 0x289c50842ff854e 0x305c2624387905e 0x1f9c3f280dd0a16) (w 0x1a1e3f4846f1672 0x177235dcb371229 0x1cc169867d0492 0xfac1f789a1076e))) (q (q (w 0x5041e283db00a2 0x1314302803b08de 0x3742858243187a 0x139c27287f30f12) (w 0x2ce43f387e50fd2 0xbfc279874d0102 0x279c5c1865680a3 0x25b4045828d05da)) (q (w 0xe1c3a6808100a2 0x1e94237855309ca 0x142c07e87f509e6 0x1fa43c482ff01ba) (w 0x1e2417f81d70fe6 0x1f92028c7e504e6 0x144277872d04e6 0x1a1a028c7e50fd2))))) (q (q (q (q (w 0x1f9c17f87f30256 0x70c5bd40dd9672 0x4ac3dd89611092 0x1e2404082f90836) (w 0x3740e981cb0e9a 0x1f9c17f80510382 0x13cc07e87f51672 0x3434028c7a50fd2)) (q (w 0x1f9c457805081bb 0x159a07ec7e5000a 0x26b408784370752 0xdc453685cb018e) (w 0x21f432340c780e2 0x351406384330752 0x33b43808941091e 0x1fbc3f687eb1296))) (q (q (w 0xdc42fe85430fc2 0xa9c3f280510fbe 0x1f1407e876b00e2 0x292c6a3820c818f) (w 0xc1c33786c50d56 0xa4416a86290c56 0x2b1c66288eb0652 0x1fbc03880c7043a)) (q (w 0x1f943ef83710fc2 0xa9c07e876b0f8a 0x14a444b87e6818f 0x14415387df0a16) (w 0x3f43b580510f86 0x68a0e1c0c70fea 0x142106c051145a 0x17940e182739a36)))) (q (q (q (w 0x14406387f50cba 0xbfe66b87e68387 0x18a408481131502 0x87413983230652) (w 0x9ce02882a70fbe 0x1634084811305fd 0x14413985cb1916 0xa9c3ef821d0ed6)) (q (w 0x1fd432e81c30fda 0x3f402887c5018e 0x252c0e285a0818f 0x2d143f287891272) (w 0x3f43b587e10fd6 0x17b432e80c70486 0x70e02885290bd6 0x1fb402885430765))) (q (q (w 0x9ce15387e70fbe 0x18ec07e876b0386 0x3f4139876a8387 0x19740e189c10c76) (w 0x206c1f841c380a2 0x1874139c459090a 0x1fac4a585a50b6e 0x1dac3f287ed00a2)) (q (w 0x7343a642ff81fa 0x1f7c16982f9120a 0x31c07e876b054e 0x14432f82fe870f) (w 0xbfe0e187f5070e 0x188c1cb8143094d 0xb3c5cc864706a6 0xbfc3f285cb1296))))))) (q (q (q (q (q (q (w 0x1fb40e187f506e2 0x1dac15380510fbe 0xf044e241c381fa 0xdc45cc8647021e) (w 0x172c139861e859f 0x1f944a58387059e 0x1f7c3f081010cbe 0x3f43b582a700a2)) (q (w 0x31c0e185a30b02 0x31c65487f4818f 0x20ea063c0510386 0x37436640fd821e) (w 0x1e2449c8b908203 0x71448c83968387 0xa9c3ef87e10fde 0x9cc080876a84e7))) (q (q (w 0x12e41b4865b0f12 0x4063fa80510346 0x1f942db83b50bd1 0x141c14686390fd6) (w 0x8341b482cd0202 0x1f7c3d284b90cb6 0x68c3fa8051054e 0x1dac0a289408203)) (q (w 0x16dc26383c50156 0xa3431c8a1d098a 0x1e941068507059a 0x40408487e50a52) (w 0x1fac02887f50346 0x68c02885290ca6 0x1443fa865b0fea 0x14a432d855e8157)))) (q (q (q (w 0x83602887f50346 0xe5c21689890d05 0x42c25c8369038a 0x834263876b021e) (w 0xa9c3ef87e10fde 0x68c08080c70fe6 0x2ac3c480510fea 0x1dac68985a0841b)) (q (w 0x1fac4a584c700d2 0x2ac3f987e1143a 0x4243f2820d0382 0x1443fa81a30202) (w 0x14ac2624069818e 0x1f7c5cc80688157 0x32b41944101854e 0x4042e5882706e2))) (q (q (w 0x31c15387df00d2 0x40408480aa8203 0x2f52055c1a300a2 0xdc4034410183be) (w 0x2c5a106c2a70fbe 0x105c45284d11296 0x70c2e989030fb2 0x12ac2a18c67112a)) (q (w 0x83402880ab07b2 0x1fcc03481a30fca 0x1f8415387df018e 0x252c3f241c38fde) (w 0x9ce47c84a6841b 0xf042e9846700ce 0x83416783eb07da 0x1f843f781c3021e))))) (q (q (q (q (w 0x12ac2c080ab078a 0x1fcc03481a30fca 0x70e15387df018e 0x116423986dd0ac1) (w 0x37405583d9103e 0x1fcc0e1876b0a56 0x14602881a3018e 0x1f94028894b07d5)) (q (w 0x2ee2028c0ab078a 0x1fb441385870c42 0x1a405583c500a2 0x14615387df018e) (w 0x2af2034c4531a59 0x2e3442240ab842a 0x176291805c818f 0x376291852d1621))) (q (q (w 0x301c2e98a4f18a5 0xdc418088ed06aa 0x328440882e7179e 0x70e0858b588347) (w 0x18c418383750695 0x19043658a6a841b 0x197c46d42158692 0x57c040833a854f)) (q (w 0xd4c042415d82ba 0x54406d893f0162 0x21617481cd00da 0x2bb2058c1270969) (w 0x2bb2167c5250a5e 0x115a17fc53b0a6a 0x11ec16140b38166 0xb4405a84568587)))) (q (q (q (w 0x2ca05ac8630be6 0xbfc69340b3809a 0x65c1a842d18122 0x2bb40c3871f02e6) (w 0x1ee4050809f013a 0xb440458091011e 0x213c1a380b482e7 0x15402988430586)) (q (w 0x2bb438f813b0092 0x5c40b681870212 0x5cc0dd8a33037a 0x24404781d90f72) (w 0x12616888350116 0x4ec3bc86691085 0x11ec02c884f0162 0xb0405980bd088e))) (q (q (w 0x20040c38177058e 0x1ee442488630096 0x2ce2e5864680a7 0x4ec05ac0051085) (w 0x12c02982851222 0x138a029c7b91092 0x213c27f817105a2 0x12c40088350cd2)) (q (w 0x23c024884910c6 0x210c0488aed0f72 0x6dc058813b0ef2 0x7640298aed02e2) (w 0xb4441a808b0122 0x2d2029c08f0092 0x1c7c0b681b7026a 0x22c41a81d900a6)))))) (q (q (q (q (q (w 0x654271405385a2 0x6ac576871f01b2 0x14c0d780a1013a 0x24404582d10092) (w 0x2bb428087508093 0x2932029c1b30142 0x7643dc8053051a 0x14e04f816d0092)) (q (w 0x2ec213844915d9 0x6640cd82a109be 0xbfc05a40d98f72 0x142441a81d9036e) (w 0x213c24082ce816b 0x2dc05d805b127a 0x1de405a819f0542 0x6dc06c80db0206))) (q (q (w 0x1240ec87b900a6 0x11ec108405382da 0x2d4332884e816b 0x66c05b80bb00b6) (w 0x6c4069877907ce 0x14c08480b1035e 0x5b402481d90f72 0x1445d5883480a7)) (q (w 0x28429781ba816b 0x210c05a884f0422 0x4d43bc88010336 0x764058813301a6) (w 0x2c6029816d0092 0x2c40da809f0519 0x14c0b681d90f72 0x2842848aec8163)))) (q (q (q (w 0x67c0dc81b509be 0x5b402980b101ae 0x1832029c04903b2 0x20da058c3eb13ee) (w 0xc040118113184a 0x2d611587cd1062 0x22044608145049d 0x6141ba810b021e)) (q (w 0x270a069c21d1212 0x30c415f40d78a4a 0xddc15b85d90442 0x4d66908a4a81b3) (w 0x20f20b9ca8b057d 0xad44da4177800a 0x6561808899064e 0xa420c810f19cd))) (q (q (w 0x154c0a884950926 0x25d44b389790296 0x3b60e384ef01da 0x2132035c06b0ec1) (w 0x143c8419789f6 0x9ba0d7c7930333 0x163c42041b18b46 0x71e6378a8e8367)) (q (w 0x220a02ac0550379 0x304412b421186aa 0x112c24342219a6a 0x95e29b8ab8849f) (w 0x9be07780df1049 0x13b4142cb2506c1 0x93e215824e856b 0x18e215fc4810ad1))))) (q (q (q (q (w 0x9bc27842c38a0e 0xb1e29d84c484df 0xb3e181835511d9 0xb462808509175d) (w 0x1c44c68ad5034d 0x179c1ec859a85ff 0x3bc4e482fe860f 0x7440ff815101be)) (q (w 0x28454a42ff80e2 0x45c1e784b68653 0x45c0158670868f 0xc4c18a86db14ca) (w 0x244848327037e 0x1c6208bc3010636 0x246c18b81bf8086 0xc9e18083711782))) (q (q (w 0xc0419281bf0645 0xd2666d8bc0837f 0x126a1a8c21311d5 0x3321bac37106de) (w 0x245c5e78c8f0436 0x24180835506b6 0x1e5a066c2e70636 0xa221c3c8351356)) (q (w 0x140c00a801b003e 0x2ac449809a8513 0x7fc180831b0012 0xea60ee85b28137) (w 0x1d521e0c2af0729 0xed43e643cf9aaa 0x15442688a8e87cf 0x7c00d8cb08837)))) (q (q (q (w 0xafe0f382be8857 0x193a21bc62f1149 0x12ea223c5ef0a72 0x1424215444986ba) (w 0xd543bf44b58a02 0x1ae45258088896f 0x114225dc31b0012 0x24444810b021e)) (q (w 0x1a5c25444518636 0x3cc18d8009076a 0x1b142ea864b0892 0x11441b883550722) (w 0x3cc18b8207040a 0x37c0a544518602 0x3034291842a89bf 0x210a15fc2bf0ac6))) (q (q (w 0xdac33d44e38a56 0x7640948b8089e3 0x13fe29a8c9e89e7 0x148e33886b11675) (w 0x149603380ef0299 0x18a431388bb12d5 0x34c40a5452d81e6 0xb14341453982a2)) (q (w 0x9f2162cbd30736 0x23c4cc80b7009a 0x1cac58e404d80d2 0x9f622d85450da6) (w 0x1bbc4d886430589 0xf3455342c5936e 0x1c2428189808abf 0x11fc153456393e6)))))))) (q (q (q (q (q (q (w 0x103e29e840e854f 0x3a6206853301d1 0xac437b8bff0629 0x6d2206c397073a) (w 0x2fe20c7c18f0542 0x2a64306447f870a 0xa7451145678baa 0x71407586f68ad3)) (q (w 0x2445a1828c8b37 0x10244748baf11a2 0x7843d884850cbe 0x20da2d0c17b0706) (w 0x150c17dc00f05f6 0x16ce41f8831107a 0xda448188e90cb6 0x180401981068bbb))) (q (q (w 0x6ac05d80b90582 0xb3422b40b982da 0x1cdc3008baf07b6 0x2e4045818d0122) (w 0x2e63d881ab02da 0x2843fd89d918c9 0x2440478baf0506 0xa845a040bb8f62)) (q (w 0x2e405d819f051a 0xda40f087b10996 0x155c2ad817b0706 0x131c17d88308173) (w 0x20f41b485430172 0x2e6028865b107e 0x2ee2ab8bc50995 0x132a160c4811509)))) (q (q (q (w 0x14bc21580910752 0x23a42b282cd8582 0x5ec1c181e10176 0x177a05dc09d0b42) (w 0x2740f080bb0a56 0x159429582cc8177 0x78405d85dd0172 0x2ee2d0817b0706)) (q (w 0x1554166c95f0581 0x2ee0bd83830176 0xb062ad8abb0581 0x6e41b881290ff5) (w 0x240c2ee85b30996 0x196c41f85a102e2 0x7840bd83830aca 0xff421541718582))) (q (q (w 0x6ec04f80a1051a 0x61c486842a85f7 0x22c04f80a10c02 0x2f0409e87fa87b7) (w 0x6f42f081090996 0x5bc0b6873707b6 0x1ec40b880b905f6 0x196c41f80bb0b42)) (q (w 0x7840bd83830aca 0x20da05cc7e50582 0x20fc418800f13ae 0x2ee28585310a56) (w 0x168441e85430172 0x20f42a180ba8173 0xb342b040bb8b42 0x7841c180b90176))))) (q (q (q (q (w 0x237460f40b982f6 0x18ac4b540bb877e 0xa60148027094e 0x5c619c812302b5) (w 0xc62160c4c701d1 0xfba166c0fb111a 0x326217dc25113ea 0x33d45ed43bf81de)) (q (w 0x45c53283c087b7 0x255462086708783 0x115e0ed8c5687fb 0x20fa297c5d10645) (w 0x15561b4837117d6 0x20d22abc24b029d 0x14cc327455b97fa 0x19ac63786f28b43))) (q (q (w 0x14ba2d9c0ef0286 0x195408c452f843a 0x1012297c52f06d2 0x33ba2e8c1050206) (w 0x4242cf45dd85ce 0xb0c3c945df909a 0x8b2161c35306ba 0x3ec0df88fd09e2)) (q (w 0x179e1748c06845b 0xa8632882a10c31 0xaf615c82bd1211 0x110a2f4c2d70c1a) (w 0xb5c13b444391f2 0x13a6274860a84ef 0x173c1e989d10961 0x14c452943d38a22)))) (q (q (q (w 0x17ae32e871a8a23 0x32922f9c0410ce9 0x192c109836915e6 0x1f3c31d85cd196a) (w 0xc4c14e86088c0b 0x316230cc35b05c6 0x11c63f465588de 0x19a61aa88b28ccb)) (q (w 0x32ea042c4730109 0x3c4253467586e6 0x10c2e98c730e06 0x192c43f8a6d0c5e) (w 0x329445a88f5112a 0x1f343e487d70cea 0x23f233dc7c70fba 0x1174303467d8522))) (q (q (w 0x1a1e2638b708d07 0x4be03a812f02b5 0xa5a363c0f3037d 0x131c63a46cd8dce) (w 0x159c62c8a888db3 0x11941f546dd8b9a 0x338c1cb46f9875e 0x2a641578a888e03)) (q (w 0x10d462f82488e37 0x1cae27689b0886b 0x31c2396c0690379 0x4dc26247438076) (w 0x24240218898826f 0x10407d8d088e9b 0x12a45208297092a 0x11bc1d789730df2)))))) (q (q (q (q (q (w 0x1dae02b8c708ea3 0x129c35d83fb06bd 0x235c06d870b0952 0xa0c13d828f0c02) (w 0x2b5c33d852b027a 0x5ec3e487a30fae 0xf9c4ff874b0c76 0x1f4c3e685070a86)) (q (w 0x8240158d2e86bf 0x15dc2bf86270a5a 0x1f44302835e8413 0x12ac58b8a7109a2) (w 0x19ee3e687d307ce 0xb6c33a8d0f1149 0x1e262dc8c5306e6 0x1e244118d170411))) (q (q (w 0x165c1e289408f13 0x1b32104c2090fee 0x16e42ff86cd8da6 0x22442e587d50412) (w 0x1e24318848906da 0x1f3425587c90fae 0x11bc55f42098fa6 0xb8c551860f0bff)) (q (w 0x2d2c3e847898b76 0x1834302835f071e 0x174c22e84130c96 0x5ec33d87890412) (w 0x17f42d383e70956 0x1f5c3e487cd0fa6 0x34bc02b80508413 0x19d462d80410d8a)))) (q (q (q (w 0x104c24483f107d6 0x1f4c1f385d308ba 0xd7e3eb87c90f9a 0x18bc58b84d10c89) (w 0x181c30682db18a6 0x165c3ea46058912 0xf1430285cb0b9a 0x1f4c3e687c907d6)) (q (w 0x141c29586d88c0b 0x11bc23987d10e96 0xf9c1af860508b2 0x1da43e985fd0b4e) (w 0x81402842098412 0xf9c10485bb0afe 0x27bc03942098fa6 0x199c37986790826))) (q (q (w 0x1832039c0e700ae 0x291c21d8b4b0722 0xd7e23783eb068a 0x29c41af80f300e5) (w 0x1bf431c435f8b72 0x141c32d8a2d0972 0xfac020835e8b73 0x3ec05d435f88de)) (q (w 0x1f44520835f0177 0x1f5c2db80510b72 0x1f341f387c90f46 0x16ee10487dd0fa6) (w 0x13b41f5804100e5 0x1ce2378a711482 0x1cc3e885290a81 0x1e8c3eb852d0ed2))))) (q (q (w 0x2a8c10487dd0f92 0xac06d85a50faa 0x15fc2bb86271a5e 0x1f4c3e683e70b76) (w 0xd9c207420980a2 0x8243ed86590f46 0x23444818708881f 0x1f6c32c8d33081e)) (w 0x40f8412 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,712789),(4,1491011),(5,12416630825),(6,876629),(7,139653479661655),(10,119860593524869),(11,1335320),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,1040415082645200921),(20,3136185197056112009221),(24,126458937974886),(26,544755279439118145865691381904),(27,15436791910),(28,1613989),(36,86321394720868),(37,105015642783906),(38,69520577224711166858862737),(39,968358041047883830),(40,52),(41,707145965333676132),(42,8191250689517230866567),(43,14647097636781151133702),(46,1153061707440676948),(49,38387305941928594718916633),(50,238713322386694149),(52,15436669071),(53,72540862343627466164346900),(57,1260136399559330608860881970203297125654241284),(66,8117288054691828277265),(67,56631627210784),(68,88859811125191751070040070),(73,53330340814865),(74,90719708946482),(76,119861130412236),(77,32040260853933970167242781),(81,4503227306075627347725015414014087),(83,68010194893611054185111712),(84,55528894341140),(85,247725470450524196),(86,9371648620262064889941),(88,8523143421719732584496),(89,131400163344446),(90,64684246720913797043101721),(92,123705595404372),(93,55531041890309),(99,9408924962762563305558),(102,279806489139340872196783775785),(105,314468810313032924497208221721),(106,279807698028244488926941003820),(107,15101288605),(108,572013781216280623),(110,9408852910117939150934),(112,14942245541958624911366),(114,828762948294164630),(116,1148544363515281623),(118,32040113270980228684161049),(123,10773348932546904498180),(126,30238247649287),(127,25388475337673277540712452),(128,8302007728896579109000),(134,633893310235221305262873223221),(138,14647106643980540108804),(139,32040260853936719080628262),(140,495452588557656105),(145,824242854582845526),(146,1148541614467260563),(150,117654522871877),(151,64986551926765506207555719),(154,119988322814696793961603095),(155,999917328065290387),(156,55528894136325),(163,3025504733163744821267),(169,455608181404255965173260918805),(174,65288709594692868797268113),(181,88255274419400942389723140),(184,453137137397975134398743347286),(185,38387453335714109019439118),(186,999920078253678749),(187,16107044951),(188,50583239294995),(191,88859848225856477404135430),(192,1148519072331514009),(193,51131451678741),(194,463901001746030614),(195,102266259734690),(196,32040076413534073967386652),(197,5719867316400044381368080398434316),(199,467994835794857433396854038670),(201,4503242154706674700492680543191176),(202,17614360195764928077464281604348329988),(203,17047404670),(204,10469695516),(206,1035947775090065607),(209,4340750126107317040627146213990441),(210,17614035657403322253988199937570127876),(211,2068969203979667413389927084244996),(212,436899747497435168),(215,14362574876),(216,72846303851795113137422489),(217,15034138720),(223,25995041347460474903658517),(225,144296838723706290810476723457673614516228),(227,17614238570642527759756376763237924892),(231,262473513724754995070386872324),(244,17614360203194986091019809019274780693),(245,1955571067137462280200),(246,10847144907794660253702),(247,77076031272140709898616880),(248,118209849516198),(253,463926289976598566),(256,391851654649405462),(260,968366289398407208),(261,10773348923201055662084),(262,571990141984759834),(264,46733204037657),(266,4538376475924081524780),(272,14905541226987667136544),(275,10846928735012546469894),(276,15052948535398095282194),(277,14362787894),(278,144296340668922913813520977028037549948949),(280,549700692219197857197966205078),(285,633896635260858618457680486550),(287,7181492262),(288,17114095641),(292,62128782958640),(293,79170474549257),(295,1080995317242536077),(299,9408825870374608806038),(302,56630687752199),(311,123615875086331373792002073),(313,262468980880201815603684622340),(314,55617339886204343890264127),(315,508963388110790697),(316,1806001728584532012),(318,172883715394664809134959159140970698211394),(320,3726656680788855595061),(321,67103315912816914985099409),(322,2576145826152753955805151369797664),(323,1153054009516597309),(324,1013431426824650865),(325,53332018634781),(326,103915527094429),(331,12027736550504988786756),(333,8892344075504718577824),(336,633902378027517763355500060834),(339,1085491220154351821),(340,72544293924463971663061140),(346,21103786607843360406032371661280813088),(347,30239925592079),(350,61026586763311),(351,5192928280498714375092290679185553),(352,9408875429215923265689),(353,77379960331966627763953717),(354,1237835655357802136961898378988055241366437917),(355,118211393142934),(356,7181492294),(357,84023517582450822507331602),(358,46733271146501),(359,55529297059881),(360,121509860581460),(367,16107003945),(376,8892267488468502978696),(381,8781690554583355826184),(382,238715522013962260),(383,30831335079354787510427673),(387,8892375605649576943782),(389,11953940565911115702276),(390,140203907596471),(398,3800421122591875735577),(399,80273342496881),(403,38386567995581362793119768),(404,62568405198181712555810952),(405,8892344075504718569632),(406,31133455808764603409833993),(417,33539064520726),(418,269902968825057839341090422788),(419,51682885427207),(420,8191322751507100000309),(422,472950223541155074972583215240),(424,91817744195634),(427,262474421894980846719814647812),(431,1260140484443277444373002052506779837163184132),(432,14905541230839514701856),(433,631417430304035347223014514836),(434,631421661618267547455279857692),(442,274854729019061315146927759404),(444,783720904035377307),(446,9445881505701738938530),(449,123709889871900),(451,85768618287154),(452,123709488152729),(457,118478530806414892184436742),(460,56629546836000),(463,80273342496835),(464,2028451431027771525467597734821894),(465,15053115172981817532478),(466,824249994830913561),(467,213861857525859),(468,936832844864520327),(469,896305396087570564),(473,4649043430118823223321),(478,1085495069048692902),(479,238718270792998917),(480,8194355953692190300877398026346540),(481,1613956),(483,25994340362177373765050388),(487,5313234303712978460713),(489,508963389251969103),(490,495452589698260999),(491,171520924371703910905134321813794618286098),(493,2211045118801780238390740793073710),(495,117661570228358),(496,126457663250566),(499,92365755293736),(506,6510313489),(508,130299711848496),(509,1567305453124837404),(510,67294317385454969782232824327218282500),(511,508950741579571237),(512,15053020595190753755202),(513,1085491219684106385),(514,923326993851793540),(515,279806488954918483400961171522),(516,1085491220020060320),(517,932334193106534532),(518,2150158270771006118242927549612052),(519,1148536113755037736),(520,986377388634980484),(521,6375989316),(522,140202162569366),(525,17614238568163927229129579126329704476),(530,67707741933633084106915976),(533,131956026753228),(534,62126098341920),(538,508967237408383021),(539,2576170584953502769928000296812610),(542,69826572378191),(544,77379997225459182223335584),(545,2150185507567564412943017328033796),(546,55531914567716),(547,1153061707843297487),(548,30240126771225),(550,7637744768020833730696),(551,118761685901462),(552,539028372989374370695354087604366824874009),(554,382835108136296470),(555,9445818456959444689053),(560,17114603703),(561,436900846203306001),(565,508967237811183693),(566,436895898266763281),(570,779215654804922503),(572,69825498677327),(575,140754602909879),(580,8523726907),(581,1753251),(582,131956429430928),(583,55531042119757),(584,76774980719650129333895310),(589,311994441502579288907440308268),(598,2292187139034409948597513936371728),(599,463926292795285545),(601,51133398310982),(602,131956228079773),(603,2150187976193165593699170983927814),(604,140202833797310),(605,982955220830359161395189170180),(619,52232909922324),(620,6241755206),(623,238708374114582547),(624,628941247698974383220416757902),(625,123710024220758),(628,2150175606465101724096830399414301),(632,1751958533391704108),(633,6789226064178855420037),(634,1567305453124878364),(637,17046683735),(639,120960977658043),(642,572024227046481959),(648,140203907621047),(651,51682885427219),(654,454892702577008665),(657,16617074115552468674508550751110873092),(658,29138736037893),(659,7969961796233367134240),(662,454917993894682649),(663,77380661294669605875671081),(668,14647012062339507888148),(682,123700695785527),(683,648564527977406486),(684,37936372719621),(685,56630486532132),(687,10847149437785720930344),(689,5192893613643884288457754436436008),(691,572024230469304367),(692,4685981958108189401125),(694,69826370822199),(695,572019282331172911),(700,486447590205202473),(701,980480549862111492157183737897),(711,15033172055),(713,53330475032593),(714,77077544396111991228653718),(717,29140078272537),(719,9408852876579008856212),(720,1153061708313092311),(722,59380540940373),(724,1012666085185398941849200246788),(729,1182071540700742911100902374766373612128714758),(730,441403896880578610),(732,9408902450813418619037),(734,1639371844329504812),(735,1639370194458083372),(738,72845898136035275568423069),(740,7674633757517434462344),(744,7563894739682481840262),(750,572019281996029993),(751,557137701187222732761161449495),(752,7674552683927042113669),(753,314470321470415540720478142508),(755,62129789739025),(756,4169324478868675223593),(757,1148550411231813822),(761,15089756444153048276996),(762,42207857213995476752897974104795234439),(763,118208439771199),(764,15503392855),(765,1153045214363582679),(767,34156065532741149415456796),(768,8117351107838344331409),(769,9408839381170336309296),(773,17614238568165740544017971682778382365),(776,1085491220153868433),(777,572019281593294873),(778,8264848494286016135264),(780,508967234589573165),(781,123151745458245),(793,53330475188249),(794,548888),(798,17614360247760827874246398087079804932),(799,4685972948162437439538),(804,46732801155089),(806,4685968447312394502206),(810,62128916914215),(817,1751936540138848260),(818,262464748901864310168371920935),(819,1769950938648330244),(820,3959857172),(821,1787965337157812228),(822,414377898519330836),(823,1751958533056086060),(824,1823994134176776196),(825,3318039),(826,69826572435503),(827,572019281593229374),(830,270246217769164845),(831,279256165937225769),(832,34155106153410185635667988),(833,62129789829199),(834,572024229395554372),(835,1013431976378949785),(836,56631425687559),(837,981897982156128310),(839,56629546967087),(841,262470492037476332793191841836),(842,3350807),(843,34155696606868522739826716),(844,3219739),(847,3318043),(848,3350811),(849,3006759),(851,3318049),(852,131398552502359),(854,3219749),(855,3252517),(857,3350821),(858,3186983),(860,3252519),(861,8191322725117076349008),(863,3350823),(864,1769972931565568044),(865,262472305979671133941301526556),(866,1783483730447679532),(867,3173222820734921252885),(868,1819512527466643500),(869,1842030525603495980),(870,2150187984959095424155178775380034),(873,14499618272979467206722),(874,14794766178158820032578),(875,572010483016982557),(877,55528894382125),(878,572019281995890735),(879,21103786607833989939478104948674297862),(880,3252549),(881,3318085),(884,3252551),(885,3318087),(887,14942340130748496445506),(888,2292164849161604518157858751168516),(889,14610298737421724516418),(890,224307217989731),(891,29140078297108),(892,53332018831430),(893,2271892347914856037619194541916176),(895,3318097),(896,4161118240),(897,32039855016569794759639046),(898,3219805),(901,3318109),(904,1580799754298769412),(905,3318111),(906,80273342496875),(908,212951378718396210410770571270),(909,572017632728195119),(910,454910295165706265),(911,80273342496868),(914,2990429),(917,20937491109219495116379289342525947970),(918,8486502182437828952214),(919,80273342496852),(920,1143994578694602878),(923,131951194325124),(924,46733808017437),(925,819735405523927094),(926,1035908187637710950),(927,684627416702812184),(928,1008886589873487968),(929,4981098332045319979028),(932,657604719426961424),(934,34088551882759),(936,18777414486429685263587256680030158901),(937,77380661380294081472905373),(943,999920074092650643),(947,89615902122005),(949,982956431121395484359301439494),(951,5704802357),(952,8191286718314249896081),(959,262474118076930293647676858374),(962,62129789444141),(966,7969961814377993674887),(967,486444289657053225),(974,140203907670199),(980,140200014823574),(981,572019281996038231),(982,454900949786730532),(983,11953940565910712549380),(987,140752253198397),(991,140754603008175),(992,110621361578704934185582662),(993,1148550411634614494),(997,454900949786730537),(1009,2150098844208105591415719610859524),(1016,463926292661289037),(1020,2150098844208105591415721020260358),(1027,140203236532431),(1031,29140279623709),(1033,1000287592003346619396503273478),(1035,32989040254996),(1036,828762946816933920),(1040,1148545463832207567),(1045,139646433140805),(1047,62126567981073),(1060,140200551743650),(1066,508950742452011053),(1070,107),(1071,66497856761722834489753684),(1074,5903665250101810143293),(1075,7674566190327542120583),(1079,1744450652739608897723787269685252),(1081,1157525167309324342),(1083,56631157776466),(1084,572019281996062807),(1085,70126220505421030774784055),(1087,69825297276990),(1090,382838957366747161),(1091,1148536666665394383),(1092,382835107532316694),(1093,77077876473537963310186646),(1095,391843406298685460),(1096,572024230469492798),(1100,34088551882774),(1101,463924642387099655),(1102,140202229817497),(1103,84122774044756),(1104,140203907621071),(1105,60480052568134),(1107,140202229817494),(1108,1148519072331514006),(1109,55531511914532),(1110,70126220825214540153864254),(1111,15101255833),(1112,33854018585804027250196524),(1114,69827176415287),(1115,1040449722765156487),(1116,2875675),(1118,25994340200031293565616132),(1119,8191061518541202309262),(1120,30240126828564),(1121,1148536666665304214),(1122,391858250309730311),(1124,262474118076966323544475885574),(1126,6825997952930667626524),(1127,1153054010523623612),(1128,1153054009516851357),(1129,77379369477638995556343833),(1130,9408839379524223475862),(1131,122106193763037307189280812),(1132,1639370194458222636),(1135,9445746394417134674080),(1136,9445881507353825247385),(1137,572019281996005438),(1138,77380660758732454125559833),(1139,84122774044758),(1141,69822679760934),(1142,454896551270432809),(1143,65288783381671362859958405),(1144,414377898989232148),(1145,2271904730338006202848682145497134),(1147,1080947483116642342),(1148,32039670540121858879045636),(1149,3911173669917072728105),(1150,32989040255012),(1151,572010484829143110),(1152,55531511914578),(1153,14698602653),(1154,69822679744544),(1155,495452588020785190),(1156,34088551882790),(1157,123709756727450),(1159,454917442998018089),(1161,486444291267928132),(1162,55531042111558),(1163,454892702644117542),(1165,69822679785510),(1166,436895898602479645),(1167,53332153065504),(1168,62128917299232),(1169,140754603065559),(1170,572010485164728345),(1171,62128917282848),(1172,62128917282841),(1173,88255274563521079140515880),(1174,7674638254518985408648),(1175,123709488152759),(1176,572013784035156023),(1177,120411020517526),(1178,43985163067417),(1179,55531511914516),(1181,819705715421003796),(1183,62126433706001),(1184,55531042029576),(1185,16107004001),(1188,38487470710809),(1190,38387896282777701094899756),(1191,14905478176593488027680),(1192,100061262946358),(1194,2150098843603716459575852614696964),(1195,8117414171977224265868),(1196,382836208453320729),(1197,553977392339886100),(1198,7584096323),(1199,122060556427421),(1201,31133049948863736154619920),(1202,122060287959063),(1204,508962286787174438),(1206,8117414155484079988869),(1207,69825297104947),(1208,680096875751579673),(1209,53332018872397),(1211,22542136057876),(1212,436900846605959197),(1213,391858252256043033),(1214,262471096758649569834780794900),(1215,140203706269879),(1217,30238717452295),(1218,436900845532217353),(1219,6715317457704702353462),(1221,30240126844950),(1222,454892702174330888),(1223,14499438108649850052614),(1224,72845455256526777952116878),(1225,22542136057878),(1226,238708374114467845),(1227,1071984270166900942),(1228,62870636653085369849487502),(1230,454892702174330905),(1231,86321730322579),(1233,1148531717184946326),(1236,7010483410271739207822),(1237,46732801359901),(1239,62128917299292),(1240,311992929939422362203222278210),(1241,1148541614467506329),(1243,53331481591837),(1244,140200082071705),(1246,454896551404675113),(1247,52896740328292604724740232),(1251,55617339886213690410459230),(1254,69825297080375),(1255,26391030841369),(1257,495452589698629654),(1258,2751758353),(1261,88520954478620),(1262,972895730301067411),(1263,3800484196624749502471),(1264,60480052568102),(1265,2150187976193350061137708989063174),(1266,118761685827607),(1267,7047444454062500708488),(1268,970583076095590595141503926313),(1269,572019281995808830),(1270,83021651173429),(1271,6510329873),(1272,9445746394417134698656),(1275,127004733988935),(1276,67103352950414751847989380),(1277,62126568210477),(1278,572019281995980887),(1280,596756922519027677571207823505),(1284,56631157776406),(1285,62128917037073),(1286,1080990362929848404),(1287,56630687973398),(1288,7584202769),(1290,1148544913673797807),(1291,60480052453414),(1292,67102135271651103778979985),(1293,47832917008403),(1295,2150173129678587115110931150110740),(1296,837766848812695697),(1297,572019282331623472),(1298,572019281391902771),(1301,6789226069124912496691),(1302,140203706294487),(1303,7584186385),(1304,9408668240540165488790),(1306,56631627538470),(1307,1080947483116970008),(1308,140754602934335),(1309,9445881505702342918306),(1310,26391030702085),(1311,62126433837088),(1312,62128917086216),(1313,508960089911697440),(1314,118210788769887),(1315,382843355748802580),(1316,2150190453584585897409895756611588),(1317,14647012062339038109700),(1319,69825498669118),(1320,123314603042287727034376258),(1322,88520954380304),(1324,495452590638030889),(1325,25994340335139282386731012),(1326,436895896656093206),(1327,508967236401618977),(1328,9445881440274957778966),(1329,7584178224),(1330,1819512527802261548),(1332,32946918338680239438708780),(1334,34088551653395),(1335,69823015346224),(1336,53332421550148),(1337,572010485097168925),(1338,572010485097603104),(1339,140754602876991),(1340,18777495598732707710884514905230524448),(1341,4501460462632102674469),(1342,34088417468441),(1343,2150173131189928875084352686768172),(1348,67627347927078),(1349,69822679752751),(1350,9371959419221404950654),(1351,262471399174598936929398964252),(1355,824253300950188182),(1356,69827176046639),(1357,2213847997219260760069),(1358,122106193731505509573689376),(1359,33853944744784538091667500),(1360,110016271317446433922424869),(1361,59380406648917),(1362,508963386433019940),(1364,15638249513),(1365,46732935602205),(1366,77077876473534115019489430),(1367,140203907727582),(1368,140754602934455),(1369,548905),(1370,572010484829118496),(1371,140203907596478),(1373,140752589643860),(1376,144296839433610434885571216589253932892164),(1377,382828510462550021),(1378,59380540940324),(1380,56631426277455),(1381,140754602877111),(1382,59380540940356),(1383,55531578957860),(1385,4132561606655657517102),(1386,21442624430087),(1387,8523595835),(1388,572013781216305193),(1389,454917444675936324),(1390,56631627014151),(1391,140203907539134),(1392,572024229395554336),(1393,1004420926618452022),(1394,1769964133459124242),(1395,247720521641435143),(1396,117661570228367),(1397,1866194634914819644647154707906564),(1400,126457663250599),(1401,118210252169382),(1402,972895727079120967),(1403,454893802491289620),(1404,17046528094),(1406,7181475908),(1407,69826370846779),(1409,547232368000732618430704918670),(1410,53332622827552),(1411,24741763350557),(1412,72844717400281775747604625),(1414,1819512527466668073),(1415,69822209974304),(1417,77380661335249289106178205),(1418,2576128491365168170659189658861612),(1421,7315234848),(1422,110621398517234025747955790),(1423,105011884048467),(1424,53332488609824),(1425,1153061708514517214),(1426,122408425186410819356295234),(1427,119688342092277903713206338),(1428,122609975935060),(1429,7305658334849832984711),(1430,110621398472192531379150926),(1431,140202162454711),(1432,101167351906343),(1433,1080987069898653895),(1434,436899197472735261),(1435,122060220317767),(1437,722987209224346665920328048644),(1438,9408920467961378693326),(1439,66498484090639526938181777),(1443,56630687965263),(1444,6493974569610130817159),(1445,53331616104480),(1446,24741763383321),(1447,2292174755704676234238832385720349),(1448,548917),(1449,463924644199129120),(1450,56628540227631),(1451,463924641380319239),(1452,144296838723706290810476723457673614475268),(1453,4021840609816753848364),(1455,2555860939762476901350322098241602),(1456,14499618258134516482092),(1457,32988368936977),(1458,1787965337627672585),(1460,17614299336156716655798721020602515460),(1461,53332622385169),(1463,8486515702584237539465),(1465,534855082711522775972787028022),(1466,1035946675980648582),(1467,972878684850626695),(1468,60480052510807),(1470,1144000075715584033),(1471,6789226047682825166935),(1472,55616491367525793297211525),(1474,33853944744784538091667493),(1475,2150168177918503742550628370685956),(1476,56631627522084),(1477,454910295165706260),(1478,140203907670206),(1479,8301958157414907936913),(1481,463922444504342535),(1482,127558852305022),(1483,53327991848980),(1485,13429734144349726933060),(1486,1008892084880678937),(1487,1153061708313141438),(1488,67),(1489,131949919002691),(1490,67102135271651103980306574),(1491,2150165701131620149133762754002972),(1492,1153061708514320574),(1495,119860593524820),(1496,7969822202790015082632),(1497,968375087236694163),(1500,69827176546359),(1501,29140346839060),(1502,262463237855265752722788368388),(1503,69822679760918),(1504,69822679785494),(1505,62129789599785),(1507,81917643235378),(1508,29140413816852),(1509,999917328668999815),(1510,29139474292756),(1512,72845344589573134576918664),(1513,53330475188253),(1515,572019281593335895),(1516,707149264137011284),(1518,17614360195764021198591594200123359236),(1519,2292184664968199880246755970121772),(1521,571987392802971689),(1522,15089819494550180372486),(1523,981897982155882520),(1524,123314344747336099095494722),(1526,53329065615380),(1527,454892702174257172),(1528,67707741933633084106915988),(1529,9445187876036402389033),(1532,140754602909886),(1533,131957436235919),(1534,56631627382820),(1536,269902968529932455462302138396),(1537,62129655373895),(1538,8486511133004046704681),(1539,62129789739056),(1541,121502746542108),(1543,15089733919008555704326),(1544,1819512527668027438),(1545,486444289657118765),(1546,83569729527832),(1548,9445818460806795092077),(1549,463926290647785513),(1550,56628070391815),(1552,9445656305929161031837),(1553,140203706294494),(1555,631416521838774197975761789078),(1556,77077876473537962840424601),(1557,56630687506451),(1558,1416248423091927176350967455143565746749554746),(1561,60480052543575),(1562,60480052568151),(1563,29140078370836),(1564,53332018831392),(1565,1008889885857849365),(1567,69823015288879),(1568,26391030841351),(1569,508962289807368260),(1570,62129185644621),(1571,122105418752059091603234853),(1573,1992356458997280194564),(1574,14315123789751604518916),(1575,131951059804241),(1576,140203236507823),(1577,279807395833728110513388732462),(1578,1148541614467629206),(1580,62127776063527),(1581,572019281391935567),(1582,7674638256168252833927),(1584,17593863929873),(1585,463918594938707993),(1588,360325356336767013),(1590,140202833854647),(1591,53332622811168),(1592,3911124121526621863942),(1593,252559716987521837668862312452),(1595,262463237744553761983627837444),(1596,25388475337674377253666820),(1597,963862685005815845),(1598,1677885457),(1599,262460819745340580137078677510),(1600,572017632325853246),(1601,1008926177124515936),(1602,572019281996030039),(1603,995408777883877400),(1604,277330607474187983474303238160),(1606,999917878961954963),(1607,454892702778335252),(1608,85765463941141),(1609,8892253977669620867212),(1610,29139474259987),(1611,85771571437601),(1613,85772108308513),(1614,1842034377115516977),(1619,391847256133115929),(1621,79171548880929),(1623,8781695141197050732597),(1625,628940642977733588884137361553),(1627,454892702644117512),(1628,968375087236694169),(1630,463904850171043881),(1631,17614340000019892293831591029203386408),(1632,382835107062530056),(1634,463901001410486280),(1635,14905541226988136923168),(1638,382843355748802585),(1639,62129789599789),(1640,1819524075560099884),(1641,17114710241),(1642,55616491367525793297137797),(1644,65289927187904618030112904),(1646,62127776047141),(1647,7305658333200229924999),(1648,1966243),(1650,14905446626656480796713),(1652,463922444504588329),(1653,43985028718597),(1656,62129789829217),(1657,56631426146372),(1658,1842030525804879918),(1659,572013783833829438),(1660,14610298722576773791788),(1662,454910295165779973),(1663,101167352037529),(1664,2150190453584401461496005454520324),(1665,62129655382057),(1666,382836208453361669),(1669,463926292661051433),(1671,53330475089945),(1672,1080947480969519125),(1673,85772108210197),(1674,122060220711065),(1676,140754602959031),(1678,819287),(1679,122060220711095),(1680,247727118711201797),(1681,26391030824985),(1682,684602124646391829),(1683,1753188),(1684,10201260056),(1687,55531042127892),(1689,140203907539151),(1690,69822142816288),(1692,702616523961442357),(1693,454910295635566617),(1694,69825901322327),(1696,262471399174598936928996311068),(1697,262463237744567271133242507268),(1700,88520953921552),(1701,69827176570927),(1702,62126568210473),(1703,53331481591816),(1704,18610530701354691351287750754771795977),(1705,454917444944371744),(1707,15089828501747556081668),(1708,14362542104),(1709,14362673192),(1712,61028264697864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2510315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a122a0c29f1825 0x15fc2be8a9f0c42 0x1a1454f85768afb 0xc4425386230c4e) (w 0x14414084ed0afa 0xa5a2ddca710a82 0x15dc373862104fa 0x13b454f86d30b4a)) (q (w 0x16f402b87228c0b 0x18841f585770796 0x13b4302868508b6 0x1f1c10681948c0b) (w 0x347c0b382970236 0x199c34d86ed0d1a 0x104285805717ca 0x1be41f8854d078a))) (q (q (w 0x244c23c8a9f091e 0x39c3d682050c0a 0x1f5c05d8ccd148e 0x1f4c53884ab0f92) (w 0x9f436646798f9a 0x2a8c31084ed0d0a 0x9f653885a50aee 0x1f242dd867900a1)) (q (w 0x8243e983e702f6 0x103e20787dd0f9a 0x79426385fb0ac5 0x124c54f45638ed2) (w 0x2a7a33dc4a70cf3 0x19e4251862d09aa 0xc3e14e867b061e 0x10ce1f884331281)))) (q (q (q (w 0x197c28388d30ac5 0x1f4c1f387cd00a2 0x103c3e882090fb6 0x1ce402842099ab6) (w 0x1f4c1f382090f0e 0x13f414442098f9a 0xf9e2098c5a8513 0x110a207c503119d)) (q (w 0x81c1408afd15b6 0x1dca251c3b50a5a 0x18e226acc911a26 0x1de2220c5030882) (w 0x117c47c4563876a 0x241fe86c88cf3 0x33cc25143fd8636 0x2d5c1da8d3b12b2))) (q (q (w 0x20c4251c3010ad6 0x211c1a288308cf7 0x1b141b581be8d9b 0x81c366883100ae) (w 0x4b45668bfd19e6 0x15ac5aa8b570cf6 0xc0436d831b0012 0x19ee4238d2700a2)) (q (w 0x11e01f80471281 0x1ecc48d85df1315 0x31cc1b781be8bbf 0x39c3c985df008e) (w 0xc6c0048aab0176 0x1d343bf404781b6 0x1b363a68c728bbf 0x226435b836f16c1))))) (q (q (q (q (w 0xc0400380c30112 0x90c02388308db3 0x212c46b8196808f 0x197c32d84130e16) (w 0x108c16186c309ee 0x189c24985770b6e 0xd544188d2f0952 0x4b40238bc9062a)) (q (w 0x1b6c2a1831b0012 0x211c69380510602 0x11440cb40478cf6 0x197c32d84bb1096) (w 0x3cc05d88d301fa 0xc042a18831076a 0xd743c98507108e 0x4b469d8830825b))) (q (q (w 0x349c121867b008e 0xdac0ca404780a2 0x44c65380df006e 0xc6c00481410046) (w 0x283a011c0051072 0x2431e83210932 0x12b4175412d8636 0x45407f86d10392)) (q (w 0x8041cb83951436 0x9741e68c35025a 0x45618d800916aa 0x1d3465f86710781) (w 0x8c08a86d90aaa 0x205c47e8117040e 0xc0436d831b0012 0x10aa011c0051072)))) (q (q (q (w 0x14c440387c30882 0x150c007865b00ba 0x2aec5d7405d800a 0x283432f840911a2) (w 0x30d42e58cd3032e 0xe0c0ed805d006e 0x8c1a9835d035e 0x1446938047000a)) (q (w 0x36c2cf40238486 0x3c57b81af0212 0x1554028809b1132 0x1441c84af006e) (w 0x8240a080170a86 0xff2023c0231a4e 0x3341aa8acf15a6 0x2ec3c780ab01ce))) (q (q (w 0x2e2c36d89bd0502 0x211c104830118f6 0x8c6938051076a 0x11e023805d9062) (w 0x146ac80b500a1 0xc6c011804700ba 0x11e1aa89548047 0x17625e81550989)) (q (w 0x26e1bb85051211 0x19603286710441 0x17ca055c34d0661 0x2d61f883eb004a) (w 0x198a066c4ef0ec9 0x22208ac10b021e 0x4544c58cc1007e 0x22659d86ab0d6a)))))) (q (q (q (q (q (w 0x5d208ac9870ff5 0x1442041178a42 0x5561808088825b 0x5d63aa80050ead) (w 0x5c2100c3b51a4d 0x27c4df41718102 0x88601187fc840f 0x34ba059c0b30c39)) (q (w 0x3e442189ab0c56 0x1fc09143219062 0xce411780ab066a 0x1eb414681f718f6) (w 0x210c3d982c30c72 0x7dc0d840ab8a0e 0x1e3c2bf80370412 0x1e4c05585b70b4a))) (q (q (w 0x197c3d980510642 0x20c41da80230ffa 0x7743b840ab9086 0x8be4f381868363) (w 0x20fc41e8a0d180d 0x30e44d8854e8643 0x1e603c82088663 0x1f2a1a0c34115fd)) (q (w 0xed45c5849f0502 0xd36104828197e6 0x1b2a1e0cb8b0411 0xe5c1ce836d05ba) (w 0x2102220cd3519ea 0x1f8a228c1d11a32 0xf41cb859b0562 0xd740a8814b073a)))) (q (q (q (w 0xac63c449981d6 0x5c419c84f28057 0x2e743bb417183c6 0x7443ac449f9936) (w 0x74c3bb44ad8e8a 0xfdc28d44af839a 0x103e32f840e8977 0x10fc16d83b501a9)) (q (w 0x26c41aa82491696 0x154437b83c7050a 0x3cc002846f03a2 0x13b4402800905b7) (w 0x1fec494805109ce 0x2f94409892a897b 0x2fa437786930d66 0x29041f580411806))) (q (q (w 0x181c15984e709da 0x13ce237860f05c6 0x2fa434986b31255 0x2002282c4e709da) (w 0x1cec09780db0782 0x78c3fd833b1702 0x1486028812b0ebe 0xa342e8807513cd)) (q (w 0x78c0d6819f0336 0x198431c419f8122 0x27405b87a7031e 0x78c43384290906) (w 0x4ba0c7c0750122 0x5bc510818f0676 0x1d404e80b7036a 0x14ac29e812b03c6))))) (q (q (q (q (w 0x14ec345819f0122 0xcea0c7c7a71206 0x78c5c0807b040e 0x5b439d419f8256) (w 0x1744300819b033e 0x2440f187a7031e 0x5b6481853b0d16 0x11d40b7818d045d)) (q (w 0x5b429088bf037a 0x49c0f187a70456 0x672093c09d00ea 0x28c10385c90122) (w 0x240c0b68521116e 0x49c300807503c6 0x1802051c22b0f4e 0x204082808b040e))) (q (q (w 0x5b43af85210e76 0x78c3d380a30456 0x1424280868a8117 0x1d3463840a38116) (w 0x2745ec4127837e 0x29c42a0860482db 0xf041da88ab0f96 0x1c541cf831f03fe)) (q (w 0xd3438f418d8412 0x2b5c337418f8e5e 0x16f454f87210a1e 0x1c7c38e80508337) (w 0x67e104872f002e 0x121417c85b70165 0x188c31387490aee 0x1d9c1da8d2f18fa)))) (q (q (q (w 0x1cdc32f85f70e5e 0x2ce38f82410e62 0x2a3a0cdcb1b0335 0x15442c3850f058a) (w 0x15dc1f483e50aa6 0x2d4c6a983570336 0x168c39e856b010e 0x16c03382f904da)) (q (w 0x52c0a88749007a 0x7cc18f873718fa 0x1d040e884ab03ea 0x90439887150166) (w 0x5c38f839f033e 0x21c3b387b0810f 0x1cba043c48b002e 0x2641d584c312e2))) (q (q (w 0x21c20584050822 0x2ce2a18141099a 0x63c32c818d0e61 0x1c7c39780050e6e) (w 0x1cec1b88718831b 0x1be40b883f10082 0xfd41878749091e 0xa7406d860508f2)) (q (w 0x1eb452380210ae2 0x2f9c002828b04fa 0x102c20284110166 0x1c542dd8a71010e) (w 0x63438f83b5063e 0x129a0b8c72f073e 0x15fc5cd83970622 0x1bbc54f872714ca))))))) (q (q (q (q (q (q (w 0xed45388c391696 0x10520c6c3010db6 0x5c4398818f8256 0x2cc5f380990756) (w 0x21c20584050822 0x7141b180208167 0x41c079814b0382 0x4242f684c70e7e)) (q (w 0x14a462a8a2d13f2 0x101420880990756 0x1cdc39780870816 0xf1a083c0b30e82) (w 0x234a0b8c35d038a 0x141c38f819b876a 0xe7c07981710042 0x1d0439b865f000a))) (q (q (w 0x2f02010c72f0166 0x2f9c2638b7313ca 0x1d0408387310042 0x104404c83ab0166) (w 0x86043840b080a 0x20e2059c0051019 0x740434107800a 0x21e29480dc803b)) (q (w 0x2e0206ec4af0959 0x4cc4cf419f83c6 0x6b62d882148267 0x2c22008c01100a5) (w 0x16b424d405386ce 0x7ce2d688f2837f 0xafa0fac5ad06e9 0xacc38d420783ce)))) (q (q (q (w 0x8be32c82a0842b 0xd120d2c1fd0349 0x2942fa42418b56 0xa60788028814b) (w 0x1c62078c6351179 0x15ac4ef427d81e6 0xace17982088543 0x82215fc2f50411)) (q (w 0x168c104420f841e 0xbce17c8208858b 0x822132c2650411 0xbb410442ef85de) (w 0x98e131820885db 0x82212fc25f0411 0x1fc10440818102 0x1f603e820880ff))) (q (q (w 0x82203bc0770411 0x99c10442f58672 0x986130820884cf 0x82212dc25b0411) (w 0x8e410442338466 0x8de11b82088473 0x82212cc2590411 0x8d4104425584aa)) (q (w 0x9ae1358208846b 0x822134c2690411 0x9b4104427184e2 0x9b612185a68413) (w 0xcfa041c2430105 0x42c26f42438486 0xc7e2d683d685f3 0x18844b98afd1859))))) (q (q (q (q (w 0x22d443f8ad70c96 0x14219cc371076a 0x50400b40218042 0xcee0308d42802f) (w 0x17945ca83ab0b2d 0x1cdc16287310e6e 0xd1654c8c88867f 0x1f0424b85a90e69)) (q (w 0xd3661583cd16be 0xd8e3cb80110eb5 0xdd625580230365 0x82611b82c50411) (w 0xd5a1cfc2f51971 0x1f405f43c18792 0x1262046c08d0566 0xf5e075835d1536))) (q (q (w 0xe142ca4405838a 0x14545f4440b8f52 0x1a4a208c5530aa2 0x175c45144158ace) (w 0xafc177818688eb 0x22ac43287ca85df 0x2322245c1ff076a 0x245a24cc0610572)) (q (w 0x82a19dc98d0676 0x19bc08d86ab0006 0x30441aa835b0ce6 0xc941128315062e) (w 0x89618083230d8e 0xc8e0eb812b1559 0x20c2192c6590ea5 0x1b943d7449b8a56)))) (q (q (q (w 0x12be2e78682895b 0x44c4bd85831315 0xcc04144c38c4e 0x12ac2fc80368067) (w 0x137e08180208107 0x4fe11a813f065d 0x69a280c35b13f5 0x5341828d010086)) (q (w 0x1c40ff8c8f0272 0x1140a64139933a 0x8dc1cf41a78082 0x109e21386388a43) (w 0x6c22a0ca3f10ad 0x1cb425f45558a76 0x238c57a89ea8acf 0x160e20c86fa8ae3))) (q (q (w 0x27aa2cbcbdf1445 0x33fa13ac5cd04ea 0x9c22cdc23705ea 0x26e2138c237058a) (w 0xb4460459f85ea 0x1dc5a4402d805e 0x168e2898b92805f 0x170430b822f084d)) (q (w 0x2c8c2f285331906 0x2fba117c4470f6a 0x301447689e103d2 0x21444298815109e) (w 0x28ec1b2828f06ba 0xda44288cbd0ffe 0x16843298b230b96 0x6cc2fe87b50a66)))))) (q (q (q (q (q (w 0x2f340ff884e83d3 0x213a213c83301f2 0xc941a987ff137a 0x320c213879511a2) (w 0x34cc3da87e903d2 0xb1411741e98366 0x16841b28652845f 0x1ed41928c830a66)) (q (w 0xd963ca8d330bfa 0x15c39185bd0b49 0x23444198353102e 0x1b6c4818c83082e) (w 0xd943ff830116ae 0x34cc2fe88150f2a 0x7a411788510ad6 0xed439c422f8366))) (q (q (w 0x8be419884f045e 0x4e00980190039 0x16945fe8cf31709 0x142c67440198ad6) (w 0xef200ec3cd0a5e 0x241a119c2c50466 0x7c0104365843a 0x13f400ac0150036)) (q (w 0x2544469401b8a06 0xe8200fc8010eda 0x34943bc84a714da 0xf142c388a30c4e) (w 0x22643a68109098a 0x21821d0c01f0602 0xefc5c343bd8e3a 0x109e43b862b092e)))) (q (q (q (w 0xb4c05e824f016d 0x2de2e58bfb0c1a 0xfc2127c53d1851 0x200456680bb06be) (w 0x1fec404895108de 0x82223c85d0ffe 0x200a03cc07900fe 0x111e0a08635088e)) (q (w 0x111c27ec2f5165d 0x111c2cf822a888f 0x12f43b6444780a2 0x253a25ec7ff1012) (w 0x135c16d45038ce2 0x4f426688a68a5f 0x169e2238533897a 0x248452180f30a5d))) (q (q (w 0x74442588111062 0xf342868d408a5f 0xf4c490892907ae 0x14bc00281770166) (w 0x356401b894303a2 0x111c2d381b30a1b 0x18a40b5444780a2 0x169e64e84008a5f)) (q (w 0x12845ad8355102d 0x173c25784350ad6 0x134453c8b531696 0x2423789210aa6) (w 0xc045aa8c390636 0x8942c28914886b 0xe441c68c071212 0x12be1808b5508de))))) (q (q (q (q (w 0x892039c4a100e5 0x1e7c0c6832306d2 0xc6c0048b55086a 0x250c25583010282) (w 0x12dc1cb45a98516 0xda428089090e9a 0x21a43cc842d0646 0x12de14589430b52)) (q (w 0xed405d8cf306ad 0xc045aa82250ad6 0x19543bf43578d8e 0x205c1aa835710d2) (w 0x24243a686c7051e 0x70444583691092 0x3384095853d096e 0x12de4a184ab0282))) (q (q (w 0xda41748a551115 0x16a641e8397073a 0x1c5c27c83f30a3d 0x16a41ae8cf50e1a) (w 0x12ac490855309a2 0x18ec594883d08de 0x2f6442f45a98256 0x113466f85bb85a2)) (q (w 0x2424047804d0426 0x212404082b306ce 0x222c3aa879106d2 0x16a40e081d30396) (w 0x20dc5aa8b290256 0xc04670863b096e 0x128405a44b79286 0xa4c42a45a981ce)))) (q (q (q (w 0x12de25b84468b93 0xfc22f9c3690d8d 0x129c01384930bfe 0x3ec01688c10952) (w 0xd5a07dc31b0012 0x50419183690e9a 0x1e5442888530956 0x12dc41983011356)) (q (w 0xffc0ca4323888e 0x39c084836b071e 0x23f440b815d0d8e 0x74c2578bc702ea) (w 0x10d407d846f0382 0x1414588451096 0xc040a0831b0012 0xf6c1ce415d9286))) (q (q (w 0xba44f78a2f07ea 0x2d54237896303a6 0x20dc41e883107a6 0xc6c004894302ba) (w 0x13240d983010282 0x57602884470646 0x7742e58a110eb1 0x4ac42b888b0cae)) (q (w 0x6562c788410a7a 0x154c3bd84d105b5 0x2423784351242 0x19aa16dcc390636) (w 0x2d5437b86c50216 0x8444c18d211112 0xb6c3c088691a22 0xb6e180831b0012)))))))) (q (q (q (q (q (q (q (w 0x1b1c1b4838f0c05 0x1e043bd84af102e 0x250c16d81d10a7a 0x2ef449f42db8956) (w 0x242ab87550216 0x16c0a743238636 0x195c44580b70212 0x245368502816f)) (q (w 0xda405b43db8636 0x2ca419181d907b6 0x34845aa846f0f22 0x20f422481d11306) (w 0x18ec16d8773106e 0x57428689430602 0x3ec5b440b7888e 0x2d5444282110946))) (q (q (w 0x215c3bb8c3b1356 0x2dc429883310a2 0x1440ae84470602 0x25445388018816f) (w 0x5762fe88031002 0xe7c2a78af11489 0xe5c1a9863909ca 0x28c42e1833306d2)) (q (w 0x196400b82f50262 0x30e40ae40179a66 0xb6e0a08635002e 0xed42228b53061d) (w 0x30e4421856b0b4a 0x18d42fe82db108a 0x2dc02880050282 0x1e2c051874e85b7)))) (q (q (q (w 0x74c6998acb0147 0x2ec2191c6590396 0x8ac3ab82f50102 0x74c0e083230992) (w 0xb6e05b800505b6 0x634157822510b5 0xda400689090736 0x17f44f7850b0ca6)) (q (w 0xabe32c80050c6a 0x78c1ffcbd10029 0x1d6c48182f30102 0x17f4006818d0f2e) (w 0xabc69981410c6a 0x210a157caab0282 0x18d42fe82af031a 0x14400680050282))) (q (q (w 0xe74148822c855f 0x10d600288fd102e 0x111e179808107fd 0xabe16d82af016d) (w 0x216c5aa8a770449 0x29dc36344af8602 0x240c17983fe896f 0xfc43cc875d00b6)) (q (w 0x17f4276854b0032 0x661da8d330382 0x29c400c84b7126d 0x74c31a84af076a) (w 0x3400286590396 0xffe5d480148033 0x9041ab805719f1 0x15ac2d28b5719e6))))) (q (q (q (q (w 0x210c1da80bb0db6 0x64422884716aa 0x140a08635016e 0x90616d8301055e) (w 0x142157c903088d 0x95c00a42418482 0x2b2c0ae42579346 0x3a400a84170cb2)) (q (w 0xffa0aec76f1a66 0x6bc192838508fe 0x4c32c815d0456 0x1e5c143888482bb) (w 0x17f4006818d0ef2 0xa1e145876f0cb2 0x5414381d10031 0x210a00ccd3301d2))) (q (q (w 0x643ba88450946 0x133405b828b02ba 0x660288241000a 0x2d540aec6f70385) (w 0xc8c00b87fa8483 0xa1e26985b4802f 0x2a3c1b581831025 0x1b6c14386930dde)) (q (w 0x2b4c56641838602 0xe5c1cd83e306aa 0x194c2e583691146 0x154c2a7850b155e) (w 0x2d4c6a98b570306 0x20e42fe88350ad6 0xc045aa8659101a 0x1d54157879085b7)))) (q (q (q (w 0xb6c0e081d30396 0x2dc0288d33002e 0x89a00bc019106e 0x28d43e08add0d46) (w 0x18ec48f83991a3a 0x1d52157c3cd0bfa 0x7040e981610102 0xbd45308109055e)) (q (w 0x196441883cd0456 0x2d7c0c181a8855f 0x247c68e856b1aa6 0x2d5412e85fd0c76) (w 0x2742dd41838602 0xbc405e828d0142 0x1e44179808108b2 0x74c0e5875512c6))) (q (q (w 0x1ec415781830382 0x20c40a0880d1072 0x2d7c25981a88307 0x247c68e856b1aa6) (w 0x6a61e685fd0c76 0x5c264818300a1 0x5e00c8837016e 0xb6c3c883250ff5)) (q (w 0x34cc028801507ae 0x20dc40688390f62 0x133405b80e903a2 0x3a600c80170ee6) (w 0x74407481a91061 0x203441b80170ee6 0x8ba00bc0b70032 0x55c09940198cb2)))))) (q (q (q (q (q (w 0x643f440e980f2 0x5e05b801702af 0x196c59e888711c1 0x118411540b7898e) (w 0x6a600b80b70307 0x5c0d480b70045 0x8be17a8cd88353 0x29f43c58507003d)) (q (w 0x1db432d84b906d2 0x141c225856484bb 0x14a432d8b3d145a 0xb6e230825c855f) (w 0xe82191c0170352 0x28b428383690b96 0xc6c294865b0972 0x128c07d81ce8733))) (q (q (w 0x1e7c46088170422 0xe64689879b0eca 0x73e555830116aa 0x73c018c0310f31) (w 0x6a400b83231556 0x196c2838206839f 0x81c20281ae840f 0x1dd4423864902ea)) (q (w 0x5c00281cf0996 0x6a602881a90ede 0x14e20e7c5291115 0x298c53286c501c2) (w 0xdbc1c6838b1306 0x402070c31b0012 0x1a1c3fd881701b6 0x14a409284c700f2)))) (q (q (q (w 0x49609e81ce8203 0x24fc3aa836903c2 0xe140924207907a 0x49610383970382) (w 0x1fec22480b90f21 0x1dcc49f8755024a 0x1d52080c83d0202 0xda40e081e7105e)) (q (w 0xd743c884b9055e 0x6a4028883d0202 0x11843fd4101802e 0x5c0d481010046) (w 0xb0415380148203 0x974092c8a1098e 0x14a409241a98a52 0x240c2e08014824b))) (q (q (w 0x4943b288a10b72 0x11840d48aab110a 0x6a600980170202 0x2ac6ac8d3b1a4d) (w 0x5c00281010352 0x170c00d86388353 0x242a103c65d1a66 0x17b400a8187069e)) (q (w 0x28b4699840f040e 0x6a41a982078972 0xa9e00b81010026 0x8c0438a3b0455) (w 0xa9c161840f0b86 0x40432e81a906a6 0x21e0098017000a 0x19742f58bf90029))))) (q (q (q (q (w 0x21e04380508353 0x1fea153c0a10029 0x5c04381010a22 0xa346488816855f) (w 0x81c02885ed06a6 0xabc0928773145a 0x21c3d880170202 0x8c2cf87fa824b)) (q (w 0x239468c87fa840f 0x20c41e682070ee6 0x19740438837024a 0x230200bc0170202) (w 0xb45208027004a 0xacc1098268804b 0x4c1b488491212 0x2409a814a810f))) (q (q (w 0x172c2f341018636 0x2ca40ec897f0eaa 0x171c00a41258c76 0x81e1dd8c42826b) (w 0x2a7a157c1cb1669 0x2b142ad8b1b0842 0x13cc55142c1901a 0x2ec520832386be)) (q (w 0x20243ff880112a2 0xeaa1a7c009100a 0x1d7c1ee807919aa 0x14f40958637031e) (w 0x40c19f435f83ae 0x67c047815b005e 0x6321ccc1d70102 0x636430876103a6)))) (q (q (q (w 0x11bc095853d0d75 0xd7c145879f0f2e 0x1d6423986ba86bf 0x314446a81870732) (w 0x1e540eb812b0a7a 0xd7c42788571556 0x10fc06a435f8c76 0x10b421a850506aa)) (q (w 0x35652185510aa6 0x11341558429090d 0x352155c08f017e 0xdac0fa40d59956) (w 0x1aec06a41f58492 0x313c0c680d5801a 0x23540c3828f0556 0x4ac00681d7051a))) (q (q (w 0x11bc35d43998a7a 0xe643cf87970743 0xa2c095853d18a2 0x2c617480b08733) (w 0x61c155875908e6 0x14f462888d5051a 0xed43ca81d70256 0xe6442788571556)) (q (w 0xd7c130825b04ce 0x248c2c8818e84b7 0xc8c1f8425b84b6 0x99e012846f076a) (w 0x343c087770ef2 0x21c28080d48647 0x301c2e5865706d2 0x14f4191812b08de))))))) (q (q (q (q (q (q (w 0xacc613408785a6 0x21c0c6879f03c6 0xa2c095853d18a2 0x99412f8263001a) (w 0x17fa043c32304b6 0x97e69784a90926 0x14f40a983ab8d76 0x215c55583b50256)) (q (w 0x98c1328087109e 0xd3c006832304b6 0x83c19f40878012 0x44024802f0732) (w 0xa3c35d80d50102 0x4ac0eb88d5030e 0x18ec29e8c510646 0xa3c06a82b308de))) (q (q (w 0xe1c0eb88d5030e 0xc04009846f0742 0x14f462883230256 0x56444e4011802e) (w 0x308404b835f0342 0xa3448184b50856 0x4ac0eb88d5030e 0x12629e8c510646)) (q (w 0x61c159808f089a 0x75c0c688d50102 0x14f462880110f3e 0xc8c006828b0256) (w 0x5c009834f0012 0x10bc08283c28023 0xa94151848d0342 0x12d4024842b0566)))) (q (q (q (w 0x31440c3828d1042 0x240c095853d11aa 0x1ddc555879503ae 0x4c043834f0022) (w 0x2e5a008c009002e 0x133429e80f312ca 0x259444c40498282 0x12442b80e10a7a)) (q (w 0x230444282990422 0x12f40a084cd01e6 0x210a008c0110282 0x34002884b04ce) (w 0x440d9822b0012 0x4c417a88a88023 0xf1409e88c28093 0x1e043bc846f122a))) (q (q (w 0x5c11b8049099a 0x21c0248776810f 0x1260088017046e 0x28640ec82b30555) (w 0x34bc285875b070e 0x16c009892118fa 0x7440a5810902a2 0x7dc079831506a6)) (q (w 0x296c1828c95092a 0xa43b7831b0956 0x7440a8814b007a 0x2d2c221408781e6) (w 0x21c4308c39076a 0x5440a58029007a 0x21e079885d03a2 0x1b0c3838b650865))))) (q (q (q (q (w 0x12a424a849309ee 0x14b41da8d2f040e 0x1dbc0438857109e 0x217400b8237074a) (w 0x126008804901e6 0x143ba82f50301 0xed44214087846e 0x139c27689b10826)) (q (w 0x211c42589291242 0x18ec0e880051022 0x124043812d01ab 0x52008c0170022) (w 0x285406b837f1842 0x1d9432d84b9100e 0x14a4457876d1556 0x12600880170026))) (q (q (w 0x55408483b50755 0x84407080fb1132 0x230444282991556 0x242c0825d01e6) (w 0x3600681410a52 0x196c3cf850711a5 0x20244308aab076a 0x4400b8049001a)) (q (w 0x34011822a801b 0x4f4205400d8022 0x44294800d002e 0xaa408281228093) (w 0x18e417a81e5066a 0xa244698b130eea 0x1ce432d81af100e 0x1244258843076a)))) (q (q (q (w 0x44002800d046e 0x248a006c0170026 0x4600b85e50cb2 0x32024c2370b31) (w 0x11f44cb40118022 0x27bc3ab82f30c3e 0x210432c864f0a16 0x5c16285e5000a)) (q (w 0x2c8a008c011001a 0x122043c65d0a52 0x8a024c2c50bca 0x1402487fd010e) (w 0x5c0068011010e 0x9423786f0801b 0x1e2008c31b0012 0x14206bc1630242))) (q (q (w 0x240c215400d801a 0x23c15980be8243 0x4ec66f412d83b2 0x4ee1ee823900ee) (w 0x55623589f709b1 0x181c5b285751929 0x10e421f870707de 0x55454784f90826)) (q (w 0x24a41d2892109a2 0x8dc27e877303a2 0x20d44068839002e 0x34419883d08de) (w 0x27bc0fa85e682ab 0x1e420acc2e91416 0x60606d8bd91792 0x61c16882b30651)))))) (q (q (q (q (q (w 0x104a0fac8d50c02 0x26c4365822914f6 0x6b41b580e309a2 0x10b42a989b711fa) (w 0xd745e98bc91242 0xc0436d846f0396 0x60404081f4835b 0x4ec00680130256)) (q (w 0x19c20fac1d9002e 0x260c1ed8a6505f2 0x1e440fa877303a2 0x31440ac8755035a) (w 0xc0401286db1652 0x160431d81550ff6 0x20cc4068839002e 0x3441a84ab107a))) (q (q (w 0x227c168896c82ab 0x6ec0dc828d0142 0x6b60ee801318a2 0xabc4db891f169d) (w 0x6040b141b98396 0x5bc0d6416396ee 0x31440098849030e 0x9541ef859c82df)) (q (w 0xaac017844d04c2 0xa340b782b3011e 0x2040eb801318a2 0x19c4532890882df) (w 0x142c1a385170022 0x1d54040816302de 0x75c41a86db02b2 0x132401281b90f22)))) (q (q (q (w 0x1fec180880d1072 0x5c2c080830b3e 0x5544198831107a 0xbc5ec4155801a) (w 0x5c0248154805f 0x2e341b48cae8093 0x55400b82c50bca 0x12600680490ff6)) (q (w 0x22bc011415588c2 0x3402481550ff6 0x1efc09a837c82b3 0x1e4424d85b91206) (w 0x1dcc04184491062 0x4c32d880702b2 0x1fec02480170b02 0x36028800d02aa))) (q (q (w 0x1261cd8ce5072d 0x33d43628be90ed5 0x11bc60e82770b9e 0x4d61aa82e7180e) (w 0x140409a897f1005 0x217432b83691a9a 0xb9c60385cb1566 0x1bcc02b8c36826b)) (q (w 0x14f409a415594d2 0x1e7c0eb824e826b 0x4d614581351012 0x4d43ff83850329) (w 0x55209ac533001a 0x7bc2e784e709da 0x342c6038c1d0c1e 0xe140aac2e708de))))) (q (q (q (q (w 0x217442288110456 0x2104002884b001a 0x212a09ac005026a 0xda40aa4159800a) (w 0xb7c18d8009197a 0x2d6c1f981be82ab 0x35342808af706aa 0x172c32b83690d8e)) (q (w 0x11bc603860f0bd2 0x1431d853d02aa 0x10b4362415585ce 0x22245618a4b186e) (w 0x24079821103a2 0x55409a416f8636 0x16c2124155801a 0x61466281d70212))) (q (q (w 0x55401b81af1ab2 0xc6c00582e702de 0x3409a82df1556 0x1e04688806a82ab) (w 0x42444581d703b2 0x32f40c2853d06d2 0x554434884b0f3e 0x1409a8aab001a)) (q (w 0x222c0eb877680d7 0x7f4362853d1496 0xda41b5810903f2 0x2d5465e8185154a) (w 0x214442b81b30f2a 0xc6c004830100d6 0x3409a82df1556 0x4d651c8cbc80d7)))) (q (q (q (w 0x1aa0aac0e702f1 0x14a463640b7816e 0x2dc16d806a8303 0x13042ae81ce816f) (w 0x61409a83690212 0x1ac29480b7197a 0x2aac01840b7801a 0x1aa0d6c803032b)) (q (w 0x1ac05b81ad0302 0x35342db82c2816f 0x194c2e583690c12 0x60632d82e71846) (w 0x1ae05b818300d5 0xdc0358c1b1085 0x1ae0068005016e 0x28c05bc3d9031d))) (q (q (w 0x172c32b83691416 0xa2c1738ae3180e 0x1ffc006806b0c76 0x6b62ca8336831f) (w 0x6ee25a86150c01 0xbf447884eb14d1 0x6ec3ca80f917de 0x11743ac81bd013a)) (q (w 0x18246038a11083a 0x172c2f785f11786 0x35340e083690cae 0x6ee173876f147e) (w 0x63c098840b00d5 0x73e0f18b3e831f 0x1f8a0c7c53d031d 0xf2c1f741f580ae))))))))) (q (q (q (q (q (q (q (q (w 0x2302107c45d00c2 0x184484827d048e 0x172c32b82fb06d2 0x12ac035846f180e) (w 0x8a6006818f05ce 0x68406d8af7109d 0x2dc25a8015012e 0x240c46a8353030e)) (q (w 0x1ac00981bb18a2 0x34555879503ae 0x2de095818f0452 0x25a436d80e7008d) (w 0x1dbc57b89bd0176 0x14f405b40478602 0xc4c2508c68816f 0x172c29e897e831f))) (q (q (w 0x341738c07097a 0x4f452e876c8343 0x2dc0d041bb8212 0x8e61218b2e8453) (w 0x2dc11487ff001a 0x5bc02387788453 0x8a405b800d05be 0x1154085895482df)) (q (w 0xb9c1088255939e 0x7e44298d050ede 0x8a40b7877712b2 0x2e2a05bc00d016e) (w 0x21840b7c48b01b6 0x75c12b8231012e 0xe14628828b0f3e 0x3400981310a7a)))) (q (q (q (w 0x25e05b885700d6 0x21840c6808f02dd 0x4ac62888d5030e 0x2aac3cf81d70a7a) (w 0x3400980971012 0x215c436882900d6 0x34445f64097816e 0x215c00680970f02)) (q (w 0x1edc3044097816e 0xda405bc2e71a9a 0x28b425c801b0b96 0x25c035865b100e) (w 0xef43c0406b801a 0x3404b806b115e 0x25a410987a880d7 0x3400281291086))) (q (q (w 0x11c421409780d6 0x1ac42380970456 0x2102023c00d000a 0x1ac023877501aa) (w 0x14c40c04047800a 0x1ac023800d000a 0x11e028806b02b2 0x18b2035c3690971)) (q (w 0x2f0a04bc309092a 0x1c422e83ef0876 0x2ca40d6888a81ab 0x28fc6a681c106d2) (w 0x34023883d0c76 0x9242688c0082b3 0x5be23789210aa6 0xda459481251115))))) (q (q (q (q (w 0x1e44098883d0c76 0x93a092c04706ba 0xb9c092839b0382 0x496023800d107a) (w 0x5640928b290815 0x11c419863b0262 0x20f441987fb0342 0x8e2092c051008e)) (q (w 0x343fd81251366 0x2bdc2df4125808e 0x6fc39480c307e6 0x14041aa8cf512aa) (w 0x32f433f88991212 0x340c2e5865706d2 0x11bc0128c070bd2 0xb9c594880d1072))) (q (q (w 0x11c092800d107a 0x11c41980510c76 0x2da0c0c8af02b3 0x11242e583690706) (w 0x56432d8a2d0972 0x1dcc092800d107a 0x2de02880470302 0x49643b83d3174d)) (q (w 0x49441b826d132d 0x142c29f89210396 0x7bc2e5842312fe 0x20e42378c071a06) (w 0x2dc4188833101a 0x11c41e82e7070a 0x49602387fb001a 0x2f6403d889f17e1)))) (q (q (q (w 0x74c3aa8b7702c6 0x13242378d0302de 0xb9c419880d1072 0x6e4005879103ae) (w 0x20cc41e880d1072 0xc6c05b8831001a 0x1ee02381250602 0x1ec3b9831d0105)) (q (w 0x11c418800d024a 0x118403dc051016e 0x49401187fa824b 0x11e023807b016e) (w 0x75c4d1847f0029 0x1e4c32c83250252 0x4c56f87fd0eea 0x640e5839c80f7))) (q (q (w 0x3cc5f640b786ba 0x2dc0acc07b024b 0x141b480470032 0x46205bc051001a) (w 0xfa41f28551087e 0x5541c684a717d2 0x2f7407881f5092a 0x9340fc86c50d96)) (q (w 0x61410e803d047e 0xdac18d8009198a 0xf61808d0506de 0x3c61b48adf008d) (w 0x245c36d80e712a9 0x341418d800915ee 0x13c462641198602 0xf40fc81c282c7)))))) (q (q (q (q (q (w 0xc6c0048301030a 0x934013836f06d6 0x58a01eccc5043a 0xdbc1b586c113d2) (w 0x58c0fd884282c7 0x8741268027007a 0x140638847198a 0xda402385fd0c76)) (q (w 0x9e07880b7001a 0x9e0138157008d 0x1184013403d80d6 0xf6002803d0ffa) (w 0x179401b8a591085 0xda425c8b9f0b96 0xf400680470cba 0x1ea013c027000a))) (q (q (w 0x55c1cd8d0f0396 0x2ac4400403d808e 0x3402386590502 0x1c0a035c53d00a2) (w 0xa04028407b80c2 0x2c8c2e5836510b6 0x11c32c800d155e 0x2de03580270a7a)) (q (w 0xf2063c65903d1 0x46201ec7fd070a 0x211c421805106aa 0x14013800d072a) (w 0x1401380b7007a 0x1dd4228839a807b 0x9c05b822b0156 0xf4023865d000a)))) (q (q (q (w 0x17941b2803681e3 0x308c00680470b96 0x9c01e80f1016e 0x562013c03d0a62) (w 0x342c400403d8516 0xf402340b79006 0x2dc1c28005001a 0x340638051001a)) (q (w 0x14f409a403d808e 0x2b7c2f98af6816f 0x1402380b710b6 0x1440238659001a) (w 0x210c47d8050816f 0xf405b8845108e 0x1d6a01ec005001a 0x170430e84830502))) (q (q (w 0x196469985a1002a 0x179401382d3001a 0x9c172803d008e 0xa02013c051001a) (w 0x9c02888430cb2 0x9e0028047001a 0xf6013806b0305 0x11c0138087016e)) (q (w 0x9e01e80270046 0x9c023830d0ff5 0x9c31d8b29007b 0x172c1b4836480d7) (w 0x340238aaf156e 0x1ac013863b1652 0x1942035c027106e 0x11c32c850b0d52))))) (q (q (q (q (w 0xf40138837070a 0x1ac01388310ff6 0x11c32c801c807b 0x20c4006803d106e) (w 0x1e7400ec02700d6 0xf601387fb008e 0x541ae8c210f21 0xdfc29b853f0cfe)) (q (w 0x2e3432787bf06d2 0x11c2f280130cb2 0x3401e801d004e 0x5745cb400d80a2) (w 0x760e8830116aa 0x1cda013c06d1aa1 0x7201ec07700fa 0x744690881706aa))) (q (q (w 0x1a402a83e0803b 0x1ae20d855280ab 0x25da043ca4b1315 0x12205bc07103d6) (w 0xb74085867114ca 0x74405b899315ce 0x347a024c301077e 0x78c5e840c7809a)) (q (w 0x42e521828481e3 0x46641f828b0f41 0x85417184890c15 0xc8441b8a0d0f22) (w 0x250c08c85150216 0x42e23785531242 0x154c056c0ad107d 0x13641424135801a)))) (q (q (q (w 0x250c09584c5078a 0x4d449085530a16 0x24dc430413588de 0x55e3cf84ef01f2) (w 0x240c09a8159907a 0x13bc4818764826b 0x1dcc3c0846f0aa6 0x1cc209ac635026a)) (q (w 0x4da0aec103020a 0x16c03c83ef078a 0x12ac395883e82c7 0x5be00684d10862) (w 0x11bc2a98943056a 0x108c14241819242 0x616506818399e2 0x154c4a1816f0302))) (q (q (w 0x5be23786351242 0xf64490850b1a29 0x154a0b7c16f0303 0x1df43c18921056a) (w 0x34237816f0ee6 0x85467a416f8c6a 0x1bdc66883970736 0x1bbc2a985a9031b)) (q (w 0x10c453a8c390802 0x3443a886910da 0x286424880bc8343 0x313c040812d0142) (w 0x75c09581a108b2 0x686009800d0a16 0x29405085e10041 0x78c006853b0ebe))))))) (q (q (q (q (q (q (w 0x15442728459189e 0x3da052c1a10a9e 0x230440b8d2f076e 0x6862a985a9052e) (w 0x21d45e08109058d 0x148440483d9001a 0x5bc41e8781014a 0x2b449340a58c6a)) (q (w 0x6b6006816f90ea 0x42c0c080cd0ee5 0x11bc490855309a2 0x2940ac8635001a) (w 0x482052c135002a 0x290c27389b10862 0x20b441f89271242 0x250c00684ab10ea))) (q (q (w 0x110c1058c94819b 0xa402f85c916ca 0x5441e38b270d66 0x11bc0798a430822) (w 0x42e490851512ba 0x248428584e512bd 0x25740c24121924e 0x12ac0858921124e)) (q (w 0x17c008898a8217 0x52c0a784bd01be 0xf6425f8109027a 0x48400a810b0b02) (w 0x50426689210a16 0x29406689430a86 0x2d9407b8c948217 0x145459384430d5e)))) (q (q (q (w 0x9ca07bc05f0052 0x154422d812187d2 0xa402f80f7026b 0x30e4014c151078e) (w 0x42c41e88291a22 0x250c0a084ab019a 0x42429340cd814a 0xf1a085cc910296)) (q (w 0x1e7c61c897901ee 0x5bc085883d1052 0x250c0668c9102a2 0x12ac0528141099a) (w 0x2d2a052c543001a 0x12ac066c9b11056 0x154c2738871082e 0x20fc490800d08de))) (q (q (w 0x42e31a80a5001a 0x42c49089430509 0x42e31a80a5082e 0x3443a886d0319) (w 0x684290880882df 0x5bc4348297093a 0x1e0425585530b52 0x29d428a8401164a)) (q (w 0x18d459386e90d5e 0x105c006887510da 0xa0c482880882df 0x24405f812d05a6) (w 0x5bc22c8c4f0102 0x21d43c0850b03ae 0x61a0b7c013001a 0xbb4159828d12ae))))) (q (q (q (q (w 0x20404881e3017e 0x153c22c8c4f09ca 0x20f43c0816f0aa2 0x2fe00980a50216) (w 0x3425580cd107d 0x25744a180a5082e 0xa14490892709a2 0x29420b895d1242)) (q (w 0x3444014410b9286 0x42c41e882910ea 0x12ac05f81411286 0xa60528417001a) (w 0x56431a82851241 0x29420b81ad1286 0x13bc57540a58052 0x20f4414879f01da))) (q (q (w 0x19c02f89430216 0x294648814b02a2 0x332014c0290956 0x21c4255855309a2) (w 0x52052cc39001a 0x2f419880a1099e 0x2040f182f301e2 0x11c422d85450ec6)) (q (w 0x21c425580a508b2 0x240c00a40a5801a 0x3c405e80a1017f 0x1d8c04081e305e6) (w 0x2942a8845908e2 0xa4006883f0f06 0x18941a240a58c6a 0xed41cd82d902d6)))) (q (q (q (w 0x33441aa8c11076e 0x63437b840d052e 0x30e453a84010b52 0x1abc37480cd8aa6) (w 0x17f42558b27164a 0x3b628a8c390c6a 0x16c42d68bb9009d 0x19b2076c0ed009f)) (q (w 0x42e49b86f70416 0x56617a813102b5 0x4ac1788cb30145 0x49a0b7cd490e9e) (w 0x5640b7418186e2 0x4cc3a7416f9a92 0x6040b7808100f2 0x34255810b01b6))) (q (q (w 0x11c422c850b02f6 0x2c9c3b580010d5e 0x3b42a285151872 0x82027c04f0c6a) (w 0x1db41418c8d011a 0x1dac0c081d90076 0x116423885450e8a 0x145428584ab019a)) (q (w 0x2c9c37486af164a 0x4c61c86350efa 0x17f42a1804f099a 0x2c52027c0a50052) (w 0x226a046c6ef153a 0x18943148b1d07a2 0x2f9425082910626 0x2341ad86f7073a)))))) (q (q (q (q (q (w 0x1bbc39984010a9e 0x30e453a855108b6 0x13c0b7caf901db 0x18d401485fd001a) (w 0x2f2c5ec404f814a 0x30c0b5418582b2 0x46a0d0c66b031b 0x1a4456681a10006)) (q (w 0x9e4362877f0d56 0xe5c54583550cde 0x246c1b8839b0e02 0x6143fd8301177e) (w 0x353c21180150082 0x2a3c20b841f09b2 0x12ac272875f00f2 0x142c41c863502f6))) (q (q (w 0x4ac0eb850f0a2a 0x2f2020c9030ee6 0xbcc078811b854e 0xfd422c87550102) (w 0x75c48180410aa6 0xbc430040418ee6 0x2040f180bd02da 0x13943aa801305e6)) (q (w 0x15442a7845908e2 0x29402787730082 0x10c405f40418052 0x129c4d88984809f) (w 0x13c4be88f909ce 0x1d8c17981d917a2 0x1dbc00684ab10e2 0x19c02d8c3901e6)))) (q (q (q (w 0x3da036c05f00da 0x1dbc25583c710ba 0x29607981511872 0x2960528af90269) (w 0x544033805f00da 0x1b600680f31872 0x28423e82f31259 0x353c00a805b0496)) (q (w 0x5ec5478903082e 0x46a05ec80d1072 0x1fea05fc1d917a2 0x8406d8a4b0266) (w 0x1f40a8814f132a 0xbcc05f805b00ee 0x11c42328755164e 0x2f4481855308b2))) (q (q (w 0x203441c85150a1e 0xa4020806d107e 0x36c09940bd801a 0x1f43fd81510042) (w 0x2fc45a805b00ee 0x5ec54789030c5e 0x203441c800d107e 0x154422c854f18de)) (q (w 0x2dac22d875505e6 0x10403680bd0aa2 0x3408c40418052 0x1ac42fe80cc80db) (w 0x1ba428785150dde 0x2f661c8635164e 0x352406d808102b1 0x42c3c587650e8e))))) (q (q (q (q (w 0x1ac425581810516 0x1dac000850f0dde 0x18d428a8c39164e 0x12ac05e84710a8a) (w 0x2174014804100da 0x3431a806d02de 0x1b602080290bfa 0x21c40568b2118e1)) (q (w 0x19c02f8c39014a 0x340368c9102a2 0xb0441b406d8082 0xc2c17a816304e2) (w 0x3d405a81150522 0x1b5c1698cd101c6 0xd744078397081a 0x1b84592850b0bfa))) (q (q (w 0x203428a8401164e 0x1e444db8a731072 0x296006883f0aa6 0x334407182950315) (w 0xe5c206854506da 0x1a741ae880f014a 0x20e459285150daa 0x20fc53989b7101a)) (q (w 0x452052c791001a 0x1b5c0ee80db02b2 0x20e4046835d0dee 0x153c3c88a73101a) (w 0x1d54040800d107e 0x2942a8847108b6 0x5c2046c791136e 0x1e4404687731922)))) (q (q (q (w 0xa4255806d101a 0xa7411640298082 0xe3c1c6860f11fa 0x36c0ac880b024e) (w 0x12ac24984d71202 0x15242a388710382 0x1e0c0e987630102 0x2d42544041801a)) (q (w 0x26c428f83af0e2e 0x21c431a84ab0082 0x151c0aa8549001a 0x36c0ac880a8083) (w 0xb8c48a88f1045a 0x10412484390722 0x12ac0e987630102 0x343c188710382))) (q (q (w 0x572020c5490a8e 0x21d2036c0db0e86 0x1b2020c00d0082 0x6c400a406d90e2) (w 0x202c09383691206 0x21c4255806d02b2 0x343c180810256 0x20417980f1009e)) (q (w 0x142c0e081d30ec6 0x343c180410a8e 0x12c159804c8083 0x27409f823500b2) (w 0xbd40ac815d0276 0x13e00980810256 0x2f4405f847d0029 0xfe431c405985e6)))))))) (q (q (q (q (q (w 0x205a036c3530722 0x1534272806d00e6 0x21d4330846f004a 0x13c405890300b2) (w 0x150c0e987630102 0x1e0c43886350382 0xc52020c041001a 0x13e03982371456)) (q (w 0x235a045c08b0e9d 0x1bbc03685a70d02 0x27611a839e811b 0x2040cf84df02b1) (w 0x13c3ae40a585ea 0x1d8403689c7059a 0x18d40e0809d014a 0x22c17a812b0a96))) (q (q (w 0x151c57c85430cc2 0x13e0e984e5001a 0xd5c15e89e3102d 0xdc4021864b0d8e) (w 0xc045df83271236 0xbd419940bd95ae 0x8d4052875c819b 0x25413440a5846e)) (q (w 0x2945d9807902b2 0x192c177828f0bc6 0xda41bd804b12de 0x4ac04582f5019a) (w 0x2be456b80bd009e 0x13942a384e709da 0x18d40e0800d0956 0x64a027c01303a6)))) (q (q (q (w 0x22c04080a10922 0x2560bd874f0146 0x414638803b0041 0x25201dc0db0206) (w 0x4ac0bd80a30a76 0x564074815e812b 0x4ac01d809505ea 0x70400684ab0302)) (q (w 0x2174027847903a6 0xc54512808c8077 0x198403682cd00e6 0x139431a85430f02) (w 0x2b5c27684e70a96 0xf144ee404f8a8e 0x1dc03e83ef0042 0x1db4027805900b6))) (q (q (w 0x342a58547017a 0x374255885d0382 0x13e2a1803b1206 0x9fc0968c211665) (w 0xa0c25f803d04f6 0x11bc2a6850b191a 0x150c00687810cc2 0xeb42e2406d8026)) (q (w 0x8dc1f68483152e 0x2dd41e28c87002a 0x1f401089dd089e 0x1b402c805b00ee) (w 0x11e40c0876d0376 0x133406e8903009e 0x150c255885d0076 0x4c01480410382))))) (q (q (q (w 0xddc15e864a8077 0x12a401686668083 0x1d3416586c70d1a 0x13e0aa83010c6a) (w 0xee01481d10075 0x23c159802f02b1 0x74c3aa804b0102 0x4c406680130382)) (q (w 0x238c280877e805f 0x2044818059107a 0x246c1b887550086 0x20e40e081d3177e) (w 0x151c02089cd0602 0x42036c00d107e 0xd5410688910196 0x246c02183710c62))) (q (q (w 0x632039c301177e 0x173433886ab08d6 0x1dfc364866f0d26 0x942808c5900e6) (w 0x240c02c883d08de 0x1d540218a4f0102 0x74c5df891b06e2 0xc0440688390382)) (q (w 0x20fc3b9806d08f2 0x15cc14b406d801a 0x18b418b86eb0dea 0x33c06186bd0d7e) (w 0x15b42e6801103da 0x4662c83010c62 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,712789),(4,1491011),(5,12416630825),(6,255),(7,139653479661655),(8,11601929370461608082513961569138337825693976682502),(9,163),(10,14631420108),(11,17114644520),(12,1148550411163795509),(13,15101305038),(14,262474421747321313095049224212),(15,77379369842467400153743413),(16,9798992004),(17,15101247543),(18,508960087898234885),(19,2271793298505211346592743012057097),(20,968327249755701280),(21,25388807397082652425232390),(22,37936842579973),(23,532369531041927630711104536609),(24,126458937524252),(25,684629066171596841),(26,544755279439118145865691381904),(27,15436791910),(28,1613989),(29,7932807070168622997544),(30,1080944184649654312),(32,572008833413980207),(35,2089200),(36,32040113185405788316049433),(37,105015642783906),(38,69520577224711166858862737),(39,27808467073957205939494936),(40,52),(41,8892123372181184028817),(42,8486502186286723874976),(43,14647097636781151133702),(44,72845824132859806914510888),(46,999917328065306777),(49,38387305941928594718916633),(50,2576128482901322207637952708886534),(52,15436669071),(53,2150175603745092470993302069706780),(54,4361106807276995176941237290934296),(60,84122438541352),(61,262470492295739758672506667017),(63,84121834528808),(64,84122371432488),(65,10201382999),(66,8117288054691828277265),(67,119988322814696794364256260),(68,16949685397687798530484789236713332740),(69,8117387133886315020304),(70,1569440068993028526576756541354058475683961143503752536084),(73,53330340814865),(75,549493036313665555),(76,119861130412236),(77,572024226576769071),(78,968374535467360296),(81,7600878297616780328976),(83,68010194893611054185111712),(84,55528894341140),(85,1085491219616964694),(86,1144000075715584093),(88,8523143421719732584465),(89,712771),(90,15089796977652427563026),(91,238717171281428505),(92,123705595404372),(93,55531041890309),(94,2576128491365020628220251629486104),(95,72845824349043035194138760),(99,4665503919203842011695871755002001),(105,314468810313032924497208221721),(106,62127708905497),(107,65288783381669163702583336),(108,572013781216280623),(110,123155504037921),(112,279800140876727257751366238233),(114,828762948294164630),(116,8006711173043685761064),(118,2576143350272675380545949746503712),(125,34156065496693109063647237),(126,30238247649287),(127,25388475337673277540712452),(128,14646962521644095184916),(131,876631),(134,633893310235221305262873223221),(139,8302025745498272915613),(140,1144000075715584053),(144,2150145892277381461141448365752324),(145,824242854582845526),(146,436895896656224281),(150,7674624743720103247912),(151,64986551926765506207555719),(155,999917328065290387),(156,2150185501824281222470252531752980),(163,3025504733163744821267),(169,455608181404255965173260918805),(170,50583239565331),(171,8855139778501615984693),(172,64986515033277358788378664),(174,9371653138708589232254),(181,88255274419400942389723140),(184,3173137247392453828628),(185,38387453335714109019439118),(186,14362476560),(187,16107044951),(188,50583239294995),(191,88859848225856477404135430),(192,2576128490760557718425581560176664),(193,21103786617749600877205534668256354336),(195,102266259734690),(196,32040076413534073967386652),(199,1886474567127014104373526654148629),(202,8486515639903349825589),(203,17047404670),(204,10469695516),(205,9445723813188353826841),(206,1035947775090065607),(207,6789108968389319204997),(208,65968862002038673569294988111352217604),(209,4340750126107317040627146213990441),(210,2150150837085366486082543937691666),(211,39034340671495),(212,1148550411231789246),(215,14362574876),(217,15034138720),(225,144296838723706290810476723457673614516228),(227,17614238570642527759756376763237924892),(231,66498484090637877402304657),(246,10847144907794660253702),(248,118209849516198),(249,277332120254960645426268094510),(256,14361993285),(259,508962289807433805),(260,72846303851798961427906600),(261,10773348923201055662084),(262,571990141984759834),(263,62127708905479),(264,46733204037657),(266,69825900978223),(272,123709420912726),(274,144296839413377551044219908672108206817304),(275,10846928735012546469894),(277,14362787894),(279,65289927183388373549121576),(281,132506654728232),(282,100616522227752),(283,127005875298344),(285,633896635260858618457680486550),(287,7181492262),(288,1182079702824601934320332160449882616146067460),(289,12416385065),(298,144293847960715774749873379363430569549828),(300,101716033871912),(303,2292174759029480515115192936529940),(309,8560118009300832780328),(311,123615875086331373792002073),(312,72846303856306410151280680),(314,55617339886213690410459206),(318,25995041347460474903633926),(320,1152977035648737321),(321,67103315912816914985099409),(322,2576145826152753955805151369797664),(323,53882311630898),(325,53332018634781),(326,103915527094429),(331,12027736550504988786756),(333,8892344075504718577824),(336,463926289104052231),(345,97318390079528),(347,30239925592079),(350,61026586763311),(351,132503030833192),(354,132506789404712),(356,7181492294),(357,84023517582450822507331602),(359,55529297059881),(375,1085469776657268776),(377,132503030603816),(378,101717107744808),(382,238715522013962260),(383,30831335079354787510427673),(387,8892375605649576943782),(391,18611402966297560504365240302701027365),(399,20937612838337926415625557235172843538),(400,9372026979805368582192),(403,38386567995581362793119768),(405,8892344075504718569632),(406,31133455808764603409833993),(412,314467298934523597359392768055),(413,2150185501824428796421192739340292),(416,69826370838587),(417,33539064520726),(420,8191322751507100000309),(422,20937612818534210665140840689708507140),(424,91817744195634),(432,14905541230839514701856),(433,80820815757328),(442,6443163703),(444,783720904035377307),(449,123709889871900),(452,123709488152729),(457,118478530806414892184436742),(465,15053115172981817532478),(466,824249994830913561),(467,213861857525859),(468,936832844864520327),(473,4649043430118823223321),(479,238718270792998917),(480,262474421894980842871523950596),(483,25994340362177373765050388),(487,5313234303712978460713),(490,495452589698260999),(491,3911007010341037252633),(493,2292174747241346843107552382730244),(499,572019280653705284),(506,6510313489),(509,1567305453124837404),(510,2150079035656135283372299070357508),(512,15053020595190753755202),(513,1085491219684106385),(514,477417847941996569),(515,279806488954918483400961171522),(516,1085491220020060320),(519,132506252320956),(522,172883715414947215111206113860832301891628),(531,17614360265098335838291605338993270809),(539,2576170584953502769928000296812610),(542,69826572378191),(544,15090008667724762652704),(545,2150185507567564412943017328033796),(546,55531914567716),(554,382835108136296470),(555,9445818456959444689053),(560,17114603703),(561,436900846203306001),(566,436895898266763281),(570,572013784303525958),(572,69825498677327),(580,8523726907),(583,55531042119757),(584,76774980719650129333895310),(588,2251609940123412383380589655678985),(591,123155772538913),(593,3800484189479467655193),(598,15052993570293917220868),(605,12913153249393488019533),(609,3800475183379724541977),(618,85772107948053),(619,52232909922324),(624,628941247698974383220416757902),(625,123710024220758),(628,2150175606465101724096830399414301),(634,1567305453124878364),(637,17046683735),(639,120960977658043),(640,62126568153133),(651,51682885427219),(654,454892702577008665),(656,1040449723704746024),(657,16617074115552468674508550751110873092),(658,29138736037893),(662,454917993894682649),(663,88255274626568174516207620),(672,8855446014477700767776),(682,7933032301281846411409),(684,37936372719621),(687,10847149437785720930344),(689,83568588529688),(691,69521425955105634350530710),(692,4685981958108189401125),(695,572019282331172911),(696,65289927034751441219412030),(700,486447590205202473),(701,980480549862111492157183737897),(702,21103766313054356176964133688428560420),(705,2271892347914856037619194072154128),(711,15033172055),(713,53330475032593),(715,21103786617748694293498761894158532652),(717,127005875183656),(721,4685936918815997894663),(722,59380540940373),(724,123616096532843496311529493),(729,1182071540700742911100902374766373612128714758),(734,1639371844329504812),(738,72845898136035275568423069),(740,62127776178221),(744,7563894739682481840262),(750,572019281996029993),(751,17614339903451804111510816558892253223),(753,314470321470415540720478142508),(756,4169324478868675223593),(764,15503392855),(765,1153045214363582679),(768,8117351107838344331409),(776,1085491220153868433),(777,572019281593294873),(778,8264848494286016135264),(780,508967234589573165),(781,123151745458245),(793,53330475188249),(794,548888),(799,4685972948162437439538),(804,46732801155089),(806,4685968447312394502206),(818,262464748901864310168371920935),(820,3959857172),(821,1787965337157812228),(822,414377898519330836),(824,1823994134176776196),(825,3318039),(826,69826572435503),(827,572019281593229374),(828,262468981064691778736762175492),(830,270246217769164845),(831,279256165937225769),(834,572024229395554372),(836,56631425687559),(839,56629546967087),(841,262470492037476332793191841836),(842,3350807),(843,34155696606868522739826716),(844,3219739),(847,3318043),(848,3350811),(851,3318049),(854,3219749),(855,3252517),(860,3252519),(864,1769972931565568044),(865,262472305979671133941301526556),(866,1783483730447679532),(867,3173222820734921252885),(868,1819512527466643500),(869,1842030525603495980),(870,16948995738812707946740435164724346884),(873,14499618272979467206722),(875,572010483016982557),(878,572019281995890735),(879,21103786607833989939478104948674297862),(881,3318085),(885,3318087),(887,14942340130748496445506),(889,14610298737421724516418),(890,224307217989731),(891,29140078297108),(893,2271892347914856037619194541916176),(895,3318097),(897,32039855016569794759639046),(898,3219805),(901,3318109),(904,1580799754298769412),(905,3318111),(910,454910295165706265),(914,2990429),(920,1143994578694602878),(924,46733808017437),(934,34088551882759),(936,18777414486429685263587256680030158901),(949,982956431121395484359301439494),(951,5704802357),(959,262474118076930293647676858374),(962,62129789444141),(966,7969961814377993674887),(981,572019281996038231),(983,11953940565910712549380),(987,140752253198397),(997,454900949786730537),(1009,2150098844208105591415719610859524),(1016,463926292661289037),(1020,2150098844208105591415721020260358),(1033,1000287592003346619396503273478),(1035,32989040254996),(1036,828762946816933920),(1070,107),(1079,1744450652739608897723787269685252),(1081,1157525167309324342),(1084,572019281996062807),(1085,70126220505421030774784055),(1087,69825297276990),(1090,382838957366747161),(1095,391843406298685460),(1096,572024230469492798),(1109,55531511914532),(1110,70126220825214540153864254),(1111,15101255833),(1112,33854018585804027250196524),(1116,2875675),(1120,30240126828564),(1122,391858250309730311),(1124,262474118076966323544475885574),(1126,6825997952930667626524),(1132,1639370194458222636),(1135,9445746394417134674080),(1137,572019281996005438),(1139,84122774044758),(1141,69822679760934),(1142,454896551270432809),(1143,65288783381671362859958405),(1144,414377898989232148),(1147,1080947483116642342),(1150,32989040255012),(1151,572010484829143110),(1153,14698602653),(1156,34088551882790),(1159,454917442998018089),(1162,55531042111558),(1163,454892702644117542),(1165,69822679785510),(1166,436895898602479645),(1167,53332153065504),(1168,62128917299232),(1170,572010485164728345),(1172,62128917282841),(1175,123709488152759),(1176,572013784035156023),(1177,120411020517526),(1178,43985163067417),(1179,55531511914516),(1181,819705715421003796),(1185,16107004001),(1188,38487470710809),(1190,38387896282777701094899756),(1192,100061262946358),(1197,553977392339886100),(1198,7584096323),(1204,508962286787174438),(1207,69825297104947),(1211,22542136057876),(1213,391858252256043033),(1217,30238717452295),(1223,14499438108649850052614),(1224,72845455256526777952116878),(1228,62870636653085369849487502),(1230,454892702174330905),(1236,7010483410271739207822),(1237,46732801359901),(1239,62128917299292),(1243,53331481591837),(1246,454896551404675113),(1251,55617339886213690410459230),(1254,69825297080375),(1255,26391030841369),(1257,495452589698629654),(1258,2751758353),(1261,88520954478620),(1264,60480052568102),(1269,572019281995808830),(1270,83021651173429),(1271,6510329873),(1272,9445746394417134698656),(1278,572019281995980887),(1280,596756922519027677571207823505),(1284,56631157776406),(1287,56630687973398),(1288,7584202769),(1291,60480052453414),(1292,67102135271651103778979985),(1293,47832917008403),(1295,2150173129678587115110931150110740),(1297,572019282331623472),(1303,7584186385),(1307,1080947483116970008),(1310,26391030702085),(1315,382843355748802580),(1316,2150190453584585897409895756611588),(1319,69825498669118),(1320,123314603042287727034376258),(1325,25994340335139282386731012),(1327,508967236401618977),(1332,32946918338680239438708780),(1334,34088551653395),(1335,69823015346224),(1336,53332421550148),(1337,572010485097168925),(1338,572010485097603104),(1343,2150173131189928875084352686768172),(1348,67627347927078),(1349,69822679752751),(1350,9371959419221404950654),(1355,824253300950188182),(1360,110016271317446433922424869),(1364,15638249513),(1365,46732935602205),(1369,548905),(1370,572010484829118496),(1373,140752589643860),(1376,144296839433610434885571216589253932892164),(1378,59380540940324),(1380,56631426277455),(1383,55531578957860),(1386,21442624430087),(1387,8523595835),(1388,572013781216305193),(1390,56631627014151),(1392,572024229395554336),(1394,1769964133459124242),(1396,117661570228367),(1401,118210252169382),(1403,454893802491289620),(1409,547232368000732618430704918670),(1410,53332622827552),(1411,24741763350557),(1414,1819512527466668073),(1415,69822209974304),(1418,2576128491365168170659189658861612),(1421,7315234848),(1422,110621398517234025747955790),(1423,105011884048467),(1426,122408425186410819356295234),(1429,7305658334849832984711),(1430,110621398472192531379150926),(1432,101167351906343),(1435,122060220317767),(1439,66498484090639526938181777),(1443,56630687965263),(1446,24741763383321),(1448,548917),(1450,56628540227631),(1452,144296838723706290810476723457673614475268),(1457,32988368936977),(1458,1787965337627672585),(1463,8486515702584237539465),(1466,1035946675980648582),(1468,60480052510807),(1470,1144000075715584033),(1471,6789226047682825166935),(1476,56631627522084),(1477,454910295165706260),(1479,8301958157414907936913),(1488,67),(1489,131949919002691),(1490,67102135271651103980306574),(1500,69827176546359),(1501,29140346839060),(1502,262463237855265752722788368388),(1504,69822679785494),(1505,62129789599785),(1508,29140413816852),(1510,29139474292756),(1515,572019281593335895),(1516,707149264137011284),(1521,571987392802971689),(1524,123314344747336099095494722),(1526,53329065615380),(1527,454892702174257172),(1539,62129789739056),(1541,121502746542108),(1543,15089733919008555704326),(1544,1819512527668027438),(1546,83569729527832),(1548,9445818460806795092077),(1550,56628070391815),(1557,56630687506451),(1561,60480052543575),(1562,60480052568151),(1563,29140078370836),(1564,53332018831392),(1565,1008889885857849365),(1567,69823015288879),(1568,26391030841351),(1570,62129185644621),(1571,122105418752059091603234853),(1573,1992356458997280194564),(1577,279807395833728110513388732462),(1580,62127776063527),(1582,7674638256168252833927),(1584,17593863929873),(1585,463918594938707993),(1592,3911124121526621863942),(1595,262463237744553761983627837444),(1598,1677885457),(1599,262460819745340580137078677510),(1600,572017632325853246),(1602,572019281996030039),(1603,995408777883877400),(1607,454892702778335252),(1609,8892253977669620867212),(1610,29139474259987),(1611,85771571437601),(1619,391847256133115929),(1627,454892702644117512),(1632,382835107062530056),(1634,463901001410486280),(1635,14905541226988136923168),(1638,382843355748802585),(1639,62129789599789),(1640,1819524075560099884),(1646,62127776047141),(1647,7305658333200229924999),(1653,43985028718597),(1657,56631426146372),(1658,1842030525804879918),(1659,572013783833829438),(1662,454910295165779973),(1665,62129655382057),(1666,382836208453361669),(1669,463926292661051433),(1671,53330475089945),(1673,85772108210197),(1679,122060220711095),(1680,247727118711201797),(1681,26391030824985),(1683,1753188),(1684,10201260056),(1687,55531042127892),(1690,69822142816288),(1692,702616523961442357),(1694,69825901322327),(1700,88520953921552),(1701,69827176570927),(1702,62126568210473),(1703,53331481591816),(1707,15089828501747556081668),(1712,61028264697864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2510315 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc017806d0ff5 0xa40e8803b0052 0xee0068b7c805f 0x148432385e30f31) (w 0xa641aa8623075e 0x1294254866d071a 0x1dbc2a3850f11e2 0x2040ac80db0396)) (q (w 0x150c24f81c1192e 0x19dc2e98a5e80db 0x150c330879f011a 0x192a039cad70396) (w 0x39203bc64512b6 0x9c203ec013051e 0x178c039879905e6 0x13942a584e709da))) (q (q (w 0x325c04081cb0ede 0x1dc56b8543093e 0x12941c6887e80e7 0x1b403e807311e2) (w 0x4ac040815901b6 0x127c64b88cd0f16 0x7042a1800d0396 0xa4017803b10ba)) (q (w 0x2f42a3804e8077 0x72c08c879b06e2 0xa400684ab03a2 0x1e4201dc03b005e) (w 0xa4017803b0396 0x21ac68588628053 0xee3308280805f 0x342a185dd10b6)))) (q (q (q (w 0x21a4685886080db 0x34014802f00da 0x3401d8862805f 0x2fa2036c0290a86) (w 0x22ac2d486210d0a 0x25440ff8b8b121e 0x4c11d40739002 0x190c2808a6880fb)) (q (w 0x13943a8854d0a1e 0x2f0c2db85d300fa 0x12ac33082811a06 0x11bc2c08543001a) (w 0x4c422a8778811b 0x198404682810212 0x11bc0398543001a 0xbc559885d00da))) (q (q (w 0xa7c2be40738052 0x2b3c2bf8a710f96 0x21840ff83b51156 0x1b40148ab300e6) (w 0x1ce2d48c3680db 0x124c3a883590829 0x247423c88f10c46 0x11bc27780f905fa)) (q (w 0x23401d8796811b 0x2acc2a1800d0232 0x1604255885d0052 0x1b40ab806d005e) (w 0x10e415d8692805f 0xd541ad83ef09ae 0x27bc61c80af0622 0x164c4ea806f08e2))))) (q (q (q (q (w 0xee0e982e50126 0x14ec0c88c930029 0xe0404f8283036a 0x76409e828d06ce) (w 0x2e92036c0131206 0x11f405089910a76 0x23600981d9027a 0x120c0e783a902b9)) (q (w 0x1b400a85090122 0x4943c1808d1206 0x202c42e803b0ec6 0xbc0148ab3001a) (w 0x6dc2488b02812b 0x28c29d847d0142 0x35243a7808b0256 0x5ec42e800d0076))) (q (q (w 0x22e01780291566 0xa404581250ed9 0x151c2208be88117 0x1cc5f440a18a2a) (w 0x13b427385d70bc6 0x18940c78a8880e7 0x192c3228077071a 0x3b456b854b00e6)) (q (w 0xe4460e40738142 0x1c0a051c8f118e2 0x16c1f883ef07a2 0x154c05180db02b6) (w 0x110420040a382aa 0x29628784650a92 0x1ee1f5807b07dd 0x28c03d83c500b9)))) (q (q (q (w 0x554285850f014a 0x30743b5405d88f2 0x28e37786f3161a 0x59460e876b0d35) (w 0x18bc52784dd071e 0x153423280a30926 0x11e402e80ed15ae 0xec6a4807302aa)) (q (w 0x73c1d485d080bb 0x22aa048c0910906 0x47406840a383fe 0xae43128c410e06) (w 0x2c7459682970d26 0x1b9c0b48c3700ee 0x1a542d48733161a 0x2fa437786d30d42))) (q (q (w 0x152c56b84ed09ce 0x2be42e80a101da 0x19ac08e8169028d 0x127403086730d3e) (w 0xfbc36486c5076e 0x1dc21d85db07d6 0x15ea05ec85d186e 0x18941b9838d00ae)) (q (w 0xfac34283a30796 0x2bc05e84a10b52 0x2840768ad70a96 0x2be42e84e709da) (w 0x143c0528b3700f5 0x2c5203dc1310a16 0x18410b825303f2 0x1bcc586876b1882)))))) (q (q (q (q (q (w 0x94a05ecad70dde 0x25341c783e903f2 0x2f43178a4f14e2 0x1ec076854d08ca) (w 0x174057815508f2 0x12ac42e80291566 0x2540bd802f0bfa 0x17604581310282)) (q (w 0x2ba03dc5fd00e5 0x217403d808b824a 0x1de203dc17b0bfa 0x17403d80a3024a) (w 0x12ac0148ab3012a 0x24400a405d805e 0x4c481808d00da 0x1ec284801480f7))) (q (q (w 0x22a03dc903011a 0x2b4277885d00e6 0x12ac0148ab3001a 0xbe02e802f0bfa) (w 0xbc02e80a31a71 0x7e41fe402f8052 0x205c47e836b01ce 0x16dc31c83531a9a)) (q (w 0x11bc173860f0bd2 0x19842728d0510ea 0x152c1f7405d8a86 0x91467a839b0746) (w 0x284193867f048e 0x1745f183711236 0x2acc00684ab1286 0x1cc202ec12509da)))) (q (q (q (w 0x4bc1b4809f1352 0x12ac06d86c70c02 0x22e009812b033e 0x1d8c0458b8b10c5) (w 0x21c43c1803b1a92 0x13940bd8ab3001a 0xbc18d800b024a 0x152c6b0403b8052)) (q (w 0x192c12380ed03e6 0x246c050832700e6 0xec5f1885d06e2 0x12ac092805d0bfa) (w 0x139c01780291566 0xe2c1fe403b89da 0xdac1b78817186e 0x14242aa801480bb))) (q (q (w 0x4ac481805d0116 0x1d8c6a4804f06d2 0x3425588710f06 0x4940aa817b1a0a) (w 0x17618d800b07ea 0x17442e84790301 0xa401d84ab024a 0x1d345de403b805e)) (q (w 0x1765f183710cfe 0x2acc05083390f2d 0x2b4277879b09ce 0xec014802f001a) (w 0x22e55587a080e7 0x22c048c85d00b9 0x2acc006807302aa 0xec014802f1a0a))))) (q (q (q (q (w 0xee2db807c805f 0x11bc2ee8d03106e 0x20fc2a1883d0cc2 0x323c41a407389ca) (w 0x1aa03ec02f0052 0x1bc2388ae11a9e 0x5ec03d875503a6 0x1ae41c800d107e)) (q (w 0x4f41b483330486 0x1be014802f1566 0x151c4bb806b0ee5 0x1f4312806f12de) (w 0xbc41f813d00e6 0x1be00680291566 0x1ec32089ef0ea9 0x1ae006883f00d6))) (q (q (w 0x1b94022833b0f5d 0x11040a780650426 0x74407780df065e 0x1ac3b9824300e2) (w 0x20fc09e836906da 0xa441c8ab3001a 0x2cfc00a4045805e 0x1d540ec808d00da)) (q (w 0xa448180450b26 0x1cc03780db005e 0x340178029027a 0xb5c603404589ca) (w 0x1143fd406b8baa 0x76402c4045805e 0x19656a806480b3 0x15c2036c28709ed)))) (q (q (q (w 0xa0a037c37113da 0x4c0ec8535018e 0x11ec240801480e7 0x115c195801480fb) (w 0x22e32f852b03b6 0x4b402681370079 0x13600982830566 0x146a04ac3b719d5)) (q (w 0x31640b9409f8792 0xd2050c377056e 0xf6a01ac01306f2 0x2b61b88bc1021e) (w 0x2be04689330029 0x61a034c0691a3d 0x4c14640bd8026 0x12e009804a8187))) (q (q (w 0x2862063c013152d 0x4c30040cb8026 0x3460098a00819b 0xbba072c0130505) (w 0x14ac07240138026 0x1a603481bc81cf 0x21ba076c35d0dad 0x38e18080e301ea)) (q (w 0x5840af810300f1 0x3c61b886c680f3 0x942034c13d00d1 0x24da07ac219042a) (w 0x67207bc8331876 0x40e1c489f111be 0x40a085c195106d 0xbdc065410383be))))))) (q (q (q (q (q (q (w 0x218a039c53500e6 0x6a2065c83f0e3a 0x43e32e838508ae 0x2ba2063c237018d) (w 0x337a08ac4e108a6 0x2c7c2584119847a 0x43a08ac3c5022a 0xb5c2b7410f8a62)) (q (w 0x27f42cb411b94d2 0x1e208ec2e70b9a 0x12b206bc1d701ae 0xae42c541259aae) (w 0x1b143bf8086824f 0x282043c31b0012 0x21a050c301057a 0xdc41b588711306))) (q (q (w 0x23f41cb82910562 0xfba097cd21073a 0xa5a099c05f034e 0xa1428a86eb083e) (w 0x24a4309892106c2 0x4d60e8895d08de 0x4de0bb80291095 0x213209ac943026a)) (q (w 0x4d443585f90052 0xf4402f83ee826b 0x24a40c189208277 0x2e8c09b81d10b9a) (w 0xa40cb41379286 0x20ca09ac135026e 0x13940cd413781e6 0x1984419884f01ee)))) (q (q (q (w 0x1dd209ac135027f 0x1ddc2fc81478052 0x51a0a7c1350ef6 0x1ddc3c1814f190a) (w 0x1e4209ac1350f02 0xbc41f4147805e 0x55e017883c829f 0x2dc17381771096)) (q (w 0x25da0aec13503a2 0x32dc4274137826e 0x4fe0ae813e82bf 0x1dca0aec0eb02e1) (w 0x30543ba8161805e 0x1e0c2ee813f0eee 0x4fc3c081350eee 0xc08f8524826b))) (q (q (w 0x4d60238134827f 0x58e2e48cdd0631 0x48622e84670241 0xd541ad80e1107d) (w 0x348409780ad07b6 0x2143aa40ad9306 0x1e441c181db0172 0xe9c385806c810b)) (q (w 0x107c10586ab0d62 0x12540aa84a71a5e 0x4cc52d8305192a 0x482036c0f3012a) (w 0x1bdc036805f00ce 0xf5c079814b02a2 0xf5c0568085012b 0x1d52070c1350a86))))) (q (q (q (q (w 0x110a05cc7910172 0x14b41038c5908ba 0xd6c04380891212 0x221407d80fd071a) (w 0x84407981c50602 0xe4434b887e810f 0x333425384a9071a 0x2544044c0f3038a)) (q (w 0x48604385431016 0x1d6c072807d0259 0x1e5c072c52b1206 0xf14497412d876a) (w 0x330402d812d07d6 0x7142a1816300da 0x48404380f3039a 0x1d6c1b1803c80db))) (q (q (w 0x7140e6879701ca 0xf41da825e807b 0x2e4079812100da 0x4d407081cd038a) (w 0x18bc203403d96a2 0x1066a580a10082 0x222036c0ad0129 0x2044418806d0402)) (q (w 0x4d42a1803d109a 0x1a5c33a80ca807b 0x10c12a8c711192 0x2e407984550422) (w 0x354559885d0a86 0x348c0fe81f9139e 0xb9c05b81cd038a 0xf609a885d007a)))) (q (q (q (w 0x682036c11b0d25 0x2d94113830513c2 0x1b1435786b90202 0xf1c02f80670682) (w 0x21e2e681510296 0x1174233843711c5 0x22636e83731a96 0x21a042c3d70109)) (q (w 0x21407983c70f0a 0x2162e685430112 0x54402f80670fc5 0x2eec2b48318810f) (w 0x2e8c0428134812b 0x18bc04f4085807a 0x17341b88bb913d6 0x161c3328588813f))) (q (q (w 0xc541c68890815b 0x27c05686290c42 0x122403b86c90e26 0x2de2a180890b9a) (w 0x3cc07581cd0171 0x3ac05c40b7816e 0x1e14239809501e6 0x4d42e680b7199e)) (q (w 0x216042803d1746 0x90204ac7850129 0x2a34026880b0602 0xf5c1aa87a11206) (w 0xf1c3b1806703c2 0x160463081510296 0x2de426852b105a 0x2dc06ac0f3107d)))))) (q (q (q (q (q (w 0x148c1c68a6c816f 0x3ec251881701fa 0x2a3402680b91016 0x20b42c0852b1206) (w 0x7143d081c101aa 0x213405b81cd0ec6 0x21601e8135010a 0x2de1e8821f0b19)) (q (w 0x2a8204ac5cd0129 0xb9c5e18a2308ce 0x19cc394811f192a 0x1fe41a086c90d96) (w 0x34c038814d012a 0x2acc04485cd016e 0x311c69140e18a86 0x37c33882e70912))) (q (q (w 0x150c04480e101de 0x2de2e680b71566 0x33144e78b311015 0x534121810905ce) (w 0xf409a80b701aa 0x11c42e808500e2 0x8a042c083007b 0x47463f40b78956)) (q (w 0x188418a8d4b0682 0x25450b83d50c52 0x173443c843d0f56 0x2cc04280b709f6) (w 0x38601e8135020e 0x274c60781450959 0xf342e6887907aa 0x1405984fb010a)))) (q (q (q (w 0x11c07080ef007a 0x11e0a28124807b 0x16f2042c6231a5d 0x15dc21184f70e4a) (w 0xed429684930952 0x2184054883d1a5e 0x21b409a84050a86 0x20f2070c03d1052)) (q (w 0xf601e80e101e6 0x14ac026890300f9 0x136c572404d83ce 0x205c1cb817d018a) (w 0xd541068ad70d6e 0x1d34020877f03da 0xc0447583710a02 0x12a41f386c28083))) (q (q (w 0xed462284930e72 0x18d42a187791a5e 0x343c187810efa 0x1f601e81350ee6) (w 0x141c066827b01cd 0x28dc0588744818b 0x1de41da8781018a 0x1dcc03e84d501b6)) (q (w 0x150c020876d046e 0x1dec3be8635026a 0x1dd400687830f02 0x2c601e8c15007a) (w 0x1b244718713013d 0xc045aa83710c32 0x4d4244877d0a86 0x1e0400687830b9a))))) (q (q (q (q (w 0x2b204fc0b1007a 0x173431286291a96 0x2f240268764815b 0x16043be8095015a) (w 0x343c185cd0912 0x344a056c76d0f02 0x1db43b980ad009a 0x28443a28581013e)) (q (w 0x343c185cd026a 0xf43c080b10eea 0x13401e8d28809b 0x75446c8a2e809b) (w 0x15c02e8af702aa 0x1a9c39487731a0a 0xd746088cf50d8a 0x14043a6839b06aa))) (q (q (w 0x150c5f1837114de 0x343c1877d0c6a 0x1e04026813505ce 0x2cc447b409f807a) (w 0x1f406d84d5018a 0x4d40268243027a 0x1dd401e809f0eda 0xf601e8d29007a)) (q (w 0x9aa026c0630eb1 0x31f402682f306a2 0xb1418088c103ee 0x21440148844809b) (w 0x1f6014883080c7 0xa43ab409f9066 0xcf402640ad8eb2 0xf4031809f01e6)))) (q (q (q (w 0x1ffc01487fc809b 0x574018404d809a 0x5427f80128063 0x84c183826b0036) (w 0xb14180840f11d6 0x23040fb881706a6 0xe0c481808a8027 0x4c07980eb09aa)) (q (w 0xf4011810b067a 0x139449d4013809a 0x21cc3fd80f3003e 0x17f402685430026) (w 0xbc4264013807a 0x7e006883f10b2 0x1e82026c00d1015 0x1014058c7630806))) (q (q (w 0x8c00680d518fa 0x4c00f804d0047 0x31a009c03d0012 0x32540fb8209057e) (w 0x17c033810914b6 0xc6c0a8814b00b6 0x120c01c85c4818b 0x31c05780530a12)) (q (w 0x2b43ca82f3027a 0xa40798c7d02e2 0x13345a88063013e 0x31201cc013007a) (w 0xdc04f80f303a2 0xf401c88411022 0x207401840398026 0x138c308875a8063)))))))) (q (q (q (q (q (q (q (w 0x197c05c819b0f2e 0x22a031cc7d00a7 0x3cc26a865f1576 0xc1c00d83a500c6) (w 0xc401e82c5046e 0x20c2031c0130072 0x210c3c985070336 0x8dc03183a50cbe)) (q (w 0x4c01e80390062 0x20da009c08310ba 0x7440324031805e 0xe64ce81ff192a) (w 0x15e2024cab30091 0x2002031c5ab0b5e 0x18c55980490072 0xd0c1498c768073))) (q (q (w 0x86c64a80ef0286 0x2bdc28e89bd196e 0x213c3ff899d03fe 0x1c45598039026e) (w 0x20d201cc01300c6 0x18e18d802f05fe 0x2674109824303e1 0x4c01c8063109e)) (q (w 0xbfc42380488073 0x4c01c81b31086 0x20d432480528073 0x2e2024c5431816) (w 0x12438e81ff13aa 0xe442e8ab3080a 0x32a01cc013007a 0x20c0098039001a)))) (q (q (q (w 0xe600688588027 0x161423b84bb00ed 0xb41f883ed0792 0x1bfc389810116ca) (w 0x304400e86c516b2 0x24536829906aa 0xdc446088171236 0x217418d830101b2)) (q (w 0x18fc687400998fa 0x5ac175856b13c2 0x1b0463f86af0d9e 0xdcc687401d8d8a) (w 0x33c00e402d842a 0x21c52d8355060a 0x52c0048c7d10ba 0x544033805f0dee))) (q (q (w 0x765d0802d03a2 0x456e852f0d11 0x1abc5b2814d023e 0xb605c80f68003) (w 0x5ac0bf83c109ea 0x40018007060a 0x19cc38586af0d72 0x101463e86c90d8a)) (q (w 0xb40b540018026 0x1c1434a84f5027e 0x88c38787170d5a 0x2a24564851b143e) (w 0x189431086230c5e 0x17641b9864b0c8e 0x17f400e800918fa 0x4c42e8405007a))))) (q (q (q (q (w 0x74004885d0002 0x4c334803d0bfa 0xccc12c80588003 0x1e5409e8af31206) (w 0x14a001c7590ffe 0xc05c84a509ca 0xc543158c7d007a 0x2eec1ca83691a4e)) (q (w 0x1014000835b0152 0x4c00e800910ba 0x65a8803d0bfa 0x2d941e882a10f5d) (w 0xe36286e30ce2 0x1eba003c0f300f9 0x26371867107a2 0xdb466880271582))) (q (q (w 0x761cb839d06e6 0x18c41a584db02cd 0x1a64360830315ae 0x9e1ca82eb0d9e) (w 0x1ebc1d8847508ed 0x19c41e8813b07da 0x9a016c6e30dfe 0xb46688395042a)) (q (w 0x3cc00e81cd0292 0x9e06f80eb01de 0x2c3a001c0030d91 0x146a001c003042a) (w 0x2a2456482230e22 0x192c32386210c5e 0xe340168c110bb2 0xd5400181cd0292)))) (q (q (q (w 0x3bc079885d004e 0xa003c00701be 0x2e404f400386aa 0x3cc003835b16c6) (w 0x17f4009800101d6 0x4079880d007a 0x1e2a1801e8003 0x9e1808b550385)) (q (w 0x213200cc01910b1 0x8c02684610162 0x101463e80070032 0x21c2003c001007a) (w 0x43c3c94023801a 0x1a016c84d1082 0x20b2003c0010046 0x3406a4049801a))) (q (q (w 0x4024800700a7 0x28242eb85b28003 0x30ac28985a316f2 0x1e69e83cd0592) (w 0x744492891f038d 0x2e42c740498a26 0x34f40028c7d0092 0x1261e682c9080a)) (q (w 0x283a001c0030039 0xc4c562862b008e 0xd6c58d839d0522 0x140778c2b0006) (w 0x160a001c3cd0592 0x28241f683ef0a32 0xc0e681430292 0x17f469e8049000e)))))) (q (q (q (q (q (w 0x5aa001c3cd0592 0x19c4314856b0d62 0x5440888067065a 0x744615888f0296) (w 0x664087822a800f 0x163c20283b309f6 0xf3416484ab000e 0x2b2418f40078006)) (q (w 0x28244e9868f092e 0x44c65384c312f6 0xc7a00ecc2b079a 0x189c24b843f024e) (w 0xf345048a0f13a6 0x263c1c940499856 0x740248111008e 0x17f4001800701de))) (q (q (w 0x40598005079a 0x34a000c013007a 0x348a001c21d047e 0x146a003c1f91776) (w 0x161403b86470c5e 0xe341c88713139e 0xf441e487f91822 0x2acc42e800712ee)) (q (w 0x765f6807101ea 0x1fe418a86290d11 0x11dc1fd815480bf 0x30742ac866b0f5e) (w 0x1b1437186ff0e16 0x31f43348c110722 0x24d44a48419080a 0x2fb409c8977003a)))) (q (q (q (w 0xc42e80f500be 0x2acc038814d000e 0xc041df80268007 0x6ac0198b8e803b) (w 0x2fc00a806918ba 0x14ac17b808f1332 0x1214073808d00e6 0x343d0876310b2)) (q (w 0x74400e804d005a 0x8c2028c7d0cd2 0x70408480070006 0xf42fe8977029a) (w 0x1c455980130b02 0x267400440038002 0x1c45598a490d92 0x1e06f80ef01e6))) (q (q (w 0x136c28d88b902cd 0x1224319834b0bae 0xc0c56b836d0c62 0x7e45a6400986aa) (w 0x3d442e8009000e 0x14c06f80eb00e2 0xe00080130006 0x100437d81cd04dd)) (q (w 0x109c2fe8d3d0a26 0x2d1c5598c630832 0x1e1e682c9126a 0x101463e80b90031) (w 0x109c00289770a92 0x24d45a38c630832 0x2acc00383cd0592 0x3bc1a680468013))))) (q (q (q (q (w 0x106400380490012 0x318c0028935168e 0x45598003079a 0x601e85fd0026) (w 0x29cc5928b050ddd 0x103c01a4003936e 0xbcc1cd81c101ba 0xab45458c87057e)) (q (w 0x1d943bf830704d6 0xd4c1aa821303ee 0x230419e8bc90e9a 0xc041b888171236) (w 0x1dec162877d0636 0x40068783007a 0xe0e58002800f 0x15da004c00102c1))) (q (q (w 0xed43138a470f6e 0x6c3b987791a5e 0x8dc18380010cbe 0x1dda009c03d058a) (w 0x400980098012 0x43bd80070eda 0x1de2003c0010eea 0x1e00380010152)) (q (w 0x8dc18381170029 0x170c05e80f10eda 0x8cc061840f0c72 0x135461d865f0a0e) (w 0xf416287730052 0x343c180070ef6 0x29ba003c0010eea 0x1a009c35b0cfa)))) (q (q (q (w 0x331a003c001182a 0xe0e5835d0006 0x5600085630e71 0x1dac362851b15ad) (w 0xfac05a83d10e2e 0x108c52382ad0192 0x30c1fb87f1091e 0x33cc31c830f06a6)) (q (w 0x16941da84450b6e 0x1d9428387790ad6 0xa43bb865f002a 0x18d401e85fd0ee6) (w 0x1dd400687830efa 0x2e2200ac0070002 0x43b98779040a 0x46948007002a))) (q (q (w 0x1de41408772800f 0x1c000803d0cbe 0x34a400087750012 0x1b3448440018002) (w 0x314c528860e800f 0xdc42ef891a8013 0x1a4c5928462802b 0x142c45640199822)) (q (w 0xdc448d83490426 0x760258af28037 0x65a011c107108d 0x343d04027801a) (w 0xce05581b2805b 0x201ac5fb0205 0xcc425403d8b36 0x22bc00040478002))))))) (q (q (q (q (q (q (w 0x18d40718bc88093 0x1d3418080010282 0x124023404b86e2 0x129c33c875880a7) (w 0x214c363890300b2 0x2ec02d848f0e9a 0x27c1da83ed07d6 0x12c00d8795078a)) (q (w 0x1ffc01c82c506e2 0x213c00088510a42 0x6e023805310ae 0x1e4091807f11dd) (w 0x882029c00105ea 0xf642281b3007a 0x148400040498092 0x16402087fe80b3))) (q (q (w 0x6c00081410c6a 0xe44288853007a 0x34007401b8092 0x6c25580370036) (w 0xc4c0158314807b 0x210a015c0010282 0x19a400a809b010a 0x21ec3a6809f04fa)) (q (w 0x8c0cb83710026 0xf42a1800d058a 0x19d400340158b02 0x5dc2898a1b004a) (w 0xf400081410c6a 0x284349400786e2 0x11bc33b801109da 0x1c04f884b009e)))) (q (q (q (w 0x2f04475874d149e 0x8c0cb83710026 0x40a08635002a 0xf42a18301001a) (w 0x160401e80290b02 0x35c08288e6800f 0x8aa008c00100f2 0xa400380010b36)) (q (w 0xdd2003c581007a 0x13ec01b822b1262 0x13ea00ac007002e 0x2dfa012c007002e) (w 0x94000801505ea 0x334201ec007006e 0x7241ce839705c2 0x142c14d838306ba))) (q (q (w 0x117c37786bd0abe 0xfbc0ba845908d2 0x50431a805b0102 0x77c69e80230636) (w 0x9d40bb803d0366 0xdc00283cd0252 0x400a82f5000e 0x102404c4041804a)) (q (w 0x12632f850708ae 0x10c625820318fd 0x30cc2c58a0f0bb2 0x2f24314862b060a) (w 0xf340008141179a 0xda467b40438cd2 0x12411a850b065e 0x36c02181af17b2))))) (q (q (q (q (w 0x197c55d804102b6 0x4a40ef827502ee 0x5417a831b079a 0x1c01b80250002) (w 0xf40d980050046 0x2c941d1864c802b 0x204c2768cf50bc6 0x89402788170cd2)) (q (w 0x50431a8a4f0d8e 0x4c42388310002 0x1d34422830101b2 0x5c00a884d06e2) (w 0x15c50f4023800e 0x188c3178ac90d8a 0x224447184890c42 0x8c019884b0b9a))) (q (q (w 0x211c00081410c6a 0x211418080d90026 0x5c42683710e9a 0x544188aab000e) (w 0x75c26480108047 0x20c42a1828b035e 0x8c11582f5002a 0x25453f40118002)) (q (w 0x271c0a9843909ae 0x18d4044812904ea 0x122442388310282 0x4019884b0b9a) (w 0xbd450881750102 0x212c2e680230456 0x211400080110066 0x1c00b8015109a)))) (q (q (q (w 0x43200ac0290023 0xac41e865f0bf6 0x20cc26381e500de 0x5e18080010f22) (w 0x18bc02783fb143d 0x19c43858495012e 0x8942b58cfd1026 0x3643a680170d8e)) (q (w 0xc041b8804b1782 0x6c00081410c6a 0x44255885d002a 0x15c44398034802f) (w 0x77c295856706d2 0x5c3ff84c70256 0x5400d80070002 0x89200bc0110956))) (q (q (w 0x116402a8369122a 0x14ac1e280a70ac2 0x2d5428381e50712 0x2aac18084c7005a) (w 0x20fc438804d0072 0x340008141002e 0x12ac00a801b000e 0x1c5b740178022)) (q (w 0x4400080170262 0x56404e86148037 0x5c0eb8053098e 0x8e00080110956) (w 0x8c00b80e90001 0x400b81d700a6 0x8e00884ab002a 0xbd411781c11031)))))) (q (q (q (q (q (w 0x4400080170262 0x943c68b74804b 0x4c4003879506ba 0x540088001002e) (w 0xd7401240078046 0x1c00d822f13b6 0x540088001002e 0x3e430d8a46800f)) (q (w 0x1e54419801786ba 0x540118007098e 0x1fea003c0110002 0x3b43fd4011879e) (w 0x2b643fd40158f22 0x6e0038031005e 0xe0e58b070005 0x129c1fd82870311))) (q (q (w 0x2bdc24a81790dea 0x1c3468280570122 0xd5467a86c51066 0xdc4025821b0cfe) (w 0x4c48d8be315b2 0x1ffc01c88530602 0x12ac00081410c6a 0xf745954023800e)) (q (w 0x19cc16580c10042 0x67c109867f1822 0x246c5f183710256 0x20e400880150602) (w 0xbc0a7801b0ff6 0x40a0800b0046 0x2e00684ab000e 0xa008c35b0031)))) (q (q (q (w 0x1c00081410c6a 0x1c5c5884e8007 0x1c16a8c3e802b 0x5600a88328033) (w 0x18d42a980a50a9d 0x1c23c80010282 0x20d436580088037 0x293c03d815700d6)) (q (w 0x50431a8391071a 0x6c1fa875508f2 0x7c0018147008a 0x12ac005831b10ba) (w 0x40178c370cd2 0x7fc41a4009800e 0xbc00380090632 0x1ac2ee88c88013))) (q (q (w 0x94c03d806102ae 0xd541c88311049a 0x2174003800106b6 0x190c60340218636) (w 0x55c4d782e71a9a 0x6c004802100f6 0x51c02283f50eaa 0xc6c42e802f0006)) (q (w 0x12ac000801f0016 0x1ec3ac4003800e 0x15041ce82e50013 0x1984140884e8037) (w 0xc444ea875900f6 0x20cc003800b001a 0x2010c0010006 0x57a00dc0070036))))) (q (q (q (q (w 0x1a9403081d505ca 0x18d436286c100ae 0x20cc42e80070282 0x215a011c00102f6) (w 0xe546a682e50012 0x64000802306da 0x12ac00f801b000e 0x934109801c8013)) (q (w 0x2414781f905ba 0x1c00580150042 0x20cc00b87950006 0xe00088af0006) (w 0xc141dc88c501fd 0x23b43e583190c56 0x1c000814103fe 0x349c0ff83268013))) (q (q (w 0x1c00081411062 0xc00681970456 0x22c421d88fe8017 0xdc44e6864b10fe) (w 0x2c289801315b2 0x34003819717c6 0x5600181b30456 0x3c00bc003008d)) (q (w 0x8ac0038ad9006e 0x3400a81970a86 0x13b403640158006 0x293c33b804f06aa) (w 0x4c1b881a30cfe 0x8ac00381410c6a 0x211c00081b3002a 0xc006884d1062)))) (q (q (q (w 0x17451e88c08027 0x273428b81a505ce 0x20fc41c8be30a26 0x18d40d98013000a) (w 0x3400380010282 0x4e00a80030456 0x8ac00980b70015 0xc418400b8006)) (q (w 0xd5423680108027 0x74c0498a751a6a 0x6cc00381410c6a 0xda008c0030002) (w 0x342c27280db01a2 0x5d469380a31716 0x9c423800b0022 0xc00981af000e))) (q (q (w 0x19841408d268023 0x440098007001a 0x4c0d9828b0006 0x19d436240118006) (w 0x1f2c34b805706b6 0xfc1da80a31716 0x7fc4b482cf04a6 0x40a086351a4e)) (q (w 0xc1738027108e 0x150c00b80070026 0x13ac03640158022 0x1ce4478820f083e) (w 0xc0c5f78c370dbe 0x544d580f906ba 0x9c0088543002e 0x40a086350026))))))))) (q (q (q (q (w 0x460018847000e 0x2c1c55a84e90a9d 0x18d41ae81cb0032 0x144c56b88390282) (w 0x1c00080030366 0x44002800d107e 0x30d469e85e28027 0x2f6403a8118802b)) (q (w 0x2b3c00a803701a2 0xc0a0863509ca 0x44002800d107e 0x7fc000800b0252) (w 0x33dc24c4015800e 0xe3465b89171902 0xd6c00a854f0722 0x27bc004811502ea))) (q (q (w 0x4c0d781d7106a 0x6cc2898ad70252 0x2c18d80030002 0x20e4006883f000e) (w 0x260088005107a 0x30d456284851831 0x275401b8aa902ea 0x197c41a81ff001e)) (q (w 0xc41e80090a86 0x44002800d000e 0x139401d8d028013 0xb9c1908bd708de) (w 0x4a400981af0cc2 0x1c006883f0366 0x1400180090bfa 0x6000800b0022)))) (q (w 0x20d40078879006d 0xc00480010a86 0x44002800d107e 0xa2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h62 h64 h79 h100 h122 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4057 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,Z899,(R u37 (R Z1888 u5 5) 37),Z2863⟩,⟨Z184,(R u85 Z1064 85),Z2052,Z3375⟩,⟨Z484,(R u57 Z1239 57),(R u126 Z2365 126),Z3706⟩,⟨Z683,(R u79 Z1596 79),Z2594,Z3936⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4091,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨(R u79 Z335 79),(R u85 Z1104 85),Z2135,Z3449⟩,⟨(R u79 Z539 79),Z1358,Z2409,Z3810⟩,⟨Z723,(R u37 (R u1 Z1666 1) 37),(R (R Z2646 u113 113) u123 123),Z3960⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,Z988,(R u37 Z1973 37),Z3227⟩,⟨Z406,(R u85 Z1157 85),(R (R Z2219 u105 105) u123 123),Z3517⟩,⟨Z565,(R u21 Z1449 21),Z2429,Z3871⟩,⟨Z777,Z1737,(R u126 Z2793 126),Z4010⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4144 u114 114),(R u36 Z151 36),(R u36 Z151 36)⟩,Z1030,Z2019,(R (R Z3315 u96 96) u124 124)⟩,⟨Z463,(R u32 Z1196 32),(R u101 Z2317 101),Z3635⟩,⟨Z616,Z1517,Z2483,Z3914⟩,⟨(R u79 Z812 79),(R Z1814 u100 100),Z2830,(R Z4036 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4061,(R u1 Z11 1),(R u1 Z11 1)⟩,Z904,(R u101 Z1892 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z270 u5 5),(R u85 Z1069 85),(R Z2059 u100 100),Z3417⟩,⟨Z512,(R u57 Z1251 57),(R u126 Z2375 126),Z3746⟩,⟨(R Z692 u142 142),(R Z1601 u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4095,(R u1 Z39 1),(R u1 Z39 1)⟩,Z959,(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨(R Z349 u69 69),(R u85 Z1112 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3475⟩,⟨(R u79 Z544 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2414,Z3817⟩,⟨(R u79 Z763 79),(R u101 (R u65 Z1692 65) 101),Z2700,Z3989⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4128,(R u65 Z116 65),(R u65 Z116 65)⟩,Z995,(R u101 Z1986 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z415 1),(R u85 Z1167 85),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3524⟩,⟨Z576,(R u21 Z1462 21),Z2444,Z3899⟩,⟨(R u32 Z791 32),(R u36 Z1771 36),(R Z2802 u114 114),Z4020⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4150,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1036,(R u36 Z2024 36),Z3320⟩,⟨Z470,(R u32 Z1202 32),Z2333,Z3645⟩,⟨(R (R Z642 u5 5) u15 15),Z1553,Z2487,Z3922⟩,⟨Z821,(R u36 Z1831 36),Z2839,(R Z4041 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z934 u90 90) u114 114),(R u101 Z1898 101),Z2888⟩,⟨Z288,(R u21 Z1077 21),(R u57 Z2067 57),Z3427⟩,⟨Z521,Z1305,Z2387,Z3753⟩,⟨Z705,(R u32 Z1620 32),Z2626,(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4114 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,Z1958,(R u57 Z3118 57)⟩,⟨(R Z379 u136 136),(R u21 Z1131 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3495⟩,⟨Z548,(R (R Z1389 u89 89) u123 123),(R u79 Z2418 79),Z3823⟩,⟨(R u79 Z769 79),(R u36 Z1724 36),(R u37 (R u21 Z2720 21) 37),(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z429 u137 137),Z1180,(R u37 Z2278 37),Z3547⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1496 u89 89) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u32 Z796 32),(R u36 Z1775 36),Z2813,Z4025⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4160,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1040,(R u36 Z2029 36),Z3325⟩,⟨Z474,Z1218,Z2344,Z3663⟩,⟨(R u79 Z648 79),(R u32 Z1560 32),Z2548,Z3927⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2850,(R Z4045 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4087 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z943,(R u37 Z1906 37),Z2907⟩,⟨(R Z296 u69 69),(R u21 Z1081 21),(R u57 Z2080 57),Z3443⟩,⟨(R Z533 u15 15),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2399,Z3765⟩,⟨Z718,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z3954⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4118 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z972,(R u37 Z1969 37),(R u126 (R Z3208 u125 125) 126)⟩,⟨Z401,(R u21 Z1142 21),Z2201,Z3501⟩,⟨(R u79 Z555 79),Z1428,Z2425,Z3865⟩,⟨(R u79 Z773 79),(R u36 Z1728 36),Z2765,(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z139,Z4140,Z139,Z139⟩,Z1023,Z2011,(R u126 Z3292 126)⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 Z1190 32),(R u37 Z2290 37),Z3604⟩,⟨Z607,Z1506,Z2472,Z3909⟩,⟨(R u79 Z805 79),Z1808,Z2824,Z4029⟩⟩,⟨⟨Z175,(R u21 (R Z1059 u5 5) 21),Z2045,Z3352⟩,⟨Z478,Z1227,(R Z2354 u62 62),Z3670⟩,⟨(R Z669 u69 69),(R Z1579 u15 15),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3932 u114 114)⟩,⟨Z894,(R u37 Z1878 37),Z2856,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4058,(R u1 Z5 1),(R u1 Z5 1)⟩,Z900,(R u101 Z1889 101),Z2869⟩,⟨(R Z191 u100 100),(R u85 Z1065 85),Z2053,Z3385⟩,⟨Z486,(R u57 Z1242 57),(R u126 Z2369 126),Z3742⟩,⟨Z684,Z1597,Z2610,Z3939⟩⟩,⟨⟨⟨Z35,Z4092,Z35,Z35⟩,Z955,(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨(R u79 Z343 79),(R u85 Z1105 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3469⟩,⟨Z541,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2411,Z3813⟩,⟨(R u79 Z751 79),(R u37 (R u1 Z1672 1) 37),Z2680,Z3982⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4125 u114 114),(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,(R u37 Z1974 37),Z3231⟩,⟨(R u1 Z408 1),(R u85 Z1158 85),(R (R Z2220 u105 105) u123 123),Z3519⟩,⟨Z566,(R u21 Z1452 21),Z2435,Z3872⟩,⟨Z788,(R (R (R Z1762 u100 100) u106 106) u114 114),(R u126 Z2794 126),Z4016⟩⟩,⟨⟨⟨Z152,(R Z4147 u114 114),Z152,Z152⟩,Z1033,Z2020,Z3317⟩,⟨Z465,(R u32 Z1197 32),(R (R Z2325 u105 105) u125 125),Z3639⟩,⟨Z617,(R Z1525 u62 62),Z2484,Z3917⟩,⟨Z814,(R u36 Z1819 36),Z2832,(R Z4037 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4064,(R u1 Z16 1),(R u1 Z16 1)⟩,Z906,(R u101 Z1894 101),(R (R Z2882 u52 52) u184 184)⟩,⟨Z284,(R u85 Z1073 85),(R Z2060 u100 100),Z3420⟩,⟨Z515,Z1256,Z2382,Z3747⟩,⟨(R Z695 u142 142),(R u32 Z1608 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3945⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4096,(R u1 Z43 1),(R u1 Z43 1)⟩,Z960,(R u101 Z1935 101),(R u57 Z2928 57)⟩,⟨Z353,Z1128,Z2170,Z3488⟩,⟨(R u79 Z545 79),Z1372,(R u79 Z2415 79),Z3820⟩,⟨(R u79 Z764 79),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3991⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4129,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1001,(R u101 Z1987 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z417 1),(R u85 Z1169 85),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3525⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1470 u157 157),Z2450,Z3900⟩,⟨(R u32 Z793 32),(R u36 Z1772 36),Z2806,Z4021⟩⟩,⟨⟨⟨Z158,Z4153,Z158,Z158⟩,Z1037,Z2025,Z3321⟩,⟨Z471,Z1205,Z2336,Z3649⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1554 32),(R u57 Z2490 57),(R Z3923 u90 90)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2840,(R (R Z4042 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,Z936,(R u101 Z1901 101),Z2901⟩,⟨Z290,(R u21 Z1078 21),(R u57 Z2070 57),Z3428⟩,⟨Z522,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2388,Z3755⟩,⟨Z706,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2630,Z3951⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4115 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u37 Z1959 37),(R u57 Z3124 57)⟩,⟨Z392,(R u21 Z1133 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3496⟩,⟨(R u79 Z550 79),(R (R Z1390 u89 89) u123 123),Z2420,Z3824⟩,⟨(R u79 Z770 79),(R u36 Z1725 36),(R u101 (R u85 Z2736 85) 101),Z3998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1997 101),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z434 65),Z1182,(R u37 Z2281 37),Z3559⟩,⟨Z599,Z1500,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u32 Z797 32),Z1782,Z2814,(R Z4026 u114 114)⟩⟩,⟨⟨⟨Z162,Z4161,Z162,Z162⟩,(R u21 Z1044 21),(R u36 Z2030 36),Z3326⟩,⟨Z475,Z1220,Z2347,Z3665⟩,⟨Z651,(R u32 Z1562 32),Z2551,(R Z3929 u106 106)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1873 37),Z2852,(R Z4046 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4088 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,Z944,(R u37 Z1907 37),Z2908⟩,⟨(R (R Z322 u5 5) u15 15),(R u21 Z1082 21),Z2086,Z3445⟩,⟨(R Z534 u15 15),Z1341,(R Z2404 u15 15),Z3769⟩,⟨Z719,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2643 u113 113),Z3955⟩⟩,⟨⟨⟨Z88,(R Z4119 u106 106),Z88,Z88⟩,Z980,(R u37 Z1970 37),Z3211⟩,⟨Z403,(R u21 Z1143 21),Z2214,Z3503⟩,⟨(R u79 Z556 79),(R (R (R Z1442 u90 90) u96 96) u124 124),(R u79 Z2426 79),Z3866⟩,⟨(R u79 Z774 79),Z1729,Z2766,Z4004⟩⟩,⟨⟨⟨Z141,(R Z4141 u114 114),Z141,Z141⟩,Z1024,(R u36 Z2016 36),(R u126 Z3293 126)⟩,⟨Z459,(R u32 Z1191 32),(R u37 Z2291 37),Z3612⟩,⟨Z612,(R u32 Z1511 32),Z2478,(R Z3910 u114 114)⟩,⟨(R u79 Z807 79),Z1809,Z2826,Z4030⟩⟩,⟨⟨Z178,(R u85 Z1060 85),Z2046,Z3355⟩,⟨Z479,(R Z1229 u96 96),(R Z2355 u62 62),Z3689⟩,⟨Z671,(R u79 Z1591 79),(R (R Z2564 u52 52) u178 178),Z3933⟩,⟨Z896,(R u37 Z1879 37),Z2858,(R Z4054 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4059,(R u1 Z7 1),(R u1 Z7 1)⟩,Z901,(R u101 Z1890 101),Z2875⟩,⟨Z247,(R u85 Z1066 85),Z2057,Z3412⟩,⟨Z496,(R u57 Z1245 57),Z2370,Z3743⟩,⟨Z687,(R u79 Z1598 79),Z2613,Z3942⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4093,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,(R Z1931 u166 166),(R u57 Z2925 57)⟩,⟨(R u79 Z344 79),(R u85 Z1106 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3470⟩,⟨Z542,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3814⟩,⟨(R u79 Z757 79),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2697 u100 100) u114 114) u124 124),(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,Z990,(R Z1983 u167 167),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z411 1),(R u85 Z1159 85),(R (R Z2222 u105 105) u123 123),Z3521⟩,⟨Z567,(R u21 Z1456 21),Z2437,Z3895⟩,⟨(R u32 Z789 32),Z1765,Z2795,(R Z4017 u90 90)⟩⟩,⟨⟨⟨Z155,Z4148,Z155,Z155⟩,Z1034,(R u36 Z2022 36),Z3318⟩,⟨Z466,(R u32 Z1199 32),Z2329,Z3641⟩,⟨(R (R Z639 u5 5) u15 15),(R u126 Z1536 126),Z2485,Z3918⟩,⟨Z816,(R u36 Z1822 36),Z2837,(R (R Z4039 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4081 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R u101 Z1895 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z285,(R u85 (R Z1075 u69 69) 85),(R Z2062 u100 100),Z3424⟩,⟨Z516,Z1293,Z2383,Z3749⟩,⟨Z702,(R u32 Z1609 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4101,(R u1 Z44 1),(R u1 Z44 1)⟩,Z962,(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z365,Z1129,Z2183,Z3489⟩,⟨Z546,Z1384,Z2416,Z3821⟩,⟨(R u79 Z766 79),Z1712,(R u37 (R u21 Z2716 21) 37),Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1988 101),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u1 Z420 1),(R u85 Z1170 85),(R (R (R Z2275 u100 100) u106 106) u124 124),Z3545⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1475 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3901 u90 90)⟩,⟨(R u32 Z794 32),(R u36 Z1773 36),Z2811,(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4154,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1038,Z2026,Z3322⟩,⟨Z472,Z1214,Z2340,Z3651⟩,⟨(R u79 Z645 79),(R u32 Z1557 32),Z2511,Z3924⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2841,(R Z4043 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4085,(R u65 Z23 65),(R u65 Z23 65)⟩,Z941,(R u101 (R Z1904 u69 69) 101),Z2903⟩,⟨Z291,(R u21 Z1079 21),(R u57 Z2074 57),Z3430⟩,⟨Z528,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2390,Z3756⟩,⟨Z715,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2639,Z3952⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4116 u106 106) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,(R u37 Z1960 37),(R Z3129 u62 62)⟩,⟨Z395,(R u21 Z1140 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3498⟩,⟨(R u79 Z551 79),(R (R Z1391 u89 89) u123 123),(R u79 Z2421 79),Z3825⟩,⟨(R u79 Z771 79),(R u36 Z1726 36),(R u101 (R u85 Z2742 85) 101),Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1017,(R u101 Z2000 101),(R Z3261 u125 125)⟩,⟨(R u65 Z437 65),(R u32 Z1187 32),(R u37 Z2284 37),Z3560⟩,⟨Z601,(R u32 Z1501 32),Z2466,(R Z3907 u106 106)⟩,⟨(R Z799 u15 15),Z1785,Z2815,Z4027⟩⟩,⟨⟨⟨Z172,Z4164,Z172,Z172⟩,(R u21 Z1046 21),Z2031,Z3327⟩,⟨Z476,Z1221,(R Z2352 u62 62),Z3666⟩,⟨Z654,Z1566,Z2560,Z3930⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1874 37),Z2854,(R Z4049 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4089,(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,(R u37 Z1908 37),Z2909⟩,⟨(R u79 Z331 79),(R u21 Z1083 21),Z2122,Z3446⟩,⟨(R Z537 u15 15),Z1353,(R Z2406 u15 15),Z3773⟩,⟨Z720,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3956⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4120 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,Z982,(R u37 Z1971 37),Z3225⟩,⟨Z404,(R u21 Z1144 21),(R (R Z2217 u105 105) u123 123),Z3505⟩,⟨(R u79 Z557 79),(R (R (R Z1443 u90 90) u96 96) u124 124),(R u79 Z2427 79),Z3868⟩,⟨(R u79 Z775 79),Z1730,(R Z2777 u62 62),Z4007⟩⟩,⟨⟨⟨Z149,(R Z4142 u114 114),Z149,Z149⟩,Z1025,(R u36 Z2017 36),Z3298⟩,⟨Z460,(R u32 Z1193 32),(R Z2299 u173 173),Z3613⟩,⟨Z613,(R u32 Z1512 32),Z2480,Z3911⟩,⟨(R u79 Z808 79),Z1811,Z2827,Z4033⟩⟩,⟨⟨Z179,(R u85 Z1061 85),Z2047,Z3359⟩,⟨Z480,(R Z1230 u96 96),(R u126 Z2358 126),Z3690⟩,⟨Z672,Z1592,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3934⟩,⟨Z897,(R u37 Z1882 37),Z2859,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4060,(R u1 Z9 1),(R u1 Z9 1)⟩,Z903,(R u101 Z1891 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z268 u5 5),(R u85 Z1068 85),(R Z2058 u100 100),Z3415⟩,⟨(R (R Z509 u90 90) u106 106),(R u57 Z1248 57),(R u126 Z2371 126),Z3745⟩,⟨Z690,(R u79 Z1599 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3943⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,Z957,(R u101 Z1933 101),(R u57 Z2926 57)⟩,⟨(R u79 Z346 79),(R u85 Z1110 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3473⟩,⟨(R u79 Z543 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2413,Z3816⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2699 u100 100) u114 114) u124 124),Z3986⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,(R u101 Z1985 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z414 1),(R u85 Z1166 85),Z2256,Z3522⟩,⟨Z570,(R u21 Z1461 21),Z2439,Z3896⟩,⟨Z790,(R u36 Z1770 36),(R u126 Z2799 126),Z4018⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4149,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1035,(R u36 Z2023 36),Z3319⟩,⟨Z469,(R u32 Z1200 32),Z2330,Z3644⟩,⟨(R (R Z640 u5 5) u15 15),(R u126 Z1546 126),Z2486,Z3921⟩,⟨Z818,(R u36 Z1825 36),Z2838,(R Z4040 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4082 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R u101 Z1896 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z287,Z1076,(R Z2063 u100 100),Z3425⟩,⟨Z520,Z1296,Z2385,Z3752⟩,⟨Z703,(R u32 Z1614 32),(R (R Z2620 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,Z967,Z1957,(R u57 Z3117 57)⟩,⟨(R Z378 u136 136),(R u21 Z1130 21),Z2188,Z3491⟩,⟨Z547,(R Z1388 u89 89),(R u79 Z2417 79),Z3822⟩,⟨(R u79 Z767 79),(R u36 Z1723 36),(R u37 (R u21 Z2719 21) 37),(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4133 u114 114),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1995 101),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z421 1),(R u85 Z1171 85),Z2276,Z3546⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1487 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3902⟩,⟨Z795,(R u36 Z1774 36),Z2812,Z4024⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4155,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1039,(R u36 Z2028 36),Z3323⟩,⟨Z473,Z1215,Z2342,Z3661⟩,⟨(R u79 Z647 79),(R u32 Z1558 32),Z2547,Z3926⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2849,(R Z4044 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,Z942,Z1905,Z2906⟩,⟨Z293,(R u21 Z1080 21),(R u57 Z2076 57),Z3441⟩,⟨Z532,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2394,Z3757⟩,⟨Z717,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4117 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,(R u37 Z1961 37),(R u126 (R u122 Z3196 122) 126)⟩,⟨Z400,(R u21 Z1141 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3500⟩,⟨Z554,(R (R Z1393 u89 89) u123 123),(R u79 Z2424 79),Z3854⟩,⟨(R u79 Z772 79),(R u36 Z1727 36),Z2753,(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1022,Z2009,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z443 65),Z1189,(R u37 Z2287 37),Z3602⟩,⟨Z606,(R u32 Z1503 32),Z2467,Z3908⟩,⟨(R u79 Z804 79),Z1791,Z2823,Z4028⟩⟩,⟨⟨Z173,(R u21 Z1057 21),Z2035,Z3328⟩,⟨Z477,Z1224,(R Z2353 u62 62),Z3668⟩,⟨(R u79 Z660 79),Z1571,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3931⟩,⟨Z883,(R u37 Z1875 37),Z2855,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,Z946,(R u37 Z1910 37),Z2910⟩,⟨(R u79 Z334 79),(R u21 Z1085 21),Z2124,Z3447⟩,⟨(R Z538 u15 15),Z1355,(R Z2408 u15 15),Z3774⟩,⟨Z721,Z1659,(R Z2645 u123 123),Z3957⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4123 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,Z985,(R u37 Z1972 37),Z3226⟩,⟨Z405,(R Z1154 u151 151),(R Z2218 u105 105),Z3506⟩,⟨Z558,(R (R (R Z1446 u90 90) u96 96) u124 124),(R u79 Z2428 79),Z3870⟩,⟨(R u79 Z776 79),Z1732,(R Z2778 u62 62),Z4008⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4143 u114 114),(R u36 Z150 36),(R u36 Z150 36)⟩,Z1028,(R u36 Z2018 36),(R u126 Z3304 126)⟩,⟨Z462,Z1195,(R u101 Z2304 101),Z3632⟩,⟨Z614,(R u32 Z1514 32),Z2482,Z3913⟩,⟨(R u79 Z810 79),(R Z1813 u100 100),Z2829,(R Z4034 u90 90)⟩⟩,⟨⟨Z181,(R u85 Z1062 85),Z2051,Z3372⟩,⟨Z481,(R Z1232 u96 96),Z2359,Z3694⟩,⟨Z681,(R u79 Z1595 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3935⟩,⟨Z898,(R u37 Z1885 37),Z2862,Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
